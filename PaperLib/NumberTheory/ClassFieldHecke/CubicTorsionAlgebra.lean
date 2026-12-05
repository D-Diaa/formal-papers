module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection
public import TauCeti.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

/-!
# Binary Cubic Forms, Hessian Covariants, and `3`-Torsion Ideal Bijections

This module defines symmetric binary cubic forms `SymCubic R` (representing
`a x³ + 3 b x² y + 3 c x y² + d y³` over a commutative ring `R`), their quadratic Hessian
covariant `hessianForm` (`(b² - a c, b c - a d, c² - b d)`), their discriminant
`cubicDisc = -(hessianForm v).discrim`, and the `SL(2, R)` action `sl2Act`.

Over `ℤ`, we establish the exact ideal-theoretic bijection between `3`-torsion classes in the
Picard group `Pic(O_{-D})` of any imaginary quadratic order `O_{-D}` (`D > 4`) and lexicographically
positive integral binary cubic forms `v` (`0 < v.a ∨ (v.a = 0 ∧ 0 < v.b)`) with primitive reduced
Hessian form `hessianForm v` of discriminant `-D`, and specialize to `0 < v.a` for negative
fundamental discriminants `-Δ < -4`.

## Main declarations

* `TauCeti.CubicTorsionAlgebra.SymCubic`, `hessianForm`, `cubicDisc`, `sl2Act`,
  `hessianForm_sl2Act`, `cubicDisc_sl2Act`: binary cubic forms, Hessian covariant, discriminant,
  and `SL(2, R)`-equivariance.
* `TauCeti.CubicTorsionAlgebra.card_symCubic_lexPos_eq_picThreeTorsion`: exact count
  `#{v | isLexPos v ∧ hessianForm v ∈ primitiveReducedForms D} = |Pic(O_{-D})[3]|` for `D > 4`.
* `TauCeti.CubicTorsionAlgebra.card_symCubic_pos_eq_classGroupThreeTorsion_sub_one`: exact count
  `#{v | 0 < v.a ∧ hessianForm v ∈ primitiveReducedForms Δ} = |Cl(ℚ(√(-Δ)))[3]| - 1` for negative
  fundamental discriminants `-Δ < -4`.
-/

public section

open Matrix QuadraticAlgebra FractionalIdeal
open scoped MatrixGroups nonZeroDivisors NumberField

namespace TauCeti.CubicTorsionAlgebra

open GlobalNumberFields

/-! ### Part 1: Binary Cubic Forms, Hessian Covariant, and `SL(2, R)` Action -/

/-- A symmetric binary cubic form `a x³ + 3 b x² y + 3 c x y² + d y³` over a ring `R`. -/
@[ext]
structure SymCubic (R : Type*) where
  /-- The coefficient of `x³`. -/
  a : R
  /-- One-third of the coefficient of `x² y`. -/
  b : R
  /-- One-third of the coefficient of `x y²`. -/
  c : R
  /-- The coefficient of `y³`. -/
  d : R
  deriving DecidableEq

namespace SymCubic

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Negation of a symmetric binary cubic form. -/
instance : Neg (SymCubic R) := ⟨fun v ↦ ⟨-v.a, -v.b, -v.c, -v.d⟩⟩

/-- Scalar multiplication on symmetric binary cubic forms. -/
instance : SMul R (SymCubic R) := ⟨fun r v ↦ ⟨r * v.a, r * v.b, r * v.c, r * v.d⟩⟩

@[simp] theorem neg_a (v : SymCubic R) : (-v).a = -v.a := by rfl

@[simp] theorem neg_b (v : SymCubic R) : (-v).b = -v.b := by rfl

@[simp] theorem neg_c (v : SymCubic R) : (-v).c = -v.c := by rfl

@[simp] theorem neg_d (v : SymCubic R) : (-v).d = -v.d := by rfl

@[simp] theorem smul_a (r : R) (v : SymCubic R) : (r • v).a = r * v.a := by rfl

@[simp] theorem smul_b (r : R) (v : SymCubic R) : (r • v).b = r * v.b := by rfl

@[simp] theorem smul_c (r : R) (v : SymCubic R) : (r • v).c = r * v.c := by rfl

@[simp] theorem smul_d (r : R) (v : SymCubic R) : (r • v).d = r * v.d := by rfl

/-- Base change of a symmetric binary cubic form along a ring homomorphism. -/
def map (φ : R →+* S) (v : SymCubic R) : SymCubic S :=
  ⟨φ v.a, φ v.b, φ v.c, φ v.d⟩

@[simp] theorem map_a (φ : R →+* S) (v : SymCubic R) : (v.map φ).a = φ v.a := by rfl

@[simp] theorem map_b (φ : R →+* S) (v : SymCubic R) : (v.map φ).b = φ v.b := by rfl

@[simp] theorem map_c (φ : R →+* S) (v : SymCubic R) : (v.map φ).c = φ v.c := by rfl

@[simp] theorem map_d (φ : R →+* S) (v : SymCubic R) : (v.map φ).d = φ v.d := by rfl

/-- The quadratic Hessian covariant `Q(v) = (b² - a c, b c - a d, c² - b d)`. -/
def hessianForm (v : SymCubic R) : BinaryQuadraticForm R :=
  ⟨v.b ^ 2 - v.a * v.c, v.b * v.c - v.a * v.d, v.c ^ 2 - v.b * v.d⟩

theorem hessianForm_def (v : SymCubic R) :
    v.hessianForm = ⟨v.b ^ 2 - v.a * v.c, v.b * v.c - v.a * v.d, v.c ^ 2 - v.b * v.d⟩ := by rfl

@[simp] theorem hessianForm_a (v : SymCubic R) : v.hessianForm.a = v.b ^ 2 - v.a * v.c := by rfl

@[simp] theorem hessianForm_b (v : SymCubic R) : v.hessianForm.b = v.b * v.c - v.a * v.d := by rfl

@[simp] theorem hessianForm_c (v : SymCubic R) : v.hessianForm.c = v.c ^ 2 - v.b * v.d := by rfl

/-- The negated discriminant `Δ(v) = -(Q(v)).discrim = 4 A C - B²` of a symmetric binary cubic. -/
def cubicDisc (v : SymCubic R) : R := -v.hessianForm.discrim

theorem cubicDisc_def (v : SymCubic R) : v.cubicDisc = -v.hessianForm.discrim := by rfl

/-- Discriminant expressed via Hessian coefficients `4 A C - B²`. -/
theorem cubicDisc_eq_four_mul_sub_sq (v : SymCubic R) :
    v.cubicDisc = 4 * v.hessianForm.a * v.hessianForm.c - v.hessianForm.b ^ 2 := by
  rw [cubicDisc_def, BinaryQuadraticForm.discrim_def, discrim]; ring

/-- Expanded quartic polynomial formula for `cubicDisc`. -/
theorem cubicDisc_eq (v : SymCubic R) :
    v.cubicDisc = 3 * v.b ^ 2 * v.c ^ 2 - v.a ^ 2 * v.d ^ 2 + 6 * v.a * v.b * v.c * v.d -
      4 * v.a * v.c ^ 3 - 4 * v.b ^ 3 * v.d := by
  rw [cubicDisc_eq_four_mul_sub_sq, hessianForm_a, hessianForm_b, hessianForm_c]; ring

@[simp] theorem hessianForm_neg (v : SymCubic R) : (-v).hessianForm = v.hessianForm := by
  ext <;> simp only [hessianForm_a, hessianForm_b, hessianForm_c, neg_a, neg_b, neg_c, neg_d] <;>
    ring

@[simp] theorem cubicDisc_neg (v : SymCubic R) : (-v).cubicDisc = v.cubicDisc := by
  rw [cubicDisc_def, hessianForm_neg, ← cubicDisc_def]

@[simp] theorem hessianForm_smul (r : R) (v : SymCubic R) :
    (r • v).hessianForm = (r ^ 2) • v.hessianForm := by
  ext <;> simp only [hessianForm_a, hessianForm_b, hessianForm_c, smul_a, smul_b, smul_c, smul_d,
    BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b', BinaryQuadraticForm.smul_c',
    smul_eq_mul] <;> ring

@[simp] theorem cubicDisc_smul (r : R) (v : SymCubic R) :
    (r • v).cubicDisc = r ^ 4 * v.cubicDisc := by
  rw [cubicDisc_eq, cubicDisc_eq, smul_a, smul_b, smul_c, smul_d]; ring

@[simp] theorem hessianForm_map (φ : R →+* S) (v : SymCubic R) :
    (v.map φ).hessianForm = v.hessianForm.map φ := by
  ext <;> simp [hessianForm_def]

@[simp] theorem cubicDisc_map (φ : R →+* S) (v : SymCubic R) :
    (v.map φ).cubicDisc = φ v.cubicDisc := by
  simp [cubicDisc_eq, map_ofNat]

/-- Reflection `(-a, b, -c, d)` conjugates the Hessian form. -/
def reflect (v : SymCubic R) : SymCubic R := ⟨-v.a, v.b, -v.c, v.d⟩

@[simp] theorem hessianForm_reflect (v : SymCubic R) :
    v.reflect.hessianForm = v.hessianForm.reflected := by
  ext <;> simp only [reflect, hessianForm_a, hessianForm_b, hessianForm_c,
    BinaryQuadraticForm.reflected_a, BinaryQuadraticForm.reflected_b,
    BinaryQuadraticForm.reflected_c] <;> ring

/-- First syzygy `A c = B b - C a`. -/
theorem hessian_syzygy_c (v : SymCubic R) :
    v.hessianForm.a * v.c = v.hessianForm.b * v.b - v.hessianForm.c * v.a := by
  simp only [hessianForm_a, hessianForm_b, hessianForm_c]; ring

/-- Second syzygy `A d = B c - C b`. -/
theorem hessian_syzygy_d (v : SymCubic R) :
    v.hessianForm.a * v.d = v.hessianForm.b * v.c - v.hessianForm.c * v.b := by
  simp only [hessianForm_a, hessianForm_b, hessianForm_c]; ring

/-- Fundamental identity `4 A³ = (2 A b - B a)² + Δ a²`. -/
theorem four_mul_hessian_a_cube (v : SymCubic R) :
    4 * v.hessianForm.a ^ 3 =
      (2 * v.hessianForm.a * v.b - v.hessianForm.b * v.a) ^ 2 + v.cubicDisc * v.a ^ 2 := by
  rw [cubicDisc_eq_four_mul_sub_sq, hessianForm_a, hessianForm_b, hessianForm_c]; ring

/-- Left `SL(2, R)` action on `SymCubic R`, matching `f ↦ f ∘ γ⁻¹` on binary cubics and
intertwining `hessianForm` with the `SL(2, R)` action on `BinaryQuadraticForm R`. -/
def sl2Act (γ : SL(2, R)) (v : SymCubic R) : SymCubic R :=
  let p := γ 0 0; let q := γ 0 1; let r := γ 1 0; let s := γ 1 1
  { a := v.a * s ^ 3 - 3 * v.b * s ^ 2 * r + 3 * v.c * s * r ^ 2 - v.d * r ^ 3
    b := -v.a * s ^ 2 * q + v.b * (2 * s * r * q + s ^ 2 * p) -
           v.c * (r ^ 2 * q + 2 * s * r * p) + v.d * r ^ 2 * p
    c := v.a * s * q ^ 2 - v.b * (r * q ^ 2 + 2 * s * q * p) +
           v.c * (2 * r * q * p + s * p ^ 2) - v.d * r * p ^ 2
    d := -v.a * q ^ 3 + 3 * v.b * q ^ 2 * p - 3 * v.c * q * p ^ 2 + v.d * p ^ 3 }

theorem sl2Act_def (γ : SL(2, R)) (v : SymCubic R) :
    sl2Act γ v =
      { a := v.a * γ 1 1 ^ 3 - 3 * v.b * γ 1 1 ^ 2 * γ 1 0 +
               3 * v.c * γ 1 1 * γ 1 0 ^ 2 - v.d * γ 1 0 ^ 3
        b := -v.a * γ 1 1 ^ 2 * γ 0 1 +
               v.b * (2 * γ 1 1 * γ 1 0 * γ 0 1 + γ 1 1 ^ 2 * γ 0 0) -
               v.c * (γ 1 0 ^ 2 * γ 0 1 + 2 * γ 1 1 * γ 1 0 * γ 0 0) +
               v.d * γ 1 0 ^ 2 * γ 0 0
        c := v.a * γ 1 1 * γ 0 1 ^ 2 -
               v.b * (γ 1 0 * γ 0 1 ^ 2 + 2 * γ 1 1 * γ 0 1 * γ 0 0) +
               v.c * (2 * γ 1 0 * γ 0 1 * γ 0 0 + γ 1 1 * γ 0 0 ^ 2) -
               v.d * γ 1 0 * γ 0 0 ^ 2
        d := -v.a * γ 0 1 ^ 3 + 3 * v.b * γ 0 1 ^ 2 * γ 0 0 -
               3 * v.c * γ 0 1 * γ 0 0 ^ 2 + v.d * γ 0 0 ^ 3 } := by rfl

@[simp] theorem sl2Act_one (v : SymCubic R) : sl2Act (1 : SL(2, R)) v = v := by
  ext <;> simp [sl2Act_def]

@[simp] theorem sl2Act_neg_one (v : SymCubic R) : sl2Act (-1 : SL(2, R)) v = -v := by
  ext <;> simp [sl2Act_def] <;> ring

theorem sl2Act_mul (γ₁ γ₂ : SL(2, R)) (v : SymCubic R) :
    sl2Act (γ₁ * γ₂) v = sl2Act γ₁ (sl2Act γ₂ v) := by
  ext <;>
    simp only [sl2Act_def, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem sl2Act_inv_sl2Act (γ : SL(2, R)) (v : SymCubic R) :
    sl2Act γ⁻¹ (sl2Act γ v) = v := by
  rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]

theorem sl2Act_sl2Act_inv (γ : SL(2, R)) (v : SymCubic R) :
    sl2Act γ (sl2Act γ⁻¹ v) = v := by
  rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]

theorem sl2Act_map (φ : R →+* S) (γ : SL(2, R)) (v : SymCubic R) :
    (sl2Act γ v).map φ = sl2Act (γ.map φ) (v.map φ) := by
  ext <;> simp [sl2Act_def, map_ofNat]

/-- `hessianForm` is `SL(2, R)`-equivariant. -/
@[simp] theorem hessianForm_sl2Act (γ : SL(2, R)) (v : SymCubic R) :
    (sl2Act γ v).hessianForm = γ • v.hessianForm := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.prop
  have hdet2 : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) ^ 2 - 1 = 0 := by
    rw [hdet]; ring
  ext
  · simp only [hessianForm_a, sl2Act_def, BinaryQuadraticForm.smul_a, hessianForm_b, hessianForm_c]
    linear_combination ((v.b ^ 2 - v.a * v.c) * γ 1 1 ^ 2 -
      (v.b * v.c - v.a * v.d) * γ 1 0 * γ 1 1 + (v.c ^ 2 - v.b * v.d) * γ 1 0 ^ 2) * hdet2
  · simp only [hessianForm_b, sl2Act_def, BinaryQuadraticForm.smul_b, hessianForm_a, hessianForm_c]
    linear_combination ((v.b * v.c - v.a * v.d) * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) -
      2 * (v.b ^ 2 - v.a * v.c) * γ 0 1 * γ 1 1 -
      2 * (v.c ^ 2 - v.b * v.d) * γ 0 0 * γ 1 0) * hdet2
  · simp only [hessianForm_c, sl2Act_def, BinaryQuadraticForm.smul_c, hessianForm_a, hessianForm_b]
    linear_combination ((v.b ^ 2 - v.a * v.c) * γ 0 1 ^ 2 -
      (v.b * v.c - v.a * v.d) * γ 0 0 * γ 0 1 + (v.c ^ 2 - v.b * v.d) * γ 0 0 ^ 2) * hdet2

/-- `cubicDisc` is `SL(2, R)`-invariant. -/
@[simp] theorem cubicDisc_sl2Act (γ : SL(2, R)) (v : SymCubic R) :
    (sl2Act γ v).cubicDisc = v.cubicDisc := by
  rw [cubicDisc_def, hessianForm_sl2Act, BinaryQuadraticForm.discrim_smul, ← cubicDisc_def]

end CommRing

end SymCubic

open SymCubic

/-! ### Part 2: Integral Syzygies and Conjugation on Quadratic Orders -/

/-- If `v.hessianForm = g • f` over `ℤ` with `g ≠ 0`, then `f` satisfies the two linear syzygies. -/
theorem syzygies_of_hessianForm_eq_smul {v : SymCubic ℤ} {f : BinaryQuadraticForm ℤ} {g : ℤ}
    (hg : g ≠ 0) (hQ : v.hessianForm = g • f) :
    f.a * v.c = f.b * v.b - f.c * v.a ∧ f.a * v.d = f.b * v.c - f.c * v.b := by
  have hA : v.hessianForm.a = g * f.a := congrArg BinaryQuadraticForm.a hQ
  have hB : v.hessianForm.b = g * f.b := congrArg BinaryQuadraticForm.b hQ
  have hC : v.hessianForm.c = g * f.c := congrArg BinaryQuadraticForm.c hQ
  have h1 := v.hessian_syzygy_c
  have h2 := v.hessian_syzygy_d
  rw [hA, hB, hC] at h1 h2
  exact ⟨mul_left_cancel₀ hg (by linear_combination h1),
    mul_left_cancel₀ hg (by linear_combination h2)⟩

/-- Lexicographic positivity `(a > 0) ∨ (a = 0 ∧ b > 0)` selecting a unique sign representative
among `±v` whenever `(v.a, v.b) ≠ (0, 0)`. -/
def isLexPos (v : SymCubic ℤ) : Prop := 0 < v.a ∨ (v.a = 0 ∧ 0 < v.b)

theorem isLexPos_def (v : SymCubic ℤ) : isLexPos v ↔ 0 < v.a ∨ (v.a = 0 ∧ 0 < v.b) := by rfl

theorem isLexPos_xor_neg {v : SymCubic ℤ} (hA : 0 < v.hessianForm.a) :
    (isLexPos v ∧ ¬ isLexPos (-v)) ∨ (¬ isLexPos v ∧ isLexPos (-v)) := by
  have hab : v.a ≠ 0 ∨ v.b ≠ 0 := by
    by_contra h; push Not at h
    have : v.hessianForm.a = 0 := by simp [hessianForm_a, h.1, h.2]
    omega
  simp only [isLexPos_def, neg_a, neg_b]
  rcases lt_trichotomy v.a 0 with h | h | h
  · right; omega
  · rcases hab with ha | hb
    · exact absurd h ha
    · rcases lt_or_gt_of_ne hb with hb' | hb'
      · right; omega
      · left; omega
  · left; omega

/-- For a negative fundamental discriminant `-Δ` with `Δ > 4`, any cubic form `v` with `v.a = 0`,
`0 < v.b`, and `v.hessianForm ∈ primitiveReducedForms Δ` must have `v.b = 1` and
`v.hessianForm = principalForm (-Δ)`. -/
theorem eq_of_a_eq_zero_of_isFundamentalDiscr {Δ : ℕ} (hΔ4 : 4 < Δ)
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) {v : SymCubic ℤ}
    (ha0 : v.a = 0) (hbpos : 0 < v.b) (hmem : v.hessianForm ∈ primitiveReducedForms Δ) :
    v.b = 1 ∧ v.c = (-(Δ : ℤ) % 2) ∧ 4 * v.d = 4 * v.c ^ 2 - (v.c ^ 2 + (Δ : ℤ)) := by
  obtain ⟨hdisc, hred, _⟩ := (mem_primitiveReducedForms (by omega)).mp hmem
  have hA : v.hessianForm.a = v.b ^ 2 := by simp [hessianForm_a, ha0]
  have hB : v.hessianForm.b = v.b * v.c := by simp [hessianForm_b, ha0]
  have hC : v.hessianForm.c = v.c ^ 2 - v.b * v.d := by simp [hessianForm_c]
  have hΔeq : (Δ : ℤ) = v.b ^ 2 * (3 * v.c ^ 2 - 4 * v.b * v.d) := by
    have h := v.cubicDisc_eq
    rw [cubicDisc_def, hdisc, ha0] at h
    linarith
  have hb1 : v.b = 1 := by
    have hbnat : v.b.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpz : (p : ℤ) ∣ v.b := Int.natCast_dvd.mpr hpdvd
      have hp2Δ : (p : ℤ) ^ 2 ∣ (Δ : ℤ) := by
        rcases hpz with ⟨k, hk⟩
        exact ⟨k ^ 2 * (3 * v.c ^ 2 - 4 * v.b * v.d), by rw [hΔeq, hk]; ring⟩
      rcases eq_or_ne p 2 with rfl | hp2
      · have h2b : (2 : ℤ) ∣ v.b := hpz
        rcases h2b with ⟨k, hk⟩
        have hΔmod : (-(Δ : ℤ)) % 16 = 0 ∨ (-(Δ : ℤ)) % 16 = 4 := by
          have hk2 : (Δ : ℤ) = 4 * k ^ 2 * (3 * v.c ^ 2 - 8 * k * v.d) := by
            rw [hΔeq, hk]; ring
          by_cases hk_even : k % 2 = 0
          · left; have : (16 : ℤ) ∣ (Δ : ℤ) := by
              obtain ⟨m, hm⟩ : (2 : ℤ) ∣ k := Int.dvd_iff_emod_eq_zero.mpr hk_even
              exact ⟨m ^ 2 * (3 * v.c ^ 2 - 16 * m * v.d), by rw [hk2, hm]; ring⟩
            omega
          · by_cases hc_even : v.c % 2 = 0
            · left; have : (16 : ℤ) ∣ (Δ : ℤ) := by
                obtain ⟨m, hm⟩ : (2 : ℤ) ∣ v.c := Int.dvd_iff_emod_eq_zero.mpr hc_even
                exact ⟨k ^ 2 * (3 * m ^ 2 - 2 * k * v.d), by rw [hk2, hm]; ring⟩
              omega
            · right
              have hk2m : k ^ 2 % 4 = 1 := by
                let q := k / 2
                have hq : k = 2 * q + 1 := by omega
                have hsq : k ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
                omega
              have hc2m : v.c ^ 2 % 4 = 1 := by
                let q := v.c / 2
                have hq : v.c = 2 * q + 1 := by omega
                have hsq : v.c ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
                omega
              have hprod : (k ^ 2 * (3 * v.c ^ 2 - 8 * k * v.d)) % 4 = 3 := by
                have h1 : (3 * v.c ^ 2 - 8 * (k * v.d)) % 4 = 3 := by omega
                have h1' : (3 * v.c ^ 2 - 8 * k * v.d) % 4 = 3 := by
                  simpa only [mul_assoc] using h1
                rw [Int.mul_emod, hk2m, h1']; norm_num
              have hdiv4 : (Δ : ℤ) % 16 = 12 := by
                let M : ℤ := k ^ 2 * (3 * v.c ^ 2 - 8 * k * v.d)
                have hM : M % 4 = 3 := hprod
                have hΔ16 : (Δ : ℤ) = 16 * (M / 4) + 12 := by
                  have hq : M = 4 * (M / 4) + 3 := by omega
                  have hk2' : (Δ : ℤ) = 4 * M := by dsimp [M]; rw [hk2]; ring
                  linarith
                omega
              omega
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨h1, _⟩ | ⟨_, _, hmod⟩
        · omega
        · rcases hmod with hmod | hmod <;> omega
      · have hp2le : 2 ≤ p := hp.two_le
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨_, hsf⟩ | ⟨h0, hsf, _⟩
        · have hpunit : IsUnit (p : ℤ) := hsf (p : ℤ) (by
            rcases hp2Δ with ⟨m, hm⟩; exact ⟨-m, by linarith⟩)
          have := Int.isUnit_iff.mp hpunit; omega
        · have hp2' : (p : ℤ) ^ 2 ∣ (-(Δ : ℤ)) / 4 := by
            have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
              have hpodd : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
                intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
              have h4 : Nat.Coprime (p ^ 2) 4 := by
                simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hpodd.pow 2 2
              exact_mod_cast h4.isCoprime
            have hdvd4 : (p : ℤ) ^ 2 ∣ 4 * ((-(Δ : ℤ)) / 4) := by
              have hmul : 4 * ((-(Δ : ℤ)) / 4) = -(Δ : ℤ) := by omega
              rw [hmul]; exact dvd_neg.mpr hp2Δ
            exact hcop.dvd_of_dvd_mul_left hdvd4
          have hpunit : IsUnit (p : ℤ) := hsf (p : ℤ) (by simpa [sq] using hp2')
          have := Int.isUnit_iff.mp hpunit; omega
    omega
  rw [hb1] at hA hB hC
  rw [isReducedForm_iff, hA, hB] at hred
  have hBred : v.c = 0 ∨ v.c = 1 := by
    have h1 : |v.c| ≤ 1 := by simpa using hred.1
    have h2 : |v.c| = 1 → 0 ≤ v.c := fun h ↦ by
      simpa using hred.2.2 (Or.inl (by simpa using h))
    have habs : -1 ≤ v.c ∧ v.c ≤ 1 := abs_le.mp h1
    by_cases hneg : v.c = -1
    · have : 0 ≤ v.c := h2 (by rw [hneg]; norm_num)
      omega
    · omega
  have hdisc' : v.hessianForm.b ^ 2 - 4 * v.hessianForm.a * v.hessianForm.c = -(Δ : ℤ) := by
    simpa [BinaryQuadraticForm.discrim_def, discrim] using hdisc
  rw [hA, hB, hC] at hdisc'
  have hc_eq : v.c = -(Δ : ℤ) % 2 := by
    rcases hBred with hc | hc <;> rw [hc] at hdisc' ⊢ <;> omega
  exact ⟨hb1, hc_eq, by linarith⟩

/-- Existence of the unique `a = 0, b = 1` cubic form for any negative fundamental discriminant
`-Δ < -4`. -/
theorem exists_unique_a_eq_zero_of_isFundamentalDiscr {Δ : ℕ} (hΔ4 : 4 < Δ)
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    ∃! v : SymCubic ℤ, v.a = 0 ∧ 0 < v.b ∧ v.hessianForm ∈ primitiveReducedForms Δ := by
  have hD : (-(Δ : ℤ)) % 4 = 0 ∨ (-(Δ : ℤ)) % 4 = 1 := hfund.emod_four_eq_zero_or_one
  let c0 : ℤ := -(Δ : ℤ) % 2
  have hc0_mod : c0 = 0 ∨ c0 = 1 := by omega
  have hdiv4 : (4 : ℤ) ∣ (c0 ^ 2 + (Δ : ℤ)) := by
    rcases hc0_mod with hc | hc
    · rw [hc]; rcases hD with h | h <;> omega
    · rw [hc]; rcases hD with h | h <;> omega
  let C0 : ℤ := (c0 ^ 2 + (Δ : ℤ)) / 4
  let d0 : ℤ := c0 ^ 2 - C0
  let v0 : SymCubic ℤ := ⟨0, 1, c0, d0⟩
  have hC0mul : 4 * C0 = c0 ^ 2 + (Δ : ℤ) := Int.mul_ediv_cancel' hdiv4
  have hQv0 : v0.hessianForm = ⟨1, c0, C0⟩ := by
    ext <;> simp [v0, hessianForm_def, d0]
  have hmem0 : v0.hessianForm ∈ primitiveReducedForms Δ := by
    rw [mem_primitiveReducedForms (by omega), hQv0]
    refine ⟨?_, ?_, ?_⟩
    · rw [BinaryQuadraticForm.discrim_def, discrim]; linarith
    · rw [isReducedForm_iff]
      rcases hc0_mod with hc | hc <;>
        rw [hc] at hC0mul ⊢ <;> simp only [abs_zero, abs_one] <;> omega
    · exact BinaryQuadraticForm.isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)
  refine ⟨v0, ⟨rfl, by norm_num [v0], hmem0⟩, fun v ⟨ha0, hbpos, hmem⟩ ↦ ?_⟩
  obtain ⟨hb1, hceq, hdeq⟩ := eq_of_a_eq_zero_of_isFundamentalDiscr hΔ4 hfund ha0 hbpos hmem
  ext
  · exact ha0
  · exact hb1
  · exact hceq
  · dsimp [v0, d0]; rw [hceq] at hdeq; linarith

/-! ### Part 3: Conjugation and Ideal Inclusions in Imaginary Quadratic Orders -/

section IdealAlgebra

variable {D : ℤ}

/-- Conjugation `star` maps the generator `(D + √D)/2` to `D - (D + √D)/2`. -/
private theorem star_generator :
    star (QuadraticOrder.generator D) =
      (D : QuadraticAlgebra ℚ (D : ℚ) 0) - QuadraticOrder.generator D := by
  ext <;> simp only [re_star, im_star, re_sub, im_sub, re_intCast, im_intCast,
    QuadraticOrder.generator_re, QuadraticOrder.generator_im] <;> ring

/-- Conjugation sends `f.idealGenerator D` to `-f.reflected.idealGenerator D`. -/
private theorem star_idealGenerator (f : BinaryQuadraticForm ℤ) :
    star (f.idealGenerator D) = -f.reflected.idealGenerator D := by
  ext <;> simp only [re_star, im_star, re_neg, im_neg, BinaryQuadraticForm.idealGenerator_re,
    BinaryQuadraticForm.idealGenerator_im, BinaryQuadraticForm.reflected_b, Int.cast_neg]
  ring

/-- Conjugation sends `f.reflected.idealGenerator D` to `-f.idealGenerator D`. -/
private theorem star_reflected_idealGenerator (f : BinaryQuadraticForm ℤ) :
    star (f.reflected.idealGenerator D) = -f.idealGenerator D := by
  ext <;> simp only [re_star, im_star, re_neg, im_neg, BinaryQuadraticForm.idealGenerator_re,
    BinaryQuadraticForm.idealGenerator_im, BinaryQuadraticForm.reflected_b, Int.cast_neg]
  ring

variable (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]

/-- Conjugation `star` preserves the quadratic order `QuadraticOrder.toSubalgebra D hD`. -/
private theorem star_mem_toSubalgebra {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ QuadraticOrder.toSubalgebra D hD) :
    star z ∈ QuadraticOrder.toSubalgebra D hD := by
  rw [QuadraticOrder.mem_toSubalgebra_iff] at hz ⊢
  obtain ⟨m, n, rfl⟩ := hz
  refine ⟨m + n * D, -n, ?_⟩
  simp only [zsmul_eq_mul, star_add, star_mul', star_intCast, star_one, star_generator,
    Int.cast_add, Int.cast_mul, Int.cast_neg]
  ring

/-- Conjugation `star` preserves `(QuadraticOrder.numberFieldOrder D hD).toSubalgebra`. -/
theorem star_mem_numberFieldOrder {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) :
    star z ∈ (QuadraticOrder.numberFieldOrder D hD).toSubalgebra := by
  simpa only [QuadraticOrder.numberFieldOrder_toSubalgebra] using
    star_mem_toSubalgebra hD (by simpa only [QuadraticOrder.numberFieldOrder_toSubalgebra] using hz)

/-- A rational number belonging to the quadratic order is an integer. -/
theorem exists_int_of_rat_mem_order {q : ℚ}
    (hq : (q : QuadraticAlgebra ℚ (D : ℚ) 0) ∈
      (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) :
    ∃ m : ℤ, (m : ℚ) = q := by
  rw [QuadraticOrder.numberFieldOrder_toSubalgebra, QuadraticOrder.mem_toSubalgebra_iff] at hq
  obtain ⟨m, n, hmn⟩ := hq
  have him := congrArg QuadraticAlgebra.im hmn
  simp only [zsmul_eq_mul, im_ratCast, im_add, im_mul, im_intCast, re_intCast, im_one, re_one,
    QuadraticOrder.generator_im, QuadraticOrder.generator_re, mul_zero, zero_mul, add_zero,
    zero_add] at him
  have hn : n = 0 := by exact_mod_cast (by linarith : (n : ℚ) = 0)
  subst hn
  have hre := congrArg QuadraticAlgebra.re hmn
  simp only [zsmul_eq_mul, re_ratCast, re_intCast, Int.cast_zero, zero_mul, add_zero,
    mul_one] at hre
  exact ⟨m, hre.symm⟩

/-- Every element `z` of the quadratic order has `2 * z.im ∈ ℤ`. -/
theorem exists_int_eq_two_mul_im_of_mem_order {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) :
    ∃ n : ℤ, (n : ℚ) = 2 * z.im := by
  rw [QuadraticOrder.numberFieldOrder_toSubalgebra, QuadraticOrder.mem_toSubalgebra_iff] at hz
  obtain ⟨m, n, rfl⟩ := hz
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, im_add, im_mul, im_intCast, re_intCast, im_one, re_one,
    QuadraticOrder.generator_im, QuadraticOrder.generator_re, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

/-- Conjugation maps `f.reflected.fractionalIdeal D hf'` into `f.fractionalIdeal D hf`. -/
theorem star_mem_fractionalIdeal_of_reflected {f : BinaryQuadraticForm ℤ}
    (hf : f.discrim = D) {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ f.reflected.fractionalIdeal D (f.discrim_reflected.trans hf)) :
    star z ∈ f.fractionalIdeal D hf := by
  obtain ⟨m, n, rfl⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff _ D _ z).mp hz
  rw [BinaryQuadraticForm.mem_fractionalIdeal_iff]
  refine ⟨m, -n, ?_⟩
  simp only [BinaryQuadraticForm.reflected_a, star_add, star_zsmul, star_intCast,
    star_reflected_idealGenerator, neg_smul, smul_neg]

/-- Conjugation maps `f.fractionalIdeal D hf` into `f.reflected.fractionalIdeal D hf'`. -/
theorem star_mem_reflected_fractionalIdeal {f : BinaryQuadraticForm ℤ}
    (hf : f.discrim = D) {z : QuadraticAlgebra ℚ (D : ℚ) 0}
    (hz : z ∈ f.fractionalIdeal D hf) :
    star z ∈ f.reflected.fractionalIdeal D (f.discrim_reflected.trans hf) := by
  obtain ⟨m, n, rfl⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff _ D _ z).mp hz
  rw [BinaryQuadraticForm.mem_fractionalIdeal_iff]
  refine ⟨m, -n, ?_⟩
  simp only [BinaryQuadraticForm.reflected_a, star_add, star_zsmul, star_intCast,
    star_idealGenerator, neg_smul, smul_neg]

/-- Helper: monotonicity of fractional ideal multiplication. -/
private theorem frac_mul_mono
    {I₁ I₂ J₁ J₂ : FractionalIdeal
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) : I₁ * J₁ ≤ I₂ * J₂ :=
  FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦ FractionalIdeal.mul_mem_mul (hI hx) (hJ hy)

/-- Helper: if `star` maps fractional ideal `I` into `J`, then `star` maps `I ^ k` into `J ^ k`. -/
theorem star_mem_pow_of_star_mem
    {I J : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra)
      (QuadraticAlgebra ℚ (D : ℚ) 0)}
    (hIJ : ∀ z ∈ I, star z ∈ J) :
    ∀ (k : ℕ) {z : QuadraticAlgebra ℚ (D : ℚ) 0}, z ∈ I ^ k → star z ∈ J ^ k := by
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero, FractionalIdeal.mem_one_iff] at hz ⊢
    obtain ⟨r, rfl⟩ := hz
    exact ⟨⟨star (r : QuadraticAlgebra ℚ (D : ℚ) 0), star_mem_numberFieldOrder hD r.2⟩, rfl⟩
  | succ k ih =>
    intro z hz
    rw [pow_succ] at hz ⊢
    have hz' : z ∈ FractionalIdeal.coeToSubmodule (I ^ k) * FractionalIdeal.coeToSubmodule I := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    refine Submodule.mul_induction_on hz' (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [star_mul']
      exact FractionalIdeal.mul_mem_mul (ih hx) (hIJ y hy)
    · rw [star_add]
      exact Submodule.add_mem _ hx hy

/-- Helper: if `z ∈ f.fractionalIdeal D hf`, then `z` belongs to the quadratic order. -/
private theorem mem_order_of_mem_fractionalIdeal {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    {z : QuadraticAlgebra ℚ (D : ℚ) 0} (hz : z ∈ f.fractionalIdeal D hf) :
    z ∈ (QuadraticOrder.numberFieldOrder D
      (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra := by
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp (f.fractionalIdeal_le_one D hf hz)
  exact hr ▸ r.2

/-- Core algebraic element `α₀(v, f) = f.a * v.b + v.a * ω_f` attached to `v` and `f`. -/
def cubicAlpha (f : BinaryQuadraticForm ℤ) (D : ℤ) (v : SymCubic ℤ) :
    QuadraticAlgebra ℚ (D : ℚ) 0 :=
  v.b • (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) + v.a • f.idealGenerator D

theorem cubicAlpha_def (f : BinaryQuadraticForm ℤ) (D : ℤ) (v : SymCubic ℤ) :
    cubicAlpha f D v =
      v.b • (f.a : QuadraticAlgebra ℚ (D : ℚ) 0) + v.a • f.idealGenerator D := by rfl

omit [Fact (¬ IsSquare D)] in
/-- Norm of `cubicAlpha f D v` when `v.hessianForm = g • f` (`g ≠ 0`) equals `g * f.a ^ 3`. -/
theorem norm_cubicAlpha {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    {v : SymCubic ℤ} {g : ℤ} (hg : g ≠ 0) (hQ : v.hessianForm = g • f) :
    QuadraticAlgebra.norm (cubicAlpha f D v) = (g : ℚ) * (f.a : ℚ) ^ 3 := by
  have hsyz := (syzygies_of_hessianForm_eq_smul hg hQ).1
  have hA : v.b ^ 2 - v.a * v.c = g * f.a := by
    simpa [hessianForm_a] using congrArg BinaryQuadraticForm.a hQ
  rw [cubicAlpha_def, BinaryQuadraticForm.norm_idealGenerators f D hf v.b v.a,
    BinaryQuadraticForm.eval_def]
  have h1 : f.a * v.b ^ 2 + f.b * v.b * (-v.a) + f.c * (-v.a) ^ 2 = g * f.a ^ 2 := by
    linear_combination f.a * hA + v.a * hsyz
  have h1Q : (f.a : ℚ) * (v.b : ℚ) ^ 2 + (f.b : ℚ) * (v.b : ℚ) * (-(v.a : ℚ)) +
      (f.c : ℚ) * (-(v.a : ℚ)) ^ 2 = (g : ℚ) * (f.a : ℚ) ^ 2 := by
    exact_mod_cast h1
  push_cast
  linear_combination (f.a : ℚ) * h1Q

omit [Fact (¬ IsSquare D)] in
/-- `star (cubicAlpha f D v) = cubicAlpha f.reflected D v.reflect`. -/
theorem star_cubicAlpha (f : BinaryQuadraticForm ℤ) (v : SymCubic ℤ) :
    star (cubicAlpha f D v) = cubicAlpha f.reflected D v.reflect := by
  simp only [cubicAlpha_def, reflect, BinaryQuadraticForm.reflected_a, star_add, star_zsmul,
    star_intCast, star_idealGenerator, neg_smul, smul_neg]

/-- Helper: `spanSingleton _ (cubicAlpha f D v) * Ibar ^ 3 ≤ spanSingleton _ (f.a ^ 3)`. -/
private theorem spanSingleton_cubicAlpha_mul_cube_le {f : BinaryQuadraticForm ℤ}
    (hf : f.discrim = D)
    {v : SymCubic ℤ} {g : ℤ} (hg : g ≠ 0) (hQ : v.hessianForm = g • f) :
    FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D
          (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra) (cubicAlpha f D v) *
      (f.reflected.fractionalIdeal D (f.discrim_reflected.trans hf)) ^ 3 ≤
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D
          (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra)
        ((f.a : QuadraticAlgebra ℚ (D : ℚ) 0) ^ 3) := by
  let hD' := hf ▸ f.discrim_emod_four_eq_zero_or_one
  let O := (QuadraticOrder.numberFieldOrder D hD').toSubalgebra
  let S := nonZeroDivisors O
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hf' : f.reflected.discrim = D := f.discrim_reflected.trans hf
  let I := f.fractionalIdeal D hf
  let Ibar := f.reflected.fractionalIdeal D hf'
  let wg := f.idealGenerator D
  let wg' := f.reflected.idealGenerator D
  let A : K := (f.a : K)
  obtain ⟨hsyz_c, hsyz_d⟩ := syzygies_of_hessianForm_eq_smul hg hQ
  have hprod : wg' * wg = -(A * (f.c : K)) :=
    BinaryQuadraticForm.idealGenerator_reflected_mul_idealGenerator hf
  have hdiff : wg' - wg = (f.b : K) :=
    BinaryQuadraticForm.idealGenerator_reflected_sub_idealGenerator
  let α₀ : K := cubicAlpha f D v
  let α₁ : K := v.c • A + v.b • wg
  let α₂ : K := v.d • A + v.c • wg
  let α₃ : K := v.d • wg' - (v.c * f.c : ℤ) • (1 : K)
  have hα₀_mul : α₀ * wg' = A * α₁ := by
    have hsc : (f.a : K) * (v.c : K) = (f.b : K) * (v.b : K) - (f.c : K) * (v.a : K) := by
      exact_mod_cast hsyz_c
    simp only [α₀, cubicAlpha_def, α₁, A, wg, zsmul_eq_mul]
    linear_combination (v.b : K) * (f.a : K) * hdiff + (v.a : K) * hprod - (f.a : K) * hsc
  have hα₁_mul : α₁ * wg' = A * α₂ := by
    have hsd : (f.a : K) * (v.d : K) = (f.b : K) * (v.c : K) - (f.c : K) * (v.b : K) := by
      exact_mod_cast hsyz_d
    simp only [α₁, α₂, A, zsmul_eq_mul]
    linear_combination (v.c : K) * (f.a : K) * hdiff + (v.b : K) * hprod - (f.a : K) * hsd
  have hα₂_mul : α₂ * wg' = A * α₃ := by
    simp only [α₂, α₃, A, zsmul_eq_mul, Int.cast_mul, mul_one]
    linear_combination (v.c : K) * hprod
  have hmemO : ∀ z : K, z ∈ I → z ∈ O := fun z hz ↦ mem_order_of_mem_fractionalIdeal hf hz
  have hα₀O : α₀ ∈ O := hmemO _ ((BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf _).mpr
    ⟨v.b, v.a, rfl⟩)
  have hα₁O : α₁ ∈ O := hmemO _ ((BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf _).mpr
    ⟨v.c, v.b, rfl⟩)
  have hα₂O : α₂ ∈ O := hmemO _ ((BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf _).mpr
    ⟨v.d, v.c, rfl⟩)
  have hα₃O : α₃ ∈ O := by
    have hwg'O : wg' ∈ O := by
      have := mem_order_of_mem_fractionalIdeal hf'
        (BinaryQuadraticForm.idealGenerator_mem_fractionalIdeal f.reflected D hf')
      simpa [O] using this
    exact O.sub_mem (O.toSubmodule.smul_mem v.d hwg'O)
      (O.toSubmodule.smul_mem (v.c * f.c) O.one_mem)
  have hstep1 : FractionalIdeal.spanSingleton S α₀ * Ibar ≤
      FractionalIdeal.spanSingleton S A *
        (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁) := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton S).mp hx
    obtain ⟨m, n, rfl⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f.reflected D hf' y).mp hy
    have heq : (r • α₀) * (m • A + n • wg') =
        A * ((r * (m : O)) • α₀ + (r * (n : O)) • α₁) := by
      simp only [Subalgebra.smul_def, zsmul_eq_mul, Subalgebra.coe_mul, SubringClass.coe_intCast]
      linear_combination (r : K) * (n : K) * hα₀_mul
    have hle0 : FractionalIdeal.spanSingleton S α₀ ≤
        FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ := le_sup_left
    have hle1 : FractionalIdeal.spanSingleton S α₁ ≤
        FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ := le_sup_right
    have h0 : α₀ ∈ FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ :=
      hle0 (FractionalIdeal.mem_spanSingleton_self S α₀)
    have h1 : α₁ ∈ FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ :=
      hle1 (FractionalIdeal.mem_spanSingleton_self S α₁)
    have hin : (r * (m : O)) • α₀ + (r * (n : O)) • α₁ ∈
        FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
    rw [show (m • (f.reflected.a : K) + n • wg') = m • A + n • wg' by
      simp only [BinaryQuadraticForm.reflected_a, A], heq]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self S A) hin
  have hstep2 : (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁) * Ibar ≤
      FractionalIdeal.spanSingleton S A *
        (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ ⊔
          FractionalIdeal.spanSingleton S α₂) := by
    rw [FractionalIdeal.sup_eq_add, add_mul, ← FractionalIdeal.sup_eq_add, sup_le_iff]
    refine ⟨hstep1.trans (frac_mul_mono hD' le_rfl le_sup_left), ?_⟩
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton S).mp hx
    obtain ⟨m, n, rfl⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f.reflected D hf' y).mp hy
    have heq : (r • α₁) * (m • A + n • wg') =
        A * ((r * (m : O)) • α₁ + (r * (n : O)) • α₂) := by
      simp only [Subalgebra.smul_def, zsmul_eq_mul, Subalgebra.coe_mul, SubringClass.coe_intCast]
      linear_combination (r : K) * (n : K) * hα₁_mul
    have hle1 : FractionalIdeal.spanSingleton S α₁ ≤ FractionalIdeal.spanSingleton S α₀ ⊔
        FractionalIdeal.spanSingleton S α₁ ⊔ FractionalIdeal.spanSingleton S α₂ :=
      le_trans le_sup_right le_sup_left
    have hle2 : FractionalIdeal.spanSingleton S α₂ ≤ FractionalIdeal.spanSingleton S α₀ ⊔
        FractionalIdeal.spanSingleton S α₁ ⊔ FractionalIdeal.spanSingleton S α₂ := le_sup_right
    have h1 := hle1 (FractionalIdeal.mem_spanSingleton_self S α₁)
    have h2 := hle2 (FractionalIdeal.mem_spanSingleton_self S α₂)
    have hin := Submodule.add_mem _ (Submodule.smul_mem _ (r * (m : O)) h1)
      (Submodule.smul_mem _ (r * (n : O)) h2)
    rw [show (m • (f.reflected.a : K) + n • wg') = m • A + n • wg' by
      simp only [BinaryQuadraticForm.reflected_a, A], heq]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self S A) hin
  have hstep3 : (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ ⊔
      FractionalIdeal.spanSingleton S α₂) * Ibar ≤ FractionalIdeal.spanSingleton S A := by
    have hle1 : ∀ z : K, z ∈ O → FractionalIdeal.spanSingleton S z ≤ 1 := fun z hz ↦
      FractionalIdeal.spanSingleton_le_iff_mem.mpr
        ((FractionalIdeal.mem_one_iff S).mpr ⟨⟨z, hz⟩, rfl⟩)
    rw [FractionalIdeal.sup_eq_add, add_mul, ← FractionalIdeal.sup_eq_add, sup_le_iff]
    refine ⟨hstep2.trans ?_, ?_⟩
    · calc FractionalIdeal.spanSingleton S A *
              (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ ⊔
                FractionalIdeal.spanSingleton S α₂)
          ≤ FractionalIdeal.spanSingleton S A * 1 :=
            frac_mul_mono hD' le_rfl
              (sup_le (sup_le (hle1 α₀ hα₀O) (hle1 α₁ hα₁O)) (hle1 α₂ hα₂O))
        _ = FractionalIdeal.spanSingleton S A := mul_one _
    · rw [FractionalIdeal.mul_le]
      intro x hx y hy
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton S).mp hx
      obtain ⟨m, n, rfl⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f.reflected D hf' y).mp hy
      have heq : (r • α₂) * (m • A + n • wg') =
          (r * (m : O) * ⟨α₂, hα₂O⟩ + r * (n : O) * ⟨α₃, hα₃O⟩) • A := by
        simp only [Subalgebra.smul_def, zsmul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
          SubringClass.coe_intCast]
        linear_combination (r : K) * (n : K) * hα₂_mul
      rw [show (m • (f.reflected.a : K) + n • wg') = m • A + n • wg' by
        simp only [BinaryQuadraticForm.reflected_a, A], heq]
      exact (FractionalIdeal.mem_spanSingleton S).mpr ⟨_, rfl⟩
  calc FractionalIdeal.spanSingleton S α₀ * Ibar ^ 3
      = ((FractionalIdeal.spanSingleton S α₀ * Ibar) * Ibar) * Ibar := by
        rw [pow_succ, pow_succ, pow_one]; simp only [mul_assoc]
    _ ≤ ((FractionalIdeal.spanSingleton S A *
            (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁)) *
          Ibar) * Ibar :=
        frac_mul_mono hD' (frac_mul_mono hD' hstep1 le_rfl) le_rfl
    _ = FractionalIdeal.spanSingleton S A *
          (((FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁) * Ibar) *
            Ibar) := by simp only [mul_assoc]
    _ ≤ FractionalIdeal.spanSingleton S A *
          ((FractionalIdeal.spanSingleton S A *
            (FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ ⊔
              FractionalIdeal.spanSingleton S α₂)) * Ibar) :=
        frac_mul_mono hD' le_rfl (frac_mul_mono hD' hstep2 le_rfl)
    _ = FractionalIdeal.spanSingleton S A * FractionalIdeal.spanSingleton S A *
          ((FractionalIdeal.spanSingleton S α₀ ⊔ FractionalIdeal.spanSingleton S α₁ ⊔
            FractionalIdeal.spanSingleton S α₂) * Ibar) := by simp only [mul_assoc]
    _ ≤ FractionalIdeal.spanSingleton S A * FractionalIdeal.spanSingleton S A *
          FractionalIdeal.spanSingleton S A :=
        frac_mul_mono hD' le_rfl hstep3
    _ = FractionalIdeal.spanSingleton S (A ^ 3) := by
        rw [pow_succ, pow_succ, pow_one, map_mul, map_mul]

/-- Key ideal inclusion: if `v.hessianForm = g • f` (`g ≠ 0`) with `f` primitive of discriminant
`D`, then `spanSingleton _ (cubicAlpha f D v) ≤ (f.fractionalIdeal D hf) ^ 3`. -/
theorem spanSingleton_cubicAlpha_le_cube {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) {v : SymCubic ℤ} {g : ℤ} (hg : g ≠ 0) (hQ : v.hessianForm = g • f) :
    FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D
        (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra) (cubicAlpha f D v) ≤
      (f.fractionalIdeal D hf) ^ 3 := by
  let hD' := hf ▸ f.discrim_emod_four_eq_zero_or_one
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD').toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hf' : f.reflected.discrim = D := f.discrim_reflected.trans hf
  let I := f.fractionalIdeal D hf
  let Ibar := f.reflected.fractionalIdeal D hf'
  let A : K := (f.a : K)
  let α₀ : K := cubicAlpha f D v
  have hcube_le : FractionalIdeal.spanSingleton S α₀ * Ibar ^ 3 ≤
      FractionalIdeal.spanSingleton S (A ^ 3) :=
    spanSingleton_cubicAlpha_mul_cube_le hf hg hQ
  have hIIbar : Ibar * I = FractionalIdeal.spanSingleton S A :=
    BinaryQuadraticForm.fractionalIdeal_reflected_mul hf hprim
  have haK : A ≠ 0 := by
    intro hA0
    dsimp only [A] at hA0
    have hfa0 : f.a = 0 := by exact_mod_cast hA0
    have hsq : IsSquare D :=
      ⟨f.b, by rw [← hf, BinaryQuadraticForm.discrim_def, discrim, hfa0]; ring⟩
    exact (Fact.out : ¬ IsSquare D) hsq
  have hA3_inv :
      FractionalIdeal.spanSingleton S (A ^ 3) *
        FractionalIdeal.spanSingleton S ((A ^ 3)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 3 haK), map_one]
  have hIbarI3 : Ibar ^ 3 * I ^ 3 = FractionalIdeal.spanSingleton S (A ^ 3) := by
    rw [← mul_pow, hIIbar, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one, map_mul,
      map_mul]
  have hmul := frac_mul_mono hD' hcube_le
    (le_rfl (a := I ^ 3 * FractionalIdeal.spanSingleton S ((A ^ 3)⁻¹)))
  have hL : FractionalIdeal.spanSingleton S α₀ * Ibar ^ 3 *
      (I ^ 3 * FractionalIdeal.spanSingleton S ((A ^ 3)⁻¹)) =
      FractionalIdeal.spanSingleton S α₀ := by
    rw [mul_assoc, ← mul_assoc (Ibar ^ 3), hIbarI3, hA3_inv, mul_one]
  have hR : FractionalIdeal.spanSingleton S (A ^ 3) *
      (I ^ 3 * FractionalIdeal.spanSingleton S ((A ^ 3)⁻¹)) = I ^ 3 := by
    rw [mul_left_comm, hA3_inv, mul_one]
  rw [hL, hR] at hmul
  exact hmul

/-- For `g = 1` (`v.hessianForm = f`),
`spanSingleton _ (cubicAlpha f D v) = (f.fractionalIdeal D hf) ^ 3`. -/
private theorem spanSingleton_cubicAlpha_eq_cube {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D)
    (hprim : f.IsPrimitive) {v : SymCubic ℤ} (hQ : v.hessianForm = f) :
    FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D
        (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra) (cubicAlpha f D v) =
      (f.fractionalIdeal D hf) ^ 3 := by
  let hD' := hf ▸ f.discrim_emod_four_eq_zero_or_one
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD').toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hf' : f.reflected.discrim = D := f.discrim_reflected.trans hf
  have hprim' : f.reflected.IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_reflected,
      ← BinaryQuadraticForm.isPrimitive_iff]
    exact hprim
  have hQ1 : v.hessianForm = (1 : ℤ) • f := by simpa using hQ
  have hQ1' : v.reflect.hessianForm = (1 : ℤ) • f.reflected := by
    rw [hessianForm_reflect, hQ, one_smul]
  have hle1 := spanSingleton_cubicAlpha_le_cube hf hprim one_ne_zero hQ1
  have hle2 : FractionalIdeal.spanSingleton S (star (cubicAlpha f D v)) ≤
      (f.reflected.fractionalIdeal D hf') ^ 3 := by
    rw [star_cubicAlpha]
    exact spanSingleton_cubicAlpha_le_cube hf' hprim' one_ne_zero hQ1'
  have hnorm : cubicAlpha f D v * star (cubicAlpha f D v) = ((f.a : K) ^ 3) := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      norm_cubicAlpha hf one_ne_zero hQ1]
    simp only [Int.cast_one, one_mul, map_pow, map_intCast]
  have hprod_eq : FractionalIdeal.spanSingleton S ((f.a : K) ^ 3) =
      (f.fractionalIdeal D hf) ^ 3 * (f.reflected.fractionalIdeal D hf') ^ 3 := by
    calc FractionalIdeal.spanSingleton S ((f.a : K) ^ 3)
        = (FractionalIdeal.spanSingleton S (f.a : K)) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, map_mul]
      _ = (f.reflected.fractionalIdeal D hf' * f.fractionalIdeal D hf) ^ 3 := by
          rw [BinaryQuadraticForm.fractionalIdeal_reflected_mul hf hprim]
      _ = (f.fractionalIdeal D hf) ^ 3 * (f.reflected.fractionalIdeal D hf') ^ 3 := by ring
  have hge : (f.fractionalIdeal D hf) ^ 3 * (f.reflected.fractionalIdeal D hf') ^ 3 ≤
      FractionalIdeal.spanSingleton S (cubicAlpha f D v) *
        (f.reflected.fractionalIdeal D hf') ^ 3 := by
    calc (f.fractionalIdeal D hf) ^ 3 * (f.reflected.fractionalIdeal D hf') ^ 3
        = FractionalIdeal.spanSingleton S (cubicAlpha f D v * star (cubicAlpha f D v)) := by
          rw [hnorm, hprod_eq]
      _ = FractionalIdeal.spanSingleton S (cubicAlpha f D v) *
            FractionalIdeal.spanSingleton S (star (cubicAlpha f D v)) := by
          rw [map_mul]
      _ ≤ FractionalIdeal.spanSingleton S (cubicAlpha f D v) *
            (f.reflected.fractionalIdeal D hf') ^ 3 :=
          frac_mul_mono hD' le_rfl hle2
  let U := (f.reflected.invertibleFractionalIdeal D hf' hprim') ^ 3
  have hUval : (U : FractionalIdeal S K) = (f.reflected.fractionalIdeal D hf') ^ 3 := by
    simp [U, BinaryQuadraticForm.coe_invertibleFractionalIdeal]
  rw [← hUval] at hge
  have hcancel := frac_mul_mono hD' hge (le_rfl (a := (↑U⁻¹ : FractionalIdeal S K)))
  have hUU : (U : FractionalIdeal S K) * (↑U⁻¹ : FractionalIdeal S K) = 1 := by
    exact_mod_cast Units.mul_inv U
  rw [mul_assoc, mul_assoc, hUU, mul_one, mul_one] at hcancel
  exact le_antisymm hle1 hcancel

omit [Fact (¬ IsSquare D)] in
/-- Uniqueness of `v` from `(f, cubicAlpha f D v)` when `f.a ≠ 0` and `v.hessianForm = g • f`. -/
theorem symCubic_eq_of_cubicAlpha_eq {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0)
    {v₁ v₂ : SymCubic ℤ} {g₁ g₂ : ℤ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hQ₁ : v₁.hessianForm = g₁ • f) (hQ₂ : v₂.hessianForm = g₂ • f)
    (hα : cubicAlpha f D v₁ = cubicAlpha f D v₂) : v₁ = v₂ := by
  have him := congrArg QuadraticAlgebra.im hα
  have hre := congrArg QuadraticAlgebra.re hα
  simp only [cubicAlpha_def, zsmul_eq_mul, im_add, im_mul, im_intCast, re_intCast,
    BinaryQuadraticForm.idealGenerator_im, BinaryQuadraticForm.idealGenerator_re,
    re_add, re_mul, mul_zero, zero_mul, add_zero, zero_add] at him hre
  have hva : v₁.a = v₂.a := by exact_mod_cast (by linarith : (v₁.a : ℚ) = (v₂.a : ℚ))
  rw [hva] at hre
  have hvb : v₁.b = v₂.b := by
    have haQ : (f.a : ℚ) ≠ 0 := by exact_mod_cast ha
    exact_mod_cast mul_right_cancel₀ haQ (by linarith : (v₁.b : ℚ) * f.a = (v₂.b : ℚ) * f.a)
  obtain ⟨hc1, hd1⟩ := syzygies_of_hessianForm_eq_smul hg₁ hQ₁
  obtain ⟨hc2, hd2⟩ := syzygies_of_hessianForm_eq_smul hg₂ hQ₂
  have hvc : v₁.c = v₂.c := mul_left_cancel₀ ha (by rw [hc1, hc2, hva, hvb])
  have hvd : v₁.d = v₂.d := mul_left_cancel₀ ha (by rw [hd1, hd2, hvb, hvc])
  exact SymCubic.ext hva hvb hvc hvd

/-- Helper: if `(A³) ⊆ (g A³)` as fractional ideals of `O_D` with `A ≠ 0` and `0 < g`, then
`g = 1`. -/
private theorem eq_one_of_spanSingleton_le_mul_int {g : ℤ} (hgpos : 0 < g)
    {x : QuadraticAlgebra ℚ (D : ℚ) 0} (hx : x ≠ 0)
    (hle : FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) x ≤
      FractionalIdeal.spanSingleton
        (nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra) ((g : _) * x)) :
    g = 1 := by
  let S := nonZeroDivisors (QuadraticOrder.numberFieldOrder D hD).toSubalgebra
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hx_mem : x ∈ FractionalIdeal.spanSingleton S ((g : K) * x) :=
    hle (FractionalIdeal.mem_spanSingleton_self S x)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton S).mp hx_mem
  have hrgx : (r : K) * (g : K) * x = 1 * x := by
    have hr' : (r : K) * ((g : K) * x) = x := hr
    rw [mul_assoc, one_mul]
    exact hr'
  have hrg : (r : K) * (g : K) = 1 := mul_right_cancel₀ hx hrgx
  have hgK : (g : K) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hr_eq : (r : K) = (((g : ℚ)⁻¹ : ℚ) : K) := by
    apply mul_right_cancel₀ hgK
    rw [hrg, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel₀ hgK]
  obtain ⟨m, hm⟩ := exists_int_of_rat_mem_order hD (hr_eq ▸ r.2)
  have hmg : m * g = 1 := by
    have : (m : ℚ) * (g : ℚ) = 1 := by rw [hm, inv_mul_cancel₀ (by exact_mod_cast hgpos.ne')]
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm m g ▸ hmg) with h | h <;> omega

/-- Converse of the ideal bijection for `D < 0`: if `f` is primitive of discriminant `D < 0` with
`0 < f.a` and `(f.fractionalIdeal D hf) ^ 3 = spanSingleton _ α`, then there exists `v : SymCubic ℤ`
with `v.hessianForm = f` and `cubicAlpha f D v = α`. -/
private theorem exists_symCubic_of_cube_eq_spanSingleton (hneg : D < 0)
    {f : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hprim : f.IsPrimitive) (ha : 0 < f.a)
    {α : QuadraticAlgebra ℚ (D : ℚ) 0} (hαne : α ≠ 0)
    (hI3 : (f.fractionalIdeal D hf) ^ 3 = FractionalIdeal.spanSingleton
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder D
        (hf ▸ f.discrim_emod_four_eq_zero_or_one)).toSubalgebra) α) :
    ∃ v : SymCubic ℤ, v.hessianForm = f ∧ cubicAlpha f D v = α := by
  let hD' := hf ▸ f.discrim_emod_four_eq_zero_or_one
  let O := (QuadraticOrder.numberFieldOrder D hD').toSubalgebra
  let S := nonZeroDivisors O
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hf' : f.reflected.discrim = D := f.discrim_reflected.trans hf
  let I := f.fractionalIdeal D hf
  let Ibar := f.reflected.fractionalIdeal D hf'
  let wg := f.idealGenerator D
  let wg' := f.reflected.idealGenerator D
  let A : K := (f.a : K)
  have haK : A ≠ 0 := by dsimp [A]; exact_mod_cast ha.ne'
  have hIle1 : I ≤ 1 := f.fractionalIdeal_le_one D hf
  have hI3_le_I : I ^ 3 ≤ I := by
    calc I ^ 3 = I * I * I := by ring
      _ ≤ 1 * 1 * I := frac_mul_mono hD' (frac_mul_mono hD' hIle1 hIle1) le_rfl
      _ = I := by simp
  have hα_mem_I : α ∈ I := hI3_le_I (hI3 ▸ FractionalIdeal.mem_spanSingleton_self S α)
  obtain ⟨b, a, hα_eq⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf α).mp hα_mem_I
  have hIIbar : Ibar * I = FractionalIdeal.spanSingleton S A :=
    BinaryQuadraticForm.fractionalIdeal_reflected_mul hf hprim
  have hprod : wg' * wg = -(A * (f.c : K)) :=
    BinaryQuadraticForm.idealGenerator_reflected_mul_idealGenerator hf
  have hdiff : wg' - wg = (f.b : K) :=
    BinaryQuadraticForm.idealGenerator_reflected_sub_idealGenerator
  have hwg'_mem : wg' ∈ Ibar :=
    BinaryQuadraticForm.idealGenerator_mem_fractionalIdeal f.reflected D hf'
  have hαwg'_mem : α * wg' ∈ I * FractionalIdeal.spanSingleton S A := by
    have h1 : α * wg' ∈ I ^ 3 * Ibar :=
      FractionalIdeal.mul_mem_mul (hI3 ▸ FractionalIdeal.mem_spanSingleton_self S α) hwg'_mem
    have h2 : I ^ 3 * Ibar ≤ I * FractionalIdeal.spanSingleton S A := by
      calc I ^ 3 * Ibar = I * I * (Ibar * I) := by ring
        _ = I * I * FractionalIdeal.spanSingleton S A := by rw [hIIbar]
        _ ≤ I * 1 * FractionalIdeal.spanSingleton S A :=
          frac_mul_mono hD' (frac_mul_mono hD' le_rfl hIle1) le_rfl
        _ = I * FractionalIdeal.spanSingleton S A := by rw [mul_one]
    exact h2 h1
  have hdivA_mem : ∀ z : K, z ∈ I * FractionalIdeal.spanSingleton S A → z / A ∈ I := by
    intro z hz
    have hmul :
        FractionalIdeal.spanSingleton S (A⁻¹) * (I * FractionalIdeal.spanSingleton S A) = I := by
      calc FractionalIdeal.spanSingleton S (A⁻¹) * (I * FractionalIdeal.spanSingleton S A)
          = I * (FractionalIdeal.spanSingleton S (A⁻¹) *
              FractionalIdeal.spanSingleton S A) := by ring
        _ = I * FractionalIdeal.spanSingleton S (A⁻¹ * A) := by
          rw [← map_mul]
        _ = I * 1 := by rw [inv_mul_cancel₀ haK, map_one]
        _ = I := mul_one I
    rw [div_eq_mul_inv, mul_comm, ← hmul]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self S A⁻¹) hz
  have h1_mem : (α * wg') / A ∈ I := hdivA_mem _ hαwg'_mem
  obtain ⟨c, n1, hcn1⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf _).mp h1_mem
  have hαwg'_calc : α * wg' = A * ((f.b * b - f.c * a : ℤ) • (1 : K) + b • wg) := by
    rw [← hα_eq]
    simp only [A, wg, zsmul_eq_mul, Int.cast_sub, Int.cast_mul, mul_one]
    linear_combination (b : K) * (f.a : K) * hdiff + (a : K) * hprod
  have hcn1_eq : c • A + n1 • wg = (f.b * b - f.c * a : ℤ) • (1 : K) + b • wg := by
    rw [hcn1, hαwg'_calc, mul_div_cancel_left₀ _ haK]
  have hsyz_c : f.a * c = f.b * b - f.c * a := by
    have him := congrArg QuadraticAlgebra.im hcn1_eq
    have hre := congrArg QuadraticAlgebra.re hcn1_eq
    simp only [K, A, wg, zsmul_eq_mul, im_add, im_mul, im_intCast, re_intCast,
      BinaryQuadraticForm.idealGenerator_im, BinaryQuadraticForm.idealGenerator_re,
      re_add, re_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one] at him hre
    have hn1b : n1 = b := by exact_mod_cast (by linarith : (n1 : ℚ) = (b : ℚ))
    rw [hn1b] at hre
    exact_mod_cast (by linarith : (f.a : ℚ) * (c : ℚ) = ((f.b * b - f.c * a : ℤ) : ℚ))
  have hαwg'_clean : α * wg' = A * (c • A + b • wg) := by
    rw [hαwg'_calc]; congr 1
    have hscK : (f.a : K) * (c : K) = ((f.b * b - f.c * a : ℤ) : K) := by exact_mod_cast hsyz_c
    simp only [A, zsmul_eq_mul, mul_one]; linear_combination -hscK
  have hαwg'2_mem : (α * wg') * wg' ∈ I * FractionalIdeal.spanSingleton S (A ^ 2) := by
    have h1 : α * wg' * wg' ∈ I ^ 3 * Ibar ^ 2 := by
      rw [mul_assoc, sq]
      exact FractionalIdeal.mul_mem_mul (hI3 ▸ FractionalIdeal.mem_spanSingleton_self S α)
        (FractionalIdeal.mul_mem_mul hwg'_mem hwg'_mem)
    have h2 : I ^ 3 * Ibar ^ 2 = I * FractionalIdeal.spanSingleton S (A ^ 2) := by
      calc I ^ 3 * Ibar ^ 2 = I * (Ibar * I) ^ 2 := by ring
        _ = I * (FractionalIdeal.spanSingleton S A) ^ 2 := by rw [hIIbar]
        _ = I * FractionalIdeal.spanSingleton S (A ^ 2) := by
          rw [sq, sq, ← map_mul]
    rwa [← h2]
  have hdivA2_mem : ((α * wg') * wg') / A ^ 2 ∈ I := by
    have ha2K : A ^ 2 ≠ 0 := pow_ne_zero 2 haK
    have hmul : FractionalIdeal.spanSingleton S ((A ^ 2)⁻¹) *
        (I * FractionalIdeal.spanSingleton S (A ^ 2)) = I := by
      calc FractionalIdeal.spanSingleton S ((A ^ 2)⁻¹) *
              (I * FractionalIdeal.spanSingleton S (A ^ 2))
          = I * (FractionalIdeal.spanSingleton S ((A ^ 2)⁻¹) *
              FractionalIdeal.spanSingleton S (A ^ 2)) := by ring
        _ = I * FractionalIdeal.spanSingleton S ((A ^ 2)⁻¹ * A ^ 2) := by
          rw [← map_mul]
        _ = I * 1 := by rw [inv_mul_cancel₀ ha2K, map_one]
        _ = I := mul_one I
    rw [div_eq_mul_inv, mul_comm, ← hmul]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self S (A ^ 2)⁻¹)
      hαwg'2_mem
  obtain ⟨d, n2, hdn2⟩ := (BinaryQuadraticForm.mem_fractionalIdeal_iff f D hf _).mp hdivA2_mem
  have hαwg'2_calc : (α * wg') * wg' = A ^ 2 * ((f.b * c - f.c * b : ℤ) • (1 : K) + c • wg) := by
    rw [hαwg'_clean]
    simp only [A, wg, zsmul_eq_mul, Int.cast_sub, Int.cast_mul, mul_one]
    linear_combination (f.a : K) * (c : K) * (f.a : K) * hdiff + (f.a : K) * (b : K) * hprod
  have hdn2_eq : d • A + n2 • wg = (f.b * c - f.c * b : ℤ) • (1 : K) + c • wg := by
    rw [hdn2, hαwg'2_calc, mul_div_cancel_left₀ _ (pow_ne_zero 2 haK)]
  have hsyz_d : f.a * d = f.b * c - f.c * b := by
    have him := congrArg QuadraticAlgebra.im hdn2_eq
    have hre := congrArg QuadraticAlgebra.re hdn2_eq
    simp only [K, A, wg, zsmul_eq_mul, im_add, im_mul, im_intCast, re_intCast,
      BinaryQuadraticForm.idealGenerator_im, BinaryQuadraticForm.idealGenerator_re,
      re_add, re_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one] at him hre
    have hn2c : n2 = c := by exact_mod_cast (by linarith : (n2 : ℚ) = (c : ℚ))
    rw [hn2c] at hre
    exact_mod_cast (by linarith : (f.a : ℚ) * (d : ℚ) = ((f.b * c - f.c * b : ℤ) : ℚ))
  let v : SymCubic ℤ := ⟨a, b, c, d⟩
  have hB_rel : f.a * (b * c - a * d) = f.b * (b ^ 2 - a * c) := by
    linear_combination b * hsyz_c - a * hsyz_d
  have hC_rel : f.a * (c ^ 2 - b * d) = f.c * (b ^ 2 - a * c) := by
    linear_combination c * hsyz_c - b * hsyz_d
  obtain ⟨u, w, t, huwt⟩ := hprim.exists_linearCombination_eq_one
  let g : ℤ := u * (b ^ 2 - a * c) + w * (b * c - a * d) + t * (c ^ 2 - b * d)
  have hgA : f.a * g = b ^ 2 - a * c := by
    dsimp [g]; linear_combination (b ^ 2 - a * c) * huwt + w * hB_rel + t * hC_rel
  have hgB : f.b * g = b * c - a * d := mul_left_cancel₀ ha.ne' (by
    linear_combination f.b * hgA - hB_rel)
  have hgC : f.c * g = c ^ 2 - b * d := mul_left_cancel₀ ha.ne' (by
    linear_combination f.c * hgA - hC_rel)
  have hQv : v.hessianForm = g • f := by
    ext <;> simp only [v, hessianForm_a, hessianForm_b, hessianForm_c,
      BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b', BinaryQuadraticForm.smul_c',
      smul_eq_mul] <;> linarith
  have hα_def : cubicAlpha f D v = α := hα_eq
  have hnorm_pos : 0 < QuadraticAlgebra.norm α := by
    have hne : QuadraticAlgebra.norm α ≠ 0 := by
      intro h0
      have hmul0 : α * star α = 0 := by
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h0, map_zero]
      rcases mul_eq_zero.mp hmul0 with h | h
      · exact hαne h
      · exact hαne (by simpa using congrArg star h)
    refine lt_of_le_of_ne ?_ hne.symm
    rw [QuadraticAlgebra.norm_def]
    have hnegQ : (D : ℚ) < 0 := by exact_mod_cast hneg
    nlinarith [sq_nonneg α.re, sq_nonneg α.im]
  have hgne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_smul] at hQv
    have ha0 : b ^ 2 - a * c = 0 := by
      simpa [v, hessianForm_a] using congrArg BinaryQuadraticForm.a hQv
    have hnorm0 : QuadraticAlgebra.norm α = 0 := by
      rw [← hα_def, cubicAlpha_def, BinaryQuadraticForm.norm_idealGenerators f D hf b a,
        BinaryQuadraticForm.eval_def]
      have h0 : f.a * b ^ 2 + f.b * b * (-a) + f.c * (-a) ^ 2 = 0 := by
        linear_combination f.a * ha0 + a * hsyz_c
      have h0Q : (f.a : ℚ) * (b : ℚ) ^ 2 + (f.b : ℚ) * (b : ℚ) * (-(a : ℚ)) +
          (f.c : ℚ) * (-(a : ℚ)) ^ 2 = 0 := by exact_mod_cast h0
      push_cast; linear_combination (f.a : ℚ) * h0Q
    linarith
  have hnorm_eq : QuadraticAlgebra.norm α = (g : ℚ) * (f.a : ℚ) ^ 3 :=
    hα_def ▸ norm_cubicAlpha hf hgne hQv
  have hgpos : 0 < g := by
    have hA3 : (0 : ℚ) < (f.a : ℚ) ^ 3 := by positivity
    have : (0 : ℚ) < (g : ℚ) := by nlinarith
    exact_mod_cast this
  have hIbar3_le : Ibar ^ 3 ≤ FractionalIdeal.spanSingleton S (star α) := by
    intro y hy
    have hsy : star y ∈ I ^ 3 :=
      star_mem_pow_of_star_mem hD' (fun z hz ↦ star_mem_fractionalIdeal_of_reflected hf hz) 3 hy
    rw [hI3] at hsy
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton S).mp hsy
    refine (FractionalIdeal.mem_spanSingleton S).mpr
      ⟨⟨star (r : K), star_mem_numberFieldOrder hD' r.2⟩, ?_⟩
    have hr' : (r : K) * α = star y := hr
    have hst := congrArg star hr'
    rw [star_mul', star_star] at hst
    change (star (r : K)) * star α = y
    exact hst
  have hspan_g : FractionalIdeal.spanSingleton S (A ^ 3) ≤
      FractionalIdeal.spanSingleton S ((g : K) * A ^ 3) := by
    calc FractionalIdeal.spanSingleton S (A ^ 3)
        = (FractionalIdeal.spanSingleton S A) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, map_mul]
      _ = (Ibar * I) ^ 3 := by rw [hIIbar]
      _ = I ^ 3 * Ibar ^ 3 := by ring
      _ ≤ FractionalIdeal.spanSingleton S α * FractionalIdeal.spanSingleton S (star α) := by
          rw [hI3]; exact frac_mul_mono hD' le_rfl hIbar3_le
      _ = FractionalIdeal.spanSingleton S (α * star α) := by
          rw [← map_mul]
      _ = FractionalIdeal.spanSingleton S ((g : K) * A ^ 3) := by
          congr 1
          rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm_eq]
          simp only [A, map_mul, map_pow, map_intCast]
  have hg1 : g = 1 := eq_one_of_spanSingleton_le_mul_int hD' hgpos (pow_ne_zero 3 haK) hspan_g
  exact ⟨v, by simpa [hg1] using hQv, hα_def⟩

end IdealAlgebra

/-! ### Part 4: Exact `3`-Torsion Bijection for Imaginary Quadratic Orders (`D > 4`) -/

section ThreeTorsionBijection

/-- Helper: `¬ IsSquare (-D : ℤ)` for `D : ℕ` with `0 < D`. -/
theorem not_isSquare_neg_natCast {D : ℕ} (hD : 0 < D) : ¬ IsSquare (-(D : ℤ)) := by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

/-- Exact `3`-torsion bijection for ANY imaginary quadratic order `O_{-D}` with `D > 4` and
`(-D : ℤ) % 4 ∈ {0, 1}`:
`#{v : SymCubic ℤ | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms D} = |Pic(O_{-D})[3]|`. -/
theorem card_symCubic_lexPos_eq_picThreeTorsion {D : ℕ} (hD4 : 4 < D)
    (hD : (-(D : ℤ)) % 4 = 0 ∨ (-(D : ℤ)) % 4 = 1) :
    let _ : NeZero D := ⟨by omega⟩
    let _ : Fact (¬ IsSquare (-(D : ℤ))) := ⟨not_isSquare_neg_natCast (by omega)⟩
    ({v : SymCubic ℤ | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms D}).Finite ∧
    ({v : SymCubic ℤ | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms D}).ncard =
      Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(D : ℤ)) hD) // c ^ 3 = 1} := by
  let _ : NeZero D := ⟨by omega⟩
  let _ : Fact (¬ IsSquare (-(D : ℤ))) := ⟨not_isSquare_neg_natCast (by omega)⟩
  let O := QuadraticOrder.numberFieldOrder (-(D : ℤ)) hD
  let K := QuadraticAlgebra ℚ ((-(D : ℤ) : ℤ) : ℚ) 0
  let S := nonZeroDivisors O.toSubalgebra
  let T : Set (SymCubic ℤ) := {v | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms D}
  let P3 := {c : Pic O // c ^ 3 = 1}
  have hmap_mem : ∀ v : T,
      (BinaryQuadraticForm.picClass (-(D : ℤ)) hD
        ⟨v.1.hessianForm, inf_le_right (a := BinaryQuadraticForm.posDef D)
          (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
            v.2.2)⟩) ^ 3 = 1 := by
    rintro ⟨v, _, hvmem⟩
    obtain ⟨hdisc, _, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hvmem
    rw [BinaryQuadraticForm.picClass_def, ← map_pow, ClassGroup.mk_eq_one_iff_exists]
    have hspan := spanSingleton_cubicAlpha_eq_cube hdisc hprim (v := v) rfl
    have hαne : cubicAlpha v.hessianForm (-(D : ℤ)) v ≠ 0 := by
      intro h0
      have hnorm0 := congrArg QuadraticAlgebra.norm h0
      rw [norm_cubicAlpha hdisc one_ne_zero (one_smul ℤ _).symm,
        QuadraticAlgebra.norm_zero] at hnorm0
      have hApos := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D).mp
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hvmem)).2.1
      have : (v.hessianForm.a : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hApos.ne')
      simp only [Int.cast_one, one_mul] at hnorm0
      exact this hnorm0
    refine ⟨Units.mk0 (cubicAlpha v.hessianForm (-(D : ℤ)) v) hαne, ?_⟩
    apply Units.ext
    rw [coe_toPrincipalIdeal, Units.val_pow_eq_pow_val,
      BinaryQuadraticForm.coe_invertibleFractionalIdeal, Units.val_mk0]
    exact hspan
  let Φ : T → P3 := fun v ↦
    ⟨BinaryQuadraticForm.picClass (-(D : ℤ)) hD
      ⟨v.1.hessianForm, inf_le_right (a := BinaryQuadraticForm.posDef D)
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          v.2.2)⟩, hmap_mem v⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨v₁, hlex₁, hmem₁⟩ ⟨v₂, hlex₂, hmem₂⟩ heq
      have hpic : BinaryQuadraticForm.picClass (-(D : ℤ)) hD
          ⟨v₁.hessianForm, inf_le_right (a := BinaryQuadraticForm.posDef D)
            (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
              hmem₁)⟩ =
          BinaryQuadraticForm.picClass (-(D : ℤ)) hD
          ⟨v₂.hessianForm, inf_le_right (a := BinaryQuadraticForm.posDef D)
            (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
              hmem₂)⟩ :=
        congrArg Subtype.val heq
      have hQeq : v₁.hessianForm = v₂.hessianForm := congrArg Subtype.val
        ((BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D hD).1
          (a₁ := ⟨v₁.hessianForm, hmem₁⟩) (a₂ := ⟨v₂.hessianForm, hmem₂⟩) hpic)
      obtain ⟨hdisc₁, _, hprim₁⟩ := (mem_primitiveReducedForms (by omega)).mp hmem₁
      have hApos₁ := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D).mp
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hmem₁)).2.1
      have hspan₁ := spanSingleton_cubicAlpha_eq_cube hdisc₁ hprim₁ (v := v₁) rfl
      have hspan₂ := spanSingleton_cubicAlpha_eq_cube hdisc₁ hprim₁ (v := v₂) hQeq.symm
      have hspan_eq : FractionalIdeal.spanSingleton S (cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁) =
          FractionalIdeal.spanSingleton S (cubicAlpha v₁.hessianForm (-(D : ℤ)) v₂) :=
        hspan₁.trans hspan₂.symm
      have hα₁ne : cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁ ≠ 0 := by
        intro h0; have := congrArg QuadraticAlgebra.norm h0
        rw [norm_cubicAlpha hdisc₁ one_ne_zero (one_smul ℤ _).symm, QuadraticAlgebra.norm_zero,
          Int.cast_one, one_mul] at this
        exact pow_ne_zero 3 (by exact_mod_cast hApos₁.ne') this
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton S).mp
        (hspan_eq ▸ FractionalIdeal.mem_spanSingleton_self S _)
      obtain ⟨s, hs⟩ := (FractionalIdeal.mem_spanSingleton S).mp
        (hspan_eq.symm ▸ FractionalIdeal.mem_spanSingleton_self S _)
      have h1 : (r : K) * cubicAlpha v₁.hessianForm (-(D : ℤ)) v₂ =
          cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁ := hr
      have h2 : (s : K) * cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁ =
          cubicAlpha v₁.hessianForm (-(D : ℤ)) v₂ := hs
      have hrs_val : (r : K) * (s : K) = 1 := by
        apply mul_right_cancel₀ hα₁ne
        rw [mul_assoc, h2, h1, one_mul]
      have hr_mem : (r : K) ∈ QuadraticOrder.toSubalgebra (-(D : ℤ)) hD := by
        let x : K := r.1
        have hx : x ∈ O.toSubalgebra := r.2
        rwa [QuadraticOrder.numberFieldOrder_toSubalgebra] at hx
      have hs_mem : (s : K) ∈ QuadraticOrder.toSubalgebra (-(D : ℤ)) hD := by
        let x : K := s.1
        have hx : x ∈ O.toSubalgebra := s.2
        rwa [QuadraticOrder.numberFieldOrder_toSubalgebra] at hx
      let u : (QuadraticOrder.toSubalgebra (-(D : ℤ)) hD)ˣ :=
        ⟨⟨r.1, hr_mem⟩, ⟨s.1, hs_mem⟩,
         Subtype.ext hrs_val, Subtype.ext (by rw [mul_comm]; exact hrs_val)⟩
      rcases QuadraticOrder.units_eq_one_or_neg_one_of_neg (-(D : ℤ)) hD
          (by omega) (by omega) (by omega) u with hu | hu
      · have hr1 : (r : K) = 1 := by
          have := congrArg (fun x : (QuadraticOrder.toSubalgebra (-(D : ℤ)) hD)ˣ ↦ (x.1 : K)) hu
          simpa [u] using this
        have hαeq : cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁ =
            cubicAlpha v₁.hessianForm (-(D : ℤ)) v₂ := by
          rw [hr1, one_mul] at h1; exact h1.symm
        exact Subtype.ext (symCubic_eq_of_cubicAlpha_eq hApos₁.ne' one_ne_zero one_ne_zero
          (one_smul ℤ _).symm (by rw [one_smul, hQeq]) hαeq)
      · have hr1 : (r : K) = -1 := by
          have := congrArg (fun x : (QuadraticOrder.toSubalgebra (-(D : ℤ)) hD)ˣ ↦ (x.1 : K)) hu
          simpa only [u, Units.val_neg, Units.val_one, NegMemClass.coe_neg,
            OneMemClass.coe_one] using this
        have hαeq : cubicAlpha v₁.hessianForm (-(D : ℤ)) v₁ =
            cubicAlpha v₁.hessianForm (-(D : ℤ)) (-v₂) := by
          rw [hr1, neg_one_mul] at h1
          rw [← h1, cubicAlpha_def, cubicAlpha_def, neg_a, neg_b, neg_add, neg_zsmul, neg_zsmul]
        have hv12 : v₁ = -v₂ := symCubic_eq_of_cubicAlpha_eq hApos₁.ne' one_ne_zero one_ne_zero
          (one_smul ℤ _).symm (by rw [hessianForm_neg, one_smul, hQeq]) hαeq
        rw [hv12] at hlex₁
        rcases isLexPos_xor_neg (v := v₂) (hQeq ▸ hApos₁) with ⟨_, hn⟩ | ⟨hn, _⟩
        · exact absurd hlex₁ hn
        · exact absurd hlex₂ hn
    · rintro ⟨c, hc3⟩
      obtain ⟨⟨f, hfmem⟩, hfpic⟩ :=
        (BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D hD).2 c
      obtain ⟨hdisc, _, hprim⟩ := (mem_primitiveReducedForms (by omega)).mp hfmem
      have hApos := ((BinaryQuadraticForm.mem_posDef_inf_primitiveForms D).mp
        (BinaryQuadraticForm.mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms
          hfmem)).2.1
      rw [← hfpic] at hc3
      dsimp only at hc3
      rw [BinaryQuadraticForm.picClass_def, ← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc3
      obtain ⟨α, hαeq⟩ := hc3
      have hI3 :
          (f.fractionalIdeal (-(D : ℤ)) hdisc) ^ 3 = FractionalIdeal.spanSingleton S (α : K) := by
        have := congrArg Units.val hαeq
        rw [Units.val_pow_eq_pow_val, BinaryQuadraticForm.coe_invertibleFractionalIdeal,
          coe_toPrincipalIdeal] at this
        exact this.symm
      obtain ⟨v, hvQ, _⟩ :=
        exists_symCubic_of_cube_eq_spanSingleton (by omega) hdisc hprim hApos α.ne_zero hI3
      rcases isLexPos_xor_neg (v := v) (hvQ ▸ hApos) with ⟨hlex, _⟩ | ⟨_, hlex⟩
      · refine ⟨⟨v, hlex, hvQ.symm ▸ hfmem⟩, Subtype.ext ?_⟩
        simpa [Φ, hvQ] using hfpic
      · refine ⟨⟨-v, hlex, by rw [hessianForm_neg, hvQ]; exact hfmem⟩, Subtype.ext ?_⟩
        simpa [Φ, hessianForm_neg, hvQ] using hfpic
  have hP3_fin : Finite P3 := by
    have hPic_fin : Finite (Pic O) :=
      Finite.of_equiv _ (Equiv.ofBijective _
        (BinaryQuadraticForm.picClass_primitiveReducedForms_bijective D hD))
    exact Subtype.finite
  have hT_fin : T.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv P3 (Equiv.ofBijective Φ hΦ_bij).symm)
  refine ⟨hT_fin, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_eq_of_bijective Φ hΦ_bij

/-- Exact `3`-torsion count for negative fundamental discriminants `-Δ < -4`:
`#{v : SymCubic ℤ | 0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ} = |Cl(ℚ(√(-Δ)))[3]| - 1`. -/
theorem card_symCubic_pos_eq_classGroupThreeTorsion_sub_one {Δ : ℕ} (hΔ4 : 4 < Δ)
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    let _ : NeZero Δ := ⟨by omega⟩
    ({v : SymCubic ℤ | 0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ}).Finite ∧
    ({v : SymCubic ℤ | 0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ}).ncard =
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(Δ : ℤ) : ℤ) : ℚ) 0)) // c ^ 3 = 1} -
        1 := by
  let _ : NeZero Δ := ⟨by omega⟩
  let _ : Fact (¬ IsSquare (-(Δ : ℤ))) := ⟨not_isSquare_neg_natCast (by omega)⟩
  have hΔ : (-(Δ : ℤ)) % 4 = 0 ∨ (-(Δ : ℤ)) % 4 = 1 := hfund.emod_four_eq_zero_or_one
  obtain ⟨hfin_lex, hcard_lex⟩ := card_symCubic_lexPos_eq_picThreeTorsion hΔ4 hΔ
  let Spos : Set (SymCubic ℤ) := {v | 0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ}
  let Szero : Set (SymCubic ℤ) := {v | v.a = 0 ∧ 0 < v.b ∧ v.hessianForm ∈ primitiveReducedForms Δ}
  let Slex : Set (SymCubic ℤ) := {v | isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms Δ}
  have hunion : Slex = Spos ∪ Szero := by
    ext v
    change (isLexPos v ∧ v.hessianForm ∈ primitiveReducedForms Δ) ↔
      (0 < v.a ∧ v.hessianForm ∈ primitiveReducedForms Δ) ∨
        (v.a = 0 ∧ 0 < v.b ∧ v.hessianForm ∈ primitiveReducedForms Δ)
    rw [isLexPos_def]
    tauto
  have hdisj : Disjoint Spos Szero := Set.disjoint_left.mpr fun v h1 h2 ↦ by
    have : 0 < v.a := h1.1; have : v.a = 0 := h2.1; omega
  have hfin_pos : Spos.Finite := hfin_lex.subset fun v hv ↦ ⟨Or.inl hv.1, hv.2⟩
  have hfin_zero : Szero.Finite := hfin_lex.subset fun v hv ↦ ⟨Or.inr ⟨hv.1, hv.2.1⟩, hv.2.2⟩
  obtain ⟨v0, hv0, hv0_uniq⟩ := exists_unique_a_eq_zero_of_isFundamentalDiscr hΔ4 hfund
  have hSzero_eq : Szero = {v0} := by
    ext v; exact ⟨fun hv ↦ hv0_uniq v hv, fun hv ↦ hv ▸ hv0⟩
  have hcard_zero : Szero.ncard = 1 := by rw [hSzero_eq, Set.ncard_singleton]
  have hadd : Slex.ncard = Spos.ncard + Szero.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hfin_pos hfin_zero]
  have hmax : QuadraticOrder.numberFieldOrder (-(Δ : ℤ)) hΔ =
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-(Δ : ℤ) : ℤ) : ℚ) 0) :=
    (QuadraticOrder.numberFieldOrder_eq_maximal_iff (-(Δ : ℤ)) hΔ).mpr hfund
  have hpic_card :
      Nat.card {c : Pic (QuadraticOrder.numberFieldOrder (-(Δ : ℤ)) hΔ) // c ^ 3 = 1} =
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(Δ : ℤ) : ℤ) : ℚ) 0)) // c ^ 3 = 1} := by
    rw [hmax]
    let e := GlobalNumberFields.maximalOrderPicEquiv (QuadraticAlgebra ℚ ((-(Δ : ℤ) : ℤ) : ℚ) 0)
    refine Nat.card_congr
      { toFun := fun c ↦ ⟨e c.1, by rw [← map_pow, c.2, map_one]⟩
        invFun := fun c ↦ ⟨e.symm c.1, by rw [← map_pow, c.2, map_one]⟩
        left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.1)
        right_inv := fun c ↦ Subtype.ext (e.apply_symm_apply c.1) }
  refine ⟨hfin_pos, ?_⟩
  change Spos.ncard = _
  have hlex_eq : Slex.ncard =
      Nat.card {c : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(Δ : ℤ) : ℤ) : ℚ) 0)) // c ^ 3 = 1} :=
    hcard_lex.trans hpic_card
  omega

end ThreeTorsionBijection

end TauCeti.CubicTorsionAlgebra
