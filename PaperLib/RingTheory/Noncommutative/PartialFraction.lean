/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Partial Fraction Decomposition in Noncommutative Principal Ideal Domains

Let $R$ be a noncommutative principal ideal domain (a domain $R$ that is both a left and right
principal ideal ring, `[IsPrincipalIdealRing R]` and `[IsPrincipalIdealRing Rᵐᵒᵖ]`). Because both
$R$ and $R^{\mathrm{op}}$ are left Noetherian domains, $R$ satisfies both the left and right Ore
conditions on $R^0 = R \setminus \{0\}$, and `GoldieQuotient R` is a division ring in which every
element admits a right-fraction representation $a b^{-1}$.

This module develops the noncommutative partial fraction decomposition theorem unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Right fractions**: `NoncommutativePID.rightFrac` represents $a b^{-1}$ in `GoldieQuotient R`,
   with cancellation, common-denominator addition, and a right-Ore equality criterion.
2. **Reduced fractions**: `NoncommutativePID.IsReducedFrac` ($b \ne 0$ and $R a + R b = R$),
   existence (`NoncommutativePID.exists_reducedFrac`), and uniqueness up to right units.
3. **Right indecomposability**: `NoncommutativePID.IsRightDecomposable` and
   `NoncommutativePID.IsRightIndecomposable`, including units, irreducibles, and unit invariance.
4. **Partial fraction decomposition**: ascending chain induction on principal right ideals
   $b R \subseteq R$ in $R^{\mathrm{op}}$ yields decompositions into right-indecomposable
   denominators (`NoncommutativePID.exists_sum_isRightIndecomposable`) and reduced
   right-indecomposable fractions
   (`NoncommutativePID.exists_sum_isReducedFrac_isRightIndecomposable`).
5. **Concrete examples over $\mathbb{Z}$**: decomposability of $6$, indecomposability of $2$, $3$,
   and $4$, reduced vs. non-reduced fractions, and $\tfrac{1}{6} = \tfrac{-1}{2} + \tfrac{2}{3}$.

## Main definitions

- `NoncommutativePID.rightFrac`: right fraction $a b^{-1}$ in `GoldieQuotient R`.
- `NoncommutativePID.IsReducedFrac`: reduced right fraction predicate ($b \ne 0$ and
  $R a + R b = R$).
- `NoncommutativePID.IsRightDecomposable`: right decomposability via right-coprime non-unit
  factorizations $b = b_1 c_1 = b_2 c_2$ with $R c_1 + R c_2 = R$.
- `NoncommutativePID.IsRightIndecomposable`: nonzero elements that are not right decomposable.

## Main results

- `NoncommutativePID.rightFrac_mul_cancel`, `NoncommutativePID.rightFrac_add_common_right`,
  `NoncommutativePID.rightFrac_eq_rightFrac_iff`, `NoncommutativePID.exists_rightFrac`: arithmetic
  and right-Ore equivalence of right fractions in `GoldieQuotient R`.
- `NoncommutativePID.isReducedFrac_iff_exists_mul_add_mul`,
  `NoncommutativePID.isReducedFrac_mul_unit_right_iff`,
  `NoncommutativePID.isRightIndecomposable_of_irreducible`,
  `NoncommutativePID.isRightIndecomposable_of_isUnit`: Bézout criterion, unit invariance, and
  irreducible/unit indecomposability.
- `NoncommutativePID.exists_reducedFrac`,
  `NoncommutativePID.exists_mul_right_eq_of_isReducedFrac`,
  `NoncommutativePID.exists_unit_mul_right_of_isReducedFrac`: existence of reduced fractions and
  uniqueness up to a right unit factor.
- `NoncommutativePID.rightFrac_eq_add_of_isRightDecomposable`,
  `NoncommutativePID.exists_sum_isRightIndecomposable`,
  `NoncommutativePID.exists_sum_isReducedFrac_isRightIndecomposable`: noncommutative PID partial
  fraction decomposition into reduced right fractions with right-indecomposable denominators.

## References

- P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, Cambridge University Press,
  2006 (`doi:10.1017/cbo9780511542794`).
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics 30, American Mathematical Society, 2001 (`doi:10.1090/gsm/030`).
- K. R. Goodearl and R. B. Warfield Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts 61, Cambridge University Press, 2004
  (`doi:10.1017/cbo9780511841699`, `ISBN 0-521-54537-4`).
- B. Stenström, *Rings of Quotients*, Springer-Verlag, New York–Heidelberg, 1975 (`MR389953`).
- Ø. Ore, *Linear Equations in Non-Commutative Fields*, Ann. of Math. **32** (1931), 463–477
  (`doi:10.2307/1968245`).
-/

public section

noncomputable section

namespace NoncommutativePID

open scoped nonZeroDivisors

/-! ### 1. Right Fractions in the Goldie Division Ring -/

section RightFractions

variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

/-- Right fraction $a b^{-1}$ in `GoldieQuotient R`, defined as
`OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹`. -/
@[expose]
def rightFrac (a b : R) : GoldieQuotient R :=
  OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹

/-- Definitional unfolding of `NoncommutativePID.rightFrac`. -/
theorem rightFrac_def (a b : R) :
    rightFrac a b =
      OreLocalization.numeratorRingHom a * (OreLocalization.numeratorRingHom b)⁻¹ := by
  rfl

/-- A right fraction with zero numerator vanishes. -/
@[simp, grind =]
theorem zero_rightFrac (b : R) : rightFrac (0 : R) b = 0 := by
  rw [rightFrac_def, map_zero, zero_mul]

/-- A right fraction with zero denominator vanishes under division-ring totalized inversion. -/
@[simp, grind =]
theorem rightFrac_zero (a : R) : rightFrac a (0 : R) = 0 := by
  rw [rightFrac_def, map_zero, inv_zero, mul_zero]

/-- A right fraction with denominator $1$ equals the canonical image of its numerator. -/
@[simp, grind =]
theorem rightFrac_one (a : R) :
    rightFrac a (1 : R) = (OreLocalization.numeratorRingHom a : GoldieQuotient R) := by
  rw [rightFrac_def, map_one, inv_one, mul_one]

/-- A right fraction with equal nonzero numerator and denominator equals $1$. -/
theorem rightFrac_self {a : R} (ha : a ≠ 0) : rightFrac a a = 1 := by
  rw [rightFrac_def]
  exact mul_inv_cancel₀ (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr ha)

/-- Right-multiplying `rightFrac a b` by the canonical image of a nonzero denominator $b$ recovers
the canonical image of $a$. -/
theorem rightFrac_mul_numeratorRingHom (a : R) {b : R} (hb : b ≠ 0) :
    rightFrac a b * (OreLocalization.numeratorRingHom b : GoldieQuotient R) =
      OreLocalization.numeratorRingHom a := by
  rw [rightFrac_def, mul_assoc,
    inv_mul_cancel₀ (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb), mul_one]

/-- A right fraction with nonzero denominator vanishes if and only if its numerator vanishes. -/
theorem rightFrac_eq_zero_iff {a b : R} (hb : b ≠ 0) : rightFrac a b = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ by rw [ha, zero_rightFrac]⟩
  have hmul := congr_arg (· * (OreLocalization.numeratorRingHom b : GoldieQuotient R)) h
  rw [rightFrac_mul_numeratorRingHom a hb, zero_mul] at hmul
  exact GoldieQuotient.numeratorRingHom_eq_zero_iff.mp hmul

/-- A right fraction $a b^{-1}$ with $b \ne 0$ equals $\iota(c)$ if and only if $a = c b$. -/
theorem rightFrac_eq_numeratorRingHom_iff {a b c : R} (hb : b ≠ 0) :
    rightFrac a b = (OreLocalization.numeratorRingHom c : GoldieQuotient R) ↔ a = c * b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg (· * (OreLocalization.numeratorRingHom b : GoldieQuotient R)) h
    rw [rightFrac_mul_numeratorRingHom a hb, ← map_mul] at hmul
    exact GoldieQuotient.numeratorRingHom_injective hmul
  · rw [h, rightFrac_def, map_mul, mul_assoc,
      mul_inv_cancel₀ (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb), mul_one]

/-- Right cancellation of a nonzero right factor $c \ne 0$ in `rightFrac`. -/
theorem rightFrac_mul_cancel (a b : R) {c : R} (hc : c ≠ 0) :
    rightFrac (a * c) (b * c) = rightFrac a b := by
  rw [rightFrac_def, rightFrac_def, map_mul, map_mul, mul_inv_rev, ← mul_assoc,
    mul_assoc (OreLocalization.numeratorRingHom a : GoldieQuotient R),
    mul_inv_cancel₀ (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hc), mul_one]

/-- Negation of a right fraction acts on the numerator. -/
theorem rightFrac_neg (a b : R) : -rightFrac a b = rightFrac (-a) b := by
  rw [rightFrac_def, rightFrac_def, map_neg, neg_mul]

/-- Addition of two right fractions with a common right denominator adds their numerators. -/
theorem rightFrac_add_common_right (a₁ a₂ b : R) :
    rightFrac a₁ b + rightFrac a₂ b = rightFrac (a₁ + a₂) b := by
  rw [rightFrac_def, rightFrac_def, rightFrac_def, ← add_mul, ← map_add]

/-- Subtraction of two right fractions with a common right denominator subtracts their numerators.
-/
theorem rightFrac_sub_common_right (a₁ a₂ b : R) :
    rightFrac a₁ b - rightFrac a₂ b = rightFrac (a₁ - a₂) b := by
  rw [rightFrac_def, rightFrac_def, rightFrac_def, ← sub_mul, ← map_sub]

/-- Left multiplication by $\iota(c)$ distributes into the numerator of `rightFrac a b`. -/
theorem numeratorRingHom_mul_rightFrac (c a b : R) :
    (OreLocalization.numeratorRingHom c : GoldieQuotient R) * rightFrac a b =
      rightFrac (c * a) b := by
  rw [rightFrac_def, rightFrac_def, map_mul, mul_assoc]

/-- Common right multiples yield equal right fractions. -/
theorem rightFrac_eq_of_exists_mul_right {a₁ b₁ a₂ b₂ : R}
    (h : ∃ u₁ u₂ : R, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ a₁ * u₁ = a₂ * u₂ ∧ b₁ * u₁ = b₂ * u₂) :
    rightFrac a₁ b₁ = rightFrac a₂ b₂ := by
  rcases h with ⟨u₁, u₂, hu₁, hu₂, ha, hb⟩
  rw [← rightFrac_mul_cancel a₁ b₁ hu₁, ← rightFrac_mul_cancel a₂ b₂ hu₂, ha, hb]

/-- Under the right Ore condition on $R^0$, two right fractions with nonzero denominators coincide
if and only if they admit nonzero right multipliers producing equal numerators and equal
denominators. -/
theorem rightFrac_eq_rightFrac_iff_of_satisfiesRightOre
    (hore : OreLocalization.SatisfiesRightOre R⁰) {a₁ b₁ a₂ b₂ : R}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    rightFrac a₁ b₁ = rightFrac a₂ b₂ ↔
      ∃ u₁ u₂ : R, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ a₁ * u₁ = a₂ * u₂ ∧ b₁ * u₁ = b₂ * u₂ := by
  refine ⟨fun heq ↦ ?_, rightFrac_eq_of_exists_mul_right⟩
  obtain ⟨u₂, u₁, hb⟩ :=
    (OreLocalization.satisfiesRightOre_iff.mp hore) b₁ ⟨b₂, mem_nonZeroDivisors_of_ne_zero hb₂⟩
  have hu₁ : (u₁ : R) ≠ 0 := nonZeroDivisors.coe_ne_zero u₁
  have hu₂ : u₂ ≠ 0 := fun h0 ↦ mul_ne_zero hb₁ hu₁ (by rw [hb, h0, mul_zero])
  refine ⟨(u₁ : R), u₂, hu₁, hu₂, GoldieQuotient.numeratorRingHom_injective ?_, hb⟩
  calc
    (OreLocalization.numeratorRingHom (a₁ * (u₁ : R)) : GoldieQuotient R)
      = (rightFrac a₁ b₁ * OreLocalization.numeratorRingHom b₁) *
          OreLocalization.numeratorRingHom (u₁ : R) := by
        rw [map_mul, rightFrac_mul_numeratorRingHom a₁ hb₁]
    _ = rightFrac a₂ b₂ * OreLocalization.numeratorRingHom (b₂ * u₂) := by
        rw [mul_assoc, ← map_mul, heq, hb]
    _ = OreLocalization.numeratorRingHom (a₂ * u₂) := by
        rw [map_mul, ← mul_assoc, rightFrac_mul_numeratorRingHom a₂ hb₂, ← map_mul]

/-- Over a right Noetherian domain $R$ (in particular when `[IsPrincipalIdealRing Rᵐᵒᵖ]`), two
right fractions with nonzero denominators coincide if and only if they admit nonzero right
multipliers matching both numerators and denominators. -/
theorem rightFrac_eq_rightFrac_iff [IsNoetherianRing Rᵐᵒᵖ] {a₁ b₁ a₂ b₂ : R}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    rightFrac a₁ b₁ = rightFrac a₂ b₂ ↔
      ∃ u₁ u₂ : R, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ a₁ * u₁ = a₂ * u₂ ∧ b₁ * u₁ = b₂ * u₂ := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherianRing_mulOpposite_iff.mp inferInstance
  exact rightFrac_eq_rightFrac_iff_of_satisfiesRightOre
    satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain hb₁ hb₂

/-- If $R^0$ satisfies the right Ore condition, every element of `GoldieQuotient R` is a right
fraction `rightFrac a b` with $b \ne 0$. -/
theorem exists_rightFrac_of_satisfiesRightOre (hore : OreLocalization.SatisfiesRightOre R⁰)
    (x : GoldieQuotient R) : ∃ a b : R, b ≠ 0 ∧ rightFrac a b = x := by
  have hro := GoldieQuotient.isRightOreLocalization_numeratorRingHom hore
  obtain ⟨a, b, hx⟩ := hro.exists_mul_eq x
  have hb : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  refine ⟨a, (b : R), hb, ?_⟩
  rw [rightFrac_def, ← hx, mul_assoc,
    mul_inv_cancel₀ (GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb), mul_one]

/-- Over a right Noetherian domain $R$ (in particular when `[IsPrincipalIdealRing Rᵐᵒᵖ]`), every
element of `GoldieQuotient R` is a right fraction `rightFrac a b` with $b \ne 0$. -/
theorem exists_rightFrac [IsNoetherianRing Rᵐᵒᵖ] (x : GoldieQuotient R) :
    ∃ a b : R, b ≠ 0 ∧ rightFrac a b = x := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherianRing_mulOpposite_iff.mp inferInstance
  exact exists_rightFrac_of_satisfiesRightOre
    satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain x

end RightFractions

/-! ### 2. Reduced Fractions -/

section ReducedFraction

variable {R : Type*} [Semiring R]

/-- A pair $(a, b) \in R \times R$ forms a **reduced right fraction** (`IsReducedFrac`) when
$b \ne 0$ and the left ideal generated by $a$ and $b$ equals $R$ ($R a + R b = R$). -/
@[expose]
def IsReducedFrac (a b : R) : Prop :=
  b ≠ 0 ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span {b} = ⊤

/-- Definitional unfolding of `NoncommutativePID.IsReducedFrac`. -/
theorem isReducedFrac_def (a b : R) :
    IsReducedFrac a b = (b ≠ 0 ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span {b} = ⊤) := by
  rfl

/-- Characterization of `NoncommutativePID.IsReducedFrac`. -/
theorem isReducedFrac_iff {a b : R} :
    IsReducedFrac a b ↔ b ≠ 0 ∧ Ideal.span ({a} : Set R) ⊔ Ideal.span {b} = ⊤ := by
  rfl

/-- A reduced fraction $(a, b)$ has nonzero denominator $b \ne 0$. -/
theorem IsReducedFrac.ne_zero {a b : R} (h : IsReducedFrac a b) : b ≠ 0 :=
  h.1

/-- The left ideal generated by the numerator and denominator of a reduced fraction is $\top$. -/
theorem IsReducedFrac.sup_span_eq_top {a b : R} (h : IsReducedFrac a b) :
    Ideal.span ({a} : Set R) ⊔ Ideal.span {b} = ⊤ :=
  h.2

private lemma sup_span_singleton_eq_top_iff {c₁ c₂ : R} :
    Ideal.span ({c₁} : Set R) ⊔ Ideal.span {c₂} = ⊤ ↔ ∃ x y : R, x * c₁ + y * c₂ = 1 := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases Ideal.mem_span_singleton'.mp hu with ⟨x, rfl⟩
    rcases Ideal.mem_span_singleton'.mp hv with ⟨y, rfl⟩
    exact ⟨x, y, huv⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨x * c₁, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩,
      y * c₂, Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩, hxy⟩

/-- Left Bézout characterization of `NoncommutativePID.IsReducedFrac`: $(a, b)$ is reduced if and
only if $b \ne 0$ and there exist $x, y \in R$ with $x a + y b = 1$. -/
theorem isReducedFrac_iff_exists_mul_add_mul {a b : R} :
    IsReducedFrac a b ↔ b ≠ 0 ∧ ∃ x y : R, x * a + y * b = 1 := by
  rw [isReducedFrac_iff, sup_span_singleton_eq_top_iff]

/-- Any pair $(a, b)$ whose denominator $b$ is a unit in a nontrivial semiring is reduced. -/
theorem isReducedFrac_of_isUnit [Nontrivial R] (a : R) {b : R} (hb : IsUnit b) :
    IsReducedFrac a b := by
  rcases hb with ⟨u, rfl⟩
  refine isReducedFrac_iff_exists_mul_add_mul.mpr ⟨u.isUnit.ne_zero, 0, ↑u⁻¹, ?_⟩
  rw [zero_mul, zero_add, Units.inv_mul]

/-- Right-multiplying both components of a reduced fraction by a unit preserves `IsReducedFrac`. -/
theorem IsReducedFrac.mul_unit_right {a b : R} (h : IsReducedFrac a b) (u : Rˣ) :
    IsReducedFrac (a * (u : R)) (b * (u : R)) := by
  rcases isReducedFrac_iff_exists_mul_add_mul.mp h with ⟨hb, x, y, hxy⟩
  refine isReducedFrac_iff_exists_mul_add_mul.mpr ⟨?_, ↑u⁻¹ * x, ↑u⁻¹ * y, ?_⟩
  · exact fun h0 ↦ hb (by simpa [mul_assoc] using congr_arg (· * (↑u⁻¹ : R)) h0)
  · calc
      (↑u⁻¹ : R) * x * (a * (u : R)) + (↑u⁻¹ : R) * y * (b * (u : R))
        = (↑u⁻¹ : R) * (x * a + y * b) * (u : R) := by
          simp only [mul_assoc, mul_add, add_mul]
      _ = 1 := by simp [hxy]

/-- Right-multiplying both components by a unit preserves and reflects `IsReducedFrac`. -/
theorem isReducedFrac_mul_unit_right_iff {a b : R} (u : Rˣ) :
    IsReducedFrac (a * (u : R)) (b * (u : R)) ↔ IsReducedFrac a b :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.mul_unit_right u⁻¹, fun h ↦ h.mul_unit_right u⟩

end ReducedFraction

/-! ### 3. Right Decomposability and Right Indecomposability -/

section RightIndecomposable

section Semiring

variable {R : Type*} [Semiring R]

/-- An element $b \in R$ is **right decomposable** (`IsRightDecomposable`) if it admits two
factorizations $b = b_1 c_1 = b_2 c_2$ into non-units $b_1, c_1, b_2, c_2 \in R$ such that
$R c_1 + R c_2 = R$. -/
@[expose]
def IsRightDecomposable (b : R) : Prop :=
  ∃ b₁ c₁ b₂ c₂ : R,
    ¬ IsUnit b₁ ∧ ¬ IsUnit c₁ ∧ ¬ IsUnit b₂ ∧ ¬ IsUnit c₂ ∧
      b = b₁ * c₁ ∧ b = b₂ * c₂ ∧ Ideal.span ({c₁} : Set R) ⊔ Ideal.span {c₂} = ⊤

/-- Definitional unfolding of `NoncommutativePID.IsRightDecomposable`. -/
theorem isRightDecomposable_def (b : R) :
    IsRightDecomposable b =
      (∃ b₁ c₁ b₂ c₂ : R,
        ¬ IsUnit b₁ ∧ ¬ IsUnit c₁ ∧ ¬ IsUnit b₂ ∧ ¬ IsUnit c₂ ∧
          b = b₁ * c₁ ∧ b = b₂ * c₂ ∧ Ideal.span ({c₁} : Set R) ⊔ Ideal.span {c₂} = ⊤) := by
  rfl

/-- Characterization of `NoncommutativePID.IsRightDecomposable`. -/
theorem isRightDecomposable_iff {b : R} :
    IsRightDecomposable b ↔
      ∃ b₁ c₁ b₂ c₂ : R,
        ¬ IsUnit b₁ ∧ ¬ IsUnit c₁ ∧ ¬ IsUnit b₂ ∧ ¬ IsUnit c₂ ∧
          b = b₁ * c₁ ∧ b = b₂ * c₂ ∧ Ideal.span ({c₁} : Set R) ⊔ Ideal.span {c₂} = ⊤ := by
  rfl

/-- An element $b \in R$ is **right indecomposable** (`IsRightIndecomposable`) if $b \ne 0$ and
$b$ is not right decomposable. -/
@[expose]
def IsRightIndecomposable (b : R) : Prop :=
  b ≠ 0 ∧ ¬ IsRightDecomposable b

/-- Definitional unfolding of `NoncommutativePID.IsRightIndecomposable`. -/
theorem isRightIndecomposable_def (b : R) :
    IsRightIndecomposable b = (b ≠ 0 ∧ ¬ IsRightDecomposable b) := by
  rfl

/-- Characterization of `NoncommutativePID.IsRightIndecomposable`. -/
theorem isRightIndecomposable_iff {b : R} :
    IsRightIndecomposable b ↔ b ≠ 0 ∧ ¬ IsRightDecomposable b := by
  rfl

/-- A right-indecomposable element is nonzero. -/
theorem IsRightIndecomposable.ne_zero {b : R} (h : IsRightIndecomposable b) : b ≠ 0 :=
  h.1

/-- A right-indecomposable element is not right decomposable. -/
theorem IsRightIndecomposable.not_isRightDecomposable {b : R} (h : IsRightIndecomposable b) :
    ¬ IsRightDecomposable b :=
  h.2

/-- Zero is not right indecomposable. -/
theorem not_isRightIndecomposable_zero : ¬ IsRightIndecomposable (0 : R) :=
  fun h ↦ h.ne_zero rfl

/-- Every irreducible element in a semiring is right indecomposable. -/
theorem isRightIndecomposable_of_irreducible {b : R} (hb : Irreducible b) :
    IsRightIndecomposable b := by
  refine ⟨hb.ne_zero, fun ⟨_, _, _, _, hb₁, hc₁, _, _, hmul, _, _⟩ ↦ ?_⟩
  exact (hb.isUnit_or_isUnit hmul).elim hb₁ hc₁

private lemma not_isUnit_unit_mul_left {u : Rˣ} {x : R} (hx : ¬ IsUnit x) :
    ¬ IsUnit ((u : R) * x) := fun hux ↦
  hx (by simpa [mul_assoc] using (Units.isUnit u⁻¹).mul hux)

private lemma not_isUnit_mul_unit_right {x : R} {u : Rˣ} (hx : ¬ IsUnit x) :
    ¬ IsUnit (x * (u : R)) := fun hxu ↦
  hx (by simpa [mul_assoc] using hxu.mul (Units.isUnit u⁻¹))

private lemma isRightDecomposable_unit_mul_of {u : Rˣ} {b : R}
    (hb : IsRightDecomposable b) : IsRightDecomposable ((u : R) * b) := by
  rcases hb with ⟨b₁, c₁, b₂, c₂, hb₁, hc₁, hb₂, hc₂, h₁, h₂, hsup⟩
  exact ⟨(u : R) * b₁, c₁, (u : R) * b₂, c₂,
    not_isUnit_unit_mul_left hb₁, hc₁, not_isUnit_unit_mul_left hb₂, hc₂,
    by rw [mul_assoc, ← h₁], by rw [mul_assoc, ← h₂], hsup⟩

/-- Left multiplication by a unit preserves and reflects `IsRightDecomposable`. -/
theorem isRightDecomposable_unit_mul_iff (u : Rˣ) (b : R) :
    IsRightDecomposable ((u : R) * b) ↔ IsRightDecomposable b :=
  ⟨fun h ↦ by simpa [mul_assoc] using isRightDecomposable_unit_mul_of (u := u⁻¹) h,
    isRightDecomposable_unit_mul_of⟩

/-- Left multiplication by a unit preserves and reflects `IsRightIndecomposable`. -/
theorem isRightIndecomposable_unit_mul_iff (u : Rˣ) (b : R) :
    IsRightIndecomposable ((u : R) * b) ↔ IsRightIndecomposable b := by
  rw [isRightIndecomposable_iff, isRightIndecomposable_iff, isRightDecomposable_unit_mul_iff]
  exact and_congr_left' ⟨fun h0 hb ↦ h0 (by rw [hb, mul_zero]),
    fun h0 hub ↦ h0 (by simpa [mul_assoc] using congr_arg ((↑u⁻¹ : R) * ·) hub)⟩

private lemma isRightDecomposable_mul_unit_of {b : R} {u : Rˣ}
    (hb : IsRightDecomposable b) : IsRightDecomposable (b * (u : R)) := by
  rcases hb with ⟨b₁, c₁, b₂, c₂, hb₁, hc₁, hb₂, hc₂, h₁, h₂, hsup⟩
  rcases sup_span_singleton_eq_top_iff.mp hsup with ⟨x, y, hxy⟩
  refine ⟨b₁, c₁ * (u : R), b₂, c₂ * (u : R),
    hb₁, not_isUnit_mul_unit_right hc₁, hb₂, not_isUnit_mul_unit_right hc₂,
    by rw [← mul_assoc, ← h₁], by rw [← mul_assoc, ← h₂],
    sup_span_singleton_eq_top_iff.mpr ⟨↑u⁻¹ * x, ↑u⁻¹ * y, ?_⟩⟩
  calc
    (↑u⁻¹ : R) * x * (c₁ * (u : R)) + (↑u⁻¹ : R) * y * (c₂ * (u : R))
      = (↑u⁻¹ : R) * (x * c₁ + y * c₂) * (u : R) := by simp only [mul_assoc, mul_add, add_mul]
    _ = 1 := by simp [hxy]

/-- Right multiplication by a unit preserves and reflects `IsRightDecomposable`. -/
theorem isRightDecomposable_mul_unit_iff (b : R) (u : Rˣ) :
    IsRightDecomposable (b * (u : R)) ↔ IsRightDecomposable b :=
  ⟨fun h ↦ by simpa [mul_assoc] using isRightDecomposable_mul_unit_of (u := u⁻¹) h,
    isRightDecomposable_mul_unit_of⟩

/-- Right multiplication by a unit preserves and reflects `IsRightIndecomposable`. -/
theorem isRightIndecomposable_mul_unit_iff (b : R) (u : Rˣ) :
    IsRightIndecomposable (b * (u : R)) ↔ IsRightIndecomposable b := by
  rw [isRightIndecomposable_iff, isRightIndecomposable_iff, isRightDecomposable_mul_unit_iff]
  exact and_congr_left' ⟨fun h0 hb ↦ h0 (by rw [hb, zero_mul]),
    fun h0 hbu ↦ h0 (by simpa [mul_assoc] using congr_arg (· * (↑u⁻¹ : R)) hbu)⟩

end Semiring

section Domain

variable {R : Type*} [Semiring R] [IsDomain R]

/-- Every unit in a domain is right indecomposable. -/
theorem isRightIndecomposable_of_isUnit {b : R} (hb : IsUnit b) : IsRightIndecomposable b := by
  rcases hb with ⟨u, rfl⟩
  refine ⟨u.isUnit.ne_zero, fun ⟨b₁, c₁, _, _, hb₁, _, _, _, hmul, _, _⟩ ↦ hb₁ ?_⟩
  refine IsUnit.of_mul_eq_one (c₁ * (↑u⁻¹ : R)) ?_
  rw [← mul_assoc, ← hmul, Units.mul_inv]

end Domain

end RightIndecomposable

/-! ### 4. Reduced Fraction Existence and Uniqueness -/

section ReducedFracTheory

variable {R : Type*} [Ring R] [IsDomain R]

private lemma exists_left_gcd_factor [IsPrincipalIdealRing R] (a₀ : R) {b₀ : R} (hb₀ : b₀ ≠ 0) :
    ∃ d a b : R, d ≠ 0 ∧ b ≠ 0 ∧ a₀ = a * d ∧ b₀ = b * d ∧
      Ideal.span ({d} : Set R) = Ideal.span ({a₀} : Set R) ⊔ Ideal.span {b₀} ∧
      ∃ x y : R, x * a + y * b = 1 := by
  let I : Ideal R := Ideal.span ({a₀} : Set R) ⊔ Ideal.span {b₀}
  let d : R := Submodule.IsPrincipal.generator I
  have hd_span : Ideal.span ({d} : Set R) = I := Ideal.span_singleton_generator I
  have ha₀I : a₀ ∈ Ideal.span ({d} : Set R) :=
    hd_span ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self a₀)
  have hb₀I : b₀ ∈ Ideal.span ({d} : Set R) :=
    hd_span ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self b₀)
  rcases Ideal.mem_span_singleton'.mp ha₀I with ⟨a, ha⟩
  rcases Ideal.mem_span_singleton'.mp hb₀I with ⟨b, hb⟩
  have hd0 : d ≠ 0 := fun h0 ↦ hb₀ (by rw [← hb, h0, mul_zero])
  have hb0 : b ≠ 0 := fun h0 ↦ hb₀ (by rw [← hb, h0, zero_mul])
  have hd_mem : d ∈ I := hd_span ▸ Ideal.mem_span_singleton_self d
  rcases Submodule.mem_sup.mp hd_mem with ⟨u₀, hu₀, v₀, hv₀, huv⟩
  rcases Ideal.mem_span_singleton'.mp hu₀ with ⟨x, rfl⟩
  rcases Ideal.mem_span_singleton'.mp hv₀ with ⟨y, rfl⟩
  have hxy : x * a + y * b = 1 := mul_right_cancel₀ hd0 <| by
    rw [add_mul, mul_assoc, mul_assoc, ha, hb, huv, one_mul]
  exact ⟨d, a, b, hd0, hb0, ha.symm, hb.symm, hd_span, x, y, hxy⟩

section WithOreSet

variable [OreLocalization.OreSet R⁰]

/-- In a left principal ideal domain, every right fraction `rightFrac a₀ b₀` with $b_0 \ne 0$
equals a reduced fraction `rightFrac a b` with `IsReducedFrac a b`. -/
theorem exists_reducedFrac_of_rightFrac [IsPrincipalIdealRing R] (a₀ : R) {b₀ : R}
    (hb₀ : b₀ ≠ 0) :
    ∃ a b : R, IsReducedFrac a b ∧ rightFrac a b = rightFrac a₀ b₀ := by
  obtain ⟨d, a, b, hd0, hb0, ha, hb, -, x, y, hxy⟩ := exists_left_gcd_factor a₀ hb₀
  refine ⟨a, b, isReducedFrac_iff_exists_mul_add_mul.mpr ⟨hb0, x, y, hxy⟩, ?_⟩
  rw [← rightFrac_mul_cancel a b hd0, ← ha, ← hb]

/-- Every element of `GoldieQuotient R` over a noncommutative PID admits a reduced right-fraction
representation `rightFrac a b` with `IsReducedFrac a b`. -/
theorem exists_reducedFrac [IsPrincipalIdealRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (x : GoldieQuotient R) : ∃ a b : R, IsReducedFrac a b ∧ rightFrac a b = x := by
  obtain ⟨a₀, b₀, hb₀, rfl⟩ := exists_rightFrac x
  exact exists_reducedFrac_of_rightFrac a₀ hb₀

/-- If `(a, b)` is a reduced fraction equal to `rightFrac a₁ b₁` ($b_1 \ne 0$) in
`GoldieQuotient R`, then `(a₁, b₁)` is a common right multiple $(a r, b r)$ of `(a, b)`. -/
theorem exists_mul_right_eq_of_isReducedFrac [IsNoetherianRing Rᵐᵒᵖ] {a b a₁ b₁ : R}
    (hab : IsReducedFrac a b) (hb₁ : b₁ ≠ 0) (heq : rightFrac a b = rightFrac a₁ b₁) :
    ∃ r : R, a₁ = a * r ∧ b₁ = b * r := by
  rcases isReducedFrac_iff_exists_mul_add_mul.mp hab with ⟨hb, x, y, hxy⟩
  rcases (rightFrac_eq_rightFrac_iff hb hb₁).mp heq with ⟨u, u₁, _, hu₁, ha, hb_eq⟩
  let r : R := x * a₁ + y * b₁
  have hru : r * u₁ = u := by
    calc
      r * u₁ = x * (a₁ * u₁) + y * (b₁ * u₁) := by dsimp [r]; rw [add_mul, mul_assoc, mul_assoc]
      _ = (x * a + y * b) * u := by rw [← ha, ← hb_eq, ← mul_assoc, ← mul_assoc, ← add_mul]
      _ = u := by rw [hxy, one_mul]
  exact ⟨r, mul_right_cancel₀ hu₁ (by rw [mul_assoc, hru, ha]),
    mul_right_cancel₀ hu₁ (by rw [mul_assoc, hru, hb_eq])⟩

/-- Any two reduced fraction representations of the same element of `GoldieQuotient R` differ by a
right unit factor $u \in R^\times$. -/
theorem exists_unit_mul_right_of_isReducedFrac [IsNoetherianRing Rᵐᵒᵖ] {a b a₁ b₁ : R}
    (hab : IsReducedFrac a b) (hab₁ : IsReducedFrac a₁ b₁)
    (heq : rightFrac a b = rightFrac a₁ b₁) :
    ∃ u : Rˣ, a₁ = a * (u : R) ∧ b₁ = b * (u : R) := by
  obtain ⟨r, ha₁, hb₁⟩ := exists_mul_right_eq_of_isReducedFrac hab hab₁.ne_zero heq
  obtain ⟨s, _, hb⟩ := exists_mul_right_eq_of_isReducedFrac hab₁ hab.ne_zero heq.symm
  have hrs : r * s = 1 := mul_left_cancel₀ hab.ne_zero <| by
    rw [← mul_assoc, ← hb₁, ← hb, mul_one]
  have hsr : s * r = 1 := mul_left_cancel₀ hab₁.ne_zero <| by
    rw [← mul_assoc, ← hb, ← hb₁, mul_one]
  exact ⟨⟨r, s, hrs, hsr⟩, ha₁, hb₁⟩

end WithOreSet

end ReducedFracTheory

/-! ### 5. Noncommutative PID Partial Fraction Decomposition Theorem -/

section PartialFractionDecomposition

variable {R : Type*} [Ring R] [IsDomain R]

private lemma span_op_lt_span_op_of_mul {b b₁ c₁ : R} (hb : b ≠ 0)
    (hmul : b = b₁ * c₁) (hc₁ : ¬ IsUnit c₁) :
    Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) <
      Ideal.span ({MulOpposite.op b₁} : Set Rᵐᵒᵖ) := by
  have hb₁ : b₁ ≠ 0 := fun h0 ↦ hb (by rw [hmul, h0, zero_mul])
  refine lt_of_le_not_ge (Ideal.span_le.mpr ?_) fun hge ↦ ?_
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨MulOpposite.op c₁, by rw [← MulOpposite.op_mul, ← hmul]⟩
  · rcases Ideal.mem_span_singleton'.mp (hge (Ideal.mem_span_singleton_self _)) with ⟨r', hr'⟩
    have hr : b * MulOpposite.unop r' = b₁ := by simpa using congr_arg MulOpposite.unop hr'
    have hmul1 : c₁ * MulOpposite.unop r' = 1 := mul_left_cancel₀ hb₁ <| by
      rw [← mul_assoc, ← hmul, hr, mul_one]
    exact hc₁ (IsUnit.of_mul_eq_one (MulOpposite.unop r') hmul1)

section WithOreSet

variable [OreLocalization.OreSet R⁰]

/-- Partial fraction splitting step along a right decomposition $b = b_1 c_1 = b_2 c_2$ with
$u_1 c_1 + u_2 c_2 = 1$:
$\mathrm{rightFrac}\ a\ b = \mathrm{rightFrac}\ (a u_1)\ b_1 + \mathrm{rightFrac}\ (a u_2)\ b_2$.
-/
theorem rightFrac_eq_add_of_isRightDecomposable {a b b₁ c₁ b₂ c₂ u₁ u₂ : R}
    (hb : b ≠ 0) (hb₁ : b = b₁ * c₁) (hb₂ : b = b₂ * c₂) (hu : u₁ * c₁ + u₂ * c₂ = 1) :
    rightFrac a b = rightFrac (a * u₁) b₁ + rightFrac (a * u₂) b₂ := by
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hb (by rw [hb₁, h0, mul_zero])
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hb (by rw [hb₂, h0, mul_zero])
  calc
    rightFrac a b = rightFrac (a * u₁ * c₁ + a * u₂ * c₂) b := by
      conv_lhs => rw [← mul_one a, ← hu, mul_add, ← mul_assoc, ← mul_assoc]
    _ = rightFrac (a * u₁ * c₁) (b₁ * c₁) + rightFrac (a * u₂ * c₂) (b₂ * c₂) := by
      rw [← rightFrac_add_common_right, ← hb₁, ← hb₂]
    _ = rightFrac (a * u₁) b₁ + rightFrac (a * u₂) b₂ := by
      rw [rightFrac_mul_cancel _ _ hc₁, rightFrac_mul_cancel _ _ hc₂]

private lemma exists_sum_add (P : R → R → Prop) {x₁ x₂ : GoldieQuotient R}
    (h₁ : ∃ (n : ℕ) (a b : Fin n → R),
      (∀ i, P (a i) (b i)) ∧ x₁ = ∑ i : Fin n, rightFrac (a i) (b i))
    (h₂ : ∃ (n : ℕ) (a b : Fin n → R),
      (∀ i, P (a i) (b i)) ∧ x₂ = ∑ i : Fin n, rightFrac (a i) (b i)) :
    ∃ (n : ℕ) (a b : Fin n → R),
      (∀ i, P (a i) (b i)) ∧ x₁ + x₂ = ∑ i : Fin n, rightFrac (a i) (b i) := by
  rcases h₁ with ⟨n₁, a₁, b₁, hp₁, hx₁⟩
  rcases h₂ with ⟨n₂, a₂, b₂, hp₂, hx₂⟩
  refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_⟩
  · rw [Fin.forall_fin_add]
    exact ⟨fun i ↦ by simpa using hp₁ i, fun j ↦ by simpa using hp₂ j⟩
  · rw [Fin.sum_univ_add, hx₁, hx₂]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma exists_sum_split_of_not_ind {P : R → R → Prop} {I : Ideal Rᵐᵒᵖ}
    (ih : ∀ J > I, ∀ (b : R), b ≠ 0 → Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) = J →
      ∀ a : R, ∃ (n : ℕ) (a' b' : Fin n → R),
        (∀ i, P (a' i) (b' i)) ∧ rightFrac a b = ∑ i : Fin n, rightFrac (a' i) (b' i))
    {a b : R} (hb : b ≠ 0) (hI : Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) = I)
    (hind : ¬ IsRightIndecomposable b) :
    ∃ (n : ℕ) (a' b' : Fin n → R),
      (∀ i, P (a' i) (b' i)) ∧ rightFrac a b = ∑ i : Fin n, rightFrac (a' i) (b' i) := by
  have hdec : IsRightDecomposable b := by simpa [isRightIndecomposable_iff, hb] using hind
  rcases hdec with ⟨b₁, c₁, b₂, c₂, _, hc₁, _, hc₂, hmul₁, hmul₂, hsup⟩
  rcases sup_span_singleton_eq_top_iff.mp hsup with ⟨u₁, u₂, hu⟩
  have hb₁0 : b₁ ≠ 0 := fun h0 ↦ hb (by rw [hmul₁, h0, zero_mul])
  have hb₂0 : b₂ ≠ 0 := fun h0 ↦ hb (by rw [hmul₂, h0, zero_mul])
  have hlt₁ := hI ▸ span_op_lt_span_op_of_mul hb hmul₁ hc₁
  have hlt₂ := hI ▸ span_op_lt_span_op_of_mul hb hmul₂ hc₂
  rw [rightFrac_eq_add_of_isRightDecomposable hb hmul₁ hmul₂ hu]
  exact exists_sum_add P
    (ih _ hlt₁ b₁ hb₁0 rfl (a * u₁)) (ih _ hlt₂ b₂ hb₂0 rfl (a * u₂))

/-- **Noncommutative PID Partial Fraction Decomposition Theorem** (inductive form): every element
$x \in \mathrm{GoldieQuotient}(R)$ of the quotient division ring of a right Noetherian domain (in
particular, a noncommutative PID) decomposes as a finite sum of right fractions whose denominators
are right indecomposable. -/
theorem exists_sum_isRightIndecomposable [IsNoetherianRing Rᵐᵒᵖ] (x : GoldieQuotient R) :
    ∃ (n : ℕ) (a b : Fin n → R),
      (∀ i, IsRightIndecomposable (b i)) ∧ x = ∑ i : Fin n, rightFrac (a i) (b i) := by
  obtain ⟨a₀, b₀, hb₀, rfl⟩ := exists_rightFrac x
  have hmain : ∀ (I : Ideal Rᵐᵒᵖ) (b : R), b ≠ 0 →
      Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) = I →
      ∀ a : R, ∃ (n : ℕ) (a' b' : Fin n → R),
        (∀ i, IsRightIndecomposable (b' i)) ∧
          rightFrac a b = ∑ i : Fin n, rightFrac (a' i) (b' i) := by
    intro I
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      intro b hb hI a
      by_cases hind : IsRightIndecomposable b
      · exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ hind, by simp⟩
      · exact exists_sum_split_of_not_ind (P := fun _ y ↦ IsRightIndecomposable y) ih hb hI hind
  exact hmain _ b₀ hb₀ rfl a₀

/-- **Reduced Noncommutative PID Partial Fraction Decomposition Theorem**: over a noncommutative
PID, every element $x \in \mathrm{GoldieQuotient}(R)$ is a finite sum of reduced right fractions
whose denominators are right indecomposable. -/
theorem exists_sum_isReducedFrac_isRightIndecomposable [IsPrincipalIdealRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (x : GoldieQuotient R) :
    ∃ (n : ℕ) (a b : Fin n → R),
      (∀ i, IsReducedFrac (a i) (b i) ∧ IsRightIndecomposable (b i)) ∧
        x = ∑ i : Fin n, rightFrac (a i) (b i) := by
  obtain ⟨a₀, b₀, hb₀, rfl⟩ := exists_rightFrac x
  have hmain : ∀ (I : Ideal Rᵐᵒᵖ) (b : R), b ≠ 0 →
      Ideal.span ({MulOpposite.op b} : Set Rᵐᵒᵖ) = I →
      ∀ a : R, ∃ (n : ℕ) (a' b' : Fin n → R),
        (∀ i, IsReducedFrac (a' i) (b' i) ∧ IsRightIndecomposable (b' i)) ∧
          rightFrac a b = ∑ i : Fin n, rightFrac (a' i) (b' i) := by
    intro I
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      intro b hb hI a
      by_cases hred : IsReducedFrac a b
      · by_cases hind : IsRightIndecomposable b
        · exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ⟨hred, hind⟩, by simp⟩
        · exact exists_sum_split_of_not_ind
            (P := fun y z ↦ IsReducedFrac y z ∧ IsRightIndecomposable z) ih hb hI hind
      · obtain ⟨d, a₁, b₁, hd0, hb₁0, ha₁, hb₁, hd_span, -⟩ := exists_left_gcd_factor a hb
        have hd_nunit : ¬ IsUnit d := by
          rintro ⟨u, hu⟩
          apply hred
          refine isReducedFrac_iff.mpr ⟨hb, ?_⟩
          rw [← hd_span, ← hu, Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
          exact ⟨↑u⁻¹, Units.inv_mul u⟩
        have hlt := hI ▸ span_op_lt_span_op_of_mul hb hb₁ hd_nunit
        rw [ha₁, hb₁, rightFrac_mul_cancel a₁ b₁ hd0]
        exact ih _ hlt b₁ hb₁0 rfl a₁
  exact hmain _ b₀ hb₀ rfl a₀

end WithOreSet

end PartialFractionDecomposition

/-! ### 6. Concrete Positive and Negative Examples over $\mathbb{Z}$ -/

section IntWitnesses

/-- $6 \in \mathbb{Z}$ is right decomposable via $6 = 3 \cdot 2 = 2 \cdot 3$ with
$\mathbb{Z} \cdot 2 + \mathbb{Z} \cdot 3 = \mathbb{Z}$. -/
theorem isRightDecomposable_six_int : IsRightDecomposable (6 : ℤ) := by
  refine isRightDecomposable_iff.mpr ⟨3, 2, 2, 3, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  all_goals first
    | (intro h; simp [Int.isUnit_iff] at h)
    | exact sup_span_singleton_eq_top_iff.mpr ⟨-1, 1, by decide⟩

/-- $6 \in \mathbb{Z}$ is not right indecomposable. -/
theorem not_isRightIndecomposable_six_int : ¬ IsRightIndecomposable (6 : ℤ) :=
  fun h ↦ h.not_isRightDecomposable isRightDecomposable_six_int

/-- $2 \in \mathbb{Z}$ is right indecomposable. -/
theorem isRightIndecomposable_two_int : IsRightIndecomposable (2 : ℤ) :=
  isRightIndecomposable_of_irreducible Int.prime_two.irreducible

/-- $3 \in \mathbb{Z}$ is right indecomposable. -/
theorem isRightIndecomposable_three_int : IsRightIndecomposable (3 : ℤ) :=
  isRightIndecomposable_of_irreducible Int.prime_three.irreducible

/-- $4 = 2^2 \in \mathbb{Z}$ is right indecomposable despite being reducible. -/
theorem isRightIndecomposable_four_int : IsRightIndecomposable (4 : ℤ) := by
  refine isRightIndecomposable_iff.mpr ⟨by decide, ?_⟩
  rintro ⟨b₁, c₁, b₂, c₂, _, hc₁, _, hc₂, h₁, h₂, hsup⟩
  have h2c : ∀ c : ℤ, ¬ IsUnit c → (∃ b, (4 : ℤ) = b * c) → (2 : ℤ) ∣ c := by
    intro c hc ⟨b, hbc⟩
    have hdvd : c.natAbs ∣ 4 :=
      Int.natAbs_dvd_natAbs.mpr (⟨b, by rw [hbc, mul_comm]⟩ : c ∣ (4 : ℤ))
    have hle : c.natAbs ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : c.natAbs ≠ 1 := fun h ↦ hc (Int.isUnit_iff_natAbs_eq.mpr h)
    exact Int.ofNat_dvd_left.mpr
      ((by decide : ∀ n ≤ 4, n ∣ 4 → n ≠ 1 → 2 ∣ n) c.natAbs hle hdvd hne1)
  obtain ⟨k₁, rfl⟩ := h2c c₁ hc₁ ⟨b₁, h₁⟩
  obtain ⟨k₂, rfl⟩ := h2c c₂ hc₂ ⟨b₂, h₂⟩
  rcases sup_span_singleton_eq_top_iff.mp hsup with ⟨x, y, hxy⟩
  have heq : 2 * (x * k₁ + y * k₂) = 1 := by
    calc
      2 * (x * k₁ + y * k₂) = x * (2 * k₁) + y * (2 * k₂) := by ring
      _ = 1 := hxy
  omega

/-- The fraction $(1, 6)$ over $\mathbb{Z}$ is reduced. -/
theorem isReducedFrac_one_six_int : IsReducedFrac (1 : ℤ) 6 :=
  isReducedFrac_iff_exists_mul_add_mul.mpr ⟨by decide, 1, 0, by decide⟩

/-- The fraction $(2, 6)$ over $\mathbb{Z}$ is not reduced. -/
theorem not_isReducedFrac_two_six_int : ¬ IsReducedFrac (2 : ℤ) 6 := by
  rw [isReducedFrac_iff_exists_mul_add_mul]
  rintro ⟨_, x, y, hxy⟩
  omega

/-- Partial fraction identity $\frac{1}{6} = \frac{-1}{2} + \frac{2}{3}$ in `GoldieQuotient ℤ`. -/
theorem rightFrac_one_six_int_eq :
    rightFrac (1 : ℤ) 6 = rightFrac (-1 : ℤ) 2 + rightFrac (2 : ℤ) 3 := by
  have h1 : rightFrac (-1 : ℤ) 2 = rightFrac (-3 : ℤ) 6 := by
    simpa using (rightFrac_mul_cancel (-1 : ℤ) 2 (c := 3) (by decide)).symm
  have h2 : rightFrac (2 : ℤ) 3 = rightFrac (4 : ℤ) 6 := by
    simpa using (rightFrac_mul_cancel (2 : ℤ) 3 (c := 2) (by decide)).symm
  rw [h1, h2, rightFrac_add_common_right]
  norm_num

end IntWitnesses

end NoncommutativePID
