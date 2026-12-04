module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

/-!
# Half-Period Branch Values, Vieta Identities, and the Lemniscatic Lattice for Weierstrass `℘`

For a complex period pair `L = (ω₁, ω₂)` spanning the lattice `Λ = ℤ ω₁ + ℤ ω₂`, the three
canonical half-periods `ω₁ / 2`, `ω₂ / 2`, and `(ω₁ + ω₂) / 2` represent the nontrivial
`2`-torsion points of the complex torus `ℂ / Λ`. Because `℘'[L]` is odd and `Λ`-periodic, it
vanishes at all three half-periods, so their images `e₁`, `e₂`, `e₃` under `℘[L]` are the three
pairwise distinct roots of the Weierstrass cubic `4 X³ - g₂ X - g₃`.

This module develops:
1. the half-periods `halfPeriod₁`, `halfPeriod₂`, `halfPeriod₃`, their lattice-avoidance and
   doubling properties, vanishing of `℘'[L]`, and distinctness of the branch values `e₁`, `e₂`,
   `e₃`;
2. the polynomial factorization `4 X³ - g₂ X - g₃ = 4 (X - e₁)(X - e₂)(X - e₃)` over `ℂ[X]`,
   Vieta identities expressing `g₂`, `g₃`, and the discriminant `g₂³ - 27 g₃²` in terms of
   `e₁, e₂, e₃`, the factored Weierstrass differential equation, the third-order derivative
   `℘''' = 12 ℘ ℘'`, and the exact characterization of the vanishing locus of `℘'[L]`;
3. the lemniscatic (square-lattice) period pair `PeriodPair.lemniscatic` with periods `1` and `i`
   (spanning the same Gaussian-integer lattice as `UpperHalfPlane.I.periodPair`), its
   quarter-turn symmetries under multiplication by `i`, and its invariants `g₃ = 0`, `g₂ ≠ 0`,
   `j = 1728`, `e₃ = 0`, `e₂ = -e₁`, `e₁ ≠ 0`, and `g₂ = 4 e₁²`.

## Main declarations

* `PeriodPair.halfPeriod₁`, `PeriodPair.halfPeriod₂`, `PeriodPair.halfPeriod₃`,
  `PeriodPair.halfPeriod₁_def`, `PeriodPair.halfPeriod₂_def`, `PeriodPair.halfPeriod₃_def`: the
  three canonical half-periods `ω₁ / 2`, `ω₂ / 2`, `(ω₁ + ω₂) / 2`.
* `PeriodPair.halfPeriod₁_notMem_lattice`, `PeriodPair.halfPeriod₂_notMem_lattice`,
  `PeriodPair.halfPeriod₃_notMem_lattice`, `PeriodPair.halfPeriod₁_sub_halfPeriod₂_notMem_lattice`,
  `PeriodPair.halfPeriod₂_sub_halfPeriod₃_notMem_lattice`,
  `PeriodPair.halfPeriod₃_sub_halfPeriod₁_notMem_lattice`, `PeriodPair.two_mul_halfPeriod₁_mem`,
  `PeriodPair.two_mul_halfPeriod₂_mem`, `PeriodPair.two_mul_halfPeriod₃_mem`: lattice avoidance,
  pairwise incongruence modulo `Λ`, and doubling into `Λ`.
* `PeriodPair.derivWeierstrassP_halfPeriod₁`, `PeriodPair.derivWeierstrassP_halfPeriod₂`,
  `PeriodPair.derivWeierstrassP_halfPeriod₃`: vanishing of `℘'[L]` at the three half-periods.
* `PeriodPair.e₁`, `PeriodPair.e₂`, `PeriodPair.e₃`, `PeriodPair.e₁_def`, `PeriodPair.e₂_def`,
  `PeriodPair.e₃_def`, `PeriodPair.e₁_ne_e₂`, `PeriodPair.e₂_ne_e₃`, `PeriodPair.e₃_ne_e₁`,
  `PeriodPair.isRoot_weierstrassCubic_e₁`, `PeriodPair.isRoot_weierstrassCubic_e₂`,
  `PeriodPair.isRoot_weierstrassCubic_e₃`: the three distinct Weierstrass branch values and their
  cubic root equations.
* `PeriodPair.weierstrassCubic_eq_four_mul`: factorization
  `4 X³ - g₂ X - g₃ = 4 (X - e₁)(X - e₂)(X - e₃)` in `ℂ[X]`.
* `PeriodPair.e₁_add_e₂_add_e₃`, `PeriodPair.g₂_eq_neg_four_mul`, `PeriodPair.g₂_eq_four_mul_sq`,
  `PeriodPair.g₂_eq_two_mul_sum_sq`, `PeriodPair.g₃_eq_four_mul`,
  `PeriodPair.discriminant_eq_sixteen_mul_sq`, `PeriodPair.derivWeierstrassP_sq_eq_four_mul`:
  Vieta formulas, discriminant factorization, and factored Weierstrass differential equation.
* `PeriodPair.hasDerivAt_six_mul_weierstrassP_sq_sub`,
  `PeriodPair.hasDerivAt_deriv_derivWeierstrassP`: third-order Weierstrass derivative
  `℘''' = 12 ℘ ℘'` off the lattice.
* `PeriodPair.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice`,
  `PeriodPair.derivWeierstrassP_eq_zero_iff_weierstrassP_eq`: exact characterizations of the zeros
  of `℘'[L]` off the lattice.
* `PeriodPair.lemniscatic`, `PeriodPair.lemniscatic_ω₁`, `PeriodPair.lemniscatic_ω₂`,
  `PeriodPair.lemniscatic_lattice_eq_periodPair_I`, `PeriodPair.lemniscatic_I_mul_mem_lattice`,
  `PeriodPair.weierstrassP_lemniscatic_I_mul`, `PeriodPair.derivWeierstrassP_lemniscatic_I_mul`,
  `PeriodPair.lemniscatic_g₃`, `PeriodPair.lemniscatic_g₂_ne_zero`, `PeriodPair.lemniscatic_j`,
  `PeriodPair.lemniscatic_e₃`, `PeriodPair.lemniscatic_e₂`, `PeriodPair.lemniscatic_e₁_ne_zero`,
  `PeriodPair.lemniscatic_g₂_eq_four_mul_e₁_sq`: the square-lattice period pair and its
  quarter-turn symmetry and invariants.
-/

@[expose] public noncomputable section

open Complex Filter Polynomial Topology WeierstrassCurve

namespace PeriodPair

/-! ### Half-periods and branch values `e₁, e₂, e₃` -/

section HalfPeriods

variable (L : PeriodPair)

/-- The first canonical half-period `ω₁ / 2` of a period pair `L`. -/
def halfPeriod₁ : ℂ := L.ω₁ / 2

/-- The second canonical half-period `ω₂ / 2` of a period pair `L`. -/
def halfPeriod₂ : ℂ := L.ω₂ / 2

/-- The third canonical half-period `(ω₁ + ω₂) / 2` of a period pair `L`. -/
def halfPeriod₃ : ℂ := (L.ω₁ + L.ω₂) / 2

/-- Definitional unfolding of `PeriodPair.halfPeriod₁`. -/
lemma halfPeriod₁_def : L.halfPeriod₁ = L.ω₁ / 2 := rfl

/-- Definitional unfolding of `PeriodPair.halfPeriod₂`. -/
lemma halfPeriod₂_def : L.halfPeriod₂ = L.ω₂ / 2 := rfl

/-- Definitional unfolding of `PeriodPair.halfPeriod₃`. -/
lemma halfPeriod₃_def : L.halfPeriod₃ = (L.ω₁ + L.ω₂) / 2 := rfl

/-- The first half-period does not lie in the period lattice. -/
lemma halfPeriod₁_notMem_lattice : L.halfPeriod₁ ∉ L.lattice :=
  L.ω₁_div_two_notMem_lattice

/-- The second half-period does not lie in the period lattice. -/
lemma halfPeriod₂_notMem_lattice : L.halfPeriod₂ ∉ L.lattice :=
  L.ω₂_div_two_notMem_lattice

/-- The third half-period `(ω₁ + ω₂) / 2` does not lie in the period lattice. -/
lemma halfPeriod₃_notMem_lattice : L.halfPeriod₃ ∉ L.lattice := by
  have h : (((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂) = L.halfPeriod₃ := by
    rw [halfPeriod₃_def]
    push_cast
    ring
  rw [← h]
  exact (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)

/-- The first two half-periods are incongruent modulo the period lattice. -/
lemma halfPeriod₁_sub_halfPeriod₂_notMem_lattice :
    L.halfPeriod₁ - L.halfPeriod₂ ∉ L.lattice := by
  have h : (((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((-1 / 2 : ℚ) : ℂ) * L.ω₂) =
      L.halfPeriod₁ - L.halfPeriod₂ := by
    rw [halfPeriod₁_def, halfPeriod₂_def]
    push_cast
    ring
  rw [← h]
  exact (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).not.mpr (by norm_num)

/-- The second and third half-periods are incongruent modulo the period lattice. -/
lemma halfPeriod₂_sub_halfPeriod₃_notMem_lattice :
    L.halfPeriod₂ - L.halfPeriod₃ ∉ L.lattice := by
  have h : L.halfPeriod₂ - L.halfPeriod₃ = -L.halfPeriod₁ := by
    rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]
    ring
  rw [h, neg_mem_iff]
  exact L.halfPeriod₁_notMem_lattice

/-- The third and first half-periods are incongruent modulo the period lattice. -/
lemma halfPeriod₃_sub_halfPeriod₁_notMem_lattice :
    L.halfPeriod₃ - L.halfPeriod₁ ∉ L.lattice := by
  have h : L.halfPeriod₃ - L.halfPeriod₁ = L.halfPeriod₂ := by
    rw [halfPeriod₁_def, halfPeriod₂_def, halfPeriod₃_def]
    ring
  rw [h]
  exact L.halfPeriod₂_notMem_lattice

/-- Twice the first half-period lies in the period lattice. -/
lemma two_mul_halfPeriod₁_mem : 2 * L.halfPeriod₁ ∈ L.lattice := by
  rw [halfPeriod₁_def, mul_div_cancel₀ _ two_ne_zero]
  exact L.ω₁_mem_lattice

/-- Twice the second half-period lies in the period lattice. -/
lemma two_mul_halfPeriod₂_mem : 2 * L.halfPeriod₂ ∈ L.lattice := by
  rw [halfPeriod₂_def, mul_div_cancel₀ _ two_ne_zero]
  exact L.ω₂_mem_lattice

/-- Twice the third half-period lies in the period lattice. -/
lemma two_mul_halfPeriod₃_mem : 2 * L.halfPeriod₃ ∈ L.lattice := by
  rw [halfPeriod₃_def, mul_div_cancel₀ _ two_ne_zero]
  exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice

private lemma derivWeierstrassP_eq_zero_of_two_mul_mem {z : ℂ} (hz : 2 * z ∈ L.lattice) :
    ℘'[L] z = 0 := by
  have h : -z + (⟨2 * z, hz⟩ : L.lattice) = z := by
    change -z + 2 * z = z
    ring
  have hodd : ℘'[L] z = -℘'[L] z := by
    calc
      ℘'[L] z = ℘'[L] (-z + (⟨2 * z, hz⟩ : L.lattice)) := by rw [h]
      _ = ℘'[L] (-z) := L.derivWeierstrassP_add_coe (-z) ⟨2 * z, hz⟩
      _ = -℘'[L] z := L.derivWeierstrassP_neg z
  exact CharZero.eq_neg_self_iff.mp hodd

/-- `℘'[L]` vanishes at the first half-period `ω₁ / 2`. -/
@[simp]
lemma derivWeierstrassP_halfPeriod₁ : ℘'[L] L.halfPeriod₁ = 0 :=
  L.derivWeierstrassP_eq_zero_of_two_mul_mem L.two_mul_halfPeriod₁_mem

/-- `℘'[L]` vanishes at the second half-period `ω₂ / 2`. -/
@[simp]
lemma derivWeierstrassP_halfPeriod₂ : ℘'[L] L.halfPeriod₂ = 0 :=
  L.derivWeierstrassP_eq_zero_of_two_mul_mem L.two_mul_halfPeriod₂_mem

/-- `℘'[L]` vanishes at the third half-period `(ω₁ + ω₂) / 2`. -/
@[simp]
lemma derivWeierstrassP_halfPeriod₃ : ℘'[L] L.halfPeriod₃ = 0 :=
  L.derivWeierstrassP_eq_zero_of_two_mul_mem L.two_mul_halfPeriod₃_mem

/-- The first Weierstrass branch value `e₁ = ℘[L](ω₁ / 2)`. -/
def e₁ : ℂ := ℘[L] L.halfPeriod₁

/-- The second Weierstrass branch value `e₂ = ℘[L](ω₂ / 2)`. -/
def e₂ : ℂ := ℘[L] L.halfPeriod₂

/-- The third Weierstrass branch value `e₃ = ℘[L]((ω₁ + ω₂) / 2)`. -/
def e₃ : ℂ := ℘[L] L.halfPeriod₃

/-- Definitional unfolding of `PeriodPair.e₁`. -/
lemma e₁_def : L.e₁ = ℘[L] L.halfPeriod₁ := rfl

/-- Definitional unfolding of `PeriodPair.e₂`. -/
lemma e₂_def : L.e₂ = ℘[L] L.halfPeriod₂ := rfl

/-- Definitional unfolding of `PeriodPair.e₃`. -/
lemma e₃_def : L.e₃ = ℘[L] L.halfPeriod₃ := rfl

private lemma weierstrassP_ne_of_deriv_eq_zero {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hdz : ℘'[L] z = 0) (hdw : ℘'[L] w = 0) (hzw : z - w ∉ L.lattice) :
    ℘[L] z ≠ ℘[L] w := by
  intro heq
  have hpt : L.weierstrassPoint z = L.weierstrassPoint w := by
    rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hw]
    simp [heq, hdz, hdw]
  have hq : (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = QuotientAddGroup.mk w := by
    apply L.weierstrassPointEquiv.injective
    simpa [weierstrassPointEquiv_mk] using hpt
  rw [QuotientAddGroup.eq] at hq
  have hmem : z - w ∈ L.lattice := by
    have hneg : -(-z + w) ∈ L.lattice := neg_mem hq
    simpa [sub_eq_add_neg, add_comm] using hneg
  exact hzw hmem

/-- The branch values `e₁` and `e₂` are distinct. -/
lemma e₁_ne_e₂ : L.e₁ ≠ L.e₂ :=
  L.weierstrassP_ne_of_deriv_eq_zero L.halfPeriod₁_notMem_lattice L.halfPeriod₂_notMem_lattice
    L.derivWeierstrassP_halfPeriod₁ L.derivWeierstrassP_halfPeriod₂
    L.halfPeriod₁_sub_halfPeriod₂_notMem_lattice

/-- The branch values `e₂` and `e₃` are distinct. -/
lemma e₂_ne_e₃ : L.e₂ ≠ L.e₃ :=
  L.weierstrassP_ne_of_deriv_eq_zero L.halfPeriod₂_notMem_lattice L.halfPeriod₃_notMem_lattice
    L.derivWeierstrassP_halfPeriod₂ L.derivWeierstrassP_halfPeriod₃
    L.halfPeriod₂_sub_halfPeriod₃_notMem_lattice

/-- The branch values `e₃` and `e₁` are distinct. -/
lemma e₃_ne_e₁ : L.e₃ ≠ L.e₁ :=
  L.weierstrassP_ne_of_deriv_eq_zero L.halfPeriod₃_notMem_lattice L.halfPeriod₁_notMem_lattice
    L.derivWeierstrassP_halfPeriod₃ L.derivWeierstrassP_halfPeriod₁
    L.halfPeriod₃_sub_halfPeriod₁_notMem_lattice

private lemma isRoot_weierstrassCubic_of_deriv_eq_zero {z : ℂ} (hz : z ∉ L.lattice)
    (hdz : ℘'[L] z = 0) :
    (4 * X ^ 3 - C L.g₂ * X - C L.g₃).IsRoot (℘[L] z) := by
  rw [Polynomial.IsRoot.def]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hdz] at hsq
  linear_combination -hsq

/-- `e₁` is a root of the Weierstrass cubic `4 X³ - g₂ X - g₃`. -/
lemma isRoot_weierstrassCubic_e₁ :
    (4 * X ^ 3 - C L.g₂ * X - C L.g₃).IsRoot L.e₁ :=
  L.isRoot_weierstrassCubic_of_deriv_eq_zero L.halfPeriod₁_notMem_lattice
    L.derivWeierstrassP_halfPeriod₁

/-- `e₂` is a root of the Weierstrass cubic `4 X³ - g₂ X - g₃`. -/
lemma isRoot_weierstrassCubic_e₂ :
    (4 * X ^ 3 - C L.g₂ * X - C L.g₃).IsRoot L.e₂ :=
  L.isRoot_weierstrassCubic_of_deriv_eq_zero L.halfPeriod₂_notMem_lattice
    L.derivWeierstrassP_halfPeriod₂

/-- `e₃` is a root of the Weierstrass cubic `4 X³ - g₂ X - g₃`. -/
lemma isRoot_weierstrassCubic_e₃ :
    (4 * X ^ 3 - C L.g₂ * X - C L.g₃).IsRoot L.e₃ :=
  L.isRoot_weierstrassCubic_of_deriv_eq_zero L.halfPeriod₃_notMem_lattice
    L.derivWeierstrassP_halfPeriod₃

end HalfPeriods

/-! ### Vieta identities, discriminant, and factored Weierstrass ODE -/

section VietaAndODE

variable (L : PeriodPair)

private lemma expanded_factored_cubic :
    (4 * (X - C L.e₁) * (X - C L.e₂) * (X - C L.e₃) : ℂ[X]) =
      C 4 * X ^ 3 + C (-4 * (L.e₁ + L.e₂ + L.e₃)) * X ^ 2 +
      C (4 * (L.e₁ * L.e₂ + L.e₂ * L.e₃ + L.e₃ * L.e₁)) * X +
      C (-4 * L.e₁ * L.e₂ * L.e₃) := by
  simp only [map_add, map_mul, map_neg, map_ofNat]
  ring

/-- Factorization of the Weierstrass cubic polynomial over `ℂ[X]` in terms of `e₁, e₂, e₃`:
`4 X³ - g₂ X - g₃ = 4 (X - e₁) (X - e₂) (X - e₃)`. -/
theorem weierstrassCubic_eq_four_mul :
    (4 * X ^ 3 - C L.g₂ * X - C L.g₃ : ℂ[X]) =
      4 * (X - C L.e₁) * (X - C L.e₂) * (X - C L.e₃) := by
  set p : ℂ[X] := 4 * X ^ 3 - C L.g₂ * X - C L.g₃
  set q : ℂ[X] := 4 * (X - C L.e₁) * (X - C L.e₂) * (X - C L.e₃)
  set r : ℂ[X] := p - q
  have hr_eq : r = C (4 * (L.e₁ + L.e₂ + L.e₃)) * X ^ 2 +
      C (-L.g₂ - 4 * (L.e₁ * L.e₂ + L.e₂ * L.e₃ + L.e₃ * L.e₁)) * X +
      C (-L.g₃ + 4 * L.e₁ * L.e₂ * L.e₃) := by
    simp only [r, p, q, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hdeg : r.natDegree ≤ 2 := by
    rw [hr_eq]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hr1 : r.IsRoot L.e₁ := by
    rw [Polynomial.IsRoot.def, eval_sub, L.isRoot_weierstrassCubic_e₁.eq_zero]
    simp [q]
  have hr2 : r.IsRoot L.e₂ := by
    rw [Polynomial.IsRoot.def, eval_sub, L.isRoot_weierstrassCubic_e₂.eq_zero]
    simp [q]
  have hr3 : r.IsRoot L.e₃ := by
    rw [Polynomial.IsRoot.def, eval_sub, L.isRoot_weierstrassCubic_e₃.eq_zero]
    simp [q]
  have hr0 : r = 0 := by
    by_contra hne
    have hcard : 3 ≤ r.roots.card := by
      have hsub : ({L.e₁, L.e₂, L.e₃} : Finset ℂ).val ≤ r.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro x hx
        simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Polynomial.mem_roots hne]
        rcases hx with rfl | rfl | rfl
        · exact hr1
        · exact hr2
        · exact hr3
      have h3 : ({L.e₁, L.e₂, L.e₃} : Finset ℂ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [L.e₂_ne_e₃]
        · simp [L.e₁_ne_e₂, L.e₃_ne_e₁.symm]
      exact h3 ▸ Multiset.card_le_card hsub
    have hle : r.roots.card ≤ 2 := (Polynomial.card_roots' r).trans hdeg
    omega
  exact sub_eq_zero.mp hr0

/-- The three Weierstrass branch values sum to zero: `e₁ + e₂ + e₃ = 0`. -/
theorem e₁_add_e₂_add_e₃ : L.e₁ + L.e₂ + L.e₃ = 0 := by
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff 2) L.weierstrassCubic_eq_four_mul
  rw [L.expanded_factored_cubic] at h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    show (4 * X ^ 3 : ℂ[X]).coeff 2 = 0 by simp] at h
  norm_num at h
  exact h

/-- Vieta identity `g₂ = -4 (e₁ e₂ + e₂ e₃ + e₃ e₁)`. -/
theorem g₂_eq_neg_four_mul : L.g₂ = -4 * (L.e₁ * L.e₂ + L.e₂ * L.e₃ + L.e₃ * L.e₁) := by
  have h := congrArg (fun p : ℂ[X] ↦ p.coeff 1) L.weierstrassCubic_eq_four_mul
  rw [L.expanded_factored_cubic] at h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    show (4 * X ^ 3 : ℂ[X]).coeff 1 = 0 by simp] at h
  norm_num at h
  linear_combination -h

/-- Vieta identity `g₂ = 4 (e₁² + e₁ e₂ + e₂²)`. -/
theorem g₂_eq_four_mul_sq : L.g₂ = 4 * (L.e₁ ^ 2 + L.e₁ * L.e₂ + L.e₂ ^ 2) := by
  linear_combination L.g₂_eq_neg_four_mul - 4 * (L.e₁ + L.e₂) * L.e₁_add_e₂_add_e₃

/-- Symmetric quadratic Vieta identity `g₂ = 2 (e₁² + e₂² + e₃²)`. -/
theorem g₂_eq_two_mul_sum_sq : L.g₂ = 2 * (L.e₁ ^ 2 + L.e₂ ^ 2 + L.e₃ ^ 2) := by
  linear_combination L.g₂_eq_neg_four_mul - 2 * (L.e₁ + L.e₂ + L.e₃) * L.e₁_add_e₂_add_e₃

/-- Vieta identity `g₃ = 4 e₁ e₂ e₃`. -/
theorem g₃_eq_four_mul : L.g₃ = 4 * L.e₁ * L.e₂ * L.e₃ := by
  have h0 := congrArg (Polynomial.eval 0) L.weierstrassCubic_eq_four_mul
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C] at h0
  linear_combination -h0

/-- Discriminant factorization `g₂³ - 27 g₃² = 16 ((e₁ - e₂)(e₂ - e₃)(e₃ - e₁))²`. -/
theorem discriminant_eq_sixteen_mul_sq :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 16 * ((L.e₁ - L.e₂) * (L.e₂ - L.e₃) * (L.e₃ - L.e₁)) ^ 2 := by
  rw [L.g₂_eq_neg_four_mul, L.g₃_eq_four_mul]
  have hsum : L.e₃ = -(L.e₁ + L.e₂) := by linear_combination L.e₁_add_e₂_add_e₃
  rw [hsum]
  ring

/-- Factored Weierstrass differential equation off the lattice:
`℘'(z)² = 4 (℘(z) - e₁) (℘(z) - e₂) (℘(z) - e₃)`. -/
theorem derivWeierstrassP_sq_eq_four_mul {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z ^ 2 = 4 * (℘[L] z - L.e₁) * (℘[L] z - L.e₂) * (℘[L] z - L.e₃) := by
  rw [L.derivWeierstrassP_sq z hz]
  have h := congrArg (Polynomial.eval (℘[L] z)) L.weierstrassCubic_eq_four_mul
  simpa only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C] using h

/-- Off the lattice, `w ↦ 6 ℘[L](w)² - g₂ / 2` has derivative `12 ℘[L](z) ℘'[L](z)` at `z`. -/
theorem hasDerivAt_six_mul_weierstrassP_sq_sub {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ 6 * ℘[L] w ^ 2 - L.g₂ / 2) (12 * ℘[L] z * ℘'[L] z) z := by
  convert (((L.hasDerivAt_weierstrassP hz).pow 2).const_mul 6).sub_const (L.g₂ / 2) using 1
  ring

/-- Third-order Weierstrass derivative off the lattice:
`deriv ℘'[L]` has derivative `12 ℘[L](z) ℘'[L](z)` at `z`. -/
theorem hasDerivAt_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (deriv ℘'[L]) (12 * ℘[L] z * ℘'[L] z) z := by
  refine (L.hasDerivAt_six_mul_weierstrassP_sq_sub hz).congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  exact L.deriv_derivWeierstrassP hw

/-- Off the lattice, `℘'[L](z) = 0` if and only if `2 z ∈ Λ`. -/
theorem derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  refine ⟨fun hdz ↦ ?_, L.derivWeierstrassP_eq_zero_of_two_mul_mem⟩
  have hpt : L.weierstrassPoint (2 * z) = 0 := by
    rw [two_mul, L.weierstrassPoint_add]
    have hneg : L.weierstrassPoint (-z) = L.weierstrassPoint z := by
      rw [L.weierstrassPoint_of_notMem (by simpa using hz), L.weierstrassPoint_of_notMem hz]
      simp [weierstrassP_neg, derivWeierstrassP_neg, hdz]
    calc
      L.weierstrassPoint z + L.weierstrassPoint z
          = L.weierstrassPoint (-z) + L.weierstrassPoint z := by rw [hneg]
      _ = -L.weierstrassPoint z + L.weierstrassPoint z := by rw [L.weierstrassPoint_neg]
      _ = 0 := neg_add_cancel _
  exact L.weierstrassPoint_eq_zero_iff.mp hpt

/-- Off the lattice, `℘'[L](z) = 0` if and only if `℘[L](z)` equals one of the three branch values
`e₁`, `e₂`, or `e₃`. -/
theorem derivWeierstrassP_eq_zero_iff_weierstrassP_eq {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ ℘[L] z = L.e₁ ∨ ℘[L] z = L.e₂ ∨ ℘[L] z = L.e₃ := by
  have hsq := L.derivWeierstrassP_sq_eq_four_mul hz
  constructor
  · intro hdz
    rw [hdz, zero_pow two_ne_zero, eq_comm] at hsq
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero] at hsq
    rcases hsq with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have h0 : ℘'[L] z ^ 2 = 0 := by
      rw [hsq]
      rcases h with h | h | h <;> simp [h]
    exact sq_eq_zero_iff.mp h0

end VietaAndODE

/-! ### The lemniscatic (square-lattice) period pair -/

section Lemniscatic

/-- The lemniscatic (square-lattice) period pair with periods `ω₁ = 1` and `ω₂ = i`, spanning the
Gaussian-integer lattice `ℤ + ℤ i`. -/
def lemniscatic : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      sub_zero, add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨hre, him⟩

/-- The first period of `PeriodPair.lemniscatic` is `1`. -/
@[simp]
lemma lemniscatic_ω₁ : lemniscatic.ω₁ = 1 := rfl

/-- The second period of `PeriodPair.lemniscatic` is `i`. -/
@[simp]
lemma lemniscatic_ω₂ : lemniscatic.ω₂ = Complex.I := rfl

/-- `PeriodPair.lemniscatic` spans the same Gaussian-integer lattice as
`UpperHalfPlane.I.periodPair`. -/
lemma lemniscatic_lattice_eq_periodPair_I :
    lemniscatic.lattice = UpperHalfPlane.I.periodPair.lattice := by
  simp only [lattice, lemniscatic_ω₁, lemniscatic_ω₂, UpperHalfPlane.periodPair_ω₁,
    UpperHalfPlane.periodPair_ω₂, UpperHalfPlane.coe_I, Set.pair_comm]

private lemma lemniscatic_I_smul_lattice :
    (Units.mk0 Complex.I I_ne_zero • lemniscatic).lattice = lemniscatic.lattice := by
  rw [lattice_smul_eq_of_lattice_eq _ lemniscatic_lattice_eq_periodPair_I,
    UpperHalfPlane.lattice_I_smul_periodPair_I, ← lemniscatic_lattice_eq_periodPair_I]

/-- The Gaussian-integer lattice of `PeriodPair.lemniscatic` is invariant under multiplication by
`i`. -/
lemma lemniscatic_I_mul_mem_lattice (z : ℂ) :
    z ∈ lemniscatic.lattice ↔ Complex.I * z ∈ lemniscatic.lattice := by
  have h := lemniscatic.mul_mem_lattice_smul_iff (Units.mk0 Complex.I I_ne_zero) (x := z)
  rw [lemniscatic_I_smul_lattice, Units.val_mk0] at h
  exact h.symm

/-- Quarter-turn symmetry of `℘` on the lemniscatic lattice: `℘(i z) = -℘(z)`. -/
theorem weierstrassP_lemniscatic_I_mul (z : ℂ) :
    ℘[lemniscatic] (Complex.I * z) = -℘[lemniscatic] z := by
  have h := lemniscatic.weierstrassP_smul (Units.mk0 Complex.I I_ne_zero) z
  rw [weierstrassP_eq_of_lattice_eq lemniscatic_I_smul_lattice, Units.val_mk0, I_sq,
    div_neg, div_one] at h
  exact h

/-- Quarter-turn symmetry of `℘'` on the lemniscatic lattice: `℘'(i z) = i ℘'(z)`. -/
theorem derivWeierstrassP_lemniscatic_I_mul (z : ℂ) :
    ℘'[lemniscatic] (Complex.I * z) = Complex.I * ℘'[lemniscatic] z := by
  have h := lemniscatic.derivWeierstrassP_smul (Units.mk0 Complex.I I_ne_zero) z
  rw [derivWeierstrassP_eq_of_lattice_eq lemniscatic_I_smul_lattice, Units.val_mk0] at h
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [pow_succ, I_sq]
    ring
  rw [h, hI3]
  have hinv : (-Complex.I : ℂ)⁻¹ = Complex.I := by
    rw [inv_neg, Complex.inv_I, neg_neg]
  rw [div_eq_mul_inv, hinv, mul_comm]

/-- The cubic invariant `g₃` of the lemniscatic lattice vanishes. -/
theorem lemniscatic_g₃ : lemniscatic.g₃ = 0 := by
  have h := lemniscatic.g₃_smul (Units.mk0 Complex.I I_ne_zero)
  rw [(g₂_eq_and_g₃_eq_of_lattice_eq lemniscatic_I_smul_lattice).2, Units.val_mk0] at h
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
    calc
      (Complex.I : ℂ) ^ 6 = ((Complex.I : ℂ) ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [I_sq]
      _ = -1 := by norm_num
  rw [hI6, div_neg, div_one] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- The quadratic invariant `g₂` of the lemniscatic lattice is nonzero. -/
theorem lemniscatic_g₂_ne_zero : lemniscatic.g₂ ≠ 0 := by
  intro hg₂
  apply lemniscatic.weierstrassCurve_Δ_ne_zero
  rw [lemniscatic.weierstrassCurve_Δ, hg₂, lemniscatic_g₃]
  ring

/-- The `j`-invariant of the lemniscatic elliptic curve is `1728`. -/
theorem lemniscatic_j : lemniscatic.weierstrassCurve.j = 1728 :=
  weierstrassCurve_j_eq_1728_iff.mpr lemniscatic_g₃

/-- On the lemniscatic lattice, the third branch value vanishes: `e₃ = 0`. -/
theorem lemniscatic_e₃ : lemniscatic.e₃ = 0 := by
  let l : lemniscatic.lattice := ⟨-1, neg_mem lemniscatic.ω₁_mem_lattice⟩
  have hshift : Complex.I * lemniscatic.halfPeriod₃ = lemniscatic.halfPeriod₃ + (l : ℂ) := by
    simp only [halfPeriod₃_def, lemniscatic_ω₁, lemniscatic_ω₂, l]
    linear_combination I_sq / 2
  have heq : lemniscatic.e₃ = -lemniscatic.e₃ := by
    calc
      lemniscatic.e₃ = ℘[lemniscatic] lemniscatic.halfPeriod₃ := rfl
      _ = ℘[lemniscatic] (lemniscatic.halfPeriod₃ + l) :=
        (lemniscatic.weierstrassP_add_coe _ l).symm
      _ = ℘[lemniscatic] (Complex.I * lemniscatic.halfPeriod₃) := by rw [← hshift]
      _ = -℘[lemniscatic] lemniscatic.halfPeriod₃ :=
        weierstrassP_lemniscatic_I_mul lemniscatic.halfPeriod₃
      _ = -lemniscatic.e₃ := rfl
  exact CharZero.eq_neg_self_iff.mp heq

/-- On the lemniscatic lattice, `e₂ = -e₁`. -/
theorem lemniscatic_e₂ : lemniscatic.e₂ = -lemniscatic.e₁ := by
  linear_combination lemniscatic.e₁_add_e₂_add_e₃ - lemniscatic_e₃

/-- On the lemniscatic lattice, the first branch value `e₁` is nonzero. -/
theorem lemniscatic_e₁_ne_zero : lemniscatic.e₁ ≠ 0 := by
  rw [← lemniscatic_e₃]
  exact lemniscatic.e₃_ne_e₁.symm

/-- On the lemniscatic lattice, `g₂ = 4 e₁²`. -/
theorem lemniscatic_g₂_eq_four_mul_e₁_sq : lemniscatic.g₂ = 4 * lemniscatic.e₁ ^ 2 := by
  rw [lemniscatic.g₂_eq_four_mul_sq, lemniscatic_e₂]
  ring

end Lemniscatic

end PeriodPair
