/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.GrossKeatingInvariant
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kudla–Rapoport Local Intersection Numbers and Unramified Unitary Derivative Comparisons

Develops the exact Kudla–Rapoport local arithmetic intersection numbers `Int(L)` on unramified
unitary Rapoport–Zink spaces `𝒩_n` in ranks `n = 1, 2, 3`, their exact algebraic and analytic
derivative comparisons against local Hermitian representation-density polynomials, the type-3
Deligne–Lusztig Fermat curve negative self-intersection phenomenon and horizontal/vertical
splitting, and global finite-place product derivative localization, following Stephen S. Kudla and
Michael Rapoport (*Special cycles on unitary Shimura varieties I. Unramified local theory*,
*Invent. Math.* **184**, 2011, 629–682), Benedict H. Gross and Kevin Keating (*On the intersection
of modular correspondences*, *Invent. Math.* **112**, 1993, 225–245), Michael Rapoport and Thomas
Zink (*Period Spaces for p-divisible Groups*, Princeton Univ. Press, 1996), Chao Li and Wei Zhang
(*Kudla–Rapoport cycles and derivatives of local densities*, *J. Amer. Math. Soc.* **35**, 2022,
705–797), and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and
Tonghai Yang (*Astérisque* **421**, 2020), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Kudla–Rapoport Local Intersection Multiplicities (`n = 1, 2, 3`)**: Defines the explicit
   local intersection multiplicities `krLocalInt1`, `krLocalInt2`, and `krLocalInt3` in terms of
   sorted fundamental invariants `(a₁ ≤ … ≤ a_n)`. Proves exact scaling shift recurrences
   (`krLocalInt2_succ_succ`), exact agreement `krLocalInt2 q k (k + 1) = krInertMult q k` with the
   inert-prime multiplicity of `BhkryGreenHeight.KudlaRapoportDegree`, universal positivity and
   closed-form geometric identities in rank `2`, the exact rank-3 Deligne–Lusztig Fermat curve
   evaluation `krLocalInt3 q 1 1 1 = 2 + q - q^2` (strictly negative for all `q ≥ 3`), the exact
   horizontal/vertical decomposition `krLocalInt3 q 1 1 c = ((c + 1)/2) * (1 + q) + (1 - q^2)`,
   the stabilized horizontal slope `krHorSlope3` with two-step recurrence
   `krHorSlope3 q (a₁ + 2) (a₂ + 2) = (1 + q) + q^4 * krHorSlope3 q a₁ a₂` and universal
   positivity `0 < krHorSlope3 q a₁ a₂`, the general stabilized splitting
   `krLocalInt3 = krHorInt3 + krVerInt3`, and asymptotic positivity as `a₃ → ∞`.
2. **Exact Algebraic and Analytic Kudla–Rapoport / Li–Zhang Derivative Comparisons**: Proves that
   for every odd-parity sorted Hermitian lattice in ranks `1`, `2`, and `3`, the local intersection
   multiplicity equals the negative central polynomial derivative `-Den_n'(q; a; 1)` identically
   (`krLocalInt1_eq_neg_deriv`, `krLocalInt2_eq_neg_deriv`, `krLocalInt3_eq_neg_deriv`), and that
   the analytic `s = 0` derivative of `localDensityFn (hermDensityPoly_n …) q` equals
   `Real.log q * krLocalInt_n` (`deriv_localDensityFn_herm1_odd`, `deriv_localDensityFn_herm2_odd`,
   `deriv_localDensityFn_herm3_odd`, `krLocalInt2_eq_deriv_div_log`,
   `krLocalInt3_eq_deriv_div_log`).
3. **Global Prime-Product Siegel–Weil / Kudla–Rapoport Derivative Assembly**: Establishes the
   finite-product Leibniz formula at `s = 0` (`hasDerivAt_finset_prod_zero`), single-incoherent-
   place localization (`deriv_finset_prod_single_vanish`), two-incoherent-place vanishing
   (`deriv_finset_prod_two_vanish`), exact global rank-2 and rank-3 derivative assembly
   (`deriv_globalDensityProd_herm2`, `deriv_globalDensityProd_herm3`), and logarithmic arithmetic
   height extraction (`log_height_ratio_single_odd_place`).

## Main definitions

* `krLocalInt1`, `krLocalInt2`, `krLocalInt3`: Kudla–Rapoport local intersection multiplicities on
  unramified unitary Rapoport–Zink spaces in ranks `1`, `2`, and `3`.
* `krHorSlope3`, `krHorInt3`, `krVerInt3`: rank-3 horizontal divisor degree slope and stabilized
  horizontal/vertical arithmetic intersection components.

## Main results

* `krLocalInt2_succ_succ`, `krLocalInt2_diag_succ_eq_krInertMult`, `krLocalInt2_pos`,
  `krLocalInt2_add_two_right`, `krLocalInt2_sub_one_sq_closed_form`.
* `krLocalInt3_one_one_one`, `krLocalInt3_one_one_one_neg`, `krLocalInt3_one_one_odd`,
  `krLocalInt3_add_two_right`, `krHorSlope3_add_two`, `krHorSlope3_pos`,
  `krLocalInt3_eq_hor_add_ver`, `krLocalInt3_asymptotic_pos`.
* `krLocalInt1_eq_neg_deriv`, `krLocalInt2_eq_neg_deriv`, `krLocalInt3_eq_neg_deriv`,
  `deriv_localDensityFn_herm1_odd`, `deriv_localDensityFn_herm2_odd`,
  `deriv_localDensityFn_herm3_odd`, `krLocalInt2_eq_deriv_div_log`,
  `krLocalInt3_eq_deriv_div_log`.
* `hasDerivAt_finset_prod_zero`, `deriv_finset_prod_single_vanish`,
  `deriv_finset_prod_two_vanish`, `deriv_globalDensityProd_herm2`,
  `deriv_globalDensityProd_herm3`, `log_height_ratio_single_odd_place`.

## References

* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, doi:10.1007/s00222-010-0298-z.
* B. H. Gross and K. Keating, *On the intersection of modular correspondences*, Invent. Math.
  **112** (1993), 225–245, doi:10.1007/bf01232433.
* M. Rapoport and T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies
  **141**, Princeton University Press (1996), doi:10.1515/9781400882601.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. **35** (2022), no. 3, 705–797.
-/

public noncomputable section

open Finset Polynomial
open PaperLib.GrossKeatingInvariant
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open scoped BigOperators Real

namespace PaperLib.LocalIntersectionNumber

/-! ### Section 1: Kudla–Rapoport Local Intersection Multiplicities (`n = 1, 2, 3`) -/

section LocalMultiplicities

/-- Rank-1 Kudla–Rapoport local intersection multiplicity `Int_{𝒩₁}(a) = (a + 1) / 2` for a
rank-1 unramified Hermitian lattice `⟨ϖ^a⟩` of odd valuation `a`. -/
@[expose]
def krLocalInt1 (a : ℕ) : ℕ :=
  (a + 1) / 2

@[simp]
theorem krLocalInt1_one : krLocalInt1 1 = 1 := by
  simp [krLocalInt1]

@[simp]
theorem krLocalInt1_two_mul_add_one (m : ℕ) : krLocalInt1 (2 * m + 1) = m + 1 := by
  simp only [krLocalInt1]
  omega

theorem krLocalInt1_add_two (a : ℕ) : krLocalInt1 (a + 2) = krLocalInt1 a + 1 := by
  simp only [krLocalInt1]
  omega

theorem krLocalInt1_pos_of_odd {a : ℕ} (ha : Odd a) : 0 < krLocalInt1 a := by
  rcases ha with ⟨m, rfl⟩
  rw [krLocalInt1_two_mul_add_one]
  omega

/-- Rank-2 Kudla–Rapoport / Gross–Keating local intersection multiplicity
`Int_{𝒩₂}(q; a₁, a₂) = ∑_{k=0}^{a₁} q^k * ((a₁ + a₂ + 1 - 2k) / 2)` for a rank-2 unramified
Hermitian lattice `⟨ϖ^{a₁}, ϖ^{a₂}⟩` with `a₁ ≤ a₂` and `a₁ + a₂` odd. -/
@[expose]
def krLocalInt2 (q : ℤ) (a₁ a₂ : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (a₁ + 1), q ^ k * (((a₁ + a₂ + 1 - 2 * k) / 2 : ℕ) : ℤ)

@[simp]
theorem krLocalInt2_zero_left (q : ℤ) (a₂ : ℕ) :
    krLocalInt2 q 0 a₂ = (krLocalInt1 a₂ : ℤ) := by
  simp [krLocalInt2, krLocalInt1]

theorem krLocalInt2_zero_one (q : ℤ) : krLocalInt2 q 0 1 = 1 := by
  simp

theorem krLocalInt2_one_two (q : ℤ) : krLocalInt2 q 1 2 = 2 + q := by
  simp [krLocalInt2, Finset.sum_range_succ]

/-- **Rank-2 Scaling Shift Recurrence**:
`Int_{𝒩₂}(q; a₁ + 1, a₂ + 1) = Int_{𝒩₁}(a₁ + a₂ + 2) + q * Int_{𝒩₂}(q; a₁, a₂)`. -/
theorem krLocalInt2_succ_succ (q : ℤ) (a₁ a₂ : ℕ) :
    krLocalInt2 q (a₁ + 1) (a₂ + 1) =
      (krLocalInt1 (a₁ + a₂ + 2) : ℤ) + q * krLocalInt2 q a₁ a₂ := by
  rw [krLocalInt2, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero,
    show a₁ + 1 + (a₂ + 1) + 1 = a₁ + a₂ + 2 + 1 by omega]
  rw [add_comm, krLocalInt1, krLocalInt2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : a₁ + a₂ + 2 + 1 - 2 * (k + 1) = a₁ + a₂ + 1 - 2 * k := by omega
  rw [hsub, pow_succ']
  ring

/-- **Bridge to `BhkryGreenHeight.KudlaRapoportDegree`**: along minimal odd-gap pairs `(k, k + 1)`,
`krLocalInt2 (q : ℤ) k (k + 1)` recovers `krInertMult q k` identically. -/
theorem krLocalInt2_diag_succ_eq_krInertMult (q k : ℕ) :
    krLocalInt2 (q : ℤ) k (k + 1) = (krInertMult q k : ℤ) := by
  induction k with
  | zero =>
    simp [krInertMult_zero]
  | succ m ih =>
    rw [krLocalInt2_succ_succ, ih, krInertMult_succ]
    have h1 : krLocalInt1 (m + (m + 1) + 2) = m + 2 := by
      simp only [krLocalInt1]
      omega
    rw [h1]
    push_cast
    ring

/-- **Universal Positivity in Rank 2**: for every residue cardinality `q ≥ 1` and odd-parity
invariants `(a₁, a₂)`, `0 < Int_{𝒩₂}(q; a₁, a₂)`. -/
theorem krLocalInt2_pos {q : ℤ} (hq : 1 ≤ q) {a₁ a₂ : ℕ}
    (hodd : Odd (a₁ + a₂)) : 0 < krLocalInt2 q a₁ a₂ := by
  rw [krLocalInt2]
  have hnonneg :
      ∀ k ∈ Finset.range (a₁ + 1),
        (0 : ℤ) ≤ q ^ k * (((a₁ + a₂ + 1 - 2 * k) / 2 : ℕ) : ℤ) :=
    fun k _ ↦ mul_nonneg (pow_nonneg (by omega) k) (Nat.cast_nonneg _)
  have h0 : 0 ∈ Finset.range (a₁ + 1) := Finset.mem_range.mpr (Nat.succ_pos a₁)
  have hle := Finset.single_le_sum hnonneg h0
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero] at hle
  rcases hodd with ⟨m, hm⟩
  omega

/-- **Rank-2 Horizontal Increment Identity**: increasing `a₂ ↦ a₂ + 2` shifts `Int_{𝒩₂}` by the
exact geometric sum `∑_{k=0}^{a₁} q^k` (the degree of the horizontal divisor). -/
theorem krLocalInt2_add_two_right (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    krLocalInt2 q a₁ (a₂ + 2) - krLocalInt2 q a₁ a₂ =
      ∑ k ∈ Finset.range (a₁ + 1), q ^ k := by
  rw [krLocalInt2, krLocalInt2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases hodd with ⟨m, hm⟩
  have hdiv : (a₁ + (a₂ + 2) + 1 - 2 * k) / 2 = (a₁ + a₂ + 1 - 2 * k) / 2 + 1 := by omega
  rw [hdiv, Nat.cast_add, Nat.cast_one]
  ring

/-- Strict monotonicity of `krLocalInt2 q a₁ a₂` under `a₂ ↦ a₂ + 2` for `q ≥ 1`. -/
theorem krLocalInt2_lt_add_two_right {q : ℤ} (hq : 1 ≤ q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    krLocalInt2 q a₁ a₂ < krLocalInt2 q a₁ (a₂ + 2) := by
  have hdiff := krLocalInt2_add_two_right q h12 hodd
  have h0 : 0 ∈ Finset.range (a₁ + 1) := Finset.mem_range.mpr (Nat.succ_pos a₁)
  have hpos : (1 : ℤ) ≤ ∑ k ∈ Finset.range (a₁ + 1), q ^ k := by
    have hle := Finset.single_le_sum (f := fun k ↦ q ^ k)
      (fun k _ ↦ pow_nonneg (by omega) k) h0
    simpa using hle
  linarith

/-- **Closed-Form Geometric Identity in Rank 2**: for `a₁ ≤ a₂` with `a₁ + a₂ = 2m - 1`
(so `m = (a₁ + a₂ + 1) / 2`), `(q - 1)^2 * Int_{𝒩₂}(q; a₁, a₂)` equals
`(m - a₁) * q^(a₁ + 2) - (m - a₁ - 1) * q^(a₁ + 1) - (m + 1) * q + m`. -/
theorem krLocalInt2_sub_one_sq_closed_form (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    (q - 1) ^ 2 * krLocalInt2 q a₁ a₂ =
      (((a₁ + a₂ + 1) / 2 : ℕ) - (a₁ : ℤ)) * q ^ (a₁ + 2) -
        (((a₁ + a₂ + 1) / 2 : ℕ) - (a₁ : ℤ) - 1) * q ^ (a₁ + 1) -
        ((((a₁ + a₂ + 1) / 2 : ℕ) : ℤ) + 1) * q +
        (((a₁ + a₂ + 1) / 2 : ℕ) : ℤ) := by
  rcases hodd with ⟨r, hr⟩
  have hm : (a₁ + a₂ + 1) / 2 = r + 1 := by omega
  have hrew :
      krLocalInt2 q a₁ a₂ = ∑ k ∈ Finset.range (a₁ + 1), q ^ k * (((r + 1 : ℤ) - k)) := by
    rw [krLocalInt2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiv : (a₁ + a₂ + 1 - 2 * k) / 2 = r + 1 - k := by omega
    rw [hdiv]
    have hkr : k ≤ r + 1 := by omega
    rw [Nat.cast_sub hkr, Nat.cast_add, Nat.cast_one]
  rw [hrew, hm, Nat.cast_add, Nat.cast_one]
  clear hrew hm hr h12 a₂
  induction a₁ with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, show n + 1 + 1 = (n + 1) + 1 by omega,
      pow_succ q (n + 2), pow_succ q (n + 1)]
    ring

/-- Rank-3 Kudla–Rapoport / Li–Zhang local intersection multiplicity
`Int_{𝒩₃}(q; a₁, a₂, a₃) = ∑_i ∑_j (-q^2)^i q^j ((a₁ + a₂ + a₃ + 1 - 2i - 2j) / 2)` for a
rank-3 unramified Hermitian lattice with sorted fundamental invariants `0 ≤ a₁ ≤ a₂ ≤ a₃` of
odd total valuation `a₁ + a₂ + a₃`. -/
@[expose]
def krLocalInt3 (q : ℤ) (a₁ a₂ a₃ : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (a₁ + 1),
    ∑ j ∈ Finset.range (hermDensityPoly3Bound a₁ a₂ a₃ i + 1),
      (-q ^ 2) ^ i * q ^ j * (((a₁ + a₂ + a₃ + 1 - 2 * i - 2 * j) / 2 : ℕ) : ℤ)

/-- Boundary reduction from rank 3 to rank 2 when `a₁ = 0`. -/
theorem krLocalInt3_zero_left (q : ℤ) {a₂ a₃ : ℕ} (h23 : a₂ ≤ a₃) :
    krLocalInt3 q 0 a₂ a₃ = krLocalInt2 q a₂ a₃ := by
  simp [krLocalInt3, krLocalInt2, hermDensityPoly3Bound_zero_left h23]

/-- Boundary reduction from rank 3 to rank 1 when `a₁ = a₂ = 0`. -/
@[simp]
theorem krLocalInt3_zero_zero (q : ℤ) (a₃ : ℕ) :
    krLocalInt3 q 0 0 a₃ = (krLocalInt1 a₃ : ℤ) := by
  rw [krLocalInt3_zero_left q (Nat.zero_le a₃), krLocalInt2_zero_left]

/-- **Type-3 Deligne–Lusztig Fermat Curve Evaluation**: for the minimal odd-parity rank-3 lattice
`(1, 1, 1)`, `Int_{𝒩₃}(q; 1, 1, 1) = 2 + q - q^2 = (1 + q) + (1 - q^2)`. -/
theorem krLocalInt3_one_one_one (q : ℤ) :
    krLocalInt3 q 1 1 1 = 2 + q - q ^ 2 := by
  have hb0 : hermDensityPoly3Bound 1 1 1 0 = 1 := by rw [hermDensityPoly3Bound_eq]; omega
  have hb1 : hermDensityPoly3Bound 1 1 1 1 = 0 := by rw [hermDensityPoly3Bound_eq]; omega
  rw [krLocalInt3, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  norm_num
  ring

/-- **Negative Derived Intersection in Rank 3**: for every residue field size `q ≥ 3`, the type-3
Fermat lattice `(1, 1, 1)` has strictly negative derived Kudla–Rapoport intersection multiplicity
`Int_{𝒩₃}(q; 1, 1, 1) < 0` (reflecting the negative self-intersection `1 - q^2` of the
Deligne–Lusztig Fermat curve of degree `q + 1`). -/
theorem krLocalInt3_one_one_one_neg {q : ℤ} (hq : 3 ≤ q) :
    krLocalInt3 q 1 1 1 < 0 := by
  rw [krLocalInt3_one_one_one]
  nlinarith

/-- **Explicit Horizontal + Vertical Decomposition for `(1, 1, c)`**: for every odd `c ≥ 1`,
`Int_{𝒩₃}(q; 1, 1, c) = ((c + 1) / 2) * (1 + q) + (1 - q^2)`, separating the horizontal
intersection `((c + 1) / 2) * (1 + q)` from the vertical Fermat-curve self-intersection
`1 - q^2`. -/
theorem krLocalInt3_one_one_odd (q : ℤ) {c : ℕ} (hc : 1 ≤ c) (hodd : Odd c) :
    krLocalInt3 q 1 1 c = (((c + 1) / 2 : ℕ) : ℤ) * (1 + q) + (1 - q ^ 2) := by
  rcases hodd with ⟨m, rfl⟩
  cases m with
  | zero =>
    have h111 : (2 + q - q ^ 2 : ℤ) = 1 * (1 + q) + (1 - q ^ 2) := by ring
    simpa [krLocalInt3_one_one_one] using h111
  | succ k =>
    have hb0 : hermDensityPoly3Bound 1 1 (2 * (k + 1) + 1) 0 = 2 := by
      rw [hermDensityPoly3Bound_eq]
      omega
    have hb1 : hermDensityPoly3Bound 1 1 (2 * (k + 1) + 1) 1 = 0 := by
      rw [hermDensityPoly3Bound_eq]
      omega
    rw [krLocalInt3, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
    have hd0 : (1 + 1 + (2 * (k + 1) + 1) + 1 - 2 * 0 - 2 * 0) / 2 = k + 3 := by omega
    have hd1 : (1 + 1 + (2 * (k + 1) + 1) + 1 - 2 * 0 - 2 * 1) / 2 = k + 2 := by omega
    have hd2 : (1 + 1 + (2 * (k + 1) + 1) + 1 - 2 * 0 - 2 * 2) / 2 = k + 1 := by omega
    have hd3 : (1 + 1 + (2 * (k + 1) + 1) + 1 - 2 * 1 - 2 * 0) / 2 = k + 2 := by omega
    have hdc : (2 * (k + 1) + 1 + 1) / 2 = k + 2 := by omega
    rw [hd0, hd1, hd2, hd3, hdc]
    push_cast
    ring

/-- Rank-3 stabilized horizontal slope
`krHorSlope3 q a₁ a₂ = ∑_{i=0}^{a₁} (-q^2)^i * ∑_{j=0}^{a₁ + a₂ - 2i} q^j`, equal to the
intersection increment `Int_{𝒩₃}(q; a₁, a₂, a₃ + 2) - Int_{𝒩₃}(q; a₁, a₂, a₃)` for all
`a₃ ≥ a₁ + a₂`. -/
@[expose]
def krHorSlope3 (q : ℤ) (a₁ a₂ : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (a₁ + 1),
    (-q ^ 2) ^ i * ∑ j ∈ Finset.range (a₁ + a₂ - 2 * i + 1), q ^ j

@[simp]
theorem krHorSlope3_zero_left (q : ℤ) (a₂ : ℕ) :
    krHorSlope3 q 0 a₂ = ∑ j ∈ Finset.range (a₂ + 1), q ^ j := by
  simp [krHorSlope3]

/-- For `a₁ = 1` and every `a₂ ≥ 1`, the rank-3 horizontal slope collapses to `1 + q`. -/
theorem krHorSlope3_one_left (q : ℤ) {a₂ : ℕ} (h12 : 1 ≤ a₂) :
    krHorSlope3 q 1 a₂ = 1 + q := by
  rw [krHorSlope3, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, pow_one, mul_one,
    show 1 + a₂ - 2 = a₂ - 1 by omega, show 1 + a₂ + 1 = (a₂ - 1 + 1) + 2 by omega]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range (a₂ - 1 + 1), q ^ (k + 1 + 1) =
        ∑ j ∈ Finset.range (a₂ - 1 + 1), q ^ 2 * q ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j + 1 + 1 = 2 + j by omega, pow_add]
  have hneg :
      ∑ x ∈ Finset.range (a₂ - 1 + 1), -q ^ 2 * q ^ x =
        -(∑ j ∈ Finset.range (a₂ - 1 + 1), q ^ 2 * q ^ j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift, hneg]
  simp only [pow_zero]
  ring

/-- **Two-Step Telescoping Recurrence for `krHorSlope3`**:
`krHorSlope3 q (a₁ + 2) (a₂ + 2) = (1 + q) + q^4 * krHorSlope3 q a₁ a₂`. -/
theorem krHorSlope3_add_two (q : ℤ) (a₁ a₂ : ℕ) :
    krHorSlope3 q (a₁ + 2) (a₂ + 2) = (1 + q) + q ^ 4 * krHorSlope3 q a₁ a₂ := by
  rw [krHorSlope3, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, zero_add, pow_one, mul_one]
  have hpair :
      (∑ j ∈ Finset.range (a₁ + 2 + (a₂ + 2) + 1), q ^ j) +
        -q ^ 2 * (∑ j ∈ Finset.range (a₁ + 2 + (a₂ + 2) - 2 + 1), q ^ j) = 1 + q := by
    have hN : a₁ + 2 + (a₂ + 2) + 1 = (a₁ + a₂ + 2 + 1) + 2 := by omega
    have hN2 : a₁ + 2 + (a₂ + 2) - 2 + 1 = a₁ + a₂ + 2 + 1 := by omega
    rw [hN, hN2, Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
    have hshift :
        ∑ k ∈ Finset.range (a₁ + a₂ + 2 + 1), q ^ (k + 1 + 1) =
          ∑ j ∈ Finset.range (a₁ + a₂ + 2 + 1), q ^ 2 * q ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show j + 1 + 1 = 2 + j by omega, pow_add]
    have hneg :
        ∑ x ∈ Finset.range (a₁ + a₂ + 2 + 1), -q ^ 2 * q ^ x =
          -(∑ j ∈ Finset.range (a₁ + a₂ + 2 + 1), q ^ 2 * q ^ j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hshift, hneg]
    simp only [pow_zero]
    ring
  have htail :
      ∑ k ∈ Finset.range (a₁ + 1),
          (-q ^ 2) ^ (k + 1 + 1) *
            ∑ j ∈ Finset.range (a₁ + 2 + (a₂ + 2) - 2 * (k + 1 + 1) + 1), q ^ j =
        q ^ 4 * krHorSlope3 q a₁ a₂ := by
    rw [krHorSlope3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : a₁ + 2 + (a₂ + 2) - 2 * (k + 1 + 1) + 1 = a₁ + a₂ - 2 * k + 1 := by omega
    rw [hsub, show k + 1 + 1 = k + 2 by omega, pow_add]
    ring
  rw [htail]
  linarith [hpair]

/-- **Universal Positivity of the Rank-3 Horizontal Slope**: for all `q ≥ 1` and `a₁ ≤ a₂`,
`0 < krHorSlope3 q a₁ a₂` (in fact every `q^m` coefficient lies in `{0, 1}` with constant term `1`).
-/
theorem krHorSlope3_pos {q : ℤ} (hq : 1 ≤ q) :
    ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → 0 < krHorSlope3 q a₁ a₂ := by
  intro a₁
  induction a₁ using Nat.strong_induction_on with
  | ind a₁ ih =>
    intro a₂ h12
    match a₁ with
    | 0 =>
      rw [krHorSlope3_zero_left]
      have h0 : 0 ∈ Finset.range (a₂ + 1) := Finset.mem_range.mpr (Nat.succ_pos a₂)
      have hle := Finset.single_le_sum (f := fun j ↦ q ^ j)
        (fun j _ ↦ pow_nonneg (by omega) j) h0
      simp only [pow_zero] at hle
      omega
    | 1 =>
      rw [krHorSlope3_one_left q h12]
      omega
    | k + 2 =>
      obtain ⟨b, rfl⟩ : ∃ b, a₂ = b + 2 := ⟨a₂ - 2, by omega⟩
      rw [krHorSlope3_add_two]
      have hrec : 0 < krHorSlope3 q k b := ih k (by omega) (by omega)
      have hq4 : 0 < q ^ 4 := pow_pos (by omega) 4
      nlinarith

/-- **Rank-3 Stabilized Horizontal Increment Identity**: once `a₃ ≥ a₁ + a₂` (with `a₁ ≤ a₂` and
`a₁ + a₂ + a₃` odd), increasing `a₃ ↦ a₃ + 2` shifts `Int_{𝒩₃}` by the exact positive horizontal
slope `krHorSlope3 q a₁ a₂`. -/
theorem krLocalInt3_add_two_right (q : ℤ) {a₁ a₂ a₃ : ℕ} (h12 : a₁ ≤ a₂)
    (hstab : a₁ + a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    krLocalInt3 q a₁ a₂ (a₃ + 2) - krLocalInt3 q a₁ a₂ a₃ = krHorSlope3 q a₁ a₂ := by
  rw [krLocalInt3, krLocalInt3, krHorSlope3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hia : i ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hermDensityPoly3Bound_eq_left i (by omega : a₁ + a₂ ≤ a₃ + 2),
    hermDensityPoly3Bound_eq_left i hstab, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjb : j ≤ a₁ + a₂ - 2 * i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases hodd with ⟨m, hm⟩
  have hdiv :
      (a₁ + a₂ + (a₃ + 2) + 1 - 2 * i - 2 * j) / 2 =
        (a₁ + a₂ + a₃ + 1 - 2 * i - 2 * j) / 2 + 1 := by
    omega
  rw [hdiv, Nat.cast_add, Nat.cast_one]
  ring

/-- Stabilized horizontal intersection component in rank 3:
`krHorInt3 q a₁ a₂ a₃ = ((a₃ - (a₁ + a₂) + 1) / 2) * krHorSlope3 q a₁ a₂`. -/
@[expose]
def krHorInt3 (q : ℤ) (a₁ a₂ a₃ : ℕ) : ℤ :=
  (((a₃ - (a₁ + a₂) + 1) / 2 : ℕ) : ℤ) * krHorSlope3 q a₁ a₂

/-- Stabilized vertical baseline intersection component in rank 3 at the minimal odd-parity
threshold `a₃ = a₁ + a₂ + 1` (shifted by subtracting one horizontal step). -/
@[expose]
def krVerInt3 (q : ℤ) (a₁ a₂ : ℕ) : ℤ :=
  krLocalInt3 q a₁ a₂ (a₁ + a₂ + 1) - krHorSlope3 q a₁ a₂

/-- **Rank-3 Stabilized Horizontal/Vertical Decomposition**: for every `a₁ ≤ a₂` and `a₃ ≥ a₁ + a₂`
with `a₁ + a₂ + a₃` odd, `Int_{𝒩₃}(q; a₁, a₂, a₃) = krHorInt3 q a₁ a₂ a₃ + krVerInt3 q a₁ a₂`. -/
theorem krLocalInt3_eq_hor_add_ver (q : ℤ) {a₁ a₂ a₃ : ℕ} (h12 : a₁ ≤ a₂)
    (hstab : a₁ + a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    krLocalInt3 q a₁ a₂ a₃ = krHorInt3 q a₁ a₂ a₃ + krVerInt3 q a₁ a₂ := by
  have hpar : Odd (a₃ - (a₁ + a₂)) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m - (a₁ + a₂), by omega⟩
  rcases hpar with ⟨k, hk⟩
  have ha3 : a₃ = a₁ + a₂ + (2 * k + 1) := by omega
  rw [ha3]
  clear ha3 hk hstab hodd a₃
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, krHorInt3, krVerInt3, Nat.add_sub_cancel_left]
    norm_num
  | succ r ih =>
    have hstep : a₁ + a₂ + (2 * (r + 1) + 1) = (a₁ + a₂ + (2 * r + 1)) + 2 := by omega
    rw [hstep]
    have hdiff := krLocalInt3_add_two_right q h12
      (a₃ := a₁ + a₂ + (2 * r + 1)) (by omega) ⟨a₁ + a₂ + r, by omega⟩
    have hhor :
        krHorInt3 q a₁ a₂ (a₁ + a₂ + (2 * r + 1) + 2) =
          krHorInt3 q a₁ a₂ (a₁ + a₂ + (2 * r + 1)) + krHorSlope3 q a₁ a₂ := by
      simp only [krHorInt3]
      have hdiv :
          (a₁ + a₂ + (2 * r + 1) + 2 - (a₁ + a₂) + 1) / 2 =
            (a₁ + a₂ + (2 * r + 1) - (a₁ + a₂) + 1) / 2 + 1 := by
        omega
      rw [hdiv, Nat.cast_add, Nat.cast_one]
      ring
    linarith

/-- **Asymptotic Positivity in Rank 3**: for every `q ≥ 1` and `a₁ ≤ a₂`, there exists a threshold
`N` such that every odd-parity triple `(a₁, a₂, a₃)` with `a₃ ≥ N` has strictly positive local
intersection multiplicity `0 < Int_{𝒩₃}(q; a₁, a₂, a₃)`. -/
theorem krLocalInt3_asymptotic_pos {q : ℤ} (hq : 1 ≤ q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂) :
    ∃ N : ℕ, ∀ a₃ : ℕ, N ≤ a₃ → Odd (a₁ + a₂ + a₃) → 0 < krLocalInt3 q a₁ a₂ a₃ := by
  have hslope : 0 < krHorSlope3 q a₁ a₂ := krHorSlope3_pos hq h12
  refine ⟨a₁ + a₂ + 2 * (krVerInt3 q a₁ a₂).natAbs + 3, fun a₃ ha3 hodd ↦ ?_⟩
  rw [krLocalInt3_eq_hor_add_ver q h12 (by omega) hodd, krHorInt3]
  have hcoeff : (krVerInt3 q a₁ a₂).natAbs + 1 ≤ (a₃ - (a₁ + a₂) + 1) / 2 := by omega
  have hcoeffz : ((krVerInt3 q a₁ a₂).natAbs : ℤ) + 1 ≤ (((a₃ - (a₁ + a₂) + 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast hcoeff
  have hneg : -((krVerInt3 q a₁ a₂).natAbs : ℤ) ≤ krVerInt3 q a₁ a₂ := by omega
  nlinarith

end LocalMultiplicities

/-! ### Section 2: Kudla–Rapoport / Li–Zhang Local Derivative Comparison Theorems -/

section LocalDerivativeComparison

/-- **Rank-1 Algebraic Kudla–Rapoport Comparison**:
`Int_{𝒩₁}(a) = -Den₁'(a; 1)` for every odd `a`. -/
theorem krLocalInt1_eq_neg_deriv {a : ℕ} (ha : Odd a) :
    (krLocalInt1 a : ℤ) = -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly1 a)) :=
  (neg_eval_one_deriv_hermDensityPoly1_odd ha).symm

/-- **Rank-2 Algebraic Kudla–Rapoport Comparison**:
`Int_{𝒩₂}(q; a₁, a₂) = -Den₂'(q; a₁, a₂; 1)` for every `a₁ ≤ a₂` with `a₁ + a₂` odd. -/
theorem krLocalInt2_eq_neg_deriv (q : ℤ) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    krLocalInt2 q a₁ a₂ =
      -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly2 q a₁ a₂)) :=
  (neg_eval_one_deriv_hermDensityPoly2_odd q h12 hodd).symm

/-- **Rank-3 Algebraic Kudla–Rapoport / Li–Zhang Comparison**:
`Int_{𝒩₃}(q; a₁, a₂, a₃) = -Den₃'(q; a₁, a₂, a₃; 1)` for every `a₁ ≤ a₂ ≤ a₃` with
`a₁ + a₂ + a₃` odd. -/
theorem krLocalInt3_eq_neg_deriv (q : ℤ) {a₁ a₂ a₃ : ℕ} (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (hodd : Odd (a₁ + a₂ + a₃)) :
    krLocalInt3 q a₁ a₂ a₃ =
      -Polynomial.eval 1 (Polynomial.derivative (hermDensityPoly3 q a₁ a₂ a₃)) :=
  (neg_eval_one_deriv_hermDensityPoly3_odd q h12 h23 hodd).symm

/-- **Rank-1 Analytic Local Derivative Comparison (`HasDerivAt`)**: for `0 < q` and odd `a`,
`localDensityFn (hermDensityPoly1 a) q` has derivative `log q * Int_{𝒩₁}(a)` at `s = 0`. -/
theorem hasDerivAt_localDensityFn_herm1_odd {q : ℝ} (hq : 0 < q) {a : ℕ} (ha : Odd a) :
    HasDerivAt (localDensityFn (hermDensityPoly1 a) q)
      (Real.log q * (krLocalInt1 a : ℝ)) 0 := by
  have h := hasDerivAt_localDensityFn_zero (hermDensityPoly1 a) hq
  have hcast :
      -((Polynomial.eval (1 : ℤ) (Polynomial.derivative (hermDensityPoly1 a)) : ℤ) : ℝ) =
        (krLocalInt1 a : ℝ) := by
    have hz := krLocalInt1_eq_neg_deriv ha
    exact_mod_cast hz.symm
  rwa [hcast] at h

/-- **Rank-1 Analytic Local Derivative Comparison (`deriv`)**. -/
theorem deriv_localDensityFn_herm1_odd {q : ℝ} (hq : 0 < q) {a : ℕ} (ha : Odd a) :
    deriv (localDensityFn (hermDensityPoly1 a) q) 0 = Real.log q * (krLocalInt1 a : ℝ) :=
  (hasDerivAt_localDensityFn_herm1_odd hq ha).deriv

/-- **Rank-2 Analytic Local Derivative Comparison (`HasDerivAt`)**: for `0 < (q : ℝ)`, `a₁ ≤ a₂`,
and `a₁ + a₂` odd, `localDensityFn (hermDensityPoly2 q a₁ a₂) q` has derivative
`log q * Int_{𝒩₂}(q; a₁, a₂)` at `s = 0`. -/
theorem hasDerivAt_localDensityFn_herm2_odd {q : ℤ} (hq : 0 < q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    HasDerivAt (localDensityFn (hermDensityPoly2 q a₁ a₂) (q : ℝ))
      (Real.log (q : ℝ) * (krLocalInt2 q a₁ a₂ : ℝ)) 0 := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h := hasDerivAt_localDensityFn_zero (hermDensityPoly2 q a₁ a₂) hqr
  have hcast :
      -((Polynomial.eval (1 : ℤ) (Polynomial.derivative (hermDensityPoly2 q a₁ a₂)) : ℤ) : ℝ) =
        (krLocalInt2 q a₁ a₂ : ℝ) := by
    have hz := krLocalInt2_eq_neg_deriv q h12 hodd
    exact_mod_cast hz.symm
  rwa [hcast] at h

/-- **Rank-2 Analytic Local Derivative Comparison (`deriv`)**. -/
theorem deriv_localDensityFn_herm2_odd {q : ℤ} (hq : 0 < q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    deriv (localDensityFn (hermDensityPoly2 q a₁ a₂) (q : ℝ)) 0 =
      Real.log (q : ℝ) * (krLocalInt2 q a₁ a₂ : ℝ) :=
  (hasDerivAt_localDensityFn_herm2_odd hq h12 hodd).deriv

/-- **Normalized Rank-2 Kudla–Rapoport Identity**: for `2 ≤ q`, `a₁ ≤ a₂`, and `a₁ + a₂` odd,
`Int_{𝒩₂}(q; a₁, a₂) = deriv (Den₂(q; a₁, a₂; q^(-s))) 0 / log q`. -/
theorem krLocalInt2_eq_deriv_div_log {q : ℤ} (hq : 2 ≤ q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    (krLocalInt2 q a₁ a₂ : ℝ) =
      deriv (localDensityFn (hermDensityPoly2 q a₁ a₂) (q : ℝ)) 0 / Real.log (q : ℝ) := by
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1 : ℤ) < q))
  rw [deriv_localDensityFn_herm2_odd (by omega) h12 hodd,
    mul_div_cancel_left₀ _ (ne_of_gt hlog_pos)]

/-- **Rank-3 Analytic Local Derivative Comparison (`HasDerivAt`)**: for `0 < q`, `a₁ ≤ a₂ ≤ a₃`,
and `a₁ + a₂ + a₃` odd, `localDensityFn (hermDensityPoly3 q a₁ a₂ a₃) q` has derivative
`log q * Int_{𝒩₃}(q; a₁, a₂, a₃)` at `s = 0`. -/
theorem hasDerivAt_localDensityFn_herm3_odd {q : ℤ} (hq : 0 < q) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    HasDerivAt (localDensityFn (hermDensityPoly3 q a₁ a₂ a₃) (q : ℝ))
      (Real.log (q : ℝ) * (krLocalInt3 q a₁ a₂ a₃ : ℝ)) 0 := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h := hasDerivAt_localDensityFn_zero (hermDensityPoly3 q a₁ a₂ a₃) hqr
  have hcast :
      -((Polynomial.eval (1 : ℤ) (Polynomial.derivative (hermDensityPoly3 q a₁ a₂ a₃)) : ℤ) : ℝ) =
        (krLocalInt3 q a₁ a₂ a₃ : ℝ) := by
    have hz := krLocalInt3_eq_neg_deriv q h12 h23 hodd
    exact_mod_cast hz.symm
  rwa [hcast] at h

/-- **Rank-3 Analytic Local Derivative Comparison (`deriv`)**. -/
theorem deriv_localDensityFn_herm3_odd {q : ℤ} (hq : 0 < q) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    deriv (localDensityFn (hermDensityPoly3 q a₁ a₂ a₃) (q : ℝ)) 0 =
      Real.log (q : ℝ) * (krLocalInt3 q a₁ a₂ a₃ : ℝ) :=
  (hasDerivAt_localDensityFn_herm3_odd hq h12 h23 hodd).deriv

/-- **Normalized Rank-3 Kudla–Rapoport / Li–Zhang Identity**: for `2 ≤ q`, `a₁ ≤ a₂ ≤ a₃`, and
`a₁ + a₂ + a₃` odd, `Int_{𝒩₃}(q; a₁, a₂, a₃) = deriv (Den₃(q; a₁, a₂, a₃; q^(-s))) 0 / log q`. -/
theorem krLocalInt3_eq_deriv_div_log {q : ℤ} (hq : 2 ≤ q) {a₁ a₂ a₃ : ℕ}
    (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    (krLocalInt3 q a₁ a₂ a₃ : ℝ) =
      deriv (localDensityFn (hermDensityPoly3 q a₁ a₂ a₃) (q : ℝ)) 0 / Real.log (q : ℝ) := by
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1 : ℤ) < q))
  rw [deriv_localDensityFn_herm3_odd (by omega) h12 h23 hodd,
    mul_div_cancel_left₀ _ (ne_of_gt hlog_pos)]

/-- Analytic scaling recurrence for the rank-2 local density derivative at `s = 0`. -/
theorem deriv_localDensityFn_herm2_succ_succ {q : ℤ} (hq : 0 < q) {a₁ a₂ : ℕ} (h12 : a₁ ≤ a₂)
    (hodd : Odd (a₁ + a₂)) :
    deriv (localDensityFn (hermDensityPoly2 q (a₁ + 1) (a₂ + 1)) (q : ℝ)) 0 =
      deriv (localDensityFn (hermDensityPoly1 (a₁ + a₂ + 2)) (q : ℝ)) 0 +
        (q : ℝ) * deriv (localDensityFn (hermDensityPoly2 q a₁ a₂) (q : ℝ)) 0 := by
  have hodd' : Odd ((a₁ + 1) + (a₂ + 1)) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  have hodd1 : Odd (a₁ + a₂ + 2) := by
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  rw [deriv_localDensityFn_herm2_odd hq (by omega) hodd',
    deriv_localDensityFn_herm1_odd (by exact_mod_cast hq) hodd1,
    deriv_localDensityFn_herm2_odd hq h12 hodd, krLocalInt2_succ_succ]
  push_cast
  ring

end LocalDerivativeComparison

/-! ### Section 3: Global Prime-Product Siegel–Weil / Kudla–Rapoport Derivative Assembly -/

section GlobalAssembly

/-- **Finite-Product Leibniz Rule at `s = 0`**: for any finite set of places `S` and local
functions `W : ι → ℝ → ℝ` with derivatives `W' p` at `s = 0`, the product `s ↦ ∏ p ∈ S, W p s`
has derivative `∑ p ∈ S, (∏ r ∈ S.erase p, W r 0) * W' p` at `s = 0`. -/
theorem hasDerivAt_finset_prod_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (W : ι → ℝ → ℝ) (W' : ι → ℝ) (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0) :
    HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, W p s)
      (∑ p ∈ S, (∏ r ∈ S.erase p, W r 0) * W' p) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a t hat ih =>
    have ha : HasDerivAt (W a) (W' a) 0 := hW a (Finset.mem_insert_self a t)
    have ht : HasDerivAt (fun s : ℝ ↦ ∏ p ∈ t, W p s)
        (∑ p ∈ t, (∏ r ∈ t.erase p, W r 0) * W' p) 0 :=
      ih fun p hp ↦ hW p (Finset.mem_insert_of_mem hp)
    have hmul := ha.mul ht
    have hfun : (fun s : ℝ ↦ ∏ p ∈ insert a t, W p s) =
        fun s : ℝ ↦ W a s * ∏ p ∈ t, W p s := by
      ext s
      exact Finset.prod_insert hat
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert hat, Finset.erase_insert hat, Finset.mul_sum]
    have hcongr :
        ∑ p ∈ t, (∏ r ∈ (insert a t).erase p, W r 0) * W' p =
          ∑ p ∈ t, W a 0 * ((∏ r ∈ t.erase p, W r 0) * W' p) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : a ≠ p := fun h ↦ hat (h ▸ hp)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h))]
      ring
    rw [hcongr]
    ring

/-- **Single-Incoherent-Place Localization**: if `W p₀ 0 = 0` at a place `p₀ ∈ S`, then every
other term in the global Leibniz sum vanishes and
`deriv (fun s ↦ ∏ p ∈ S, W p s) 0 = (∏ r ∈ S.erase p₀, W r 0) * W' p₀`. -/
theorem deriv_finset_prod_single_vanish {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {W : ι → ℝ → ℝ} {W' : ι → ℝ} (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0)
    {p₀ : ι} (hp₀ : p₀ ∈ S) (hvan : W p₀ 0 = 0) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, W p s) 0 = (∏ r ∈ S.erase p₀, W r 0) * W' p₀ := by
  rw [(hasDerivAt_finset_prod_zero S W W' hW).deriv]
  rw [Finset.sum_eq_single p₀]
  · intro p _ hpne
    have hp₀_mem : p₀ ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpne, hp₀⟩
    have hprod0 : ∏ r ∈ S.erase p, W r 0 = 0 := Finset.prod_eq_zero hp₀_mem hvan
    rw [hprod0, zero_mul]
  · intro hnot
    exact (hnot hp₀).elim

/-- **Two-Incoherent-Place Vanishing Theorem**: if two distinct places `p₁ ≠ p₂` in `S` both have
odd parity (`W p₁ 0 = 0` and `W p₂ 0 = 0`), then the central derivative of the global product
vanishes identically (`deriv (fun s ↦ ∏ p ∈ S, W p s) 0 = 0`). -/
theorem deriv_finset_prod_two_vanish {ι : Type*} {S : Finset ι}
    {W : ι → ℝ → ℝ} {W' : ι → ℝ} (hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0)
    {p₁ p₂ : ι} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hne : p₁ ≠ p₂)
    (hvan₁ : W p₁ 0 = 0) (hvan₂ : W p₂ 0 = 0) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, W p s) 0 = 0 := by
  classical
  rw [deriv_finset_prod_single_vanish hW hp₁ hvan₁]
  have hp₂_mem : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂⟩
  rw [Finset.prod_eq_zero hp₂_mem hvan₂, zero_mul]

/-- **Global Rank-2 Kudla–Rapoport Derivative Product Formula**: for a finite set of unramified
places `S` with rank-2 local invariants `(a₁ p ≤ a₂ p)` where a unique place `p₀ ∈ S` has odd
parity, the central derivative of `∏_{p ∈ S} Den₂(q_p; a₁(p), a₂(p); q_p^(-s))` equals
`(∏_{r ≠ p₀} Den₂(q_r; a₁(r), a₂(r); 1)) * log(q_{p₀}) * Int_{𝒩₂}(q_{p₀}; a₁(p₀), a₂(p₀))`. -/
theorem deriv_globalDensityProd_herm2 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → ℤ) (a₁ a₂ : ι → ℕ)
    (hq : ∀ p ∈ S, 0 < q p) (h12 : ∀ p ∈ S, a₁ p ≤ a₂ p)
    {p₀ : ι} (hp₀ : p₀ ∈ S) (hodd : Odd (a₁ p₀ + a₂ p₀)) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, localDensityFn (hermDensityPoly2 (q p) (a₁ p) (a₂ p)) (q p : ℝ) s)
        0 =
      (∏ r ∈ S.erase p₀,
        ((Polynomial.eval (1 : ℤ) (hermDensityPoly2 (q r) (a₁ r) (a₂ r)) : ℤ) : ℝ)) *
        (Real.log (q p₀ : ℝ) * (krLocalInt2 (q p₀) (a₁ p₀) (a₂ p₀) : ℝ)) := by
  let W : ι → ℝ → ℝ := fun p s ↦
    localDensityFn (hermDensityPoly2 (q p) (a₁ p) (a₂ p)) (q p : ℝ) s
  let W' : ι → ℝ := fun p ↦
    Real.log (q p : ℝ) *
      (-((Polynomial.eval (1 : ℤ)
        (Polynomial.derivative (hermDensityPoly2 (q p) (a₁ p) (a₂ p))) : ℤ) : ℝ))
  have hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0 := fun p hp ↦
    hasDerivAt_localDensityFn_zero _ (by exact_mod_cast hq p hp)
  have hvan : W p₀ 0 = 0 := by
    simp only [W, localDensityFn_zero_arg, eval_one_hermDensityPoly2_odd (q p₀) (h12 p₀ hp₀) hodd,
      Int.cast_zero]
  rw [deriv_finset_prod_single_vanish hW hp₀ hvan]
  have hprod :
      ∏ r ∈ S.erase p₀, W r 0 =
        ∏ r ∈ S.erase p₀, ((Polynomial.eval (1 : ℤ)
          (hermDensityPoly2 (q r) (a₁ r) (a₂ r)) : ℤ) : ℝ) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [W]
  have hW'0 : W' p₀ = Real.log (q p₀ : ℝ) * (krLocalInt2 (q p₀) (a₁ p₀) (a₂ p₀) : ℝ) := by
    have hz := krLocalInt2_eq_neg_deriv (q p₀) (h12 p₀ hp₀) hodd
    have hcast :
        -((Polynomial.eval (1 : ℤ)
          (Polynomial.derivative (hermDensityPoly2 (q p₀) (a₁ p₀) (a₂ p₀))) : ℤ) : ℝ) =
          (krLocalInt2 (q p₀) (a₁ p₀) (a₂ p₀) : ℝ) := by
      exact_mod_cast hz.symm
    simp only [W', hcast]
  rw [hprod, hW'0]

/-- **Global Rank-3 Kudla–Rapoport / Li–Zhang Derivative Product Formula**: for a finite set of
unramified places `S` with sorted rank-3 local invariants `(a₁ p ≤ a₂ p ≤ a₃ p)` where `p₀ ∈ S`
has odd parity, the central derivative of `∏_{p ∈ S} Den₃(q_p; a₁(p), a₂(p), a₃(p); q_p^(-s))`
equals `(∏_{r ≠ p₀} Den₃(q_r; a₁(r), a₂(r), a₃(r); 1)) * log(q_{p₀}) * Int_{𝒩₃}(q_{p₀}; a(p₀))`. -/
theorem deriv_globalDensityProd_herm3 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → ℤ) (a₁ a₂ a₃ : ι → ℕ)
    (hq : ∀ p ∈ S, 0 < q p) (h12 : ∀ p ∈ S, a₁ p ≤ a₂ p) (h23 : ∀ p ∈ S, a₂ p ≤ a₃ p)
    {p₀ : ι} (hp₀ : p₀ ∈ S) (hodd : Odd (a₁ p₀ + a₂ p₀ + a₃ p₀)) :
    deriv (fun s : ℝ ↦
        ∏ p ∈ S, localDensityFn (hermDensityPoly3 (q p) (a₁ p) (a₂ p) (a₃ p)) (q p : ℝ) s) 0 =
      (∏ r ∈ S.erase p₀,
        ((Polynomial.eval (1 : ℤ) (hermDensityPoly3 (q r) (a₁ r) (a₂ r) (a₃ r)) : ℤ) : ℝ)) *
        (Real.log (q p₀ : ℝ) * (krLocalInt3 (q p₀) (a₁ p₀) (a₂ p₀) (a₃ p₀) : ℝ)) := by
  let W : ι → ℝ → ℝ := fun p s ↦
    localDensityFn (hermDensityPoly3 (q p) (a₁ p) (a₂ p) (a₃ p)) (q p : ℝ) s
  let W' : ι → ℝ := fun p ↦
    Real.log (q p : ℝ) *
      (-((Polynomial.eval (1 : ℤ)
        (Polynomial.derivative (hermDensityPoly3 (q p) (a₁ p) (a₂ p) (a₃ p))) : ℤ) : ℝ))
  have hW : ∀ p ∈ S, HasDerivAt (W p) (W' p) 0 := fun p hp ↦
    hasDerivAt_localDensityFn_zero _ (by exact_mod_cast hq p hp)
  have hvan : W p₀ 0 = 0 := by
    simp only [W, localDensityFn_zero_arg,
      eval_one_hermDensityPoly3_odd (q p₀) (h12 p₀ hp₀) hodd, Int.cast_zero]
  rw [deriv_finset_prod_single_vanish hW hp₀ hvan]
  have hprod :
      ∏ r ∈ S.erase p₀, W r 0 =
        ∏ r ∈ S.erase p₀, ((Polynomial.eval (1 : ℤ)
          (hermDensityPoly3 (q r) (a₁ r) (a₂ r) (a₃ r)) : ℤ) : ℝ) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [W]
  have hW'0 :
      W' p₀ = Real.log (q p₀ : ℝ) * (krLocalInt3 (q p₀) (a₁ p₀) (a₂ p₀) (a₃ p₀) : ℝ) := by
    have hz := krLocalInt3_eq_neg_deriv (q p₀) (h12 p₀ hp₀) (h23 p₀ hp₀) hodd
    have hcast :
        -((Polynomial.eval (1 : ℤ)
          (Polynomial.derivative (hermDensityPoly3 (q p₀) (a₁ p₀) (a₂ p₀) (a₃ p₀))) : ℤ) : ℝ) =
          (krLocalInt3 (q p₀) (a₁ p₀) (a₂ p₀) (a₃ p₀) : ℝ) := by
      exact_mod_cast hz.symm
    simp only [W', hcast]
  rw [hprod, hW'0]

/-- **Logarithmic Arithmetic Height Isolation**: when every away-from-`p₀` place `r ∈ S.erase p₀`
has even parity (hence positive central density `Den₂(q_r; a₁(r), a₂(r); 1) > 0`), dividing the
global derivative by the away-from-`p₀` density product recovers the exact local arithmetic
intersection height `log(q_{p₀}) * Int_{𝒩₂}(q_{p₀}; a₁(p₀), a₂(p₀))`. -/
theorem log_height_ratio_single_odd_place {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q : ι → ℤ) (a₁ a₂ : ι → ℕ)
    (hq : ∀ p ∈ S, 1 ≤ q p) (h12 : ∀ p ∈ S, a₁ p ≤ a₂ p)
    {p₀ : ι} (hp₀ : p₀ ∈ S) (hodd : Odd (a₁ p₀ + a₂ p₀))
    (heven : ∀ r ∈ S.erase p₀, Even (a₁ r + a₂ r)) :
    deriv (fun s : ℝ ↦ ∏ p ∈ S, localDensityFn (hermDensityPoly2 (q p) (a₁ p) (a₂ p)) (q p : ℝ) s)
        0 /
        (∏ r ∈ S.erase p₀,
          ((Polynomial.eval (1 : ℤ) (hermDensityPoly2 (q r) (a₁ r) (a₂ r)) : ℤ) : ℝ)) =
      Real.log (q p₀ : ℝ) * (krLocalInt2 (q p₀) (a₁ p₀) (a₂ p₀) : ℝ) := by
  have hqpos : ∀ p ∈ S, 0 < q p := fun p hp ↦ lt_of_lt_of_le zero_lt_one (hq p hp)
  have hprod_pos :
      0 < ∏ r ∈ S.erase p₀,
        ((Polynomial.eval (1 : ℤ) (hermDensityPoly2 (q r) (a₁ r) (a₂ r)) : ℤ) : ℝ) := by
    refine Finset.prod_pos fun r hr ↦ ?_
    have hrS : r ∈ S := Finset.mem_of_mem_erase hr
    have hz : 0 < Polynomial.eval (1 : ℤ) (hermDensityPoly2 (q r) (a₁ r) (a₂ r)) :=
      eval_one_hermDensityPoly2_even_pos (hq r hrS) (h12 r hrS) (heven r hr)
    exact_mod_cast hz
  rw [deriv_globalDensityProd_herm2 S q a₁ a₂ hqpos h12 hp₀ hodd]
  exact mul_div_cancel_left₀ _ (ne_of_gt hprod_pos)

end GlobalAssembly

/-! ### Section 4: Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness confirming concrete rank-1/2/3 Kudla–Rapoport local
intersection multiplicities (including the `KudlaRapoportDegree.krInertMult` bridge, the negative
Deligne–Lusztig Fermat curve self-intersection `Int_{𝒩₃}(3; 1, 1, 1) = -4 < 0`, horizontal slope
positivity `Int_{𝒩₃}(3; 1, 1, 5) = 4 > 0`), exact analytic derivative comparisons, and a concrete
two-prime global product derivative identity (`p₀ = 3` odd parity, `p₁ = 5` even parity). -/
private theorem localIntersectionNumber_witness :
    krLocalInt1 3 = 2 ∧
      krLocalInt2 3 1 2 = 5 ∧
      krLocalInt2 3 1 2 = (krInertMult 3 1 : ℤ) ∧
      krLocalInt3 3 1 1 1 = -4 ∧
      krLocalInt3 3 1 1 1 < 0 ∧
      krLocalInt3 3 1 1 5 = 4 ∧
      deriv (localDensityFn (hermDensityPoly3 3 1 1 1) 3) 0 = Real.log 3 * (-4) ∧
      deriv (fun s : ℝ ↦
        ∏ p ∈ ({3, 5} : Finset ℕ),
          localDensityFn
            (hermDensityPoly2 (p : ℤ) 1 (if p = 3 then 2 else 1)) (p : ℝ) s) 0 =
        6 * (Real.log 3 * 5) := by
  have h1 : krLocalInt1 3 = 2 := by
    simpa using krLocalInt1_two_mul_add_one 1
  have h2 : krLocalInt2 3 1 2 = 5 := by
    rw [krLocalInt2_one_two]
    norm_num
  have hbridge : krLocalInt2 3 1 2 = (krInertMult 3 1 : ℤ) :=
    krLocalInt2_diag_succ_eq_krInertMult 3 1
  have h3neg_val : krLocalInt3 3 1 1 1 = -4 := by
    rw [krLocalInt3_one_one_one]
    norm_num
  have h3neg : krLocalInt3 3 1 1 1 < 0 := krLocalInt3_one_one_one_neg (by norm_num)
  have h3pos : krLocalInt3 3 1 1 5 = 4 := by
    rw [krLocalInt3_one_one_odd 3 (c := 5) (by omega) ⟨2, rfl⟩]
    norm_num
  have h3an : deriv (localDensityFn (hermDensityPoly3 3 1 1 1) 3) 0 = Real.log 3 * (-4) := by
    have hd := deriv_localDensityFn_herm3_odd (q := 3) (by omega)
      (a₁ := 1) (a₂ := 1) (a₃ := 1) (by omega) (by omega) ⟨1, rfl⟩
    rw [h3neg_val] at hd
    simpa using hd
  have hglob :
      deriv (fun s : ℝ ↦
        ∏ p ∈ ({3, 5} : Finset ℕ),
          localDensityFn
            (hermDensityPoly2 (p : ℤ) 1 (if p = 3 then 2 else 1)) (p : ℝ) s) 0 =
        6 * (Real.log 3 * 5) := by
    have hd := deriv_globalDensityProd_herm2 ({3, 5} : Finset ℕ)
      (fun p ↦ (p : ℤ)) (fun _ ↦ 1) (fun p ↦ if p = 3 then 2 else 1)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp)
      (p₀ := 3) (by simp) ⟨1, rfl⟩
    have herase : ({3, 5} : Finset ℕ).erase 3 = {5} := by decide
    rw [herase, Finset.prod_singleton] at hd
    have hev5 : Polynomial.eval (1 : ℤ) (hermDensityPoly2 5 1 1) = 6 := by
      rw [eval_one_hermDensityPoly2_even 5 (by omega) ⟨1, rfl⟩]
      simp [Finset.sum_range_succ]
    simp only [Nat.cast_ofNat] at hd
    change deriv (fun s : ℝ ↦
      ∏ p ∈ ({3, 5} : Finset ℕ),
        localDensityFn
          (hermDensityPoly2 (p : ℤ) 1 (if p = 3 then 2 else 1)) (p : ℝ) s) 0 =
      ((Polynomial.eval (1 : ℤ) (hermDensityPoly2 5 1 1) : ℤ) : ℝ) *
        (Real.log 3 * (krLocalInt2 3 1 2 : ℝ)) at hd
    rw [hev5, h2] at hd
    simpa using hd
  exact ⟨h1, h2, hbridge, h3neg_val, h3neg, h3pos, h3an, hglob⟩

end PaperLib.LocalIntersectionNumber
