module

public import PaperLib.Data.Int.LinearCongruence
public import PaperLib.Data.Int.SquarefreeDecomposition
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Squarefree
import TauCeti.Data.ZMod.Divisibility

/-!
# Linear Congruence Floor-Remainders and Squarefree CRT Quadratic Residues

This module builds an interoperability bridge connecting rational floor-remainder canonicalization
for integer linear congruences (`PaperLib.Data.Int.LinearCongruence`), signed squarefree
decompositions and modular square cancellation (`PaperLib.Data.Int.SquarefreeDecomposition`),
and Chinese Remainder Theorem (CRT) prime-power decompositions of `ZMod`. All public results live
in `PaperLib.Data.FinsetCRTCoverSqfreeInterop` and are proved under standard Lean axioms.

## Main definitions

This module introduces no new definitions; it provides interoperability theorems over
`Int.linearCongruenceSolutions`, `Int.minLinearCongruenceSol`, `PaperLib.Int.squarefreeCore`,
`PaperLib.Int.squareRootPart`, `PaperLib.Int.IsSquarefreeDecomp`, and `ZMod`.

## Main results

### Floor-Quotient Remainder Canonicalization for Linear Congruences and `ZMod`
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.sub_mul_floorRatDiv_mem_Ico` and
  `sub_mul_floorRatDiv_mem_Icc`: canonical interval membership of the rational floor-remainder
  `x - k * ⌊(x : ℚ) / (k : ℚ)⌋`.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.linear_emod_sub_mul_floorRatDiv_eq`,
  `linearCongruenceSolutions_sub_mul_floorRatDiv`, `minLinearCongruenceSol_sub_mul_floorRatDiv`,
  and `floorRatDiv_emod_linearCongruence_canon_simp`: invariance and canonical filter
  simplification for `Int.linearCongruenceSolutions` and `Int.minLinearCongruenceSol`.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.minLinearCongruenceSol_eq_sub_mul_floorRatDiv`,
  `minLinearCongruenceSol_eq_gcdA_sub_mul_floorRatDiv_of_gcd_eq_one`,
  `minLinearCongruenceSol_eq_mul_sub_floorRatDiv_of_bezout`, and
  `sub_mul_floorRatDiv_mem_linearCongruenceSolutions_iff`: explicit floor-remainder formulas for
  minimal nonnegative solutions and solution membership.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.zmod_val_eq_sub_mul_floorRatDiv`,
  `zmod_val_mem_Ico`, and `zmod_intCast_sub_mul_floorRatDiv`: exact bridge between `ZMod.val` of
  an integer cast and rational floor-remainders in `Finset.Ico`.

### General Modulus Square-Class Cancellation and Signed Squarefree-Core Reductions
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_mul_sq_iff_of_isUnit`,
  `isSquare_intCast_iff_of_mul_sq_eq_of_isUnit`, and
  `isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one`: unit-square cancellation over arbitrary
  commutative monoids and arbitrary `ZMod m`.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_intCast_iff_modEq_sq` and
  `isSquare_intCast_iff_exists_linear_witness_of_gcd_eq_one`: characterization of modular squares
  via `Int.ModEq` and constructive linear-congruence inversion via `Int.minLinearCongruenceSol`.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_intCast_iff_squarefreeCore_of_coprime`,
  `isSquare_intCast_iff_of_isSquarefreeDecomp`, and
  `isSquare_intCast_eq_of_squarefree_mul_sq_eq`: signed squarefree-core reduction of quadratic
  residue classes.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_intCast_emod_twelve_eq_five_prime_dvd` and
  `isSquare_neg_three_of_dvd_sq_add_three_mul_sq`: applications to `d % 12 = 5` and coprime
  binary norms `a ^ 2 + 3 * b ^ 2`.

### CRT and Prime-Power Factorization of Square-Class Solvability
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_ringEquiv_prod_iff` and
  `isSquare_ringEquiv_pi_iff`: transport of `IsSquare` across product and dependent-product ring
  equivalences.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_zmod_mul_iff_of_coprime`,
  `isSquare_intCast_mul_iff_of_coprime`, `isSquare_intCast_prod_iff_of_pairwise_coprime`,
  `isSquare_intCast_finsetProd_iff_of_pairwise_coprime`, and
  `isSquare_intCast_iff_forall_primeFactors`: binary, finite-product, `Finset`-product, and
  prime-power CRT splitting of `IsSquare`.
* `PaperLib.Data.FinsetCRTCoverSqfreeInterop.isSquare_intCast_squarefreeCore_crt_iff`,
  `squarefreeMulSq_crtQuadraticResidue_split_iff`, `exists_canonical_sq_modEq_of_coprime`, and
  `isSquare_intCast_iff_forall_primeFactors_of_squarefree_modulus`: unified signed squarefree-core
  and CRT prime-power quadratic residue splitting, constructive canonical CRT roots in
  `Finset.Ico 0 (m * n)`, and squarefree-modulus specialization.

## References

* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers* (2008), Oxford University Press, ISBN 978-0-19-921986-5,
  doi:10.1093/oso/9780199219858.001.0001.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory* (1990), 2nd ed.,
  Graduate Texts in Mathematics, Springer-Verlag, New York, ISBN 0-387-97329-X,
  doi:10.1007/978-1-4757-2103-4.
* H. Cohen, *A Course in Computational Algebraic Number Theory* (1993), Graduate Texts in
  Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02945-9.

## Tags

linear congruence, Chinese remainder theorem, quadratic residue, squarefree decomposition, ZMod
-/

public section

namespace PaperLib.Data.FinsetCRTCoverSqfreeInterop

/-!
## Section 1: Floor-Quotient Remainder Canonicalization for Linear Congruences and `ZMod`
-/

section FloorRemainderCanonicalization

/-- For `0 < k` and any `x : ℤ`, the rational floor-remainder `x - k * ⌊(x : ℚ) / (k : ℚ)⌋` lies
in the half-open canonical interval `Finset.Ico 0 k`. -/
theorem sub_mul_floorRatDiv_mem_Ico {k : ℤ} (hk : 0 < k) (x : ℤ) :
    x - k * ⌊(x : ℚ) / (k : ℚ)⌋ ∈ Finset.Ico 0 k := by
  rw [Int.sub_mul_floor_ratCast_div_eq_emod hk]
  exact Int.emod_mem_Ico hk x

/-- For `0 < k` and any `x : ℤ`, the rational floor-remainder `x - k * ⌊(x : ℚ) / (k : ℚ)⌋` lies
in the closed canonical interval `Finset.Icc 0 (k - 1)`. -/
theorem sub_mul_floorRatDiv_mem_Icc {k : ℤ} (hk : 0 < k) (x : ℤ) :
    x - k * ⌊(x : ℚ) / (k : ℚ)⌋ ∈ Finset.Icc 0 (k - 1) := by
  rw [Int.sub_mul_floor_ratCast_div_eq_emod hk]
  exact Int.emod_mem_Icc hk x

/-- For `0 < k` and `x : ℤ`, the rational floor-remainder is nonnegative. -/
theorem sub_mul_floorRatDiv_nonneg {k : ℤ} (hk : 0 < k) (x : ℤ) :
    0 ≤ x - k * ⌊(x : ℚ) / (k : ℚ)⌋ :=
  (Finset.mem_Ico.mp (sub_mul_floorRatDiv_mem_Ico hk x)).1

/-- For `0 < k` and `x : ℤ`, the rational floor-remainder is strictly less than `k`. -/
theorem sub_mul_floorRatDiv_lt {k : ℤ} (hk : 0 < k) (x : ℤ) :
    x - k * ⌊(x : ℚ) / (k : ℚ)⌋ < k :=
  (Finset.mem_Ico.mp (sub_mul_floorRatDiv_mem_Ico hk x)).2

/-- For `0 < k`, the rational floor-remainder `x - k * ⌊(x : ℚ) / (k : ℚ)⌋` is congruent to `x`
modulo `k`. -/
theorem sub_mul_floorRatDiv_modEq {k : ℤ} (hk : 0 < k) (x : ℤ) :
    x - k * ⌊(x : ℚ) / (k : ℚ)⌋ ≡ x [ZMOD k] := by
  rw [Int.sub_mul_floor_ratCast_div_eq_emod hk]
  exact Int.mod_modEq x k

/-- Replacing `x` by its rational floor-remainder modulo `k > 0` leaves the affine remainder
`(a * x + b) % k` unchanged. -/
theorem linear_emod_sub_mul_floorRatDiv_eq {k : ℤ} (hk : 0 < k) (a b x : ℤ) :
    (a * (x - k * ⌊(x : ℚ) / (k : ℚ)⌋) + b) % k = (a * x + b) % k := by
  rw [Int.sub_mul_floor_ratCast_div_eq_emod hk, Int.mul_add_emod_eq, Int.emod_emod,
    ← Int.mul_add_emod_eq]

/-- Replacing the target `c` by its rational floor-remainder modulo `k > 0` leaves
`Int.linearCongruenceSolutions k a b c` unchanged. -/
@[simp, grind =]
theorem linearCongruenceSolutions_sub_mul_floorRatDiv {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    Int.linearCongruenceSolutions k a b (c - k * ⌊(c : ℚ) / (k : ℚ)⌋) =
      Int.linearCongruenceSolutions k a b c :=
  Int.ModEq.linearCongruenceSolutions_eq (Int.ModEq.refl a) (Int.ModEq.refl b)
    (sub_mul_floorRatDiv_modEq hk c)

/-- Replacing all three affine parameters `a, b, c` by their rational floor-remainders modulo
`k > 0` preserves `Int.linearCongruenceSolutions`. -/
theorem linearCongruenceSolutions_sub_mul_floorRatDiv_all {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    Int.linearCongruenceSolutions k
        (a - k * ⌊(a : ℚ) / (k : ℚ)⌋)
        (b - k * ⌊(b : ℚ) / (k : ℚ)⌋)
        (c - k * ⌊(c : ℚ) / (k : ℚ)⌋) =
      Int.linearCongruenceSolutions k a b c :=
  Int.ModEq.linearCongruenceSolutions_eq (sub_mul_floorRatDiv_modEq hk a)
    (sub_mul_floorRatDiv_modEq hk b) (sub_mul_floorRatDiv_modEq hk c)

/-- Replacing the target `c` by its rational floor-remainder modulo `k > 0` leaves the minimal
nonnegative solution `Int.minLinearCongruenceSol k a b c` unchanged. -/
@[simp, grind =]
theorem minLinearCongruenceSol_sub_mul_floorRatDiv {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    Int.minLinearCongruenceSol k a b (c - k * ⌊(c : ℚ) / (k : ℚ)⌋) =
      Int.minLinearCongruenceSol k a b c :=
  Int.ModEq.minLinearCongruenceSol_eq (Int.ModEq.refl a) (Int.ModEq.refl b)
    (sub_mul_floorRatDiv_modEq hk c)

/-- Canonical filter simplification: filtering `Finset.Ico 0 k` by equality of `(a * x + b) % k`
with the rational floor-remainder `c - k * ⌊(c : ℚ) / (k : ℚ)⌋` coincides with
`Int.linearCongruenceSolutions k a b c` for `0 < k`. -/
@[scoped simp]
theorem floorRatDiv_emod_linearCongruence_canon_simp {k : ℤ} (hk : 0 < k) (a b c : ℤ) :
    (Finset.Ico (0 : ℤ) k).filter (fun x ↦ (a * x + b) % k = c - k * ⌊(c : ℚ) / (k : ℚ)⌋) =
      Int.linearCongruenceSolutions k a b c := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Int.mem_linearCongruenceSolutions,
    Int.sub_mul_floor_ratCast_div_eq_emod hk, and_assoc]

/-- Given any integer solution `x₀` to `(a * x₀ + b) % k = c % k` with `0 < k`, the minimal
nonnegative solution `Int.minLinearCongruenceSol k a b c` equals the rational floor-remainder of
`x₀` modulo the reduced step `k / Int.gcd a k`. -/
theorem minLinearCongruenceSol_eq_sub_mul_floorRatDiv {k a b c x₀ : ℤ} (hk : 0 < k)
    (hx₀ : (a * x₀ + b) % k = c % k) :
    Int.minLinearCongruenceSol k a b c =
      x₀ - (k / (Int.gcd a k : ℤ)) *
        ⌊(x₀ : ℚ) / ((k / (Int.gcd a k : ℤ) : ℤ) : ℚ)⌋ := by
  have hd_pos : 0 < k / (Int.gcd a k : ℤ) := Int.ediv_gcd_pos_of_pos hk a
  rw [Int.minLinearCongruenceSol_eq_emod_ediv_gcd hk hx₀,
    Int.sub_mul_floor_ratCast_div_eq_emod hd_pos]

/-- Under `0 < k` and `Int.gcd a k = 1`, the unique canonical solution
`Int.minLinearCongruenceSol k a b c` equals the rational floor-remainder of
`Int.gcdA a k * (c - b)` modulo `k`. -/
theorem minLinearCongruenceSol_eq_gcdA_sub_mul_floorRatDiv_of_gcd_eq_one {k a : ℤ}
    (hk : 0 < k) (hgcd : Int.gcd a k = 1) (b c : ℤ) :
    Int.minLinearCongruenceSol k a b c =
      Int.gcdA a k * (c - b) -
        k * ⌊((Int.gcdA a k * (c - b) : ℤ) : ℚ) / (k : ℚ)⌋ := by
  rw [Int.minLinearCongruenceSol_eq_gcdA_mul_sub_emod hk hgcd b c,
    Int.sub_mul_floor_ratCast_div_eq_emod hk]

/-- Given any Bézout relation `a * u + k * v = 1` with `0 < k`, `Int.minLinearCongruenceSol k a b c`
equals the rational floor-remainder of `u * (c - b)` modulo `k`. -/
theorem minLinearCongruenceSol_eq_mul_sub_floorRatDiv_of_bezout {k a u v : ℤ}
    (hk : 0 < k) (hbez : a * u + k * v = 1) (b c : ℤ) :
    Int.minLinearCongruenceSol k a b c =
      u * (c - b) - k * ⌊((u * (c - b) : ℤ) : ℚ) / (k : ℚ)⌋ := by
  rw [Int.minLinearCongruenceSol_eq_mul_sub_emod hk hbez b c,
    Int.sub_mul_floor_ratCast_div_eq_emod hk]

/-- For `0 < k`, the rational floor-remainder `x - k * ⌊(x : ℚ) / (k : ℚ)⌋` lies in
`Int.linearCongruenceSolutions k a b c` if and only if `(a * x + b) % k = c % k`. -/
theorem sub_mul_floorRatDiv_mem_linearCongruenceSolutions_iff {k : ℤ} (hk : 0 < k)
    (a b c x : ℤ) :
    x - k * ⌊(x : ℚ) / (k : ℚ)⌋ ∈ Int.linearCongruenceSolutions k a b c ↔
      (a * x + b) % k = c % k := by
  rw [Int.mem_linearCongruenceSolutions, linear_emod_sub_mul_floorRatDiv_eq hk]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨sub_mul_floorRatDiv_nonneg hk x, sub_mul_floorRatDiv_lt hk x, h⟩⟩

/-- For any positive modulus `m : ℕ` and `x : ℤ`, the canonical representative
`((x : ZMod m).val : ℤ)` equals the rational floor-remainder `x - m * ⌊(x : ℚ) / (m : ℚ)⌋`. -/
theorem zmod_val_eq_sub_mul_floorRatDiv {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ((x : ZMod m).val : ℤ) = x - (m : ℤ) * ⌊(x : ℚ) / (m : ℚ)⌋ := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hlt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hm_pos
  have hnonneg : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x hm_pos.ne'
  have hcast : ((x : ZMod m) : ZMod m) = ((x % (m : ℤ)).toNat : ZMod m) := by
    have h1 : ((x % (m : ℤ)).toNat : ℤ) = x % (m : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [← Int.cast_natCast, h1]
    exact (ZMod.intCast_eq_intCast_iff x (x % (m : ℤ)) m).mpr (Int.mod_modEq x m).symm
  have hval : (x : ZMod m).val = (x % (m : ℤ)).toNat := by
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hsub := Int.sub_mul_floor_ratCast_div_eq_emod hm_pos x
  rw [Int.cast_natCast] at hsub
  rw [hval, Int.toNat_of_nonneg hnonneg, hsub]

/-- For any positive modulus `m : ℕ` and any residue `x : ZMod m`, `(x.val : ℤ)` belongs to
`Finset.Ico 0 (m : ℤ)`. -/
theorem zmod_val_mem_Ico {m : ℕ} (hm : 0 < m) (x : ZMod m) :
    (x.val : ℤ) ∈ Finset.Ico (0 : ℤ) (m : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  exact Finset.mem_Ico.mpr ⟨Nat.cast_nonneg x.val, Nat.cast_lt.mpr (ZMod.val_lt x)⟩

/-- Casting the rational floor-remainder `x - m * ⌊(x : ℚ) / (m : ℚ)⌋` to `ZMod m` recovers
`(x : ZMod m)` for every modulus `m : ℕ`. -/
theorem zmod_intCast_sub_mul_floorRatDiv (m : ℕ) (x : ℤ) :
    ((x - (m : ℤ) * ⌊(x : ℚ) / (m : ℚ)⌋ : ℤ) : ZMod m) = (x : ZMod m) := by
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]

/-- For `0 < m`, an integer `x` solves `(a : ZMod m) * (x : ZMod m) + (b : ZMod m) = (c : ZMod m)`
if and only if its canonical `ZMod.val` representative belongs to
`Int.linearCongruenceSolutions m a b c`. -/
theorem zmod_linear_eq_iff_val_mem_linearCongruenceSolutions {m : ℕ} (hm : 0 < m)
    (a b c x : ℤ) :
    (a : ZMod m) * (x : ZMod m) + (b : ZMod m) = (c : ZMod m) ↔
      ((x : ZMod m).val : ℤ) ∈ Int.linearCongruenceSolutions (m : ℤ) a b c := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hmem := sub_mul_floorRatDiv_mem_linearCongruenceSolutions_iff hm_pos a b c x
  rw [Int.cast_natCast] at hmem
  rw [zmod_val_eq_sub_mul_floorRatDiv hm x, hmem]
  have hcast : ((a * x + b : ℤ) : ZMod m) = (a : ZMod m) * (x : ZMod m) + (b : ZMod m) := by
    push_cast; rfl
  rw [← hcast, ZMod.intCast_eq_intCast_iff]
  rfl

/-- For `0 < m` and `Int.gcd a m = 1`, `Int.minLinearCongruenceSol m a 0 1` provides an explicit
canonical multiplicative inverse of `(a : ZMod m)`. -/
theorem zmod_mul_minLinearCongruenceSol_eq_one {m : ℕ} (hm : 0 < m) {a : ℤ}
    (hgcd : Int.gcd a m = 1) :
    (a : ZMod m) * (Int.minLinearCongruenceSol (m : ℤ) a 0 1 : ZMod m) = 1 := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hsol : (a * Int.minLinearCongruenceSol (m : ℤ) a 0 1 + 0) % (m : ℤ) = 1 % (m : ℤ) :=
    Int.linear_emod_minLinearCongruenceSol_of_gcd_eq_one hm_pos hgcd 0 1
  rw [add_zero] at hsol
  have hmod : a * Int.minLinearCongruenceSol (m : ℤ) a 0 1 ≡ 1 [ZMOD (m : ℤ)] := hsol
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ m).mpr hmod
  simpa only [Int.cast_mul, Int.cast_one] using hcast

end FloorRemainderCanonicalization

/-!
## Section 2: General Modulus Square-Class Cancellation and Signed Squarefree-Core Reductions
-/

section GeneralModulusSquareClassCancellation

private lemma isUnit_intCast_zmod_of_gcd_eq_one {m : ℕ} {z : ℤ} (hcop : Int.gcd z m = 1) :
    IsUnit (z : ZMod m) := by
  have hbez : (Int.gcd z m : ℤ) = z * Int.gcdA z m + (m : ℤ) * Int.gcdB z m :=
    Int.gcd_eq_gcd_ab z m
  rw [hcop, Nat.cast_one] at hbez
  refine isUnit_iff_exists_inv.mpr ⟨(Int.gcdA z m : ZMod m), ?_⟩
  have hcast : ((z * Int.gcdA z m + (m : ℤ) * Int.gcdB z m : ℤ) : ZMod m) = (1 : ZMod m) := by
    rw [← hbez, Int.cast_one]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] using hcast

private lemma exists_intCast_eq_zmod (m : ℕ) (r : ZMod m) : ∃ x : ℤ, (x : ZMod m) = r := by
  cases m with
  | zero => exact ⟨r, rfl⟩
  | succ k => exact ⟨(r.val : ℤ), by simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩

/-- Universal square-class cancellation in any commutative monoid `R`: multiplying by the square
of a unit `z` preserves `IsSquare`. -/
theorem isSquare_mul_sq_iff_of_isUnit {R : Type*} [CommMonoid R] {x y z : R}
    (hz : IsUnit z) (h : x = y * z ^ 2) : IsSquare x ↔ IsSquare y := by
  rcases hz with ⟨u, rfl⟩
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r * (u⁻¹ : Rˣ), ?_⟩
    have hmul : y = x * ((u⁻¹ : Rˣ) : R) ^ 2 := by
      rw [h, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [hmul, hr, sq, mul_mul_mul_comm]
  · rintro ⟨r, rfl⟩
    refine ⟨r * (u : R), ?_⟩
    rw [h, sq, mul_mul_mul_comm]

/-- Direct unit-square cancellation `IsSquare (y * z ^ 2) ↔ IsSquare y` in any commutative monoid
`R` when `IsUnit z`. -/
theorem isSquare_mul_sq_self_iff_of_isUnit {R : Type*} [CommMonoid R] {y z : R}
    (hz : IsUnit z) : IsSquare (y * z ^ 2) ↔ IsSquare y :=
  isSquare_mul_sq_iff_of_isUnit hz rfl

/-- Square-class cancellation in `ZMod m` for an arbitrary modulus `m : ℕ` whenever `(z : ZMod m)`
is a unit. -/
theorem isSquare_intCast_iff_of_mul_sq_eq_of_isUnit {m : ℕ} {x y z : ℤ}
    (hz : IsUnit (z : ZMod m)) (h : x = y * z ^ 2) :
    IsSquare (x : ZMod m) ↔ IsSquare (y : ZMod m) := by
  have hcast : (x : ZMod m) = (y : ZMod m) * (z : ZMod m) ^ 2 := by
    rw [h]; push_cast; rfl
  exact isSquare_mul_sq_iff_of_isUnit hz hcast

/-- Square-class cancellation in `ZMod m` for an arbitrary modulus `m : ℕ` under `Int.gcd z m = 1`
(including `m = 0`). -/
theorem isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one {m : ℕ} {x y z : ℤ}
    (hcop : Int.gcd z m = 1) (h : x = y * z ^ 2) :
    IsSquare (x : ZMod m) ↔ IsSquare (y : ZMod m) :=
  isSquare_intCast_iff_of_mul_sq_eq_of_isUnit (isUnit_intCast_zmod_of_gcd_eq_one hcop) h

/-- An integer cast `(a : ZMod m)` is a square in `ZMod m` if and only if there exists `x : ℤ`
satisfying `x ^ 2 ≡ a [ZMOD m]`. -/
theorem isSquare_intCast_iff_modEq_sq {m : ℕ} {a : ℤ} :
    IsSquare (a : ZMod m) ↔ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD (m : ℤ)] := by
  constructor
  · rintro ⟨r, hr⟩
    rcases exists_intCast_eq_zmod m r with ⟨x, rfl⟩
    refine ⟨x, (ZMod.intCast_eq_intCast_iff (x ^ 2) a m).mp ?_⟩
    simpa only [sq, Int.cast_mul] using hr.symm
  · rintro ⟨x, hx⟩
    refine ⟨(x : ZMod m), ?_⟩
    have hcast : ((x ^ 2 : ℤ) : ZMod m) = (a : ZMod m) :=
      (ZMod.intCast_eq_intCast_iff (x ^ 2) a m).mpr hx
    simpa only [sq, Int.cast_mul] using hcast.symm

/-- For `0 < m`, `(a : ZMod m)` is a square if and only if `a` has a canonical square root in
`Finset.Ico 0 (m : ℤ)`. -/
theorem isSquare_intCast_iff_exists_Ico_sq_modEq {m : ℕ} (hm : 0 < m) {a : ℤ} :
    IsSquare (a : ZMod m) ↔
      ∃ x ∈ Finset.Ico (0 : ℤ) (m : ℤ), x ^ 2 ≡ a [ZMOD (m : ℤ)] := by
  rw [isSquare_intCast_iff_modEq_sq]
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x - (m : ℤ) * ⌊(x : ℚ) / (m : ℚ)⌋, ?_, ?_⟩
    · have hmem := sub_mul_floorRatDiv_mem_Ico hm_pos x
      simpa only [Int.cast_natCast] using hmem
    · have hmod := sub_mul_floorRatDiv_modEq hm_pos x
      rw [Int.cast_natCast] at hmod
      exact (hmod.pow 2).trans hx
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- Constructive square-cancellation witness: if `0 < m`, `Int.gcd z m = 1`, `x = y * z ^ 2`, and
`r ^ 2 ≡ x [ZMOD m]`, then multiplying `r` by `Int.minLinearCongruenceSol m z 0 1` yields a
square root of `y` modulo `m`. -/
theorem modEq_sq_mul_minLinearCongruenceSol_of_mul_sq_eq {m : ℕ} (hm : 0 < m)
    {x y z r : ℤ} (hcop : Int.gcd z m = 1) (h : x = y * z ^ 2)
    (hr : r ^ 2 ≡ x [ZMOD (m : ℤ)]) :
    (r * Int.minLinearCongruenceSol (m : ℤ) z 0 1) ^ 2 ≡ y [ZMOD (m : ℤ)] := by
  set u := Int.minLinearCongruenceSol (m : ℤ) z 0 1
  have hzu : (z : ZMod m) * (u : ZMod m) = 1 := zmod_mul_minLinearCongruenceSol_eq_one hm hcop
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  have hr_zmod : ((r ^ 2 : ℤ) : ZMod m) = (x : ZMod m) :=
    (ZMod.intCast_eq_intCast_iff (r ^ 2) x m).mpr hr
  have hx_zmod : (x : ZMod m) = (y : ZMod m) * (z : ZMod m) ^ 2 := by rw [h]; push_cast; rfl
  calc
    (((r * u) ^ 2 : ℤ) : ZMod m)
        = ((r ^ 2 : ℤ) : ZMod m) * (u : ZMod m) ^ 2 := by push_cast; ring
    _ = (y : ZMod m) * ((z : ZMod m) * (u : ZMod m)) ^ 2 := by
        rw [hr_zmod, hx_zmod]; ring
    _ = (y : ZMod m) := by rw [hzu, one_pow, mul_one]

/-- When `0 < m`, `Int.gcd z m = 1`, and `x = y * z ^ 2`, `(x : ZMod m)` is a square if and only
if some integer `r` satisfies `(r * Int.minLinearCongruenceSol m z 0 1) ^ 2 ≡ y [ZMOD m]`. -/
theorem isSquare_intCast_iff_exists_linear_witness_of_gcd_eq_one {m : ℕ} (hm : 0 < m)
    {x y z : ℤ} (hcop : Int.gcd z m = 1) (h : x = y * z ^ 2) :
    IsSquare (x : ZMod m) ↔
      ∃ r : ℤ, (r * Int.minLinearCongruenceSol (m : ℤ) z 0 1) ^ 2 ≡ y [ZMOD (m : ℤ)] := by
  constructor
  · intro hx
    rcases isSquare_intCast_iff_modEq_sq.mp hx with ⟨r, hr⟩
    exact ⟨r, modEq_sq_mul_minLinearCongruenceSol_of_mul_sq_eq hm hcop h hr⟩
  · rintro ⟨r, hr⟩
    have hy : IsSquare (y : ZMod m) :=
      isSquare_intCast_iff_modEq_sq.mpr ⟨r * Int.minLinearCongruenceSol (m : ℤ) z 0 1, hr⟩
    exact PaperLib.ZMod.isSquare_intCast_of_eq_mul_sq h hy

/-- If `PaperLib.Int.squareRootPart d` is coprime to `m`, then `(d : ZMod m)` is a square if and
only if its signed squarefree core `(PaperLib.Int.squarefreeCore d : ZMod m)` is a square. -/
theorem isSquare_intCast_iff_squarefreeCore_of_coprime {m : ℕ} {d : ℤ}
    (hcop : Nat.Coprime (PaperLib.Int.squareRootPart d) m) :
    IsSquare (d : ZMod m) ↔ IsSquare (PaperLib.Int.squarefreeCore d : ZMod m) := by
  have hgcd : Int.gcd (PaperLib.Int.squareRootPart d : ℤ) m = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hcop
  exact isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one hgcd
    (PaperLib.Int.squarefreeCore_mul_squareRootPart_sq d).symm

/-- For any signed squarefree decomposition `PaperLib.Int.IsSquarefreeDecomp d c s` with
`Nat.Coprime s m`, `(d : ZMod m)` is a square if and only if `(c : ZMod m)` is a square. -/
theorem isSquare_intCast_iff_of_isSquarefreeDecomp {m : ℕ} {d c : ℤ} {s : ℕ}
    (hdec : PaperLib.Int.IsSquarefreeDecomp d c s) (hcop : Nat.Coprime s m) :
    IsSquare (d : ZMod m) ↔ IsSquare (c : ZMod m) := by
  have hgcd : Int.gcd (s : ℤ) m = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hcop
  exact isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one hgcd hdec.mul_sq_eq.symm

/-- Uniqueness-to-congruence bridge: if `a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2` with `b₁ ≠ 0`, `a₁, a₂`
squarefree, and `Nat.Coprime b₁ m`, then `a₁ * b₁ ^ 2` is a square modulo `m` if and only if
`a₂` is a square modulo `m`. -/
theorem isSquare_intCast_eq_of_squarefree_mul_sq_eq {m a₁ a₂ b₁ b₂ : ℕ}
    (hb₁ : b₁ ≠ 0) (ha₁ : Squarefree a₁) (ha₂ : Squarefree a₂)
    (h : a₁ * b₁ ^ 2 = a₂ * b₂ ^ 2) (hcop : Nat.Coprime b₁ m) :
    IsSquare (((a₁ * b₁ ^ 2 : ℕ) : ℤ) : ZMod m) ↔ IsSquare ((a₂ : ℤ) : ZMod m) := by
  have ha_eq : a₁ = a₂ := PaperLib.Nat.eq_of_squarefree_of_mul_sq_eq hb₁ ha₁ ha₂ h
  have hb_eq : b₁ = b₂ := PaperLib.Nat.root_eq_of_squarefree_of_mul_sq_eq ha₁ ha₂ h
  have hgcd : Int.gcd (b₂ : ℤ) m = 1 := by
    rw [← hb_eq]
    simpa only [Int.gcd_natCast_natCast] using hcop
  have hint : ((a₁ * b₁ ^ 2 : ℕ) : ℤ) = (a₂ : ℤ) * (b₂ : ℤ) ^ 2 := by
    rw [ha_eq, hb_eq]; push_cast; rfl
  exact isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one hgcd hint

/-- If `d ≡ 5 (mod 12)`, then `PaperLib.Int.squareRootPart d` is coprime to `12`. -/
theorem coprime_squareRootPart_twelve_of_emod_twelve_eq_five {d : ℤ} (hd : d % 12 = 5) :
    Nat.Coprime (PaperLib.Int.squareRootPart d) 12 := by
  have heval : PaperLib.Int.squarefreeCore d * (PaperLib.Int.squareRootPart d : ℤ) ^ 2 = d :=
    PaperLib.Int.squarefreeCore_mul_squareRootPart_sq d
  have h2 : ¬ 2 ∣ PaperLib.Int.squareRootPart d := by
    rintro ⟨k, hk⟩
    have hd2 : (2 : ℤ) ∣ d := by
      rw [← heval, hk]
      refine ⟨PaperLib.Int.squarefreeCore d * 2 * (k : ℤ) ^ 2, ?_⟩
      push_cast; ring
    omega
  have h3 : ¬ 3 ∣ PaperLib.Int.squareRootPart d := by
    rintro ⟨k, hk⟩
    have hd3 : (3 : ℤ) ∣ d := by
      rw [← heval, hk]
      refine ⟨PaperLib.Int.squarefreeCore d * 3 * (k : ℤ) ^ 2, ?_⟩
      push_cast; ring
    omega
  refine Nat.coprime_of_dvd fun p hp hp_s hp_12 ↦ ?_
  have hp_43 : p ∣ 4 * 3 := hp_12
  rcases hp.dvd_mul.mp hp_43 with hp4 | hp3
  · have hp_22 : p ∣ 2 * 2 := hp4
    have hp2 : p ∣ 2 := (hp.dvd_mul.mp hp_22).elim id id
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    exact h2 (hpeq ▸ hp_s)
  · have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    exact h3 (hpeq ▸ hp_s)

/-- If `d ≡ 5 (mod 12)` and `3 ∣ n`, then `d` is not a square in `ZMod n`. -/
theorem not_isSquare_intCast_of_emod_twelve_eq_five_of_three_dvd {n : ℕ} {d : ℤ}
    (hd : d % 12 = 5) (h3 : 3 ∣ n) : ¬ IsSquare (d : ZMod n) := by
  intro hsq
  have hsq3 : IsSquare (d : ZMod 3) := by
    have hmap := hsq.map (ZMod.castHom h3 (ZMod 3))
    simpa only [map_intCast] using hmap
  rcases isSquare_intCast_iff_modEq_sq.mp hsq3 with ⟨x, hx⟩
  have hmod3 : x ^ 2 % 3 = 2 := by
    have hx' : x ^ 2 % 3 = d % 3 := hx
    omega
  have hx_cases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hsq_mod : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Int.mul_emod]
  rcases hx_cases with h | h | h <;> rw [h] at hsq_mod <;> omega

/-- If `d ≡ 5 (mod 12)` and `p` divides `PaperLib.Int.squarefreeCore d`, then `p ≠ 2`, `p ≠ 3`,
and both `(d : ZMod p)` and `(PaperLib.Int.squarefreeCore d : ZMod p)` vanish and hence are
squares in `ZMod p`. -/
theorem isSquare_intCast_emod_twelve_eq_five_prime_dvd {p : ℕ} {d : ℤ}
    (hd : d % 12 = 5) (hdvd : (p : ℤ) ∣ PaperLib.Int.squarefreeCore d) :
    p ≠ 2 ∧ p ≠ 3 ∧ IsSquare (d : ZMod p) ∧
      IsSquare (PaperLib.Int.squarefreeCore d : ZMod p) := by
  have hc0 : (PaperLib.Int.squarefreeCore d : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (PaperLib.Int.squarefreeCore d) p).mpr hdvd
  have hdvd_d : (p : ℤ) ∣ d := by
    rw [← PaperLib.Int.squarefreeCore_mul_squareRootPart_sq d]
    exact dvd_mul_of_dvd_left hdvd _
  have hd0 : (d : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd_d
  have hne2 : p ≠ 2 := by
    rintro rfl
    rcases hdvd_d with ⟨k, rfl⟩
    omega
  have hne3 : p ≠ 3 := by
    rintro rfl
    rcases hdvd_d with ⟨k, rfl⟩
    omega
  refine ⟨hne2, hne3, ?_, ?_⟩
  · rw [hd0]; exact IsSquare.zero
  · rw [hc0]; exact IsSquare.zero

/-- For coprime integers `a, b : ℤ` and any prime `p` dividing `a ^ 2 + 3 * b ^ 2`, `-3` is a
square in `ZMod p`. -/
theorem isSquare_neg_three_of_dvd_sq_add_three_mul_sq {a b : ℤ} {p : ℕ}
    (hp : p.Prime) (hgcd : Int.gcd a b = 1) (hdvd : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2) :
    IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((a ^ 2 + 3 * b ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 3 * b ^ 2) p).mpr hdvd
  have heq : (a : ZMod p) ^ 2 = (-3 : ZMod p) * (b : ZMod p) ^ 2 := by
    push_cast at hzero
    linear_combination hzero
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro hb0
    have ha2 : (a : ZMod p) * (a : ZMod p) = 0 := by
      rw [← sq, heq, hb0]; ring
    have ha0 : (a : ZMod p) = 0 := mul_self_eq_zero.mp ha2
    exact PaperLib.ZMod.not_both_zero_of_gcd_eq_one hgcd ha0 hb0
  have hsq : IsSquare ((-3 : ZMod p) * (b : ZMod p) ^ 2) := by
    rw [← heq]
    exact IsSquare.sq (a : ZMod p)
  exact (isSquare_mul_sq_iff hb_ne).mp hsq

/-- Squarefree factorization of coprime norms `a ^ 2 + 3 * b ^ 2` with `3 ∣ a` and `3 ∤ b`:
`a ^ 2 + 3 * b ^ 2 = 3 * m₁ * s₁ ^ 2` with `0 < s₁`, `Odd m₁`, `¬ 3 ∣ m₁`, `Squarefree m₁`,
and every prime divisor `p ∣ m₁` satisfies `p ≠ 2`, `p ≠ 3`, and `IsSquare (-3 : ZMod p)`. -/
theorem exists_squarefree_factorization_sq_add_three_mul_sq_isSquare_neg_three {a b : ℤ}
    (hgcd : Int.gcd a b = 1) (ha3 : (3 : ℤ) ∣ a) (hb3 : ¬ (3 : ℤ) ∣ b) :
    ∃ (m₁ s₁ : ℕ), a ^ 2 + 3 * b ^ 2 = 3 * (m₁ : ℤ) * (s₁ : ℤ) ^ 2 ∧
      0 < s₁ ∧ Odd m₁ ∧ ¬ 3 ∣ m₁ ∧ Squarefree m₁ ∧
      ∀ p : ℕ, p.Prime → p ∣ m₁ → p ≠ 2 ∧ p ≠ 3 ∧ IsSquare (-3 : ZMod p) := by
  rcases ha3 with ⟨a', rfl⟩
  set n : ℤ := 3 * a' ^ 2 + b ^ 2
  have hb_ne : b ≠ 0 := fun hb0 ↦ hb3 ⟨0, by simp [hb0]⟩
  have hn_pos : 0 < n := by
    have ha_sq : 0 ≤ 3 * a' ^ 2 := by positivity
    have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    omega
  have hdec := PaperLib.Int.isSquarefreeDecomp_squarefreeCore hn_pos.ne'
  have hc_nonneg : 0 ≤ PaperLib.Int.squarefreeCore n :=
    PaperLib.Int.squarefreeCore_nonneg_iff.mpr hn_pos.le
  set m₁ : ℕ := (PaperLib.Int.squarefreeCore n).natAbs
  set s₁ : ℕ := PaperLib.Int.squareRootPart n
  have hm₁_cast : (m₁ : ℤ) = PaperLib.Int.squarefreeCore n :=
    Int.natAbs_of_nonneg hc_nonneg
  have hfac : (3 * a') ^ 2 + 3 * b ^ 2 = 3 * (m₁ : ℤ) * (s₁ : ℤ) ^ 2 := by
    have hn_eq : n = (m₁ : ℤ) * (s₁ : ℤ) ^ 2 := by
      rw [hm₁_cast, hdec.mul_sq_eq]
    dsimp only [n] at hn_eq
    linear_combination 3 * hn_eq
  have hsq : Squarefree m₁ := hdec.squarefree_natAbs
  have h3 : ¬ 3 ∣ m₁ := by
    rintro ⟨k, hk⟩
    have h3n : (3 : ℤ) ∣ n := by
      rw [← hdec.mul_sq_eq, ← hm₁_cast, hk]
      exact ⟨(k : ℤ) * (s₁ : ℤ) ^ 2, by push_cast; ring⟩
    have h3b2 : (3 : ℤ) ∣ b ^ 2 := by
      rcases h3n with ⟨t, ht⟩
      exact ⟨t - a' ^ 2, by dsimp only [n] at ht; linear_combination ht⟩
    have h3b : (3 : ℤ) ∣ b := Int.prime_three.dvd_of_dvd_pow h3b2
    exact hb3 h3b
  have hodd : Odd m₁ := by
    by_contra hnot
    have hm_even : 2 ∣ m₁ := Even.two_dvd (Nat.not_odd_iff_even.mp hnot)
    have h4_ndvd : ¬ 4 ∣ m₁ := by
      intro h4
      have h2sq : 2 * 2 ∣ m₁ := h4
      have hu : IsUnit 2 := hsq 2 h2sq
      exact absurd (Nat.isUnit_iff.mp hu) (by decide)
    have hab_mod : (3 * a') % 2 = 0 ∧ b % 2 = 1 ∨
        (3 * a') % 2 = 1 ∧ b % 2 = 0 ∨
        (3 * a') % 2 = 1 ∧ b % 2 = 1 := by
      have h2_ndvd : ¬ ((2 : ℤ) ∣ 3 * a' ∧ (2 : ℤ) ∣ b) := by
        rintro ⟨h2a, h2b⟩
        have h2gcd : (2 : ℕ) ∣ Int.gcd (3 * a') b := Int.dvd_gcd h2a h2b
        rw [hgcd] at h2gcd
        omega
      omega
    rcases hab_mod with ⟨ha_ev, hb_odd⟩ | ⟨ha_odd, hb_ev⟩ | ⟨ha_odd, hb_odd⟩
    · have hsum_odd : ((3 * a') ^ 2 + 3 * b ^ 2) % 2 = 1 := by
        rw [Int.add_emod, Int.mul_emod 3, sq, sq, Int.mul_emod (3 * a'), Int.mul_emod b,
          ha_ev, hb_odd]
        norm_num
      rw [hfac] at hsum_odd
      rcases hm_even with ⟨k, hk⟩
      rw [hk] at hsum_odd
      push_cast at hsum_odd
      have h2 : (2 : ℤ) ∣ 3 * (2 * (k : ℤ)) * (s₁ : ℤ) ^ 2 :=
        ⟨3 * (k : ℤ) * (s₁ : ℤ) ^ 2, by ring⟩
      omega
    · have hsum_odd : ((3 * a') ^ 2 + 3 * b ^ 2) % 2 = 1 := by
        rw [Int.add_emod, Int.mul_emod 3, sq, sq, Int.mul_emod (3 * a'), Int.mul_emod b,
          ha_odd, hb_ev]
        norm_num
      rw [hfac] at hsum_odd
      rcases hm_even with ⟨k, hk⟩
      rw [hk] at hsum_odd
      push_cast at hsum_odd
      have h2 : (2 : ℤ) ∣ 3 * (2 * (k : ℤ)) * (s₁ : ℤ) ^ 2 :=
        ⟨3 * (k : ℤ) * (s₁ : ℤ) ^ 2, by ring⟩
      omega
    · have hsum_mod8 : ((3 * a') ^ 2 + 3 * b ^ 2) % 8 = 4 := by
        have ha_sq : (3 * a') ^ 2 % 8 = 1 := by
          have hcas : (3 * a') % 8 = 1 ∨ (3 * a') % 8 = 3 ∨
              (3 * a') % 8 = 5 ∨ (3 * a') % 8 = 7 := by omega
          rcases hcas with h | h | h | h <;> simp [sq, Int.mul_emod, h]
        have hb_sq : b ^ 2 % 8 = 1 := by
          have hcas : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
          rcases hcas with h | h | h | h <;> simp [sq, Int.mul_emod, h]
        omega
      rw [hfac] at hsum_mod8
      rcases hm_even with ⟨k, hk⟩
      have hs_cases : s₁ % 2 = 0 ∨ s₁ % 2 = 1 := by omega
      rcases hs_cases with hs_ev | hs_odd
      · have hs_dvd : 2 ∣ s₁ := Nat.dvd_of_mod_eq_zero hs_ev
        rcases hs_dvd with ⟨t, ht⟩
        rw [hk, ht] at hsum_mod8
        push_cast at hsum_mod8
        have h8 : ((8 : ℤ) ∣ 3 * (2 * (k : ℤ)) * (2 * (t : ℤ)) ^ 2) :=
          ⟨3 * (k : ℤ) * (t : ℤ) ^ 2, by ring⟩
        omega
      · have hmod4 : (3 * (m₁ : ℤ) * (s₁ : ℤ) ^ 2) % 4 = 2 := by
          have hk4 : (m₁ : ℤ) % 4 = 2 := by omega
          have hs4 : (s₁ : ℤ) ^ 2 % 4 = 1 := by
            have hs_c : (s₁ : ℤ) % 4 = 1 ∨ (s₁ : ℤ) % 4 = 3 := by omega
            rcases hs_c with h | h <;> simp [sq, Int.mul_emod, h]
          rw [Int.mul_emod, Int.mul_emod 3, hk4, hs4]
          norm_num
        omega
  refine ⟨m₁, s₁, hfac, hdec.root_pos, hodd, h3, hsq, fun p hp hp_dvd ↦ ?_⟩
  have hp_dvd_sum : (p : ℤ) ∣ (3 * a') ^ 2 + 3 * b ^ 2 := by
    rw [hfac]
    have hpz : (p : ℤ) ∣ (m₁ : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
    rcases hpz with ⟨k, hk⟩
    exact ⟨3 * k * (s₁ : ℤ) ^ 2, by rw [hk]; ring⟩
  exact ⟨hodd.ne_two_of_dvd_nat hp_dvd, fun h ↦ h3 (h ▸ hp_dvd),
    isSquare_neg_three_of_dvd_sq_add_three_mul_sq hp hgcd hp_dvd_sum⟩

end GeneralModulusSquareClassCancellation

/-!
## Section 3: CRT and Prime-Power Factorization of Square-Class Solvability
-/

section CRTPrimePowerQuadraticResidues

private lemma chineseRemainder_fst {m n : ℕ} (hcop : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x :=
  DFunLike.congr_fun
    (Subsingleton.elim
      ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (ZMod.castHom (dvd_mul_right m n) (ZMod m)))
    x

private lemma chineseRemainder_snd {m n : ℕ} (hcop : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder hcop x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x :=
  DFunLike.congr_fun
    (Subsingleton.elim
      ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)))
    x

/-- A ring equivalence `e : R ≃+* S` reflects and preserves `IsSquare`. -/
theorem isSquare_ringEquiv_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) (x : R) :
    IsSquare (e x) ↔ IsSquare x := by
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using h.map e.symm
  · exact fun h ↦ h.map e

/-- An element `(a, b) : R × S` is a square if and only if both coordinates are squares. -/
theorem isSquare_prod_iff {R S : Type*} [Mul R] [Mul S] (x : R × S) :
    IsSquare x ↔ IsSquare x.1 ∧ IsSquare x.2 := by
  constructor
  · rintro ⟨⟨r₁, r₂⟩, h⟩
    exact ⟨⟨r₁, congrArg Prod.fst h⟩, ⟨r₂, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    exact ⟨(r₁, r₂), Prod.ext hr₁ hr₂⟩

/-- A dependent tuple `f : ∀ i, R i` is a square if and only if every coordinate `f i` is a
square. -/
theorem isSquare_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, Mul (R i)] (f : ∀ i, R i) :
    IsSquare f ↔ ∀ i, IsSquare (f i) := by
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨g i, rfl⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩

/-- Transport of `IsSquare` across a binary product ring equivalence `e : R ≃+* S × T`. -/
theorem isSquare_ringEquiv_prod_iff {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (e : R ≃+* S × T) (x : R) :
    IsSquare x ↔ IsSquare (e x).1 ∧ IsSquare (e x).2 := by
  rw [← isSquare_ringEquiv_iff e x, isSquare_prod_iff]

/-- Transport of `IsSquare` across a dependent-product ring equivalence `e : R ≃+* ∀ i, S i`. -/
theorem isSquare_ringEquiv_pi_iff {ι : Type*} {R : Type*} {S : ι → Type*}
    [Semiring R] [∀ i, Semiring (S i)] (e : R ≃+* ∀ i, S i) (x : R) :
    IsSquare x ↔ ∀ i, IsSquare (e x i) := by
  rw [← isSquare_ringEquiv_iff e x, isSquare_pi_iff]

/-- Binary CRT splitting of `IsSquare` on `ZMod (m * n)` for coprime moduli `m, n : ℕ`. -/
theorem isSquare_zmod_mul_iff_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (x : ZMod (m * n)) :
    IsSquare x ↔
      IsSquare (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) ∧
      IsSquare (ZMod.castHom (dvd_mul_left n m) (ZMod n) x) := by
  rw [isSquare_ringEquiv_prod_iff (ZMod.chineseRemainder hcop) x,
    chineseRemainder_fst hcop x, chineseRemainder_snd hcop x]

/-- Binary CRT splitting of `IsSquare (a : ZMod (m * n))` for coprime moduli `m, n : ℕ`. -/
theorem isSquare_intCast_mul_iff_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (a : ℤ) :
    IsSquare (a : ZMod (m * n)) ↔ IsSquare (a : ZMod m) ∧ IsSquare (a : ZMod n) := by
  simpa only [map_intCast] using isSquare_zmod_mul_iff_of_coprime hcop (a : ZMod (m * n))

/-- Finite-product CRT splitting of `IsSquare (a : ZMod (∏ i, m i))` for pairwise coprime moduli
indexed by a finite type `ι`. -/
theorem isSquare_intCast_prod_iff_of_pairwise_coprime {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) (a : ℤ) :
    IsSquare (a : ZMod (∏ i, m i)) ↔ ∀ i, IsSquare (a : ZMod (m i)) := by
  have heq := isSquare_ringEquiv_pi_iff (ZMod.prodEquivPi m hcop) (a : ZMod (∏ i, m i))
  simpa only [ZMod.prodEquivPi_apply, map_intCast] using heq

/-- `Finset`-product CRT splitting of `IsSquare (a : ZMod (∏ i ∈ s, m i))` for pairwise coprime
moduli on `s : Finset ι`. -/
theorem isSquare_intCast_finsetProd_iff_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) (a : ℤ) :
    IsSquare (a : ZMod (∏ i ∈ s, m i)) ↔ ∀ i ∈ s, IsSquare (a : ZMod (m i)) := by
  have hcop' : Pairwise fun i j : s ↦ Nat.Coprime (m i.1) (m j.1) := by
    intro i j hij
    exact hcop i.2 j.2 (fun h ↦ hij (Subtype.ext h))
  have hprod : (∏ i ∈ s, m i) = ∏ i : s, m i.1 := (Finset.prod_coe_sort s m).symm
  rw [hprod, isSquare_intCast_prod_iff_of_pairwise_coprime (fun i : s ↦ m i.1) hcop' a]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- Prime-power CRT factorization of quadratic residue solvability: for any `n ≠ 0`,
`(a : ZMod n)` is a square if and only if `(a : ZMod (p ^ n.factorization p))` is a square for
every prime factor `p ∈ n.primeFactors`. -/
theorem isSquare_intCast_iff_forall_primeFactors {n : ℕ} (hn : n ≠ 0) (a : ℤ) :
    IsSquare (a : ZMod n) ↔
      ∀ p ∈ n.primeFactors, IsSquare (a : ZMod (p ^ n.factorization p)) := by
  have heq := isSquare_ringEquiv_pi_iff (ZMod.equivPi n hn) (a : ZMod n)
  simp only [ZMod.equivPi_apply, map_intCast] at heq
  rw [heq]
  exact ⟨fun h p hp ↦ h ⟨p, hp⟩, fun h p ↦ h p.1 p.2⟩

/-- Combined signed squarefree-core and prime-power CRT splitting: if `n ≠ 0` and
`Nat.Coprime (PaperLib.Int.squareRootPart d) n`, then `(d : ZMod n)` is a square if and only if
`(PaperLib.Int.squarefreeCore d : ZMod (p ^ n.factorization p))` is a square for all
`p ∈ n.primeFactors`. -/
theorem isSquare_intCast_squarefreeCore_crt_iff {n : ℕ} (hn : n ≠ 0) {d : ℤ}
    (hcop : Nat.Coprime (PaperLib.Int.squareRootPart d) n) :
    IsSquare (d : ZMod n) ↔
      ∀ p ∈ n.primeFactors,
        IsSquare (PaperLib.Int.squarefreeCore d : ZMod (p ^ n.factorization p)) :=
  (isSquare_intCast_iff_squarefreeCore_of_coprime hcop).trans
    (isSquare_intCast_iff_forall_primeFactors hn (PaperLib.Int.squarefreeCore d))

/-- Main bridge theorem: for `n ≠ 0`, any signed squarefree decomposition
`PaperLib.Int.IsSquarefreeDecomp x y z`, and `Nat.Coprime z n`, `(x : ZMod n)` is a square in
`ZMod n` if and only if `(y : ZMod (p ^ n.factorization p))` is a square for every
`p ∈ n.primeFactors`. -/
theorem squarefreeMulSq_crtQuadraticResidue_split_iff {n : ℕ} (hn : n ≠ 0)
    {x y : ℤ} {z : ℕ} (hdec : PaperLib.Int.IsSquarefreeDecomp x y z)
    (hcop : Nat.Coprime z n) :
    IsSquare (x : ZMod n) ↔
      ∀ p ∈ n.primeFactors, IsSquare (y : ZMod (p ^ n.factorization p)) :=
  (isSquare_intCast_iff_of_isSquarefreeDecomp hdec hcop).trans
    (isSquare_intCast_iff_forall_primeFactors hn y)

/-- General integer-square factor CRT splitting without requiring `y` to be squarefree: if
`n ≠ 0`, `x = y * z ^ 2`, and `Int.gcd z n = 1`, then `(x : ZMod n)` is a square if and only if
`(y : ZMod (p ^ n.factorization p))` is a square for all `p ∈ n.primeFactors`. -/
theorem isSquare_intCast_mul_sq_crt_iff {n : ℕ} (hn : n ≠ 0) {x y z : ℤ}
    (hcop : Int.gcd z n = 1) (h : x = y * z ^ 2) :
    IsSquare (x : ZMod n) ↔
      ∀ p ∈ n.primeFactors, IsSquare (y : ZMod (p ^ n.factorization p)) :=
  (isSquare_intCast_iff_of_mul_sq_eq_of_gcd_eq_one hcop h).trans
    (isSquare_intCast_iff_forall_primeFactors hn y)

/-- Constructive CRT gluing of quadratic-residue roots into the canonical interval
`Finset.Ico 0 (m * n)` via `Int.minLinearCongruenceSol` and rational floor-remainders: given
coprime positive moduli `m, n` and roots `r₁ ^ 2 ≡ a [ZMOD m]` and `r₂ ^ 2 ≡ a [ZMOD n]`, there
exists `x ∈ Finset.Ico 0 (m * n)` satisfying `x ≡ r₁ [ZMOD m]`, `x ≡ r₂ [ZMOD n]`, and
`x ^ 2 ≡ a [ZMOD m * n]`. -/
theorem exists_canonical_sq_modEq_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {a r₁ r₂ : ℤ}
    (hr₁ : r₁ ^ 2 ≡ a [ZMOD (m : ℤ)]) (hr₂ : r₂ ^ 2 ≡ a [ZMOD (n : ℤ)]) :
    ∃ x ∈ Finset.Ico (0 : ℤ) ((m * n : ℕ) : ℤ),
      x ≡ r₁ [ZMOD (m : ℤ)] ∧ x ≡ r₂ [ZMOD (n : ℤ)] ∧
      x ^ 2 ≡ a [ZMOD ((m * n : ℕ) : ℤ)] := by
  have hmn_pos : (0 : ℤ) < ((m * n : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos hm hn)
  have hgcd_mn : Int.gcd (m : ℤ) (n : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hcop
  set u : ℤ := Int.minLinearCongruenceSol (n : ℤ) (m : ℤ) 0 1
  have hmu : (m : ℤ) * u ≡ 1 [ZMOD (n : ℤ)] := by
    have hsol := Int.linear_emod_minLinearCongruenceSol_of_gcd_eq_one
      (Nat.cast_pos.mpr hn) hgcd_mn 0 1
    change (m : ℤ) * u % (n : ℤ) = 1 % (n : ℤ)
    simpa only [u, add_zero] using hsol
  set w : ℤ := r₁ + (m : ℤ) * u * (r₂ - r₁)
  set x : ℤ := w - ((m * n : ℕ) : ℤ) * ⌊(w : ℚ) / (((m * n : ℕ) : ℤ) : ℚ)⌋
  have hx_mem : x ∈ Finset.Ico (0 : ℤ) ((m * n : ℕ) : ℤ) :=
    sub_mul_floorRatDiv_mem_Ico hmn_pos w
  have hx_w : x ≡ w [ZMOD ((m * n : ℕ) : ℤ)] := sub_mul_floorRatDiv_modEq hmn_pos w
  have hm_dvd_mn : (m : ℤ) ∣ ((m * n : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_right m n)
  have hn_dvd_mn : (n : ℤ) ∣ ((m * n : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_left n m)
  have hx_r1 : x ≡ r₁ [ZMOD (m : ℤ)] := by
    refine (hx_w.of_dvd hm_dvd_mn).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(u * (r₂ - r₁)), by dsimp only [w]; ring⟩
  have hx_r2 : x ≡ r₂ [ZMOD (n : ℤ)] := by
    refine (hx_w.of_dvd hn_dvd_mn).trans ?_
    have h1 : (m : ℤ) * u * (r₂ - r₁) ≡ 1 * (r₂ - r₁) [ZMOD (n : ℤ)] :=
      hmu.mul_right (r₂ - r₁)
    have h2 : r₁ + (m : ℤ) * u * (r₂ - r₁) ≡ r₁ + 1 * (r₂ - r₁) [ZMOD (n : ℤ)] :=
      (Int.ModEq.refl r₁).add h1
    simpa only [one_mul, add_sub_cancel] using h2
  have hx2_m : x ^ 2 ≡ a [ZMOD (m : ℤ)] := (hx_r1.pow 2).trans hr₁
  have hx2_n : x ^ 2 ≡ a [ZMOD (n : ℤ)] := (hx_r2.pow 2).trans hr₂
  have hx2_mn : x ^ 2 ≡ a [ZMOD ((m * n : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hx2_m hx2_n ⊢
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hgcd_mn).mul_dvd hx2_m hx2_n
  exact ⟨x, hx_mem, hx_r1, hx_r2, hx2_mn⟩

/-- Uniqueness of the canonical CRT root in `Finset.Ico 0 (m * n)`: for coprime positive `m, n`,
there is a unique `x ∈ Finset.Ico 0 (m * n)` matching `(r₁ mod m, r₂ mod n)`, and it satisfies
`x ^ 2 ≡ a [ZMOD m * n]`. -/
theorem existsUnique_canonical_sq_modEq_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {a r₁ r₂ : ℤ}
    (hr₁ : r₁ ^ 2 ≡ a [ZMOD (m : ℤ)]) (hr₂ : r₂ ^ 2 ≡ a [ZMOD (n : ℤ)]) :
    ∃! x : ℤ, x ∈ Finset.Ico (0 : ℤ) ((m * n : ℕ) : ℤ) ∧
      x ≡ r₁ [ZMOD (m : ℤ)] ∧ x ≡ r₂ [ZMOD (n : ℤ)] ∧
      x ^ 2 ≡ a [ZMOD ((m * n : ℕ) : ℤ)] := by
  rcases exists_canonical_sq_modEq_of_coprime hm hn hcop hr₁ hr₂ with
    ⟨x, hx_mem, hx1, hx2, hxsq⟩
  refine ⟨x, ⟨hx_mem, hx1, hx2, hxsq⟩, fun y ⟨hy_mem, hy1, hy2, _⟩ ↦ ?_⟩
  have hgcd_mn : Int.gcd (m : ℤ) (n : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hcop
  have hdvd_m : (m : ℤ) ∣ x - y := Int.modEq_iff_dvd.mp (hy1.trans hx1.symm)
  have hdvd_n : (n : ℤ) ∣ x - y := Int.modEq_iff_dvd.mp (hy2.trans hx2.symm)
  have hdvd_mn : ((m * n : ℕ) : ℤ) ∣ x - y := by
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hgcd_mn).mul_dvd hdvd_m hdvd_n
  have hx_b := Finset.mem_Ico.mp hx_mem
  have hy_b := Finset.mem_Ico.mp hy_mem
  rcases hdvd_mn with ⟨k, hk⟩
  have hmn_pos : (0 : ℤ) < ((m * n : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.mul_pos hm hn)
  have hk_zero : k = 0 := by nlinarith
  rw [hk_zero, mul_zero] at hk
  linarith

/-- Squarefree-modulus specialization of prime-power CRT quadratic-residue splitting: if
`Squarefree n`, then `(a : ZMod n)` is a square if and only if `(a : ZMod p)` is a square for
every prime factor `p ∈ n.primeFactors`. -/
theorem isSquare_intCast_iff_forall_primeFactors_of_squarefree_modulus {n : ℕ}
    (hn : Squarefree n) (a : ℤ) :
    IsSquare (a : ZMod n) ↔ ∀ p ∈ n.primeFactors, IsSquare (a : ZMod p) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [isSquare_intCast_iff_forall_primeFactors hn0 a]
  constructor
  · intro h p hp
    have hle : n.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0
        (Nat.dvd_of_mem_primeFactors hp)
    have hpow : p ^ n.factorization p = p := by
      rw [show n.factorization p = 1 by omega, pow_one]
    have hp_sq := h p hp
    rwa [hpow] at hp_sq
  · intro h p hp
    have hle : n.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hn0).mp hn p
    have hpos : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0
        (Nat.dvd_of_mem_primeFactors hp)
    have hpow : p ^ n.factorization p = p := by
      rw [show n.factorization p = 1 by omega, pow_one]
    have hp_sq := h p hp
    rwa [hpow]

/-- Combined signed squarefree decomposition and squarefree-modulus CRT splitting: for
`Squarefree n`, `PaperLib.Int.IsSquarefreeDecomp x y z`, and `Nat.Coprime z n`, `(x : ZMod n)` is
a square if and only if `(y : ZMod p)` is a square for every `p ∈ n.primeFactors`. -/
theorem squarefreeMulSq_crtQuadraticResidue_squarefree_modulus_iff {n : ℕ}
    (hn : Squarefree n) {x y : ℤ} {z : ℕ} (hdec : PaperLib.Int.IsSquarefreeDecomp x y z)
    (hcop : Nat.Coprime z n) :
    IsSquare (x : ZMod n) ↔ ∀ p ∈ n.primeFactors, IsSquare (y : ZMod p) :=
  (isSquare_intCast_iff_of_isSquarefreeDecomp hdec hcop).trans
    (isSquare_intCast_iff_forall_primeFactors_of_squarefree_modulus hn y)

end CRTPrimePowerQuadraticResidues

/-!
## Section 4: Concrete Non-Vacuity and Sharpness Witnesses
-/

section ConcreteWitnesses

/-- Concrete witness for Section 1: canonical floor-remainder filtering, unit-cardinality solution
set, minimal linear congruence solution modulo `13` for `5 * x + 3 ≡ -6 (mod 13)`, and `ZMod.val`
canonicalization. -/
private theorem floorRatDiv_linearCongruence_mod13_witness :
    (Finset.Ico (0 : ℤ) 13).filter
        (fun x ↦ (5 * x + 3) % 13 = -6 - 13 * ⌊((-6 : ℤ) : ℚ) / (13 : ℚ)⌋) =
      Int.linearCongruenceSolutions 13 5 3 (-6) ∧
    (Int.linearCongruenceSolutions 13 5 3 (-6)).card = 1 ∧
    Int.minLinearCongruenceSol 13 5 3 (-6) = 6 ∧
    (((-6 : ℤ) : ZMod 13).val : ℤ) = 7 := by
  refine ⟨floorRatDiv_emod_linearCongruence_canon_simp (by norm_num) 5 3 (-6),
    Int.card_linearCongruenceSolutions_of_gcd_eq_one (by norm_num) (by decide) 3 (-6), ?_, ?_⟩
  · exact (Int.eq_minLinearCongruenceSol_of_gcd_eq_one (by decide) (by norm_num) (by norm_num)
      (by norm_num)).symm
  · rw [zmod_val_eq_sub_mul_floorRatDiv (m := 13) (by norm_num)]
    norm_num

/-- Positive CRT quadratic-residue and signed squarefree-core witness:
`245 = 5 * 7 ^ 2`, `245 % 12 = 5`, `209 = 11 * 19` is coprime to `7`, and `245` is a square
modulo `209` (with root `6`), matching `4 ^ 2 ≡ 5 [ZMOD 11]` and `9 ^ 2 ≡ 5 [ZMOD 19]`. -/
private theorem quadraticResidue_245_mod_209_witness :
    PaperLib.Int.IsSquarefreeDecomp 245 5 7 ∧ (245 : ℤ) % 12 = 5 ∧ Nat.Coprime 7 209 ∧
      IsSquare (245 : ZMod 209) ∧
      (6 : ℤ) ^ 2 ≡ 245 [ZMOD (209 : ℤ)] ∧
      (4 : ℤ) ^ 2 ≡ 5 [ZMOD (11 : ℤ)] ∧
      (9 : ℤ) ^ 2 ≡ 5 [ZMOD (19 : ℤ)] := by
  have hsq5 : Squarefree (5 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree
  have hdec : PaperLib.Int.IsSquarefreeDecomp 245 5 7 :=
    PaperLib.Int.isSquarefreeDecomp_iff.mpr ⟨by norm_num, hsq5, by norm_num⟩
  have hmod209 : (6 : ℤ) ^ 2 ≡ 245 [ZMOD (209 : ℤ)] := by decide
  have hsq209 : IsSquare (245 : ZMod 209) :=
    isSquare_intCast_iff_modEq_sq.mpr ⟨6, hmod209⟩
  exact ⟨hdec, by norm_num, by decide, hsq209, hmod209, by decide, by decide⟩

/-- Negative CRT witness: `245 = 5 * 7 ^ 2` fails to be a square modulo `21 = 3 * 7` because
`245 ≡ 2 (mod 3)` and `2` is not a square in `ZMod 3`. -/
private theorem not_isSquare_245_mod_21_witness :
    PaperLib.Int.IsSquarefreeDecomp 245 5 7 ∧ ¬ IsSquare (2 : ZMod 3) ∧
      ¬ IsSquare (245 : ZMod 21) := by
  have hsq5 : Squarefree (5 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).squarefree
  have hdec : PaperLib.Int.IsSquarefreeDecomp 245 5 7 :=
    PaperLib.Int.isSquarefreeDecomp_iff.mpr ⟨by norm_num, hsq5, by norm_num⟩
  have hnot3 : ¬ IsSquare (2 : ZMod 3) := by
    rintro ⟨r, hr⟩
    fin_cases r <;> revert hr <;> decide
  have hnot21 : ¬ IsSquare (245 : ZMod 21) :=
    not_isSquare_intCast_of_emod_twelve_eq_five_of_three_dvd (n := 21) (d := 245)
      (by norm_num) (by decide)
  exact ⟨hdec, hnot3, hnot21⟩

/-- Sharpness witness for composite moduli: `12 = 3 * 2 ^ 2` with `(2 : ZMod 4) ≠ 0` and
`IsSquare (12 : ZMod 4)`, yet `¬ IsSquare (3 : ZMod 4)`. Thus the hypothesis `IsUnit (z : ZMod m)`
(equivalently `Int.gcd z m = 1`) cannot be weakened to `(z : ZMod m) ≠ 0` when `m` is composite. -/
private theorem nonCoprime_squareFactor_sharpness_witness :
    (12 : ℤ) = 3 * 2 ^ 2 ∧ (2 : ZMod 4) ≠ 0 ∧
      IsSquare (12 : ZMod 4) ∧ ¬ IsSquare (3 : ZMod 4) := by
  have h12 : IsSquare (12 : ZMod 4) := by
    refine ⟨0, ?_⟩
    decide
  have h3 : ¬ IsSquare (3 : ZMod 4) := by
    rintro ⟨r, hr⟩
    fin_cases r <;> revert hr <;> decide
  exact ⟨by norm_num, by decide, h12, h3⟩

/-- Binary norm squarefree factorization witness: `3 ^ 2 + 3 * 2 ^ 2 = 21 = 3 * 7 * 1 ^ 2` with
`Int.gcd 3 2 = 1`, `Squarefree 7`, and `IsSquare (-3 : ZMod 7)`. -/
private theorem binaryNorm_sq_add_three_mul_sq_witness :
    (3 : ℤ) ^ 2 + 3 * 2 ^ 2 = 3 * (7 : ℕ) * (1 : ℕ) ^ 2 ∧
      Int.gcd (3 : ℤ) 2 = 1 ∧ Squarefree (7 : ℕ) ∧ IsSquare (-3 : ZMod 7) := by
  have h7 : Nat.Prime 7 := by decide
  have hsq : IsSquare (-3 : ZMod 7) :=
    isSquare_neg_three_of_dvd_sq_add_three_mul_sq (a := 3) (b := 2) h7 (by decide)
      ⟨3, by norm_num⟩
  exact ⟨by norm_num, by decide, (Nat.prime_iff.mp h7).squarefree, hsq⟩

end ConcreteWitnesses

end PaperLib.Data.FinsetCRTCoverSqfreeInterop
