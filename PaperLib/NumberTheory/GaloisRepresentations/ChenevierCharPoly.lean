/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Chenevier Characteristic-Polynomial Pre-Laws

This module develops characteristic-polynomial pre-laws over arbitrary commutative rings,
motivated by the theory of determinant laws of G. Chenevier (2014) and G. Chenevier and
M. Harris (2013).

Without assuming `(d!)` invertible in `R`, traces alone cannot reconstruct characteristic
polynomials or determinants. Instead, a characteristic-polynomial pre-law (`CharPolyPreLaw`)
tracks a monic formal-degree-`d` polynomial assignment `g ↦ charPoly g` satisfying identity
normalization, cyclic invariance, and signed constant-term multiplicativity (while
`AlgebraCharPolyPreLaw` additionally records degree-`k` scalar homogeneity and Cayley-Hamilton
vanishing on an `R`-algebra `A`). Unlike full Chenevier determinant laws defined as
multiplicative Roby polynomial laws over all commutative `R`-algebras, general pre-laws do not
enforce arbitrary base-change multiplicativity or Amitsur identities on higher coefficients; in
particular, the Newton power-sum identity `powerTrace k g = traceOf (g ^ k)` holds on split
and matrix ground producers (and on genuine determinant laws), rather than on arbitrary
pre-laws. All results in this module are proved under standard Lean axioms.

## Main declarations

* `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.CharPolyPreLaw` and
  `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.AlgebraCharPolyPreLaw`:
  monoid and Cayley-Hamilton `R`-algebra characteristic-polynomial pre-laws of formal
  degree `d`.
* `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.CharPolyPreLaw.mapRing`,
  `CharPolyPreLaw.comap`, `CharPolyPreLaw.directSum`, and `CharPolyPreLaw.twist`:
  base change, monoid pullback, Whitney direct sum, and unit-character twisting.
* `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.newtonPower` and
  `CharPolyPreLaw.ext_of_powerTraces_eq_of_factorial_isUnit`: Newton-Girard recursion and
  uniqueness of pre-laws from `powerTrace` values whenever `d!` is invertible in `R`.
* `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.ofSplitChars`, `ofSplitAlg`,
  `ofMatrixAlg`, and `ofMatrixRep`: split and matrix ground producers.
* `PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly.non_monic_or_wrong_degree_fails`
  and `char_two_distinct_charPolyPreLaw_same_powerTraces`: sharpness counterexamples in
  characteristic `2` and without monic degree normalization.

## References

* G. Chenevier (2014), *The p-adic analytic space of pseudocharacters of a profinite group
  and pseudorepresentations over arbitrary rings*, in *Automorphic Forms and Galois
  Representations*, LMS Lecture Note Series 415, Cambridge Univ. Press, pp. 221--286,
  DOI: `10.1017/CBO9781107446335.008`.
* G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations, II*,
  Cambridge J. Math. 1, 53--73, Section 1.
-/

public section

namespace PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly

open Polynomial

/-! ### Section 1: Characteristic-polynomial pre-laws on monoids -/

/-- A characteristic-polynomial pre-law of formal degree `d` on a monoid `G` over a
commutative ring `R`, assigning to each `g : G` a monic polynomial `charPoly g` of formal
degree `d` satisfying identity normalization, cyclic invariance, and multiplicativity of the
signed constant term. Unlike a full Chenevier determinant law (a multiplicative Roby
polynomial law over all commutative `R`-algebras), a `CharPolyPreLaw` does not require
arbitrary base-change multiplicativity or Amitsur identities on higher coefficients.
Formulating formal degree via `natDegree ≤ d` and `coeff d = 1` behaves uniformly over all
commutative rings (including the zero ring) while coinciding with `Monic` and `natDegree = d`
over every nontrivial ring. -/
structure CharPolyPreLaw (d : ℕ) (G R : Type*) [Monoid G] [CommRing R] where
  /-- The characteristic polynomial attached to an element of `G`. -/
  charPoly : G → R[X]
  /-- Formal degree upper bound on every characteristic polynomial. -/
  natDegree_le : ∀ g : G, (charPoly g).natDegree ≤ d
  /-- Monic normalization of the degree-`d` coefficient. -/
  coeff_top : ∀ g : G, (charPoly g).coeff d = 1
  /-- Normalization at the identity element `1 : G`. -/
  charPoly_one : charPoly 1 = (X - 1) ^ d
  /-- Cyclic (conjugation) invariance of characteristic polynomials. -/
  charPoly_mul_comm : ∀ g h : G, charPoly (g * h) = charPoly (h * g)
  /-- Multiplicativity of the signed constant term `(-1)^d * (charPoly g).coeff 0`. -/
  det_coeff_mul : ∀ g h : G,
    (-1 : R) ^ d * (charPoly (g * h)).coeff 0 =
      ((-1 : R) ^ d * (charPoly g).coeff 0) * ((-1 : R) ^ d * (charPoly h).coeff 0)

attribute [scoped simp] CharPolyPreLaw.charPoly_one

section CharPolyPreLawBasic

variable {d : ℕ} {G R : Type*} [Monoid G] [CommRing R]

/-- Extensionality for `CharPolyPreLaw`: two pre-laws coincide iff their `charPoly` maps agree. -/
@[ext] theorem CharPolyPreLaw.ext {D₁ D₂ : CharPolyPreLaw d G R}
    (h : ∀ g : G, D₁.charPoly g = D₂.charPoly g) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  exact funext h

/-- Over a nontrivial ring, every polynomial `D.charPoly g` has exact `natDegree` equal to `d`. -/
theorem CharPolyPreLaw.natDegree_charPoly [Nontrivial R] (D : CharPolyPreLaw d G R) (g : G) :
    (D.charPoly g).natDegree = d :=
  le_antisymm (D.natDegree_le g)
    (Polynomial.le_natDegree_of_ne_zero (by rw [D.coeff_top g]
                                            exact one_ne_zero))

/-- Every characteristic polynomial assigned by a `CharPolyPreLaw` is monic. -/
theorem CharPolyPreLaw.charPoly_monic (D : CharPolyPreLaw d G R) (g : G) :
    (D.charPoly g).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, D.natDegree_charPoly g, D.coeff_top g]

/-- The `k`-th elementary coefficient `c_k(g)` extracted from `D.charPoly g`, extended by `0`. -/
@[expose] def CharPolyPreLaw.elemCoeff (D : CharPolyPreLaw d G R) (k : ℕ) (g : G) : R :=
  if k ≤ d then (-1 : R) ^ k * (D.charPoly g).coeff (d - k) else 0

/-- Indexed elementary coefficient `Fin (d + 1) → G → R` of a `CharPolyPreLaw`. -/
@[expose] def CharPolyPreLaw.coeff (D : CharPolyPreLaw d G R) (k : Fin (d + 1)) (g : G) : R :=
  D.elemCoeff k.1 g

/-- Formula for `elemCoeff k g` within the formal degree range `k ≤ d`. -/
theorem CharPolyPreLaw.elemCoeff_of_le (D : CharPolyPreLaw d G R) {k : ℕ} (hk : k ≤ d) (g : G) :
    D.elemCoeff k g = (-1 : R) ^ k * (D.charPoly g).coeff (d - k) := by
  simp only [CharPolyPreLaw.elemCoeff, hk, ↓reduceIte]

/-- Vanishing of `elemCoeff k g` strictly above the formal degree `d`. -/
theorem CharPolyPreLaw.elemCoeff_of_gt (D : CharPolyPreLaw d G R) {k : ℕ} (hk : d < k)
    (g : G) : D.elemCoeff k g = 0 := by
  simp only [CharPolyPreLaw.elemCoeff, not_le.mpr hk, ↓reduceIte]

/-- The `0`-th elementary coefficient of any `CharPolyPreLaw` is identically `1`. -/
@[scoped simp] theorem CharPolyPreLaw.elemCoeff_zero (D : CharPolyPreLaw d G R) (g : G) :
    D.elemCoeff 0 g = 1 := by
  rw [D.elemCoeff_of_le (Nat.zero_le d), pow_zero, one_mul, Nat.sub_zero, D.coeff_top g]

/-- The `0`-th `Fin (d + 1)`-indexed coefficient of any `CharPolyPreLaw` is `1`. -/
theorem CharPolyPreLaw.coeff_zero (D : CharPolyPreLaw d G R) (g : G) : D.coeff 0 g = 1 :=
  D.elemCoeff_zero g

private lemma neg_one_pow_mul_self (k : ℕ) (x : R) : (-1 : R) ^ k * ((-1 : R) ^ k * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_one_pow_sq (k : ℕ) : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Recovery of `(D.charPoly g).coeff (d - k)` from `elemCoeff k g` for `k ≤ d`. -/
theorem CharPolyPreLaw.coeff_charPoly_sub (D : CharPolyPreLaw d G R) {k : ℕ} (hk : k ≤ d)
    (g : G) : (D.charPoly g).coeff (d - k) = (-1 : R) ^ k * D.elemCoeff k g := by
  rw [D.elemCoeff_of_le hk, neg_one_pow_mul_self]

/-- Expansion of `D.charPoly g` in terms of its extracted elementary coefficients `elemCoeff`. -/
theorem CharPolyPreLaw.charPoly_eq_sum_elemCoeff (D : CharPolyPreLaw d G R) (g : G) :
    D.charPoly g = ∑ k ∈ Finset.range (d + 1),
        (-1 : R) ^ k • Polynomial.C (D.elemCoeff k g) * Polynomial.X ^ (d - k) := by
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow' (D.charPoly g) (Nat.lt_succ_of_le (D.natDegree_le g))]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : d + 1 - 1 - k = d - k := rfl
  rw [hsub, D.coeff_charPoly_sub hkd g, Polynomial.smul_C, smul_eq_mul]

/-- Expansion of `D.charPoly g` indexed over `Fin (d + 1)`. -/
theorem CharPolyPreLaw.charPoly_eq_sum_coeff (D : CharPolyPreLaw d G R) (g : G) :
    D.charPoly g = ∑ k : Fin (d + 1),
        (-1 : R) ^ (k : ℕ) • Polynomial.C (D.coeff k g) * Polynomial.X ^ (d - (k : ℕ)) := by
  rw [D.charPoly_eq_sum_elemCoeff g, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Two characteristic-polynomial pre-laws of formal degree `d` coincide if `elemCoeff k` agrees
for `1 ≤ k ≤ d`. -/
theorem CharPolyPreLaw.ext_of_elemCoeff {D₁ D₂ : CharPolyPreLaw d G R}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ g : G, D₁.elemCoeff k g = D₂.elemCoeff k g) : D₁ = D₂ := by
  apply CharPolyPreLaw.ext
  intro g
  rw [D₁.charPoly_eq_sum_elemCoeff g, D₂.charPoly_eq_sum_elemCoeff g]
  apply Finset.sum_congr rfl
  intro k hk
  cases k with
  | zero => rw [D₁.elemCoeff_zero g, D₂.elemCoeff_zero g]
  | succ m => rw [h (m + 1) (Nat.succ_pos m) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) g]

/-- The trace map `g ↦ c_1(g)` associated with a characteristic-polynomial pre-law. -/
@[expose] def CharPolyPreLaw.traceOf (D : CharPolyPreLaw d G R) (g : G) : R := D.elemCoeff 1 g

/-- The top determinant map `g ↦ c_d(g)` associated with a characteristic-polynomial pre-law. -/
@[expose] def CharPolyPreLaw.detOf (D : CharPolyPreLaw d G R) (g : G) : R := D.elemCoeff d g

/-- Explicit formula for `detOf` as `(-1)^d * (D.charPoly g).coeff 0`. -/
theorem CharPolyPreLaw.detOf_eq_sign_coeff_zero (D : CharPolyPreLaw d G R) (g : G) :
    D.detOf g = (-1 : R) ^ d * (D.charPoly g).coeff 0 := by
  rw [CharPolyPreLaw.detOf, D.elemCoeff_of_le (le_refl d), Nat.sub_self]

/-- Explicit formula for `traceOf` when `1 ≤ d`. -/
theorem CharPolyPreLaw.traceOf_eq_neg_coeff_pred (D : CharPolyPreLaw d G R) (hd : 1 ≤ d)
    (g : G) : D.traceOf g = -(D.charPoly g).coeff (d - 1) := by
  rw [CharPolyPreLaw.traceOf, D.elemCoeff_of_le hd, pow_one, neg_one_mul]

/-- Unconditional identification of `traceOf` with `-(D.charPoly g).nextCoeff` for all `d : ℕ`. -/
theorem CharPolyPreLaw.traceOf_eq_neg_nextCoeff (D : CharPolyPreLaw d G R) (g : G) :
    D.traceOf g = -(D.charPoly g).nextCoeff := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · cases d with
    | zero =>
      rw [CharPolyPreLaw.traceOf, D.elemCoeff_of_gt Nat.zero_lt_one, Polynomial.nextCoeff,
        D.natDegree_charPoly g]
      simp
    | succ m =>
      rw [D.traceOf_eq_neg_coeff_pred (Nat.succ_pos m) g, Polynomial.nextCoeff,
        D.natDegree_charPoly g]
      simp

private lemma nextCoeff_X_sub_one_pow (n : ℕ) : ((X - 1 : R[X]) ^ n).nextCoeff = -(n : R) := by
  induction n with
  | zero => simp [Polynomial.nextCoeff]
  | succ m ih =>
    have hm1 : ((X - 1 : R[X]) ^ m).Monic := (Polynomial.monic_X_sub_C (1 : R)).pow m
    have hm2 : (X - 1 : R[X]).Monic := Polynomial.monic_X_sub_C (1 : R)
    rw [pow_succ, hm1.nextCoeff_mul hm2, ih, ← Polynomial.C_1,
      Polynomial.nextCoeff_X_sub_C, Nat.cast_succ]
    ring

/-- Normalization of the trace at `1 : G`: `D.traceOf 1 = (d : R)` for all `d : ℕ`. -/
@[scoped simp] theorem CharPolyPreLaw.traceOf_one (D : CharPolyPreLaw d G R) :
    D.traceOf 1 = (d : R) := by
  rw [D.traceOf_eq_neg_nextCoeff, D.charPoly_one, nextCoeff_X_sub_one_pow, neg_neg]

/-- Normalization of the top determinant at `1 : G`: `D.detOf 1 = 1` for all `d : ℕ`. -/
@[scoped simp] theorem CharPolyPreLaw.detOf_one (D : CharPolyPreLaw d G R) : D.detOf 1 = 1 := by
  rw [D.detOf_eq_sign_coeff_zero, D.charPoly_one, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    zero_sub, neg_one_pow_sq]

/-- Multiplicativity of the extracted top determinant `detOf`. -/
@[scoped simp] theorem CharPolyPreLaw.detOf_mul (D : CharPolyPreLaw d G R) (g h : G) :
    D.detOf (g * h) = D.detOf g * D.detOf h := by
  rw [D.detOf_eq_sign_coeff_zero, D.detOf_eq_sign_coeff_zero, D.detOf_eq_sign_coeff_zero]
  exact D.det_coeff_mul g h

/-- Cyclic invariance of every elementary coefficient `elemCoeff k`. -/
theorem CharPolyPreLaw.elemCoeff_mul_comm (D : CharPolyPreLaw d G R) (k : ℕ) (g h : G) :
    D.elemCoeff k (g * h) = D.elemCoeff k (h * g) := by
  simp only [CharPolyPreLaw.elemCoeff, D.charPoly_mul_comm g h]

/-- Cyclic invariance of the trace map `traceOf`. -/
theorem CharPolyPreLaw.traceOf_mul_comm (D : CharPolyPreLaw d G R) (g h : G) :
    D.traceOf (g * h) = D.traceOf (h * g) := D.elemCoeff_mul_comm 1 g h

/-- Conjugation invariance of `charPoly` over a group `H`. -/
theorem CharPolyPreLaw.charPoly_conj {H : Type*} [Group H] (D : CharPolyPreLaw d H R) (h g : H) :
    D.charPoly (h * g * h⁻¹) = D.charPoly g := by
  rw [mul_assoc, D.charPoly_mul_comm h (g * h⁻¹), mul_assoc, inv_mul_cancel, mul_one]

/-- The canonical monoid homomorphism `G →* R` induced by `detOf`. -/
@[expose] def CharPolyPreLaw.detHom (D : CharPolyPreLaw d G R) : G →* R where
  toFun := D.detOf
  map_one' := D.detOf_one
  map_mul' := D.detOf_mul

/-- Evaluation simp lemma for `detHom`. -/
@[scoped simp] theorem CharPolyPreLaw.detHom_apply (D : CharPolyPreLaw d G R) (g : G) :
    D.detHom g = D.detOf g := rfl

end CharPolyPreLawBasic

/-! ### Section 2: Cayley-Hamilton algebra pre-laws -/

/-- A characteristic-polynomial pre-law of formal degree `d` on an `R`-algebra `A`,
enriching `CharPolyPreLaw d A R` with degree-`k` scalar homogeneity of elementary coefficients
and the Cayley-Hamilton evaluation identity `aeval a (charPoly a) = 0`. Unlike a full Chenevier
`R`-algebra determinant law (a multiplicative Roby polynomial law on `A`), this pre-law does not
require base-change multiplicativity over arbitrary commutative `R`-algebras or Amitsur
identities on higher coefficients. -/
structure AlgebraCharPolyPreLaw (d : ℕ) (A R : Type*) [Ring A] [CommRing R] [Algebra R A]
    extends CharPolyPreLaw d A R where
  /-- Degree-`k` scalar homogeneity of the elementary coefficients for `k ≤ d`. -/
  elemCoeff_smul : ∀ k : ℕ, k ≤ d → ∀ (r : R) (a : A),
    toCharPolyPreLaw.elemCoeff k (r • a) = r ^ k * toCharPolyPreLaw.elemCoeff k a
  /-- Cayley-Hamilton identity: every element of `A` annihilates its characteristic polynomial. -/
  aeval_self_charPoly : ∀ a : A, Polynomial.aeval a (toCharPolyPreLaw.charPoly a) = 0

section AlgebraCharPolyPreLawBasic

variable {d : ℕ} {A R : Type*} [Ring A] [CommRing R] [Algebra R A]

/-- Extensionality for `AlgebraCharPolyPreLaw`. -/
@[ext] theorem AlgebraCharPolyPreLaw.ext {D₁ D₂ : AlgebraCharPolyPreLaw d A R}
    (h : ∀ a : A, D₁.charPoly a = D₂.charPoly a) : D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  exact CharPolyPreLaw.ext h

/-- Unconditional scalar homogeneity of `elemCoeff k` for every `k : ℕ`. -/
theorem AlgebraCharPolyPreLaw.elemCoeff_smul_all (D : AlgebraCharPolyPreLaw d A R)
    (k : ℕ) (r : R) (a : A) : D.elemCoeff k (r • a) = r ^ k * D.elemCoeff k a := by
  by_cases hk : k ≤ d
  · exact D.elemCoeff_smul k hk r a
  · rw [D.elemCoeff_of_gt (Nat.lt_of_not_ge hk), D.elemCoeff_of_gt (Nat.lt_of_not_ge hk), mul_zero]

/-- Scalar homogeneity of indexed elementary coefficients `coeff : Fin (d + 1) → A → R`. -/
theorem AlgebraCharPolyPreLaw.coeff_smul (D : AlgebraCharPolyPreLaw d A R)
    (k : Fin (d + 1)) (r : R) (a : A) : D.coeff k (r • a) = r ^ (k : ℕ) * D.coeff k a :=
  D.elemCoeff_smul_all k.1 r a

/-- R-linearity of the trace on scalar multiples: `D.traceOf (r • a) = r * D.traceOf a`. -/
theorem AlgebraCharPolyPreLaw.traceOf_smul (D : AlgebraCharPolyPreLaw d A R) (r : R) (a : A) :
    D.traceOf (r • a) = r * D.traceOf a := by
  change D.elemCoeff 1 (r • a) = r * D.elemCoeff 1 a
  rw [D.elemCoeff_smul_all 1 r a, pow_one]

/-- Degree-`d` homogeneity of the top determinant: `D.detOf (r • a) = r ^ d * D.detOf a`. -/
theorem AlgebraCharPolyPreLaw.detOf_smul (D : AlgebraCharPolyPreLaw d A R) (r : R) (a : A) :
    D.detOf (r • a) = r ^ d * D.detOf a := D.elemCoeff_smul_all d r a

/-- Scalar multiplication in `A` acts on characteristic polynomials via `Polynomial.scaleRoots`. -/
theorem AlgebraCharPolyPreLaw.charPoly_smul_eq_scaleRoots (D : AlgebraCharPolyPreLaw d A R)
    (r : R) (a : A) : D.charPoly (r • a) = (D.charPoly a).scaleRoots r := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · ext j
    by_cases hj : j ≤ d
    · have hkd : d - j ≤ d := Nat.sub_le d j
      have hsub : d - (d - j) = j := Nat.sub_sub_self hj
      have hcj : (D.charPoly a).coeff j = (-1 : R) ^ (d - j) * D.elemCoeff (d - j) a := by
        simpa [hsub] using D.coeff_charPoly_sub hkd a
      have hcr : (D.charPoly (r • a)).coeff j =
          (-1 : R) ^ (d - j) * D.elemCoeff (d - j) (r • a) := by
        simpa [hsub] using D.coeff_charPoly_sub hkd (r • a)
      rw [Polynomial.coeff_scaleRoots, D.natDegree_charPoly a, hcr, hcj,
        D.elemCoeff_smul (d - j) hkd r a]
      ring
    · have hgt : d < j := Nat.lt_of_not_ge hj
      have h1 : (D.charPoly (r • a)).natDegree < j := by rwa [D.natDegree_charPoly (r • a)]
      have h2 : ((D.charPoly a).scaleRoots r).natDegree < j := by
        rwa [Polynomial.natDegree_scaleRoots, D.natDegree_charPoly a]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]

/-- The characteristic polynomial of `0 : A` in an `AlgebraCharPolyPreLaw d A R` is `X ^ d`. -/
theorem AlgebraCharPolyPreLaw.charPoly_zero (D : AlgebraCharPolyPreLaw d A R) :
    D.charPoly (0 : A) = X ^ d := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have h0 : (0 : A) = (0 : R) • (1 : A) := by simp
    rw [h0, D.charPoly_smul_eq_scaleRoots, Polynomial.scaleRoots_zero,
      D.natDegree_charPoly 1, (D.charPoly_monic 1).leadingCoeff, one_smul]

private lemma scaleRoots_X_sub_one_pow (n : ℕ) (r : R) :
    ((X - 1 : R[X]) ^ n).scaleRoots r = (X - C r) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Polynomial.one_scaleRoots]
  | succ m ih =>
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · have hm1 : ((X - 1 : R[X]) ^ m).Monic := (Polynomial.monic_X_sub_C (1 : R)).pow m
      have hm2 : (X - 1 : R[X]).Monic := Polynomial.monic_X_sub_C (1 : R)
      have hdeg : ((X - 1 : R[X]) ^ m).natDegree + (X - 1 : R[X]).natDegree -
          (((X - 1 : R[X]) ^ m * (X - 1 : R[X])).natDegree) = 0 := by
        rw [hm1.natDegree_mul hm2, Nat.sub_self]
      have hmul := Polynomial.mul_scaleRoots ((X - 1 : R[X]) ^ m) (X - 1 : R[X]) r
      rw [hdeg, pow_zero, one_smul] at hmul
      rw [pow_succ, hmul, ih, ← Polynomial.C_1, Polynomial.X_sub_C_scaleRoots, one_mul, pow_succ]

/-- Every central scalar `algebraMap R A r` has characteristic polynomial `(X - C r) ^ d`. -/
theorem AlgebraCharPolyPreLaw.charPoly_algebraMap (D : AlgebraCharPolyPreLaw d A R) (r : R) :
    D.charPoly (algebraMap R A r) = (X - C r) ^ d := by
  rw [Algebra.algebraMap_eq_smul_one, D.charPoly_smul_eq_scaleRoots, D.charPoly_one,
    scaleRoots_X_sub_one_pow]

/-- The two-sided Cayley-Hamilton ideal of `A` generated by all `aeval a (D.charPoly a)`. -/
@[expose] noncomputable def CharPolyPreLaw.cayleyHamiltonIdeal (D : CharPolyPreLaw d A R) :
    TwoSidedIdeal A :=
  TwoSidedIdeal.span (Set.range fun a : A ↦ Polynomial.aeval a (D.charPoly a))

/-- Every Cayley-Hamilton evaluation `aeval a (D.charPoly a)` belongs to `D.cayleyHamiltonIdeal`. -/
theorem CharPolyPreLaw.aeval_self_mem_cayleyHamiltonIdeal (D : CharPolyPreLaw d A R) (a : A) :
    Polynomial.aeval a (D.charPoly a) ∈ D.cayleyHamiltonIdeal :=
  TwoSidedIdeal.subset_span ⟨a, rfl⟩

/-- Universal characterization of ideals containing `D.cayleyHamiltonIdeal`. -/
theorem CharPolyPreLaw.cayleyHamiltonIdeal_le_iff (D : CharPolyPreLaw d A R)
    (I : TwoSidedIdeal A) :
    D.cayleyHamiltonIdeal ≤ I ↔ ∀ a : A, Polynomial.aeval a (D.charPoly a) ∈ I := by
  rw [CharPolyPreLaw.cayleyHamiltonIdeal, TwoSidedIdeal.span_le]
  exact ⟨fun h a ↦ h ⟨a, rfl⟩, by rintro h _ ⟨a, rfl⟩; exact h a⟩

/-- `D.cayleyHamiltonIdeal = ⊥` if and only if every `a : A` annihilates `D.charPoly a`. -/
theorem CharPolyPreLaw.cayleyHamiltonIdeal_eq_bot_iff (D : CharPolyPreLaw d A R) :
    D.cayleyHamiltonIdeal = ⊥ ↔ ∀ a : A, Polynomial.aeval a (D.charPoly a) = 0 := by
  rw [← le_bot_iff, D.cayleyHamiltonIdeal_le_iff]
  simp_rw [TwoSidedIdeal.mem_bot]

/-- For an `AlgebraCharPolyPreLaw`, the two-sided Cayley-Hamilton ideal vanishes identically. -/
theorem AlgebraCharPolyPreLaw.cayleyHamiltonIdeal_eq_bot (D : AlgebraCharPolyPreLaw d A R) :
    D.cayleyHamiltonIdeal = ⊥ :=
  D.toCharPolyPreLaw.cayleyHamiltonIdeal_eq_bot_iff.mpr D.aeval_self_charPoly

/-- Pullback of an `AlgebraCharPolyPreLaw` along an injective algebra morphism
`f : B →ₐ[R] A`. -/
@[expose] def AlgebraCharPolyPreLaw.comapAlgHom {B : Type*} [Ring B] [Algebra R B]
    (D : AlgebraCharPolyPreLaw d A R) (f : B →ₐ[R] A) (hf : Function.Injective f) :
    AlgebraCharPolyPreLaw d B R where
  charPoly b := D.charPoly (f b)
  natDegree_le b := D.natDegree_le (f b)
  coeff_top b := D.coeff_top (f b)
  charPoly_one := by rw [map_one, D.charPoly_one]
  charPoly_mul_comm b₁ b₂ := by rw [map_mul, map_mul, D.charPoly_mul_comm]
  det_coeff_mul b₁ b₂ := by
    rw [map_mul]
    exact D.det_coeff_mul (f b₁) (f b₂)
  elemCoeff_smul k hk r b := by
    change D.elemCoeff k (f (r • b)) = r ^ k * D.elemCoeff k (f b)
    rw [map_smul, D.elemCoeff_smul k hk r (f b)]
  aeval_self_charPoly b := by
    apply hf
    rw [map_zero, ← Polynomial.aeval_algHom_apply f b (D.charPoly (f b))]
    exact D.aeval_self_charPoly (f b)

end AlgebraCharPolyPreLawBasic

/-! ### Section 3: Functorial operations on pre-laws -/

section FunctorialOperations

variable {d d₁ d₂ : ℕ} {G H K R S T : Type*}
  [Monoid G] [Monoid H] [Monoid K] [CommRing R] [CommRing S] [CommRing T]

/-- Base change of a `CharPolyPreLaw d G R` along any ring homomorphism `φ : R →+* S`. -/
@[expose] noncomputable def CharPolyPreLaw.mapRing (D : CharPolyPreLaw d G R) (φ : R →+* S) :
    CharPolyPreLaw d G S where
  charPoly g := (D.charPoly g).map φ
  natDegree_le g := le_trans Polynomial.natDegree_map_le (D.natDegree_le g)
  coeff_top g := by rw [Polynomial.coeff_map, D.coeff_top g, map_one]
  charPoly_one := by
    rw [D.charPoly_one, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one]
  charPoly_mul_comm g h := congrArg (Polynomial.map φ) (D.charPoly_mul_comm g h)
  det_coeff_mul g h := by
    have hmul := congrArg φ (D.det_coeff_mul g h)
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.coeff_map] at hmul ⊢
    exact hmul

/-- Characteristic polynomial of `D.mapRing φ`. -/
theorem CharPolyPreLaw.mapRing_charPoly (D : CharPolyPreLaw d G R) (φ : R →+* S) (g : G) :
    (D.mapRing φ).charPoly g = (D.charPoly g).map φ := rfl

/-- Base change preserves every elementary coefficient via `φ`. -/
theorem CharPolyPreLaw.mapRing_elemCoeff (D : CharPolyPreLaw d G R) (φ : R →+* S) (k : ℕ) (g : G) :
    (D.mapRing φ).elemCoeff k g = φ (D.elemCoeff k g) := by
  by_cases hk : k ≤ d
  · rw [CharPolyPreLaw.elemCoeff_of_le _ hk, D.elemCoeff_of_le hk,
      CharPolyPreLaw.mapRing_charPoly, map_mul, map_pow, map_neg, map_one, Polynomial.coeff_map]
  · rw [CharPolyPreLaw.elemCoeff_of_gt _ (Nat.lt_of_not_ge hk),
      D.elemCoeff_of_gt (Nat.lt_of_not_ge hk), map_zero]

/-- Base change commutes with `traceOf`. -/
@[scoped simp] theorem CharPolyPreLaw.mapRing_traceOf (D : CharPolyPreLaw d G R) (φ : R →+* S)
    (g : G) : (D.mapRing φ).traceOf g = φ (D.traceOf g) := D.mapRing_elemCoeff φ 1 g

/-- Base change commutes with `detOf`. -/
@[scoped simp] theorem CharPolyPreLaw.mapRing_detOf (D : CharPolyPreLaw d G R) (φ : R →+* S)
    (g : G) : (D.mapRing φ).detOf g = φ (D.detOf g) := D.mapRing_elemCoeff φ d g

/-- Functorial identity law for `mapRing`. -/
theorem CharPolyPreLaw.mapRing_id (D : CharPolyPreLaw d G R) : D.mapRing (RingHom.id R) = D :=
  CharPolyPreLaw.ext fun _ ↦ Polynomial.map_id

/-- Functorial composition law for `mapRing`. -/
theorem CharPolyPreLaw.mapRing_comp (D : CharPolyPreLaw d G R) (φ : R →+* S) (ψ : S →+* T) :
    (D.mapRing φ).mapRing ψ = D.mapRing (ψ.comp φ) :=
  CharPolyPreLaw.ext fun g ↦ Polynomial.map_map φ ψ (D.charPoly g)

/-- Pullback of a `CharPolyPreLaw d G R` along a monoid homomorphism `f : H →* G`. -/
@[expose] def CharPolyPreLaw.comap (D : CharPolyPreLaw d G R) (f : H →* G) :
    CharPolyPreLaw d H R where
  charPoly h := D.charPoly (f h)
  natDegree_le h := D.natDegree_le (f h)
  coeff_top h := D.coeff_top (f h)
  charPoly_one := by rw [map_one, D.charPoly_one]
  charPoly_mul_comm h₁ h₂ := by rw [map_mul, map_mul, D.charPoly_mul_comm]
  det_coeff_mul h₁ h₂ := by
    rw [map_mul]
    exact D.det_coeff_mul (f h₁) (f h₂)

/-- Contravariant identity law for `comap`. -/
theorem CharPolyPreLaw.comap_id (D : CharPolyPreLaw d G R) : D.comap (MonoidHom.id G) = D :=
  CharPolyPreLaw.ext fun _ ↦ rfl

/-- Contravariant composition law for `comap`. -/
theorem CharPolyPreLaw.comap_comp (D : CharPolyPreLaw d G R) (f : H →* G) (e : K →* H) :
    (D.comap f).comap e = D.comap (f.comp e) := CharPolyPreLaw.ext fun _ ↦ rfl

/-- Whitney direct sum `D₁.directSum D₂` formed by pointwise product of `charPoly`. -/
@[expose] noncomputable def CharPolyPreLaw.directSum (D₁ : CharPolyPreLaw d₁ G R)
    (D₂ : CharPolyPreLaw d₂ G R) : CharPolyPreLaw (d₁ + d₂) G R where
  charPoly g := D₁.charPoly g * D₂.charPoly g
  natDegree_le g :=
    le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (D₁.natDegree_le g) (D₂.natDegree_le g))
  coeff_top g := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · have hm := (D₁.charPoly_monic g).mul (D₂.charPoly_monic g)
      have hdeg : (D₁.charPoly g * D₂.charPoly g).natDegree = d₁ + d₂ := by
        rw [(D₁.charPoly_monic g).natDegree_mul (D₂.charPoly_monic g),
          D₁.natDegree_charPoly g, D₂.natDegree_charPoly g]
      have hlead : (D₁.charPoly g * D₂.charPoly g).coeff
          (D₁.charPoly g * D₂.charPoly g).natDegree = 1 := hm.leadingCoeff
      rwa [hdeg] at hlead
  charPoly_one := by rw [D₁.charPoly_one, D₂.charPoly_one, ← pow_add]
  charPoly_mul_comm g h := by rw [D₁.charPoly_mul_comm g h, D₂.charPoly_mul_comm g h]
  det_coeff_mul g h := by
    simp only [Polynomial.mul_coeff_zero, pow_add]
    have h1 := D₁.det_coeff_mul g h
    have h2 := D₂.det_coeff_mul g h
    calc
      ((-1 : R) ^ d₁ * (-1 : R) ^ d₂) *
            ((D₁.charPoly (g * h)).coeff 0 * (D₂.charPoly (g * h)).coeff 0)
          = ((-1 : R) ^ d₁ * (D₁.charPoly (g * h)).coeff 0) *
              ((-1 : R) ^ d₂ * (D₂.charPoly (g * h)).coeff 0) := by ring
      _ = ((-1 : R) ^ d₁ * (D₁.charPoly g).coeff 0 * ((-1 : R) ^ d₁ * (D₁.charPoly h).coeff 0)) *
            ((-1 : R) ^ d₂ * (D₂.charPoly g).coeff 0 *
              ((-1 : R) ^ d₂ * (D₂.charPoly h).coeff 0)) := by rw [h1, h2]
      _ = ((-1 : R) ^ d₁ * (-1 : R) ^ d₂ * ((D₁.charPoly g).coeff 0 * (D₂.charPoly g).coeff 0)) *
            ((-1 : R) ^ d₁ * (-1 : R) ^ d₂ *
              ((D₁.charPoly h).coeff 0 * (D₂.charPoly h).coeff 0)) := by ring

/-- Characteristic polynomial of `D₁.directSum D₂`. -/
theorem CharPolyPreLaw.directSum_charPoly (D₁ : CharPolyPreLaw d₁ G R) (D₂ : CharPolyPreLaw d₂ G R)
    (g : G) : (D₁.directSum D₂).charPoly g = D₁.charPoly g * D₂.charPoly g := rfl

/-- Additivity of `traceOf` under Whitney direct sum. -/
@[scoped simp] theorem CharPolyPreLaw.traceOf_directSum (D₁ : CharPolyPreLaw d₁ G R)
    (D₂ : CharPolyPreLaw d₂ G R) (g : G) :
    (D₁.directSum D₂).traceOf g = D₁.traceOf g + D₂.traceOf g := by
  rw [CharPolyPreLaw.traceOf_eq_neg_nextCoeff, CharPolyPreLaw.directSum_charPoly,
    (D₁.charPoly_monic g).nextCoeff_mul (D₂.charPoly_monic g), neg_add,
    ← D₁.traceOf_eq_neg_nextCoeff, ← D₂.traceOf_eq_neg_nextCoeff]

/-- Multiplicativity of `detOf` under Whitney direct sum. -/
@[scoped simp] theorem CharPolyPreLaw.detOf_directSum (D₁ : CharPolyPreLaw d₁ G R)
    (D₂ : CharPolyPreLaw d₂ G R) (g : G) :
    (D₁.directSum D₂).detOf g = D₁.detOf g * D₂.detOf g := by
  rw [CharPolyPreLaw.detOf_eq_sign_coeff_zero, CharPolyPreLaw.detOf_eq_sign_coeff_zero,
    CharPolyPreLaw.detOf_eq_sign_coeff_zero, CharPolyPreLaw.directSum_charPoly,
    Polynomial.mul_coeff_zero, pow_add]
  ring

/-- Whitney convolution formula for all elementary coefficients of `D₁.directSum D₂`. -/
theorem CharPolyPreLaw.elemCoeff_directSum (D₁ : CharPolyPreLaw d₁ G R) (D₂ : CharPolyPreLaw d₂ G R)
    (k : ℕ) (g : G) : (D₁.directSum D₂).elemCoeff k g =
      ∑ x ∈ Finset.antidiagonal k, D₁.elemCoeff x.1 g * D₂.elemCoeff x.2 g := by
  by_cases hk : k ≤ d₁ + d₂
  · rw [CharPolyPreLaw.elemCoeff_of_le _ hk, CharPolyPreLaw.directSum_charPoly,
      Polynomial.coeff_mul, Finset.mul_sum]
    have hL : ∑ p ∈ Finset.antidiagonal (d₁ + d₂ - k),
        (-1 : R) ^ k * ((D₁.charPoly g).coeff p.1 * (D₂.charPoly g).coeff p.2) =
        ∑ p ∈ (Finset.antidiagonal (d₁ + d₂ - k)).filter (fun p ↦ p.1 ≤ d₁ ∧ p.2 ≤ d₂),
          (-1 : R) ^ k * ((D₁.charPoly g).coeff p.1 * (D₂.charPoly g).coeff p.2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases hp1 : p.1 ≤ d₁
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_le_of_lt (D₂.natDegree_le g) (hnot hp hp1)), mul_zero, mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_le_of_lt (D₁.natDegree_le g) (Nat.lt_of_not_ge hp1)), zero_mul, mul_zero]
    have hR : ∑ x ∈ Finset.antidiagonal k, D₁.elemCoeff x.1 g * D₂.elemCoeff x.2 g =
        ∑ x ∈ (Finset.antidiagonal k).filter (fun x ↦ x.1 ≤ d₁ ∧ x.2 ≤ d₂),
          D₁.elemCoeff x.1 g * D₂.elemCoeff x.2 g := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      by_cases hx1 : x.1 ≤ d₁
      · rw [D₂.elemCoeff_of_gt (hnot hx hx1), mul_zero]
      · rw [D₁.elemCoeff_of_gt (Nat.lt_of_not_ge hx1), zero_mul]
    rw [hL, hR]
    symm
    refine Finset.sum_bij (fun x _ ↦ (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxa, hx1, hx2⟩
      have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hxa
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        Nat.sub_le d₁ x.1, Nat.sub_le d₂ x.2⟩
    · intro x hx y hy hxy
      rcases Finset.mem_filter.mp hx with ⟨_, hx1, hx2⟩
      rcases Finset.mem_filter.mp hy with ⟨_, hy1, hy2⟩
      have h1 : d₁ - x.1 = d₁ - y.1 := congrArg Prod.fst hxy
      have h2 : d₂ - x.2 = d₂ - y.2 := congrArg Prod.snd hxy
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpa, hp1, hp2⟩
      have hsum : p.1 + p.2 = d₁ + d₂ - k := Finset.mem_antidiagonal.mp hpa
      exact ⟨(d₁ - p.1, d₂ - p.2), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        Nat.sub_le d₁ p.1, Nat.sub_le d₂ p.2⟩,
        Prod.ext (Nat.sub_sub_self hp1) (Nat.sub_sub_self hp2)⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxa, hx1, hx2⟩
      rw [D₁.elemCoeff_of_le hx1, D₂.elemCoeff_of_le hx2, ← Finset.mem_antidiagonal.mp hxa, pow_add]
      ring
  · rw [CharPolyPreLaw.elemCoeff_of_gt _ (Nat.lt_of_not_ge hk)]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 ≤ d₁
    · rw [D₂.elemCoeff_of_gt (by omega), mul_zero]
    · rw [D₁.elemCoeff_of_gt (Nat.lt_of_not_ge hx1), zero_mul]

/-- Direct product of two `AlgebraCharPolyPreLaw` pre-laws on `A₁ × A₂` of formal degree
`d₁ + d₂`. -/
@[expose] noncomputable def AlgebraCharPolyPreLaw.prod {A₁ A₂ : Type*} [Ring A₁] [Ring A₂]
    [Algebra R A₁] [Algebra R A₂] (D₁ : AlgebraCharPolyPreLaw d₁ A₁ R)
    (D₂ : AlgebraCharPolyPreLaw d₂ A₂ R) : AlgebraCharPolyPreLaw (d₁ + d₂) (A₁ × A₂) R where
  toCharPolyPreLaw := (D₁.toCharPolyPreLaw.comap (MonoidHom.fst A₁ A₂)).directSum
      (D₂.toCharPolyPreLaw.comap (MonoidHom.snd A₁ A₂))
  elemCoeff_smul k _ r a := by
    change ((D₁.toCharPolyPreLaw.comap (MonoidHom.fst A₁ A₂)).directSum
        (D₂.toCharPolyPreLaw.comap (MonoidHom.snd A₁ A₂))).elemCoeff k (r • a) =
      r ^ k * ((D₁.toCharPolyPreLaw.comap (MonoidHom.fst A₁ A₂)).directSum
        (D₂.toCharPolyPreLaw.comap (MonoidHom.snd A₁ A₂))).elemCoeff k a
    rw [CharPolyPreLaw.elemCoeff_directSum, CharPolyPreLaw.elemCoeff_directSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    change D₁.elemCoeff x.1 (r • a.1) * D₂.elemCoeff x.2 (r • a.2) =
      r ^ k * (D₁.elemCoeff x.1 a.1 * D₂.elemCoeff x.2 a.2)
    rw [D₁.elemCoeff_smul_all, D₂.elemCoeff_smul_all, ← Finset.mem_antidiagonal.mp hx, pow_add]
    ring
  aeval_self_charPoly a := by
    change Polynomial.aeval a (D₁.charPoly a.1 * D₂.charPoly a.2) = 0
    rw [map_mul]
    ext
    · have hfst : (Polynomial.aeval a (D₁.charPoly a.1)).1 =
          Polynomial.aeval a.1 (D₁.charPoly a.1) := by
        simpa using (Polynomial.aeval_algHom_apply (AlgHom.fst R A₁ A₂) a (D₁.charPoly a.1)).symm
      change (Polynomial.aeval a (D₁.charPoly a.1)).1 * _ = 0
      rw [hfst, D₁.aeval_self_charPoly a.1, zero_mul]
    · have hsnd : (Polynomial.aeval a (D₂.charPoly a.2)).2 =
          Polynomial.aeval a.2 (D₂.charPoly a.2) := by
        simpa using (Polynomial.aeval_algHom_apply (AlgHom.snd R A₁ A₂) a (D₂.charPoly a.2)).symm
      change _ * (Polynomial.aeval a (D₂.charPoly a.2)).2 = 0
      rw [hsnd, D₂.aeval_self_charPoly a.2, mul_zero]

/-- Twist of a `CharPolyPreLaw d G R` by a character `χ : G →* Rˣ` via
`Polynomial.scaleRoots`. -/
@[expose] noncomputable def CharPolyPreLaw.twist (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) :
    CharPolyPreLaw d G R where
  charPoly g := (D.charPoly g).scaleRoots (χ g : R)
  natDegree_le g := (Polynomial.natDegree_scaleRoots _ _).le.trans (D.natDegree_le g)
  coeff_top g := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · rw [Polynomial.coeff_scaleRoots, D.natDegree_charPoly g, Nat.sub_self, pow_zero,
        mul_one, D.coeff_top g]
  charPoly_one := by rw [map_one, Units.val_one, Polynomial.scaleRoots_one, D.charPoly_one]
  charPoly_mul_comm g h := by
    have hχ : χ (g * h) = χ (h * g) := by rw [map_mul, map_mul, mul_comm]
    rw [D.charPoly_mul_comm g h, hχ]
  det_coeff_mul g h := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots,
        D.natDegree_charPoly (g * h), D.natDegree_charPoly g, D.natDegree_charPoly h,
        Nat.sub_zero, map_mul, Units.val_mul, mul_pow]
      linear_combination ((χ g : R) ^ d * (χ h : R) ^ d) * D.det_coeff_mul g h

/-- Characteristic polynomial of `D.twist χ`. -/
theorem CharPolyPreLaw.twist_charPoly (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (g : G) :
    (D.twist χ).charPoly g = (D.charPoly g).scaleRoots (χ g : R) := rfl

/-- Twisting scales the `k`-th elementary coefficient `elemCoeff k g` by `(χ g : R) ^ k`. -/
theorem CharPolyPreLaw.twist_elemCoeff (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (k : ℕ) (g : G) :
    (D.twist χ).elemCoeff k g = (χ g : R) ^ k * D.elemCoeff k g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · by_cases hk : k ≤ d
    · rw [CharPolyPreLaw.elemCoeff_of_le _ hk, D.elemCoeff_of_le hk, CharPolyPreLaw.twist_charPoly,
        Polynomial.coeff_scaleRoots, D.natDegree_charPoly g, Nat.sub_sub_self hk]
      ring
    · rw [CharPolyPreLaw.elemCoeff_of_gt _ (Nat.lt_of_not_ge hk),
        D.elemCoeff_of_gt (Nat.lt_of_not_ge hk), mul_zero]

/-- Trace of the twisted pre-law `D.twist χ`. -/
theorem CharPolyPreLaw.traceOf_twist (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (g : G) :
    (D.twist χ).traceOf g = (χ g : R) * D.traceOf g := by
  change (D.twist χ).elemCoeff 1 g = (χ g : R) * D.elemCoeff 1 g
  rw [D.twist_elemCoeff χ 1 g, pow_one]

/-- Top determinant of the twisted pre-law `D.twist χ`: `(χ g)^d * D.detOf g`. -/
theorem CharPolyPreLaw.detOf_twist (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (g : G) :
    (D.twist χ).detOf g = (χ g : R) ^ d * D.detOf g := D.twist_elemCoeff χ d g

/-- Multiplicativity of the twisted determinant `g ↦ (χ g)^d * D.detOf g`. -/
theorem CharPolyPreLaw.detOf_twist_mul (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (g h : G) :
    (D.twist χ).detOf (g * h) = ((χ g : R) ^ d * D.detOf g) * ((χ h : R) ^ d * D.detOf h) := by
  rw [(D.twist χ).detOf_mul g h, D.detOf_twist χ g, D.detOf_twist χ h]

/-- Exact evaluation formula for `(D.twist χ).charPoly g` at any `x : R` using `(χ g)⁻¹`. -/
theorem CharPolyPreLaw.charPoly_twist_eval (D : CharPolyPreLaw d G R) (χ : G →* Rˣ) (g : G)
    (x : R) : ((D.twist χ).charPoly g).eval x =
      (χ g : R) ^ d * (D.charPoly g).eval ((↑(χ g)⁻¹ : R) * x) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hx : (χ g : R) * ((↑(χ g)⁻¹ : R) * x) = x := by rw [← mul_assoc, Units.mul_inv, one_mul]
    conv_lhs => rw [← hx, CharPolyPreLaw.twist_charPoly]
    rw [Polynomial.scaleRoots_eval_mul, D.natDegree_charPoly g]

end FunctorialOperations

/-! ### Section 4: Newton-Girard recursion and trace uniqueness when `d!` is invertible -/

section NewtonGirard

variable {R : Type*} [CommRing R]

/-- Prefix table used to define the recursive Newton-Girard power sums structurally. -/
@[expose] def newtonPowerTable (c : ℕ → R) : ℕ → (ℕ → R)
  | 0 => fun _ ↦ 0
  | k + 1 => fun m ↦
      if m = k + 1 then
        (-1 : R) ^ k * ((k + 1 : ℕ) : R) * c (k + 1) +
          ∑ j ∈ Finset.range k, (-1 : R) ^ j * c (j + 1) * newtonPowerTable c k (k - j)
      else
        newtonPowerTable c k m

/-- Recursive Newton-Girard power-sum sequence `s_k` associated with `c : ℕ → R`, satisfying
`s_0 = 0`, `s_1 = c_1`, `s_2 = c_1^2 - 2 c_2`, `s_3 = c_1^3 - 3 c_1 c_2 + 3 c_3`, and
`s_{k+1} = (-1)^k (k + 1) c_{k+1} + ∑_{j < k} (-1)^j c_{j+1} s_{k - j}`. -/
@[expose] def newtonPower (c : ℕ → R) (k : ℕ) : R := newtonPowerTable c k k

private lemma newtonPowerTable_eq_of_le (c : ℕ → R) :
    ∀ {n m : ℕ}, m ≤ n → newtonPowerTable c n m = newtonPower c m
  | 0, m, hm => by
    obtain rfl := Nat.le_zero.mp hm
    rfl
  | k + 1, m, hm => by
    by_cases hmk : m = k + 1
    · subst hmk
      rfl
    · simp only [newtonPowerTable, hmk, ↓reduceIte]
      exact newtonPowerTable_eq_of_le c (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hm hmk))

/-- Base value `newtonPower c 0 = 0`. -/
theorem newtonPower_zero (c : ℕ → R) : newtonPower c 0 = 0 := rfl

/-- Defining Newton-Girard recurrence for `newtonPower c (k + 1)`. -/
theorem newtonPower_succ (c : ℕ → R) (k : ℕ) :
    newtonPower c (k + 1) = (-1 : R) ^ k * ((k + 1 : ℕ) : R) * c (k + 1) +
        ∑ j ∈ Finset.range k, (-1 : R) ^ j * c (j + 1) * newtonPower c (k - j) := by
  change newtonPowerTable c (k + 1) (k + 1) = _
  simp only [newtonPowerTable, ↓reduceIte, add_right_inj]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [newtonPowerTable_eq_of_le c (Nat.sub_le k j)]

/-- First Newton power sum: `s_1 = c_1`. -/
theorem newtonPower_one (c : ℕ → R) : newtonPower c 1 = c 1 := by
  rw [newtonPower_succ c 0]
  simp

/-- Second Newton power sum: `s_2 = c_1^2 - 2 c_2`. -/
theorem newtonPower_two (c : ℕ → R) : newtonPower c 2 = c 1 ^ 2 - 2 * c 2 := by
  rw [newtonPower_succ c 1, Finset.sum_range_one, Nat.sub_zero, newtonPower_one]
  ring

/-- Third Newton power sum: `s_3 = c_1^3 - 3 c_1 c_2 + 3 c_3`. -/
theorem newtonPower_three (c : ℕ → R) : newtonPower c 3 = c 1 ^ 3 - 3 * c 1 * c 2 + 3 * c 3 := by
  rw [newtonPower_succ c 2, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, newtonPower_two, newtonPower_one]
  ring

private lemma newton_girard_range {c : ℕ → R} (hc0 : c 0 = 1) (m : ℕ) :
    ((m + 1 : ℕ) : R) * c (m + 1) =
      ∑ i ∈ Finset.range (m + 1), (-1 : R) ^ i * c (m - i) * newtonPower c (i + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_one,
    add_comm (∑ i ∈ Finset.range m, _), newtonPower_succ c m]
  have hrefl : ∑ i ∈ Finset.range m, (-1 : R) ^ i * c (m - i) * newtonPower c (i + 1) =
      ∑ j ∈ Finset.range m, (-1 : R) ^ (m - 1 - j) * c (j + 1) * newtonPower c (m - j) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : m - (m - 1 - j) = j + 1 := by omega
    have h2 : m - 1 - j + 1 = m - j := by omega
    rw [h1, h2]
  rw [hrefl, mul_add, add_assoc]
  have hsum_zero : (-1 : R) ^ m *
        (∑ j ∈ Finset.range m, (-1 : R) ^ j * c (j + 1) * newtonPower c (m - j)) +
      ∑ j ∈ Finset.range m, (-1 : R) ^ (m - 1 - j) * c (j + 1) * newtonPower c (m - j) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hm_eq : m = (m - 1 - j) + j + 1 := by omega
    have hm_pow : (-1 : R) ^ m = (-1 : R) ^ (m - 1 - j) * (-1 : R) ^ j * (-1) := by
      conv_lhs => rw [hm_eq]
      rw [pow_add, pow_add, pow_one]
    have hsign : (-1 : R) ^ m * (-1 : R) ^ j + (-1 : R) ^ (m - 1 - j) = 0 := by
      rw [hm_pow]
      linear_combination -((-1 : R) ^ (m - 1 - j)) * neg_one_pow_sq (R := R) j
    linear_combination (c (j + 1) * newtonPower c (m - j)) * hsign
  rw [hsum_zero, add_zero, ← mul_assoc, ← mul_assoc, neg_one_pow_sq, one_mul]

/-- General Newton-Girard recursion for `(k : R) * c k` when `c 0 = 1` and `1 ≤ k`. -/
theorem newton_girard_recursion {c : ℕ → R} (hc0 : c 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (k : R) * c k = ∑ j ∈ Finset.Icc 1 k, (-1 : R) ^ (j - 1) * c (k - j) * newtonPower c j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [newton_girard_range hc0 m]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have him : i < m + 1 := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    have hsub : m + 1 - (i + 1) = m - i := by omega
    rw [Nat.add_sub_cancel, hsub]

/-- Recovery of `c k` for `1 ≤ k ≤ d` from `newtonPower c 1, ..., newtonPower c d` when `1..d`
are invertible in `R`. -/
theorem coeff_eq_of_newtonPower_eq_of_isUnit {c₁ c₂ : ℕ → R} {d : ℕ}
    (hunit : ∀ m : ℕ, 1 ≤ m → m ≤ d → IsUnit (m : R))
    (hp : ∀ m : ℕ, 1 ≤ m → m ≤ d → newtonPower c₁ m = newtonPower c₂ m) :
    ∀ k : ℕ, 1 ≤ k → k ≤ d → c₁ k = c₂ k := by
  intro k hk1 hkd
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have h1 := newtonPower_succ c₁ m
    have h2 := newtonPower_succ c₂ m
    have hsum : ∑ j ∈ Finset.range m, (-1 : R) ^ j * c₁ (j + 1) * newtonPower c₁ (m - j) =
        ∑ j ∈ Finset.range m, (-1 : R) ^ j * c₂ (j + 1) * newtonPower c₂ (m - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [ih (j + 1) (by omega) (Nat.succ_pos j) (by omega), hp (m - j) (by omega) (by omega)]
    have hterm : (-1 : R) ^ m * ((m + 1 : ℕ) : R) * c₁ (m + 1) =
        (-1 : R) ^ m * ((m + 1 : ℕ) : R) * c₂ (m + 1) := by
      linear_combination hp (m + 1) (Nat.succ_pos m) hkd - h1 + h2 - hsum
    exact (hunit (m + 1) (Nat.succ_pos m) hkd).mul_left_cancel (by
      linear_combination (-1 : R) ^ m * hterm -
        (((m + 1 : ℕ) : R) * c₁ (m + 1) - ((m + 1 : ℕ) : R) * c₂ (m + 1)) *
          neg_one_pow_sq (R := R) m)

/-- Invertibility of `(d! : R)` is equivalent to invertibility of `(k : R)` for `1 ≤ k ≤ d`. -/
theorem isUnit_factorial_iff_forall_le_isUnit (d : ℕ) :
    IsUnit ((Nat.factorial d : ℕ) : R) ↔ ∀ k : ℕ, 1 ≤ k → k ≤ d → IsUnit (k : R) := by
  constructor
  · intro hfact k hk1 hkd
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hk1 hkd
    have hcast : ((Nat.factorial d : ℕ) : R) = (k : R) * (q : R) := by rw [hq, Nat.cast_mul]
    exact isUnit_of_mul_isUnit_left (hcast ▸ hfact)
  · intro hall
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact IsUnit.mul (hall (m + 1) (Nat.succ_pos m) (le_refl _))
        (ih fun k hk1 hkm ↦ hall k hk1 (Nat.le_succ_of_le hkm))

end NewtonGirard

section CharPolyPreLawPowerTraces

variable {d : ℕ} {G R : Type*} [Monoid G] [CommRing R]

/-- The `k`-th Newton power-sum trace `s_k(g)` attached to `D : CharPolyPreLaw d G R`,
defined via `newtonPower` from `m ↦ D.elemCoeff m g`. On split and matrix ground producers and
on genuine determinant laws this equals `D.traceOf (g ^ k)` for `k ≥ 1`, though not on arbitrary
pre-laws. -/
@[expose] def CharPolyPreLaw.powerTrace (D : CharPolyPreLaw d G R) (k : ℕ) (g : G) : R :=
  newtonPower (fun m ↦ D.elemCoeff m g) k

/-- First power trace agrees with `D.traceOf g`. -/
theorem CharPolyPreLaw.powerTrace_one (D : CharPolyPreLaw d G R) (g : G) :
    D.powerTrace 1 g = D.traceOf g := newtonPower_one _

/-- Second power trace formula `s_2(g) = (traceOf g)^2 - 2 c_2(g)`. -/
theorem CharPolyPreLaw.powerTrace_two (D : CharPolyPreLaw d G R) (g : G) :
    D.powerTrace 2 g = D.traceOf g ^ 2 - 2 * D.elemCoeff 2 g := newtonPower_two _

/-- Third power trace formula `s_3(g) = (traceOf g)^3 - 3 (traceOf g) c_2(g) + 3 c_3(g)`. -/
theorem CharPolyPreLaw.powerTrace_three (D : CharPolyPreLaw d G R) (g : G) :
    D.powerTrace 3 g =
      D.traceOf g ^ 3 - 3 * D.traceOf g * D.elemCoeff 2 g + 3 * D.elemCoeff 3 g :=
  newtonPower_three _

/-- Explicit uniqueness in formal degree `1` from `traceOf` over any commutative ring `R`. -/
theorem CharPolyPreLaw.ext_deg_one_of_traceOf_eq {D₁ D₂ : CharPolyPreLaw 1 G R}
    (h : ∀ g : G, D₁.traceOf g = D₂.traceOf g) : D₁ = D₂ := by
  apply CharPolyPreLaw.ext_of_elemCoeff
  intro k hk1 hkd g
  obtain rfl := le_antisymm hkd hk1
  exact h g

/-- Explicit uniqueness in formal degree `2`: when `2` is invertible in `R`, two
`CharPolyPreLaw 2 G R` pre-laws with identical Newton power traces `s_1, s_2` are equal. -/
theorem CharPolyPreLaw.ext_deg_two_of_powerTrace_eq {D₁ D₂ : CharPolyPreLaw 2 G R}
    (h2 : IsUnit (2 : R))
    (h₁ : ∀ g : G, D₁.powerTrace 1 g = D₂.powerTrace 1 g)
    (h₂ : ∀ g : G, D₁.powerTrace 2 g = D₂.powerTrace 2 g) : D₁ = D₂ := by
  apply CharPolyPreLaw.ext_of_elemCoeff
  intro k hk1 hkd g
  have hc1 : D₁.traceOf g = D₂.traceOf g := by
    simpa [CharPolyPreLaw.powerTrace_one] using h₁ g
  interval_cases k
  · exact hc1
  · have hs2 := h₂ g
    rw [CharPolyPreLaw.powerTrace_two, CharPolyPreLaw.powerTrace_two, hc1] at hs2
    exact h2.mul_left_cancel (by linear_combination -hs2)

/-- Explicit uniqueness in formal degree `3`: when `2` and `3` are invertible in `R`, two
`CharPolyPreLaw 3 G R` pre-laws with identical Newton power traces `s_1, s_2, s_3` are equal. -/
theorem CharPolyPreLaw.ext_deg_three_of_powerTrace_eq {D₁ D₂ : CharPolyPreLaw 3 G R}
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (h₁ : ∀ g : G, D₁.powerTrace 1 g = D₂.powerTrace 1 g)
    (h₂ : ∀ g : G, D₁.powerTrace 2 g = D₂.powerTrace 2 g)
    (h₃ : ∀ g : G, D₁.powerTrace 3 g = D₂.powerTrace 3 g) : D₁ = D₂ := by
  apply CharPolyPreLaw.ext_of_elemCoeff
  intro k hk1 hkd g
  have hc1 : D₁.traceOf g = D₂.traceOf g := by
    simpa [CharPolyPreLaw.powerTrace_one] using h₁ g
  have hc2 : D₁.elemCoeff 2 g = D₂.elemCoeff 2 g := by
    have hs2 := h₂ g
    rw [CharPolyPreLaw.powerTrace_two, CharPolyPreLaw.powerTrace_two, hc1] at hs2
    exact h2.mul_left_cancel (by linear_combination -hs2)
  interval_cases k
  · exact hc1
  · exact hc2
  · have hs3 := h₃ g
    rw [CharPolyPreLaw.powerTrace_three, CharPolyPreLaw.powerTrace_three, hc1, hc2] at hs3
    exact h3.mul_left_cancel (by linear_combination hs3)

/-- General inductive uniqueness of `CharPolyPreLaw d G R` from Newton power traces
`s_1, ..., s_d` whenever every integer `1 ≤ k ≤ d` is invertible in `R`. -/
theorem CharPolyPreLaw.ext_of_powerTraces_eq_of_isUnit {D₁ D₂ : CharPolyPreLaw d G R}
    (hunit : ∀ k : ℕ, 1 ≤ k → k ≤ d → IsUnit (k : R))
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ g : G, D₁.powerTrace k g = D₂.powerTrace k g) :
    D₁ = D₂ :=
  CharPolyPreLaw.ext_of_elemCoeff fun k hk1 hkd g ↦
    coeff_eq_of_newtonPower_eq_of_isUnit hunit (fun m hm1 hmd ↦ htr m hm1 hmd g) k hk1 hkd

/-- Newton-Girard uniqueness theorem for characteristic-polynomial pre-laws: when `(d! : R)` is
a unit in `R`, any two pre-laws `D₁, D₂ : CharPolyPreLaw d G R` with identical Newton power-sum
traces `s_1, ..., s_d` are equal. (On genuine Chenevier determinant laws, `s_k(g)` coincides
with `traceOf (g ^ k)`.) -/
theorem CharPolyPreLaw.ext_of_powerTraces_eq_of_factorial_isUnit {D₁ D₂ : CharPolyPreLaw d G R}
    (hfact : IsUnit ((Nat.factorial d : ℕ) : R))
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ g : G, D₁.powerTrace k g = D₂.powerTrace k g) :
    D₁ = D₂ :=
  CharPolyPreLaw.ext_of_powerTraces_eq_of_isUnit
    ((isUnit_factorial_iff_forall_le_isUnit d).mp hfact) htr

end CharPolyPreLawPowerTraces

/-! ### Section 5: Split-character and diagonal-algebra ground producers -/

section SplitProducers

variable {d : ℕ} {G R : Type*} [Monoid G] [CommRing R]

private lemma natDegree_prod_X_sub_C_eq [Nontrivial R] {n : ℕ} (x : Fin n → R) :
    (∏ i : Fin n, (X - C (x i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (x i))]
  simp

private lemma sign_coeff_zero_prod_X_sub_C {n : ℕ} (x : Fin n → R) :
    (-1 : R) ^ n * (∏ i : Fin n, (X - C (x i))).coeff 0 = ∏ i : Fin n, x i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hprod : (∏ i : Fin n, eval 0 (X - C (x i))) = (-1 : R) ^ n * ∏ i : Fin n, x i := by
    rw [show (∏ i : Fin n, eval 0 (X - C (x i))) = ∏ i : Fin n, ((-1 : R) * x i) from
      Finset.prod_congr rfl fun _ _ ↦ by simp, Finset.prod_mul_distrib]
    simp
  rw [hprod, neg_one_pow_mul_self]

/-- Ground producer `ofSplitChars` building a degree-`d` `CharPolyPreLaw` from `d` multiplicative
characters `χ : Fin d → (G →* R)` via `charPoly g = ∏ i, (X - C (χ i g))`. -/
@[expose] noncomputable def ofSplitChars (χ : Fin d → (G →* R)) : CharPolyPreLaw d G R where
  charPoly g := ∏ i : Fin d, (X - C (χ i g))
  natDegree_le g :=
    (Polynomial.natDegree_prod_le Finset.univ fun i ↦ X - C (χ i g)).trans
      ((Finset.sum_le_sum (f := fun i : Fin d ↦ (X - C (χ i g)).natDegree)
        (g := fun _ : Fin d ↦ 1) fun i _ ↦ Polynomial.natDegree_X_sub_C_le (χ i g)).trans
        (by simp))
  coeff_top g := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · have hlead : (∏ i : Fin d, (X - C (χ i g))).coeff
          (∏ i : Fin d, (X - C (χ i g))).natDegree = 1 :=
        (Polynomial.monic_prod_X_sub_C (fun i ↦ χ i g) Finset.univ).leadingCoeff
      rwa [natDegree_prod_X_sub_C_eq (fun i ↦ χ i g)] at hlead
  charPoly_one := by simp
  charPoly_mul_comm g h :=
    Finset.prod_congr rfl fun i _ ↦ by rw [(χ i).map_mul, (χ i).map_mul, mul_comm ((χ i) g)]
  det_coeff_mul g h := by
    rw [sign_coeff_zero_prod_X_sub_C, sign_coeff_zero_prod_X_sub_C, sign_coeff_zero_prod_X_sub_C,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ map_mul (χ i) g h

/-- Characteristic polynomial of `ofSplitChars χ`. -/
theorem ofSplitChars_charPoly (χ : Fin d → (G →* R)) (g : G) :
    (ofSplitChars χ).charPoly g = ∏ i : Fin d, (X - C (χ i g)) := rfl

/-- Monicity of `(ofSplitChars χ).charPoly g`. -/
theorem ofSplitChars_monic (χ : Fin d → (G →* R)) (g : G) :
    ((ofSplitChars χ).charPoly g).Monic := (ofSplitChars χ).charPoly_monic g

/-- Exact degree `d` of `(ofSplitChars χ).charPoly g` over a nontrivial ring. -/
theorem ofSplitChars_natDegree [Nontrivial R] (χ : Fin d → (G →* R)) (g : G) :
    ((ofSplitChars χ).charPoly g).natDegree = d := (ofSplitChars χ).natDegree_charPoly g

/-- Trace formula `(ofSplitChars χ).traceOf g = ∑ i, χ i g`. -/
theorem traceOf_ofSplitChars (χ : Fin d → (G →* R)) (g : G) :
    (ofSplitChars χ).traceOf g = ∑ i : Fin d, χ i g := by
  rw [CharPolyPreLaw.traceOf_eq_neg_nextCoeff, ofSplitChars_charPoly,
    Polynomial.Monic.nextCoeff_prod _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (χ i g))]
  simp [Polynomial.nextCoeff_X_sub_C]

/-- Determinant formula `(ofSplitChars χ).detOf g = ∏ i, χ i g`. -/
theorem detOf_ofSplitChars (χ : Fin d → (G →* R)) (g : G) :
    (ofSplitChars χ).detOf g = ∏ i : Fin d, χ i g := by
  rw [CharPolyPreLaw.detOf_eq_sign_coeff_zero, ofSplitChars_charPoly, sign_coeff_zero_prod_X_sub_C]

/-- Rank-`1` characteristic-polynomial pre-law attached to a single monoid character
`χ : G →* R`. -/
@[expose] noncomputable def ofChar (χ : G →* R) : CharPolyPreLaw 1 G R :=
  ofSplitChars (fun _ : Fin 1 ↦ χ)

private lemma scaleRoots_prod_X_sub_C {n : ℕ} (x : Fin n → R) (r : R) :
    (∏ i : Fin n, (X - C (x i))).scaleRoots r = ∏ i : Fin n, (X - C (r * x i)) := by
  induction n with
  | zero => simp [Polynomial.one_scaleRoots]
  | succ m ih =>
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hm1 : (X - C (x 0)).Monic := Polynomial.monic_X_sub_C (x 0)
      have hm2 : (∏ i : Fin m, (X - C (x i.succ))).Monic :=
        Polynomial.monic_prod_X_sub_C (fun i : Fin m ↦ x i.succ) Finset.univ
      have hdeg : (X - C (x 0)).natDegree + (∏ i : Fin m, (X - C (x i.succ))).natDegree -
          ((X - C (x 0)) * ∏ i : Fin m, (X - C (x i.succ))).natDegree = 0 := by
        rw [hm1.natDegree_mul hm2, Nat.sub_self]
      have hmul := Polynomial.mul_scaleRoots (X - C (x 0)) (∏ i : Fin m, (X - C (x i.succ))) r
      rw [hdeg, pow_zero, one_smul] at hmul
      rw [hmul, Polynomial.X_sub_C_scaleRoots, mul_comm (x 0) r, ih (fun i : Fin m ↦ x i.succ)]

/-- Ground producer `ofSplitAlg` endowing the split diagonal `S`-algebra `Fin d → S` with its
canonical degree-`d` Cayley-Hamilton `AlgebraCharPolyPreLaw`. -/
@[expose] noncomputable def ofSplitAlg (d : ℕ) (S : Type*) [CommRing S] :
    AlgebraCharPolyPreLaw d (Fin d → S) S where
  toCharPolyPreLaw := ofSplitChars (fun i : Fin d ↦ Pi.evalMonoidHom (fun _ ↦ S) i)
  elemCoeff_smul k hk r f := by
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    · let Ds := ofSplitChars (fun i : Fin d ↦ Pi.evalMonoidHom (fun _ ↦ S) i)
      have hsc : Ds.charPoly (r • f) = (Ds.charPoly f).scaleRoots r := by
        simp only [Ds, ofSplitChars_charPoly, Pi.evalMonoidHom_apply, Pi.smul_apply, smul_eq_mul,
          scaleRoots_prod_X_sub_C]
      rw [CharPolyPreLaw.elemCoeff_of_le _ hk, CharPolyPreLaw.elemCoeff_of_le _ hk, hsc,
        Polynomial.coeff_scaleRoots, Ds.natDegree_charPoly f, Nat.sub_sub_self hk]
      ring
  aeval_self_charPoly f := by
    ext j
    have hev : (Polynomial.aeval f (∏ i : Fin d, (X - C (f i)))) j = ∏ i : Fin d, (f j - f i) := by
      simp [Polynomial.aeval_def]
    change (Polynomial.aeval f (∏ i : Fin d, (X - C (f i)))) j = 0
    exact hev ▸ Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (f j))

private lemma splitChars_newton_range :
    ∀ (n : ℕ) (χ : Fin n → (G →* R)) (u : ℕ) (g : G),
      ∑ j ∈ Finset.range (u + 1),
          (-1 : R) ^ j * (ofSplitChars χ).elemCoeff (u - j) g * (∑ i : Fin n, (χ i g) ^ (j + 1)) =
        ((u + 1 : ℕ) : R) * (ofSplitChars χ).elemCoeff (u + 1) g
  | 0, χ, u, g => by
    rw [(ofSplitChars χ).elemCoeff_of_gt (Nat.succ_pos u), mul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp
  | m + 1, χ, u, g => by
    let Dt : CharPolyPreLaw m G R := ofSplitChars (fun i : Fin m ↦ χ i.castSucc)
    let D0 : CharPolyPreLaw 1 G R := ofChar (χ (Fin.last m))
    let a : R := χ (Fin.last m) g
    have hsplit : ofSplitChars χ = Dt.directSum D0 := CharPolyPreLaw.ext fun x ↦ by
      rw [ofSplitChars_charPoly, CharPolyPreLaw.directSum_charPoly, Fin.prod_univ_castSucc]
      simp [Dt, D0, ofChar, ofSplitChars_charPoly]
    have helem : ∀ r : ℕ,
        (ofSplitChars χ).elemCoeff (r + 1) g = Dt.elemCoeff (r + 1) g + a * Dt.elemCoeff r g := by
      intro r
      rw [hsplit, CharPolyPreLaw.elemCoeff_directSum]
      have hant : Finset.antidiagonal (r + 1) = insert (r + 1, 0) (insert (r, 1)
          ((Finset.antidiagonal (r + 1)).filter (fun p ↦ 2 ≤ p.2))) := by
        ext p
        simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.ext_iff]
        omega
      rw [hant, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hrest : ∑ x ∈ (Finset.antidiagonal (r + 1)).filter (fun p ↦ 2 ≤ p.2),
          Dt.elemCoeff x.1 g * D0.elemCoeff x.2 g = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [D0.elemCoeff_of_gt (by linarith [(Finset.mem_filter.mp hx).2]), mul_zero]
      have hd01 : D0.elemCoeff 1 g = a := by
        change D0.traceOf g = a
        simp [D0, a, ofChar, traceOf_ofSplitChars]
      rw [hrest, add_zero, D0.elemCoeff_zero g, mul_one, hd01, mul_comm (Dt.elemCoeff r g) a]
    have hpows : ∀ j : ℕ, ∑ i : Fin (m + 1), (χ i g) ^ (j + 1) =
        (∑ i : Fin m, (χ i.castSucc g) ^ (j + 1)) + a ^ (j + 1) := fun _ ↦ Fin.sum_univ_castSucc _
    simp only [hpows, mul_add, Finset.sum_add_distrib]
    cases u with
    | zero =>
      have hih0 : ∑ j ∈ Finset.range 1,
            (-1 : R) ^ j * Dt.elemCoeff (0 - j) g * (∑ i : Fin m, (χ i.castSucc g) ^ (j + 1)) =
          ((1 : ℕ) : R) * Dt.elemCoeff 1 g :=
        splitChars_newton_range m (fun i : Fin m ↦ χ i.castSucc) 0 g
      simp only [Finset.sum_range_one, Nat.sub_zero, pow_zero, pow_one, one_mul,
        (ofSplitChars χ).elemCoeff_zero g, Dt.elemCoeff_zero g, helem 0, mul_one,
        Nat.zero_add, Nat.cast_one] at hih0 ⊢
      exact congrArg (· + a) hih0
    | succ w =>
      let pt : ℕ → R := fun j ↦ ∑ i : Fin m, (χ i.castSucc g) ^ j
      rw [Finset.sum_range_succ (n := w + 1), Finset.sum_range_succ (n := w + 1), Nat.sub_self,
        (ofSplitChars χ).elemCoeff_zero g, mul_one, helem (w + 1)]
      have hpart1 : (∑ x ∈ Finset.range (w + 1),
            (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * pt (x + 1)) +
          (-1 : R) ^ (w + 1) * pt (w + 2) =
          ((w + 2 : ℕ) : R) * Dt.elemCoeff (w + 2) g +
            a * (((w + 1 : ℕ) : R) * Dt.elemCoeff (w + 1) g) := by
        have hexp : ∑ x ∈ Finset.range (w + 1),
              (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * pt (x + 1) =
            (∑ x ∈ Finset.range (w + 1), (-1 : R) ^ x * Dt.elemCoeff (w + 1 - x) g * pt (x + 1)) +
            a * ∑ x ∈ Finset.range (w + 1), (-1 : R) ^ x * Dt.elemCoeff (w - x) g * pt (x + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxw : x < w + 1 := Finset.mem_range.mp hx
          have hsub : w + 1 - x = (w - x) + 1 := by omega
          rw [hsub, helem (w - x)]
          ring
        have hih_w1 : ∑ j ∈ Finset.range (w + 2),
              (-1 : R) ^ j * Dt.elemCoeff (w + 1 - j) g * pt (j + 1) =
            ((w + 2 : ℕ) : R) * Dt.elemCoeff (w + 2) g :=
          splitChars_newton_range m (fun i : Fin m ↦ χ i.castSucc) (w + 1) g
        rw [Finset.sum_range_succ, Nat.sub_self, Dt.elemCoeff_zero g, mul_one] at hih_w1
        have hih_w : ∑ j ∈ Finset.range (w + 1),
              (-1 : R) ^ j * Dt.elemCoeff (w - j) g * pt (j + 1) =
            ((w + 1 : ℕ) : R) * Dt.elemCoeff (w + 1) g :=
          splitChars_newton_range m (fun i : Fin m ↦ χ i.castSucc) w g
        rw [hexp, hih_w]
        linear_combination hih_w1
      have hpart2 : (∑ x ∈ Finset.range (w + 1),
            (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * a ^ (x + 1)) +
          (-1 : R) ^ (w + 1) * a ^ (w + 2) = a * Dt.elemCoeff (w + 1) g := by
        have hexp2 : ∑ x ∈ Finset.range (w + 1),
            (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * a ^ (x + 1) =
            (∑ x ∈ Finset.range (w + 1), (-1 : R) ^ x * Dt.elemCoeff (w + 1 - x) g * a ^ (x + 1)) +
            ∑ x ∈ Finset.range (w + 1), (-1 : R) ^ x * Dt.elemCoeff (w - x) g * a ^ (x + 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxw : x < w + 1 := Finset.mem_range.mp hx
          have hsub : w + 1 - x = (w - x) + 1 := by omega
          rw [hsub, helem (w - x), pow_succ]
          ring
        rw [hexp2, Finset.sum_range_succ', Finset.sum_range_succ, Nat.sub_zero, pow_zero, one_mul,
          pow_one, Nat.sub_self, Dt.elemCoeff_zero g, mul_one]
        have hcancel : (∑ k ∈ Finset.range w,
              (-1 : R) ^ (k + 1) * Dt.elemCoeff (w + 1 - (k + 1)) g * a ^ (k + 1 + 1)) +
            ∑ x ∈ Finset.range w, (-1 : R) ^ x * Dt.elemCoeff (w - x) g * a ^ (x + 2) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hsub : w + 1 - (x + 1) = w - x := by omega
          rw [hsub, pow_succ (-1 : R) x]
          ring
        have hpow : (-1 : R) ^ (w + 1) = -((-1 : R) ^ w) := by
          rw [pow_succ]
          ring
        rw [hpow]
        linear_combination hcancel
      have htot : ((∑ x ∈ Finset.range (w + 1),
              (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * pt (x + 1)) +
            (-1 : R) ^ (w + 1) * pt (w + 2)) +
          ((∑ x ∈ Finset.range (w + 1),
              (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (w + 1 - x) g * a ^ (x + 1)) +
            (-1 : R) ^ (w + 1) * a ^ (w + 2)) =
          ((w + 1 + 1 : ℕ) : R) * (Dt.elemCoeff (w + 2) g + a * Dt.elemCoeff (w + 1) g) := by
        rw [hpart1, hpart2]
        push_cast
        ring
      linear_combination htot

/-- For `ofSplitChars χ`, every Newton power trace `powerTrace k g` (`k ≥ 1`) equals the genuine
eigenvalue power sum `∑ i, (χ i g) ^ k` over any commutative ring `R`. -/
theorem powerTrace_ofSplitChars (χ : Fin d → (G →* R)) {k : ℕ} (hk : 1 ≤ k) (g : G) :
    (ofSplitChars χ).powerTrace k g = ∑ i : Fin d, (χ i g) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hng :=
      newton_girard_range (c := fun r ↦ (ofSplitChars χ).elemCoeff r g)
        ((ofSplitChars χ).elemCoeff_zero g) m
    have hsp := splitChars_newton_range d χ m g
    rw [Finset.sum_range_succ, Nat.sub_self, (ofSplitChars χ).elemCoeff_zero g, mul_one] at hng hsp
    have hlow : ∑ x ∈ Finset.range m, (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (m - x) g *
            newtonPower (fun r ↦ (ofSplitChars χ).elemCoeff r g) (x + 1) =
        ∑ x ∈ Finset.range m, (-1 : R) ^ x * (ofSplitChars χ).elemCoeff (m - x) g *
            ∑ i : Fin d, (χ i g) ^ (x + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxm : x < m := Finset.mem_range.mp hx
      change _ * (ofSplitChars χ).powerTrace (x + 1) g = _
      rw [ih (x + 1) (by omega) (Nat.succ_pos x)]
    have heq : (-1 : R) ^ m * (ofSplitChars χ).powerTrace (m + 1) g =
        (-1 : R) ^ m * ∑ i : Fin d, (χ i g) ^ (m + 1) := by
      change (-1 : R) ^ m * newtonPower (fun r ↦ (ofSplitChars χ).elemCoeff r g) (m + 1) = _
      linear_combination -hng - hsp - hlow
    rw [← neg_one_pow_mul_self m ((ofSplitChars χ).powerTrace (m + 1) g), heq,
      neg_one_pow_mul_self]

/-- Identification of `(ofSplitChars χ).powerTrace k g` with `(ofSplitChars χ).traceOf (g ^ k)`
for all `k ≥ 1` (illustrating the identity that holds on split/matrix producers and genuine
determinant laws, though not on arbitrary pre-laws). -/
theorem powerTrace_ofSplitChars_eq_traceOf_pow (χ : Fin d → (G →* R)) {k : ℕ} (hk : 1 ≤ k)
    (g : G) : (ofSplitChars χ).powerTrace k g = (ofSplitChars χ).traceOf (g ^ k) := by
  rw [powerTrace_ofSplitChars χ hk g, traceOf_ofSplitChars]
  exact Finset.sum_congr rfl fun i _ ↦ ((χ i).map_pow g k).symm

end SplitProducers

/-! ### Section 6: Matrix characteristic-polynomial pre-law producers -/

section MatrixProducers

variable {n : ℕ} {G R : Type*} [Monoid G] [CommRing R]

/-- Canonical degree-`n` Cayley-Hamilton `AlgebraCharPolyPreLaw` on `Matrix (Fin n) (Fin n) S`. -/
@[expose] noncomputable def ofMatrixAlg (n : ℕ) (S : Type*) [CommRing S] :
    AlgebraCharPolyPreLaw n (Matrix (Fin n) (Fin n) S) S where
  charPoly M := M.charpoly
  natDegree_le M := by
    rcases subsingleton_or_nontrivial S with hS | hS
    · rw [Subsingleton.elim M.charpoly 0, Polynomial.natDegree_zero]
      exact Nat.zero_le n
    · rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
  coeff_top M := by
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    · have hd : M.charpoly.natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim M, Fintype.card_fin]
      have hlead : M.charpoly.coeff M.charpoly.natDegree = 1 :=
        (Matrix.charpoly_monic M).leadingCoeff
      rwa [hd] at hlead
  charPoly_one := by rw [Matrix.charpoly_one, Fintype.card_fin]
  charPoly_mul_comm A B := Matrix.charpoly_mul_comm A B
  det_coeff_mul A B := by
    have hdet : ∀ M : Matrix (Fin n) (Fin n) S, (-1 : S) ^ n * M.charpoly.coeff 0 = M.det :=
      fun M ↦ by simpa [Fintype.card_fin] using (Matrix.det_eq_sign_charpoly_coeff M).symm
    rw [hdet (A * B), hdet A, hdet B, Matrix.det_mul]
  elemCoeff_smul k hk r M := by
    change (if k ≤ n then (-1 : S) ^ k * (r • M).charpoly.coeff (n - k) else 0) =
      r ^ k * (if k ≤ n then (-1 : S) ^ k * M.charpoly.coeff (n - k) else 0)
    simp only [hk, ↓reduceIte]
    have hcard : k ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hk
    have hm1 := Matrix.charpoly_coeff_eq_sum_minors (r • M) k hcard
    have hm2 := Matrix.charpoly_coeff_eq_sum_minors M k hcard
    simp only [Fintype.card_fin] at hm1 hm2
    rw [hm1, hm2]
    have hsum : (∑ s ∈ Finset.univ.powersetCard k,
          ((r • M).submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det) =
        r ^ k * ∑ s ∈ Finset.univ.powersetCard k,
          (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      change (r • M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det = _
      rw [Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
    rw [hsum]
    ring
  aeval_self_charPoly M := Matrix.aeval_self_charpoly M

/-- Characteristic polynomial of `ofMatrixAlg n R`. -/
theorem ofMatrixAlg_charPoly (M : Matrix (Fin n) (Fin n) R) :
    (ofMatrixAlg n R).charPoly M = M.charpoly := rfl

/-- Monicity of `(ofMatrixAlg n R).charPoly M`. -/
theorem ofMatrixAlg_monic (M : Matrix (Fin n) (Fin n) R) :
    ((ofMatrixAlg n R).charPoly M).Monic := Matrix.charpoly_monic M

/-- Exact degree `n` of `(ofMatrixAlg n R).charPoly M` over a nontrivial commutative ring. -/
theorem ofMatrixAlg_natDegree [Nontrivial R] (M : Matrix (Fin n) (Fin n) R) :
    ((ofMatrixAlg n R).charPoly M).natDegree = n := (ofMatrixAlg n R).natDegree_charPoly M

/-- Trace of `ofMatrixAlg n R` coincides with `Matrix.trace`. -/
theorem traceOf_ofMatrixAlg (M : Matrix (Fin n) (Fin n) R) :
    (ofMatrixAlg n R).traceOf M = Matrix.trace M := by
  rw [CharPolyPreLaw.traceOf_eq_neg_nextCoeff, ofMatrixAlg_charPoly,
    ← Matrix.trace_eq_neg_charpoly_nextCoeff]

/-- Top determinant of `ofMatrixAlg n R` coincides with `Matrix.det`. -/
theorem detOf_ofMatrixAlg (M : Matrix (Fin n) (Fin n) R) :
    (ofMatrixAlg n R).detOf M = Matrix.det M := by
  rw [CharPolyPreLaw.detOf_eq_sign_coeff_zero, ofMatrixAlg_charPoly]
  simpa [Fintype.card_fin] using (Matrix.det_eq_sign_charpoly_coeff M).symm

/-- Cayley-Hamilton theorem for `ofMatrixAlg n R`. -/
theorem aeval_self_ofMatrixAlg (M : Matrix (Fin n) (Fin n) R) :
    Polynomial.aeval M ((ofMatrixAlg n R).charPoly M) = 0 := Matrix.aeval_self_charpoly M

/-- Characteristic-polynomial pre-law attached to `ρ : G →* Matrix (Fin n) (Fin n) R`. -/
@[expose] noncomputable def ofMatrixRep (ρ : G →* Matrix (Fin n) (Fin n) R) :
    CharPolyPreLaw n G R :=
  (ofMatrixAlg n R).toCharPolyPreLaw.comap ρ

/-- Trace of `ofMatrixRep ρ` equals `Matrix.trace (ρ g)`. -/
theorem traceOf_ofMatrixRep (ρ : G →* Matrix (Fin n) (Fin n) R) (g : G) :
    (ofMatrixRep ρ).traceOf g = Matrix.trace (ρ g) := traceOf_ofMatrixAlg (ρ g)

/-- Determinant of `ofMatrixRep ρ` equals `Matrix.det (ρ g)`. -/
theorem detOf_ofMatrixRep (ρ : G →* Matrix (Fin n) (Fin n) R) (g : G) :
    (ofMatrixRep ρ).detOf g = Matrix.det (ρ g) := detOf_ofMatrixAlg (ρ g)

/-- In dimension `2`, `(ofMatrixAlg 2 R).powerTrace 2 M = Matrix.trace (M ^ 2)`. -/
theorem powerTrace_two_ofMatrixAlg_eq_trace_sq (M : Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixAlg 2 R).powerTrace 2 M = Matrix.trace (M ^ 2) := by
  have hd : (ofMatrixAlg 2 R).elemCoeff 2 M = Matrix.det M := detOf_ofMatrixAlg M
  rw [CharPolyPreLaw.powerTrace_two, traceOf_ofMatrixAlg, hd, sq M, Matrix.det_fin_two,
    Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

end MatrixProducers

/-! ### Section 7: Sharpness counterexamples in characteristic `2` and without normalization -/

section SharpnessCounterexamples

/-- In characteristic `2`, `(Nat.factorial 2 : ZMod 2)` is not a unit, obstructing division. -/
theorem not_isUnit_factorial_two_zmod_two : ¬ IsUnit ((Nat.factorial 2 : ℕ) : ZMod 2) := by
  have h20 : ((Nat.factorial 2 : ℕ) : ZMod 2) = 0 := rfl
  exact h20 ▸ not_isUnit_zero

/-- Sharpness of `d!` invertibility in `ext_of_powerTraces_eq_of_factorial_isUnit`: over
`ZMod 2` in degree `d = 2`, two concrete `CharPolyPreLaw 2 (ZMod 2) (ZMod 2)` pre-laws
`D₁ ≠ D₂` have identical vanishing power traces `powerTrace k g` and element-power traces
`traceOf (g ^ m)` for all `k, m : ℕ` and `g : ZMod 2`, while `D₁.detOf 0 = 1 ≠ 0 = D₂.detOf 0`. -/
theorem char_two_distinct_charPolyPreLaw_same_powerTraces :
    ∃ D₁ D₂ : CharPolyPreLaw 2 (ZMod 2) (ZMod 2), D₁ ≠ D₂ ∧ D₁.detOf 0 ≠ D₂.detOf 0 ∧
      (∀ k : ℕ, ∀ g : ZMod 2, D₁.powerTrace k g = D₂.powerTrace k g) ∧
      (∀ m : ℕ, ∀ g : ZMod 2, D₁.traceOf (g ^ m) = D₂.traceOf (g ^ m)) := by
  let D₁ : CharPolyPreLaw 2 (ZMod 2) (ZMod 2) :=
    ofSplitChars (fun _ : Fin 2 ↦ (1 : ZMod 2 →* ZMod 2))
  let D₂ : CharPolyPreLaw 2 (ZMod 2) (ZMod 2) :=
    ofSplitChars (fun _ : Fin 2 ↦ MonoidHom.id (ZMod 2))
  have hd1 : D₁.detOf 0 = 1 := by simp [D₁, detOf_ofSplitChars]
  have hd2 : D₂.detOf 0 = 0 := by simp [D₂, detOf_ofSplitChars]
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  refine ⟨D₁, D₂, fun hEq ↦ ?_, by rw [hd1, hd2]
                                   exact one_ne_zero, ?_, ?_⟩
  · have hdet : D₁.detOf 0 = D₂.detOf 0 := congrArg (fun D ↦ D.detOf 0) hEq
    rw [hd1, hd2] at hdet
    exact one_ne_zero hdet
  · intro k g
    cases k with
    | zero => simp [CharPolyPreLaw.powerTrace, newtonPower_zero]
    | succ m =>
      rw [powerTrace_ofSplitChars _ (Nat.succ_pos m) g,
        powerTrace_ofSplitChars _ (Nat.succ_pos m) g, Fin.sum_univ_two, Fin.sum_univ_two,
        htwo, htwo]
  · intro m g
    rw [traceOf_ofSplitChars, traceOf_ofSplitChars, Fin.sum_univ_two, Fin.sum_univ_two, htwo, htwo]

/-- Matrix incarnation of characteristic-`2` trace non-uniqueness on `Matrix (Fin 2) (Fin 2)
(ZMod 2)`: `1` (`charpoly = X^2 + 1`, `det = 1`) and `![![0, 1], ![0, 0]]` (`charpoly = X^2`,
`det = 0`) have identical vanishing power traces `s_1 = s_2 = 0`, yet distinct `charpoly`. -/
theorem char_two_matrix_same_powerTraces_ne_charpoly :
    let D := ofMatrixAlg 2 (ZMod 2)
    let I₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
    D.charPoly I₂ ≠ D.charPoly N ∧ D.detOf I₂ ≠ D.detOf N ∧
      D.powerTrace 1 I₂ = 0 ∧ D.powerTrace 1 N = 0 ∧
      D.powerTrace 2 I₂ = 0 ∧ D.powerTrace 2 N = 0 := by
  dsimp only
  let D := ofMatrixAlg 2 (ZMod 2)
  let I₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
  have hdetI : D.detOf I₂ = 1 := D.detOf_one
  have hdetN : D.detOf N = 0 := by
    rw [detOf_ofMatrixAlg, Matrix.det_fin_two]
    decide
  have hne_det : D.detOf I₂ ≠ D.detOf N := by
    rw [hdetI, hdetN]
    exact one_ne_zero
  have hne_cp : D.charPoly I₂ ≠ D.charPoly N := fun hcp ↦
    hne_det (by rw [D.detOf_eq_sign_coeff_zero, D.detOf_eq_sign_coeff_zero, hcp])
  have htrI : D.traceOf I₂ = 0 := D.traceOf_one
  have htrN : D.traceOf N = 0 := by
    rw [traceOf_ofMatrixAlg, Matrix.trace_fin_two]
    decide
  have h20 : (2 : ZMod 2) = 0 := rfl
  refine ⟨hne_cp, hne_det, by rw [D.powerTrace_one, htrI], by rw [D.powerTrace_one, htrN], ?_, ?_⟩
  · rw [D.powerTrace_two, htrI]
    simp [h20]
  · rw [D.powerTrace_two, htrN]
    simp [h20]

/-- Sharpness of monicity and exact formal-degree matching in `CharPolyPreLaw`: in formal
degree `2` over `ℤ`, scaling a genuine `CharPolyPreLaw 2 (Multiplicative ℤ) ℤ` polynomial map
by `(2 : ℤ)` or substituting `X - 1` causes `P ↦ (-1)^2 * P.coeff 0` to fail
multiplicativity. -/
theorem non_monic_or_wrong_degree_fails :
    let D : CharPolyPreLaw 2 (Multiplicative ℤ) ℤ :=
      ofSplitChars (fun _ : Fin 2 ↦ (1 : Multiplicative ℤ →* ℤ))
    let scaledPoly : Multiplicative ℤ → Polynomial ℤ := fun g ↦ (2 : ℤ) • D.charPoly g
    let wrongDegPoly : Multiplicative ℤ → Polynomial ℤ := fun _ ↦ (X - 1 : Polynomial ℤ)
    let detCand : (Multiplicative ℤ → Polynomial ℤ) → Multiplicative ℤ → ℤ :=
      fun P g ↦ (-1 : ℤ) ^ 2 * (P g).coeff 0
    (¬ (scaledPoly 1).Monic) ∧
      detCand scaledPoly (1 * 1) ≠ detCand scaledPoly 1 * detCand scaledPoly 1 ∧
      (wrongDegPoly 1).natDegree ≠ 2 ∧
      detCand wrongDegPoly (1 * 1) ≠ detCand wrongDegPoly 1 * detCand wrongDegPoly 1 := by
  let D : CharPolyPreLaw 2 (Multiplicative ℤ) ℤ :=
    ofSplitChars (fun _ : Fin 2 ↦ (1 : Multiplicative ℤ →* ℤ))
  have hc0 : (D.charPoly 1).coeff 0 = 1 := by
    have hd1 : D.detOf 1 = 1 := D.detOf_one
    rw [D.detOf_eq_sign_coeff_zero] at hd1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmon
    have hdeg : ((2 : ℤ) • D.charPoly 1).natDegree = 2 := by
      rw [Polynomial.natDegree_smul_of_smul_regular _ (smul_right_injective ℤ (by decide)),
        D.natDegree_charPoly 1]
    have hlead : ((2 : ℤ) • D.charPoly 1).coeff ((2 : ℤ) • D.charPoly 1).natDegree = 1 :=
      hmon.leadingCoeff
    rw [hdeg, AddMonoidAlgebra.coeff_smul_apply, D.coeff_top 1, smul_eq_mul, mul_one] at hlead
    omega
  · change (-1 : ℤ) ^ 2 * ((2 : ℤ) • D.charPoly (1 * 1)).coeff 0 ≠
      ((-1 : ℤ) ^ 2 * ((2 : ℤ) • D.charPoly 1).coeff 0) *
        ((-1 : ℤ) ^ 2 * ((2 : ℤ) • D.charPoly 1).coeff 0)
    rw [mul_one, AddMonoidAlgebra.coeff_smul_apply, hc0, smul_eq_mul]
    norm_num
  · change (X - 1 : Polynomial ℤ).natDegree ≠ 2
    rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
    decide
  · change (-1 : ℤ) ^ 2 * (X - 1 : Polynomial ℤ).coeff 0 ≠
      ((-1 : ℤ) ^ 2 * (X - 1 : Polynomial ℤ).coeff 0) *
        ((-1 : ℤ) ^ 2 * (X - 1 : Polynomial ℤ).coeff 0)
    have hx0 : (X - 1 : Polynomial ℤ).coeff 0 = -1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, AddMonoidAlgebra.coeff_one_zero, zero_sub]
    rw [hx0]
    norm_num

end SharpnessCounterexamples

/-- Concrete degree-two Cayley-Hamilton pre-law on `Matrix (Fin 2) (Fin 2) ℤ` over `ℤ`. -/
@[expose] noncomputable def matrixTwoIntAlgPreLaw :
    AlgebraCharPolyPreLaw 2 (Matrix (Fin 2) (Fin 2) ℤ) ℤ :=
  ofMatrixAlg 2 ℤ

/-- Concrete degree-three split algebra pre-law on `Fin 3 → ℚ` over `ℚ`. -/
@[expose] noncomputable def splitThreeRatAlgPreLaw : AlgebraCharPolyPreLaw 3 (Fin 3 → ℚ) ℚ :=
  ofSplitAlg 3 ℚ

/-- Underlying monoid `CharPolyPreLaw 2` on `Matrix (Fin 2) (Fin 2) ℤ` over `ℤ`. -/
@[expose] noncomputable def matrixTwoIntCharPolyPreLaw :
    CharPolyPreLaw 2 (Matrix (Fin 2) (Fin 2) ℤ) ℤ :=
  matrixTwoIntAlgPreLaw.toCharPolyPreLaw

/-- Underlying monoid `CharPolyPreLaw 3` on `Fin 3 → ℚ` over `ℚ`. -/
@[expose] noncomputable def splitThreeRatCharPolyPreLaw : CharPolyPreLaw 3 (Fin 3 → ℚ) ℚ :=
  splitThreeRatAlgPreLaw.toCharPolyPreLaw

end PaperLib.NumberTheory.GaloisRepresentations.ChenevierCharPoly
