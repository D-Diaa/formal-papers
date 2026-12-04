/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Dimension-4 Symplectic Pseudorepresentations and Subdirect Hecke Gluing

Algebraic theory of dimension-4 symplectic pseudorepresentations over commutative rings, their
palindromic degree-4 characteristic polynomials, functoriality, realizations from paired characters
and $\mathrm{GSp}_4$-representations, Taylor's subdirect congruence gluing, and Newton–Girard and
Vandermonde rigidity, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `SymplecticPseudorep`, `IsSymplecticPseudorep`, `SymplecticPseudorep.charPoly`: dimension-4
  symplectic pseudorepresentation datum `(tr, quad, sim)`, validity predicate, and monic reciprocal
  characteristic polynomial $X^4 - T(g) X^3 + E_2(g) X^2 - \nu(g) T(g) X + \nu(g)^2 \in R[X]$.
* `SymplecticPseudorep.map`, `ofPairedCharacters`, `symplecticForm4`, `IsSymplecticSimilitude4`,
  `ofGSp4Rep`: base-change functoriality, semisimple 4-character sums, canonical alternating matrix
  $J_4$, symplectic similitude matrices, and induced $\mathrm{GSp}_4(R)$ pseudorepresentations.

## Main results

* `SymplecticPseudorep.coeff_charPoly_symplectic_duality`,
  `SymplecticPseudorep.reflect_comp_charPoly`,
  `SymplecticPseudorep.pow_four_mul_eval_charPoly_sim_mul_inv`,
  `IsSymplecticPseudorep.charPoly_one`, `IsSymplecticPseudorep.charPoly_inv`: palindromic
  self-duality, $(X - 1)^4$ at $1$, and contragredient reversal.
* `isSymplecticPseudorep_ofPairedCharacters`, `charPoly_ofPairedCharacters`,
  `IsSymplecticSimilitude4.det_eq_sq`, `IsSymplecticSimilitude4.inv_eq`,
  `IsSymplecticSimilitude4.charpoly_coeff_one`, `isSymplecticPseudorep_ofGSp4Rep`,
  `charPoly_ofGSp4Rep`: paired-character and $\mathrm{GSp}_4(R)$ constructions matching `charpoly`.
* `existsUnique_subdirect_symplecticPseudorep`, `charPoly_map_quotient_eq_of_congr`,
  `coeff_charPoly_sub_mem_ideal_of_congr`: Taylor's subdirect symplectic gluing and congruences.
* `IsSymplecticPseudorep.newton_girard_powerSums`,
  `IsSymplecticPseudorep.quad_and_sim_mul_tr_eq_of_invertible_two_three`,
  `IsSymplecticPseudorep.eq_of_tr_eq_of_sim_eq`,
  `exists_zmod_two_isSymplecticPseudorep_tr_sim_eq_and_quad_ne`,
  `isUnit_vandermonde_four_of_separated`, `recover_pairedCharacter_of_separated`,
  `pairedCharacters_eq_of_trace_pow_eq_of_separated`: Newton–Girard identities, characteristic-$2$
  counterexample over $\mathbb{Z}/2\mathbb{Z}$, and 4-character Vandermonde inversion.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight* (1991),
  Duke Mathematical Journal 63(2), 281–332, doi:10.1215/S0012-7094-91-06312-X.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups* (2009),
  Astérisque 324, Société Mathématique de France, ISBN 978-2-85629-264-8.
* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings* (2014), LMS Lecture Note Series 414, 221–286,
  doi:10.1017/CBO9781107446335.008, ISBN 978-1-107-69192-6.

## Tags

pseudorepresentation, symplectic group, GSp4, characteristic polynomial, Hecke algebra, Vandermonde
-/

public section

open Matrix Polynomial

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.TaylorPseudorepresentation

/-! ### 1. Symplectic Pseudorepresentations and Palindromic Characteristic Polynomials -/

/-- A dimension-4 symplectic pseudorepresentation datum on a monoid `G` over a commutative ring
`R`, consisting of `tr : G → R`, `quad : G → R`, and `sim : G →* Rˣ`. -/
@[ext]
structure SymplecticPseudorep (G R : Type*) [Monoid G] [CommRing R] where
  /-- Degree-1 linear trace functional $T : G \to R$. -/
  tr : G → R
  /-- Degree-2 exterior trace functional $E_2 : G \to R$. -/
  quad : G → R
  /-- Multiplicative symplectic similitude character $\nu : G \to R^\times$. -/
  sim : G →* Rˣ

/-- Validity predicate for a dimension-4 symplectic pseudorepresentation on a group `G`, encoding
identity normalization `(4, 6)`, central trace symmetry, symplectic contragredient duality on
inverses, and the quadratic and cubic Newton–Girard trace relations. -/
@[expose]
def IsSymplecticPseudorep {G R : Type*} [Group G] [CommRing R]
    (P : SymplecticPseudorep G R) : Prop :=
  P.tr 1 = 4 ∧ P.quad 1 = 6 ∧
    (∀ x y : G, P.tr (x * y) = P.tr (y * x)) ∧
    (∀ x y : G, P.quad (x * y) = P.quad (y * x)) ∧
    (∀ x : G, P.tr x⁻¹ = ((P.sim x⁻¹ : Rˣ) : R) * P.tr x) ∧
    (∀ x : G, P.quad x⁻¹ = ((P.sim x⁻¹ : Rˣ) : R) ^ 2 * P.quad x) ∧
    (∀ x : G, 2 * P.quad x = P.tr x ^ 2 - P.tr (x ^ 2)) ∧
    (∀ x : G, P.tr (x ^ 3) =
      P.tr x ^ 3 - 3 * P.tr x * P.quad x + 3 * ((P.sim x : Rˣ) : R) * P.tr x)

/-- Normalization of the linear trace at the identity: `P.tr 1 = 4`. -/
theorem IsSymplecticPseudorep.tr_one {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) : P.tr 1 = 4 := hP.1

/-- Normalization of the quadratic trace at the identity: `P.quad 1 = 6`. -/
theorem IsSymplecticPseudorep.quad_one {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) : P.quad 1 = 6 := hP.2.1

/-- Central trace symmetry `P.tr (x * y) = P.tr (y * x)`. -/
theorem IsSymplecticPseudorep.tr_mul_comm {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x y : G) :
    P.tr (x * y) = P.tr (y * x) := hP.2.2.1 x y

/-- Central symmetry `P.quad (x * y) = P.quad (y * x)` of the quadratic trace. -/
theorem IsSymplecticPseudorep.quad_mul_comm {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x y : G) :
    P.quad (x * y) = P.quad (y * x) := hP.2.2.2.1 x y

/-- Symplectic contragredient duality for the linear trace on inverses. -/
theorem IsSymplecticPseudorep.tr_inv {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x : G) :
    P.tr x⁻¹ = ((P.sim x⁻¹ : Rˣ) : R) * P.tr x := hP.2.2.2.2.1 x

/-- Symplectic contragredient duality for the quadratic trace on inverses. -/
theorem IsSymplecticPseudorep.quad_inv {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x : G) :
    P.quad x⁻¹ = ((P.sim x⁻¹ : Rˣ) : R) ^ 2 * P.quad x := hP.2.2.2.2.2.1 x

private lemma IsSymplecticPseudorep.two_mul_quad {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x : G) :
    2 * P.quad x = P.tr x ^ 2 - P.tr (x ^ 2) := hP.2.2.2.2.2.2.1 x

private lemma IsSymplecticPseudorep.tr_cube {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (x : G) :
    P.tr (x ^ 3) = P.tr x ^ 3 - 3 * P.tr x * P.quad x + 3 * ((P.sim x : Rˣ) : R) * P.tr x :=
  hP.2.2.2.2.2.2.2 x

/-- Monic degree-4 reciprocal characteristic polynomial
$P_{\mathrm{char}}(g)(X) = X^4 - T(g) X^3 + E_2(g) X^2 - \nu(g) T(g) X + \nu(g)^2 \in R[X]$. -/
@[expose]
noncomputable def SymplecticPseudorep.charPoly {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) : R[X] :=
  X ^ 4 - C (P.tr g) * X ^ 3 + C (P.quad g) * X ^ 2 -
    C (((P.sim g : Rˣ) : R) * P.tr g) * X + C (((P.sim g : Rˣ) : R) ^ 2)

private lemma coeff_quartic_gt_four {R : Type*} [CommRing R] (a4 a3 a2 a1 a0 : R)
    {k : ℕ} (hk : 4 < k) :
    (C a4 * X ^ 4 - C a3 * X ^ 3 + C a2 * X ^ 2 - C a1 * X + C a0).coeff k = 0 := by
  have hk4 : k ≠ 4 := by omega
  have hk3 : k ≠ 3 := by omega
  have hk2 : k ≠ 2 := by omega
  have hk1 : 1 ≠ k := by omega
  have hk0 : k ≠ 0 := by omega
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simp [hk4, hk3, hk2, hk1, hk0]

/-- Leading degree-4 coefficient `[X^4] P.charPoly g = 1`. -/
@[simp]
theorem SymplecticPseudorep.coeff_charPoly_four {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) : (P.charPoly g).coeff 4 = 1 := by
  rw [SymplecticPseudorep.charPoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Cubic coefficient `[X^3] P.charPoly g = -P.tr g`. -/
@[simp]
theorem SymplecticPseudorep.coeff_charPoly_three {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) : (P.charPoly g).coeff 3 = -P.tr g := by
  rw [SymplecticPseudorep.charPoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Quadratic coefficient `[X^2] P.charPoly g = P.quad g`. -/
@[simp]
theorem SymplecticPseudorep.coeff_charPoly_two {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) : (P.charPoly g).coeff 2 = P.quad g := by
  rw [SymplecticPseudorep.charPoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Linear coefficient `[X^1] P.charPoly g = -(sim g * P.tr g)`. -/
@[simp]
theorem SymplecticPseudorep.coeff_charPoly_one {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) :
    (P.charPoly g).coeff 1 = -(((P.sim g : Rˣ) : R) * P.tr g) := by
  rw [SymplecticPseudorep.charPoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Constant coefficient `[X^0] P.charPoly g = (sim g)^2`. -/
@[simp]
theorem SymplecticPseudorep.coeff_charPoly_zero {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) :
    (P.charPoly g).coeff 0 = ((P.sim g : Rˣ) : R) ^ 2 := by
  rw [SymplecticPseudorep.charPoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

private lemma coeff_charPoly_of_gt_four {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) {k : ℕ} (hk : 4 < k) :
    (P.charPoly g).coeff k = 0 := by
  have heq : P.charPoly g = C 1 * X ^ 4 - C (P.tr g) * X ^ 3 + C (P.quad g) * X ^ 2 -
      C (((P.sim g : Rˣ) : R) * P.tr g) * X + C (((P.sim g : Rˣ) : R) ^ 2) := by
    simp [SymplecticPseudorep.charPoly]
  rw [heq]; exact coeff_quartic_gt_four _ _ _ _ _ hk

/-- Over a nontrivial commutative ring, `P.charPoly g` has exact `natDegree` `4`. -/
@[simp]
theorem SymplecticPseudorep.natDegree_charPoly {G R : Type*} [Monoid G] [CommRing R] [Nontrivial R]
    (P : SymplecticPseudorep G R) (g : G) : (P.charPoly g).natDegree = 4 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
    coeff_charPoly_of_gt_four P g hk) (le_natDegree_of_ne_zero ?_)
  rw [P.coeff_charPoly_four]; exact one_ne_zero

/-- For every `g : G`, `P.charPoly g` is a monic polynomial. -/
theorem SymplecticPseudorep.monic_charPoly {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) : (P.charPoly g).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, P.natDegree_charPoly, P.coeff_charPoly_four]

/-- Coefficientwise palindromic symplectic self-duality:
$\nu(g)^k [X^k] P_{\mathrm{char}}(g) = \nu(g)^2 [X^{4-k}] P_{\mathrm{char}}(g)$
for $0 \le k \le 4$. -/
theorem SymplecticPseudorep.coeff_charPoly_symplectic_duality {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) {k : ℕ} (hk : k ≤ 4) :
    ((P.sim g : Rˣ) : R) ^ k * (P.charPoly g).coeff k =
      ((P.sim g : Rˣ) : R) ^ 2 * (P.charPoly g).coeff (4 - k) := by
  interval_cases k <;> simp <;> ring

/-- Division-free polynomial palindromic self-duality in $R[X]$:
$X^4 P_{\mathrm{char}}(g)(\nu(g) X^{-1}) = \nu(g)^2 P_{\mathrm{char}}(g)(X)$, formulated via
`Polynomial.reflect 4` after scaling $X \mapsto \nu(g) X$. -/
theorem SymplecticPseudorep.reflect_comp_charPoly {G R : Type*} [Monoid G] [CommRing R]
    (P : SymplecticPseudorep G R) (g : G) :
    ((P.charPoly g).comp (C ((P.sim g : Rˣ) : R) * X)).reflect 4 =
      C (((P.sim g : Rˣ) : R) ^ 2) * P.charPoly g := by
  set ν : R := ((P.sim g : Rˣ) : R)
  set Q : R[X] := C (ν ^ 4) * X ^ 4 - C (ν ^ 3 * P.tr g) * X ^ 3 +
    C (ν ^ 2 * P.quad g) * X ^ 2 - C (ν ^ 2 * P.tr g) * X + C (ν ^ 2)
  have hcomp : (P.charPoly g).comp (C ν * X) = Q := by
    simp only [SymplecticPseudorep.charPoly, Q, sub_comp, add_comp, mul_comp, pow_comp, X_comp,
      C_comp, map_pow, map_mul, ν]; ring
  rw [hcomp]; ext k
  rcases le_or_gt k 4 with hk | hk
  · interval_cases k
    · rw [coeff_reflect, Polynomial.revAt_le (by norm_num : 0 ≤ 4), Nat.sub_zero,
        coeff_C_mul, P.coeff_charPoly_zero]
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, ν]
      norm_num; ring
    · rw [coeff_reflect, Polynomial.revAt_le (by norm_num : 1 ≤ 4), show 4 - 1 = 3 from rfl,
        coeff_C_mul, P.coeff_charPoly_one]
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, ν]
      norm_num; ring
    · rw [coeff_reflect, Polynomial.revAt_le (by norm_num : 2 ≤ 4), show 4 - 2 = 2 from rfl,
        coeff_C_mul, P.coeff_charPoly_two]
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    · rw [coeff_reflect, Polynomial.revAt_le (by norm_num : 3 ≤ 4), show 4 - 3 = 1 from rfl,
        coeff_C_mul, P.coeff_charPoly_three]
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    · rw [coeff_reflect, Polynomial.revAt_le (by norm_num : 4 ≤ 4), Nat.sub_self,
        coeff_C_mul, P.coeff_charPoly_four, mul_one]
      simp only [Q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  · rw [coeff_C_mul, coeff_charPoly_of_gt_four P g hk, mul_zero]
    have hdeg : Q.natDegree ≤ 4 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun m hm => coeff_quartic_gt_four _ _ _ _ _ hm
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_reflect_le.trans (max_le le_rfl hdeg)).trans_lt hk)

/-- Pointwise evaluation self-duality on units $x \in R^\times$:
$x^4 P_{\mathrm{char}}(g)(\nu(g) x^{-1}) = \nu(g)^2 P_{\mathrm{char}}(g)(x)$. -/
theorem SymplecticPseudorep.pow_four_mul_eval_charPoly_sim_mul_inv {G R : Type*}
    [Monoid G] [CommRing R] (P : SymplecticPseudorep G R) (g : G) (x : Rˣ) :
    (x : R) ^ 4 * (P.charPoly g).eval (((P.sim g * x⁻¹ : Rˣ) : R)) =
      ((P.sim g : Rˣ) : R) ^ 2 * (P.charPoly g).eval (x : R) := by
  set s : R := ((P.sim g : Rˣ) : R); set u : R := (x : R); set v : R := ((x⁻¹ : Rˣ) : R)
  have huv : u * v = 1 := by exact_mod_cast Units.mul_inv x
  simp only [SymplecticPseudorep.charPoly, Units.val_mul, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C]
  change u ^ 4 * ((s * v) ^ 4 - P.tr g * (s * v) ^ 3 + P.quad g * (s * v) ^ 2 -
      s * P.tr g * (s * v) + s ^ 2) =
    s ^ 2 * (u ^ 4 - P.tr g * u ^ 3 + P.quad g * u ^ 2 - s * P.tr g * u + s ^ 2)
  calc
    u ^ 4 * ((s * v) ^ 4 - P.tr g * (s * v) ^ 3 + P.quad g * (s * v) ^ 2 -
        s * P.tr g * (s * v) + s ^ 2)
      = s ^ 4 * (u * v) ^ 4 - P.tr g * s ^ 3 * u * (u * v) ^ 3 +
          P.quad g * s ^ 2 * u ^ 2 * (u * v) ^ 2 - s ^ 2 * P.tr g * u ^ 3 * (u * v) +
          s ^ 2 * u ^ 4 := by ring
    _ = s ^ 2 * (u ^ 4 - P.tr g * u ^ 3 + P.quad g * u ^ 2 - s * P.tr g * u + s ^ 2) := by
      rw [huv]; ring

/-- At `1 : G`, the characteristic polynomial of a valid symplectic pseudorepresentation equals
`(X - 1) ^ 4`. -/
theorem IsSymplecticPseudorep.charPoly_one {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) : P.charPoly 1 = (X - 1) ^ 4 := by
  simp only [SymplecticPseudorep.charPoly, hP.tr_one, hP.quad_one, map_one, Units.val_one,
    one_mul, one_pow, map_ofNat]; ring

/-- Contragredient reversal formula for `P.charPoly (g⁻¹)` in terms of `reflect 4`:
$P_{\mathrm{char}}(g^{-1})(X) = \nu(g^{-1})^2 X^4 P_{\mathrm{char}}(g)(X^{-1})$. -/
theorem IsSymplecticPseudorep.charPoly_inv {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (g : G) :
    P.charPoly g⁻¹ = C (((P.sim g⁻¹ : Rˣ) : R) ^ 2) * (P.charPoly g).reflect 4 := by
  have hsim : ((P.sim g⁻¹ : Rˣ) : R) * ((P.sim g : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  ext k
  rcases le_or_gt k 4 with hk | hk
  · interval_cases k
    · rw [P.coeff_charPoly_zero, coeff_C_mul, coeff_reflect,
        Polynomial.revAt_le (by norm_num : 0 ≤ 4), Nat.sub_zero, P.coeff_charPoly_four, mul_one]
    · rw [P.coeff_charPoly_one, hP.tr_inv, coeff_C_mul, coeff_reflect,
        Polynomial.revAt_le (by norm_num : 1 ≤ 4), show 4 - 1 = 3 from rfl,
        P.coeff_charPoly_three]; ring
    · rw [P.coeff_charPoly_two, hP.quad_inv, coeff_C_mul, coeff_reflect,
        Polynomial.revAt_le (by norm_num : 2 ≤ 4), show 4 - 2 = 2 from rfl, P.coeff_charPoly_two]
    · rw [P.coeff_charPoly_three, hP.tr_inv, coeff_C_mul, coeff_reflect,
        Polynomial.revAt_le (by norm_num : 3 ≤ 4), show 4 - 3 = 1 from rfl, P.coeff_charPoly_one]
      calc
        -(((P.sim g⁻¹ : Rˣ) : R) * P.tr g)
          = -(((P.sim g⁻¹ : Rˣ) : R) *
              (((P.sim g⁻¹ : Rˣ) : R) * ((P.sim g : Rˣ) : R)) * P.tr g) := by rw [hsim, mul_one]
        _ = ((P.sim g⁻¹ : Rˣ) : R) ^ 2 * -(((P.sim g : Rˣ) : R) * P.tr g) := by ring
    · rw [P.coeff_charPoly_four, coeff_C_mul, coeff_reflect,
        Polynomial.revAt_le (by norm_num : 4 ≤ 4), Nat.sub_self, P.coeff_charPoly_zero]
      calc
        (1 : R) = (((P.sim g⁻¹ : Rˣ) : R) * ((P.sim g : Rˣ) : R)) ^ 2 := by rw [hsim, one_pow]
        _ = ((P.sim g⁻¹ : Rˣ) : R) ^ 2 * ((P.sim g : Rˣ) : R) ^ 2 := by ring
  · rw [coeff_charPoly_of_gt_four P g⁻¹ hk, coeff_C_mul]
    have hdeg : (P.charPoly g).natDegree ≤ 4 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun m hm => coeff_charPoly_of_gt_four P g hm
    rw [coeff_eq_zero_of_natDegree_lt
      ((natDegree_reflect_le.trans (max_le le_rfl hdeg)).trans_lt hk), mul_zero]

/-! ### 2. Functoriality, 4-Character Sums, and Symplectic Matrix Representations -/

/-- Base-change pushforward of a `SymplecticPseudorep` along a ring homomorphism `f : R →+* S`. -/
@[expose]
def SymplecticPseudorep.map {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (f : R →+* S) (P : SymplecticPseudorep G R) : SymplecticPseudorep G S where
  tr g := f (P.tr g)
  quad g := f (P.quad g)
  sim := (Units.map (f : R →* S)).comp P.sim

/-- Linear trace of `P.map f`. -/
@[simp]
theorem SymplecticPseudorep.map_tr {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (f : R →+* S) (P : SymplecticPseudorep G R) (g : G) : (P.map f).tr g = f (P.tr g) := rfl

/-- Quadratic trace of `P.map f`. -/
@[simp]
theorem SymplecticPseudorep.map_quad {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (f : R →+* S) (P : SymplecticPseudorep G R) (g : G) : (P.map f).quad g = f (P.quad g) := rfl

/-- Similitude evaluation of `P.map f` in `S`. -/
@[simp]
theorem SymplecticPseudorep.coe_map_sim {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (f : R →+* S) (P : SymplecticPseudorep G R) (g : G) :
    (((P.map f).sim g : Sˣ) : S) = f ((P.sim g : Rˣ) : R) := rfl

/-- Functoriality of `charPoly` under `SymplecticPseudorep.map`. -/
@[simp]
theorem SymplecticPseudorep.charPoly_map {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (f : R →+* S) (P : SymplecticPseudorep G R) (g : G) :
    (P.map f).charPoly g = (P.charPoly g).map f := by
  simp [SymplecticPseudorep.charPoly, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow]

/-- Ring homomorphisms preserve `IsSymplecticPseudorep`. -/
theorem IsSymplecticPseudorep.map {G R S : Type*} [Group G] [CommRing R] [CommRing S]
    (f : R →+* S) {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) :
    IsSymplecticPseudorep (P.map f) := by
  refine ⟨by rw [SymplecticPseudorep.map_tr, hP.tr_one, map_ofNat],
    by rw [SymplecticPseudorep.map_quad, hP.quad_one, map_ofNat],
    fun x y => by simp [hP.tr_mul_comm x y], fun x y => by simp [hP.quad_mul_comm x y], ?_, ?_,
    fun x => by simpa [map_mul, map_sub, map_pow, map_ofNat] using congrArg f (hP.two_mul_quad x),
    fun x => by
      simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg f (hP.tr_cube x)⟩
  · intro x
    rw [SymplecticPseudorep.map_tr, hP.tr_inv x, map_mul, SymplecticPseudorep.coe_map_sim,
      SymplecticPseudorep.map_tr]
  · intro x
    rw [SymplecticPseudorep.map_quad, hP.quad_inv x, map_mul, map_pow,
      SymplecticPseudorep.coe_map_sim, SymplecticPseudorep.map_quad]

/-- Semisimple split `SymplecticPseudorep` attached to four characters `χ₀, χ₁, χ₂, χ₃ : G →* Rˣ`
and similitude character `ν : G →* Rˣ`. -/
@[expose]
def ofPairedCharacters {G R : Type*} [Monoid G] [CommRing R]
    (χ₀ χ₁ χ₂ χ₃ ν : G →* Rˣ) : SymplecticPseudorep G R where
  tr g := ((χ₀ g : Rˣ) : R) + ((χ₁ g : Rˣ) : R) + ((χ₂ g : Rˣ) : R) + ((χ₃ g : Rˣ) : R)
  quad g :=
    ((χ₀ g : Rˣ) : R) * ((χ₁ g : Rˣ) : R) + ((χ₀ g : Rˣ) : R) * ((χ₂ g : Rˣ) : R) +
      ((χ₀ g : Rˣ) : R) * ((χ₃ g : Rˣ) : R) + ((χ₁ g : Rˣ) : R) * ((χ₂ g : Rˣ) : R) +
      ((χ₁ g : Rˣ) : R) * ((χ₃ g : Rˣ) : R) + ((χ₂ g : Rˣ) : R) * ((χ₃ g : Rˣ) : R)
  sim := ν

private lemma paired_char_inv_left {G R : Type*} [Group G] [CommRing R]
    (α β ν : G →* Rˣ) (hαβ : ∀ g : G, α g * β g = ν g) (x : G) :
    ((α x⁻¹ : Rˣ) : R) = ((ν x⁻¹ : Rˣ) : R) * ((β x : Rˣ) : R) := by
  have hmul : α x⁻¹ * ν x = β x := by
    rw [← hαβ x, map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  have heq : α x⁻¹ = ν x⁻¹ * β x := by
    calc α x⁻¹ = α x⁻¹ * (ν x * (ν x)⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = (α x⁻¹ * ν x) * ν x⁻¹ := by rw [← map_inv, mul_assoc]
      _ = ν x⁻¹ * β x := by rw [hmul, mul_comm]
  exact_mod_cast congrArg Units.val heq

/-- Whenever `χ₀ * χ₃ = ν` and `χ₁ * χ₂ = ν` pointwise, `ofPairedCharacters χ₀ χ₁ χ₂ χ₃ ν`
is a valid dimension-4 symplectic pseudorepresentation. -/
theorem isSymplecticPseudorep_ofPairedCharacters {G R : Type*} [Group G] [CommRing R]
    (χ₀ χ₁ χ₂ χ₃ ν : G →* Rˣ)
    (h03 : ∀ g : G, χ₀ g * χ₃ g = ν g) (h12 : ∀ g : G, χ₁ g * χ₂ g = ν g) :
    IsSymplecticPseudorep (ofPairedCharacters χ₀ χ₁ χ₂ χ₃ ν) := by
  have h0inv := paired_char_inv_left χ₀ χ₃ ν h03
  have h3inv := paired_char_inv_left χ₃ χ₀ ν (fun g => by rw [mul_comm, h03 g])
  have h1inv := paired_char_inv_left χ₁ χ₂ ν h12
  have h2inv := paired_char_inv_left χ₂ χ₁ ν (fun g => by rw [mul_comm, h12 g])
  refine ⟨by simp [ofPairedCharacters]; ring, by simp [ofPairedCharacters]; ring,
    fun x y => by simp only [ofPairedCharacters, map_mul, Units.val_mul]; ring,
    fun x y => by simp only [ofPairedCharacters, map_mul, Units.val_mul]; ring,
    fun x => by simp only [ofPairedCharacters, h0inv x, h1inv x, h2inv x, h3inv x]; ring,
    fun x => by simp only [ofPairedCharacters, h0inv x, h1inv x, h2inv x, h3inv x]; ring,
    fun x => by simp only [ofPairedCharacters, map_pow, Units.val_pow_eq_pow_val]; ring, ?_⟩
  intro x
  set a0 : R := ((χ₀ x : Rˣ) : R); set a1 : R := ((χ₁ x : Rˣ) : R)
  set a2 : R := ((χ₂ x : Rˣ) : R); set a3 : R := ((χ₃ x : Rˣ) : R); set s : R := ((ν x : Rˣ) : R)
  have h03R : a0 * a3 = s := by simpa [a0, a3, s] using congrArg Units.val (h03 x)
  have h12R : a1 * a2 = s := by simpa [a1, a2, s] using congrArg Units.val (h12 x)
  simp only [ofPairedCharacters, map_pow, Units.val_pow_eq_pow_val]
  change a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + a3 ^ 3 = (a0 + a1 + a2 + a3) ^ 3 -
    3 * (a0 + a1 + a2 + a3) * (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3) +
    3 * s * (a0 + a1 + a2 + a3)
  calc
    a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + a3 ^ 3
      = (a0 + a1 + a2 + a3) ^ 3 -
          3 * (a0 + a1 + a2 + a3) * (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3) +
          3 * ((a0 * a3) * (a1 + a2) + (a1 * a2) * (a0 + a3)) := by ring
    _ = _ := by rw [h03R, h12R]; ring

/-- For four characters paired by `χ₀ * χ₃ = χ₁ * χ₂ = ν`, the characteristic polynomial splits as
`∏ j : Fin 4, (X - C (χ_j g))`. -/
theorem charPoly_ofPairedCharacters {G R : Type*} [Monoid G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) (ν : G →* Rˣ)
    (h03 : ∀ g : G, χ 0 g * χ 3 g = ν g) (h12 : ∀ g : G, χ 1 g * χ 2 g = ν g) (g : G) :
    (ofPairedCharacters (χ 0) (χ 1) (χ 2) (χ 3) ν).charPoly g =
      ∏ j : Fin 4, (X - C ((χ j g : Rˣ) : R)) := by
  set a0 : R := ((χ 0 g : Rˣ) : R); set a1 : R := ((χ 1 g : Rˣ) : R)
  set a2 : R := ((χ 2 g : Rˣ) : R); set a3 : R := ((χ 3 g : Rˣ) : R); set s : R := ((ν g : Rˣ) : R)
  have h03R : a0 * a3 = s := by simpa [a0, a3, s] using congrArg Units.val (h03 g)
  have h12R : a1 * a2 = s := by simpa [a1, a2, s] using congrArg Units.val (h12 g)
  have he3 : s * (a0 + a1 + a2 + a3) =
      a0 * a1 * a2 + a0 * a1 * a3 + a0 * a2 * a3 + a1 * a2 * a3 := by
    calc s * (a0 + a1 + a2 + a3) = (a1 * a2) * (a0 + a3) + (a0 * a3) * (a1 + a2) := by
          rw [h03R, h12R]; ring
      _ = _ := by ring
  have he4 : s ^ 2 = a0 * a1 * a2 * a3 := by
    calc s ^ 2 = (a0 * a3) * (a1 * a2) := by rw [h03R, h12R]; ring
      _ = _ := by ring
  rw [Fin.prod_univ_four]
  simp only [SymplecticPseudorep.charPoly, ofPairedCharacters]
  change X ^ 4 - C (a0 + a1 + a2 + a3) * X ^ 3 +
      C (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3) * X ^ 2 -
      C (s * (a0 + a1 + a2 + a3)) * X + C (s ^ 2) =
    (X - C a0) * (X - C a1) * (X - C a2) * (X - C a3)
  rw [he3, he4]; simp only [map_add, map_mul]; ring

/-- Canonical $4 \times 4$ alternating symplectic form matrix $J_4$. -/
@[expose]
def symplecticForm4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

private lemma det_fin_four_explicit {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.coe_ofNat_eq_mod, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hs00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have hs01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have hs02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have hs10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have hs20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have hs21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have hs22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have hs30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have hs31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have hs32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp only [h2, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32]; ring

private lemma symplecticForm4_sq (R : Type*) [CommRing R] :
    symplecticForm4 R * symplecticForm4 R = -1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [symplecticForm4]

/-- The standard $4 \times 4$ symplectic form $J_4$ has unit determinant $\det(J_4) = 1$. -/
@[simp]
theorem det_symplecticForm4 (R : Type*) [CommRing R] : (symplecticForm4 R).det = 1 := by
  rw [det_fin_four_explicit]
  have h00 : symplecticForm4 R 0 0 = 0 := rfl; have h01 : symplecticForm4 R 0 1 = 0 := rfl
  have h02 : symplecticForm4 R 0 2 = 1 := rfl; have h03 : symplecticForm4 R 0 3 = 0 := rfl
  have h10 : symplecticForm4 R 1 0 = 0 := rfl; have h11 : symplecticForm4 R 1 1 = 0 := rfl
  have h13 : symplecticForm4 R 1 3 = 1 := rfl; have h20 : symplecticForm4 R 2 0 = -1 := rfl
  have h21 : symplecticForm4 R 2 1 = 0 := rfl; have h30 : symplecticForm4 R 3 0 = 0 := rfl
  have h31 : symplecticForm4 R 3 1 = -1 := rfl
  simp only [h00, h01, h02, h03, h10, h11, h13, h20, h21, h30, h31]; ring

/-- Predicate that a $4 \times 4$ matrix `M` over `R` preserves `symplecticForm4 R` up to a unit
similitude factor `ν : Rˣ`: $M^{\mathsf{T}} J_4 M = \nu J_4$. -/
@[expose]
def IsSymplecticSimilitude4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) : Prop :=
  Mᵀ * symplecticForm4 R * M = (ν : R) • symplecticForm4 R

private lemma pfaffian_det_symplecticForm4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    -((Mᵀ * symplecticForm4 R * M) 0 1 * (Mᵀ * symplecticForm4 R * M) 2 3 -
      (Mᵀ * symplecticForm4 R * M) 0 2 * (Mᵀ * symplecticForm4 R * M) 1 3 +
      (Mᵀ * symplecticForm4 R * M) 0 3 * (Mᵀ * symplecticForm4 R * M) 1 2) = M.det := by
  have h00 : symplecticForm4 R 0 0 = 0 := rfl; have h01 : symplecticForm4 R 0 1 = 0 := rfl
  have h02 : symplecticForm4 R 0 2 = 1 := rfl; have h03 : symplecticForm4 R 0 3 = 0 := rfl
  have h10 : symplecticForm4 R 1 0 = 0 := rfl; have h11 : symplecticForm4 R 1 1 = 0 := rfl
  have h12 : symplecticForm4 R 1 2 = 0 := rfl; have h13 : symplecticForm4 R 1 3 = 1 := rfl
  have h20 : symplecticForm4 R 2 0 = -1 := rfl; have h21 : symplecticForm4 R 2 1 = 0 := rfl
  have h22 : symplecticForm4 R 2 2 = 0 := rfl; have h23 : symplecticForm4 R 2 3 = 0 := rfl
  have h30 : symplecticForm4 R 3 0 = 0 := rfl; have h31 : symplecticForm4 R 3 1 = -1 := rfl
  have h32 : symplecticForm4 R 3 2 = 0 := rfl; have h33 : symplecticForm4 R 3 3 = 0 := rfl
  have hB : ∀ i j : Fin 4, (Mᵀ * symplecticForm4 R * M) i j =
      M 0 i * M 2 j + M 1 i * M 3 j - M 2 i * M 0 j - M 3 i * M 1 j := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]; ring
  rw [hB 0 1, hB 2 3, hB 0 2, hB 1 3, hB 0 3, hB 1 2, det_fin_four_explicit]; ring

private lemma charpoly_fin_four_newton_girard {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    2 * M.charpoly.coeff 2 = M.trace ^ 2 - (M ^ 2).trace ∧
    (M ^ 3).trace = M.trace ^ 3 - 3 * M.trace * M.charpoly.coeff 2 - 3 * M.charpoly.coeff 1 := by
  set t1 : R := M 0 0 + M 1 1 + M 2 2 + M 3 3
  set c2 : R := M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 0 0 * M 3 3 + M 1 1 * M 2 2 + M 1 1 * M 3 3 +
    M 2 2 * M 3 3 - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 0 3 * M 3 0 - M 1 2 * M 2 1 -
    M 1 3 * M 3 1 - M 2 3 * M 3 2
  set c1 : R := -(M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 1 * M 3 3 + M 0 0 * M 2 2 * M 3 3 +
    M 1 1 * M 2 2 * M 3 3) + M 0 0 * (M 1 2 * M 2 1 + M 1 3 * M 3 1 + M 2 3 * M 3 2) +
    M 1 1 * (M 0 2 * M 2 0 + M 0 3 * M 3 0 + M 2 3 * M 3 2) +
    M 2 2 * (M 0 1 * M 1 0 + M 0 3 * M 3 0 + M 1 3 * M 3 1) +
    M 3 3 * (M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 1 2 * M 2 1) -
    (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0 + M 0 1 * M 1 3 * M 3 0 +
      M 0 3 * M 3 1 * M 1 0 + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 3 2 * M 2 0 +
      M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 3 2 * M 2 1)
  set c0 : R := M.det
  have hP4 : M.charpoly = X ^ 4 - C t1 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
    change (charmatrix M).det = _
    rw [det_fin_four_explicit (charmatrix M), show c0 = M.det from rfl, det_fin_four_explicit M,
      charmatrix_apply_eq M 0, charmatrix_apply_eq M 1, charmatrix_apply_eq M 2,
      charmatrix_apply_eq M 3, charmatrix_apply_ne M 0 1 (by omega),
      charmatrix_apply_ne M 0 2 (by omega), charmatrix_apply_ne M 0 3 (by omega),
      charmatrix_apply_ne M 1 0 (by omega), charmatrix_apply_ne M 1 2 (by omega),
      charmatrix_apply_ne M 1 3 (by omega), charmatrix_apply_ne M 2 0 (by omega),
      charmatrix_apply_ne M 2 1 (by omega), charmatrix_apply_ne M 2 3 (by omega),
      charmatrix_apply_ne M 3 0 (by omega), charmatrix_apply_ne M 3 1 (by omega),
      charmatrix_apply_ne M 3 2 (by omega)]
    simp only [t1, c2, c1, map_add, map_sub, map_mul, map_neg]; ring
  have hc2 : M.charpoly.coeff 2 = c2 := by rw [hP4]; simp [coeff_X_pow, coeff_C_mul]
  have hc1 : M.charpoly.coeff 1 = c1 := by rw [hP4]; simp [coeff_X_pow, coeff_C_mul]
  have htr : M.trace = t1 := by simp [Matrix.trace, Fin.sum_univ_four, t1]
  have htr2 : (M ^ 2).trace = ∑ i : Fin 4, ∑ j : Fin 4, M i j * M j i := by
    simp [sq, Matrix.trace, Matrix.mul_apply]
  have htr3 : (M ^ 3).trace = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, M i j * M j k * M k i := by
    simp [pow_succ, pow_zero, Matrix.trace, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [hc2, hc1, htr, htr2, htr3]; simp only [Fin.sum_univ_four, t1, c2, c1]
  constructor <;> ring

/-- Every $4 \times 4$ symplectic similitude matrix `M` with multiplier `ν` satisfies
$\det M = \nu^2$ (hence $[X^0]\,\mathrm{charpoly}(M) = \nu^2$). -/
theorem IsSymplecticSimilitude4.det_eq_sq {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) :
    M.det = (ν : R) ^ 2 := by
  rw [← pfaffian_det_symplecticForm4 M, hM]
  have h01 : symplecticForm4 R 0 1 = 0 := rfl; have h02 : symplecticForm4 R 0 2 = 1 := rfl
  have h13 : symplecticForm4 R 1 3 = 1 := rfl; have h03 : symplecticForm4 R 0 3 = 0 := rfl
  simp only [Matrix.smul_apply, smul_eq_mul, h01, h02, h13, h03]; ring

/-- Explicit symplectic inverse formula $M^{-1} = -\nu^{-1} J_4 M^{\mathsf{T}} J_4$. -/
theorem IsSymplecticSimilitude4.inv_eq {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) :
    M⁻¹ = ((ν⁻¹ : Rˣ) : R) • (-symplecticForm4 R * Mᵀ * symplecticForm4 R) := by
  refine Matrix.inv_eq_left_inv ?_
  have hν : ((ν⁻¹ : Rˣ) : R) * (ν : R) = 1 := by exact_mod_cast Units.inv_mul ν
  calc
    (((ν⁻¹ : Rˣ) : R) • (-symplecticForm4 R * Mᵀ * symplecticForm4 R)) * M
      = ((ν⁻¹ : Rˣ) : R) • (-symplecticForm4 R * (Mᵀ * symplecticForm4 R * M)) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((ν⁻¹ : Rˣ) : R) • (-symplecticForm4 R * ((ν : R) • symplecticForm4 R)) := by rw [hM]
    _ = (((ν⁻¹ : Rˣ) : R) * (ν : R)) • (-(symplecticForm4 R * symplecticForm4 R)) := by
        rw [Matrix.mul_smul, smul_smul, neg_mul]
    _ = 1 := by rw [hν, symplecticForm4_sq, neg_neg, one_smul]

private lemma IsSymplecticSimilitude4.isUnit_matrix {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, hM.det_eq_sq]; exact ν.isUnit.pow 2

private lemma IsSymplecticSimilitude4.trace_inv {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) :
    (M⁻¹).trace = ((ν⁻¹ : Rˣ) : R) * M.trace := by
  rw [hM.inv_eq, Matrix.trace_smul, smul_eq_mul]; congr 1
  calc (-symplecticForm4 R * Mᵀ * symplecticForm4 R).trace
      = (symplecticForm4 R * (-symplecticForm4 R * Mᵀ)).trace :=
        Matrix.trace_mul_comm (-symplecticForm4 R * Mᵀ) (symplecticForm4 R)
    _ = (-(symplecticForm4 R * symplecticForm4 R) * Mᵀ).trace := by rw [← Matrix.mul_assoc, mul_neg]
    _ = M.trace := by rw [symplecticForm4_sq, neg_neg, Matrix.one_mul, Matrix.trace_transpose]

private lemma IsSymplecticSimilitude4.charpoly_inv_eq {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) :
    (M⁻¹).charpoly = C (((ν⁻¹ : Rˣ) : R) ^ 2) * M.charpoly.reverse := by
  rw [Matrix.charpoly_inv M hM.isUnit_matrix, ← M.reverse_charpoly]
  have hdet_u : M.det = ((ν ^ 2 : Rˣ) : R) := by simpa [Units.val_pow_eq_pow_val] using hM.det_eq_sq
  have hdet : Ring.inverse M.det = ((ν⁻¹ : Rˣ) : R) ^ 2 := by
    rw [hdet_u, Ring.inverse_unit, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [Fintype.card_fin, hdet]; ring

/-- Symplectic self-duality relation $a_3 = \nu a_1$ on `[X^1] M.charpoly = -(ν * M.trace)`. -/
theorem IsSymplecticSimilitude4.charpoly_coeff_one {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} {ν : Rˣ} (hM : IsSymplecticSimilitude4 M ν) :
    M.charpoly.coeff 1 = -((ν : R) * M.trace) := by
  nontriviality R
  have hc3 := congrArg (fun p : R[X] => p.coeff 3) hM.charpoly_inv_eq
  have hlhs : (M⁻¹).charpoly.coeff 3 = -(((ν⁻¹ : Rˣ) : R) * M.trace) := by
    have ht := Matrix.trace_eq_neg_charpoly_coeff M⁻¹
    simp only [Fintype.card_fin, show (4 - 1 : ℕ) = 3 from rfl, hM.trace_inv] at ht
    calc (M⁻¹).charpoly.coeff 3 = - -(M⁻¹).charpoly.coeff 3 := (neg_neg _).symm
      _ = -(((ν⁻¹ : Rˣ) : R) * M.trace) := by rw [← ht]
  have hrhs : (C (((ν⁻¹ : Rˣ) : R) ^ 2) * M.charpoly.reverse).coeff 3 =
      ((ν⁻¹ : Rˣ) : R) ^ 2 * M.charpoly.coeff 1 := by
    rw [coeff_C_mul, Polynomial.coeff_reverse]; simp [Matrix.charpoly_natDegree_eq_dim]
  rw [hlhs, hrhs] at hc3
  have hν : (ν : R) * ((ν⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast Units.mul_inv ν
  calc M.charpoly.coeff 1 = ((ν : R) * ((ν⁻¹ : Rˣ) : R)) ^ 2 * M.charpoly.coeff 1 := by
        rw [hν, one_pow, one_mul]
    _ = (ν : R) ^ 2 * (((ν⁻¹ : Rˣ) : R) ^ 2 * M.charpoly.coeff 1) := by ring
    _ = -(ν : R) * ((ν : R) * ((ν⁻¹ : Rˣ) : R)) * M.trace := by rw [← hc3]; ring
    _ = -((ν : R) * M.trace) := by rw [hν]; ring

/-- Symplectic pseudorepresentation canonically attached to `ρ : G →* GL (Fin 4) R` and `ν`. -/
@[expose]
noncomputable def ofGSp4Rep {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ) : SymplecticPseudorep G R where
  tr g := ((ρ g : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R).trace
  quad g :=
    ((ρ g : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R).charpoly.coeff 2
  sim := ν

/-- Every representation `ρ : G →* GL (Fin 4) R` preserving `symplecticForm4 R` with similitude `ν`
canonically induces a valid `SymplecticPseudorep G R`. -/
theorem isSymplecticPseudorep_ofGSp4Rep {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ)
    (hρ : ∀ g : G, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) R) (ν g)) :
    IsSymplecticPseudorep (ofGSp4Rep ρ ν) := by
  have hinv_mat : ∀ x : G,
      ((ρ x⁻¹ : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
        ((ρ x : Matrix.GeneralLinearGroup (Fin 4) R) : Matrix (Fin 4) (Fin 4) R)⁻¹ := fun x =>
    (Matrix.inv_eq_left_inv (congrArg Units.val
      (show ρ x⁻¹ * ρ x = 1 by rw [← map_mul, inv_mul_cancel, map_one]))).symm
  refine ⟨by simp [ofGSp4Rep], ?_,
    fun x y => by simp only [ofGSp4Rep, map_mul, Units.val_mul]; exact Matrix.trace_mul_comm _ _,
    fun x y => by simp only [ofGSp4Rep, map_mul, Units.val_mul, Matrix.charpoly_mul_comm],
    fun x => by simp only [ofGSp4Rep]; rw [hinv_mat x, (hρ x).trace_inv, map_inv], ?_,
    fun x => by
      simp only [ofGSp4Rep, map_pow, Units.val_pow_eq_pow_val]
      exact (charpoly_fin_four_newton_girard _).1, ?_⟩
  · have hexp : ((X : R[X]) - 1) ^ 4 = X ^ 4 - C 4 * X ^ 3 + C 6 * X ^ 2 - C 4 * X + 1 := by
      simp only [map_ofNat]; ring
    simp only [ofGSp4Rep, map_one, Units.val_one, Matrix.charpoly_one, Fintype.card_fin, hexp,
      coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]; norm_num
  · intro x; nontriviality R
    simp only [ofGSp4Rep]; rw [hinv_mat x, map_inv]
    have hc2 := congrArg (fun p : R[X] => p.coeff 2) (hρ x).charpoly_inv_eq
    rw [coeff_C_mul, Polynomial.coeff_reverse] at hc2
    simpa [Matrix.charpoly_natDegree_eq_dim] using hc2
  · intro x; simp only [ofGSp4Rep, map_pow, Units.val_pow_eq_pow_val]
    have hng := (charpoly_fin_four_newton_girard (ρ x : Matrix (Fin 4) (Fin 4) R)).2
    rw [(hρ x).charpoly_coeff_one] at hng; linear_combination hng

/-- For any $\mathrm{GSp}_4(R)$-representation `ρ`, `(ofGSp4Rep ρ ν).charPoly g` equals
`Matrix.charpoly (ρ g)`. -/
theorem charPoly_ofGSp4Rep {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν : G →* Rˣ)
    (hρ : ∀ g : G, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) R) (ν g)) (g : G) :
    (ofGSp4Rep ρ ν).charPoly g = ((ρ g : Matrix (Fin 4) (Fin 4) R)).charpoly := by
  nontriviality R
  set M : Matrix (Fin 4) (Fin 4) R := (ρ g : Matrix (Fin 4) (Fin 4) R)
  ext k; rcases le_or_gt k 4 with hk | hk
  · interval_cases k
    · rw [SymplecticPseudorep.coeff_charPoly_zero]
      have hd := Matrix.det_eq_sign_charpoly_coeff M; rw [Fintype.card_fin] at hd
      calc (((ofGSp4Rep ρ ν).sim g : Rˣ) : R) ^ 2 = M.det := ((hρ g).det_eq_sq).symm
        _ = (-1 : R) ^ 4 * M.charpoly.coeff 0 := hd
        _ = M.charpoly.coeff 0 := by ring
    · rw [SymplecticPseudorep.coeff_charPoly_one]; exact ((hρ g).charpoly_coeff_one).symm
    · simp [ofGSp4Rep, M]
    · rw [SymplecticPseudorep.coeff_charPoly_three]
      have ht := Matrix.trace_eq_neg_charpoly_coeff M
      simp only [Fintype.card_fin, show (4 - 1 : ℕ) = 3 from rfl] at ht
      change -M.trace = M.charpoly.coeff 3; rw [ht, neg_neg]
    · rw [SymplecticPseudorep.coeff_charPoly_four]
      exact (by simpa [leadingCoeff, Matrix.charpoly_natDegree_eq_dim] using
        M.charpoly_monic.leadingCoeff : M.charpoly.coeff 4 = 1).symm
  · rw [coeff_charPoly_of_gt_four _ g hk]
    exact (coeff_eq_zero_of_natDegree_lt
      (by simpa [Matrix.charpoly_natDegree_eq_dim] using hk)).symm

/-! ### 3. Taylor's Subdirect Hecke Congruence Gluing Theorem -/

/-- **Taylor's Subdirect Symplectic Gluing Theorem**: along an injective ring homomorphism
`ι : 𝕋 →+* ∀ i, A i`, a family of valid component symplectic pseudorepresentations `P i` whose
traces, quadratic traces, and unit similitudes lie in `ι(𝕋)` glues uniquely to a valid
`P_𝕋 : SymplecticPseudorep G 𝕋`. -/
theorem existsUnique_subdirect_symplecticPseudorep
    {G 𝕋 I : Type*} [Group G] [CommRing 𝕋] {A : I → Type*} [∀ i, CommRing (A i)]
    (ι : 𝕋 →+* ∀ i, A i) (hι : Function.Injective ι)
    (P : ∀ i : I, SymplecticPseudorep G (A i)) (hP : ∀ i : I, IsSymplecticPseudorep (P i))
    (htr : ∀ g : G, ∃ t : 𝕋, ∀ i : I, ι t i = (P i).tr g)
    (hquad : ∀ g : G, ∃ q : 𝕋, ∀ i : I, ι q i = (P i).quad g)
    (hsim : ∀ g : G, ∃ u : 𝕋ˣ, ∀ i : I, ι (u : 𝕋) i = (((P i).sim g : (A i)ˣ) : A i)) :
    ∃! P_𝕋 : SymplecticPseudorep G 𝕋,
      IsSymplecticPseudorep P_𝕋 ∧ ∀ i : I, P_𝕋.map ((Pi.evalRingHom A i).comp ι) = P i := by
  classical
  choose T hT using htr; choose Q hQ using hquad; choose U hU using hsim
  let φ : ∀ i : I, 𝕋 →+* A i := fun i => (Pi.evalRingHom A i).comp ι
  have hφ : ∀ (t : 𝕋) (i : I), ι t i = φ i t := fun _ _ => rfl
  let ν_𝕋 : G →* 𝕋ˣ :=
    { toFun := U
      map_one' := Units.ext (hι (funext fun i => by simp [hU 1 i]))
      map_mul' := fun x y =>
        Units.ext (hι (funext fun i => by simp [hU (x * y) i, hU x i, hU y i, map_mul])) }
  let P_𝕋 : SymplecticPseudorep G 𝕋 := { tr := T, quad := Q, sim := ν_𝕋 }
  have hsim_val : ∀ (x : G) (i : I), φ i ((P_𝕋.sim x : 𝕋ˣ) : 𝕋) = (((P i).sim x : (A i)ˣ) : A i) :=
    fun x i => hU x i
  have hvalid : IsSymplecticPseudorep P_𝕋 := by
    refine ⟨hι (funext fun i => by rw [hφ, hφ, map_ofNat]; exact (hT 1 i).trans (hP i).tr_one),
      hι (funext fun i => by rw [hφ, hφ, map_ofNat]; exact (hQ 1 i).trans (hP i).quad_one),
      fun x y => hι (funext fun i =>
        (hT (x * y) i).trans (((hP i).tr_mul_comm x y).trans (hT (y * x) i).symm)),
      fun x y => hι (funext fun i =>
        (hQ (x * y) i).trans (((hP i).quad_mul_comm x y).trans (hQ (y * x) i).symm)),
      ?_, ?_, ?_, ?_⟩
    · intro x; apply hι; funext i; rw [hφ, hφ, map_mul, hsim_val x⁻¹ i]
      change ι (T x⁻¹) i = (((P i).sim x⁻¹ : (A i)ˣ) : A i) * ι (T x) i
      rw [hT x⁻¹ i, hT x i, (hP i).tr_inv x]
    · intro x; apply hι; funext i; rw [hφ, hφ, map_mul, map_pow, hsim_val x⁻¹ i]
      change ι (Q x⁻¹) i = (((P i).sim x⁻¹ : (A i)ˣ) : A i) ^ 2 * ι (Q x) i
      rw [hQ x⁻¹ i, hQ x i, (hP i).quad_inv x]
    · intro x; apply hι; funext i; rw [hφ, hφ, map_mul, map_ofNat, map_sub, map_pow]
      change 2 * ι (Q x) i = ι (T x) i ^ 2 - ι (T (x ^ 2)) i
      rw [hQ x i, hT x i, hT (x ^ 2) i, (hP i).two_mul_quad x]
    · intro x; apply hι; funext i
      rw [hφ, hφ, map_add, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat,
        hsim_val x i]
      change ι (T (x ^ 3)) i =
        ι (T x) i ^ 3 - 3 * ι (T x) i * ι (Q x) i + 3 * (((P i).sim x : (A i)ˣ) : A i) * ι (T x) i
      rw [hT (x ^ 3) i, hT x i, hQ x i, (hP i).tr_cube x]
  refine ⟨P_𝕋, ⟨hvalid, fun i => by ext g; exacts [hT g i, hQ g i, hU g i]⟩, ?_⟩
  rintro P' ⟨_, hP'⟩; ext g
  · exact hι (funext fun i => by simpa [P_𝕋, hT g i] using congrArg (fun S => S.tr g) (hP' i))
  · exact hι (funext fun i => by simpa [P_𝕋, hQ g i] using congrArg (fun S => S.quad g) (hP' i))
  · exact hι (funext fun i => by
      simpa [P_𝕋, ν_𝕋, hU g i] using congrArg (fun S => ((S.sim g : (A i)ˣ) : A i)) (hP' i))

/-- Any congruence $\varphi_1 \equiv \varphi_2 \pmod{\mathfrak{a}}$ between two `𝕋`-augmentations
`φ₁, φ₂ : 𝕋 →+* B` induces equality of specialized characteristic polynomials in `(B ⧸ 𝔞)[X]`. -/
theorem charPoly_map_quotient_eq_of_congr
    {G 𝕋 B : Type*} [Monoid G] [CommRing 𝕋] [CommRing B]
    (P_𝕋 : SymplecticPseudorep G 𝕋) (φ₁ φ₂ : 𝕋 →+* B) (𝔞 : Ideal B)
    (hcongr : ∀ t : 𝕋, φ₁ t - φ₂ t ∈ 𝔞) (g : G) :
    ((P_𝕋.map φ₁).charPoly g).map (Ideal.Quotient.mk 𝔞) =
      ((P_𝕋.map φ₂).charPoly g).map (Ideal.Quotient.mk 𝔞) := by
  have hhom : (Ideal.Quotient.mk 𝔞).comp φ₁ = (Ideal.Quotient.mk 𝔞).comp φ₂ := by
    ext t; exact Ideal.Quotient.eq.mpr (hcongr t)
  rw [SymplecticPseudorep.charPoly_map, SymplecticPseudorep.charPoly_map,
    Polynomial.map_map, Polynomial.map_map, hhom]

/-- Coefficientwise Hecke augmentation congruence modulo `𝔞` for `charPoly`. -/
theorem coeff_charPoly_sub_mem_ideal_of_congr
    {G 𝕋 B : Type*} [Monoid G] [CommRing 𝕋] [CommRing B]
    (P_𝕋 : SymplecticPseudorep G 𝕋) (φ₁ φ₂ : 𝕋 →+* B) (𝔞 : Ideal B)
    (hcongr : ∀ t : 𝕋, φ₁ t - φ₂ t ∈ 𝔞) (g : G) (k : ℕ) :
    ((P_𝕋.map φ₁).charPoly g).coeff k - ((P_𝕋.map φ₂).charPoly g).coeff k ∈ 𝔞 := by
  rw [SymplecticPseudorep.charPoly_map, SymplecticPseudorep.charPoly_map, coeff_map, coeff_map]
  exact hcongr ((P_𝕋.charPoly g).coeff k)

/-! ### 4. Newton–Girard Power Sums and Vandermonde 4-Character Rigidity -/

/-- Degree-4 symplectic Newton–Girard power-sum identities:
$p_2(g) = T(g)^2 - 2 E_2(g)$, $p_3(g) = T(g)^3 - 3 T(g) E_2(g) + 3 \nu(g) T(g)$, and
$6 \nu(g) T(g) = T(g)^3 - 3 T(g) T(g^2) + 2 T(g^3)$. -/
theorem IsSymplecticPseudorep.newton_girard_powerSums
    {G R : Type*} [Group G] [CommRing R]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (g : G) :
    P.tr (g ^ 2) = P.tr g ^ 2 - 2 * P.quad g ∧
      P.tr (g ^ 3) =
        P.tr g ^ 3 - 3 * P.tr g * P.quad g + 3 * ((P.sim g : Rˣ) : R) * P.tr g ∧
      6 * (((P.sim g : Rˣ) : R) * P.tr g) =
        P.tr g ^ 3 - 3 * P.tr g * P.tr (g ^ 2) + 2 * P.tr (g ^ 3) := by
  have hp2 : P.tr (g ^ 2) = P.tr g ^ 2 - 2 * P.quad g := by linear_combination hP.two_mul_quad g
  have h3 := hP.tr_cube g
  refine ⟨hp2, h3, ?_⟩; rw [hp2, h3]; ring

/-- Explicit reconstruction of `P.quad g` and `(P.sim g) * P.tr g` from `(tr g, tr (g^2), tr (g^3))`
whenever `2` and `3` are invertible in `R`. -/
theorem IsSymplecticPseudorep.quad_and_sim_mul_tr_eq_of_invertible_two_three
    {G R : Type*} [Group G] [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    {P : SymplecticPseudorep G R} (hP : IsSymplecticPseudorep P) (g : G) :
    P.quad g = ⅟(2 : R) * (P.tr g ^ 2 - P.tr (g ^ 2)) ∧
      ((P.sim g : Rˣ) : R) * P.tr g =
        ⅟(2 : R) * ⅟(3 : R) * (P.tr g ^ 3 - 3 * P.tr g * P.tr (g ^ 2) + 2 * P.tr (g ^ 3)) := by
  obtain ⟨_, _, h6⟩ := hP.newton_girard_powerSums g
  constructor
  · calc P.quad g = (⅟(2 : R) * (2 : R)) * P.quad g := by rw [invOf_mul_self, one_mul]
      _ = ⅟(2 : R) * (2 * P.quad g) := by ring
      _ = ⅟(2 : R) * (P.tr g ^ 2 - P.tr (g ^ 2)) := by rw [hP.two_mul_quad g]
  · calc ((P.sim g : Rˣ) : R) * P.tr g
        = (⅟(2 : R) * (2 : R)) * (⅟(3 : R) * (3 : R)) * (((P.sim g : Rˣ) : R) * P.tr g) := by
          rw [invOf_mul_self, invOf_mul_self, one_mul, one_mul]
      _ = ⅟(2 : R) * ⅟(3 : R) * (6 * (((P.sim g : Rˣ) : R) * P.tr g)) := by ring
      _ = ⅟(2 : R) * ⅟(3 : R) *
            (P.tr g ^ 3 - 3 * P.tr g * P.tr (g ^ 2) + 2 * P.tr (g ^ 3)) := by rw [h6]

/-- When `2` is left-regular in `R`, a valid `SymplecticPseudorep G R` is uniquely determined by
`(tr, sim)` alone. -/
theorem IsSymplecticPseudorep.eq_of_tr_eq_of_sim_eq
    {G R : Type*} [Group G] [CommRing R] (h2 : IsLeftRegular (2 : R))
    {P₁ P₂ : SymplecticPseudorep G R}
    (hP₁ : IsSymplecticPseudorep P₁) (hP₂ : IsSymplecticPseudorep P₂)
    (htr : P₁.tr = P₂.tr) (hsim : P₁.sim = P₂.sim) : P₁ = P₂ := by
  ext g
  · exact congrFun htr g
  · apply h2
    change 2 * P₁.quad g = 2 * P₂.quad g
    rw [hP₁.two_mul_quad g, hP₂.two_mul_quad g, htr]
  · rw [hsim]

/-- Characteristic-2 counterexample over `ZMod 2`: when `2 = 0`, two valid
`SymplecticPseudorep ℤˣ (ZMod 2)` data share `(tr, sim)` while having `P₁.quad ≠ P₂.quad`. -/
theorem exists_zmod_two_isSymplecticPseudorep_tr_sim_eq_and_quad_ne :
    ∃ P₁ P₂ : SymplecticPseudorep ℤˣ (ZMod 2),
      IsSymplecticPseudorep P₁ ∧ IsSymplecticPseudorep P₂ ∧
        P₁.tr = P₂.tr ∧ P₁.sim = P₂.sim ∧ P₁.quad ≠ P₂.quad := by
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have hfour : (4 : ZMod 2) = 0 := by rw [show (4 : ZMod 2) = 2 * 2 by ring, htwo, mul_zero]
  have hsix : (6 : ZMod 2) = 0 := by rw [show (6 : ZMod 2) = 3 * 2 by ring, htwo, mul_zero]
  let P₁ : SymplecticPseudorep ℤˣ (ZMod 2) := { tr := fun _ => 0, quad := fun _ => 0, sim := 1 }
  let P₂ : SymplecticPseudorep ℤˣ (ZMod 2) :=
    { tr := fun _ => 0, quad := fun g => if g = 1 then 0 else 1, sim := 1 }
  refine ⟨P₁, P₂,
    ⟨by simp [P₁, hfour], by simp [P₁, hsix], fun _ _ => rfl, fun _ _ => rfl,
      fun _ => by simp [P₁], fun _ => by simp [P₁], fun _ => by simp [P₁, htwo],
      fun _ => by simp [P₁]⟩,
    ⟨by simp [P₂, hfour], by simp [P₂, hsix], fun _ _ => rfl,
      fun x y => by simp [P₂, mul_comm x y], fun _ => by simp [P₂], fun _ => by simp [P₂],
      fun _ => by simp [P₂, htwo], fun _ => by simp [P₂]⟩,
    rfl, rfl, fun hq => ?_⟩
  have heval := congrFun hq (-1 : ℤˣ)
  have hne : (-1 : ℤˣ) ≠ 1 := fun h1 => by
    have hval : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h1; norm_num at hval
  simp only [P₁, P₂, hne, ↓reduceIte] at heval; exact zero_ne_one heval

/-- Four-character Vandermonde matrix invertibility under pairwise separation at `g₀ : G`. -/
theorem isUnit_vandermonde_four_of_separated {G R : Type*} [Monoid G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) (g₀ : G)
    (hsep : IsUnit (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i,
      (((χ j g₀ : Rˣ) : R) - ((χ i g₀ : Rˣ) : R)))) :
    IsUnit (Matrix.vandermonde fun i : Fin 4 => ((χ i g₀ : Rˣ) : R)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde]; exact hsep

/-- Explicit Vandermonde inversion recovering every individual character value `χ i g` from the
four twisted trace evaluations along `(g, g * g₀, g * g₀^2, g * g₀^3)`. -/
theorem recover_pairedCharacter_of_separated {G R : Type*} [Monoid G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) (g₀ : G)
    (hsep : IsUnit (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i,
      (((χ j g₀ : Rˣ) : R) - ((χ i g₀ : Rˣ) : R)))) (g : G) (i : Fin 4) :
    ((χ i g : Rˣ) : R) =
      ((fun k : Fin 4 => ∑ j : Fin 4, ((χ j (g * g₀ ^ (k : ℕ)) : Rˣ) : R)) ᵥ*
        (Matrix.vandermonde fun j : Fin 4 => ((χ j g₀ : Rˣ) : R))⁻¹) i := by
  set V : Matrix (Fin 4) (Fin 4) R := Matrix.vandermonde fun j : Fin 4 => ((χ j g₀ : Rˣ) : R)
  have hVdet : IsUnit V.det := by rw [Matrix.det_vandermonde]; exact hsep
  have hvec : (fun k : Fin 4 => ∑ j : Fin 4, ((χ j (g * g₀ ^ (k : ℕ)) : Rˣ) : R)) =
      (fun j : Fin 4 => ((χ j g : Rˣ) : R)) ᵥ* V := by
    ext k; simp [V, Matrix.vecMul, dotProduct, map_mul, map_pow]
  rw [hvec, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V hVdet, Matrix.vecMul_one]

/-- Four-character Vandermonde linear independence and trace rigidity from separation at `g₀`. -/
theorem pairedCharacters_eq_of_trace_pow_eq_of_separated {G R : Type*} [Monoid G] [CommRing R]
    (χ : Fin 4 → (G →* Rˣ)) (g₀ : G)
    (hsep : IsUnit (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i,
      (((χ j g₀ : Rˣ) : R) - ((χ i g₀ : Rˣ) : R)))) :
    (∀ c : Fin 4 → R,
      (∀ k : Fin 4, ∑ i : Fin 4, c i * ((χ i (g₀ ^ (k : ℕ)) : Rˣ) : R) = 0) → c = 0) ∧
      ∀ (χ' : Fin 4 → (G →* Rˣ)) (g : G), (∀ i : Fin 4, χ' i g₀ = χ i g₀) →
        (∀ k : Fin 4, ∑ j : Fin 4, ((χ j (g * g₀ ^ (k : ℕ)) : Rˣ) : R) =
          ∑ j : Fin 4, ((χ' j (g * g₀ ^ (k : ℕ)) : Rˣ) : R)) → ∀ i : Fin 4, χ i g = χ' i g := by
  set V : Matrix (Fin 4) (Fin 4) R := Matrix.vandermonde fun i : Fin 4 => ((χ i g₀ : Rˣ) : R)
  have hVdet : IsUnit V.det := by rw [Matrix.det_vandermonde]; exact hsep
  refine ⟨fun c hc => ?_, fun χ' g hg₀ hsum i => ?_⟩
  · have hvm : c ᵥ* V = 0 := by ext k; simpa [V, Matrix.vecMul, dotProduct, map_pow] using hc k
    calc c = c ᵥ* (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hVdet, Matrix.vecMul_one]
      _ = (c ᵥ* V) ᵥ* V⁻¹ := (Matrix.vecMul_vecMul c V V⁻¹).symm
      _ = 0 := by rw [hvm, Matrix.zero_vecMul]
  · have hsep' : IsUnit (∏ a : Fin 4, ∏ b ∈ Finset.Ioi a,
        (((χ' b g₀ : Rˣ) : R) - ((χ' a g₀ : Rˣ) : R))) := by simpa [hg₀] using hsep
    apply Units.ext
    rw [recover_pairedCharacter_of_separated χ g₀ hsep g i,
      recover_pairedCharacter_of_separated χ' g₀ hsep' g i]
    have hVeq : V = Matrix.vandermonde fun j : Fin 4 => ((χ' j g₀ : Rˣ) : R) := by
      ext a b; simp [V, hg₀]
    rw [funext hsum, ← hVeq]

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.TaylorPseudorepresentation
