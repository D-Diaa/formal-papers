/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Dimension

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Data.Fin.StrictAnti

/-!
# Odd Orthogonal (`SO(2n+1)`, Type `Bₙ`) Weyl Character and Ayyer–Kumari Factorization

Type `Bₙ` (`SO(2n+1)`) Weyl numerator, denominator, regularity predicate, polynomial character,
dimension specialization at `1`, and the Ayyer–Kumari twisted character factorization over `ℂ`,
built directly on `rationalWeylFDRep`, `weylDimension`, and the bialternant quotient engine.

## Main declarations

* **Weyl matrix & denominator**: `soOddWeylMatrix`, `soOddWeylNum`, `soOddWeylDenom`,
  `soOddWeylDenom_eq_prod`, `prod_add_inv_mul_soOddWeylDenom`.
* **Character & regularity**: `soOddCharPoly`, `isSymmetric_soOddCharPoly`, `soOddCharacter`,
  `soOddCharacter_mul_soOddWeylDenom`, `IsSOOddRegularTorus`, `soOddWeylDenom_ne_zero_iff`,
  `soOddCharacter_sq_eq_div`, `soOddCharacter_sq_eq_div_of_regular`, `tendsto_soOddCharacter`,
  `tendsto_soOddWeylNum_div_soOddWeylDenom`, `soOddCharacter_one`.
* **Ayyer–Kumari `B_{2k}` factorization**: `soOddTwistedRawExp`, `soOddTwistedRawExp_injective`,
  `soOddTwistedPerm`, `strictAnti_soOddTwistedRawExp_comp_perm`, `soOddTwistedGLTuple`,
  `soOddTwistedGLWeight`, `soOddTwistedEvenCount`, `soOddTwistedSign`, `soOddOrderTwoTorus`,
  `soOddTwistedTorus`, `soOddTwistedGLCoords`, `soOddCharacter_soOddTwistedTorus_sq`,
  `soOddCharacter_soOddTwistedTorus`, `soOddCharacter_soOddOrderTwoTorus`,
  `soOddCharacter_soOddOrderTwoTorus_eq_finrank`.

## References

* K. Koike and I. Terada, *Young-diagrammatic methods for the representation theory of the
  classical groups of type $B_n$, $C_n$, $D_n$*, J. Algebra 107 (1987), 466--511,
  doi:10.1016/0021-8693(87)90099-8.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004 (orig. 1991),
  doi:10.1007/978-1-4612-0979-9.
* H. Weyl, *The Classical Groups: Their Invariants and Representations*, Princeton University
  Press, 1947 (orig. 1939), doi:10.1515/9781400883905.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Springer, 2002 (orig. 1968).
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer, 2009,
  doi:10.1007/978-0-387-79852-3.
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter

open Finset TauCeti

/-! ## Section 1: Odd Orthogonal (`Bₙ`) Weyl Matrix, Denominator, and Character -/

section OddOrthogonalBasic

private theorem bialternantQuotient_eq_one_of_monic_natDegree {n : ℕ}
    (f : Fin n → Polynomial ℤ) (hmon : ∀ i, (f i).Monic)
    (hdeg : ∀ i, (f i).natDegree = n - 1 - (i : ℕ)) : bialternantQuotient f = 1 := by
  let δ : Fin n → ℕ := fun i ↦ n - 1 - (i : ℕ)
  have hδ : δ ∈ Fintype.piFinset (fun i : Fin n ↦ (f i).support) :=
    Fintype.mem_piFinset.mpr fun i ↦ by
      rw [Polynomial.mem_support_iff, show δ i = (f i).natDegree from (hdeg i).symm,
        ← Polynomial.leadingCoeff, (hmon i).leadingCoeff]; exact one_ne_zero
  rw [bialternantQuotient_def, sum_eq_single δ]
  · rw [prod_eq_one fun i _ ↦ (show δ i = (f i).natDegree from (hdeg i).symm) ▸
      (hmon i).leadingCoeff, one_smul]
    exact bialternantQuotient_unique (by rw [alternantQuotientTerm_mul_alternant, one_mul])
  · intro k hk hne
    by_cases hinj : Function.Injective k
    · exfalso; apply hne; funext i
      have hle (j : Fin n) : k j ≤ δ j :=
        (Polynomial.le_natDegree_of_mem_supp _ ((Fintype.mem_piFinset.mp hk) j)).trans_eq (hdeg j)
      have hge : ∑ j : Fin n, δ j ≤ ∑ j : Fin n, k j :=
        (sum_le_sum fun j _ ↦ by
          have h := (strictAnti_comp_sort hinj).add_sub_le_nat
            (Fin.le_def.mpr (by dsimp; omega) : j ≤ ⟨n - 1, by have := j.isLt; omega⟩)
          dsimp [δ] at h ⊢; omega).trans_eq
            (Equiv.sum_comp (Tuple.sort fun j ↦ OrderDual.toDual (k j)) k)
      exact (sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp
        (le_antisymm (sum_le_sum fun j _ ↦ hle j) hge) i (mem_univ i)
    · rw [alternantQuotientTerm_eq_zero_of_not_injective hinj, smul_zero]
  · exact fun hnot ↦ absurd hδ hnot

private theorem two_smul_add_spinOddDoubledRho {n : ℕ} (lam : Fin n → ℤ) (i : Fin n) :
    (2 • lam + spinOddDoubledRho n) i = 2 * (lam i + glRho n i) + 1 := by
  change (2 : ℤ) * lam i + spinOddDoubledRho n i = 2 * (lam i + glRho n i) + 1
  rw [spinOddDoubledRho_apply, glRho_apply]; ring

/-- Symmetric integral polynomial representing the `SO(2n+1)` Weyl character in `x_j + x_j⁻¹`. -/
noncomputable def soOddCharPoly (n : ℕ) (lam : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient (fun i : Fin n ↦ chebyshevOdd (lam i + glRho n i).toNat)

theorem soOddCharPoly_def (n : ℕ) (lam : Fin n → ℤ) : soOddCharPoly n lam =
    bialternantQuotient (fun i : Fin n ↦ chebyshevOdd (lam i + glRho n i).toNat) := by rfl

theorem isSymmetric_soOddCharPoly (n : ℕ) (lam : Fin n → ℤ) :
    (soOddCharPoly n lam).IsSymmetric := isSymmetric_bialternantQuotient _

@[simp] theorem soOddCharPoly_zero_weight (n : ℕ) : soOddCharPoly n 0 = 1 :=
  bialternantQuotient_eq_one_of_monic_natDegree _ (fun _ ↦ monic_chebyshevOdd _) fun i ↦ by
    rw [natDegree_chebyshevOdd, Pi.zero_apply, zero_add, glRho_eq_natCast, Int.toNat_natCast]

section CommRing
variable {K : Type*} [CommRing K]

private theorem unit_zpow_pos_sub_neg (u : Kˣ) (m : ℕ) :
    ((u ^ (m : ℤ) : Kˣ) : K) - ((u ^ (-(m : ℤ)) : Kˣ) : K) =
      (u : K) ^ m - ((u⁻¹ : Kˣ) : K) ^ m := by
  rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

/-- The `n × n` odd-orthogonal (`Bₙ`) antisymmetric Laurent matrix
`((u j ^ e i) - (u j ^ (-e i)))_{i, j}` over a commutative ring `K`. -/
def soOddWeylMatrix (n : ℕ) (e : Fin n → ℤ) (u : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ ((u j ^ e i : Kˣ) : K) - ((u j ^ (-e i) : Kˣ) : K)

theorem soOddWeylMatrix_def (n : ℕ) (e : Fin n → ℤ) (u : Fin n → Kˣ) : soOddWeylMatrix n e u =
    Matrix.of fun i j ↦ ((u j ^ e i : Kˣ) : K) - ((u j ^ (-e i) : Kˣ) : K) := by rfl

@[simp, grind =] theorem soOddWeylMatrix_apply (n : ℕ) (e : Fin n → ℤ) (u : Fin n → Kˣ)
    (i j : Fin n) :
    soOddWeylMatrix n e u i j = ((u j ^ e i : Kˣ) : K) - ((u j ^ (-e i) : Kˣ) : K) := by rfl

/-- The `SO(2n+1)` Weyl numerator `det (u_j^(2λ_i+2(n-1-i)+1) - u_j^(-(2λ_i+2(n-1-i)+1)))`. -/
def soOddWeylNum (n : ℕ) (lam : Fin n → ℤ) (u : Fin n → Kˣ) : K :=
  (soOddWeylMatrix n (2 • lam + spinOddDoubledRho n) u).det

theorem soOddWeylNum_def (n : ℕ) (lam : Fin n → ℤ) (u : Fin n → Kˣ) :
    soOddWeylNum n lam u = (soOddWeylMatrix n (2 • lam + spinOddDoubledRho n) u).det := by rfl

/-- The `SO(2n+1)` Weyl denominator `det (u_j^(2(n-1-i)+1) - u_j^(-(2(n-1-i)+1)))`. -/
def soOddWeylDenom (n : ℕ) (u : Fin n → Kˣ) : K :=
  (soOddWeylMatrix n (spinOddDoubledRho n) u).det

theorem soOddWeylDenom_def (n : ℕ) (u : Fin n → Kˣ) :
    soOddWeylDenom n u = (soOddWeylMatrix n (spinOddDoubledRho n) u).det := by rfl

@[simp] theorem soOddWeylNum_zero (n : ℕ) (u : Fin n → Kˣ) :
    soOddWeylNum n 0 u = soOddWeylDenom n u := by
  rw [soOddWeylNum_def, smul_zero, zero_add, soOddWeylDenom_def]

/-- The `SO(2n+1)` Weyl character evaluated on `x : Fin n → Kˣ` via `x_j + x_j⁻¹`. -/
noncomputable def soOddCharacter (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : K :=
  MvPolynomial.aeval (fun j : Fin n ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)) (soOddCharPoly n lam)

theorem soOddCharacter_def (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : soOddCharacter n lam x =
    MvPolynomial.aeval (fun j : Fin n ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K))
      (soOddCharPoly n lam) := by rfl

@[simp] theorem soOddCharacter_zero_weight (n : ℕ) (x : Fin n → Kˣ) :
    soOddCharacter n 0 x = 1 := by rw [soOddCharacter_def, soOddCharPoly_zero_weight, map_one]

/-- Integer-cast compatibility of `soOddCharacter` at the identity torus `1`. -/
theorem soOddCharacter_one_eq_intCast (n : ℕ) (lam : Fin n → ℤ) :
    soOddCharacter (K := K) n lam 1 = ((soOddCharacter (K := ℤ) n lam 1 : ℤ) : K) := by
  rw [soOddCharacter_def, soOddCharacter_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h1 : algebraMap ℤ K = (Int.castRingHom K).comp (algebraMap ℤ ℤ) :=
    RingHom.ext fun _ ↦ by simp
  simpa only [← h1, Pi.one_apply, Units.val_one, inv_one, Function.comp_def, map_add, map_one,
    eq_intCast] using (MvPolynomial.hom_eval₂ (soOddCharPoly n lam) (algebraMap ℤ ℤ)
      (Int.castRingHom K) (fun _ : Fin n ↦ ((1 : ℤˣ) : ℤ) + (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ))).symm

private theorem soOddWeylMatrix_det_odd_nat {n : ℕ} (m : Fin n → ℕ) (u : Fin n → Kˣ) :
    (soOddWeylMatrix n (fun i ↦ 2 * (m i : ℤ) + 1) u).det =
      (∏ j : Fin n, ((u j : K) - (((u j)⁻¹ : Kˣ) : K))) *
        (MvPolynomial.aeval (fun j : Fin n ↦ ((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K))
            (bialternantQuotient fun i : Fin n ↦ chebyshevOdd (m i)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i, ((((u i ^ 2 : Kˣ) : K) + (((u i)⁻¹ ^ 2 : Kˣ) : K)) -
            (((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K)))) := by
  let y : Fin n → K := fun j ↦ ((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K)
  have hent : soOddWeylMatrix n (fun i ↦ 2 * (m i : ℤ) + 1) u = Matrix.of fun i j ↦
      ((u j : K) - (((u j)⁻¹ : Kˣ) : K)) * Polynomial.aeval (y j) (chebyshevOdd (m i)) := by
    ext i j; rw [soOddWeylMatrix_apply, Matrix.of_apply,
      show (2 * (m i : ℤ) + 1) = ((2 * m i + 1 : ℕ) : ℤ) by push_cast; ring,
      unit_zpow_pos_sub_neg, show y j = (u j : K) ^ 2 + (((u j)⁻¹ : Kˣ) : K) ^ 2 by
        simp only [y, Units.val_pow_eq_pow_val], sub_inv_mul_aeval_chebyshevOdd (u j) (m i)]
  rw [hent]
  change (Matrix.of fun i j ↦ ((u j : K) - (((u j)⁻¹ : Kˣ) : K)) *
    (Matrix.of fun a b ↦ Polynomial.aeval (y b) (chebyshevOdd (m a))) i j).det = _
  rw [Matrix.det_mul_row, det_aeval_bialternant_eq_mul_prod_sub]

/-- **Product formula for the `SO(2n+1)` Weyl denominator**: over any commutative ring `K`,
`soOddWeylDenom n u` factors into `∏ (u_j - u_j⁻¹)` times the Vandermonde in `u_j² + u_j⁻²`. -/
theorem soOddWeylDenom_eq_prod (n : ℕ) (u : Fin n → Kˣ) :
    soOddWeylDenom n u = (∏ j : Fin n, ((u j : K) - (((u j)⁻¹ : Kˣ) : K))) *
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((((u i ^ 2 : Kˣ) : K) + (((u i)⁻¹ ^ 2 : Kˣ) : K)) -
        (((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K))) := by
  have hrho : spinOddDoubledRho n = fun i : Fin n ↦ 2 * ((n - 1 - (i : ℕ) : ℕ) : ℤ) + 1 := by
    ext i; rw [spinOddDoubledRho_apply, ← glRho_apply, glRho_eq_natCast]
  rw [soOddWeylDenom_def, hrho, soOddWeylMatrix_det_odd_nat,
    bialternantQuotient_eq_one_of_monic_natDegree _ (fun _ ↦ monic_chebyshevOdd _)
      (fun _ ↦ natDegree_chebyshevOdd _), map_one, one_mul]

/-- **Division-free Weyl character formula for `SO(2n+1)`**: for every commutative ring `K`,
dominant weight `lam`, and double-cover torus element `u : Fin n → Kˣ`,
`soOddCharacter n lam (fun j ↦ u j ^ 2) * soOddWeylDenom n u = soOddWeylNum n lam u`. -/
theorem soOddCharacter_mul_soOddWeylDenom {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) (u : Fin n → Kˣ) :
    soOddCharacter n lam (fun j ↦ u j ^ 2) * soOddWeylDenom n u = soOddWeylNum n lam u := by
  have hexp : 2 • lam + spinOddDoubledRho n =
      fun i : Fin n ↦ 2 * (((lam i + glRho n i).toNat : ℕ) : ℤ) + 1 := by
    ext i; rw [two_smul_add_spinOddDoubledRho,
      Int.toNat_of_nonneg (add_nonneg (hlam.2 i) (glRho_nonneg n i))]
  rw [soOddWeylNum_def, hexp, soOddWeylMatrix_det_odd_nat, soOddWeylDenom_eq_prod,
    soOddCharacter_def, soOddCharPoly_def,
    show (fun j : Fin n ↦ ((u j ^ 2 : Kˣ) : K) + (((u j ^ 2)⁻¹ : Kˣ) : K)) =
      fun j : Fin n ↦ ((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K) from
        funext fun j ↦ by rw [inv_pow]]
  ring

/-- Relation between `soOddWeylDenom` and the `Sp(2n)` Weyl denominator matrix at `x_j = u_j²`:
`(∏ (u_j + u_j⁻¹)) * soOddWeylDenom n u = det ((u_j²)^(n - i) - (u_j²)^(-(n - i)))`. -/
theorem prod_add_inv_mul_soOddWeylDenom (n : ℕ) (u : Fin n → Kˣ) :
    (∏ j : Fin n, ((u j : K) + (((u j)⁻¹ : Kˣ) : K))) * soOddWeylDenom n u =
      (soOddWeylMatrix n (spRho n) (fun j ↦ u j ^ 2)).det := by
  let x : Fin n → Kˣ := fun j ↦ u j ^ 2
  let y : Fin n → K := fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)
  have hsp : soOddWeylMatrix n (spRho n) x = Matrix.of fun (i j : Fin n) ↦
      ((x j : K) - (((x j)⁻¹ : Kˣ) : K)) * Polynomial.aeval (y j) (chebyshevS (n - (i : ℕ))) := by
    ext i j; rw [soOddWeylMatrix_apply, Matrix.of_apply,
      show spRho n i = ((n - (i : ℕ) : ℕ) : ℤ) by have := i.isLt; rw [spRho_apply]; omega,
      unit_zpow_pos_sub_neg, sub_inv_mul_aeval_chebyshevS (x j) (n - (i : ℕ))]
  have hbq : bialternantQuotient (fun i : Fin n ↦ chebyshevS (n - (i : ℕ))) = 1 :=
    bialternantQuotient_eq_one_of_monic_natDegree _
      (fun i ↦ by rw [show n - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 by have := i.isLt; omega]
                  exact monic_chebyshevS_succ _)
      (fun i ↦ by rw [show n - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 by have := i.isLt; omega,
                      natDegree_chebyshevS_succ])
  rw [hsp]
  change _ = (Matrix.of fun (i j : Fin n) ↦ ((x j : K) - (((x j)⁻¹ : Kˣ) : K)) *
    (Matrix.of fun (a b : Fin n) ↦ Polynomial.aeval (y b) (chebyshevS (n - (a : ℕ)))) i j).det
  rw [Matrix.det_mul_row, det_aeval_bialternant_eq_mul_prod_sub, hbq, map_one, one_mul,
    soOddWeylDenom_eq_prod, ← mul_assoc, ← prod_mul_distrib,
    prod_congr rfl fun j _ ↦ show ((u j : K) + (((u j)⁻¹ : Kˣ) : K)) *
        ((u j : K) - (((u j)⁻¹ : Kˣ) : K)) = (x j : K) - (((x j)⁻¹ : Kˣ) : K) by
      simp only [x]; rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; ring]
  congr 1

/-- Regularity predicate for double-cover torus elements `u : Fin n → Kˣ` in type `Bₙ`:
`u_j ≠ u_j⁻¹` for all `j`, and the values `u_j² + u_j⁻²` are pairwise distinct. -/
@[expose] def IsSOOddRegularTorus (n : ℕ) (u : Fin n → Kˣ) : Prop :=
  (∀ j : Fin n, (u j : K) ≠ (((u j)⁻¹ : Kˣ) : K)) ∧
    Function.Injective (fun j : Fin n ↦ ((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K))

@[grind =] theorem isSOOddRegularTorus_iff (n : ℕ) (u : Fin n → Kˣ) :
    IsSOOddRegularTorus n u ↔ (∀ j : Fin n, (u j : K) ≠ (((u j)⁻¹ : Kˣ) : K)) ∧
      Function.Injective (fun j : Fin n ↦ ((u j ^ 2 : Kˣ) : K) + (((u j)⁻¹ ^ 2 : Kˣ) : K)) :=
  Iff.rfl

/-- Over an integral domain `K`, `soOddWeylDenom n u ≠ 0` iff `u` is regular. -/
theorem soOddWeylDenom_ne_zero_iff [IsDomain K] (n : ℕ) (u : Fin n → Kˣ) :
    soOddWeylDenom n u ≠ 0 ↔ IsSOOddRegularTorus n u := by
  rw [soOddWeylDenom_eq_prod, mul_ne_zero_iff, isSOOddRegularTorus_iff]
  simp only [prod_ne_zero_iff, mem_univ, true_implies, mem_Ioi, sub_ne_zero]
  refine and_congr Iff.rfl ⟨fun h i j hij ↦ ?_, fun hinj i j hlt heq ↦ hlt.ne (hinj heq)⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i j hlt)
  · rfl
  · exact absurd hij.symm (h j i hgt)

end CommRing

section Field
variable {K : Type*} [Field K]

/-- Quotient form of the `SO(2n+1)` Weyl character formula when `soOddWeylDenom n u ≠ 0`. -/
theorem soOddCharacter_sq_eq_div {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSOOddDominantWeight n lam)
    {u : Fin n → Kˣ} (hden : soOddWeylDenom n u ≠ 0) :
    soOddCharacter n lam (fun j ↦ u j ^ 2) = soOddWeylNum n lam u / soOddWeylDenom n u :=
  eq_div_of_mul_eq hden (soOddCharacter_mul_soOddWeylDenom hlam u)

/-- Quotient form of the `SO(2n+1)` Weyl character formula on regular torus elements. -/
theorem soOddCharacter_sq_eq_div_of_regular {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) {u : Fin n → Kˣ} (hreg : IsSOOddRegularTorus n u) :
    soOddCharacter n lam (fun j ↦ u j ^ 2) = soOddWeylNum n lam u / soOddWeylDenom n u :=
  soOddCharacter_sq_eq_div hlam ((soOddWeylDenom_ne_zero_iff n u).mpr hreg)

end Field

/-- Complex continuity of `soOddCharacter n lam` along any converging net of torus elements. -/
theorem tendsto_soOddCharacter {ι : Type*} {n : ℕ} (lam : Fin n → ℤ) {F : Filter ι}
    {γ : ι → Fin n → ℂˣ} {x₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a ↦ (γ a i : ℂ)) F (nhds (x₀ i : ℂ))) :
    Filter.Tendsto (fun a ↦ soOddCharacter n lam (γ a)) F (nhds (soOddCharacter n lam x₀)) := by
  simp_rw [soOddCharacter_def, soOddCharPoly_def]
  exact ((continuous_eval_bialternantQuotient _).tendsto _).comp <|
    tendsto_pi_nhds.mpr fun j ↦ (hγ j).add <| by
      simpa only [Units.val_inv_eq_inv_val] using (hγ j).inv₀ (x₀ j).ne_zero

/-- Limit formula for `soOddWeylNum / soOddWeylDenom` along nets with nonzero denominator. -/
theorem tendsto_soOddWeylNum_div_soOddWeylDenom {ι : Type*} {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) {F : Filter ι} {γ : ι → Fin n → ℂˣ} {u₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a ↦ (γ a i : ℂ)) F (nhds (u₀ i : ℂ)))
    (hden : ∀ᶠ a in F, soOddWeylDenom n (γ a) ≠ 0) :
    Filter.Tendsto (fun a ↦ soOddWeylNum n lam (γ a) / soOddWeylDenom n (γ a)) F
      (nhds (soOddCharacter n lam (fun j ↦ u₀ j ^ 2))) :=
  (tendsto_soOddCharacter lam fun i ↦ by
    simpa only [Units.val_pow_eq_pow_val] using (hγ i).pow 2).congr'
    (hden.mono fun _ ha ↦ soOddCharacter_sq_eq_div hlam ha)

end OddOrthogonalBasic

/-! ## Section 2: Weyl Dimension Specialization at the Identity -/

section DimensionSpecialization

private noncomputable def qSeq (k : ℕ) : ℝ := 1 + ((k : ℝ) + 1)⁻¹

private theorem qSeq_gt_one (k : ℕ) : 1 < qSeq k := lt_add_of_pos_right 1 (by positivity)

private theorem qSeq_pos (k : ℕ) : 0 < qSeq k := zero_lt_one.trans (qSeq_gt_one k)

private theorem qSeq_ne_zero (k : ℕ) : qSeq k ≠ 0 := (qSeq_pos k).ne'

private noncomputable def qUnit (k : ℕ) : ℝˣ := Units.mk0 (qSeq k) (qSeq_ne_zero k)

private noncomputable abbrev qSqSum (c k : ℕ) : ℝ := qSeq k ^ (2 * c) + (qSeq k)⁻¹ ^ (2 * c)

private theorem tendsto_qSeq : Filter.Tendsto qSeq Filter.atTop (nhds 1) := by
  change Filter.Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add <| tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)

private theorem continuous_aeval_real {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    Continuous (fun y : Fin n → ℝ ↦ MvPolynomial.aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (continuous_apply i)

private theorem real_sq_add_inv_sq_sub {q : ℝ} (hq0 : q ≠ 0) {a b : ℕ} (hab : b ≤ a) :
    (q ^ (2 * a) + q⁻¹ ^ (2 * a)) - (q ^ (2 * b) + q⁻¹ ^ (2 * b)) =
      q⁻¹ ^ (2 * a) * (q ^ (2 * (a - b)) - 1) * (q ^ (2 * (a + b)) - 1) := by
  rw [show 2 * a = 2 * b + 2 * (a - b) by omega, show 2 * (a + b) = 2 * b + 2 * b + 2 * (a - b)
    by omega, pow_add, pow_add, pow_add, inv_pow, inv_pow, pow_add]
  field_simp [pow_ne_zero _ hq0]; ring

private theorem tendsto_geom_sum_ratio {a b : ℕ} (hb : 0 < b) :
    Filter.Tendsto (fun k ↦ (qSeq k ^ a - 1) / (qSeq k ^ b - 1)) Filter.atTop
      (nhds ((a : ℝ) / (b : ℝ))) := by
  have hsum (c : ℕ) : Filter.Tendsto (fun k ↦ ∑ r ∈ range c, qSeq k ^ r) Filter.atTop
      (nhds (c : ℝ)) := by
    have h := tendsto_finsetSum (range c) fun r _ ↦ (by simpa using tendsto_qSeq.pow r)
    simpa [sum_const, card_range, nsmul_eq_mul] using h
  have hc (k : ℕ) : (qSeq k ^ a - 1) / (qSeq k ^ b - 1) =
      (∑ r ∈ range a, qSeq k ^ r) / (∑ r ∈ range b, qSeq k ^ r) := by
    rw [← geom_sum_mul (qSeq k) a, ← geom_sum_mul (qSeq k) b,
      mul_div_mul_right _ _ (sub_ne_zero.mpr (qSeq_gt_one k).ne')]
  simp_rw [hc]; exact (hsum a).div (hsum b) (by exact_mod_cast hb.ne')

private theorem tendsto_inv_pow_ratio (a b : ℕ) :
    Filter.Tendsto (fun k ↦ (qSeq k)⁻¹ ^ a / (qSeq k)⁻¹ ^ b) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun k ↦ (qSeq k)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_qSeq.inv₀ one_ne_zero
  have hd := (hinv.pow a).div (hinv.pow b) (by norm_num)
  rwa [one_pow, one_pow, div_one] at hd

private theorem tendsto_pow_sub_inv_ratio {a b : ℕ} (hb : 0 < b) :
    Filter.Tendsto (fun k ↦ (qSeq k ^ a - (qSeq k)⁻¹ ^ a) / (qSeq k ^ b - (qSeq k)⁻¹ ^ b))
      Filter.atTop (nhds ((a : ℝ) / (b : ℝ))) := by
  have hfac (k c : ℕ) : qSeq k ^ c - (qSeq k)⁻¹ ^ c = (qSeq k)⁻¹ ^ c * (qSeq k ^ (2 * c) - 1) := by
    rw [two_mul, pow_add, inv_pow]; field_simp [pow_ne_zero c (qSeq_ne_zero k)]
  have heq (k : ℕ) : (qSeq k ^ a - (qSeq k)⁻¹ ^ a) / (qSeq k ^ b - (qSeq k)⁻¹ ^ b) =
      ((qSeq k)⁻¹ ^ a / (qSeq k)⁻¹ ^ b) * ((qSeq k ^ (2 * a) - 1) / (qSeq k ^ (2 * b) - 1)) := by
    rw [hfac k a, hfac k b, mul_div_mul_comm]
  simp_rw [heq]
  have h := (tendsto_inv_pow_ratio a b).mul (tendsto_geom_sum_ratio (a := 2 * a) (b := 2 * b)
    (by omega))
  rwa [one_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero] at h

private theorem tendsto_sq_add_inv_sq_ratio {a b c d : ℕ} (hab : b ≤ a) (hcd : d < c) :
    Filter.Tendsto (fun k ↦ (qSqSum a k - qSqSum b k) / (qSqSum c k - qSqSum d k))
      Filter.atTop (nhds (((a : ℝ) ^ 2 - (b : ℝ) ^ 2) / ((c : ℝ) ^ 2 - (d : ℝ) ^ 2))) := by
  have heq (k : ℕ) : (qSqSum a k - qSqSum b k) / (qSqSum c k - qSqSum d k) =
      ((qSeq k)⁻¹ ^ (2 * a) / (qSeq k)⁻¹ ^ (2 * c)) *
        ((qSeq k ^ (2 * (a - b)) - 1) / (qSeq k ^ (2 * (c - d)) - 1)) *
        ((qSeq k ^ (2 * (a + b)) - 1) / (qSeq k ^ (2 * (c + d)) - 1)) := by
    rw [real_sq_add_inv_sq_sub (qSeq_ne_zero k) hab, real_sq_add_inv_sq_sub (qSeq_ne_zero k) hcd.le,
      mul_div_mul_comm, mul_div_mul_comm]
  simp_rw [heq]
  have h := ((tendsto_inv_pow_ratio (2 * a) (2 * c)).mul
    (tendsto_geom_sum_ratio (a := 2 * (a - b)) (b := 2 * (c - d)) (by omega))).mul
    (tendsto_geom_sum_ratio (a := 2 * (a + b)) (b := 2 * (c + d)) (by omega))
  rwa [show 1 * (((2 * (a - b) : ℕ) : ℝ) / ((2 * (c - d) : ℕ) : ℝ)) *
      (((2 * (a + b) : ℕ) : ℝ) / ((2 * (c + d) : ℕ) : ℝ)) =
      ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) / ((c : ℝ) ^ 2 - (d : ℝ) ^ 2) by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hab,
      Nat.cast_sub hcd.le, Nat.cast_add a b, Nat.cast_add c d, one_mul,
      mul_div_mul_left _ _ two_ne_zero, mul_div_mul_left _ _ two_ne_zero, div_mul_div_comm]
    congr 1 <;> ring] at h

private theorem soOddCharacter_one_real {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) :
    soOddCharacter (K := ℝ) n lam 1 = (soOddWeylDim n lam : ℝ) := by
  let m : Fin n → ℕ := fun i ↦ 2 * (lam i + glRho n i).toNat + 1
  let s : Fin n → ℕ := fun i ↦ 2 * (n - 1 - (i : ℕ)) + 1
  have hm_cast (i : Fin n) : (m i : ℤ) = (2 • lam + spinOddDoubledRho n) i := by
    simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Int.toNat_of_nonneg (add_nonneg (hlam.2 i) (glRho_nonneg n i)),
      two_smul_add_spinOddDoubledRho]
  have hs_cast (i : Fin n) : (s i : ℤ) = spinOddDoubledRho n i := by
    simp only [s, spinOddDoubledRho_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, ← glRho_apply, glRho_eq_natCast]
  have hm_anti : StrictAnti m := fun i j hij ↦ by
    have := add_lt_add_of_le_of_lt (hlam.1 hij.le) (strictAnti_glRho n hij)
    have := add_nonneg (hlam.2 i) (glRho_nonneg n i)
    have := add_nonneg (hlam.2 j) (glRho_nonneg n j); simp only [m]; omega
  have hs_anti : StrictAnti s := fun i j hij ↦ by
    have : (i : ℕ) < (j : ℕ) := hij; have := j.isLt; simp only [s]; omega
  have hs_pos (i : Fin n) : 0 < s i := by simp only [s]; omega
  let uq (k : ℕ) : Fin n → ℝˣ := fun j ↦ qUnit k ^ s j
  let vq (k : ℕ) : Fin n → ℝˣ := fun i ↦ qUnit k ^ m i
  have hval_sq (k a : ℕ) : (((qUnit k ^ a) ^ 2 : ℝˣ) : ℝ) + ((((qUnit k ^ a)⁻¹ ^ 2 : ℝˣ) : ℝ)) =
      qSqSum a k := by
    simp only [qUnit, qSqSum, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_inv_eq_inv_val,
      ← pow_mul, inv_pow, mul_comm a 2]
  have htrans (k : ℕ) : soOddWeylNum n lam (uq k) = soOddWeylDenom n (vq k) := by
    rw [soOddWeylNum_def, soOddWeylDenom_def, ← Matrix.det_transpose]; congr 1; ext i j
    simp only [Matrix.transpose_apply, soOddWeylMatrix_apply, ← hm_cast, ← hs_cast, uq, vq]
    have h1 : (qUnit k ^ s i) ^ (m j : ℤ) = (qUnit k ^ m j) ^ (s i : ℤ) := by
      rw [zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1, zpow_neg, zpow_neg, h1]
  have hmono {k a b : ℕ} (hab : b < a) : qSqSum b k < qSqSum a k := by
    dsimp only [qSqSum]; rw [← sub_pos, real_sq_add_inv_sq_sub (qSeq_ne_zero k) hab.le]
    have : 0 < qSeq k ^ (2 * (a - b)) - 1 := sub_pos.mpr (one_lt_pow₀ (qSeq_gt_one k) (by omega))
    have : 0 < qSeq k ^ (2 * (a + b)) - 1 := sub_pos.mpr (one_lt_pow₀ (qSeq_gt_one k) (by omega))
    have : 0 < (qSeq k)⁻¹ ^ (2 * a) := pow_pos (inv_pos.mpr (qSeq_pos k)) _
    positivity
  have hden_ne (k : ℕ) : soOddWeylDenom n (uq k) ≠ 0 := by
    rw [soOddWeylDenom_ne_zero_iff, isSOOddRegularTorus_iff]
    refine ⟨fun j hval ↦ ?_, fun i j hval ↦ ?_⟩
    · simp only [uq, qUnit, Units.val_pow_eq_pow_val, Units.val_mk0,
        Units.val_inv_eq_inv_val] at hval
      linarith [one_lt_pow₀ (qSeq_gt_one k) (hs_pos j).ne',
        inv_lt_one_of_one_lt₀ (one_lt_pow₀ (qSeq_gt_one k) (hs_pos j).ne')]
    · dsimp only [uq] at hval; rw [hval_sq, hval_sq] at hval
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hval (hmono (hs_anti hlt)).ne'
      · rfl
      · exact absurd hval (hmono (hs_anti hgt)).ne
  have hchar_eq (k : ℕ) : soOddCharacter (K := ℝ) n lam (fun j ↦ uq k j ^ 2) =
      (∏ i : Fin n, ((qSeq k ^ m i - (qSeq k)⁻¹ ^ m i) / (qSeq k ^ s i - (qSeq k)⁻¹ ^ s i))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, ((qSqSum (m i) k - qSqSum (m j) k) /
          (qSqSum (s i) k - qSqSum (s j) k)) := by
    rw [soOddCharacter_sq_eq_div hlam (hden_ne k), htrans k, soOddWeylDenom_eq_prod,
      soOddWeylDenom_eq_prod, mul_div_mul_comm]
    congr 1
    · rw [← prod_div_distrib]; exact prod_congr rfl fun i _ ↦ by
        simp [vq, uq, qUnit, inv_pow]
    · rw [← prod_div_distrib]; refine prod_congr rfl fun i _ ↦ ?_; rw [← prod_div_distrib]
      exact prod_congr rfl fun j _ ↦ by simp only [vq, uq, hval_sq]
  have hlim_lhs : Filter.Tendsto (fun k ↦ soOddCharacter (K := ℝ) n lam (fun j ↦ uq k j ^ 2))
      Filter.atTop (nhds (soOddCharacter (K := ℝ) n lam 1)) := by
    simp_rw [soOddCharacter_def]
    refine ((continuous_aeval_real (soOddCharPoly n lam)).tendsto _).comp <|
      tendsto_pi_nhds.mpr fun j ↦ ?_
    have h1 : Filter.Tendsto (fun k ↦ ((uq k j ^ 2 : ℝˣ) : ℝ)) Filter.atTop (nhds 1) := by
      simp only [uq, qUnit, Units.val_pow_eq_pow_val, Units.val_mk0]
      simpa using (tendsto_qSeq.pow (s j)).pow 2
    simpa only [Pi.one_apply, Units.val_one, inv_one] using h1.add <| by
      simpa only [Units.val_inv_eq_inv_val, inv_one] using h1.inv₀ one_ne_zero
  rw [tendsto_nhds_unique (hlim_lhs.congr hchar_eq)
      ((tendsto_finsetProd univ fun i _ ↦ tendsto_pow_sub_inv_ratio (hs_pos i)).mul
        (tendsto_finsetProd univ fun i _ ↦ tendsto_finsetProd (Ioi i) fun j hj ↦
          tendsto_sq_add_inv_sq_ratio (hm_anti (mem_Ioi.mp hj)).le (hs_anti (mem_Ioi.mp hj)))),
    soOddWeylDim_eq_prod_div (K := ℝ) hlam, prod_mul_distrib]
  have hm_h (i : Fin n) : (m i : ℝ) / 2 = (lam i : ℝ) + soOddHalfRho ℝ n i := by
    rw [show (m i : ℝ) = ((2 • lam + spinOddDoubledRho n) i : ℤ) by exact_mod_cast hm_cast i,
      two_smul_add_spinOddDoubledRho, soOddHalfRho_eq_add_half]
    simp only [glRho_apply]; push_cast; ring
  have hs_h (i : Fin n) : (s i : ℝ) / 2 = soOddHalfRho ℝ n i := by
    rw [show (s i : ℝ) = (spinOddDoubledRho n i : ℤ) by exact_mod_cast hs_cast i,
      soOddHalfRho_eq_div_two]
  congr 1
  · exact prod_congr rfl fun i _ ↦ by rw [← hm_h i, ← hs_h i]; ring
  · exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ by
      have hne : (s i : ℝ) ^ 2 - (s j : ℝ) ^ 2 ≠ 0 := by
        have : (s j : ℝ) < (s i : ℝ) := by exact_mod_cast hs_anti (mem_Ioi.mp hj)
        have : (0 : ℝ) < (s j : ℝ) := by exact_mod_cast hs_pos j
        nlinarith
      rw [← hm_h i, ← hm_h j, ← hs_h i, ← hs_h j]
      field_simp [hne, show ((s i : ℝ) / 2) ^ 2 - ((s j : ℝ) / 2) ^ 2 ≠ 0 from fun h ↦
        hne (by linarith)]

/-- **Weyl dimension specialization for `SO(2n+1)`**: over any commutative ring `K`, evaluating
`soOddCharacter n lam` at the identity torus `1` yields `(soOddWeylDim n lam : K)`. -/
theorem soOddCharacter_one {K : Type*} [CommRing K] {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) :
    soOddCharacter n lam 1 = (soOddWeylDim n lam : K) := by
  have hz : soOddCharacter (K := ℤ) n lam 1 = (soOddWeylDim n lam : ℤ) :=
    Int.cast_injective (α := ℝ) <| by
      rw [← soOddCharacter_one_eq_intCast (K := ℝ), soOddCharacter_one_real hlam, Int.cast_natCast]
  rw [soOddCharacter_one_eq_intCast, hz, Int.cast_natCast]

end DimensionSpecialization

/-! ## Section 3: Ayyer–Kumari Twisted Type `B_{2k}` Factorization Theorem -/

section TwistedFactorization

/-- Signed halved exponent sequence for Ayyer–Kumari twisted type `Bₙ` factorization:
`l_i ↦ (l_i + 1) / 2` for odd `l_i = λ_i + glRho n i`, and `-(l_i / 2)` for even `l_i`. -/
def soOddTwistedRawExp (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  if (lam i + glRho n i) % 2 = 1 then (lam i + glRho n i + 1) / 2 else -((lam i + glRho n i) / 2)

theorem soOddTwistedRawExp_def (n : ℕ) (lam : Fin n → ℤ) : soOddTwistedRawExp n lam =
    fun i : Fin n ↦ if (lam i + glRho n i) % 2 = 1 then (lam i + glRho n i + 1) / 2
      else -((lam i + glRho n i) / 2) := by rfl

@[simp, grind =] theorem soOddTwistedRawExp_apply (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) :
    soOddTwistedRawExp n lam i = if (lam i + glRho n i) % 2 = 1 then (lam i + glRho n i + 1) / 2
      else -((lam i + glRho n i) / 2) := by rfl

/-- For every odd-orthogonal dominant weight `lam`, `soOddTwistedRawExp n lam` is injective. -/
theorem soOddTwistedRawExp_injective {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) : Function.Injective (soOddTwistedRawExp n lam) := by
  intro i j hij
  have hl_anti : StrictAnti (fun a : Fin n ↦ lam a + glRho n a) := fun _ _ hab ↦
    add_lt_add_of_le_of_lt (hlam.1 hab.le) (strictAnti_glRho n hab)
  have := add_nonneg (hlam.2 i) (glRho_nonneg n i)
  have := add_nonneg (hlam.2 j) (glRho_nonneg n j)
  simp only [soOddTwistedRawExp_apply] at hij
  split_ifs at hij <;> first | omega | exact hl_anti.injective (by omega)

/-- Permutation sorting `soOddTwistedRawExp n lam` into decreasing order. -/
def soOddTwistedPerm (n : ℕ) (lam : Fin n → ℤ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i : Fin n ↦ OrderDual.toDual (soOddTwistedRawExp n lam i)

theorem soOddTwistedPerm_def (n : ℕ) (lam : Fin n → ℤ) : soOddTwistedPerm n lam =
    Tuple.sort fun i : Fin n ↦ OrderDual.toDual (soOddTwistedRawExp n lam i) := by rfl

/-- Sorting `soOddTwistedRawExp n lam` by `soOddTwistedPerm n lam` is strictly decreasing. -/
theorem strictAnti_soOddTwistedRawExp_comp_perm {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) :
    StrictAnti (soOddTwistedRawExp n lam ∘ ⇑(soOddTwistedPerm n lam)) :=
  (show Antitone (soOddTwistedRawExp n lam ∘ ⇑(soOddTwistedPerm n lam)) from fun _ _ hij ↦
    Tuple.monotone_sort (fun i ↦ OrderDual.toDual (soOddTwistedRawExp n lam i)) hij
  ).strictAnti_of_injective ((soOddTwistedRawExp_injective hlam).comp (Equiv.injective _))

/-- At the zero weight in rank `2k`, sorting `soOddTwistedRawExp (2 * k) 0` yields `k - i`. -/
theorem soOddTwistedRawExp_zero_comp_perm (k : ℕ) (i : Fin (2 * k)) :
    soOddTwistedRawExp (2 * k) 0 (soOddTwistedPerm (2 * k) 0 i) = (k : ℤ) - i := by
  let pFun : Fin (2 * k) → Fin (2 * k) := fun a ↦
    if ha : a.val < k then ⟨2 * a.val, by omega⟩ else ⟨4 * k - 1 - 2 * a.val, by omega⟩
  have hval (a : Fin (2 * k)) : soOddTwistedRawExp (2 * k) 0 (pFun a) = (k : ℤ) - a := by
    dsimp only [pFun]; split_ifs with ha
    · simp only [soOddTwistedRawExp_apply, Pi.zero_apply, zero_add, glRho_apply]
      rw [show ((2 * k : ℕ) - 1 - (2 * a.val : ℕ) : ℤ) % 2 = 1 by omega]; simp; omega
    · simp only [soOddTwistedRawExp_apply, Pi.zero_apply, zero_add, glRho_apply]
      have := a.isLt
      have hne : ((2 * k : ℕ) - 1 - (4 * k - 1 - 2 * a.val : ℕ) : ℤ) % 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]; omega
  have hanti : StrictAnti (soOddTwistedRawExp (2 * k) 0 ∘ pFun) := fun a b hab ↦ by
    simp only [Function.comp_apply, hval]; have : (a : ℕ) < (b : ℕ) := hab; omega
  let p : Equiv.Perm (Fin (2 * k)) := Equiv.ofBijective pFun
    (Finite.injective_iff_bijective.mp fun _ _ hab ↦
      hanti.injective (congrArg (soOddTwistedRawExp (2 * k) 0) hab))
  rw [(strictAnti_soOddTwistedRawExp_comp_perm (isSOOddDominantWeight_zero (2 * k))).perm_eq
    (τ₂ := p) hanti]; exact hval i

/-- Bare `Fin n → ℤ` weight tuple from sorting `soOddTwistedRawExp` and subtracting `glRho`. -/
def soOddTwistedGLTuple (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) : ℤ :=
  soOddTwistedRawExp n lam (soOddTwistedPerm n lam i) - glRho n i

theorem soOddTwistedGLTuple_def (n : ℕ) (lam : Fin n → ℤ) : soOddTwistedGLTuple n lam =
    fun i : Fin n ↦ soOddTwistedRawExp n lam (soOddTwistedPerm n lam i) - glRho n i := by rfl

@[simp, grind =] theorem soOddTwistedGLTuple_apply (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) :
    soOddTwistedGLTuple n lam i =
      soOddTwistedRawExp n lam (soOddTwistedPerm n lam i) - glRho n i := by rfl

/-- `soOddTwistedGLTuple n lam` is weakly decreasing whenever `lam` is `SO(2n+1)` dominant. -/
theorem antitone_soOddTwistedGLTuple {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSOOddDominantWeight n lam) : Antitone (soOddTwistedGLTuple n lam) := by
  intro i j hij
  have hgap : ∀ {a b : Fin n}, a ≤ b →
      soOddTwistedRawExp n lam (soOddTwistedPerm n lam b) + ((b : ℤ) - (a : ℤ)) ≤
        soOddTwistedRawExp n lam (soOddTwistedPerm n lam a) := by
    intro a b hab; obtain ⟨b, hb⟩ := b; simp only [Fin.le_def] at hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ r har ih =>
      have := strictAnti_soOddTwistedRawExp_comp_perm hlam
        (show (⟨r, by omega⟩ : Fin n) < ⟨r + 1, hb⟩ by simp)
      have hih := ih (by omega); simp only [Function.comp_apply] at this; push_cast at hih ⊢; omega
  have := hgap hij; simp only [soOddTwistedGLTuple_apply, glRho_apply]; omega

/-- At the zero weight in rank `2k`, `soOddTwistedGLTuple (2 * k) 0` is constant `1 - k`. -/
theorem soOddTwistedGLTuple_zero (k : ℕ) (i : Fin (2 * k)) :
    soOddTwistedGLTuple (2 * k) 0 i = 1 - (k : ℤ) := by
  rw [soOddTwistedGLTuple_apply, soOddTwistedRawExp_zero_comp_perm, glRho_apply]; push_cast; ring

/-- Canonical `DominantWeight (2 * k)` associated to `lam` in Ayyer–Kumari factorization. -/
def soOddTwistedGLWeight (k : ℕ) (lam : Fin (2 * k) → ℤ)
    (hlam : IsSOOddDominantWeight (2 * k) lam) : DominantWeight (2 * k) :=
  ⟨soOddTwistedGLTuple (2 * k) lam, antitone_soOddTwistedGLTuple hlam⟩

@[simp] theorem soOddTwistedGLWeight_val (k : ℕ) (lam : Fin (2 * k) → ℤ)
    (hlam : IsSOOddDominantWeight (2 * k) lam) :
    (soOddTwistedGLWeight k lam hlam).1 = soOddTwistedGLTuple (2 * k) lam := by rfl

/-- Number of indices `i : Fin n` with `lam i + glRho n i` even. -/
def soOddTwistedEvenCount (n : ℕ) (lam : Fin n → ℤ) : ℕ :=
  (univ.filter fun i : Fin n ↦ (lam i + glRho n i) % 2 = 0).card

theorem soOddTwistedEvenCount_def (n : ℕ) (lam : Fin n → ℤ) : soOddTwistedEvenCount n lam =
    (univ.filter fun i : Fin n ↦ (lam i + glRho n i) % 2 = 0).card := by rfl

/-- Exact sign `∈ {±1}` in the Ayyer–Kumari twisted `B_{2k}` factorization theorem. -/
def soOddTwistedSign (k : ℕ) (lam : Fin (2 * k) → ℤ) : ℤˣ :=
  ((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) lam * Equiv.Perm.sign (soOddTwistedPerm (2 * k) lam)) *
    ((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) 0 * Equiv.Perm.sign (soOddTwistedPerm (2 * k) 0))

theorem soOddTwistedSign_def (k : ℕ) (lam : Fin (2 * k) → ℤ) : soOddTwistedSign k lam =
    ((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) lam *
      Equiv.Perm.sign (soOddTwistedPerm (2 * k) lam)) *
    ((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) 0 *
      Equiv.Perm.sign (soOddTwistedPerm (2 * k) 0)) := by rfl

@[simp] theorem soOddTwistedSign_zero (k : ℕ) : soOddTwistedSign k 0 = 1 := by
  rw [soOddTwistedSign_def, Int.units_mul_self]

/-- Balanced order-2 torus element of `SO(4k+1)`: `1` on `i < k` and `-1` on `i ≥ k`. -/
def soOddOrderTwoTorus (k : ℕ) : Fin (2 * k) → ℂˣ := fun i ↦ if i.val < k then 1 else -1

theorem soOddOrderTwoTorus_def (k : ℕ) :
    soOddOrderTwoTorus k = fun i : Fin (2 * k) ↦ if i.val < k then 1 else -1 := by rfl

@[simp] theorem soOddOrderTwoTorus_apply_lt {k : ℕ} {i : Fin (2 * k)} (hi : i.val < k) :
    soOddOrderTwoTorus k i = 1 := by simp [soOddOrderTwoTorus, hi]

@[simp] theorem soOddOrderTwoTorus_apply_ge {k : ℕ} {i : Fin (2 * k)} (hi : k ≤ i.val) :
    soOddOrderTwoTorus k i = -1 := by simp [soOddOrderTwoTorus, Nat.not_lt.mpr hi]

/-- Twisted torus curve in `SO(4k+1)`: `w` on the first `k` coordinates and `-w` on the last `k`. -/
def soOddTwistedTorus (k : ℕ) (w : Fin k → ℂˣ) : Fin (2 * k) → ℂˣ :=
  fun i ↦ if h : i.val < k then w ⟨i.val, h⟩ else -(w ⟨i.val - k, by omega⟩)

theorem soOddTwistedTorus_def (k : ℕ) (w : Fin k → ℂˣ) : soOddTwistedTorus k w = fun i : Fin (2 * k)
    ↦ if h : i.val < k then w ⟨i.val, h⟩ else -(w ⟨i.val - k, by omega⟩) := by rfl

@[simp] theorem soOddTwistedTorus_one (k : ℕ) : soOddTwistedTorus k 1 = soOddOrderTwoTorus k := by
  ext i; simp only [soOddTwistedTorus, soOddOrderTwoTorus, Pi.one_apply]; split_ifs <;> rfl

/-- Paired `GL(2k, ℂ)` torus coordinates `(u⁴, u⁻⁴)` associated to `u : Fin k → ℂˣ`. -/
def soOddTwistedGLCoords (k : ℕ) (u : Fin k → ℂˣ) : Fin (2 * k) → ℂˣ :=
  fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ ^ 4 else (u ⟨i.val - k, by omega⟩ ^ 4)⁻¹

theorem soOddTwistedGLCoords_def (k : ℕ) (u : Fin k → ℂˣ) : soOddTwistedGLCoords k u =
    fun i : Fin (2 * k) ↦
      if h : i.val < k then u ⟨i.val, h⟩ ^ 4 else (u ⟨i.val - k, by omega⟩ ^ 4)⁻¹ := by rfl

private noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private abbrev diffOdd (u : ℂˣ) (l : ℤ) : ℂ :=
  ((u ^ (2 * l + 1) : ℂˣ) : ℂ) - ((u ^ (-(2 * l + 1)) : ℂˣ) : ℂ)

private theorem complex_I_zpow_odd (l : ℤ) :
    Complex.I ^ (2 * l + 1) = Complex.I * (-1 : ℂ) ^ l := by
  rw [zpow_add₀ Complex.I_ne_zero, zpow_one, zpow_mul,
    show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by simp [sq], mul_comm]

private theorem complex_I_zpow_neg_odd (l : ℤ) :
    Complex.I ^ (-(2 * l + 1)) = -(Complex.I * (-1 : ℂ) ^ l) := by
  rw [zpow_neg, complex_I_zpow_odd, mul_inv, Complex.inv_I, ← zpow_neg,
    show (-1 : ℂ) ^ (-l) = (-1 : ℂ) ^ l by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]]; ring

private noncomputable def twistedLiftU (k : ℕ) (u : Fin k → ℂˣ) : Fin (2 * k) → ℂˣ :=
  fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ else unitI * u ⟨i.val - k, by omega⟩

private theorem twistedLiftU_sq (k : ℕ) (u : Fin k → ℂˣ) :
    (fun i : Fin (2 * k) ↦ twistedLiftU k u i ^ 2) = soOddTwistedTorus k (fun j ↦ u j ^ 2) := by
  ext i; simp only [twistedLiftU, soOddTwistedTorus]; split_ifs
  · rfl
  · simp [unitI, sq]; linear_combination (u ⟨i.val - k, by omega⟩ : ℂ) ^ 2 * Complex.I_mul_I

private theorem prod_soOddTwistedGLCoords (k : ℕ) (u : Fin k → ℂˣ) :
    ∏ i : Fin (2 * k), soOddTwistedGLCoords k u i = 1 := by
  let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (by omega)
  rw [(Fintype.prod_equiv e (fun i ↦ soOddTwistedGLCoords k u (e i))
      (soOddTwistedGLCoords k u) fun _ ↦ rfl).symm, Fin.prod_univ_add,
    prod_congr rfl (fun j _ ↦ show soOddTwistedGLCoords k u (e (Fin.castAdd k j)) = u j ^ 4 by
      simp [e, soOddTwistedGLCoords, j.isLt]),
    prod_congr rfl (fun j _ ↦ show soOddTwistedGLCoords k u (e (Fin.natAdd k j)) = (u j ^ 4)⁻¹ by
      simp [e, soOddTwistedGLCoords]), ← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ mul_inv_cancel _

private noncomputable def twistedColOp (k : ℕ) (u : Fin k → ℂˣ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := Matrix.of fun r c ↦
  if hr : r.val < k then
    if hc : c.val < k then if r.val = c.val then (u ⟨c.val, hc⟩ : ℂ) / 2 else 0
    else if r.val = c.val - k then -((((u ⟨c.val - k, by omega⟩)⁻¹ : ℂˣ) : ℂ) / 2) else 0
  else if hc : c.val < k then
    if r.val - k = c.val then Complex.I * (u ⟨c.val, hc⟩ : ℂ) / 2 else 0
  else if r.val = c.val then Complex.I * (((u ⟨c.val - k, by omega⟩)⁻¹ : ℂˣ) : ℂ) / 2 else 0

private theorem twisted_entry_core (u : ℂˣ) (l : ℤ) :
    diffOdd u l * ((u : ℂ) / 2) + diffOdd (unitI * u) l * (Complex.I * (u : ℂ) / 2) =
      (if l % 2 = 0 then (-1 : ℂ) else 1) *
        ((u ^ 4) ^ (if l % 2 = 1 then (l + 1) / 2 else -(l / 2)) : ℂˣ) := by
  have hb : diffOdd (unitI * u) l =
      Complex.I * (-1 : ℂ) ^ l * ((u : ℂ) ^ (2 * l + 1) + (u : ℂ) ^ (-(2 * l + 1))) := by
    simp only [diffOdd, mul_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, unitI, Units.val_mk0,
      complex_I_zpow_odd, complex_I_zpow_neg_odd]; ring
  rw [hb]; simp only [diffOdd, Units.val_zpow_eq_zpow_val]
  rcases Int.even_or_odd l with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hneg : (-1 : ℂ) ^ l = 1 := by rw [hr, show r + r = 2 * r by omega, zpow_mul]; simp
    simp only [show l % 2 = 0 by omega, ↓reduceIte, show -(l / 2) = -r by omega, hneg]
    calc _ = -((u : ℂ) ^ (-(2 * l + 1)) * (u : ℂ)) := by
          linear_combination
            ((u : ℂ) ^ (2 * l + 1) + (u : ℂ) ^ (-(2 * l + 1))) * (u : ℂ) / 2 * Complex.I_mul_I
      _ = (-1 : ℂ) * (((u ^ 4 : ℂˣ) : ℂ) ^ (-r)) := by
          rw [← zpow_add_one₀ u.ne_zero, show -(2 * l + 1) + 1 = (4 : ℤ) * (-r) by omega,
            zpow_mul, neg_one_mul, Units.val_pow_eq_pow_val]; norm_cast
  · have hneg : (-1 : ℂ) ^ l = -1 := by
      rw [hr, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; simp
    simp only [show l % 2 = 1 by omega, ↓reduceIte, show (l + 1) / 2 = r + 1 by omega, hneg]
    calc _ = (u : ℂ) ^ (2 * l + 1) * (u : ℂ) := by
          linear_combination
            -((u : ℂ) ^ (2 * l + 1) + (u : ℂ) ^ (-(2 * l + 1))) * (u : ℂ) / 2 * Complex.I_mul_I
      _ = 1 * (((u ^ 4 : ℂˣ) : ℂ) ^ (r + 1)) := by
          rw [← zpow_add_one₀ u.ne_zero, show (2 * l + 1) + 1 = (4 : ℤ) * (r + 1) by omega,
            zpow_mul, one_mul, Units.val_pow_eq_pow_val]; norm_cast

private theorem twisted_entry_second (u : ℂˣ) (l : ℤ) :
    diffOdd u l * (-(((u⁻¹ : ℂˣ) : ℂ) / 2)) +
        diffOdd (unitI * u) l * (Complex.I * ((u⁻¹ : ℂˣ) : ℂ) / 2) =
      (if l % 2 = 0 then (-1 : ℂ) else 1) *
        (((u ^ 4)⁻¹) ^ (if l % 2 = 1 then (l + 1) / 2 else -(l / 2)) : ℂˣ) := by
  have h := twisted_entry_core u⁻¹ l
  rw [show diffOdd u⁻¹ l = -diffOdd u l by
      simp only [diffOdd, inv_zpow, ← zpow_neg, neg_neg]; ring,
    show diffOdd (unitI * u⁻¹) l = diffOdd (unitI * u) l by
      simp only [diffOdd, mul_zpow, inv_zpow, ← zpow_neg, neg_neg, Units.val_mul,
        Units.val_zpow_eq_zpow_val, unitI, Units.val_mk0, complex_I_zpow_odd,
        complex_I_zpow_neg_odd]; ring,
    show (u⁻¹ : ℂˣ) ^ 4 = (u ^ 4)⁻¹ from inv_pow u 4] at h
  simpa only [neg_mul, mul_neg] using h

private theorem soOddWeylMatrix_mul_twistedColOp (k : ℕ) (lam : Fin (2 * k) → ℤ)
    (u : Fin k → ℂˣ) :
    soOddWeylMatrix (2 * k) (2 • lam + spinOddDoubledRho (2 * k)) (twistedLiftU k u) *
        twistedColOp k u = Matrix.of fun i c ↦
      (if (lam i + glRho (2 * k) i) % 2 = 0 then (-1 : ℂ) else 1) *
        glAlternantMatrix (2 * k) (soOddTwistedRawExp (2 * k) lam)
          (soOddTwistedGLCoords k u) i c := by
  have hsum {f g : Fin (2 * k) → ℂ} {r1 r2 : Fin (2 * k)} (hne : r1 ≠ r2)
      (hg : ∀ r, r ≠ r1 → r ≠ r2 → g r = 0) : ∑ r, f r * g r = f r1 * g r1 + f r2 * g r2 :=
    sum_eq_add r1 r2 hne (fun r _ ⟨h1, h2⟩ ↦ by rw [hg r h1 h2, mul_zero])
      (fun h ↦ absurd (mem_univ r1) h) (fun h ↦ absurd (mem_univ r2) h)
  ext i c; rw [Matrix.mul_apply, Matrix.of_apply, glAlternantMatrix_apply]
  have hcast := two_smul_add_spinOddDoubledRho lam i
  by_cases hc : c.val < k
  · let r1 : Fin (2 * k) := ⟨c.val, by omega⟩; let r2 : Fin (2 * k) := ⟨c.val + k, by omega⟩
    rw [hsum (r1 := r1) (r2 := r2) (by intro h; simp [Fin.ext_iff, r1, r2] at h; omega)
      fun r h1 h2 ↦ by
        simp only [twistedColOp, Matrix.of_apply, hc, ↓reduceDIte]
        split_ifs with _ hEq hEq2 <;> first | rfl | exact absurd (Fin.ext (by omega)) h1 |
          exact absurd (Fin.ext (by dsimp [r2]; omega)) h2]
    have hge : ¬ (r2.val < k) := by dsimp [r2]; omega
    simp only [twistedColOp, twistedLiftU, Matrix.of_apply, r1, r2, hc, hge, ↓reduceDIte,
      ↓reduceIte, Nat.add_sub_cancel, soOddWeylMatrix_apply, hcast]
    simpa only [diffOdd, soOddTwistedRawExp_apply, soOddTwistedGLCoords, hc, ↓reduceDIte] using
      twisted_entry_core (u ⟨c.val, hc⟩) (lam i + glRho (2 * k) i)
  · let r1 : Fin (2 * k) := ⟨c.val - k, by omega⟩
    rw [hsum (r1 := r1) (r2 := c) (by intro h; simp [Fin.ext_iff, r1] at h; omega)
      fun r h1 h2 ↦ by
        simp only [twistedColOp, Matrix.of_apply, hc, ↓reduceDIte]
        split_ifs with _ hEq hEq2 <;> first | rfl | exact absurd (Fin.ext hEq) h1 |
          exact absurd (Fin.ext hEq2) h2]
    have hr1 : r1.val < k := by dsimp [r1]; omega
    simp only [twistedColOp, twistedLiftU, Matrix.of_apply, r1, hc, hr1, ↓reduceDIte, ↓reduceIte,
      soOddWeylMatrix_apply, hcast]
    simpa only [diffOdd, soOddTwistedRawExp_apply, soOddTwistedGLCoords, hc, ↓reduceDIte] using
      twisted_entry_second (u ⟨c.val - k, by omega⟩) (lam i + glRho (2 * k) i)

private theorem soOddWeylNum_twisted_mul_det (k : ℕ) (lam : Fin (2 * k) → ℤ) (u : Fin k → ℂˣ) :
    soOddWeylNum (2 * k) lam (twistedLiftU k u) * (twistedColOp k u).det =
      ((((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) lam *
          Equiv.Perm.sign (soOddTwistedPerm (2 * k) lam)) : ℤˣ) : ℂ) *
        glWeylNum (2 * k) (soOddTwistedGLTuple (2 * k) lam) (soOddTwistedGLCoords k u) := by
  have hev : (∏ i : Fin (2 * k), if (lam i + glRho (2 * k) i) % 2 = 0 then (-1 : ℂ) else 1) =
      (((-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) lam : ℤˣ) : ℂ) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, soOddTwistedEvenCount_def]; simp
  rw [soOddWeylNum_def, ← Matrix.det_mul, soOddWeylMatrix_mul_twistedColOp, Matrix.det_mul_column,
    hev]
  set σ := soOddTwistedPerm (2 * k) lam
  set M := glAlternantMatrix (2 * k) (soOddTwistedRawExp (2 * k) lam) (soOddTwistedGLCoords k u)
  have hM : M.det = (Equiv.Perm.sign σ : ℂ) * (M.submatrix σ id).det := by
    rw [show (M.submatrix σ id).det = (Equiv.Perm.sign σ : ℂ) * M.det by
        simpa using Matrix.det_permute σ M, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self]; simp
  rw [hM, show M.submatrix σ id = glAlternantMatrix (2 * k)
      (soOddTwistedGLTuple (2 * k) lam + glRho (2 * k)) (soOddTwistedGLCoords k u) by
      ext i j; simp [M, σ], ← glWeylNum_def]
  simp only [Units.val_mul, Int.cast_mul, mul_assoc]

private theorem glWeylNum_zero_twisted (k : ℕ) (u : Fin k → ℂˣ) :
    glWeylNum (2 * k) (soOddTwistedGLTuple (2 * k) 0) (soOddTwistedGLCoords k u) =
      glWeylDenom (2 * k) (soOddTwistedGLCoords k u) := by
  rw [glWeylNum_def, glWeylDenom_def,
    show glAlternantMatrix (2 * k) (soOddTwistedGLTuple (2 * k) 0 + glRho (2 * k))
        (soOddTwistedGLCoords k u) = Matrix.of fun i j ↦
          ((soOddTwistedGLCoords k u j ^ (1 - (k : ℤ)) : ℂˣ) : ℂ) *
            glAlternantMatrix (2 * k) (glRho (2 * k)) (soOddTwistedGLCoords k u) i j by
      ext i j; simp only [glAlternantMatrix_apply, Matrix.of_apply, Pi.add_apply,
        soOddTwistedGLTuple_zero, zpow_add, Units.val_mul],
    Matrix.det_mul_row, show (∏ j : Fin (2 * k),
        ((soOddTwistedGLCoords k u j ^ (1 - (k : ℤ)) : ℂˣ) : ℂ)) = 1 by
      rw [← Units.coe_prod, prod_zpow, prod_soOddTwistedGLCoords, one_zpow, Units.val_one], one_mul]

/-- Division-free form of the Ayyer–Kumari twisted `B_{2k}` factorization theorem over `ℂ`,
holding identically for every `u : Fin k → ℂˣ`. -/
theorem soOddCharacter_soOddTwistedTorus_sq_mul_glWeylDenom (k : ℕ) {lam : Fin (2 * k) → ℤ}
    (hlam : IsSOOddDominantWeight (2 * k) lam) (u : Fin k → ℂˣ) :
    soOddCharacter (2 * k) lam (soOddTwistedTorus k (fun j ↦ u j ^ 2)) *
        glWeylDenom (2 * k) (soOddTwistedGLCoords k u) =
      (soOddTwistedSign k lam : ℂ) *
        (rationalWeylFDRep ℂ (2 * k) (soOddTwistedGLWeight k lam hlam)).character
          (diagGL (soOddTwistedGLCoords k u)) * glWeylDenom (2 * k) (soOddTwistedGLCoords k u) := by
  set s0 : ℤˣ := (-1 : ℤˣ) ^ soOddTwistedEvenCount (2 * k) 0 *
    Equiv.Perm.sign (soOddTwistedPerm (2 * k) 0)
  have hden_mul : soOddWeylDenom (2 * k) (twistedLiftU k u) * (twistedColOp k u).det =
      (s0 : ℂ) * glWeylDenom (2 * k) (soOddTwistedGLCoords k u) := by
    rw [← soOddWeylNum_zero, soOddWeylNum_twisted_mul_det, glWeylNum_zero_twisted]
  have hmul := congrArg (fun z ↦ (s0 : ℂ) * (z * (twistedColOp k u).det))
    (soOddCharacter_mul_soOddWeylDenom hlam (twistedLiftU k u))
  rw [twistedLiftU_sq, mul_assoc, hden_mul, soOddWeylNum_twisted_mul_det] at hmul
  have hs0_sq : (s0 : ℂ) * (s0 : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  set χ := soOddCharacter (2 * k) lam (soOddTwistedTorus k fun j ↦ u j ^ 2)
  set Δ := glWeylDenom (2 * k) (soOddTwistedGLCoords k u)
  rw [show (s0 : ℂ) * (χ * ((s0 : ℂ) * Δ)) = χ * Δ by linear_combination χ * Δ * hs0_sq] at hmul
  rw [hmul, mul_assoc, char_rationalWeylFDRep_diagGL_mul_glWeylDenom
      (soOddTwistedGLWeight k lam hlam) (soOddTwistedGLCoords k u),
    soOddTwistedGLWeight_val, soOddTwistedSign_def]
  simp only [s0, Units.val_mul, Int.cast_mul]; ring

private theorem zpow_qSeq_inj {d : ℤ} (hd : d ≠ 0) :
    Function.Injective (fun m : ℕ ↦ (qSeq m) ^ d) := by
  have hanti : StrictAnti qSeq := fun a b hab ↦ add_lt_add_right
    (inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)) 1
  intro a b hab; by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  dsimp only at hab
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hneg.le
    rw [hn, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at hab
    exact (pow_lt_pow_left₀ (hanti hlt) (qSeq_pos b).le (by omega)).ne' (inv_injective hab)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    rw [hn, zpow_natCast, zpow_natCast] at hab
    exact (pow_lt_pow_left₀ (hanti hlt) (qSeq_pos b).le (by omega)).ne' hab

private noncomputable def twistedPerturb (k : ℕ) (u : Fin k → ℂˣ) (m : ℕ) : Fin k → ℂˣ :=
  fun j ↦ u j * Units.mk0 ((qSeq m : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (qSeq_ne_zero m)) ^
    (j.val + 1)

private theorem eventually_glWeylDenom_ne_zero_twisted (k : ℕ) (u : Fin k → ℂˣ) :
    ∀ᶠ m in Filter.atTop,
      glWeylDenom (2 * k) (soOddTwistedGLCoords k (twistedPerturb k u m)) ≠ 0 := by
  let t (m : ℕ) := soOddTwistedGLCoords k (twistedPerturb k u m)
  let t₀ := soOddTwistedGLCoords k u
  let dExp : Fin (2 * k) → ℤ := fun i ↦
    if i.val < k then 4 * ((i.val : ℤ) + 1) else -(4 * (((i.val - k : ℕ) : ℤ) + 1))
  have hd_inj : Function.Injective dExp := fun a b hab ↦ by
    simp only [dExp] at hab; split_ifs at hab <;> exact Fin.ext (by omega)
  have hnorm (m : ℕ) (i : Fin (2 * k)) : ‖(t m i : ℂ)‖ = ‖(t₀ i : ℂ)‖ * qSeq m ^ dExp i := by
    by_cases hi : i.val < k <;> simp only [t, t₀, soOddTwistedGLCoords, twistedPerturb, hi,
      ↓reduceDIte, dExp, ↓reduceIte, mul_pow, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (qSeq_pos m).le]
    · rw [← pow_mul, ← zpow_natCast]; congr 2; push_cast; ring
    · rw [← pow_mul, show (i.val - k + 1) * 4 = 4 * (i.val - k + 1) by omega,
        show (-(4 * (((i.val - k : ℕ) : ℤ) + 1)) : ℤ) = -((4 * (i.val - k + 1) : ℕ) : ℤ) by
          push_cast; ring, zpow_neg, zpow_natCast]
  have hpair (i j : Fin (2 * k)) (hij : i ≠ j) : ∀ᶠ m in Filter.atTop, t m i ≠ t m j := by
    have hinj := zpow_qSeq_inj (sub_ne_zero.mpr fun h ↦ hij (hd_inj h))
    have hev : ∀ᶠ m in Filter.atTop,
        qSeq m ^ (dExp i - dExp j) ≠ ‖(t₀ j : ℂ)‖ / ‖(t₀ i : ℂ)‖ := by
      by_cases hex : ∃ m₀, qSeq m₀ ^ (dExp i - dExp j) = ‖(t₀ j : ℂ)‖ / ‖(t₀ i : ℂ)‖
      · obtain ⟨m₀, hm₀⟩ := hex
        exact Filter.eventually_atTop.mpr ⟨m₀ + 1, fun m hm h ↦
          (Nat.ne_of_gt hm) (hinj (h.trans hm₀.symm))⟩
      · exact Filter.Eventually.of_forall fun m h ↦ hex ⟨m, h⟩
    refine hev.mono fun m hm heq ↦ hm ?_
    have hn := congrArg (fun z : ℂˣ ↦ ‖(z : ℂ)‖) heq; rw [hnorm, hnorm] at hn
    rw [zpow_sub₀ (qSeq_ne_zero m), eq_div_iff (norm_ne_zero_iff.mpr (t₀ i).ne_zero)]
    field_simp [zpow_ne_zero (dExp j) (qSeq_ne_zero m)] at hn ⊢; linarith
  exact (Filter.eventually_all.mpr fun p : Fin (2 * k) × Fin (2 * k) ↦
    if hp : p.1 = p.2 then Filter.Eventually.of_forall fun _ h ↦ absurd hp h
    else (hpair p.1 p.2 hp).mono fun _ hm _ ↦ hm).mono fun m hm ↦
    (glWeylDenom_ne_zero_iff (2 * k) _).mpr fun a b hab ↦ by_contra fun hne ↦ hm (a, b) hne hab

/-- **Ayyer–Kumari Twisted Type `B_{2k}` Character Factorization Theorem** (square-root torus
form): for every `k : ℕ`, dominant weight `lam`, and `u : Fin k → ℂˣ`, the `SO(4k+1)` Weyl
character on `(u², -u²)` equals `soOddTwistedSign k lam` times the character of
`rationalWeylFDRep ℂ (2 * k)` of weight `soOddTwistedGLWeight k lam hlam` at
`diagGL (u⁴, u⁻⁴)`. -/
theorem soOddCharacter_soOddTwistedTorus_sq (k : ℕ) {lam : Fin (2 * k) → ℤ}
    (hlam : IsSOOddDominantWeight (2 * k) lam) (u : Fin k → ℂˣ) :
    soOddCharacter (2 * k) lam (fun i : Fin (2 * k) ↦
          if h : i.val < k then u ⟨i.val, h⟩ ^ 2 else -(u ⟨i.val - k, by omega⟩ ^ 2)) =
      (soOddTwistedSign k lam : ℂ) *
        (rationalWeylFDRep ℂ (2 * k) (soOddTwistedGLWeight k lam hlam)).character
          (diagGL fun i : Fin (2 * k) ↦
            if h : i.val < k then u ⟨i.val, h⟩ ^ 4 else (u ⟨i.val - k, by omega⟩ ^ 4)⁻¹) := by
  have hum_lim (j : Fin k) :
      Filter.Tendsto (fun m ↦ (twistedPerturb k u m j : ℂ)) Filter.atTop (nhds (u j : ℂ)) := by
    have hq : Filter.Tendsto (fun m ↦ ((qSeq m : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp tendsto_qSeq
    simpa [twistedPerturb] using tendsto_const_nhds.mul (hq.pow (j.val + 1))
  have heq_ev := (eventually_glWeylDenom_ne_zero_twisted k u).mono fun m hm ↦
    mul_right_cancel₀ hm
      (soOddCharacter_soOddTwistedTorus_sq_mul_glWeylDenom k hlam (twistedPerturb k u m))
  have hlim_l := tendsto_soOddCharacter lam (F := Filter.atTop)
    (γ := fun m ↦ soOddTwistedTorus k (fun j ↦ twistedPerturb k u m j ^ 2))
    (x₀ := soOddTwistedTorus k (fun j ↦ u j ^ 2)) fun i ↦ by
      simp only [soOddTwistedTorus]; split_ifs with h
      · simpa only [Units.val_pow_eq_pow_val] using (hum_lim ⟨i.val, h⟩).pow 2
      · simpa only [Units.val_neg, Units.val_pow_eq_pow_val] using
          ((hum_lim ⟨i.val - k, by omega⟩).pow 2).neg
  have hlim_r := tendsto_const_nhds (x := (soOddTwistedSign k lam : ℂ)).mul
    (tendsto_char_rationalWeylFDRep_diagGL (soOddTwistedGLWeight k lam hlam)
      (γ := fun m ↦ soOddTwistedGLCoords k (twistedPerturb k u m))
      (t₀ := soOddTwistedGLCoords k u) fun i ↦ by
      simp only [soOddTwistedGLCoords]; split_ifs with h
      · simpa only [Units.val_pow_eq_pow_val] using (hum_lim ⟨i.val, h⟩).pow 4
      · simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] using
          ((hum_lim ⟨i.val - k, by omega⟩).pow 4).inv₀
            (pow_ne_zero 4 (u ⟨i.val - k, by omega⟩).ne_zero))
  exact tendsto_nhds_unique (hlim_l.congr' heq_ev) hlim_r

/-- **Ayyer–Kumari Twisted Type `B_{2k}` Character Factorization Theorem** (arbitrary torus `w`):
`soOddCharacter (2 * k) lam (soOddTwistedTorus k w)` equals `soOddTwistedSign k lam` times the
character of `rationalWeylFDRep ℂ (2 * k)` at `diagGL (w², w⁻²)`. -/
theorem soOddCharacter_soOddTwistedTorus (k : ℕ) {lam : Fin (2 * k) → ℤ}
    (hlam : IsSOOddDominantWeight (2 * k) lam) (w : Fin k → ℂˣ) :
    soOddCharacter (2 * k) lam (soOddTwistedTorus k w) =
      (soOddTwistedSign k lam : ℂ) *
        (rationalWeylFDRep ℂ (2 * k) (soOddTwistedGLWeight k lam hlam)).character
          (diagGL fun i : Fin (2 * k) ↦
            if h : i.val < k then w ⟨i.val, h⟩ ^ 2 else (w ⟨i.val - k, by omega⟩ ^ 2)⁻¹) := by
  have hsq (j : Fin k) : ∃ u : ℂˣ, u ^ 2 = w j := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w j : ℂ) zero_lt_two
    exact ⟨Units.mk0 z fun h ↦ (w j).ne_zero (by rw [← hz, h, zero_pow two_ne_zero]),
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using hz)⟩
  choose u hu using hsq
  rw [show soOddTwistedTorus k w = fun i : Fin (2 * k) ↦
        if h : i.val < k then u ⟨i.val, h⟩ ^ 2 else -(u ⟨i.val - k, by omega⟩ ^ 2) by
        ext i; simp only [soOddTwistedTorus]; split_ifs with h <;> simp [hu],
      show (fun i : Fin (2 * k) ↦
        if h : i.val < k then w ⟨i.val, h⟩ ^ 2 else (w ⟨i.val - k, by omega⟩ ^ 2)⁻¹) =
        fun i : Fin (2 * k) ↦
          if h : i.val < k then u ⟨i.val, h⟩ ^ 4 else (u ⟨i.val - k, by omega⟩ ^ 4)⁻¹ by
        ext i; split_ifs with h <;> rw [← hu, ← pow_mul]]
  exact soOddCharacter_soOddTwistedTorus_sq k hlam u

/-- **Order-2 specialization**: evaluating `soOddCharacter (2 * k) lam` at `soOddOrderTwoTorus k`
equals `soOddTwistedSign k lam * weylDimension (soOddTwistedGLWeight k lam hlam)`. -/
theorem soOddCharacter_soOddOrderTwoTorus (k : ℕ) {lam : Fin (2 * k) → ℤ}
    (hlam : IsSOOddDominantWeight (2 * k) lam) :
    soOddCharacter (2 * k) lam (soOddOrderTwoTorus k) =
      (soOddTwistedSign k lam : ℂ) * (weylDimension (soOddTwistedGLWeight k lam hlam) : ℂ) := by
  have h := soOddCharacter_soOddTwistedTorus_sq k hlam 1
  rwa [show (fun i : Fin (2 * k) ↦ if h : i.val < k then (1 : Fin k → ℂˣ) ⟨i.val, h⟩ ^ 2
        else -((1 : Fin k → ℂˣ) ⟨i.val - k, by omega⟩ ^ 2)) = soOddOrderTwoTorus k by
        ext i; simp only [soOddOrderTwoTorus, Pi.one_apply, one_pow]; split_ifs <;> rfl,
    show (fun i : Fin (2 * k) ↦ if h : i.val < k then (1 : Fin k → ℂˣ) ⟨i.val, h⟩ ^ 4
        else ((1 : Fin k → ℂˣ) ⟨i.val - k, by omega⟩ ^ 4)⁻¹) = 1 by
        ext i; simp only [Pi.one_apply, one_pow, inv_one]; split_ifs <;> rfl,
    char_rationalWeylFDRep_diagGL_one] at h

/-- **Finrank form of the order-2 specialization**:
`soOddCharacter (2 * k) lam (soOddOrderTwoTorus k)` equals `soOddTwistedSign k lam` times
`Module.finrank ℂ (rationalWeylFDRep ℂ (2 * k) (soOddTwistedGLWeight k lam hlam))`. -/
theorem soOddCharacter_soOddOrderTwoTorus_eq_finrank (k : ℕ) {lam : Fin (2 * k) → ℤ}
    (hlam : IsSOOddDominantWeight (2 * k) lam) :
    soOddCharacter (2 * k) lam (soOddOrderTwoTorus k) = (soOddTwistedSign k lam : ℂ) *
      (Module.finrank ℂ (rationalWeylFDRep ℂ (2 * k) (soOddTwistedGLWeight k lam hlam)) : ℂ) := by
  rw [soOddCharacter_soOddOrderTwoTorus k hlam, finrank_rationalWeylFDRep]

end TwistedFactorization

/-! ## Section 4: Non-Vacuity -/

section NonVacuity

example :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let u3 : ℚˣ := Units.mk0 3 (by norm_num)
    IsSOOddRegularTorus (K := ℚ) 2 ![u2, u3] ∧
      ¬ IsSOOddRegularTorus (K := ℚ) 2 ![1, u2] ∧ ¬ IsSOOddRegularTorus (K := ℚ) 2 ![u2, u2] := by
  intro u2 u3; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [u2, u3] <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [u2, u3] at hij ⊢ <;> norm_num at hij
  · intro h; have h0 := h.1 0; simp at h0
  · intro h; exact zero_ne_one (congrArg Fin.val (h.2 (by rfl :
      ((![u2, u2] 0 ^ 2 : ℚˣ) : ℚ) + (((![u2, u2] 0)⁻¹ ^ 2 : ℚˣ) : ℚ) =
        ((![u2, u2] 1 ^ 2 : ℚˣ) : ℚ) + (((![u2, u2] 1)⁻¹ ^ 2 : ℚˣ) : ℚ))))

example :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let u3 : ℚˣ := Units.mk0 3 (by norm_num)
    IsSOOddDominantWeight 2 ![1, 0] ∧ IsSOOddRegularTorus (K := ℚ) 2 ![u2, u3] ∧
      soOddCharacter (K := ℚ) 2 ![1, 0] (fun j ↦ ![u2, u3] j ^ 2) =
        soOddWeylNum 2 ![1, 0] ![u2, u3] / soOddWeylDenom 2 ![u2, u3] := by
  intro u2 u3
  have hdom : IsSOOddDominantWeight 2 ![1, 0] :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩
  have hreg : IsSOOddRegularTorus (K := ℚ) 2 ![u2, u3] := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases j <;> simp [u2, u3] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [u2, u3] at hij ⊢ <;> norm_num at hij
  exact ⟨hdom, hreg, soOddCharacter_sq_eq_div_of_regular hdom hreg⟩

example : IsSOOddDominantWeight 2 ![1, 0] ∧
    soOddCharacter 2 ![1, 0] (soOddOrderTwoTorus 1) = 1 := by
  have hdom : IsSOOddDominantWeight 2 ![1, 0] :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩
  have hp0 : soOddTwistedPerm 2 0 = 1 :=
    (strictAnti_soOddTwistedRawExp_comp_perm (isSOOddDominantWeight_zero 2)).perm_eq (τ₂ := 1)
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [soOddTwistedRawExp]
  have hp : soOddTwistedPerm 2 ![1, 0] = Equiv.swap 0 1 :=
    (strictAnti_soOddTwistedRawExp_comp_perm hdom).perm_eq (τ₂ := Equiv.swap 0 1) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [soOddTwistedRawExp]
  have hsgn : soOddTwistedSign 1 ![1, 0] = 1 := by
    rw [soOddTwistedSign_def, hp, hp0, show soOddTwistedEvenCount 2 0 = 1 by decide,
      show soOddTwistedEvenCount 2 ![1, 0] = 2 by decide]
    simp [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
  have hdim : (weylDimension (soOddTwistedGLWeight 1 ![1, 0] hdom) : ℤ) = 1 := by
    rw [weylDimension_fin_two, soOddTwistedGLWeight_val, soOddTwistedGLTuple_apply,
      soOddTwistedGLTuple_apply, hp]
    simp [soOddTwistedRawExp, glRho_apply]
  refine ⟨hdom, ?_⟩
  rw [soOddCharacter_soOddOrderTwoTorus 1 hdom, hsgn, Units.val_one, Int.cast_one, one_mul,
    show (weylDimension (soOddTwistedGLWeight 1 ![1, 0] hdom) : ℂ) = 1 by exact_mod_cast hdim]

end NonVacuity

end PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter
