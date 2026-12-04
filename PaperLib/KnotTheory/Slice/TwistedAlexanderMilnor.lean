module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.KnotTheory.Slice.Basic

import PaperLib.AlgebraicTopology.Cellular.ReidemeisterTorsion.FoxJacobian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lin–Wada–Kirk–Livingston Twisted Alexander Polynomials, Fox–Milnor Norms, and Monodromy Monicity

This module develops the constructive algebra and geometric topology of Wada–Kirk–Livingston
twisted Alexander invariants, Milnor–Franz conjugation-reciprocal duality, fibered Wang-sequence
monicity, and locally flat slice-disk complement inclusions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Twisted Fox calculus and Wada–Kirk–Livingston invariants**: `twistedFoxGenUnit`,
   `twistedFoxGroupHom`, `twistedFoxRingHom`, `wadaBlockMatrix`, `wadaNumeratorMatrix`,
   `wadaNumerator`, `wadaDenominatorMatrix`, `wadaDenominator`, nonvanishing
   `wadaDenominator_ne_zero` whenever `ε (FreeGroup.of j₀) ≠ 1`, `twistedAlexanderPolynomial`,
   `zeroSurgeryTwistedAlexander`, and finite-permutation representations `permToGL`.
2. **Duality symmetry, abelian reduction, and fibered monicity**: conjugate-reciprocal involutions
   `laurentStarInvert` on `R[T;T⁻¹]` and `fractionLaurentStarInvert` on `FractionRing F[T;T⁻¹]`,
   monomial-unit equivalence `TwistedLaurentUnitEquiv`, norm predicate `IsTwistedFoxMilnorNorm`
   (with non-degenerate counterexample `T 1 - C 2` and positive witness `1 / (T 1 - 1) ^ 2`),
   Laurent span `laurentSpan`, bi-monicity `IsBiMonicIntLaurent`, fibered Wang monodromy monicity
   and span `2 * g * k` (`twisted_alexander_symmetry_and_fibered_monic`), and geometric slice-disk
   complement inclusion `sliceDiscComplementInclusion`.

## Main definitions

* `PaperLib.KnotTheory.Slice.twistedFoxRingHom`, `PaperLib.KnotTheory.Slice.wadaNumerator`,
  `PaperLib.KnotTheory.Slice.wadaDenominator`,
  `PaperLib.KnotTheory.Slice.twistedAlexanderPolynomial`,
  `PaperLib.KnotTheory.Slice.zeroSurgeryTwistedAlexander`,
  `PaperLib.KnotTheory.Slice.permToGL`, `PaperLib.KnotTheory.Slice.trivialGLOneRep`.
* `PaperLib.KnotTheory.Slice.laurentStarInvert`,
  `PaperLib.KnotTheory.Slice.fractionLaurentStarInvert`,
  `PaperLib.KnotTheory.Slice.TwistedLaurentUnitEquiv`,
  `PaperLib.KnotTheory.Slice.IsTwistedFoxMilnorNorm`, `PaperLib.KnotTheory.Slice.laurentSpan`,
  `PaperLib.KnotTheory.Slice.IsBiMonicIntLaurent`,
  `PaperLib.KnotTheory.Slice.fiberedMonodromyLaurent`,
  `PaperLib.KnotTheory.Slice.sliceDiscComplementInclusion`.

## Main results

* `PaperLib.KnotTheory.Slice.wadaDenominator_ne_zero`,
  `PaperLib.KnotTheory.Slice.zeroSurgeryTwistedAlexander_eq_div`,
  `PaperLib.KnotTheory.Slice.not_isTwistedFoxMilnorNorm_T_sub_two`,
  `PaperLib.KnotTheory.Slice.twisted_alexander_symmetry_and_fibered_monic`.

## References

* J. Milnor, *A duality theorem for Reidemeister torsion* (1962), Ann. of Math. (2) 76, 137–147,
  doi:10.2307/1970268.
* M. Wada, *Twisted Alexander polynomial for finitely presentable groups* (1994), Topology 33,
  241–256, doi:10.1016/0040-9383(94)90013-2.
* P. Kirk and C. Livingston, *Twisted Alexander invariants, Reidemeister torsion, and
  Casson–Gordon invariants* (1999), Topology 38, 635–661, doi:10.1016/s0040-9383(98)00039-1.
* X.-S. Lin, *Representations of Knot Groups and Twisted Alexander Polynomials* (2001), Acta Math.
  Sin. (Engl. Ser.) 17, 361–380, doi:10.1007/s101140100122.
-/

public section

noncomputable section

open Matrix Metric LaurentPolynomial Set Topology
open scoped Manifold

namespace PaperLib.KnotTheory.Slice

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Twisted Fox Calculus and Wada–Kirk–Livingston Twisted Alexander Invariants -/

section WadaConstruction

/-- Invertible `(Fin k × Fin k)` Laurent-polynomial matrix `(ρ(x_a) · T^{ε(x_a)})` assigned to a
free-group generator `a : α` by a linear representation `ρ` and infinite cyclic homomorphism `ε`. -/
def twistedFoxGenUnit {α R : Type*} [CommRing R] {k : ℕ}
    (ρ : FreeGroup α →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup α →* Multiplicative ℤ) (a : α) :
    Units (Matrix (Fin k) (Fin k) R[T;T⁻¹]) where
  val := ((ρ (FreeGroup.of a)).1).map
    fun c ↦ C c * T (Multiplicative.toAdd (ε (FreeGroup.of a)))
  inv := (((ρ (FreeGroup.of a))⁻¹).1).map
    fun c ↦ C c * T (-Multiplicative.toAdd (ε (FreeGroup.of a)))
  val_inv := by
    have hmul : (ρ (FreeGroup.of a)).1 * ((ρ (FreeGroup.of a))⁻¹).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hterm : ∀ l : Fin k,
        (C ((ρ (FreeGroup.of a)).1 i l) * T (Multiplicative.toAdd (ε (FreeGroup.of a)))) *
          (C (((ρ (FreeGroup.of a))⁻¹).1 l j) *
            T (-Multiplicative.toAdd (ε (FreeGroup.of a)))) =
          C ((ρ (FreeGroup.of a)).1 i l * ((ρ (FreeGroup.of a))⁻¹).1 l j) := fun l ↦ by
      calc
        (C ((ρ (FreeGroup.of a)).1 i l) * T _) * (C (((ρ (FreeGroup.of a))⁻¹).1 l j) * T _)
            = (C ((ρ (FreeGroup.of a)).1 i l) * C (((ρ (FreeGroup.of a))⁻¹).1 l j)) *
                (T (Multiplicative.toAdd (ε (FreeGroup.of a))) *
                  T (-Multiplicative.toAdd (ε (FreeGroup.of a)))) := by ring
        _ = C ((ρ (FreeGroup.of a)).1 i l * ((ρ (FreeGroup.of a))⁻¹).1 l j) := by
            rw [← map_mul, ← T_add, add_neg_cancel, T_zero, mul_one]
    simp_rw [hterm, ← map_sum]
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [hij, apply_ite C, map_one, map_zero]
  inv_val := by
    have hmul : ((ρ (FreeGroup.of a))⁻¹).1 * (ρ (FreeGroup.of a)).1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hterm : ∀ l : Fin k,
        (C (((ρ (FreeGroup.of a))⁻¹).1 i l) *
            T (-Multiplicative.toAdd (ε (FreeGroup.of a)))) *
          (C ((ρ (FreeGroup.of a)).1 l j) * T (Multiplicative.toAdd (ε (FreeGroup.of a)))) =
          C (((ρ (FreeGroup.of a))⁻¹).1 i l * (ρ (FreeGroup.of a)).1 l j) := fun l ↦ by
      calc
        (C (((ρ (FreeGroup.of a))⁻¹).1 i l) * T _) * (C ((ρ (FreeGroup.of a)).1 l j) * T _)
            = (C (((ρ (FreeGroup.of a))⁻¹).1 i l) * C ((ρ (FreeGroup.of a)).1 l j)) *
                (T (-Multiplicative.toAdd (ε (FreeGroup.of a))) *
                  T (Multiplicative.toAdd (ε (FreeGroup.of a)))) := by ring
        _ = C (((ρ (FreeGroup.of a))⁻¹).1 i l * (ρ (FreeGroup.of a)).1 l j) := by
            rw [← map_mul, ← T_add, neg_add_cancel, T_zero, mul_one]
    simp_rw [hterm, ← map_sum]
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    rw [hij, apply_ite C, map_one, map_zero]

/-- Multiplicative homomorphism `FreeGroup α →* Units (Matrix (Fin k) (Fin k) R[T;T⁻¹])` induced
by `ρ ⊗ ε`. -/
def twistedFoxGroupHom {α R : Type*} [CommRing R] {k : ℕ}
    (ρ : FreeGroup α →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup α →* Multiplicative ℤ) :
    FreeGroup α →* Units (Matrix (Fin k) (Fin k) R[T;T⁻¹]) :=
  FreeGroup.lift (twistedFoxGenUnit ρ ε)

/-- Evaluation of `twistedFoxGroupHom` on a free-group generator `FreeGroup.of a`. -/
@[simp, grind =]
theorem twistedFoxGroupHom_of {α R : Type*} [CommRing R] {k : ℕ}
    (ρ : FreeGroup α →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup α →* Multiplicative ℤ) (a : α) :
    (twistedFoxGroupHom ρ ε (FreeGroup.of a)).1 =
      ((ρ (FreeGroup.of a)).1).map
        fun c ↦ C c * T (Multiplicative.toAdd (ε (FreeGroup.of a))) := by
  simp [twistedFoxGroupHom, twistedFoxGenUnit]

/-- Twisted group-ring homomorphism
$\Phi_{\rho, \epsilon} : \mathbb{Z}[\mathrm{F}(\alpha)] \to M_k(R[T, T^{-1}])$ for Wada's Fox
calculus construction. -/
def twistedFoxRingHom {α R : Type*} [CommRing R] {k : ℕ}
    (ρ : FreeGroup α →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup α →* Multiplicative ℤ) :
    MonoidAlgebra ℤ (FreeGroup α) →+* Matrix (Fin k) (Fin k) R[T;T⁻¹] :=
  (MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) R[T;T⁻¹]) (FreeGroup α)
    ((Units.coeHom (Matrix (Fin k) (Fin k) R[T;T⁻¹])).comp (twistedFoxGroupHom ρ ε))).toRingHom

/-- Evaluation of `twistedFoxRingHom` on a group basis element `MonoidAlgebra.single w 1`. -/
@[simp, grind =]
theorem twistedFoxRingHom_of {α R : Type*} [CommRing R] {k : ℕ}
    (ρ : FreeGroup α →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    twistedFoxRingHom ρ ε (MonoidAlgebra.single w 1) =
      (twistedFoxGroupHom ρ ε w).1 := by
  simp [twistedFoxRingHom]

/-- `m × m` block matrix of `(Fin k × Fin k)` Fox derivative blocks obtained from a deficiency-1
relator family `r : Fin m → FreeGroup (Fin (m + 1))` by omitting column `j₀ : Fin (m + 1)`. -/
def wadaBlockMatrix {m k : ℕ} {R : Type*} [CommRing R]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) :
    Matrix (Fin m) (Fin m) (Matrix (Fin k) (Fin k) R[T;T⁻¹]) :=
  Matrix.of fun i j ↦
    PaperLib.FreeGroup.foxJacobianMatrix r (twistedFoxRingHom ρ ε) i (j₀.succAbove j)

/-- Flattened square `(Fin m × Fin k) × (Fin m × Fin k)` Wada numerator matrix over `R[T;T⁻¹]`. -/
def wadaNumeratorMatrix {m k : ℕ} {R : Type*} [CommRing R]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) R[T;T⁻¹] :=
  PaperLib.Matrix.flattenBlock (wadaBlockMatrix r ρ ε j₀)

/-- Wada twisted Alexander numerator polynomial $\det M_{j_0}(r, \rho, \epsilon) \in
R[T, T^{-1}]$. -/
def wadaNumerator {m k : ℕ} {R : Type*} [CommRing R]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) : R[T;T⁻¹] :=
  (wadaNumeratorMatrix r ρ ε j₀).det

/-- At `m = 0` (the 1-generator free presentation of the unknot group), `wadaNumerator` is `1`. -/
@[simp, grind =]
theorem wadaNumerator_zero_relators {k : ℕ} {R : Type*} [CommRing R]
    (r : Fin 0 → FreeGroup (Fin 1))
    (ρ : FreeGroup (Fin 1) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin 1) →* Multiplicative ℤ) (j₀ : Fin 1) :
    wadaNumerator r ρ ε j₀ = 1 := by
  simp [wadaNumerator]

/-- `(Fin k × Fin k)` Wada denominator matrix $(\rho(x_{j_0}) T^{\epsilon(x_{j_0})} - I_k)$. -/
def wadaDenominatorMatrix {m k : ℕ} {R : Type*} [CommRing R]
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) :
    Matrix (Fin k) (Fin k) R[T;T⁻¹] :=
  (twistedFoxGroupHom ρ ε (FreeGroup.of j₀)).1 - 1

/-- Wada twisted Alexander denominator $\det(\rho(x_{j_0}) T^{\epsilon(x_{j_0})} - I_k) \in
R[T, T^{-1}]$. -/
def wadaDenominator {m k : ℕ} {R : Type*} [CommRing R]
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) : R[T;T⁻¹] :=
  (wadaDenominatorMatrix ρ ε j₀).det

/-- Helper: for any `(Fin k × Fin k)` matrix `A` over a nontrivial commutative ring `R` and any
positive integer `d > 0`, `det(A.map (fun c ↦ C c * T d) - 1) ≠ 0` in `R[T;T⁻¹]`. -/
private theorem det_map_T_pos_sub_one_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (A : Matrix (Fin k) (Fin k) R) {d : ℕ} (hd : 0 < d) :
    (A.map (fun c ↦ C c * T (d : ℤ)) - 1).det ≠ 0 := by
  let P : Matrix (Fin k) (Fin k) (Polynomial R) :=
    A.map (fun c ↦ Polynomial.C c * Polynomial.X ^ d) - 1
  have hdet : Polynomial.toLaurent P.det = (A.map (fun c ↦ C c * T (d : ℤ)) - 1).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P]
    · simp [P, hij]
  rw [← hdet]
  intro h0
  have hP0 : P.det = 0 := (Polynomial.toLaurent_eq_zero).mp h0
  have hev := congrArg (Polynomial.eval 0) hP0
  rw [Polynomial.eval_zero] at hev
  have hev_det : Polynomial.eval 0 P.det = (P.map (Polynomial.evalRingHom 0)).det := by
    simpa using RingHom.map_det (Polynomial.evalRingHom (0 : R)) P
  have hP_at_0 : P.map (Polynomial.evalRingHom 0) = (-1 : Matrix (Fin k) (Fin k) R) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P, zero_pow hd.ne']
    · simp [P, zero_pow hd.ne', hij]
  rw [hev_det, hP_at_0, Matrix.det_neg, Fintype.card_fin, Matrix.det_one, mul_one] at hev
  exact (isUnit_one.neg.pow k).ne_zero hev

/-- Over any nontrivial commutative ring `R`, `wadaDenominator ρ ε j₀ ≠ 0` whenever
`Multiplicative.toAdd (ε (FreeGroup.of j₀)) ≠ 0` (in particular when `x_{j₀}` has non-zero
meridian winding number). -/
theorem wadaDenominator_ne_zero {m k : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) R)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1))
    (hε : Multiplicative.toAdd (ε (FreeGroup.of j₀)) ≠ 0) :
    wadaDenominator ρ ε j₀ ≠ 0 := by
  rw [wadaDenominator, wadaDenominatorMatrix, twistedFoxGroupHom_of]
  set n : ℤ := Multiplicative.toAdd (ε (FreeGroup.of j₀))
  rcases lt_trichotomy n 0 with hneg | hn0 | hpos
  · obtain ⟨d, hd_pos, hnd⟩ : ∃ d : ℕ, 0 < d ∧ n = -(d : ℤ) :=
      ⟨(-n).toNat, by omega, by omega⟩
    rw [hnd]
    intro h0
    have hinv := congrArg (LaurentPolynomial.invert (R := R)).toRingHom h0
    rw [map_zero, RingHom.map_det] at hinv
    have hmat : (((LaurentPolynomial.invert (R := R)).toRingHom).mapMatrix
        ((ρ (FreeGroup.of j₀)).1.map (fun c ↦ C c * T (-(d : ℤ))) - 1)) =
        (ρ (FreeGroup.of j₀)).1.map (fun c ↦ C c * T (d : ℤ)) - 1 := by
      ext i j
      simp [Matrix.one_apply, apply_ite (LaurentPolynomial.invert (R := R))]
    rw [hmat] at hinv
    exact det_map_T_pos_sub_one_ne_zero (ρ (FreeGroup.of j₀)).1 hd_pos hinv
  · exact absurd hn0 hε
  · obtain ⟨d, hd_pos, hnd⟩ : ∃ d : ℕ, 0 < d ∧ n = (d : ℤ) :=
      ⟨n.toNat, by omega, by omega⟩
    rw [hnd]
    exact det_map_T_pos_sub_one_ne_zero (ρ (FreeGroup.of j₀)).1 hd_pos

/-- **Wada–Kirk–Livingston Twisted Alexander Polynomial** $\Delta_{K, \rho}(T) \in
\mathrm{FractionRing}(F[T, T^{-1}])$ of a deficiency-1 presentation `r` at omitted generator `j₀`,
defined over any integral domain `F` as `wadaNumerator / wadaDenominator`. -/
def twistedAlexanderPolynomial {m k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) F)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) : FractionRing F[T;T⁻¹] :=
  algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (wadaNumerator r ρ ε j₀) /
    algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (wadaDenominator ρ ε j₀)

/-- **Kirk–Livingston Zero-Surgery Twisted Alexander Invariant** $\Delta^0_{K, \rho}(T) =
\mathrm{wadaNumerator} / \mathrm{wadaDenominator}^2 \in \mathrm{FractionRing}(F[T, T^{-1}])$
(Kirk and Livingston 1999, Section 5 & Theorem 6.2). -/
def zeroSurgeryTwistedAlexander {m k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) F)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) : FractionRing F[T;T⁻¹] :=
  algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (wadaNumerator r ρ ε j₀) /
    (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (wadaDenominator ρ ε j₀)) ^ 2

/-- Relation `zeroSurgeryTwistedAlexander = twistedAlexanderPolynomial / wadaDenominator`. -/
theorem zeroSurgeryTwistedAlexander_eq_div {m k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (ρ : FreeGroup (Fin (m + 1)) →* Matrix.GeneralLinearGroup (Fin k) F)
    (ε : FreeGroup (Fin (m + 1)) →* Multiplicative ℤ)
    (j₀ : Fin (m + 1)) :
    zeroSurgeryTwistedAlexander r ρ ε j₀ =
      twistedAlexanderPolynomial r ρ ε j₀ /
        algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (wadaDenominator ρ ε j₀) := by
  rw [zeroSurgeryTwistedAlexander, twistedAlexanderPolynomial, div_div, sq]

/-- Canonical permutation representation homomorphism `Equiv.Perm (Fin d) →* GL (Fin d) R` sending
`σ` to the permutation matrix `(1 : Matrix (Fin d) (Fin d) R).submatrix σ.symm id`. -/
def permToGL (R : Type*) [CommRing R] (d : ℕ) :
    Equiv.Perm (Fin d) →* Matrix.GeneralLinearGroup (Fin d) R where
  toFun σ :=
    { val := (1 : Matrix (Fin d) (Fin d) R).submatrix σ.symm id
      inv := (1 : Matrix (Fin d) (Fin d) R).submatrix σ id
      val_inv := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp
        · intro l _ hl
          simp [hl.symm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      inv_val := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        rw [Finset.sum_eq_single (σ i)]
        · simp
        · intro l _ hl
          simp [hl.symm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem }
  map_one' := by
    ext i j
    rfl
  map_mul' σ τ := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
      Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : τ.symm (σ.symm i) = j
      · simp [h]
      · simp [h]
    · intro l _ hl
      simp [hl.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Trivial `1`-dimensional linear representation `FreeGroup α →* GL (Fin 1) R`. -/
def trivialGLOneRep (α R : Type*) [CommRing R] :
    FreeGroup α →* Matrix.GeneralLinearGroup (Fin 1) R :=
  1

end WadaConstruction

/-! ### 2. Duality Involution, Laurent Span, Bi-Monicity, and Fibered Monodromy -/

section DualityAndMonicity

/-- Conjugate-reciprocal ring involution $p(T) \mapsto \overline{p(T^{-1})}$ on `R[T;T⁻¹]` for any
commutative star-ring `R`. -/
def laurentStarInvert {R : Type*} [CommRing R] [StarRing R] :
    R[T;T⁻¹] ≃+* R[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := R)).toRingEquiv.trans
    { toFun := AddMonoidAlgebra.mapRingHom ℤ (starRingEnd R)
      invFun := AddMonoidAlgebra.mapRingHom ℤ (starRingEnd R)
      left_inv := fun p ↦ by
        induction p using LaurentPolynomial.induction_on' with
        | add f g hf hg => simp [map_add, hf, hg]
        | C_mul_T n c =>
            rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
              AddMonoidAlgebra.mapRingHom_single]
            simp
      right_inv := fun p ↦ by
        induction p using LaurentPolynomial.induction_on' with
        | add f g hf hg => simp [map_add, hf, hg]
        | C_mul_T n c =>
            rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
              AddMonoidAlgebra.mapRingHom_single]
            simp
      map_mul' := map_mul _
      map_add' := map_add _ }

/-- `laurentStarInvert` sends `C c` to `C (star c)`. -/
@[simp, grind =]
theorem laurentStarInvert_C {R : Type*} [CommRing R] [StarRing R] (c : R) :
    laurentStarInvert (C c : R[T;T⁻¹]) = C (star c) := by
  change AddMonoidAlgebra.mapRingHom ℤ (starRingEnd R) (LaurentPolynomial.invert (C c)) =
    C (star c)
  rw [invert_C, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single, starRingEnd_apply, single_eq_C]

/-- `laurentStarInvert` sends `T n` to `T (-n)`. -/
@[simp, grind =]
theorem laurentStarInvert_T {R : Type*} [CommRing R] [StarRing R] (n : ℤ) :
    laurentStarInvert (T n : R[T;T⁻¹]) = T (-n) := by
  change AddMonoidAlgebra.mapRingHom ℤ (starRingEnd R) (LaurentPolynomial.invert (T n)) =
    T (-n)
  rw [invert_T]
  change AddMonoidAlgebra.mapRingHom ℤ (starRingEnd R) (AddMonoidAlgebra.single (-n) (1 : R)) =
    AddMonoidAlgebra.single (-n) (1 : R)
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- `laurentStarInvert` is an involution (`laurentStarInvert (laurentStarInvert p) = p`). -/
@[simp, grind =]
theorem laurentStarInvert_involutive {R : Type*} [CommRing R] [StarRing R] (p : R[T;T⁻¹]) :
    laurentStarInvert (laurentStarInvert p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T n c => simp [map_mul]

/-- Conjugate-reciprocal ring automorphism $z(T) \mapsto \overline{z(T^{-1})}$ lifted to
`FractionRing F[T;T⁻¹]` for any commutative star-ring `F`. -/
def fractionLaurentStarInvert {F : Type*} [CommRing F] [StarRing F] :
    FractionRing F[T;T⁻¹] ≃+* FractionRing F[T;T⁻¹] :=
  IsFractionRing.ringEquivOfRingEquiv (laurentStarInvert (R := F))

/-- `fractionLaurentStarInvert` commutes with `algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹])`. -/
@[simp, grind =]
theorem fractionLaurentStarInvert_algebraMap {F : Type*} [CommRing F] [StarRing F]
    (p : F[T;T⁻¹]) :
    fractionLaurentStarInvert (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) p) =
      algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (laurentStarInvert p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

/-- `fractionLaurentStarInvert` is involutive on `FractionRing F[T;T⁻¹]`. -/
@[simp, grind =]
theorem fractionLaurentStarInvert_involutive {F : Type*} [CommRing F] [StarRing F]
    (z : FractionRing F[T;T⁻¹]) :
    fractionLaurentStarInvert (fractionLaurentStarInvert z) = z := by
  have htrans : (laurentStarInvert (R := F)).trans (laurentStarInvert (R := F)) =
      RingEquiv.refl F[T;T⁻¹] :=
    RingEquiv.ext laurentStarInvert_involutive
  have hcomp := IsFractionRing.ringEquivOfRingEquiv_comp
    (FractionRing F[T;T⁻¹]) (FractionRing F[T;T⁻¹]) (FractionRing F[T;T⁻¹])
    (laurentStarInvert (R := F)) (laurentStarInvert (R := F))
  rw [htrans, IsFractionRing.ringEquivOfRingEquiv_refl] at hcomp
  exact RingEquiv.congr_fun hcomp.symm z

/-- Equality in `FractionRing F[T;T⁻¹]` up to monomial units $u T^n$ (`u : Fˣ`, `n : ℤ`). -/
def TwistedLaurentUnitEquiv {F : Type*} [CommRing F]
    (z w : FractionRing F[T;T⁻¹]) : Prop :=
  ∃ (u : Fˣ) (n : ℤ),
    z = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (u : F) * T n) * w

/-- **Kirk–Livingston Twisted Fox–Milnor Norm Predicate**: `z ∈ FractionRing F[T;T⁻¹]` factors up to
a monomial unit `u T^n` (`u : Fˣ`, `n : ℤ`) as a Hermitian norm `f(T) · \overline{f(T⁻¹)}` for some
nonzero `f ∈ FractionRing F[T;T⁻¹]`. -/
def IsTwistedFoxMilnorNorm {F : Type*} [CommRing F] [StarRing F]
    (z : FractionRing F[T;T⁻¹]) : Prop :=
  ∃ (u : Fˣ) (n : ℤ) (f : FractionRing F[T;T⁻¹]),
    f ≠ 0 ∧
      z = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (u : F) * T n) *
        f * fractionLaurentStarInvert f

/-- Non-degeneracy witness: `T 1 - C 2` in `FractionRing ℚ[T;T⁻¹]` is **not** a twisted Fox–Milnor
norm (nor conjugate-reciprocal symmetric up to `ℚˣ · T^ℤ`). -/
theorem not_isTwistedFoxMilnorNorm_T_sub_two :
    ¬ IsTwistedFoxMilnorNorm
      (algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (T 1 - C (2 : ℚ))) := by
  rintro ⟨u, n, f, _, heq⟩
  -- Apply `fractionLaurentStarInvert` to compare `z` and `fractionLaurentStarInvert z`:
  have hstar := congrArg fractionLaurentStarInvert heq
  rw [fractionLaurentStarInvert_algebraMap, map_mul, map_mul,
    fractionLaurentStarInvert_algebraMap, fractionLaurentStarInvert_involutive] at hstar
  have hunit_star : laurentStarInvert (C (u : ℚ) * T n : ℚ[T;T⁻¹]) = C (u : ℚ) * T (-n) := by
    simp [map_mul]
  rw [hunit_star] at hstar
  -- Eliminate `f * fractionLaurentStarInvert f` in `FractionRing ℚ[T;T⁻¹]`:
  have hrel_frac :
      algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
          ((C (u : ℚ) * T (-n)) * (T 1 - C (2 : ℚ))) =
        algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
          ((C (u : ℚ) * T n) * laurentStarInvert (T 1 - C (2 : ℚ))) := by
    calc
      algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
          ((C (u : ℚ) * T (-n)) * (T 1 - C (2 : ℚ)))
          = algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (C (u : ℚ) * T (-n)) *
              algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (T 1 - C (2 : ℚ)) := map_mul _ _ _
      _ = algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹]) (C (u : ℚ) * T n) *
              algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
                (laurentStarInvert (T 1 - C (2 : ℚ))) := by
            rw [heq, hstar]
            ring
      _ = algebraMap ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
            ((C (u : ℚ) * T n) * laurentStarInvert (T 1 - C (2 : ℚ))) := (map_mul _ _ _).symm
  have hrel_poly : (C (u : ℚ) * T (-n)) * (T 1 - C (2 : ℚ)) =
      (C (u : ℚ) * T n) * (T (-1) - C (2 : ℚ)) := by
    have hinj := IsFractionRing.injective ℚ[T;T⁻¹] (FractionRing ℚ[T;T⁻¹])
    have hinv : laurentStarInvert (T 1 - C (2 : ℚ) : ℚ[T;T⁻¹]) = T (-1) - C (2 : ℚ) := by
      simp [map_sub]
    exact hinj (hinv ▸ hrel_frac)
  -- Evaluate at `T = 2` (`(2 : ℚˣ)`): LHS vanishes while RHS is non-zero!
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  have hev := congrArg (eval₂ (RingHom.id ℚ) u2) hrel_poly
  have hlhs : eval₂ (RingHom.id ℚ) u2 ((C (u : ℚ) * T (-n)) * (T 1 - C (2 : ℚ))) = 0 := by
    simp [u2]
  rw [hlhs, map_mul] at hev
  have hrhs1 : eval₂ (RingHom.id ℚ) u2 (C (u : ℚ) * T n) ≠ 0 := by
    simp only [eval₂_C_mul_T, RingHom.id_apply]
    exact mul_ne_zero u.ne_zero (Units.ne_zero (u2 ^ n))
  have hrhs2 : eval₂ (RingHom.id ℚ) u2 (T (-1) - C (2 : ℚ)) ≠ 0 := by
    have hm1 : (u2 ^ (-1 : ℤ)).val = (1 / 2 : ℚ) := by
      rw [Units.val_zpow_eq_zpow_val]
      simp [u2]
    simp only [map_sub, eval₂_T, eval₂_C, RingHom.id_apply, hm1]
    norm_num
  exact mul_ne_zero hrhs1 hrhs2 hev.symm

/-- Laurent polynomial breadth (span) $\max(\mathrm{supp}\,p) - \min(\mathrm{supp}\,p)$
(`0` when `p = 0`). -/
def laurentSpan {R : Type*} [Semiring R] (p : R[T;T⁻¹]) : ℕ :=
  if h : p.coeff.support.Nonempty then
    (p.coeff.support.max' h - p.coeff.support.min' h).toNat
  else 0

/-- `laurentSpan 1 = 0` over any nontrivial semiring. -/
@[simp, grind =]
theorem laurentSpan_one {R : Type*} [Semiring R] [Nontrivial R] :
    laurentSpan (1 : R[T;T⁻¹]) = 0 := by
  simp [laurentSpan]

/-- A Laurent polynomial `p : ℤ[T;T⁻¹]` is **bi-monic** (monic in the sense of Friedl–Vidussi 2011)
if `p ≠ 0` and both its highest- and lowest-degree nonzero coefficients are units `±1` in `ℤ`. -/
def IsBiMonicIntLaurent (p : ℤ[T;T⁻¹]) : Prop :=
  ∃ h : p.coeff.support.Nonempty,
    IsUnit (p.coeff (p.coeff.support.max' h)) ∧ IsUnit (p.coeff (p.coeff.support.min' h))

/-- `1 : ℤ[T;T⁻¹]` is bi-monic. -/
theorem isBiMonicIntLaurent_one : IsBiMonicIntLaurent (1 : ℤ[T;T⁻¹]) := by
  have h1 : (1 : ℤ[T;T⁻¹]) = C 1 * T 0 := by simp
  have hsupp : (1 : ℤ[T;T⁻¹]).coeff.support = {0} := by
    rw [h1]
    exact support_coeff_C_mul_T_of_ne_zero one_ne_zero 0
  have hne : (1 : ℤ[T;T⁻¹]).coeff.support.Nonempty := by
    rw [hsupp]
    exact Finset.singleton_nonempty 0
  have hc0 : (1 : ℤ[T;T⁻¹]).coeff 0 = 1 := by
    rw [← T_zero, T_apply]
    simp
  refine ⟨hne, ?_, ?_⟩
  · have hmax : (1 : ℤ[T;T⁻¹]).coeff.support.max' hne = 0 := by simp
    rw [hmax, hc0]
    exact isUnit_one
  · have hmin : (1 : ℤ[T;T⁻¹]).coeff.support.min' hne = 0 := by simp
    rw [hmin, hc0]
    exact isUnit_one

/-- `T 1 - 1 : ℤ[T;T⁻¹]` is bi-monic with `laurentSpan (T 1 - 1) = 1`. -/
theorem isBiMonicIntLaurent_T_one_sub_one :
    IsBiMonicIntLaurent (T 1 - 1 : ℤ[T;T⁻¹]) ∧ laurentSpan (T 1 - 1 : ℤ[T;T⁻¹]) = 1 := by
  let q : ℤ[T;T⁻¹] := T 1 - 1
  have hq_eq : q = T 1 - T 0 := by rw [T_zero]
  have hcoeff1 : q.coeff 1 = 1 := by
    rw [hq_eq, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, T_apply, T_apply]
    simp
  have hcoeff0 : q.coeff 0 = -1 := by
    rw [hq_eq, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, T_apply, T_apply]
    simp
  have hsupp : q.coeff.support = {0, 1} := by
    ext n
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hn0 : n = 0
    · subst hn0
      simp [hcoeff0]
    · by_cases hn1 : n = 1
      · subst hn1
        simp [hcoeff1]
      · rw [hq_eq, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, T_apply, T_apply]
        simp [hn0, hn1, Ne.symm hn0, Ne.symm hn1]
  have hne : q.coeff.support.Nonempty := by
    rw [hsupp]
    simp
  have hmax : q.coeff.support.max' hne = 1 := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      rw [hsupp] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · exact Finset.le_max' _ 1 (by rw [hsupp]; simp)
  have hmin : q.coeff.support.min' hne = 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ 0 (by rw [hsupp]; simp)
    · rw [Finset.le_min'_iff]
      intro x hx
      rw [hsupp] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
  refine ⟨⟨hne, ?_, ?_⟩, ?_⟩
  · rw [hmax, hcoeff1]
    exact isUnit_one
  · rw [hmin, hcoeff0]
    exact isUnit_one.neg
  · change laurentSpan q = 1
    simp only [laurentSpan, hne, ↓reduceDIte, hmax, hmin]
    rfl

/-- **Wang-Sequence Monodromy Polynomial** $\det(T I_N - M) \in \mathbb{Z}[T, T^{-1}]$ for an
invertible integral monodromy matrix `M : GL (Fin N) ℤ`, bi-monic of exact Laurent span `N`. -/
def fiberedMonodromyLaurent {N : ℕ} (M : Matrix.GeneralLinearGroup (Fin N) ℤ) : ℤ[T;T⁻¹] :=
  ((1 : Matrix (Fin N) (Fin N) ℤ[T;T⁻¹]).map (fun c ↦ c * T 1) - M.1.map C).det

/-- **Duality Symmetry, Abelian Unknot Reduction, and Fibered Monodromy Monicity
(`twisted_alexander_symmetry_and_fibered_monic`)**:
1. On the 1-generator free unknot presentation `r : Fin 0 → FreeGroup (Fin 1)` with `ε(x₀) = 1` and
   trivial representation `trivialGLOneRep`, `twistedAlexanderPolynomial` equals `1 / (T 1 - 1)` and
   `zeroSurgeryTwistedAlexander` equals `1 / (T 1 - 1) ^ 2` and satisfies `IsTwistedFoxMilnorNorm`;
2. Every element `z : FractionRing F[T;T⁻¹]` satisfying `IsTwistedFoxMilnorNorm z` (for a unitary
   unit `star u * u = 1`, e.g. `u = ±1`) satisfies conjugate-reciprocal duality
   `TwistedLaurentUnitEquiv z (fractionLaurentStarInvert z)`;
3. For every `N : ℕ` (`N = 2 * g * k`) and invertible integral monodromy `M : GL (Fin N) ℤ`,
   `fiberedMonodromyLaurent M` is bi-monic in `ℤ[T;T⁻¹]` with exact Laurent span `N`. -/
theorem twisted_alexander_symmetry_and_fibered_monic {F : Type*} [CommRing F] [IsDomain F]
    [StarRing F] :
    (∀ (r : Fin 0 → FreeGroup (Fin 1)) (ε : FreeGroup (Fin 1) →* Multiplicative ℤ),
      ε (FreeGroup.of 0) = Multiplicative.ofAdd 1 →
        twistedAlexanderPolynomial r (trivialGLOneRep (Fin 1) F) ε 0 =
          1 / algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T 1 - 1) ∧
        IsTwistedFoxMilnorNorm
          (zeroSurgeryTwistedAlexander r (trivialGLOneRep (Fin 1) F) ε 0)) ∧
    (∀ (u : Fˣ), star (u : F) * (u : F) = 1 → ∀ (n : ℤ) (f : FractionRing F[T;T⁻¹]),
      f ≠ 0 →
        let z := algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (u : F) * T n) *
          f * fractionLaurentStarInvert f
        TwistedLaurentUnitEquiv z (fractionLaurentStarInvert z)) ∧
    (∀ (N : ℕ) (M : Matrix.GeneralLinearGroup (Fin N) ℤ),
      IsBiMonicIntLaurent (fiberedMonodromyLaurent M) ∧
        laurentSpan (fiberedMonodromyLaurent M) = N) := by
  refine ⟨fun r ε hε ↦ ?_, fun u hu n f _ ↦ ?_, fun N M ↦ ?_⟩
  · have hden : wadaDenominator (trivialGLOneRep (Fin 1) F) ε 0 = T 1 - 1 := by
      rw [wadaDenominator, Matrix.det_fin_one, wadaDenominatorMatrix]
      simp [trivialGLOneRep, hε]
    have hnum : wadaNumerator r (trivialGLOneRep (Fin 1) F) ε 0 = 1 :=
      wadaNumerator_zero_relators r _ ε 0
    refine ⟨by rw [twistedAlexanderPolynomial, hnum, hden, map_one], ?_⟩
    rw [zeroSurgeryTwistedAlexander, hnum, hden, map_one]
    have hT1_ne : (T 1 - 1 : F[T;T⁻¹]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : F[T;T⁻¹] ↦ p.coeff 1) h0
      rw [← T_zero, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, T_apply, T_apply,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      simp at hc
    have hTm1_ne : (T (-1) - 1 : F[T;T⁻¹]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : F[T;T⁻¹] ↦ p.coeff (-1)) h0
      rw [← T_zero, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, T_apply, T_apply,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      simp at hc
    have halg_ne : algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T 1 - 1) ≠ 0 :=
      fun h0 ↦ hT1_ne ((IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]))
        (h0.trans (map_zero _).symm))
    have hTneg_ne : algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (-1) - 1) ≠ 0 :=
      fun h0 ↦ hTm1_ne ((IsFractionRing.injective F[T;T⁻¹] (FractionRing F[T;T⁻¹]))
        (h0.trans (map_zero _).symm))
    refine ⟨-1, -1, 1 / algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T 1 - 1),
      one_div_ne_zero halg_ne, ?_⟩
    have hstar_inv : fractionLaurentStarInvert
        (1 / algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T 1 - 1)) =
        1 / algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (-1) - 1) := by
      rw [map_div₀, map_one, fractionLaurentStarInvert_algebraMap]
      simp [map_sub]
    rw [hstar_inv]
    have hpoly : (C ((-1 : Fˣ) : F) * T (-1) : F[T;T⁻¹]) * (T 1 - 1) = T (-1) - 1 := by
      simp only [Units.val_neg, Units.val_one, map_neg, map_one]
      rw [mul_sub, mul_T_assoc]
      simp only [mul_one, neg_add_cancel, T_zero]
      ring
    set u0 : FractionRing F[T;T⁻¹] :=
      algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C ((-1 : Fˣ) : F) * T (-1))
    set a0 : FractionRing F[T;T⁻¹] :=
      algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T 1 - 1)
    set b0 : FractionRing F[T;T⁻¹] :=
      algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (T (-1) - 1)
    have halg_id : u0 * a0 = b0 := by
      rw [← map_mul, hpoly]
    have hu0_ne : u0 ≠ 0 := left_ne_zero_of_mul (halg_id ▸ hTneg_ne)
    rw [← halg_id, one_div, one_div, one_div, mul_inv, sq, mul_inv]
    calc
      a0⁻¹ * a0⁻¹ = (u0 * u0⁻¹) * (a0⁻¹ * a0⁻¹) := by
        rw [mul_inv_cancel₀ hu0_ne, one_mul]
      _ = u0 * a0⁻¹ * (u0⁻¹ * a0⁻¹) := by ring
  · intro z
    refine ⟨u * u, 2 * n, ?_⟩
    have hstar_z : fractionLaurentStarInvert z =
        algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (star (u : F)) * T (-n)) *
          (f * fractionLaurentStarInvert f) := by
      simp only [z, map_mul, fractionLaurentStarInvert_algebraMap,
        fractionLaurentStarInvert_involutive, laurentStarInvert_C, laurentStarInvert_T]
      ring
    rw [hstar_z]
    have hpoly : (C ((u * u : Fˣ) : F) * T (2 * n) : F[T;T⁻¹]) *
        (C (star (u : F)) * T (-n)) = C (u : F) * T n := by
      have hu2 : ((u * u : Fˣ) : F) * star (u : F) = (u : F) := by
        calc
          (u : F) * (u : F) * star (u : F) = (u : F) * (star (u : F) * (u : F)) := by ring
          _ = (u : F) := by rw [hu, mul_one]
      have hn : 2 * n + -n = n := by omega
      calc
        (C ((u * u : Fˣ) : F) * T (2 * n)) * (C (star (u : F)) * T (-n))
            = (C ((u * u : Fˣ) : F) * C (star (u : F))) * (T (2 * n) * T (-n)) := by ring
        _ = C (u : F) * T n := by
            rw [← map_mul, hu2, ← T_add, hn]
    calc
      z = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (u : F) * T n) *
            (f * fractionLaurentStarInvert f) := by simp [z, mul_assoc]
      _ = algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C ((u * u : Fˣ) : F) * T (2 * n)) *
            (algebraMap F[T;T⁻¹] (FractionRing F[T;T⁻¹]) (C (star (u : F)) * T (-n)) *
              (f * fractionLaurentStarInvert f)) := by
          rw [← hpoly, map_mul, mul_assoc]
  · rcases Nat.eq_zero_or_pos N with rfl | _
    · have h1 : fiberedMonodromyLaurent M = 1 := by simp [fiberedMonodromyLaurent]
      rw [h1]
      exact ⟨isBiMonicIntLaurent_one, laurentSpan_one⟩
    · -- Lift `fiberedMonodromyLaurent M` from the polynomial `charpoly` `P = det(X • 1 - M.1)`:
      let PMat : Matrix (Fin N) (Fin N) (Polynomial ℤ) :=
        (1 : Matrix (Fin N) (Fin N) (Polynomial ℤ)).map (fun c ↦ c * Polynomial.X) -
          M.1.map Polynomial.C
      have htoL : Polynomial.toLaurent PMat.det = fiberedMonodromyLaurent M := by
        rw [fiberedMonodromyLaurent, RingHom.map_det]
        congr 1
        ext i j
        simp [PMat, Matrix.one_apply, apply_ite Polynomial.toLaurent]
      have hchar : PMat.det = M.1.charpoly := by
        rw [Matrix.charpoly, Matrix.charmatrix]
        congr 1
        ext i j
        simp [PMat, Matrix.diagonal_apply, Matrix.one_apply]
      have hmonic : PMat.det.Monic := hchar ▸ M.1.charpoly_monic
      have hdeg : PMat.det.natDegree = N := by
        rw [hchar, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hev0 : PMat.det.coeff 0 = (-1 : ℤ) ^ N * M.1.det := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hev_det : Polynomial.eval 0 PMat.det =
            (PMat.map (Polynomial.evalRingHom 0)).det := by
          simpa using RingHom.map_det (Polynomial.evalRingHom (0 : ℤ)) PMat
        have hP0 : PMat.map (Polynomial.evalRingHom 0) = -M.1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [PMat]
          · simp [PMat, hij]
        rw [hev_det, hP0, Matrix.det_neg, Fintype.card_fin]
      have hunit0 : IsUnit (PMat.det.coeff 0) := by
        rw [hev0]
        exact (isUnit_one.neg.pow N).mul (Matrix.isUnit_iff_isUnit_det M.1 |>.mp M.isUnit)
      have hlead : PMat.det.coeff N = 1 := by
        rw [← hmonic.leadingCoeff, Polynomial.leadingCoeff, hdeg]
      have hunitN : IsUnit (PMat.det.coeff N) := hlead ▸ isUnit_one
      set L : ℤ[T;T⁻¹] := Polynomial.toLaurent PMat.det
      have hL0 : L.coeff 0 = PMat.det.coeff 0 := by
        change PMat.det.toLaurent.coeff ((0 : ℕ) : ℤ) = PMat.det.coeff 0
        rw [LaurentPolynomial.coeff_toLaurent]
        exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective PMat.det.coeff 0
      have hLN : L.coeff (N : ℤ) = PMat.det.coeff N := by
        change PMat.det.toLaurent.coeff (N : ℤ) = PMat.det.coeff N
        rw [LaurentPolynomial.coeff_toLaurent]
        exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective PMat.det.coeff N
      have h0_mem : (0 : ℤ) ∈ L.coeff.support :=
        Finsupp.mem_support_iff.mpr (hL0 ▸ hunit0.ne_zero)
      have hN_mem : (N : ℤ) ∈ L.coeff.support :=
        Finsupp.mem_support_iff.mpr (hLN ▸ hunitN.ne_zero)
      have hsupp_bounds : ∀ k ∈ L.coeff.support, 0 ≤ k ∧ k ≤ (N : ℤ) := by
        intro k hk
        rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hk
        obtain ⟨m, hm, rfl⟩ := hk
        refine ⟨Int.natCast_nonneg m, ?_⟩
        have hle : m ≤ PMat.det.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
        exact Int.ofNat_le.mpr (hle.trans hdeg.le)
      have hne : L.coeff.support.Nonempty := ⟨0, h0_mem⟩
      have hmax : L.coeff.support.max' hne = (N : ℤ) := by
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          exact fun k hk ↦ (hsupp_bounds k hk).2
        · exact Finset.le_max' _ _ hN_mem
      have hmin : L.coeff.support.min' hne = 0 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ h0_mem
        · rw [Finset.le_min'_iff]
          exact fun k hk ↦ (hsupp_bounds k hk).1
      rw [← htoL]
      refine ⟨⟨hne, ?_, ?_⟩, ?_⟩
      · rw [hmax, hLN]
        exact hunitN
      · rw [hmin, hL0]
        exact hunit0
      · simp [laurentSpan, hne, hmax, hmin]

/-- Continuous inclusion $S^3 \setminus K(S^1) \hookrightarrow D^4 \setminus D(D^2)$ of a smooth
knot complement into the complement of a locally flat topological slice disk
`hD : TauCeti.IsTopologicalSliceDisc K D`. -/
def sliceDiscComplementInclusion
    {K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {D : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hD : TauCeti.IsTopologicalSliceDisc K D) :
    C(((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ((range D)ᶜ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) where
  toFun y :=
    ⟨Set.inclusion sphere_subset_closedBall y.1, by
      rintro ⟨x, hx⟩
      have hnorm : ‖(D x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
        rw [hx]
        exact mem_sphere_zero_iff_norm.mp y.1.2
      have hx1 : ‖(x : ℂ)‖ = 1 := (hD.norm_eq_one_iff x).mp hnorm
      let z : Circle := ⟨x.1, mem_sphere_zero_iff_norm.mpr hx1⟩
      have hinc : Set.inclusion sphere_subset_closedBall z = x := Subtype.ext rfl
      have hKz : (K z : EuclideanSpace ℝ (Fin 4)) = (y.1 : EuclideanSpace ℝ (Fin 4)) := by
        rw [← hD.apply_inclusion z, hinc, hx]
      exact y.2 ⟨z, Subtype.ext hKz⟩⟩
  continuous_toFun :=
    ((continuous_inclusion sphere_subset_closedBall).comp continuous_subtype_val).subtype_mk _

end DualityAndMonicity

end PaperLib.KnotTheory.Slice
