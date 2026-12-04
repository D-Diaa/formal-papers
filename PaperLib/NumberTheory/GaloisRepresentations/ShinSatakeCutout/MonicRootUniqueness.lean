module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Uniqueness of Monic Polynomial Roots and Isotypic Trace Cutouts

In trace-formula constructions of Galois representations on compact Shimura varieties, an isotypic
automorphic component `W` of rank `m * n` typically realizes an `n`-dimensional Galois or Hecke
representation `V` with positive multiplicity `m ≥ 1`. Point-counting and orbital-integral
identities determine the power traces `tr (F ^ j | W) = m • ∑ i, β i ^ j` in terms of the local
Satake parameters `β : Fin n → R`. Recovering the degree-`n` characteristic polynomial
`∏ i, (X - C (β i))` of an endomorphism `f : Module.End R V` over a commutative ring `R` without
additive `ℤ`-torsion (`[IsAddTorsionFree R]`) proceeds in two algebraic steps:

1. **Newton trace-to-characteristic-polynomial identification** on the rank-`(m * n)` module `W`,
   comparing `F` against an explicit multiplicity-`m` diagonal model `isotypicDiagMatrix m β` to
   obtain `F.charpoly = (∏ i, (X - C (β i))) ^ m`.
2. **Uniqueness of monic and constant-term-`1` polynomial `m`-th roots** in `R[X]`, which cancels
   the outer `m`-th power from `f.charpoly ^ m = (∏ i, (X - C (β i))) ^ m` without passing to a
   splitting field or requiring `R` to be a domain or reduced ring.

## Main declarations

* `MonicPowRoot.powPerturbRem`, `MonicPowRoot.add_pow_eq_add_nsmul_add_sq_mul`,
  `MonicPowRoot.exists_add_pow_eq_add_nsmul_add_sq_mul`: explicit first-order binomial perturbation
  `(Q + Δ) ^ m = Q ^ m + m • (Q ^ (m - 1) * Δ) + Δ ^ 2 * S` in `R[X]`.
* `MonicPowRoot.eq_of_pow_eq_of_coeff_zero_eq_one`,
  `MonicPowRoot.pow_eq_pow_iff_of_coeff_zero_eq_one`,
  `MonicPowRoot.eq_of_pow_eq_of_isUnit_coeff_zero`: uniqueness of `m`-th roots in `R[X]` with
  constant coefficient `1` (or a common unit constant coefficient) over `[IsAddTorsionFree R]`.
* `MonicPowRoot.eq_of_monic_of_pow_eq`, `MonicPowRoot.pow_eq_pow_iff_of_monic`,
  `MonicPowRoot.monic_pow_injective`: uniqueness of monic `m`-th roots in `R[X]` over
  `[IsAddTorsionFree R]` via degree comparison and reciprocal reflection.
* `MonicPowRoot.isotypicDiagMatrix`, `MonicPowRoot.card_fin_prod_fin`,
  `MonicPowRoot.charpoly_isotypicDiagMatrix`, `MonicPowRoot.charpolyRev_isotypicDiagMatrix`,
  `MonicPowRoot.trace_isotypicDiagMatrix_pow`: the multiplicity-`m` block-diagonal Satake reference
  matrix on `Fin m × Fin n` and its characteristic polynomial, reversed characteristic polynomial,
  and power traces.
* `MonicPowRoot.piCopyEnd`, `MonicPowRoot.charpoly_piCopyEnd`, `MonicPowRoot.trace_piCopyEnd`,
  `MonicPowRoot.trace_piCopyEnd_pow`: the `m`-fold direct-sum endomorphism on `Fin m → V`, with
  characteristic polynomial `f.charpoly ^ m` and power traces `m • trace (f ^ j)`.
* `MonicPowRoot.charpoly_eq_pow_of_trace_pow_eq`,
  `MonicPowRoot.matrix_charpolyRev_eq_pow_iff_trace_pow_eq`,
  `MonicPowRoot.matrix_charpoly_eq_pow_of_trace_pow_eq`: Shin's multiplicity-`m` cutout
  factorization over `[IsAddTorsionFree R]`.
* `MonicPowRoot.charpoly_eq_prod_of_pow_eq`, `MonicPowRoot.charpoly_eq_prod_of_nsmul_trace_pow_eq`,
  `MonicPowRoot.charpoly_eq_prod_of_isotypic_cutout`: multiplicity-`m` characteristic-polynomial
  cancellation for `f : Module.End R V`.
* `MonicPowRoot.witnessBlockFourInt_charpoly`, `MonicPowRoot.witnessSymmetricRat_cutout`,
  `MonicPowRoot.witnessCompanionInt_rank_six_cutout`, `MonicPowRoot.witnessUpperThreeInt_cutout`:
  concrete non-diagonal ground witnesses over `ℤ` and `ℚ`.
* `MonicPowRoot.char_two_trace_pow_eq_but_charpoly_ne`,
  `MonicPowRoot.char_two_nsmul_trace_eq_but_charpoly_ne`,
  `MonicPowRoot.zmod_four_coeff_zero_one_sq_counterexample`,
  `MonicPowRoot.zmod_four_monic_sq_counterexample`,
  `MonicPowRoot.dualNumber_zmod_two_coeff_zero_one_sq_counterexample`,
  `MonicPowRoot.dualNumber_zmod_two_monic_sq_counterexample`: positive-characteristic and
  `2`-torsion counterexamples over `ZMod 2`, `ZMod 4`, and `DualNumber (ZMod 2)`.

## Source correspondence

* Classical references: I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
  Oxford University Press (1995), Ch. I, §2; S. W. Shin, *Galois representations arising from some
  compact Shimura varieties*, Ann. of Math. (2) **173** (2011), 1645–1741, §5.4.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace MonicPowRoot

/-! ### First-order binomial perturbation and vanishing-order algebra in `R[X]` -/

section Perturbation

variable {R : Type*} [CommRing R]

/-- Explicit recursive polynomial remainder `S_k` satisfying
`(Q + Δ) ^ (k + 1) = Q ^ (k + 1) + (k + 1) • (Q ^ k * Δ) + Δ ^ 2 * S_k`. -/
noncomputable def powPerturbRem (Q Δ : R[X]) : ℕ → R[X]
  | 0 => 0
  | k + 1 => (k + 1) • Q ^ k + powPerturbRem Q Δ k * (Q + Δ)

@[scoped simp]
theorem powPerturbRem_zero (Q Δ : R[X]) : powPerturbRem Q Δ 0 = 0 :=
  rfl

@[scoped simp]
theorem powPerturbRem_succ (Q Δ : R[X]) (k : ℕ) :
    powPerturbRem Q Δ (k + 1) = (k + 1) • Q ^ k + powPerturbRem Q Δ k * (Q + Δ) :=
  rfl

private lemma add_pow_succ_eq_powPerturbRem (Q Δ : R[X]) (k : ℕ) :
    (Q + Δ) ^ (k + 1) = Q ^ (k + 1) + (k + 1) • (Q ^ k * Δ) + Δ ^ 2 * powPerturbRem Q Δ k := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, one_smul, powPerturbRem_zero, mul_zero,
      add_zero]
  | succ k ih =>
    rw [pow_succ (Q + Δ) (k + 1), ih, powPerturbRem_succ]
    simp only [pow_succ Q, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **First-order binomial perturbation identity in `R[X]`.** For every positive exponent `0 < m`,
`(Q + Δ) ^ m` expands as `Q ^ m + m • (Q ^ (m - 1) * Δ)` plus a multiple of `Δ ^ 2`. -/
theorem add_pow_eq_add_nsmul_add_sq_mul (Q Δ : R[X]) {m : ℕ} (hm : 0 < m) :
    (Q + Δ) ^ m = Q ^ m + m • (Q ^ (m - 1) * Δ) + Δ ^ 2 * powPerturbRem Q Δ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using add_pow_succ_eq_powPerturbRem Q Δ k

/-- Existential form of the first-order binomial perturbation in `R[X]`. -/
theorem exists_add_pow_eq_add_nsmul_add_sq_mul (Q Δ : R[X]) {m : ℕ} (hm : 0 < m) :
    ∃ S : R[X], (Q + Δ) ^ m = Q ^ m + m • (Q ^ (m - 1) * Δ) + Δ ^ 2 * S :=
  ⟨powPerturbRem Q Δ (m - 1), add_pow_eq_add_nsmul_add_sq_mul Q Δ hm⟩

/-- If `P` vanishes in degrees `≤ a` and `Q` vanishes in degrees `≤ b`, then `P * Q` vanishes in
degrees `≤ a + b + 1`. -/
theorem coeff_mul_eq_zero_of_vanish_le {P Q : R[X]} {a b : ℕ}
    (hP : ∀ i ≤ a, P.coeff i = 0) (hQ : ∀ j ≤ b, Q.coeff j = 0)
    {k : ℕ} (hk : k ≤ a + b + 1) :
    (P * Q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : x.1 ≤ a
  · rw [hP x.1 hx1, zero_mul]
  · have hx2 : x.2 ≤ b := by omega
    rw [hQ x.2 hx2, mul_zero]

/-- If `Δ` vanishes in degrees `≤ d`, then `Δ ^ 2` vanishes in degrees `≤ 2 * d + 1`. -/
theorem coeff_sq_eq_zero_of_vanish_le {Δ : R[X]} {d : ℕ}
    (hΔ : ∀ i ≤ d, Δ.coeff i = 0) {k : ℕ} (hk : k ≤ 2 * d + 1) :
    (Δ ^ 2).coeff k = 0 := by
  rw [sq]
  exact coeff_mul_eq_zero_of_vanish_le hΔ hΔ (by omega)

/-- If `Δ` vanishes in degrees `≤ d`, then `Δ ^ 2 * S` vanishes in all degrees `≤ 2 * d + 1` for
every polynomial `S : R[X]`. -/
theorem coeff_sq_mul_eq_zero_of_vanish_le {Δ : R[X]} (S : R[X]) {d : ℕ}
    (hΔ : ∀ i ≤ d, Δ.coeff i = 0) {k : ℕ} (hk : k ≤ 2 * d + 1) :
    (Δ ^ 2 * S).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ 2 * d + 1 := by omega
  rw [coeff_sq_eq_zero_of_vanish_le hΔ hx1, zero_mul]

/-- If `Δ` vanishes in degrees `≤ d`, then `(A * Δ).coeff (d + 1) = A.coeff 0 * Δ.coeff (d + 1)`
for every polynomial `A : R[X]`. -/
theorem coeff_mul_succ_of_right_vanish_le (A : R[X]) {Δ : R[X]} {d : ℕ}
    (hΔ : ∀ i ≤ d, Δ.coeff i = 0) :
    (A * Δ).coeff (d + 1) = A.coeff 0 * Δ.coeff (d + 1) := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (0, d + 1) ?_ ?_
  · intro x hx hne
    have hsum : x.1 + x.2 = d + 1 := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by
      intro h0
      apply hne
      ext
      · exact h0
      · omega
    have hx2 : x.2 ≤ d := by omega
    rw [hΔ x.2 hx2, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add (d + 1))) hnot

private lemma coeff_pow_zero_eq_pow (Q : R[X]) (k : ℕ) :
    (Q ^ k).coeff 0 = Q.coeff 0 ^ k := by
  rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]

end Perturbation

/-! ### Uniqueness of constant-term-`1` and monic polynomial `m`-th roots -/

section RootUniqueness

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]

/-- **Uniqueness of constant-term-`1` polynomial `m`-th roots.** Over a commutative ring `R`
without additive torsion, if `P, Q : R[X]` have constant coefficient `1`, `0 < m`, and
`P ^ m = Q ^ m`, then `P = Q`. -/
theorem eq_of_pow_eq_of_coeff_zero_eq_one {P Q : R[X]} {m : ℕ}
    (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) (hm : 0 < m) (hpow : P ^ m = Q ^ m) :
    P = Q := by
  suffices hcut : ∀ d : ℕ, ∀ k ≤ d, P.coeff k = Q.coeff k by
    exact (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun k ↦ hcut k k le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [hk0, hP, hQ]
  | succ d ih =>
    let Δ : R[X] := P - Q
    have hΔ_vanish : ∀ i ≤ d, Δ.coeff i = 0 := by
      intro i hi
      rw [ Polynomial.coeff_sub, ih i hi, sub_self]
    have hP_decomp : P = Q + Δ := (add_sub_cancel Q P).symm
    have hexp : Q ^ m = Q ^ m + m • (Q ^ (m - 1) * Δ) + Δ ^ 2 * powPerturbRem Q Δ (m - 1) := by
      calc
        Q ^ m = P ^ m := hpow.symm
        _ = (Q + Δ) ^ m := by rw [← hP_decomp]
        _ = Q ^ m + m • (Q ^ (m - 1) * Δ) + Δ ^ 2 * powPerturbRem Q Δ (m - 1) :=
          add_pow_eq_add_nsmul_add_sq_mul Q Δ hm
    have hcoeff := congrArg (fun f : R[X] ↦ f.coeff (d + 1)) hexp
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply] at hcoeff
    have hsq0 : (Δ ^ 2 * powPerturbRem Q Δ (m - 1)).coeff (d + 1) = 0 :=
      coeff_sq_mul_eq_zero_of_vanish_le (powPerturbRem Q Δ (m - 1)) hΔ_vanish (by omega)
    have hlin : (Q ^ (m - 1) * Δ).coeff (d + 1) = Δ.coeff (d + 1) := by
      rw [coeff_mul_succ_of_right_vanish_le (Q ^ (m - 1)) hΔ_vanish,
        coeff_pow_zero_eq_pow, hQ, one_pow, one_mul]
    rw [hsq0, add_zero, hlin] at hcoeff
    have hnsmul : m • Δ.coeff (d + 1) = m • (0 : R) := by
      rw [nsmul_zero]
      have hsub := congrArg (fun x : R ↦ x - (Q ^ m).coeff (d + 1)) hcoeff.symm
      simpa only [add_sub_cancel_left, sub_self] using hsub
    have hΔ_succ : Δ.coeff (d + 1) = 0 :=
      eq_of_nsmul_eq_nsmul_of_addCommute hm.ne' (AddCommute.all _ _) hnsmul
    intro k hk
    rcases Nat.of_le_succ hk with hkd | rfl
    · exact ih k hkd
    · exact sub_eq_zero.mp (by simpa only [Δ, Polynomial.coeff_sub] using hΔ_succ)

/-- Two constant-term-`1` polynomials over `[IsAddTorsionFree R]` have equal `m`-th powers (`0 < m`)
if and only if they are equal. -/
theorem pow_eq_pow_iff_of_coeff_zero_eq_one {P Q : R[X]} {m : ℕ}
    (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) (hm : 0 < m) :
    P ^ m = Q ^ m ↔ P = Q :=
  ⟨eq_of_pow_eq_of_coeff_zero_eq_one hP hQ hm, fun h ↦ h ▸ rfl⟩

/-- Unit constant-term generalization: if `P, Q : R[X]` share a unit constant coefficient, `0 < m`,
and `P ^ m = Q ^ m`, then `P = Q`. -/
theorem eq_of_pow_eq_of_isUnit_coeff_zero {P Q : R[X]} {m : ℕ}
    (hu : IsUnit (P.coeff 0)) (hc : P.coeff 0 = Q.coeff 0) (hm : 0 < m) (hpow : P ^ m = Q ^ m) :
    P = Q := by
  obtain ⟨u, hu_eq⟩ := hu
  let P₁ : R[X] := C (↑u⁻¹ : R) * P
  let Q₁ : R[X] := C (↑u⁻¹ : R) * Q
  have hP₁0 : P₁.coeff 0 = 1 := by
    simp only [P₁, coeff_C_mul, ← hu_eq, Units.inv_mul]
  have hQ₁0 : Q₁.coeff 0 = 1 := by
    simp only [Q₁, coeff_C_mul, ← hc, ← hu_eq, Units.inv_mul]
  have hpow₁ : P₁ ^ m = Q₁ ^ m := by
    simp only [P₁, Q₁, mul_pow, hpow]
  have heq₁ : P₁ = Q₁ := eq_of_pow_eq_of_coeff_zero_eq_one hP₁0 hQ₁0 hm hpow₁
  calc
    P = C (↑u : R) * P₁ := by
      simp only [P₁, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
    _ = C (↑u : R) * Q₁ := by rw [heq₁]
    _ = Q := by
      simp only [Q₁, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]

/-- **Uniqueness of monic polynomial `m`-th roots.** Over a commutative ring `R` without additive
torsion, if `P, Q : R[X]` are monic, `0 < m`, and `P ^ m = Q ^ m`, then `P = Q`. -/
theorem eq_of_monic_of_pow_eq {P Q : R[X]} {m : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hm : 0 < m) (hpow : P ^ m = Q ^ m) :
    P = Q := by
  nontriviality R
  have hdeg_mul : m * P.natDegree = m * Q.natDegree := by
    rw [← hP.natDegree_pow m, hpow, hQ.natDegree_pow m]
  have hdeg : P.natDegree = Q.natDegree := Nat.eq_of_mul_eq_mul_left hm hdeg_mul
  let N : ℕ := P.natDegree
  have hPref0 : (P.reflect N).coeff 0 = 1 := by
    rw [coeff_reflect, revAt_zero]
    exact hP.leadingCoeff
  have hQref0 : (Q.reflect N).coeff 0 = 1 := by
    rw [coeff_reflect, revAt_zero]
    change Q.coeff P.natDegree = 1
    rw [hdeg]
    exact hQ.leadingCoeff
  have href_pow : P.reflect N ^ m = Q.reflect N ^ m := by
    rw [← P.reflect_pow le_rfl m, hpow, Q.reflect_pow hdeg.symm.le m]
  have href_eq : P.reflect N = Q.reflect N :=
    eq_of_pow_eq_of_coeff_zero_eq_one hPref0 hQref0 hm href_pow
  calc
    P = (P.reflect N).reflect N := reflect_reflect.symm
    _ = (Q.reflect N).reflect N := by rw [href_eq]
    _ = Q := reflect_reflect

/-- Two monic polynomials over `[IsAddTorsionFree R]` have equal `m`-th powers (`0 < m`) if and
only if they are equal. -/
theorem pow_eq_pow_iff_of_monic {P Q : R[X]} {m : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hm : 0 < m) :
    P ^ m = Q ^ m ↔ P = Q :=
  ⟨eq_of_monic_of_pow_eq hP hQ hm, fun h ↦ h ▸ rfl⟩

/-- Taking the `m`-th power (`0 < m`) is injective on the subtype of monic polynomials over an
additive-torsion-free commutative ring. -/
theorem monic_pow_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun P : {P : R[X] // P.Monic} ↦ P.1 ^ m) := by
  intro P Q hpow
  ext1
  exact eq_of_monic_of_pow_eq P.2 Q.2 hm hpow

end RootUniqueness

/-! ### Multiplicity-`m` block-diagonal Satake model and `m`-fold direct-sum endomorphism -/

section IsotypicCutouts

/-- The multiplicity-`m` diagonal Satake reference matrix indexed by `Fin m × Fin n`, repeating the
Satake tuple `β : Fin n → R` across `m` identical copies of `Fin n`. -/
def isotypicDiagMatrix {R : Type*} [Zero R] (m : ℕ) {n : ℕ} (β : Fin n → R) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  Matrix.diagonal (fun p ↦ β p.2)

/-- The product index type `Fin m × Fin n` has cardinality `m * n`. -/
theorem card_fin_prod_fin (m n : ℕ) : Fintype.card (Fin m × Fin n) = m * n := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

section DiagBasic

variable {R : Type*} [CommRing R]

@[scoped simp]
theorem isotypicDiagMatrix_apply_same (m : ℕ) {n : ℕ} (β : Fin n → R) (p : Fin m × Fin n) :
    isotypicDiagMatrix m β p p = β p.2 := by
  simp only [isotypicDiagMatrix, diagonal_apply_eq]

theorem isotypicDiagMatrix_apply_of_ne (m : ℕ) {n : ℕ} (β : Fin n → R)
    {p q : Fin m × Fin n} (hpq : p ≠ q) :
    isotypicDiagMatrix m β p q = 0 := by
  simp only [isotypicDiagMatrix, diagonal_apply_ne _ hpq]

@[scoped simp]
theorem isotypicDiagMatrix_pow (m : ℕ) {n : ℕ} (β : Fin n → R) (j : ℕ) :
    isotypicDiagMatrix m β ^ j = isotypicDiagMatrix m (fun i ↦ β i ^ j) := by
  rw [isotypicDiagMatrix, diagonal_pow]
  rfl

@[scoped simp]
theorem det_isotypicDiagMatrix (m : ℕ) {n : ℕ} (β : Fin n → R) :
    (isotypicDiagMatrix m β).det = (∏ i : Fin n, β i) ^ m := by
  rw [isotypicDiagMatrix, det_diagonal, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The characteristic polynomial of `isotypicDiagMatrix m β` is `(∏ i, (X - C (β i))) ^ m`. -/
@[scoped simp]
theorem charpoly_isotypicDiagMatrix (m : ℕ) {n : ℕ} (β : Fin n → R) :
    (isotypicDiagMatrix m β).charpoly = (∏ i : Fin n, (X - C (β i))) ^ m := by
  rw [isotypicDiagMatrix, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The reversed characteristic polynomial `det (1 - X · isotypicDiagMatrix m β)` factors as
`(∏ i, (1 - C (β i) * X)) ^ m`. -/
@[scoped simp]
theorem charpolyRev_isotypicDiagMatrix (m : ℕ) {n : ℕ} (β : Fin n → R) :
    (isotypicDiagMatrix m β).charpolyRev = (∏ i : Fin n, (1 - C (β i) * X)) ^ m := by
  rw [isotypicDiagMatrix, Matrix.charpolyRev_diagonal, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

@[scoped simp]
theorem trace_isotypicDiagMatrix (m : ℕ) {n : ℕ} (β : Fin n → R) :
    (isotypicDiagMatrix m β).trace = m • ∑ i : Fin n, β i := by
  rw [isotypicDiagMatrix, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- For every positive integer `1 ≤ j`, the trace of the `j`-th power of `isotypicDiagMatrix m β`
is `m • ∑ i, β i ^ j`. -/
theorem trace_isotypicDiagMatrix_pow (m : ℕ) {n : ℕ} (β : Fin n → R) {j : ℕ} (_hj : 1 ≤ j) :
    ((isotypicDiagMatrix m β) ^ j).trace = m • ∑ i : Fin n, (β i) ^ j := by
  rw [isotypicDiagMatrix_pow, trace_isotypicDiagMatrix]

/-- Unbounded power-trace formula for `isotypicDiagMatrix m β` for every `j : ℕ` (using the ring
convention `x ^ 0 = 1` at `j = 0`). -/
theorem trace_isotypicDiagMatrix_pow_nat (m : ℕ) {n : ℕ} (β : Fin n → R) (j : ℕ) :
    ((isotypicDiagMatrix m β) ^ j).trace = m • ∑ i : Fin n, (β i) ^ j := by
  rw [isotypicDiagMatrix_pow, trace_isotypicDiagMatrix]

/-- At exponent `j = 0`, `((isotypicDiagMatrix m β) ^ 0).trace` equals the dimension `m * n` cast
into `R`. -/
theorem trace_isotypicDiagMatrix_pow_zero (m : ℕ) {n : ℕ} (β : Fin n → R) :
    ((isotypicDiagMatrix m β) ^ 0).trace = ((m * n : ℕ) : R) := by
  rw [trace_isotypicDiagMatrix_pow_nat]
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, mul_one]

end DiagBasic

section PiCopy

/-- The `m`-fold diagonal direct-sum endomorphism `f^⊕m` on `Fin m → V`, applying `f`
coordinatewise to each of the `m` copies of `V`. -/
def piCopyEnd (m : ℕ) {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (f : Module.End R V) : Module.End R (Fin m → V) where
  toFun v a := f (v a)
  map_add' u v := funext fun a ↦ map_add f (u a) (v a)
  map_smul' r v := funext fun a ↦ map_smul f r (v a)

section PiCopySemiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

@[scoped simp]
theorem piCopyEnd_apply (m : ℕ) (f : Module.End R V) (v : Fin m → V) (a : Fin m) :
    piCopyEnd m f v a = f (v a) :=
  rfl

@[scoped simp]
theorem piCopyEnd_zero (m : ℕ) : piCopyEnd m (0 : Module.End R V) = 0 := by
  ext v a
  rfl

@[scoped simp]
theorem piCopyEnd_one (m : ℕ) : piCopyEnd m (1 : Module.End R V) = 1 := by
  ext v a
  rfl

theorem piCopyEnd_add (m : ℕ) (f g : Module.End R V) :
    piCopyEnd m (f + g) = piCopyEnd m f + piCopyEnd m g := by
  ext v a
  rfl

theorem piCopyEnd_mul (m : ℕ) (f g : Module.End R V) :
    piCopyEnd m (f * g) = piCopyEnd m f * piCopyEnd m g := by
  ext v a
  rfl

@[scoped simp]
theorem piCopyEnd_pow (m : ℕ) (f : Module.End R V) (j : ℕ) :
    piCopyEnd m f ^ j = piCopyEnd m (f ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, piCopyEnd_one]
  | succ j ih =>
    rw [pow_succ, pow_succ, ih, piCopyEnd_mul]

private def piFinSuccLinearEquiv (m : ℕ) : (Fin (m + 1) → V) ≃ₗ[R] V × (Fin m → V) where
  toFun g := (g 0, fun i ↦ g i.succ)
  map_add' g₁ g₂ := by
    ext1
    · rfl
    · rfl
  map_smul' r g := by
    ext1
    · rfl
    · rfl
  invFun p := Fin.cases p.1 p.2
  left_inv g := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv p := by
    rcases p with ⟨x, h⟩
    ext1
    · rfl
    · funext i
      rfl

private noncomputable def basisFinZeroPi : Module.Basis (Fin 0) R (Fin 0 → V) :=
  Module.Basis.ofRepr
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by simp only [add_zero]
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_zero]
      invFun := fun _ ↦ 0
      left_inv := fun v ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun c ↦ Finsupp.ext fun i ↦ Fin.elim0 i }

end PiCopySemiring

section PiCopyFree

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private lemma piFinSuccLinearEquiv_conj_piCopyEnd (m : ℕ) (f : Module.End R V) :
    (piFinSuccLinearEquiv (R := R) (V := V) m).conj (piCopyEnd (m + 1) f) =
      LinearMap.prodMap f (piCopyEnd m f) := by
  refine LinearMap.ext fun p ↦ ?_
  rcases p with ⟨x, h⟩
  ext1
  · rfl
  · funext i
    rfl

private lemma trace_conj_linearEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [Module.Free R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) (φ : Module.End R M₁) :
    LinearMap.trace R M₂ (e.conj φ) = LinearMap.trace R M₁ φ := by
  classical
  let b := Module.Free.chooseBasis R M₁
  rw [LinearMap.trace_eq_matrix_trace R (b.map e), LinearMap.trace_eq_matrix_trace R b]
  congr 1
  ext i j
  simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_apply_apply]

variable [Module.Free R V] [Module.Finite R V]

/-- The characteristic polynomial of the `m`-fold direct-sum endomorphism `piCopyEnd m f` on
`Fin m → V` is `(f.charpoly) ^ m`. -/
@[scoped simp]
theorem charpoly_piCopyEnd (m : ℕ) (f : Module.End R V) :
    (piCopyEnd m f).charpoly = f.charpoly ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, ← LinearMap.charpoly_toMatrix (piCopyEnd 0 f) (basisFinZeroPi (R := R) (V := V))]
    exact Matrix.charpoly_isEmpty
  | succ m ih =>
    have hconj := LinearEquiv.charpoly_conj
      (piFinSuccLinearEquiv (R := R) (V := V) m) (piCopyEnd (m + 1) f)
    rw [piFinSuccLinearEquiv_conj_piCopyEnd, LinearMap.charpoly_prodMap, ih, ← pow_succ'] at hconj
    exact hconj.symm

/-- The trace of `piCopyEnd m f` on `Fin m → V` equals `m • LinearMap.trace R V f`. -/
@[scoped simp]
theorem trace_piCopyEnd (m : ℕ) (f : Module.End R V) :
    LinearMap.trace R (Fin m → V) (piCopyEnd m f) = m • LinearMap.trace R V f := by
  induction m with
  | zero =>
    rw [zero_smul,
      LinearMap.trace_eq_matrix_trace R (basisFinZeroPi (R := R) (V := V)) (piCopyEnd 0 f)]
    exact Matrix.trace_eq_zero_of_isEmpty _
  | succ m ih =>
    have hconj := trace_conj_linearEquiv
      (piFinSuccLinearEquiv (R := R) (V := V) m) (piCopyEnd (m + 1) f)
    rw [piFinSuccLinearEquiv_conj_piCopyEnd, LinearMap.trace_prodMap', ih, ← succ_nsmul'] at hconj
    exact hconj.symm

/-- For every `j : ℕ`, the trace of `(piCopyEnd m f) ^ j` is `m • trace (f ^ j)`. -/
theorem trace_piCopyEnd_pow (m : ℕ) (f : Module.End R V) (j : ℕ) :
    LinearMap.trace R (Fin m → V) (piCopyEnd m f ^ j) = m • LinearMap.trace R V (f ^ j) := by
  rw [piCopyEnd_pow, trace_piCopyEnd]

/-- Over a ring satisfying `StrongRankCondition`, the `m`-fold product module `Fin m → V` has rank
`m * Module.finrank R V`. -/
theorem finrank_pi_fin [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (Fin m → V) = m * Module.finrank R V := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end PiCopyFree

end PiCopy

end IsotypicCutouts

/-! ### Shin multiplicity-`m` cutout factorization and cancellation theorems -/

section ShinCutout

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]

/-- **Dimension-free reversed-characteristic-polynomial cutout characterization.** Over an
additive-torsion-free commutative ring `R`, a square matrix `A : Matrix ι ι R` (of arbitrary finite
size) satisfies `A.charpolyRev = (∏ i, (1 - C (β i) * X)) ^ m` if and only if its positive power
traces equal `m • ∑ i, β i ^ j` for all `0 < j`. -/
theorem matrix_charpolyRev_eq_pow_iff_trace_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (m : ℕ) {n : ℕ} (β : Fin n → R) :
    A.charpolyRev = (∏ i : Fin n, (1 - C (β i) * X)) ^ m ↔
      ∀ j, 0 < j → (A ^ j).trace = m • ∑ i : Fin n, (β i) ^ j := by
  rw [← charpolyRev_isotypicDiagMatrix m β, Matrix.charpolyRev_eq_iff_trace_pow_eq]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  rw [trace_isotypicDiagMatrix_pow m β hj]

/-- **Matrix multiplicity-`m` cutout factorization.** Over `[IsAddTorsionFree R]`, if `A` has size
`m * n` and `(A ^ j).trace = m • ∑ i, β i ^ j` for `1 ≤ j ≤ m * n`, then
`A.charpoly = (∏ i, (X - C (β i))) ^ m`. -/
theorem matrix_charpoly_eq_pow_of_trace_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) {m n : ℕ} (β : Fin n → R) (hcard : Fintype.card ι = m * n)
    (htrace : ∀ j, 1 ≤ j → j ≤ m * n → (A ^ j).trace = m • ∑ i : Fin n, (β i) ^ j) :
    A.charpoly = (∏ i : Fin n, (X - C (β i))) ^ m := by
  have hsz : Fintype.card ι = Fintype.card (Fin m × Fin n) := by
    rw [hcard, card_fin_prod_fin]
  rw [← charpoly_isotypicDiagMatrix m β]
  refine Matrix.charpoly_eq_of_trace_pow_eq hsz fun j hj hle ↦ ?_
  rw [hcard] at hle
  rw [htrace j hj hle, trace_isotypicDiagMatrix_pow m β hj]

private lemma toLin'_pow {R₀ ι : Type*} [CommRing R₀] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R₀) (j : ℕ) :
    A.toLin' ^ j = (A ^ j).toLin' := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.toLin'_one]
    rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]

private lemma trace_toLin'_pow {R₀ ι : Type*} [CommRing R₀] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R₀) (j : ℕ) :
    LinearMap.trace R₀ (ι → R₀) (A.toLin' ^ j) = (A ^ j).trace := by
  rw [toLin'_pow, Matrix.trace_toLin'_eq]

/-- **Shin Multiplicity-`m` Cutout Factorization Theorem.** Over an additive-torsion-free
commutative ring `R`, let `W` be a finite free `R`-module of rank `m * n` and `F : Module.End R W`.
If `LinearMap.trace R W (F ^ j) = m • ∑ i, β i ^ j` for all `1 ≤ j ≤ m * n`, then
`F.charpoly = (∏ i, (X - C (β i))) ^ m`. -/
theorem charpoly_eq_pow_of_trace_pow_eq {W : Type*} [AddCommGroup W] [Module R W]
    [Module.Free R W] [Module.Finite R W] (F : Module.End R W) {m n : ℕ} (β : Fin n → R)
    (hrank : Module.finrank R W = m * n)
    (htrace : ∀ j, 1 ≤ j → j ≤ m * n → LinearMap.trace R W (F ^ j) = m • ∑ i : Fin n, (β i) ^ j) :
    F.charpoly = (∏ i : Fin n, (X - C (β i))) ^ m := by
  nontriviality R
  let G : Module.End R (Fin m × Fin n → R) := (isotypicDiagMatrix m β).toLin'
  have hMN : Module.finrank R W = Module.finrank R (Fin m × Fin n → R) := by
    rw [hrank, Module.finrank_pi, card_fin_prod_fin]
  have hFG : F.charpoly = G.charpoly := by
    refine LinearMap.charpoly_eq_of_trace_pow_eq hMN fun j hj hle ↦ ?_
    rw [hrank] at hle
    rw [htrace j hj hle, trace_toLin'_pow, trace_isotypicDiagMatrix_pow m β hj]
  rw [hFG, Matrix.charpoly_toLin', charpoly_isotypicDiagMatrix]

/-- Reversed characteristic polynomial consequence of Shin's multiplicity-`m` cutout: under the
same hypotheses as `charpoly_eq_pow_of_trace_pow_eq`, `F.charpoly.reverse` factors as
`(∏ i, (1 - C (β i) * X)) ^ m`. -/
theorem reverse_charpoly_eq_pow_of_trace_pow_eq {W : Type*} [AddCommGroup W] [Module R W]
    [Module.Free R W] [Module.Finite R W] (F : Module.End R W) {m n : ℕ} (β : Fin n → R)
    (hrank : Module.finrank R W = m * n)
    (htrace : ∀ j, 1 ≤ j → j ≤ m * n → LinearMap.trace R W (F ^ j) = m • ∑ i : Fin n, (β i) ^ j) :
    F.charpoly.reverse = (∏ i : Fin n, (1 - C (β i) * X)) ^ m := by
  nontriviality R
  have hF := charpoly_eq_pow_of_trace_pow_eq F β hrank htrace
  rw [hF, ← charpoly_isotypicDiagMatrix m β, Matrix.reverse_charpoly,
    charpolyRev_isotypicDiagMatrix]

/-- **Endomorphism characteristic-polynomial `m`-th root cancellation.** For any two endomorphisms
of finite free `R`-modules over `[IsAddTorsionFree R]`, equality of `(·.charpoly) ^ m` (`0 < m`)
forces equality of characteristic polynomials. -/
theorem charpoly_eq_of_charpoly_pow_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module.Free R V₁] [Module.Finite R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₂] [Module.Finite R V₂] {f : Module.End R V₁} {g : Module.End R V₂}
    {m : ℕ} (hm : 0 < m) (hpow : f.charpoly ^ m = g.charpoly ^ m) :
    f.charpoly = g.charpoly :=
  eq_of_monic_of_pow_eq f.charpoly_monic g.charpoly_monic hm hpow

/-- **Multiplicity-`m` cancellation from characteristic-polynomial powers.** Over
`[IsAddTorsionFree R]`, if `f : Module.End R V` on a finite free `R`-module satisfies `0 < m` and
`f.charpoly ^ m = (∏ i, (X - C (β i))) ^ m`, then `f.charpoly = ∏ i, (X - C (β i))`. -/
theorem charpoly_eq_prod_of_pow_eq {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (f : Module.End R V) {m n : ℕ} (β : Fin n → R)
    (hm : 0 < m) (hpow : f.charpoly ^ m = (∏ i : Fin n, (X - C (β i))) ^ m) :
    f.charpoly = ∏ i : Fin n, (X - C (β i)) := by
  have hmonic_prod : (∏ i : Fin n, (X - C (β i))).Monic :=
    monic_prod_of_monic Finset.univ (fun i ↦ X - C (β i)) fun i _ ↦ monic_X_sub_C (β i)
  exact eq_of_monic_of_pow_eq f.charpoly_monic hmonic_prod hm hpow

/-- **Multiplicity-`m` cancellation from `m`-scaled power traces.** Over `[IsAddTorsionFree R]`, if
`V` is finite free of rank `n`, `0 < m`, and `m • trace (f ^ j) = m • ∑ i, β i ^ j` for all
`1 ≤ j ≤ n`, then `f.charpoly = ∏ i, (X - C (β i))`. -/
theorem charpoly_eq_prod_of_nsmul_trace_pow_eq {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (f : Module.End R V) {m n : ℕ} (β : Fin n → R)
    (hrank : Module.finrank R V = n) (hm : 0 < m)
    (htrace : ∀ j, 1 ≤ j → j ≤ n →
      m • LinearMap.trace R V (f ^ j) = m • ∑ i : Fin n, (β i) ^ j) :
    f.charpoly = ∏ i : Fin n, (X - C (β i)) := by
  have hrank₁ : Module.finrank R V = 1 * n := by
    rw [Nat.one_mul, hrank]
  have htrace₁ : ∀ j, 1 ≤ j → j ≤ 1 * n →
      LinearMap.trace R V (f ^ j) = 1 • ∑ i : Fin n, (β i) ^ j := by
    intro j hj hle
    rw [Nat.one_mul] at hle
    rw [one_smul]
    exact eq_of_nsmul_eq_nsmul_of_addCommute hm.ne' (AddCommute.all _ _) (htrace j hj hle)
  simpa only [pow_one] using charpoly_eq_pow_of_trace_pow_eq f β hrank₁ htrace₁

/-- **Full Shin §5.4 Isotypic Cutout Bridge.** Let `W` be finite free of rank `m * n` carrying an
endomorphism `F : Module.End R W`, and let `V` be finite free of rank `n` carrying
`f : Module.End R V` with `0 < m`. If the power traces of `F` match both `m • trace (f ^ j)` and
`m • ∑ i, β i ^ j` for `1 ≤ j ≤ m * n`, then `F.charpoly = f.charpoly ^ m` and
`f.charpoly = ∏ i, (X - C (β i))`. -/
theorem charpoly_eq_prod_of_isotypic_cutout {W V : Type*}
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (F : Module.End R W) (f : Module.End R V) {m n : ℕ} (β : Fin n → R)
    (hrankW : Module.finrank R W = m * n) (hrankV : Module.finrank R V = n) (hm : 0 < m)
    (htrace_f : ∀ j, 1 ≤ j → j ≤ m * n →
      LinearMap.trace R W (F ^ j) = m • LinearMap.trace R V (f ^ j))
    (htrace_β : ∀ j, 1 ≤ j → j ≤ m * n →
      LinearMap.trace R W (F ^ j) = m • ∑ i : Fin n, (β i) ^ j) :
    F.charpoly = f.charpoly ^ m ∧ f.charpoly = ∏ i : Fin n, (X - C (β i)) := by
  have hFf : F.charpoly = f.charpoly ^ m := by
    nontriviality R
    have hMN : Module.finrank R W = Module.finrank R (Fin m → V) := by
      rw [hrankW, finrank_pi_fin, hrankV]
    have hcp : F.charpoly = (piCopyEnd m f).charpoly := by
      refine LinearMap.charpoly_eq_of_trace_pow_eq hMN fun j hj hle ↦ ?_
      rw [hrankW] at hle
      rw [htrace_f j hj hle, trace_piCopyEnd_pow]
    rw [hcp, charpoly_piCopyEnd]
  have hFβ : F.charpoly = (∏ i : Fin n, (X - C (β i))) ^ m :=
    charpoly_eq_pow_of_trace_pow_eq F β hrankW htrace_β
  refine ⟨hFf, ?_⟩
  exact charpoly_eq_prod_of_pow_eq f β hm (hFf.symm.trans hFβ)

end ShinCutout

/-! ### Concrete ground producers over `ℤ` and `ℚ` -/

section GroundWitnesses

/-- Explicit characteristic polynomial of a `2 × 2` matrix over any commutative ring. -/
theorem charpoly_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  have hdet : M.charpoly = M.charmatrix.det := rfl
  have h00 : M.charmatrix 0 0 = X - C (M 0 0) := Matrix.charmatrix_apply_eq M 0
  have h11 : M.charmatrix 1 1 = X - C (M 1 1) := Matrix.charmatrix_apply_eq M 1
  have h01 : M.charmatrix 0 1 = -C (M 0 1) := Matrix.charmatrix_apply_ne M 0 1 (by decide)
  have h10 : M.charmatrix 1 0 = -C (M 1 0) := Matrix.charmatrix_apply_ne M 1 0 (by decide)
  rw [hdet, Matrix.det_fin_two, h00, h11, h01, h10]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Non-diagonal `2 × 2` integer matrix `[[1, -3], [1, 2]]` with irreducible quadratic
characteristic polynomial `X ^ 2 - 3 * X + 5`. -/
def witnessQuadMatrixInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -3
    | 1, 0 => 1
    | 1, 1 => 2

/-- Non-diagonal `4 × 4` upper block-triangular integer matrix `[[M₀, I₂], [0, M₀]]` on
`Fin 2 ⊕ Fin 2` whose characteristic polynomial is `(X ^ 2 - 3 * X + 5) ^ 2`. -/
def witnessBlockFourInt : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks witnessQuadMatrixInt 1 0 witnessQuadMatrixInt

/-- **Ground Producer 1 (`m = 2, n = 2` over `ℤ`, non-diagonal block operator).** The matrix
`witnessBlockFourInt` is non-diagonal, has characteristic polynomial `(X ^ 2 - 3 * X + 5) ^ 2`, and
monic square-root cancellation uniquely recovers `X ^ 2 - 3 * X + 5` for any rank-`2` endomorphism
with matching squared characteristic polynomial (instantiated by `witnessQuadMatrixIntᵀ.toLin'`). -/
theorem witnessBlockFourInt_charpoly :
    ¬ witnessBlockFourInt.IsDiag ∧
      witnessBlockFourInt.charpoly = (X ^ 2 - 3 * X + 5 : ℤ[X]) ^ 2 ∧
      (witnessQuadMatrixIntᵀ.toLin').charpoly = (X ^ 2 - 3 * X + 5 : ℤ[X]) := by
  have hbase : witnessQuadMatrixInt.charpoly = (X ^ 2 - 3 * X + 5 : ℤ[X]) := by
    rw [charpoly_fin_two]
    have h00 : witnessQuadMatrixInt 0 0 = 1 := rfl
    have h01 : witnessQuadMatrixInt 0 1 = -3 := rfl
    have h10 : witnessQuadMatrixInt 1 0 = 1 := rfl
    have h11 : witnessQuadMatrixInt 1 1 = 2 := rfl
    rw [h00, h01, h10, h11]
    norm_num
  have hblk : witnessBlockFourInt.charpoly = (X ^ 2 - 3 * X + 5 : ℤ[X]) ^ 2 := by
    rw [witnessBlockFourInt, Matrix.charpoly_fromBlocks_zero₂₁, hbase, ← sq]
  have hnot_diag : ¬ witnessBlockFourInt.IsDiag := by
    intro hdiag
    have hne : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0 := Sum.inl_ne_inr
    have hval : witnessBlockFourInt (Sum.inl 0) (Sum.inr 0) = 1 := rfl
    exact one_ne_zero (hval.symm.trans (hdiag hne))
  have hrec : (witnessQuadMatrixIntᵀ.toLin').charpoly = (X ^ 2 - 3 * X + 5 : ℤ[X]) := by
    have hmonic_target : (X ^ 2 - 3 * X + 5 : ℤ[X]).Monic := by
      rw [← hbase]
      exact witnessQuadMatrixInt.charpoly_monic
    have hsq : (witnessQuadMatrixIntᵀ.toLin').charpoly ^ 2 = (X ^ 2 - 3 * X + 5 : ℤ[X]) ^ 2 := by
      rw [Matrix.charpoly_toLin', Matrix.charpoly_transpose, hbase]
    exact eq_of_monic_of_pow_eq (witnessQuadMatrixIntᵀ.toLin').charpoly_monic hmonic_target
      (by decide) hsq
  exact ⟨hnot_diag, hblk, hrec⟩

/-- Non-diagonal symmetric `2 × 2` rational matrix `[[1/2, 1], [1, 1/2]]` with Satake parameters
`3/2` and `-1/2`. -/
def witnessSymmetricRat : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1 / 2

/-- **Ground Producer 2 (`m = 2, n = 2` over `ℚ`, non-diagonal rational Satake cutout).** On the
rank-`4` rational space `Fin 2 → (Fin 2 → ℚ)`, `piCopyEnd 2 witnessSymmetricRat.toLin'` matches the
multiplicity-`2` power sums of `β = ![3/2, -1/2]` for all `j ≥ 1`, factoring its characteristic
polynomial as `((X - 3/2)(X + 1/2))^2` and recovering `(X - 3/2)(X + 1/2)` in rank `2`. -/
theorem witnessSymmetricRat_cutout :
    let β : Fin 2 → ℚ := ![3 / 2, -1 / 2]
    let f : Module.End ℚ (Fin 2 → ℚ) := witnessSymmetricRat.toLin'
    let F : Module.End ℚ (Fin 2 → (Fin 2 → ℚ)) := piCopyEnd 2 f
    ¬ witnessSymmetricRat.IsDiag ∧
      (∀ j, 1 ≤ j → j ≤ 4 → LinearMap.trace ℚ (Fin 2 → (Fin 2 → ℚ)) (F ^ j) =
        2 • ∑ i : Fin 2, β i ^ j) ∧
      F.charpoly = (∏ i : Fin 2, (X - C (β i))) ^ 2 ∧
      f.charpoly = ∏ i : Fin 2, (X - C (β i)) := by
  intro β f F
  have hnot_diag : ¬ witnessSymmetricRat.IsDiag := by
    intro hdiag
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have hval : witnessSymmetricRat 0 1 = 1 := rfl
    exact one_ne_zero (hval.symm.trans (hdiag hne))
  have hcp_eq : witnessSymmetricRat.charpoly = (Matrix.diagonal β).charpoly := by
    rw [charpoly_fin_two, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have h00 : witnessSymmetricRat 0 0 = 1 / 2 := rfl
    have h01 : witnessSymmetricRat 0 1 = 1 := rfl
    have h10 : witnessSymmetricRat 1 0 = 1 := rfl
    have h11 : witnessSymmetricRat 1 1 = 1 / 2 := rfl
    have hβ0 : β 0 = 3 / 2 := rfl
    have hβ1 : β 1 = -1 / 2 := rfl
    rw [h00, h01, h10, h11, hβ0, hβ1]
    have hsum : (1 / 2 + 1 / 2 : ℚ) = 3 / 2 + (-1 / 2) := by norm_num
    have hdet2 : (1 / 2 * (1 / 2) - 1 * 1 : ℚ) = 3 / 2 * (-1 / 2) := by norm_num
    rw [hsum, hdet2, map_add, map_mul]
    ring
  have htr_all : ∀ j, 0 < j → (witnessSymmetricRat ^ j).trace = ∑ i : Fin 2, β i ^ j := by
    intro j hj
    have htr := (Matrix.charpoly_eq_iff_trace_pow_eq (R := ℚ) rfl).mp hcp_eq j hj
    rw [diagonal_pow, trace_diagonal] at htr
    exact htr
  have htr_F : ∀ j, 1 ≤ j → j ≤ 4 →
      LinearMap.trace ℚ (Fin 2 → (Fin 2 → ℚ)) (F ^ j) = 2 • ∑ i : Fin 2, β i ^ j := by
    intro j hj _hle
    rw [trace_piCopyEnd_pow, trace_toLin'_pow, htr_all j hj]
  have hrankW : Module.finrank ℚ (Fin 2 → (Fin 2 → ℚ)) = 2 * 2 := by
    rw [finrank_pi_fin, Module.finrank_pi, Fintype.card_fin]
  have hrankV : Module.finrank ℚ (Fin 2 → ℚ) = 2 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hcut := charpoly_eq_prod_of_isotypic_cutout F f β hrankW hrankV (by decide)
    (fun j _ _ ↦ trace_piCopyEnd_pow 2 f j) htr_F
  exact ⟨hnot_diag, htr_F, hcut.1 ▸ charpoly_eq_pow_of_trace_pow_eq F β hrankW htr_F, hcut.2⟩

/-- Non-diagonal `2 × 2` integer companion matrix `[[0, 6], [1, -1]]` of
`(X - 2) * (X + 3) = X ^ 2 + X - 6`. -/
def witnessCompanionInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 6
    | 1, 0 => 1
    | 1, 1 => -1

/-- **Ground Producer 3 (`m = 3, n = 2` rank-`6` module over `ℤ`).** The `3`-fold direct sum of the
companion operator `witnessCompanionInt.toLin'` on `Fin 3 → (Fin 2 → ℤ)` has rank `6`, matches the
`3`-multiplicity Satake power sums `3 • (2 ^ j + (-3) ^ j)` for `1 ≤ j ≤ 6`, and Shin cancellation
recovers `f.charpoly = X ^ 2 + X - 6`. -/
theorem witnessCompanionInt_rank_six_cutout :
    let β : Fin 2 → ℤ := ![2, -3]
    let f : Module.End ℤ (Fin 2 → ℤ) := witnessCompanionInt.toLin'
    let F : Module.End ℤ (Fin 3 → (Fin 2 → ℤ)) := piCopyEnd 3 f
    Module.finrank ℤ (Fin 3 → (Fin 2 → ℤ)) = 6 ∧
      (∀ j, 1 ≤ j → j ≤ 6 → LinearMap.trace ℤ (Fin 3 → (Fin 2 → ℤ)) (F ^ j) =
        3 • ∑ i : Fin 2, β i ^ j) ∧
      F.charpoly = (X ^ 2 + X - 6 : ℤ[X]) ^ 3 ∧
      f.charpoly = (X ^ 2 + X - 6 : ℤ[X]) := by
  intro β f F
  have hrank6 : Module.finrank ℤ (Fin 3 → (Fin 2 → ℤ)) = 6 := by
    rw [finrank_pi_fin, Module.finrank_pi, Fintype.card_fin]
  have hprod_poly : (∏ i : Fin 2, (X - C (β i))) = (X ^ 2 + X - 6 : ℤ[X]) := by
    rw [Fin.prod_univ_two]
    have hβ0 : β 0 = 2 := rfl
    have hβ1 : β 1 = -3 := rfl
    rw [hβ0, hβ1]
    simp only [map_ofNat, map_neg]
    ring
  have hcp_mat : witnessCompanionInt.charpoly = (Matrix.diagonal β).charpoly := by
    rw [charpoly_fin_two, Matrix.charpoly_diagonal, hprod_poly]
    have h00 : witnessCompanionInt 0 0 = 0 := rfl
    have h01 : witnessCompanionInt 0 1 = 6 := rfl
    have h10 : witnessCompanionInt 1 0 = 1 := rfl
    have h11 : witnessCompanionInt 1 1 = -1 := rfl
    rw [h00, h01, h10, h11]
    norm_num
    ring
  have htr_F : ∀ j, 1 ≤ j → j ≤ 6 →
      LinearMap.trace ℤ (Fin 3 → (Fin 2 → ℤ)) (F ^ j) = 3 • ∑ i : Fin 2, β i ^ j := by
    intro j hj _hle
    rw [trace_piCopyEnd_pow, trace_toLin'_pow]
    have htr_j := (Matrix.charpoly_eq_iff_trace_pow_eq (R := ℤ) rfl).mp hcp_mat j hj
    rw [diagonal_pow, trace_diagonal] at htr_j
    rw [htr_j]
    rfl
  have hF_cp : F.charpoly = (X ^ 2 + X - 6 : ℤ[X]) ^ 3 := by
    have hcut := charpoly_eq_pow_of_trace_pow_eq F β (m := 3) hrank6 htr_F
    rwa [hprod_poly] at hcut
  have hf_cp : f.charpoly = (X ^ 2 + X - 6 : ℤ[X]) := by
    have hrankV : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hnsmul : ∀ j, 1 ≤ j → j ≤ 2 →
        3 • LinearMap.trace ℤ (Fin 2 → ℤ) (f ^ j) = 3 • ∑ i : Fin 2, β i ^ j := by
      intro j hj hle
      rw [← trace_piCopyEnd_pow 3 f j]
      exact htr_F j hj (by omega)
    rw [charpoly_eq_prod_of_nsmul_trace_pow_eq f β hrankV (by decide) hnsmul, hprod_poly]
  exact ⟨hrank6, htr_F, hF_cp, hf_cp⟩

/-- Non-diagonal `3 × 3` upper-triangular integer matrix with diagonal `(1, -2, 4)` and nonzero
off-diagonal entry `7` at `(0, 1)`. -/
def witnessUpperThreeInt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = j then ![1, -2, 4] i
    else if i = 0 ∧ j = 1 then 7
    else 0

/-- **Ground Producer 4 (`m = 2, n = 3` rank-`6` module over `ℤ`).** Non-diagonal `3 × 3`
upper-triangular witness recovering the cubic Satake polynomial `(X - 1)(X + 2)(X - 4)` from its
rank-`6` multiplicity-`2` direct sum. -/
theorem witnessUpperThreeInt_cutout :
    let β : Fin 3 → ℤ := ![1, -2, 4]
    let f : Module.End ℤ (Fin 3 → ℤ) := witnessUpperThreeInt.toLin'
    let F : Module.End ℤ (Fin 2 → (Fin 3 → ℤ)) := piCopyEnd 2 f
    ¬ witnessUpperThreeInt.IsDiag ∧
      F.charpoly = (∏ i : Fin 3, (X - C (β i))) ^ 2 ∧
      f.charpoly = ((X - 1) * (X + 2) * (X - 4) : ℤ[X]) := by
  intro β f F
  have hnot_diag : ¬ witnessUpperThreeInt.IsDiag := by
    intro hdiag
    have hne : (0 : Fin 3) ≠ 1 := by decide
    have hval : witnessUpperThreeInt 0 1 = 7 := rfl
    have h7 : (7 : ℤ) ≠ 0 := by decide
    exact h7 (hval.symm.trans (hdiag hne))
  have htri : witnessUpperThreeInt.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot01 : ¬ (i = 0 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hij (by decide)
    simp only [witnessUpperThreeInt, of_apply, ite_eq_right hne, ite_eq_right hnot01]
  have hdiag_eq : ∀ i : Fin 3, witnessUpperThreeInt i i = β i := by
    intro i
    simp only [witnessUpperThreeInt, of_apply, ↓reduceIte, β]
  have hprod_β : (∏ i : Fin 3, (X - C (β i))) =
      ((X - 1) * (X + 2) * (X - 4) : ℤ[X]) := by
    rw [Fin.prod_univ_three]
    have hβ0 : β 0 = 1 := rfl
    have hβ1 : β 1 = -2 := rfl
    have hβ2 : β 2 = 4 := rfl
    rw [hβ0, hβ1, hβ2]
    simp only [map_one, map_neg, map_ofNat]
    ring
  have hf_β : f.charpoly = ∏ i : Fin 3, (X - C (β i)) := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_of_isUpperTriangular _ htri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hdiag_eq i]
  have hf_cp : f.charpoly = ((X - 1) * (X + 2) * (X - 4) : ℤ[X]) := by
    rw [hf_β, hprod_β]
  have hF_cp : F.charpoly = (∏ i : Fin 3, (X - C (β i))) ^ 2 := by
    rw [charpoly_piCopyEnd, hf_β]
  exact ⟨hnot_diag, hF_cp, hf_cp⟩

end GroundWitnesses

/-! ### Positive-characteristic and `2`-torsion sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness Counterexample 1A (`ZMod 2`, Newton trace-to-charpoly failure).** Over the field
`ZMod 2` of characteristic `2`, the `2 × 2` identity matrix `A = 1` and zero matrix `B = 0` satisfy
`(A ^ j).trace = (B ^ j).trace` for every `0 < j`, yet `A.charpoly ≠ B.charpoly` and
`A.charpolyRev ≠ B.charpolyRev`. -/
theorem char_two_trace_pow_eq_but_charpoly_ne :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := 0
    (∀ j, 0 < j → (A ^ j).trace = (B ^ j).trace) ∧
      A.charpoly ≠ B.charpoly ∧
      A.charpolyRev ≠ B.charpolyRev := by
  intro A B
  have htr : ∀ j, 0 < j → (A ^ j).trace = (B ^ j).trace := by
    intro j hj
    have hj0 : j ≠ 0 := hj.ne'
    have hA_pow : A ^ j = 1 := one_pow j
    have hB_pow : B ^ j = 0 := zero_pow hj0
    rw [hA_pow, hB_pow, Matrix.trace_zero]
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = (1 : ZMod 2) + 1 := by
      simp only [Matrix.trace, Fin.sum_univ_two, diag_apply, one_apply_eq]
    rw [htr1]
    decide
  have hcp_ne : A.charpoly ≠ B.charpoly := by
    intro heq
    have hev := congrArg (Polynomial.eval 0) heq
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at hev
    have hleft : (Matrix.scalar (Fin 2) (0 : ZMod 2) - A).det = 1 := by
      rw [map_zero, zero_sub, Matrix.det_fin_two]
      decide
    have hright : (Matrix.scalar (Fin 2) (0 : ZMod 2) - B).det = 0 := by
      rw [map_zero, sub_zero, Matrix.det_fin_two]
      decide
    rw [hleft, hright] at hev
    exact one_ne_zero hev
  have hrev_ne : A.charpolyRev ≠ B.charpolyRev := by
    intro hrev
    exact hcp_ne ((Matrix.charpolyRev_eq_charpolyRev_iff rfl).mp hrev)
  exact ⟨htr, hcp_ne, hrev_ne⟩

/-- **Sharpness Counterexample 1B (`ZMod 2`, `m = 2` trace-cancellation failure in rank `1`).**
Over `ZMod 2`, the `1 × 1` matrices `1` and `0` satisfy `2 • (1 ^ j).trace = 2 • (0 ^ j).trace`
for every `1 ≤ j` (and `2 • 1.trace = 2 • 0.trace`), yet `1.charpoly ≠ 0.charpoly`. -/
theorem char_two_nsmul_trace_eq_but_charpoly_ne :
    let A₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    let B₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    2 • A₁.trace = 2 • B₁.trace ∧
      (∀ j, 1 ≤ j → 2 • (A₁ ^ j).trace = 2 • (B₁ ^ j).trace) ∧
      A₁.charpoly ≠ B₁.charpoly := by
  intro A₁ B₁
  have htwo_zero : ∀ x : ZMod 2, 2 • x = 0 := by
    intro x
    rw [two_nsmul]
    fin_cases x
    · decide
    · decide
  have htr0 : 2 • A₁.trace = 2 • B₁.trace := by
    rw [htwo_zero, htwo_zero]
  have htr_pow : ∀ j, 1 ≤ j → 2 • (A₁ ^ j).trace = 2 • (B₁ ^ j).trace := by
    intro j _hj
    rw [htwo_zero, htwo_zero]
  have hcp_ne : A₁.charpoly ≠ B₁.charpoly := by
    intro heq
    have hev := congrArg (Polynomial.eval 0) heq
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at hev
    have hA : (Matrix.scalar (Fin 1) (0 : ZMod 2) - A₁).det = 1 := by
      rw [map_zero, zero_sub, Matrix.det_fin_one]
      decide
    have hB : (Matrix.scalar (Fin 1) (0 : ZMod 2) - B₁).det = 0 := by
      rw [map_zero, sub_zero, Matrix.det_fin_one]
      decide
    rw [hA, hB] at hev
    exact one_ne_zero hev
  exact ⟨htr0, htr_pow, hcp_ne⟩

/-- **Sharpness Counterexample 2A (`ZMod 4`, constant-term-`1` polynomial root non-uniqueness).**
In `(ZMod 4)[X]`, `P = 1 + 2 * X` and `Q = 1` both have constant coefficient `1` and satisfy
`P ^ 2 = Q ^ 2`, yet `P ≠ Q`. -/
theorem zmod_four_coeff_zero_one_sq_counterexample :
    let P : (ZMod 4)[X] := 1 + C (2 : ZMod 4) * X
    let Q : (ZMod 4)[X] := 1
    P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ P ^ 2 = Q ^ 2 ∧ P ≠ Q := by
  intro P Q
  have hP0 : P.coeff 0 = 1 := by
    simp only [P, coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_C_mul, coeff_X_zero, mul_zero,
      add_zero]
  have hQ0 : Q.coeff 0 = 1 := AddMonoidAlgebra.coeff_one_zero
  have h2add : (2 : ZMod 4) + 2 = 0 := by decide
  have h2mul : (2 : ZMod 4) * 2 = 0 := by decide
  have hsq : P ^ 2 = Q ^ 2 := by
    have hexp : P ^ 2 = 1 + C ((2 : ZMod 4) + 2) * X + C ((2 : ZMod 4) * 2) * X ^ 2 := by
      simp only [P, map_add, map_mul]
      ring
    rw [hexp, h2add, h2mul, map_zero, zero_mul, add_zero, zero_mul, add_zero, one_pow]
  have hne : P ≠ Q := by
    intro heq
    have hc1 := congrArg (fun f : (ZMod 4)[X] ↦ f.coeff 1) heq
    simp only [P, Q, coeff_add, coeff_one, Nat.one_ne_zero, ↓reduceIte, coeff_C_mul, coeff_X_one,
      mul_one, zero_add] at hc1
    exact absurd hc1 (by decide)
  exact ⟨hP0, hQ0, hsq, hne⟩

/-- **Sharpness Counterexample 2B (`ZMod 4`, monic polynomial root non-uniqueness).**
In `(ZMod 4)[X]`, `P = X + 2` and `Q = X` are both monic and satisfy `(X + 2) ^ 2 = X ^ 2`, yet
`X + 2 ≠ X`. -/
theorem zmod_four_monic_sq_counterexample :
    let P : (ZMod 4)[X] := X + C (2 : ZMod 4)
    let Q : (ZMod 4)[X] := X
    P.Monic ∧ Q.Monic ∧ P ^ 2 = Q ^ 2 ∧ P ≠ Q := by
  intro P Q
  have hPm : P.Monic := monic_X_add_C (2 : ZMod 4)
  have hQm : Q.Monic := monic_X
  have h2add : (2 : ZMod 4) + 2 = 0 := by decide
  have h2mul : (2 : ZMod 4) * 2 = 0 := by decide
  have hsq : P ^ 2 = Q ^ 2 := by
    have hexp : P ^ 2 = X ^ 2 + C ((2 : ZMod 4) + 2) * X + C ((2 : ZMod 4) * 2) := by
      simp only [P, map_add, map_mul]
      ring
    rw [hexp, h2add, h2mul, map_zero, zero_mul, add_zero, add_zero]
  have hne : P ≠ Q := by
    intro heq
    have hc0 := congrArg (fun f : (ZMod 4)[X] ↦ f.coeff 0) heq
    simp only [P, Q, coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at hc0
    exact absurd hc0 (by decide)
  exact ⟨hPm, hQm, hsq, hne⟩

private lemma dualNumber_zmod_two_eps_add_self :
    (DualNumber.eps : DualNumber (ZMod 2)) + DualNumber.eps = 0 := by
  ext
  · change (0 : ZMod 2) + 0 = 0
    decide
  · change (1 : ZMod 2) + 1 = 0
    decide

private lemma dualNumber_zmod_two_eps_mul_self :
    (DualNumber.eps : DualNumber (ZMod 2)) * DualNumber.eps = 0 :=
  DualNumber.eps_mul_eps

/-- **Sharpness Counterexample 2C (`DualNumber (ZMod 2)`, non-reduced characteristic-`2` ring,
constant-term-`1`).** In `(DualNumber (ZMod 2))[X]`, `P = 1 + C ε * X` and `Q = 1` have constant
coefficient `1` and satisfy `P ^ 2 = Q ^ 2`, yet `P ≠ Q`. -/
theorem dualNumber_zmod_two_coeff_zero_one_sq_counterexample :
    let P : (DualNumber (ZMod 2))[X] := 1 + C (DualNumber.eps : DualNumber (ZMod 2)) * X
    let Q : (DualNumber (ZMod 2))[X] := 1
    P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ P ^ 2 = Q ^ 2 ∧ P ≠ Q := by
  intro P Q
  let ε : DualNumber (ZMod 2) := DualNumber.eps
  have hP0 : P.coeff 0 = 1 := by
    simp only [P, coeff_add, AddMonoidAlgebra.coeff_one_zero, coeff_C_mul, coeff_X_zero, mul_zero,
      add_zero]
  have hQ0 : Q.coeff 0 = 1 := AddMonoidAlgebra.coeff_one_zero
  have hsq : P ^ 2 = Q ^ 2 := by
    have hexp : P ^ 2 = 1 + C (ε + ε) * X + C (ε * ε) * X ^ 2 := by
      simp only [P, ε, map_add, map_mul]
      ring
    rw [hexp, dualNumber_zmod_two_eps_add_self, dualNumber_zmod_two_eps_mul_self, map_zero,
      zero_mul, add_zero, zero_mul, add_zero, one_pow]
  have hne : P ≠ Q := by
    intro heq
    have hc1 := congrArg (fun f : (DualNumber (ZMod 2))[X] ↦ f.coeff 1) heq
    simp only [P, Q, coeff_add, coeff_one, Nat.one_ne_zero, ↓reduceIte, coeff_C_mul, coeff_X_one,
      mul_one, zero_add] at hc1
    exact DualNumber.eps_ne_zero (R := ZMod 2) hc1
  exact ⟨hP0, hQ0, hsq, hne⟩

/-- **Sharpness Counterexample 2D (`DualNumber (ZMod 2)`, non-reduced characteristic-`2` ring,
monic polynomials).** In `(DualNumber (ZMod 2))[X]`, `P = X + C ε` and `Q = X` are both monic and
satisfy `(X + C ε) ^ 2 = X ^ 2`, yet `X + C ε ≠ X`. -/
theorem dualNumber_zmod_two_monic_sq_counterexample :
    let P : (DualNumber (ZMod 2))[X] := X + C (DualNumber.eps : DualNumber (ZMod 2))
    let Q : (DualNumber (ZMod 2))[X] := X
    P.Monic ∧ Q.Monic ∧ P ^ 2 = Q ^ 2 ∧ P ≠ Q := by
  intro P Q
  let ε : DualNumber (ZMod 2) := DualNumber.eps
  have hPm : P.Monic := monic_X_add_C ε
  have hQm : Q.Monic := monic_X
  have hsq : P ^ 2 = Q ^ 2 := by
    have hexp : P ^ 2 = X ^ 2 + C (ε + ε) * X + C (ε * ε) := by
      simp only [P, ε, map_add, map_mul]
      ring
    rw [hexp, dualNumber_zmod_two_eps_add_self, dualNumber_zmod_two_eps_mul_self, map_zero,
      zero_mul, add_zero, add_zero]
  have hne : P ≠ Q := by
    intro heq
    have hc0 := congrArg (fun f : (DualNumber (ZMod 2))[X] ↦ f.coeff 0) heq
    simp only [P, Q, coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at hc0
    exact DualNumber.eps_ne_zero (R := ZMod 2) hc0
  exact ⟨hPm, hQm, hsq, hne⟩

/-- Explicit refutation of monic square-root uniqueness over `ZMod 4` and `DualNumber (ZMod 2)`,
certifying that `[IsAddTorsionFree R]` is indispensable in `eq_of_monic_of_pow_eq`. -/
theorem not_monic_sq_unique_with_two_torsion :
    (¬ ∀ P Q : (ZMod 4)[X], P.Monic → Q.Monic → P ^ 2 = Q ^ 2 → P = Q) ∧
      (¬ ∀ P Q : (DualNumber (ZMod 2))[X], P.Monic → Q.Monic → P ^ 2 = Q ^ 2 → P = Q) := by
  refine ⟨?_, ?_⟩
  · intro hall
    obtain ⟨hPm, hQm, hsq, hne⟩ := zmod_four_monic_sq_counterexample
    exact hne (hall _ _ hPm hQm hsq)
  · intro hall
    obtain ⟨hPm, hQm, hsq, hne⟩ := dualNumber_zmod_two_monic_sq_counterexample
    exact hne (hall _ _ hPm hQm hsq)

/-- Explicit endomorphism-level failure of `charpoly_eq_prod_of_pow_eq` over `DualNumber (ZMod 2)`:
the `1 × 1` matrices `diagonal (fun _ ↦ -ε)` and `0` have distinct characteristic polynomials whose
squares both equal `X ^ 2`. -/
theorem dualNumber_zmod_two_charpoly_sq_eq_but_ne :
    let A : Matrix (Fin 1) (Fin 1) (DualNumber (ZMod 2)) :=
      Matrix.diagonal (fun _ ↦ -(DualNumber.eps : DualNumber (ZMod 2)))
    let B : Matrix (Fin 1) (Fin 1) (DualNumber (ZMod 2)) := 0
    A.charpoly ^ 2 = B.charpoly ^ 2 ∧ A.charpoly ≠ B.charpoly := by
  intro A B
  obtain ⟨_, _, hsq, hne⟩ := dualNumber_zmod_two_monic_sq_counterexample
  have hA : A.charpoly = X + C (DualNumber.eps : DualNumber (ZMod 2)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_one, map_neg, sub_neg_eq_add]
  have hB : B.charpoly = X := by
    rw [Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  rw [hA, hB]
  exact ⟨hsq, hne⟩

end SharpnessCounterexamples

end MonicPowRoot
