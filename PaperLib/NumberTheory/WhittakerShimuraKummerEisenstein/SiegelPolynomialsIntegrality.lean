module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.SiegelKummerCongruence
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Basic

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Local Hermitian Siegel Polynomials, Algebraic $q$-Expansions, and $p$-Adic Integrality

This module constructs the local Hermitian Siegel polynomials $F_{B, q} \in \mathbb{Z}[X]$ via
row Hermite normal form (HNF) $q$-power right divisors $D \mid B$, proves the exact algebraic
$q$-expansion formula uniting holomorphic period cancellation with primitive Gauss-sum duality,
and establishes $\mathbb{Z}[1/(2N), \chi] \cap \mathcal{O}_{\mathbb{C}_p}$ integrality.

## Main declarations

* `SiegelEisenstein.IsRowHermiteNormalForm`, `SiegelEisenstein.hnfPrimeDivisors`,
  `SiegelEisenstein.siegelPolynomial`: row Hermite normal form (linked to
  `Matrix.IsHermiteNormalForm` under reversal-transpose), $q$-power HNF right divisors `D` with
  `H * D = B`, and the local Siegel polynomial `F_{B, q} ∈ ℤ[X]`.
* `SiegelEisenstein.siegelPolynomial_eq_one_of_not_dvd`,
  `SiegelEisenstein.siegelPolynomial_fin_one`,
  `SiegelEisenstein.siegelPolynomial_diag_one_prime`: vanishing/triviality away from `det B`,
  rank-1 divisor polynomial `∑_{j ≤ v_q(m)} q^j X^j`, and rank-2 formula `1 + p^2 X` for
  `diag(1, p)`.
* `SiegelEisenstein.detPrimeToP`, `SiegelEisenstein.siegelEisensteinEulerPolyProd`,
  `SiegelEisenstein.siegelEisensteinLocalCoeff`,
  `SiegelEisenstein.siegelEisensteinFourierCoeff_eq_algebraic`,
  `SiegelEisenstein.siegelEisensteinFourierCoeff_two_pow_mul_isIntegral`,
  `SiegelEisenstein.norm_padicComplex_siegelEisensteinFourierCoeff_le_one`: exact algebraic
  $q$-expansion bridge and integrality in `ℤ[1/2, χ]` and `𝓞_ℂ_[p]`.

## Source correspondence

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997;
  H. Katsurada, *An explicit formula for Siegel series*, Amer. J. Math. 121 (1999), 415–452.
-/

public noncomputable section

open Complex MeasureTheory Matrix Polynomial Set Topology
open TauCeti PadicInt
open scoped ComplexOrder

namespace SiegelEisenstein

/-! ### 1. Row Hermite Normal Form Right Divisors and Local Siegel Polynomials -/

section SiegelPolynomials

/-- Row-style upper Hermite normal form for square integer matrices `D : Matrix (Fin n) (Fin n) ℤ`,
canonical for left `GL_n(ℤ)` equivalence `D ↦ U * D`: `D` is upper triangular with positive
diagonal pivots and every super-diagonal entry `D i j` (`i < j`) reduced modulo the pivot `D j j`
(`0 ≤ D i j < D j j`). -/
def IsRowHermiteNormalForm {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  D.IsUpperTriangular ∧ (∀ i, 0 < D i i) ∧ ∀ i j, i < j → 0 ≤ D i j ∧ D i j < D j j

/-- Defining characterization of `SiegelEisenstein.IsRowHermiteNormalForm`. -/
theorem isRowHermiteNormalForm_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) :
    IsRowHermiteNormalForm D ↔
      D.IsUpperTriangular ∧ (∀ i, 0 < D i i) ∧ ∀ i j, i < j → 0 ≤ D i j ∧ D i j < D j j :=
  Iff.rfl

/-- Reversal-transpose equivalence between `SiegelEisenstein.IsRowHermiteNormalForm` and
`TauCeti`'s column-style `Matrix.IsHermiteNormalForm`. -/
theorem isRowHermiteNormalForm_iff_rev_transpose {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) :
    IsRowHermiteNormalForm D ↔ ((D.submatrix Fin.rev Fin.rev)ᵀ).IsHermiteNormalForm := by
  let H : Matrix (Fin n) (Fin n) ℤ := (D.submatrix Fin.rev Fin.rev)ᵀ
  constructor
  · rintro ⟨hut, hdiag, hred⟩
    refine Matrix.IsHermitePivotedBy.isHermiteNormalForm (p := id) ⟨strictMono_id, ?_, ?_, ?_, ?_⟩
    · intro j
      simpa [H] using hdiag j.rev
    · intro j i hji
      have hrev : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
      change D j.rev i.rev = 0
      exact hut hrev
    · intro j j' hjj'
      have hrev : j'.rev < j.rev := Fin.rev_lt_rev.mpr hjj'
      simpa [H] using (hred j'.rev j.rev hrev).1
    · intro j j' hjj'
      have hrev : j'.rev < j.rev := Fin.rev_lt_rev.mpr hjj'
      simpa [H] using (hred j'.rev j.rev hrev).2
  · intro hH
    have hp := hH.isHermitePivotedBy_id
    refine ⟨?_, ?_, ?_⟩
    · intro i j hji
      have hrev : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
      have heq := hp.eq_zero_of_lt i.rev hrev
      simpa [H] using heq
    · intro i
      simpa [H] using hp.pivot_pos i.rev
    · intro i j hij
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      exact ⟨by simpa [H] using hp.nonneg_of_lt hrev,
        by simpa [H] using hp.lt_pivot_of_lt hrev⟩

/-- The determinant of a row-HNF matrix is the product of its positive diagonal pivots. -/
theorem IsRowHermiteNormalForm.det_eq_prod_diag {n : ℕ} {D : Matrix (Fin n) (Fin n) ℤ}
    (hD : IsRowHermiteNormalForm D) : D.det = ∏ i, D i i :=
  Matrix.det_of_isUpperTriangular hD.1

/-- Every row-HNF matrix has strictly positive determinant. -/
theorem IsRowHermiteNormalForm.det_pos {n : ℕ} {D : Matrix (Fin n) (Fin n) ℤ}
    (hD : IsRowHermiteNormalForm D) : 0 < D.det := by
  rw [hD.det_eq_prod_diag]
  exact Finset.prod_pos fun i _ ↦ hD.2.1 i

/-- The identity matrix is in row Hermite normal form. -/
theorem IsRowHermiteNormalForm.one (n : ℕ) :
    IsRowHermiteNormalForm (1 : Matrix (Fin n) (Fin n) ℤ) := by
  refine ⟨fun i j h ↦ Matrix.one_apply_ne h.ne', fun i ↦ by simp, fun i j h ↦ ?_⟩
  simp [Matrix.one_apply_ne h.ne]

private lemma exists_left_mul_eq_iff_det_dvd_mul_adjugate {n : ℕ}
    {D B : Matrix (Fin n) (Fin n) ℤ} (hD : D.det ≠ 0) :
    (∃ H : Matrix (Fin n) (Fin n) ℤ, H * D = B) ↔
      ∀ i j : Fin n, D.det ∣ (B * D.adjugate) i j := by
  constructor
  · rintro ⟨H, rfl⟩ i j
    have hmul : (H * D) * D.adjugate = D.det • H := by
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [hmul, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro hdvd
    let H : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ (B * D.adjugate) i j / D.det
    have hsmul : D.det • H = B * D.adjugate := by
      ext i j
      simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact Int.mul_ediv_cancel' (hdvd i j)
    have hdet_mul : D.det • (H * D) = D.det • B := by
      calc
        D.det • (H * D) = (D.det • H) * D := by rw [Matrix.smul_mul]
        _ = (B * D.adjugate) * D := by rw [hsmul]
        _ = B * (D.adjugate * D) := by rw [Matrix.mul_assoc]
        _ = D.det • B := by rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    refine ⟨H, ?_⟩
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M i j) hdet_mul
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hD hij

/-- Finite `Finset` of canonical $q$-power row-HNF right divisors `D` of a nonsingular integer
matrix `B : Matrix (Fin n) (Fin n) ℤ` (satisfying `H * D = B` for some `H`).
Totalized to `∅` when `¬ q.Prime ∨ B.det = 0`. -/
def hnfPrimeDivisors {n : ℕ} (q : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Finset (Matrix (Fin n) (Fin n) ℤ) :=
  if q.Prime ∧ B.det ≠ 0 then
    let Nq := B.det.natAbs.factorization q
    let entryRange : Finset ℤ := Finset.Icc (0 : ℤ) ((q : ℤ) ^ Nq)
    let box : Finset (Matrix (Fin n) (Fin n) ℤ) :=
      (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin n ↦ entryRange).map
        ⟨fun f ↦ Matrix.of f, fun _ _ h ↦ funext fun i ↦ funext fun j ↦
          congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M i j) h⟩
    @Finset.filter _ (fun D ↦ IsRowHermiteNormalForm D ∧ (∀ i, ∃ e ≤ Nq, D i i = (q : ℤ) ^ e) ∧
      ∀ i j, D.det ∣ (B * D.adjugate) i j) (Classical.decPred _) box
  else ∅

/-- Definitional unfolding of `SiegelEisenstein.hnfPrimeDivisors`. -/
theorem hnfPrimeDivisors_def {n : ℕ} (q : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    hnfPrimeDivisors q B =
      if q.Prime ∧ B.det ≠ 0 then
        let Nq := B.det.natAbs.factorization q
        let entryRange : Finset ℤ := Finset.Icc (0 : ℤ) ((q : ℤ) ^ Nq)
        let box : Finset (Matrix (Fin n) (Fin n) ℤ) :=
          (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin n ↦ entryRange).map
            ⟨fun f ↦ Matrix.of f, fun _ _ h ↦ funext fun i ↦ funext fun j ↦
              congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M i j) h⟩
        @Finset.filter _ (fun D ↦ IsRowHermiteNormalForm D ∧
          (∀ i, ∃ e ≤ Nq, D i i = (q : ℤ) ^ e) ∧
          ∀ i j, D.det ∣ (B * D.adjugate) i j) (Classical.decPred _) box
      else ∅ :=
  (rfl)

/-- Membership characterization for `SiegelEisenstein.hnfPrimeDivisors q B` when `q` is prime
and `B.det ≠ 0`: `D ∈ hnfPrimeDivisors q B` if and only if `D` is in row Hermite normal form with
`q`-power diagonal entries and right-divides `B` (`∃ H, H * D = B`). -/
theorem mem_hnfPrimeDivisors_iff {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (D : Matrix (Fin n) (Fin n) ℤ) :
    D ∈ hnfPrimeDivisors q B ↔
      IsRowHermiteNormalForm D ∧ (∀ i, ∃ e : ℕ, D i i = (q : ℤ) ^ e) ∧
        ∃ H : Matrix (Fin n) (Fin n) ℤ, H * D = B := by
  set Nq := B.det.natAbs.factorization q
  simp only [hnfPrimeDivisors_def, hq, hB, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter]
  constructor
  · rintro ⟨_, hHNF, he, hdvd⟩
    refine ⟨hHNF, fun i ↦ let ⟨e, _, hei⟩ := he i; ⟨e, hei⟩,
      (exists_left_mul_eq_iff_det_dvd_mul_adjugate hHNF.det_pos.ne').mpr hdvd⟩
  · rintro ⟨hHNF, he, H, hH⟩
    have hdet_dvd : D.det ∣ B.det := ⟨H.det, by rw [← hH, Matrix.det_mul, mul_comm]⟩
    have hdet_pos : 0 < D.det := hHNF.det_pos
    have hpow_le : ∀ i, ∃ e ≤ Nq, D i i = (q : ℤ) ^ e := by
      intro i
      obtain ⟨e, hei⟩ := he i
      have hdiag_dvd : D i i ∣ D.det := by
        rw [hHNF.det_eq_prod_diag]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hq_nat_dvd : q ^ e ∣ B.det.natAbs := by
        have hz : ((q ^ e : ℕ) : ℤ) ∣ B.det := by
          simpa [hei] using hdiag_dvd.trans hdet_dvd
        exact Int.ofNat_dvd_left.mp hz
      have he_le : e ≤ Nq :=
        (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mp hq_nat_dvd
      exact ⟨e, he_le, hei⟩
    have hbox : D ∈
        (Fintype.piFinset fun _ : Fin n ↦
          Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (0 : ℤ) ((q : ℤ) ^ Nq)).map
          ⟨fun f ↦ Matrix.of f, fun _ _ h ↦ funext fun i ↦ funext fun j ↦
            congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M i j) h⟩ := by
      simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i j ↦ D i j, fun i j ↦ ?_, rfl⟩
      dsimp only
      rcases lt_trichotomy i j with hij | rfl | hji
      · obtain ⟨h0, hlt⟩ := hHNF.2.2 i j hij
        obtain ⟨e, he_le, hej⟩ := hpow_le j
        have hq_ge1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_lt.le
        have hpow_le_int : (q : ℤ) ^ e ≤ (q : ℤ) ^ Nq :=
          pow_le_pow_right₀ hq_ge1 he_le
        exact ⟨h0, hlt.le.trans (hej ▸ hpow_le_int)⟩
      · obtain ⟨e, he_le, hei⟩ := hpow_le i
        have hq_ge1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_lt.le
        rw [hei]
        exact ⟨pow_nonneg (by positivity) _, pow_le_pow_right₀ hq_ge1 he_le⟩
      · rw [hHNF.1 hji]
        exact ⟨le_rfl, pow_nonneg (by positivity) _⟩
    exact ⟨hbox, hHNF, hpow_le,
      (exists_left_mul_eq_iff_det_dvd_mul_adjugate hdet_pos.ne').mp ⟨H, hH⟩⟩

/-- The identity matrix always belongs to `hnfPrimeDivisors q B` when `q` is prime and
`B.det ≠ 0`. -/
@[simp]
theorem one_mem_hnfPrimeDivisors {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℤ) ∈ hnfPrimeDivisors q B := by
  rw [mem_hnfPrimeDivisors_iff hq hB]
  exact ⟨IsRowHermiteNormalForm.one n, fun i ↦ ⟨0, by simp⟩, B, by simp⟩

/-- Determinant divisibility and exact `q`-power determinant identity for every matrix
`D ∈ hnfPrimeDivisors q B`. -/
theorem dvd_det_of_mem_hnfPrimeDivisors {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {D : Matrix (Fin n) (Fin n) ℤ} (hD : D ∈ hnfPrimeDivisors q B) :
    0 < D.det ∧ D.det ∣ B.det ∧
      D.det = (q : ℤ) ^ (D.det.natAbs.factorization q) ∧
      D.det.natAbs.factorization q ≤ B.det.natAbs.factorization q := by
  rw [mem_hnfPrimeDivisors_iff hq hB] at hD
  rcases hD with ⟨hHNF, he, H, hH⟩
  have hdet_pos : 0 < D.det := hHNF.det_pos
  have hdet_dvd : D.det ∣ B.det := ⟨H.det, by rw [← hH, Matrix.det_mul, mul_comm]⟩
  choose e hei using he
  have hdet_pow : D.det = (q : ℤ) ^ (∑ i : Fin n, e i) := by
    rw [hHNF.det_eq_prod_diag]
    simp_rw [hei, Finset.prod_pow_eq_pow_sum]
  have hdet_nat : D.det.natAbs = q ^ (∑ i : Fin n, e i) := by
    have h1 : (D.det.natAbs : ℤ) = D.det := Int.natAbs_of_nonneg hdet_pos.le
    have h2 : ((q ^ (∑ i : Fin n, e i) : ℕ) : ℤ) = (q : ℤ) ^ (∑ i : Fin n, e i) := by push_cast; rfl
    exact Int.ofNat.inj (h1.trans (hdet_pow.trans h2.symm))
  have hfac : D.det.natAbs.factorization q = ∑ i : Fin n, e i := by
    rw [hdet_nat, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hq.factorization_self, mul_one]
  have hnat_dvd : D.det.natAbs ∣ B.det.natAbs := Int.natAbs_dvd_natAbs.mpr hdet_dvd
  have hfac_le : D.det.natAbs.factorization q ≤ B.det.natAbs.factorization q :=
    (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hdet_pos.ne')
      (Int.natAbs_ne_zero.mpr hB)).mpr hnat_dvd q
  exact ⟨hdet_pos, hdet_dvd, hfac ▸ hdet_pow, hfac_le⟩

/-- Local Hermitian Siegel polynomial at prime `q`:
$$
F_{B, q}(X) := \sum_{D \in \mathrm{HNF}_q(B)} (\det D)^n X^{v_q(\det D)} \in \mathbb{Z}[X].
$$ -/
def siegelPolynomial {n : ℕ} (q : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Polynomial ℤ :=
  ∑ D ∈ hnfPrimeDivisors q B,
    Polynomial.C (D.det ^ n) * Polynomial.X ^ (D.det.natAbs.factorization q)

/-- Definitional unfolding of `SiegelEisenstein.siegelPolynomial`. -/
theorem siegelPolynomial_def {n : ℕ} (q : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    siegelPolynomial q B =
      ∑ D ∈ hnfPrimeDivisors q B,
        Polynomial.C (D.det ^ n) * Polynomial.X ^ (D.det.natAbs.factorization q) :=
  (rfl)

/-- Degree bound `(siegelPolynomial q B).natDegree ≤ v_q(det B)`. -/
theorem natDegree_siegelPolynomial_le {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) :
    (siegelPolynomial q B).natDegree ≤ B.det.natAbs.factorization q := by
  rw [siegelPolynomial_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun D hD ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact (dvd_det_of_mem_hnfPrimeDivisors hq hB hD).2.2.2

/-- Constant coefficient of `siegelPolynomial q B` equals `1`. -/
@[simp, grind =]
theorem coeff_zero_siegelPolynomial {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) :
    (siegelPolynomial q B).coeff 0 = 1 := by
  rw [siegelPolynomial_def, Polynomial.finsetSum_coeff]
  have hsingle : ∀ D ∈ hnfPrimeDivisors q B, D ≠ 1 →
      (Polynomial.C (D.det ^ n) * Polynomial.X ^ (D.det.natAbs.factorization q)).coeff 0 = 0 := by
    intro D hD hne
    have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
    have hfac0 : D.det.natAbs.factorization q ≠ 0 := by
      intro hz
      have hdet1 : D.det = 1 := by simpa [hz] using hdet.2.2.1
      rw [mem_hnfPrimeDivisors_iff hq hB] at hD
      rcases hD with ⟨hHNF, _, _⟩
      have hprod1 : ∏ i : Fin n, D i i = 1 := by rw [← hHNF.det_eq_prod_diag, hdet1]
      have hdiag1 : ∀ i : Fin n, D i i = 1 := fun i ↦ by
        have hpos : ∀ j : Fin n, 0 < D j j := hHNF.2.1
        have hmem := Finset.dvd_prod_of_mem (fun j ↦ D j j) (Finset.mem_univ i)
        rw [hprod1] at hmem
        exact Int.eq_one_of_dvd_one (hpos i).le hmem
      apply hne
      ext i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · obtain ⟨h0, hlt⟩ := hHNF.2.2 i j hij
        rw [hdiag1 j] at hlt
        rw [Matrix.one_apply_ne hij.ne]
        omega
      · rw [hdiag1 i, Matrix.one_apply_eq]
      · rw [hHNF.1 hji, Matrix.one_apply_ne hji.ne']
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hz
    · exact absurd hz hfac0.symm
    · rfl
  rw [Finset.sum_eq_single 1 hsingle (fun hnot ↦ absurd (one_mem_hnfPrimeDivisors hq hB) hnot)]
  simp

/-- Whenever `q` is prime and `q ∤ B.det`, the only $q$-power HNF right divisor is `1`, so
`siegelPolynomial q B = 1`. -/
theorem siegelPolynomial_eq_one_of_not_dvd {n q : ℕ} (hq : q.Prime) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hndvd : ¬ (q : ℤ) ∣ B.det) :
    siegelPolynomial q B = 1 := by
  have hset : hnfPrimeDivisors q B = {1} := by
    ext D
    refine ⟨fun hD ↦ ?_, fun h1 ↦ by
      rw [Finset.mem_singleton.mp h1]
      exact one_mem_hnfPrimeDivisors hq hB⟩
    have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
    have hfac0 : D.det.natAbs.factorization q = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hqd
      apply hndvd
      have hqd' : (q : ℤ) ∣ (D.det.natAbs : ℤ) := Int.ofNat_dvd.mpr hqd
      rw [Int.natAbs_of_nonneg hdet.1.le] at hqd'
      exact hqd'.trans hdet.2.1
    have hdet1 : D.det = 1 := by simpa [hfac0] using hdet.2.2.1
    rw [mem_hnfPrimeDivisors_iff hq hB] at hD
    rcases hD with ⟨hHNF, _, _⟩
    have hprod1 : ∏ i : Fin n, D i i = 1 := by rw [← hHNF.det_eq_prod_diag, hdet1]
    have hdiag1 : ∀ i : Fin n, D i i = 1 := fun i ↦ by
      have hmem := Finset.dvd_prod_of_mem (fun j ↦ D j j) (Finset.mem_univ i)
      rw [hprod1] at hmem
      exact Int.eq_one_of_dvd_one (hHNF.2.1 i).le hmem
    rw [Finset.mem_singleton]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨h0, hlt⟩ := hHNF.2.2 i j hij
      rw [hdiag1 j] at hlt
      rw [Matrix.one_apply_ne hij.ne]
      omega
    · rw [hdiag1 i, Matrix.one_apply_eq]
    · rw [hHNF.1 hji, Matrix.one_apply_ne hji.ne']
  rw [siegelPolynomial_def, hset, Finset.sum_singleton]
  simp

/-- For the identity matrix `1 : Matrix (Fin n) (Fin n) ℤ`, `siegelPolynomial q 1 = 1`. -/
@[simp, grind =]
theorem siegelPolynomial_one {n q : ℕ} (hq : q.Prime) :
    siegelPolynomial q (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  refine siegelPolynomial_eq_one_of_not_dvd hq (by simp) ?_
  simpa [Matrix.det_one] using mt Int.ofNat_dvd_left.mp hq.not_dvd_one

/-- Exact rank-1 evaluation of `siegelPolynomial`: for `B = diag(m)` (`1 ≤ m`) and prime `q`,
`siegelPolynomial q B = ∑ j ∈ range (v_q(m) + 1), C (q ^ j) * X ^ j`. -/
theorem siegelPolynomial_fin_one {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m) :
    siegelPolynomial q (Matrix.diagonal (fun _ : Fin 1 ↦ (m : ℤ))) =
      ∑ j ∈ Finset.range (m.factorization q +
        1), Polynomial.C ((q : ℤ) ^ j) * Polynomial.X ^ j := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.diagonal (fun _ ↦ (m : ℤ))
  have hB : B.det ≠ 0 := by simp [B]; omega
  have hBdet : B.det = (m : ℤ) := by simp [B]
  have hfacB : B.det.natAbs.factorization q = m.factorization q := by
    rw [hBdet, Int.natAbs_natCast]
  have hset : hnfPrimeDivisors q B =
      (Finset.range (m.factorization q + 1)).image
        (fun j ↦ Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)) := by
    ext D
    rw [Finset.mem_image]
    constructor
    · intro hD
      have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
      rw [hfacB] at hdet
      refine ⟨D.det.natAbs.factorization q, Finset.mem_range.mpr (Nat.lt_succ_of_le hdet.2.2.2), ?_⟩
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.diagonal_apply_eq]
      rw [← hdet.2.2.1, Matrix.det_fin_one]
    · rintro ⟨j, hj, rfl⟩
      have hj_le : j ≤ m.factorization q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mem_hnfPrimeDivisors_iff hq hB]
      refine ⟨⟨fun i j h ↦ absurd h (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp),
        fun i ↦ by simp [pow_pos (Int.natCast_pos.mpr hq.pos)],
        fun i j h ↦ absurd h (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp)⟩,
        fun i ↦ ⟨j, by simp⟩, ?_⟩
      have hqdvd : q ^ j ∣ m :=
        (hq.pow_dvd_iff_le_factorization (by omega)).mpr hj_le
      obtain ⟨r, hr⟩ := hqdvd
      refine ⟨Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℤ)), ?_⟩
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [B, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq]
      push_cast [hr]
      ring
  rw [siegelPolynomial_def, hset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdetD : (Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)).det = (q : ℤ) ^ j := by
      simp
    have hfacD : (Matrix.diagonal (fun _ : Fin 1 ↦ (q : ℤ) ^ j)).det.natAbs.factorization q =
      j := by
      rw [hdetD, show ((q : ℤ) ^ j).natAbs = q ^ j by norm_cast, Nat.factorization_pow,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
    rw [hfacD, hdetD, pow_one]
  · intro a _ b _ hab
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) hab
    simp only [Matrix.diagonal_apply_eq] at h00
    have h00' : q ^ a = q ^ b := by exact_mod_cast h00
    exact Nat.pow_right_injective hq.two_le h00'

/-- Exact HNF right-divisor set of `diag(1, q)` at prime `q`: `{1, diag(1, q)}`. -/
theorem hnfPrimeDivisors_diag_one_prime {q : ℕ} (hq : q.Prime) :
    hnfPrimeDivisors q (Matrix.diagonal ![1, (q : ℤ)]) =
      {1, Matrix.diagonal ![1, (q : ℤ)]} := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, (q : ℤ)]
  let Dq : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, (q : ℤ)]
  have hBdet : B.det = (q : ℤ) := by simp [B, Matrix.det_diagonal]
  have hB : B.det ≠ 0 := by rw [hBdet]; exact_mod_cast hq.ne_zero
  have hDq_mem : Dq ∈ hnfPrimeDivisors q B := by
    rw [mem_hnfPrimeDivisors_iff hq hB]
    refine ⟨⟨fun i j h ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_⟩, fun i ↦ ?_, 1, by simp [B, Dq]⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Dq]
    · fin_cases i
      · simp [Dq]
      · simpa [Dq] using Int.natCast_pos.mpr hq.pos
    · fin_cases i <;> fin_cases j <;> simp_all [Dq, hq.pos]
    · fin_cases i
      · exact ⟨0, by simp [Dq]⟩
      · exact ⟨1, by simp [Dq]⟩
  ext D
  refine ⟨fun hD ↦ ?_, fun hmem ↦ ?_⟩
  · have hD' := hD
    rw [mem_hnfPrimeDivisors_iff hq hB] at hD'
    rcases hD' with ⟨hHNF, he, H, hH⟩
    have hdvd : ∀ i j, D.det ∣ (B * D.adjugate) i j :=
      (exists_left_mul_eq_iff_det_dvd_mul_adjugate hHNF.det_pos.ne').mp ⟨H, hH⟩
    have hdet_eq : D.det = D 0 0 * D 1 1 := by
      rw [hHNF.det_eq_prod_diag, Fin.prod_univ_two]
    have h10 : D 1 0 = 0 := hHNF.1 (by decide : (0 : Fin 2) < 1)
    have h00_pos : 0 < D 0 0 := hHNF.2.1 0
    have h11_pos : 0 < D 1 1 := hHNF.2.1 1
    have hadj00 : D.adjugate 0 0 = D 1 1 := by simp [Matrix.adjugate_fin_two, h10]
    have hadj01 : D.adjugate 0 1 = -D 0 1 := by simp [Matrix.adjugate_fin_two]
    have hadj11 : D.adjugate 1 1 = D 0 0 := by simp [Matrix.adjugate_fin_two]
    have hdvd00 : D 0 0 * D 1 1 ∣ D 1 1 := by
      have h := hdvd 0 0
      rw [hdet_eq] at h
      simpa [B, Matrix.mul_apply, Fin.sum_univ_two, hadj00] using h
    have hD00 : D 0 0 = 1 := by
      have h1 : D 0 0 * D 1 1 ≤ D 1 1 := Int.le_of_dvd h11_pos hdvd00
      nlinarith
    have hdvd01 : D 1 1 ∣ -D 0 1 := by
      have h := hdvd 0 1
      rw [hdet_eq, hD00, one_mul] at h
      simpa [B, Matrix.mul_apply, Fin.sum_univ_two, hadj01] using h
    have hD01 : D 0 1 = 0 := by
      obtain ⟨h0, hlt⟩ := hHNF.2.2 0 1 (by decide)
      have hdiv : D 1 1 ∣ D 0 1 := dvd_neg.mp hdvd01
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · exact hzero.symm
      · exact absurd (Int.le_of_dvd hpos hdiv) (not_le_of_gt hlt)
    have hdvd11 : D 1 1 ∣ (q : ℤ) := by
      have h := hdvd 1 1
      rw [hdet_eq, hD00, one_mul] at h
      simpa [B, Matrix.mul_apply, Fin.sum_univ_two, hadj11, hD00] using h
    have hdvd11_nat : (D 1 1).natAbs ∣ q := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd11
      simpa using h
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hq.eq_one_or_self_of_dvd (D 1 1).natAbs hdvd11_nat with h1 | hq'
    · have hD11 : D 1 1 = 1 := by
        have := Int.natAbs_of_nonneg h11_pos.le
        omega
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hD00, hD01, h10, hD11]
    · have hD11 : D 1 1 = q := by
        have := Int.natAbs_of_nonneg h11_pos.le
        omega
      right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hD00, hD01, h10, hD11]
  · change D ∈ hnfPrimeDivisors q B
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact one_mem_hnfPrimeDivisors hq hB
    · rw [Finset.mem_singleton.mp hmem']
      exact hDq_mem

/-- Exact rank-2 Siegel polynomial for `B = diag(1, p)` at prime `p`:
`siegelPolynomial p (Matrix.diagonal ![1, (p : ℤ)]) = 1 + C ((p : ℤ) ^ 2) * X`. -/
theorem siegelPolynomial_diag_one_prime {p : ℕ} (hp : p.Prime) :
    siegelPolynomial p (Matrix.diagonal ![1, (p : ℤ)]) =
      1 + Polynomial.C ((p : ℤ) ^ 2) * Polynomial.X := by
  let Dp : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, (p : ℤ)]
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ Dp := by
    intro heq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) heq
    simp only [Matrix.one_apply_eq, Dp, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h11
    have hp1 : (1 : ℕ) = p := by exact_mod_cast h11
    exact hp.ne_one hp1.symm
  rw [siegelPolynomial_def, hnfPrimeDivisors_diag_one_prime hp,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
  have hdetDp : Dp.det = p := by simp [Dp, Matrix.det_diagonal]
  have hfacDp : Dp.det.natAbs.factorization p = 1 := by
    rw [hdetDp, Int.natAbs_natCast, hp.factorization_self]
  rw [Matrix.det_one, one_pow, Polynomial.C_1, Int.natAbs_one, Nat.factorization_one,
    Finsupp.zero_apply, pow_zero, one_mul]
  change 1 + Polynomial.C (Dp.det ^ 2) * Polynomial.X ^ (Dp.det.natAbs.factorization p) = _
  rw [hfacDp, hdetDp, pow_one]

end SiegelPolynomials

/-! ### 2. Exact Algebraic $q$-Expansion Bridge and $\mathbb{Z}[1/2,
  \chi] \cap \mathcal{O}_{\mathbb{C}_p}$ Integrality -/

section AlgebraicQExpansion

/-- Prime-to-`p` determinant `natAbs` of an integer matrix `B`, equal to
`B.det.natAbs / p ^ B.det.natAbs.factorization p`. -/
def detPrimeToP (p : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  B.det.natAbs / p ^ B.det.natAbs.factorization p

/-- Definitional unfolding of `SiegelEisenstein.detPrimeToP`. -/
theorem detPrimeToP_def (p : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    detPrimeToP p B = B.det.natAbs / p ^ B.det.natAbs.factorization p :=
  (rfl)

/-- Whenever `B.det ≠ 0` and `p.Prime`, `0 < detPrimeToP p B` and `¬ p ∣ detPrimeToP p B`. -/
theorem detPrimeToP_pos_and_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) :
    0 < detPrimeToP p B ∧ ¬ p ∣ detPrimeToP p B := by
  rw [detPrimeToP_def]
  exact ⟨Nat.ordCompl_pos p (Int.natAbs_ne_zero.mpr hB),
    Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr hB)⟩

/-- Whenever `¬ p ∣ B.det.natAbs` and `p.Prime`, `detPrimeToP p B = B.det.natAbs`. -/
theorem detPrimeToP_eq_of_not_dvd {p : ℕ} (_hp : p.Prime) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hpB : ¬ p ∣ B.det.natAbs) :
    detPrimeToP p B = B.det.natAbs := by
  have h0 : B.det.natAbs.factorization p = 0 :=
    (Nat.factorization_eq_zero_iff B.det.natAbs p).mpr (Or.inr (Or.inl hpB))
  rw [detPrimeToP_def, h0, pow_zero, Nat.div_one]

/-- Euler polynomial product at `B`:
$$
\mathcal{E}(B, \psi; k)
:= (\det B)^{k - n} \prod_{q \mid \det B} F_{B, q}\bigl(\psi^{-1}(q)\,q^{-k}\bigr).
$$ -/
def siegelEisensteinEulerPolyProd (n k Nψ : ℕ)
    (ψ : DirichletCharacter ℂ Nψ) (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  ((B.det.natAbs : ℂ) ^ (k - n)) *
    ∏ q ∈ B.det.natAbs.primeFactors,
      ((siegelPolynomial q B).map (Int.castRingHom ℂ)).eval
        (ψ⁻¹ (q : ZMod Nψ) * (q : ℂ) ^ (-(k : ℤ)))

/-- Definitional unfolding of `SiegelEisenstein.siegelEisensteinEulerPolyProd`. -/
theorem siegelEisensteinEulerPolyProd_def (n k Nψ : ℕ)
    (ψ : DirichletCharacter ℂ Nψ) (B : Matrix (Fin n) (Fin n) ℤ) :
    siegelEisensteinEulerPolyProd n k Nψ ψ B =
      ((B.det.natAbs : ℂ) ^ (k - n)) *
        ∏ q ∈ B.det.natAbs.primeFactors,
          ((siegelPolynomial q B).map (Int.castRingHom ℂ)).eval
            (ψ⁻¹ (q : ZMod Nψ) * (q : ℂ) ^ (-(k : ℤ))) :=
  (rfl)

/-- For `B = 1`, `siegelEisensteinEulerPolyProd n k Nψ ψ 1 = 1`. -/
@[simp, grind =]
theorem siegelEisensteinEulerPolyProd_one (n k Nψ : ℕ)
    (ψ : DirichletCharacter ℂ Nψ) :
    siegelEisensteinEulerPolyProd n k Nψ ψ (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  simp [siegelEisensteinEulerPolyProd_def]

/-- HNF local-factor form of the algebraic Siegel Fourier coefficient, valid even when
`gcd(det B, Nψ) ≠ 1`:
$$
a_{\mathrm{loc}}(B, k, \psi)
:= \prod_{q \mid \det B} \sum_{D \in \mathrm{HNF}_q(B)}
  \psi(q)^{v_q(\det B) - v_q(\det D)}\,q^{(v_q(\det B) - v_q(\det D))(k - n)}.
$$ -/
def siegelEisensteinLocalCoeff (n k Nψ : ℕ)
    (ψ : DirichletCharacter ℂ Nψ) (B : Matrix (Fin n) (Fin n) ℤ) : ℂ :=
  ∏ q ∈ B.det.natAbs.primeFactors,
    ∑ D ∈ hnfPrimeDivisors q B,
      ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q - D.det.natAbs.factorization q) *
        (q : ℂ) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) * (k - n))

/-- Definitional unfolding of `SiegelEisenstein.siegelEisensteinLocalCoeff`. -/
theorem siegelEisensteinLocalCoeff_def (n k Nψ : ℕ)
    (ψ : DirichletCharacter ℂ Nψ) (B : Matrix (Fin n) (Fin n) ℤ) :
    siegelEisensteinLocalCoeff n k Nψ ψ B =
      ∏ q ∈ B.det.natAbs.primeFactors,
        ∑ D ∈ hnfPrimeDivisors q B,
          ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q - D.det.natAbs.factorization q) *
            (q : ℂ) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) * (k - n)) :=
  (rfl)

/-- When `B.det ≠ 0` and `k ≥ n`, `siegelEisensteinEulerPolyProd` expands into a positive-exponent
HNF sum with no negative powers of any prime `q`. -/
theorem siegelEisensteinEulerPolyProd_eq_prod_sum {n k Nψ : ℕ} (hk : n ≤ k)
    (ψ : DirichletCharacter ℂ Nψ) {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    siegelEisensteinEulerPolyProd n k Nψ ψ B =
      ∏ q ∈ B.det.natAbs.primeFactors,
        ∑ D ∈ hnfPrimeDivisors q B,
          (ψ⁻¹ (q : ZMod Nψ)) ^ (D.det.natAbs.factorization q) *
            (q : ℂ) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) * (k -
              n)) := by
  have hB0 : B.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hfac_prod : (B.det.natAbs : ℂ) ^ (k - n) =
      ∏ q ∈ B.det.natAbs.primeFactors, (q : ℂ) ^ (B.det.natAbs.factorization q * (k - n)) := by
    have hnat := Nat.prod_factorization_pow_eq_self hB0
    have hc : (B.det.natAbs : ℂ) =
        ∏ q ∈ B.det.natAbs.primeFactors, (q : ℂ) ^ (B.det.natAbs.factorization q) := by
      have hnat' : ∏ q ∈ B.det.natAbs.primeFactors, q ^ (B.det.natAbs.factorization q) =
          B.det.natAbs := hnat
      exact_mod_cast hnat'.symm
    rw [hc, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
  rw [siegelEisensteinEulerPolyProd_def, hfac_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq_mem ↦ ?_
  have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [siegelPolynomial_def, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
  set e := B.det.natAbs.factorization q
  set d := D.det.natAbs.factorization q
  have hd_le : d ≤ e := hdet.2.2.2
  have hDdet : (D.det : ℂ) = (q : ℂ) ^ d := by
    have h1 := hdet.2.2.1
    exact_mod_cast h1
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_intCast, Int.cast_pow, hDdet, ← pow_mul, mul_pow]
  have hq_zpow : ((q : ℂ) ^ (-(k : ℤ))) ^ d = (q : ℂ) ^ (-((d * k : ℕ) : ℤ)) := by
    rw [← zpow_natCast ((q : ℂ) ^ (-(k : ℤ))) d, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [hq_zpow]
  have hexp_eq : ((e * (k - n) + n * d : ℕ) : ℤ) + (-((d * k : ℕ) : ℤ)) =
      (((e - d) * (k - n) : ℕ) : ℤ) := by
    have heq_nat : e * (k - n) + n * d = (e - d) * (k - n) + d * k := by
      zify [hd_le, hk]
      ring
    zify [hd_le, hk] at heq_nat ⊢
    linarith
  calc
    (q : ℂ) ^ (e * (k - n)) *
        ((q : ℂ) ^ (d * n) * (ψ⁻¹ (q : ZMod Nψ) ^ d * (q : ℂ) ^ (-((d * k : ℕ) : ℤ))))
        = ψ⁻¹ (q : ZMod Nψ) ^ d *
            (((q : ℂ) ^ ((e * (k - n) + n * d : ℕ) : ℤ)) * (q : ℂ) ^ (-((d * k : ℕ) : ℤ))) := by
      rw [zpow_natCast, pow_add, pow_mul]
      ring
    _ = ψ⁻¹ (q : ZMod Nψ) ^ d * (q : ℂ) ^ (((e - d) * (k - n) : ℕ) : ℤ) := by
      rw [← zpow_add₀ hq_ne, hexp_eq]
    _ = ψ⁻¹ (q : ZMod Nψ) ^ d * (q : ℂ) ^ ((e - d) * (k - n)) := by
      rw [zpow_natCast]

/-- Exact relation between `siegelEisensteinLocalCoeff` and `siegelEisensteinEulerPolyProd`
whenever `Nat.Coprime B.det.natAbs Nψ`:
`a_loc(B, k, ψ) = ψ(det B) · E(B, ψ; k)`. -/
theorem siegelEisensteinLocalCoeff_eq_eulerPolyProd {n k Nψ : ℕ} (hk : n ≤ k)
    (ψ : DirichletCharacter ℂ Nψ) {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hcop : Nat.Coprime B.det.natAbs Nψ) :
    siegelEisensteinLocalCoeff n k Nψ ψ B =
      ψ (B.det.natAbs : ZMod Nψ) * siegelEisensteinEulerPolyProd n k Nψ ψ B := by
  have hB0 : B.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  rw [siegelEisensteinLocalCoeff_def, siegelEisensteinEulerPolyProd_eq_prod_sum hk ψ hB]
  have hψ_det : ψ (B.det.natAbs : ZMod Nψ) =
      ∏ q ∈ B.det.natAbs.primeFactors,
        ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q) := by
    have hnat : (∏ q ∈ B.det.natAbs.primeFactors, q ^ B.det.natAbs.factorization q) =
        B.det.natAbs := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hB0
    conv_lhs => rw [← hnat]
    push_cast
    rw [map_prod]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [map_pow]
  rw [hψ_det, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq_mem ↦ ?_
  have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hqdvd : q ∣ B.det.natAbs := (Nat.mem_primeFactors.mp hq_mem).2.1
  have hq_unit : IsUnit (q : ZMod Nψ) :=
    (ZMod.isUnit_iff_coprime q Nψ).mpr (hcop.coprime_dvd_left hqdvd)
  have hψq_ne : ψ (q : ZMod Nψ) ≠ 0 := (hq_unit.map ψ).ne_zero
  have hψq_inv : ψ⁻¹ (q : ZMod Nψ) = (ψ (q : ZMod Nψ))⁻¹ := by
    obtain ⟨u, hu⟩ := hq_unit
    rw [← hu, MulChar.inv_apply, Ring.inverse_unit]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hd_le : D.det.natAbs.factorization q ≤ B.det.natAbs.factorization q :=
    (dvd_det_of_mem_hnfPrimeDivisors hq hB hD).2.2.2
  rw [hψq_inv]
  have hpow_eq : ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q) *
      (ψ (q : ZMod Nψ))⁻¹ ^ (D.det.natAbs.factorization q) =
      ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q - D.det.natAbs.factorization q) := by
    have heq : B.det.natAbs.factorization q =
        (B.det.natAbs.factorization q - D.det.natAbs.factorization q) +
          D.det.natAbs.factorization q := (Nat.sub_add_cancel hd_le).symm
    conv_lhs => rw [heq, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hψq_ne, one_pow, mul_one]
  calc
    ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q - D.det.natAbs.factorization q) *
        (q : ℂ) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) * (k - n))
        = (ψ (q : ZMod Nψ) ^ (B.det.natAbs.factorization q) *
            (ψ (q : ZMod Nψ))⁻¹ ^ (D.det.natAbs.factorization q)) *
          (q : ℂ) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) * (k - n)) := by
      rw [hpow_eq]
    _ = _ := by ring

/-- Exact normalized algebraic $q$-expansion formula combining the holomorphic Fourier
limit (`shimuraXi_div_prod_LFunction_eq`), primitive Gauss-sum duality, and the local Siegel
Euler polynomial product `siegelEisensteinEulerPolyProd`: all factors of `π`, `Γ_n(k)`,
`B_{k - j, χ_j}`, and exponential weights cancel identically, leaving an explicit algebraic
expression in `ℤ[1/2, χ, ψ]`. -/
theorem siegelEisensteinFourierCoeff_eq_algebraic {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * n ≤ k)
    {Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hY : Y ∈ hermPosDefSet n) (hβ : β ∈ hermPosDefSet n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB_pos : 0 < B.det)
    (hB_eq : (β : Matrix (Fin n) (Fin n) ℂ) = B.map (Int.castRingHom ℂ))
    (N : Fin n → ℕ) [∀ j, NeZero (N j)]
    (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j))
    (hprim : ∀ j, (χ j).IsPrimitive)
    (hpar : ∀ j, χ j (-1) = (-1 : ℂ) ^ (k - j.1))
    (hB_ne : ∀ j, (χ j).generalizedBernoulli (k - j.1) ≠ 0)
    {Nψ : ℕ} (ψ : DirichletCharacter ℂ Nψ) :
    (shimuraXi n k 0 Y β /
        (∏ j : Fin n, DirichletCharacter.LFunction (χ j)⁻¹ ((k - j.1 : ℕ) : ℂ))) *
      (∏ j : Fin n, -(χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ))) *
      (∏ q ∈ B.det.natAbs.primeFactors,
        ((siegelPolynomial q B).map (Int.castRingHom ℂ)).eval
          (ψ⁻¹ (q : ZMod Nψ) * (q : ℂ) ^ (-(k : ℤ)))) *
      cexp (2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
        (Y : Matrix (Fin n) (Fin n) ℂ)).trace) =
      ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
        (∏ j : Fin n, χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) *
          gaussSum (χ j) ZMod.stdAddChar) *
        siegelEisensteinEulerPolyProd n k Nψ ψ B := by
  have hxi := shimuraXi_div_prod_LFunction_eq hn hk hY hβ N χ hprim hpar hB_ne
  have hdetβ : (β : Matrix (Fin n) (Fin n) ℂ).det = (B.det.natAbs : ℂ) := by
    rw [hB_eq]
    have h1 : (B.map (Int.castRingHom ℂ)).det = ((B.det : ℤ) : ℂ) := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℂ) B).symm
    rw [h1, ← Int.cast_natCast (R := ℂ) B.det.natAbs, Int.natAbs_of_nonneg hB_pos.le]
  have hexp_cancel :
      cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
        cexp (2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hgauss_term : ∀ j : Fin n,
      ((-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
        (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1))) *
      (-(χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ))) =
      χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) * gaussSum (χ j) ZMod.stdAddChar := by
    intro j
    have hk_sub_ne : ((k - j.1 : ℕ) : ℂ) ≠ 0 := by
      have hj : j.1 < n := j.isLt
      exact Nat.cast_ne_zero.mpr (by omega)
    have hBj : (χ j).generalizedBernoulli (k - j.1) ≠ 0 := hB_ne j
    have hg_ne : gaussSum (χ j)⁻¹ ZMod.stdAddChar ≠ 0 :=
      DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive (hprim j)
        (ZMod.isPrimitive_stdAddChar (N j))
    have hdual :=
      DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
        (hprim j) (ZMod.isPrimitive_stdAddChar (N j))
    rw [ZMod.card] at hdual
    have hN_split : (N j : ℂ) ^ (k - j.1) = (N j : ℂ) ^ (k - j.1 - 1) * (N j : ℂ) := by
      have hj1 : 1 ≤ k - j.1 := by have := j.isLt; omega
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    have hχ_sq : χ j (-1) * χ j (-1) = 1 := by
      rw [← map_mul]; simp
    field_simp [hk_sub_ne, hBj, hg_ne]
    calc
      (N j : ℂ) ^ (k - j.1) = (N j : ℂ) ^ (k - j.1 - 1) * (N j : ℂ) := hN_split
      _ = (N j : ℂ) ^ (k - j.1 - 1) * (1 * (N j : ℂ)) := by ring
      _ = (N j : ℂ) ^ (k - j.1 - 1) * ((χ j (-1) * χ j (-1)) * (N j : ℂ)) := by rw [hχ_sq]
      _ = χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) * (χ j (-1) * (N j : ℂ)) := by ring
      _ = χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) *
            (gaussSum (χ j) ZMod.stdAddChar * gaussSum (χ j)⁻¹ ZMod.stdAddChar) := by
          rw [← hdual]
      _ = _ := by ring
  rw [hxi, hdetβ]
  calc
    (((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
          ∏ j : Fin n, (-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
            (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1))) *
        ((B.det.natAbs : ℂ) ^ (k - n)) *
        cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
        (∏ j : Fin n, -(χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ))) *
        (∏ q ∈ B.det.natAbs.primeFactors,
          ((siegelPolynomial q B).map (Int.castRingHom ℂ)).eval
            (ψ⁻¹ (q : ZMod Nψ) * (q : ℂ) ^ (-(k : ℤ)))) *
        cexp (2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
          (Y : Matrix (Fin n) (Fin n) ℂ)).trace)
        = ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
            ((∏ j : Fin n, (-(2 : ℂ) * ((k - j.1 : ℕ) : ℂ) * ((N j : ℂ) ^ (k - j.1))) /
                (gaussSum (χ j)⁻¹ ZMod.stdAddChar * (χ j).generalizedBernoulli (k - j.1))) *
              (∏ j : Fin n, -(χ j).generalizedBernoulli (k - j.1) / (2 * ((k - j.1 : ℕ) : ℂ)))) *
            (((B.det.natAbs : ℂ) ^ (k - n)) *
              ∏ q ∈ B.det.natAbs.primeFactors,
                ((siegelPolynomial q B).map (Int.castRingHom ℂ)).eval
                  (ψ⁻¹ (q : ZMod Nψ) * (q : ℂ) ^ (-(k : ℤ)))) *
            (cexp (-2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
                (Y : Matrix (Fin n) (Fin n) ℂ)).trace) *
              cexp (2 * Real.pi * ((β : Matrix (Fin n) (Fin n) ℂ) *
                (Y : Matrix (Fin n) (Fin n) ℂ)).trace)) := by ring
    _ = ((2 : ℂ) ^ (n * (n - 1)))⁻¹ * (-2 * Complex.I) ^ (n * (n - 1) / 2) *
          (∏ j : Fin n, χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) *
            gaussSum (χ j) ZMod.stdAddChar) *
          siegelEisensteinEulerPolyProd n k Nψ ψ B := by
        rw [← Finset.prod_mul_distrib, hexp_cancel, mul_one]
        simp_rw [hgauss_term, siegelEisensteinEulerPolyProd_def]

private lemma isIntegral_of_pow_eq_one {x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) :
    IsIntegral ℤ x :=
  ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hx]⟩

private lemma isIntegral_dirichletChar {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (a : ZMod M) : IsIntegral ℤ (χ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hm : 0 < M.totient := Nat.totient_pos.mpr (NeZero.pos M)
    have hpow : u ^ M.totient = 1 := ZMod.pow_totient u
    refine isIntegral_of_pow_eq_one hm ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
  · rw [MulChar.map_nonunit χ ha]
    exact isIntegral_zero

private lemma isIntegral_gaussSum {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    IsIntegral ℤ (gaussSum χ ZMod.stdAddChar) := by
  rw [gaussSum]
  refine IsIntegral.sum _ fun a _ ↦ ?_
  refine (isIntegral_dirichletChar χ a).mul ?_
  refine isIntegral_of_pow_eq_one (NeZero.pos M) ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

/-- Algebraic integrality of `siegelEisensteinEulerPolyProd` over `ℤ` whenever `n ≤ k` and
`B.det ≠ 0`. -/
theorem siegelEisensteinEulerPolyProd_isIntegral {n k Nψ : ℕ} [NeZero Nψ] (hk : n ≤ k)
    (ψ : DirichletCharacter ℂ Nψ) {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    IsIntegral ℤ (siegelEisensteinEulerPolyProd n k Nψ ψ B) := by
  rw [siegelEisensteinEulerPolyProd_eq_prod_sum hk ψ hB]
  refine IsIntegral.prod _ fun q _ ↦ IsIntegral.sum _ fun D _ ↦ ?_
  refine ((isIntegral_dirichletChar ψ⁻¹ (q : ZMod Nψ)).pow _).mul ?_
  exact (isIntegral_natCast q).pow _

/-- Multiplying the full algebraic $q$-expansion coefficient of
`siegelEisensteinFourierCoeff_eq_algebraic` by `2 ^ (n * (n - 1))` produces an algebraic integer
(`IsIntegral ℤ _`) whenever `n ≤ k` and `B.det ≠ 0`. -/
theorem siegelEisensteinFourierCoeff_two_pow_mul_isIntegral {n k : ℕ} (hk : n ≤ k)
    (N : Fin n → ℕ) [∀ j, NeZero (N j)] (χ : ∀ j : Fin n, DirichletCharacter ℂ (N j))
    {Nψ : ℕ} [NeZero Nψ] (ψ : DirichletCharacter ℂ Nψ)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    IsIntegral ℤ ((-2 * Complex.I) ^ (n * (n - 1) / 2) *
      (∏ j : Fin n, χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) *
        gaussSum (χ j) ZMod.stdAddChar) *
      siegelEisensteinEulerPolyProd n k Nψ ψ B) := by
  have hI : IsIntegral ℤ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have hpref : IsIntegral ℤ ((-2 * Complex.I) ^ (n * (n - 1) / 2)) :=
    ((show IsIntegral ℤ (-2 : ℂ) from by simpa using isIntegral_intCast (-2)).mul hI).pow _
  have hprod : IsIntegral ℤ
      (∏ j : Fin n, χ j (-1) * (N j : ℂ) ^ (k - j.1 - 1) * gaussSum (χ j) ZMod.stdAddChar) :=
    IsIntegral.prod _ fun j _ ↦
      ((isIntegral_dirichletChar (χ j) (-1)).mul ((isIntegral_natCast (N j)).pow _)).mul
        (isIntegral_gaussSum (χ j))
  exact (hpref.mul hprod).mul (siegelEisensteinEulerPolyProd_isIntegral hk ψ hB)

/-- Membership in `𝓞_ℂ_[p]` is equivalent to `‖x‖ ≤ 1`. -/
theorem mem_padicComplexInt_iff_norm_le_one {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) :
    x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff,
    show ‖x‖ = ((Valued.v x : NNReal) : ℝ) by
      simp [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding]]
  exact_mod_cast Iff.rfl

private lemma mul_le_one_real {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private lemma norm_sum_le_one_padicComplex {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma norm_prod_le_one_padicComplex {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact mul_le_one_real (hf a (Finset.mem_insert_self a s)) (by positivity)
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_le_one_of_pow_eq_one_padicComplex {p : ℕ} [Fact p.Prime] {x : ℂ_[p]}
    {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : ‖x‖ ≤ 1 := by
  have hpow : ‖x‖ ^ m = 1 := by rw [← norm_pow, hx, norm_one]
  by_contra! hgt
  have hgt1 : 1 < ‖x‖ ^ m := one_lt_pow₀ hgt hm.ne'
  linarith

private lemma norm_intCast_le_one_padicComplex {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ‖(z : ℂ_[p])‖ ≤ 1 := by
  rcases Int.natAbs_eq z with hz | hz <;> rw [hz]
  · simpa using (isUltrametricDist_iff_forall_norm_natCast_le_one.mp
      (PadicComplex.isUltrametricDist p) z.natAbs)
  · rw [Int.cast_neg, norm_neg, Int.cast_natCast]
    exact isUltrametricDist_iff_forall_norm_natCast_le_one.mp
      (PadicComplex.isUltrametricDist p) z.natAbs

private lemma norm_dirichletChar_le_one_padicComplex {p M : ℕ} [Fact p.Prime] [NeZero M]
    (χ : DirichletCharacter ℂ_[p] M) (a : ZMod M) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hm : 0 < M.totient := Nat.totient_pos.mpr (NeZero.pos M)
    have hpow : u ^ M.totient = 1 := ZMod.pow_totient u
    refine norm_le_one_of_pow_eq_one_padicComplex hm ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

/-- Complete `p`-adic integrality in `𝓞_ℂ_[p]` (`‖·‖ ≤ 1`) for the `p`-adic counterpart of the
exact algebraic Siegel Eisenstein Fourier coefficient whenever `p ≠ 2` (`p` odd) and `n ≤ k`. -/
theorem norm_padicComplex_siegelEisensteinFourierCoeff_le_one {p n k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : n ≤ k) {Ip : ℂ_[p]} (hIp : Ip ^ 2 = -1)
    (N : Fin n → ℕ) [∀ j, NeZero (N j)] (χp : ∀ j : Fin n, DirichletCharacter ℂ_[p] (N j))
    (ep : ∀ j : Fin n, AddChar (ZMod (N j)) ℂ_[p])
    {Nψ : ℕ} [NeZero Nψ] (ψp : DirichletCharacter ℂ_[p] Nψ)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    let coeff : ℂ_[p] :=
      ((2 : ℂ_[p]) ^ (n * (n - 1)))⁻¹ * (-2 * Ip) ^ (n * (n - 1) / 2) *
        (∏ j : Fin n, χp j (-1) * (N j : ℂ_[p]) ^ (k - j.1 - 1) * gaussSum (χp j) (ep j)) *
        ((B.det.natAbs : ℂ_[p]) ^ (k - n) *
          ∏ q ∈ B.det.natAbs.primeFactors,
            ((siegelPolynomial q B).map (Int.castRingHom ℂ_[p])).eval
              (ψp⁻¹ (q : ZMod Nψ) * (q : ℂ_[p]) ^ (-(k : ℤ))))
    ‖coeff‖ ≤ 1 ∧ coeff ∈ 𝓞_ℂ_[p] := by
  intro coeff
  have hp : p.Prime := Fact.out
  have hB0 : B.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hfac_prod : (B.det.natAbs : ℂ_[p]) ^ (k - n) =
      ∏ q ∈ B.det.natAbs.primeFactors,
        (q : ℂ_[p]) ^ (B.det.natAbs.factorization q * (k - n)) := by
    have hnat := Nat.prod_factorization_pow_eq_self hB0
    have hc : (B.det.natAbs : ℂ_[p]) =
        ∏ q ∈ B.det.natAbs.primeFactors, (q : ℂ_[p]) ^ (B.det.natAbs.factorization q) := by
      have hnat' : ∏ q ∈ B.det.natAbs.primeFactors, q ^ (B.det.natAbs.factorization q) =
          B.det.natAbs := hnat
      exact_mod_cast hnat'.symm
    rw [hc, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
  have hprod2_eq :
      (B.det.natAbs : ℂ_[p]) ^ (k - n) *
          ∏ q ∈ B.det.natAbs.primeFactors,
            ((siegelPolynomial q B).map (Int.castRingHom ℂ_[p])).eval
              (ψp⁻¹ (q : ZMod Nψ) * (q : ℂ_[p]) ^ (-(k : ℤ))) =
        ∏ q ∈ B.det.natAbs.primeFactors,
          ∑ D ∈ hnfPrimeDivisors q B,
            (ψp⁻¹ (q : ZMod Nψ)) ^ (D.det.natAbs.factorization q) *
              (q : ℂ_[p]) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) *
                (k - n)) := by
    rw [hfac_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq_mem ↦ ?_
    have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [siegelPolynomial_def, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    have hdet := dvd_det_of_mem_hnfPrimeDivisors hq hB hD
    set e := B.det.natAbs.factorization q
    set d := D.det.natAbs.factorization q
    have hd_le : d ≤ e := hdet.2.2.2
    have hDdet : (D.det : ℂ_[p]) = (q : ℂ_[p]) ^ d := by
      have h1 := hdet.2.2.1
      exact_mod_cast h1
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      eq_intCast, Int.cast_pow, hDdet, ← pow_mul, mul_pow]
    have hq_zpow : ((q : ℂ_[p]) ^ (-(k : ℤ))) ^ d = (q : ℂ_[p]) ^ (-((d * k : ℕ) : ℤ)) := by
      rw [← zpow_natCast ((q : ℂ_[p]) ^ (-(k : ℤ))) d, ← _root_.zpow_mul]
      congr 1; push_cast; ring
    rw [hq_zpow]
    have hexp_eq : ((e * (k - n) + n * d : ℕ) : ℤ) + (-((d * k : ℕ) : ℤ)) =
        (((e - d) * (k - n) : ℕ) : ℤ) := by
      have heq_nat : e * (k - n) + n * d = (e - d) * (k - n) + d * k := by
        zify [hd_le, hk]
        ring
      zify [hd_le, hk] at heq_nat ⊢
      linarith
    calc
      (q : ℂ_[p]) ^ (e * (k - n)) *
          ((q : ℂ_[p]) ^ (d * n) * (ψp⁻¹ (q : ZMod Nψ) ^ d *
            (q : ℂ_[p]) ^ (-((d * k : ℕ) : ℤ))))
          = ψp⁻¹ (q : ZMod Nψ) ^ d *
              (((q : ℂ_[p]) ^ ((e * (k - n) + n * d : ℕ) : ℤ)) *
                (q : ℂ_[p]) ^ (-((d * k : ℕ) : ℤ))) := by
        rw [zpow_natCast, pow_add, pow_mul]
        ring
      _ = ψp⁻¹ (q : ZMod Nψ) ^ d * (q : ℂ_[p]) ^ (((e - d) * (k - n) : ℕ) : ℤ) := by
        rw [← zpow_add₀ hq_ne, hexp_eq]
      _ = ψp⁻¹ (q : ZMod Nψ) ^ d * (q : ℂ_[p]) ^ ((e - d) * (k - n)) := by
        rw [zpow_natCast]
  have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by
    rw [show (2 : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] 2 from
      (map_ofNat (algebraMap ℚ_[p] ℂ_[p]) 2).symm, norm_algebraMap']
    have hu : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr (fun h2 ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp2 rfl)
    exact ((congrArg norm (map_ofNat PadicInt.Coe.ringHom 2).symm).trans
      (PadicInt.norm_coe 2)).trans (PadicInt.isUnit_iff.mp hu)
  have h2_inv : ‖((2 : ℂ_[p]) ^ (n * (n - 1)))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, h2_norm, one_pow, inv_one]
  have hIp_norm : ‖Ip‖ ≤ 1 :=
    norm_le_one_of_pow_eq_one_padicComplex (by norm_num : 0 < 4)
      (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hIp]; norm_num)
  have hpref : ‖(-2 * Ip) ^ (n * (n - 1) / 2)‖ ≤ 1 := by
    rw [norm_pow, norm_mul, norm_neg, show (2 : ℂ_[p]) = ((2 : ℤ) : ℂ_[p]) by norm_num]
    exact pow_le_one₀ (by positivity)
      (mul_le_one_real (norm_intCast_le_one_padicComplex 2) (by positivity) hIp_norm)
  have hgauss (j : Fin n) : ‖gaussSum (χp j) (ep j)‖ ≤ 1 := by
    rw [gaussSum]
    refine norm_sum_le_one_padicComplex Finset.univ _ fun a _ ↦ ?_
    rw [norm_mul]
    have hep : ‖ep j a‖ ≤ 1 := by
      refine norm_le_one_of_pow_eq_one_padicComplex (NeZero.pos (N j)) ?_
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    exact mul_le_one_real (norm_dirichletChar_le_one_padicComplex (χp j) a) (by positivity) hep
  have hprod1 :
      ‖∏ j : Fin n, χp j (-1) * (N j : ℂ_[p]) ^ (k - j.1 - 1) * gaussSum (χp j) (ep j)‖ ≤ 1 := by
    refine norm_prod_le_one_padicComplex Finset.univ _ fun j _ ↦ ?_
    rw [norm_mul, norm_mul]
    refine mul_le_one_real (mul_le_one_real (norm_dirichletChar_le_one_padicComplex (χp j) (-1))
      (by positivity) ?_) (by positivity) (hgauss j)
    rw [norm_pow]
    exact pow_le_one₀ (by positivity)
      (isUltrametricDist_iff_forall_norm_natCast_le_one.mp (PadicComplex.isUltrametricDist p) _)
  have hprod2 :
      ‖∏ q ∈ B.det.natAbs.primeFactors,
        ∑ D ∈ hnfPrimeDivisors q B,
          (ψp⁻¹ (q : ZMod Nψ)) ^ (D.det.natAbs.factorization q) *
            (q : ℂ_[p]) ^ ((B.det.natAbs.factorization q - D.det.natAbs.factorization q) *
              (k - n))‖ ≤ 1 := by
    refine norm_prod_le_one_padicComplex _ _ fun q _ ↦
      norm_sum_le_one_padicComplex _ _ fun D _ ↦ ?_
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one_real
      (pow_le_one₀ (by positivity) (norm_dirichletChar_le_one_padicComplex ψp⁻¹ (q : ZMod Nψ)))
      (by positivity)
      (pow_le_one₀ (by positivity)
        (isUltrametricDist_iff_forall_norm_natCast_le_one.mp (PadicComplex.isUltrametricDist p) q))
  have hcoeff : ‖coeff‖ ≤ 1 := by
    dsimp only [coeff]
    rw [hprod2_eq, norm_mul, norm_mul, norm_mul]
    exact mul_le_one_real (mul_le_one_real (mul_le_one_real h2_inv (by positivity) hpref)
      (by positivity) hprod1) (by positivity) hprod2
  exact ⟨hcoeff, (mem_padicComplexInt_iff_norm_le_one coeff).mpr hcoeff⟩

end AlgebraicQExpansion

end SiegelEisenstein
