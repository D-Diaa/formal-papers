module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.RingTheory.PowerSeries.StieltjesFraction

/-!
# Shifted Hankel Determinants and Heilermann--Flajolet Product Formulas

This module connects formal Stieltjes continued fractions
(`PaperLib.RingTheory.PowerSeries.StieltjesFraction`) to shifted Hankel matrices, determinants,
and formal moment functionals (`PaperLib.Analysis.OrthogonalPolynomials.FormalMoment`), proving
the Heilermann--Wall--Flajolet--Krattenthaler product formulas for ordinary and `1`-shifted Hankel
determinants over an arbitrary commutative ring under standard Lean axioms.

## Main declarations

* `Polynomial.recipPoly`, `Polynomial.evalAtInf_recipPoly_eq`: bounded-degree polynomial reversal
  and Laurent-series evaluation at `X⁻¹`.
* `PowerSeries.shiftedHankelMatrix`, `PowerSeries.shiftedHankelDet`,
  `PowerSeries.shiftedMomentFunctional`, `PowerSeries.hankelMatrix_shiftedMomentFunctional_eq`,
  `PowerSeries.shiftedMomentFunctional_eq_residueFunctional`: shifted Hankel matrices,
  determinants, and moment functionals on `R⟦X⟧`.
* `PowerSeries.shiftedMomentFunctional_X_pow_mul_eq_coeff`,
  `PowerSeries.shiftedMomentFunctional_mul_eq_zero_of_coeff_lt`,
  `PowerSeries.shiftedHankelDet_eq_prod_of_orthogonal`: Laurent-series moment realization and
  unitriangular Gram--Hankel diagonalization.
* `PowerSeries.sFracOrthogOdd`, `PowerSeries.sFracOrthogEven`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_zero`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_one`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_zero_prod`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_one_prod`: Heilermann--Flajolet Hankel product
  formulas over any commutative ring `R`.
* `PowerSeries.shiftedHankelDet_stieltjesFraction_const_one_zero`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_const_one_one`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_zero_coeff_zero`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_zero_coeff_one`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_two_zero_witness`: Catalan unit-Hankel and
  vanishing-coefficient singularity witnesses.
-/

public section

open PaperLib.Polynomial

open scoped Polynomial PowerSeries LaurentSeries Matrix

namespace Polynomial

section Reciprocal

variable {R : Type*} [CommRing R]

/-- Reverse of `p` at degree bound `i`: `∑ k ≤ i, p.coeff k * X ^ (i - k)`. -/
noncomputable def recipPoly (i : ℕ) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (i + 1), C (p.coeff k) * X ^ (i - k)

/-- Definitional expansion of `Polynomial.recipPoly`. -/
theorem recipPoly_def (i : ℕ) (p : R[X]) :
    recipPoly i p = ∑ k ∈ Finset.range (i + 1), C (p.coeff k) * X ^ (i - k) := by rfl

/-- Degree bound for `Polynomial.recipPoly`: `(recipPoly i p).natDegree ≤ i`. -/
theorem natDegree_recipPoly_le (i : ℕ) (p : R[X]) : (recipPoly i p).natDegree ≤ i := by
  rw [recipPoly_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The `i`-th coefficient of `recipPoly i p` equals the constant coefficient of `p`. -/
@[simp, grind =]
theorem coeff_self_recipPoly (i : ℕ) (p : R[X]) : (recipPoly i p).coeff i = p.coeff 0 := by
  rw [recipPoly_def, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hlt : i - k < i := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right hlt.ne']
  · simp

private lemma coe_sum_powerSeries {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ k ∈ s, f k : R[X]) : R⟦X⟧) = ∑ k ∈ s, (f k : R⟦X⟧) :=
  map_sum (coeToPowerSeries.ringHom (R := R)) f s

private lemma coe_sum_laurentSeries {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    ((∑ k ∈ s, f k : R⟦X⟧) : LaurentSeries R) = ∑ k ∈ s, (f k : LaurentSeries R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PowerSeries.coe_add, ih]

/-- When `p.natDegree ≤ i`, evaluating `recipPoly i p` at `X⁻¹` inside `LaurentSeries R`
equals `HahnSeries.single (-(i : ℤ)) 1 * ((p : R⟦X⟧) : LaurentSeries R)`. -/
theorem evalAtInf_recipPoly_eq {i : ℕ} {p : R[X]} (hp : p.natDegree ≤ i) :
    evalAtInf (recipPoly i p) =
      HahnSeries.single (-(i : ℤ)) (1 : R) * ((p : R⟦X⟧) : LaurentSeries R) := by
  rw [recipPoly_def, map_sum]
  have hp_sum : p = ∑ k ∈ Finset.range (i + 1), C (p.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_rhs => rw [hp_sum]
  rw [coe_sum_powerSeries, coe_sum_laurentSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, evalAtInf_C, evalAtInf_X_pow]
  have hXp : ((PowerSeries.X ^ k : R⟦X⟧) : LaurentSeries R) =
      HahnSeries.single (k : ℤ) (1 : R) := by
    rw [PowerSeries.coe_pow, PowerSeries.coe_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul,
      mul_one]
  rw [coe_mul, coe_C, coe_pow, coe_X, PowerSeries.coe_mul, PowerSeries.coe_C, hXp, ← mul_assoc,
    mul_comm (HahnSeries.single (-(i : ℤ)) (1 : R)) (HahnSeries.C (p.coeff k)), mul_assoc,
    HahnSeries.single_mul_single, one_mul]
  congr 3
  rw [Int.ofNat_sub hk']
  ring

end Reciprocal

end Polynomial

namespace PowerSeries

section HankelMatrixAndMoment

variable {R : Type*} [CommRing R]

/-- The `s`-shifted `n × n` Hankel matrix `(coeff (s + i + j) G)_{0 ≤ i, j < n}`. -/
noncomputable def shiftedHankelMatrix (G : R⟦X⟧) (s n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ coeff (s + (i : ℕ) + (j : ℕ)) G

/-- Definitional expansion of `PowerSeries.shiftedHankelMatrix`. -/
theorem shiftedHankelMatrix_def (G : R⟦X⟧) (s n : ℕ) :
    shiftedHankelMatrix G s n =
      Matrix.of fun i j : Fin n ↦ coeff (s + (i : ℕ) + (j : ℕ)) G := by rfl

/-- Entrywise evaluation of `PowerSeries.shiftedHankelMatrix`. -/
@[simp, grind =]
theorem shiftedHankelMatrix_apply (G : R⟦X⟧) (s n : ℕ) (i j : Fin n) :
    shiftedHankelMatrix G s n i j = coeff (s + (i : ℕ) + (j : ℕ)) G := by rfl

/-- `PowerSeries.shiftedHankelMatrix G s n` is symmetric. -/
@[simp]
theorem transpose_shiftedHankelMatrix (G : R⟦X⟧) (s n : ℕ) :
    (shiftedHankelMatrix G s n)ᵀ = shiftedHankelMatrix G s n := by
  ext i j
  simp only [Matrix.transpose_apply, shiftedHankelMatrix_apply]
  rw [add_right_comm]

/-- `PowerSeries.shiftedHankelMatrix G s n` satisfies `Matrix.IsSymm`. -/
theorem isSymm_shiftedHankelMatrix (G : R⟦X⟧) (s n : ℕ) :
    (shiftedHankelMatrix G s n).IsSymm :=
  transpose_shiftedHankelMatrix G s n

/-- Mapping coefficients along `f : R →+* S` commutes with `PowerSeries.shiftedHankelMatrix`. -/
theorem map_shiftedHankelMatrix {S : Type*} [CommRing S] (f : R →+* S) (G : R⟦X⟧) (s n : ℕ) :
    f.mapMatrix (shiftedHankelMatrix G s n) = shiftedHankelMatrix (map f G) s n := by
  ext i j
  simp [coeff_map]

/-- The `s`-shifted `n × n` Hankel determinant `det (shiftedHankelMatrix G s n)`. -/
noncomputable def shiftedHankelDet (G : R⟦X⟧) (s n : ℕ) : R :=
  (shiftedHankelMatrix G s n).det

/-- Definitional expansion of `PowerSeries.shiftedHankelDet`. -/
theorem shiftedHankelDet_def (G : R⟦X⟧) (s n : ℕ) :
    shiftedHankelDet G s n = (shiftedHankelMatrix G s n).det := by rfl

/-- Empty `0 × 0` Hankel determinant equals `1`. -/
@[simp, grind =]
theorem shiftedHankelDet_zero (G : R⟦X⟧) (s : ℕ) : shiftedHankelDet G s 0 = 1 := by
  rw [shiftedHankelDet_def, Matrix.det_isEmpty]

/-- The `1 × 1` `s`-shifted Hankel determinant equals `coeff s G`. -/
@[simp, grind =]
theorem shiftedHankelDet_one (G : R⟦X⟧) (s : ℕ) : shiftedHankelDet G s 1 = coeff s G := by
  rw [shiftedHankelDet_def, Matrix.det_unique]
  simp

/-- The `2 × 2` `s`-shifted Hankel determinant equals
`coeff s G * coeff (s + 2) G - coeff (s + 1) G ^ 2`. -/
theorem shiftedHankelDet_two (G : R⟦X⟧) (s : ℕ) :
    shiftedHankelDet G s 2 = coeff s G * coeff (s + 2) G - coeff (s + 1) G ^ 2 := by
  rw [shiftedHankelDet_def, Matrix.det_fin_two]
  simp only [shiftedHankelMatrix_apply, Fin.val_zero, Fin.val_one, add_zero]
  ring

/-- Mapping coefficients along `f : R →+* S` commutes with `PowerSeries.shiftedHankelDet`. -/
theorem map_shiftedHankelDet {S : Type*} [CommRing S] (f : R →+* S) (G : R⟦X⟧) (s n : ℕ) :
    f (shiftedHankelDet G s n) = shiftedHankelDet (map f G) s n := by
  rw [shiftedHankelDet_def, RingHom.map_det, map_shiftedHankelMatrix, shiftedHankelDet_def]

/-- The `s`-shifted formal moment functional `R[X] →ₗ[R] R` sending `X ^ k` to `coeff (s + k) G`. -/
noncomputable def shiftedMomentFunctional (G : R⟦X⟧) (s : ℕ) : R[X] →ₗ[R] R :=
  PaperLib.Polynomial.momentFunctional fun k ↦ coeff (s + k) G

/-- Definitional expansion of `PowerSeries.shiftedMomentFunctional`. -/
theorem shiftedMomentFunctional_def (G : R⟦X⟧) (s : ℕ) :
    shiftedMomentFunctional G s = momentFunctional fun k ↦ coeff (s + k) G := by rfl

/-- Evaluation of `shiftedMomentFunctional G s` on `X ^ k`. -/
@[simp, grind =]
theorem shiftedMomentFunctional_X_pow (G : R⟦X⟧) (s k : ℕ) :
    shiftedMomentFunctional G s (Polynomial.X ^ k) = coeff (s + k) G := by
  rw [shiftedMomentFunctional_def, PaperLib.Polynomial.momentFunctional_X_pow]

/-- Evaluation of `shiftedMomentFunctional G s` on `C r`. -/
@[simp, grind =]
theorem shiftedMomentFunctional_C (G : R⟦X⟧) (s : ℕ) (r : R) :
    shiftedMomentFunctional G s (Polynomial.C r) = r * coeff s G := by
  rw [shiftedMomentFunctional_def, PaperLib.Polynomial.momentFunctional_C, add_zero]

/-- At shift `0`, `shiftedMomentFunctional G 0` agrees with `PaperLib.Polynomial.seriesFunctional
G`. -/
@[simp, grind =]
theorem shiftedMomentFunctional_zero_eq (G : R⟦X⟧) :
    shiftedMomentFunctional G 0 = PaperLib.Polynomial.seriesFunctional G := by
  rw [PaperLib.Polynomial.linearMap_ext_X_pow]
  intro n
  rw [shiftedMomentFunctional_X_pow, zero_add, PaperLib.Polynomial.seriesFunctional_X_pow]

/-- `PaperLib.Polynomial.hankelMatrix` of `shiftedMomentFunctional G s` equals `shiftedHankelMatrix
G s n`.
-/
theorem hankelMatrix_shiftedMomentFunctional_eq (G : R⟦X⟧) (s n : ℕ) :
    hankelMatrix (shiftedMomentFunctional G s) n = shiftedHankelMatrix G s n := by
  ext i j
  rw [hankelMatrix_apply, shiftedMomentFunctional_X_pow, shiftedHankelMatrix_apply,
    add_assoc]

/-- Determinant of `PaperLib.Polynomial.hankelMatrix (shiftedMomentFunctional G s) n` equals
`shiftedHankelDet G s n`. -/
theorem det_hankelMatrix_shiftedMomentFunctional (G : R⟦X⟧) (s n : ℕ) :
    (hankelMatrix (shiftedMomentFunctional G s) n).det = shiftedHankelDet G s n := by
  rw [hankelMatrix_shiftedMomentFunctional_eq, shiftedHankelDet_def]

private lemma laurent_coeff_mul_single_neg (x : LaurentSeries R) (s m : ℕ) :
    (x * HahnSeries.single (-(s : ℤ)) (1 : R)).coeff (m : ℤ) = x.coeff ((s + m : ℕ) : ℤ) := by
  have hc := HahnSeries.coeff_mul_single_add (x := x) (r := (1 : R))
    (a := ((s + m : ℕ) : ℤ)) (b := -(s : ℤ))
  have hid : ((s + m : ℕ) : ℤ) + -(s : ℤ) = (m : ℤ) := by omega
  rwa [hid, mul_one] at hc

/-- `shiftedMomentFunctional G s` coincides with `PaperLib.Polynomial.residueFunctional` applied to
`(G : LaurentSeries R) * HahnSeries.single (-(s : ℤ)) 1`. -/
theorem shiftedMomentFunctional_eq_residueFunctional (G : R⟦X⟧) (s : ℕ) :
    shiftedMomentFunctional G s =
      PaperLib.Polynomial.residueFunctional
        ((G : LaurentSeries R) * HahnSeries.single (-(s : ℤ)) (1 : R)) := by
  rw [PaperLib.Polynomial.linearMap_ext_X_pow]
  intro k
  rw [shiftedMomentFunctional_X_pow, PaperLib.Polynomial.residueFunctional_X_pow,
    laurent_coeff_mul_single_neg, HahnSeries.ofPowerSeries_apply_coeff]

/-- Laurent-series moment realization:
`shiftedMomentFunctional G s (X ^ j * p) = ((G : LaurentSeries R) * evalAtInf p).coeff (s + j)`. -/
theorem shiftedMomentFunctional_X_pow_mul_eq_coeff (G : R⟦X⟧) (s j : ℕ) (p : R[X]) :
    shiftedMomentFunctional G s (Polynomial.X ^ j * p) =
      ((G : LaurentSeries R) * PaperLib.Polynomial.evalAtInf p).coeff ((s + j : ℕ) : ℤ) := by
  rw [shiftedMomentFunctional_eq_residueFunctional, residueFunctional_X_pow_mul_eq_coeff,
    mul_assoc, mul_comm (HahnSeries.single (-(s : ℤ)) (1 : R)) (PaperLib.Polynomial.evalAtInf p),
    ← mul_assoc, laurent_coeff_mul_single_neg]

/-- Padé orthogonality criterion for `shiftedMomentFunctional G s`. -/
theorem shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (G : R⟦X⟧) (s : ℕ) {p q : R[X]} {i : ℕ}
    (hp : ∀ m < i, ((G : LaurentSeries R) * evalAtInf p).coeff ((s + m : ℕ) : ℤ) = 0)
    (hq : q.degree < i) :
    shiftedMomentFunctional G s (p * q) = 0 := by
  rw [shiftedMomentFunctional_eq_residueFunctional]
  refine PaperLib.Polynomial.residueFunctional_mul_eq_zero_of_coeff_lt (fun m hm ↦ ?_) hq
  rw [mul_assoc, mul_comm (HahnSeries.single (-(s : ℤ)) (1 : R)) (PaperLib.Polynomial.evalAtInf p),
    ← mul_assoc, laurent_coeff_mul_single_neg]
  exact hp m hm

/-- Leading-moment evaluation for `shiftedMomentFunctional G s`. -/
theorem shiftedMomentFunctional_mul_eq_coeff_mul_coeff (G : R⟦X⟧) (s : ℕ) {p q : R[X]} {i : ℕ}
    (hp : ∀ m < i, ((G : LaurentSeries R) * evalAtInf p).coeff ((s + m : ℕ) : ℤ) = 0)
    (hq : q.natDegree ≤ i) :
    shiftedMomentFunctional G s (p * q) =
      q.coeff i * ((G : LaurentSeries R) * evalAtInf p).coeff ((s + i : ℕ) : ℤ) := by
  have hp' : ∀ m < i,
      ((G : LaurentSeries R) * HahnSeries.single (-(s : ℤ)) (1 : R) *
        PaperLib.Polynomial.evalAtInf p).coeff (m : ℤ) = 0 := fun m hm ↦ by
    rw [mul_assoc, mul_comm (HahnSeries.single (-(s : ℤ)) (1 : R)) (evalAtInf p),
      ← mul_assoc, laurent_coeff_mul_single_neg]
    exact hp m hm
  rw [shiftedMomentFunctional_eq_residueFunctional,
    PaperLib.Polynomial.residueFunctional_mul_eq_coeff_mul_coeff hp' hq, mul_assoc,
    mul_comm (HahnSeries.single (-(s : ℤ)) (1 : R)) (PaperLib.Polynomial.evalAtInf p), ← mul_assoc,
    laurent_coeff_mul_single_neg]

/-- Unitriangular Gram--Hankel diagonalization for `shiftedHankelMatrix G s n`. -/
theorem coeffPrefixMatrix_mul_shiftedHankelMatrix_mul_transpose_eq_diagonal (G : R⟦X⟧) (s n : ℕ)
    {P : ℕ → R[X]} (hdeg : ∀ i < n, (P i).natDegree ≤ i) (hmon : ∀ i < n, (P i).coeff i = 1)
    (horth : ∀ i < n, ∀ j < n, i ≠ j → shiftedMomentFunctional G s (P i * P j) = 0) :
    PaperLib.Polynomial.coeffPrefixMatrix P n * shiftedHankelMatrix G s n *
        (PaperLib.Polynomial.coeffPrefixMatrix P n)ᵀ =
      Matrix.diagonal (fun i : Fin n ↦ shiftedMomentFunctional G s (P i ^ 2)) := by
  nontriviality R
  have hdeg_eq : ∀ i < n, (P i).natDegree = i ∧ P i ≠ 0 := fun i hi ↦ by
    have hc : (P i).coeff i ≠ 0 := by rw [hmon i hi]; exact one_ne_zero
    exact ⟨le_antisymm (hdeg i hi) (Polynomial.le_natDegree_of_ne_zero hc),
      fun h0 ↦ by simp [h0] at hc⟩
  rw [← hankelMatrix_shiftedMomentFunctional_eq]
  exact coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_eq_diagonal ⟨hdeg_eq, horth⟩

/-- Determinant factorization for `shiftedHankelDet G s n` from an orthogonal prefix `(P i)`
with `(P i).natDegree ≤ i` and `(P i).coeff i = 1`. -/
theorem shiftedHankelDet_eq_prod_of_orthogonal (G : R⟦X⟧) (s n : ℕ) {P : ℕ → R[X]}
    (hdeg : ∀ i < n, (P i).natDegree ≤ i) (hmon : ∀ i < n, (P i).coeff i = 1)
    (horth : ∀ i < n, ∀ j < n, i ≠ j → shiftedMomentFunctional G s (P i * P j) = 0) :
    shiftedHankelDet G s n = ∏ i : Fin n, shiftedMomentFunctional G s (P i ^ 2) := by
  nontriviality R
  have hdeg_eq : ∀ i < n, (P i).natDegree = i ∧ P i ≠ 0 := fun i hi ↦ by
    have hc : (P i).coeff i ≠ 0 := by rw [hmon i hi]; exact one_ne_zero
    exact ⟨le_antisymm (hdeg i hi) (Polynomial.le_natDegree_of_ne_zero hc),
      fun h0 ↦ by simp [h0] at hc⟩
  have hlead : ∀ i : Fin n, (P i).leadingCoeff = 1 := fun i ↦ by
    rw [Polynomial.leadingCoeff, (hdeg_eq i i.isLt).1, hmon i i.isLt]
  have hprod := PaperLib.Polynomial.prod_leadingCoeff_sq_mul_det_hankelMatrix
    (L := shiftedMomentFunctional G s) (P := P) (n := n) ⟨hdeg_eq, horth⟩
  rw [det_hankelMatrix_shiftedMomentFunctional] at hprod
  simpa [hlead] using hprod

end HankelMatrixAndMoment

section HeilermannFlajolet

variable {R : Type*} [CommRing R]

/-- Reciprocal polynomial `P̃_i(Y) = Y^i N_{2i - 1}(Y⁻¹)` attached to odd denominator continuants
of `stieltjesFraction c`. -/
noncomputable def sFracOrthogOdd (c : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | k + 1 => Polynomial.recipPoly (k + 1) (sFracNum (fun j ↦ c (j + 1)) (2 * k + 1))

/-- Base case `i = 0` of `PowerSeries.sFracOrthogOdd`. -/
@[simp, grind =]
theorem sFracOrthogOdd_zero (c : ℕ → R) : sFracOrthogOdd c 0 = 1 := by rfl

/-- Step case `i = k + 1` of `PowerSeries.sFracOrthogOdd`. -/
@[simp, grind =]
theorem sFracOrthogOdd_succ (c : ℕ → R) (k : ℕ) :
    sFracOrthogOdd c (k + 1) =
      Polynomial.recipPoly (k + 1) (sFracNum (fun j ↦ c (j + 1)) (2 * k + 1)) := by rfl

/-- Reciprocal polynomial `Q̃_i(Y) = Y^i N_{2i}(Y⁻¹)` attached to even denominator continuants
of `stieltjesFraction c`. -/
noncomputable def sFracOrthogEven (c : ℕ → R) (i : ℕ) : R[X] :=
  Polynomial.recipPoly i (sFracNum (fun j ↦ c (j + 1)) (2 * i))

/-- Definitional expansion of `PowerSeries.sFracOrthogEven`. -/
theorem sFracOrthogEven_def (c : ℕ → R) (i : ℕ) :
    sFracOrthogEven c i = Polynomial.recipPoly i (sFracNum (fun j ↦ c (j + 1)) (2 * i)) := by rfl

private lemma natDegree_sFracOrthogOdd_le (c : ℕ → R) (i : ℕ) :
    (sFracOrthogOdd c i).natDegree ≤ i := by
  cases i with
  | zero => simp
  | succ _ => exact Polynomial.natDegree_recipPoly_le _ _

private lemma coeff_self_sFracOrthogOdd (c : ℕ → R) (i : ℕ) :
    (sFracOrthogOdd c i).coeff i = 1 := by
  cases i with
  | zero => simp
  | succ _ => rw [sFracOrthogOdd_succ, Polynomial.coeff_self_recipPoly, coeff_zero_sFracNum]

private lemma natDegree_sFracOrthogEven_le (c : ℕ → R) (i : ℕ) :
    (sFracOrthogEven c i).natDegree ≤ i :=
  Polynomial.natDegree_recipPoly_le _ _

private lemma coeff_self_sFracOrthogEven (c : ℕ → R) (i : ℕ) :
    (sFracOrthogEven c i).coeff i = 1 := by
  rw [sFracOrthogEven_def, Polynomial.coeff_self_recipPoly, coeff_zero_sFracNum]

private lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ k ∈ s, f k : R[X]) : R⟦X⟧) = ∑ k ∈ s, (f k : R⟦X⟧) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := R)) f s

private lemma coe_ps_sum {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    ((∑ k ∈ s, f k : R⟦X⟧) : LaurentSeries R) = ∑ k ∈ s, (f k : LaurentSeries R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PowerSeries.coe_add, ih]

private lemma laurent_coeff_single_neg_poly_eq_zero {p : R[X]} {i : ℕ} (hp : p.natDegree < i)
    (m : ℕ) :
    (HahnSeries.single (-(i : ℤ)) (1 : R) * ((p : R⟦X⟧) : LaurentSeries R)).coeff (m : ℤ) = 0 := by
  classical
  have hp_sum : p = ∑ k ∈ Finset.range i, Polynomial.C (p.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' p hp
  conv_lhs => rw [hp_sum]
  rw [coe_poly_sum, coe_ps_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k < i := Finset.mem_range.mp hk
  have hXp : ((X ^ k : R⟦X⟧) : LaurentSeries R) = HahnSeries.single (k : ℤ) (1 : R) := by
    rw [coe_pow, coe_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, coe_mul, coe_C,
    hXp, ← mul_assoc,
    mul_comm (HahnSeries.single (-(i : ℤ)) (1 : R)) (HahnSeries.C (p.coeff k)), mul_assoc,
    HahnSeries.single_mul_single, one_mul, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.coeff_single, ite_eq_right (by omega)]

private lemma laurent_mul_sFracOrthogOdd_coeff (c : ℕ → R) (i m : ℕ) (hm : m ≤ i) :
    ((stieltjesFraction c : LaurentSeries R) *
        PaperLib.Polynomial.evalAtInf (sFracOrthogOdd c i)).coeff (m : ℤ) =
      if m = i then c 0 * ∏ k ∈ Finset.range (2 * i), c (k + 1) else 0 := by
  let d : ℕ → R := fun j ↦ c (j + 1)
  cases i with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    rw [sFracOrthogOdd_zero, map_one, mul_one, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_zero_stieltjesFraction]
    simp
  | succ k =>
    have hdegN : (sFracNum d (2 * k + 1)).natDegree ≤ k + 1 :=
      (natDegree_sFracNum_le d (2 * k + 1)).trans (by omega)
    have hdegD : (sFracDen d (2 * k + 1)).natDegree < k + 1 :=
      (natDegree_sFracDen_le d (2 * k + 1)).trans_lt (by omega)
    let E : R⟦X⟧ := stieltjesUnit d * (sFracNum d (2 * k + 1) : R⟦X⟧) -
      (sFracDen d (2 * k + 1) : R⟦X⟧)
    have hdecomp : (stieltjesFraction c : LaurentSeries R) *
          PaperLib.Polynomial.evalAtInf (sFracOrthogOdd c (k + 1)) =
        HahnSeries.C (c 0) * (E : LaurentSeries R) * HahnSeries.single (-((k + 1 : ℕ) : ℤ)) 1 +
          HahnSeries.C (c 0) * (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : R) *
            ((sFracDen d (2 * k + 1) : R⟦X⟧) : LaurentSeries R)) := by
      have heval := Polynomial.evalAtInf_recipPoly_eq hdegN
      rw [sFracOrthogOdd_succ, heval, stieltjesFraction_def, coe_mul, coe_C]
      have hE : (stieltjesUnit d : LaurentSeries R) *
            ((sFracNum d (2 * k + 1) : R⟦X⟧) : LaurentSeries R) =
          (E : LaurentSeries R) + ((sFracDen d (2 * k + 1) : R⟦X⟧) : LaurentSeries R) := by
        dsimp only [E]
        rw [coe_sub, coe_mul, sub_add_cancel]
      calc
        HahnSeries.C (c 0) * (stieltjesUnit d : LaurentSeries R) *
              (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : R) *
                ((sFracNum d (2 * k + 1) : R⟦X⟧) : LaurentSeries R))
          = HahnSeries.C (c 0) * (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : R) *
              ((stieltjesUnit d : LaurentSeries R) *
                ((sFracNum d (2 * k + 1) : R⟦X⟧) : LaurentSeries R))) := by ring
        _ = HahnSeries.C (c 0) * (HahnSeries.single (-((k + 1 : ℕ) : ℤ)) (1 : R) *
              ((E : LaurentSeries R) + ((sFracDen d (2 * k + 1) : R⟦X⟧) : LaurentSeries R))) := by
              rw [hE]
        _ = _ := by ring
    rw [hdecomp, HahnSeries.coeff_add, mul_assoc (HahnSeries.C (c 0)), HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, laurent_coeff_single_neg_poly_eq_zero hdegD m, mul_zero, add_zero,
      laurent_coeff_mul_single_neg, HahnSeries.ofPowerSeries_apply_coeff]
    by_cases hmk : m = k + 1
    · subst hmk
      rw [ite_eq_left rfl, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega,
        coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen,
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    · rw [ite_eq_right hmk, coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero d (by omega),
        mul_zero]

private lemma laurent_mul_sFracOrthogEven_coeff (c : ℕ → R) (i m : ℕ) (hm : m ≤ i) :
    ((stieltjesFraction c : LaurentSeries R) *
        PaperLib.Polynomial.evalAtInf (sFracOrthogEven c i)).coeff ((1 + m : ℕ) : ℤ) =
      if m = i then c 0 * ∏ k ∈ Finset.range (2 * i + 1), c (k + 1) else 0 := by
  let d : ℕ → R := fun j ↦ c (j + 1)
  have hdegN : (sFracNum d (2 * i)).natDegree ≤ i :=
    (natDegree_sFracNum_le d (2 * i)).trans (by omega)
  have hdegD : (sFracDen d (2 * i)).natDegree < i + 1 :=
    (natDegree_sFracDen_le d (2 * i)).trans_lt (by omega)
  let E : R⟦X⟧ := stieltjesUnit d * (sFracNum d (2 * i) : R⟦X⟧) - (sFracDen d (2 * i) : R⟦X⟧)
  have hdecomp : (stieltjesFraction c : LaurentSeries R) *
        PaperLib.Polynomial.evalAtInf (sFracOrthogEven c i) =
      HahnSeries.C (c 0) * (E : LaurentSeries R) * HahnSeries.single (-(i : ℤ)) 1 +
        HahnSeries.C (c 0) * (HahnSeries.single (-(i : ℤ)) (1 : R) *
          ((sFracDen d (2 * i) : R⟦X⟧) : LaurentSeries R)) := by
    have heval := Polynomial.evalAtInf_recipPoly_eq hdegN
    rw [sFracOrthogEven_def, heval, stieltjesFraction_def, coe_mul, coe_C]
    have hE : (stieltjesUnit d : LaurentSeries R) *
          ((sFracNum d (2 * i) : R⟦X⟧) : LaurentSeries R) =
        (E : LaurentSeries R) + ((sFracDen d (2 * i) : R⟦X⟧) : LaurentSeries R) := by
      dsimp only [E]
      rw [coe_sub, coe_mul, sub_add_cancel]
    calc
      HahnSeries.C (c 0) * (stieltjesUnit d : LaurentSeries R) *
            (HahnSeries.single (-(i : ℤ)) (1 : R) *
              ((sFracNum d (2 * i) : R⟦X⟧) : LaurentSeries R))
        = HahnSeries.C (c 0) * (HahnSeries.single (-(i : ℤ)) (1 : R) *
            ((stieltjesUnit d : LaurentSeries R) *
              ((sFracNum d (2 * i) : R⟦X⟧) : LaurentSeries R))) := by ring
      _ = HahnSeries.C (c 0) * (HahnSeries.single (-(i : ℤ)) (1 : R) *
            ((E : LaurentSeries R) + ((sFracDen d (2 * i) : R⟦X⟧) : LaurentSeries R))) := by
            rw [hE]
      _ = _ := by ring
  rw [hdecomp, HahnSeries.coeff_add, mul_assoc (HahnSeries.C (c 0)), HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    smul_eq_mul]
  have hD0 : (HahnSeries.single (-(i : ℤ)) (1 : R) *
      ((sFracDen d (2 * i) : R⟦X⟧) : LaurentSeries R)).coeff ((1 + m : ℕ) : ℤ) = 0 := by
    have hss : HahnSeries.single (-(i : ℤ)) (1 : R) =
        HahnSeries.single (-((i + 1 : ℕ) : ℤ)) (1 : R) * HahnSeries.single (1 : ℤ) 1 := by
      rw [HahnSeries.single_mul_single, one_mul,
        show -(i : ℤ) = -((i + 1 : ℕ) : ℤ) + 1 by omega]
    have hcm := HahnSeries.coeff_mul_single_add
      (x := HahnSeries.single (-((i + 1 : ℕ) : ℤ)) (1 : R) *
        ((sFracDen d (2 * i) : R⟦X⟧) : LaurentSeries R))
      (r := (1 : R)) (a := (m : ℤ)) (b := (1 : ℤ))
    rw [hss, mul_assoc _ (HahnSeries.single (1 : ℤ) 1), mul_comm (HahnSeries.single (1 : ℤ) 1),
      ← mul_assoc, show ((1 + m : ℕ) : ℤ) = (m : ℤ) + 1 by omega, hcm, mul_one]
    exact laurent_coeff_single_neg_poly_eq_zero hdegD m
  rw [hD0, mul_zero, add_zero, laurent_coeff_mul_single_neg, HahnSeries.ofPowerSeries_apply_coeff]
  by_cases hmi : m = i
  · rw [hmi, ite_eq_left rfl, show i + (1 + i) = 2 * i + 1 by omega,
      coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen]
  · rw [ite_eq_right hmi, coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero d (by omega),
      mul_zero]

/-- **Heilermann--Wall--Flajolet--Krattenthaler consecutive-product formula (ordinary Hankel)**:
`h_{n, 0}(G(c)) = ∏ r ∈ range n, ∏ k ∈ range (2 * r + 1), c k`. -/
theorem shiftedHankelDet_stieltjesFraction_zero_prod (c : ℕ → R) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction c) 0 n =
      ∏ r ∈ Finset.range n, ∏ k ∈ Finset.range (2 * r + 1), c k := by
  have horth : ∀ i < n, ∀ j < n, i ≠ j →
      shiftedMomentFunctional (stieltjesFraction c) 0
        (sFracOrthogOdd c i * sFracOrthogOdd c j) = 0 := fun i _ j _ hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [mul_comm]
      exact shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (stieltjesFraction c) 0
        (fun m hm ↦ by
          simpa using (laurent_mul_sFracOrthogOdd_coeff c j m hm.le).trans (ite_eq_right hm.ne))
        (Polynomial.degree_le_natDegree.trans_lt
          (Nat.cast_lt.mpr ((natDegree_sFracOrthogOdd_le c i).trans_lt hlt)))
    · exact shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (stieltjesFraction c) 0
        (fun m hm ↦ by
          simpa using (laurent_mul_sFracOrthogOdd_coeff c i m hm.le).trans (ite_eq_right hm.ne))
        (Polynomial.degree_le_natDegree.trans_lt
          (Nat.cast_lt.mpr ((natDegree_sFracOrthogOdd_le c j).trans_lt hgt)))
  rw [shiftedHankelDet_eq_prod_of_orthogonal (stieltjesFraction c) 0 n
    (fun i _ ↦ natDegree_sFracOrthogOdd_le c i) (fun i _ ↦ coeff_self_sFracOrthogOdd c i) horth,
    Fin.prod_univ_eq_prod_range (fun r ↦
      shiftedMomentFunctional (stieltjesFraction c) 0 (sFracOrthogOdd c r ^ 2)) n]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [sq, shiftedMomentFunctional_mul_eq_coeff_mul_coeff (stieltjesFraction c) 0
    (fun m hm ↦ by
      simpa using (laurent_mul_sFracOrthogOdd_coeff c r m hm.le).trans (ite_eq_right hm.ne))
    (natDegree_sFracOrthogOdd_le c r),
    coeff_self_sFracOrthogOdd, one_mul, zero_add,
    laurent_mul_sFracOrthogOdd_coeff c r r le_rfl, ite_eq_left rfl, Finset.prod_range_succ',
    mul_comm (c 0)]

/-- **Heilermann--Wall--Flajolet--Krattenthaler consecutive-product formula (1-shifted Hankel)**:
`h_{n, 1}(G(c)) = ∏ r ∈ range n, ∏ k ∈ range (2 * r + 2), c k`. -/
theorem shiftedHankelDet_stieltjesFraction_one_prod (c : ℕ → R) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction c) 1 n =
      ∏ r ∈ Finset.range n, ∏ k ∈ Finset.range (2 * r + 2), c k := by
  have horth : ∀ i < n, ∀ j < n, i ≠ j →
      shiftedMomentFunctional (stieltjesFraction c) 1
        (sFracOrthogEven c i * sFracOrthogEven c j) = 0 := fun i _ j _ hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [mul_comm]
      exact shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (stieltjesFraction c) 1
        (fun m hm ↦ by
          rw [laurent_mul_sFracOrthogEven_coeff c j m hm.le, ite_eq_right hm.ne])
        (Polynomial.degree_le_natDegree.trans_lt
          (Nat.cast_lt.mpr ((natDegree_sFracOrthogEven_le c i).trans_lt hlt)))
    · exact shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (stieltjesFraction c) 1
        (fun m hm ↦ by
          rw [laurent_mul_sFracOrthogEven_coeff c i m hm.le, ite_eq_right hm.ne])
        (Polynomial.degree_le_natDegree.trans_lt
          (Nat.cast_lt.mpr ((natDegree_sFracOrthogEven_le c j).trans_lt hgt)))
  rw [shiftedHankelDet_eq_prod_of_orthogonal (stieltjesFraction c) 1 n
    (fun i _ ↦ natDegree_sFracOrthogEven_le c i) (fun i _ ↦ coeff_self_sFracOrthogEven c i)
    horth, Fin.prod_univ_eq_prod_range (fun r ↦
      shiftedMomentFunctional (stieltjesFraction c) 1 (sFracOrthogEven c r ^ 2)) n]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [sq, shiftedMomentFunctional_mul_eq_coeff_mul_coeff (stieltjesFraction c) 1
    (fun m hm ↦ by rw [laurent_mul_sFracOrthogEven_coeff c r m hm.le, ite_eq_right hm.ne])
    (natDegree_sFracOrthogEven_le c r),
    coeff_self_sFracOrthogEven, one_mul, laurent_mul_sFracOrthogEven_coeff c r r le_rfl,
    ite_eq_left rfl]
  conv_rhs => rw [Finset.prod_range_succ']
  rw [mul_comm (c 0)]

private lemma prod_Ico_pair_even (c : ℕ → R) (k : ℕ) :
    c 0 * ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j - 1) * c (2 * j)) =
      ∏ m ∈ Finset.range (2 * k + 1), c m := by
  induction k with
  | zero => simp
  | succ t iht =>
    have ht_not : t + 1 ∉ Finset.Ico 1 (t + 1) := by simp
    have hIco : Finset.Ico 1 (t + 2) = insert (t + 1) (Finset.Ico 1 (t + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.prod_insert ht_not, show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
      show 2 * (t + 1) = 2 * t + 2 by omega]
    calc
      c 0 * (c (2 * t + 1) * c (2 * t + 2) *
            ∏ j ∈ Finset.Ico 1 (t + 1), c (2 * j - 1) * c (2 * j))
        = (c 0 * ∏ j ∈ Finset.Ico 1 (t + 1), c (2 * j - 1) * c (2 * j)) *
            c (2 * t + 1) * c (2 * t + 2) := by ring
      _ = (∏ m ∈ Finset.range (2 * t + 1), c m) * c (2 * t + 1) * c (2 * t + 2) := by rw [iht]
      _ = ∏ m ∈ Finset.range (2 * (t + 1) + 1), c m := by
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega]
        conv_rhs => rw [Finset.prod_range_succ, Finset.prod_range_succ]

private lemma prod_Ico_pair_odd (c : ℕ → R) (k : ℕ) :
    (c 0 * c 1) * ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j) * c (2 * j + 1)) =
      ∏ m ∈ Finset.range (2 * k + 2), c m := by
  induction k with
  | zero => simp [Finset.prod_range_succ]
  | succ t iht =>
    have ht_not : t + 1 ∉ Finset.Ico 1 (t + 1) := by simp
    have hIco : Finset.Ico 1 (t + 2) = insert (t + 1) (Finset.Ico 1 (t + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.prod_insert ht_not, show 2 * (t + 1) = 2 * t + 2 by omega]
    calc
      c 0 * c 1 * (c (2 * t + 2) * c (2 * t + 2 + 1) *
            ∏ j ∈ Finset.Ico 1 (t + 1), c (2 * j) * c (2 * j + 1))
        = ((c 0 * c 1) * ∏ j ∈ Finset.Ico 1 (t + 1), c (2 * j) * c (2 * j + 1)) *
            c (2 * t + 2) * c (2 * t + 3) := by ring
      _ = (∏ m ∈ Finset.range (2 * t + 2), c m) * c (2 * t + 2) * c (2 * t + 3) := by rw [iht]
      _ = ∏ m ∈ Finset.range (2 * (t + 1) + 2), c m := by
        rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 1 + 1 by omega]
        conv_rhs => rw [Finset.prod_range_succ, Finset.prod_range_succ]

/-- **Heilermann--Wall--Flajolet--Krattenthaler Hankel product formula (ordinary Hankel)**:
`h_{n, 0}(G(c)) = c 0 ^ n * ∏ j ∈ Ico 1 n, (c (2 * j - 1) * c (2 * j)) ^ (n - j)`. -/
theorem shiftedHankelDet_stieltjesFraction_zero (c : ℕ → R) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction c) 0 n =
      c 0 ^ n * ∏ j ∈ Finset.Ico 1 n, (c (2 * j - 1) * c (2 * j)) ^ (n - j) := by
  rw [shiftedHankelDet_stieltjesFraction_zero_prod]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← prod_Ico_pair_even c m]
    cases m with
    | zero => simp
    | succ k =>
      have hk_not : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
      have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hpow : ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j - 1) * c (2 * j)) ^ (k + 1 + 1 - j) =
          (∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j - 1) * c (2 * j)) ^ (k + 1 - j)) *
            ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j - 1) * c (2 * j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' := (Finset.mem_Ico.mp hj).2
        rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, pow_succ]
      rw [hIco, Finset.prod_insert hk_not, Finset.prod_insert hk_not,
        show k + 1 + 1 - (k + 1) = 1 by omega, pow_one, hpow, pow_succ]
      ring

/-- **Heilermann--Wall--Flajolet--Krattenthaler Hankel product formula (1-shifted Hankel)**:
`h_{n, 1}(G(c)) = (c 0 * c 1) ^ n * ∏ j ∈ Ico 1 n, (c (2 * j) * c (2 * j + 1)) ^ (n - j)`. -/
theorem shiftedHankelDet_stieltjesFraction_one (c : ℕ → R) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction c) 1 n =
      (c 0 * c 1) ^ n * ∏ j ∈ Finset.Ico 1 n, (c (2 * j) * c (2 * j + 1)) ^ (n - j) := by
  rw [shiftedHankelDet_stieltjesFraction_one_prod]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← prod_Ico_pair_odd c m]
    cases m with
    | zero => simp
    | succ k =>
      have hk_not : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
      have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hpow : ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j) * c (2 * j + 1)) ^ (k + 1 + 1 - j) =
          (∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j) * c (2 * j + 1)) ^ (k + 1 - j)) *
            ∏ j ∈ Finset.Ico 1 (k + 1), (c (2 * j) * c (2 * j + 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' := (Finset.mem_Ico.mp hj).2
        rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, pow_succ]
      rw [hIco, Finset.prod_insert hk_not, Finset.prod_insert hk_not,
        show k + 1 + 1 - (k + 1) = 1 by omega, pow_one, hpow, pow_succ]
      ring

end HeilermannFlajolet

section Witnesses

/-- Catalan witness over `ℤ`: `h_{n, 0}(stieltjesFraction (fun _ ↦ 1)) = 1` for all `n`. -/
theorem shiftedHankelDet_stieltjesFraction_const_one_zero (n : ℕ) :
    shiftedHankelDet (stieltjesFraction (fun _ : ℕ ↦ (1 : ℤ))) 0 n = 1 := by
  rw [shiftedHankelDet_stieltjesFraction_zero]
  simp

/-- Catalan witness over `ℤ`: `h_{n, 1}(stieltjesFraction (fun _ ↦ 1)) = 1` for all `n`. -/
theorem shiftedHankelDet_stieltjesFraction_const_one_one (n : ℕ) :
    shiftedHankelDet (stieltjesFraction (fun _ : ℕ ↦ (1 : ℤ))) 1 n = 1 := by
  rw [shiftedHankelDet_stieltjesFraction_one]
  simp

/-- Vanishing-coefficient singularity (ordinary Hankel): if `c m = 0`, then
`h_{n, 0}(stieltjesFraction c) = 0` for all `(m + 1) / 2 + 1 ≤ n`. -/
theorem shiftedHankelDet_stieltjesFraction_zero_coeff_zero {R : Type*} [CommRing R] {c : ℕ → R}
    {m n : ℕ} (hcm : c m = 0) (hn : (m + 1) / 2 + 1 ≤ n) :
    shiftedHankelDet (stieltjesFraction c) 0 n = 0 := by
  rw [shiftedHankelDet_stieltjesFraction_zero_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - 1 < n)) ?_
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < 2 * (n - 1) + 1)) hcm

/-- Vanishing-coefficient singularity (1-shifted Hankel): if `c m = 0`, then
`h_{n, 1}(stieltjesFraction c) = 0` for all `m / 2 + 1 ≤ n`. -/
theorem shiftedHankelDet_stieltjesFraction_zero_coeff_one {R : Type*} [CommRing R] {c : ℕ → R}
    {m n : ℕ} (hcm : c m = 0) (hn : m / 2 + 1 ≤ n) :
    shiftedHankelDet (stieltjesFraction c) 1 n = 0 := by
  rw [shiftedHankelDet_stieltjesFraction_one_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - 1 < n)) ?_
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < 2 * (n - 1) + 2)) hcm

/-- Sharpness witness over `ℤ` for paired reconstruction: when `c 0 = c 1 = 1` and `c 2 = 0`,
`h_{2, 0}(stieltjesFraction c) = 0`. -/
theorem shiftedHankelDet_stieltjesFraction_two_zero_witness :
    shiftedHankelDet (stieltjesFraction (fun k : ℕ ↦ if k < 2 then (1 : ℤ) else 0)) 0 2 = 0 :=
  shiftedHankelDet_stieltjesFraction_zero_coeff_zero (m := 2) (n := 2) (by decide) (by omega)

end Witnesses

end PowerSeries
