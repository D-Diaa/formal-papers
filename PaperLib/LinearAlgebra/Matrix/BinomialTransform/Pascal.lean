module

public import PaperLib.Analysis.SignRegularity.Basic

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Pascal's Triangle Matrix, Columns, and Polynomial Evaluation Subspaces

Reusable algebraic theory of the lower-unitriangular `n × n` Pascal matrix `B(n)`
(`Matrix.pascalMatrix`), its alternating-sign inverse `B(n)⁻¹` (`Matrix.pascalMatrixInv`), Pascal
columns `v(d)` (`Matrix.binomialCol`), polynomial evaluation submodules `V_e`
(`Matrix.polyEvalSubspace`), and the explicit conjugation formula for the exchange matrix `J(n)`
by `B(n)`.

## Main declarations

* `Matrix.pascalMatrix`, `Matrix.pascalMatrixInv`, `Matrix.pascalMatrixUnit`: lower-unitriangular
  Pascal matrix, explicit inverse, and unit witness over any ring `R`.
* `Matrix.pascalMatrix_isLowerTriangular`, `Matrix.pascalMatrix_diag`, `Matrix.pascalMatrix_det`,
  `Matrix.pascalMatrix_submatrix_castLE`, `Matrix.pascalMatrix_mul_pascalMatrixInv`,
  `Matrix.pascalMatrixInv_mul_pascalMatrix`, `Matrix.pascalMatrix_isUnit`.
* `Matrix.binomialCol`, `Matrix.pascalMatrix_col`, `Matrix.pascalMatrix_mulVec_single`,
  `Matrix.basisBinomialCol`, `Matrix.linearIndependent_binomialCol`: Pascal columns as an
  `R`-basis of `Fin n → R`.
* `Matrix.polyEvalSubspace`, `Matrix.polyEvalSubspace_mono`, `Matrix.polyEvalSubspace_zero`,
  `Matrix.span_binomialCol_eq_polyEvalSubspace`,
  `Matrix.span_range_binomialCol_eq_polyEvalSubspace`: identification of `V_e` with the span of
  the first `e` Pascal columns in characteristic zero.
* `Matrix.pascalMatrixInv_mul_exchangeMatrix_mul_pascalMatrix`,
  `Matrix.exchangeMatrix_mulVec_binomialCol_mem_span`,
  `Matrix.exchangeMatrix_mulVec_binomialCol_mem`: explicit entry formula for `B(n)⁻¹ * J(n) * B(n)`
  and filtration stability of `J(n)` on Pascal columns.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Matrix

/-! ### 1. Pascal's triangle matrix and its inverse -/

section PascalMatrix

/-- The `n × n` lower-triangular Pascal's triangle matrix `B(n)` over `R`. -/
def pascalMatrix (n : ℕ) (R : Type*) [NatCast R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun x y ↦ (x.1.choose y.1 : R)

/-- Definitional unfolding of `Matrix.pascalMatrix`. -/
theorem pascalMatrix_def (n : ℕ) (R : Type*) [NatCast R] :
    pascalMatrix n R = Matrix.of fun x y ↦ (x.1.choose y.1 : R) := rfl

@[simp, grind =] theorem pascalMatrix_apply (n : ℕ) (R : Type*) [NatCast R] (x y : Fin n) :
    pascalMatrix n R x y = (x.1.choose y.1 : R) := rfl

/-- `Matrix.pascalMatrix n R` is lower-triangular. -/
theorem pascalMatrix_isLowerTriangular (n : ℕ) (R : Type*) [AddMonoidWithOne R] :
    (pascalMatrix n R).IsLowerTriangular := fun _ _ hxy ↦ by
  simp [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hxy))]

/-- Every diagonal entry of `Matrix.pascalMatrix n R` equals `1`. -/
theorem pascalMatrix_diag (n : ℕ) (R : Type*) [AddMonoidWithOne R] (x : Fin n) :
    pascalMatrix n R x x = 1 := by simp

/-- The determinant of `Matrix.pascalMatrix n R` is `1`. -/
theorem pascalMatrix_det (n : ℕ) (R : Type*) [CommRing R] : (pascalMatrix n R).det = 1 := by
  rw [det_of_isLowerTriangular _ (pascalMatrix_isLowerTriangular n R)]
  exact Finset.prod_eq_one fun x _ ↦ pascalMatrix_diag n R x

/-- Any leading principal `m × m` submatrix of `Matrix.pascalMatrix n R` is
`Matrix.pascalMatrix m R`. -/
theorem pascalMatrix_submatrix_castLE {m n : ℕ} (hm : m ≤ n) (R : Type*) [NatCast R] :
    (pascalMatrix n R).submatrix (Fin.castLE hm) (Fin.castLE hm) = pascalMatrix m R := rfl

/-- The alternating-sign inverse `B(n)⁻¹` of Pascal's triangle matrix over `R`. -/
def pascalMatrixInv (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun x y ↦ (-1 : R) ^ (x.1 + y.1) * (x.1.choose y.1 : R)

/-- Definitional unfolding of `Matrix.pascalMatrixInv`. -/
theorem pascalMatrixInv_def (n : ℕ) (R : Type*) [Ring R] :
    pascalMatrixInv n R =
      Matrix.of fun x y ↦ (-1 : R) ^ (x.1 + y.1) * (x.1.choose y.1 : R) := rfl

@[simp, grind =] theorem pascalMatrixInv_apply (n : ℕ) (R : Type*) [Ring R] (x y : Fin n) :
    pascalMatrixInv n R x y = (-1 : R) ^ (x.1 + y.1) * (x.1.choose y.1 : R) := rfl

/-- `Matrix.pascalMatrixInv n R` is lower-triangular. -/
theorem pascalMatrixInv_isLowerTriangular (n : ℕ) (R : Type*) [Ring R] :
    (pascalMatrixInv n R).IsLowerTriangular := fun _ _ hxy ↦ by
  simp [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hxy))]

/-- Every diagonal entry of `Matrix.pascalMatrixInv n R` equals `1`. -/
theorem pascalMatrixInv_diag (n : ℕ) (R : Type*) [Ring R] (x : Fin n) :
    pascalMatrixInv n R x x = 1 := by simp [← two_mul, pow_mul]

/-- Any leading principal `m × m` submatrix of `Matrix.pascalMatrixInv n R` is
`Matrix.pascalMatrixInv m R`. -/
theorem pascalMatrixInv_submatrix_castLE {m n : ℕ} (hm : m ≤ n) (R : Type*) [Ring R] :
    (pascalMatrixInv n R).submatrix (Fin.castLE hm) (Fin.castLE hm) = pascalMatrixInv m R := rfl

private lemma choose_mul_choose_sum {n : ℕ} {R : Type*} [CommRing R]
    (x y : Fin n) (f : ℕ → R) :
    ∑ w : Fin n, (x.1.choose w.1 : R) * (w.1.choose y.1 : R) * f w.1 =
      (x.1.choose y.1 : R) * ∑ e ∈ Finset.range (x.1 - y.1 + 1),
        ((x.1 - y.1).choose e : R) * (if y.1 + e < n then f (y.1 + e) else 0) := by
  have hxlt : x.1 < n := x.2
  by_cases hyx : y.1 ≤ x.1
  · have hsum : (∑ w : Fin n, (x.1.choose w.1 : R) * (w.1.choose y.1 : R) * f w.1) =
        ∑ w ∈ Finset.Icc y.1 x.1, (x.1.choose w : R) * (w.choose y.1 : R) * f w := by
      rw [Fin.sum_univ_eq_sum_range (fun w ↦ (x.1.choose w : R) * (w.choose y.1 : R) * f w) n]
      symm
      refine Finset.sum_subset (fun w hw ↦ Finset.mem_range.mpr (by
        rw [Finset.mem_Icc] at hw; omega)) (fun w _ hw ↦ ?_)
      rw [Finset.mem_Icc, not_and_or, not_le] at hw
      rcases hw with hwy | hxw
      · simp [Nat.choose_eq_zero_of_lt hwy]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hxw)]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_bij (fun w _ ↦ w - y.1)
      (fun w hw ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hw; omega))
      (fun w₁ hw₁ w₂ hw₂ h ↦ by rw [Finset.mem_Icc] at hw₁ hw₂; omega)
      (fun e he ↦ ⟨y.1 + e, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at he; omega), by omega⟩)
      (fun w hw ↦ ?_)
    rw [Finset.mem_Icc] at hw
    have hwn : w < n := by omega
    have hcm := congrArg (Nat.cast (R := R)) (Nat.choose_mul hw.1 (n := x.1))
    push_cast at hcm
    simp only [Nat.add_sub_cancel' hw.1, hwn, ↓reduceIte, hcm, mul_assoc]
  · have hxy : x.1 < y.1 := Nat.lt_of_not_ge hyx
    rw [Nat.choose_eq_zero_of_lt hxy, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rcases lt_or_ge w.1 y.1 with hwy | hyw
    · simp [Nat.choose_eq_zero_of_lt hwy]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hxy hyw)]

private lemma alt_choose_sum_zero {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (hyx : y.1 ≤ x.1) :
    ∑ e ∈ Finset.range (x.1 - y.1 + 1), ((x.1 - y.1).choose e : ℤ) *
      (if y.1 + e < n then (-1 : ℤ) ^ e else 0) = 0 := by
  calc _ = ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : ℤ) ^ e * ((x.1 - y.1).choose e : ℤ) :=
        Finset.sum_congr rfl fun e he ↦ by
          have := Finset.mem_range.mp he; have := x.2
          simp only [show y.1 + e < n by omega, ↓reduceIte, mul_comm]
    _ = 0 := Int.alternating_sum_range_choose_of_ne (fun h ↦ hxy (Fin.ext (by omega)))

private lemma pascalMatrix_mul_pascalMatrixInv_int (n : ℕ) :
    pascalMatrix n ℤ * pascalMatrixInv n ℤ = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : (∑ w : Fin n, pascalMatrix n ℤ x w * pascalMatrixInv n ℤ w y) =
      ∑ w : Fin n, (x.1.choose w.1 : ℤ) * (w.1.choose y.1 : ℤ) * (-1 : ℤ) ^ (w.1 + y.1) :=
    Finset.sum_congr rfl fun w _ ↦ by simp only [pascalMatrix_apply, pascalMatrixInv_apply]; ring
  rw [hrew, choose_mul_choose_sum x y (fun w ↦ (-1 : ℤ) ^ (w + y.1))]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hyx : y.1 ≤ x.1
    · have hsum : (∑ e ∈ Finset.range (x.1 - y.1 + 1), ((x.1 - y.1).choose e : ℤ) *
          (if y.1 + e < n then (-1 : ℤ) ^ (y.1 + e + y.1) else 0)) = 0 := by
        calc _ = ∑ e ∈ Finset.range (x.1 - y.1 + 1), ((x.1 - y.1).choose e : ℤ) *
                (if y.1 + e < n then (-1 : ℤ) ^ e else 0) :=
              Finset.sum_congr rfl fun e he ↦ by
                have := Finset.mem_range.mp he; have := x.2
                have hpow : (-1 : ℤ) ^ (y.1 + e + y.1) = (-1 : ℤ) ^ e := by
                  rw [show y.1 + e + y.1 = e + 2 * y.1 by omega, pow_add, pow_mul, neg_one_sq,
                    one_pow, mul_one]
                simp only [show y.1 + e < n by omega, ↓reduceIte, hpow]
          _ = 0 := alt_choose_sum_zero hxy hyx
      rw [hsum, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hyx), hxy]

private lemma pascalMatrixInv_mul_pascalMatrix_int (n : ℕ) :
    pascalMatrixInv n ℤ * pascalMatrix n ℤ = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : (∑ w : Fin n, pascalMatrixInv n ℤ x w * pascalMatrix n ℤ w y) =
      ∑ w : Fin n, (x.1.choose w.1 : ℤ) * (w.1.choose y.1 : ℤ) * (-1 : ℤ) ^ (x.1 + w.1) :=
    Finset.sum_congr rfl fun w _ ↦ by simp only [pascalMatrixInv_apply, pascalMatrix_apply]; ring
  rw [hrew, choose_mul_choose_sum x y (fun w ↦ (-1 : ℤ) ^ (x.1 + w))]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hyx : y.1 ≤ x.1
    · have hsum : (∑ e ∈ Finset.range (x.1 - y.1 + 1), ((x.1 - y.1).choose e : ℤ) *
          (if y.1 + e < n then (-1 : ℤ) ^ (x.1 + (y.1 + e)) else 0)) = 0 := by
        calc _ = (-1 : ℤ) ^ (x.1 + y.1) * ∑ e ∈ Finset.range (x.1 - y.1 + 1),
                ((x.1 - y.1).choose e : ℤ) * (if y.1 + e < n then (-1 : ℤ) ^ e else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e he ↦ ?_
              have := Finset.mem_range.mp he; have := x.2
              simp only [show y.1 + e < n by omega, ↓reduceIte,
                show x.1 + (y.1 + e) = x.1 + y.1 + e by omega, pow_add]; ring
          _ = 0 := by rw [alt_choose_sum_zero hxy hyx, mul_zero]
      rw [hsum, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hyx), hxy]

private lemma mapMatrix_pascal (n : ℕ) (R : Type*) [Ring R] :
    (Int.castRingHom R).mapMatrix (pascalMatrix n ℤ) = pascalMatrix n R := by ext; simp

private lemma mapMatrix_pascalInv (n : ℕ) (R : Type*) [Ring R] :
    (Int.castRingHom R).mapMatrix (pascalMatrixInv n ℤ) = pascalMatrixInv n R := by ext; simp

private lemma mapMatrix_exchange (n : ℕ) (R : Type*) [Ring R] :
    (Int.castRingHom R).mapMatrix (exchangeMatrix n ℤ) = exchangeMatrix n R := by
  ext; simp [exchangeMatrix_apply]

/-- Right inverse identity `B(n) * B(n)⁻¹ = 1` over any ring `R`. -/
theorem pascalMatrix_mul_pascalMatrixInv (n : ℕ) (R : Type*) [Ring R] :
    pascalMatrix n R * pascalMatrixInv n R = 1 := by
  have h := congrArg (Int.castRingHom R).mapMatrix (pascalMatrix_mul_pascalMatrixInv_int n)
  simpa only [map_mul, map_one, mapMatrix_pascal, mapMatrix_pascalInv] using h

/-- Left inverse identity `B(n)⁻¹ * B(n) = 1` over any ring `R`. -/
theorem pascalMatrixInv_mul_pascalMatrix (n : ℕ) (R : Type*) [Ring R] :
    pascalMatrixInv n R * pascalMatrix n R = 1 := by
  have h := congrArg (Int.castRingHom R).mapMatrix (pascalMatrixInv_mul_pascalMatrix_int n)
  simpa only [map_mul, map_one, mapMatrix_pascal, mapMatrix_pascalInv] using h

/-- Pascal's triangle matrix `B(n)` bundled as a unit in `Matrix (Fin n) (Fin n) R`. -/
def pascalMatrixUnit (n : ℕ) (R : Type*) [Ring R] : (Matrix (Fin n) (Fin n) R)ˣ where
  val := pascalMatrix n R
  inv := pascalMatrixInv n R
  val_inv := pascalMatrix_mul_pascalMatrixInv n R
  inv_val := pascalMatrixInv_mul_pascalMatrix n R

@[simp] theorem coe_pascalMatrixUnit (n : ℕ) (R : Type*) [Ring R] :
    (pascalMatrixUnit n R : Matrix (Fin n) (Fin n) R) = pascalMatrix n R := rfl

@[simp] theorem coe_pascalMatrixUnit_inv (n : ℕ) (R : Type*) [Ring R] :
    (((pascalMatrixUnit n R)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      pascalMatrixInv n R := rfl

/-- `Matrix.pascalMatrix n R` is a unit over any ring `R`. -/
theorem pascalMatrix_isUnit (n : ℕ) (R : Type*) [Ring R] : IsUnit (pascalMatrix n R) :=
  ⟨pascalMatrixUnit n R, rfl⟩

end PascalMatrix

/-! ### 2. Pascal columns, polynomial evaluation subspaces, and conjugation of `J(n)` -/

section BinomialColAndPolyEval

/-- The `d`-th Pascal column vector `v(d)` of length `n` over `R`. -/
def binomialCol (n : ℕ) (R : Type*) [NatCast R] (d : ℕ) : Fin n → R := fun x ↦ (x.1.choose d : R)

/-- Definitional unfolding of `Matrix.binomialCol`. -/
theorem binomialCol_def (n : ℕ) (R : Type*) [NatCast R] (d : ℕ) :
    binomialCol n R d = fun x ↦ (x.1.choose d : R) := rfl

@[simp, grind =] theorem binomialCol_apply (n : ℕ) (R : Type*) [NatCast R] (d : ℕ) (x : Fin n) :
    binomialCol n R d x = (x.1.choose d : R) := rfl

/-- Column `y` of `Matrix.pascalMatrix n R` equals `Matrix.binomialCol n R y.1`. -/
theorem pascalMatrix_col (n : ℕ) (R : Type*) [NatCast R] (y : Fin n) :
    (pascalMatrix n R).col y = binomialCol n R y.1 := rfl

/-- Multiplying `Matrix.pascalMatrix n R` by the `y`-th standard basis vector yields
`Matrix.binomialCol n R y.1`. -/
theorem pascalMatrix_mulVec_single (n : ℕ) (R : Type*) [Semiring R] (y : Fin n) :
    pascalMatrix n R *ᵥ Pi.single y 1 = binomialCol n R y.1 := by
  rw [Matrix.mulVec_single_one, pascalMatrix_col]

/-- The Pascal column vectors `v(0), …, v(n - 1)` form an `R`-basis of `Fin n → R`. -/
noncomputable def basisBinomialCol (n : ℕ) (R : Type*) [Ring R] :
    Module.Basis (Fin n) R (Fin n → R) :=
  (Pi.basisFun R (Fin n)).map
    { toFun := (pascalMatrix n R).mulVec
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _
      map_smul' := fun c v ↦ by
        ext x; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          pascalMatrix_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, (Nat.cast_commute (x.1.choose y.1) c).eq, mul_assoc]
      invFun := (pascalMatrixInv n R).mulVec
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, pascalMatrixInv_mul_pascalMatrix]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, pascalMatrix_mul_pascalMatrixInv] }

@[simp] theorem basisBinomialCol_apply (n : ℕ) (R : Type*) [Ring R] (y : Fin n) :
    basisBinomialCol n R y = binomialCol n R y.1 := by simp [basisBinomialCol]; rfl

/-- Coordinate representation in `Matrix.basisBinomialCol` is left multiplication by
`Matrix.pascalMatrixInv`. -/
theorem basisBinomialCol_repr_apply (n : ℕ) (R : Type*) [Ring R] (v : Fin n → R) (y : Fin n) :
    (basisBinomialCol n R).repr v y = (pascalMatrixInv n R *ᵥ v) y := by simp [basisBinomialCol]

/-- The Pascal columns `v(0), …, v(n - 1)` are linearly independent over any ring `R`. -/
theorem linearIndependent_binomialCol (n : ℕ) (R : Type*) [Ring R] :
    LinearIndependent R (fun y : Fin n ↦ binomialCol n R y.1) := by
  simpa only [← basisBinomialCol_apply n R] using (basisBinomialCol n R).linearIndependent

/-- Submodule `V_e ≤ Fin n → R` of evaluations of polynomials of degree `< e` at `0, …, n - 1`. -/
def polyEvalSubspace (n : ℕ) (R : Type*) [CommSemiring R] (e : ℕ) : Submodule R (Fin n → R) where
  carrier := {v | ∃ p : R[X], p.degree < (e : WithBot ℕ) ∧ ∀ x : Fin n, v x = p.eval (x.1 : R)}
  zero_mem' := ⟨0, by simp, fun _ ↦ by simp⟩
  add_mem' := fun {_ _} ⟨p, hp, hu⟩ ⟨q, hq, hv⟩ ↦
    ⟨p + q, (Polynomial.degree_add_le p q).trans_lt (max_lt hp hq), fun x ↦ by simp [hu x, hv x]⟩
  smul_mem' := fun c {_} ⟨p, hp, hv⟩ ↦
    ⟨c • p, (Polynomial.degree_smul_le c p).trans_lt hp,
      fun x ↦ by simp [hv x, Polynomial.smul_eq_C_mul]⟩

/-- Definitional unfolding of `Matrix.polyEvalSubspace`. -/
theorem polyEvalSubspace_def (n : ℕ) (R : Type*) [CommSemiring R] (e : ℕ) :
    (polyEvalSubspace n R e : Set (Fin n → R)) =
      {v | ∃ p : R[X], p.degree < (e : WithBot ℕ) ∧ ∀ x : Fin n, v x = p.eval (x.1 : R)} := rfl

@[simp, grind =] theorem mem_polyEvalSubspace_iff (n : ℕ) (R : Type*) [CommSemiring R] (e : ℕ)
    (v : Fin n → R) : v ∈ polyEvalSubspace n R e ↔
      ∃ p : R[X], p.degree < (e : WithBot ℕ) ∧ ∀ x : Fin n, v x = p.eval (x.1 : R) := Iff.rfl

/-- `Matrix.polyEvalSubspace n R` is monotone in the degree bound `e`. -/
theorem polyEvalSubspace_mono (n : ℕ) (R : Type*) [CommSemiring R] :
    Monotone (polyEvalSubspace n R) := fun _ _ h _ ⟨p, hp, hv⟩ ↦
  ⟨p, hp.trans_le (WithBot.coe_le_coe.mpr h), hv⟩

@[simp] theorem polyEvalSubspace_zero (n : ℕ) (R : Type*) [CommSemiring R] :
    polyEvalSubspace n R 0 = ⊥ := by
  ext v; simp only [mem_polyEvalSubspace_iff, Submodule.mem_bot, Nat.cast_zero]
  refine ⟨fun ⟨p, hp, hv⟩ ↦ funext fun x ↦ ?_, fun h ↦ ⟨0, by simp, fun x ↦ by simp [h]⟩⟩
  have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
    by_contra hbot
    have h0 : (0 : WithBot ℕ) ≤ p.degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.degree_ne_bot.mp hbot)]
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    exact (not_le_of_gt hp) h0)
  simp [hv x, hp0]

private noncomputable def binomPoly (F : Type*) [Field F] (d : ℕ) : F[X] :=
  Polynomial.C ((Nat.factorial d : F)⁻¹) * descPochhammer F d

private lemma binomPoly_eval_natCast (F : Type*) [Field F] [CharZero F] (x d : ℕ) :
    (binomPoly F d).eval (x : F) = (x.choose d : F) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.cast_choose_eq_descPochhammer_div F x d, div_eq_inv_mul]

private lemma binomPoly_degree (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    (binomPoly F d).degree = d := by
  have hinv : (Nat.factorial d : F)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [binomPoly, Polynomial.degree_C_mul hinv,
    Polynomial.degree_eq_natDegree (monic_descPochhammer F d).ne_zero, descPochhammer_natDegree]

private lemma binomPoly_isUnit_leadingCoeff (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    IsUnit (binomPoly F d).leadingCoeff := by
  have hinv : (Nat.factorial d : F)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hne : (Polynomial.C (Nat.factorial d : F)⁻¹).leadingCoeff *
      (descPochhammer F d).leadingCoeff ≠ 0 := by
    simpa [(monic_descPochhammer F d).leadingCoeff] using hinv
  rw [binomPoly, Polynomial.leadingCoeff_mul' hne, Polynomial.leadingCoeff_C,
    (monic_descPochhammer F d).leadingCoeff, mul_one]
  exact hinv.isUnit

private noncomputable def polyEvalLin (n : ℕ) (R : Type*) [CommSemiring R] :
    R[X] →ₗ[R] (Fin n → R) where
  toFun p x := p.eval (x.1 : R)
  map_add' _ _ := funext fun _ ↦ Polynomial.eval_add
  map_smul' c p := funext fun _ ↦ by simp [Polynomial.smul_eq_C_mul]

/-- Over a characteristic-zero field `F`, `V_e` equals `span {v(0), …, v(e - 1)}`. -/
theorem span_binomialCol_eq_polyEvalSubspace {F : Type*} [Field F] [CharZero F] (n e : ℕ) :
    Submodule.span F (binomialCol n F '' Set.Iio e) = polyEvalSubspace n F e := by
  let S : Polynomial.Sequence F := ⟨binomPoly F, binomPoly_degree F⟩
  have hsp : Submodule.span F (S '' Set.Iio e) = Polynomial.degreeLT F e :=
    S.span_degreeLT fun i _ ↦ binomPoly_isUnit_leadingCoeff F i
  have hmap := congrArg (Submodule.map (polyEvalLin n F)) hsp
  have hdeg : (Polynomial.degreeLT F e).map (polyEvalLin n F) = polyEvalSubspace n F e := by
    ext v; simp only [Submodule.mem_map, Polynomial.mem_degreeLT, mem_polyEvalSubspace_iff]
    exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, fun x ↦ by rw [← h]; rfl⟩,
      fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, funext fun x ↦ (hv x).symm⟩⟩
  rw [Submodule.map_span, ← Set.image_comp, hdeg] at hmap
  rw [← hmap]; congr 1; ext v; simp only [Set.mem_image, Function.comp_apply]
  constructor <;> rintro ⟨d, hd, rfl⟩ <;> refine ⟨d, hd, funext fun x ↦ ?_⟩
  · dsimp [polyEvalLin, S]; exact binomPoly_eval_natCast F x.1 d
  · dsimp [polyEvalLin, S]; exact (binomPoly_eval_natCast F x.1 d).symm

/-- Range-indexed form of `Matrix.span_binomialCol_eq_polyEvalSubspace`. -/
theorem span_range_binomialCol_eq_polyEvalSubspace {F : Type*} [Field F] [CharZero F] (n e : ℕ) :
    Submodule.span F (Set.range fun i : Fin e ↦ binomialCol n F i.1) =
      polyEvalSubspace n F e := by
  rw [← span_binomialCol_eq_polyEvalSubspace]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨d, hd, hd'⟩ ↦ ⟨⟨d, hd⟩, hd'⟩⟩

/-- Sharpness witness for characteristic zero in `span_binomialCol_eq_polyEvalSubspace`: over
`ZMod 2` at `n = 3, e = 3`, `binomialCol 3 (ZMod 2) 2 = ![0, 0, 1]` does not belong to
`polyEvalSubspace 3 (ZMod 2) 3`. -/
theorem exists_binomialCol_not_mem_polyEval_zmod_two :
    binomialCol 3 (ZMod 2) 2 ∉ polyEvalSubspace 3 (ZMod 2) 3 := by
  rw [mem_polyEvalSubspace_iff]
  rintro ⟨p, _, hv⟩
  have h0 := hv 0
  have h2 := hv 2
  simp only [binomialCol_apply, Fin.val_zero, Fin.val_two, Nat.cast_zero] at h0 h2
  have hc : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [hc, ← h0] at h2
  exact one_ne_zero h2

private lemma conj_exchangeMatrix_int_entry (m x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) :
    ∑ z ∈ Finset.range (x + 1), (-1 : ℤ) ^ (x + z) * (x.choose z : ℤ) * ((m - z).choose y : ℤ) =
      (-1 : ℤ) ^ x * ((m - x).choose (m - y) : ℤ) := by
  have hbin : Polynomial.X ^ x = ∑ z ∈ Finset.range (x + 1),
      (-1 : ℤ[X]) ^ z * (Polynomial.X + 1) ^ (x - z) * (x.choose z : ℤ[X]) := by
    have hX : ((-1 : ℤ[X]) + (Polynomial.X + 1)) ^ x = Polynomial.X ^ x := by ring_nf
    rw [← hX, add_pow]
  have hpoly : (-1 : ℤ[X]) ^ x * (Polynomial.X + 1) ^ (m - x) * Polynomial.X ^ x =
      ∑ z ∈ Finset.range (x + 1),
        (-1 : ℤ[X]) ^ (x + z) * (x.choose z : ℤ[X]) * (Polynomial.X + 1) ^ (m - z) := by
    rw [hbin, Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzx : z ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    have hpow : (Polynomial.X + 1 : ℤ[X]) ^ (m - x) * (Polynomial.X + 1) ^ (x - z) =
        (Polynomial.X + 1) ^ (m - z) := by
      rw [← pow_add, show m - x + (x - z) = m - z by omega]
    rw [pow_add, mul_assoc, mul_assoc]
    calc (-1 : ℤ[X]) ^ x * ((Polynomial.X + 1) ^ (m - x) *
          ((-1 : ℤ[X]) ^ z * ((Polynomial.X + 1) ^ (x - z) * (x.choose z : ℤ[X]))))
        = (-1 : ℤ[X]) ^ x * (-1 : ℤ[X]) ^ z * (x.choose z : ℤ[X]) *
            ((Polynomial.X + 1) ^ (m - x) * (Polynomial.X + 1) ^ (x - z)) := by ring
      _ = _ := by rw [hpow]
  have hcoeff := congrArg (Polynomial.lcoeff ℤ y) hpoly
  rw [map_sum] at hcoeff
  have hrhs : (∑ z ∈ Finset.range (x + 1), Polynomial.lcoeff ℤ y ((-1 : ℤ[X]) ^ (x + z) *
      (x.choose z : ℤ[X]) * (Polynomial.X + 1) ^ (m - z))) =
      ∑ z ∈ Finset.range (x + 1),
        (-1 : ℤ) ^ (x + z) * (x.choose z : ℤ) * ((m - z).choose y : ℤ) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [Polynomial.lcoeff_apply, show (-1 : ℤ[X]) ^ (x + z) * (x.choose z : ℤ[X]) =
        Polynomial.C ((-1 : ℤ) ^ (x + z) * (x.choose z : ℤ)) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]
  have hlhs : Polynomial.lcoeff ℤ y ((-1 : ℤ[X]) ^ x * (Polynomial.X + 1) ^ (m - x) *
      Polynomial.X ^ x) = (-1 : ℤ) ^ x * ((m - x).choose (m - y) : ℤ) := by
    rw [Polynomial.lcoeff_apply, mul_assoc,
      show (-1 : ℤ[X]) ^ x = Polynomial.C ((-1 : ℤ) ^ x) by simp, Polynomial.coeff_C_mul]
    congr 1
    by_cases hxy : x ≤ y
    · nth_rw 1 [show y = (y - x) + x by omega]
      rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_X_add_one_pow,
        ← Nat.choose_symm (by omega : m - y ≤ m - x), show m - x - (m - y) = y - x by omega]
    · have hyx : y < x := Nat.lt_of_not_ge hxy
      rw [Polynomial.coeff_mul_X_pow' _ x y,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hyx)),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm

/-- Conjugation formula `(B(n)⁻¹ * J(n) * B(n)) x y = (-1) ^ x * (x⋆.choose y⋆)`. -/
theorem pascalMatrixInv_mul_exchangeMatrix_mul_pascalMatrix (n : ℕ) (R : Type*) [Ring R]
    (x y : Fin n) :
    (pascalMatrixInv n R * exchangeMatrix n R * pascalMatrix n R) x y =
      (-1 : R) ^ x.1 * (x.rev.1.choose y.rev.1 : R) := by
  have hint (a b : Fin n) :
      (pascalMatrixInv n ℤ * exchangeMatrix n ℤ * pascalMatrix n ℤ) a b =
        (-1 : ℤ) ^ a.1 * (a.rev.1.choose b.rev.1 : ℤ) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have h1 : (∑ z : Fin n, pascalMatrixInv n ℤ a z *
        (exchangeMatrix n ℤ * pascalMatrix n ℤ) z b) =
        ∑ z : Fin n, (-1 : ℤ) ^ (a.1 + z.1) * (a.1.choose z.1 : ℤ) *
          ((n - 1 - z.1).choose b.1 : ℤ) :=
      Finset.sum_congr rfl fun z _ ↦ by
        have hz := z.2
        simp only [pascalMatrixInv_apply, exchangeMatrix_mul, Matrix.submatrix_apply, id_eq,
          pascalMatrix_apply, Fin.val_rev, show n - (z.1 + 1) = n - 1 - z.1 by omega]
    rw [h1, Fin.sum_univ_eq_sum_range (fun z ↦
      (-1 : ℤ) ^ (a.1 + z) * (a.1.choose z : ℤ) * ((n - 1 - z).choose b.1 : ℤ)) n]
    have hex : (∑ z ∈ Finset.range n,
        (-1 : ℤ) ^ (a.1 + z) * (a.1.choose z : ℤ) * ((n - 1 - z).choose b.1 : ℤ)) =
        ∑ z ∈ Finset.range (a.1 + 1),
          (-1 : ℤ) ^ (a.1 + z) * (a.1.choose z : ℤ) * ((n - 1 - z).choose b.1 : ℤ) := by
      symm; exact Finset.sum_subset (fun z hz ↦ Finset.mem_range.mpr
        (by rw [Finset.mem_range] at hz; have := a.2; omega)) fun z _ hzx ↦ by
        rw [Finset.mem_range, not_lt] at hzx; simp [Nat.choose_eq_zero_of_lt hzx]
    rw [hex]; have ha := a.2; have hb := b.2
    simpa only [Fin.val_rev, show n - 1 - a.1 = n - (a.1 + 1) by omega,
      show n - 1 - b.1 = n - (b.1 + 1) by omega] using
        conj_exchangeMatrix_int_entry (n - 1) a.1 b.1 (by omega) (by omega)
  have hint_mat : pascalMatrixInv n ℤ * exchangeMatrix n ℤ * pascalMatrix n ℤ =
      Matrix.of fun a b : Fin n ↦ (-1 : ℤ) ^ a.1 * (a.rev.1.choose b.rev.1 : ℤ) :=
    Matrix.ext hint
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ ((Int.castRingHom R).mapMatrix M) x y)
    hint_mat
  rw [map_mul, map_mul, mapMatrix_pascalInv, mapMatrix_exchange, mapMatrix_pascal,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply] at h
  simpa using h

/-- `J(n) *ᵥ v(d) - (-1) ^ d • v(d)` lies in `span {v(0), …, v(d - 1)}` over any ring `R`. -/
theorem exchangeMatrix_mulVec_binomialCol_mem_span {n : ℕ} {R : Type*} [Ring R] (d : Fin n) :
    exchangeMatrix n R *ᵥ binomialCol n R d.1 - (-1 : R) ^ d.1 • binomialCol n R d.1 ∈
      Submodule.span R (binomialCol n R '' Set.Iio d.1) := by
  let U : Matrix (Fin n) (Fin n) R := pascalMatrixInv n R * exchangeMatrix n R * pascalMatrix n R
  have hJB : exchangeMatrix n R * pascalMatrix n R = pascalMatrix n R * U := by
    dsimp [U]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pascalMatrix_mul_pascalMatrixInv,
      Matrix.one_mul]
  have hcol : exchangeMatrix n R *ᵥ binomialCol n R d.1 =
      ∑ x : Fin n, U x d • binomialCol n R x.1 := by
    ext i
    have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i d) hJB
    rw [Matrix.mul_apply, Matrix.mul_apply] at hmul
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      binomialCol_apply]
    exact hmul.trans
      (Finset.sum_congr rfl fun k _ ↦ (Nat.cast_commute (i.1.choose k.1) (U k d)).eq)
  have hU_gt : ∀ x : Fin n, d.1 < x.1 → U x d = 0 := fun x hdx ↦ by
    dsimp [U]; rw [pascalMatrixInv_mul_exchangeMatrix_mul_pascalMatrix,
      Nat.choose_eq_zero_of_lt (by simp only [Fin.val_rev]; omega), Nat.cast_zero, mul_zero]
  have hU_diag : U d d = (-1 : R) ^ d.1 := by
    dsimp [U]; rw [pascalMatrixInv_mul_exchangeMatrix_mul_pascalMatrix, Nat.choose_self,
      Nat.cast_one, mul_one]
  have hdiff : exchangeMatrix n R *ᵥ binomialCol n R d.1 - (-1 : R) ^ d.1 • binomialCol n R d.1 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < d.1), U x d • binomialCol n R x.1 := by
    rw [hcol, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d), hU_diag,
      add_sub_cancel_left]
    symm
    refine Finset.sum_subset (fun x hx ↦ Finset.mem_erase.mpr
      ⟨Fin.ext_iff.not.mpr (ne_of_lt (Finset.mem_filter.mp hx).2), Finset.mem_univ x⟩)
      (fun x hx1 hx2 ↦ ?_)
    rw [Finset.mem_filter, not_and_or, not_lt] at hx2
    rcases hx2 with hnot | hdx
    · exact absurd (Finset.mem_univ x) hnot
    · rw [hU_gt x (lt_of_le_of_ne hdx (Fin.val_ne_of_ne (Finset.mem_erase.mp hx1).1).symm),
        zero_smul]
  rw [hdiff]
  exact Submodule.sum_mem _ fun x hx ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, (Finset.mem_filter.mp hx).2, rfl⟩)

/-- Over a characteristic-zero field `F`, `J(n) *ᵥ v(d) - (-1) ^ d • v(d) ∈ V_d`. -/
theorem exchangeMatrix_mulVec_binomialCol_mem {n : ℕ} {F : Type*} [Field F] [CharZero F]
    (d : Fin n) :
    exchangeMatrix n F *ᵥ binomialCol n F d.1 - (-1 : F) ^ d.1 • binomialCol n F d.1 ∈
      polyEvalSubspace n F d.1 := by
  rw [← span_binomialCol_eq_polyEvalSubspace]; exact exchangeMatrix_mulVec_binomialCol_mem_span d

end BinomialColAndPolyEval

end Matrix
