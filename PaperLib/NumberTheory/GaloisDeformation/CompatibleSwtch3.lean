module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarized Compatible Three-Dimensional Galois Families and Prime-Switching Automorphy

This module develops three-dimensional weakly compatible polarized Galois families, Satake Hecke
polynomials on `GL_3`, Jacquet-Shalika strong multiplicity one, and the BLGGT/Thorne
prime-switching automorphy upgrade:
1. Satake polynomials `satakePoly3` and `satakeCoeffPoly3`, degree `3`, `3 × 3` determinant
   `revCharPoly3_eq_satakeCoeffPoly3`, contragredient and multiplier reciprocity, formal Euler
   series `formalEulerCoeff3`, `[CharZero K]` trace recovery, and tempered unit-disk nonvanishing.
2. Pure-data `CompatibleFamily3Spec` and `FrobeniusMember3`, compatibility predicates, and
   independence of prime `ℓ` and field embedding `ι : K →+* Ω`.
3. Pure-data `AutomorphicPacket3Spec`, `IsStrongMultOneClass3`, local-factor extraction, trace
   rigidity, and Frobenius transfer from an anchor prime `ℓ₀` to every prime `ℓ`.
4. Pure-data `AnchorAutomorphyLift3Spec` and `PrimeSwitch3Spec`, `IsAdequateAnchor3`,
   `blggt_thorne_prime_switching_upgrade3`, `prime_switching_packet_unique`, and two-step bridge.
5. Ground `ℚ`-rational `Sym²` families in weights `(0, 1, 2)` and `(1, 3, 5)`, prefix-projection
   field theorems, and sharpness counterexamples at `ℓ₁ = 3`, `ZMod 3`, and `ZMod 2`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.CompatibleSwtch3

/-! ### 1. Degree-3 Satake Hecke Polynomials, Formal Euler Series, and Polarization -/

section SatakeCommRing
variable {R : Type*} [CommRing R]

/-- First elementary symmetric coordinate `a₁ + a₂ + a₃` of three Satake parameters. -/
def satakeElemSym1 (a₁ a₂ a₃ : R) : R := a₁ + a₂ + a₃
/-- Second elementary symmetric coordinate `a₁ a₂ + a₁ a₃ + a₂ a₃` of three Satake parameters. -/
def satakeElemSym2 (a₁ a₂ a₃ : R) : R := a₁ * a₂ + a₁ * a₃ + a₂ * a₃
/-- Third elementary symmetric coordinate `a₁ a₂ a₃` of three Satake parameters. -/
def satakeElemSym3 (a₁ a₂ a₃ : R) : R := a₁ * a₂ * a₃
/-- Degree-3 reverse characteristic polynomial `1 - e₁ X + e₂ X² - e₃ X³` in `R[X]`. -/
noncomputable def satakeCoeffPoly3 (e₁ e₂ e₃ : R) : Polynomial R :=
  1 - Polynomial.C e₁ * Polynomial.X + Polynomial.C e₂ * Polynomial.X ^ 2 -
    Polynomial.C e₃ * Polynomial.X ^ 3
/-- Concrete degree-3 Satake Hecke polynomial `(1 - a₁ X)(1 - a₂ X)(1 - a₃ X)` in `R[X]`. -/
noncomputable def satakePoly3 (a₁ a₂ a₃ : R) : Polynomial R :=
  (1 - Polynomial.C a₁ * Polynomial.X) * (1 - Polynomial.C a₂ * Polynomial.X) *
    (1 - Polynomial.C a₃ * Polynomial.X)
/-- First Newton-Girard power sum `e₁` attached to elementary symmetric coordinates. -/
def newtonTrace1 (e₁ : R) : R := e₁
/-- Second Newton-Girard power sum `e₁² - 2 e₂` attached to elementary symmetric coordinates. -/
def newtonTrace2 (e₁ e₂ : R) : R := e₁ ^ 2 - 2 * e₂
/-- Third Newton-Girard power sum `e₁³ - 3 e₁ e₂ + 3 e₃` from elementary symmetric coordinates. -/
def newtonTrace3 (e₁ e₂ e₃ : R) : R := e₁ ^ 3 - 3 * e₁ * e₂ + 3 * e₃
/-- Expansion of `satakePoly3` in elementary symmetric coordinates `(e₁, e₂, e₃)`. -/
theorem satakePoly3_eq_satakeCoeffPoly3 (a₁ a₂ a₃ : R) :
    satakePoly3 a₁ a₂ a₃ = satakeCoeffPoly3 (satakeElemSym1 a₁ a₂ a₃)
      (satakeElemSym2 a₁ a₂ a₃) (satakeElemSym3 a₁ a₂ a₃) := by
  rw [satakePoly3, satakeCoeffPoly3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  ring
/-- Constant coefficient of `satakeCoeffPoly3 e₁ e₂ e₃` is `1`. -/
@[scoped simp] theorem coeff_satakeCoeffPoly3_zero (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).coeff 0 = 1 := by simp [satakeCoeffPoly3]
/-- Linear coefficient of `satakeCoeffPoly3 e₁ e₂ e₃` is `-e₁`. -/
@[scoped simp] theorem coeff_satakeCoeffPoly3_one (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).coeff 1 = -e₁ := by
  simp only [satakeCoeffPoly3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num
/-- Quadratic coefficient of `satakeCoeffPoly3 e₁ e₂ e₃` is `e₂`. -/
@[scoped simp] theorem coeff_satakeCoeffPoly3_two (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).coeff 2 = e₂ := by
  simp only [satakeCoeffPoly3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num
/-- Cubic coefficient of `satakeCoeffPoly3 e₁ e₂ e₃` is `-e₃`. -/
@[scoped simp] theorem coeff_satakeCoeffPoly3_three (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).coeff 3 = -e₃ := by
  simp only [satakeCoeffPoly3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  norm_num
/-- All coefficients of `satakeCoeffPoly3 e₁ e₂ e₃` above degree `3` vanish. -/
theorem coeff_satakeCoeffPoly3_of_gt_three (e₁ e₂ e₃ : R) {n : ℕ} (hn : 3 < n) :
    (satakeCoeffPoly3 e₁ e₂ e₃).coeff n = 0 := by
  simp only [satakeCoeffPoly3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  simp [show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
/-- Constant coefficient of `satakePoly3 a₁ a₂ a₃` is `1`. -/
@[scoped simp] theorem coeff_satakePoly3_zero (a₁ a₂ a₃ : R) :
    (satakePoly3 a₁ a₂ a₃).coeff 0 = 1 := by
  rw [satakePoly3_eq_satakeCoeffPoly3, coeff_satakeCoeffPoly3_zero]
/-- Coefficients `(1, 2, 3)` of `satakePoly3` recover `(-e₁, e₂, -e₃)`. -/
theorem coeff_satakePoly3_one_two_three (a₁ a₂ a₃ : R) :
    (satakePoly3 a₁ a₂ a₃).coeff 1 = -satakeElemSym1 a₁ a₂ a₃ ∧
      (satakePoly3 a₁ a₂ a₃).coeff 2 = satakeElemSym2 a₁ a₂ a₃ ∧
      (satakePoly3 a₁ a₂ a₃).coeff 3 = -satakeElemSym3 a₁ a₂ a₃ := by
  rw [satakePoly3_eq_satakeCoeffPoly3]
  exact ⟨coeff_satakeCoeffPoly3_one _ _ _, coeff_satakeCoeffPoly3_two _ _ _,
    coeff_satakeCoeffPoly3_three _ _ _⟩
/-- Pointwise evaluation formula for `satakeCoeffPoly3`. -/
@[scoped simp] theorem eval_satakeCoeffPoly3 (e₁ e₂ e₃ x : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).eval x = 1 - e₁ * x + e₂ * x ^ 2 - e₃ * x ^ 3 := by
  simp only [satakeCoeffPoly3, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
/-- Pointwise factored evaluation formula for `satakePoly3`. -/
@[scoped simp] theorem eval_satakePoly3 (a₁ a₂ a₃ x : R) :
    (satakePoly3 a₁ a₂ a₃).eval x = (1 - a₁ * x) * (1 - a₂ * x) * (1 - a₃ * x) := by
  simp only [satakePoly3, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
/-- Two `satakeCoeffPoly3` polynomials are equal if and only if all three coordinates agree. -/
theorem satakeCoeffPoly3_ext_iff {e₁ e₂ e₃ d₁ d₂ d₃ : R} :
    satakeCoeffPoly3 e₁ e₂ e₃ = satakeCoeffPoly3 d₁ d₂ d₃ ↔ e₁ = d₁ ∧ e₂ = d₂ ∧ e₃ = d₃ := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ rfl⟩
  have h1 := congrArg (fun p : Polynomial R => -p.coeff 1) h
  have h2 := congrArg (fun p : Polynomial R => p.coeff 2) h
  have h3 := congrArg (fun p : Polynomial R => -p.coeff 3) h
  simp only [coeff_satakeCoeffPoly3_one, coeff_satakeCoeffPoly3_two,
    coeff_satakeCoeffPoly3_three, neg_neg] at h1 h2 h3
  exact ⟨h1, h2, h3⟩
/-- Functoriality of `satakeCoeffPoly3` under any ring homomorphism `ι : R →+* S`. -/
theorem map_satakeCoeffPoly3 {S : Type*} [CommRing S] (ι : R →+* S) (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃).map ι = satakeCoeffPoly3 (ι e₁) (ι e₂) (ι e₃) := by
  simp only [satakeCoeffPoly3, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
/-- Functoriality of `satakePoly3` under any ring homomorphism `ι : R →+* S`. -/
theorem map_satakePoly3 {S : Type*} [CommRing S] (ι : R →+* S) (a₁ a₂ a₃ : R) :
    (satakePoly3 a₁ a₂ a₃).map ι = satakePoly3 (ι a₁) (ι a₂) (ι a₃) := by
  simp only [satakePoly3, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X]
/-- Exact polynomial degree `3` of `satakeCoeffPoly3 e₁ e₂ e₃` when `e₃ ≠ 0`. -/
theorem degree_satakeCoeffPoly3_eq_three {e₁ e₂ e₃ : R} (he₃ : e₃ ≠ 0) :
    (satakeCoeffPoly3 e₁ e₂ e₃).degree = 3 := by
  apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.degree_le_iff_coeff_zero]
    exact fun m hm => coeff_satakeCoeffPoly3_of_gt_three e₁ e₂ e₃ (WithBot.coe_lt_coe.mp hm)
  · rw [coeff_satakeCoeffPoly3_three]
    exact neg_ne_zero.mpr he₃
/-- Exact polynomial degree `3` of `satakePoly3 a₁ a₂ a₃` when `a₁ * a₂ * a₃ ≠ 0`. -/
theorem degree_satakePoly3_eq_three {a₁ a₂ a₃ : R} (he₃ : satakeElemSym3 a₁ a₂ a₃ ≠ 0) :
    (satakePoly3 a₁ a₂ a₃).degree = 3 := by
  rw [satakePoly3_eq_satakeCoeffPoly3]
  exact degree_satakeCoeffPoly3_eq_three he₃
/-- Sum of principal `2 × 2` minors of a `3 × 3` matrix `F`. -/
def matrixQuadSym3 (F : Matrix (Fin 3) (Fin 3) R) : R :=
  (F 0 0 * F 1 1 - F 0 1 * F 1 0) + (F 0 0 * F 2 2 - F 0 2 * F 2 0) +
    (F 1 1 * F 2 2 - F 1 2 * F 2 1)
/-- Concrete reverse characteristic polynomial `det(I₃ - X F)` of a `3 × 3` matrix `F`. -/
noncomputable def revCharPoly3 (F : Matrix (Fin 3) (Fin 3) R) : Polynomial R :=
  ((1 : Matrix (Fin 3) (Fin 3) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • F.map Polynomial.C).det
/-- Associated `R`-linear Frobenius endomorphism on `Fin 3 → R` via `Matrix.toLin'`. -/
def frobeniusLinearEndo3 (F : Matrix (Fin 3) (Fin 3) R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.toLin' F
/-- Matrix reconstruction of `F` from `frobeniusLinearEndo3 F` on standard coordinates. -/
@[scoped simp] theorem toMatrix_frobeniusLinearEndo3 (F : Matrix (Fin 3) (Fin 3) R) :
    LinearMap.toMatrix' (frobeniusLinearEndo3 F) = F := Matrix.toLin'.symm_apply_apply F
/-- Action of `frobeniusLinearEndo3` on a diagonal matrix scales each coordinate `i` by `d i`. -/
theorem frobeniusLinearEndo3_diagonal_apply (d v : Fin 3 → R) (i : Fin 3) :
    frobeniusLinearEndo3 (Matrix.diagonal d) v i = d i * v i := by
  rw [frobeniusLinearEndo3, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
/-- General `3 × 3` reverse characteristic polynomial expansion in `(tr F, e₂(F), det F)`. -/
theorem revCharPoly3_eq_satakeCoeffPoly3 (F : Matrix (Fin 3) (Fin 3) R) :
    revCharPoly3 F = satakeCoeffPoly3 F.trace (matrixQuadSym3 F) F.det := by
  rw [revCharPoly3, satakeCoeffPoly3, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, matrixQuadSym3,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul, zero_sub,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  ring
/-- Determinant identity `det(I₃ - X diag(a₁, a₂, a₃)) = P_{(a₁, a₂, a₃)}(X)`. -/
theorem revCharPoly3_diagonal (a₁ a₂ a₃ : R) :
    revCharPoly3 (Matrix.diagonal ![a₁, a₂, a₃]) = satakePoly3 a₁ a₂ a₃ := by
  rw [revCharPoly3_eq_satakeCoeffPoly3, satakePoly3_eq_satakeCoeffPoly3, satakeCoeffPoly3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.diagonal_apply_eq,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, satakeElemSym1]
  · simp only [matrixQuadSym3, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, satakeElemSym2]
    ring
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, satakeElemSym3]
/-- Upper-triangular `3 × 3` matrices have `revCharPoly3` given by their diagonal entries. -/
theorem revCharPoly3_of_lower_zero (F : Matrix (Fin 3) (Fin 3) R)
    (h10 : F 1 0 = 0) (h20 : F 2 0 = 0) (h21 : F 2 1 = 0) :
    revCharPoly3 F = satakePoly3 (F 0 0) (F 1 1) (F 2 2) := by
  rw [revCharPoly3_eq_satakeCoeffPoly3, satakePoly3_eq_satakeCoeffPoly3, satakeCoeffPoly3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue, satakeElemSym1]
  · simp only [matrixQuadSym3, h10, h20, h21, mul_zero, sub_zero, satakeElemSym2]
  · rw [Matrix.det_fin_three]
    simp only [Fin.isValue, h10, h20, h21, satakeElemSym3]
    ring
/-- Functoriality of `revCharPoly3` under any ring homomorphism `ι : R →+* S`. -/
theorem revCharPoly3_map {S : Type*} [CommRing S] (ι : R →+* S) (F : Matrix (Fin 3) (Fin 3) R) :
    revCharPoly3 (F.map ι) = (revCharPoly3 F).map ι := by
  rw [revCharPoly3_eq_satakeCoeffPoly3, revCharPoly3_eq_satakeCoeffPoly3, map_satakeCoeffPoly3,
    satakeCoeffPoly3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Fin.sum_univ_three, map_add]
  · simp only [matrixQuadSym3, Matrix.map_apply, map_add, map_sub, map_mul]
  · rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.map_apply, map_add, map_sub, map_mul]
/-- Universal quadratic trace identity `tr(F²) = (tr F)² - 2 e₂(F)` on `3 × 3` matrices. -/
theorem matrix_trace_sq_eq (F : Matrix (Fin 3) (Fin 3) R) :
    (F ^ 2).trace = newtonTrace2 F.trace (matrixQuadSym3 F) := by
  rw [sq, newtonTrace2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    matrixQuadSym3, Fin.isValue]
  ring
/-- Cubic Cayley-Hamilton trace identity `tr(F³) = (tr F)³ - 3 (tr F) e₂(F) + 3 det F`. -/
theorem matrix_trace_cube_eq (F : Matrix (Fin 3) (Fin 3) R) :
    (F ^ 3).trace = newtonTrace3 F.trace (matrixQuadSym3 F) F.det := by
  rw [pow_three, Matrix.det_fin_three, newtonTrace3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    matrixQuadSym3, Fin.isValue]
  ring
/-- Power-sum Newton-Girard identities for eigenvalues `(a₁, a₂, a₃)` in any commutative ring. -/
theorem newtonTraces_satakeElemSym (a₁ a₂ a₃ : R) :
    newtonTrace1 (satakeElemSym1 a₁ a₂ a₃) = a₁ + a₂ + a₃ ∧
      newtonTrace2 (satakeElemSym1 a₁ a₂ a₃) (satakeElemSym2 a₁ a₂ a₃) =
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ∧
      newtonTrace3 (satakeElemSym1 a₁ a₂ a₃) (satakeElemSym2 a₁ a₂ a₃)
          (satakeElemSym3 a₁ a₂ a₃) = a₁ ^ 3 + a₂ ^ 3 + a₃ ^ 3 := by
  dsimp only [newtonTrace1, newtonTrace2, newtonTrace3, satakeElemSym1, satakeElemSym2,
    satakeElemSym3]
  exact ⟨rfl, by ring, by ring⟩
/-- Formal Euler power series `(1 - e₁ X + e₂ X² - e₃ X³)⁻¹` in `PowerSeries R`. -/
noncomputable def formalEulerCoeff3 (e₁ e₂ e₃ : R) : PowerSeries R :=
  PowerSeries.invOfUnit (satakeCoeffPoly3 e₁ e₂ e₃ : PowerSeries R) 1
/-- Formal Euler power series `P_{(a₁, a₂, a₃)}(X)⁻¹` in `PowerSeries R`. -/
noncomputable def satakeFormalEuler3 (a₁ a₂ a₃ : R) : PowerSeries R :=
  formalEulerCoeff3 (satakeElemSym1 a₁ a₂ a₃) (satakeElemSym2 a₁ a₂ a₃) (satakeElemSym3 a₁ a₂ a₃)
/-- Formal logarithmic Euler series `-X P'(X) P(X)⁻¹` in `PowerSeries R`. -/
noncomputable def formalLogEuler3 (e₁ e₂ e₃ : R) : PowerSeries R :=
  ((-Polynomial.X * Polynomial.derivative (satakeCoeffPoly3 e₁ e₂ e₃) : Polynomial R) :
    PowerSeries R) * formalEulerCoeff3 e₁ e₂ e₃
/-- Constant coefficient of `(satakeCoeffPoly3 e₁ e₂ e₃ : PowerSeries R)` is `1`. -/
@[scoped simp] theorem constantCoeff_satakeCoeffPoly3_coe (e₁ e₂ e₃ : R) :
    PowerSeries.constantCoeff (satakeCoeffPoly3 e₁ e₂ e₃ : PowerSeries R) = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_satakeCoeffPoly3_zero]
/-- `(satakePoly3 a₁ a₂ a₃ : PowerSeries R)` is unconditionally a unit in `R⟦X⟧`. -/
theorem isUnit_satakePoly3_powerSeries (a₁ a₂ a₃ : R) :
    IsUnit (satakePoly3 a₁ a₂ a₃ : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, satakePoly3_eq_satakeCoeffPoly3,
    constantCoeff_satakeCoeffPoly3_coe]
  exact isUnit_one
/-- Right formal inverse identity `(1 - e₁ X + e₂ X² - e₃ X³) · L(X) = 1` in `R⟦X⟧`. -/
theorem mul_formalEulerCoeff3 (e₁ e₂ e₃ : R) :
    (satakeCoeffPoly3 e₁ e₂ e₃ : PowerSeries R) * formalEulerCoeff3 e₁ e₂ e₃ = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (constantCoeff_satakeCoeffPoly3_coe e₁ e₂ e₃)
/-- Left formal inverse identity `L(X) · (1 - e₁ X + e₂ X² - e₃ X³) = 1` in `R⟦X⟧`. -/
theorem formalEulerCoeff3_mul (e₁ e₂ e₃ : R) :
    formalEulerCoeff3 e₁ e₂ e₃ * (satakeCoeffPoly3 e₁ e₂ e₃ : PowerSeries R) = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (constantCoeff_satakeCoeffPoly3_coe e₁ e₂ e₃)
/-- Right formal inverse identity for `satakeFormalEuler3`. -/
theorem mul_satakeFormalEuler3 (a₁ a₂ a₃ : R) :
    (satakePoly3 a₁ a₂ a₃ : PowerSeries R) * satakeFormalEuler3 a₁ a₂ a₃ = 1 := by
  simpa only [satakePoly3_eq_satakeCoeffPoly3, satakeFormalEuler3] using
    mul_formalEulerCoeff3 (satakeElemSym1 a₁ a₂ a₃) (satakeElemSym2 a₁ a₂ a₃)
      (satakeElemSym3 a₁ a₂ a₃)
/-- Degree-0 coefficient of `formalEulerCoeff3 e₁ e₂ e₃` equals `1`. -/
@[scoped simp] theorem coeff_formalEulerCoeff3_zero (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 0 (formalEulerCoeff3 e₁ e₂ e₃) = 1 := by
  have hm := congrArg (PowerSeries.coeff 0) (mul_formalEulerCoeff3 e₁ e₂ e₃)
  have hanti : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, hanti, Finset.sum_singleton] at hm
  simp only [Polynomial.coeff_coe, coeff_satakeCoeffPoly3_zero, one_mul, ↓reduceIte] at hm
  exact hm
/-- Degree-1 coefficient of `formalEulerCoeff3 e₁ e₂ e₃` equals `e₁`. -/
@[scoped simp] theorem coeff_formalEulerCoeff3_one (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 1 (formalEulerCoeff3 e₁ e₂ e₃) = e₁ := by
  have hm := congrArg (PowerSeries.coeff 1) (mul_formalEulerCoeff3 e₁ e₂ e₃)
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, hanti, Finset.sum_pair (by decide)] at hm
  simp only [Polynomial.coeff_coe, coeff_satakeCoeffPoly3_zero, coeff_satakeCoeffPoly3_one,
    coeff_formalEulerCoeff3_zero, one_ne_zero, ↓reduceIte] at hm
  linear_combination hm
/-- Degree-2 coefficient of `formalEulerCoeff3 e₁ e₂ e₃` equals `e₁² - e₂`. -/
theorem coeff_formalEulerCoeff3_two (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 2 (formalEulerCoeff3 e₁ e₂ e₃) = e₁ ^ 2 - e₂ := by
  have hm := congrArg (PowerSeries.coeff 2) (mul_formalEulerCoeff3 e₁ e₂ e₃)
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, hanti, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hm
  simp only [Polynomial.coeff_coe, coeff_satakeCoeffPoly3_zero, coeff_satakeCoeffPoly3_one,
    coeff_satakeCoeffPoly3_two, coeff_formalEulerCoeff3_zero, coeff_formalEulerCoeff3_one,
    OfNat.ofNat_ne_zero, ↓reduceIte] at hm
  linear_combination hm
/-- Degree-3 coefficient of `formalEulerCoeff3 e₁ e₂ e₃` equals `e₁³ - 2 e₁ e₂ + e₃`. -/
theorem coeff_formalEulerCoeff3_three (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 3 (formalEulerCoeff3 e₁ e₂ e₃) = e₁ ^ 3 - 2 * e₁ * e₂ + e₃ := by
  have hm := congrArg (PowerSeries.coeff 3) (mul_formalEulerCoeff3 e₁ e₂ e₃)
  have hanti : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := rfl
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, hanti, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hm
  simp only [Polynomial.coeff_coe, coeff_satakeCoeffPoly3_zero, coeff_satakeCoeffPoly3_one,
    coeff_satakeCoeffPoly3_two, coeff_satakeCoeffPoly3_three, coeff_formalEulerCoeff3_zero,
    coeff_formalEulerCoeff3_one, coeff_formalEulerCoeff3_two, OfNat.ofNat_ne_zero,
    ↓reduceIte] at hm
  linear_combination hm
/-- Recovery of the Newton-Girard power sums `(p₁, p₂, p₃)` from `(coeff 1, coeff 2, coeff 3)`. -/
theorem newtonTraces_from_formalEulerCoeff3 (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 1 (formalEulerCoeff3 e₁ e₂ e₃) = newtonTrace1 e₁ ∧
      2 * PowerSeries.coeff 2 (formalEulerCoeff3 e₁ e₂ e₃) -
          PowerSeries.coeff 1 (formalEulerCoeff3 e₁ e₂ e₃) ^ 2 = newtonTrace2 e₁ e₂ ∧
      3 * PowerSeries.coeff 3 (formalEulerCoeff3 e₁ e₂ e₃) -
          3 * PowerSeries.coeff 1 (formalEulerCoeff3 e₁ e₂ e₃) *
            PowerSeries.coeff 2 (formalEulerCoeff3 e₁ e₂ e₃) +
          PowerSeries.coeff 1 (formalEulerCoeff3 e₁ e₂ e₃) ^ 3 = newtonTrace3 e₁ e₂ e₃ := by
  rw [coeff_formalEulerCoeff3_one, coeff_formalEulerCoeff3_two, coeff_formalEulerCoeff3_three,
    newtonTrace1, newtonTrace2, newtonTrace3]
  exact ⟨rfl, by ring, by ring⟩
private theorem neg_X_mul_deriv_satakeCoeffPoly3 (e₁ e₂ e₃ : R) :
    -Polynomial.X * Polynomial.derivative (satakeCoeffPoly3 e₁ e₂ e₃) =
      Polynomial.C e₁ * Polynomial.X - Polynomial.C (2 * e₂) * Polynomial.X ^ 2 +
        Polynomial.C (3 * e₃) * Polynomial.X ^ 3 := by
  rw [satakeCoeffPoly3]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
  ring
/-- Coefficients `(1, 2, 3)` of `-X P'(X) P(X)⁻¹` equal the Newton-Girard traces `(p₁, p₂, p₃)`. -/
theorem coeff_formalLogEuler3_one_two_three (e₁ e₂ e₃ : R) :
    PowerSeries.coeff 1 (formalLogEuler3 e₁ e₂ e₃) = newtonTrace1 e₁ ∧
      PowerSeries.coeff 2 (formalLogEuler3 e₁ e₂ e₃) = newtonTrace2 e₁ e₂ ∧
      PowerSeries.coeff 3 (formalLogEuler3 e₁ e₂ e₃) = newtonTrace3 e₁ e₂ e₃ := by
  have hderiv := neg_X_mul_deriv_satakeCoeffPoly3 e₁ e₂ e₃
  refine ⟨?_, ?_, ?_⟩
  · have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    rw [formalLogEuler3, hderiv, PowerSeries.coeff_mul, hanti, Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_coe, coeff_formalEulerCoeff3_zero, coeff_formalEulerCoeff3_one,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, newtonTrace1]
    norm_num
  · have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
    rw [formalLogEuler3, hderiv, PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_coe, coeff_formalEulerCoeff3_zero, coeff_formalEulerCoeff3_one,
      coeff_formalEulerCoeff3_two, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, newtonTrace2]
    norm_num
    ring
  · have hanti : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := rfl
    rw [formalLogEuler3, hderiv, PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Polynomial.coeff_coe, coeff_formalEulerCoeff3_zero, coeff_formalEulerCoeff3_one,
      coeff_formalEulerCoeff3_two, coeff_formalEulerCoeff3_three, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      newtonTrace3]
    norm_num
    ring
end SatakeCommRing

section SatakeField
variable {K : Type*} [Field K]

/-- Contragredient Satake polynomial `(1 - a₁⁻¹ X)(1 - a₂⁻¹ X)(1 - a₃⁻¹ X)` over a field `K`. -/
noncomputable def contragredientSatakePoly3 (a₁ a₂ a₃ : K) : Polynomial K :=
  satakePoly3 a₁⁻¹ a₂⁻¹ a₃⁻¹
/-- Over a field `K`, `satakeFormalEuler3` coincides with the field-level power series inverse. -/
theorem satakeFormalEuler3_eq_inv (a₁ a₂ a₃ : K) :
    satakeFormalEuler3 a₁ a₂ a₃ = (satakePoly3 a₁ a₂ a₃ : PowerSeries K)⁻¹ := by
  have hunit : IsUnit (satakePoly3 a₁ a₂ a₃ : PowerSeries K) :=
    isUnit_satakePoly3_powerSeries a₁ a₂ a₃
  apply hunit.mul_left_cancel
  rw [mul_satakeFormalEuler3]
  have hc0 : PowerSeries.constantCoeff (satakePoly3 a₁ a₂ a₃ : PowerSeries K) ≠ 0 := by
    rw [satakePoly3_eq_satakeCoeffPoly3, constantCoeff_satakeCoeffPoly3_coe]
    exact one_ne_zero
  rw [PowerSeries.mul_inv_cancel _ hc0]
/-- Elementary symmetric coordinates of `(a₁⁻¹, a₂⁻¹, a₃⁻¹)` in terms of `(e₁, e₂, e₃)`. -/
theorem satakeElemSym_inv {a₁ a₂ a₃ : K} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    satakeElemSym1 a₁⁻¹ a₂⁻¹ a₃⁻¹ = satakeElemSym2 a₁ a₂ a₃ / satakeElemSym3 a₁ a₂ a₃ ∧
      satakeElemSym2 a₁⁻¹ a₂⁻¹ a₃⁻¹ = satakeElemSym1 a₁ a₂ a₃ / satakeElemSym3 a₁ a₂ a₃ ∧
      satakeElemSym3 a₁⁻¹ a₂⁻¹ a₃⁻¹ = (satakeElemSym3 a₁ a₂ a₃)⁻¹ := by
  have he3 : a₁ * a₂ * a₃ ≠ 0 := mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃
  refine ⟨?_, ?_, ?_⟩
  · rw [satakeElemSym1, satakeElemSym2, satakeElemSym3]
    field_simp [ha₁, ha₂, ha₃, he3]
    ring
  · rw [satakeElemSym2, satakeElemSym1, satakeElemSym3]
    field_simp [ha₁, ha₂, ha₃, he3]
    ring
  · rw [satakeElemSym3, satakeElemSym3]
    field_simp [ha₁, ha₂, ha₃]
/-- Contragredient reciprocal equation `(-e₃) x³ P^∨(x⁻¹) = P(x)` for nonzero `aᵢ, x`. -/
theorem contragredientSatakePoly3_eval_inv {a₁ a₂ a₃ x : K}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hx : x ≠ 0) :
    (-satakeElemSym3 a₁ a₂ a₃) * x ^ 3 * (contragredientSatakePoly3 a₁ a₂ a₃).eval x⁻¹ =
      (satakePoly3 a₁ a₂ a₃).eval x := by
  rw [contragredientSatakePoly3, eval_satakePoly3, eval_satakePoly3, satakeElemSym3]
  field_simp [ha₁, ha₂, ha₃, hx]
  ring
/-- Polarized multiplier reciprocity: `P^∨(X) = P(μ⁻¹ X)` iff `e₂ = μ⁻¹ e₁ e₃` and `e₃² = μ³`. -/
theorem polarized_multiplier_reciprocity_iff {a₁ a₂ a₃ μ : K}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hμ : μ ≠ 0) :
    contragredientSatakePoly3 a₁ a₂ a₃ = satakePoly3 (μ⁻¹ * a₁) (μ⁻¹ * a₂) (μ⁻¹ * a₃) ↔
      satakeElemSym2 a₁ a₂ a₃ = μ⁻¹ * satakeElemSym1 a₁ a₂ a₃ * satakeElemSym3 a₁ a₂ a₃ ∧
        satakeElemSym3 a₁ a₂ a₃ ^ 2 = μ ^ 3 := by
  have he₃ : satakeElemSym3 a₁ a₂ a₃ ≠ 0 := mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃
  have hinv := satakeElemSym_inv ha₁ ha₂ ha₃
  rw [contragredientSatakePoly3, satakePoly3_eq_satakeCoeffPoly3, satakePoly3_eq_satakeCoeffPoly3,
    satakeCoeffPoly3_ext_iff, hinv.1, hinv.2.1, hinv.2.2]
  have hs1 : satakeElemSym1 (μ⁻¹ * a₁) (μ⁻¹ * a₂) (μ⁻¹ * a₃) = μ⁻¹ * satakeElemSym1 a₁ a₂ a₃ := by
    rw [satakeElemSym1, satakeElemSym1]
    ring
  have hs2 : satakeElemSym2 (μ⁻¹ * a₁) (μ⁻¹ * a₂) (μ⁻¹ * a₃) =
      μ⁻¹ ^ 2 * satakeElemSym2 a₁ a₂ a₃ := by
    rw [satakeElemSym2, satakeElemSym2]
    ring
  have hs3 : satakeElemSym3 (μ⁻¹ * a₁) (μ⁻¹ * a₂) (μ⁻¹ * a₃) =
      μ⁻¹ ^ 3 * satakeElemSym3 a₁ a₂ a₃ := by
    rw [satakeElemSym3, satakeElemSym3]
    ring
  rw [hs1, hs2, hs3]
  constructor
  · rintro ⟨hc1, _, hc3⟩
    constructor
    · field_simp [he₃, hμ] at hc1 ⊢
      linear_combination hc1
    · field_simp [he₃, hμ] at hc3 ⊢
      linear_combination -hc3
  · rintro ⟨hrel, hsq⟩
    refine ⟨?_, ?_, ?_⟩
    · field_simp [he₃, hμ] at hrel ⊢
      linear_combination hrel
    · have hrel' : μ * satakeElemSym2 a₁ a₂ a₃ =
          satakeElemSym1 a₁ a₂ a₃ * satakeElemSym3 a₁ a₂ a₃ := by
        field_simp [hμ] at hrel
        linear_combination hrel
      field_simp [he₃, hμ]
      calc
        satakeElemSym1 a₁ a₂ a₃ * μ ^ 2 = satakeElemSym1 a₁ a₂ a₃ * μ ^ 3 / μ := by field_simp [hμ]
        _ = satakeElemSym1 a₁ a₂ a₃ * satakeElemSym3 a₁ a₂ a₃ ^ 2 / μ := by rw [hsq]
        _ = (satakeElemSym1 a₁ a₂ a₃ * satakeElemSym3 a₁ a₂ a₃) *
              satakeElemSym3 a₁ a₂ a₃ / μ := by ring
        _ = (μ * satakeElemSym2 a₁ a₂ a₃) * satakeElemSym3 a₁ a₂ a₃ / μ := by rw [← hrel']
        _ = satakeElemSym3 a₁ a₂ a₃ * satakeElemSym2 a₁ a₂ a₃ := by field_simp [hμ]
    · field_simp [he₃, hμ]
      linear_combination -hsq
end SatakeField

section SatakeCharZeroField
variable {K : Type*} [Field K] [CharZero K]

/-- Inverse Newton-Girard map recovering `(e₁, e₂, e₃)` from `(p₁, p₂, p₃)` in `CharZero`. -/
def elemSymFromTraces3 (p₁ p₂ p₃ : K) : K × K × K :=
  (p₁, 2⁻¹ * (p₁ ^ 2 - p₂), 6⁻¹ * (p₁ ^ 3 - 3 * p₁ * p₂ + 2 * p₃))
/-- Left inverse of Newton-Girard: `(e₁, e₂, e₃)` is uniquely recovered from `(p₁, p₂, p₃)`. -/
theorem elemSymFromTraces3_newtonTraces (e₁ e₂ e₃ : K) :
    elemSymFromTraces3 (newtonTrace1 e₁) (newtonTrace2 e₁ e₂) (newtonTrace3 e₁ e₂ e₃) =
      (e₁, e₂, e₃) := by
  rw [elemSymFromTraces3, newtonTrace1, newtonTrace2, newtonTrace3]
  ext
  · rfl
  · dsimp only
    field_simp [show (2 : K) ≠ 0 by norm_num]
    ring
  · dsimp only
    field_simp [show (6 : K) ≠ 0 by norm_num]
    ring
/-- Right inverse of Newton-Girard on `(p₁, p₂, p₃)` over a characteristic-zero field. -/
theorem newtonTraces_elemSymFromTraces3 (p₁ p₂ p₃ : K) :
    newtonTrace1 (elemSymFromTraces3 p₁ p₂ p₃).1 = p₁ ∧
      newtonTrace2 (elemSymFromTraces3 p₁ p₂ p₃).1 (elemSymFromTraces3 p₁ p₂ p₃).2.1 = p₂ ∧
      newtonTrace3 (elemSymFromTraces3 p₁ p₂ p₃).1 (elemSymFromTraces3 p₁ p₂ p₃).2.1
          (elemSymFromTraces3 p₁ p₂ p₃).2.2 = p₃ := by
  rw [elemSymFromTraces3]
  refine ⟨rfl, ?_, ?_⟩
  · rw [newtonTrace2]
    field_simp [show (2 : K) ≠ 0 by norm_num]
    ring
  · rw [newtonTrace3]
    field_simp [show (2 : K) ≠ 0 by norm_num, show (6 : K) ≠ 0 by norm_num]
    ring
/-- Over a characteristic-zero field, `revCharPoly3 F₁ = revCharPoly3 F₂` iff traces of `F`, `F²`,
and `F³` coincide. -/
theorem revCharPoly3_eq_iff_power_traces_eq (F₁ F₂ : Matrix (Fin 3) (Fin 3) K) :
    revCharPoly3 F₁ = revCharPoly3 F₂ ↔
      F₁.trace = F₂.trace ∧ (F₁ ^ 2).trace = (F₂ ^ 2).trace ∧
        (F₁ ^ 3).trace = (F₂ ^ 3).trace := by
  rw [revCharPoly3_eq_satakeCoeffPoly3, revCharPoly3_eq_satakeCoeffPoly3, satakeCoeffPoly3_ext_iff]
  rw [matrix_trace_sq_eq, matrix_trace_sq_eq, matrix_trace_cube_eq, matrix_trace_cube_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hp1, hp2, hp3⟩
    have hrec1 := elemSymFromTraces3_newtonTraces F₁.trace (matrixQuadSym3 F₁) F₁.det
    have hrec2 := elemSymFromTraces3_newtonTraces F₂.trace (matrixQuadSym3 F₂) F₂.det
    rw [newtonTrace1, hp2, hp3, hp1] at hrec1
    rw [newtonTrace1] at hrec2
    have hpair := hrec1.symm.trans hrec2
    exact ⟨hp1, congrArg (fun t => t.2.1) hpair, congrArg (fun t => t.2.2) hpair⟩
end SatakeCharZeroField

section SatakeNormedField
variable {L : Type*} [NormedField L]

/-- Tempered unit-circle condition `‖a₁‖ = 1 ∧ ‖a₂‖ = 1 ∧ ‖a₃‖ = 1` over a normed field `L`. -/
def IsTemperedSatake3 (a₁ a₂ a₃ : L) : Prop := ‖a₁‖ = 1 ∧ ‖a₂‖ = 1 ∧ ‖a₃‖ = 1
private theorem one_sub_norm_le_norm_one_sub_mul {a x : L} (ha : ‖a‖ = 1) :
    1 - ‖x‖ ≤ ‖1 - a * x‖ := by
  have hsum : ‖(1 : L)‖ ≤ ‖1 - a * x‖ + ‖a * x‖ :=
    (congrArg norm (by ring : (1 : L) = (1 - a * x) + a * x)).trans_le (norm_add_le _ _)
  rw [norm_one, norm_mul, ha, one_mul] at hsum
  linarith
/-- Quantitative unit-disk lower bound `(1 - ‖x‖)³ ≤ ‖P(x)‖` for tempered Satake parameters. -/
theorem one_sub_norm_cube_le_norm_eval_satakePoly3 (a₁ a₂ a₃ x : L)
    (htemp : IsTemperedSatake3 a₁ a₂ a₃) (hx : ‖x‖ < 1) :
    (1 - ‖x‖) ^ 3 ≤ ‖(satakePoly3 a₁ a₂ a₃).eval x‖ := by
  rcases htemp with ⟨ha₁, ha₂, ha₃⟩
  have hpos : 0 ≤ 1 - ‖x‖ := by linarith
  have hm12 : (1 - ‖x‖) * (1 - ‖x‖) ≤ ‖1 - a₁ * x‖ * ‖1 - a₂ * x‖ :=
    mul_le_mul (one_sub_norm_le_norm_one_sub_mul ha₁)
      (one_sub_norm_le_norm_one_sub_mul ha₂) hpos (by positivity)
  have hm123 : (1 - ‖x‖) * (1 - ‖x‖) * (1 - ‖x‖) ≤
      (‖1 - a₁ * x‖ * ‖1 - a₂ * x‖) * ‖1 - a₃ * x‖ :=
    mul_le_mul hm12 (one_sub_norm_le_norm_one_sub_mul ha₃) hpos (by positivity)
  rw [eval_satakePoly3, norm_mul, norm_mul]
  exact (by ring : (1 - ‖x‖) ^ 3 = (1 - ‖x‖) * (1 - ‖x‖) * (1 - ‖x‖)).trans_le hm123
/-- Tempered unit-circle nonvanishing: `‖aᵢ‖ = 1` and `‖x‖ < 1` imply `P_{(a₁,a₂,a₃)}(x) ≠ 0`. -/
theorem satakePoly3_eval_ne_zero_of_norm_lt_one (a₁ a₂ a₃ x : L)
    (htemp : IsTemperedSatake3 a₁ a₂ a₃) (hx : ‖x‖ < 1) :
    (satakePoly3 a₁ a₂ a₃).eval x ≠ 0 := by
  intro hzero
  have hlow := one_sub_norm_cube_le_norm_eval_satakePoly3 a₁ a₂ a₃ x htemp hx
  rw [hzero, norm_zero] at hlow
  linarith [pow_pos (by linarith : 0 < 1 - ‖x‖) 3]
end SatakeNormedField

/-! ### 2. Weakly Compatible 3-Dimensional Polarized Galois Families and Embedding Independence -/

/-- Pure-data specification of a 3-dimensional weakly compatible polarized Galois family. -/
structure CompatibleFamily3Spec (K : Type*) where
  /-- Finite set `S_bad` of ramified primes outside which the family is unramified. -/
  badPrimes : Finset ℕ
  /-- Prime-indexed Frobenius polynomial coefficients `p ↦ (c₁(p), c₂(p), c₃(p)) ∈ K³`. -/
  frobCoeffs : ℕ → K × K × K
  /-- Ordered Hodge-Tate weight profile `(h₁, h₂, h₃) ∈ ℤ³`. -/
  hodgeWeights : ℤ × ℤ × ℤ
  /-- Multiplier character Frobenius values `p ↦ μ(p) ∈ K`. -/
  multiplierCoeff : ℕ → K
  /-- Complex-conjugation polarization parity sign `η ∈ {-1, 1}`. -/
  paritySign : ℤ

/-- Concrete `(ℓ, ι)`-adic 3-dimensional Frobenius member over `Ω`. -/
structure FrobeniusMember3 (Ω : Type*) where
  /-- Rational prime `ℓ` of the member representation. -/
  primeL : ℕ
  /-- Prime-indexed `3 × 3` Frobenius matrices `p ↦ F_{ℓ, p}`. -/
  frobMatrix : ℕ → Matrix (Fin 3) (Fin 3) Ω
  /-- Member Hodge-Tate weight triple `(h₁, h₂, h₃)`. -/
  memberWeights : ℤ × ℤ × ℤ
  /-- Member polarization parity sign. -/
  memberParity : ℤ

section CompatibleFamilyPredicates
variable {K Ω : Type*} [CommRing K] [CommRing Ω]

/-- Canonical `K[X]` Frobenius polynomial `1 - c₁(p) X + c₂(p) X² - c₃(p) X³` of a family `F`. -/
noncomputable def familyFrobPoly3 (F : CompatibleFamily3Spec K) (p : ℕ) : Polynomial K :=
  satakeCoeffPoly3 (F.frobCoeffs p).1 (F.frobCoeffs p).2.1 (F.frobCoeffs p).2.2
/-- Scalar extension of a `FrobeniusMember3` along a ring homomorphism `ι : K →+* Ω`. -/
def mapFrobeniusMember3 (ι : K →+* Ω) (M : FrobeniusMember3 K) : FrobeniusMember3 Ω where
  primeL := M.primeL
  frobMatrix p := (M.frobMatrix p).map ι
  memberWeights := M.memberWeights
  memberParity := M.memberParity
/-- Identity ring homomorphism acts trivially on `FrobeniusMember3`. -/
@[scoped simp] theorem mapFrobeniusMember3_id (M : FrobeniusMember3 K) :
    mapFrobeniusMember3 (RingHom.id K) M = M := by
  cases M
  simp only [mapFrobeniusMember3]
  congr
/-- Constructor for a diagonal `FrobeniusMember3` from eigenvalue triples. -/
def mkDiagFrobMember3 (ℓ : ℕ) (eigs : ℕ → Ω × Ω × Ω) (wts : ℤ × ℤ × ℤ)
    (sgn : ℤ) : FrobeniusMember3 Ω where
  primeL := ℓ
  frobMatrix p := Matrix.diagonal ![(eigs p).1, (eigs p).2.1, (eigs p).2.2]
  memberWeights := wts
  memberParity := sgn
/-- Reverse characteristic polynomial of `mkDiagFrobMember3` at `p` equals `satakePoly3`. -/
@[scoped simp] theorem revCharPoly3_mkDiagFrobMember3 (ℓ p : ℕ) (eigs : ℕ → Ω × Ω × Ω)
    (wts : ℤ × ℤ × ℤ) (sgn : ℤ) :
    revCharPoly3 ((mkDiagFrobMember3 ℓ eigs wts sgn).frobMatrix p) =
      satakePoly3 (eigs p).1 (eigs p).2.1 (eigs p).2.2 := by
  rw [mkDiagFrobMember3, revCharPoly3_diagonal]
/-- Local compatibility at `p` along `ι : K →+* Ω`: `det(I₃ - X F_{ℓ,p}) = ι(P_{F,p}(X))`. -/
def IsCompatibleMemberAtPrime (ι : K →+* Ω) (F : CompatibleFamily3Spec K)
    (M : FrobeniusMember3 Ω) (p : ℕ) : Prop :=
  revCharPoly3 (M.frobMatrix p) = (familyFrobPoly3 F p).map ι
/-- Global member compatibility along `ι : K →+* Ω` at all primes `p ∉ S_bad ∪ {ℓ}`. -/
def IsCompatibleMember3 (ι : K →+* Ω) (F : CompatibleFamily3Spec K)
    (M : FrobeniusMember3 Ω) : Prop :=
  M.memberWeights = F.hodgeWeights ∧ M.memberParity = F.paritySign ∧
    ∀ p : ℕ, Nat.Prime p → p ∉ insert M.primeL F.badPrimes → IsCompatibleMemberAtPrime ι F M p
/-- Strict regular self-dual 3-dimensional Hodge-Tate weight triple predicate. -/
def IsStrictSelfDualWeights3 (w : ℤ × ℤ × ℤ) : Prop :=
  w.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧ w.1 + w.2.2 = 2 * w.2.1
/-- Unfolding characterization of `IsStrictSelfDualWeights3`. -/
@[scoped simp] theorem isStrictSelfDualWeights3_iff (w : ℤ × ℤ × ℤ) :
    IsStrictSelfDualWeights3 w ↔ w.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧ w.1 + w.2.2 = 2 * w.2.1 := Iff.rfl
/-- Local polarized Frobenius coefficient reciprocity at a good prime `p`. -/
def HasPolarizedCoeffAt3 (F : CompatibleFamily3Spec K) (p : ℕ) : Prop :=
  F.multiplierCoeff p ≠ 0 ∧ (F.frobCoeffs p).2.2 ≠ 0 ∧
    (F.frobCoeffs p).2.1 * F.multiplierCoeff p =
      (F.frobCoeffs p).1 * (F.frobCoeffs p).2.2 ∧
    (F.frobCoeffs p).2.2 ^ 2 = F.multiplierCoeff p ^ 3
/-- Unfolding characterization of `HasPolarizedCoeffAt3`. -/
@[scoped simp] theorem hasPolarizedCoeffAt3_iff (F : CompatibleFamily3Spec K) (p : ℕ) :
    HasPolarizedCoeffAt3 F p ↔ F.multiplierCoeff p ≠ 0 ∧ (F.frobCoeffs p).2.2 ≠ 0 ∧
      (F.frobCoeffs p).2.1 * F.multiplierCoeff p = (F.frobCoeffs p).1 * (F.frobCoeffs p).2.2 ∧
      (F.frobCoeffs p).2.2 ^ 2 = F.multiplierCoeff p ^ 3 := Iff.rfl
/-- Polarized weakly compatible 3-dimensional family predicate (BLGGT §5.1). -/
def IsPolarizedCompatibleFamily3 (F : CompatibleFamily3Spec K)
    (members : ℕ → FrobeniusMember3 K) : Prop :=
  IsStrictSelfDualWeights3 F.hodgeWeights ∧
    (F.paritySign = 1 ∨ F.paritySign = -1) ∧
    (∀ p : ℕ, Nat.Prime p → p ∉ F.badPrimes → HasPolarizedCoeffAt3 F p) ∧
    ∀ ℓ : ℕ, Nat.Prime ℓ →
      (members ℓ).primeL = ℓ ∧ IsCompatibleMember3 (RingHom.id K) F (members ℓ)
/-- Scalar extension preserves local Frobenius compatibility along any `ι : K →+* Ω`. -/
theorem isCompatibleMemberAtPrime_map (ι : K →+* Ω) (F : CompatibleFamily3Spec K)
    (M : FrobeniusMember3 K) (p : ℕ) (hp : IsCompatibleMemberAtPrime (RingHom.id K) F M p) :
    IsCompatibleMemberAtPrime ι F (mapFrobeniusMember3 ι M) p := by
  rw [IsCompatibleMemberAtPrime] at hp ⊢
  rw [Polynomial.map_id] at hp
  change revCharPoly3 ((M.frobMatrix p).map ι) = (familyFrobPoly3 F p).map ι
  rw [revCharPoly3_map, hp]
/-- Scalar extension preserves global member compatibility along any `ι : K →+* Ω`. -/
theorem isCompatibleMember3_map (ι : K →+* Ω) (F : CompatibleFamily3Spec K)
    (M : FrobeniusMember3 K) (hM : IsCompatibleMember3 (RingHom.id K) F M) :
    IsCompatibleMember3 ι F (mapFrobeniusMember3 ι M) := by
  rcases hM with ⟨hw, hs, hloc⟩
  exact ⟨hw, hs, fun p hp hpnot => isCompatibleMemberAtPrime_map ι F M p (hloc p hp hpnot)⟩
/-- Injectivity of `Polynomial.map ι` uniquely recovers `familyFrobPoly3 F p`. -/
theorem familyFrobPoly3_unique_of_injective {ι : K →+* Ω} (hι : Function.Injective ι)
    {F₁ F₂ : CompatibleFamily3Spec K} {M : FrobeniusMember3 Ω} {p : ℕ}
    (h₁ : IsCompatibleMemberAtPrime ι F₁ M p) (h₂ : IsCompatibleMemberAtPrime ι F₂ M p) :
    familyFrobPoly3 F₁ p = familyFrobPoly3 F₂ p := by
  apply Polynomial.map_injective ι hι
  rw [← h₁, ← h₂]
/-- Independence of prime `ℓ` and embedding `ι`: any two pushed members lift `familyFrobPoly3 F p`
at every good prime `p ∉ S_bad ∪ {ℓ₁, ℓ₂}`. -/
theorem compatibleFamily_frobPoly_indep {Ω₂ : Type*} [CommRing Ω₂]
    (ι₁ : K →+* Ω) (ι₂ : K →+* Ω₂) {F : CompatibleFamily3Spec K}
    {members : ℕ → FrobeniusMember3 K} (hF : IsPolarizedCompatibleFamily3 F members)
    {ℓ₁ ℓ₂ p : ℕ} (hℓ₁ : Nat.Prime ℓ₁) (hℓ₂ : Nat.Prime ℓ₂) (hp : Nat.Prime p)
    (hp₁ : p ∉ insert ℓ₁ F.badPrimes) (hp₂ : p ∉ insert ℓ₂ F.badPrimes) :
    revCharPoly3 ((mapFrobeniusMember3 ι₁ (members ℓ₁)).frobMatrix p) =
        (familyFrobPoly3 F p).map ι₁ ∧
      revCharPoly3 ((mapFrobeniusMember3 ι₂ (members ℓ₂)).frobMatrix p) =
        (familyFrobPoly3 F p).map ι₂ := by
  have hm₁ := hF.2.2.2 ℓ₁ hℓ₁
  have hm₂ := hF.2.2.2 ℓ₂ hℓ₂
  exact ⟨(isCompatibleMember3_map ι₁ F (members ℓ₁) hm₁.2).2.2 p hp
      (by simpa only [mapFrobeniusMember3, hm₁.1] using hp₁),
    (isCompatibleMember3_map ι₂ F (members ℓ₂) hm₂.2).2.2 p hp
      (by simpa only [mapFrobeniusMember3, hm₂.1] using hp₂)⟩
end CompatibleFamilyPredicates

/-! ### 3. Jacquet-Shalika Strong Multiplicity One and Cebotarev Frobenius Rigidity on `GL_3` -/

/-- Pure-data specification of a polarized automorphic Satake packet `π` on `GL_3` over `K`. -/
structure AutomorphicPacket3Spec (K : Type*) where
  /-- Finite set `S_π` of primes where `π` is ramified. -/
  ramifiedPrimes : Finset ℕ
  /-- Unramified Satake parameter triples `p ↦ (a₁(p), a₂(p), a₃(p)) ∈ K³`. -/
  satakeParams : ℕ → K × K × K
  /-- Regular algebraic infinity weight profile `(h₁, h₂, h₃) ∈ ℤ³`. -/
  infWeights : ℤ × ℤ × ℤ
  /-- Multiplier character values `p ↦ μ_π(p) ∈ K`. -/
  centralMult : ℕ → K
  /-- Polarized duality sign `η_π ∈ {-1, 1}`. -/
  dualSign : ℤ

section StrongMultiplicityOne
variable {K Ω : Type*} [CommRing K] [CommRing Ω]

/-- Local Satake Hecke polynomial `P_π(p)(X) = (1 - a₁(p) X)(1 - a₂(p) X)(1 - a₃(p) X)`. -/
noncomputable def satakeHeckePoly (π : AutomorphicPacket3Spec K) (p : ℕ) : Polynomial K :=
  satakePoly3 (π.satakeParams p).1 (π.satakeParams p).2.1 (π.satakeParams p).2.2
/-- First Hecke power-sum trace `a₁(p) + a₂(p) + a₃(p)` of an automorphic packet `π` at `p`. -/
def automorphicTrace1 (π : AutomorphicPacket3Spec K) (p : ℕ) : K :=
  (π.satakeParams p).1 + (π.satakeParams p).2.1 + (π.satakeParams p).2.2
/-- Second Hecke power-sum trace `a₁(p)² + a₂(p)² + a₃(p)²` of `π` at `p`. -/
def automorphicTrace2 (π : AutomorphicPacket3Spec K) (p : ℕ) : K :=
  (π.satakeParams p).1 ^ 2 + (π.satakeParams p).2.1 ^ 2 + (π.satakeParams p).2.2 ^ 2
/-- Third Hecke power-sum trace `a₁(p)³ + a₂(p)³ + a₃(p)³` of `π` at `p`. -/
def automorphicTrace3 (π : AutomorphicPacket3Spec K) (p : ℕ) : K :=
  (π.satakeParams p).1 ^ 3 + (π.satakeParams p).2.1 ^ 3 + (π.satakeParams p).2.2 ^ 3
/-- Automorphic matching predicate for `FrobeniusMember3 Ω` against `AutomorphicPacket3Spec K`. -/
def IsAutomorphicMember3 (ι : K →+* Ω) (badSet : Finset ℕ) (π : AutomorphicPacket3Spec K)
    (M : FrobeniusMember3 Ω) : Prop :=
  M.memberWeights = π.infWeights ∧ M.memberParity = π.dualSign ∧
    ∀ p : ℕ, Nat.Prime p → p ∉ insert M.primeL (badSet ∪ π.ramifiedPrimes) →
      revCharPoly3 (M.frobMatrix p) = (satakeHeckePoly π p).map ι
/-- Jacquet-Shalika outside-finite-set uniqueness predicate on a class `C` of `GL_3` packets. -/
def IsStrongMultOneClass3 (C : Set (AutomorphicPacket3Spec K)) : Prop :=
  ∀ ⦃π₁ : AutomorphicPacket3Spec K⦄, π₁ ∈ C → ∀ ⦃π₂ : AutomorphicPacket3Spec K⦄, π₂ ∈ C →
    ∀ S : Finset ℕ,
      (∀ p : ℕ, Nat.Prime p → p ∉ S → satakeHeckePoly π₁ p = satakeHeckePoly π₂ p) → π₁ = π₂
/-- Strong Multiplicity One local-factor extraction across all primes `q` (including `q ∈ S`). -/
theorem strong_mult_one_local_extraction {C : Set (AutomorphicPacket3Spec K)}
    (hJS : IsStrongMultOneClass3 C) {π₁ π₂ : AutomorphicPacket3Spec K}
    (hπ₁ : π₁ ∈ C) (hπ₂ : π₂ ∈ C) (S : Finset ℕ)
    (hagree : ∀ p : ℕ, Nat.Prime p → p ∉ S → satakeHeckePoly π₁ p = satakeHeckePoly π₂ p) :
    π₁ = π₂ ∧ (∀ q : ℕ, satakeHeckePoly π₁ q = satakeHeckePoly π₂ q) ∧
      π₁.infWeights = π₂.infWeights ∧ π₁.dualSign = π₂.dualSign := by
  have heq : π₁ = π₂ := hJS hπ₁ hπ₂ S hagree
  subst heq
  exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
/-- Transfer of Frobenius characteristic polynomials outside `S_bad ∪ S_π ∪ {ℓ₀, ℓ}` from `ℓ₀`. -/
theorem frob_poly_transfer_away_from_anchor (ι : K →+* Ω)
    {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    (hF : IsPolarizedCompatibleFamily3 F members)
    {π : AutomorphicPacket3Spec K} {ℓ₀ ℓ : ℕ} (hℓ₀ : Nat.Prime ℓ₀) (hℓ : Nat.Prime ℓ)
    (hmatch₀ : IsAutomorphicMember3 (RingHom.id K) F.badPrimes π (members ℓ₀)) :
    ∀ p : ℕ, Nat.Prime p → p ∉ insert ℓ (insert ℓ₀ (F.badPrimes ∪ π.ramifiedPrimes)) →
      revCharPoly3 ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) =
        (satakeHeckePoly π p).map ι := by
  intro p hp hnot
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hnot
  rcases hnot with ⟨hp_ne_ℓ, hp_ne_ℓ₀, hp_not_bad, hp_not_ram⟩
  have hm₀ := hF.2.2.2 ℓ₀ hℓ₀
  have hmℓ := hF.2.2.2 ℓ hℓ
  have hcomp₀ := hm₀.2.2.2 p hp (by simp [hm₀.1, hp_ne_ℓ₀, hp_not_bad])
  rw [IsCompatibleMemberAtPrime, Polynomial.map_id] at hcomp₀
  have haut₀ := hmatch₀.2.2 p hp (by simp [hm₀.1, hp_ne_ℓ₀, hp_not_bad, hp_not_ram])
  rw [Polynomial.map_id] at haut₀
  have hcℓ := (isCompatibleMember3_map ι F (members ℓ) hmℓ.2).2.2 p hp
    (by simp [mapFrobeniusMember3, hmℓ.1, hp_ne_ℓ, hp_not_bad])
  rw [IsCompatibleMemberAtPrime] at hcℓ
  rw [hcℓ, hcomp₀.symm.trans haut₀]
/-- Excising `ℓ₀` via a second distinct prime `ℓ₂ ≠ ℓ₀` and Jacquet-Shalika strong multiplicity
one: `π₁ = π₂` and EVERY `(ℓ, ι)`-member is automorphic outside `S_bad ∪ S_{π₁} ∪ {ℓ}`. -/
theorem frob_poly_transfer_via_second_prime (ι : K →+* Ω)
    {C : Set (AutomorphicPacket3Spec K)} (hJS : IsStrongMultOneClass3 C)
    {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    (hF : IsPolarizedCompatibleFamily3 F members)
    {π₁ π₂ : AutomorphicPacket3Spec K} (hπ₁ : π₁ ∈ C) (hπ₂ : π₂ ∈ C)
    {ℓ₀ ℓ₂ ℓ : ℕ} (hℓ₀ : Nat.Prime ℓ₀) (hℓ₂ : Nat.Prime ℓ₂) (hℓ : Nat.Prime ℓ) (hne : ℓ₀ ≠ ℓ₂)
    (hmatch₀ : IsAutomorphicMember3 (RingHom.id K) F.badPrimes π₁ (members ℓ₀))
    (hmatch₂ : IsAutomorphicMember3 (RingHom.id K) F.badPrimes π₂ (members ℓ₂)) :
    π₁ = π₂ ∧ IsAutomorphicMember3 ι F.badPrimes π₁ (mapFrobeniusMember3 ι (members ℓ)) := by
  have hm₀ := hF.2.2.2 ℓ₀ hℓ₀
  have hm₂ := hF.2.2.2 ℓ₂ hℓ₂
  have hmℓ := hF.2.2.2 ℓ hℓ
  let S_exc : Finset ℕ :=
    insert ℓ₀ (insert ℓ₂ (F.badPrimes ∪ π₁.ramifiedPrimes ∪ π₂.ramifiedPrimes))
  have hπeq : π₁ = π₂ := by
    apply hJS hπ₁ hπ₂ S_exc
    intro p hp hpnot
    simp only [S_exc, Finset.mem_insert, Finset.mem_union, not_or] at hpnot
    rcases hpnot with ⟨hp0, hp2, ⟨⟨hpbad, hpr1⟩, hpr2⟩⟩
    have hc0 := hm₀.2.2.2 p hp (by simp [hm₀.1, hp0, hpbad])
    have hc2 := hm₂.2.2.2 p hp (by simp [hm₂.1, hp2, hpbad])
    rw [IsCompatibleMemberAtPrime, Polynomial.map_id] at hc0 hc2
    have ha0 := hmatch₀.2.2 p hp (by simp [hm₀.1, hp0, hpbad, hpr1])
    have ha2 := hmatch₂.2.2 p hp (by simp [hm₂.1, hp2, hpbad, hpr2])
    rw [Polynomial.map_id] at ha0 ha2
    exact ha0.symm.trans (hc0.trans (hc2.symm.trans ha2))
  subst hπeq
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (members ℓ).memberWeights = π₁.infWeights
    rw [hmℓ.2.1, ← hm₀.2.1, hmatch₀.1]
  · change (members ℓ).memberParity = π₁.dualSign
    rw [hmℓ.2.2.1, ← hm₀.2.2.1, hmatch₀.2.1]
  · intro p hp hpnot
    change p ∉ insert (members ℓ).primeL (F.badPrimes ∪ π₁.ramifiedPrimes) at hpnot
    rw [hmℓ.1] at hpnot
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hpnot
    rcases hpnot with ⟨hp_ne_ℓ, hp_not_bad, hp_not_r1⟩
    by_cases hp0 : p = ℓ₀
    · subst hp0
      have hc2 := hm₂.2.2.2 p hp (by simp [hm₂.1, hne, hp_not_bad])
      have ha2 := hmatch₂.2.2 p hp (by simp [hm₂.1, hne, hp_not_bad, hp_not_r1])
      rw [IsCompatibleMemberAtPrime, Polynomial.map_id] at hc2
      rw [Polynomial.map_id] at ha2
      have hcℓ := (isCompatibleMember3_map ι F (members ℓ) hmℓ.2).2.2 p hp
        (by simp [mapFrobeniusMember3, hmℓ.1, hp_ne_ℓ, hp_not_bad])
      rw [IsCompatibleMemberAtPrime] at hcℓ
      rw [hcℓ, hc2.symm.trans ha2]
    · apply frob_poly_transfer_away_from_anchor ι hF hℓ₀ hℓ hmatch₀ p hp
      simp [hp_ne_ℓ, hp0, hp_not_bad, hp_not_r1]
end StrongMultiplicityOne

section CebotarevTraceRigidity
variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `revCharPoly3 F_p = satakeHeckePoly π p` iff the first
three power-sum traces of `F_p` match the Hecke power traces of `π` at `p`. -/
theorem revCharPoly3_eq_satakeHeckePoly_iff_traces (F_p : Matrix (Fin 3) (Fin 3) K)
    (π : AutomorphicPacket3Spec K) (p : ℕ) :
    revCharPoly3 F_p = satakeHeckePoly π p ↔
      F_p.trace = automorphicTrace1 π p ∧ (F_p ^ 2).trace = automorphicTrace2 π p ∧
        (F_p ^ 3).trace = automorphicTrace3 π p := by
  let D : Matrix (Fin 3) (Fin 3) K :=
    Matrix.diagonal ![(π.satakeParams p).1, (π.satakeParams p).2.1, (π.satakeParams p).2.2]
  have hD : satakeHeckePoly π p = revCharPoly3 D := by rw [satakeHeckePoly, revCharPoly3_diagonal]
  have hcoeff : satakeCoeffPoly3 D.trace (matrixQuadSym3 D) D.det =
      satakeCoeffPoly3 (satakeElemSym1 (π.satakeParams p).1 (π.satakeParams p).2.1
          (π.satakeParams p).2.2)
        (satakeElemSym2 (π.satakeParams p).1 (π.satakeParams p).2.1 (π.satakeParams p).2.2)
        (satakeElemSym3 (π.satakeParams p).1 (π.satakeParams p).2.1 (π.satakeParams p).2.2) := by
    rw [← revCharPoly3_eq_satakeCoeffPoly3, revCharPoly3_diagonal, satakePoly3_eq_satakeCoeffPoly3]
  rcases satakeCoeffPoly3_ext_iff.mp hcoeff with ⟨hd1, hq, hdet⟩
  have hnt := newtonTraces_satakeElemSym (π.satakeParams p).1 (π.satakeParams p).2.1
    (π.satakeParams p).2.2
  rw [hD, revCharPoly3_eq_iff_power_traces_eq, matrix_trace_sq_eq D, matrix_trace_cube_eq D,
    hd1, hq, hdet, hnt.2.1, hnt.2.2, satakeElemSym1, ← automorphicTrace1, ← automorphicTrace2,
    ← automorphicTrace3]
end CebotarevTraceRigidity

/-! ### 4. BLGGT §5.1–5.3 and Thorne Theorem 7.5 Prime-Switching Upgrade Theorem -/

/-- Pure-data automorphy-lifting anchor specification at a single good prime `ℓ₀`. -/
structure AnchorAutomorphyLift3Spec (K : Type*) where
  /-- Good crystalline anchor prime `ℓ₀` where `R = 𝕋` modularity lifting applies. -/
  anchorPrime : ℕ
  /-- Adequacy prime threshold (`11 > 2(3 + 1) = 8` for `d = 3`). -/
  adequacyBound : ℕ
  /-- Polarized regular algebraic automorphic packet `π` matching `r_{ℓ₀}`. -/
  anchorPacket : AutomorphicPacket3Spec K
  /-- Crystalline `φ`-Frobenius `3 × 3` matrix at the good prime `ℓ₀`. -/
  anchorFrobAtL0 : Matrix (Fin 3) (Fin 3) K

/-- Pure-data two-step prime-switching specification linking `sourcePrime` to `anchorSpec`. -/
structure PrimeSwitch3Spec (K : Type*) where
  /-- Target/source prime `ℓ₁` (potentially failing residual adequacy or crystallinity). -/
  sourcePrime : ℕ
  /-- Automorphy-lifting anchor specification at `ℓ₀`. -/
  anchorSpec : AnchorAutomorphyLift3Spec K
  /-- Auxiliary compatible family bridging weights or congruences at `ℓ₀`. -/
  auxFamily : CompatibleFamily3Spec K

section PrimeSwitchingUpgrade

/-- Adequacy threshold `11 ≤ B ≤ ℓ₀` and Fontaine-Laffaille range `h₃ - h₁ ≤ ℓ₀ - 2` at `ℓ₀`. -/
def IsGoodFLAnchorPrime3 {K : Type*} (F : CompatibleFamily3Spec K)
    (A : AnchorAutomorphyLift3Spec K) : Prop :=
  11 ≤ A.adequacyBound ∧ A.adequacyBound ≤ A.anchorPrime ∧
    F.hodgeWeights.2.2 - F.hodgeWeights.1 ≤ (A.anchorPrime : ℤ) - 2
/-- Unfolding characterization of `IsGoodFLAnchorPrime3`. -/
@[scoped simp] theorem isGoodFLAnchorPrime3_iff {K : Type*} (F : CompatibleFamily3Spec K)
    (A : AnchorAutomorphyLift3Spec K) :
    IsGoodFLAnchorPrime3 F A ↔ 11 ≤ A.adequacyBound ∧ A.adequacyBound ≤ A.anchorPrime ∧
      F.hodgeWeights.2.2 - F.hodgeWeights.1 ≤ (A.anchorPrime : ℤ) - 2 := Iff.rfl
/-- Automorphic and crystalline Frobenius polynomial matching at the anchor prime `ℓ₀`. -/
def IsAnchorLocalMatch3 {K : Type*} [CommRing K] (F : CompatibleFamily3Spec K)
    (M₀ : FrobeniusMember3 K) (A : AnchorAutomorphyLift3Spec K) : Prop :=
  IsAutomorphicMember3 (RingHom.id K) F.badPrimes A.anchorPacket M₀ ∧
    revCharPoly3 A.anchorFrobAtL0 = familyFrobPoly3 F A.anchorPrime ∧
    revCharPoly3 A.anchorFrobAtL0 = satakeHeckePoly A.anchorPacket A.anchorPrime
/-- Unfolding characterization of `IsAnchorLocalMatch3`. -/
@[scoped simp] theorem isAnchorLocalMatch3_iff {K : Type*} [CommRing K]
    (F : CompatibleFamily3Spec K) (M₀ : FrobeniusMember3 K) (A : AnchorAutomorphyLift3Spec K) :
    IsAnchorLocalMatch3 F M₀ A ↔
      IsAutomorphicMember3 (RingHom.id K) F.badPrimes A.anchorPacket M₀ ∧
      revCharPoly3 A.anchorFrobAtL0 = familyFrobPoly3 F A.anchorPrime ∧
      revCharPoly3 A.anchorFrobAtL0 = satakeHeckePoly A.anchorPacket A.anchorPrime := Iff.rfl
/-- Adequacy, Fontaine-Laffaille weight regularity, and `R = 𝕋` crystalline matching at `ℓ₀`. -/
def IsAdequateAnchor3 {K : Type*} [CommRing K] (F : CompatibleFamily3Spec K)
    (M₀ : FrobeniusMember3 K) (A : AnchorAutomorphyLift3Spec K) : Prop :=
  Nat.Prime A.anchorPrime ∧ M₀.primeL = A.anchorPrime ∧
    A.anchorPrime ∉ F.badPrimes ∪ A.anchorPacket.ramifiedPrimes ∧
    IsGoodFLAnchorPrime3 F A ∧ IsAnchorLocalMatch3 F M₀ A
/-- Two-step prime-switching readiness predicate for `PrimeSwitch3Spec`. -/
def IsSwitchReady3 {K : Type*} [CommRing K] (F : CompatibleFamily3Spec K)
    (members : ℕ → FrobeniusMember3 K) (S : PrimeSwitch3Spec K) : Prop :=
  Nat.Prime S.sourcePrime ∧ IsPolarizedCompatibleFamily3 F members ∧
    S.auxFamily.paritySign = F.paritySign ∧
    S.auxFamily.hodgeWeights.2.2 - S.auxFamily.hodgeWeights.1 ≤
      (S.anchorSpec.anchorPrime : ℤ) - 2 ∧
    IsAdequateAnchor3 F (members S.anchorSpec.anchorPrime) S.anchorSpec
/-- From an adequate crystalline anchor `ℓ₀`, `familyFrobPoly3 F p` equals `satakeHeckePoly` at
every prime `p ∉ S_bad ∪ S_π` (including `p = ℓ₀`). -/
theorem familyFrobPoly3_eq_of_anchor {K : Type*} [CommRing K]
    {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    (hF : IsPolarizedCompatibleFamily3 F members)
    {A : AnchorAutomorphyLift3Spec K} (hA : IsAdequateAnchor3 F (members A.anchorPrime) A)
    {p : ℕ} (hp : Nat.Prime p) (hpnot : p ∉ F.badPrimes ∪ A.anchorPacket.ramifiedPrimes) :
    familyFrobPoly3 F p = satakeHeckePoly A.anchorPacket p := by
  by_cases hp0 : p = A.anchorPrime
  · subst hp0
    exact hA.2.2.2.2.2.1.symm.trans hA.2.2.2.2.2.2
  · have hm₀ := hF.2.2.2 A.anchorPrime hA.1
    simp only [Finset.mem_union, not_or] at hpnot
    have hc₀ := hm₀.2.2.2 p hp (by simp [hm₀.1, hp0, hpnot.1])
    have ha₀ := hA.2.2.2.2.1.2.2 p hp (by simp [hm₀.1, hp0, hpnot.1, hpnot.2])
    rw [IsCompatibleMemberAtPrime, Polynomial.map_id] at hc₀
    rw [Polynomial.map_id] at ha₀
    exact hc₀.symm.trans ha₀
/-- **Main Prime-Switching Automorphy Upgrade Theorem (BLGGT §5.1–5.3 & Thorne Theorem 7.5)**:
an adequate crystalline anchor `A` at `ℓ₀` upgrades EVERY prime `ℓ` and EVERY characteristic-zero
embedding `ι : K →+* Ω` on Frobenius polynomials, Newton-Girard traces, weights, and parity. -/
theorem blggt_thorne_prime_switching_upgrade3 {K Ω : Type*} [Field K] [Field Ω] [CharZero Ω]
    (ι : K →+* Ω) {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    (hF : IsPolarizedCompatibleFamily3 F members)
    {A : AnchorAutomorphyLift3Spec K} (hA : IsAdequateAnchor3 F (members A.anchorPrime) A)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    IsAutomorphicMember3 ι F.badPrimes A.anchorPacket (mapFrobeniusMember3 ι (members ℓ)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∉ insert ℓ (F.badPrimes ∪ A.anchorPacket.ramifiedPrimes) →
        ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p).trace =
            ι (automorphicTrace1 A.anchorPacket p) ∧
          (((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) ^ 2).trace =
            ι (automorphicTrace2 A.anchorPacket p) ∧
          (((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) ^ 3).trace =
            ι (automorphicTrace3 A.anchorPacket p)) ∧
      (ℓ ≠ A.anchorPrime →
        revCharPoly3 ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix A.anchorPrime) =
          (satakeHeckePoly A.anchorPacket A.anchorPrime).map ι) := by
  have hm₀ := hF.2.2.2 A.anchorPrime hA.1
  have hmℓ := hF.2.2.2 ℓ hℓ
  have haut : IsAutomorphicMember3 ι F.badPrimes A.anchorPacket
      (mapFrobeniusMember3 ι (members ℓ)) := by
    refine ⟨hmℓ.2.1.trans (hm₀.2.1.symm.trans hA.2.2.2.2.1.1),
      hmℓ.2.2.1.trans (hm₀.2.2.1.symm.trans hA.2.2.2.2.1.2.1), fun p hp hpnot => ?_⟩
    change p ∉ insert (members ℓ).primeL (F.badPrimes ∪ A.anchorPacket.ramifiedPrimes) at hpnot
    rw [hmℓ.1] at hpnot
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hpnot
    rcases hpnot with ⟨hp_ne_ℓ, hp_not_bad, hp_not_ram⟩
    have hfam := familyFrobPoly3_eq_of_anchor hF hA hp (by simp [hp_not_bad, hp_not_ram])
    have hcℓ := (isCompatibleMember3_map ι F (members ℓ) hmℓ.2).2.2 p hp
      (by simp [mapFrobeniusMember3, hmℓ.1, hp_ne_ℓ, hp_not_bad])
    rw [IsCompatibleMemberAtPrime] at hcℓ
    rw [hcℓ, hfam]
  refine ⟨haut, fun p hp hpnot => ?_, fun hne => ?_⟩
  · have hpoly : revCharPoly3 ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) =
        (satakeHeckePoly A.anchorPacket p).map ι :=
      haut.2.2 p hp (by simpa only [mapFrobeniusMember3, hmℓ.1] using hpnot)
    let πΩ : AutomorphicPacket3Spec Ω := {
      ramifiedPrimes := A.anchorPacket.ramifiedPrimes
      satakeParams := fun q => (ι (A.anchorPacket.satakeParams q).1,
        ι (A.anchorPacket.satakeParams q).2.1, ι (A.anchorPacket.satakeParams q).2.2)
      infWeights := A.anchorPacket.infWeights
      centralMult := fun q => ι (A.anchorPacket.centralMult q)
      dualSign := A.anchorPacket.dualSign }
    have hmap_poly : (satakeHeckePoly A.anchorPacket p).map ι = satakeHeckePoly πΩ p := by
      rw [satakeHeckePoly, satakeHeckePoly, map_satakePoly3]
    rw [hmap_poly] at hpoly
    have htr := (revCharPoly3_eq_satakeHeckePoly_iff_traces
      ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) πΩ p).mp hpoly
    simpa only [πΩ, automorphicTrace1, automorphicTrace2, automorphicTrace3, map_add,
      map_pow] using htr
  · have hanc := hA.2.2.1
    simp only [Finset.mem_union, not_or] at hanc
    exact haut.2.2 A.anchorPrime hA.1
      (by simp [mapFrobeniusMember3, hmℓ.1, hne.symm, hanc.1, hanc.2])
/-- Uniqueness of the upgraded automorphic packet under strong multiplicity one. -/
theorem prime_switching_packet_unique {K Ω : Type*} [Field K] [Field Ω] [CharZero Ω]
    (ι : K →+* Ω) {C : Set (AutomorphicPacket3Spec K)} (hJS : IsStrongMultOneClass3 C)
    {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    (hF : IsPolarizedCompatibleFamily3 F members)
    {A : AnchorAutomorphyLift3Spec K} (hA : IsAdequateAnchor3 F (members A.anchorPrime) A)
    (hmemA : A.anchorPacket ∈ C) {π' : AutomorphicPacket3Spec K} (hmem' : π' ∈ C)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (S : Finset ℕ)
    (hmatch' : ∀ p : ℕ, Nat.Prime p → p ∉ S →
      revCharPoly3 ((mapFrobeniusMember3 ι (members ℓ)).frobMatrix p) =
        (satakeHeckePoly π' p).map ι) :
    π' = A.anchorPacket := by
  have hup := (blggt_thorne_prime_switching_upgrade3 ι hF hA hℓ).1
  have hmℓ := hF.2.2.2 ℓ hℓ
  let S_all : Finset ℕ := S ∪ insert ℓ (F.badPrimes ∪ A.anchorPacket.ramifiedPrimes)
  apply hJS hmem' hmemA S_all
  intro p hp hpnot
  have h1 := hmatch' p hp (fun h => hpnot (Finset.mem_union_left _ h))
  have hp_rest : p ∉ insert ℓ (F.badPrimes ∪ A.anchorPacket.ramifiedPrimes) :=
    fun h => hpnot (Finset.mem_union_right _ h)
  have h2 := hup.2.2 p hp (by simpa only [mapFrobeniusMember3, hmℓ.1] using hp_rest)
  apply Polynomial.map_injective ι (RingHom.injective ι)
  rw [← h1, ← h2]
/-- **Two-Step Weight/Level Change Bridge (`(ℓ₁, source) → (ℓ₀, adequate) → ℓ₁`)**. -/
theorem two_step_weight_level_switch3 {K Ω : Type*} [Field K] [Field Ω] [CharZero Ω]
    (ι : K →+* Ω) {F : CompatibleFamily3Spec K} {members : ℕ → FrobeniusMember3 K}
    {S : PrimeSwitch3Spec K} (hS : IsSwitchReady3 F members S) :
    11 ≤ S.anchorSpec.anchorPrime ∧
      IsAutomorphicMember3 ι F.badPrimes S.anchorSpec.anchorPacket
        (mapFrobeniusMember3 ι (members S.sourcePrime)) ∧
      (S.sourcePrime ≠ S.anchorSpec.anchorPrime →
        revCharPoly3 ((mapFrobeniusMember3 ι (members S.sourcePrime)).frobMatrix
            S.anchorSpec.anchorPrime) =
          (satakeHeckePoly S.anchorSpec.anchorPacket S.anchorSpec.anchorPrime).map ι) := by
  rcases hS with ⟨hsrc, hF, _, _, hA⟩
  have hadq : 11 ≤ S.anchorSpec.anchorPrime := le_trans hA.2.2.2.1.1 hA.2.2.2.1.2.1
  have hup := blggt_thorne_prime_switching_upgrade3 ι hF hA hsrc
  exact ⟨hadq, hup.1, hup.2.2⟩
end PrimeSwitchingUpgrade

/-! ### 5. Closed Ground Instances and Hypothesis-Sharpness Counterexamples -/

/-- Closed ground `ℚ`-rational `Sym²`-type polarized compatible family in weights `(0, 1, 2)`. -/
def sym2StdFamily3 : CompatibleFamily3Spec ℚ :=
  { badPrimes := {2}, hodgeWeights := (0, 1, 2), multiplierCoeff := fun p => (p : ℚ) ^ 2,
    paritySign := 1,
    frobCoeffs := fun p => (1 + (p : ℚ) + (p : ℚ) ^ 2,
      (p : ℚ) + (p : ℚ) ^ 2 + (p : ℚ) ^ 3, (p : ℚ) ^ 3) }
/-- Closed ground twisted `Sym²`-type polarized family over `ℚ` in weights `(1, 3, 5)`. -/
def sym2TwistFamily3 : CompatibleFamily3Spec ℚ :=
  { badPrimes := {2, 7}, hodgeWeights := (1, 3, 5), multiplierCoeff := fun p => (p : ℚ) ^ 6,
    paritySign := -1,
    frobCoeffs := fun p => ((p : ℚ) + (p : ℚ) ^ 3 + (p : ℚ) ^ 5,
      (p : ℚ) ^ 4 + (p : ℚ) ^ 6 + (p : ℚ) ^ 8, (p : ℚ) ^ 9) }
/-- Closed ground unpolarized family over `ℚ` failing multiplier reciprocity at good primes. -/
def unpolarizedCounterFamily3 : CompatibleFamily3Spec ℚ :=
  { badPrimes := {2}, frobCoeffs := fun _ => (4, 5, 2), hodgeWeights := (0, 1, 2),
    multiplierCoeff := fun _ => 1, paritySign := 1 }
/-- Upper-triangular `3 × 3` Frobenius matrix over `ℚ` with diagonal `(1, p, p²)`. -/
def upperUnipFrobMat3 (p : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 1, 0], ![0, (p : ℚ), 1], ![0, 0, (p : ℚ) ^ 2]]
/-- Closed ground `ℓ₀ = 11` diagonal Frobenius member of `sym2StdFamily3` over `ℚ`. -/
def sym2StdMemberAt11 : FrobeniusMember3 ℚ :=
  mkDiagFrobMember3 11 (fun p => (1, (p : ℚ), (p : ℚ) ^ 2)) (0, 1, 2) 1
/-- Closed ground `ℓ₁ = 3` upper-triangular Frobenius member of `sym2StdFamily3` over `ℚ`. -/
def sym2StdUpperMemberAt3 : FrobeniusMember3 ℚ :=
  { primeL := 3, frobMatrix := upperUnipFrobMat3, memberWeights := (0, 1, 2), memberParity := 1 }
/-- Closed ground `ℓ = 3` incompatible member over `ℚ` with Frobenius trace `99` at `p = 5`. -/
def incompatibleMemberAt3 : FrobeniusMember3 ℚ :=
  mkDiagFrobMember3 3
    (fun p => if p = 5 then (97, 1, 1) else (1, (p : ℚ), (p : ℚ) ^ 2)) (0, 1, 2) 1
/-- Prime-indexed `ℚ`-rational members realizing `sym2StdFamily3`. -/
def sym2StdMemberIndexed (ℓ : ℕ) : FrobeniusMember3 ℚ :=
  if ℓ = 3 then sym2StdUpperMemberAt3
  else mkDiagFrobMember3 ℓ (fun p => (1, (p : ℚ), (p : ℚ) ^ 2)) (0, 1, 2) 1
/-- Prime-indexed `ℚ`-rational diagonal members realizing `sym2TwistFamily3`. -/
def sym2TwistMemberIndexed (ℓ : ℕ) : FrobeniusMember3 ℚ :=
  mkDiagFrobMember3 ℓ (fun p => ((p : ℚ), (p : ℚ) ^ 3, (p : ℚ) ^ 5)) (1, 3, 5) (-1)
/-- Closed ground automorphic Satake packet over `ℚ` matching `sym2StdFamily3`. -/
def sym2StdPacket3 : AutomorphicPacket3Spec ℚ :=
  { ramifiedPrimes := {2}, satakeParams := fun p => (1, (p : ℚ), (p : ℚ) ^ 2),
    infWeights := (0, 1, 2), centralMult := fun p => (p : ℚ) ^ 2, dualSign := 1 }
/-- Closed ground automorphic Satake packet over `ℚ` matching `sym2TwistFamily3`. -/
def sym2TwistPacket3 : AutomorphicPacket3Spec ℚ :=
  { ramifiedPrimes := {2, 7}, satakeParams := fun p => ((p : ℚ), (p : ℚ) ^ 3, (p : ℚ) ^ 5),
    infWeights := (1, 3, 5), centralMult := fun p => (p : ℚ) ^ 6, dualSign := -1 }
/-- Closed ground `ℓ₀ = 11` adequate crystalline automorphy anchor for `sym2StdFamily3`. -/
def sym2StdAnchor11 : AnchorAutomorphyLift3Spec ℚ :=
  { anchorPrime := 11, adequacyBound := 11, anchorPacket := sym2StdPacket3,
    anchorFrobAtL0 := Matrix.diagonal ![1, 11, 121] }
/-- Closed ground `ℓ₀ = 13` adequate crystalline automorphy anchor for `sym2TwistFamily3`. -/
def sym2TwistAnchor13 : AnchorAutomorphyLift3Spec ℚ :=
  { anchorPrime := 13, adequacyBound := 11, anchorPacket := sym2TwistPacket3,
    anchorFrobAtL0 := Matrix.diagonal ![13, 2197, 371293] }
/-- Closed ground two-step prime-switching specification `ℓ₁ = 3 → ℓ₀ = 11 → ℓ₁ = 3`. -/
def sym2Switch11To3 : PrimeSwitch3Spec ℚ :=
  { sourcePrime := 3, anchorSpec := sym2StdAnchor11, auxFamily := sym2StdFamily3 }
/-- Closed ground two-step prime-switching specification `ℓ₁ = 5 → ℓ₀ = 13 → ℓ₁ = 5`. -/
def sym2TwistSwitch13To5 : PrimeSwitch3Spec ℚ :=
  { sourcePrime := 5, anchorSpec := sym2TwistAnchor13, auxFamily := sym2TwistFamily3 }
/-- Prefix-projection evaluation of `badPrimes`, `frobCoeffs`, and `multiplierCoeff`. -/
theorem compatibleFamily3Spec_std_fields :
    CompatibleFamily3Spec.badPrimes sym2StdFamily3 = {2} ∧
      CompatibleFamily3Spec.frobCoeffs sym2StdFamily3 3 = (13, 39, 27) ∧
      CompatibleFamily3Spec.multiplierCoeff sym2StdFamily3 5 = 25 :=
  ⟨rfl, by norm_num [sym2StdFamily3], by norm_num [sym2StdFamily3]⟩
/-- Prefix-projection evaluation of `hodgeWeights` and `paritySign` on `CompatibleFamily3Spec`. -/
theorem compatibleFamily3Spec_twist_fields :
    CompatibleFamily3Spec.hodgeWeights sym2TwistFamily3 = (1, 3, 5) ∧
      CompatibleFamily3Spec.paritySign sym2TwistFamily3 = -1 ∧
      CompatibleFamily3Spec.frobCoeffs unpolarizedCounterFamily3 3 = (4, 5, 2) :=
  ⟨rfl, rfl, rfl⟩
/-- Prefix-projection evaluation of all four fields of `FrobeniusMember3`. -/
theorem frobeniusMember3_ground_fields :
    FrobeniusMember3.primeL sym2StdMemberAt11 = 11 ∧
      (FrobeniusMember3.frobMatrix sym2StdUpperMemberAt3 7) 0 1 = 1 ∧
      FrobeniusMember3.memberWeights sym2StdMemberAt11 = (0, 1, 2) ∧
      FrobeniusMember3.memberParity sym2StdUpperMemberAt3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
/-- Prefix-projection evaluation of `ramifiedPrimes`, `satakeParams`, and `centralMult`. -/
theorem automorphicPacket3Spec_std_fields :
    AutomorphicPacket3Spec.ramifiedPrimes sym2StdPacket3 = {2} ∧
      AutomorphicPacket3Spec.satakeParams sym2StdPacket3 5 = (1, 5, 25) ∧
      AutomorphicPacket3Spec.centralMult sym2StdPacket3 3 = 9 :=
  ⟨rfl, by norm_num [sym2StdPacket3], by norm_num [sym2StdPacket3]⟩
/-- Prefix-projection evaluation of `infWeights` and `dualSign` on `sym2TwistPacket3`. -/
theorem automorphicPacket3Spec_twist_fields :
    AutomorphicPacket3Spec.infWeights sym2TwistPacket3 = (1, 3, 5) ∧
      AutomorphicPacket3Spec.dualSign sym2TwistPacket3 = -1 := ⟨rfl, rfl⟩
/-- Prefix-projection evaluation of all four fields of `AnchorAutomorphyLift3Spec`. -/
theorem anchorAutomorphyLift3Spec_ground_fields :
    AnchorAutomorphyLift3Spec.anchorPrime sym2StdAnchor11 = 11 ∧
      AnchorAutomorphyLift3Spec.adequacyBound sym2TwistAnchor13 = 11 ∧
      AnchorAutomorphyLift3Spec.anchorPacket sym2StdAnchor11 = sym2StdPacket3 ∧
      (AnchorAutomorphyLift3Spec.anchorFrobAtL0 sym2StdAnchor11) 2 2 = 121 := ⟨rfl, rfl, rfl, rfl⟩
/-- Prefix-projection evaluation of all three fields of `PrimeSwitch3Spec`. -/
theorem primeSwitch3Spec_ground_fields :
    PrimeSwitch3Spec.sourcePrime sym2Switch11To3 = 3 ∧
      PrimeSwitch3Spec.anchorSpec sym2TwistSwitch13To5 = sym2TwistAnchor13 ∧
      PrimeSwitch3Spec.auxFamily sym2Switch11To3 = sym2StdFamily3 := ⟨rfl, rfl, rfl⟩
/-- Ground tempered Satake tuple over `ℝ` (`‖1‖ = 1`, `‖-1‖ = 1`) and unit-disk nonvanishing. -/
theorem ground_isTemperedSatake3_real :
    IsTemperedSatake3 (1 : ℝ) (-1 : ℝ) (1 : ℝ) ∧
      (satakePoly3 (1 : ℝ) (-1 : ℝ) (1 : ℝ)).eval (1 / 2 : ℝ) ≠ 0 := by
  have htemp : IsTemperedSatake3 (1 : ℝ) (-1 : ℝ) (1 : ℝ) := by
    rw [IsTemperedSatake3, norm_one, norm_neg, norm_one]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨htemp, ?_⟩
  apply satakePoly3_eval_ne_zero_of_norm_lt_one (1 : ℝ) (-1 : ℝ) (1 : ℝ) (1 / 2 : ℝ) htemp
  norm_num
/-- Reverse characteristic polynomial of `upperUnipFrobMat3 p` matches `sym2StdFamily3`. -/
theorem revCharPoly3_upperUnipFrobMat3 (p : ℕ) :
    revCharPoly3 (upperUnipFrobMat3 p) = familyFrobPoly3 sym2StdFamily3 p := by
  have hup : revCharPoly3 (upperUnipFrobMat3 p) = satakePoly3 1 (p : ℚ) ((p : ℚ) ^ 2) :=
    revCharPoly3_of_lower_zero (upperUnipFrobMat3 p) rfl rfl rfl
  rw [hup, satakePoly3_eq_satakeCoeffPoly3, familyFrobPoly3, satakeCoeffPoly3_ext_iff]
  dsimp only [sym2StdFamily3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
  exact ⟨by ring, by ring, by ring⟩
/-- Ground verification that `sym2StdFamily3` is a polarized weakly compatible family over `ℚ`. -/
theorem sym2StdFamily3_isPolarizedCompatible :
    IsPolarizedCompatibleFamily3 sym2StdFamily3 sym2StdMemberIndexed := by
  refine ⟨⟨by decide, by decide, by decide⟩, Or.inl rfl, ?_, ?_⟩
  · intro p hp _
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    dsimp only [sym2StdFamily3]
    exact ⟨pow_ne_zero 2 hp0, pow_ne_zero 3 hp0, by ring, by ring⟩
  · intro ℓ _
    by_cases hℓ3 : ℓ = 3
    · subst hℓ3
      simp only [sym2StdMemberIndexed, ↓reduceIte]
      refine ⟨rfl, rfl, rfl, fun p _ _ => ?_⟩
      rw [IsCompatibleMemberAtPrime, Polynomial.map_id]
      exact revCharPoly3_upperUnipFrobMat3 p
    · simp only [sym2StdMemberIndexed, hℓ3, ↓reduceIte]
      refine ⟨rfl, rfl, rfl, fun p _ _ => ?_⟩
      rw [IsCompatibleMemberAtPrime, Polynomial.map_id, revCharPoly3_mkDiagFrobMember3,
        satakePoly3_eq_satakeCoeffPoly3, familyFrobPoly3, satakeCoeffPoly3_ext_iff]
      dsimp only [sym2StdFamily3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
      exact ⟨by ring, by ring, by ring⟩
/-- Ground verification that `sym2TwistFamily3` is a polarized compatible family in `(1, 3, 5)`. -/
theorem sym2TwistFamily3_isPolarizedCompatible :
    IsPolarizedCompatibleFamily3 sym2TwistFamily3 sym2TwistMemberIndexed := by
  refine ⟨⟨by decide, by decide, by decide⟩, Or.inr rfl, ?_, ?_⟩
  · intro p hp _
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    dsimp only [sym2TwistFamily3]
    exact ⟨pow_ne_zero 6 hp0, pow_ne_zero 9 hp0, by ring, by ring⟩
  · intro ℓ _
    refine ⟨rfl, rfl, rfl, fun p _ _ => ?_⟩
    rw [IsCompatibleMemberAtPrime, Polynomial.map_id, sym2TwistMemberIndexed,
      revCharPoly3_mkDiagFrobMember3, satakePoly3_eq_satakeCoeffPoly3, familyFrobPoly3,
      satakeCoeffPoly3_ext_iff]
    dsimp only [sym2TwistFamily3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
    exact ⟨by ring, by ring, by ring⟩
/-- Ground verification that `unpolarizedCounterFamily3` fails `IsPolarizedCompatibleFamily3`. -/
theorem unpolarizedCounterFamily3_not_polarized (members : ℕ → FrobeniusMember3 ℚ) :
    ¬ IsPolarizedCompatibleFamily3 unpolarizedCounterFamily3 members := by
  intro hpol
  have hrec := (hpol.2.2.1 3 (by decide) (by decide)).2.2.1
  dsimp only [unpolarizedCounterFamily3] at hrec
  norm_num at hrec
/-- Ground local and global compatibility of `sym2StdMemberAt11` with `sym2StdFamily3`. -/
theorem sym2StdMemberAt11_isCompatible :
    IsCompatibleMemberAtPrime (RingHom.id ℚ) sym2StdFamily3 sym2StdMemberAt11 5 ∧
      IsCompatibleMember3 (RingHom.id ℚ) sym2StdFamily3 sym2StdMemberAt11 := by
  have hm := (sym2StdFamily3_isPolarizedCompatible.2.2.2 11 (by decide)).2
  have heq : sym2StdMemberIndexed 11 = sym2StdMemberAt11 := rfl
  rw [heq] at hm
  exact ⟨hm.2.2 5 (by decide) (by decide), hm⟩
/-- Ground proof that `{sym2StdPacket3, sym2TwistPacket3}` satisfies `IsStrongMultOneClass3`
unconditionally over `ℚ` using Euclid's infinitude of primes (`Nat.exists_infinite_primes`). -/
theorem sym2Pair_isStrongMultOneClass3 :
    IsStrongMultOneClass3
      ({sym2StdPacket3, sym2TwistPacket3} : Set (AutomorphicPacket3Spec ℚ)) := by
  intro π₁ hπ₁ π₂ hπ₂ S hagree
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 2)
  have hp_not_S : p ∉ S := by
    intro hmem
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hpoly_ne : satakeHeckePoly sym2StdPacket3 p ≠ satakeHeckePoly sym2TwistPacket3 p := by
    intro heq
    have hc1 := congrArg (fun q : Polynomial ℚ => -q.coeff 1) heq
    simp only [satakeHeckePoly, (coeff_satakePoly3_one_two_three _ _ _).1, neg_neg,
      sym2StdPacket3, sym2TwistPacket3, satakeElemSym1] at hc1
    have hp3_gt : (1 : ℚ) < (p : ℚ) ^ 3 := by nlinarith
    have hp5_gt : (p : ℚ) ^ 2 < (p : ℚ) ^ 5 := by nlinarith
    linarith
  rcases hπ₁ with rfl | rfl
  · rcases hπ₂ with rfl | rfl
    · rfl
    · exact False.elim (hpoly_ne (hagree p hp_prime hp_not_S))
  · rcases hπ₂ with rfl | rfl
    · exact False.elim (hpoly_ne (hagree p hp_prime hp_not_S).symm)
    · rfl
/-- Ground proof that `sym2StdAnchor11` is an adequate crystalline anchor at `ℓ₀ = 11` and
`sym2Switch11To3` satisfies `IsSwitchReady3`. -/
theorem sym2StdAnchor11_and_switch_ready :
    IsAdequateAnchor3 sym2StdFamily3 (sym2StdMemberIndexed 11) sym2StdAnchor11 ∧
      IsSwitchReady3 sym2StdFamily3 sym2StdMemberIndexed sym2Switch11To3 := by
  have heq : sym2StdMemberIndexed 11 = sym2StdMemberAt11 := rfl
  have hadq : IsAdequateAnchor3 sym2StdFamily3 (sym2StdMemberIndexed 11) sym2StdAnchor11 := by
    rw [heq]
    refine ⟨by decide, rfl, by decide, ⟨by decide, by decide, by decide⟩,
      ⟨rfl, rfl, fun p _ _ => ?_⟩, ?_, ?_⟩
    · rw [sym2StdMemberAt11, revCharPoly3_mkDiagFrobMember3]
      dsimp only [sym2StdAnchor11, sym2StdPacket3, satakeHeckePoly]
      rw [Polynomial.map_id]
    · rw [sym2StdAnchor11, revCharPoly3_diagonal, satakePoly3_eq_satakeCoeffPoly3,
        familyFrobPoly3, satakeCoeffPoly3_ext_iff]
      dsimp only [sym2StdFamily3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
      norm_num
    · rw [sym2StdAnchor11, satakeHeckePoly, revCharPoly3_diagonal]
      dsimp only [sym2StdPacket3]
      norm_num
  exact ⟨hadq, by decide, sym2StdFamily3_isPolarizedCompatible, rfl, by decide, hadq⟩
/-- Ground verification of strict self-dual weights, good-prime polarized reciprocity, FL anchor
range, and local anchor matching for `sym2StdFamily3` and `sym2StdAnchor11`. -/
theorem sym2Std_subpredicates_hold :
    IsStrictSelfDualWeights3 sym2StdFamily3.hodgeWeights ∧
      HasPolarizedCoeffAt3 sym2StdFamily3 3 ∧
      IsGoodFLAnchorPrime3 sym2StdFamily3 sym2StdAnchor11 ∧
      IsAnchorLocalMatch3 sym2StdFamily3 (sym2StdMemberIndexed 11) sym2StdAnchor11 :=
  ⟨sym2StdFamily3_isPolarizedCompatible.1,
    sym2StdFamily3_isPolarizedCompatible.2.2.1 3 (by decide) (by decide),
    sym2StdAnchor11_and_switch_ready.1.2.2.2.1,
    sym2StdAnchor11_and_switch_ready.1.2.2.2.2⟩
/-- Ground proof that `sym2TwistSwitch13To5` satisfies `IsSwitchReady3` in weights `(1, 3, 5)` even
though `ℓ₁ = 5` fails adequacy (`¬ 11 ≤ 5`) and Fontaine-Laffaille (`5 - 1 = 4 > 5 - 2`). -/
theorem sym2TwistSwitch13To5_fl_sharp :
    IsSwitchReady3 sym2TwistFamily3 sym2TwistMemberIndexed sym2TwistSwitch13To5 ∧
      ¬ (sym2TwistFamily3.hodgeWeights.2.2 - sym2TwistFamily3.hodgeWeights.1 ≤
          (sym2TwistSwitch13To5.sourcePrime : ℤ) - 2) ∧
      IsAutomorphicMember3 (RingHom.id ℚ) sym2TwistFamily3.badPrimes sym2TwistPacket3
        (sym2TwistMemberIndexed 5) := by
  have hadq : IsAdequateAnchor3 sym2TwistFamily3 (sym2TwistMemberIndexed 13)
      sym2TwistAnchor13 := by
    refine ⟨by decide, rfl, by decide, ⟨by decide, by decide, by decide⟩,
      ⟨rfl, rfl, fun p _ _ => ?_⟩, ?_, ?_⟩
    · rw [sym2TwistMemberIndexed, revCharPoly3_mkDiagFrobMember3]
      dsimp only [sym2TwistAnchor13, sym2TwistPacket3, satakeHeckePoly]
      rw [Polynomial.map_id]
    · rw [sym2TwistAnchor13, revCharPoly3_diagonal, satakePoly3_eq_satakeCoeffPoly3,
        familyFrobPoly3, satakeCoeffPoly3_ext_iff]
      dsimp only [sym2TwistFamily3, satakeElemSym1, satakeElemSym2, satakeElemSym3]
      norm_num
    · rw [sym2TwistAnchor13, satakeHeckePoly, revCharPoly3_diagonal]
      dsimp only [sym2TwistPacket3]
      norm_num
  have hrdy : IsSwitchReady3 sym2TwistFamily3 sym2TwistMemberIndexed sym2TwistSwitch13To5 :=
    ⟨by decide, sym2TwistFamily3_isPolarizedCompatible, rfl, by decide, hadq⟩
  have hup := (two_step_weight_level_switch3 (RingHom.id ℚ) hrdy).2.1
  dsimp only [sym2TwistSwitch13To5, sym2TwistAnchor13] at hup
  rw [mapFrobeniusMember3_id] at hup
  exact ⟨hrdy, by decide, hup⟩
/-- **Sharpness Theorem (a): Failure of Prime Switching Without Cross-Prime Compatibility**. -/
theorem sharpness_incompatible_prime_switch_fails :
    IsAutomorphicMember3 (RingHom.id ℚ) sym2StdFamily3.badPrimes sym2StdPacket3
        sym2StdMemberAt11 ∧
      (incompatibleMemberAt3.frobMatrix 5).trace = 99 ∧
      automorphicTrace1 sym2StdPacket3 5 = 31 ∧
      ¬ IsAutomorphicMember3 (RingHom.id ℚ) sym2StdFamily3.badPrimes sym2StdPacket3
          incompatibleMemberAt3 := by
  have haut11 : IsAutomorphicMember3 (RingHom.id ℚ) sym2StdFamily3.badPrimes sym2StdPacket3
      sym2StdMemberAt11 := by
    have hadq := sym2StdAnchor11_and_switch_ready.1
    have heq : sym2StdMemberIndexed 11 = sym2StdMemberAt11 := rfl
    rw [heq] at hadq
    exact hadq.2.2.2.2.1
  have htr5 : (incompatibleMemberAt3.frobMatrix 5).trace = 99 := by
    simp only [incompatibleMemberAt3, mkDiagFrobMember3, ↓reduceIte, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_three, Matrix.diagonal_apply_eq, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have haut_tr5 : automorphicTrace1 sym2StdPacket3 5 = 31 := by
    dsimp only [automorphicTrace1, sym2StdPacket3]
    norm_num
  refine ⟨haut11, htr5, haut_tr5, ?_⟩
  intro hmatch3
  have hp5 : revCharPoly3 (incompatibleMemberAt3.frobMatrix 5) =
      satakeHeckePoly sym2StdPacket3 5 := by
    have hm := hmatch3.2.2 5 (by decide) (by decide)
    rw [Polynomial.map_id] at hm
    exact hm
  have htr_eq := ((revCharPoly3_eq_satakeHeckePoly_iff_traces
    (incompatibleMemberAt3.frobMatrix 5) sym2StdPacket3 5).mp hp5).1
  rw [htr5, haut_tr5] at htr_eq
  norm_num at htr_eq
/-- Modulo-`3` reduction of `upperUnipFrobMat3 7`: upper-triangular matrix over `ZMod 3`. -/
def modThreeUnipFrob7 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
/-- Modulo-`3` reduction `modThreeUnipFrob7` is non-diagonal unipotent with `(1 - X)³`. -/
theorem modThreeUnipFrob7_unipotent_charPoly :
    modThreeUnipFrob7 0 1 = 1 ∧ modThreeUnipFrob7.trace = 0 ∧
      revCharPoly3 modThreeUnipFrob7 = (1 - Polynomial.X) ^ 3 := by
  refine ⟨rfl, by decide, ?_⟩
  have hlow : revCharPoly3 modThreeUnipFrob7 = satakePoly3 1 1 1 :=
    revCharPoly3_of_lower_zero modThreeUnipFrob7 rfl rfl rfl
  rw [hlow, satakePoly3, map_one, one_mul]
  ring
/-- **Sharpness Theorem (b): Necessity of Prime Switching at Inadequate Prime `ℓ₁ = 3`**. -/
theorem sharpness_inadequate_mod3_upgraded_via_11 :
    ¬ (11 ≤ sym2Switch11To3.sourcePrime) ∧
      revCharPoly3 modThreeUnipFrob7 = (1 - Polynomial.X) ^ 3 ∧
      IsAutomorphicMember3 (RingHom.id ℚ) sym2StdFamily3.badPrimes sym2StdPacket3
        sym2StdUpperMemberAt3 ∧
      revCharPoly3 (sym2StdUpperMemberAt3.frobMatrix 11) = satakeHeckePoly sym2StdPacket3 11 := by
  have hrdy := sym2StdAnchor11_and_switch_ready.2
  have hsw := two_step_weight_level_switch3 (RingHom.id ℚ) hrdy
  dsimp only [sym2Switch11To3, sym2StdAnchor11] at hsw
  rw [mapFrobeniusMember3_id] at hsw
  have hm3 : sym2StdMemberIndexed 3 = sym2StdUpperMemberAt3 := rfl
  rw [hm3] at hsw
  have hp11 := hsw.2.2 (by decide)
  rw [Polynomial.map_id] at hp11
  exact ⟨by decide, modThreeUnipFrob7_unipotent_charPoly.2.2, hsw.2.1, hp11⟩
/-- Characteristic-`3` diagonal matrix `diag(1, 1, 1) = I₃` over `ZMod 3`. -/
def charThreeDiagOne : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.diagonal ![1, 1, 1]
/-- Characteristic-`3` diagonal matrix `diag(2, 2, 2) = 2 I₃` over `ZMod 3`. -/
def charThreeDiagTwo : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.diagonal ![2, 2, 2]
/-- Characteristic-`2` diagonal matrix `diag(1, 1, 0)` over `ZMod 2`. -/
def charTwoDiagRank2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.diagonal ![1, 1, 0]
/-- Vanishing power-sum traces `p₁ = p₂ = p₃ = 0` for `charThreeDiagOne` and `charThreeDiagTwo`. -/
theorem sharpness_charThree_traces_zero :
    charThreeDiagOne.trace = 0 ∧ (charThreeDiagOne ^ 2).trace = 0 ∧
      (charThreeDiagOne ^ 3).trace = 0 ∧
      charThreeDiagTwo.trace = (charThreeDiagOne ^ 3).trace := by decide
/-- **Sharpness Theorem (c): Characteristic-3 Failure of Trace-Alone Characteristic Polynomial
Recovery (`CharZero` Sharpness in Newton-Girard)**. -/
theorem sharpness_charThree_newton_girard_fails :
    (charThreeDiagTwo ^ 2).trace = 0 ∧ (charThreeDiagTwo ^ 3).trace = 0 ∧
      (revCharPoly3 charThreeDiagOne).eval 1 = 0 ∧
      revCharPoly3 charThreeDiagOne ≠ revCharPoly3 charThreeDiagTwo := by
  have hev1 : (revCharPoly3 charThreeDiagOne).eval 1 = 0 := by
    rw [charThreeDiagOne, revCharPoly3_diagonal, eval_satakePoly3]
    decide
  have hev2 : (revCharPoly3 charThreeDiagTwo).eval 1 = 2 := by
    rw [charThreeDiagTwo, revCharPoly3_diagonal, eval_satakePoly3]
    decide
  refine ⟨by decide, by decide, hev1, fun heq => ?_⟩
  have hval := congrArg (Polynomial.eval 1) heq
  rw [hev1, hev2] at hval
  exact absurd hval (by decide)
/-- Identical vanishing power-sum traces `p₁ = p₂ = p₃ = 0` over `ZMod 2` for `charTwoDiagRank2`. -/
theorem sharpness_charTwo_traces_zero :
    charTwoDiagRank2.trace = 0 ∧ (charTwoDiagRank2 ^ 2).trace = 0 ∧
      (charTwoDiagRank2 ^ 3).trace = 0 := by decide
/-- **Characteristic-2 Companion Sharpness (`2 = 0` Ambiguity of `e₂`)**. -/
theorem sharpness_charTwo_newton_girard_fails :
    (revCharPoly3 charTwoDiagRank2).eval 1 = 0 ∧
      (revCharPoly3 (0 : Matrix (Fin 3) (Fin 3) (ZMod 2))).eval 1 = 1 ∧
      revCharPoly3 charTwoDiagRank2 ≠ revCharPoly3 (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  have hev1 : (revCharPoly3 charTwoDiagRank2).eval 1 = 0 := by
    rw [charTwoDiagRank2, revCharPoly3_diagonal, eval_satakePoly3]
    decide
  have hev0 : (revCharPoly3 (0 : Matrix (Fin 3) (Fin 3) (ZMod 2))).eval 1 = 1 := by
    rw [show (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = Matrix.diagonal ![0, 0, 0] by decide,
      revCharPoly3_diagonal, eval_satakePoly3]
    decide
  refine ⟨hev1, hev0, fun heq => ?_⟩
  have hval := congrArg (Polynomial.eval 1) heq
  rw [hev1, hev0] at hval
  exact absurd hval (by decide)

end NumberTheory.GaloisDeformation.CompatibleSwtch3
