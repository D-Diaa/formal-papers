module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.HermitianLocalAlgebra
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Local Unitary Siegel Series: Valuations, Hermitian Determinants, and Diagonalization

This module develops the valuation, Hermitian determinant, and integral diagonalization theory
over an unramified quadratic étale algebra $E/F$ (both split and inert) over a local discrete
valuation ring $\mathcal{O}_F$ with uniformizer $\varpi$ and finite residue field of cardinality
$q$.

## Main Definitions and Results

* `UnitarySiegel.valO`, `UnitarySiegel.hermDetInt`, `UnitarySiegel.hermDetVal`: $\varpi$-adic
  valuation on $\mathcal{O}_F$, integral Hermitian determinant, and its
  $\mathrm{GL}_n(\mathcal{O}_E)$-invariant valuation.
* `UnitarySiegel.jacobowitz_diag_integral`, `UnitarySiegel.jacobowitz_diag_varpi_pow`,
  `UnitarySiegel.exists_herm_lift_quot`, `UnitarySiegel.jacobowitz_diag_quot`,
  `UnitarySiegel.denomExpQuot_diagonal`, `UnitarySiegel.denomExpQuot_eq_zero_iff`: Integral
  diagonalization of Hermitian matrices over $\mathcal{O}_E$ (for both split and inert $E/F$, in
  all residue characteristics including $2$) and explicit denominator exponent formula on
  diagonal and quotient Hermitian matrices.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section ValAndHermDet

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Section 1: DVR Valuations and Hermitian Determinants -/

/-- The $\varpi$-adic valuation on `O` (equal to `0` at `0`). -/
noncomputable def valO (_U : UnramifiedQuadEtale O F O_E E) (a : O) : ℕ :=
  (IsDiscreteValuationRing.addVal O a).toNat

private theorem natCast_valO (U : UnramifiedQuadEtale O F O_E E) {a : O} (ha : a ≠ 0) :
    (valO U a : ENat) = IsDiscreteValuationRing.addVal O a :=
  ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha)

private theorem addVal_pow_varpi (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) :
    IsDiscreteValuationRing.addVal O (U.ϖ ^ k) = k := by
  rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer U.hϖ,
    nsmul_one]

/-- Every nonzero element of `O` factors as a unit times a power of `U.ϖ`. -/
theorem exists_unit_mul_pow_varpi (U : UnramifiedQuadEtale O F O_E E) {a : O} (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : Oˣ), a = (u : O) * U.ϖ ^ k := by
  refine ⟨valO U a, ?_⟩
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal O (U.ϖ ^ valO U a) ≤ IsDiscreteValuationRing.addVal O a
        by rw [addVal_pow_varpi, natCast_valO U ha]) with ⟨c, hc⟩
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal O a ≤ IsDiscreteValuationRing.addVal O (U.ϖ ^ valO U a)
        by rw [addVal_pow_varpi, natCast_valO U ha]) with ⟨d, hd⟩
  have hcd : c * d = 1 := mul_left_cancel₀ (pow_ne_zero (valO U a) U.hϖ.ne_zero) (by
    rw [mul_one, ← mul_assoc, ← hc, ← hd])
  exact ⟨⟨c, d, hcd, mul_comm c d ▸ hcd⟩, by rw [mul_comm]; exact hc⟩

/-- Characterization of `valO U a = k` for nonzero `a : O`. -/
theorem valO_eq_iff (U : UnramifiedQuadEtale O F O_E E) {a : O} (ha : a ≠ 0) (k : ℕ) :
    valO U a = k ↔ ∃ u : Oˣ, a = (u : O) * U.ϖ ^ k := by
  constructor
  · intro hk
    rcases exists_unit_mul_pow_varpi U ha with ⟨m, u, rfl⟩
    have hm : IsDiscreteValuationRing.addVal O ((u : O) * U.ϖ ^ m) = m := by
      rw [IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u.isUnit, zero_add, addVal_pow_varpi]
    have hmk : m = k := Nat.cast_injective (by rw [← hm, ← natCast_valO U ha, hk])
    exact ⟨u, by rw [hmk]⟩
  · rintro ⟨u, rfl⟩
    have hval : IsDiscreteValuationRing.addVal O ((u : O) * U.ϖ ^ k) = k := by
      rw [IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr u.isUnit, zero_add, addVal_pow_varpi]
    simp [valO, hval]

@[simp] theorem valO_zero (U : UnramifiedQuadEtale O F O_E E) : valO U 0 = 0 := by
  simp [valO]

theorem valO_unit (U : UnramifiedQuadEtale O F O_E E) {u : O} (hu : IsUnit u) : valO U u = 0 := by
  simp [valO, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu]

@[simp] theorem valO_one (U : UnramifiedQuadEtale O F O_E E) : valO U 1 = 0 :=
  valO_unit U isUnit_one

@[simp] theorem valO_varpi (U : UnramifiedQuadEtale O F O_E E) : valO U U.ϖ = 1 := by
  simp [valO, IsDiscreteValuationRing.addVal_uniformizer U.hϖ]

theorem valO_mul (U : UnramifiedQuadEtale O F O_E E) {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) :
    valO U (a * b) = valO U a + valO U b := by
  apply Nat.cast_injective (R := ENat)
  rw [Nat.cast_add, natCast_valO U (mul_ne_zero ha hb), natCast_valO U ha, natCast_valO U hb,
    IsDiscreteValuationRing.addVal_mul]

@[simp] theorem valO_pow (U : UnramifiedQuadEtale O F O_E E) (a : O) (k : ℕ) :
    valO U (a ^ k) = k * valO U a := by
  by_cases ha : a = 0
  · subst ha; cases k with
    | zero => simp
    | succ m => simp
  · apply Nat.cast_injective (R := ENat)
    rw [Nat.cast_mul, natCast_valO U (pow_ne_zero k ha), natCast_valO U ha,
      IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul]

theorem valO_eq_zero_iff_isUnit (U : UnramifiedQuadEtale O F O_E E) {a : O} (ha : a ≠ 0) :
    valO U a = 0 ↔ IsUnit a := by
  rw [← IsDiscreteValuationRing.addVal_eq_zero_iff, ← natCast_valO U ha, Nat.cast_eq_zero]

theorem pow_varpi_dvd_iff_le_valO (U : UnramifiedQuadEtale O F O_E E) {a : O} (ha : a ≠ 0)
    (k : ℕ) : U.ϖ ^ k ∣ a ↔ k ≤ valO U a := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, addVal_pow_varpi, ← natCast_valO U ha,
    Nat.cast_le]

theorem isUnit_algebraMap_O_OE_iff (U : UnramifiedQuadEtale O F O_E E) (a : O) :
    IsUnit (algebraMap O O_E a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (algebraMap O O_E)⟩
  have hn := h.map U.quadNormInt
  rw [U.quadNormInt_algebraMap, sq] at hn
  exact isUnit_of_mul_isUnit_left hn

/-- Canonical `O`-valued determinant of a Hermitian matrix over `O_E` (`0` if not in `O`). -/
noncomputable def hermDetInt (_U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : O := by
  classical
  exact if h : ∃ d : O, algebraMap O O_E d = B.det then h.choose else 0

theorem algebraMap_hermDetInt (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    algebraMap O O_E (hermDetInt U B) = B.det := by
  classical
  have hstar : star B.det = B.det := by
    rw [← Matrix.det_conjTranspose, hB.eq]
  have hex : ∃ d : O, algebraMap O O_E d = B.det := (U.star_eq_self_int_iff _).mp hstar
  dsimp only [hermDetInt]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

theorem hermDetInt_eq_zero_iff (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetInt U B = 0 ↔ B.det = 0 := by
  rw [← algebraMap_hermDetInt U hB]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ U.algebraMap_O_OE_inj (by rw [h, map_zero])⟩

theorem hermDetInt_conj_gl (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (g : GL (Fin n) O_E) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    ∃ u : Oˣ, hermDetInt U (g.valᴴ * B * g.val) = (u : O) * hermDetInt U B := by
  have hBg : (g.valᴴ * B * g.val).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  have hu : IsUnit (U.quadNormInt g.val.det) := (Matrix.isUnit_det_of_invertible g.val).map _
  rcases hu with ⟨u, hu⟩
  refine ⟨u, U.algebraMap_O_OE_inj ?_⟩
  rw [algebraMap_hermDetInt U hBg, map_mul, hu, U.algebraMap_O_OE_quadNormInt,
    algebraMap_hermDetInt U hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

@[simp] theorem hermDetInt_one (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} :
    hermDetInt U (1 : Matrix (Fin n) (Fin n) O_E) = 1 := by
  apply U.algebraMap_O_OE_inj
  rw [algebraMap_hermDetInt U Matrix.isHermitian_one, Matrix.det_one, map_one]

@[simp] theorem hermDetInt_diagonal (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} (d : Fin n → O) :
    hermDetInt U (Matrix.diagonal fun i ↦ algebraMap O O_E (d i)) = ∏ i, d i := by
  have hdiag : (Matrix.diagonal fun i ↦ algebraMap O O_E (d i)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by
      simp only [Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij; simp [U.star_algebraMap_O_OE]
      · simp [hij, Ne.symm hij]
  apply U.algebraMap_O_OE_inj
  rw [algebraMap_hermDetInt U hdiag, Matrix.det_diagonal, map_prod]

/-- The $\varpi$-adic valuation of the determinant of a Hermitian matrix over `O_E`. -/
noncomputable def hermDetVal (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : ℕ :=
  valO U (hermDetInt U B)

theorem hermDetVal_def (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) :
    hermDetVal U B = valO U (hermDetInt U B) := by rfl

@[simp] theorem hermDetVal_one (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} :
    hermDetVal U (1 : Matrix (Fin n) (Fin n) O_E) = 0 := by
  simp [hermDetVal]

@[simp] theorem hermDetVal_diagonal (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} (d : Fin n → O) :
    hermDetVal U (Matrix.diagonal fun i ↦ algebraMap O O_E (d i)) = valO U (∏ i, d i) := by
  simp [hermDetVal]

theorem hermDetVal_conj_gl (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (g : GL (Fin n) O_E) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetVal U (g.valᴴ * B * g.val) = hermDetVal U B := by
  rcases hermDetInt_conj_gl U g hB with ⟨u, hu⟩
  simp only [hermDetVal, hu]
  by_cases h0 : hermDetInt U B = 0
  · simp [h0]
  · rw [valO_mul U u.ne_zero h0, valO_unit U u.isUnit, zero_add]

theorem hermDetVal_diagonal_pow (U : UnramifiedQuadEtale O F O_E E) {n : ℕ} (a : Fin n → ℕ) :
    hermDetVal U (Matrix.diagonal fun i ↦ algebraMap O O_E (U.ϖ ^ a i)) = ∑ i, a i := by
  simp only [hermDetVal, hermDetInt_diagonal, Finset.prod_pow_eq_pow_sum, valO_pow, valO_varpi,
    mul_one]

theorem hermDetVal_eq_zero_iff_isUnit (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : B.det ≠ 0) :
    hermDetVal U B = 0 ↔ IsUnit B.det := by
  have hd0 : hermDetInt U B ≠ 0 := (hermDetInt_eq_zero_iff U hB).not.mpr hdet
  rw [hermDetVal, valO_eq_zero_iff_isUnit U hd0, ← isUnit_algebraMap_O_OE_iff U,
    algebraMap_hermDetInt U hB]

end ValAndHermDet

/-! ### Section 2: Jacobowitz / Smith Diagonalization over `GL (Fin n) O_E` -/

section JacobowitzDiag

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

private def permGL {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; have : i ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem permGL_mul {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permGL σ (R := R)).inv * A) i j = A (σ i) j := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mul_permGL {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * (permGL σ (R := R)).val) i j = A i (σ j) := by
  simp only [permGL, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permGL_conjTranspose {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (permGL σ (R := R)).valᴴ = (permGL σ (R := R)).inv := by
  ext i j; simp only [permGL, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : σ i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem permGL_conj_apply {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((permGL σ (R := R)).valᴴ * A * (permGL σ (R := R)).val) i j = A (σ i) (σ j) := by
  rw [permGL_conjTranspose, mul_permGL, permGL_mul]

private def diagUnitGL {R : Type*} [CommRing R] {n : ℕ} (u : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i ↦ (u i : R)
  inv := Matrix.diagonal fun i ↦ (((u i)⁻¹ : Rˣ) : R)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

private def blockGL {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) : GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦ Fin.cases
    (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases 0 (fun j' ↦ g.val i' j') j) i
  inv := Matrix.of fun i j ↦ Fin.cases
    (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases 0 (fun j' ↦ g.inv i' j') j) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.val_inv i') j'
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun g.inv_val i') j'

private def clearRow0GL {R : Type*} [CommRing R] {m : ℕ} (q : Fin m → R) : GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ -q j') j) (fun _ ↦ 0) i
  inv := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ q j') j) (fun _ ↦ 0) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

private def clearCol0GL {R : Type*} [CommRing R] {m : ℕ} (p : Fin m → R) : GL (Fin (m + 1)) R where
  val := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases 0 (fun i' ↦ Fin.cases (-p i') (fun _ ↦ 0) j) i
  inv := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases 0 (fun i' ↦ Fin.cases (p i') (fun _ ↦ 0) j) i
  val_inv := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  inv_val := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

private theorem elemAdd_mul_one {R : Type*} [CommRing R] {n : ℕ} (i₀ j₀ : Fin n) (hij : i₀ ≠ j₀)
    (c : R) :
    (1 + Matrix.single j₀ i₀ c) * (1 + Matrix.single j₀ i₀ (-c)) = 1 := by
  have hsq : Matrix.single j₀ i₀ c * Matrix.single j₀ i₀ (-c) = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro k _; split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hij
    · simp
    · simp
    · simp
  have hneg : Matrix.single j₀ i₀ c + Matrix.single j₀ i₀ (-c) = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
    split_ifs <;> simp
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc,
    add_comm (Matrix.single j₀ i₀ (-c)), hneg, add_zero]

private def elemAddGL {R : Type*} [CommRing R] {n : ℕ} (i₀ j₀ : Fin n) (hij : i₀ ≠ j₀) (c : R) :
    GL (Fin n) R where
  val := 1 + Matrix.single j₀ i₀ c
  inv := 1 + Matrix.single j₀ i₀ (-c)
  val_inv := elemAdd_mul_one i₀ j₀ hij c
  inv_val := by simpa only [neg_neg] using elemAdd_mul_one i₀ j₀ hij (-c)

private theorem smith_diag_dvr (U : UnramifiedQuadEtale O F O_E E) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) O),
      ∃ (P Q : GL (Fin n) O) (d : Fin n → O), P.val * A * Q.val = Matrix.diagonal d := by
  classical
  intro n
  induction n with
  | zero =>
    intro A
    exact ⟨1, 1, Fin.elim0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro A
    by_cases hA : A = 0
    · refine ⟨1, 1, 0, ?_⟩; simp [hA]
    · have hne : (Finset.univ.filter
          fun p : Fin (m + 1) × Fin (m + 1) ↦ A p.1 p.2 ≠ 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hA; ext i j
        by_contra hij
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦
            A p.1 p.2 ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ :=
        Finset.exists_min_image _ (fun p : Fin (m + 1) × Fin (m + 1) ↦ valO U (A p.1 p.2)) hne
      have h0ne : A i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
      let σ₁ := Equiv.swap (0 : Fin (m + 1)) i₀
      let σ₂ := Equiv.swap (0 : Fin (m + 1)) j₀
      let P₁ : GL (Fin (m + 1)) O := (permGL σ₁)⁻¹
      let Q₁ : GL (Fin (m + 1)) O := permGL σ₂
      let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) O := P₁.val * A * Q₁.val
      have hA₁_apply : ∀ i j, A₁ i j = A (σ₁ i) (σ₂ j) := fun i j ↦ by
        change ((permGL σ₁ (R := O)).inv * A * (permGL σ₂ (R := O)).val) i j = A (σ₁ i) (σ₂ j)
        rw [mul_permGL, permGL_mul]
      have hA₁_00 : A₁ 0 0 = A i₀ j₀ := by simp [hA₁_apply, σ₁, σ₂]
      have hdvd : ∀ i j, A₁ 0 0 ∣ A₁ i j := fun i j ↦ by
        by_cases hij : A₁ i j = 0
        · simp [hij]
        · have hmem' : (σ₁ i, σ₂ j) ∈ Finset.univ.filter
              (fun p : Fin (m + 1) × Fin (m + 1) ↦ A p.1 p.2 ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hA₁_apply]⟩
          have hle : valO U (A₁ 0 0) ≤ valO U (A₁ i j) := by
            rw [hA₁_00, hA₁_apply]; exact hmin _ hmem'
          exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by
            rw [← natCast_valO U (hA₁_00.symm ▸ h0ne), ← natCast_valO U hij]
            exact Nat.cast_le.mpr hle)
      choose p hp using fun i : Fin m ↦ hdvd i.succ 0
      choose q hq using fun j : Fin m ↦ hdvd 0 j.succ
      let L : GL (Fin (m + 1)) O := clearCol0GL p
      let R : GL (Fin (m + 1)) O := clearRow0GL q
      let A₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) O := L.val * A₁ * R.val
      have hLA₁_0 : ∀ j, (L.val * A₁) 0 j = A₁ 0 j := fun j ↦ by
        simp [L, clearCol0GL, Matrix.mul_apply]
      have hLA₁_succ : ∀ i' : Fin m, (L.val * A₁) i'.succ 0 = 0 := fun i' ↦ by
        simp only [L, clearCol0GL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, zero_add, add_zero]
        have hsum : ∑ x : Fin m, (if i'.succ = x.succ then (1 : O) else 0) * A₁ x.succ 0 =
            A₁ i'.succ 0 := by
          rw [Finset.sum_eq_single i']
          · simp
          · intro x _ hx; simp [Fin.succ_inj.ne.mpr (Ne.symm hx)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hp i']; ring
      have hR_col0 : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) O) (i : Fin (m + 1)),
          (M * R.val) i 0 = M i 0 := fun M i ↦ by
        simp [R, clearRow0GL, Matrix.mul_apply, Fin.sum_univ_succ]
      have hA₂_00 : A₂ 0 0 = A₁ 0 0 := by
        rw [show A₂ = (L.val * A₁) * R.val from rfl, hR_col0, hLA₁_0]
      have hA₂_0s : ∀ j' : Fin m, A₂ 0 j'.succ = 0 := fun j' ↦ by
        simp only [A₂, R, clearRow0GL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte, zero_add, add_zero,
          hLA₁_0]
        have hsum : ∑ x : Fin m, A₁ 0 x.succ * (if x.succ = j'.succ then (1 : O) else 0) =
            A₁ 0 j'.succ := by
          rw [Finset.sum_eq_single j']
          · simp
          · intro x _ hx; simp [Fin.succ_inj.ne.mpr hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hq j']; ring
      have hA₂_s0 : ∀ i' : Fin m, A₂ i'.succ 0 = 0 := fun i' ↦ by
        rw [show A₂ = (L.val * A₁) * R.val from rfl, hR_col0, hLA₁_succ]
      let Bsub : Matrix (Fin m) (Fin m) O := Matrix.of fun i' j' ↦ A₂ i'.succ j'.succ
      obtain ⟨P', Q', d', hsub⟩ := ih Bsub
      refine ⟨blockGL P' * L * P₁, Q₁ * R * blockGL Q', Fin.cons (A₁ 0 0) d', ?_⟩
      have hassoc : (blockGL P' * L * P₁).val * A * (Q₁ * R * blockGL Q').val =
          (blockGL P').val * A₂ * (blockGL Q').val := by
        simp only [Units.val_mul, A₂, A₁, Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [blockGL, Matrix.mul_apply, Fin.sum_univ_succ, hA₂_00]
      · simp [blockGL, Matrix.mul_apply, Fin.sum_univ_succ, hA₂_0s, (Fin.succ_ne_zero _).symm]
      · simp [blockGL, Matrix.mul_apply, Fin.sum_univ_succ, hA₂_s0]
      · simp only [blockGL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
          Fin.cases_succ, zero_mul, mul_zero, zero_add, Matrix.diagonal_apply, Fin.succ_inj,
          Fin.cons_succ]
        have h1 : ∑ x : Fin m, (∑ y : Fin m, P'.val i' y * A₂ y.succ x.succ) * Q'.val x j' =
            (P'.val * Bsub * Q'.val) i' j' := by
          simp [Matrix.mul_apply, Bsub]
        simpa [hsub, Matrix.diagonal_apply] using h1

private def swapFstHom (R : Type*) [CommRing R] : SwapProd R →+* R where
  toFun := SwapProd.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def swapSndHom (R : Type*) [CommRing R] : SwapProd R →+* R where
  toFun := SwapProd.snd
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem jacobowitz_diag_split (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) (n : ℕ) {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    ∃ (g : GL (Fin n) O_E) (d : Fin n → O),
      g.valᴴ * B * g.val = Matrix.diagonal (fun i ↦ algebraMap O O_E (d i)) := by
  rcases U.split_compat hsplit with ⟨eO, _, _⟩
  let B' : Matrix (Fin n) (Fin n) (SwapProd O) := B.map eO
  have hB' : B'.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [B', Matrix.map_apply, ← map_star, hB.apply]
  let A : Matrix (Fin n) (Fin n) O := B'.map SwapProd.fst
  have hBsnd : ∀ i j, (B' i j).snd = A j i := fun i j ↦ by
    have h1 := congrArg SwapProd.fst (hB'.apply j i)
    simpa [A, B'] using h1
  obtain ⟨P, Q, d, hPQ⟩ := smith_diag_dvr U n A
  let G : GL (Fin n) (SwapProd O) :=
    { val := Matrix.of fun i j ↦ ⟨Q.val i j, P.val j i⟩
      inv := Matrix.of fun i j ↦ ⟨Q.inv i j, P.inv j i⟩
      val_inv := Matrix.ext fun i j ↦ SwapProd.ext
        (by
          change swapFstHom O _ = swapFstHom O _
          rw [Matrix.mul_apply, map_sum]
          have h1 := congrFun (congrFun Q.val_inv i) j
          simpa [swapFstHom, Matrix.mul_apply, Matrix.one_apply] using h1)
        (by
          change swapSndHom O _ = swapSndHom O _
          rw [Matrix.mul_apply, map_sum]
          have h1 := congrFun (congrFun P.inv_val j) i
          simpa [swapSndHom, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using h1)
      inv_val := Matrix.ext fun i j ↦ SwapProd.ext
        (by
          change swapFstHom O _ = swapFstHom O _
          rw [Matrix.mul_apply, map_sum]
          have h1 := congrFun (congrFun Q.inv_val i) j
          simpa [swapFstHom, Matrix.mul_apply, Matrix.one_apply] using h1)
        (by
          change swapSndHom O _ = swapSndHom O _
          rw [Matrix.mul_apply, map_sum]
          have h1 := congrFun (congrFun P.val_inv j) i
          simpa [swapSndHom, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using h1) }
  have hG : G.valᴴ * B' * G.val = Matrix.diagonal (fun i ↦ algebraMap O (SwapProd O) (d i)) := by
    ext i j
    · change swapFstHom O ((G.valᴴ * B' * G.val) i j) =
        swapFstHom O (Matrix.diagonal (fun i ↦ algebraMap O (SwapProd O) (d i)) i j)
      have h1 := congrFun (congrFun hPQ i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        map_sum, map_mul, swapFstHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        SwapProd.fst_star, Matrix.of_apply, G]
      rw [show (if i = j then algebraMap O (SwapProd O) (d i) else 0).fst =
          if i = j then d i else 0 by split_ifs <;> rfl]
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, A] using h1
    · change swapSndHom O ((G.valᴴ * B' * G.val) i j) =
        swapSndHom O (Matrix.diagonal (fun i ↦ algebraMap O (SwapProd O) (d i)) i j)
      have h1 := congrFun (congrFun hPQ j) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        map_sum, map_mul, swapSndHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        SwapProd.snd_star, Matrix.of_apply, G]
      rw [show (if i = j then algebraMap O (SwapProd O) (d i) else 0).snd =
          if i = j then d i else 0 by split_ifs <;> rfl]
      have h2 : ∑ x : Fin n, (∑ y : Fin n, Q.val y i * (B' y x).snd) * P.val j x =
          ∑ y : Fin n, (∑ x : Fin n, P.val j x * A x y) * Q.val y i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hBsnd y x]; ring
      rw [h2]
      have h3 : (∑ y : Fin n, (∑ x : Fin n, P.val j x * A x y) * Q.val y i) =
          if j = i then d j else 0 := by
        simpa [Matrix.mul_apply, Matrix.diagonal_apply] using h1
      rw [h3]; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  refine ⟨Matrix.GeneralLinearGroup.map eO.symm.toRingHom G, d, ?_⟩
  have hmap : ((Matrix.GeneralLinearGroup.map eO.symm.toRingHom G).valᴴ * B *
      (Matrix.GeneralLinearGroup.map eO.symm.toRingHom G).val) =
      (G.valᴴ * B' * G.val).map eO.symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.GeneralLinearGroup.map_apply, map_sum, map_mul, B']
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * eO.symm (G.val x j)) ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change star (eO.symm (G.val y i)) * B y x = eO.symm (star (G.val y i)) * eO.symm (eO (B y x))
    rw [map_star, eO.symm_apply_apply]
  rw [hmap, hG]
  ext i j
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · exact AlgHomClass.commutes eO.symm (d i)
  · exact map_zero _

private theorem jacobowitz_diag_inert (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) :
    ∀ (n : ℕ) {B : Matrix (Fin n) (Fin n) O_E}, B.IsHermitian →
      ∃ (g : GL (Fin n) O_E) (d : Fin n → O),
        g.valᴴ * B * g.val = Matrix.diagonal (fun i ↦ algebraMap O O_E (d i)) := by
  classical
  let _ : IsDomain O_E := U.inert_isDomain hinert
  let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
  let ϖE : O_E := algebraMap O O_E U.ϖ
  have hϖE : Irreducible ϖE := U.inert_irr hinert
  let vE : O_E → ℕ := fun x ↦ (IsDiscreteValuationRing.addVal O_E x).toNat
  have hvE_cast : ∀ {x : O_E}, x ≠ 0 → (vE x : ENat) = IsDiscreteValuationRing.addVal O_E x :=
    fun hx ↦ ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hx)
  have haddVal_pow : ∀ k : ℕ, IsDiscreteValuationRing.addVal O_E (ϖE ^ k) = k := fun k ↦ by
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖE,
      nsmul_one]
  intro n
  induction n with
  | zero =>
    intro B _
    exact ⟨1, Fin.elim0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro B hB
    by_cases hB0 : B = 0
    · refine ⟨1, 0, ?_⟩; simp [hB0]
    · have hne : (Finset.univ.filter
          fun p : Fin (m + 1) × Fin (m + 1) ↦ B p.1 p.2 ≠ 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hB0; ext i j
        by_contra hij
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦
            B p.1 p.2 ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ :=
        Finset.exists_min_image _ (fun p : Fin (m + 1) × Fin (m + 1) ↦ vE (B p.1 p.2)) hne
      have h0ne : B i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
      set m₀ : ℕ := vE (B i₀ j₀)
      have hdvd_all : ∀ i j, ϖE ^ m₀ ∣ B i j := fun i j ↦ by
        by_cases hij : B i j = 0
        · simp [hij]
        · have hmem' : (i, j) ∈ Finset.univ.filter
              (fun p : Fin (m + 1) × Fin (m + 1) ↦ B p.1 p.2 ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
          have hle : m₀ ≤ vE (B i j) := hmin _ hmem'
          exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp
            (by rw [haddVal_pow, ← hvE_cast hij]; exact Nat.cast_le.mpr hle)
      have hstep : ∃ g₁ : GL (Fin (m + 1)) O_E,
          (g₁.valᴴ * B * g₁.val) 0 0 ≠ 0 ∧
          ∀ i j, (g₁.valᴴ * B * g₁.val) 0 0 ∣ (g₁.valᴴ * B * g₁.val) i j := by
        by_cases hdiag : ∃ i : Fin (m + 1), B i i ≠ 0 ∧ vE (B i i) = m₀
        · rcases hdiag with ⟨i₁, hi₁ne, hi₁val⟩
          refine ⟨permGL (Equiv.swap 0 i₁), ?_, fun i j ↦ ?_⟩
          · rw [permGL_conj_apply]; simpa using hi₁ne
          · rw [permGL_conj_apply, permGL_conj_apply]
            have h00 : B (Equiv.swap 0 i₁ 0) (Equiv.swap 0 i₁ 0) = B i₁ i₁ := by simp
            rw [h00]
            have h1 : B i₁ i₁ ∣ ϖE ^ m₀ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp
              (by rw [haddVal_pow, ← hvE_cast hi₁ne, hi₁val])
            exact dvd_trans h1 (hdvd_all _ _)
        · push Not at hdiag
          have hij : i₀ ≠ j₀ := fun h ↦ by subst h; exact hdiag i₀ h0ne rfl
          have hdiag_dvd : ∀ i, ϖE ^ (m₀ + 1) ∣ B i i := fun i ↦ by
            by_cases hi : B i i = 0
            · simp [hi]
            · have hmem' : (i, i) ∈ Finset.univ.filter
                  (fun p : Fin (m + 1) × Fin (m + 1) ↦ B p.1 p.2 ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
              have hle : m₀ ≤ vE (B i i) := hmin _ hmem'
              have hlt : m₀ + 1 ≤ vE (B i i) := Nat.succ_le_of_lt
                (lt_of_le_of_ne hle (Ne.symm (hdiag i hi)))
              exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp
                (by rw [haddVal_pow, ← hvE_cast hi]; exact Nat.cast_le.mpr hlt)
          have hB0_unit : ∃ u : O_Eˣ, ϖE ^ m₀ * (u : O_E) = B i₀ j₀ := by
            rcases hdvd_all i₀ j₀ with ⟨c₁, hc₁⟩
            rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
                (show IsDiscreteValuationRing.addVal O_E (B i₀ j₀) ≤
                    IsDiscreteValuationRing.addVal O_E (ϖE ^ m₀)
                  by rw [haddVal_pow, ← hvE_cast h0ne]) with ⟨c₂, hc₂⟩
            have hc12 : c₁ * c₂ = 1 := mul_left_cancel₀ (pow_ne_zero m₀ hϖE.ne_zero) (by
              rw [mul_one, ← mul_assoc, ← hc₁, ← hc₂])
            exact ⟨⟨c₁, c₂, hc12, mul_comm c₁ c₂ ▸ hc12⟩, hc₁.symm⟩
          rcases hB0_unit with ⟨u, hu⟩
          rcases U.exists_quadTraceInt_eq_one with ⟨τ, hτ⟩
          have hτ_sum : τ + star τ = 1 := by
            rw [← U.algebraMap_O_OE_quadTraceInt, hτ, map_one]
          let c : O_E := ((u⁻¹ : O_Eˣ) : O_E) * τ
          let E₁ : GL (Fin (m + 1)) O_E := elemAddGL i₀ j₀ hij c
          let B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := E₁.valᴴ * B * E₁.val
          have hB₁_dvd : ∀ i j, ϖE ^ m₀ ∣ B₁ i j := by
            choose B₀ hB₀ using hdvd_all
            let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := Matrix.of B₀
            have hB_eq : B = ϖE ^ m₀ • M₀ := Matrix.ext fun i j ↦ by simp [M₀, hB₀]
            intro i j
            have h1 : B₁ = ϖE ^ m₀ • (E₁.valᴴ * M₀ * E₁.val) := by
              rw [show B₁ = E₁.valᴴ * (ϖE ^ m₀ • M₀) * E₁.val from hB_eq ▸ rfl,
                Matrix.mul_smul, Matrix.smul_mul]
            rw [h1]; exact dvd_mul_right _ _
          have hB₁_entry : B₁ i₀ i₀ = B i₀ i₀ + star c * B j₀ i₀ + B i₀ j₀ * c +
              star c * B j₀ j₀ * c := by
            have hE₁_col : ∀ k, E₁.val k i₀ = (if k = i₀ then 1 else 0) +
                (if k = j₀ then c else 0) := fun k ↦ by
              simp [E₁, elemAddGL, Matrix.one_apply, Matrix.single_apply, eq_comm]
            have hE₁_row : ∀ k, E₁.valᴴ i₀ k = (if k = i₀ then 1 else 0) +
                (if k = j₀ then star c else 0) := fun k ↦ by
              simp only [Matrix.conjTranspose_apply, hE₁_col, star_add]
              split_ifs <;> simp
            simp only [B₁, Matrix.mul_apply, hE₁_col, hE₁_row]
            simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          rcases hdiag_dvd i₀ with ⟨r₁, hr₁⟩
          rcases hdiag_dvd j₀ with ⟨r₂, hr₂⟩
          have hcross : star c * B j₀ i₀ + B i₀ j₀ * c = ϖE ^ m₀ := by
            have hBc : B i₀ j₀ * c = ϖE ^ m₀ * τ := by
              rw [← hu]; dsimp only [c]
              calc ϖE ^ m₀ * (u : O_E) * (((u⁻¹ : O_Eˣ) : O_E) * τ)
                  = ϖE ^ m₀ * ((u : O_E) * ((u⁻¹ : O_Eˣ) : O_E)) * τ := by ring
                _ = ϖE ^ m₀ * τ := by rw [Units.mul_inv, mul_one]
            have hBji : star c * B j₀ i₀ = ϖE ^ m₀ * star τ := by
              rw [← hB.apply j₀ i₀, ← star_mul, hBc, star_mul, star_pow]
              have hstarϖ : star ϖE = ϖE := U.star_algebraMap_O_OE U.ϖ
              rw [hstarϖ, mul_comm]
            rw [hBji, hBc, ← mul_add, add_comm (star τ), hτ_sum, mul_one]
          have hB₁_i₀ : B₁ i₀ i₀ = ϖE ^ m₀ * (1 + ϖE * (r₁ + star c * r₂ * c)) := by
            have h1 : B i₀ i₀ + star c * B j₀ i₀ + B i₀ j₀ * c + star c * B j₀ j₀ * c =
                (star c * B j₀ i₀ + B i₀ j₀ * c) + B i₀ i₀ + star c * B j₀ j₀ * c := by ring
            rw [hB₁_entry, h1, hcross, hr₁, hr₂, pow_succ]; ring
          have hu_loc : IsUnit (1 + ϖE * (r₁ + star c * r₂ * c)) := by
            by_contra hnu
            have hmemM : 1 + ϖE * (r₁ + star c * r₂ * c) ∈ IsLocalRing.maximalIdeal O_E :=
              (IsLocalRing.mem_maximalIdeal _).mpr hnu
            have hmem2 : ϖE * (r₁ + star c * r₂ * c) ∈ IsLocalRing.maximalIdeal O_E :=
              Ideal.mul_mem_right _ _ (hϖE.maximalIdeal_eq.symm ▸ Ideal.subset_span rfl)
            have h1M : (1 : O_E) ∈ IsLocalRing.maximalIdeal O_E := by
              simpa using Submodule.sub_mem _ hmemM hmem2
            exact (IsLocalRing.maximalIdeal.isMaximal O_E).ne_top
              (Ideal.eq_top_of_isUnit_mem _ h1M isUnit_one)
          let g₁ : GL (Fin (m + 1)) O_E := E₁ * permGL (Equiv.swap 0 i₀)
          have hBg₁ : g₁.valᴴ * B * g₁.val =
              (permGL (Equiv.swap 0 i₀) (R := O_E)).valᴴ * B₁ *
                (permGL (Equiv.swap 0 i₀) (R := O_E)).val := by
            simp only [g₁, B₁, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          have hBg₁_00 : (g₁.valᴴ * B * g₁.val) 0 0 = B₁ i₀ i₀ := by
            rw [hBg₁, permGL_conj_apply]; simp
          refine ⟨g₁, ?_, fun i j ↦ ?_⟩
          · rw [hBg₁_00, hB₁_i₀]
            exact mul_ne_zero (pow_ne_zero m₀ hϖE.ne_zero) hu_loc.ne_zero
          · rw [hBg₁_00, hB₁_i₀, hBg₁, permGL_conj_apply]
            rcases hu_loc with ⟨w, hw⟩
            rcases hB₁_dvd (Equiv.swap 0 i₀ i) (Equiv.swap 0 i₀ j) with ⟨q₀, hq₀⟩
            refine ⟨((w⁻¹ : O_Eˣ) : O_E) * q₀, ?_⟩
            rw [hq₀, ← hw]
            calc ϖE ^ m₀ * q₀
                = ϖE ^ m₀ * ((w : O_E) * ((w⁻¹ : O_Eˣ) : O_E)) * q₀ := by
                    rw [Units.mul_inv, mul_one]
              _ = ϖE ^ m₀ * (w : O_E) * (((w⁻¹ : O_Eˣ) : O_E) * q₀) := by ring
      rcases hstep with ⟨g₁, _, hdvd₁⟩
      let B₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := g₁.valᴴ * B * g₁.val
      have hB₁h : B₁.IsHermitian := by
        simp only [B₁, Matrix.IsHermitian, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
      choose q hq using fun j' : Fin m ↦ (show B₁ 0 0 ∣ B₁ 0 j'.succ from hdvd₁ 0 j'.succ)
      let E₂ : GL (Fin (m + 1)) O_E := clearRow0GL q
      let B₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := E₂.valᴴ * B₁ * E₂.val
      have hB₂h : B₂.IsHermitian := by
        simp only [B₂, Matrix.IsHermitian, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hB₁h.eq, Matrix.mul_assoc]
      have hB₁E₂_00 : (B₁ * E₂.val) 0 0 = B₁ 0 0 := by
        simp [E₂, clearRow0GL, Matrix.mul_apply, Fin.sum_univ_succ]
      have hB₁E₂_0s : ∀ j' : Fin m, (B₁ * E₂.val) 0 j'.succ = 0 := fun j' ↦ by
        simp only [E₂, clearRow0GL, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero _).symm, ↓reduceIte, zero_add, add_zero]
        have hsum : ∑ x : Fin m, B₁ 0 x.succ * (if x.succ = j'.succ then (1 : O_E) else 0) =
            B₁ 0 j'.succ := by
          rw [Finset.sum_eq_single j']
          · simp
          · intro x _ hx; simp [Fin.succ_inj.ne.mpr hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hq j']; ring
      have hE₂H_row0 : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E) (j : Fin (m + 1)),
          (E₂.valᴴ * M) 0 j = M 0 j := fun M j ↦ by
        simp [E₂, clearRow0GL, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      have hB₂_00 : B₂ 0 0 = B₁ 0 0 := by
        rw [show B₂ = E₂.valᴴ * (B₁ * E₂.val) by simp [B₂, Matrix.mul_assoc], hE₂H_row0, hB₁E₂_00]
      have hB₂_0s : ∀ j' : Fin m, B₂ 0 j'.succ = 0 := fun j' ↦ by
        rw [show B₂ = E₂.valᴴ * (B₁ * E₂.val) by simp [B₂, Matrix.mul_assoc], hE₂H_row0,
          hB₁E₂_0s j']
      have hB₂_s0 : ∀ i' : Fin m, B₂ i'.succ 0 = 0 := fun i' ↦ by
        have h1 := hB₂h.apply i'.succ 0
        rw [hB₂_0s i', star_zero] at h1; exact h1.symm
      rcases (U.star_eq_self_int_iff (B₁ 0 0)).mp (hB₁h.apply 0 0) with ⟨d₀, hd₀⟩
      let Bsub : Matrix (Fin m) (Fin m) O_E := Matrix.of fun i' j' ↦ B₂ i'.succ j'.succ
      have hBsub : Bsub.IsHermitian := Matrix.IsHermitian.ext fun i' j' ↦ hB₂h.apply i'.succ j'.succ
      obtain ⟨g', d', hsub⟩ := ih hBsub
      refine ⟨g₁ * E₂ * blockGL g', Fin.cons d₀ d', ?_⟩
      have hassoc : (g₁ * E₂ * blockGL g').valᴴ * B * (g₁ * E₂ * blockGL g').val =
          (blockGL g').valᴴ * B₂ * (blockGL g').val := by
        simp only [Units.val_mul, Matrix.conjTranspose_mul, B₂, B₁, Matrix.mul_assoc]
      rw [hassoc]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [blockGL, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hB₂_00, hd₀]
      · simp [blockGL, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hB₂_0s, (Fin.succ_ne_zero _).symm]
      · simp [blockGL, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, hB₂_s0]
      · simp only [blockGL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, mul_zero,
          zero_add, Matrix.diagonal_apply, Fin.succ_inj, Fin.cons_succ]
        have h1 : ∑ x : Fin m, (∑ y : Fin m, star (g'.val y i') * B₂ y.succ x.succ) * g'.val x j' =
            (g'.valᴴ * Bsub * g'.val) i' j' := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Bsub]
        simpa [hsub, Matrix.diagonal_apply] using h1

/-- **Integral Hermitian diagonalization** (Jacobowitz / Smith) over `GL (Fin n) O_E`, valid for
both split and inert unramified quadratic étale algebras in all residue characteristics. -/
theorem jacobowitz_diag_integral (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    ∃ (g : GL (Fin n) O_E) (d : Fin n → O),
      g.valᴴ * B * g.val = Matrix.diagonal (fun i ↦ algebraMap O O_E (d i)) := by
  rcases U.quadSign_eq with hsplit | hinert
  · exact jacobowitz_diag_split U hsplit n hB
  · exact jacobowitz_diag_inert U hinert n hB

/-- Monotone $\varpi$-power diagonalization of any nondegenerate integral Hermitian matrix. -/
theorem jacobowitz_diag_varpi_pow (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : B.det ≠ 0) :
    ∃ (g : GL (Fin n) O_E) (a : Fin n → ℕ), Monotone a ∧
      g.valᴴ * B * g.val = Matrix.diagonal (fun i ↦ algebraMap O O_E (U.ϖ ^ a i)) := by
  obtain ⟨g₁, d, hdiag⟩ := jacobowitz_diag_integral U hB
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i hi ↦ by
    rcases hermDetInt_conj_gl U g₁ hB with ⟨u, hu⟩
    rw [hdiag, hermDetInt_diagonal] at hu
    have hprod0 : ∏ j : Fin n, d j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod0] at hu
    have hdet0 : hermDetInt U B = 0 := (mul_eq_zero.mp hu.symm).resolve_left u.ne_zero
    exact hdet ((hermDetInt_eq_zero_iff U hB).mp hdet0)
  choose a u hau using fun i : Fin n ↦ exists_unit_mul_pow_varpi U (hd_ne i)
  choose w hw using fun i : Fin n ↦ U.norm_surj_units (u i)⁻¹
  let g₂ : GL (Fin n) O_E := diagUnitGL w
  let σ : Equiv.Perm (Fin n) := Tuple.sort a
  let g₃ : GL (Fin n) O_E := permGL σ
  refine ⟨g₁ * g₂ * g₃, a ∘ σ, Tuple.monotone_sort a, ?_⟩
  have h1 : (g₁ * g₂).valᴴ * B * (g₁ * g₂).val =
      Matrix.diagonal (fun i ↦ algebraMap O O_E (U.ϖ ^ a i)) := by
    rw [show (g₁ * g₂).valᴴ * B * (g₁ * g₂).val = g₂.valᴴ * (g₁.valᴴ * B * g₁.val) * g₂.val by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc], hdiag]
    ext i j
    simp only [g₂, diagUnitGL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, hau i, map_mul]
          have hnorm : star (w i : O_E) * algebraMap O O_E (u i : O) * (w i : O_E) = 1 := by
            calc star (w i : O_E) * algebraMap O O_E (u i : O) * (w i : O_E)
                = ((w i : O_E) * star (w i : O_E)) * algebraMap O O_E (u i : O) := by ring
              _ = algebraMap O O_E (U.quadNormInt (w i : O_E)) * algebraMap O O_E (u i : O) := by
                  rw [← U.algebraMap_O_OE_quadNormInt]
              _ = algebraMap O O_E (((u i)⁻¹ : Oˣ) * (u i : O)) := by rw [hw i, ← map_mul]
              _ = 1 := by simp
          calc star (w i : O_E) * (algebraMap O O_E (u i : O) * algebraMap O O_E (U.ϖ ^ a i)) *
                (w i : O_E)
              = (star (w i : O_E) * algebraMap O O_E (u i : O) * (w i : O_E)) *
                algebraMap O O_E (U.ϖ ^ a i) := by ring
            _ = algebraMap O O_E (U.ϖ ^ a i) := by rw [hnorm, one_mul]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k _
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        rw [Finset.sum_eq_zero]; · simp
        intro l _; by_cases hlk : l = k
        · subst hlk; simp [Ne.symm hij]
        · simp [hlk]
      · simp [hkj]
  rw [show (g₁ * g₂ * g₃).valᴴ * B * (g₁ * g₂ * g₃).val =
      g₃.valᴴ * ((g₁ * g₂).valᴴ * B * (g₁ * g₂).val) * g₃.val by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc], h1]
  ext i j
  rw [permGL_conj_apply]
  simp only [Matrix.diagonal_apply, Function.comp_apply, Equiv.apply_eq_iff_eq]

/-- Every Hermitian matrix over `QuotOE U e` lifts to a Hermitian matrix over `O_E`. -/
theorem exists_herm_lift_quot (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : HermQuot U e n) :
    ∃ B : Matrix (Fin n) (Fin n) O_E, B.IsHermitian ∧ B.map (QuotOE.mk U e) = R.1 := by
  have hR : R.1.IsHermitian := (mem_hermQuotAddSubgroup U e n R.1).mp R.2
  have hdiag : ∀ i : Fin n, ∃ a : O, QuotOE.mk U e (algebraMap O O_E a) = R.1 i i := fun i ↦ by
    rcases (QuotOE.star_eq_self_iff U e (R.1 i i)).mp (hR.apply i i) with ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, by rw [← hq]; exact (QuotOE.ofQuotO_mk U e a).symm⟩
  choose d hd using hdiag
  choose off hoff using fun p : Fin n × Fin n ↦ Ideal.Quotient.mk_surjective (R.1 p.1 p.2)
  refine ⟨Matrix.of fun i j ↦
      if i = j then algebraMap O O_E (d i)
      else if i < j then off (i, j)
      else star (off (j, i)),
    Matrix.IsHermitian.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simp only [Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp [U.star_algebraMap_O_OE]
    · by_cases hlt : j < i
      · simp [h, Ne.symm h, hlt, not_lt.mpr (le_of_lt hlt)]
      · have hilt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)
        simp [h, Ne.symm h, hlt, hilt, star_star]
  · simp only [Matrix.map_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp [hd i]
    · by_cases hlt : i < j
      · simp only [h, hlt, ↓reduceIte]; exact hoff (i, j)
      · simp only [h, hlt, ↓reduceIte]
        rw [← QuotOE.mk_star, show QuotOE.mk U e (off (j, i)) = R.1 j i from hoff (j, i),
          hR.apply i j]

/-- Diagonalization of any Hermitian matrix in `HermQuot U e n` by a `GL (Fin n) O_E` element. -/
theorem jacobowitz_diag_quot (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : HermQuot U e n) :
    ∃ (g : GL (Fin n) O_E) (d : Fin n → O),
      ((Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val)ᴴ * R.1 *
        (Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val =
      (Matrix.diagonal (fun i ↦ algebraMap O O_E (d i))).map (QuotOE.mk U e) := by
  obtain ⟨B, hBh, hBmap⟩ := exists_herm_lift_quot U R
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_integral U hBh
  refine ⟨g, d, ?_⟩
  have h1 : (g.valᴴ * B * g.val).map (QuotOE.mk U e) =
      ((Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val)ᴴ * R.1 *
        (Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g).val := by
    rw [Matrix.map_mul, Matrix.map_mul, hBmap]
    rfl
  rw [← h1, hdiag]

private theorem mul_pow_varpi_cancel_OE (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {x y : O_E}
    (h : algebraMap O O_E (U.ϖ ^ k) * x = algebraMap O O_E (U.ϖ ^ k) * y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply U.mul_varpi_cancel_OE
    simpa [pow_succ', map_mul, mul_assoc] using h

private theorem card_range_mul_quotOE [DecidableEq O] (U : UnramifiedQuadEtale O F O_E E)
    (e : ℕ) (a : O) :
    Nat.card (Set.range fun x : QuotOE U e ↦ QuotOE.mk U e (algebraMap O O_E a) * x) =
      (U.resCard ^ 2) ^ (if a = 0 then 0 else e - min (valO U a) e) := by
  by_cases ha : a = 0
  · subst ha
    have hr : Set.range (fun x : QuotOE U e ↦ QuotOE.mk U e (algebraMap O O_E 0) * x) = {0} := by
      ext y; simp
    rw [hr, Nat.card_unique]; simp
  · simp only [ha, ↓reduceIte]
    rcases exists_unit_mul_pow_varpi U ha with ⟨k, u, hau⟩
    have hk : valO U a = k := (valO_eq_iff U ha k).mpr ⟨u, hau⟩
    rw [hk]
    have hrange_u : Set.range (fun x : QuotOE U e ↦ QuotOE.mk U e (algebraMap O O_E a) * x) =
        Set.range (fun x : QuotOE U e ↦ QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * x) := by
      ext y; simp only [Set.mem_range, hau, map_mul]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨QuotOE.mk U e (algebraMap O O_E (u : O)) * x, by
        rw [← hx]; ring⟩, fun ⟨x, hx⟩ ↦ ⟨QuotOE.mk U e (algebraMap O O_E ((u⁻¹ : Oˣ) : O)) * x, ?_⟩⟩
      calc QuotOE.mk U e (algebraMap O O_E (u : O)) *
            QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) *
            (QuotOE.mk U e (algebraMap O O_E ((u⁻¹ : Oˣ) : O)) * x)
          = QuotOE.mk U e (algebraMap O O_E ((u : O) * ((u⁻¹ : Oˣ) : O))) *
            (QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * x) := by simp only [map_mul]; ring
        _ = y := by rw [Units.mul_inv, map_one, map_one, one_mul, hx]
    rw [hrange_u]
    by_cases hke : e ≤ k
    · have h0 : QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (map_dvd (algebraMap O O_E) (pow_dvd_pow U.ϖ hke)))
      have hr : Set.range (fun x : QuotOE U e ↦
          QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * x) = {0} := by
        ext y; simp only [Set.mem_range, Set.mem_singleton_iff, h0, zero_mul]
        exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
      rw [hr, Nat.card_unique, min_eq_right hke, Nat.sub_self, pow_zero]
    · have hlt : k ≤ e := le_of_not_ge hke
      rw [min_eq_left hlt]
      let f : QuotOE U (e - k) →
          Set.range (fun x : QuotOE U e ↦ QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * x) :=
        fun z ↦ Quotient.liftOn' z
          (fun x ↦ ⟨QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * QuotOE.mk U e x, ⟨_, rfl⟩⟩)
          (fun x y hxy ↦ Subtype.ext (by
            rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hxy) with ⟨c, hc⟩
            change QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * QuotOE.mk U e x =
              QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k)) * QuotOE.mk U e y
            rw [← map_mul, ← map_mul]
            exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by
              rw [← mul_sub, hc, ← mul_assoc, ← map_mul, ← pow_add,
                Nat.add_sub_of_le hlt]⟩)))
      have hfbij : Function.Bijective f :=
        ⟨fun z₁ z₂ h ↦ Quotient.inductionOn₂' z₁ z₂ (fun x y hxy ↦ by
          have h1 : QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k) * x) =
              QuotOE.mk U e (algebraMap O O_E (U.ϖ ^ k) * y) := by
            simpa [f, map_mul] using congrArg Subtype.val hxy
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨c, hc⟩
          rw [← mul_sub, show U.ϖ ^ e = U.ϖ ^ k * U.ϖ ^ (e - k) by
              rw [← pow_add, Nat.add_sub_of_le hlt], map_mul, mul_assoc] at hc
          exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
            ⟨c, mul_pow_varpi_cancel_OE U k hc⟩)) h,
        fun ⟨y, ⟨z, hz⟩⟩ ↦ by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          exact ⟨QuotOE.mk U (e - k) x, Subtype.ext hz⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hfbij), QuotOE.card, pow_mul]

/-- Explicit formula for `denomExpQuot` on a diagonal matrix over `O`. -/
theorem denomExpQuot_diagonal [DecidableEq O] (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    (e : ℕ) (d : Fin n → O) :
    denomExpQuot U ((Matrix.diagonal (fun i ↦ algebraMap O O_E (d i))).map (QuotOE.mk U e)) =
      ∑ i : Fin n, if d i = 0 then 0 else e - min (valO U (d i)) e := by
  let D := (Matrix.diagonal (fun i ↦ algebraMap O O_E (d i))).map (QuotOE.mk U e)
  have hmulVec : ∀ v : Fin n → QuotOE U e, D.mulVec v =
      fun i ↦ QuotOE.mk U e (algebraMap O O_E (d i)) * v i := fun v ↦ by
    funext i; simp only [D, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  let equiv : Set.range D.mulVec ≃
      (∀ i : Fin n, Set.range fun x : QuotOE U e ↦
        QuotOE.mk U e (algebraMap O O_E (d i)) * x) :=
    { toFun := fun ⟨y, hy⟩ i ↦ ⟨y i, ⟨hy.choose i, by
        have h := congrFun hy.choose_spec i
        rwa [hmulVec] at h⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, ⟨fun i ↦ (f i).2.choose, by
        funext i; rw [hmulVec]; exact (f i).2.choose_spec⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have hcard : Nat.card (Set.range D.mulVec) =
      (U.resCard ^ 2) ^ (∑ i : Fin n, if d i = 0 then 0 else e - min (valO U (d i)) e) := by
    rw [Nat.card_congr equiv, Nat.card_pi]
    simp_rw [card_range_mul_quotOE U e]
    rw [Finset.prod_pow_eq_pow_sum]
  have hbase : 1 < U.resCard ^ 2 := by have := U.two_le_resCard; nlinarith
  rw [denomExpQuot_def, hcard, Nat.log_pow hbase]

/-- `denomExpQuot U R.1 = 0` iff `R.1 = 0` for any `R : HermQuot U e n`. -/
theorem denomExpQuot_eq_zero_iff (U : UnramifiedQuadEtale O F O_E E) {e n : ℕ}
    (R : HermQuot U e n) : denomExpQuot U R.1 = 0 ↔ R.1 = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, denomExpQuot_zero]⟩
  obtain ⟨g, d, hdiag⟩ := jacobowitz_diag_quot U R
  let gq := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
  have h1 : denomExpQuot U ((Matrix.diagonal (fun i ↦ algebraMap O O_E (d i))).map
      (QuotOE.mk U e)) = 0 := by
    rw [← hdiag, denomExpQuot_conj_gl, h0]
  rw [denomExpQuot_diagonal] at h1
  have hD0 : (Matrix.diagonal (fun i ↦ algebraMap O O_E (d i))).map (QuotOE.mk U e) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · have hi : (if d i = 0 then 0 else e - min (valO U (d i)) e) = 0 :=
        Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_univ i)
      by_cases hdi : d i = 0
      · simp [hdi]
      · simp only [hdi, ↓reduceIte] at hi
        have hle : e ≤ valO U (d i) := by omega
        have hdvd : U.ϖ ^ e ∣ d i := (pow_varpi_dvd_iff_le_valO U hdi e).mpr hle
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (map_dvd (algebraMap O O_E) hdvd))
    · exact map_zero _
  rw [hD0] at hdiag
  calc R.1 = (gq.invᴴ * (gq.valᴴ * R.1 * gq.val)) * gq.inv := by
        simp only [Matrix.mul_assoc, gq.val_inv, Matrix.mul_one]
        rw [← Matrix.mul_assoc gq.invᴴ, ← Matrix.conjTranspose_mul, gq.val_inv,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 0 := by rw [hdiag]; simp

end JacobowitzDiag

end UnitarySiegel
