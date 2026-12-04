module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Borel Flag Algebras and Fixed-Weight Ordinary Framed Lifting Rings in Rank Three
This module develops fixed-weight Borel-ordinary local framed liftings in rank three:
1. Regular weight frames `BorelWeightFrame`, `bfrSpread`, `bfrDetWeight`, `bfrInertialCharHom`.
2. Borel subalgebras `borelSubalg3 R ≃ₗ[R] (Fin 6 → R)`, `nilpotentUpper3 R`, `borelUnipotentGL`,
   `borelTorusGL`, and semidirect decomposition `B_3(R) = T_3(R) ⋉ U_3(R)` via `borelDiagHom`.
3. Adapted flag charts `BorelFlagCoord3`, `IsFlagBorelOrdinary`, universal closed subschemes
   `BorelFlagOrdinaryRing ρ` (`borelFlagOrdinaryRingEquiv`), functoriality, and Borel gauge action.
4. Square-zero thickenings `IsBorelSqZeroExt`, Newton-Neumann lifting, adapted-flag uniqueness,
   and `MvPowerSeries` formal smoothness, plus ground producers (`ℓ = 5, 7, 11`) and obstructions.
## References
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*, Math. Ann.
  **373** (2019), 1341–1427, Section 3.1 (Definition 3.1.3 and Proposition 3.1.4).
* J. Thorne, *On the automorphy of l-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920, Section 3.3.
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.BorelFlagRing3
open Matrix
private theorem fin3_sum_eq {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ k : Fin 3, f k) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private theorem mat3_ext_entries {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B :=
  Matrix.ext <| forall_fin3 (forall_fin3 h00 h01 h02) (forall_fin3 h10 h11 h12)
    (forall_fin3 h20 h21 h22)
/-! ### 1. Subtraction-Free Split Place and Regular Inertial Weight Frame -/
/-- Subtraction-free parameter record for `ℓ ≥ 5`, `d_w ≥ 1`, and weights `λ_3 < λ_2 < λ_1`. -/
structure BorelWeightFrame where
  /-- Nonnegative shift parameterizing the odd prime `ℓ = 2 * primeShift + 5 ≥ 5`. -/
  primeShift : ℕ
  /-- Nonnegative shift parameterizing the local degree `d_w = degShift + 1 ≥ 1`. -/
  degShift : ℕ
  /-- Lowest inertial cocharacter weight `λ_3 ∈ ℕ`. -/
  lowWeight : ℕ
  /-- Nonnegative shift parameterizing the lower weight gap `g_{23} = gap23Shift + 1 ≥ 1`. -/
  gap23Shift : ℕ
  /-- Nonnegative shift parameterizing the upper weight gap `g_{12} = gap12Shift + 1 ≥ 1`. -/
  gap12Shift : ℕ
/-- Componentwise extensionality for `BorelWeightFrame`. -/
@[scoped ext] theorem borelWeightFrame_ext {w₁ w₂ : BorelWeightFrame}
    (hp : w₁.primeShift = w₂.primeShift) (hd : w₁.degShift = w₂.degShift)
    (hl : w₁.lowWeight = w₂.lowWeight) (hg23 : w₁.gap23Shift = w₂.gap23Shift)
    (hg12 : w₁.gap12Shift = w₂.gap12Shift) : w₁ = w₂ := by
  rcases w₁ with ⟨_, _, _, _, _⟩
  rcases w₂ with ⟨_, _, _, _, _⟩
  simp_all
/-- Odd prime parameter `ℓ = 2 * primeShift + 5 ≥ 5` attached to `w`. -/
def bfrPrime (w : BorelWeightFrame) : ℕ := 2 * w.primeShift + 5
/-- Split local degree `d_w = [F_w : ℚ_ℓ] = degShift + 1 ≥ 1` attached to `w`. -/
def bfrLocalDeg (w : BorelWeightFrame) : ℕ := w.degShift + 1
/-- Positive weight gap `g_{23} = λ_2 - λ_3 = gap23Shift + 1 ≥ 1`. -/
def bfrGap23 (w : BorelWeightFrame) : ℕ := w.gap23Shift + 1
/-- Positive weight gap `g_{12} = λ_1 - λ_2 = gap12Shift + 1 ≥ 1`. -/
def bfrGap12 (w : BorelWeightFrame) : ℕ := w.gap12Shift + 1
/-- Lowest cocharacter weight `λ_3` of `w`. -/
def bfrLowWeight (w : BorelWeightFrame) : ℕ := w.lowWeight
/-- Middle cocharacter weight `λ_2 = λ_3 + g_{23}` of `w`. -/
def bfrMidWeight (w : BorelWeightFrame) : ℕ := w.lowWeight + bfrGap23 w
/-- Highest cocharacter weight `λ_1 = λ_2 + g_{12}` of `w`. -/
def bfrHighWeight (w : BorelWeightFrame) : ℕ := bfrMidWeight w + bfrGap12 w
/-- Total weight spread `λ_1 - λ_3 = g_{23} + g_{12} ≥ 2` of `w`. -/
def bfrSpread (w : BorelWeightFrame) : ℕ := bfrGap23 w + bfrGap12 w
/-- Total determinant weight `λ_1 + λ_2 + λ_3` of `w`. -/
def bfrDetWeight (w : BorelWeightFrame) : ℕ := bfrHighWeight w + bfrMidWeight w + bfrLowWeight w
/-- Relative formal power-series variable count `9 + 3 * d_w` at local degree `d_w`. -/
def bfrUniversalVars (w : BorelWeightFrame) : ℕ := 9 + 3 * bfrLocalDeg w
/-- Decreasing diagonal inertial weight profile `(λ_1, λ_2, λ_3)` indexed by `Fin 3`. -/
def bfrWeightAt (w : BorelWeightFrame) (i : Fin 3) : ℕ :=
  ![bfrHighWeight w, bfrMidWeight w, bfrLowWeight w] i
@[scoped simp]
theorem bfrWeightAt_zero (w : BorelWeightFrame) : bfrWeightAt w 0 = bfrHighWeight w := rfl
@[scoped simp]
theorem bfrWeightAt_one (w : BorelWeightFrame) : bfrWeightAt w 1 = bfrMidWeight w := rfl
@[scoped simp]
theorem bfrWeightAt_two (w : BorelWeightFrame) : bfrWeightAt w 2 = bfrLowWeight w := rfl
/-- Positivity and parity bounds `ℓ ≥ 5`, `Odd ℓ`, `d_w ≥ 1`, and `9 + 3 * d_w ≥ 12`. -/
theorem bfrPrime_and_deg_bounds (w : BorelWeightFrame) :
    5 ≤ bfrPrime w ∧ Odd (bfrPrime w) ∧ 1 ≤ bfrLocalDeg w ∧ 12 ≤ bfrUniversalVars w := by
  dsimp [bfrPrime, bfrLocalDeg, bfrUniversalVars]
  exact ⟨by omega, ⟨w.primeShift + 2, by ring⟩, by omega, by omega⟩
/-- Strict regularity `λ_3 < λ_2 < λ_1` and spread identity `λ_1 = λ_3 + bfrSpread w` (`≥ 2`). -/
theorem bfrWeight_regular_order (w : BorelWeightFrame) :
    bfrLowWeight w < bfrMidWeight w ∧ bfrMidWeight w < bfrHighWeight w ∧
      2 ≤ bfrSpread w ∧ bfrHighWeight w = bfrLowWeight w + bfrSpread w := by
  dsimp [bfrLowWeight, bfrMidWeight, bfrHighWeight, bfrSpread, bfrGap23, bfrGap12]
  exact ⟨by omega, by omega, by omega, by ring⟩
/-- Strict antitone property `i < j → bfrWeightAt w j < bfrWeightAt w i` of `(λ_1, λ_2, λ_3)`. -/
theorem bfrWeightAt_strictAnti (w : BorelWeightFrame) : StrictAnti (bfrWeightAt w) :=
  have h12 : bfrMidWeight w < bfrHighWeight w := (bfrWeight_regular_order w).2.1
  have h23 : bfrLowWeight w < bfrMidWeight w := (bfrWeight_regular_order w).1
  forall_fin3
    (forall_fin3 (fun h ↦ absurd rfl (ne_of_lt h)) (fun _ ↦ h12) (fun _ ↦ lt_trans h23 h12))
    (forall_fin3 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd rfl (ne_of_lt h)) (fun _ ↦ h23))
    (forall_fin3 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun h ↦ absurd rfl (ne_of_lt h)))
/-- Subtraction-free expansion of the determinant weight `λ_1 + λ_2 + λ_3`. -/
theorem bfrDetWeight_expansion (w : BorelWeightFrame) :
    bfrDetWeight w = 3 * bfrLowWeight w + 2 * bfrGap23 w + bfrGap12 w ∧
      1 ≤ bfrGap23 w ∧ 1 ≤ bfrGap12 w := by
  dsimp [bfrDetWeight, bfrHighWeight, bfrMidWeight, bfrLowWeight, bfrGap23, bfrGap12]
  exact ⟨by ring, by omega, by omega⟩
/-- Multiplicative inertial diagonal character homomorphism `t ↦ (t^{λ_1}, t^{λ_2}, t^{λ_3})`. -/
def bfrInertialCharHom {R : Type*} [CommRing R] (w : BorelWeightFrame) : Rˣ →* (Fin 3 → Rˣ) where
  toFun t i := t ^ bfrWeightAt w i
  map_one' := funext fun _ ↦ one_pow _
  map_mul' s t := funext fun _ ↦ mul_pow s t _
@[scoped simp] theorem bfrInertialCharHom_apply {R : Type*} [CommRing R] (w : BorelWeightFrame)
    (t : Rˣ) (i : Fin 3) : bfrInertialCharHom w t i = t ^ bfrWeightAt w i := rfl
/-- Determinant product and adjacent gap-power ratio identities for `bfrInertialCharHom`. -/
theorem bfrInertialCharHom_det_and_gaps {R : Type*} [CommRing R] (w : BorelWeightFrame) (t : Rˣ) :
    bfrInertialCharHom w t 0 * bfrInertialCharHom w t 1 * bfrInertialCharHom w t 2 =
        t ^ bfrDetWeight w ∧
      bfrInertialCharHom w t 1 * t ^ bfrGap12 w = bfrInertialCharHom w t 0 ∧
      bfrInertialCharHom w t 2 * t ^ bfrGap23 w = bfrInertialCharHom w t 1 ∧
      bfrInertialCharHom w t 2 * t ^ bfrSpread w = bfrInertialCharHom w t 0 := by
  simp only [bfrInertialCharHom_apply, bfrWeightAt_zero, bfrWeightAt_one, bfrWeightAt_two,
    ← pow_add]
  exact ⟨rfl, rfl, rfl, congrArg (t ^ ·) (bfrWeight_regular_order w).2.2.2.symm⟩
/-! ### 2. Rank-Three Borel Subalgebra, Unipotent Radical, and Semidirect Product -/
/-- Predicate cutting out `3 × 3` upper-triangular Borel matrices (`j < i → M i j = 0`). -/
def IsBorelUpper3 {R : Type*} [Zero R] (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, j < i → M i j = 0
/-- Predicate cutting out `3 × 3` strictly upper-triangular matrices (`j ≤ i → N i j = 0`). -/
def IsStrictUpper3 {R : Type*} [Zero R] (N : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, j ≤ i → N i j = 0
/-- Entrywise vanishing characterization of `IsBorelUpper3` at `(1, 0)`, `(2, 0)`, and `(2, 1)`. -/
theorem isBorelUpper3_iff_entries {R : Type*} [Zero R] (M : Matrix (Fin 3) (Fin 3) R) :
    IsBorelUpper3 M ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
  refine ⟨fun h ↦ ⟨h 1 0 (by decide), h 2 0 (by decide), h 2 1 (by decide)⟩, ?_⟩
  rintro ⟨h10, h20, h21⟩
  exact forall_fin3
    (forall_fin3 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun h ↦ absurd h (by decide)))
    (forall_fin3 (fun _ ↦ h10) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)))
    (forall_fin3 (fun _ ↦ h20) (fun _ ↦ h21) (fun h ↦ absurd h (by decide)))
/-- Entrywise characterization of `IsStrictUpper3` as `IsBorelUpper3` plus vanishing diagonal. -/
theorem isStrictUpper3_iff_borel_and_diag {R : Type*} [Zero R] (N : Matrix (Fin 3) (Fin 3) R) :
    IsStrictUpper3 N ↔ IsBorelUpper3 N ∧ N 0 0 = 0 ∧ N 1 1 = 0 ∧ N 2 2 = 0 := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h i j (le_of_lt hij), h 0 0 (by decide), h 1 1 (by decide),
    h 2 2 (by decide)⟩, ?_⟩
  rintro ⟨hb, h00, h11, h22⟩ i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact hb i j hlt
  · fin_cases j
    · exact h00
    · exact h11
    · exact h22
/-- Explicit `3 × 3` upper-triangular matrix constructed from `6` coordinates. -/
def borelMatOfVec6 {R : Type*} [Zero R] (v : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![v 0, v 3, v 4], ![0, v 1, v 5], ![0, 0, v 2]]
/-- Explicit `3 × 3` strictly upper-triangular matrix with superdiagonal entries `(x, y, z)`. -/
def strictUpperMat3 {R : Type*} [Zero R] (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, x, y], ![0, 0, z], ![0, 0, 0]]
/-- Every `borelMatOfVec6` satisfies `IsBorelUpper3` and `strictUpperMat3` `IsStrictUpper3`. -/
theorem isBorelUpper3_and_isStrictUpper3_mk {R : Type*} [Zero R] (v : Fin 6 → R) (x y z : R) :
    IsBorelUpper3 (borelMatOfVec6 v) ∧ IsStrictUpper3 (strictUpperMat3 x y z) := by
  rw [isBorelUpper3_iff_entries, isStrictUpper3_iff_borel_and_diag, isBorelUpper3_iff_entries]
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
/-- Diagonal entry formula `(A * B) i i = A i i * B i i` for upper-triangular `3 × 3` matrices. -/
theorem borel_mul_diag_apply {R : Type*} [CommRing R] {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelUpper3 A) (hB : IsBorelUpper3 B) (i : Fin 3) :
    (A * B) i i = A i i * B i i := by
  rcases (isBorelUpper3_iff_entries A).mp hA with ⟨hA10, hA20, hA21⟩
  rcases (isBorelUpper3_iff_entries B).mp hB with ⟨hB10, hB20, hB21⟩
  match i with
  | ⟨0, _⟩ =>
    change (A * B) 0 0 = A 0 0 * B 0 0
    rw [Matrix.mul_apply, fin3_sum_eq, hB10, hB20, mul_zero, mul_zero, add_zero, add_zero]
  | ⟨1, _⟩ =>
    change (A * B) 1 1 = A 1 1 * B 1 1
    rw [Matrix.mul_apply, fin3_sum_eq, hA10, hB21, zero_mul, mul_zero, zero_add, add_zero]
  | ⟨2, _⟩ =>
    change (A * B) 2 2 = A 2 2 * B 2 2
    rw [Matrix.mul_apply, fin3_sum_eq, hA20, hA21, zero_mul, zero_mul, zero_add, zero_add]
/-- Closure of `IsBorelUpper3` under matrix multiplication. -/
theorem isBorelUpper3_mul {R : Type*} [CommRing R] {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelUpper3 A) (hB : IsBorelUpper3 B) : IsBorelUpper3 (A * B) := by
  rw [isBorelUpper3_iff_entries] at hA hB ⊢
  rcases hA with ⟨hA10, hA20, hA21⟩
  rcases hB with ⟨hB10, hB20, hB21⟩
  exact ⟨by rw [Matrix.mul_apply, fin3_sum_eq, hA10, hB10, hB20, zero_mul, mul_zero, mul_zero,
      add_zero, add_zero],
    by rw [Matrix.mul_apply, fin3_sum_eq, hA20, hA21, hB20, zero_mul, zero_mul, mul_zero,
      add_zero, add_zero],
    by rw [Matrix.mul_apply, fin3_sum_eq, hA20, hA21, hB21, zero_mul, zero_mul, mul_zero,
      add_zero, add_zero]⟩
/-- The upper-triangular Borel `R`-subalgebra `b_3(R) ⊆ M_3(R)`. -/
def borelSubalg3 (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | IsBorelUpper3 M}
  mul_mem' hA hB := isBorelUpper3_mul hA hB
  one_mem' := (isBorelUpper3_iff_entries 1).mpr
    ⟨Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide),
      Matrix.one_apply_ne (by decide)⟩
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' r := (isBorelUpper3_iff_entries _).mpr
    ⟨by simp [Algebra.algebraMap_eq_smul_one], by simp [Algebra.algebraMap_eq_smul_one],
      by simp [Algebra.algebraMap_eq_smul_one]⟩
@[scoped simp]
theorem mem_borelSubalg3_iff {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M ∈ borelSubalg3 R ↔ IsBorelUpper3 M := Iff.rfl
/-- Explicit `R`-linear equivalence `borelSubalg3 R ≃ₗ[R] (Fin 6 → R)` of rank `6`. -/
def borelSubalg3LinearEquiv (R : Type*) [CommRing R] : borelSubalg3 R ≃ₗ[R] (Fin 6 → R) where
  toFun M := ![M.1 0 0, M.1 1 1, M.1 2 2, M.1 0 1, M.1 0 2, M.1 1 2]
  map_add' _ _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
  map_smul' _ _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
  invFun v := ⟨borelMatOfVec6 v, (isBorelUpper3_and_isStrictUpper3_mk v 0 0 0).1⟩
  left_inv M := by
    rcases (isBorelUpper3_iff_entries M.1).mp M.2 with ⟨h10, h20, h21⟩
    exact Subtype.ext <| Matrix.ext fun
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => h10.symm | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨0, _⟩ => h20.symm | ⟨2, _⟩, ⟨1, _⟩ => h21.symm | ⟨2, _⟩, ⟨2, _⟩ => rfl
  right_inv _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
/-- The strictly upper-triangular nilpotent radical `n_3^+(R) ⊆ M_3(R)` as an `R`-submodule. -/
def nilpotentUpper3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {N | IsStrictUpper3 N}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]
@[scoped simp]
theorem mem_nilpotentUpper3_iff {R : Type*} [CommRing R] (N : Matrix (Fin 3) (Fin 3) R) :
    N ∈ nilpotentUpper3 R ↔ IsStrictUpper3 N := Iff.rfl
/-- Explicit `R`-linear equivalence `nilpotentUpper3 R ≃ₗ[R] (Fin 3 → R)` of rank `3`. -/
def nilpotentUpper3LinearEquiv (R : Type*) [CommRing R] :
    nilpotentUpper3 R ≃ₗ[R] (Fin 3 → R) where
  toFun N := ![N.1 0 1, N.1 0 2, N.1 1 2]
  map_add' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  map_smul' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  invFun v := ⟨strictUpperMat3 (v 0) (v 1) (v 2),
    (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) (v 0) (v 1) (v 2)).2⟩
  left_inv N := by
    rcases (isStrictUpper3_iff_borel_and_diag N.1).mp N.2 with ⟨hb, d0, d1, d2⟩
    rcases (isBorelUpper3_iff_entries N.1).mp hb with ⟨h10, h20, h21⟩
    exact Subtype.ext <| Matrix.ext fun
      | ⟨0, _⟩, ⟨0, _⟩ => d0.symm | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => h10.symm | ⟨1, _⟩, ⟨1, _⟩ => d1.symm | ⟨1, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨0, _⟩ => h20.symm | ⟨2, _⟩, ⟨1, _⟩ => h21.symm | ⟨2, _⟩, ⟨2, _⟩ => d2.symm
  right_inv _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
/-- Coordinate reconstruction for `borelSubalg3LinearEquiv` and `nilpotentUpper3LinearEquiv`. -/
theorem borelSubalg3_and_nilpotentUpper3_equiv_apply {R : Type*} [CommRing R]
    (v : Fin 6 → R) (x y z : R) :
    ((borelSubalg3LinearEquiv R).symm v).1 = borelMatOfVec6 v ∧
      ((nilpotentUpper3LinearEquiv R).symm ![x, y, z]).1 = strictUpperMat3 x y z ∧
      borelSubalg3LinearEquiv R ((borelSubalg3LinearEquiv R).symm v) = v :=
  ⟨rfl, rfl, (borelSubalg3LinearEquiv R).apply_symm_apply v⟩
private theorem strictUpperMat3_mul {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    strictUpperMat3 x₁ y₁ z₁ * strictUpperMat3 x₂ y₂ z₂ = strictUpperMat3 0 (x₁ * z₂) 0 :=
  mat3_ext_entries
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
    (by simp [Matrix.mul_apply, fin3_sum_eq, strictUpperMat3])
private theorem strictUpper_mul_eq {R : Type*} [CommRing R] {A B : Matrix (Fin 3) (Fin 3) R}
    (hA : IsStrictUpper3 A) (hB : IsStrictUpper3 B) :
    A * B = strictUpperMat3 0 (A 0 1 * B 1 2) 0 := by
  have hAe : A = strictUpperMat3 (A 0 1) (A 0 2) (A 1 2) :=
    congrArg Subtype.val ((nilpotentUpper3LinearEquiv R).left_inv ⟨A, hA⟩).symm
  have hBe : B = strictUpperMat3 (B 0 1) (B 0 2) (B 1 2) :=
    congrArg Subtype.val ((nilpotentUpper3LinearEquiv R).left_inv ⟨B, hB⟩).symm
  exact (congrArg₂ (· * ·) hAe hBe).trans (strictUpperMat3_mul _ _ _ _ _ _)
/-- Product of two strictly upper-triangular matrices concentrates at `(0, 2)`, and `N ^ 3 = 0`. -/
theorem mul_and_pow_three_of_isStrictUpper3 {R : Type*} [CommRing R]
    {N₁ N₂ N₃ : Matrix (Fin 3) (Fin 3) R}
    (h₁ : IsStrictUpper3 N₁) (h₂ : IsStrictUpper3 N₂) (h₃ : IsStrictUpper3 N₃) :
    N₁ * N₂ = strictUpperMat3 0 (N₁ 0 1 * N₂ 1 2) 0 ∧ N₁ * N₂ * N₃ = 0 ∧ N₁ ^ 3 = 0 := by
  have hzero : ∀ {C : Matrix (Fin 3) (Fin 3) R} (x : R),
      IsStrictUpper3 C → strictUpperMat3 0 x 0 * C = 0 := fun x hC ↦ by
    rw [strictUpper_mul_eq (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 0 x 0).2 hC]
    exact mat3_ext_entries rfl rfl (zero_mul _) rfl rfl rfl rfl rfl rfl
  refine ⟨strictUpper_mul_eq h₁ h₂, by rw [strictUpper_mul_eq h₁ h₂, hzero _ h₃], ?_⟩
  rw [pow_three, ← mul_assoc, strictUpper_mul_eq h₁ h₁, hzero _ h₁]
/-- Unipotent matrix `I_3 + N` associated to `N ∈ M_3(R)`. -/
def borelUnipotentMat {R : Type*} [Ring R] (N : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R := 1 + N
/-- Truncated Neumann inverse matrix `I_3 - N + N ^ 2` associated to `N ∈ M_3(R)`. -/
def borelUnipotentInvMat {R : Type*} [Ring R] (N : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R := 1 - N + N ^ 2
/-- Two-sided polynomial inverse `(I_3 + N)(I_3 - N + N^2) = I_3` under `IsStrictUpper3`. -/
theorem borelUnipotentMat_mul_inv {R : Type*} [CommRing R] {N : Matrix (Fin 3) (Fin 3) R}
    (hN : IsStrictUpper3 N) :
    borelUnipotentMat N * borelUnipotentInvMat N = 1 ∧
      borelUnipotentInvMat N * borelUnipotentMat N = 1 := by
  have hX := (mul_and_pow_three_of_isStrictUpper3 hN hN hN).2.2
  exact ⟨(by dsimp [borelUnipotentMat, borelUnipotentInvMat]
             noncomm_ring : _ = 1 + N ^ 3).trans (by rw [hX, add_zero]),
    (by dsimp [borelUnipotentMat, borelUnipotentInvMat]
        noncomm_ring : _ = 1 + N ^ 3).trans (by rw [hX, add_zero])⟩
/-- Explicit computable unipotent unit `I_3 + N ∈ GL_3(R)` with inverse `I_3 - N + N ^ 2`. -/
def borelUnipotentGL {R : Type*} [CommRing R] (N : nilpotentUpper3 R) :
    Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨borelUnipotentMat N.1, borelUnipotentInvMat N.1,
    (borelUnipotentMat_mul_inv N.2).1, (borelUnipotentMat_mul_inv N.2).2⟩
@[scoped simp] theorem val_borelUnipotentGL {R : Type*} [CommRing R] (N : nilpotentUpper3 R) :
    (borelUnipotentGL N).val = borelUnipotentMat N.1 := rfl
@[scoped simp] theorem inv_borelUnipotentGL {R : Type*} [CommRing R] (N : nilpotentUpper3 R) :
    (borelUnipotentGL N).inv = borelUnipotentInvMat N.1 := rfl
/-- Diagonal torus group homomorphism `(Fin 3 → Rˣ) →* GL_3(R)` sending `d` to `diag(d)`. -/
def borelTorusGL (R : Type*) [CommRing R] :
    (Fin 3 → Rˣ) →* Matrix.GeneralLinearGroup (Fin 3) R where
  toFun d := ⟨Matrix.diagonal (fun i ↦ (d i).val), Matrix.diagonal (fun i ↦ (d i).inv),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext Matrix.diagonal_one
  map_mul' _ _ := Units.ext (Matrix.diagonal_mul_diagonal _ _).symm
@[scoped simp] theorem val_borelTorusGL {R : Type*} [CommRing R] (d : Fin 3 → Rˣ) :
    (borelTorusGL R d).val = Matrix.diagonal (fun i ↦ (d i).val) := rfl
/-- Predicate cutting out upper-triangular unipotent units in `GL_3(R)`. -/
def IsBorelUnipotent3 {R : Type*} [CommRing R] (u : Matrix.GeneralLinearGroup (Fin 3) R) : Prop :=
  IsBorelUpper3 u.val ∧ ∀ i : Fin 3, u.val i i = 1
/-- Determinant of an upper-triangular `3 × 3` matrix equals the product of its diagonal entries. -/
theorem det_of_isBorelUpper3 {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R}
    (hA : IsBorelUpper3 A) : A.det = A 0 0 * A 1 1 * A 2 2 := by
  rcases (isBorelUpper3_iff_entries A).mp hA with ⟨h10, h20, h21⟩
  rw [Matrix.det_fin_three]
  simp [h10, h20, h21]
/-- Explicit diagonal units of an upper-triangular invertible matrix `u ∈ GL_3(R)`. -/
def borelDiagUnits {R : Type*} [CommRing R] (u : Matrix.GeneralLinearGroup (Fin 3) R)
    (hu : IsBorelUpper3 u.val) : Fin 3 → Rˣ :=
  have hdet : u.val.det * u.inv.det = 1 := by rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]
  have hprod : (u.val 0 0 * u.val 1 1 * u.val 2 2) * u.inv.det = 1 := by
    rwa [← det_of_isBorelUpper3 hu]
  ![⟨u.val 0 0, u.val 1 1 * u.val 2 2 * u.inv.det, by linear_combination hprod,
      by linear_combination hprod⟩,
    ⟨u.val 1 1, u.val 0 0 * u.val 2 2 * u.inv.det, by linear_combination hprod,
      by linear_combination hprod⟩,
    ⟨u.val 2 2, u.val 0 0 * u.val 1 1 * u.inv.det, by linear_combination hprod,
      by linear_combination hprod⟩]
@[scoped simp] theorem val_borelDiagUnits {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin 3) R) (hu : IsBorelUpper3 u.val) (i : Fin 3) :
    (borelDiagUnits u hu i).val = u.val i i :=
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
/-- Inverse of a Borel unit in `GL_3(R)` stays Borel, and `borelDiagUnits` recovers `det`. -/
theorem isBorelUpper3_inv_gl {R : Type*} [CommRing R]
    (u : Matrix.GeneralLinearGroup (Fin 3) R) (hu : IsBorelUpper3 u.val) :
    IsBorelUpper3 u.inv ∧
      (borelDiagUnits u hu 0).val * (borelDiagUnits u hu 1).val *
        (borelDiagUnits u hu 2).val = u.val.det := by
  let d := borelDiagUnits u hu
  let T := borelTorusGL R d
  have hTinv : T.inv = Matrix.diagonal (fun m ↦ (d m).inv) := rfl
  have hbTi : IsBorelUpper3 T.inv := by
    rw [hTinv]
    exact (isBorelUpper3_iff_entries _).mpr ⟨rfl, rfl, rfl⟩
  have hTu : IsBorelUpper3 (T.inv * u.val) := isBorelUpper3_mul hbTi hu
  have hN : IsStrictUpper3 (T.inv * u.val - 1) := by
    rw [isStrictUpper3_iff_borel_and_diag]
    have hd_k : ∀ k : Fin 3, (T.inv * u.val - 1) k k = 0 := fun k ↦ by
      rw [Matrix.sub_apply, hTinv, Matrix.diagonal_mul, Matrix.one_apply_eq,
        ← val_borelDiagUnits u hu k, (d k).inv_val, sub_self]
    exact ⟨fun i j hij ↦ by rw [Matrix.sub_apply, hTu i j hij, Matrix.one_apply_ne (ne_of_gt hij),
      sub_zero], hd_k 0, hd_k 1, hd_k 2⟩
  let U := borelUnipotentGL ⟨T.inv * u.val - 1, hN⟩
  have hmat : T.val * U.val = u.val :=
    (by dsimp [U, borelUnipotentMat]
        noncomm_ring : T.val * U.val = (T.val * T.inv) * u.val).trans (by rw [T.val_inv, one_mul])
  have hmul : u.val * (U.inv * T.inv) = 1 := by
    rw [← hmat]
    exact (by noncomm_ring : T.val * U.val * (U.inv * T.inv) = T.val * (U.val * U.inv) * T.inv
      ).trans (by rw [U.val_inv, mul_one, T.val_inv])
  have hinv_eq : u.inv = U.inv * T.inv := by
    calc u.inv = u.inv * (u.val * (U.inv * T.inv)) := by rw [hmul, mul_one]
      _ = U.inv * T.inv := by rw [← mul_assoc, u.inv_val, one_mul]
  have hbN := ((isStrictUpper3_iff_borel_and_diag _).mp hN).1
  have hbN2 : IsBorelUpper3 ((T.inv * u.val - 1) ^ 2) := sq (T.inv * u.val - 1) ▸
    isBorelUpper3_mul hbN hbN
  refine ⟨hinv_eq ▸ isBorelUpper3_mul (fun i j hij ↦ ?_) hbTi, (det_of_isBorelUpper3 hu).symm⟩
  change borelUnipotentInvMat (T.inv * u.val - 1) i j = 0
  unfold borelUnipotentInvMat
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hij), hbN i j hij,
    hbN2 i j hij, sub_zero, add_zero]
/-- The upper-triangular Borel subgroup `B_3(R) ≤ GL_3(R)` over any commutative ring `R`. -/
def borelSubgroup3 (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {u | IsBorelUpper3 u.val}
  mul_mem' hA hB := isBorelUpper3_mul hA hB
  one_mem' := (borelSubalg3 R).one_mem
  inv_mem' {u} hu := (isBorelUpper3_inv_gl u hu).1
@[scoped simp]
theorem mem_borelSubgroup3_iff {R : Type*} [CommRing R] (u : Matrix.GeneralLinearGroup (Fin 3) R) :
    u ∈ borelSubgroup3 R ↔ IsBorelUpper3 u.val := Iff.rfl
/-- Unipotent subgroup `U_3(R) ≤ GL_3(R)` of upper-triangular matrices with unit diagonal `1`. -/
def borelUnipotentSubgroup3 (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {u | IsBorelUnipotent3 u}
  mul_mem' {u v} hu hv := ⟨isBorelUpper3_mul hu.1 hv.1, fun i ↦ by
    change (u.val * v.val) i i = 1
    rw [borel_mul_diag_apply hu.1 hv.1 i, hu.2 i, hv.2 i, mul_one]⟩
  one_mem' := ⟨(borelSubgroup3 R).one_mem, fun i ↦ Matrix.one_apply_eq i⟩
  inv_mem' {u} hu := by
    have hinv_b : IsBorelUpper3 u.inv := (isBorelUpper3_inv_gl u hu.1).1
    refine ⟨hinv_b, fun i ↦ ?_⟩
    have h1 : (u.inv * u.val) i i = 1 :=
      (congrArg (fun M ↦ M i i) u.inv_val).trans (Matrix.one_apply_eq i)
    rwa [borel_mul_diag_apply hinv_b hu.1 i, hu.2 i, mul_one] at h1
/-- Membership of `borelUnipotentGL` in `borelUnipotentSubgroup3` and `borelTorusGL` in `B_3`. -/
theorem mem_borelUnipotentSubgroup3_gl {R : Type*} [CommRing R]
    (N : nilpotentUpper3 R) (d : Fin 3 → Rˣ) :
    borelUnipotentGL N ∈ borelUnipotentSubgroup3 R ∧ borelTorusGL R d ∈ borelSubgroup3 R := by
  change IsBorelUnipotent3 (borelUnipotentGL N) ∧ IsBorelUpper3 (borelTorusGL R d).val
  exact ⟨⟨fun i j hij ↦ by
      rw [val_borelUnipotentGL, borelUnipotentMat, Matrix.add_apply,
        Matrix.one_apply_ne (ne_of_gt hij), N.2 i j (le_of_lt hij), add_zero],
    fun i ↦ by
      rw [val_borelUnipotentGL, borelUnipotentMat, Matrix.add_apply, Matrix.one_apply_eq,
        N.2 i i (le_refl i), add_zero]⟩,
   (isBorelUpper3_iff_entries _).mpr ⟨rfl, rfl, rfl⟩⟩
/-- Multiplicative diagonal character projection `χ_diag : B_3(R) →* (Fin 3 → Rˣ)`. -/
def borelDiagHom (R : Type*) [CommRing R] : borelSubgroup3 R →* (Fin 3 → Rˣ) where
  toFun b := borelDiagUnits b.1 b.2
  map_one' := funext fun i ↦ Units.ext <| (val_borelDiagUnits _ _ i).trans (Matrix.one_apply_eq i)
  map_mul' a b := funext fun i ↦ Units.ext <|
    (val_borelDiagUnits (a * b).1 (a * b).2 i).trans <|
      (borel_mul_diag_apply a.2 b.2 i).trans
        (congrArg₂ (· * ·) (val_borelDiagUnits a.1 a.2 i) (val_borelDiagUnits b.1 b.2 i)).symm
@[scoped simp]
theorem val_borelDiagHom_apply {R : Type*} [CommRing R] (b : borelSubgroup3 R) (i : Fin 3) :
    (borelDiagHom R b i).val = b.1.val i i := val_borelDiagUnits b.1 b.2 i
/-- Torus section `(Fin 3 → Rˣ) →* borelSubgroup3 R` splitting `borelDiagHom R`. -/
def borelTorusSubgroupHom (R : Type*) [CommRing R] : (Fin 3 → Rˣ) →* borelSubgroup3 R where
  toFun d := ⟨borelTorusGL R d, (isBorelUpper3_iff_entries _).mpr ⟨rfl, rfl, rfl⟩⟩
  map_one' := Subtype.ext (map_one (borelTorusGL R))
  map_mul' d₁ d₂ := Subtype.ext (map_mul (borelTorusGL R) d₁ d₂)
/-- Explicit inverse element inside `borelSubgroup3 R`. -/
def borelSubgroupInv {R : Type*} [CommRing R] (g : borelSubgroup3 R) : borelSubgroup3 R :=
  ⟨⟨g.1.inv, g.1.val, g.1.inv_val, g.1.val_inv⟩, (isBorelUpper3_inv_gl g.1 g.2).1⟩
/-- Canonical unipotent factor `u = diag(b_{00}, b_{11}, b_{22})⁻¹ * b` of `b ∈ B_3(R)`. -/
def borelUnipotentFactor {R : Type*} [CommRing R] (b : borelSubgroup3 R) : borelSubgroup3 R :=
  borelTorusSubgroupHom R (fun i ↦ ⟨(borelDiagHom R b i).inv, (borelDiagHom R b i).val,
    (borelDiagHom R b i).inv_val, (borelDiagHom R b i).val_inv⟩) * b
/-- Semidirect factorization `b = T(χ_diag(b)) * u` in `B_3(R)` and `borelDiagHom` invariance. -/
theorem borelSubgroup3_semidirect {R : Type*} [CommRing R] (b g : borelSubgroup3 R) :
    borelDiagHom R (borelTorusSubgroupHom R (borelDiagHom R b)) = borelDiagHom R b ∧
      b = borelTorusSubgroupHom R (borelDiagHom R b) * borelUnipotentFactor b ∧
      IsBorelUnipotent3 (borelUnipotentFactor b).1 ∧
      borelDiagHom R (g * b * borelSubgroupInv g) = borelDiagHom R b := by
  have hsec : ∀ d : Fin 3 → Rˣ, borelDiagHom R (borelTorusSubgroupHom R d) = d := fun d ↦
    funext fun i ↦ Units.ext <| (val_borelDiagHom_apply _ i).trans
      (Matrix.diagonal_apply_eq (fun k ↦ (d k).val) i)
  have hinv_d : (borelDiagHom R b * fun i ↦ ⟨(borelDiagHom R b i).inv, (borelDiagHom R b i).val,
      (borelDiagHom R b i).inv_val, (borelDiagHom R b i).val_inv⟩) = 1 :=
    funext fun i ↦ Units.ext (borelDiagHom R b i).val_inv
  have hg_mul : g * borelSubgroupInv g = 1 := Subtype.ext <| Units.ext g.1.val_inv
  refine ⟨hsec (borelDiagHom R b), ?_, ⟨(borelUnipotentFactor b).2, fun i ↦ ?_⟩, ?_⟩
  · unfold borelUnipotentFactor
    rw [← mul_assoc, ← map_mul, hinv_d, map_one, one_mul]
  · have hdiag : borelDiagHom R (borelUnipotentFactor b) = 1 := by
      unfold borelUnipotentFactor
      rw [map_mul, hsec]
      exact funext fun k ↦ Units.ext (borelDiagHom R b k).inv_val
    simpa [val_borelDiagHom_apply] using congrArg (fun f : Fin 3 → Rˣ ↦ (f i).val) hdiag
  · rw [map_mul, map_mul, mul_comm (borelDiagHom R g) (borelDiagHom R b), mul_assoc,
      ← map_mul, hg_mul, map_one, mul_one]
/-- Uniqueness of `b = T(d) * u` in `B_3(R)` and `ker(borelDiagHom R) = U_3(R)`. -/
theorem borelSubgroup3_factorization_unique {R : Type*} [CommRing R]
    (b u : borelSubgroup3 R) (d : Fin 3 → Rˣ) :
    (u ∈ (borelDiagHom R).ker ↔ IsBorelUnipotent3 u.1) ∧
      (b = borelTorusSubgroupHom R d * u → IsBorelUnipotent3 u.1 →
        d = borelDiagHom R b ∧ u = borelUnipotentFactor b) := by
  have hker : u ∈ (borelDiagHom R).ker ↔ IsBorelUnipotent3 u.1 := by
    rw [MonoidHom.mem_ker]
    refine ⟨fun hu ↦ ⟨u.2, fun i ↦ ?_⟩, fun ⟨_, hu1⟩ ↦ ?_⟩
    · simpa [val_borelDiagHom_apply] using congrArg (fun f : Fin 3 → Rˣ ↦ (f i).val) hu
    · exact funext fun i ↦ Units.ext ((val_borelDiagHom_apply u i).trans (hu1 i))
  refine ⟨hker, fun hb hu ↦ ?_⟩
  have hd : d = borelDiagHom R b := by
    rw [hb, map_mul, hker.mpr hu, mul_one]
    exact funext fun i ↦ Units.ext <|
      (Matrix.diagonal_apply_eq (fun k ↦ (d k).val) i).symm.trans
        (val_borelDiagHom_apply (borelTorusSubgroupHom R d) i).symm
  subst hd
  exact ⟨rfl, mul_left_cancel (hb.symm.trans (borelSubgroup3_semidirect b 1).2.1)⟩
/-! ### 3. Fixed-Weight Borel-Ordinary Framed Liftings and Closed-Subscheme Representability -/
/-- Predicate cutting out strictly lower-triangular `3 × 3` matrices (`i ≤ j → L i j = 0`). -/
def IsStrictLower3 {R : Type*} [Zero R] (L : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j : Fin 3, i ≤ j → L i j = 0
/-- Explicit strictly lower-triangular `3 × 3` matrix with entries `(a, b, c)`. -/
def strictLowerMat3 {R : Type*} [Zero R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![0, 0, 0], ![a, 0, 0], ![b, c, 0]]
/-- Every `strictLowerMat3 a b c` satisfies `IsStrictLower3` and has nilpotent cube zero. -/
theorem isStrictLower3_and_pow_three {R : Type*} [CommRing R] (a b c : R) :
    (strictLowerMat3 a b c ^ 2 = strictLowerMat3 0 (c * a) 0) ∧
      (strictLowerMat3 a b c ^ 3 = 0) ∧ IsStrictLower3 (strictLowerMat3 a b c) := by
  have hlow : IsStrictLower3 (strictLowerMat3 a b c) :=
    forall_fin3 (forall_fin3 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (forall_fin3 (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (forall_fin3 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl))
  have hmul : ∀ x y z u v w : R,
      strictLowerMat3 x y z * strictLowerMat3 u v w = strictLowerMat3 0 (z * u) 0 :=
    fun x y z u v w ↦ mat3_ext_entries
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
      (by simp [Matrix.mul_apply, fin3_sum_eq, strictLowerMat3])
  refine ⟨(sq _).trans (hmul a b c a b c), ?_, hlow⟩
  rw [pow_three, ← mul_assoc, hmul a b c a b c, hmul 0 (c * a) 0 a b c, zero_mul]
  exact mat3_ext_entries rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- Big-cell lower-triangular coordinate chart for `3`-step flags reducing to the standard flag. -/
structure BorelFlagCoord3 (R : Type*) where
  /-- Strictly lower-triangular coordinate `L_{1,0}`. -/
  low10 : R
  /-- Strictly lower-triangular coordinate `L_{2,0}`. -/
  low20 : R
  /-- Strictly lower-triangular coordinate `L_{2,1}`. -/
  low21 : R
/-- Componentwise extensionality for `BorelFlagCoord3`. -/
@[scoped ext] theorem borelFlagCoord3_ext {R : Type*} {c₁ c₂ : BorelFlagCoord3 R}
    (h10 : c₁.low10 = c₂.low10) (h20 : c₁.low20 = c₂.low20) (h21 : c₁.low21 = c₂.low21) :
    c₁ = c₂ := by
  rcases c₁ with ⟨_, _, _⟩
  rcases c₂ with ⟨_, _, _⟩
  simp_all
/-- Origin `(0, 0, 0)` of `BorelFlagCoord3 R`, representing the standard `3`-step flag. -/
def stdBorelFlagCoord3 (R : Type*) [Zero R] : BorelFlagCoord3 R := ⟨0, 0, 0⟩
/-- Pushforward of big-cell flag coordinates along any function `f : A → B`. -/
def mapBorelFlagCoord3 {A B : Type*} (f : A → B) (c : BorelFlagCoord3 A) : BorelFlagCoord3 B :=
  ⟨f c.low10, f c.low20, f c.low21⟩
/-- Strictly lower-triangular matrix `L ∈ n_3^-(R)` attached to `c : BorelFlagCoord3 R`. -/
def flagCoordLowerMat {R : Type*} [Zero R] (c : BorelFlagCoord3 R) : Matrix (Fin 3) (Fin 3) R :=
  strictLowerMat3 c.low10 c.low20 c.low21
/-- Unipotent lower-triangular flag-change basis unit `g = I_3 + L ∈ GL_3(R)`. -/
def flagCoordBasisGL {R : Type*} [CommRing R] (c : BorelFlagCoord3 R) :
    Matrix.GeneralLinearGroup (Fin 3) R :=
  have hcube : flagCoordLowerMat c ^ 3 = 0 :=
    (isStrictLower3_and_pow_three c.low10 c.low20 c.low21).2.1
  ⟨1 + flagCoordLowerMat c, 1 - flagCoordLowerMat c + flagCoordLowerMat c ^ 2,
    (by noncomm_ring : _ = 1 + flagCoordLowerMat c ^ 3).trans (by rw [hcube, add_zero]),
    (by noncomm_ring : _ = 1 + flagCoordLowerMat c ^ 3).trans (by rw [hcube, add_zero])⟩
@[scoped simp] theorem val_flagCoordBasisGL {R : Type*} [CommRing R] (c : BorelFlagCoord3 R) :
    (flagCoordBasisGL c).val = 1 + flagCoordLowerMat c := rfl
@[scoped simp] theorem inv_flagCoordBasisGL {R : Type*} [CommRing R] (c : BorelFlagCoord3 R) :
    (flagCoordBasisGL c).inv = 1 - flagCoordLowerMat c + flagCoordLowerMat c ^ 2 := rfl
/-- Predicate expressing that `c : BorelFlagCoord3 A` reduces mod `ker π` to the standard flag. -/
def IsStandardModKer {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B)
    (c : BorelFlagCoord3 A) : Prop :=
  c.low10 ∈ RingHom.ker π ∧ c.low20 ∈ RingHom.ker π ∧ c.low21 ∈ RingHom.ker π
/-- Framed rank-three local representation at a split place. -/
structure BorelFramedLift3 (R : Type*) [CommRing R] where
  /-- Underlying subtraction-free regular inertial weight frame. -/
  frame : BorelWeightFrame
  /-- Inertial uniformizer reciprocity unit `t ∈ Rˣ`. -/
  inertUnit : Rˣ
  /-- Framed local inertia transition matrix in `GL_3(R)`. -/
  inertiaGL : Matrix.GeneralLinearGroup (Fin 3) R
  /-- Framed local arithmetic Frobenius transition matrix in `GL_3(R)`. -/
  frobGL : Matrix.GeneralLinearGroup (Fin 3) R
/-- Pushforward of a `BorelFramedLift3` along a ring homomorphism `f : A →+* B`. -/
def mapBorelFramedLift3 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (ρ : BorelFramedLift3 A) : BorelFramedLift3 B :=
  ⟨ρ.frame, Units.map f.toMonoidHom ρ.inertUnit,
    Matrix.GeneralLinearGroup.map f ρ.inertiaGL, Matrix.GeneralLinearGroup.map f ρ.frobGL⟩
/-- Flag-adapted inertia matrix `(I_3 - L + L^2) * ρ.inertiaGL * (I_3 + L)` on `c`. -/
def adaptedInertiaMat {R : Type*} [CommRing R] (ρ : BorelFramedLift3 R)
    (c : BorelFlagCoord3 R) : Matrix (Fin 3) (Fin 3) R :=
  (flagCoordBasisGL c).inv * ρ.inertiaGL.val * (flagCoordBasisGL c).val
/-- Flag-adapted Frobenius matrix `(I_3 - L + L^2) * ρ.frobGL * (I_3 + L)` on `c`. -/
def adaptedFrobMat {R : Type*} [CommRing R] (ρ : BorelFramedLift3 R)
    (c : BorelFlagCoord3 R) : Matrix (Fin 3) (Fin 3) R :=
  (flagCoordBasisGL c).inv * ρ.frobGL.val * (flagCoordBasisGL c).val
/-- Geraghty-Thorne fixed-weight Borel-ordinary condition (Definition 3.1.3). -/
def IsFlagBorelOrdinary {R : Type*} [CommRing R] (ρ : BorelFramedLift3 R)
    (c : BorelFlagCoord3 R) : Prop :=
  IsBorelUpper3 (adaptedInertiaMat ρ c) ∧
    (∀ i : Fin 3, adaptedInertiaMat ρ c i i = (bfrInertialCharHom ρ.frame ρ.inertUnit i).val) ∧
    IsBorelUpper3 (adaptedFrobMat ρ c)
/-- Universal coordinate point `(X 0, X 1, X 2)` in `MvPolynomial (Fin 3) A`. -/
noncomputable def univBorelFlagCoord3 (A : Type*) [CommRing A] :
    BorelFlagCoord3 (MvPolynomial (Fin 3) A) :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩
/-- Nine explicit polynomial generators cutting out the relative flag-ordinary subscheme. -/
noncomputable def borelFlagOrdinaryGen {A : Type*} [CommRing A] (ρ : BorelFramedLift3 A) :
    Fin 9 → MvPolynomial (Fin 3) A :=
  let ρP := mapBorelFramedLift3 (MvPolynomial.C (R := A) (σ := Fin 3)) ρ
  let cP := univBorelFlagCoord3 A
  ![adaptedInertiaMat ρP cP 1 0, adaptedInertiaMat ρP cP 2 0, adaptedInertiaMat ρP cP 2 1,
    adaptedInertiaMat ρP cP 0 0 - MvPolynomial.C (bfrInertialCharHom ρ.frame ρ.inertUnit 0).val,
    adaptedInertiaMat ρP cP 1 1 - MvPolynomial.C (bfrInertialCharHom ρ.frame ρ.inertUnit 1).val,
    adaptedInertiaMat ρP cP 2 2 - MvPolynomial.C (bfrInertialCharHom ρ.frame ρ.inertUnit 2).val,
    adaptedFrobMat ρP cP 1 0, adaptedFrobMat ρP cP 2 0, adaptedFrobMat ρP cP 2 1]
/-- Defining ideal of the relative Borel-ordinary adapted flag subscheme in `A[X_0, X_1, X_2]`. -/
noncomputable def borelFlagOrdinaryIdeal {A : Type*} [CommRing A] (ρ : BorelFramedLift3 A) :
    Ideal (MvPolynomial (Fin 3) A) := Ideal.span (Set.range (borelFlagOrdinaryGen ρ))
/-- Universal relative coordinate ring representing adapted Borel-ordinary flags over `ρ`. -/
def BorelFlagOrdinaryRing {A : Type*} [CommRing A] (ρ : BorelFramedLift3 A) : Type _ :=
  MvPolynomial (Fin 3) A ⧸ borelFlagOrdinaryIdeal ρ
/-- Quotient `CommRing` structure on `BorelFlagOrdinaryRing ρ`. -/
noncomputable scoped instance instCommRingBorelFlagOrdinaryRing {A : Type*} [CommRing A]
    (ρ : BorelFramedLift3 A) : CommRing (BorelFlagOrdinaryRing ρ) :=
  Ideal.Quotient.commRing (borelFlagOrdinaryIdeal ρ)
/-- Quotient `A`-algebra structure on `BorelFlagOrdinaryRing ρ`. -/
noncomputable scoped instance instAlgebraBorelFlagOrdinaryRing {A : Type*} [CommRing A]
    (ρ : BorelFramedLift3 A) : Algebra A (BorelFlagOrdinaryRing ρ) :=
  Ideal.Quotient.algebra A
private theorem map_flagCoordConj {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix (Fin 3) (Fin 3) A) (c : BorelFlagCoord3 A) :
    ((flagCoordBasisGL c).inv * M * (flagCoordBasisGL c).val).map f =
      (flagCoordBasisGL (mapBorelFlagCoord3 f c)).inv * M.map f *
        (flagCoordBasisGL (mapBorelFlagCoord3 f c)).val := by
  have hlow : (flagCoordLowerMat c).map f = flagCoordLowerMat (mapBorelFlagCoord3 f c) :=
    mat3_ext_entries (map_zero f) (map_zero f) (map_zero f) rfl (map_zero f) (map_zero f)
      rfl rfl (map_zero f)
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul]
  congr 1
  · congr 1
    change f.mapMatrix (1 - flagCoordLowerMat c + flagCoordLowerMat c ^ 2) = _
    rw [map_add, map_sub, map_one, map_pow, RingHom.mapMatrix_apply, hlow]
    exact (inv_flagCoordBasisGL _).symm
  · change f.mapMatrix (1 + flagCoordLowerMat c) = _
    rw [map_add, map_one, RingHom.mapMatrix_apply, hlow]
    exact (val_flagCoordBasisGL _).symm
/-- Polynomial vanishing characterization (Geraghty Proposition 3.1.4(a)): `c` is Borel-ordinary
for `ρ` over an `A`-algebra `B` iff `aeval c` annihilates all nine `borelFlagOrdinaryGen ρ`. -/
theorem isFlagBorelOrdinary_iff_aeval_gen {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (ρ : BorelFramedLift3 A) (c : BorelFlagCoord3 B) :
    IsFlagBorelOrdinary (mapBorelFramedLift3 (algebraMap A B) ρ) c ↔
      ∀ k : Fin 9, MvPolynomial.aeval ![c.low10, c.low20, c.low21]
        (borelFlagOrdinaryGen ρ k) = 0 := by
  let ev : MvPolynomial (Fin 3) A →ₐ[A] B := MvPolynomial.aeval ![c.low10, c.low20, c.low21]
  let ρP := mapBorelFramedLift3 (MvPolynomial.C (R := A) (σ := Fin 3)) ρ
  have hmc : mapBorelFlagCoord3 ev.toRingHom (univBorelFlagCoord3 A) = c :=
    borelFlagCoord3_ext (MvPolynomial.aeval_X _ 0) (MvPolynomial.aeval_X _ 1)
      (MvPolynomial.aeval_X _ 2)
  have hevM : ∀ (M : Matrix (Fin 3) (Fin 3) A) (i j : Fin 3),
      ev (((flagCoordBasisGL (univBorelFlagCoord3 A)).inv *
          M.map (MvPolynomial.C (R := A) (σ := Fin 3)) *
          (flagCoordBasisGL (univBorelFlagCoord3 A)).val) i j) =
        ((flagCoordBasisGL c).inv * M.map (algebraMap A B) * (flagCoordBasisGL c).val) i j :=
    fun M i j ↦ congrArg (fun X ↦ X i j) <| (map_flagCoordConj ev.toRingHom _ _).trans <| by
      rw [hmc]
      congr 2
      exact Matrix.ext fun r s ↦ MvPolynomial.aeval_C _ (M r s)
  have hI : ∀ i j, ev (adaptedInertiaMat ρP (univBorelFlagCoord3 A) i j) =
      adaptedInertiaMat (mapBorelFramedLift3 (algebraMap A B) ρ) c i j := hevM ρ.inertiaGL.val
  have hF : ∀ i j, ev (adaptedFrobMat ρP (univBorelFlagCoord3 A) i j) =
      adaptedFrobMat (mapBorelFramedLift3 (algebraMap A B) ρ) c i j := hevM ρ.frobGL.val
  have hch : ∀ i : Fin 3,
      (bfrInertialCharHom ρ.frame (Units.map (algebraMap A B).toMonoidHom ρ.inertUnit) i).val =
        algebraMap A B (bfrInertialCharHom ρ.frame ρ.inertUnit i).val :=
    fun i ↦ by simp [bfrInertialCharHom_apply]
  unfold IsFlagBorelOrdinary
  rw [isBorelUpper3_iff_entries, isBorelUpper3_iff_entries]
  refine ⟨fun ⟨⟨hi10, hi20, hi21⟩, hdiag, ⟨hf10, hf20, hf21⟩⟩ k ↦ ?_, fun hk ↦ ?_⟩
  · fin_cases k
    · exact (hI 1 0).trans hi10
    · exact (hI 2 0).trans hi20
    · exact (hI 2 1).trans hi21
    · exact (map_sub ev _ _).trans
        (by rw [hI 0 0, MvPolynomial.aeval_C, hdiag 0, mapBorelFramedLift3, hch 0, sub_self])
    · exact (map_sub ev _ _).trans
        (by rw [hI 1 1, MvPolynomial.aeval_C, hdiag 1, mapBorelFramedLift3, hch 1, sub_self])
    · exact (map_sub ev _ _).trans
        (by rw [hI 2 2, MvPolynomial.aeval_C, hdiag 2, mapBorelFramedLift3, hch 2, sub_self])
    · exact (hF 1 0).trans hf10
    · exact (hF 2 0).trans hf20
    · exact (hF 2 1).trans hf21
  · have hd_i : ∀ (i : Fin 3) (m : Fin 9),
        borelFlagOrdinaryGen ρ m = adaptedInertiaMat ρP (univBorelFlagCoord3 A) i i -
          MvPolynomial.C (bfrInertialCharHom ρ.frame ρ.inertUnit i).val →
        adaptedInertiaMat (mapBorelFramedLift3 (algebraMap A B) ρ) c i i =
          (bfrInertialCharHom ρ.frame
            (Units.map (algebraMap A B).toMonoidHom ρ.inertUnit) i).val := fun i m hm_eq ↦ by
      have h0 := hk m
      rw [hm_eq, map_sub, hI i i, MvPolynomial.aeval_C] at h0
      exact (sub_eq_zero.mp h0).trans (hch i).symm
    exact ⟨⟨(hI 1 0).symm.trans (hk 0), (hI 2 0).symm.trans (hk 1), (hI 2 1).symm.trans (hk 2)⟩,
      forall_fin3 (hd_i 0 3 rfl) (hd_i 1 4 rfl) (hd_i 2 5 rfl),
      ⟨(hF 1 0).symm.trans (hk 6), (hF 2 0).symm.trans (hk 7), (hF 2 1).symm.trans (hk 8)⟩⟩
/-- Closed-subscheme representability bijection (Geraghty Proposition 3.1.4(b)). -/
noncomputable def borelFlagOrdinaryRingEquiv {A : Type*} [CommRing A] (ρ : BorelFramedLift3 A)
    (B : Type*) [CommRing B] [Algebra A B] :
    (BorelFlagOrdinaryRing ρ →ₐ[A] B) ≃
      {c : BorelFlagCoord3 B //
        IsFlagBorelOrdinary (mapBorelFramedLift3 (algebraMap A B) ρ) c} where
  toFun ψ :=
    let c : BorelFlagCoord3 B :=
      ⟨ψ (Ideal.Quotient.mk (borelFlagOrdinaryIdeal ρ) (MvPolynomial.X 0)),
       ψ (Ideal.Quotient.mk (borelFlagOrdinaryIdeal ρ) (MvPolynomial.X 1)),
       ψ (Ideal.Quotient.mk (borelFlagOrdinaryIdeal ρ) (MvPolynomial.X 2))⟩
    ⟨c, (isFlagBorelOrdinary_iff_aeval_gen ρ c).mpr fun k ↦ by
      let qmk : MvPolynomial (Fin 3) A →ₐ[A] BorelFlagOrdinaryRing ρ :=
        Ideal.Quotient.mkₐ A (borelFlagOrdinaryIdeal ρ)
      have hev : MvPolynomial.aeval ![c.low10, c.low20, c.low21] = ψ.comp qmk :=
        MvPolynomial.algHom_ext fun
          | ⟨0, _⟩ => MvPolynomial.aeval_X _ 0 | ⟨1, _⟩ => MvPolynomial.aeval_X _ 1
          | ⟨2, _⟩ => MvPolynomial.aeval_X _ 2
      have hqk : qmk (borelFlagOrdinaryGen ρ k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
      rw [hev, AlgHom.comp_apply, hqk, map_zero]⟩
  invFun c :=
    Ideal.Quotient.liftₐ (borelFlagOrdinaryIdeal ρ)
      (MvPolynomial.aeval ![c.1.low10, c.1.low20, c.1.low21])
      (fun p hp ↦ RingHom.mem_ker.mp <| Ideal.span_le.mpr (fun _ hq ↦ by
        rcases hq with ⟨k, rfl⟩
        exact RingHom.mem_ker.mpr ((isFlagBorelOrdinary_iff_aeval_gen ρ c.1).mp c.2 k)) hp)
  left_inv _ := Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun
    | ⟨0, _⟩ => MvPolynomial.aeval_X _ 0 | ⟨1, _⟩ => MvPolynomial.aeval_X _ 1
    | ⟨2, _⟩ => MvPolynomial.aeval_X _ 2
  right_inv _ := Subtype.ext <| borelFlagCoord3_ext (MvPolynomial.aeval_X _ 0)
    (MvPolynomial.aeval_X _ 1) (MvPolynomial.aeval_X _ 2)
private theorem std_flagCoordBasisGL_eq {R : Type*} [CommRing R] :
    (flagCoordBasisGL (stdBorelFlagCoord3 R)).val = 1 ∧
      (flagCoordBasisGL (stdBorelFlagCoord3 R)).inv = 1 := by
  have h0 : flagCoordLowerMat (stdBorelFlagCoord3 R) = 0 :=
    mat3_ext_entries rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hv : (flagCoordBasisGL (stdBorelFlagCoord3 R)).val = 1 := by
    rw [val_flagCoordBasisGL, h0, add_zero]
  have hm := (flagCoordBasisGL (stdBorelFlagCoord3 R)).inv_val
  rw [hv, mul_one] at hm
  exact ⟨hv, hm⟩
/-- Standard-flag evaluation and universal point identity of `borelFlagOrdinaryRingEquiv`. -/
theorem adaptedMat_std_and_universal_point {A : Type*} [CommRing A] (ρ : BorelFramedLift3 A) :
    adaptedInertiaMat ρ (stdBorelFlagCoord3 A) = ρ.inertiaGL.val ∧
      adaptedFrobMat ρ (stdBorelFlagCoord3 A) = ρ.frobGL.val ∧
      borelFlagOrdinaryGen ρ 0 ∈ borelFlagOrdinaryIdeal ρ ∧
      ((borelFlagOrdinaryRingEquiv ρ (BorelFlagOrdinaryRing ρ) (AlgHom.id A _)).1 =
        mapBorelFlagCoord3 (Ideal.Quotient.mk (borelFlagOrdinaryIdeal ρ))
          (univBorelFlagCoord3 A)) := by
  rcases std_flagCoordBasisGL_eq (R := A) with ⟨hv, hi⟩
  refine ⟨?_, ?_, Ideal.subset_span ⟨0, rfl⟩, borelFlagCoord3_ext rfl rfl rfl⟩
  · simp only [adaptedInertiaMat, hi, hv, one_mul, mul_one]
  · simp only [adaptedFrobMat, hi, hv, one_mul, mul_one]
/-- Functoriality of `IsFlagBorelOrdinary` and `IsStandardModKer` along ring homomorphisms, plus
invariance under Borel gauge conjugation `ρ ↦ b * ρ * b⁻¹` at the standard flag. -/
theorem isFlagBorelOrdinary_map_and_gauge {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (ρ : BorelFramedLift3 A) (c : BorelFlagCoord3 A) (b : borelSubgroup3 A) :
    (IsFlagBorelOrdinary ρ c →
        IsFlagBorelOrdinary (mapBorelFramedLift3 f ρ) (mapBorelFlagCoord3 f c)) ∧
      (IsStandardModKer f c ↔ mapBorelFlagCoord3 f c = stdBorelFlagCoord3 B) ∧
      (IsFlagBorelOrdinary ρ (stdBorelFlagCoord3 A) →
        IsFlagBorelOrdinary ⟨ρ.frame, ρ.inertUnit,
          b.1 * ρ.inertiaGL * (borelSubgroupInv b).1,
          b.1 * ρ.frobGL * (borelSubgroupInv b).1⟩ (stdBorelFlagCoord3 A)) := by
  refine ⟨fun ⟨hI, hdiag, hF⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_,
    fun ⟨hI, hdiag, hF⟩ ↦ ?_⟩
  · change ((flagCoordBasisGL (mapBorelFlagCoord3 f c)).inv * (ρ.inertiaGL.val).map f *
      (flagCoordBasisGL (mapBorelFlagCoord3 f c)).val) i j = 0
    rw [← map_flagCoordConj f ρ.inertiaGL.val c, Matrix.map_apply]
    exact (congrArg f (hI i j hij)).trans (map_zero f)
  · change ((flagCoordBasisGL (mapBorelFlagCoord3 f c)).inv * (ρ.inertiaGL.val).map f *
      (flagCoordBasisGL (mapBorelFlagCoord3 f c)).val) i i = _
    rw [← map_flagCoordConj f ρ.inertiaGL.val c, Matrix.map_apply]
    exact (congrArg f (hdiag i)).trans (by simp [mapBorelFramedLift3, bfrInertialCharHom_apply])
  · change ((flagCoordBasisGL (mapBorelFlagCoord3 f c)).inv * (ρ.frobGL.val).map f *
      (flagCoordBasisGL (mapBorelFlagCoord3 f c)).val) i j = 0
    rw [← map_flagCoordConj f ρ.frobGL.val c, Matrix.map_apply]
    exact (congrArg f (hF i j hij)).trans (map_zero f)
  · exact ⟨fun ⟨h10, h20, h21⟩ ↦ borelFlagCoord3_ext h10 h20 h21, fun hmap ↦
      ⟨congrArg BorelFlagCoord3.low10 hmap, congrArg BorelFlagCoord3.low20 hmap,
        congrArg BorelFlagCoord3.low21 hmap⟩⟩
  · rcases adaptedMat_std_and_universal_point ρ with ⟨hI0, hF0, _, _⟩
    rw [hI0] at hI hdiag
    rw [hF0] at hF
    let Ib : borelSubgroup3 A := ⟨ρ.inertiaGL, hI⟩
    let Fb : borelSubgroup3 A := ⟨ρ.frobGL, hF⟩
    let ρ' : BorelFramedLift3 A := ⟨ρ.frame, ρ.inertUnit,
      b.1 * Ib.1 * (borelSubgroupInv b).1, b.1 * Fb.1 * (borelSubgroupInv b).1⟩
    rcases adaptedMat_std_and_universal_point ρ' with ⟨hI0', hF0', _, _⟩
    refine ⟨hI0'.symm ▸ (b * Ib * borelSubgroupInv b).2, fun k ↦ ?_,
      hF0'.symm ▸ (b * Fb * borelSubgroupInv b).2⟩
    rw [hI0']
    exact (val_borelDiagHom_apply (b * Ib * borelSubgroupInv b) k).symm.trans <|
      (congrArg (fun d : Fin 3 → Aˣ ↦ (d k).val) (borelSubgroup3_semidirect Ib b).2.2.2).trans
        ((val_borelDiagHom_apply Ib k).trans (hdiag k))
/-! ### 4. Infinitesimal Square-Zero Thickenings, Newton-Neumann Lifting, and Smoothness -/
/-- Surjective ring homomorphism `π : A →+* B` with square-zero kernel `(ker π)^2 = ⊥`. -/
def IsBorelSqZeroExt {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) : Prop :=
  Function.Surjective π ∧ RingHom.ker π ^ 2 = ⊥
/-- Product of any two elements of `RingHom.ker π` vanishes under `IsBorelSqZeroExt π`. -/
theorem mul_ker_eq_zero_of_isBorelSqZeroExt {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hπ : IsBorelSqZeroExt π) {x y : A}
    (hx : x ∈ RingHom.ker π) (hy : y ∈ RingHom.ker π) : x * y = 0 := by
  rw [← Ideal.mem_bot, ← hπ.2, sq]
  exact Ideal.mul_mem_mul hx hy
private theorem eq_five_mul_div_zmod25 {x : ZMod 25}
    (hx : ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) x = 0) :
    x = 5 * (((x.val / 5 : ℕ) : ZMod 25)) := by
  have hval : ((x.val : ℕ) : ZMod 5) = 0 := by
    rw [← map_natCast (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) x.val,
      ZMod.natCast_zmod_val, hx]
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val 5).mp hval
  have hdiv : x.val / 5 = q := by omega
  rw [hdiv]
  calc x = (x.val : ZMod 25) := (ZMod.natCast_zmod_val x).symm
    _ = ((5 * q : ℕ) : ZMod 25) := by rw [hq]
    _ = 5 * (q : ZMod 25) := by rw [Nat.cast_mul, Nat.cast_ofNat]
/-- Canonical split (`TrivSqZeroExt R R →+* R`) and non-split (`ZMod 25 →+* ZMod 5`) instances of
`IsBorelSqZeroExt`. -/
theorem isBorelSqZeroExt_triv_and_zmod25 (R : Type*) [CommRing R] :
    IsBorelSqZeroExt (TrivSqZeroExt.fstHom R R R).toRingHom ∧
      IsBorelSqZeroExt (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) := by
  refine ⟨⟨fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩, TrivSqZeroExt.kerIdeal_sq R R⟩,
    ⟨ZMod.castHom_surjective _, ?_⟩⟩
  rw [eq_bot_iff, sq, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot, eq_five_mul_div_zmod25 hx, eq_five_mul_div_zmod25 hy]
  have h25 : (25 : ZMod 25) = 0 := by decide
  exact (by ring : 5 * (((x.val / 5 : ℕ) : ZMod 25)) * (5 * (((y.val / 5 : ℕ) : ZMod 25))) =
    (25 : ZMod 25) * (((x.val / 5 : ℕ) : ZMod 25) * ((y.val / 5 : ℕ) : ZMod 25))).trans
    (by rw [h25, zero_mul])
/-- Explicit Newton-Neumann unit lift `a` with corrected inverse `v * (2 - a * v)`. -/
def newtonUnitLift {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}
    (hπ : IsBorelSqZeroExt π) {u : Bˣ} {a v : A}
    (ha : π a = u.val) (hv : π v = u.inv) : Aˣ :=
  have he : 1 - a * v ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_one, map_mul, ha, hv, u.val_inv, sub_self]
  have hmul : a * (v * (1 + (1 - a * v))) = 1 :=
    (by ring : a * (v * (1 + (1 - a * v))) = 1 - (1 - a * v) * (1 - a * v)).trans
      (by rw [mul_ker_eq_zero_of_isBorelSqZeroExt hπ he he, sub_zero])
  ⟨a, v * (1 + (1 - a * v)), hmul, mul_comm a _ ▸ hmul⟩
/-- Matrix Newton-Neumann correction across `IsBorelSqZeroExt π` preserving upper-triangularity. -/
def newtonBorelMatrixLift {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}
    (hπ : IsBorelSqZeroExt π) {b : borelSubgroup3 B}
    {M₀ V₀ : Matrix (Fin 3) (Fin 3) A} (hM : IsBorelUpper3 M₀)
    (hπM : M₀.map π = b.1.val) (hπV : V₀.map π = b.1.inv) : borelSubgroup3 A :=
  have hker_sq : ∀ {E : Matrix (Fin 3) (Fin 3) A}, (∀ i j, E i j ∈ RingHom.ker π) → E * E = 0 :=
    fun hE ↦ Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply,
        mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hE i 0) (hE 0 j),
        mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hE i 1) (hE 1 j),
        mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hE i 2) (hE 2 j), add_zero, add_zero]
  have hEl : (1 - V₀ * M₀) * (1 - V₀ * M₀) = 0 := hker_sq fun i j ↦ by
    have hm : ((1 - V₀ * M₀).map π) i j = (1 - b.1.inv * b.1.val) i j := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, map_mul,
        RingHom.mapMatrix_apply, hπV, RingHom.mapMatrix_apply, hπM]
    exact RingHom.mem_ker.mpr (hm.trans (by rw [b.1.inv_val, sub_self, Matrix.zero_apply]))
  have hEr : (1 - M₀ * V₀) * (1 - M₀ * V₀) = 0 := hker_sq fun i j ↦ by
    have hm : ((1 - M₀ * V₀).map π) i j = (1 - b.1.val * b.1.inv) i j := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, map_mul,
        RingHom.mapMatrix_apply, hπM, RingHom.mapMatrix_apply, hπV]
    exact RingHom.mem_ker.mpr (hm.trans (by rw [b.1.val_inv, sub_self, Matrix.zero_apply]))
  ⟨⟨M₀, (1 + (1 - V₀ * M₀)) * V₀,
    (by noncomm_ring : M₀ * ((1 + (1 - V₀ * M₀)) * V₀) = 1 - (1 - M₀ * V₀) * (1 - M₀ * V₀)).trans
      (by rw [hEr, sub_zero]),
    (by noncomm_ring : (1 + (1 - V₀ * M₀)) * V₀ * M₀ = 1 - (1 - V₀ * M₀) * (1 - V₀ * M₀)).trans
      (by rw [hEl, sub_zero])⟩, hM⟩
/-- Reduction and carrier specification of `newtonUnitLift` and `newtonBorelMatrixLift`. -/
theorem newtonUnit_and_matrixLift_spec {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}
    (hπ : IsBorelSqZeroExt π) {u : Bˣ} {a v : A} (ha : π a = u.val) (hv : π v = u.inv)
    {b : borelSubgroup3 B} {M₀ V₀ : Matrix (Fin 3) (Fin 3) A}
    (hM : IsBorelUpper3 M₀) (hπM : M₀.map π = b.1.val) (hπV : V₀.map π = b.1.inv) :
    Units.map π.toMonoidHom (newtonUnitLift hπ ha hv) = u ∧
      (newtonBorelMatrixLift hπ hM hπM hπV).1.val = M₀ ∧
      Matrix.GeneralLinearGroup.map π (newtonBorelMatrixLift hπ hM hπM hπV).1 = b.1 :=
  ⟨Units.ext ha, rfl, Units.ext hπM⟩
private theorem lift_borelSubgroup3_of_diag {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hπ : Function.Surjective π) (b : borelSubgroup3 B) (dA : Fin 3 → Aˣ)
    (hdA : ∀ i : Fin 3, π (dA i).val = (borelDiagHom B b i).val) :
    ∃ bA : borelSubgroup3 A,
      borelDiagHom A bA = dA ∧ Matrix.GeneralLinearGroup.map π bA.1 = b.1 := by
  let uB := borelUnipotentFactor b
  obtain ⟨x, hx⟩ := hπ (uB.1.val 0 1)
  obtain ⟨y, hy⟩ := hπ (uB.1.val 0 2)
  obtain ⟨z, hz⟩ := hπ (uB.1.val 1 2)
  let nA : nilpotentUpper3 A :=
    ⟨strictUpperMat3 x y z, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) x y z).2⟩
  have huA_mem : IsBorelUnipotent3 (borelUnipotentGL nA) := (mem_borelUnipotentSubgroup3_gl nA 1).1
  let uA : borelSubgroup3 A := ⟨borelUnipotentGL nA, huA_mem.1⟩
  refine ⟨borelTorusSubgroupHom A dA * uA, ?_, Units.ext ?_⟩
  · rw [map_mul, (borelSubgroup3_factorization_unique uA uA 1).1.mpr huA_mem, mul_one]
    exact funext fun i ↦ Units.ext <| (val_borelDiagHom_apply _ i).trans
      (Matrix.diagonal_apply_eq (fun k ↦ (dA k).val) i)
  · have hun : IsBorelUnipotent3 uB.1 := (borelSubgroup3_semidirect b 1).2.2.1
    rcases (isBorelUpper3_iff_entries uB.1.val).mp hun.1 with ⟨hl10, hl20, hl21⟩
    have hu_eq : (uA.1.val).map π = uB.1.val := by
      dsimp [uA, nA, borelUnipotentMat, strictUpperMat3]
      exact mat3_ext_entries (by simp [(hun.2 0).symm]) (by simp [hx]) (by simp [hy])
        (by simp [hl10.symm]) (by simp [(hun.2 1).symm]) (by simp [hz])
        (by simp [hl20.symm]) (by simp [hl21.symm]) (by simp [(hun.2 2).symm])
    have hT_eq : π.mapMatrix (borelTorusGL A dA).val = (borelTorusGL B (borelDiagHom B b)).val :=
      Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          simpa using hdA i
        · simp [Matrix.diagonal_apply_ne _ hij]
    change π.mapMatrix ((borelTorusGL A dA).val * uA.1.val) = b.1.val
    rw [map_mul, hT_eq, RingHom.mapMatrix_apply, hu_eq]
    exact (congrArg (fun g : borelSubgroup3 B ↦ g.1.val) (borelSubgroup3_semidirect b 1).2.1).symm
/-- Unconditional square-zero lifting of any standard-flag Borel-ordinary framed representation
across `IsBorelSqZeroExt π`, together with exact reduction and diagonal character preservation. -/
theorem sqZero_lift_borelFramedLift3 {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hπ : IsBorelSqZeroExt π) (ρB : BorelFramedLift3 B)
    (hord : IsFlagBorelOrdinary ρB (stdBorelFlagCoord3 B)) :
    ∃ ρA : BorelFramedLift3 A,
      mapBorelFramedLift3 π ρA = ρB ∧ IsFlagBorelOrdinary ρA (stdBorelFlagCoord3 A) := by
  rcases adaptedMat_std_and_universal_point ρB with ⟨hIB0, hFB0, _, _⟩
  rcases hord with ⟨hIB, hdiagB, hFB⟩
  rw [hIB0] at hIB hdiagB
  rw [hFB0] at hFB
  have liftU : ∀ u : Bˣ, ∃ w : Aˣ, π w.val = u.val := fun u ↦ by
    obtain ⟨a, ha⟩ := hπ.1 u.val
    obtain ⟨v, hv⟩ := hπ.1 u.inv
    exact ⟨newtonUnitLift hπ ha hv, ha⟩
  obtain ⟨tA, htA⟩ := liftU ρB.inertUnit
  let Ib : borelSubgroup3 B := ⟨ρB.inertiaGL, hIB⟩
  let Fb : borelSubgroup3 B := ⟨ρB.frobGL, hFB⟩
  obtain ⟨IA, hdIA, hIA_map⟩ := lift_borelSubgroup3_of_diag hπ.1 Ib (bfrInertialCharHom ρB.frame tA)
    (fun i ↦ (map_pow π tA.val _).trans
      ((congrArg (· ^ _) htA).trans ((hdiagB i).symm.trans (val_borelDiagHom_apply Ib i).symm)))
  obtain ⟨f0, hf0⟩ := liftU (borelDiagHom B Fb 0)
  obtain ⟨f1, hf1⟩ := liftU (borelDiagHom B Fb 1)
  obtain ⟨f2, hf2⟩ := liftU (borelDiagHom B Fb 2)
  obtain ⟨FA, _, hFA_map⟩ := lift_borelSubgroup3_of_diag hπ.1 Fb ![f0, f1, f2]
    (forall_fin3 hf0 hf1 hf2)
  let ρA : BorelFramedLift3 A := ⟨ρB.frame, tA, IA.1, FA.1⟩
  rcases adaptedMat_std_and_universal_point ρA with ⟨hIA0, hFA0, _, _⟩
  refine ⟨ρA, ?_, hIA0.symm ▸ IA.2, fun i ↦ ?_, hFA0.symm ▸ FA.2⟩
  · cases ρB
    dsimp [mapBorelFramedLift3, ρA] at hIA_map hFA_map ⊢
    rw [show Units.map (↑π : A →* B) tA = _ from Units.ext htA, hIA_map, hFA_map]
  · rw [hIA0]
    simpa [val_borelDiagHom_apply] using congrArg (fun d : Fin 3 → Aˣ ↦ (d i).val) hdIA
/-- Infinitesimal adapted-flag uniqueness (Geraghty Proposition 3.1.4): over `IsBorelSqZeroExt π`,
if `ρ.inertiaGL` is upper-triangular with unit eigenvalue differences, then the standard flag is
the unique Borel-ordinary adapted flag reducing modulo `ker π` to the standard flag. -/
theorem adaptedFlag_unique_of_sqZero_regular {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hπ : IsBorelSqZeroExt π) (ρ : BorelFramedLift3 A)
    (hI : IsBorelUpper3 ρ.inertiaGL.val)
    (hu10 : IsUnit (ρ.inertiaGL.val 1 1 - ρ.inertiaGL.val 0 0))
    (hu20 : IsUnit (ρ.inertiaGL.val 2 2 - ρ.inertiaGL.val 0 0))
    (hu21 : IsUnit (ρ.inertiaGL.val 2 2 - ρ.inertiaGL.val 1 1))
    {c : BorelFlagCoord3 A} (hstd : IsStandardModKer π c) (hord : IsFlagBorelOrdinary ρ c) :
    c = stdBorelFlagCoord3 A := by
  rcases hstd with ⟨hc10, hc20, hc21⟩
  rcases (isBorelUpper3_iff_entries ρ.inertiaGL.val).mp hI with ⟨hm10, hm20, hm21⟩
  have hLsq : flagCoordLowerMat c ^ 2 = 0 := by
    dsimp [flagCoordLowerMat]
    rw [(isStrictLower3_and_pow_three c.low10 c.low20 c.low21).1,
      mul_ker_eq_zero_of_isBorelSqZeroExt hπ hc21 hc10]
    exact mat3_ext_entries rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hLker : ∀ i j, flagCoordLowerMat c i j ∈ RingHom.ker π :=
    forall_fin3
      (forall_fin3 (RingHom.ker π).zero_mem (RingHom.ker π).zero_mem (RingHom.ker π).zero_mem)
      (forall_fin3 hc10 (RingHom.ker π).zero_mem (RingHom.ker π).zero_mem)
      (forall_fin3 hc20 hc21 (RingHom.ker π).zero_mem)
  have hLML : flagCoordLowerMat c * ρ.inertiaGL.val * flagCoordLowerMat c = 0 :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply, fin3_sum_eq, Matrix.zero_apply]
      have hmk : ∀ k : Fin 3, (flagCoordLowerMat c * ρ.inertiaGL.val) i k ∈ RingHom.ker π :=
        fun k ↦ by
          rw [Matrix.mul_apply, fin3_sum_eq]
          exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hLker i 0))
            (Ideal.mul_mem_right _ _ (hLker i 1))) (Ideal.mul_mem_right _ _ (hLker i 2))
      rw [mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hmk 0) (hLker 0 j),
        mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hmk 1) (hLker 1 j),
        mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hmk 2) (hLker 2 j), add_zero, add_zero]
  have hadapt : adaptedInertiaMat ρ c =
      ρ.inertiaGL.val + ρ.inertiaGL.val * flagCoordLowerMat c -
        flagCoordLowerMat c * ρ.inertiaGL.val := by
    change (1 - flagCoordLowerMat c + flagCoordLowerMat c ^ 2) * ρ.inertiaGL.val *
      (1 + flagCoordLowerMat c) = _
    rw [hLsq, add_zero]
    exact (by noncomm_ring : (1 - flagCoordLowerMat c) * ρ.inertiaGL.val *
        (1 + flagCoordLowerMat c) =
      ρ.inertiaGL.val + ρ.inertiaGL.val * flagCoordLowerMat c -
        flagCoordLowerMat c * ρ.inertiaGL.val -
        flagCoordLowerMat c * ρ.inertiaGL.val * flagCoordLowerMat c).trans (by rw [hLML, sub_zero])
  rcases (isBorelUpper3_iff_entries (adaptedInertiaMat ρ c)).mp hord.1 with ⟨e10, e20, e21⟩
  rw [hadapt] at e10 e20 e21
  have hb0 : c.low20 = 0 := hu20.mul_right_eq_zero.mp <| by
    dsimp [flagCoordLowerMat, strictLowerMat3] at e20
    exact (by simp [Matrix.mul_apply, fin3_sum_eq, hm10, hm20, hm21]
              ring : _ = (ρ.inertiaGL.val 2 2 - ρ.inertiaGL.val 0 0) * c.low20).symm.trans e20
  have ha0 : c.low10 = 0 := hu10.mul_right_eq_zero.mp <| by
    dsimp [flagCoordLowerMat, strictLowerMat3] at e10
    exact (by simp [Matrix.mul_apply, fin3_sum_eq, hm10, hb0]
              ring : _ = (ρ.inertiaGL.val 1 1 - ρ.inertiaGL.val 0 0) * c.low10).symm.trans e10
  have hd0 : c.low21 = 0 := hu21.mul_right_eq_zero.mp <| by
    dsimp [flagCoordLowerMat, strictLowerMat3] at e21
    exact (by simp [Matrix.mul_apply, fin3_sum_eq, hm21, hb0]
              ring : _ = (ρ.inertiaGL.val 2 2 - ρ.inertiaGL.val 1 1) * c.low21).symm.trans e21
  exact borelFlagCoord3_ext ha0 hb0 hd0
/-- First-order formal power-series specialization `MvPowerSeries σ R →+* A` along pairwise
annihilating square-zero tangent coordinates `ε : σ → A`. -/
noncomputable def borelMvPowerSeriesSqZeroHom {σ R A : Type*} [Fintype σ]
    [CommRing R] [CommRing A] (ι : R →+* A) (ε : σ → A)
    (hε : ∀ i j : σ, ε i * ε j = 0) : MvPowerSeries σ R →+* A where
  toFun f := ι (MvPowerSeries.constantCoeff f) +
    ∑ s : σ, ι (MvPowerSeries.coeff (Finsupp.single s 1) f) * ε s
  map_one' := by
    rw [MvPowerSeries.constantCoeff_one, map_one]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun s _ ↦ ?_)
    rw [← map_one (MvPowerSeries.C (σ := σ) (R := R)),
      MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
      map_zero, zero_mul]
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  map_mul' f g := by
    classical
    have hcoeff : ∀ s : σ, MvPowerSeries.coeff (Finsupp.single s 1) (f * g) =
        MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single s 1) g +
          MvPowerSeries.coeff (Finsupp.single s 1) f * MvPowerSeries.constantCoeff g := fun s ↦ by
      rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
      have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
      rw [hant, Finset.sum_pair (by decide)]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
    let cF := ι (MvPowerSeries.constantCoeff f)
    let cG := ι (MvPowerSeries.constantCoeff g)
    let u : σ → A := fun s ↦ ι (MvPowerSeries.coeff (Finsupp.single s 1) f)
    let v : σ → A := fun s ↦ ι (MvPowerSeries.coeff (Finsupp.single s 1) g)
    have hquad : (∑ s : σ, u s * ε s) * (∑ t : σ, v t * ε t) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun s _ ↦ (Finset.mul_sum _ _ _).trans <|
        Finset.sum_eq_zero fun t _ ↦ (by ring : u s * ε s * (v t * ε t) =
          u s * v t * (ε s * ε t)).trans (by rw [hε s t, mul_zero])
    have hlhs : ι (MvPowerSeries.constantCoeff (f * g)) +
        ∑ s : σ, ι (MvPowerSeries.coeff (Finsupp.single s 1) (f * g)) * ε s =
        cF * cG + ∑ s : σ, (cF * v s + u s * cG) * ε s := by
      dsimp [cF, cG, u, v]
      rw [map_mul, map_mul]
      exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by simp [hcoeff])
    have hrhs : (cF + ∑ s : σ, u s * ε s) * (cG + ∑ t : σ, v t * ε t) =
        cF * cG + ∑ s : σ, (cF * (v s * ε s) + u s * ε s * cG) :=
      (by linear_combination hquad : (cF + ∑ s : σ, u s * ε s) * (cG + ∑ t : σ, v t * ε t) =
        cF * cG + (cF * ∑ s : σ, v s * ε s + (∑ s : σ, u s * ε s) * cG)).trans <| by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact hlhs.trans ((congrArg (cF * cG + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans
      hrhs.symm)
/-- Formal smoothness of `MvPowerSeries σ R` across any square-zero extension `IsBorelSqZeroExt π`:
every tangent vector `δ : σ → ker π` lifts `(π.comp ι).comp constantCoeff` on `X s ↦ δ s`. -/
theorem mvPowerSeries_formal_smooth_sqZero {σ R A B : Type*} [Fintype σ]
    [CommRing R] [CommRing A] [CommRing B] {π : A →+* B} (hπ : IsBorelSqZeroExt π)
    (ι : R →+* A) (δ : σ → A) (hδ : ∀ s : σ, δ s ∈ RingHom.ker π) :
    let Ψ := borelMvPowerSeriesSqZeroHom ι δ
      (fun i j ↦ mul_ker_eq_zero_of_isBorelSqZeroExt hπ (hδ i) (hδ j))
    π.comp Ψ = (π.comp ι).comp MvPowerSeries.constantCoeff ∧
      (∀ r : R, Ψ (MvPowerSeries.C r) = ι r) ∧ (∀ s : σ, Ψ (MvPowerSeries.X s) = δ s) := by
  classical
  intro Ψ
  refine ⟨RingHom.ext fun f ↦ ?_, fun r ↦ ?_, fun s ↦ ?_⟩
  · dsimp [Ψ, borelMvPowerSeriesSqZeroHom]
    rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
    intro s _
    rw [map_mul, RingHom.mem_ker.mp (hδ s), mul_zero]
  · dsimp [Ψ, borelMvPowerSeriesSqZeroHom]
    simp [MvPowerSeries.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero)]
  · dsimp [Ψ, borelMvPowerSeriesSqZeroHom]
    rw [MvPowerSeries.constantCoeff_X, map_zero, zero_add, Finset.sum_eq_single s]
    · rw [MvPowerSeries.coeff_index_single_self_X, map_one, one_mul]
    · intro t _ hts
      rw [MvPowerSeries.coeff_X,
        ite_eq_right (fun h ↦ hts ((Finsupp.single_left_inj one_ne_zero).mp h)),
        map_zero, zero_mul]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
/-! ### 5. Multi-Prime Ground Producers and Sharpness Obstructions -/
/-- Closed regular weight frame at `ℓ = 5`, `d_w = 1`, weights `(4, 2, 1)`, spread `3`. -/
def bfrGroundFrameL5 : BorelWeightFrame := ⟨0, 0, 1, 0, 1⟩
/-- Closed regular weight frame at `ℓ = 7`, `d_w = 2`, weights `(5, 4, 2)`, spread `3`. -/
def bfrGroundFrameL7 : BorelWeightFrame := ⟨1, 1, 2, 1, 0⟩
/-- Closed regular weight frame at `ℓ = 11`, `d_w = 3`, weights `(5, 3, 0)`, spread `5`. -/
def bfrGroundFrameL11 : BorelWeightFrame := ⟨3, 2, 0, 2, 1⟩
/-- Default `Inhabited` witness `bfrGroundFrameL5` for `BorelWeightFrame`. -/
scoped instance instInhabitedBorelWeightFrame : Inhabited BorelWeightFrame := ⟨bfrGroundFrameL5⟩
/-- Non-trivial big-cell flag coordinate point `(1, -1, 2)` over `ℚ`. -/
def bfrGroundCoordRat : BorelFlagCoord3 ℚ := ⟨1, -1, 2⟩
/-- Non-trivial big-cell flag coordinate point `(2, 3, 4)` over `ZMod 7`. -/
def bfrGroundCoordZMod7 : BorelFlagCoord3 (ZMod 7) := ⟨2, 3, 4⟩
/-- Infinitesimal big-cell flag coordinate point over `TrivSqZeroExt (ZMod 5) (ZMod 5)`. -/
def bfrGroundCoordTriv5 : BorelFlagCoord3 (TrivSqZeroExt (ZMod 5) (ZMod 5)) :=
  ⟨TrivSqZeroExt.inr 1, TrivSqZeroExt.inr 2, TrivSqZeroExt.inr 3⟩
/-- Constructor building a `BorelFramedLift3 R` adapted to `c : BorelFlagCoord3 R`. -/
def borelConjOrdinaryLift {R : Type*} [CommRing R] (w : BorelWeightFrame) (t : Rˣ)
    (c : BorelFlagCoord3 R) (nI nF : nilpotentUpper3 R) (dF : Fin 3 → Rˣ) :
    BorelFramedLift3 R :=
  let g := flagCoordBasisGL c
  let gInv : Matrix.GeneralLinearGroup (Fin 3) R := ⟨g.inv, g.val, g.inv_val, g.val_inv⟩
  ⟨w, t, g * (borelTorusGL R (bfrInertialCharHom w t) * borelUnipotentGL nI) * gInv,
    g * (borelTorusGL R dF * borelUnipotentGL nF) * gInv⟩
/-- Every `borelConjOrdinaryLift` satisfies `IsFlagBorelOrdinary` at its defining flag `c`. -/
theorem isFlagBorelOrdinary_borelConjOrdinaryLift {R : Type*} [CommRing R]
    (w : BorelWeightFrame) (t : Rˣ) (c : BorelFlagCoord3 R)
    (nI nF : nilpotentUpper3 R) (dF : Fin 3 → Rˣ) :
    IsFlagBorelOrdinary (borelConjOrdinaryLift w t c nI nF dF) c := by
  let g := flagCoordBasisGL c
  have hconj : ∀ X : Matrix (Fin 3) (Fin 3) R, g.inv * (g.val * X * g.inv) * g.val = X :=
    fun X ↦ (by noncomm_ring : g.inv * (g.val * X * g.inv) * g.val =
      (g.inv * g.val) * X * (g.inv * g.val)).trans (by rw [g.inv_val, one_mul, mul_one])
  have hI : adaptedInertiaMat (borelConjOrdinaryLift w t c nI nF dF) c =
      (borelTorusGL R (bfrInertialCharHom w t)).val * (borelUnipotentGL nI).val := hconj _
  have hF : adaptedFrobMat (borelConjOrdinaryLift w t c nI nF dF) c =
      (borelTorusGL R dF).val * (borelUnipotentGL nF).val := hconj _
  have hbT : ∀ d : Fin 3 → Rˣ, IsBorelUpper3 (borelTorusGL R d).val :=
    fun d ↦ (mem_borelUnipotentSubgroup3_gl nI d).2
  have huI : IsBorelUnipotent3 (borelUnipotentGL nI) := (mem_borelUnipotentSubgroup3_gl nI 1).1
  have huF : IsBorelUnipotent3 (borelUnipotentGL nF) := (mem_borelUnipotentSubgroup3_gl nF 1).1
  refine ⟨hI ▸ isBorelUpper3_mul (hbT _) huI.1, fun i ↦ ?_, hF ▸ isBorelUpper3_mul (hbT _) huF.1⟩
  rw [hI, borel_mul_diag_apply (hbT _) huI.1 i, huI.2 i, mul_one]
  exact Matrix.diagonal_apply_eq _ i
/-- Closed Borel-ordinary framed lift over `ℚ` at `ℓ = 5` adapted to `bfrGroundCoordRat`. -/
def bfrGroundLiftRat : BorelFramedLift3 ℚ :=
  borelConjOrdinaryLift bfrGroundFrameL5 (-1) bfrGroundCoordRat
    ⟨strictUpperMat3 1 3 (-2), (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 1 3 (-2)).2⟩
    ⟨strictUpperMat3 2 (-1) 4, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 2 (-1) 4).2⟩
    ![-1, 1, -1]
/-- Closed Borel-ordinary framed representation over `ZMod 7` adapted to `bfrGroundCoordZMod7`. -/
def bfrGroundLiftZMod7 : BorelFramedLift3 (ZMod 7) :=
  let t : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  borelConjOrdinaryLift bfrGroundFrameL7 t bfrGroundCoordZMod7
    ⟨strictUpperMat3 2 1 4, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 2 1 4).2⟩
    ⟨strictUpperMat3 0 3 5, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 0 3 5).2⟩
    ![t, t ^ 2, 1]
/-- Closed Borel-ordinary framed representation over `ZMod 5` adapted to the standard flag. -/
def bfrGroundLiftZMod5 : BorelFramedLift3 (ZMod 5) :=
  let t : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  borelConjOrdinaryLift bfrGroundFrameL11 t (stdBorelFlagCoord3 (ZMod 5))
    ⟨strictUpperMat3 1 2 3, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 1 2 3).2⟩
    ⟨strictUpperMat3 0 0 0, (isBorelUpper3_and_isStrictUpper3_mk (fun _ ↦ 0) 0 0 0).2⟩
    ![t, 1, t ^ 2]
/-- Closed evaluation of `bfrGroundFrameL5` at `ℓ = 5`, `d_w = 1`, `λ_3 = 1`, and `12` variables. -/
theorem bfrGroundFrameL5_eval :
    bfrPrime bfrGroundFrameL5 = 5 ∧ bfrLocalDeg bfrGroundFrameL5 = 1 ∧
      bfrLowWeight bfrGroundFrameL5 = 1 ∧ bfrUniversalVars bfrGroundFrameL5 = 12 := by decide
/-- Closed evaluation of `bfrGroundFrameL7` at `ℓ = 7`, `d_w = 2`, `λ_2 = 4`, and `λ_1 = 5`. -/
theorem bfrGroundFrameL7_eval :
    bfrPrime bfrGroundFrameL7 = 7 ∧ bfrLocalDeg bfrGroundFrameL7 = 2 ∧
      bfrMidWeight bfrGroundFrameL7 = 4 ∧ bfrHighWeight bfrGroundFrameL7 = 5 := by decide
/-- Closed evaluation of `bfrGroundFrameL11` at `ℓ = 11`, `d_w = 3`, spread `5`, det weight `8`. -/
theorem bfrGroundFrameL11_eval :
    bfrPrime bfrGroundFrameL11 = 11 ∧ bfrLocalDeg bfrGroundFrameL11 = 3 ∧
      bfrSpread bfrGroundFrameL11 = 5 ∧ bfrDetWeight bfrGroundFrameL11 = 8 := by decide
/-- Closed verification that `bfrGroundLiftRat`, `bfrGroundLiftZMod7`, and `bfrGroundLiftZMod5`
satisfy `IsFlagBorelOrdinary` and `bfrGroundCoordTriv5` satisfies `IsStandardModKer`. -/
theorem bfrGroundLifts_ordinary_and_stdModKer :
    IsFlagBorelOrdinary bfrGroundLiftRat bfrGroundCoordRat ∧
      IsFlagBorelOrdinary bfrGroundLiftZMod7 bfrGroundCoordZMod7 ∧
      IsFlagBorelOrdinary bfrGroundLiftZMod5 (stdBorelFlagCoord3 (ZMod 5)) ∧
      IsStandardModKer (TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) (ZMod 5)).toRingHom
        bfrGroundCoordTriv5 :=
  ⟨isFlagBorelOrdinary_borelConjOrdinaryLift _ _ _ _ _ _,
    isFlagBorelOrdinary_borelConjOrdinaryLift _ _ _ _ _ _,
    isFlagBorelOrdinary_borelConjOrdinaryLift _ _ _ _ _ _, ⟨rfl, rfl, rfl⟩⟩
/-- Predicate cutting out `(2, 1)`-parabolic upper block-triangular matrices. -/
def IsParabolic21Upper3 {R : Type*} [Zero R] (M : Matrix (Fin 3) (Fin 3) R) : Prop :=
  M 2 0 = 0 ∧ M 2 1 = 0
/-- The `(2, 1)`-parabolic `R`-subalgebra `p_{2,1}(R) ⊆ M_3(R)` stabilizing `⟨e_0, e_1⟩`. -/
def parabolic21Subalg3 (R : Type*) [CommRing R] : Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | IsParabolic21Upper3 M}
  mul_mem' {A B} hA hB :=
    ⟨by rw [Matrix.mul_apply, Fin.sum_univ_three, hA.1, hA.2, hB.1, zero_mul, zero_mul, mul_zero,
      zero_add, zero_add],
     by rw [Matrix.mul_apply, Fin.sum_univ_three, hA.1, hA.2, hB.2, zero_mul, zero_mul, mul_zero,
      zero_add, zero_add]⟩
  one_mem' := ⟨Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide)⟩
  add_mem' hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' r := ⟨by simp [Algebra.algebraMap_eq_smul_one],
    by simp [Algebra.algebraMap_eq_smul_one]⟩
/-- Explicit `R`-linear equivalence `parabolic21Subalg3 R ≃ₗ[R] (Fin 7 → R)` of rank `7`. -/
def parabolic21LinearEquiv (R : Type*) [CommRing R] :
    parabolic21Subalg3 R ≃ₗ[R] (Fin 7 → R) where
  toFun M := ![M.1 0 0, M.1 1 1, M.1 2 2, M.1 0 1, M.1 0 2, M.1 1 2, M.1 1 0]
  map_add' _ _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl
  map_smul' _ _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl
  invFun v := ⟨Matrix.of ![![v 0, v 3, v 4], ![v 6, v 1, v 5], ![0, 0, v 2]], ⟨rfl, rfl⟩⟩
  left_inv M := Subtype.ext <| Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => M.2.1.symm | ⟨2, _⟩, ⟨1, _⟩ => M.2.2.symm | ⟨2, _⟩, ⟨2, _⟩ => rfl
  right_inv _ := funext fun
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl
/-- Sharpness obstruction 1 (colliding weights `λ_1 = λ_2 > λ_3`): `E_{1,0}` reconstructed via
`parabolic21LinearEquiv` strictly enlarges `borelSubalg3 (ZMod 5)` to cardinality `5 ^ 7`. -/
theorem sharpness_parabolic21_stabilizer_jump :
    borelSubalg3 (ZMod 5) < parabolic21Subalg3 (ZMod 5) ∧
      IsParabolic21Upper3 ((parabolic21LinearEquiv (ZMod 5)).symm ![0, 0, 0, 0, 0, 0, 1]).1 ∧
      ¬ IsBorelUpper3 ((parabolic21LinearEquiv (ZMod 5)).symm ![0, 0, 0, 0, 0, 0, 1]).1 ∧
      (Nat.card (parabolic21Subalg3 (ZMod 5)) = 5 ^ 7) := by
  let E10 := (parabolic21LinearEquiv (ZMod 5)).symm ![0, 0, 0, 0, 0, 0, 1]
  let E10M : Matrix (Fin 3) (Fin 3) (ZMod 5) := E10.1
  have hnotB : ¬ IsBorelUpper3 E10M := fun hb ↦
    (by decide : (1 : ZMod 5) ≠ 0) (((isBorelUpper3_iff_entries E10M).mp hb).1)
  have hmemP : E10M ∈ parabolic21Subalg3 (ZMod 5) := E10.2
  refine ⟨lt_iff_le_and_ne.mpr ⟨fun M hM ↦ ?_,
    fun hEq ↦ hnotB ((mem_borelSubalg3_iff E10M).mp (by rwa [hEq]))⟩, E10.2, hnotB, ?_⟩
  · rcases (isBorelUpper3_iff_entries M).mp hM with ⟨_, h20, h21⟩
    exact ⟨h20, h21⟩
  · rw [Nat.card_congr (parabolic21LinearEquiv (ZMod 5)).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- Irreducible companion matrix of `X^3 + X + 1` in `GL_3(ZMod 5)`. -/
def irredCompanionGLZMod5 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) :=
  ⟨Matrix.of ![![0, 0, 4], ![1, 0, 4], ![0, 1, 0]],
   Matrix.of ![![4, 1, 0], ![0, 0, 1], ![4, 0, 0]], by decide, by decide⟩
/-- Sharpness obstruction 2 (no invariant line over `ZMod 5`): `irredCompanionGLZMod5` admits no
nonzero eigenvector in `Fin 3 → ZMod 5` and cannot be conjugated into `borelSubgroup3 (ZMod 5)`. -/
theorem sharpness_no_borel_flag_irredCompanionZMod5 :
    (∀ (v : Fin 3 → ZMod 5) (μ : ZMod 5),
        (irredCompanionGLZMod5).val.mulVec v = μ • v → v = 0) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5),
        ¬ IsBorelUpper3 (g.inv * (irredCompanionGLZMod5).val * g.val)) := by
  have hcancel : ∀ a b : ZMod 5, a ≠ 0 → a * b = 0 → b = 0 := by decide
  have hpoly : ∀ μ : ZMod 5, μ ^ 3 + μ + 1 ≠ 0 := by decide
  have heig : ∀ (v : Fin 3 → ZMod 5) (μ : ZMod 5),
      irredCompanionGLZMod5.val.mulVec v = μ • v → v = 0 := fun v μ hv ↦ by
    have h0 : 4 * v 2 = μ * v 0 := by
      simpa [irredCompanionGLZMod5, Matrix.mulVec, dotProduct, fin3_sum_eq] using congrFun hv 0
    have h1 : v 0 + 4 * v 2 = μ * v 1 := by
      simpa [irredCompanionGLZMod5, Matrix.mulVec, dotProduct, fin3_sum_eq] using congrFun hv 1
    have h2 : v 1 = μ * v 2 := by
      simpa [irredCompanionGLZMod5, Matrix.mulVec, dotProduct, fin3_sum_eq] using congrFun hv 2
    have h4 : (4 : ZMod 5) = -1 := by decide
    rw [h4] at h0 h1
    have hv0 : v 0 = (μ ^ 2 + 1) * v 2 := by linear_combination h1 + μ * h2
    have hv2 : v 2 = 0 := hcancel (μ ^ 3 + μ + 1) (v 2) (hpoly μ)
      (by linear_combination -μ * hv0 - h0)
    have hv0' : v 0 = 0 := by rw [hv0, hv2, mul_zero]
    have hv1' : v 1 = 0 := by rw [h2, hv2, mul_zero]
    exact funext (forall_fin3 hv0' hv1' hv2)
  refine ⟨heig, fun g hb ↦ ?_⟩
  rcases (isBorelUpper3_iff_entries _).mp hb with ⟨hb10, hb20, _⟩
  let B := g.inv * irredCompanionGLZMod5.val * g.val
  have hb10' : B 1 0 = 0 := hb10
  have hb20' : B 2 0 = 0 := hb20
  let v : Fin 3 → ZMod 5 := fun i ↦ g.val i 0
  have hmul : irredCompanionGLZMod5.val * g.val = g.val * B := by
    dsimp [B]
    rw [← one_mul (irredCompanionGLZMod5.val * g.val), ← g.val_inv]
    noncomm_ring
  have hv_eig : irredCompanionGLZMod5.val.mulVec v = (B 0 0) • v := funext fun i ↦ by
    have hcol := congrArg (fun M ↦ M i 0) hmul
    have hrhs : (g.val * B) i 0 = B 0 0 * g.val i 0 := by
      rw [Matrix.mul_apply, fin3_sum_eq, hb10', hb20', mul_zero, mul_zero, add_zero, add_zero,
        mul_comm]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, fin3_sum_eq, v, hrhs] using hcol
  have hv0 : v = 0 := heig v (B 0 0) hv_eig
  have h1 : (g.inv * g.val) 0 0 = 0 := by
    rw [Matrix.mul_apply, fin3_sum_eq, show g.val 0 0 = 0 from congrFun hv0 0,
      show g.val 1 0 = 0 from congrFun hv0 1, show g.val 2 0 = 0 from congrFun hv0 2,
      mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  rw [g.inv_val] at h1
  exact (by decide : (1 : ZMod 5) ≠ 0) h1
/-- Sharpness obstruction 3 (non-Borel perturbation breaking diagonal multiplicativity). -/
theorem sharpness_nonBorel_diag_mul_breaks (R : Type*) [CommRing R] [Nontrivial R] :
    let A : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
    let B : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
    IsBorelUpper3 A ∧ ¬ IsBorelUpper3 B ∧ (A * B) 0 0 ≠ A 0 0 * B 0 0 := by
  intro A B
  refine ⟨(isBorelUpper3_iff_entries A).mpr ⟨rfl, rfl, rfl⟩,
    fun hB ↦ one_ne_zero ((isBorelUpper3_iff_entries B).mp hB).1, fun hmul ↦ ?_⟩
  have hcalc : (A * B) 0 0 = 1 + 1 := by simp [A, B, Matrix.mul_apply, fin3_sum_eq]
  rw [hcalc, show A 0 0 * B 0 0 = 1 from mul_one 1] at hmul
  exact one_ne_zero (add_eq_left.mp hmul)
/-- Borel centralizer subalgebra `{B ∈ b_3(R) | B * D = D * B}` of an operator `D ∈ M_3(R)`. -/
def borelCentralizer3 {R : Type*} [CommRing R] (D : Matrix (Fin 3) (Fin 3) R) :
    Subalgebra R (Matrix (Fin 3) (Fin 3) R) where
  carrier := {B | IsBorelUpper3 B ∧ B * D = D * B}
  mul_mem' {X Y} hX hY := ⟨isBorelUpper3_mul hX.1 hY.1, by
    rw [mul_assoc, hY.2, ← mul_assoc, hX.2, mul_assoc]⟩
  one_mem' := ⟨(borelSubalg3 R).one_mem, by rw [one_mul, mul_one]⟩
  add_mem' hX hY := ⟨(borelSubalg3 R).add_mem hX.1 hY.1, by rw [add_mul, mul_add, hX.2, hY.2]⟩
  zero_mem' := ⟨(borelSubalg3 R).zero_mem, by rw [zero_mul, mul_zero]⟩
  algebraMap_mem' r := ⟨(borelSubalg3 R).algebraMap_mem r, Algebra.commutes r D⟩
/-- Explicit `R`-linear equivalence `borelCentralizer3 (diagonal d) ≃ₗ[R] (Fin 3 → R)`. -/
def borelCentralizerRegularEquiv {R : Type*} [CommRing R] {d : Fin 3 → R}
    (h01 : IsUnit (d 1 - d 0)) (h02 : IsUnit (d 2 - d 0)) (h12 : IsUnit (d 2 - d 1)) :
    borelCentralizer3 (Matrix.diagonal d) ≃ₗ[R] (Fin 3 → R) where
  toFun B := ![B.1 0 0, B.1 1 1, B.1 2 2]
  map_add' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  map_smul' _ _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  invFun v := ⟨Matrix.diagonal v, ⟨(isBorelUpper3_iff_entries _).mpr ⟨rfl, rfl, rfl⟩, by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm (v i) (d i))⟩⟩
  left_inv B := by
    rcases (isBorelUpper3_iff_entries B.1).mp B.2.1 with ⟨b10, b20, b21⟩
    have hc : ∀ (i j : Fin 3), IsUnit (d j - d i) → B.1 i j = 0 := fun i j hu ↦ by
      have h := congrArg (fun M ↦ M i j) B.2.2
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      exact hu.mul_left_eq_zero.mp (by linear_combination h)
    exact Subtype.ext <| Matrix.ext fun
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => (hc 0 1 h01).symm
      | ⟨0, _⟩, ⟨2, _⟩ => (hc 0 2 h02).symm | ⟨1, _⟩, ⟨0, _⟩ => b10.symm
      | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => (hc 1 2 h12).symm
      | ⟨2, _⟩, ⟨0, _⟩ => b20.symm | ⟨2, _⟩, ⟨1, _⟩ => b21.symm | ⟨2, _⟩, ⟨2, _⟩ => rfl
  right_inv _ := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
/-- Sharpness obstruction 4 (unframed Borel endomorphism jump): cardinality `5 ^ 3` on a regular
diagonal operator vs `5 ^ 6` on a scalar operator over `ZMod 5`. -/
theorem sharpness_unframed_borel_centralizer_jump
    (hu01 : IsUnit ((![(1 : ZMod 5), 2, 4] : Fin 3 → ZMod 5) 1 - ![(1 : ZMod 5), 2, 4] 0))
    (hu02 : IsUnit ((![(1 : ZMod 5), 2, 4] : Fin 3 → ZMod 5) 2 - ![(1 : ZMod 5), 2, 4] 0))
    (hu12 : IsUnit ((![(1 : ZMod 5), 2, 4] : Fin 3 → ZMod 5) 2 - ![(1 : ZMod 5), 2, 4] 1)) :
    borelCentralizerRegularEquiv hu01 hu02 hu12 0 = 0 ∧
      Nat.card (borelCentralizer3 (Matrix.diagonal ![(1 : ZMod 5), 2, 4])) = 5 ^ 3 ∧
      borelCentralizer3 (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) = borelSubalg3 (ZMod 5) ∧
      Nat.card (borelCentralizer3 (1 : Matrix (Fin 3) (Fin 3) (ZMod 5))) = 5 ^ 6 := by
  have heq : borelCentralizer3 (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) = borelSubalg3 (ZMod 5) :=
    Subalgebra.ext fun M ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [mul_one, one_mul]⟩⟩
  refine ⟨map_zero _, ?_, heq, ?_⟩
  · rw [Nat.card_congr (borelCentralizerRegularEquiv hu01 hu02 hu12).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · rw [heq, Nat.card_congr (borelSubalg3LinearEquiv (ZMod 5)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- Closed ground instantiation of `sharpness_unframed_borel_centralizer_jump` over `ZMod 5`. -/
theorem sharpness_unframed_borel_centralizer_zmod5 :
    Nat.card (borelCentralizer3 (Matrix.diagonal ![(1 : ZMod 5), 2, 4])) = 5 ^ 3 ∧
      Nat.card (borelSubalg3 (ZMod 5)) = 5 ^ 6 ∧
      Nat.card (borelCentralizer3 (1 : Matrix (Fin 3) (Fin 3) (ZMod 5))) = 5 ^ 6 := by
  have h := sharpness_unframed_borel_centralizer_jump
    ⟨⟨1, 1, by decide, by decide⟩, by decide⟩ ⟨⟨3, 2, by decide, by decide⟩, by decide⟩
    ⟨⟨2, 3, by decide, by decide⟩, by decide⟩
  exact ⟨h.2.1, h.2.2.1 ▸ h.2.2.2, h.2.2.2⟩
/-- Residual order-`5` unipotent Jordan block `I_3 + E_{0,1}` over `ZMod 5`. -/
def jordanUnipotentMatZMod5 : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  1 + strictUpperMat3 1 0 0
/-- Sharpness obstruction 5 (`ZMod 25 →+* ZMod 5` order-`5` unipotent Jordan torsion obstruction):
`jordanUnipotentMatZMod5 ^ 5 = 1`, yet every lift `U` over `ZMod 25` has `(U ^ 5) 0 1 = 5 ≠ 0`. -/
theorem sharpness_jordan_pow_five_obstruction_zmod25 :
    (jordanUnipotentMatZMod5 ^ 5 = 1) ∧
      (∀ U : Matrix (Fin 3) (Fin 3) (ZMod 25),
        U.map (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) = jordanUnipotentMatZMod5 →
        U ^ 5 = 1 + (5 : ZMod 25) • strictUpperMat3 1 0 0 ∧ (U ^ 5) 0 1 = 5 ∧ U ^ 5 ≠ 1) := by
  have hE_sq : ∀ {R : Type} [CommRing R],
      strictUpperMat3 (1 : R) 0 0 * strictUpperMat3 1 0 0 = 0 := fun {R} _ ↦
    (strictUpperMat3_mul (1 : R) 0 0 1 0 0).trans
      (mat3_ext_entries rfl rfl (mul_zero 1) rfl rfl rfl rfl rfl rfl)
  have hp5_mod5 : jordanUnipotentMatZMod5 ^ 5 = 1 := by
    let E5 := strictUpperMat3 (1 : ZMod 5) 0 0
    have hE5_2 : E5 * E5 = 0 := hE_sq
    have hbin5 : (1 + E5) ^ 5 = 1 + 5 * E5 +
        (10 + 10 * E5 + 5 * (E5 * E5) + E5 * E5 * E5) * (E5 * E5) := by noncomm_ring
    have h5_0 : (5 : Matrix (Fin 3) (Fin 3) (ZMod 5)) = 0 :=
      mat3_ext_entries (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    exact hbin5.trans (by rw [hE5_2, mul_zero, add_zero, h5_0, zero_mul, add_zero])
  refine ⟨hp5_mod5, fun U hU ↦ ?_⟩
  let π := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)
  let E : Matrix (Fin 3) (Fin 3) (ZMod 25) := strictUpperMat3 1 0 0
  have hE2 : E * E = 0 := hE_sq
  let W : Matrix (Fin 3) (Fin 3) (ZMod 25) := U - (1 + E)
  have hW_ker : ∀ i j, π (W i j) = 0 := fun i j ↦ by
    have hmap1E : jordanUnipotentMatZMod5 = (1 + E).map π :=
      mat3_ext_entries (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hm : π (U i j) = π ((1 + E) i j) := congrArg (fun M ↦ M i j) (hU.trans hmap1E)
    exact (map_sub π (U i j) _).trans (sub_eq_zero.mpr hm)
  let K : Matrix (Fin 3) (Fin 3) (ZMod 25) := Matrix.of fun i j ↦ (((W i j).val / 5 : ℕ) : ZMod 25)
  have hW_eq : W = (5 : ZMod 25) • K := Matrix.ext fun i j ↦ eq_five_mul_div_zmod25 (hW_ker i j)
  let X : Matrix (Fin 3) (Fin 3) (ZMod 25) := E + (5 : ZMod 25) • K
  have hU_eq : U = 1 + X := by
    dsimp [X]
    rw [← hW_eq]
    dsimp [W]
    abel
  have hek : ∀ i j : Fin 3,
      (strictUpperMat3 1 0 0 i 0 * K 0 0 + strictUpperMat3 1 0 0 i 1 * K 1 0 +
          strictUpperMat3 1 0 0 i 2 * K 2 0) * strictUpperMat3 1 0 0 0 j +
        (strictUpperMat3 1 0 0 i 0 * K 0 1 + strictUpperMat3 1 0 0 i 1 * K 1 1 +
          strictUpperMat3 1 0 0 i 2 * K 2 1) * strictUpperMat3 1 0 0 1 j +
        (strictUpperMat3 1 0 0 i 0 * K 0 2 + strictUpperMat3 1 0 0 i 1 * K 1 2 +
          strictUpperMat3 1 0 0 i 2 * K 2 2) * strictUpperMat3 1 0 0 2 j =
        K 1 0 * strictUpperMat3 1 0 0 i j →
      (E * K * E) i j = (K 1 0 • E) i j := fun i j h ↦ by
    rwa [Matrix.mul_apply, fin3_sum_eq, Matrix.mul_apply, fin3_sum_eq,
      Matrix.mul_apply, fin3_sum_eq, Matrix.mul_apply, fin3_sum_eq,
      Matrix.smul_apply, smul_eq_mul]
  have hEKE : E * K * E = K 1 0 • E := mat3_ext_entries
    (hek 0 0 (by simp [strictUpperMat3])) (hek 0 1 (by simp [strictUpperMat3]))
    (hek 0 2 (by simp [strictUpperMat3])) (hek 1 0 (by simp [strictUpperMat3]))
    (hek 1 1 (by simp [strictUpperMat3])) (hek 1 2 (by simp [strictUpperMat3]))
    (hek 2 0 (by simp [strictUpperMat3])) (hek 2 1 (by simp [strictUpperMat3]))
    (hek 2 2 (by simp [strictUpperMat3]))
  have h25 : (25 : ZMod 25) = 0 := by decide
  have h50 : (50 : ZMod 25) = 0 := by decide
  have h55 : (5 * 5 : ZMod 25) = 0 := h25
  have hX2 : X ^ 2 = (5 : ZMod 25) • (E * K + K * E) := by
    dsimp [X]
    rw [sq, add_mul, mul_add, mul_add, hE2, zero_add, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_smul, h55, zero_smul, add_zero, smul_add]
  have hX3 : X ^ 3 = ((5 : ZMod 25) * K 1 0) • E := by
    rw [pow_three, ← mul_assoc, ← sq, hX2]
    dsimp [X]
    rw [mul_add, smul_mul_assoc, add_mul, mul_assoc K E E, hE2, mul_zero, add_zero, hEKE,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, h55, zero_smul, add_zero]
  have hX4 : X ^ 4 = 0 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, hX3]
    dsimp [X]
    rw [mul_add, smul_mul_assoc, hE2, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, (by ring : (5 : ZMod 25) * K 1 0 * 5 = (25 : ZMod 25) * K 1 0), h25, zero_mul,
      zero_smul]
  have hX5 : X ^ 5 = 0 := by rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one, hX4, zero_mul]
  have hexp : (1 + X) ^ 5 = 1 + (5 : ZMod 25) • X + (10 : ZMod 25) • X ^ 2 +
      (10 : ZMod 25) • X ^ 3 + (5 : ZMod 25) • X ^ 4 + X ^ 5 := by
    have h5M : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 25), (5 : ZMod 25) • M = 5 * M := fun M ↦
      (Nat.cast_smul_eq_nsmul (ZMod 25) 5 M).trans (nsmul_eq_mul 5 M)
    have h10M : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 25), (10 : ZMod 25) • M = 10 * M := fun M ↦
      (Nat.cast_smul_eq_nsmul (ZMod 25) 10 M).trans (nsmul_eq_mul 10 M)
    rw [h5M X, h10M (X ^ 2), h10M (X ^ 3), h5M (X ^ 4)]
    noncomm_ring
  have hpow : U ^ 5 = 1 + (5 : ZMod 25) • E := by
    rw [hU_eq, hexp, hX4, hX5, smul_zero, add_zero, add_zero, hX2, hX3, smul_smul, smul_smul,
      show (10 * 5 : ZMod 25) = 0 from h50,
      (by ring : (10 : ZMod 25) * (5 * K 1 0) = (50 : ZMod 25) * K 1 0), h50, zero_mul,
      zero_smul, zero_smul, add_zero, add_zero]
    dsimp [X]
    rw [smul_add, smul_smul, h55, zero_smul, add_zero]
  have hentry : (U ^ 5) 0 1 = 5 := by simp [hpow, E, strictUpperMat3]
  refine ⟨hpow, hentry, fun h1 ↦ absurd ((ZMod.natCast_eq_zero_iff 5 25).mp ?_) (by decide)⟩
  exact hentry.symm.trans (congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 25) ↦ M 0 1) h1)
end NumberTheory.GaloisDeformation.BorelFlagRing3
