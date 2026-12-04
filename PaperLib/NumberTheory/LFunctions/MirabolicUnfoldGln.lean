module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirabolic Subgroup Semidirect Structure and Rankin-Selberg Local-Global Unfolding

Following H. Jacquet and J. A. Shalika (1981), *Amer. J. Math.* 103, 499-558, §§1-2, and J. W.
Cogdell (2004), *Fields Inst. Monogr.* 20, Amer. Math. Soc., Lectures 2-4, Theorems 3.1 and 4.2,
we formalize: (1) the mirabolic subgroup `IsMirabolic` and Levi-unipotent semidirect structure on
`GL(n + 1, R)`, (2) `IsUpperUnipotent`, subtraction-free `superdiagTrace`, Whittaker characters,
and the `P_{m+1}(R)` Levi conjugation stabilizer, (3) the Shintani-Casselman-Shalika multi-index
Cauchy `HasSum` unfolding on open polydiscs, tempered `0 < s.re`, and the Jacquet-Shalika strip
`1 ≤ s.re` (`2 ≤ q_v`), (4) determinant twists, `iteratedMirabolicLevi`, equal/unequal-rank
Bochner coset unfolding and `HasProd` Euler factorizations, and (5) low-rank ground evaluations
at `(2, 2)`, `(3, 2)` with four sharpness counterexamples.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace NumberTheory.LFunctions.MirabolicUnfoldGln

/-! ### 1. Mirabolic Subgroup and Levi-Unipotent Semidirect Structure on `GL_{n+1}(R)` -/

/-- Bottom-row mirabolic predicate `P_{n, j} = δ_{j, n}` on `(n + 1) × (n + 1)` matrices. -/
def IsMirabolic {n : ℕ} {R : Type*} [Zero R] [One R] (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Prop :=
  ∀ j : Fin (n + 1), P (Fin.last n) j = (Pi.single (Fin.last n) (1 : R) : Fin (n + 1) → R) j
/-- Top-left `n × n` Levi block `(P_{i, j})_{0 ≤ i, j < n}` of an `(n + 1) × (n + 1)` matrix. -/
def mirabolicTopLeft {n : ℕ} {R : Type*} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin
    n) (Fin n) R := fun i j ↦ P i.castSucc j.castSucc
/-- Top-right unipotent column `(P_{i, n})_{0 ≤ i < n}` of an `(n + 1) × (n + 1)` matrix. -/
def mirabolicRightCol {n : ℕ} {R : Type*} (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i ↦ P i.castSucc (Fin.last n)
/-- Block matrix `((A, v), (0, 1))` built via `Fin.lastCases`. -/
def mirabolicBlockMat {n : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin n) (Fin n) R) (v : Fin
    n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.lastCases (Fin.lastCases 1 (0 : Fin n → R)) (fun i ↦ Fin.lastCases (v i) (A i))
@[scoped simp] private theorem mirabolicBlockMat_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R]
    [One R] (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i j : Fin n) : mirabolicBlockMat A v
    i.castSucc j.castSucc = A i j := by simp [mirabolicBlockMat]
@[scoped simp] private theorem mirabolicBlockMat_castSucc_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) : mirabolicBlockMat A v i.castSucc
    (Fin.last n) = v i := by simp [mirabolicBlockMat]
@[scoped simp] private theorem mirabolicBlockMat_last_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) : mirabolicBlockMat A v (Fin.last n)
    j.castSucc = 0 := by simp [mirabolicBlockMat]
@[scoped simp] private theorem mirabolicBlockMat_last_last {n : ℕ} {R : Type*} [Zero R] [One R] (A :
    Matrix (Fin n) (Fin n) R) (v : Fin n → R) : mirabolicBlockMat A v (Fin.last n) (Fin.last n) = 1
    := by simp [mirabolicBlockMat]
private theorem isMirabolic_iff_last_entries {n : ℕ} {R : Type*} [Zero R] [One R] (P : Matrix (Fin
    (n + 1)) (Fin (n + 1)) R) : IsMirabolic P ↔ (∀ j : Fin n, P (Fin.last n) j.castSucc = 0) ∧ P
    (Fin.last n) (Fin.last n) = 1 := by
  constructor
  · intro hP
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hP j.castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
    · rw [hP (Fin.last n), Pi.single_eq_same]
  · rintro ⟨hcast, hlast⟩ j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [hlast, Pi.single_eq_same]
    · rw [hcast k, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)]
private theorem isMirabolic_mirabolicBlockMat {n : ℕ} {R : Type*} [Zero R] [One R] (A : Matrix (Fin
    n) (Fin n) R) (v : Fin n → R) : IsMirabolic (mirabolicBlockMat A v) := by
  rw [isMirabolic_iff_last_entries]
  exact ⟨mirabolicBlockMat_last_castSucc A v, mirabolicBlockMat_last_last A v⟩
/-- The `(n + 1) × (n + 1)` identity matrix is mirabolic. -/
theorem isMirabolic_one {n : ℕ} {R : Type*} [Zero R] [One R] : IsMirabolic (1 : Matrix (Fin (n +
    1)) (Fin (n + 1)) R) := by
  rw [isMirabolic_iff_last_entries]
  exact ⟨fun j ↦ Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm,
    Matrix.one_apply_eq (Fin.last n)⟩
/-- Closure of mirabolic matrices under matrix multiplication. -/
theorem isMirabolic_mul {n : ℕ} {R : Type*} [NonAssocSemiring R] {P Q : Matrix (Fin (n + 1)) (Fin
    (n + 1)) R} (hP : IsMirabolic P) (hQ : IsMirabolic Q) : IsMirabolic (P * Q) := by
  have hP' := (isMirabolic_iff_last_entries P).mp hP
  intro j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hzero : ∑ k : Fin n, P (Fin.last n) k.castSucc * Q k.castSucc j = 0 := by
    exact Finset.sum_eq_zero (fun k _ ↦ by rw [hP'.1 k, zero_mul])
  rw [hzero, zero_add, hP'.2, one_mul]
  exact hQ j
/-- Extracting the top-left block of `mirabolicBlockMat` recovers `A`. -/
@[scoped simp] theorem mirabolicTopLeft_mirabolicBlockMat {n : ℕ} {R : Type*} [Zero R] [One R] (A :
    Matrix (Fin n) (Fin n) R) (v : Fin n → R) : mirabolicTopLeft (mirabolicBlockMat A v) = A := by
  ext i j
  exact mirabolicBlockMat_castSucc_castSucc A v i j
/-- Extracting the right column of `mirabolicBlockMat` recovers `v`. -/
@[scoped simp] theorem mirabolicRightCol_mirabolicBlockMat {n : ℕ} {R : Type*} [Zero R] [One R] (A
    : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : mirabolicRightCol (mirabolicBlockMat A v) = v :=
    by
  ext i
  exact mirabolicBlockMat_castSucc_last A v i
private theorem eq_mirabolicBlockMat_of_isMirabolic {n : ℕ} {R : Type*} [Zero R] [One R] {P : Matrix
    (Fin (n + 1)) (Fin (n + 1)) R} (hP : IsMirabolic P) : P = mirabolicBlockMat (mirabolicTopLeft P)
    (mirabolicRightCol P) := by
  have hP' := (isMirabolic_iff_last_entries P).mp hP
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [hP'.2, mirabolicBlockMat_last_last]
    · rw [hP'.1 j', mirabolicBlockMat_last_castSucc]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [mirabolicBlockMat_castSucc_last]
      rfl
    · rw [mirabolicBlockMat_castSucc_castSucc]
      rfl
private theorem mirabolicBlockMat_one_zero {n : ℕ} {R : Type*} [Zero R] [One R] : mirabolicBlockMat
    (1 : Matrix (Fin n) (Fin n) R) (0 : Fin n → R) = 1 := by
  symm
  refine (eq_mirabolicBlockMat_of_isMirabolic isMirabolic_one).trans ?_
  congr 1
  · ext i j
    simp [mirabolicTopLeft, Matrix.one_apply]
  · ext i
    exact Matrix.one_apply_ne (Fin.castSucc_ne_last i)
private theorem mirabolicBlockMat_mul {n : ℕ} {R : Type*} [NonAssocSemiring R] (A₁ A₂ : Matrix (Fin
    n) (Fin n) R) (v₁ v₂ : Fin n → R) : mirabolicBlockMat A₁ v₁ * mirabolicBlockMat A₂ v₂ =
    mirabolicBlockMat (A₁ * A₂) (A₁ *ᵥ v₂ + v₁) := by
  have hprod : IsMirabolic (mirabolicBlockMat A₁ v₁ * mirabolicBlockMat A₂ v₂) := isMirabolic_mul
    (isMirabolic_mirabolicBlockMat A₁ v₁) (isMirabolic_mirabolicBlockMat A₂ v₂)
  refine (eq_mirabolicBlockMat_of_isMirabolic hprod).trans ?_
  congr 1
  · ext i j
    rw [mirabolicTopLeft, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mul_apply]
  · ext i
    rw [mirabolicRightCol, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mulVec, dotProduct]
private theorem mirabolicTopLeft_mul_of_isMirabolic {n : ℕ} {R : Type*} [NonAssocSemiring R] (P :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R) {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hQ :
    IsMirabolic Q) : mirabolicTopLeft (P * Q) = mirabolicTopLeft P * mirabolicTopLeft Q := by
  have hQ' := (isMirabolic_iff_last_entries Q).mp hQ
  ext i j
  rw [mirabolicTopLeft, Matrix.mul_apply, Fin.sum_univ_castSucc, hQ'.1 j, mul_zero, add_zero]
  rfl
private theorem mirabolicRightCol_mul_of_isMirabolic {n : ℕ} {R : Type*} [NonAssocSemiring R] (P :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R) {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hQ :
    IsMirabolic Q) : mirabolicRightCol (P * Q) = mirabolicTopLeft P *ᵥ mirabolicRightCol Q +
    mirabolicRightCol P := by
  have hQ' := (isMirabolic_iff_last_entries Q).mp hQ
  ext i
  rw [mirabolicRightCol, Matrix.mul_apply, Fin.sum_univ_castSucc, hQ'.2, mul_one]
  rfl
/-- Semidirect embedding `(A, v) ↦ ((A, v), (0, 1))` from `GL(n, R) × R^n` into `GL(n + 1, R)`,
following Cogdell (2004, Lecture 2, §1.1). -/
def mirabolicBlock {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) (v : Fin n → R) : GL (Fin (n +
    1)) R where
  val := mirabolicBlockMat A.val v
  inv := mirabolicBlockMat (A⁻¹).val (-((A⁻¹).val *ᵥ v))
  val_inv := by
    rw [mirabolicBlockMat_mul, Units.mul_inv]
    have hvec : A.val *ᵥ (-((A⁻¹).val *ᵥ v)) + v = 0 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
        neg_add_cancel]
    rw [hvec, mirabolicBlockMat_one_zero]
  inv_val := by
    rw [mirabolicBlockMat_mul, Units.inv_mul, add_neg_cancel, mirabolicBlockMat_one_zero]
/-- Underlying matrix projection of `mirabolicBlock`. -/
@[scoped simp] theorem mirabolicBlock_val {n : ℕ} {R : Type*} [Ring R]
    (A : GL (Fin n) R) (v : Fin n → R) :
    (mirabolicBlock A v).val = mirabolicBlockMat A.val v := rfl
/-- Mirabolic Levi embedding `A ↦ ((A, 0), (0, 1))` into `GL(n + 1, R)`. -/
def mirabolicLevi {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) :
    GL (Fin (n + 1)) R := mirabolicBlock A 0
/-- Mirabolic unipotent radical embedding `v ↦ ((I_n, v), (0, 1))` into `GL(n + 1, R)`. -/
def mirabolicUnip {n : ℕ} {R : Type*} [Ring R] (v : Fin n → R) : GL (Fin (n
    + 1)) R := mirabolicBlock 1 v
/-- Inversion closure of the mirabolic subgroup inside `GL(n + 1, R)`. -/
theorem isMirabolic_inv {n : ℕ} {R : Type*} [Semiring R] (g : GL (Fin (n + 1)) R) (hg : IsMirabolic
    g.val) : IsMirabolic (g⁻¹).val := by
  have hg' := (isMirabolic_iff_last_entries g.val).mp hg
  intro j
  have hmul : (g.val * (g⁻¹).val) (Fin.last n) j = (1 : Matrix _ _ R) (Fin.last n) j := by
    rw [Units.mul_inv]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hmul
  have hzero : ∑ k : Fin n, g.val (Fin.last n) k.castSucc * (g⁻¹).val k.castSucc j = 0 := by
    exact Finset.sum_eq_zero (fun k _ ↦ by rw [hg'.1 k, zero_mul])
  rw [hzero, zero_add, hg'.2, one_mul] at hmul
  rw [hmul]
  exact isMirabolic_one j
/-- Extraction of the `GL(n, R)` Levi component from any mirabolic unit `g ∈ GL(n + 1, R)`. -/
def mirabolicLeviExtract {n : ℕ} {R : Type*} [Ring R] (g : GL (Fin (n + 1)) R) (hg : IsMirabolic
    g.val) : GL (Fin n) R where
  val := mirabolicTopLeft g.val
  inv := mirabolicTopLeft (g⁻¹).val
  val_inv := by
    rw [← mirabolicTopLeft_mul_of_isMirabolic g.val (isMirabolic_inv g hg), Units.mul_inv]
    ext i j
    simp [mirabolicTopLeft, Matrix.one_apply]
  inv_val := by
    rw [← mirabolicTopLeft_mul_of_isMirabolic (g⁻¹).val hg, Units.inv_mul]
    ext i j
    simp [mirabolicTopLeft, Matrix.one_apply]
/-- Mirabolic membership for `mirabolicBlock`, `mirabolicLevi`, and `mirabolicUnip`. -/
theorem isMirabolic_mirabolicBlock_levi_unip {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) (v :
    Fin n → R) : IsMirabolic (mirabolicBlock A v).val ∧ IsMirabolic (mirabolicLevi A).val ∧
    IsMirabolic (mirabolicUnip v).val :=
  ⟨isMirabolic_mirabolicBlockMat A.val v, isMirabolic_mirabolicBlockMat A.val 0,
    isMirabolic_mirabolicBlockMat (1 : Matrix (Fin n) (Fin n) R) v⟩
/-- Identity law `mirabolicBlock 1 0 = 1` in `GL(n + 1, R)`. -/
theorem mirabolicBlock_one_zero {n : ℕ} {R : Type*} [Ring R] : mirabolicBlock (1 : GL (Fin n) R) (0
    : Fin n → R) = 1 := by
  exact Units.ext (mirabolicBlockMat_one_zero)
/-- Semidirect group law for `mirabolicBlock` inside `GL(n + 1, R)`. -/
theorem mirabolicBlock_mul {n : ℕ} {R : Type*} [Ring R] (A₁ A₂ : GL (Fin n) R) (v₁ v₂ : Fin n → R)
    : mirabolicBlock (A₁ * A₂) (A₁.val *ᵥ v₂ + v₁) = mirabolicBlock A₁ v₁ * mirabolicBlock A₂ v₂ :=
    by
  exact Units.ext ((mirabolicBlockMat_mul A₁.val A₂.val v₁ v₂).symm)
/-- Explicit group inverse formula for `mirabolicBlock` in `GL(n + 1, R)`. -/
theorem mirabolicBlock_inv {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) (v : Fin n → R) :
    (mirabolicBlock A v)⁻¹ = mirabolicBlock A⁻¹ (-((A⁻¹).val *ᵥ v)) := Units.ext rfl
/-- Group homomorphism laws for `mirabolicLevi`. -/
theorem mirabolicLevi_hom_laws {n : ℕ} {R : Type*} [Ring R] (A₁ A₂ : GL (Fin n) R) : mirabolicLevi
    (1 : GL (Fin n) R) = 1 ∧ mirabolicLevi (A₁ * A₂) = mirabolicLevi A₁ * mirabolicLevi A₂ ∧
    (mirabolicLevi A₁)⁻¹ = mirabolicLevi A₁⁻¹ := by
  refine ⟨mirabolicBlock_one_zero, ?_, ?_⟩
  · simp only [mirabolicLevi, ← mirabolicBlock_mul, Matrix.mulVec_zero, add_zero]
  · simp only [mirabolicLevi, mirabolicBlock_inv, Matrix.mulVec_zero, neg_zero]
/-- Additive-to-multiplicative group isomorphism laws for `mirabolicUnip`. -/
theorem mirabolicUnip_hom_laws {n : ℕ} {R : Type*} [Ring R] (v₁ v₂ : Fin n → R) : mirabolicUnip (0
    : Fin n → R) = 1 ∧ mirabolicUnip (v₁ + v₂) = mirabolicUnip v₁ * mirabolicUnip v₂ ∧
    (mirabolicUnip v₁)⁻¹ = mirabolicUnip (-v₁) := by
  refine ⟨mirabolicBlock_one_zero, ?_, ?_⟩
  · simp only [mirabolicUnip, ← mirabolicBlock_mul, mul_one, Units.val_one, Matrix.one_mulVec]
    exact congrArg (mirabolicBlock 1) (add_comm v₁ v₂)
  · simp only [mirabolicUnip, mirabolicBlock_inv, inv_one, Units.val_one, Matrix.one_mulVec]
/-- Semidirect factorization `mirabolicBlock A v = u(v) m(A)` and Levi conjugation `m(A) u(v)
m(A)⁻¹ = u(A v)`. -/
theorem mirabolicLevi_conj_mirabolicUnip {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) (v : Fin n
    → R) : mirabolicBlock A v = mirabolicUnip v * mirabolicLevi A ∧ mirabolicLevi A * mirabolicUnip
    v * (mirabolicLevi A)⁻¹ = mirabolicUnip (A.val *ᵥ v) := by
  constructor
  · unfold mirabolicUnip mirabolicLevi
    rw [← mirabolicBlock_mul, one_mul, Units.val_one, Matrix.mulVec_zero, zero_add]
  · unfold mirabolicLevi mirabolicUnip
    rw [mirabolicBlock_inv, Matrix.mulVec_zero, neg_zero, ← mirabolicBlock_mul,
      ← mirabolicBlock_mul, mul_one, add_zero, mul_inv_cancel, Matrix.mulVec_zero, zero_add]
/-- Determinant preservation `det P = det (mirabolicTopLeft P)` for mirabolic matrices. -/
theorem det_of_isMirabolic {n : ℕ} {R : Type*} [CommRing R] {P : Matrix (Fin (n + 1)) (Fin (n + 1))
    R} (hP : IsMirabolic P) : P.det = (mirabolicTopLeft P).det := by
  have hP' := (isMirabolic_iff_last_entries P).mp hP
  rw [Matrix.det_succ_row P (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : ∑ j : Fin n, (-1 : R) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) * P (Fin.last n)
    j.castSucc * (P.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det = 0 := by
    exact Finset.sum_eq_zero (fun j _ ↦ by rw [hP'.1 j, mul_zero, zero_mul])
  rw [hzero, zero_add, hP'.2, mul_one, Fin.succAbove_last]
  have hsign : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp [Fin.val_last, ← two_mul, pow_mul]
  rw [hsign, one_mul]
  rfl
/-- Trace shift identity `tr P = tr (mirabolicTopLeft P) + 1` for mirabolic matrices. -/
theorem trace_of_isMirabolic {n : ℕ} {R : Type*} [AddCommMonoid R] [One R] {P : Matrix (Fin (n +
    1)) (Fin (n + 1)) R} (hP : IsMirabolic P) : Matrix.trace P = Matrix.trace (mirabolicTopLeft P)
    + 1 := by
  have hP' := (isMirabolic_iff_last_entries P).mp hP
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_castSucc, hP'.2, mirabolicTopLeft]
/-- Determinant and trace formulas for `mirabolicBlock` on `GL(n + 1, R)`. -/
theorem det_and_trace_mirabolicBlock {n : ℕ} {R : Type*} [CommRing R] (A : GL (Fin n) R) (v : Fin n
    → R) : (mirabolicBlock A v).val.det = A.val.det ∧ Matrix.trace (mirabolicBlock A v).val =
    Matrix.trace A.val + 1 := by
  have hm := (isMirabolic_mirabolicBlock_levi_unip A v).1
  refine ⟨?_, ?_⟩
  · rw [det_of_isMirabolic hm]
    exact congrArg Matrix.det (mirabolicTopLeft_mirabolicBlockMat A.val v)
  · rw [trace_of_isMirabolic hm, mirabolicBlock_val, mirabolicTopLeft_mirabolicBlockMat]
/-- Unique Levi-unipotent semidirect decomposition of any mirabolic unit `g ∈ GL(n + 1, R)`. -/
theorem mirabolic_semidirect_decomposition {n : ℕ} {R : Type*} [Ring R] (g : GL (Fin (n + 1)) R)
    (hg : IsMirabolic g.val) : g = mirabolicBlock (mirabolicLeviExtract g hg) (mirabolicRightCol
    g.val) ∧ ∀ (A : GL (Fin n) R) (v : Fin n → R), g = mirabolicBlock A v → A =
    mirabolicLeviExtract g hg ∧ v = mirabolicRightCol g.val := by
  constructor
  · exact Units.ext (eq_mirabolicBlockMat_of_isMirabolic hg)
  · intro A v hgv
    have hval : g.val = mirabolicBlockMat A.val v := congrArg Units.val hgv
    refine ⟨Units.ext ?_, ?_⟩
    · rw [← mirabolicTopLeft_mirabolicBlockMat A.val v, ← hval]
      rfl
    · rw [← mirabolicRightCol_mirabolicBlockMat A.val v, ← hval]
/-- Extracting the Levi component of `mirabolicBlock A v` recovers `A`. -/
theorem mirabolicLeviExtract_mirabolicBlock {n : ℕ} {R : Type*} [Ring R] (A : GL (Fin n) R) (v :
    Fin n → R) : mirabolicLeviExtract (mirabolicBlock A v) (isMirabolic_mirabolicBlock_levi_unip A
    v).1 = A := Units.ext (mirabolicTopLeft_mirabolicBlockMat A.val v)

/-! ### 2. Maximal Upper Unipotent Subgroup `N_n(R)` and Whittaker Superdiagonal Character -/

/-- Upper-unipotent subgroup predicate `U_{i, i} = 1` and `U_{i, j} = 0` for `j < i`. -/
def IsUpperUnipotent {n : ℕ} {R : Type*} [Zero R] [One R] (U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, U i i = 1) ∧ ∀ i j : Fin n, j < i → U i j = 0
/-- Generic Whittaker superdiagonal trace functional `σ_n(U) = ∑_{(i : ℕ) + 1 = (j : ℕ)} U_{i, j}`
formulated additively without natural-number subtraction (Jacquet-Shalika 1981, §1.2). -/
def superdiagTrace {n : ℕ} {R : Type*} [AddCommMonoid R] (U : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + 1 = (j : ℕ) then U i j else 0
/-- Lift of `superdiagTrace` along an additive character `ψ : Multiplicative R →* ℂˣ`. -/
def whittakerUnitChar {n : ℕ} {R : Type*} [AddCommMonoid R] (ψ : Multiplicative R →* ℂˣ) (U :
    Matrix (Fin n) (Fin n) R) : ℂˣ := ψ (Multiplicative.ofAdd (superdiagTrace U))
/-- Canonical complex exponential Whittaker functional `U ↦ exp(2 π i σ_n(U))` on `N_n(ℝ)`. -/
noncomputable def expWhittakerChar {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((superdiagTrace U : ℝ) : ℂ))
/-- The `n × n` identity matrix is upper unipotent in `N_n(R)`. -/
theorem isUpperUnipotent_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    IsUpperUnipotent (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hji ↦ Matrix.one_apply_ne hji.ne'⟩
/-- The `n × n` identity matrix has zero superdiagonal trace. -/
private theorem superdiagTrace_one_zero {n : ℕ} {R : Type*} [AddCommMonoidWithOne R] :
    superdiagTrace (1 : Matrix (Fin n) (Fin n) R) = 0 := by
  unfold superdiagTrace
  refine Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦ ?_))
  split_ifs with hij
  · exact Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))
  · rfl
/-- Closure of `IsUpperUnipotent` under matrix multiplication. -/
theorem isUpperUnipotent_mul {n : ℕ} {R : Type*} [Semiring R] {U V : Matrix (Fin n) (Fin n) R} (hU
    : IsUpperUnipotent U) (hV : IsUpperUnipotent V) : IsUpperUnipotent (U * V) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.1 i, hV.1 i, one_mul]
    · intro k _ hki
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · rw [hU.2 i k hlt, zero_mul]
      · exact False.elim (hki rfl)
      · rw [hV.2 k i hgt, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  · intro i j hji
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ ↦ ?_)
    rcases lt_or_ge k i with hki | hik
    · rw [hU.2 i k hki, zero_mul]
    · rw [hV.2 k j (lt_of_lt_of_le hji hik), mul_zero]
/-- Every upper-unipotent matrix over a commutative ring has determinant `1`. -/
theorem det_of_isUpperUnipotent {n : ℕ} {R : Type*} [CommRing R] {U : Matrix (Fin n) (Fin n) R} (hU
    : IsUpperUnipotent U) : U.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hU.2 i j hij)]
  exact Finset.prod_eq_one (fun i _ ↦ hU.1 i)
private theorem superdiagTrace_succ {n : ℕ} {R : Type*} [AddCommMonoid R] (U : Matrix (Fin (n + 1))
    (Fin (n + 1)) R) : superdiagTrace U = ∑ k : Fin n, U k.castSucc k.succ := by
  rw [superdiagTrace, Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1), if (Fin.last n : ℕ) + 1 = (j : ℕ) then U (Fin.last n) j else 0)
    = 0 := Finset.sum_eq_zero (fun j _ ↦ by
      split_ifs with hj
      · exfalso
        have hlt := j.isLt
        simp [Fin.val_last] at hj
        omega
      · rfl)
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Finset.sum_eq_single k.succ]
  · simp [Fin.val_succ, Fin.val_castSucc]
  · intro j _ hjk
    split_ifs with hj
    · exact False.elim (hjk (Fin.ext (hj.symm.trans (Fin.val_succ k).symm)))
    · rfl
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k.succ))
/-- **Jacquet-Shalika Superdiagonal Additivity**: `σ_n(U V) = σ_n(U) + σ_n(V)` on `N_n(R)`. -/
theorem superdiagTrace_mul_of_isUpperUnipotent {n : ℕ} {R : Type*} [Semiring R] {U V : Matrix (Fin
    n) (Fin n) R} (hU : IsUpperUnipotent U) (hV : IsUpperUnipotent V) : superdiagTrace (U * V) =
    superdiagTrace U + superdiagTrace V := by
  unfold superdiagTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  split_ifs with hij
  · rw [Matrix.mul_apply, Fintype.sum_eq_add i j (Fin.ne_of_val_ne (by omega))]
    · rw [hU.1 i, one_mul, hV.1 j, mul_one, add_comm]
    · rintro k ⟨hki, hkj⟩
      have hk_ne_i : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
      have hk_ne_j : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
      rcases (by omega : (k : ℕ) < (i : ℕ) ∨ (j : ℕ) < (k : ℕ)) with hlt | hgt
      · rw [hU.2 i k hlt, zero_mul]
      · rw [hV.2 k j hgt, mul_zero]
  · rw [add_zero]
private theorem upperUnipotent_inv_lower_zero {n : ℕ} {R : Type*} [Ring R] (u : GL (Fin n) R) (hu :
    IsUpperUnipotent u.val) : ∀ d : ℕ, ∀ i j : Fin n, (i : ℕ) + d = n → j < i → (u⁻¹).val i j = 0
    := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hid hji
    have hmul : (u.val * (u⁻¹).val) i j = (1 : Matrix _ _ R) i j := by rw [Units.mul_inv]
    rw [Matrix.one_apply_ne hji.ne', Matrix.mul_apply, Finset.sum_eq_single i] at hmul
    · rwa [hu.1 i, one_mul] at hmul
    · intro k _ hki
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · rw [hu.2 i k hlt, zero_mul]
      · exact False.elim (hki rfl)
      · have hlt_val : (i : ℕ) < (k : ℕ) := hgt
        obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (k : ℕ) + d' = n :=
          Nat.exists_eq_add_of_le (le_of_lt k.isLt) |>.imp (fun _ h ↦ h.symm)
        have hd'_lt : d' < d := by omega
        rw [ih d' hd'_lt k j hd' (lt_trans hji hgt), mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Inversion closure of `N_n(R)` inside `GL(n, R)` and negation of `superdiagTrace`. -/
theorem isUpperUnipotent_inv_and_superdiagTrace {n : ℕ} {R : Type*} [Ring R] (u : GL (Fin n) R) (hu
    : IsUpperUnipotent u.val) : IsUpperUnipotent (u⁻¹).val ∧ superdiagTrace (u⁻¹).val =
    -superdiagTrace u.val := by
  have hlow : ∀ i j : Fin n, j < i → (u⁻¹).val i j = 0 := by
    intro i j hji
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (i : ℕ) + d = n :=
      Nat.exists_eq_add_of_le (le_of_lt i.isLt) |>.imp (fun _ h ↦ h.symm)
    exact upperUnipotent_inv_lower_zero u hu d i j hd hji
  have hdiag : ∀ i : Fin n, (u⁻¹).val i i = 1 := by
    intro i
    have hmul : (u.val * (u⁻¹).val) i i = (1 : Matrix _ _ R) i i := by rw [Units.mul_inv]
    rw [Matrix.one_apply_eq i, Matrix.mul_apply, Finset.sum_eq_single i] at hmul
    · rw [hu.1 i, one_mul] at hmul
      exact hmul
    · intro k _ hki
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · rw [hu.2 i k hlt, zero_mul]
      · exact False.elim (hki rfl)
      · rw [hlow k i hgt, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  have hinvU : IsUpperUnipotent (u⁻¹).val := ⟨hdiag, hlow⟩
  refine ⟨hinvU, eq_neg_of_add_eq_zero_right ?_⟩
  rw [← superdiagTrace_mul_of_isUpperUnipotent hu hinvU, Units.mul_inv]
  exact superdiagTrace_one_zero
/-- Multiplicativity of `whittakerUnitChar` on `N_n(R)` and triviality at `1`. -/
theorem whittakerUnitChar_one_and_mul {n : ℕ} {R : Type*} [Semiring R] (ψ : Multiplicative R →* ℂˣ)
    {U V : Matrix (Fin n) (Fin n) R} (hU : IsUpperUnipotent U) (hV : IsUpperUnipotent V) :
    whittakerUnitChar ψ (1 : Matrix (Fin n) (Fin n) R) = 1 ∧ whittakerUnitChar ψ (U * V) =
    whittakerUnitChar ψ U * whittakerUnitChar ψ V := by
  refine ⟨?_, ?_⟩
  · simp only [whittakerUnitChar, superdiagTrace_one_zero, ofAdd_zero, map_one]
  · simp only [whittakerUnitChar, superdiagTrace_mul_of_isUpperUnipotent hU hV, ofAdd_add, map_mul]
/-- Multiplicativity and unit-circle norm of `expWhittakerChar` on `N_n(ℝ)`. -/
theorem expWhittakerChar_mul_and_norm {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ} (hU :
    IsUpperUnipotent U) (hV : IsUpperUnipotent V) : expWhittakerChar (1 : Matrix (Fin n) (Fin n) ℝ)
    = 1 ∧ expWhittakerChar (U * V) = expWhittakerChar U * expWhittakerChar V ∧ ‖expWhittakerChar U‖
    = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold expWhittakerChar
    rw [superdiagTrace_one_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · unfold expWhittakerChar
    rw [superdiagTrace_mul_of_isUpperUnipotent hU hV, Complex.ofReal_add, mul_add,
      Complex.exp_add]
  · unfold expWhittakerChar
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((superdiagTrace U : ℝ) : ℂ) = ((2 * Real.pi *
      superdiagTrace U : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * superdiagTrace U)
private theorem isUpperUnipotent_mirabolicBlockMat_general {n : ℕ} {R : Type*} [Semiring R] {A :
    Matrix (Fin n) (Fin n) R} (hA : IsUpperUnipotent A) (v : Fin n → R) : IsUpperUnipotent
    (mirabolicBlockMat A v) ∧ superdiagTrace (mirabolicBlockMat A 0) = superdiagTrace A := by
  constructor
  · refine ⟨fun i ↦ Fin.lastCases (mirabolicBlockMat_last_last A v)
      (fun k ↦ (mirabolicBlockMat_castSucc_castSucc A v k k).trans (hA.1 k)) i, ?_⟩
    intro i
    refine Fin.lastCases (fun j hji ↦ ?_) (fun i' j hji ↦ ?_) i
    · refine Fin.lastCases (fun h ↦ False.elim (lt_irrefl _ h))
        (fun j' _ ↦ mirabolicBlockMat_last_castSucc A v j') j hji
    · refine Fin.lastCases (fun h ↦ False.elim (not_lt_of_ge (Fin.le_last _) h))
        (fun j' h ↦ ?_) j hji
      rw [mirabolicBlockMat_castSucc_castSucc]
      exact hA.2 i' j' (Fin.castSucc_lt_castSucc_iff.mp h)
  · rw [superdiagTrace, Fin.sum_univ_castSucc]
    have hlast_row : (∑ j : Fin (n + 1), if (Fin.last n : ℕ) + 1 = (j : ℕ) then mirabolicBlockMat A
      (0 : Fin n → R) (Fin.last n) j else 0) = 0 := by
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      split_ifs with hj
      · exfalso
        have := j.isLt
        simp [Fin.val_last] at hj
        omega
      · rfl
    rw [hlast_row, add_zero]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Fin.sum_univ_castSucc]
    have hlast_col : (if (i.castSucc : ℕ) + 1 = (Fin.last n : ℕ) then mirabolicBlockMat A (0 : Fin
      n → R) i.castSucc (Fin.last n) else 0) = 0 := by
      simp
    rw [hlast_col, add_zero]
    exact Finset.sum_congr rfl (fun j _ ↦ by simp [Fin.val_castSucc])
private theorem isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat {m : ℕ} {R : Type*} [Semiring
    R] {A : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA : IsUpperUnipotent A) (v : Fin (m + 1) → R) :
    IsUpperUnipotent (mirabolicBlockMat A v) ∧ superdiagTrace (mirabolicBlockMat A v) =
    superdiagTrace A + v (Fin.last m) := by
  refine ⟨(isUpperUnipotent_mirabolicBlockMat_general hA v).1, ?_⟩
  rw [superdiagTrace_succ (mirabolicBlockMat A v), Fin.sum_univ_castSucc, superdiagTrace_succ A]
  have hsum : (∑ k : Fin m, mirabolicBlockMat A v k.castSucc.castSucc k.castSucc.succ) = ∑ k : Fin
    m, A k.castSucc k.succ := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hsucc : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
    rw [hsucc, mirabolicBlockMat_castSucc_castSucc]
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last])
  rw [hsum, hlast, mirabolicBlockMat_castSucc_last]
/-- Every mirabolic unipotent radical element `mirabolicUnip v` in `GL(m + 2, R)` is upper
unipotent with `superdiagTrace (mirabolicUnip v) = v (Fin.last m)`. -/
theorem isUpperUnipotent_and_superdiagTrace_mirabolicUnip {m : ℕ} {R : Type*} [Ring R] (v : Fin (m
    + 1) → R) : IsUpperUnipotent (Units.val (mirabolicUnip v)) ∧ superdiagTrace (Units.val
    (mirabolicUnip v)) = v (Fin.last m) := by
  have hblk := isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat isUpperUnipotent_one v
  refine ⟨hblk.1, ?_⟩
  rw [mirabolicUnip, mirabolicBlock_val, Units.val_one, hblk.2, superdiagTrace_one_zero, zero_add]
/-- **Mirabolic Stabilizer Characterization of the Generic Unipotent Character** (Jacquet-Shalika
1981, §1.2, Cogdell 2004, Lecture 2, §1.2): `g ∈ GL(m + 1, R)` stabilizes `superdiagTrace` on
`U_{m+2}(R)` under Levi conjugation if and only if `IsMirabolic g.val`. -/
theorem isMirabolic_iff_superdiagTrace_levi_conj {m : ℕ} {R : Type*} [Ring R] (g : GL (Fin (m + 1))
    R) : IsMirabolic g.val ↔ ∀ v : Fin (m + 1) → R, superdiagTrace (mirabolicLevi g * mirabolicUnip
    v * (mirabolicLevi g)⁻¹).val = superdiagTrace (mirabolicUnip v).val := by
  constructor
  · intro hg v
    rw [(mirabolicLevi_conj_mirabolicUnip g v).2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip (g.val *ᵥ v)).2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip v).2]
    have hg' := (isMirabolic_iff_last_entries g.val).mp hg
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin m, g.val (Fin.last m) j.castSucc * v j.castSucc = 0 := by
      exact Finset.sum_eq_zero (fun j _ ↦ by rw [hg'.1 j, zero_mul])
    rw [hzero, zero_add, hg'.2, one_mul]
  · intro hstab idx
    let eidx : Fin (m + 1) → R := fun k ↦ if k = idx then 1 else 0
    have h := hstab eidx
    rw [(mirabolicLevi_conj_mirabolicUnip g eidx).2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip _).2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip _).2,
      Matrix.mulVec, dotProduct, Finset.sum_eq_single idx] at h
    · simp only [eidx, ↓reduceIte, mul_one] at h
      rw [h]
      by_cases hlast : idx = Fin.last m
      · subst hlast
        simp
      · rw [Pi.single_eq_of_ne hlast]
        simp [Ne.symm hlast]
    · exact fun k _ hk ↦ by simp [eidx, hk]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
/-- Full `P_{m+1}(R) ⋉ R^{m+1}` conjugation invariance of `superdiagTrace` and `whittakerUnitChar`
on `U_{m+2}(R)`. -/
theorem whittakerUnitChar_mirabolicBlock_conj {m : ℕ} {R : Type*} [Ring R] (ψ : Multiplicative R →*
    ℂˣ) {g : GL (Fin (m + 1)) R} (hg : IsMirabolic g.val) (w v : Fin (m + 1) → R) : superdiagTrace
    (mirabolicBlock g w * mirabolicUnip v * (mirabolicBlock g w)⁻¹).val = superdiagTrace
    (mirabolicUnip v).val ∧ whittakerUnitChar ψ (mirabolicBlock g w * mirabolicUnip v *
    (mirabolicBlock g w)⁻¹).val = whittakerUnitChar ψ (mirabolicUnip v).val := by
  have hconj : mirabolicBlock g w * mirabolicUnip v * (mirabolicBlock g w)⁻¹ = mirabolicUnip (g.val
    *ᵥ v) := by
    rw [(mirabolicLevi_conj_mirabolicUnip g w).1, mul_inv_rev,
      (mirabolicUnip_hom_laws w (0 : Fin (m + 1) → R)).2.2]
    have hstep : mirabolicUnip w * mirabolicLevi g * mirabolicUnip v * ((mirabolicLevi g)⁻¹ *
      mirabolicUnip (-w)) = mirabolicUnip w * (mirabolicLevi g * mirabolicUnip v * (mirabolicLevi
      g)⁻¹) * mirabolicUnip (-w) := by
      simp [mul_assoc]
    rw [hstep, (mirabolicLevi_conj_mirabolicUnip g v).2,
      ← (mirabolicUnip_hom_laws w (g.val *ᵥ v)).2.1,
      ← (mirabolicUnip_hom_laws (w + g.val *ᵥ v) (-w)).2.1]
    have hvec : w + g.val *ᵥ v + -w = g.val *ᵥ v := by abel
    rw [hvec]
  have htr : superdiagTrace (mirabolicUnip (g.val *ᵥ v)).val = superdiagTrace (mirabolicUnip v).val
    := by
    rw [← (mirabolicLevi_conj_mirabolicUnip g v).2]
    exact (isMirabolic_iff_superdiagTrace_levi_conj g).mp hg v
  rw [hconj]
  exact ⟨htr, congrArg (fun x ↦ ψ (Multiplicative.ofAdd x)) htr⟩
/-- Archimedean `expWhittakerChar` conjugation invariance on `U_{m+2}(ℝ)`. -/
theorem expWhittakerChar_mirabolicBlock_conj {m : ℕ} {g : GL (Fin (m + 1)) ℝ} (hg : IsMirabolic
    g.val) (w v : Fin (m + 1) → ℝ) : expWhittakerChar (mirabolicBlock g w * mirabolicUnip v *
    (mirabolicBlock g w)⁻¹).val = expWhittakerChar (mirabolicUnip v).val := by
  simp only [expWhittakerChar,
    (whittakerUnitChar_mirabolicBlock_conj (1 : Multiplicative ℝ →* ℂˣ) hg w v).1]

/-! ### 3. Shintani-Casselman-Shalika Cauchy Identity and Local Rankin-Selberg Unfolding -/

/-- Local Rankin-Selberg reciprocal polynomial `∏_{i, j} (1 - α_i β_j z)`. -/
def localReciprocalPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - α i * β j * z)
/-- Unramified prime-power scale `q_v^{-s} = (q_v : ℂ) ^ (-s)` for `2 ≤ q_v`. -/
noncomputable def localPrimeScale (q_v : ℕ) (s : ℂ) : ℂ := (q_v : ℂ) ^ (-s)
/-- Local unramified Rankin-Selberg Euler factor `L_v(s, α, β, q_v)` on `2 ≤ q_v`. -/
noncomputable def localEulerFactor {m n : ℕ} (s : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) (q_v : ℕ) : ℂ
    := (localReciprocalPoly α β (localPrimeScale q_v s))⁻¹
/-- Multi-index Cauchy geometric monomial `∏_{p : Fin m × Fin n} (α_{p.1} β_{p.2} z)^{k_p}`. -/
def cauchyMultiTerm {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (z : ℂ) (k : Fin m × Fin n → ℕ) : ℂ
    := ∏ p : Fin m × Fin n, (α p.1 * β p.2 * z) ^ (k p)
/-- Local unramified Whittaker multi-index summand at prime norm `q_v` and complex `s`. -/
noncomputable def localWhittakerMultiTerm {m n : ℕ} (s : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) (q_v :
    ℕ) (k : Fin m × Fin n → ℕ) : ℂ := cauchyMultiTerm α β (localPrimeScale q_v s) k
/-- Satake power-sum trace `∑_{i : Fin m} α_i^r` of degree `r`. -/
def satakePowerTrace {m : ℕ} (α : Fin m → ℂ) (r : ℕ) : ℂ := ∑ i : Fin m, (α i) ^ r
/-- Degree-`r` Rankin-Selberg logarithmic-derivative coefficient `(∑_i α_i^r)(∑_j β_j^r)`. -/
def rankinLogDerivCoeff {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (r : ℕ) : ℂ :=
  satakePowerTrace α r * satakePowerTrace β r
/-- Rational `z`-logarithmic derivative `∑_{i, j} α_i β_j z (1 - α_i β_j z)⁻¹`. -/
noncomputable def localZLogDeriv {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin m, ∑ j : Fin n, α i * β j * z * (1 - α i * β j * z)⁻¹
/-- Local `s`-logarithmic derivative `(log q_v) localZLogDeriv α β (q_v^{-s})` on `2 ≤ q_v`. -/
noncomputable def localSLogDeriv {m n : ℕ} (s : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) (q_v : ℕ) : ℂ :=
  (Real.log (q_v : ℝ) : ℂ) * localZLogDeriv α β (localPrimeScale q_v s)
/-- Normalization at `0` for `localReciprocalPoly`, `cauchyMultiTerm`, and
`localWhittakerMultiTerm`. -/
@[scoped simp] theorem localReciprocalPoly_zero_and_cauchy_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin
    n → ℂ) (z : ℂ) : localReciprocalPoly α β 0 = 1 ∧ cauchyMultiTerm α β z 0 = 1 ∧
    localWhittakerMultiTerm z α β 2 0 = 1 :=
  ⟨Finset.prod_eq_one (fun _ _ ↦ Finset.prod_eq_one (fun _ _ ↦ by simp)),
    Finset.prod_eq_one (fun _ _ ↦ by simp), Finset.prod_eq_one (fun _ _ ↦ by simp)⟩
/-- Rank-swap symmetry of `localReciprocalPoly`, `localEulerFactor`, and `rankinLogDerivCoeff`. -/
theorem localEulerFactor_and_poly_swap {m n : ℕ} (s z : ℂ) (α : Fin m → ℂ) (β : Fin n → ℂ) (q_v :
    ℕ) (r : ℕ) : localReciprocalPoly α β z = localReciprocalPoly β α z ∧ localEulerFactor s α β q_v
    = localEulerFactor s β α q_v ∧ rankinLogDerivCoeff α β r = rankinLogDerivCoeff β α r := by
  have hpoly : ∀ w : ℂ, localReciprocalPoly α β w = localReciprocalPoly β α w := by
    intro w
    rw [localReciprocalPoly, Finset.prod_comm]
    exact Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_congr rfl (fun _ _ ↦ by ring))
  refine ⟨hpoly z, ?_, mul_comm (satakePowerTrace α r) (satakePowerTrace β r)⟩
  simp only [localEulerFactor, hpoly (localPrimeScale q_v s)]
/-- Explicit norm, value at `0`, and additive exponent law for `localPrimeScale` on `2 ≤ q_v`. -/
theorem localPrimeScale_norm_and_add {q_v : ℕ} (hq : 2 ≤ q_v) (s w : ℂ) : ‖localPrimeScale q_v s‖ =
    (q_v : ℝ) ^ (-s.re) ∧ localPrimeScale q_v 0 = 1 ∧ localPrimeScale q_v (s + w) = localPrimeScale
    q_v s * localPrimeScale q_v w := by
  have hq_pos : (0 : ℝ) < (q_v : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q_v : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hq_ne : (q_v : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · simpa [localPrimeScale] using Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s)
  · simp [localPrimeScale]
  · unfold localPrimeScale
    have hneg : -(s + w) = -s + -w := by ring
    rw [hneg]
    exact Complex.cpow_add (-s) (-w) hq_ne
/-- Explicit nonvanishing of `localReciprocalPoly α β z` whenever `∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem localReciprocalPoly_ne_zero_of_norm_lt_one {m n : ℕ} {α : Fin m → ℂ} {β : Fin n → ℂ} {z :
    ℂ} (hnorm : ∀ (i : Fin m) (j : Fin n), ‖α i * β j * z‖ < 1) : localReciprocalPoly α β z ≠ 0 ∧
    localReciprocalPoly α β z * (localReciprocalPoly α β z)⁻¹ = 1 := by
  have hne : localReciprocalPoly α β z ≠ 0 := by
    rw [localReciprocalPoly, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j _ hsub
    have heq : α i * β j * z = 1 := (sub_eq_zero.mp hsub).symm
    have hn : ‖α i * β j * z‖ = 1 := by rw [heq, norm_one]
    linarith [hnorm i j]
  exact ⟨hne, mul_inv_cancel₀ hne⟩
/-- Single-factor geometric `Summable` and `HasSum` identity for `(α_i β_j z)^k`. -/
theorem hasSum_geometric_satake_pair {m n : ℕ} {α : Fin m → ℂ} {β : Fin n → ℂ} {z : ℂ} (i : Fin m)
    (j : Fin n) (hij : ‖α i * β j * z‖ < 1) : Summable (fun k : ℕ ↦ ‖(α i * β j * z) ^ k‖) ∧ HasSum
    (fun k : ℕ ↦ (α i * β j * z) ^ k) (1 - α i * β j * z)⁻¹ := by
  refine ⟨?_, hasSum_geometric_of_norm_lt_one hij⟩
  have hpow : (fun k : ℕ ↦ ‖(α i * β j * z) ^ k‖) = fun k : ℕ ↦ ‖α i * β j * z‖ ^ k := funext
    (norm_pow _)
  rw [hpow]
  refine summable_geometric_of_norm_lt_one ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hij
private theorem finset_multi_geom_hasSum {ι : Type*} (w : ι → ℂ) (S : Finset ι) (hw : ∀ x ∈ S, ‖w
    x‖ < 1) : Summable (fun k : ↥S → ℕ ↦ ‖∏ p : ↥S, (w p.1) ^ (k p)‖) ∧ HasSum (fun k : ↥S → ℕ ↦ ∏
    p : ↥S, (w p.1) ^ (k p)) (∏ x ∈ S, (1 - w x)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
    refine ⟨?_, ?_⟩
    · have huniq : HasSum (fun k : ↥(∅ : Finset ι) → ℕ ↦
          ‖∏ p : ↥(∅ : Finset ι), (w p.1) ^ (k p)‖) 1 := by
        convert hasSum_unique (fun k : ↥(∅ : Finset ι) → ℕ ↦
          ‖∏ p : ↥(∅ : Finset ι), (w p.1) ^ (k p)‖)
        simp
      exact huniq.summable
    · convert hasSum_unique (fun k : ↥(∅ : Finset ι) → ℕ ↦ ∏ p : ↥(∅ : Finset ι), (w p.1) ^ (k p))
      simp
  | @insert a S ha ih =>
    have hwa : ‖w a‖ < 1 := hw a (Finset.mem_insert_self a S)
    obtain ⟨hsumS, hhasS⟩ := ih (fun x hx ↦ hw x (Finset.mem_insert_of_mem hx))
    let e : (ℕ × (↥S → ℕ)) ≃ (↥(insert a S) → ℕ) :=
      { toFun := fun nk p ↦ if hp : p.1 ∈ S then nk.2 ⟨p.1, hp⟩ else nk.1
        invFun := fun k ↦
          (k ⟨a, Finset.mem_insert_self a S⟩, fun q ↦ k ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [ha]) (funext (fun q ↦ by simp [q.2]))
        right_inv := fun k ↦ funext (fun p ↦ if hp : p.1 ∈ S then by simp [hp] else
          (by simp [hp] : (if h : p.1 ∈ S then k ⟨p.1, Finset.mem_insert_of_mem h⟩ else
            k ⟨a, Finset.mem_insert_self a S⟩) = k ⟨a, Finset.mem_insert_self a S⟩).trans
            (congrArg k (Subtype.ext ((Finset.mem_insert.mp p.2).resolve_right hp).symm))) }
    have hsplit : ∀ nk : ℕ × (↥S → ℕ), (∏ p : ↥(insert a S), (w p.1) ^ (e nk p)) = (w a) ^ nk.1 * ∏
      p : ↥S, (w p.1) ^ (nk.2 p) := by
      intro nk
      let g : ι → ℂ := fun x ↦ (w x) ^ (if hx : x ∈ S then nk.2 ⟨x, hx⟩ else nk.1)
      have h1 : (∏ p : ↥(insert a S), (w p.1) ^ (e nk p)) = ∏ x ∈ insert a S, g x := by
        simpa [g, e] using (Finset.prod_attach (insert a S) g)
      have h2 : (∏ p : ↥S, (w p.1) ^ (nk.2 p)) = ∏ x ∈ S, g x :=
        (Finset.prod_congr rfl (fun p _ ↦ by simp [g, p.2])).trans (Finset.prod_attach S g)
      rw [h1, Finset.prod_insert ha, ← h2]
      simp [g, ha]
    have hg1_norm : Summable (fun n0 : ℕ ↦ ‖(w a) ^ n0‖) :=
      (summable_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg
        _)])).congr (fun n0 ↦ (norm_pow (w a) n0).symm)
    have hg1_has : HasSum (fun n0 : ℕ ↦ (w a) ^ n0) (1 - w a)⁻¹ := hasSum_geometric_of_norm_lt_one
      hwa
    let f₂ : (↥S → ℕ) → ℂ := fun k' ↦ ∏ p : ↥S, (w p.1) ^ (k' p)
    have hprod_summable : Summable (fun nk : ℕ × (↥S → ℕ) ↦ (w a) ^ nk.1 * f₂ nk.2) :=
      @summable_mul_of_summable_norm ℂ ℕ (↥S → ℕ) _ _ (fun n0 ↦ (w a) ^ n0) f₂ hg1_norm hsumS
    have hnorm_summable : Summable (fun nk : ℕ × (↥S → ℕ) ↦ ‖(w a) ^ nk.1 * f₂ nk.2‖) := by
      have hrew : (fun nk : ℕ × (↥S → ℕ) ↦ ‖(w a) ^ nk.1 * f₂ nk.2‖) = fun nk : ℕ × (↥S → ℕ) ↦ ‖(w
        a) ^ nk.1‖ * ‖f₂ nk.2‖ := funext (fun nk ↦ norm_mul _ _)
      rw [hrew]
      exact @summable_mul_of_summable_norm ℝ ℕ (↥S → ℕ) _ _
        (fun n0 ↦ ‖(w a) ^ n0‖) (fun k' ↦ ‖f₂ k'‖)
        (by rwa [funext (fun _ ↦ norm_norm _)])
        (by rwa [funext (fun _ ↦ norm_norm _)])
    have hprod_has : HasSum (fun nk : ℕ × (↥S → ℕ) ↦ (w a) ^ nk.1 * f₂ nk.2) (∏ x ∈ insert a S, (1
      - w x)⁻¹) := by
      rw [Finset.prod_insert ha]
      have hsh := hprod_summable.hasSum
      have heq := HasSum.mul_eq hg1_has hhasS hsh
      rwa [← heq] at hsh
    refine ⟨?_, ?_⟩
    · refine e.summable_iff.mp (hnorm_summable.congr (fun nk ↦ ?_))
      dsimp only [Function.comp_apply, f₂]
      exact congrArg norm (hsplit nk).symm
    · refine e.hasSum_iff.mp (hprod_has.congr_fun (fun nk ↦ ?_))
      dsimp only [Function.comp_apply, f₂]
      exact hsplit nk
/-- **Multi-Index Shintani-Casselman-Shalika Cauchy Identity** on `∀ i j, ‖α_i β_j z‖ < 1`. -/
theorem hasSum_cauchyMultiTerm {m n : ℕ} {α : Fin m → ℂ} {β : Fin n → ℂ} {z : ℂ} (hnorm : ∀ (i :
    Fin m) (j : Fin n), ‖α i * β j * z‖ < 1) : Summable (fun k : Fin m × Fin n → ℕ ↦
    ‖cauchyMultiTerm α β z k‖) ∧ HasSum (cauchyMultiTerm α β z) (localReciprocalPoly α β z)⁻¹ := by
  let w : Fin m × Fin n → ℂ := fun p ↦ α p.1 * β p.2 * z
  obtain ⟨hsumU, hhasU⟩ := finset_multi_geom_hasSum w Finset.univ (fun p _ ↦ hnorm p.1 p.2)
  let ueq : ↥(Finset.univ : Finset (Fin m × Fin n)) ≃ Fin m × Fin n :=
    ⟨Subtype.val, fun p ↦ ⟨p, Finset.mem_univ p⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eu : (↥(Finset.univ : Finset (Fin m × Fin n)) → ℕ) ≃ (Fin m × Fin n → ℕ) := Equiv.arrowCongr
    ueq (Equiv.refl ℕ)
  have hcomp : ∀ k : ↥(Finset.univ : Finset (Fin m × Fin n)) → ℕ, cauchyMultiTerm α β z (eu k) = ∏
    p : ↥(Finset.univ : Finset (Fin m × Fin n)), (w p.1) ^ (k p) := fun k ↦
    ((Finset.prod_congr rfl (fun _ _ ↦ by simp [eu, ueq, Equiv.arrowCongr])).trans
      (Finset.prod_attach (Finset.univ : Finset (Fin m × Fin n)) (fun p ↦ (w p) ^ (eu k p)))).symm
  have hprod_inv : (∏ p ∈ (Finset.univ : Finset (Fin m × Fin n)), (1 - w p)⁻¹) =
    (localReciprocalPoly α β z)⁻¹ := by
    have hinv : ∀ S : Finset (Fin m × Fin n), (∏ p ∈ S, (1 - w p)⁻¹) = (∏ p ∈ S, (1 - w p))⁻¹ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_inv]
    rw [hinv Finset.univ]
    congr 1
    simpa [localReciprocalPoly, w] using (Fintype.prod_prod_type (fun p : Fin m × Fin n ↦ 1 - w p))
  exact ⟨eu.summable_iff.mp (by simpa [Function.comp_def, hcomp] using hsumU),
    hprod_inv ▸ eu.hasSum_iff.mp (by simpa [Function.comp_def, hcomp] using hhasU)⟩
/-- Local Rankin-Selberg Whittaker multi-index `HasSum` unfolding under open-polydisc bounds. -/
theorem hasSum_localWhittakerMultiTerm {m n : ℕ} {s : ℂ} {α : Fin m → ℂ} {β : Fin n → ℂ} {q_v : ℕ}
    (_hq : 2 ≤ q_v) (hnorm : ∀ (i : Fin m) (j : Fin n), ‖α i * β j * localPrimeScale q_v s‖ < 1) :
    localEulerFactor s α β q_v ≠ 0 ∧ Summable (fun k : Fin m × Fin n → ℕ ↦ ‖localWhittakerMultiTerm
    s α β q_v k‖) ∧ HasSum (localWhittakerMultiTerm s α β q_v) (localEulerFactor s α β q_v) :=
  ⟨inv_ne_zero (localReciprocalPoly_ne_zero_of_norm_lt_one hnorm).1,
    (hasSum_cauchyMultiTerm hnorm).1, (hasSum_cauchyMultiTerm hnorm).2⟩
/-- **Tempered Local Unfolding** (`‖α_i‖ ≤ 1`, `‖β_j‖ ≤ 1`, `2 ≤ q_v`, `0 < s.re`). -/
theorem hasSum_localWhittaker_tempered {m n : ℕ} {s : ℂ} {α : Fin m → ℂ} {β : Fin n → ℂ} {q_v : ℕ}
    (hq : 2 ≤ q_v) (hα : ∀ i : Fin m, ‖α i‖ ≤ 1) (hβ : ∀ j : Fin n, ‖β j‖ ≤ 1) (hs : 0 < s.re) :
    localEulerFactor s α β q_v ≠ 0 ∧ Summable (fun k : Fin m × Fin n → ℕ ↦ ‖localWhittakerMultiTerm
    s α β q_v k‖) ∧ HasSum (localWhittakerMultiTerm s α β q_v) (localEulerFactor s α β q_v) := by
  refine hasSum_localWhittakerMultiTerm hq (fun i j ↦ ?_)
  have hq1 : (1 : ℝ) < (q_v : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q_v : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hscale : ‖localPrimeScale q_v s‖ < 1 := by
    rw [(localPrimeScale_norm_and_add hq s 0).1]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hs)
  have hm1 : ‖α i‖ * ‖β j‖ ≤ 1 := by nlinarith [hα i, hβ j, norm_nonneg (α i), norm_nonneg (β j)]
  rw [norm_mul, norm_mul]
  nlinarith [norm_nonneg (localPrimeScale q_v s)]
/-- **Jacquet-Shalika Unitary Strip Unfolding** (`‖α_i‖ < √q_v`, `‖β_j‖ < √q_v`, `1 ≤ s.re`). -/
theorem hasSum_localWhittaker_jacquet_shalika {m n : ℕ} {s : ℂ} {α : Fin m → ℂ} {β : Fin n → ℂ}
    {q_v : ℕ} (hq : 2 ≤ q_v) (hα : ∀ i : Fin m, ‖α i‖ < Real.sqrt (q_v : ℝ)) (hβ : ∀ j : Fin n, ‖β
    j‖ < Real.sqrt (q_v : ℝ)) (hs : 1 ≤ s.re) : localEulerFactor s α β q_v ≠ 0 ∧ Summable (fun k :
    Fin m × Fin n → ℕ ↦ ‖localWhittakerMultiTerm s α β q_v k‖) ∧ HasSum (localWhittakerMultiTerm s
    α β q_v) (localEulerFactor s α β q_v) := by
  refine hasSum_localWhittakerMultiTerm hq (fun i j ↦ ?_)
  have hq2 : (2 : ℝ) ≤ (q_v : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q_v : ℝ) := by linarith
  have hprod_lt : ‖α i‖ * ‖β j‖ < (q_v : ℝ) := by
    nlinarith [hα i, hβ j, norm_nonneg (α i), norm_nonneg (β j), Real.mul_self_sqrt hq_pos.le]
  have hscale_le : ‖localPrimeScale q_v s‖ ≤ (q_v : ℝ)⁻¹ := by
    rw [(localPrimeScale_norm_and_add hq s 0).1, ← Real.rpow_neg_one (q_v : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
  have hle_prod :=
    mul_le_mul_of_nonneg_left hscale_le (mul_nonneg (norm_nonneg (α i)) (norm_nonneg (β j)))
  rw [norm_mul, norm_mul]
  nlinarith [hle_prod, inv_pos.mpr hq_pos, mul_inv_cancel₀ hq_pos.ne']
/-- Exponent `(1 : ℝ) / 2` presentation of Jacquet-Shalika unitary unfolding on `1 < s.re`. -/
theorem hasSum_localWhittaker_jacquet_shalika_rpow {m n : ℕ} {s : ℂ} {α : Fin m → ℂ} {β : Fin n →
    ℂ} {q_v : ℕ} (hq : 2 ≤ q_v) (hα : ∀ i : Fin m, ‖α i‖ < (q_v : ℝ) ^ ((1 : ℝ) / 2)) (hβ : ∀ j :
    Fin n, ‖β j‖ < (q_v : ℝ) ^ ((1 : ℝ) / 2)) (hs : 1 < s.re) : localEulerFactor s α β q_v ≠ 0 ∧
    HasSum (localWhittakerMultiTerm s α β q_v) (localEulerFactor s α β q_v) := by
  have hα' : ∀ i : Fin m, ‖α i‖ < Real.sqrt (q_v : ℝ) := fun i ↦ by
    rw [Real.sqrt_eq_rpow]
    exact hα i
  have hβ' : ∀ j : Fin n, ‖β j‖ < Real.sqrt (q_v : ℝ) := fun j ↦ by
    rw [Real.sqrt_eq_rpow]
    exact hβ j
  have hres := hasSum_localWhittaker_jacquet_shalika hq hα' hβ' hs.le
  exact ⟨hres.1, hres.2.2⟩
private theorem hasDerivAt_finset_prod_linear {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι →
    ℂ) (z : ℂ) : HasDerivAt (fun x : ℂ ↦ ∏ p ∈ S, (1 - w p * x)) (-∑ p ∈ S, w p * ∏ q ∈ S.erase p,
    (1 - w q * z)) z := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const z (1 : ℂ))
  | @insert a S ha ih =>
    have hlin : HasDerivAt (fun x : ℂ ↦ 1 - w a * x) (-w a) z := by
      simpa using ((hasDerivAt_id z).const_mul (w a)).const_sub (1 : ℂ)
    have hmul := hlin.mul ih
    have hfun : (fun x : ℂ ↦ ∏ p ∈ insert a S, (1 - w p * x)) = fun x : ℂ ↦ (1 - w a * x) * ∏ p ∈
      S, (1 - w p * x) := funext (fun _ ↦ Finset.prod_insert ha)
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum_erase : (∑ p ∈ S, w p * ∏ q ∈ (insert a S).erase p, (1 - w q * z)) = ∑ p ∈ S, w p *
      ((1 - w a * z) * ∏ q ∈ S.erase p, (1 - w q * z)) := by
      refine Finset.sum_congr rfl (fun p hp ↦ ?_)
      have hap : a ≠ p := fun h ↦ ha (h ▸ hp)
      have ha_er : a ∉ S.erase p := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hap, Finset.prod_insert ha_er]
    rw [hsum_erase]
    have hdist : (1 - w a * z) * (-∑ p ∈ S, w p * ∏ q ∈ S.erase p, (1 - w q * z)) = -∑ p ∈ S, w p *
      ((1 - w a * z) * ∏ q ∈ S.erase p, (1 - w q * z)) := by
      rw [mul_neg, neg_inj, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hdist]
    ring
/-- Polynomial logarithmic-derivative identity `-z P'(z) = P(z) localZLogDeriv(z)` and power-sum
`HasSum` expansion via `rankinLogDerivCoeff`. -/
theorem deriv_localReciprocalPoly_and_hasSum_logDeriv {m n : ℕ} {α : Fin m → ℂ} {β : Fin n → ℂ} {z
    : ℂ} (hnorm : ∀ (i : Fin m) (j : Fin n), ‖α i * β j * z‖ < 1) : -z * deriv (localReciprocalPoly
    α β) z = localReciprocalPoly α β z * localZLogDeriv α β z ∧ HasSum (fun k : ℕ ↦
    rankinLogDerivCoeff α β (k + 1) * z ^ (k + 1)) (localZLogDeriv α β z) := by
  let w : Fin m × Fin n → ℂ := fun p ↦ α p.1 * β p.2
  have hfactor_ne : ∀ p : Fin m × Fin n, 1 - w p * z ≠ 0 := by
    intro p hsub
    have heq : α p.1 * β p.2 * z = 1 := (sub_eq_zero.mp hsub).symm
    have hn : ‖α p.1 * β p.2 * z‖ = 1 := by rw [heq, norm_one]
    linarith [hnorm p.1 p.2]
  constructor
  · have hpoly_eq : localReciprocalPoly α β =
          fun x : ℂ ↦ ∏ p ∈ (Finset.univ : Finset (Fin m × Fin n)), (1 - w p * x) :=
      funext (fun x ↦ (Fintype.prod_prod_type (fun p : Fin m × Fin n ↦ 1 - w p * x)).symm)
    have hd := (hasDerivAt_finset_prod_linear (Finset.univ : Finset (Fin m × Fin n)) w z).deriv
    rw [hpoly_eq, hd]
    have hprod_erase : ∀ p : Fin m × Fin n, (∏ q ∈ (Finset.univ : Finset (Fin m × Fin n)).erase p,
      (1 - w q * z)) = (∏ q : Fin m × Fin n, (1 - w q * z)) * (1 - w p * z)⁻¹ := by
      intro p
      have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin m × Fin n)) (fun q ↦ 1 - w q *
        z) (Finset.mem_univ p)
      rw [← hmul, mul_comm (1 - w p * z), mul_assoc, mul_inv_cancel₀ (hfactor_ne p), mul_one]
    have hlog_eq : localZLogDeriv α β z = ∑ p : Fin m × Fin n, w p * z * (1 - w p * z)⁻¹ :=
      (Fintype.sum_prod_type (fun p : Fin m × Fin n ↦ w p * z * (1 - w p * z)⁻¹)).symm
    rw [hlog_eq, Finset.mul_sum, neg_mul_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [hprod_erase p]
    ring
  · have hpair : ∀ i : Fin m, ∀ j : Fin n, HasSum (fun k : ℕ ↦ (α i * β j * z) ^ (k + 1))
            (α i * β j * z * (1 - α i * β j * z)⁻¹) := by
      intro i j
      exact ((hasSum_geometric_satake_pair i j (hnorm i j)).2.mul_left
        (α i * β j * z)).congr_fun (fun _ ↦ by ring)
    have hsum_ij : HasSum (fun k : ℕ ↦ ∑ i : Fin m, ∑ j : Fin n, (α i * β j * z) ^ (k + 1))
      (localZLogDeriv α β z) := hasSum_sum (fun i _ ↦ hasSum_sum (fun j _ ↦ hpair i j))
    refine hsum_ij.congr_fun (fun k ↦ ?_)
    unfold rankinLogDerivCoeff satakePowerTrace
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
/-- Local `s`-logarithmic derivative Dirichlet-power `HasSum` expansion on `2 ≤ q_v`. -/
theorem hasSum_localSLogDeriv {m n : ℕ} {s : ℂ} {α : Fin m → ℂ} {β : Fin n → ℂ} {q_v : ℕ} (_hq : 2
    ≤ q_v) (hnorm : ∀ (i : Fin m) (j : Fin n), ‖α i * β j * localPrimeScale q_v s‖ < 1) : HasSum
    (fun k : ℕ ↦ (Real.log (q_v : ℝ) : ℂ) * (rankinLogDerivCoeff α β (k + 1) * (localPrimeScale q_v
    s) ^ (k + 1))) (localSLogDeriv s α β q_v) :=
  (deriv_localReciprocalPoly_and_hasSum_logDeriv hnorm).2.mul_left (Real.log (q_v : ℝ) : ℂ)

/-! ### 4. Equal-Rank Eisenstein and Unequal-Rank Projection Global Unfolding -/

/-- Scalar/character twist `(c α)_i = c α_i` of a Satake parameter tuple. -/
def twistSatake {m : ℕ} (c : ℂ) (α : Fin m → ℂ) : Fin m → ℂ := fun i ↦ c * α i
/-- Iterated `r`-step mirabolic Levi embedding `GL(n, R) → GL(n + r, R)` (Cogdell 2004, §2.1). -/
def iteratedMirabolicLevi {n : ℕ} {R : Type*} [Ring R] :
    (r : ℕ) → GL (Fin n) R → GL (Fin (n + r)) R
  | 0, A => A
  | r + 1, A => mirabolicLevi (iteratedMirabolicLevi r A)
/-- Finite-place partial Rankin-Selberg Euler product `∏_{v ∈ S} L_v(s, α_v, β_v, q_v)`. -/
noncomputable def partialEulerProduct {V : Type*} {m n : ℕ} (S : Finset V) (s : ℂ) (α : V → Fin m →
    ℂ) (β : V → Fin n → ℂ) (q : V → ℕ) : ℂ := ∏ v ∈ S, localEulerFactor s (α v) (β v) (q v)
/-- Finite coset or Fourier-Whittaker orbit sum `∑_{c ∈ Γ} f(c, x)`. -/
def cosetOrbitSum {γ X : Type*} (Γ : Finset γ) (f : γ → X → ℂ) (x : X) : ℂ := ∑ c ∈ Γ, f c x
/-- Global Rankin-Selberg Bochner integral pairing `∫_X φ(x) ψ(x) dμ(x)`. -/
noncomputable def globalRankinPairing {X : Type*} [MeasurableSpace X] (φ ψ : X → ℂ) (μ : Measure X)
    : ℂ := ∫ x : X, φ x * ψ x ∂μ
/-- Determinant-twist shift `L_v(s, q_v^{-w} α, β, q_v) = L_v(s + w, α, β, q_v)` on `2 ≤ q_v`. -/
theorem localEulerFactor_twistSatake_shift {m n : ℕ} {q_v : ℕ} (hq : 2 ≤ q_v) (s w : ℂ) (α : Fin m
    → ℂ) (β : Fin n → ℂ) : twistSatake 1 α = α ∧ localEulerFactor s (twistSatake (localPrimeScale
    q_v w) α) β q_v = localEulerFactor (s + w) α β q_v ∧ localEulerFactor s α (twistSatake
    (localPrimeScale q_v w) β) q_v = localEulerFactor (s + w) α β q_v := by
  have hscale : localPrimeScale q_v (s + w) = localPrimeScale q_v w * localPrimeScale q_v s := by
    rw [(localPrimeScale_norm_and_add hq s w).2.2, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp [twistSatake]
  · unfold localEulerFactor localReciprocalPoly twistSatake
    congr 1
    refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ ?_))
    rw [hscale]
    ring
  · unfold localEulerFactor localReciprocalPoly twistSatake
    congr 1
    refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j _ ↦ ?_))
    rw [hscale]
    ring
/-- Homomorphism and determinant preservation of `iteratedMirabolicLevi`. -/
theorem iteratedMirabolicLevi_hom_and_det {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (A₁ A₂ : GL (Fin
    n) R) : iteratedMirabolicLevi r (1 : GL (Fin n) R) = 1 ∧ iteratedMirabolicLevi r (A₁ * A₂) =
    iteratedMirabolicLevi r A₁ * iteratedMirabolicLevi r A₂ ∧ (iteratedMirabolicLevi r A₁).val.det
    = A₁.val.det := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [iteratedMirabolicLevi, ih.1, (mirabolicLevi_hom_laws 1 1).1]
    · simp only [iteratedMirabolicLevi, ih.2.1, (mirabolicLevi_hom_laws _ _).2.1]
    · simp only [iteratedMirabolicLevi, mirabolicLevi,
        (det_and_trace_mirabolicBlock _ _).1, ih.2.2]
/-- `iteratedMirabolicLevi` preserves `IsUpperUnipotent` and `superdiagTrace` on any size `n`. -/
theorem isUpperUnipotent_iteratedMirabolicLevi {n : ℕ} {R : Type*} [Ring R] (r : ℕ) {u : GL (Fin n)
    R} (hu : IsUpperUnipotent u.val) : IsUpperUnipotent (iteratedMirabolicLevi r u).val ∧
    superdiagTrace (iteratedMirabolicLevi r u).val = superdiagTrace u.val := by
  induction r with
  | zero => exact ⟨hu, rfl⟩
  | succ r ih =>
    have hstep := isUpperUnipotent_mirabolicBlockMat_general ih.1 (0 : Fin (n + r) → R)
    refine ⟨hstep.1, ?_⟩
    change superdiagTrace (mirabolicBlockMat (iteratedMirabolicLevi r u).val 0) =
      superdiagTrace u.val
    rw [hstep.2, ih.2]
/-- **Equal-Rank `(n, n)` and Induced Unequal-Rank `(n + (r + 1), n)` Local Compatibility**
(Cogdell 2004, Theorem 3.1 & Theorem 4.2): concatenating Satake tuples via `Fin.addCases α γ`
factors `localReciprocalPoly`, `localEulerFactor`, and `satakePowerTrace`. -/
theorem localEulerFactor_addCases_compatibility {n r : ℕ} (s z : ℂ) (α : Fin n → ℂ) (γ : Fin (r +
    1) → ℂ) (β : Fin n → ℂ) (q_v : ℕ) (d : ℕ) : localReciprocalPoly (Fin.addCases α γ) β z =
    localReciprocalPoly α β z * localReciprocalPoly γ β z ∧ localEulerFactor s (Fin.addCases α γ) β
    q_v = localEulerFactor s α β q_v * localEulerFactor s γ β q_v ∧ satakePowerTrace (Fin.addCases
    α γ) d = satakePowerTrace α d + satakePowerTrace γ d := by
  have hpoly : ∀ w : ℂ, localReciprocalPoly (Fin.addCases α γ) β w = localReciprocalPoly α β w *
    localReciprocalPoly γ β w := by
    intro w
    rw [localReciprocalPoly, Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl (fun i _ ↦ by simp [Fin.addCases_left])
    · exact Finset.prod_congr rfl (fun i _ ↦ by simp [Fin.addCases_right])
  refine ⟨hpoly z, ?_, ?_⟩
  · simp only [localEulerFactor, hpoly (localPrimeScale q_v s), mul_inv]
  · rw [satakePowerTrace, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ ↦ by simp [Fin.addCases_left])
    · exact Finset.sum_congr rfl (fun i _ ↦ by simp [Fin.addCases_right])
/-- Disjoint finite-set multiplicativity and rank-compatibility of `partialEulerProduct`. -/
theorem partialEulerProduct_mul_and_compatibility {V : Type*} [DecidableEq V] {n r : ℕ} {S₁ S₂ :
    Finset V} (hdisj : Disjoint S₁ S₂) (s : ℂ) (α : V → Fin n → ℂ) (γ : V → Fin (r + 1) → ℂ) (β : V
    → Fin n → ℂ) (q : V → ℕ) : partialEulerProduct (∅ : Finset V) s α β q = 1 ∧ partialEulerProduct
    (S₁ ∪ S₂) s α β q = partialEulerProduct S₁ s α β q * partialEulerProduct S₂ s α β q ∧
    partialEulerProduct S₁ s (fun v ↦ Fin.addCases (α v) (γ v)) β q = partialEulerProduct S₁ s α β
    q * partialEulerProduct S₁ s γ β q := by
  refine ⟨rfl, Finset.prod_union hdisj, ?_⟩
  simp only [partialEulerProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun v _ ↦
    (localEulerFactor_addCases_compatibility s 0 (α v) (γ v) (β v) (q v) 0).2.1)
private theorem bochner_integral_finset_sum {γ X : Type*} [MeasurableSpace X] (Γ : Finset γ) (g : γ
    → X → ℂ) (μ : Measure X) (hg : ∀ c ∈ Γ, Integrable (g c) μ) : Integrable (fun x ↦ ∑ c ∈ Γ, g c
    x) μ ∧ (∫ x : X, (∑ c ∈ Γ, g c x) ∂μ) = ∑ c ∈ Γ, ∫ x : X, g c x ∂μ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_int : Integrable (g a) μ := hg a (Finset.mem_insert_self a S)
    obtain ⟨hsum_int, hsum_eq⟩ := ih (fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))
    have hfun : (fun x : X ↦ ∑ c ∈ insert a S, g c x) = fun x : X ↦ g a x + ∑ c ∈ S, g c x :=
      funext (fun _ ↦ Finset.sum_insert ha)
    rw [hfun, Finset.sum_insert ha]
    exact ⟨ha_int.add hsum_int, by rw [MeasureTheory.integral_add ha_int hsum_int, hsum_eq]⟩
/-- **Equal-Rank (`m = n`) Mirabolic Eisenstein Unfolding** (Cogdell 2004, Lecture 2, §3.1): under
explicit `Integrable` hypotheses, cuspidality vanishing on `c ≠ c₀` collapses `globalRankinPairing`
against `cosetOrbitSum` to the open Whittaker orbit at `c₀`. -/
theorem equalRank_mirabolic_eisenstein_unfolding {γ X : Type*} [MeasurableSpace X] {Γ : Finset γ}
    {c₀ : γ} (hc₀ : c₀ ∈ Γ) (φ : X → ℂ) (f : γ → X → ℂ) (μ : Measure X) (hint : ∀ c ∈ Γ, Integrable
    (fun x ↦ φ x * f c x) μ) (hcusp : ∀ c ∈ Γ, c ≠ c₀ → (∫ x : X, φ x * f c x ∂μ) = 0) : Integrable
    (fun x ↦ φ x * cosetOrbitSum Γ f x) μ ∧ globalRankinPairing φ (cosetOrbitSum Γ f) μ =
    globalRankinPairing φ (f c₀) μ := by
  have hrew : (fun x : X ↦ φ x * cosetOrbitSum Γ f x) = fun x : X ↦ ∑ c ∈ Γ, φ x * f c x := funext
    (fun x ↦ Finset.mul_sum Γ (fun c ↦ f c x) (φ x))
  obtain ⟨hsum_int, hsum_eq⟩ := bochner_integral_finset_sum Γ (fun c x ↦ φ x * f c x) μ hint
  rw [hrew]
  refine ⟨hsum_int, ?_⟩
  rw [globalRankinPairing, hrew, hsum_eq]
  exact Finset.sum_eq_single c₀ (fun c hc hne ↦ hcusp c hc hne) (fun hnot ↦ False.elim (hnot hc₀))
/-- **Unequal-Rank (`m = n + r + 1 > n`) Mirabolic Projection Unfolding and Finite-Place
Factorization** (Cogdell 2004, Lecture 2, §2.2 & Theorem 3.1). -/
theorem unequalRank_and_finset_euler_unfolding {γ X V : Type*} [MeasurableSpace X] {m n : ℕ} {Γ :
    Finset γ} {c₀ : γ} (hc₀ : c₀ ∈ Γ) (W_proj : γ → X → ℂ) (ψ_n : X → ℂ) (μ : Measure X) (S :
    Finset V) (s archFactor : ℂ) (α : V → Fin m → ℂ) (β : V → Fin n → ℂ) (q : V → ℕ) (hint : ∀ c ∈
    Γ, Integrable (fun x ↦ W_proj c x * ψ_n x) μ) (hcusp : ∀ c ∈ Γ, c ≠ c₀ → (∫ x : X, W_proj c x *
    ψ_n x ∂μ) = 0) (hfact : globalRankinPairing (W_proj c₀) ψ_n μ = archFactor *
    partialEulerProduct S s α β q) (hq : ∀ v ∈ S, 2 ≤ q v) (hα : ∀ v ∈ S, ∀ i : Fin m, ‖α v i‖ <
    Real.sqrt (q v : ℝ)) (hβ : ∀ v ∈ S, ∀ j : Fin n, ‖β v j‖ < Real.sqrt (q v : ℝ)) (hs : 1 ≤ s.re)
    : globalRankinPairing (cosetOrbitSum Γ W_proj) ψ_n μ = archFactor * partialEulerProduct S s α β
    q ∧ partialEulerProduct S s α β q ≠ 0 ∧ ∀ v ∈ S, HasSum (localWhittakerMultiTerm s (α v) (β v)
    (q v)) (localEulerFactor s (α v) (β v) (q v)) := by
  have hcomm : ∀ g : X → ℂ, globalRankinPairing g ψ_n μ = globalRankinPairing ψ_n g μ := fun g ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun _ ↦ mul_comm _ _))
  have hint' : ∀ c ∈ Γ, Integrable (fun x ↦ ψ_n x * W_proj c x) μ := fun c hc ↦ by
    simpa [mul_comm] using hint c hc
  have hcusp' : ∀ c ∈ Γ, c ≠ c₀ → (∫ x : X, ψ_n x * W_proj c x ∂μ) = 0 := fun c hc hne ↦ by
    simpa [mul_comm] using hcusp c hc hne
  have hunf := (equalRank_mirabolic_eisenstein_unfolding hc₀ ψ_n W_proj μ hint' hcusp').2
  refine ⟨by rw [hcomm, hunf, ← hcomm, hfact], ?_, ?_⟩
  · rw [partialEulerProduct, Finset.prod_ne_zero_iff]
    exact fun v hv ↦ (hasSum_localWhittaker_jacquet_shalika (hq v hv) (hα v hv) (hβ v hv) hs).1
  · exact fun v hv ↦
      (hasSum_localWhittaker_jacquet_shalika (hq v hv) (hα v hv) (hβ v hv) hs).2.2
/-- **Global `HasProd` Rankin-Selberg Unfolding on `1 < s.re`** (Jacquet-Shalika 1981, §2.5,
Cogdell 2004, Theorem 4.2): links global Bochner unfolding, `L_unram * R_unram = 1`, and induced
equal/unequal-rank `HasProd` multiplicativity. -/
theorem global_rankin_selberg_hasProd_unfolding {γ X V : Type*} [MeasurableSpace X] {n r : ℕ} {Γ :
    Finset γ} {c₀ : γ} (hc₀ : c₀ ∈ Γ) (φ : X → ℂ) (f : γ → X → ℂ) (μ : Measure X) {s archFactor
    L_unram R_unram L_ind : ℂ} (α : V → Fin n → ℂ) (γ_sat : V → Fin (r + 1) → ℂ) (β : V → Fin n →
    ℂ) (q : V → ℕ) (hint : ∀ c ∈ Γ, Integrable (fun x ↦ φ x * f c x) μ) (hcusp : ∀ c ∈ Γ, c ≠ c₀ →
    (∫ x : X, φ x * f c x ∂μ) = 0) (hq : ∀ v : V, 2 ≤ q v) (hα : ∀ (v : V) (i : Fin n), ‖α v i‖ <
    Real.sqrt (q v : ℝ)) (hβ : ∀ (v : V) (j : Fin n), ‖β v j‖ < Real.sqrt (q v : ℝ)) (hs : 1 <
    s.re) (hprodL : HasProd (fun v : V ↦ localEulerFactor s (α v) (β v) (q v)) L_unram) (hprodR :
    HasProd (fun v : V ↦ localReciprocalPoly (α v) (β v) (localPrimeScale (q v) s)) R_unram)
    (hprodG : HasProd (fun v : V ↦ localEulerFactor s (γ_sat v) (β v) (q v)) L_ind) (hopen :
    globalRankinPairing φ (f c₀) μ = archFactor * L_unram) : globalRankinPairing φ (cosetOrbitSum Γ
    f) μ = archFactor * L_unram ∧ L_unram * R_unram = 1 ∧ HasProd (fun v : V ↦ localEulerFactor s
    (Fin.addCases (α v) (γ_sat v)) (β v) (q v)) (L_unram * L_ind) := by
  have hunf := (equalRank_mirabolic_eisenstein_unfolding hc₀ φ f μ hint hcusp).2
  have hmul_prod := hprodL.mul hprodR
  have hterm_one : (fun v : V ↦ localEulerFactor s (α v) (β v) (q v) * localReciprocalPoly (α v) (β
    v) (localPrimeScale (q v) s)) = fun _ ↦ (1 : ℂ) := by
    ext v
    have hloc := hasSum_localWhittaker_jacquet_shalika (hq v) (hα v) (hβ v) hs.le
    have hpoly_ne : localReciprocalPoly (α v) (β v) (localPrimeScale (q v) s) ≠ 0 := by
      intro hz
      apply hloc.1
      rw [localEulerFactor, hz, inv_zero]
    exact inv_mul_cancel₀ hpoly_ne
  rw [hterm_one] at hmul_prod
  have hLR : L_unram * R_unram = 1 := tendsto_nhds_unique hmul_prod hasProd_one
  refine ⟨by rw [hunf, hopen], hLR, ?_⟩
  have hcompat : (fun v : V ↦ localEulerFactor s (Fin.addCases (α v) (γ_sat v)) (β v) (q v)) = fun
    v : V ↦ localEulerFactor s (α v) (β v) (q v) * localEulerFactor s (γ_sat v) (β v) (q v) :=
    funext (fun v ↦ (localEulerFactor_addCases_compatibility s 0 (α v) (γ_sat v) (β v) (q v)
    0).2.1)
  rw [hcompat]
  exact hprodL.mul hprodG

/-! ### 5. Closed Low-Rank Ground Realizations and Sharpness Counterexamples -/

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1
private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
private theorem shearUpperGL2_mul (c : ℚ) :
    Matrix.of ![![(1 : ℚ), c], ![0, 1]] * Matrix.of ![![(1 : ℚ), -c], ![0, 1]] = 1 :=
  Matrix.ext <| fin2_all
    (fin2_all (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (fin2_all (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
private theorem shearLowerGL2_mul (c : ℚ) :
    Matrix.of ![![(1 : ℚ), 0], ![c, 1]] * Matrix.of ![![(1 : ℚ), 0], ![-c, 1]] = 1 :=
  Matrix.ext <| fin2_all
    (fin2_all (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
    (fin2_all (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
private theorem shearLowerGL3_mul (c : ℚ) :
    Matrix.of ![![(1 : ℚ), 0, 0], ![0, 1, 0], ![0, c, 1]] *
      Matrix.of ![![(1 : ℚ), 0, 0], ![0, 1, 0], ![0, -c, 1]] = 1 :=
  Matrix.ext <| fin3_all
    (fin3_all (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three]))
    (fin3_all (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three]))
    (fin3_all (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.mul_apply, Fin.sum_univ_three]))
/-- Closed upper-unipotent shear `((1, 2), (0, 1)) ∈ GL_2(ℚ)`. -/
def groundShearGL2 : GL (Fin 2) ℚ where
  val := Matrix.of ![![1, 2], ![0, 1]]
  inv := Matrix.of ![![1, -2], ![0, 1]]
  val_inv := by exact shearUpperGL2_mul 2
  inv_val := by simpa using shearUpperGL2_mul (-2)
/-- Closed mirabolic and upper-unipotent element `((1, 2, 3), (0, 1, 5), (0, 0, 1)) ∈ GL_3(ℚ)`. -/
def groundMirabolicGL3 : GL (Fin 3) ℚ := mirabolicBlock groundShearGL2 ![3, 5]
/-- Second closed upper-unipotent matrix `((1, 4, -1), (0, 1, 6), (0, 0, 1)) ∈ N_3(ℚ)`. -/
def groundUnipN3 : Matrix (Fin 3) (Fin 3) ℚ :=
  mirabolicBlockMat (Matrix.of ![![1, 4], ![0, 1]]) ![-1, 6]
/-- Closed mirabolic and upper-unipotent element in `GL_4(ℚ)`. -/
def groundMirabolicGL4 : GL (Fin 4) ℚ := mirabolicBlock groundMirabolicGL3 ![2, -1, 4]
/-- Closed rank-`2` real-sign Satake tuple `(1, -1)`. -/
def groundSatake2A : Fin 2 → ℂ := ![1, -1]
/-- Closed rank-`2` imaginary-axis tempered Satake tuple `(i, -i)`. -/
noncomputable def groundSatake2B : Fin 2 → ℂ := ![Complex.I, -Complex.I]
/-- Closed rank-`3` tempered Satake tuple `(1, -1, 1)`. -/
def groundSatake3A : Fin 3 → ℂ := ![1, -1, 1]
/-- Closed invertible matrix `((1, 0, 0), (0, 1, 0), (0, 1, 1)) ∈ GL_3(ℚ)` failing `IsMirabolic`. -/
def nonMirabolicGL3 : GL (Fin 3) ℚ where
  val := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
  inv := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, -1, 1]]
  val_inv := by exact shearLowerGL3_mul 1
  inv_val := by simpa using shearLowerGL3_mul (-1)
/-- Closed Levi matrix `mirabolicLevi ((1, 0), (1, 1)) ∈ P_3(ℚ)` with non-mirabolic Levi block. -/
def nonMirabolicLeviGL3 : GL (Fin 3) ℚ := mirabolicLevi
    { val := Matrix.of ![![1, 0], ![1, 1]]
      inv := Matrix.of ![![1, 0], ![-1, 1]]
      val_inv := by exact shearLowerGL2_mul 1
      inv_val := by simpa using shearLowerGL2_mul (-1) }
/-- Complementary-series edge Satake tuple `(√q_v, 0, ..., 0)` attaining `‖α_0‖ = q_v^{1/2}`. -/
noncomputable def compEdgeSatake (m : ℕ) (q_v : ℕ) : Fin (m + 1) → ℂ :=
  Pi.single 0 (Real.sqrt (q_v : ℝ) : ℂ)
private theorem isUpperUnipotent_shear2 (c : ℚ) :
    IsUpperUnipotent (Matrix.of ![![(1 : ℚ), c], ![0, 1]]) :=
  ⟨fin2_all rfl rfl, fin2_all (fun _ h ↦ False.elim (Nat.not_lt_zero _ h))
    (fin2_all (fun _ ↦ rfl) (fun h ↦ False.elim (lt_irrefl _ h)))⟩
private theorem localPrimeScale_at_two :
    localPrimeScale 2 2 = 1 / 4 ∧ localPrimeScale 3 2 = 1 / 9 := by
  have h2 : (-(2 : ℂ)) = -((2 : ℕ) : ℂ) := by norm_num
  refine ⟨?_, ?_⟩
  · rw [localPrimeScale, h2, Complex.cpow_neg, Complex.cpow_natCast]
    norm_num
  · rw [localPrimeScale, h2, Complex.cpow_neg, Complex.cpow_natCast]
    norm_num
/-- Ground invariants for `groundShearGL2`, `groundMirabolicGL3`, and `groundUnipN3` in `GL_2(ℚ)`,
`P_3(ℚ)`, and `N_3(ℚ)`. -/
theorem groundGL3_mirabolic_and_superdiag : IsUpperUnipotent (Units.val groundShearGL2) ∧
    IsMirabolic (Units.val groundMirabolicGL3) ∧ IsUpperUnipotent groundUnipN3 ∧ superdiagTrace
    (Units.val groundMirabolicGL3 * groundUnipN3) = 17 := by
  have hshear : IsUpperUnipotent (Units.val groundShearGL2) := isUpperUnipotent_shear2 2
  have hshear_tr : superdiagTrace (Units.val groundShearGL2) = 2 := by
    rw [superdiagTrace_succ]
    simp [groundShearGL2]
  have hm3 := isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat (m := 1) hshear ![3, 5]
  have hu2 : IsUpperUnipotent (Matrix.of ![![(1 : ℚ), 4], ![0, 1]]) := isUpperUnipotent_shear2 4
  have hu3 := isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat (m := 1) hu2 ![-1, 6]
  have hu2_tr : superdiagTrace (Matrix.of ![![(1 : ℚ), 4], ![0, 1]]) = 4 := by
    rw [superdiagTrace_succ]
    simp
  have hm3_u : IsUpperUnipotent (Units.val groundMirabolicGL3) := by
    simpa [groundMirabolicGL3] using hm3.1
  have hu3_u : IsUpperUnipotent groundUnipN3 := hu3.1
  refine ⟨hshear, (isMirabolic_mirabolicBlock_levi_unip _ _).1, hu3_u, ?_⟩
  rw [superdiagTrace_mul_of_isUpperUnipotent hm3_u hu3_u]
  have hm3_tr : superdiagTrace (Units.val groundMirabolicGL3) = 7 := by
    norm_num [groundMirabolicGL3, mirabolicBlock_val, hm3.2, hshear_tr, Fin.last]
  have hu3_tr : superdiagTrace groundUnipN3 = 10 := by
    norm_num [groundUnipN3, hu3.2, hu2_tr, Fin.last]
  norm_num [hm3_tr, hu3_tr]
/-- Ground mirabolic, determinant, trace, and superdiagonal evaluation for `groundMirabolicGL4`. -/
theorem groundGL4_mirabolic_invariants : IsMirabolic (Units.val groundMirabolicGL4) ∧ (Units.val
    groundMirabolicGL4).det = 1 ∧ Matrix.trace (Units.val groundMirabolicGL4) = 4 ∧ superdiagTrace
    (Units.val groundMirabolicGL4) = 11 := by
  have hshear := groundGL3_mirabolic_and_superdiag.1
  have hm3 := isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat (m := 1) hshear ![3, 5]
  have hm3_u : IsUpperUnipotent (Units.val groundMirabolicGL3) := by
    simpa [groundMirabolicGL3] using hm3.1
  have hm4 := isUpperUnipotent_and_superdiagTrace_mirabolicBlockMat (m := 2) hm3_u ![2, -1, 4]
  have hm4_u : IsUpperUnipotent (Units.val groundMirabolicGL4) := by
    simpa [groundMirabolicGL4] using hm4.1
  refine ⟨(isMirabolic_mirabolicBlock_levi_unip _ _).1, det_of_isUpperUnipotent hm4_u, ?_, ?_⟩
  · simp [Matrix.trace, hm4_u.1]
  · rw [groundMirabolicGL4, mirabolicBlock_val, hm4.2, groundMirabolicGL3, mirabolicBlock_val,
      hm3.2, superdiagTrace_succ]
    simp [groundShearGL2, Fin.last]
    norm_num
private theorem eval_ground_polys (z : ℂ) : localReciprocalPoly groundSatake2A groundSatake2B z =
    (1 + z ^ 2) ^ 2 ∧ localReciprocalPoly groundSatake3A groundSatake2B z = (1 + z ^ 2) ^ 3 := by
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hI6 : Complex.I ^ 6 = -1 := by
    linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  refine ⟨?_, ?_⟩
  · simp [localReciprocalPoly, Fin.prod_univ_two, groundSatake2A, groundSatake2B]
    ring_nf
    rw [Complex.I_sq, hI4]
    ring
  · simp [localReciprocalPoly, Fin.prod_univ_three, Fin.prod_univ_two, groundSatake3A,
      groundSatake2B]
    ring_nf
    rw [Complex.I_sq, hI4, hI6]
    ring
private theorem not_summable_of_corner_one {m n : ℕ} {F : (Fin (m + 1) × Fin (n + 1) → ℕ) → ℂ} (h1
    : ∀ r : ℕ, F (fun p ↦ if p = ((0 : Fin (m + 1)), (0 : Fin (n + 1))) then r else 0) = 1) : ¬
    Summable F := by
  intro hsum
  let emb : ℕ → (Fin (m + 1) × Fin (n + 1) → ℕ) :=
    fun r p ↦ if p = ((0 : Fin (m + 1)), (0 : Fin (n + 1))) then r else 0
  have hinj : Function.Injective emb := fun r₁ r₂ hr ↦ by
    simpa [emb] using congrFun hr ((0 : Fin (m + 1)), (0 : Fin (n + 1)))
  have hcomp := hsum.comp_injective hinj
  rw [show F ∘ emb = fun _ : ℕ ↦ (1 : ℂ) from funext h1] at hcomp
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) hcomp.tendsto_atTop_zero)
/-- Closed rank `(2, 2)` local Euler factor evaluations and Whittaker `HasSum` at `s = 2`. -/
theorem groundRank22_euler_evaluations : (∀ i : Fin 2, ‖groundSatake2A i‖ = 1) ∧ (∀ j : Fin 2,
    ‖groundSatake2B j‖ = 1) ∧ HasSum (localWhittakerMultiTerm 2 groundSatake2A groundSatake2B 2)
    (256 / 289) ∧ localEulerFactor 2 groundSatake2A groundSatake2B 3 = 6561 / 6724 := by
  have hnormA : ∀ i : Fin 2, ‖groundSatake2A i‖ = 1 :=
    fin2_all (by simp [groundSatake2A]) (by simp [groundSatake2A])
  have hnormB : ∀ j : Fin 2, ‖groundSatake2B j‖ = 1 :=
    fin2_all (by simp [groundSatake2B]) (by simp [groundSatake2B])
  have heval2 : localEulerFactor 2 groundSatake2A groundSatake2B 2 = 256 / 289 := by
    rw [localEulerFactor, localPrimeScale_at_two.1, (eval_ground_polys (1 / 4)).1]
    norm_num
  have heval3 : localEulerFactor 2 groundSatake2A groundSatake2B 3 = 6561 / 6724 := by
    rw [localEulerFactor, localPrimeScale_at_two.2, (eval_ground_polys (1 / 9)).1]
    norm_num
  have hsum2 := (hasSum_localWhittaker_tempered (by decide : 2 ≤ 2) (fun i ↦ (hnormA i).le) (fun j
    ↦ (hnormB j).le) (by norm_num : (0 : ℝ) < (2 : ℂ).re)).2.2
  rw [heval2] at hsum2
  exact ⟨hnormA, hnormB, hsum2, heval3⟩
/-- Closed rank `(3, 2)` local Euler factor evaluations and Whittaker `HasSum` at `s = 2`. -/
theorem groundRank32_euler_evaluations : (∀ i : Fin 3, ‖groundSatake3A i‖ = 1) ∧ localEulerFactor 2
    groundSatake3A groundSatake2A 2 = 4096 / 3375 ∧ HasSum (localWhittakerMultiTerm 2
    groundSatake3A groundSatake2A 2) (4096 / 3375) ∧ localEulerFactor 2 groundSatake3A
    groundSatake2B 3 = 531441 / 551368 := by
  have hnorm3 : ∀ i : Fin 3, ‖groundSatake3A i‖ = 1 :=
    fin3_all (by simp [groundSatake3A]) (by simp [groundSatake3A]) (by simp [groundSatake3A])
  have hpoly2 : localReciprocalPoly groundSatake3A groundSatake2A (1 / 4) = 3375 / 4096 := by
    unfold localReciprocalPoly
    simp [Fin.prod_univ_three, Fin.prod_univ_two, groundSatake3A, groundSatake2A]
    norm_num
  have heval2 : localEulerFactor 2 groundSatake3A groundSatake2A 2 = 4096 / 3375 := by
    rw [localEulerFactor, localPrimeScale_at_two.1, hpoly2]
    norm_num
  have heval3 : localEulerFactor 2 groundSatake3A groundSatake2B 3 = 531441 / 551368 := by
    rw [localEulerFactor, localPrimeScale_at_two.2, (eval_ground_polys (1 / 9)).2]
    norm_num
  have hsum2 := (hasSum_localWhittaker_tempered (by decide : 2 ≤ 2) (fun i ↦ (hnorm3 i).le) (fun j
    ↦ (groundRank22_euler_evaluations.1 j).le) (by norm_num : (0 : ℝ) < (2 : ℂ).re)).2.2
  rw [heval2] at hsum2
  exact ⟨hnorm3, heval2, hsum2, heval3⟩
/-- Positive determinant, trace, and conjugation evaluation for `nonMirabolicGL3` and
`nonMirabolicLeviGL3` in `GL_3(ℚ)`. -/
theorem nonMirabolicGL3_positive_invariants : (Units.val nonMirabolicGL3).det = 1 ∧ Matrix.trace
    (Units.val nonMirabolicGL3) = 3 ∧ IsMirabolic (Units.val nonMirabolicLeviGL3) ∧ superdiagTrace
    (nonMirabolicLeviGL3 * mirabolicUnip ![1, 0] * nonMirabolicLeviGL3⁻¹).val = 1 := by
  refine ⟨?_, ?_, (isMirabolic_mirabolicBlock_levi_unip _ 0).2.1, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [nonMirabolicGL3]
  · simp [Matrix.trace, Fin.sum_univ_three, nonMirabolicGL3]
    norm_num
  · rw [nonMirabolicLeviGL3, (mirabolicLevi_conj_mirabolicUnip _ ![1, 0]).2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip (m := 1) _).2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last]
/-- Norm and strict-half-plane `1 < s.re` Whittaker `HasSum` for `compEdgeSatake` (`2 ≤ q_v`). -/
theorem compEdgeSatake_norm_and_strict_hasSum {m n q_v : ℕ} {s : ℂ} (hq : 2 ≤ q_v) (hs : 1 < s.re)
    : ‖compEdgeSatake m q_v 0‖ = Real.sqrt (q_v : ℝ) ∧ (∀ i : Fin (m + 1), ‖compEdgeSatake m q_v i‖
    ≤ Real.sqrt (q_v : ℝ)) ∧ HasSum (localWhittakerMultiTerm s (compEdgeSatake m q_v)
    (compEdgeSatake n q_v) q_v) (localEulerFactor s (compEdgeSatake m q_v) (compEdgeSatake n q_v)
    q_v) := by
  have hq2 : (2 : ℝ) ≤ (q_v : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q_v : ℝ) := by linarith
  have h0 : ‖compEdgeSatake m q_v 0‖ = Real.sqrt (q_v : ℝ) := by
    simp [compEdgeSatake, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hle : ∀ {d : ℕ} (i : Fin (d + 1)), ‖compEdgeSatake d q_v i‖ ≤ Real.sqrt (q_v : ℝ) := by
    intro d i
    by_cases hi : i = 0
    · subst hi
      simp [compEdgeSatake, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp [compEdgeSatake, Pi.single_eq_of_ne hi, Real.sqrt_nonneg]
  refine ⟨h0, hle, (hasSum_localWhittakerMultiTerm hq (fun i j ↦ ?_)).2.2⟩
  have hprod_le : ‖compEdgeSatake m q_v i‖ * ‖compEdgeSatake n q_v j‖ ≤ (q_v : ℝ) := by
    nlinarith [hle i, hle j, norm_nonneg (compEdgeSatake m q_v i),
      norm_nonneg (compEdgeSatake n q_v j), Real.mul_self_sqrt hq_pos.le]
  have hscale_lt : ‖localPrimeScale q_v s‖ < (q_v : ℝ)⁻¹ := by
    rw [(localPrimeScale_norm_and_add hq s 0).1, ← Real.rpow_neg_one (q_v : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (neg_lt_neg hs)
  rw [norm_mul, norm_mul]
  nlinarith [norm_nonneg (localPrimeScale q_v s), mul_inv_cancel₀ hq_pos.ne']
/-- **Sharpness Theorem I (Non-Mirabolic Bottom Row on `GL_3(ℚ)`)**: `nonMirabolicGL3` fails
`IsMirabolic` and breaks `N_3(ℚ)` normalization, while `nonMirabolicLeviGL3` fails `IsMirabolic` on
its Levi block and breaks `superdiagTrace` stabilizer invariance on `U_3(ℚ)`. -/
theorem sharpness_nonMirabolic_stabilizer_gl3 : ¬ IsMirabolic nonMirabolicGL3.val ∧ ¬
    IsUpperUnipotent (nonMirabolicGL3 * mirabolicUnip ![0, 1] * nonMirabolicGL3⁻¹).val ∧ ¬
    IsMirabolic (mirabolicTopLeft nonMirabolicLeviGL3.val) ∧ superdiagTrace (nonMirabolicLeviGL3 *
    mirabolicUnip ![1, 0] * nonMirabolicLeviGL3⁻¹).val ≠ superdiagTrace (mirabolicUnip (![1, 0] :
    Fin 2 → ℚ)).val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have h1 := hm 1
    simp [nonMirabolicGL3, Fin.last] at h1
  · intro hu
    have hdiag1 := hu.1 1
    have hval : (nonMirabolicGL3 * mirabolicUnip ![0, 1] * nonMirabolicGL3⁻¹).val 1 1 = 0 := by
      have hinv : (nonMirabolicGL3⁻¹).val = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, -1, 1]] := rfl
      have hm11 : mirabolicBlockMat (1 : Matrix (Fin 2) (Fin 2) ℚ) ![0, 1] 1 1 = 1 :=
        mirabolicBlockMat_castSucc_castSucc 1 ![0, 1] 1 1
      have hm12 : mirabolicBlockMat (1 : Matrix (Fin 2) (Fin 2) ℚ) ![0, 1] 1 2 = 1 :=
        mirabolicBlockMat_castSucc_last 1 ![0, 1] 1
      rw [Units.val_mul, Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, nonMirabolicGL3, mirabolicUnip,
        mirabolicBlock_val, Units.val_one]
      norm_num [hm11, hm12]
    linarith
  · intro hm
    have h0 := hm 0
    simp [nonMirabolicLeviGL3, mirabolicLevi, Fin.last] at h0
  · rw [nonMirabolicGL3_positive_invariants.2.2.2,
      (isUpperUnipotent_and_superdiagTrace_mirabolicUnip (m := 1) (![1, 0] : Fin 2 → ℚ)).2]
    norm_num [Fin.last]
/-- **Sharpness Theorem II (Boundary Divergence at `α_i β_j z = 1` and `s = 0`)**: at `s = 0` for
trivial Satake parameters (`2 ≤ q_v`), the geometric series, `localReciprocalPoly`, and
`localWhittakerMultiTerm` fail convergence/nonvanishing. -/
theorem sharpness_boundary_not_summable_at_one {m n q_v : ℕ} (hq : 2 ≤ q_v) : ¬ Summable (fun k : ℕ
    ↦ ((1 : ℂ)) ^ k) ∧ localReciprocalPoly (fun _ : Fin (m + 1) ↦ (1 : ℂ)) (fun _ : Fin (n + 1) ↦
    (1 : ℂ)) (localPrimeScale q_v 0) = 0 ∧ ¬ Summable (localWhittakerMultiTerm 0 (fun _ : Fin (m +
    1) ↦ (1 : ℂ)) (fun _ : Fin (n + 1) ↦ (1 : ℂ)) q_v) := by
  have hnot1 : ¬ Summable (fun _ : ℕ ↦ (1 : ℂ)) := fun hs ↦ one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds (x := (1 : ℂ))) hs.tendsto_atTop_zero)
  have hscale0 : localPrimeScale q_v 0 = 1 := (localPrimeScale_norm_and_add hq 0 0).2.1
  refine ⟨by simpa using hnot1, ?_, ?_⟩
  · rw [localReciprocalPoly, hscale0]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1)))
      (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by norm_num))
  · refine not_summable_of_corner_one (fun r ↦ ?_)
    simp [localWhittakerMultiTerm, cauchyMultiTerm, hscale0]
/-- **Sharpness Theorem III (Jacquet-Shalika Unitary-Bound Edge Pole at `s = 1`)**:
`compEdgeSatake` vanishes in `localReciprocalPoly` and diverges right on `s = 1` (`2 ≤ q_v`). -/
theorem sharpness_jacquet_shalika_edge_pole_at_one {m n q_v : ℕ} (hq : 2 ≤ q_v) : 1 -
    compEdgeSatake m q_v 0 * compEdgeSatake n q_v 0 * localPrimeScale q_v 1 = 0 ∧
    localReciprocalPoly (compEdgeSatake m q_v) (compEdgeSatake n q_v) (localPrimeScale q_v 1) = 0 ∧
    ¬ Summable (localWhittakerMultiTerm 1 (compEdgeSatake m q_v) (compEdgeSatake n q_v) q_v) := by
  have hq2 : (2 : ℝ) ≤ (q_v : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q_v : ℝ) := by linarith
  have hq_ne : (q_v : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hprod1 : compEdgeSatake m q_v 0 * compEdgeSatake n q_v 0 * localPrimeScale q_v 1 = 1 := by
    unfold compEdgeSatake localPrimeScale
    rw [Pi.single_eq_same, Pi.single_eq_same, Complex.cpow_neg, Complex.cpow_one]
    have hsq : (Real.sqrt (q_v : ℝ) : ℂ) * (Real.sqrt (q_v : ℝ) : ℂ) = (q_v : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hq_pos.le
    rw [hsq]
    exact mul_inv_cancel₀ hq_ne
  have hfactor0 : 1 - compEdgeSatake m q_v 0 * compEdgeSatake n q_v 0 * localPrimeScale q_v 1 = 0
    := by rw [hprod1, sub_self]
  refine ⟨hfactor0, Finset.prod_eq_zero (Finset.mem_univ 0)
    (Finset.prod_eq_zero (Finset.mem_univ 0) hfactor0), not_summable_of_corner_one (fun r ↦ ?_)⟩
  simp only [localWhittakerMultiTerm, cauchyMultiTerm]
  rw [Finset.prod_eq_single ((0 : Fin (m + 1)), (0 : Fin (n + 1)))]
  · simp [hprod1]
  · exact fun p _ hp ↦ by simp [hp]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
/-- **Sharpness Theorem IV (Non-Cuspidal Orbit Obstruction in Mirabolic Unfolding)**: when a
non-generic coset orbit fails cuspidality vanishing, `globalRankinPairing` against `cosetOrbitSum`
strictly diverges from the open Whittaker orbit integral. -/
theorem sharpness_noncuspidal_orbit_obstruction : ∃ (φ : Bool → ℂ) (f : Bool → Bool → ℂ), (∀ c ∈
    (Finset.univ : Finset Bool), Integrable (fun x ↦ φ x * f c x) (Measure.dirac true)) ∧ (∫ x :
    Bool, φ x * f false x ∂(Measure.dirac true)) ≠ 0 ∧ globalRankinPairing φ (cosetOrbitSum
    Finset.univ f) (Measure.dirac true) ≠ globalRankinPairing φ (f true) (Measure.dirac true) := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ integrable_dirac (by simp), ?_, ?_⟩
  · rw [integral_dirac]
    norm_num
  · unfold globalRankinPairing cosetOrbitSum
    rw [integral_dirac, integral_dirac]
    simp

end NumberTheory.LFunctions.MirabolicUnfoldGln
