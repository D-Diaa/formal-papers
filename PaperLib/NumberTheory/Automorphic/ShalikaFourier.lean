module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generic Unipotent Whittaker Characters and Mirabolic Fourier Unfolding

Algebraic and finite-field analytic foundations of generic unipotent Shalika–Whittaker characters
and mirabolic Piatetski-Shapiro–Shalika unfolding in `namespace Automorphic.ShalikaFourier`:
superdiagonal additivity on unit upper-triangular `(n + 1) × (n + 1)` matrices, exact diagonal
torus orbit classification of generic simple-root weights, complex unit-norm generic Whittaker
homomorphisms, finite-field character orthogonality, Fourier inversion, and additive Plancherel
identities, mirabolic Kirillov–Whittaker unfolding and weighted Rankin–Selberg identities on
`GL_2(Fq)`, and concrete ground models and hypothesis-sharpness counterexamples over `ℤ`, `ZMod 3`,
and `ZMod 5`.

## Main declarations

- `Automorphic.ShalikaFourier.IsUnitUpperTriangular`, `Automorphic.ShalikaFourier.elemUnip`,
  `Automorphic.ShalikaFourier.superdiagSum`, `Automorphic.ShalikaFourier.weightedSuperdiag`,
  `Automorphic.ShalikaFourier.diagConj`, `Automorphic.ShalikaFourier.genericWhittakerChar`
- `Automorphic.ShalikaFourier.mul_castSucc_succ_of_isUnitUpperTriangular`,
  `Automorphic.ShalikaFourier.superdiagSum_mul_of_isUnitUpperTriangular`,
  `Automorphic.ShalikaFourier.exists_diagConj_superdiagSum_eq_weightedSuperdiag_iff`,
  `Automorphic.ShalikaFourier.genericWhittakerChar_mul`,
  `Automorphic.ShalikaFourier.norm_genericWhittakerChar_eq_one`
- `Automorphic.ShalikaFourier.sum_addChar_mul_eq_ite`,
  `Automorphic.ShalikaFourier.fourier_inversion_addChar`,
  `Automorphic.ShalikaFourier.plancherel_addChar`
- `Automorphic.ShalikaFourier.unipShear2`, `Automorphic.ShalikaFourier.diagLift2`,
  `Automorphic.ShalikaFourier.IsUnipotentCuspidal2`,
  `Automorphic.ShalikaFourier.IsMirabolicTorusInvariant2`,
  `Automorphic.ShalikaFourier.IsWhittakerFunction2`,
  `Automorphic.ShalikaFourier.whittakerCoeff2`, `Automorphic.ShalikaFourier.mirabolicLift2`,
  `Automorphic.ShalikaFourier.mirabolicPoincare2`
- `Automorphic.ShalikaFourier.whittakerCoeff2_unipShear2_mul`,
  `Automorphic.ShalikaFourier.kirillov_fourier_expansion2`,
  `Automorphic.ShalikaFourier.piatetskiShapiro_shalika_unfolding2`,
  `Automorphic.ShalikaFourier.mirabolic_parseval2`,
  `Automorphic.ShalikaFourier.mirabolic_rankinSelberg_whittaker2`,
  `Automorphic.ShalikaFourier.mirabolic_rankinSelberg_weighted_sum2`
- `Automorphic.ShalikaFourier.heisenbergMat3`, `Automorphic.ShalikaFourier.stdWhittakerAtom2`,
  `Automorphic.ShalikaFourier.stdMirabolicWave2`, `Automorphic.ShalikaFourier.weylMirabolicWave2`,
  `Automorphic.ShalikaFourier.not_isUnipotentCuspidal2_const_one`,
  `Automorphic.ShalikaFourier.exists_isUnipotentCuspidal2_ne_sum_whittakerCoeff2_zmod3`

## References

- J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) 100 (1974),
  171–193.
- I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  $L$-Functions*, Proc. Sympos. Pure Math. 33, Part 1, Amer. Math. Soc. (1979), 209–212.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, §3.
- D. Bump, *Automorphic Forms and Representations*, Cambridge Stud. Adv. Math. 55 (1997), §3.5.
-/

@[expose] public section

open Matrix Finset

namespace Automorphic.ShalikaFourier

/-! ### 1. Superdiagonal unipotent characters and diagonal torus orbits in rank `n + 1` -/

section SuperdiagonalSemiring
variable {R : Type*} [Semiring R]

/-- A matrix `U : Matrix (Fin (n + 1)) (Fin (n + 1)) R` is *unit upper-triangular* if every
diagonal entry equals `1` and every entry strictly below the diagonal vanishes. -/
def IsUnitUpperTriangular (n : ℕ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  (∀ i : Fin (n + 1), U i i = 1) ∧ ∀ i j : Fin (n + 1), j < i → U i j = 0

@[scoped simp] theorem isUnitUpperTriangular_iff {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsUnitUpperTriangular n U ↔
      (∀ i : Fin (n + 1), U i i = 1) ∧ ∀ i j : Fin (n + 1), j < i → U i j = 0 := Iff.rfl

/-- Every unit upper-triangular matrix is upper-triangular (`Matrix.IsUpperTriangular`). -/
theorem IsUnitUpperTriangular.isUpperTriangular {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) : U.IsUpperTriangular := fun i j hij ↦ hU.2 i j hij

/-- The `(n + 1) × (n + 1)` identity matrix is unit upper-triangular. -/
theorem isUnitUpperTriangular_one (n : ℕ) :
    IsUnitUpperTriangular n (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hij ↦ Matrix.one_apply_ne' (ne_of_lt hij)⟩

/-- Unit upper-triangular matrices are closed under matrix multiplication. -/
theorem IsUnitUpperTriangular.mul {n : ℕ} {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (hV : IsUnitUpperTriangular n V) :
    IsUnitUpperTriangular n (U * V) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hU.1 i, hV.1 i, one_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hU.2 i k hlt, zero_mul]
      · rw [hV.2 k i hgt, mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hik
    · rw [hU.2 i k hki, zero_mul]
    · rw [hV.2 k j (lt_of_lt_of_le hij hik), mul_zero]

/-- Unit upper-triangular matrices are closed under natural-number powers. -/
theorem IsUnitUpperTriangular.pow {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (k : ℕ) : IsUnitUpperTriangular n (U ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isUnitUpperTriangular_one n
  | succ m ih => simpa only [pow_succ] using ih.mul hU

/-- Elementary superdiagonal unipotent matrix `I_{n+1} + t E_{i, i+1}` for `i : Fin n`, `t : R`. -/
def elemUnip {n : ℕ} (i : Fin n) (t : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 + Matrix.single i.castSucc i.succ t

/-- Matrix decomposition `elemUnip i t = 1 + Matrix.single i.castSucc i.succ t`. -/
theorem elemUnip_def {n : ℕ} (i : Fin n) (t : R) :
    elemUnip i t = 1 + Matrix.single i.castSucc i.succ t := rfl

@[scoped simp] theorem elemUnip_apply {n : ℕ} (i : Fin n) (t : R) (r c : Fin (n + 1)) :
    elemUnip i t r c =
      (if r = c then (1 : R) else 0) +
        if i.castSucc = r ∧ i.succ = c then t else 0 := by
  rw [elemUnip, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]

/-- Every elementary superdiagonal matrix `elemUnip i t` is unit upper-triangular. -/
theorem isUnitUpperTriangular_elemUnip {n : ℕ} (i : Fin n) (t : R) :
    IsUnitUpperTriangular n (elemUnip i t) := by
  refine ⟨fun r ↦ ?_, fun r c hrc ↦ ?_⟩
  · rw [elemUnip_apply]
    have hnot : ¬ (i.castSucc = r ∧ i.succ = r) := fun ⟨hr1, hr2⟩ ↦ by
      have hv1 : i.1 = (r : ℕ) := congrArg Fin.val hr1
      have hv2 : i.1 + 1 = (r : ℕ) := congrArg Fin.val hr2
      omega
    simp [hnot]
  · rw [elemUnip_apply]
    have hnot : ¬ (i.castSucc = r ∧ i.succ = c) := fun ⟨hr1, hc1⟩ ↦ by
      have hlt : (c : ℕ) < (r : ℕ) := hrc
      have hr_val : i.1 = (r : ℕ) := congrArg Fin.val hr1
      have hc_val : i.1 + 1 = (c : ℕ) := congrArg Fin.val hc1
      omega
    simp [ne_of_gt hrc, hnot]

/-- Superdiagonal entry of `elemUnip i t` at index `j : Fin n`. -/
theorem elemUnip_castSucc_succ {n : ℕ} (i j : Fin n) (t : R) :
    elemUnip i t j.castSucc j.succ = if j = i then t else 0 := by
  rw [elemUnip_apply]
  have hne : j.castSucc ≠ j.succ := fun h ↦ by
    have hv : (j : ℕ) = (j : ℕ) + 1 := congrArg Fin.val h
    omega
  by_cases hji : j = i
  · subst hji
    simp [hne]
  · have hij : i.castSucc ≠ j.castSucc := fun h ↦ hji (Fin.castSucc_injective n h.symm)
    simp [hne, hji, hij]

/-- Fundamental entrywise superdiagonal additivity: if `U` and `V` are unit upper-triangular
`(n + 1) × (n + 1)` matrices, then `(U * V)_{i, i+1} = U_{i, i+1} + V_{i, i+1}` for all `i`. -/
theorem mul_castSucc_succ_of_isUnitUpperTriangular {n : ℕ}
    {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (hV : IsUnitUpperTriangular n V) (i : Fin n) :
    (U * V) i.castSucc i.succ = U i.castSucc i.succ + V i.castSucc i.succ := by
  rw [Matrix.mul_apply]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (n + 1))))]
  · rw [Finset.sum_pair hne, hU.1 i.castSucc, one_mul, hV.1 i.succ, mul_one, add_comm]
  · intro k _ hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases lt_or_gt_of_ne hk.1 with hlt | hgt
    · rw [hU.2 i.castSucc k hlt, zero_mul]
    · have hgt' : i.succ < k := by
        change (i : ℕ) + 1 < (k : ℕ)
        have hlt_val : (i : ℕ) < (k : ℕ) := hgt
        have hne_val : (k : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hk.2 (Fin.ext hv)
        omega
      rw [hV.2 k i.succ hgt', mul_zero]

/-- The superdiagonal trace `∑ i : Fin n, M_{i, i+1}` of an `(n + 1) × (n + 1)` matrix. -/
def superdiagSum (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  ∑ i : Fin n, M i.castSucc i.succ

/-- Explicit sum formula for `superdiagSum`. -/
theorem superdiagSum_def (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    superdiagSum n M = ∑ i : Fin n, M i.castSucc i.succ := rfl

@[scoped simp] theorem superdiagSum_zero (n : ℕ) :
    superdiagSum n (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by simp [superdiagSum]

@[scoped simp] theorem superdiagSum_one (n : ℕ) :
    superdiagSum n (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  rw [superdiagSum]
  refine Finset.sum_eq_zero fun i _ ↦ Matrix.one_apply_ne fun h ↦ ?_
  have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
  omega

@[scoped simp] theorem superdiagSum_add (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    superdiagSum n (A + B) = superdiagSum n A + superdiagSum n B := by
  simp [superdiagSum, Finset.sum_add_distrib]

@[scoped simp] theorem superdiagSum_elemUnip {n : ℕ} (i : Fin n) (t : R) :
    superdiagSum n (elemUnip i t) = t := by
  rw [superdiagSum]
  simp only [elemUnip_castSucc_succ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Fundamental Superdiagonal Additivity Theorem: `superdiagSum n` is additive under multiplication
of unit upper-triangular matrices. -/
theorem superdiagSum_mul_of_isUnitUpperTriangular {n : ℕ}
    {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (hV : IsUnitUpperTriangular n V) :
    superdiagSum n (U * V) = superdiagSum n U + superdiagSum n V := by
  rw [superdiagSum, superdiagSum, superdiagSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ mul_castSucc_succ_of_isUnitUpperTriangular hU hV i

/-- The `c`-weighted superdiagonal functional `∑ i : Fin n, c_i * M_{i, i+1}`. -/
def weightedSuperdiag {n : ℕ} (c : Fin n → R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  ∑ i : Fin n, c i * M i.castSucc i.succ

@[scoped simp] theorem weightedSuperdiag_zero {n : ℕ} (c : Fin n → R) :
    weightedSuperdiag c (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  simp [weightedSuperdiag]

@[scoped simp] theorem weightedSuperdiag_one {n : ℕ} (c : Fin n → R) :
    weightedSuperdiag c (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  rw [weightedSuperdiag]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc i.succ = 0 :=
    Matrix.one_apply_ne fun h ↦ by
      have hv : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
      omega
  rw [h0, mul_zero]

@[scoped simp] theorem weightedSuperdiag_const_one {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    weightedSuperdiag (fun _ : Fin n ↦ (1 : R)) M = superdiagSum n M := by
  simp [weightedSuperdiag, superdiagSum]

@[scoped simp] theorem weightedSuperdiag_elemUnip {n : ℕ} (c : Fin n → R) (i : Fin n) (t : R) :
    weightedSuperdiag c (elemUnip i t) = c i * t := by
  rw [weightedSuperdiag]
  simp only [elemUnip_castSucc_succ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Additivity of `weightedSuperdiag c` under multiplication of unit upper-triangular matrices. -/
theorem weightedSuperdiag_mul_of_isUnitUpperTriangular {n : ℕ} (c : Fin n → R)
    {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (hV : IsUnitUpperTriangular n V) :
    weightedSuperdiag c (U * V) = weightedSuperdiag c U + weightedSuperdiag c V := by
  rw [weightedSuperdiag, weightedSuperdiag, weightedSuperdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_castSucc_succ_of_isUnitUpperTriangular hU hV i, mul_add]

end SuperdiagonalSemiring

section SuperdiagonalCommRing
variable {R : Type*} [CommRing R]

/-- Over a commutative ring, every unit upper-triangular matrix has determinant `1`. -/
theorem IsUnitUpperTriangular.det_eq_one {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) : U.det = 1 := by
  rw [det_of_isUpperTriangular hU.isUpperTriangular]
  exact Finset.prod_eq_one fun i _ ↦ hU.1 i

/-- Over a commutative ring, the nonsingular inverse `U⁻¹` of a unit upper-triangular matrix is
again unit upper-triangular. -/
theorem IsUnitUpperTriangular.nonsing_inv {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) : IsUnitUpperTriangular n U⁻¹ := by
  classical
  have hdet : IsUnit U.det := hU.det_eq_one ▸ isUnit_one
  let invDet : Invertible U.det := hdet.invertible
  let invMat : Invertible U := Matrix.invertibleOfDetInvertible U
  have htri : U⁻¹.IsUpperTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular hU.isUpperTriangular
  refine ⟨fun i ↦ ?_, fun i j hij ↦ htri hij⟩
  have hmul : (U * U⁻¹) i i = 1 := by rw [Matrix.mul_nonsing_inv U hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
  · rwa [hU.1 i, one_mul] at hmul
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hU.2 i k hlt, zero_mul]
    · rw [htri hgt, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Inversion negates the superdiagonal sum of any unit upper-triangular matrix. -/
theorem superdiagSum_inv_of_isUnitUpperTriangular {n : ℕ}
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hU : IsUnitUpperTriangular n U) :
    superdiagSum n U⁻¹ = -superdiagSum n U := by
  have hdet : IsUnit U.det := hU.det_eq_one ▸ isUnit_one
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← superdiagSum_mul_of_isUnitUpperTriangular hU hU.nonsing_inv,
    Matrix.mul_nonsing_inv U hdet, superdiagSum_one]

/-- Diagonal torus conjugation `diag(d) * M * diag(d⁻¹)` on `(n + 1) × (n + 1)` matrices. -/
def diagConj {n : ℕ} (d : Fin (n + 1) → Rˣ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal (fun i ↦ (d i).val) * M * Matrix.diagonal (fun i ↦ ((d i)⁻¹).val)

@[scoped simp] theorem diagConj_apply {n : ℕ} (d : Fin (n + 1) → Rˣ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    diagConj d M i j = (d i).val * M i j * ((d j)⁻¹).val := by
  rw [diagConj, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `diagConj d M` agrees with `diag(d) * M * diag(d)⁻¹` using matrix nonsingular inversion. -/
theorem diagConj_eq_mul_nonsing_inv {n : ℕ} (d : Fin (n + 1) → Rˣ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    diagConj d M =
      Matrix.diagonal (fun i ↦ (d i).val) * M * (Matrix.diagonal (fun i ↦ (d i).val))⁻¹ := by
  have hmul :
      Matrix.diagonal (fun i ↦ (d i).val) * Matrix.diagonal (fun i ↦ ((d i)⁻¹).val) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (n + 1)) (α := R) with i
    exact Units.mul_inv (d i)
  have hdet : IsUnit (Matrix.diagonal (fun i ↦ (d i).val)).det := by
    rw [det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ (d i).isUnit
  have hinv :
      (Matrix.diagonal (fun i ↦ (d i).val))⁻¹ = Matrix.diagonal (fun i ↦ ((d i)⁻¹).val) := by
    rw [← Matrix.mul_one (Matrix.diagonal (fun i ↦ (d i).val))⁻¹, ← hmul,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [diagConj, hinv]

/-- Diagonal torus conjugation preserves unit upper-triangularity. -/
theorem IsUnitUpperTriangular.diagConj {n : ℕ} {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (d : Fin (n + 1) → Rˣ) :
    IsUnitUpperTriangular n (Automorphic.ShalikaFourier.diagConj d U) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [diagConj_apply, hU.1 i, mul_one]
    exact Units.mul_inv (d i)
  · rw [diagConj_apply, hU.2 i j hij, mul_zero, zero_mul]

/-- Diagonal torus conjugation scales the `(i, i + 1)` superdiagonal entry by `d_i * d_{i+1}⁻¹`. -/
theorem diagConj_castSucc_succ {n : ℕ} (d : Fin (n + 1) → Rˣ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) :
    diagConj d M i.castSucc i.succ =
      ((d i.castSucc).val * ((d i.succ)⁻¹).val) * M i.castSucc i.succ := by
  rw [diagConj_apply]
  ring

/-- Conjugating `M` by `diag(d)` pulls `superdiagSum n` back to `weightedSuperdiag`. -/
theorem superdiagSum_diagConj {n : ℕ} (d : Fin (n + 1) → Rˣ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    superdiagSum n (diagConj d M) =
      weightedSuperdiag (fun i : Fin n ↦ (d i.castSucc).val * ((d i.succ)⁻¹).val) M := by
  rw [superdiagSum, weightedSuperdiag]
  exact Finset.sum_congr rfl fun i _ ↦ diagConj_castSucc_succ d M i

private def genericTorusPrefix {n : ℕ} (u : Fin n → Rˣ) : (k : ℕ) → k ≤ n → Rˣ
  | 0, _ => 1
  | k + 1, hk => genericTorusPrefix u k (Nat.le_of_succ_le hk) * (u ⟨k, hk⟩)⁻¹

private lemma genericTorusPrefix_ratio {n : ℕ} (u : Fin n → Rˣ) (i : Fin n) :
    genericTorusPrefix u i.1 (Nat.le_of_lt i.2) *
      (genericTorusPrefix u (i.1 + 1) i.2)⁻¹ = u i := by
  change genericTorusPrefix u i.1 (Nat.le_of_lt i.2) *
    (genericTorusPrefix u i.1 (Nat.le_of_lt i.2) * (u i)⁻¹)⁻¹ = u i
  rw [_root_.mul_inv_rev, inv_inv, mul_comm (u i), ← mul_assoc, mul_inv_cancel, one_mul]

/-- If every simple-root weight `c i` is a unit, there exists a diagonal torus element `d` such
that `superdiagSum n (diagConj d M) = weightedSuperdiag c M` for all matrices `M`. -/
theorem exists_diagConj_superdiagSum_eq_weightedSuperdiag {n : ℕ} {c : Fin n → R}
    (hc : ∀ i : Fin n, IsUnit (c i)) :
    ∃ d : Fin (n + 1) → Rˣ,
      (∀ i : Fin n, (d i.castSucc).val * ((d i.succ)⁻¹).val = c i) ∧
        ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
          superdiagSum n (diagConj d M) = weightedSuperdiag c M := by
  let u : Fin n → Rˣ := fun i ↦ (hc i).unit
  let d : Fin (n + 1) → Rˣ := fun k ↦ genericTorusPrefix u k.1 (Nat.le_of_lt_succ k.2)
  have hratio : ∀ i : Fin n, (d i.castSucc).val * ((d i.succ)⁻¹).val = c i := fun i ↦
    (congrArg Units.val (genericTorusPrefix_ratio u i)).trans (hc i).unit_spec
  refine ⟨d, hratio, fun M ↦ ?_⟩
  rw [superdiagSum_diagConj, weightedSuperdiag, weightedSuperdiag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hratio i]

/-- Exact classification of the diagonal-torus orbit of `superdiagSum n`: `weightedSuperdiag c`
lies in the `diagConj`-orbit of `superdiagSum n` on unit upper-triangular matrices if and only if
every coefficient `c i` is a unit in `R`. -/
theorem exists_diagConj_superdiagSum_eq_weightedSuperdiag_iff {n : ℕ} (c : Fin n → R) :
    (∃ d : Fin (n + 1) → Rˣ,
      ∀ U : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
        IsUnitUpperTriangular n U → superdiagSum n (diagConj d U) = weightedSuperdiag c U) ↔
      ∀ i : Fin n, IsUnit (c i) := by
  constructor
  · rintro ⟨d, hd⟩ i
    have hE := hd (elemUnip i 1) (isUnitUpperTriangular_elemUnip i 1)
    rw [superdiagSum_diagConj, weightedSuperdiag_elemUnip, weightedSuperdiag_elemUnip,
      mul_one, mul_one] at hE
    exact hE ▸ (d i.castSucc * (d i.succ)⁻¹).isUnit
  · intro hc
    obtain ⟨d, _, hd⟩ := exists_diagConj_superdiagSum_eq_weightedSuperdiag hc
    exact ⟨d, fun U _ ↦ hd U⟩

end SuperdiagonalCommRing

section GenericWhittakerChar

private lemma norm_addChar_apply_eq_one {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (x : A) : ‖ψ x‖ = 1 := by
  have hpow : (ψ x) ^ Nat.card (Multiplicative A) = 1 := by
    have hm : (Multiplicative.ofAdd x) ^ Nat.card (Multiplicative A) = 1 := pow_card_eq_one'
    have hmap := congrArg ψ.toMonoidHom hm
    rwa [map_pow, map_one] at hmap
  exact Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'

private lemma star_addChar_apply_eq_neg {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (x : A) : starRingEnd ℂ (ψ x) = ψ (-x) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (norm_addChar_apply_eq_one ψ x)).symm

private lemma mul_star_addChar_apply {A : Type*} [AddGroup A] [Finite A]
    (ψ : AddChar A ℂ) (x : A) : ψ x * starRingEnd ℂ (ψ x) = 1 := by
  rw [star_addChar_apply_eq_neg, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

/-- The standard generic Shalika–Whittaker character `U ↦ ψ (superdiagSum n U)` attached to an
additive character `ψ : AddChar R ℂ`. -/
def genericWhittakerChar {R : Type*} [Semiring R] (n : ℕ) (ψ : AddChar R ℂ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : ℂ :=
  ψ (superdiagSum n U)

/-- Evaluation of `genericWhittakerChar` via `superdiagSum`. -/
theorem genericWhittakerChar_apply {R : Type*} [Semiring R] (n : ℕ) (ψ : AddChar R ℂ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    genericWhittakerChar n ψ U = ψ (superdiagSum n U) := rfl

@[scoped simp] theorem genericWhittakerChar_one {R : Type*} [Semiring R] (n : ℕ)
    (ψ : AddChar R ℂ) : genericWhittakerChar n ψ 1 = 1 := by
  rw [genericWhittakerChar, superdiagSum_one, AddChar.map_zero_eq_one]

/-- Multiplicative homomorphism law of `genericWhittakerChar n ψ` on unit upper-triangular
matrices. -/
theorem genericWhittakerChar_mul {R : Type*} [Semiring R] (n : ℕ) (ψ : AddChar R ℂ)
    {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hU : IsUnitUpperTriangular n U) (hV : IsUnitUpperTriangular n V) :
    genericWhittakerChar n ψ (U * V) =
      genericWhittakerChar n ψ U * genericWhittakerChar n ψ V := by
  rw [genericWhittakerChar, superdiagSum_mul_of_isUnitUpperTriangular hU hV,
    AddChar.map_add_eq_mul]
  rfl

/-- Over any finite ring `R`, `genericWhittakerChar n ψ U` has complex norm `1`. -/
theorem norm_genericWhittakerChar_eq_one {R : Type*} [Ring R] [Finite R] (n : ℕ)
    (ψ : AddChar R ℂ) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ‖genericWhittakerChar n ψ U‖ = 1 :=
  norm_addChar_apply_eq_one ψ (superdiagSum n U)

end GenericWhittakerChar

/-! ### 2. Finite-field character orthogonality, Fourier inversion, and Plancherel -/

section FiniteFieldFourier

/-- Character orthogonality on a finite field: for any nontrivial additive character
`ψ : AddChar Fq ℂ` (`ψ ≠ 1`), `∑ x : Fq, ψ (a * x)` equals `Fintype.card Fq` at `a = 0` and `0`
otherwise. -/
theorem sum_addChar_mul_eq_ite {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) (a : Fq) :
    (∑ x : Fq, ψ (a * x)) = if a = 0 then (Fintype.card Fq : ℂ) else 0 := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hcomm : (∑ x : Fq, ψ (a * x)) = ∑ x : Fq, ψ (x * a) :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm a x ▸ rfl
  rw [hcomm, AddChar.sum_mulShift a hprim]
  split_ifs
  · simp
  · simp

/-- Dual character orthogonality over a finite field: summing `conj(ψ (a * x)) * ψ (a * b)` over
`a : Fq` isolates the diagonal `x = b` with weight `Fintype.card Fq`. -/
theorem sum_star_mul_addChar_eq_ite {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) (x b : Fq) :
    (∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * b)) =
      if x = b then (Fintype.card Fq : ℂ) else 0 := by
  have hrew :
      (∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * b)) = ∑ a : Fq, ψ ((b - x) * a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [star_addChar_apply_eq_neg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hrew, sum_addChar_mul_eq_ite hψ (b - x)]
  by_cases hxb : x = b
  · subst hxb
    simp
  · simp [hxb, sub_ne_zero.mpr (Ne.symm hxb)]

/-- Fourier inversion for functions `f : Fq → ℂ` with respect to any nontrivial additive character
`ψ : AddChar Fq ℂ`. -/
theorem fourier_inversion_addChar {Fq : Type*} [Field Fq] [Fintype Fq]
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) (f : Fq → ℂ) (b : Fq) :
    f b = (Fintype.card Fq : ℂ)⁻¹ *
      ∑ a : Fq, (∑ x : Fq, f x * starRingEnd ℂ (ψ (a * x))) * ψ (a * b) := by
  classical
  have hswap :
      (∑ a : Fq, (∑ x : Fq, f x * starRingEnd ℂ (ψ (a * x))) * ψ (a * b)) =
        ∑ x : Fq, f x * ∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * b) := by
    simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
    exact Finset.sum_comm
  have heval :
      (∑ x : Fq, f x * ∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * b)) =
        f b * (Fintype.card Fq : ℂ) := by
    rw [Finset.sum_eq_single b]
    · rw [sum_star_mul_addChar_eq_ite hψ b b]
      simp
    · intro x _ hxb
      rw [sum_star_mul_addChar_eq_ite hψ x b]
      simp [hxb]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  have hcard : (Fintype.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hswap, heval, mul_comm (f b), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Additive Plancherel identity on `Fq → ℂ` for any nontrivial additive character `ψ ≠ 1`. -/
theorem plancherel_addChar {Fq : Type*} [Field Fq] [Fintype Fq]
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) (f₁ f₂ : Fq → ℂ) :
    (∑ x : Fq, f₁ x * starRingEnd ℂ (f₂ x)) =
      (Fintype.card Fq : ℂ)⁻¹ *
        ∑ a : Fq, (∑ x : Fq, f₁ x * starRingEnd ℂ (ψ (a * x))) *
          starRingEnd ℂ (∑ y : Fq, f₂ y * starRingEnd ℂ (ψ (a * y))) := by
  classical
  have hstep1 :
      (∑ a : Fq, (∑ x : Fq, f₁ x * starRingEnd ℂ (ψ (a * x))) *
          starRingEnd ℂ (∑ y : Fq, f₂ y * starRingEnd ℂ (ψ (a * y)))) =
        ∑ a : Fq, ∑ x : Fq, ∑ y : Fq,
          f₁ x * starRingEnd ℂ (f₂ y) * (starRingEnd ℂ (ψ (a * x)) * ψ (a * y)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RingHom.map_mul (starRingEnd ℂ), RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hstep2 :
      (∑ a : Fq, ∑ x : Fq, ∑ y : Fq,
          f₁ x * starRingEnd ℂ (f₂ y) * (starRingEnd ℂ (ψ (a * x)) * ψ (a * y))) =
        ∑ x : Fq, ∑ y : Fq,
          f₁ x * starRingEnd ℂ (f₂ y) * ∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiag :
      (∑ x : Fq, ∑ y : Fq,
          f₁ x * starRingEnd ℂ (f₂ y) * ∑ a : Fq, starRingEnd ℂ (ψ (a * x)) * ψ (a * y)) =
        (Fintype.card Fq : ℂ) * ∑ x : Fq, f₁ x * starRingEnd ℂ (f₂ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · rw [sum_star_mul_addChar_eq_ite hψ x x]
      simp [mul_comm]
    · intro y _ hyx
      rw [sum_star_mul_addChar_eq_ite hψ x y]
      simp [Ne.symm hyx]
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  have hcard : (Fintype.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hstep1, hstep2, hdiag, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end FiniteFieldFourier

/-! ### 3. Mirabolic Fourier–Whittaker unfolding and Plancherel on `GL_2(Fq)` -/

section GL2MirabolicOperators
variable {R : Type*} [CommRing R]

/-- Upper unipotent shear matrix `n(x) = [1, x; 0, 1]` in `Matrix.GeneralLinearGroup (Fin 2) R`. -/
def unipShear2 (x : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

@[scoped simp] theorem coe_unipShear2 (x : R) :
    (unipShear2 x : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, x], ![0, 1]] := rfl

@[scoped simp] theorem unipShear2_zero : unipShear2 (0 : R) = 1 := by
  apply Units.ext
  rw [coe_unipShear2, Units.val_one, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two]

/-- Additive homomorphism law `n(x + y) = n(x) * n(y)` for `unipShear2`. -/
theorem unipShear2_add (x y : R) :
    unipShear2 (x + y) = unipShear2 x * unipShear2 y := by
  apply Units.ext
  rw [coe_unipShear2, Units.val_mul, coe_unipShear2, coe_unipShear2, ← Matrix.ext_iff,
    Fin.forall_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[scoped simp] theorem unipShear2_inv (x : R) : (unipShear2 x)⁻¹ = unipShear2 (-x) :=
  Units.ext rfl

/-- Every `unipShear2 x` is unit upper-triangular of rank `1 + 1 = 2`. -/
theorem isUnitUpperTriangular_unipShear2 (x : R) :
    IsUnitUpperTriangular 1 (unipShear2 x : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · revert i
    rw [Fin.forall_fin_two]
    simp [coe_unipShear2]
  · revert i j
    rw [Fin.forall_fin_two]
    simp [coe_unipShear2]

/-- Evaluating `genericWhittakerChar 1 ψ` on `unipShear2 x` recovers `ψ x`. -/
@[scoped simp] theorem genericWhittakerChar_unipShear2 (ψ : AddChar R ℂ) (x : R) :
    genericWhittakerChar 1 ψ (unipShear2 x : Matrix (Fin 2) (Fin 2) R) = ψ x := by
  rw [genericWhittakerChar, superdiagSum]
  simp [coe_unipShear2]

/-- Mirabolic diagonal torus lift `t(a) = [a, 0; 0, 1]` in
`Matrix.GeneralLinearGroup (Fin 2) R`. -/
def diagLift2 (a : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![a.val, 0], ![0, 1]]
  inv := Matrix.of ![![(a⁻¹).val, 0], ![0, 1]]
  val_inv := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

@[scoped simp] theorem coe_diagLift2 (a : Rˣ) :
    (diagLift2 a : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a.val, 0], ![0, 1]] := rfl

@[scoped simp] theorem diagLift2_one : diagLift2 (1 : Rˣ) = 1 := by
  apply Units.ext
  rw [coe_diagLift2, Units.val_one, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two]

/-- Multiplicative homomorphism law `t(a * b) = t(a) * t(b)`. -/
theorem diagLift2_mul (a b : Rˣ) :
    diagLift2 (a * b) = diagLift2 a * diagLift2 b := by
  apply Units.ext
  change (diagLift2 (a * b) : Matrix (Fin 2) (Fin 2) R) =
    (diagLift2 a : Matrix (Fin 2) (Fin 2) R) * (diagLift2 b : Matrix (Fin 2) (Fin 2) R)
  rw [coe_diagLift2, coe_diagLift2, coe_diagLift2, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

@[scoped simp] theorem diagLift2_inv (a : Rˣ) : (diagLift2 a)⁻¹ = diagLift2 a⁻¹ := Units.ext rfl

/-- Mirabolic commutation law `t(a) * n(x) = n(a * x) * t(a)` in `GL_2(R)`. -/
theorem diagLift2_mul_unipShear2 (a : Rˣ) (x : R) :
    diagLift2 a * unipShear2 x = unipShear2 (a.val * x) * diagLift2 a := by
  apply Units.ext
  change (diagLift2 a : Matrix (Fin 2) (Fin 2) R) * (unipShear2 x : Matrix (Fin 2) (Fin 2) R) =
    (unipShear2 (a.val * x) : Matrix (Fin 2) (Fin 2) R) * (diagLift2 a : Matrix (Fin 2) (Fin 2) R)
  rw [coe_diagLift2, coe_unipShear2, coe_unipShear2, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Moving an upper unipotent shear past `diagLift2 a`: `n(x) * t(a) = t(a) * n(a⁻¹ * x)`. -/
theorem unipShear2_mul_diagLift2 (a : Rˣ) (x : R) :
    unipShear2 x * diagLift2 a = diagLift2 a * unipShear2 ((a⁻¹).val * x) := by
  rw [diagLift2_mul_unipShear2, ← mul_assoc, Units.mul_inv, one_mul]

end GL2MirabolicOperators

section GL2InvariancePredicates
variable {Fq : Type*} [Field Fq]

/-- A function `f : GL_2(Fq) → ℂ` is *mirabolic torus-invariant* if it is left-invariant under
`diagLift2 a` for all `a : Fqˣ`. -/
def IsMirabolicTorusInvariant2 (f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) : Prop :=
  ∀ (a : Fqˣ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq), f (diagLift2 a * g) = f g

@[scoped simp] theorem isMirabolicTorusInvariant2_iff
    {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} :
    IsMirabolicTorusInvariant2 f ↔
      ∀ (a : Fqˣ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq), f (diagLift2 a * g) = f g := Iff.rfl

/-- Mirabolic torus invariance is preserved under right `GL_2(Fq)` translation. -/
theorem IsMirabolicTorusInvariant2.rightTranslate {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ}
    (hf : IsMirabolicTorusInvariant2 f) (h : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    IsMirabolicTorusInvariant2 (fun g ↦ f (g * h)) := fun a g ↦ by
  simpa only [mul_assoc] using hf a (g * h)

/-- A function `W : GL_2(Fq) → ℂ` is a *`ψ`-Whittaker function* if left translation by
`unipShear2 x` multiplies `W` by `ψ x`. -/
def IsWhittakerFunction2 (ψ : AddChar Fq ℂ)
    (W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) : Prop :=
  ∀ (x : Fq) (g : Matrix.GeneralLinearGroup (Fin 2) Fq), W (unipShear2 x * g) = ψ x * W g

@[scoped simp] theorem isWhittakerFunction2_iff {ψ : AddChar Fq ℂ}
    {W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} :
    IsWhittakerFunction2 ψ W ↔
      ∀ (x : Fq) (g : Matrix.GeneralLinearGroup (Fin 2) Fq), W (unipShear2 x * g) = ψ x * W g :=
  Iff.rfl

/-- Right `GL_2(Fq)` translation preserves the `ψ`-Whittaker transformation law. -/
theorem IsWhittakerFunction2.rightTranslate {ψ : AddChar Fq ℂ}
    {W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hW : IsWhittakerFunction2 ψ W)
    (h : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    IsWhittakerFunction2 ψ (fun g ↦ W (g * h)) := fun x g ↦ by
  simpa only [mul_assoc] using hW x (g * h)

end GL2InvariancePredicates

section GL2UnfoldingBase
variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- A function `f : GL_2(Fq) → ℂ` is *left-unipotent cuspidal* if its constant term along the upper
unipotent subgroup `unipShear2` vanishes at every `g : GL_2(Fq)`. -/
def IsUnipotentCuspidal2 (f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) : Prop :=
  ∀ g : Matrix.GeneralLinearGroup (Fin 2) Fq, ∑ x : Fq, f (unipShear2 x * g) = 0

@[scoped simp] theorem isUnipotentCuspidal2_iff {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} :
    IsUnipotentCuspidal2 f ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin 2) Fq, ∑ x : Fq, f (unipShear2 x * g) = 0 := Iff.rfl

/-- The zero function on `GL_2(Fq)` is left-unipotent cuspidal. -/
theorem isUnipotentCuspidal2_zero :
    IsUnipotentCuspidal2 (0 : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) := fun _ ↦ by simp

/-- Left-unipotent cuspidal functions are closed under addition. -/
theorem IsUnipotentCuspidal2.add {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ}
    (hf₁ : IsUnipotentCuspidal2 f₁) (hf₂ : IsUnipotentCuspidal2 f₂) :
    IsUnipotentCuspidal2 (f₁ + f₂) := fun g ↦ by
  simp [Pi.add_apply, Finset.sum_add_distrib, hf₁ g, hf₂ g]

/-- Left-unipotent cuspidal functions are closed under right `GL_2(Fq)` translation. -/
theorem IsUnipotentCuspidal2.rightTranslate {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ}
    (hf : IsUnipotentCuspidal2 f) (h : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    IsUnipotentCuspidal2 (fun g ↦ f (g * h)) := fun g ↦ by
  simpa only [mul_assoc] using hf (g * h)

/-- Every `ψ`-Whittaker function for a nontrivial character `ψ ≠ 1` is left-unipotent cuspidal. -/
theorem IsWhittakerFunction2.isUnipotentCuspidal2 {ψ : AddChar Fq ℂ}
    {W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hW : IsWhittakerFunction2 ψ W)
    (hψ : ψ ≠ 1) : IsUnipotentCuspidal2 W := fun g ↦ by
  have hsum : (∑ x : Fq, W (unipShear2 x * g)) = (∑ x : Fq, ψ x) * W g := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ hW x g
  rw [hsum, AddChar.sum_eq_zero_of_ne_one hψ, zero_mul]

/-- The normalized `ψ`-Whittaker Fourier coefficient of `f : GL_2(Fq) → ℂ` along `unipShear2`. -/
noncomputable def whittakerCoeff2 (ψ : AddChar Fq ℂ)
    (f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  (Fintype.card Fq : ℂ)⁻¹ * ∑ x : Fq, starRingEnd ℂ (ψ x) * f (unipShear2 x * g)

/-- Whittaker left-equivariance:
`whittakerCoeff2 ψ f (unipShear2 u * g) = ψ u * whittakerCoeff2 ψ f g`. -/
theorem whittakerCoeff2_unipShear2_mul (ψ : AddChar Fq ℂ)
    (f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) (u : Fq)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    whittakerCoeff2 ψ f (unipShear2 u * g) = ψ u * whittakerCoeff2 ψ f g := by
  rw [whittakerCoeff2, whittakerCoeff2]
  have hshift :
      (∑ x : Fq, starRingEnd ℂ (ψ x) * f (unipShear2 x * (unipShear2 u * g))) =
        ψ u * ∑ y : Fq, starRingEnd ℂ (ψ y) * f (unipShear2 y * g) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x ↦ ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc (unipShear2 x), ← unipShear2_add, star_addChar_apply_eq_neg,
      star_addChar_apply_eq_neg, ← mul_assoc (ψ u), ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hshift]
  ring

/-- For every `f : GL_2(Fq) → ℂ`, `whittakerCoeff2 ψ f` is a `ψ`-Whittaker function. -/
theorem isWhittakerFunction2_whittakerCoeff2 (ψ : AddChar Fq ℂ)
    (f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) :
    IsWhittakerFunction2 ψ (whittakerCoeff2 ψ f) :=
  fun u g ↦ whittakerCoeff2_unipShear2_mul ψ f u g

/-- For a mirabolic torus-invariant function `f`, twisting `ψ` by `a : Fqˣ` coincides with
evaluating `whittakerCoeff2 ψ f` at `diagLift2 a * g`. -/
theorem whittakerCoeff2_mulShift_eq_diagLift2 {ψ : AddChar Fq ℂ}
    {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hinv : IsMirabolicTorusInvariant2 f)
    (a : Fqˣ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    whittakerCoeff2 (ψ.mulShift a.val) f g = whittakerCoeff2 ψ f (diagLift2 a * g) := by
  rw [whittakerCoeff2, whittakerCoeff2]
  congr 1
  refine Fintype.sum_equiv a.mulLeft _ _ fun y ↦ ?_
  change starRingEnd ℂ ((ψ.mulShift a.val) y) * f (unipShear2 y * g) =
    starRingEnd ℂ (ψ (a.val * y)) * f (unipShear2 (a.val * y) * (diagLift2 a * g))
  rw [AddChar.mulShift_apply, ← mul_assoc (unipShear2 (a.val * y)),
    ← diagLift2_mul_unipShear2, mul_assoc (diagLift2 a), hinv a (unipShear2 y * g)]

end GL2UnfoldingBase

section GL2UnfoldingAndRankinSelberg
variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- Mirabolic unfolding lift `M(W)(g) = ∑ a : Fqˣ, W (diagLift2 a * g)`. -/
noncomputable def mirabolicLift2 (W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  ∑ a : Fqˣ, W (diagLift2 a * g)

/-- Weighted mirabolic Poincaré series `P_Φ(W)(g) = ∑ a : Fqˣ, Φ a * W (diagLift2 a * g)`. -/
noncomputable def mirabolicPoincare2 (Φ : Fqˣ → ℂ)
    (W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  ∑ a : Fqˣ, Φ a * W (diagLift2 a * g)

@[scoped simp] theorem mirabolicPoincare2_const_one (W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    mirabolicPoincare2 (fun _ : Fqˣ ↦ (1 : ℂ)) W g = mirabolicLift2 W g := by
  simp [mirabolicPoincare2, mirabolicLift2]

private lemma sum_fq_eq_zero_add_sum_units (h : Fq → ℂ) :
    (∑ c : Fq, h c) = h 0 + ∑ a : Fqˣ, h a.val := by
  rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ (0 : Fq))]
  congr 1
  refine Finset.sum_bij (fun c hc ↦ Units.mk0 c (Finset.mem_erase.mp hc).1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ congrArg Units.val heq)
    (fun a _ ↦ ⟨a.val, Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Multi-character Kirillov–Fourier expansion: every left-unipotent cuspidal function on
`GL_2(Fq)` equals the sum of its twisted Whittaker coefficients across `a : Fqˣ`. -/
theorem kirillov_fourier_expansion2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf : IsUnipotentCuspidal2 f)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    f g = ∑ a : Fqˣ, whittakerCoeff2 (ψ.mulShift a.val) f g := by
  have hinv := fourier_inversion_addChar hψ (fun x ↦ f (unipShear2 x * g)) 0
  simp only [unipShear2_zero, one_mul, mul_zero, AddChar.map_zero_eq_one, mul_one] at hinv
  rw [hinv, sum_fq_eq_zero_add_sum_units]
  have hzero : (∑ x : Fq, f (unipShear2 x * g) * starRingEnd ℂ (ψ ((0 : Fq) * x))) = 0 := by
    simp [hf g]
  rw [hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [whittakerCoeff2]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm (f (unipShear2 x * g)) _

/-- Piatetski-Shapiro–Shalika Unfolding Theorem: for any function `f : GL_2(Fq) → ℂ` that is both
left-unipotent cuspidal and mirabolic torus-invariant, and any nontrivial `ψ : AddChar Fq ℂ`,
`f g = ∑ a : Fqˣ, whittakerCoeff2 ψ f (diagLift2 a * g)`. -/
theorem piatetskiShapiro_shalika_unfolding2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hcusp : IsUnipotentCuspidal2 f)
    (htorus : IsMirabolicTorusInvariant2 f) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    f g = ∑ a : Fqˣ, whittakerCoeff2 ψ f (diagLift2 a * g) := by
  rw [kirillov_fourier_expansion2 hψ hcusp g]
  exact Finset.sum_congr rfl fun a _ ↦ whittakerCoeff2_mulShift_eq_diagLift2 htorus a g

/-- For any `W : GL_2(Fq) → ℂ`, `mirabolicLift2 W` is mirabolic torus-invariant. -/
theorem isMirabolicTorusInvariant2_mirabolicLift2
    (W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) :
    IsMirabolicTorusInvariant2 (mirabolicLift2 W) := fun b g ↦ by
  rw [mirabolicLift2, mirabolicLift2]
  refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun a ↦ ?_
  simp only [Equiv.coe_mulRight, diagLift2_mul, mul_assoc]

/-- For any `ψ`-Whittaker function `W` with `ψ ≠ 1`, `mirabolicLift2 W` is left-unipotent
cuspidal. -/
theorem isUnipotentCuspidal2_mirabolicLift2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hW : IsWhittakerFunction2 ψ W) :
    IsUnipotentCuspidal2 (mirabolicLift2 W) := fun g ↦ by
  simp only [mirabolicLift2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hterm :
      (∑ x : Fq, W (diagLift2 a * (unipShear2 x * g))) =
        (∑ x : Fq, ψ (a.val * x)) * W (diagLift2 a * g) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, diagLift2_mul_unipShear2, mul_assoc, hW (a.val * x) (diagLift2 a * g)]
  rw [hterm, sum_addChar_mul_eq_ite hψ a.val]
  simp [a.ne_zero]

/-- Inverse Whittaker reconstruction: for every `ψ`-Whittaker function `W` (`ψ ≠ 1`),
`whittakerCoeff2 ψ (mirabolicLift2 W) = W`. -/
theorem whittakerCoeff2_mirabolicLift2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {W : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hW : IsWhittakerFunction2 ψ W)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    whittakerCoeff2 ψ (mirabolicLift2 W) g = W g := by
  rw [whittakerCoeff2]
  have hswap :
      (∑ x : Fq, starRingEnd ℂ (ψ x) * mirabolicLift2 W (unipShear2 x * g)) =
        ∑ a : Fqˣ, ∑ x : Fq, starRingEnd ℂ (ψ x) * W (diagLift2 a * (unipShear2 x * g)) := by
    simp_rw [mirabolicLift2, Finset.mul_sum]
    exact Finset.sum_comm
  have heval :
      (∑ a : Fqˣ, ∑ x : Fq, starRingEnd ℂ (ψ x) * W (diagLift2 a * (unipShear2 x * g))) =
        (Fintype.card Fq : ℂ) * W g := by
    rw [Finset.sum_eq_single 1]
    · simp only [diagLift2_one, one_mul]
      have h1 : (∑ x : Fq, starRingEnd ℂ (ψ x) * W (unipShear2 x * g)) = ∑ _x : Fq, W g := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hW x g, ← mul_assoc, mul_comm (starRingEnd ℂ (ψ x)) (ψ x),
          mul_star_addChar_apply, one_mul]
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro a _ ha1
      have hinner :
          (∑ x : Fq, starRingEnd ℂ (ψ x) * W (diagLift2 a * (unipShear2 x * g))) =
            (∑ x : Fq, starRingEnd ℂ (ψ (x * 1)) * ψ (x * a.val)) * W (diagLift2 a * g) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_one, mul_comm x a.val, ← mul_assoc (diagLift2 a), diagLift2_mul_unipShear2,
          mul_assoc (unipShear2 (a.val * x)), hW (a.val * x) (diagLift2 a * g), ← mul_assoc]
      rw [hinner, sum_star_mul_addChar_eq_ite hψ 1 a.val]
      have hne_val : (1 : Fq) ≠ a.val := fun hv ↦ ha1 (Units.ext hv.symm)
      simp [hne_val]
    · exact fun hm ↦ absurd (Finset.mem_univ (1 : Fqˣ)) hm
  have hcard : (Fintype.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hswap, heval, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Multi-character Kirillov Parseval identity: for any left-unipotent cuspidal `f₁` and any
function `f₂ : GL_2(Fq) → ℂ`, the unipotent inner product expands into Whittaker correlations. -/
theorem kirillov_parseval2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf₁ : IsUnipotentCuspidal2 f₁)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (∑ x : Fq, f₁ (unipShear2 x * g) * starRingEnd ℂ (f₂ (unipShear2 x * g))) =
      (Fintype.card Fq : ℂ) *
        ∑ a : Fqˣ, whittakerCoeff2 (ψ.mulShift a.val) f₁ g *
          starRingEnd ℂ (whittakerCoeff2 (ψ.mulShift a.val) f₂ g) := by
  rw [plancherel_addChar hψ (fun x ↦ f₁ (unipShear2 x * g)) (fun x ↦ f₂ (unipShear2 x * g)),
    sum_fq_eq_zero_add_sum_units]
  have hz1 : (∑ x : Fq, f₁ (unipShear2 x * g) * starRingEnd ℂ (ψ ((0 : Fq) * x))) = 0 := by
    simp [hf₁ g]
  rw [hz1, zero_mul, zero_add, Finset.mul_sum, Finset.mul_sum]
  have hcard : (Fintype.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [whittakerCoeff2, whittakerCoeff2, RingHom.map_mul, map_inv₀, Complex.conj_natCast]
  have h1 :
      (∑ x : Fq, f₁ (unipShear2 x * g) * starRingEnd ℂ (ψ (a.val * x))) =
        ∑ x : Fq, starRingEnd ℂ ((ψ.mulShift a.val) x) * f₁ (unipShear2 x * g) :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm (f₁ (unipShear2 x * g)) _
  have h2 :
      (∑ y : Fq, f₂ (unipShear2 y * g) * starRingEnd ℂ (ψ (a.val * y))) =
        ∑ y : Fq, starRingEnd ℂ ((ψ.mulShift a.val) y) * f₂ (unipShear2 y * g) :=
    Finset.sum_congr rfl fun y _ ↦ mul_comm (f₂ (unipShear2 y * g)) _
  rw [h1, h2]
  set S₁ : ℂ := ∑ x : Fq, starRingEnd ℂ ((ψ.mulShift a.val) x) * f₁ (unipShear2 x * g)
  set S₂ : ℂ := starRingEnd ℂ
    (∑ y : Fq, starRingEnd ℂ ((ψ.mulShift a.val) y) * f₂ (unipShear2 y * g))
  rw [← one_mul ((Fintype.card Fq : ℂ)⁻¹ * (S₁ * S₂)), ← mul_inv_cancel₀ hcard]
  ring

/-- Mirabolic Single-Orbit Parseval Identity: if `f₁` is left-unipotent cuspidal and `f₁, f₂` are
mirabolic torus-invariant, their unipotent inner product equals `|Fq|` times their single-orbit
Whittaker correlation over `Fqˣ`. -/
theorem mirabolic_parseval2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf₁ : IsUnipotentCuspidal2 f₁)
    (ht₁ : IsMirabolicTorusInvariant2 f₁) (ht₂ : IsMirabolicTorusInvariant2 f₂)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (∑ x : Fq, f₁ (unipShear2 x * g) * starRingEnd ℂ (f₂ (unipShear2 x * g))) =
      (Fintype.card Fq : ℂ) *
        ∑ a : Fqˣ, whittakerCoeff2 ψ f₁ (diagLift2 a * g) *
          starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 a * g)) := by
  rw [kirillov_parseval2 hψ hf₁ g]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [whittakerCoeff2_mulShift_eq_diagLift2 ht₁ a g,
    whittakerCoeff2_mulShift_eq_diagLift2 ht₂ a g]

/-- Weighted Mirabolic Rankin–Selberg Unfolding against a `ψ`-Whittaker function `W₂`. -/
theorem mirabolic_rankinSelberg_whittaker2 (ψ : AddChar Fq ℂ)
    (f₁ W₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ) (hW₂ : IsWhittakerFunction2 ψ W₂)
    (Φ : Fqˣ → ℂ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (∑ a : Fqˣ, Φ a * ∑ x : Fq,
        f₁ (unipShear2 x * (diagLift2 a * g)) *
          starRingEnd ℂ (W₂ (unipShear2 x * (diagLift2 a * g)))) =
      (Fintype.card Fq : ℂ) *
        ∑ a : Fqˣ, Φ a * whittakerCoeff2 ψ f₁ (diagLift2 a * g) *
          starRingEnd ℂ (W₂ (diagLift2 a * g)) := by
  have hcard : (Fintype.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner :
      (∑ x : Fq, f₁ (unipShear2 x * (diagLift2 a * g)) *
          starRingEnd ℂ (W₂ (unipShear2 x * (diagLift2 a * g)))) =
        (Fintype.card Fq : ℂ) * whittakerCoeff2 ψ f₁ (diagLift2 a * g) *
          starRingEnd ℂ (W₂ (diagLift2 a * g)) := by
    rw [whittakerCoeff2, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hW₂ x (diagLift2 a * g), RingHom.map_mul]
    ring
  rw [hinner]
  ring

/-- Folding identity for Rankin–Selberg pairing against a weighted mirabolic Poincaré series. -/
theorem mirabolic_rankinSelberg_poincare2 (ψ : AddChar Fq ℂ)
    {f₁ W₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (ht₁ : IsMirabolicTorusInvariant2 f₁)
    (hW₂ : IsWhittakerFunction2 ψ W₂) (Φ : Fqˣ → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (∑ x : Fq, f₁ (unipShear2 x * g) *
        starRingEnd ℂ (mirabolicPoincare2 (fun a ↦ starRingEnd ℂ (Φ a)) W₂ (unipShear2 x * g))) =
      (Fintype.card Fq : ℂ) *
        ∑ a : Fqˣ, Φ a * whittakerCoeff2 ψ f₁ (diagLift2 a * g) *
          starRingEnd ℂ (W₂ (diagLift2 a * g)) := by
  rw [← mirabolic_rankinSelberg_whittaker2 ψ f₁ W₂ hW₂ Φ g]
  have h1 :
      (∑ x : Fq, f₁ (unipShear2 x * g) *
          starRingEnd ℂ (mirabolicPoincare2 (fun a ↦ starRingEnd ℂ (Φ a)) W₂ (unipShear2 x * g))) =
        ∑ x : Fq, ∑ a : Fqˣ, Φ a *
          (f₁ (unipShear2 x * g) * starRingEnd ℂ (W₂ (diagLift2 a * (unipShear2 x * g)))) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [mirabolicPoincare2, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RingHom.map_mul (starRingEnd ℂ), RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv a.mulLeft _ _ fun y ↦ ?_
  change f₁ (unipShear2 y * g) * starRingEnd ℂ (W₂ (diagLift2 a * (unipShear2 y * g))) =
    f₁ (unipShear2 (a.val * y) * (diagLift2 a * g)) *
      starRingEnd ℂ (W₂ (unipShear2 (a.val * y) * (diagLift2 a * g)))
  rw [← mul_assoc (unipShear2 (a.val * y)), ← diagLift2_mul_unipShear2,
    mul_assoc (diagLift2 a), ht₁ a (unipShear2 y * g)]

/-- Weighted Mirabolic Correlation Identity over `P_2(Fq)` for mirabolic torus-invariant `f₁, f₂`
with `f₁` left-unipotent cuspidal. -/
theorem mirabolic_rankinSelberg_weighted_sum2 {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    {f₁ f₂ : Matrix.GeneralLinearGroup (Fin 2) Fq → ℂ} (hf₁ : IsUnipotentCuspidal2 f₁)
    (ht₁ : IsMirabolicTorusInvariant2 f₁) (ht₂ : IsMirabolicTorusInvariant2 f₂)
    (Φ : Fqˣ → ℂ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (∑ a : Fqˣ, Φ a * ∑ x : Fq,
        f₁ (unipShear2 x * (diagLift2 a * g)) *
          starRingEnd ℂ (f₂ (unipShear2 x * (diagLift2 a * g)))) =
      (Fintype.card Fq : ℂ) * (∑ a : Fqˣ, Φ a) *
        ∑ b : Fqˣ, whittakerCoeff2 ψ f₁ (diagLift2 b * g) *
          starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 b * g)) := by
  have hstep :
      (∑ a : Fqˣ, Φ a * ∑ x : Fq,
          f₁ (unipShear2 x * (diagLift2 a * g)) *
            starRingEnd ℂ (f₂ (unipShear2 x * (diagLift2 a * g)))) =
        ∑ a : Fqˣ, Φ a * ((Fintype.card Fq : ℂ) *
          ∑ b : Fqˣ, whittakerCoeff2 ψ f₁ (diagLift2 b * g) *
            starRingEnd ℂ (whittakerCoeff2 ψ f₂ (diagLift2 b * g))) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mirabolic_parseval2 hψ hf₁ ht₁ ht₂ (diagLift2 a * g)]
    congr 2
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun c ↦ ?_
    simp only [Equiv.coe_mulRight, diagLift2_mul, mul_assoc]
  rw [hstep, ← Finset.sum_mul]
  ring

end GL2UnfoldingAndRankinSelberg

/-! ### 4. Concrete Heisenberg, `ZMod 3`, and `ZMod 5` models and hypothesis sharpness -/

section ConcreteModelsAndSharpness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Rank-`3` upper unitriangular Heisenberg matrix `[1, a, c; 0, 1, b; 0, 0, 1]` over `R`. -/
def heisenbergMat3 {R : Type*} [Semiring R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, a, c], ![0, 1, b], ![0, 0, 1]]

/-- Every rank-`3` Heisenberg matrix `heisenbergMat3 a b c` is unit upper-triangular. -/
theorem isUnitUpperTriangular_heisenberg3 {R : Type*} [Semiring R] (a b c : R) :
    IsUnitUpperTriangular 2 (heisenbergMat3 a b c) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · revert i
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp [heisenbergMat3]
  · revert i j
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp [Fin.forall_fin_succ, heisenbergMat3]

/-- Heisenberg group multiplication law showing the central commutator `a₁ * b₂` at `(0, 2)`. -/
theorem heisenbergMat3_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    heisenbergMat3 a₁ b₁ c₁ * heisenbergMat3 a₂ b₂ c₂ =
      heisenbergMat3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂) := by
  rw [← Matrix.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [Fin.forall_fin_succ, heisenbergMat3, Matrix.mul_apply, Fin.sum_univ_three,
    add_assoc, add_left_comm, add_comm]

@[scoped simp] theorem superdiagSum_heisenbergMat3 {R : Type*} [Semiring R] (a b c : R) :
    superdiagSum 2 (heisenbergMat3 a b c) = a + b := by
  rw [superdiagSum, Fin.sum_univ_two]
  rfl

/-- Concrete ground producer 1 for `IsUnitUpperTriangular`: integer Heisenberg matrix. -/
theorem isUnitUpperTriangular_heisenberg3_int :
    IsUnitUpperTriangular 2 (heisenbergMat3 (1 : ℤ) 2 3) := isUnitUpperTriangular_heisenberg3 1 2 3

/-- Concrete ground producer 2 for `IsUnitUpperTriangular`: `ZMod 3` Heisenberg matrix. -/
theorem isUnitUpperTriangular_heisenberg3_zmod3 :
    IsUnitUpperTriangular 2 (heisenbergMat3 (1 : ZMod 3) 2 1) :=
  isUnitUpperTriangular_heisenberg3 1 2 1

/-- Concrete ground producer 3 for `IsUnitUpperTriangular`: `ZMod 5` Heisenberg matrix. -/
theorem isUnitUpperTriangular_heisenberg3_zmod5 :
    IsUnitUpperTriangular 2 (heisenbergMat3 (2 : ZMod 5) 3 4) :=
  isUnitUpperTriangular_heisenberg3 2 3 4

/-- Sharpness of unit diagonal in `IsUnitUpperTriangular`: dropping `U i i = 1` on upper-triangular
`2 × 2` integer matrices breaks superdiagonal additivity. -/
theorem exists_upperTriangular_superdiagSum_mul_ne_add :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ,
      A.IsUpperTriangular ∧ B.IsUpperTriangular ∧
        ¬ IsUnitUpperTriangular 1 A ∧
        superdiagSum 1 (A * B) ≠ superdiagSum 1 A + superdiagSum 1 B := by
  refine ⟨Matrix.of ![![2, 1], ![0, 1]], Matrix.of ![![1, 1], ![0, 1]], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsUpperTriangular, Matrix.BlockTriangular, Fin.forall_fin_two]
    simp
  · rw [Matrix.IsUpperTriangular, Matrix.BlockTriangular, Fin.forall_fin_two]
    simp
  · intro hA
    have h00 := hA.1 0
    norm_num [Matrix.of_apply] at h00
  · rw [superdiagSum, superdiagSum, superdiagSum]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Sharpness of subdiagonal vanishing in `IsUnitUpperTriangular`: two `3 × 3` integer matrices
with unit diagonals can fail superdiagonal additivity when a subdiagonal entry is nonzero. -/
theorem exists_unitDiag_superdiagSum_mul_ne_add :
    ∃ C D : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ i : Fin 3, C i i = 1) ∧ (∀ i : Fin 3, D i i = 1) ∧
        ¬ IsUnitUpperTriangular 2 D ∧
        superdiagSum 2 (C * D) ≠ superdiagSum 2 C + superdiagSum 2 D := by
  refine ⟨Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]],
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]], ?_, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp
  · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp
  · intro hD
    have h21 := hD.2 2 1 (by decide)
    norm_num [Matrix.of_apply] at h21
  · rw [superdiagSum, superdiagSum, superdiagSum, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- For every modulus `N > 1`, `ZMod.stdAddChar : AddChar (ZMod N) ℂ` is nontrivial (`≠ 1`). -/
theorem stdAddChar_ne_one_of_one_lt (N : ℕ) [Fact (1 < N)] :
    (ZMod.stdAddChar : AddChar (ZMod N) ℂ) ≠ 1 := by
  let _ : NeZero N := NeZero.of_gt (Fact.out : 1 < N)
  intro h1
  have happ : (ZMod.stdAddChar : AddChar (ZMod N) ℂ) 1 = (ZMod.stdAddChar : AddChar (ZMod N) ℂ) 0 :=
    by
      rw [AddChar.map_zero_eq_one, h1]
      rfl
  exact one_ne_zero (ZMod.injective_stdAddChar happ)

private lemma stdAddChar_zmod3_ne_one : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) ≠ 1 :=
  let _ : Fact (1 < 3) := ⟨by decide⟩
  stdAddChar_ne_one_of_one_lt 3

private lemma stdAddChar_zmod5_ne_one : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) ≠ 1 :=
  let _ : Fact (1 < 5) := ⟨by decide⟩
  stdAddChar_ne_one_of_one_lt 5

/-- Single-coset Whittaker atom supported on the upper unipotent subgroup `U_2(Fq) ≤ GL_2(Fq)`. -/
def stdWhittakerAtom2 {Fq : Type*} [Field Fq] [DecidableEq Fq] (ψ : AddChar Fq ℂ)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  if g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1 then ψ (g 0 1) else 0

@[scoped simp] theorem stdWhittakerAtom2_one {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (ψ : AddChar Fq ℂ) :
    stdWhittakerAtom2 ψ (1 : Matrix.GeneralLinearGroup (Fin 2) Fq) = 1 := by
  simp [stdWhittakerAtom2]

private lemma unipShear2_mul_entry {R : Type*} [CommRing R] (x : R)
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (j : Fin 2) :
    (unipShear2 x * g) 0 j = g 0 j + x * g 1 j ∧ (unipShear2 x * g) 1 j = g 1 j := by
  refine ⟨?_, ?_⟩
  · change ((unipShear2 x).val * g.val) 0 j = g.val 0 j + x * g.val 1 j
    rw [coe_unipShear2]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change ((unipShear2 x).val * g.val) 1 j = g.val 1 j
    rw [coe_unipShear2]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `stdWhittakerAtom2 ψ` transforms on the left by `ψ` under `unipShear2`. -/
theorem isWhittakerFunction2_stdWhittakerAtom2 {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (ψ : AddChar Fq ℂ) : IsWhittakerFunction2 ψ (stdWhittakerAtom2 ψ) := by
  intro x g
  rw [stdWhittakerAtom2, stdWhittakerAtom2, (unipShear2_mul_entry x g 0).1,
    (unipShear2_mul_entry x g 1).1, (unipShear2_mul_entry x g 0).2,
    (unipShear2_mul_entry x g 1).2]
  by_cases hg : g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1
  · rcases hg with ⟨hg00, hg10, hg11⟩
    simp [hg00, hg10, hg11, add_comm (g 0 1) x, AddChar.map_add_eq_mul]
  · have hg' : ¬ (g 0 0 + x * g 1 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1) := by
      rintro ⟨h1, h2, h3⟩
      rw [h2, mul_zero, add_zero] at h1
      exact hg ⟨h1, h2, h3⟩
    simp [hg, hg']

/-- Weyl permutation swap `[0, 1; 1, 0]` in `GL_2(R)`. -/
def weylSwap2 {R : Type*} [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

@[scoped simp] theorem weylSwap2_mul_self {R : Type*} [CommRing R] :
    (weylSwap2 : Matrix.GeneralLinearGroup (Fin 2) R) * weylSwap2 = 1 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_one, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [weylSwap2, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Standard mirabolic cuspidal wavefunction supported on `P_2(Fq) ≤ GL_2(Fq)`. -/
noncomputable def stdMirabolicWave2 {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (ψ : AddChar Fq ℂ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  mirabolicLift2 (stdWhittakerAtom2 ψ) g

/-- Weyl-translated mirabolic cuspidal wavefunction supported on `P_2(Fq) * weylSwap2`. -/
noncomputable def weylMirabolicWave2 {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (ψ : AddChar Fq ℂ) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) : ℂ :=
  stdMirabolicWave2 ψ (g * weylSwap2)

@[scoped simp] theorem stdMirabolicWave2_one {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (ψ : AddChar Fq ℂ) :
    stdMirabolicWave2 ψ (1 : Matrix.GeneralLinearGroup (Fin 2) Fq) = 1 := by
  rw [stdMirabolicWave2, mirabolicLift2, Finset.sum_eq_single 1]
  · simp
  · intro a _ ha1
    rw [mul_one, stdWhittakerAtom2]
    have ha_val : (diagLift2 a) 0 0 ≠ 1 := fun hv ↦ ha1 (Units.ext hv)
    simp only [ha_val, false_and, ↓reduceIte]
  · exact fun hm ↦ absurd (Finset.mem_univ (1 : Fqˣ)) hm

/-- Concrete ground producer 1 for `IsWhittakerFunction2`: `stdWhittakerAtom2` on `GL_2(ZMod 3)`. -/
theorem isWhittakerFunction2_stdWhittakerAtom2_zmod3 :
    IsWhittakerFunction2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
      (stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) ∧
      stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = 1 :=
  ⟨isWhittakerFunction2_stdWhittakerAtom2 _, stdWhittakerAtom2_one _⟩

/-- Concrete ground producer 2 for `IsWhittakerFunction2`: `stdWhittakerAtom2` on `GL_2(ZMod 5)`. -/
theorem isWhittakerFunction2_stdWhittakerAtom2_zmod5 :
    IsWhittakerFunction2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)
      (stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)) ∧
      stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 1 = 1 :=
  ⟨isWhittakerFunction2_stdWhittakerAtom2 _, stdWhittakerAtom2_one _⟩

/-- Concrete ground producer 3 for `IsWhittakerFunction2`: right Weyl-translated atom on
`GL_2(ZMod 3)`. -/
theorem isWhittakerFunction2_weylAtom2_zmod3 :
    IsWhittakerFunction2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
      (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ↦
        stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (g * weylSwap2)) ∧
      stdWhittakerAtom2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (weylSwap2 * weylSwap2) = 1 := by
  refine ⟨(isWhittakerFunction2_stdWhittakerAtom2 _).rightTranslate weylSwap2, ?_⟩
  rw [weylSwap2_mul_self, stdWhittakerAtom2_one]

/-- Sharpness for `IsWhittakerFunction2`: constant `1` on `GL_2(ZMod 3)` is not Whittaker. -/
theorem not_isWhittakerFunction2_const_one_zmod3 :
    ¬ IsWhittakerFunction2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
        (fun _ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ↦ (1 : ℂ)) := by
  intro hW
  have h1 : (1 : ℂ) = (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 * 1 := hW 1 1
  rw [mul_one] at h1
  exact ((AddChar.zmod_char_ne_one_iff 3 ZMod.stdAddChar).mp stdAddChar_zmod3_ne_one) h1.symm

/-- Concrete ground producer 1 for `IsUnipotentCuspidal2` and `IsMirabolicTorusInvariant2`:
`stdMirabolicWave2` on `GL_2(ZMod 3)`. -/
theorem isUnipotentCuspidal2_stdMirabolicWave2_zmod3 :
    IsUnipotentCuspidal2 (stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) ∧
      IsMirabolicTorusInvariant2 (stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) ∧
      stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = 1 :=
  ⟨isUnipotentCuspidal2_mirabolicLift2 stdAddChar_zmod3_ne_one
      (isWhittakerFunction2_stdWhittakerAtom2 _),
    isMirabolicTorusInvariant2_mirabolicLift2 _, stdMirabolicWave2_one _⟩

/-- Concrete ground producer 2 for `IsUnipotentCuspidal2` and `IsMirabolicTorusInvariant2`:
`stdMirabolicWave2` on `GL_2(ZMod 5)`. -/
theorem isUnipotentCuspidal2_stdMirabolicWave2_zmod5 :
    IsUnipotentCuspidal2 (stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)) ∧
      IsMirabolicTorusInvariant2 (stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)) ∧
      stdMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) 1 = 1 :=
  ⟨isUnipotentCuspidal2_mirabolicLift2 stdAddChar_zmod5_ne_one
      (isWhittakerFunction2_stdWhittakerAtom2 _),
    isMirabolicTorusInvariant2_mirabolicLift2 _, stdMirabolicWave2_one _⟩

/-- Concrete ground producer 3 for `IsUnipotentCuspidal2` and `IsMirabolicTorusInvariant2`:
`weylMirabolicWave2` on `GL_2(ZMod 3)`. -/
theorem isUnipotentCuspidal2_weylMirabolicWave2_zmod3 :
    IsUnipotentCuspidal2 (weylMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) ∧
      IsMirabolicTorusInvariant2 (weylMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) ∧
      weylMirabolicWave2 (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) weylSwap2 = 1 := by
  refine ⟨(isUnipotentCuspidal2_stdMirabolicWave2_zmod3.1).rightTranslate weylSwap2,
    (isUnipotentCuspidal2_stdMirabolicWave2_zmod3.2.1).rightTranslate weylSwap2, ?_⟩
  rw [weylMirabolicWave2, weylSwap2_mul_self, stdMirabolicWave2_one]

/-- Sharpness of `IsUnipotentCuspidal2`: the constant function `1` on `GL_2(Fq)` is never
left-unipotent cuspidal. -/
theorem not_isUnipotentCuspidal2_const_one {Fq : Type*} [Field Fq] [Fintype Fq] :
    ¬ IsUnipotentCuspidal2 (fun _ : Matrix.GeneralLinearGroup (Fin 2) Fq ↦ (1 : ℂ)) := by
  intro hcusp
  have h1 := hcusp 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h1

/-- For any nontrivial `ψ ≠ 1`, the constant function `1` has identically zero `ψ`-Whittaker
coefficients (`whittakerCoeff2 ψ 1 g = 0`). -/
theorem whittakerCoeff2_const_one_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq]
    {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1) (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    whittakerCoeff2 ψ (fun _ : Matrix.GeneralLinearGroup (Fin 2) Fq ↦ (1 : ℂ)) g = 0 := by
  rw [whittakerCoeff2]
  have hsum : (∑ x : Fq, starRingEnd ℂ (ψ x) * (1 : ℂ)) = 0 := by
    have hrew : (∑ x : Fq, starRingEnd ℂ (ψ x) * (1 : ℂ)) = ∑ x : Fq, ψ⁻¹ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_one, star_addChar_apply_eq_neg, AddChar.inv_apply]
    rw [hrew]
    exact AddChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hψ)
  rw [hsum, mul_zero]

/-- Consequently, the constant function `1` fails single-orbit mirabolic Whittaker reconstruction
at every `g : GL_2(Fq)`. -/
theorem const_one_ne_sum_whittakerCoeff2_diagLift2 {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {ψ : AddChar Fq ℂ} (hψ : ψ ≠ 1)
    (g : Matrix.GeneralLinearGroup (Fin 2) Fq) :
    (1 : ℂ) ≠
      ∑ a : Fqˣ,
        whittakerCoeff2 ψ
          (fun _ : Matrix.GeneralLinearGroup (Fin 2) Fq ↦ (1 : ℂ)) (diagLift2 a * g) := by
  have hrhs :
      (∑ a : Fqˣ,
        whittakerCoeff2 ψ
          (fun _ : Matrix.GeneralLinearGroup (Fin 2) Fq ↦ (1 : ℂ)) (diagLift2 a * g)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ whittakerCoeff2_const_one_eq_zero hψ (diagLift2 a * g)
  rw [hrhs]
  exact one_ne_zero

/-- Sharpness of `IsMirabolicTorusInvariant2` in `piatetskiShapiro_shalika_unfolding2`: on
`GL_2(ZMod 3)`, `stdWhittakerAtom2 ZMod.stdAddChar⁻¹` is left-unipotent cuspidal, violates
mirabolic torus invariance, and fails single-orbit `ZMod.stdAddChar`-unfolding (`1 ≠ 0`). -/
theorem exists_isUnipotentCuspidal2_ne_sum_whittakerCoeff2_zmod3 :
    ∃ f : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) → ℂ,
      IsUnipotentCuspidal2 f ∧
        ¬ IsMirabolicTorusInvariant2 f ∧
        f 1 ≠ ∑ a : (ZMod 3)ˣ, whittakerCoeff2 ZMod.stdAddChar f (diagLift2 a * 1) := by
  let ψ₃ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
  let f : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) → ℂ := stdWhittakerAtom2 ψ₃⁻¹
  have hcusp : IsUnipotentCuspidal2 f :=
    (isWhittakerFunction2_stdWhittakerAtom2 ψ₃⁻¹).isUnipotentCuspidal2
      (inv_ne_one.mpr stdAddChar_zmod3_ne_one)
  have hnot_torus : ¬ IsMirabolicTorusInvariant2 f := by
    intro htorus
    let negOne : (ZMod 3)ˣ := -1
    have ht : stdWhittakerAtom2 ψ₃⁻¹ (diagLift2 negOne * 1) = stdWhittakerAtom2 ψ₃⁻¹ 1 :=
      htorus negOne 1
    rw [mul_one, stdWhittakerAtom2_one] at ht
    have hne : (diagLift2 negOne) 0 0 ≠ 1 := by
      change (-1 : ZMod 3) ≠ 1
      decide
    simp only [stdWhittakerAtom2, hne, false_and, ↓reduceIte] at ht
    exact zero_ne_one ht
  refine ⟨f, hcusp, hnot_torus, ?_⟩
  have hf1 : f 1 = 1 := stdWhittakerAtom2_one ψ₃⁻¹
  have hsum : (∑ a : (ZMod 3)ˣ, whittakerCoeff2 ψ₃ f (diagLift2 a * 1)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [mul_one, whittakerCoeff2]
    by_cases ha : a = 1
    · subst ha
      rw [diagLift2_one]
      have hinner :
          (∑ x : ZMod 3, starRingEnd ℂ (ψ₃ x) * f (unipShear2 x * 1)) =
            ∑ x : ZMod 3, ψ₃ ((-2 : ZMod 3) * x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfx : f (unipShear2 x * 1) = ψ₃ (-x) := by
          have hw := isWhittakerFunction2_stdWhittakerAtom2 ψ₃⁻¹ x 1
          rw [stdWhittakerAtom2_one, mul_one (ψ₃⁻¹ x), AddChar.inv_apply] at hw
          exact hw
        rw [hfx, star_addChar_apply_eq_neg, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [hinner, sum_addChar_mul_eq_ite stdAddChar_zmod3_ne_one (-2 : ZMod 3)]
      have h20 : (-2 : ZMod 3) ≠ 0 := by decide
      simp [h20]
    · have hinner :
          (∑ x : ZMod 3, starRingEnd ℂ (ψ₃ x) * f (unipShear2 x * diagLift2 a)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have h00 : (diagLift2 a * unipShear2 ((a⁻¹).val * x)) 0 0 = a.val := by
          change ((diagLift2 a).val * (unipShear2 ((a⁻¹).val * x)).val) 0 0 = a.val
          rw [coe_diagLift2, coe_unipShear2]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_one, zero_mul, add_zero]
        have ha_ne : a.val ≠ 1 := fun hv ↦ ha (Units.ext hv)
        have hfx : f (unipShear2 x * diagLift2 a) = 0 := by
          change stdWhittakerAtom2 ψ₃⁻¹ (unipShear2 x * diagLift2 a) = 0
          rw [unipShear2_mul_diagLift2, stdWhittakerAtom2]
          simp only [h00, ha_ne, false_and, ↓reduceIte]
        rw [hfx, mul_zero]
      rw [hinner, mul_zero]
  rw [hf1, hsum]
  exact one_ne_zero

end ConcreteModelsAndSharpness

end Automorphic.ShalikaFourier
