module

public import PaperLib.Algebra.Lie.SymplecticCartan
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.ColumnReflection
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetrizable Cartan Reflection Forms, Symplectic Type `Cₙ` Bridge, and Steinberg Torus Formulas
Bridges `TauCeti.SymmetrizableDatum` and `Matrix.columnReflection` / `Matrix.columnReflectionGroup`
with `LieAlgebra.Symplectic.diagCartan` of `sp (Fin n) K`, and proves `w`-twisted maximal-torus
order polynomials `det(q I - w)`, split-rank torus signs, Deligne–Lusztig virtual-character degree
averages (`Sp₂(𝔽_q)` and `Sp₄(𝔽_q)`), Coxeter–Steinberg alternating resolutions, and Mackey /
Lusztig-series scalar-product orthogonality under standard Lean axioms.
-/

public section

open Matrix Polynomial Finset TauCeti LieAlgebra.Symplectic
open scoped BigOperators

namespace LinearAlgebra.SpinCCartanInterop

universe u v

/-! ## Section 1: Symmetrized Cartan bilinear form and reflection orthogonality -/

section SymmetrizedBilinForm

variable {I : Type u}

/-- Diagonal scaling by the symmetrizer `d : I → ℕ` on `I → ℤ`. -/
def symmetrizerScale (A : SymmetrizableDatum I) : (I → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun c i := (A.symmetrizer i : ℤ) * c i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
theorem symmetrizerScale_def (A : SymmetrizableDatum I) :
    (symmetrizerScale A : (I → ℤ) → (I → ℤ)) = fun c i => (A.symmetrizer i : ℤ) * c i := by rfl
@[simp] theorem symmetrizerScale_apply (A : SymmetrizableDatum I) (c : I → ℤ) (i : I) :
    symmetrizerScale A c i = (A.symmetrizer i : ℤ) * c i := by rfl
private def dualSymmetrizedMatrix (A : SymmetrizableDatum I) (K : Type*) [Field K] :
    Matrix I I K := Matrix.of fun i j => (A.cartan i j : K) / (A.symmetrizer j : K)
private theorem dualSymmetrizedMatrix_isSymm (A : SymmetrizableDatum I) (K : Type*)
    [Field K] [CharZero K] : (dualSymmetrizedMatrix A K).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dualSymmetrizedMatrix, Matrix.of_apply]
  have hsym : ((A.symmetrizer i : ℕ) : K) * (A.cartan i j : K) =
      ((A.symmetrizer j : ℕ) : K) * (A.cartan j i : K) := by exact_mod_cast A.symmetrizes i j
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero i))
    (Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero j))]; linear_combination -hsym

variable [Fintype I]

private theorem dotProduct_mulVec_of_isSymm {R : Type*} [CommSemiring R] {M : Matrix I I R}
    (hM : M.IsSymm) (x y : I → R) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
private theorem mulVec_dotProduct_mulVec {R : Type*} [CommSemiring R] (P M Q : Matrix I I R)
    (x y : I → R) : (P *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) = x ⬝ᵥ ((Pᵀ * M * Q) *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
private theorem symmetrizedMatrix_mulVec_apply (A : SymmetrizableDatum I) (i : I) (x : I → ℤ) :
    (A.symmetrizedMatrix *ᵥ x) i = (A.symmetrizer i : ℤ) * ∑ j, A.cartanᵀ j i * x j := by
  simp only [Matrix.mulVec, dotProduct, SymmetrizableDatum.symmetrizedMatrix_apply,
    Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

variable [DecidableEq I]

private theorem single_dotProduct_eq {R : Type*} [Semiring R] (i : I) (v : I → R) :
    (Pi.single i (1 : R)) ⬝ᵥ v = v i := by simp [dotProduct, Pi.single_apply]
/-- The integral symmetric bilinear form attached to `A.symmetrizedMatrix` on `I → ℤ`. -/
def symmetrizedBilinForm (A : SymmetrizableDatum I) : LinearMap.BilinForm ℤ (I → ℤ) :=
  Matrix.toBilin' A.symmetrizedMatrix
theorem symmetrizedBilinForm_def (A : SymmetrizableDatum I) :
    symmetrizedBilinForm A = Matrix.toBilin' A.symmetrizedMatrix := by rfl
@[simp] theorem symmetrizedBilinForm_apply (A : SymmetrizableDatum I) (x y : I → ℤ) :
    symmetrizedBilinForm A x y = x ⬝ᵥ A.symmetrizedMatrix *ᵥ y :=
  Matrix.toBilin'_apply' A.symmetrizedMatrix x y
/-- The symmetrized bilinear form of a symmetrizable Cartan datum is symmetric. -/
theorem symmetrizedBilinForm_isSymm (A : SymmetrizableDatum I) : (symmetrizedBilinForm A).IsSymm :=
  ⟨fun x y => by simp only [symmetrizedBilinForm_apply]
                 exact dotProduct_mulVec_of_isSymm A.isSymm_symmetrizedMatrix x y⟩
theorem symmetrizedBilinForm_symm (A : SymmetrizableDatum I) (x y : I → ℤ) :
    symmetrizedBilinForm A x y = symmetrizedBilinForm A y x :=
      (symmetrizedBilinForm_isSymm A).eq x y
/-- The transpose simple reflection `A.cartanᵀ.columnReflection A.diag i` preserves
`symmetrizedBilinForm A`. -/
theorem symmetrizableDatum_invariantBilinear_refl (A : SymmetrizableDatum I) (i : I) (x y : I → ℤ) :
    symmetrizedBilinForm A
        (A.cartanᵀ.columnReflection A.diag i x) (A.cartanᵀ.columnReflection A.diag i y) =
      symmetrizedBilinForm A x y := by
  rw [Matrix.columnReflection_apply A.cartanᵀ (fun k => A.diag k) i x,
    Matrix.columnReflection_apply A.cartanᵀ (fun k => A.diag k) i y]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 (z : I → ℤ) : symmetrizedBilinForm A (Pi.single i 1) z =
      (A.symmetrizer i : ℤ) * ∑ j, A.cartanᵀ j i * z j := by
    rw [symmetrizedBilinForm_apply, single_dotProduct_eq, symmetrizedMatrix_mulVec_apply]
  have h3 : symmetrizedBilinForm A (Pi.single i 1) (Pi.single i 1) = 2 * (A.symmetrizer i : ℤ) := by
    rw [symmetrizedBilinForm_def, Matrix.toBilin'_single,
      SymmetrizableDatum.symmetrizedMatrix_apply_self]
  rw [symmetrizedBilinForm_symm A x (Pi.single i 1), h1 y, h1 x, h3]; ring
/-- Every element of the transpose column-reflection group preserves `symmetrizedBilinForm A`. -/
theorem symmetrizableDatum_invariantBilinear_group (A : SymmetrizableDatum I)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ A.cartanᵀ.columnReflectionGroup A.diag) (x y : I → ℤ) :
    symmetrizedBilinForm A (w x) (w y) = symmetrizedBilinForm A x y := by
  have hquad (c : I → ℤ) : symmetrizedBilinForm A (w c) (w c) = symmetrizedBilinForm A c c :=
    Matrix.orbit_columnReflectionGroup_subset (A := A.cartanᵀ) (hA := fun k => A.diag k)
      (S := {z | symmetrizedBilinForm A z z = symmetrizedBilinForm A c c})
      (fun i z hz => (symmetrizableDatum_invariantBilinear_refl A i z z).trans hz) rfl ⟨⟨w, hw⟩,
        rfl⟩
  have hpol (u v : I → ℤ) : 2 * symmetrizedBilinForm A u v =
      symmetrizedBilinForm A (u + v) (u + v) - symmetrizedBilinForm A u u -
        symmetrizedBilinForm A v v := by
    simp only [map_add, LinearMap.add_apply, symmetrizedBilinForm_symm A v u]; ring
  have h2 : 2 * symmetrizedBilinForm A (w x) (w y) = 2 * symmetrizedBilinForm A x y := by
    rw [hpol, ← map_add, hquad (x + y), hquad x, hquad y, ← hpol]
  linarith
/-- Matrix orthogonality `(reflMatrix A.cartanᵀ i)ᵀ * B * reflMatrix A.cartanᵀ i = B`. -/
theorem reflMatrix_transpose_mul_symmetrizedMatrix (A : SymmetrizableDatum I) (i : I) :
    (Matrix.reflMatrix A.cartanᵀ i)ᵀ * A.symmetrizedMatrix * Matrix.reflMatrix A.cartanᵀ i =
      A.symmetrizedMatrix := by
  ext a b
  have h := symmetrizableDatum_invariantBilinear_refl A i (Pi.single a 1) (Pi.single b 1)
  rw [symmetrizedBilinForm_apply, symmetrizedBilinForm_apply,
    Matrix.columnReflection_apply_eq_mulVec A.cartanᵀ (fun k => A.diag k),
    Matrix.columnReflection_apply_eq_mulVec A.cartanᵀ (fun k => A.diag k),
    mulVec_dotProduct_mulVec] at h
  simpa [Matrix.mulVec_single, single_dotProduct_eq] using h
/-- `symmetrizerScale A` intertwines the transpose column reflection with the column reflection. -/
theorem columnReflection_symmetrizerScale (A : SymmetrizableDatum I) (i : I) (c : I → ℤ) :
    A.cartan.columnReflection A.diag i (symmetrizerScale A c) =
      symmetrizerScale A (A.cartanᵀ.columnReflection A.diag i c) := by
  ext k; by_cases hk : k = i
  · subst hk; rw [Matrix.columnReflection_apply_same A.cartan A.diag k, symmetrizerScale_apply,
      symmetrizerScale_apply, Matrix.columnReflection_apply_same A.cartanᵀ (fun r => A.diag r) k,
      mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [symmetrizerScale_apply, Matrix.transpose_apply]
    linear_combination c j * A.symmetrizes j k
  · rw [Matrix.columnReflection_apply_of_ne A.cartan A.diag hk, symmetrizerScale_apply,
      symmetrizerScale_apply, Matrix.columnReflection_apply_of_ne A.cartanᵀ (fun r => A.diag r) hk]
/-- The dual symmetrized bilinear form on `I → K` with matrix `A i j / d j`. -/
def dualSymmetrizedBilinForm (A : SymmetrizableDatum I) (K : Type*) [Field K] :
    LinearMap.BilinForm K (I → K) := Matrix.toBilin' (dualSymmetrizedMatrix A K)
@[simp] theorem dualSymmetrizedBilinForm_apply (A : SymmetrizableDatum I) (K : Type*)
    [Field K] (x y : I → K) :
    dualSymmetrizedBilinForm A K x y =
      ∑ i, ∑ j, x i * ((A.cartan i j : K) / (A.symmetrizer j : K)) * y j := by
  change Matrix.toBilin' (dualSymmetrizedMatrix A K) x y = _; rw [Matrix.toBilin'_apply]; rfl
/-- The dual symmetrized bilinear form is symmetric. -/
theorem dualSymmetrizedBilinForm_isSymm (A : SymmetrizableDatum I) (K : Type*)
    [Field K] [CharZero K] : (dualSymmetrizedBilinForm A K).IsSymm :=
  ⟨fun x y => by
    change Matrix.toBilin' (dualSymmetrizedMatrix A K) x y =
      Matrix.toBilin' (dualSymmetrizedMatrix A K) y x
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    exact dotProduct_mulVec_of_isSymm (dualSymmetrizedMatrix_isSymm A K) x y⟩
private theorem reflMatrix_map_mulVec (M : Matrix I I ℤ) (K : Type*) [Field K]
    (i : I) (x : I → K) :
    (Matrix.reflMatrix M i).map (Int.cast : ℤ → K) *ᵥ x =
      x - (∑ j, (M j i : K) * x j) • Pi.single i (1 : K) := by
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.reflMatrix_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hk : k = i
  · subst hk; simp only [↓reduceIte, mul_one, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, sub_mul, Finset.sum_sub_distrib]; congr 1; simp [ite_mul, one_mul, zero_mul]
  · simp [hk, ite_mul, one_mul, zero_mul]
/-- `dualSymmetrizedBilinForm A K` is invariant under `Matrix.reflMatrix A.cartan i`. -/
theorem dualSymmetrizedBilinForm_refl (A : SymmetrizableDatum I) (K : Type*)
    [Field K] [CharZero K] (i : I) (x y : I → K) :
    dualSymmetrizedBilinForm A K
        ((Matrix.reflMatrix A.cartan i).map (Int.cast : ℤ → K) *ᵥ x)
        ((Matrix.reflMatrix A.cartan i).map (Int.cast : ℤ → K) *ᵥ y) =
      dualSymmetrizedBilinForm A K x y := by
  rw [reflMatrix_map_mulVec, reflMatrix_map_mulVec]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hdi : ((A.symmetrizer i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (A.symmetrizer_ne_zero i)
  have hrow (z : I → K) : dualSymmetrizedBilinForm A K (Pi.single i 1) z =
      (∑ j, (A.cartan j i : K) * z j) / (A.symmetrizer i : K) := by
    change Matrix.toBilin' (dualSymmetrizedMatrix A K) (Pi.single i 1) z = _
    rw [Matrix.toBilin'_apply', single_dotProduct_eq, Matrix.mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym := congr_fun (congr_fun (dualSymmetrizedMatrix_isSymm A K) j) i
    simp only [Matrix.transpose_apply, dualSymmetrizedMatrix, Matrix.of_apply] at hsym
    change (A.cartan i j : K) / (A.symmetrizer j : K) * z j = _; rw [hsym, div_mul_eq_mul_div]
  have h3 : dualSymmetrizedBilinForm A K (Pi.single i 1) (Pi.single i 1) =
      2 / (A.symmetrizer i : K) := by
    change Matrix.toBilin' (dualSymmetrizedMatrix A K) (Pi.single i 1) (Pi.single i 1) = _
    rw [Matrix.toBilin'_single]; simp [dualSymmetrizedMatrix]
  rw [(dualSymmetrizedBilinForm_isSymm A K).eq x (Pi.single i 1), hrow y, hrow x, h3]
  field_simp [hdi]; ring
/-- Every element of `A.cartan.columnReflectionGroup A.diag`, cast to `K`, preserves
`dualSymmetrizedBilinForm A K`. -/
theorem dualSymmetrizedBilinForm_group (A : SymmetrizableDatum I) (K : Type*)
    [Field K] [CharZero K] {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ A.cartan.columnReflectionGroup A.diag) (x y : I → K) :
    dualSymmetrizedBilinForm A K
        ((LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ))).map (Int.cast : ℤ → K) *ᵥ x)
        ((LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ))).map (Int.cast : ℤ → K) *ᵥ y) =
      dualSymmetrizedBilinForm A K x y := by
  let castV : (I → ℤ) → (I → K) := fun c i => (c i : K)
  let W : Matrix I I K := (LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ))).map (Int.cast : ℤ → K)
  have hquad (c : I → ℤ) : dualSymmetrizedBilinForm A K (castV (w c)) (castV (w c)) =
      dualSymmetrizedBilinForm A K (castV c) (castV c) :=
    Matrix.orbit_columnReflectionGroup_subset (A := A.cartan) (hA := A.diag)
      (S := {z | dualSymmetrizedBilinForm A K (castV z) (castV z) =
        dualSymmetrizedBilinForm A K (castV c) (castV c)})
      (fun i z hz => by
        have hc : castV (A.cartan.columnReflection A.diag i z) =
            (Matrix.reflMatrix A.cartan i).map (Int.cast : ℤ → K) *ᵥ castV z := by
          ext k; simp [castV, Matrix.columnReflection_apply_eq_mulVec, Matrix.mulVec, dotProduct]
        change dualSymmetrizedBilinForm A K (castV (A.cartan.columnReflection A.diag i z)) _ = _
        rw [hc, dualSymmetrizedBilinForm_refl]; exact hz) rfl ⟨⟨w, hw⟩, rfl⟩
  have hW_cast (c : I → ℤ) : W *ᵥ castV c = castV (w c) := by
    ext k; have hw_eq : (w c) k = (LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ)) *ᵥ c) k := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    simp [W, castV, hw_eq, Matrix.mulVec, dotProduct]
  have hpol (u v : I → K) : (2 : K) * dualSymmetrizedBilinForm A K u v =
      dualSymmetrizedBilinForm A K (u + v) (u + v) - dualSymmetrizedBilinForm A K u u -
        dualSymmetrizedBilinForm A K v v := by
    simp only [map_add, LinearMap.add_apply, (dualSymmetrizedBilinForm_isSymm A K).eq v u]; ring
  have hmat : Wᵀ * dualSymmetrizedMatrix A K * W = dualSymmetrizedMatrix A K := by
    ext a b
    have hs (r : I) : castV (Pi.single r (1 : ℤ)) = Pi.single r (1 : K) := by
      ext j; by_cases h : j = r <;> simp [castV, h]
    have hadd (u v : I → ℤ) : castV (u + v) = castV u + castV v := funext fun i => Int.cast_add _ _
    have hab : dualSymmetrizedBilinForm A K (W *ᵥ Pi.single a 1) (W *ᵥ Pi.single b 1) =
        dualSymmetrizedBilinForm A K (Pi.single a 1) (Pi.single b 1) := by
      rw [← hs a, ← hs b, hW_cast, hW_cast]
      exact mul_left_cancel₀ (two_ne_zero (α := K)) <| by
        rw [hpol, ← hadd, ← map_add, hquad _, hquad _, hquad _, hadd, ← hpol]
    change Matrix.toBilin' (dualSymmetrizedMatrix A K) _ _ =
      Matrix.toBilin' (dualSymmetrizedMatrix A K) _ _ at hab
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_single, mulVec_dotProduct_mulVec] at hab
    simpa [Matrix.mulVec_single, single_dotProduct_eq] using hab
  change Matrix.toBilin' (dualSymmetrizedMatrix A K) (W *ᵥ x) (W *ᵥ y) =
    Matrix.toBilin' (dualSymmetrizedMatrix A K) x y
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', mulVec_dotProduct_mulVec, hmat]
private theorem reflMatrix_eq_vecMulVec_sub_scalar (A : Matrix I I ℤ) (i : I) :
    Matrix.reflMatrix A i =
      Matrix.vecMulVec (-(Pi.single i (1 : ℤ))) (fun j => A j i) - Matrix.scalar I (-1) := by
  ext k j; simp only [Matrix.reflMatrix_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Pi.neg_apply, Pi.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hkj : k = j <;> by_cases hki : k = i <;> simp_all; ring
/-- Characteristic polynomial of any simple-reflection matrix `reflMatrix A i` with `A i i = 2`. -/
theorem charpoly_reflMatrix (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) :
    (Matrix.reflMatrix A i).charpoly = (X + 1) * (X - 1) ^ (Fintype.card I - 1) := by
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [reflMatrix_eq_vecMulVec_sub_scalar, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec,
    show (-(Pi.single i (1 : ℤ))) ⬝ᵥ (fun j => A j i) = -2 by
      rw [neg_dotProduct, single_dotProduct_eq, hii],
    Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.smul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, map_neg, map_one, ← sub_eq_add_neg,
    show (X - 1 : ℤ[X]) ^ Fintype.card I = (X - 1) * (X - 1) ^ (Fintype.card I - 1) by
      conv_lhs => rw [show Fintype.card I = (Fintype.card I - 1) + 1 by omega]
      rw [pow_succ']]
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]; ring
/-- Every Cartan simple-reflection matrix with `A i i = 2` has determinant `-1`. -/
theorem det_reflMatrix (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) :
    (Matrix.reflMatrix A i).det = -1 := by
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have heval := Matrix.eval_charpoly (Matrix.reflMatrix A i) 0
  rw [charpoly_reflMatrix A i hii, map_zero, zero_sub, Matrix.det_neg,
    show (-1 : ℤ) ^ Fintype.card I = (-1 : ℤ) * (-1 : ℤ) ^ (Fintype.card I - 1) by
      conv_lhs => rw [show Fintype.card I = (Fintype.card I - 1) + 1 by omega]
      rw [pow_succ']] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, zero_add, zero_sub, one_mul] at heval
  linarith [mul_left_cancel₀ (pow_ne_zero (Fintype.card I - 1) (by decide : (-1 : ℤ) ≠ 0))
    (show (-1 : ℤ) ^ (Fintype.card I - 1) * (1 : ℤ) =
      (-1 : ℤ) ^ (Fintype.card I - 1) * (-((Matrix.reflMatrix A i).det)) by linarith)]

end SymmetrizedBilinForm

/-! ## Section 2: Type-`Cₙ` symmetrizable datum and bridge to `LieAlgebra.Symplectic.diagCartan` -/

section SymplecticCartanBridge

/-- The canonical symmetrizable Cartan datum of type `Cₙ` (`CartanMatrix.C n`) with symmetrizer
`d i = 2` for `i + 1 < n` and `d (n - 1) = 1`. -/
def symplecticCartanDatum (n : ℕ) : SymmetrizableDatum (Fin n) where
  cartan := CartanMatrix.C n
  diag := CartanMatrix.C_diag n
  offDiag_nonpos := CartanMatrix.C_off_diag_nonpos n
  zero_comm i j := by
    simp only [CartanMatrix.C, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> simp_all
  symmetrizer i := if i.val + 1 < n then 2 else 1
  symmetrizer_pos i := by split_ifs <;> decide
  symmetrizes i j := by
    simp only [CartanMatrix.C, Matrix.of_apply]; have hi := i.isLt; have hj := j.isLt
    by_cases hij : i = j
    · subst hij; rfl
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> omega
@[simp] theorem symplecticCartanDatum_cartan (n : ℕ) :
    (symplecticCartanDatum n).cartan = CartanMatrix.C n := by rfl
@[simp] theorem symplecticCartanDatum_symmetrizer (n : ℕ) (i : Fin n) :
    (symplecticCartanDatum n).symmetrizer i = if i.val + 1 < n then 2 else 1 := by rfl
private def corootCoordMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun k i =>
    if k = i then 1 else if i.val + 1 < n ∧ k.val = i.val + 1 then -1 else 0
private def corootToDiagCoord {R : Type*} [Ring R] {n : ℕ} (c : Fin n → R) (k : Fin n) : R :=
  if _hk : k.val = 0 then c k else c k - c ⟨k.val - 1, by omega⟩
private theorem corootCoordMatrix_apply_eq (n : ℕ) (k i : Fin n) :
    corootCoordMatrix n k i =
      (if i = k then (1 : ℤ) else 0) -
      (if hk : k.val = 0 then 0 else if i = ⟨k.val - 1, by omega⟩ then 1 else 0) := by
  simp only [corootCoordMatrix, Matrix.of_apply]; have hk := k.isLt; have hi := i.isLt
  have h1 : (k = i) ↔ k.val = i.val := Fin.ext_iff
  have h2 : (i = k) ↔ i.val = k.val := Fin.ext_iff
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceDIte, sub_zero, h1, h2]
    by_cases hki : k.val = i.val <;> simp [eq_comm]
  · have h3 : (i = ⟨k.val - 1, by omega⟩) ↔ i.val = k.val - 1 := Fin.ext_iff
    simp only [h0, ↓reduceDIte, h1, h2, h3]
    split_ifs <;> first | (exfalso; omega) | norm_num
private theorem corootCoordMatrix_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (k : Fin n) :
    ((corootCoordMatrix n).map (Int.cast : ℤ → R) *ᵥ c) k = corootToDiagCoord c k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, corootCoordMatrix_apply_eq,
    Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have hdelta (a : Fin n) :
      ∑ i : Fin n, ((if i = a then (1 : ℤ) else 0 : ℤ) : R) * c i = c a := by
    rw [Finset.sum_congr rfl fun i _ => show ((if i = a then (1 : ℤ) else 0 : ℤ) : R) * c i =
        if i = a then c i else 0 by split_ifs <;> simp, Finset.sum_ite_eq' Finset.univ a]; simp
  rw [hdelta k, corootToDiagCoord]; split_ifs with h0
  · simp
  · rw [hdelta ⟨k.val - 1, by omega⟩]
private theorem two_smul_corootCoordMatrix_transpose_mul (n : ℕ) :
    (2 : ℤ) • ((corootCoordMatrix n)ᵀ * corootCoordMatrix n) =
      (symplecticCartanDatum n).symmetrizedMatrix := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, corootCoordMatrix,
    Matrix.of_apply, zsmul_eq_mul, Int.cast_ofNat, SymmetrizableDatum.symmetrizedMatrix_apply,
    symplecticCartanDatum_symmetrizer, symplecticCartanDatum_cartan,
    CartanMatrix.C]
  have hcol (a k : Fin n) :
      (if k = a then (1 : ℤ) else if a.val + 1 < n ∧ k.val = a.val + 1 then -1 else 0) =
        (if k = a then 1 else 0) -
        (if ha : a.val + 1 < n then (if k = ⟨a.val + 1, ha⟩ then 1 else 0) else 0) := by
    have ha := a.isLt; have hk := k.isLt; split_ifs <;> simp_all [Fin.ext_iff]
  have hdelta (a b : Fin n) :
      ∑ k : Fin n, (if k = a then (1 : ℤ) else 0) * (if k = b then (1 : ℤ) else 0) =
        if a = b then 1 else 0 := by
    rw [Finset.sum_congr rfl fun k _ => show
        (if k = a then (1 : ℤ) else 0) * (if k = b then (1 : ℤ) else 0) =
          if k = a then (if a = b then 1 else 0) else 0 by split_ifs <;> simp_all,
      Finset.sum_ite_eq' Finset.univ a]; simp
  simp_rw [hcol, sub_mul, mul_sub, Finset.sum_sub_distrib, hdelta]
  have hi := i.isLt; have hj := j.isLt
  have hval (a b : Fin n) : (a = b) ↔ a.val = b.val := Fin.ext_iff
  by_cases h1 : i.val + 1 < n <;> by_cases h2 : j.val + 1 < n
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, hdelta]; simp only [hval]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mul_zero, sub_zero, Finset.sum_const_zero, hdelta]
    simp only [hval]; split_ifs <;> first | (exfalso; omega) | norm_num
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, zero_mul, sub_zero, Finset.sum_const_zero, hdelta]
    simp only [hval]; split_ifs <;> first | (exfalso; omega) | norm_num
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero,
      hval]
    split_ifs <;> first | (exfalso; omega) | norm_num
/-- Exact sum-of-squares expansion of the symmetrized Cartan quadratic form of type `Cₙ`. -/
theorem symplecticCartan_quadForm_eq_sum_sq (n : ℕ) (x : Fin n → ℤ) :
    x ⬝ᵥ (symplecticCartanDatum n).symmetrizedMatrix *ᵥ x =
      2 * ∑ k : Fin n,
        (if _hk : k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩) ^ 2 := by
  rw [← two_smul_corootCoordMatrix_transpose_mul n, Matrix.smul_mulVec, dotProduct_smul,
    zsmul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  congr 1; simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ => ?_
  have h := corootCoordMatrix_mulVec (R := ℤ) x k
  rw [show (corootCoordMatrix n).map (Int.cast : ℤ → ℤ) = corootCoordMatrix n by ext a b; simp] at h
  rw [h, corootToDiagCoord, sq]
/-- The symmetrized Cartan matrix of type `Cₙ` is positive definite. -/
theorem symplecticCartan_symmetrizedMatrix_posDef (n : ℕ) :
    (symplecticCartanDatum n).symmetrizedMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(symplecticCartanDatum n).isSymm_symmetrizedMatrix, fun x hx => ?_⟩
  rw [star_trivial, symplecticCartan_quadForm_eq_sum_sq]
  let d : Fin n → ℤ := fun k => if _hk : k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩
  suffices hne : ∃ k : Fin n, d k ≠ 0 by
    obtain ⟨k₀, hk₀⟩ := hne
    linarith [Finset.sum_pos' (fun k _ => sq_nonneg (d k))
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩]
  by_contra hall; push Not at hall
  have hzero : ∀ m : ℕ, ∀ (hm : m < n), x ⟨m, hm⟩ = 0 := fun m => by
    induction m with
    | zero => intro hm; simpa [d] using hall ⟨0, hm⟩
    | succ m ih =>
      intro hm; have hs := hall ⟨m + 1, hm⟩
      simp only [d, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hs
      linarith [ih (Nat.lt_of_succ_lt hm)]
  exact hx (funext fun k => hzero k.val k.isLt)
/-- The type-`Cₙ` Cartan matrix `CartanMatrix.C n` extends to the positive-definite symmetrizable
Cartan datum `symplecticCartanDatum n` with symmetrizer `2` on short roots and `1` on the long
root. -/
theorem symplecticCartan_symmetrizableDatum (n : ℕ) :
    (symplecticCartanDatum n).cartan = CartanMatrix.C n ∧
    (∀ i : Fin n, (symplecticCartanDatum n).symmetrizer i = if i.val + 1 < n then 2 else 1) ∧
    (symplecticCartanDatum n).symmetrizedMatrix.PosDef :=
  ⟨symplecticCartanDatum_cartan n, symplecticCartanDatum_symmetrizer n,
    symplecticCartan_symmetrizedMatrix_posDef n⟩
/-- `CartanMatrix.C n` is a finite-type Cartan matrix for every `n : ℕ`. -/
theorem isFiniteCartan_cartanMatrix_C (n : ℕ) : (CartanMatrix.C n).IsFiniteCartan where
  diag := CartanMatrix.C_diag n
  offDiag_nonpos := CartanMatrix.C_off_diag_nonpos n
  zero_comm := (symplecticCartanDatum n).zero_comm
  exists_posDef :=
    ⟨fun i => ((symplecticCartanDatum n).symmetrizer i : ℤ),
      fun i => Nat.cast_pos.mpr ((symplecticCartanDatum n).symmetrizer_pos i), by
        rw [← symplecticCartanDatum_cartan n,
          ← SymmetrizableDatum.symmetrizedMatrix_eq_diagonal_mul]
        exact symplecticCartan_symmetrizedMatrix_posDef n⟩
/-- The canonical pairing `αᵢ(hⱼ)` on `diagCartan n K` equals `(CartanMatrix.C n) i j`. -/
theorem symplecticCartan_pairing_eq_cartan (n : ℕ) (K : Type*) [Field K]
    (i j : Fin n) :
    simpleRoot n K i (simpleCoroot n K j) =
      ((symplecticCartanDatum n).cartan i j : K) := by
  simp only [symplecticCartanDatum_cartan, CartanMatrix.C, Matrix.of_apply]
  have hi := i.isLt; have hj := j.isLt
  have hfin (a b : Fin n) : (if a = b then (1 : K) else 0) = if a.val = b.val then 1 else 0 := by
    simp [Fin.ext_iff]
  have hval : (i = j) ↔ i.val = j.val := Fin.ext_iff
  by_cases hlt_i : i.val + 1 < n <;> by_cases hlt_j : j.val + 1 < n
  · rw [simpleRoot_of_lt n K hlt_i, simpleCoroot_of_lt n K hlt_j]
    simp only [LinearMap.sub_apply, map_sub, eps_cartanGenDiag, hfin, hval]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [simpleRoot_of_lt n K hlt_i, simpleCoroot_of_not_lt n K hlt_j]
    simp only [LinearMap.sub_apply, eps_cartanGenDiag, hfin, hval]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [simpleRoot_of_not_lt n K hlt_i, simpleCoroot_of_lt n K hlt_j]
    simp only [LinearMap.smul_apply, map_sub, eps_cartanGenDiag, smul_eq_mul, hfin, hval]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [simpleRoot_of_not_lt n K hlt_i, simpleCoroot_of_not_lt n K hlt_j]
    have hij : i = j := Fin.ext (by omega); subst hij; simp
/-- Explicit diagonal coordinates of `simpleCoroot n K i` under `(diagCartanEquiv n K).symm`. -/
theorem diagCartanEquiv_symm_simpleCoroot (n : ℕ) (K : Type*) [Field K]
    (i k : Fin n) :
    (diagCartanEquiv n K).symm (simpleCoroot n K i) k =
      if k = i then 1 else if i.val + 1 < n ∧ k.val = i.val + 1 then -1 else 0 := by
  have hgen (a : Fin n) :
      (diagCartanEquiv n K).symm (cartanGenDiag n K a) k = if k = a then 1 else 0 := by
    rw [← diagCartanEquiv_single n K a, LinearEquiv.symm_apply_apply, Pi.single_apply]
  by_cases hi : i.val + 1 < n
  · rw [simpleCoroot_of_lt n K hi, map_sub, Pi.sub_apply, hgen, hgen]
    have hk := k.isLt; split_ifs <;> simp_all [Fin.ext_iff]
  · rw [simpleCoroot_of_not_lt n K hi, hgen]; simp [hi]
private theorem diagCartanEquiv_symm_sum_simpleCoroot (n : ℕ) (K : Type*)
    [Field K] (c : Fin n → K) (k : Fin n) :
    (diagCartanEquiv n K).symm (∑ i : Fin n, c i • simpleCoroot n K i) k =
      corootToDiagCoord c k := by
  rw [map_sum, ← corootCoordMatrix_mulVec c k]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    diagCartanEquiv_symm_simpleCoroot, Matrix.mulVec, dotProduct, Matrix.map_apply,
    corootCoordMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hki : k = i
  · simp [hki]
  · by_cases h2 : i.val + 1 < n ∧ k.val = i.val + 1 <;> simp [hki, h2]
private theorem fin_Iic_insert_pred {n : ℕ} (k : Fin n) (_hk : k.val ≠ 0) :
    Finset.Iic k = insert k (Finset.Iic ⟨k.val - 1, by omega⟩) := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]; omega
/-- Simple-coroot coordinate equivalence `(Fin n → K) ≃ₗ[K] diagCartan n K` sending
`c ↦ ∑ i, c i • simpleCoroot n K i`. -/
def symplecticSimpleCorootEquiv (n : ℕ) (K : Type*) [Field K] :
    (Fin n → K) ≃ₗ[K] diagCartan n K where
  toFun c := ∑ i : Fin n, c i • simpleCoroot n K i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
  invFun h k := ∑ j ∈ Finset.Iic k, (diagCartanEquiv n K).symm h j
  left_inv c := by
    ext k; simp only [diagCartanEquiv_symm_sum_simpleCoroot]
    have ht : ∀ m : ℕ, ∀ (hm : m < n),
        ∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin n), corootToDiagCoord c j = c ⟨m, hm⟩ := fun m => by
      induction m with
      | zero =>
        intro hm; rw [show Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} by
          ext j; simp [Fin.ext_iff, Fin.le_iff_val_le_val], Finset.sum_singleton, corootToDiagCoord]
        simp
      | succ m ih =>
        intro hm
        rw [show Finset.Iic (⟨m + 1, hm⟩ : Fin n) =
            insert ⟨m + 1, hm⟩ (Finset.Iic ⟨m, Nat.lt_of_succ_lt hm⟩) by
              simpa using fin_Iic_insert_pred (⟨m + 1, hm⟩ : Fin n) (Nat.succ_ne_zero m),
          Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ih (Nat.lt_of_succ_lt hm),
          corootToDiagCoord]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; ring
    exact ht k.val k.isLt
  right_inv h := by
    apply (diagCartanEquiv n K).symm.injective
    ext k; rw [diagCartanEquiv_symm_sum_simpleCoroot, corootToDiagCoord]; dsimp only
    split_ifs with hk0
    · simp [show Finset.Iic k = {k} by ext j; simp [Fin.ext_iff, Fin.le_iff_val_le_val, hk0]]
    · rw [fin_Iic_insert_pred k hk0,
        Finset.sum_insert (by simp only [Finset.mem_Iic, Fin.le_iff_val_le_val]; omega)]; ring
@[simp] theorem symplecticSimpleCorootEquiv_apply (n : ℕ) (K : Type*) [Field K]
    (c : Fin n → K) :
    symplecticSimpleCorootEquiv n K c = ∑ i : Fin n, c i • simpleCoroot n K i := by rfl
@[simp] theorem symplecticSimpleCorootEquiv_symm_apply (n : ℕ) (K : Type*) [Field K]
    (h : diagCartan n K) (k : Fin n) :
    (symplecticSimpleCorootEquiv n K).symm h k =
      ∑ j ∈ Finset.Iic k, (diagCartanEquiv n K).symm h j := by rfl
/-- Diagonal coordinates of `symplecticSimpleCorootEquiv n K c` are first differences. -/
theorem diagCartanEquiv_symm_symplecticSimpleCorootEquiv (n : ℕ) (K : Type*)
    [Field K] (c : Fin n → K) (k : Fin n) :
    (diagCartanEquiv n K).symm (symplecticSimpleCorootEquiv n K c) k =
      if _hk : k.val = 0 then c k else c k - c ⟨k.val - 1, by omega⟩ := by
  rw [symplecticSimpleCorootEquiv_apply, diagCartanEquiv_symm_sum_simpleCoroot, corootToDiagCoord]
/-- Geometric simple reflection `h ↦ h - αᵢ(h) • hᵢ` on `diagCartan n K`. -/
def symplecticCartanReflection (n : ℕ) (K : Type*) [Field K] (i : Fin n) :
    diagCartan n K →ₗ[K] diagCartan n K where
  toFun h := h - simpleRoot n K i h • simpleCoroot n K i
  map_add' _ _ := by simp only [map_add, add_smul]; abel
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
@[simp] theorem symplecticCartanReflection_apply (n : ℕ) (K : Type*) [Field K]
    (i : Fin n) (h : diagCartan n K) :
    symplecticCartanReflection n K i h = h - simpleRoot n K i h • simpleCoroot n K i := by rfl
/-- `symplecticSimpleCorootEquiv` intertwines the transpose column reflection of
`symplecticCartanDatum n` with the geometric reflection on `diagCartan n K`. -/
theorem symplecticSimpleCorootEquiv_columnReflection (n : ℕ) (K : Type*)
    [Field K] (i : Fin n) (c : Fin n → ℤ) :
    symplecticSimpleCorootEquiv n K
        (fun k =>
          ((symplecticCartanDatum n).cartanᵀ.columnReflection
            (symplecticCartanDatum n).diag i c k : K)) =
      symplecticCartanReflection n K i (symplecticSimpleCorootEquiv n K (fun k => (c k : K))) := by
  rw [symplecticSimpleCorootEquiv_apply, symplecticSimpleCorootEquiv_apply,
    symplecticCartanReflection_apply, map_sum]
  simp only [map_smul, smul_eq_mul, symplecticCartan_pairing_eq_cartan]
  have hzsmul (z : ℤ) (v : diagCartan n K) : (z : K) • v = z • v := Int.cast_smul_eq_zsmul K z v
  rw [Finset.sum_congr rfl fun k _ => hzsmul _ _, Matrix.sum_columnReflection_smul
    (symplecticCartanDatum n).cartanᵀ
    (fun k => (symplecticCartanDatum n).diag k) (simpleCoroot n K) i c]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => (hzsmul _ _).symm
  · rw [← hzsmul]; congr 1
    simp only [Int.cast_sum, Int.cast_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
/-- For `i + 1 < n`, `symplecticCartanReflection n K i` swaps diagonal coordinates `i`, `i + 1`. -/
theorem diagCartanEquiv_symm_symplecticCartanReflection_of_lt (n : ℕ) (K : Type*)
    [Field K] {i : Fin n} (hi : i.val + 1 < n) (h : diagCartan n K) (k : Fin n) :
    (diagCartanEquiv n K).symm (symplecticCartanReflection n K i h) k =
      if k = i then (diagCartanEquiv n K).symm h ⟨i.val + 1, hi⟩
      else if k = ⟨i.val + 1, hi⟩ then (diagCartanEquiv n K).symm h i
      else (diagCartanEquiv n K).symm h k := by
  rw [symplecticCartanReflection_apply, map_sub, Pi.sub_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, simpleRoot_of_lt n K hi, LinearMap.sub_apply, diagCartanEquiv_symm_simpleCoroot]
  simp only [eps_apply, ← diagCartanEquiv_symm_apply]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hks : k = ⟨i.val + 1, hi⟩
    · subst hks; simp only [hki, ↓reduceIte, hi, and_self, mul_neg, mul_one, sub_neg_eq_add]; ring
    · simp [hki, hks, show k.val ≠ i.val + 1 from fun hv => hks (Fin.ext hv)]
/-- For the long simple root `i = n - 1`, `symplecticCartanReflection n K i` negates coord `i`. -/
theorem diagCartanEquiv_symm_symplecticCartanReflection_last (n : ℕ) (K : Type*)
    [Field K] {i : Fin n} (hi : ¬i.val + 1 < n) (h : diagCartan n K) (k : Fin n) :
    (diagCartanEquiv n K).symm (symplecticCartanReflection n K i h) k =
      if k = i then -(diagCartanEquiv n K).symm h i else (diagCartanEquiv n K).symm h k := by
  rw [symplecticCartanReflection_apply, map_sub, Pi.sub_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, simpleRoot_of_not_lt n K hi, LinearMap.smul_apply, smul_eq_mul,
    diagCartanEquiv_symm_simpleCoroot]
  simp only [eps_apply, ← diagCartanEquiv_symm_apply]
  by_cases hki : k = i
  · subst hki; simp; ring
  · simp [hki, hi]
/-- The standard diagonal bilinear form `2 * ∑ k, d₁ k * d₂ k` on `diagCartan n K`. -/
def symplecticDiagBilinForm (n : ℕ) (K : Type*) [Field K] :
    LinearMap.BilinForm K (diagCartan n K) :=
  LinearMap.mk₂ K
    (fun h₁ h₂ => 2 * ∑ k : Fin n,
      (diagCartanEquiv n K).symm h₁ k * (diagCartanEquiv n K).symm h₂ k)
    (fun _ _ _ => by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ => by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add])
    (fun _ _ _ => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])
@[simp] theorem symplecticDiagBilinForm_apply (n : ℕ) (K : Type*) [Field K]
    (h₁ h₂ : diagCartan n K) :
    symplecticDiagBilinForm n K h₁ h₂ =
      2 * ∑ k : Fin n, (diagCartanEquiv n K).symm h₁ k * (diagCartanEquiv n K).symm h₂ k := by rfl
/-- Pulling `symplecticDiagBilinForm n K` back along `symplecticSimpleCorootEquiv n K` recovers
`symmetrizedBilinForm (symplecticCartanDatum n)`. -/
theorem symplecticDiagBilinForm_symplecticSimpleCorootEquiv (n : ℕ) (K : Type*)
    [Field K] (x y : Fin n → ℤ) :
    symplecticDiagBilinForm n K
        (symplecticSimpleCorootEquiv n K (fun i => (x i : K)))
        (symplecticSimpleCorootEquiv n K (fun i => (y i : K))) =
      (symmetrizedBilinForm (symplecticCartanDatum n) x y : K) := by
  rw [symplecticDiagBilinForm_apply, symmetrizedBilinForm_apply,
    ← two_smul_corootCoordMatrix_transpose_mul n, Matrix.smul_mulVec, dotProduct_smul,
    zsmul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  simp only [Int.cast_mul, Int.cast_ofNat, dotProduct, Int.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have h1 (z : Fin n → ℤ) : (diagCartanEquiv n K).symm
      (symplecticSimpleCorootEquiv n K (fun i => (z i : K))) k =
      ((corootCoordMatrix n *ᵥ z) k : K) := by
    rw [symplecticSimpleCorootEquiv_apply, diagCartanEquiv_symm_sum_simpleCoroot,
      ← corootCoordMatrix_mulVec (R := K)]; simp [Matrix.mulVec, dotProduct]
  rw [h1 x, h1 y]

end SymplecticCartanBridge

/-! ## Section 3: `w`-Twisted maximal-torus order polynomials and split-rank signs -/

section WeylTorusOrderPoly

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The `w`-twisted maximal-torus order polynomial `|T_w(𝔽_q)| = det(q I - w) = charpoly(w)`. -/
noncomputable def weylTorusOrderPoly (w : Matrix I I ℤ) : Polynomial ℤ := w.charpoly
/-- The `w`-twisted maximal-torus order polynomial of `w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)`. -/
noncomputable def weylTorusOrderPolyLin (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : Polynomial ℤ :=
  weylTorusOrderPoly (LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ)))
theorem weylTorusOrderPoly_def (w : Matrix I I ℤ) : weylTorusOrderPoly w = w.charpoly := by rfl
theorem weylTorusOrderPolyLin_def (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) :
    weylTorusOrderPolyLin w = (LinearMap.toMatrix' (w : (I → ℤ) →ₗ[ℤ] (I → ℤ))).charpoly := by rfl
theorem weylTorusOrderPoly_monic (w : Matrix I I ℤ) : (weylTorusOrderPoly w).Monic :=
  w.charpoly_monic
theorem weylTorusOrderPoly_natDegree (w : Matrix I I ℤ) :
    (weylTorusOrderPoly w).natDegree = Fintype.card I := w.charpoly_natDegree_eq_dim
@[simp] theorem weylTorusOrderPoly_one :
    weylTorusOrderPoly (1 : Matrix I I ℤ) = (X - 1) ^ Fintype.card I := Matrix.charpoly_one
@[simp] theorem weylTorusOrderPoly_neg_one :
    weylTorusOrderPoly (-1 : Matrix I I ℤ) = (X + 1) ^ Fintype.card I := by
  rw [weylTorusOrderPoly_def]
  have hneg : (-1 : Matrix I I ℤ) = Matrix.diagonal (fun _ : I => (-1 : ℤ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hneg, Matrix.charpoly_diagonal]; simp [sub_eq_add_neg]
/-- Conjugacy invariance of `weylTorusOrderPoly` under `GL(I, ℤ)`. -/
theorem weylTorusOrderPoly_conj (g : (Matrix I I ℤ)ˣ) (w : Matrix I I ℤ) :
    weylTorusOrderPoly ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)) =
      weylTorusOrderPoly w := Matrix.charpoly_units_conj g w
/-- Explicit formula `(X + 1) * (X - 1)^(|I| - 1)` for a Cartan simple reflection. -/
theorem weylTorusOrderPoly_reflMatrix (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) :
    weylTorusOrderPoly (Matrix.reflMatrix A i) =
      (X + 1) * (X - 1) ^ (Fintype.card I - 1) := charpoly_reflMatrix A i hii
/-- Evaluation of `weylTorusOrderPoly w` at an arbitrary integer `q`. -/
theorem weylTorusOrderPoly_eval (w : Matrix I I ℤ) (q : ℤ) :
    (weylTorusOrderPoly w).eval q = (Matrix.scalar I q - w).det := Matrix.eval_charpoly w q
/-- Power evaluation `|T_w(𝔽_{p^r})| = det(p^r I - w)` (in particular for prime powers `p^r`). -/
theorem weylTorusOrderPoly_eval_primePower (p r : ℕ) (w : Matrix I I ℤ) :
    (weylTorusOrderPoly w).eval ((p : ℤ) ^ r) = (Matrix.scalar I ((p : ℤ) ^ r) - w).det :=
  Matrix.eval_charpoly w ((p : ℤ) ^ r)
/-- Equivalent `q • 1 - w` determinant form at any power `p^r`. -/
theorem weylTorusOrderPoly_eval_primePower_smul (p r : ℕ) (w : Matrix I I ℤ) :
    (weylTorusOrderPoly w).eval ((p : ℤ) ^ r) = (((p : ℤ) ^ r) • (1 : Matrix I I ℤ) - w).det := by
  rw [weylTorusOrderPoly_eval_primePower p r w]; congr 1; ext i j; simp
/-- For any finite-order integer matrix `w` (`w ^ m = 1`, `0 < m`) and `q ≥ 2`, the
`w`-twisted torus order `(weylTorusOrderPoly w).eval q` is strictly positive. -/
theorem weylTorusOrderPoly_eval_pos_of_pow_eq_one (w : Matrix I I ℤ) {m : ℕ} (hm : 0 < m)
    (hwm : w ^ m = 1) {q : ℤ} (hq : 2 ≤ q) :
    0 < (weylTorusOrderPoly w).eval q := by
  by_cases hI : IsEmpty I
  · rw [show weylTorusOrderPoly w = 1 from Matrix.charpoly_isEmpty, Polynomial.eval_one]; decide
  · rw [not_isEmpty_iff] at hI
    let wR : Matrix I I ℝ := w.map (Int.cast : ℤ → ℝ)
    let p : Polynomial ℝ := (weylTorusOrderPoly w).map (Int.castRingHom ℝ)
    have hp_eq : p = wR.charpoly := (Matrix.charpoly_map w (Int.castRingHom ℝ)).symm
    have hno_root : ∀ μ : ℝ, 1 < μ → p.eval μ ≠ 0 := by
      intro μ hμ hroot; rw [hp_eq, Matrix.eval_charpoly] at hroot
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
      have heig : wR *ᵥ v = μ • v := by
        rw [Matrix.sub_mulVec, show Matrix.scalar I μ *ᵥ v = μ • v by
          ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal], sub_eq_zero] at hv_eq
        exact hv_eq.symm
      have hpow : ∀ k : ℕ, (wR ^ k) *ᵥ v = (μ ^ k) • v := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
            mul_comm, pow_succ']
      have hwRm : wR ^ m = 1 := by
        simpa [wR, hwm] using (((Int.castRingHom ℝ).mapMatrix).map_pow w m).symm
      have hvm := hpow m; rw [hwRm, Matrix.one_mulVec] at hvm
      have hμm : μ ^ m = 1 := by
        rcases smul_eq_zero.mp (show (1 - μ ^ m) • v = 0 by
          rw [sub_smul, one_smul, ← hvm, sub_self]) with h1 | h2
        · linarith
        · exact absurd h2 hv_ne
      linarith [one_lt_pow₀ hμ (Nat.ne_of_gt hm)]
    have hmonic : p.Monic := (weylTorusOrderPoly_monic w).map (Int.castRingHom ℝ)
    have hdeg_pos : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hp_eq, Matrix.charpoly_natDegree_eq_dim]
      exact Nat.cast_pos.mpr Fintype.card_pos
    have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos
      (by simp [hmonic.leadingCoeff])
    obtain ⟨b, hqb, hbpos⟩ :=
      ((Filter.eventually_ge_atTop (q : ℝ)).and (htend.eventually_gt_atTop 0)).exists
    have hq_pos_R : 0 < p.eval (q : ℝ) := by
      by_contra hle; push Not at hle
      obtain ⟨μ, ⟨hqμ, _⟩, hμ0⟩ :=
        intermediate_value_Icc hqb p.continuous.continuousOn ⟨hle, hbpos.le⟩
      exact hno_root μ (lt_of_lt_of_le (by exact_mod_cast (by omega : (1 : ℤ) < q)) hqμ) hμ0
    rw [show p.eval (q : ℝ) = (((weylTorusOrderPoly w).eval q : ℤ) : ℝ) by
      simp [p, Polynomial.eval_map]] at hq_pos_R
    exact_mod_cast hq_pos_R
/-- Strict positivity of `|T_w(𝔽_{p^r})|` for any prime `p`, positive `r`, and finite-order `w`. -/
theorem weylTorusOrderPoly_eval_primePower_pos_of_pow_eq_one (w : Matrix I I ℤ)
    {m : ℕ} (hm : 0 < m) (hwm : w ^ m = 1) {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    0 < (weylTorusOrderPoly w).eval ((p : ℤ) ^ r) :=
  weylTorusOrderPoly_eval_pos_of_pow_eq_one w hm hwm <| by
    exact_mod_cast le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt hr) p)
/-- The `𝔽_q`-split rank of the `w`-twisted maximal torus, `dim_ℚ ker(1 - w_ℚ)`. -/
noncomputable def twistedTorusSplitRank (w : Matrix I I ℤ) : ℕ :=
  Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (1 - w.map (Int.cast : ℤ → ℚ))))
/-- The Deligne–Lusztig torus sign `ε_{T_w} = (-1)^{r_split(w)}`. -/
noncomputable def torusSign (w : Matrix I I ℤ) : ℤ := (-1 : ℤ) ^ twistedTorusSplitRank w
@[simp] theorem torusSign_sq (w : Matrix I I ℤ) : (torusSign w) ^ 2 = 1 := by
  unfold torusSign; rw [← pow_mul, mul_comm, pow_mul]; norm_num
@[simp] theorem twistedTorusSplitRank_one :
    twistedTorusSplitRank (1 : Matrix I I ℤ) = Fintype.card I := by
  unfold twistedTorusSplitRank
  rw [show (1 : Matrix I I ℤ).map (Int.cast : ℤ → ℚ) = 1 from
    ((Int.castRingHom ℚ).mapMatrix).map_one, sub_self, map_zero, LinearMap.ker_zero, finrank_top,
    Module.finrank_pi]
@[simp] theorem torusSign_one : torusSign (1 : Matrix I I ℤ) = (-1 : ℤ) ^ Fintype.card I := by
  rw [torusSign, twistedTorusSplitRank_one]
@[simp] theorem twistedTorusSplitRank_neg_one : twistedTorusSplitRank (-1 : Matrix I I ℤ) = 0 := by
  unfold twistedTorusSplitRank
  have hker : LinearMap.ker
      (Matrix.toLin' (1 - (-1 : Matrix I I ℤ).map (Int.cast : ℤ → ℚ))) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    rw [show (-1 : Matrix I I ℤ).map (Int.cast : ℤ → ℚ) = -1 by
      ext i j; by_cases h : i = j <;> simp [h], sub_neg_eq_add, Matrix.add_mulVec,
      Matrix.one_mulVec] at hv
    ext i; have hi := congr_fun hv i; simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  rw [hker, finrank_bot]
@[simp] theorem torusSign_neg_one : torusSign (-1 : Matrix I I ℤ) = 1 := by
  rw [torusSign, twistedTorusSplitRank_neg_one, pow_zero]
/-- Conjugacy invariance of `twistedTorusSplitRank` under `GL(I, ℤ)`. -/
theorem twistedTorusSplitRank_conj (g : (Matrix I I ℤ)ˣ) (w : Matrix I I ℤ) :
    twistedTorusSplitRank ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)) =
      twistedTorusSplitRank w := by
  unfold twistedTorusSplitRank
  let φ := (Int.castRingHom ℚ).mapMatrix (m := I)
  let gQ : Matrix I I ℚ := φ (g : Matrix I I ℤ)
  let gQinv : Matrix I I ℚ := φ (g⁻¹ : Matrix I I ℤ)
  let wQ : Matrix I I ℚ := φ w
  have hginv : (g : Matrix I I ℤ)⁻¹ = (↑(g⁻¹) : Matrix I I ℤ) := (Matrix.coe_units_inv g).symm
  have hmul1 : gQ * gQinv = 1 := by rw [← RingHom.map_mul, hginv, Units.mul_inv, RingHom.map_one]
  have hmul2 : gQinv * gQ = 1 := by rw [← RingHom.map_mul, hginv, Units.inv_mul, RingHom.map_one]
  have hconj : ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)).map (Int.cast : ℤ → ℚ) =
      gQ * wQ * gQinv := by
    change φ ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)) = _; rw [RingHom.map_mul,
      RingHom.map_mul]
  rw [hconj, show (1 : Matrix I I ℚ) - gQ * wQ * gQinv = gQ * (1 - wQ) * gQinv by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hmul1]]
  let e : LinearMap.ker (Matrix.toLin' (1 - wQ)) ≃ₗ[ℚ]
      LinearMap.ker (Matrix.toLin' (gQ * (1 - wQ) * gQinv)) :=
    { toFun := fun v => ⟨gQ *ᵥ v.1, by
        have hv : (1 - wQ) *ᵥ v.1 = 0 := by
          have h := LinearMap.mem_ker.mp v.2; rwa [Matrix.toLin'_apply] at h
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.mul_assoc, hmul2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
      invFun := fun v => ⟨gQinv *ᵥ v.1, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        have hv : (gQ * (1 - wQ) * gQinv) *ᵥ v.1 = 0 := by
          have h := LinearMap.mem_ker.mp v.2; rwa [Matrix.toLin'_apply] at h
        have hv' := congr_arg (fun u => gQinv *ᵥ u) hv
        simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hv'
        rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul2, Matrix.one_mul,
          ← Matrix.mulVec_mulVec] at hv'⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add gQ u.1 v.1)
      map_smul' := fun r u => Subtype.ext (Matrix.mulVec_smul gQ r u.1)
      left_inv := fun v => Subtype.ext (by
        dsimp; rw [Matrix.mulVec_mulVec, hmul2, Matrix.one_mulVec])
      right_inv := fun v => Subtype.ext (by
        dsimp; rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]) }
  exact e.finrank_eq.symm
/-- Conjugacy invariance of `torusSign` under `GL(I, ℤ)`. -/
theorem torusSign_conj (g : (Matrix I I ℤ)ˣ) (w : Matrix I I ℤ) :
    torusSign ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)) = torusSign w := by
  rw [torusSign, torusSign, twistedTorusSplitRank_conj]
/-- Split rank of a Cartan simple reflection `reflMatrix A i` with `A i i = 2` is `|I| - 1`. -/
theorem twistedTorusSplitRank_reflMatrix (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) :
    twistedTorusSplitRank (Matrix.reflMatrix A i) = Fintype.card I - 1 := by
  unfold twistedTorusSplitRank
  let L : (I → ℚ) →ₗ[ℚ] (I → ℚ) :=
    Matrix.toLin' (1 - (Matrix.reflMatrix A i).map (Int.cast : ℤ → ℚ))
  have hL_apply (v : I → ℚ) : L v = (∑ j, (A j i : ℚ) * v j) • Pi.single i (1 : ℚ) := by
    ext k; simp only [L, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      reflMatrix_map_mulVec, sub_sub_cancel]
  have hrange : LinearMap.range L = Submodule.span ℚ {Pi.single i (1 : ℚ)} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [hL_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(2 : ℚ)⁻¹ • Pi.single i (1 : ℚ), ?_⟩; rw [hL_apply]
      rw [Finset.sum_congr rfl fun j _ => show (A j i : ℚ) * ((2 : ℚ)⁻¹ • Pi.single i (1 : ℚ)) j =
          if j = i then (A i i : ℚ) * (2 : ℚ)⁻¹ else 0 by
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji],
        Finset.sum_ite_eq' Finset.univ i]; simp [hii]
  have hrk : Module.finrank ℚ (LinearMap.range L) = 1 := by
    rw [hrange, finrank_span_singleton]; intro hzero; have := congr_fun hzero i; simp at this
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrk, Module.finrank_pi] at hrn; exact Nat.eq_sub_of_add_eq' hrn
/-- Torus sign of a Cartan simple reflection `reflMatrix A i` with `A i i = 2`. -/
theorem torusSign_reflMatrix (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) :
    torusSign (Matrix.reflMatrix A i) = (-1 : ℤ) ^ (Fintype.card I - 1) := by
  rw [torusSign, twistedTorusSplitRank_reflMatrix A i hii]

end WeylTorusOrderPoly

/-! ## Section 4: Deligne–Lusztig virtual dimensions, Steinberg resolution, and orthogonality -/

section DeligneLusztigAndSteinberg

section VirtualDim

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The Deligne–Lusztig virtual-character degree
`deg(R_{T_w}^G(θ)) = ε_G ε_{T_w} |G|_{p'} / |T_w(𝔽_q)|`. -/
noncomputable def deligneLusztigVirtualDim (εG : ℤ) (orderPPrime : ℚ)
    (w : Matrix I I ℤ) (q : ℤ) : ℚ :=
  ((εG * torusSign w : ℤ) : ℚ) * orderPPrime / (((weylTorusOrderPoly w).eval q : ℤ) : ℚ)
theorem deligneLusztigVirtualDim_def (εG : ℤ) (orderPPrime : ℚ) (w : Matrix I I ℤ) (q : ℤ) :
    deligneLusztigVirtualDim εG orderPPrime w q =
      ((εG * torusSign w : ℤ) : ℚ) * orderPPrime / (((weylTorusOrderPoly w).eval q : ℤ) : ℚ) := by
  rfl
/-- Conjugacy invariance of `deligneLusztigVirtualDim` under `GL(I, ℤ)`. -/
theorem deligneLusztigVirtualDim_conj (εG : ℤ) (orderPPrime : ℚ)
    (g : (Matrix I I ℤ)ˣ) (w : Matrix I I ℤ) (q : ℤ) :
    deligneLusztigVirtualDim εG orderPPrime
        ((g : Matrix I I ℤ) * w * (g⁻¹ : Matrix I I ℤ)) q =
      deligneLusztigVirtualDim εG orderPPrime w q := by
  rw [deligneLusztigVirtualDim_def, deligneLusztigVirtualDim_def, torusSign_conj,
    weylTorusOrderPoly_conj]
theorem deligneLusztigVirtualDim_one (εG : ℤ) (orderPPrime : ℚ) (q : ℤ) :
    deligneLusztigVirtualDim εG orderPPrime (1 : Matrix I I ℤ) q =
      ((εG * (-1 : ℤ) ^ Fintype.card I : ℤ) : ℚ) * orderPPrime /
        (((q - 1) ^ Fintype.card I : ℤ) : ℚ) := by
  rw [deligneLusztigVirtualDim_def, torusSign_one, weylTorusOrderPoly_one]; simp
theorem deligneLusztigVirtualDim_reflMatrix (εG : ℤ) (orderPPrime : ℚ)
    (A : Matrix I I ℤ) (i : I) (hii : A i i = 2) (q : ℤ) :
    deligneLusztigVirtualDim εG orderPPrime (Matrix.reflMatrix A i) q =
      ((εG * (-1 : ℤ) ^ (Fintype.card I - 1) : ℤ) : ℚ) * orderPPrime /
        (((q + 1) * (q - 1) ^ (Fintype.card I - 1) : ℤ) : ℚ) := by
  rw [deligneLusztigVirtualDim_def, torusSign_reflMatrix A i hii,
    weylTorusOrderPoly_reflMatrix A i hii]; simp
/-- General Steinberg signed-average identity for Deligne–Lusztig virtual dimensions. -/
theorem deligneLusztig_virtualDim_steinbergSum (W : Finset (Matrix I I ℤ))
    {εG : ℤ} (hεG : εG ^ 2 = 1) (orderPPrime : ℚ) (q : ℤ) :
    (W.card : ℚ)⁻¹ *
        ∑ w ∈ W, ((εG * torusSign w : ℤ) : ℚ) * deligneLusztigVirtualDim εG orderPPrime w q =
      orderPPrime * ((W.card : ℚ)⁻¹ * ∑ w ∈ W, (((weylTorusOrderPoly w).eval q : ℤ) : ℚ)⁻¹) := by
  have hterm (w : Matrix I I ℤ) :
      ((εG * torusSign w : ℤ) : ℚ) * deligneLusztigVirtualDim εG orderPPrime w q =
        orderPPrime * (((weylTorusOrderPoly w).eval q : ℤ) : ℚ)⁻¹ := by
    rw [deligneLusztigVirtualDim_def]
    have hsq : ((εG * torusSign w : ℤ) : ℚ) * ((εG * torusSign w : ℤ) : ℚ) = 1 := by
      exact_mod_cast (show (εG * torusSign w) * (εG * torusSign w) = 1 by
        rw [show (εG * torusSign w) * (εG * torusSign w) = εG ^ 2 * (torusSign w) ^ 2 by ring,
          hεG, torusSign_sq, one_mul])
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, hsq, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]; ring

end VirtualDim

/-! ### Explicit type-`C₁` (`Sp₂(𝔽_q)`) and type-`C₂` (`Sp₄(𝔽_q)`) Weyl averaging -/
/-- The 2 Weyl matrices `{1, -1}` of type `C₁` (`Sp₂(𝔽_q)`). -/
def sp2WeylMatrices : Finset (Matrix (Fin 1) (Fin 1) ℤ) := {1, -1}
theorem sp2WeylMatrices_card : sp2WeylMatrices.card = 2 := by decide
/-- Every matrix in `sp2WeylMatrices` is realized by the type-`C₁` transpose reflection group. -/
theorem sp2WeylMatrices_mem_columnReflectionGroup {w : Matrix (Fin 1) (Fin 1) ℤ}
    (hw : w ∈ sp2WeylMatrices) :
    ∃ g ∈ (symplecticCartanDatum 1).cartanᵀ.columnReflectionGroup
        (symplecticCartanDatum 1).diag,
      LinearMap.toMatrix' (g : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)) = w := by
  simp only [sp2WeylMatrices, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨1, Subgroup.one_mem _, LinearMap.toMatrix'_id⟩
  · refine ⟨(symplecticCartanDatum 1).cartanᵀ.columnReflection
        (symplecticCartanDatum 1).diag 0,
      Matrix.columnReflection_mem_columnReflectionGroup _ _ 0, ?_⟩
    ext i j; fin_cases i; fin_cases j
    simp [LinearMap.toMatrix'_apply, Matrix.columnReflection_apply_same, CartanMatrix.C]
/-- Steinberg degree average for `Sp₂(𝔽_q)` (`|W| = 2`, `|G|_{p'} = q^2 - 1`): equals `q`. -/
theorem deligneLusztig_virtualDim_steinbergSum_sp2 {q : ℤ} (hq1 : (q : ℚ) - 1 ≠ 0)
    (hq2 : (q : ℚ) + 1 ≠ 0) :
    (sp2WeylMatrices.card : ℚ)⁻¹ *
        ∑ w ∈ sp2WeylMatrices,
          (((-1 : ℤ) * torusSign w : ℤ) : ℚ) *
            deligneLusztigVirtualDim (-1) ((q : ℚ) ^ 2 - 1) w q = (q : ℚ) := by
  rw [deligneLusztig_virtualDim_steinbergSum sp2WeylMatrices (by norm_num : (-1 : ℤ) ^ 2 = 1),
    sp2WeylMatrices_card]
  simp only [sp2WeylMatrices, Finset.sum_pair (by decide : (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ -1),
    weylTorusOrderPoly_one, weylTorusOrderPoly_neg_one, Fintype.card_fin, pow_one,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Int.cast_sub, Int.cast_add, Int.cast_one]
  field_simp [hq1, hq2]; ring
/-- Trivial-character degree average for `Sp₂(𝔽_q)`: equals `1`. -/
theorem deligneLusztig_virtualDim_trivialSum_sp2 {q : ℤ} (hq1 : (q : ℚ) - 1 ≠ 0)
    (hq2 : (q : ℚ) + 1 ≠ 0) :
    (sp2WeylMatrices.card : ℚ)⁻¹ *
        ∑ w ∈ sp2WeylMatrices, deligneLusztigVirtualDim (-1) ((q : ℚ) ^ 2 - 1) w q = 1 := by
  rw [sp2WeylMatrices_card]
  simp only [sp2WeylMatrices, Finset.sum_pair (by decide : (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ -1),
    deligneLusztigVirtualDim_def, torusSign_one, torusSign_neg_one, weylTorusOrderPoly_one,
    weylTorusOrderPoly_neg_one, Fintype.card_fin, pow_one, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Int.cast_mul, Int.cast_neg, Int.cast_one,
    Int.cast_sub, Int.cast_add]
  field_simp [hq1, hq2]; ring
private abbrev sp4S0 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.reflMatrix (symplecticCartanDatum 2).cartanᵀ 0
private abbrev sp4S1 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.reflMatrix (symplecticCartanDatum 2).cartanᵀ 1
private def sp4WeylList : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [1, sp4S0, sp4S1, sp4S0 * sp4S1, sp4S1 * sp4S0,
    sp4S0 * sp4S1 * sp4S0, sp4S1 * sp4S0 * sp4S1, -1]
/-- The 8 Weyl matrices of type `C₂` (`Sp₄(𝔽_q)`), generated by `sp4S0` and `sp4S1`. -/
def sp4WeylMatrices : Finset (Matrix (Fin 2) (Fin 2) ℤ) := sp4WeylList.toFinset
private theorem sp4S0_eq : sp4S0 = !![-1, 1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sp4S0, Matrix.reflMatrix_apply, CartanMatrix.C, Function.swap]
private theorem sp4S1_eq : sp4S1 = !![1, 0; 2, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sp4S1, Matrix.reflMatrix_apply, CartanMatrix.C, Function.swap]
private theorem sp4WeylList_eq :
    sp4WeylList = [1, !![-1, 1; 0, 1], !![1, 0; 2, -1], !![1, -1; 2, -1],
      !![-1, 1; -2, 1], !![-1, 0; -2, 1], !![1, -1; 0, -1], -1] := by
  simp only [sp4WeylList, sp4S0_eq, sp4S1_eq]; decide
private theorem sp4WeylList_nodup : sp4WeylList.Nodup := by rw [sp4WeylList_eq]; decide
theorem sp4WeylMatrices_card : sp4WeylMatrices.card = 8 := by
  rw [sp4WeylMatrices, List.toFinset_card_of_nodup sp4WeylList_nodup, sp4WeylList_eq]; rfl
/-- Every matrix in `sp4WeylMatrices` is realized by the type-`C₂` transpose reflection group. -/
theorem sp4WeylMatrices_mem_columnReflectionGroup {w : Matrix (Fin 2) (Fin 2) ℤ}
    (hw : w ∈ sp4WeylMatrices) :
    ∃ g ∈ (symplecticCartanDatum 2).cartanᵀ.columnReflectionGroup
        (symplecticCartanDatum 2).diag,
      LinearMap.toMatrix' (g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) = w := by
  let g (i : Fin 2) := (symplecticCartanDatum 2).cartanᵀ.columnReflection
    (symplecticCartanDatum 2).diag i
  have hg (i : Fin 2) := Matrix.columnReflection_mem_columnReflectionGroup
    (symplecticCartanDatum 2).cartanᵀ (symplecticCartanDatum 2).diag i
  have hm (i : Fin 2) : LinearMap.toMatrix' (g i : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) =
      Matrix.reflMatrix (symplecticCartanDatum 2).cartanᵀ i := by
    apply LinearMap.toMatrix'.symm.injective; ext v k
    simp [g, Matrix.columnReflection_apply_eq_mulVec]
  have hmul (a b : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) :
      LinearMap.toMatrix' ((a * b : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 →
        ℤ)) =
        LinearMap.toMatrix' (a : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) *
        LinearMap.toMatrix' (b : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) := LinearMap.toMatrix'_comp _ _
  simp only [sp4WeylMatrices, sp4WeylList, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Subgroup.one_mem _, LinearMap.toMatrix'_id⟩
  · exact ⟨g 0, hg 0, hm 0⟩
  · exact ⟨g 1, hg 1, hm 1⟩
  · exact ⟨g 0 * g 1, Subgroup.mul_mem _ (hg 0) (hg 1), by rw [hmul, hm 0, hm 1]⟩
  · exact ⟨g 1 * g 0, Subgroup.mul_mem _ (hg 1) (hg 0), by rw [hmul, hm 1, hm 0]⟩
  · exact ⟨g 0 * g 1 * g 0, Subgroup.mul_mem _ (Subgroup.mul_mem _ (hg 0) (hg 1)) (hg 0),
      by rw [hmul, hmul, hm 0, hm 1]⟩
  · exact ⟨g 1 * g 0 * g 1, Subgroup.mul_mem _ (Subgroup.mul_mem _ (hg 1) (hg 0)) (hg 1),
      by rw [hmul, hmul, hm 0, hm 1]⟩
  · exact ⟨(g 0 * g 1) * (g 0 * g 1),
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (hg 0) (hg 1)) (Subgroup.mul_mem _ (hg 0) (hg 1)),
      by rw [hmul, hmul, hm 0, hm 1, show (sp4S0 * sp4S1) * (sp4S0 * sp4S1) = -1 by
        rw [sp4S0_eq, sp4S1_eq]; decide]⟩
private theorem charpoly_eval_two_by_two (a b c d q : ℤ) :
    (weylTorusOrderPoly !![a, b; c, d]).eval q = (q - a) * (q - d) - b * c := by
  rw [weylTorusOrderPoly_eval, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne (fun _ : Fin 2 => q) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (fun _ : Fin 2 => q) (by decide : (1 : Fin 2) ≠ 0),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private theorem twistedTorusSplitRank_fin2_eq_zero {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : (1 - M).det ≠ 0) : twistedTorusSplitRank M = 0 := by
  unfold twistedTorusSplitRank
  have hdetQ : (1 - M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [show 1 - M.map (Int.cast : ℤ → ℚ) = ((Int.castRingHom ℚ).mapMatrix) (1 - M) by
      ext i j; by_cases h : i = j <;> simp [h], ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hker : LinearMap.ker (Matrix.toLin' (1 - M.map (Int.cast : ℤ → ℚ))) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    by_contra hv0; exact hdetQ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hv⟩)
  rw [hker, finrank_bot]
private theorem torusSign_sp4_conj_refl (u M : Matrix (Fin 2) (Fin 2) ℤ) (hu : u * u = 1)
    (hM : torusSign M = -1) : torusSign (u * M * u) = -1 := by
  let g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨u, u, hu, hu⟩
  rw [show u * M * u = (g : Matrix (Fin 2) (Fin 2) ℤ) * M * (g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) by
    rw [show (g : Matrix (Fin 2) (Fin 2) ℤ)⁻¹ = u by rw [← Matrix.coe_units_inv]; rfl],
    torusSign_conj, hM]
private theorem sp4WeylMatrices_sum_eq {α : Type*} [AddCommMonoid α]
    (f : Matrix (Fin 2) (Fin 2) ℤ → α) :
    ∑ w ∈ sp4WeylMatrices, f w =
      f 1 + f !![-1, 1; 0, 1] + f !![1, 0; 2, -1] + f !![1, -1; 2, -1] +
        f !![-1, 1; -2, 1] + f !![-1, 0; -2, 1] + f !![1, -1; 0, -1] + f (-1) := by
  rw [sp4WeylMatrices, List.sum_toFinset _ sp4WeylList_nodup, sp4WeylList_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; abel
private theorem sp4_eval_factors (q : ℤ) :
    (((weylTorusOrderPoly !![-1, 1; 0, 1]).eval q : ℤ) : ℚ) = ((q : ℚ) + 1) * ((q : ℚ) - 1) ∧
    (((weylTorusOrderPoly !![1, 0; 2, -1]).eval q : ℤ) : ℚ) = ((q : ℚ) + 1) * ((q : ℚ) - 1) ∧
    (((weylTorusOrderPoly !![1, -1; 2, -1]).eval q : ℤ) : ℚ) = (q : ℚ) ^ 2 + 1 ∧
    (((weylTorusOrderPoly !![-1, 1; -2, 1]).eval q : ℤ) : ℚ) = (q : ℚ) ^ 2 + 1 ∧
    (((weylTorusOrderPoly !![-1, 0; -2, 1]).eval q : ℤ) : ℚ) = ((q : ℚ) + 1) * ((q : ℚ) - 1) ∧
    (((weylTorusOrderPoly !![1, -1; 0, -1]).eval q : ℤ) : ℚ) = ((q : ℚ) + 1) * ((q : ℚ) - 1) := by
  simp only [charpoly_eval_two_by_two]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (push_cast; ring)
/-- Steinberg degree average for `Sp₄(𝔽_q)` (`|W| = 8`, `|G|_{p'} = (q^2 - 1)(q^4 - 1)`):
equals `q^4`. -/
theorem deligneLusztig_virtualDim_steinbergSum_sp4 {q : ℤ}
    (hq1 : (q : ℚ) - 1 ≠ 0) (hq2 : (q : ℚ) + 1 ≠ 0) (hq3 : (q : ℚ) ^ 2 + 1 ≠ 0) :
    (sp4WeylMatrices.card : ℚ)⁻¹ *
        ∑ w ∈ sp4WeylMatrices,
          (((1 : ℤ) * torusSign w : ℤ) : ℚ) *
            deligneLusztigVirtualDim 1 (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 4 - 1)) w q =
      (q : ℚ) ^ 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sp4_eval_factors q
  rw [deligneLusztig_virtualDim_steinbergSum sp4WeylMatrices (by norm_num : (1 : ℤ) ^ 2 = 1),
    sp4WeylMatrices_card, sp4WeylMatrices_sum_eq, h1, h2, h3, h4, h5, h6]
  simp only [weylTorusOrderPoly_one, weylTorusOrderPoly_neg_one, Fintype.card_fin,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  push_cast; field_simp [hq1, hq2, hq3]; ring
/-- Trivial-character degree average for `Sp₄(𝔽_q)`: equals `1`. -/
theorem deligneLusztig_virtualDim_trivialSum_sp4 {q : ℤ}
    (hq1 : (q : ℚ) - 1 ≠ 0) (hq2 : (q : ℚ) + 1 ≠ 0) (hq3 : (q : ℚ) ^ 2 + 1 ≠ 0) :
    (sp4WeylMatrices.card : ℚ)⁻¹ *
        ∑ w ∈ sp4WeylMatrices,
          deligneLusztigVirtualDim 1 (((q : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 4 - 1)) w q = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sp4_eval_factors q
  have hs0 : torusSign !![-1, 1; 0, 1] = -1 := by
    rw [← sp4S0_eq, torusSign_reflMatrix _ _ (by simp [CartanMatrix.C])]; norm_num
  have hs1 : torusSign !![1, 0; 2, -1] = -1 := by
    rw [← sp4S1_eq, torusSign_reflMatrix _ _ (by simp [CartanMatrix.C])]; norm_num
  have hr1 : torusSign !![1, -1; 2, -1] = 1 := by
    rw [torusSign, twistedTorusSplitRank_fin2_eq_zero (by decide), pow_zero]
  have hr2 : torusSign !![-1, 1; -2, 1] = 1 := by
    rw [torusSign, twistedTorusSplitRank_fin2_eq_zero (by decide), pow_zero]
  have hs010 : torusSign !![-1, 0; -2, 1] = -1 := by
    rw [show !![-1, 0; -2, 1] = !![-1, 1; 0, 1] * !![1, 0; 2, -1] * !![-1, 1; 0, 1] by decide]
    exact torusSign_sp4_conj_refl _ _ (by decide) hs1
  have hs101 : torusSign !![1, -1; 0, -1] = -1 := by
    rw [show !![1, -1; 0, -1] = !![1, 0; 2, -1] * !![-1, 1; 0, 1] * !![1, 0; 2, -1] by decide]
    exact torusSign_sp4_conj_refl _ _ (by decide) hs0
  rw [sp4WeylMatrices_card, sp4WeylMatrices_sum_eq]
  simp only [deligneLusztigVirtualDim_def, torusSign_one, torusSign_neg_one, hs0, hs1, hr1, hr2,
    hs010, hs101, h1, h2, h3, h4, h5, h6, weylTorusOrderPoly_one, weylTorusOrderPoly_neg_one,
    Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  push_cast; field_simp [hq1, hq2, hq3]; ring

/-! ### General Steinberg alternating resolution for finite Coxeter systems -/
private theorem sum_powerset_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) :
    ∑ J ∈ s.powerset, (-1 : R) ^ J.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy hxy => by
        rw [← Finset.erase_insert (show a ∉ x from fun h => ha (Finset.mem_powerset.mp hx h)),
          hxy, Finset.erase_insert (show a ∉ y from fun h => ha (Finset.mem_powerset.mp hy h))])]
      have hcard : ∀ J ∈ s.powerset, (-1 : R) ^ (insert a J).card = -((-1 : R) ^ J.card) :=
        fun J hJ => by
          rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hJ h)), pow_succ]
          ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel,
        ite_eq_right_iff.mpr (fun h => absurd h (Finset.insert_ne_empty a s))]
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a J))
/-- General Steinberg alternating resolution Poincaré identity for any finite Coxeter system. -/
theorem steinbergAlternatingResolution_coxeterPoincare {B W R : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype B] [Fintype W] [CommRing R] (q : R) :
    ∑ J : Finset B, (-1 : R) ^ J.card *
        ∑ w ∈ @Finset.filter W (fun w : W => ∀ s ∈ J, ¬cs.IsRightDescent w s)
            (Classical.decPred _) Finset.univ, q ^ cs.length w =
      ∑ w ∈ @Finset.filter W (fun w : W => ∀ s : B, cs.IsRightDescent w s)
          (Classical.decPred _) Finset.univ, q ^ cs.length w := by
  classical
  have hlhs :
      ∑ J : Finset B, (-1 : R) ^ J.card *
          ∑ w ∈ @Finset.filter W (fun w : W => ∀ s ∈ J, ¬cs.IsRightDescent w s)
              (Classical.decPred _) Finset.univ, q ^ cs.length w =
        ∑ w : W, (∑ J ∈ (Finset.univ.filter (fun s : B => ¬cs.IsRightDescent w s)).powerset,
          (-1 : R) ^ J.card) * q ^ cs.length w := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    trans ∑ J : Finset B,
      if J ∈ (Finset.univ.filter (fun s : B => ¬cs.IsRightDescent w s)).powerset
      then (-1 : R) ^ J.card * q ^ cs.length w else 0
    · refine Finset.sum_congr rfl fun J _ => ?_
      have hiff : (∀ s ∈ J, ¬cs.IsRightDescent w s) ↔
          J ∈ (Finset.univ.filter (fun s : B => ¬cs.IsRightDescent w s)).powerset := by
        simp [Finset.subset_iff]
      split_ifs <;>
        first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
    · rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext J; simp) (fun _ _ => rfl)
  rw [hlhs]; simp_rw [sum_powerset_neg_one_pow, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [Finset.filter_eq_empty_iff]) (fun _ _ => rfl)
/-- When a finite Coxeter system has a unique longest element `w₀`, the Steinberg alternating sum
collapses to `q ^ cs.length w₀`. -/
theorem steinbergAlternatingResolution_coxeterPoincare_of_unique_longest {B W R : Type*}
    [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype B] [Fintype W]
    [CommRing R] (q : R) (w₀ : W)
    (hw₀ : ∀ w : W, (∀ s : B, cs.IsRightDescent w s) ↔ w = w₀) :
    ∑ J : Finset B, (-1 : R) ^ J.card *
        ∑ w ∈ @Finset.filter W (fun w : W => ∀ s ∈ J, ¬cs.IsRightDescent w s)
            (Classical.decPred _) Finset.univ, q ^ cs.length w = q ^ cs.length w₀ := by
  classical
  rw [steinbergAlternatingResolution_coxeterPoincare cs q,
    show @Finset.filter W (fun w : W => ∀ s : B, cs.IsRightDescent w s)
        (Classical.decPred _) Finset.univ = {w₀} by ext w; simp [hw₀],
    Finset.sum_singleton]

/-! ### Steinberg virtual class function via parabolic induction -/
/-- The constant-`1` (trivial) class function on a group `G`. -/
def trivialClassFunction {k : Type u} [CommSemiring k] (G : Type v) [Group G] :
    ClassFunction k G := ⟨fun _ => 1, ClassFunction.mem_iff.mpr fun _ _ => rfl⟩
@[simp] theorem trivialClassFunction_apply {k : Type u} [CommSemiring k] (G : Type v) [Group G]
    (g : G) : (trivialClassFunction (k := k) G).1 g = 1 := by rfl
/-- The Steinberg virtual character `∑ J ⊆ S, (-1)^|J| Ind_{P_J}^G(1)` for parabolics `P_J`. -/
noncomputable def steinbergClassFunction {G S : Type*} [Group G] [Fintype S]
    (P : Finset S → Subgroup G) [∀ J, (P J).FiniteIndex] : ClassFunction ℤ G :=
  ∑ J : Finset S,
    (-1 : ℤ) ^ J.card • Subgroup.indClassFunction (P J) (trivialClassFunction (P J))
private theorem indClassFunction_trivial_apply_one {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] :
    (Subgroup.indClassFunction H (trivialClassFunction (k := ℤ) H)).1 1 = (H.index : ℤ) := by
  classical
  rw [Subgroup.indClassFunction_apply]
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  rw [Subgroup.indClassFun_eq_sum_of_smul_eq_self_mem H _ 1 Finset.univ
    (fun _ _ => Finset.mem_univ _)]
  simp_rw [Function.indTerm_apply]; simp [← Nat.card_eq_fintype_card]; rfl
/-- The degree `(steinbergClassFunction P).1 1` equals `∑ J, (-1)^|J| [G : P_J]`. -/
theorem steinbergClassFunction_apply_one {G S : Type*} [Group G] [Fintype S]
    (P : Finset S → Subgroup G) [∀ J, (P J).FiniteIndex] :
    (steinbergClassFunction P).1 1 =
      ∑ J : Finset S, (-1 : ℤ) ^ J.card * ((P J).index : ℤ) := by
  unfold steinbergClassFunction
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun J _ => by rw [indClassFunction_trivial_apply_one]
/-- Link between `(steinbergClassFunction P).1 1` and the Coxeter–Steinberg Poincaré sum. -/
theorem steinbergClassFunction_apply_one_eq_coxeterPoincare {G B W : Type*} [Group G] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Fintype B] [Fintype W]
    (P : Finset B → Subgroup G) [∀ J, (P J).FiniteIndex] (q : ℤ)
    (hindex : ∀ J : Finset B,
      ((P J).index : ℤ) =
        ∑ w ∈ @Finset.filter W (fun w : W => ∀ s ∈ J, ¬cs.IsRightDescent w s)
            (Classical.decPred _) Finset.univ, q ^ cs.length w) :
    (steinbergClassFunction P).1 1 =
      ∑ w ∈ @Finset.filter W (fun w : W => ∀ s : B, cs.IsRightDescent w s)
          (Classical.decPred _) Finset.univ, q ^ cs.length w := by
  rw [steinbergClassFunction_apply_one]; simp_rw [hindex]
  exact steinbergAlternatingResolution_coxeterPoincare cs q

/-! ### Scalar-product orthogonality for disjoint geometric conjugacy classes & Lusztig series -/
/-- A linear character `θ : T →* kˣ` viewed as a class function on a subgroup `T ≤ G`. -/
def linearCharClassFunction {G : Type*} [Group G] {k : Type*} [CommRing k]
    {T : Subgroup G} (θ : T →* kˣ) : ClassFunction k T :=
  ⟨fun t => (θ t : k), ClassFunction.mem_iff.mpr fun t s => by simp [mul_comm]⟩
@[simp] theorem linearCharClassFunction_apply {G : Type*} [Group G] {k : Type*} [CommRing k]
    {T : Subgroup G} (θ : T →* kˣ) (t : T) : (linearCharClassFunction θ).1 t = (θ t : k) := by rfl
private theorem sum_monoidHom_units_eq {H k : Type*} [Group H] [Fintype H] [Field k]
    [DecidableEq k] (φ : H →* kˣ) :
    ∑ h : H, (φ h : k) = if ∀ h : H, (φ h : k) = 1 then (Nat.card H : k) else 0 := by
  by_cases hall : ∀ h : H, (φ h : k) = 1
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨h₀, hh₀⟩ := hall
    have hshift : (φ h₀ : k) * ∑ h : H, (φ h : k) = ∑ h : H, (φ h : k) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun h _ => by simp).trans
        (Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun _ => rfl)
    exact (mul_eq_zero.mp (show ((φ h₀ : k) - 1) * ∑ h : H, (φ h : k) = 0 by
      rw [sub_mul, one_mul, hshift, sub_self])).resolve_left (sub_ne_zero.mpr hh₀)
private theorem mackey_inner_sum_eq {G k : Type*} [Group G] [Fintype G] [Field k]
    (T₁ T₂ : Subgroup G) [DecidablePred (· ∈ T₁)] [DecidablePred (· ∈ T₂)]
    (θ₁ : T₁ →* kˣ) (θ₂ : T₂ →* kˣ) (g : G) :
    ∑ t : G,
        (if h1 : g⁻¹ * t * g ∈ T₁ then (θ₁ ⟨g⁻¹ * t * g, h1⟩ : k) else 0) *
        (if h2 : t ∈ T₂ then ((θ₂ ⟨t, h2⟩)⁻¹ : k) else 0) =
      @ite _ (∀ (t : T₂) (ht : g⁻¹ * (t : G) * g ∈ T₁), (θ₁ ⟨g⁻¹ * t * g, ht⟩ : k) = (θ₂ t : k))
        (Classical.propDecidable _) (Nat.card {t : T₂ // g⁻¹ * (t : G) * g ∈ T₁} : k) 0 := by
  classical
  let Hg : Subgroup T₂ :=
    { carrier := {t : T₂ | g⁻¹ * (t : G) * g ∈ T₁}, one_mem' := by simp
      mul_mem' := fun ha hb => by simpa [mul_assoc] using T₁.mul_mem ha hb
      inv_mem' := fun ha => by simpa [mul_assoc] using T₁.inv_mem ha }
  let φ : Hg →* kˣ :=
    { toFun := fun t => θ₁ ⟨g⁻¹ * (t.1 : G) * g, t.2⟩ * (θ₂ t.1)⁻¹
      map_one' := by
        rw [show (⟨g⁻¹ * (((1 : Hg).1 : T₂) : G) * g, (1 : Hg).2⟩ : T₁) = 1 from
          Subtype.ext (by simp), map_one, one_mul]; change (θ₂ 1)⁻¹ = 1; simp
      map_mul' := fun a b => by
        rw [show (⟨g⁻¹ * (((a * b : Hg).1 : T₂) : G) * g, (a * b).2⟩ : T₁) =
            ⟨g⁻¹ * (a.1 : G) * g, a.2⟩ * ⟨g⁻¹ * (b.1 : G) * g, b.2⟩ from
          Subtype.ext (by simp [mul_assoc]), map_mul]
        change θ₁ _ * θ₁ _ * (θ₂ (a.1 * b.1))⁻¹ = _
        rw [map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
  have hsum_eq : ∑ t : G,
      (if h1 : g⁻¹ * t * g ∈ T₁ then (θ₁ ⟨g⁻¹ * t * g, h1⟩ : k) else 0) *
      (if h2 : t ∈ T₂ then ((θ₂ ⟨t, h2⟩)⁻¹ : k) else 0) = ∑ t : Hg, (φ t : k) := by
    rw [show ∑ t : G, (if h1 : g⁻¹ * t * g ∈ T₁ then (θ₁ ⟨g⁻¹ * t * g, h1⟩ : k) else 0) *
          (if h2 : t ∈ T₂ then ((θ₂ ⟨t, h2⟩)⁻¹ : k) else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : G => g⁻¹ * t * g ∈ T₁ ∧ t ∈ T₂),
          (if h : g⁻¹ * t * g ∈ T₁ ∧ t ∈ T₂ then
            (θ₁ ⟨g⁻¹ * t * g, h.1⟩ : k) * ((θ₂ ⟨t, h.2⟩)⁻¹ : k) else 0) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : g⁻¹ * t * g ∈ T₁ <;> by_cases h2 : t ∈ T₂ <;> simp [h1, h2]]
    exact Finset.sum_bij (fun (t : G) (ht : t ∈ _) =>
        ⟨⟨t, (Finset.mem_filter.mp ht).2.2⟩, (Finset.mem_filter.mp ht).2.1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hab => congr_arg (fun x : Hg => (x.1 : G)) hab)
      (fun y _ => ⟨(y.1 : G), Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, y.1.2⟩, rfl⟩)
      (fun t ht => by simp [φ, (Finset.mem_filter.mp ht).2])
  rw [hsum_eq, sum_monoidHom_units_eq φ]
  have hiff : (∀ t : Hg, (φ t : k) = 1) ↔
      ∀ (t : T₂) (ht : g⁻¹ * (t : G) * g ∈ T₁), (θ₁ ⟨g⁻¹ * t * g, ht⟩ : k) = (θ₂ t : k) := by
    refine ⟨fun h t ht => ?_, fun h t => by
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, h t.1 t.2, Units.mul_inv]⟩
    have h0 : (θ₁ ⟨g⁻¹ * (t : G) * g, ht⟩ : k) * ((θ₂ t : k)⁻¹) = 1 := by simpa [φ] using h ⟨t, ht⟩
    rw [← inv_mul_cancel_right₀ (Units.ne_zero (θ₂ t)) (θ₁ ⟨g⁻¹ * (t : G) * g, ht⟩ : k),
      h0, one_mul]
  change (if ∀ t : Hg, (φ t : k) = 1 then (Nat.card {t : T₂ // g⁻¹ * (t : G) * g ∈ T₁} : k)
    else 0) = _
  split_ifs <;>
    first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
/-- Exact Mackey intertwining formula for `Ind_{T₁}^G(θ₁)` and `Ind_{T₂}^G(θ₂)`. -/
theorem characterPairing_ind_linearChar_eq_sum {G k : Type*} [Group G] [Fintype G]
    [Field k] [Invertible (Nat.card G : k)]
    (T₁ T₂ : Subgroup G) (θ₁ : T₁ →* kˣ) (θ₂ : T₂ →* kˣ) :
    ClassFunction.characterPairing
        (Subgroup.indClassFunction T₁ (linearCharClassFunction θ₁))
        (Subgroup.indClassFunction T₂ (linearCharClassFunction θ₂)) =
      (Nat.card T₁ : k)⁻¹ * (Nat.card T₂ : k)⁻¹ *
        ∑ g : G,
          @ite _ (∀ (t : T₂) (ht : g⁻¹ * (t : G) * g ∈ T₁), (θ₁ ⟨g⁻¹ * t * g, ht⟩ : k) = (θ₂ t : k))
            (Classical.propDecidable _) (Nat.card {t : T₂ // g⁻¹ * (t : G) * g ∈ T₁} : k) 0 := by
  classical
  have hGne : (Nat.card G : k) ≠ 0 := Invertible.ne_zero (Nat.card G : k)
  have hT_unit (T : Subgroup G) : IsUnit (Nat.card T : k) := isUnit_iff_ne_zero.mpr fun h0 => by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card T
    exact hGne (by rw [hm, Nat.cast_mul, h0, zero_mul])
  rw [ClassFunction.characterPairing_apply,
    show ∑ x : G, (Subgroup.indClassFunction T₁ (linearCharClassFunction θ₁)).1 x *
        (Subgroup.indClassFunction T₂ (linearCharClassFunction θ₂)).1 x⁻¹ =
      (Nat.card T₁ : k)⁻¹ * (Nat.card T₂ : k)⁻¹ *
        ∑ x : G, ∑ a : G, ∑ b : G,
          (if h1 : a⁻¹ * x * a ∈ T₁ then (θ₁ ⟨a⁻¹ * x * a, h1⟩ : k) else 0) *
          (if h2 : b⁻¹ * x⁻¹ * b ∈ T₂ then (θ₂ ⟨b⁻¹ * x⁻¹ * b, h2⟩ : k) else 0) by
      simp only [Subgroup.indClassFunction_apply,
        Subgroup.indClassFun_eq_natCard_inv_mul_sum T₁ (hT_unit T₁) (linearCharClassFunction θ₁).2,
        Subgroup.indClassFun_eq_natCard_inv_mul_sum T₂ (hT_unit T₂) (linearCharClassFunction θ₂).2,
        linearCharClassFunction_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul_sum]; ring,
    show ∑ x : G, ∑ a : G, ∑ b : G,
        (if h1 : a⁻¹ * x * a ∈ T₁ then (θ₁ ⟨a⁻¹ * x * a, h1⟩ : k) else 0) *
        (if h2 : b⁻¹ * x⁻¹ * b ∈ T₂ then (θ₂ ⟨b⁻¹ * x⁻¹ * b, h2⟩ : k) else 0) =
      (Nat.card G : k) * ∑ g : G, ∑ t : G,
        (if h1 : g⁻¹ * t * g ∈ T₁ then (θ₁ ⟨g⁻¹ * t * g, h1⟩ : k) else 0) *
        (if h2 : t ∈ T₂ then ((θ₂ ⟨t, h2⟩)⁻¹ : k) else 0) by
      rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm,
        show ∑ b : G, ∑ x : G, ∑ a : G,
            (if h1 : a⁻¹ * x * a ∈ T₁ then (θ₁ ⟨a⁻¹ * x * a, h1⟩ : k) else 0) *
            (if h2 : b⁻¹ * x⁻¹ * b ∈ T₂ then (θ₂ ⟨b⁻¹ * x⁻¹ * b, h2⟩ : k) else 0) =
          ∑ _b : G, ∑ g : G, ∑ t : G,
            (if h1 : g⁻¹ * t * g ∈ T₁ then (θ₁ ⟨g⁻¹ * t * g, h1⟩ : k) else 0) *
            (if h2 : t ∈ T₂ then ((θ₂ ⟨t, h2⟩)⁻¹ : k) else 0) by
          refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
          refine Fintype.sum_equiv (Equiv.mulLeft b).symm _ _ fun a => ?_
          refine Fintype.sum_equiv
            { toFun := fun x => b⁻¹ * x * b, invFun := fun t => b * t * b⁻¹
              left_inv := fun x => by group, right_inv := fun t => by group } _ _ fun x => ?_
          dsimp only [Equiv.mulLeft_symm_apply, Equiv.coe_fn_mk]
          rw [show a⁻¹ * x * a = (b⁻¹ * a)⁻¹ * (b⁻¹ * x * b) * (b⁻¹ * a) by group,
            show b⁻¹ * x⁻¹ * b = (b⁻¹ * x * b)⁻¹ by group]; congr 1
          by_cases ht : b⁻¹ * x * b ∈ T₂
          · have htinv : (b⁻¹ * x * b)⁻¹ ∈ T₂ := T₂.inv_mem ht
            simp only [ht, htinv, ↓reduceDIte]
            rw [show (⟨(b⁻¹ * x * b)⁻¹, htinv⟩ : T₂) = (⟨b⁻¹ * x * b, ht⟩ : T₂)⁻¹ from rfl,
              map_inv, Units.val_inv_eq_inv_val]
          · have htinv : (b⁻¹ * x * b)⁻¹ ∉ T₂ := fun h => ht (by simpa using T₂.inv_mem h)
            simp only [ht, htinv, ↓reduceDIte],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]]
  simp_rw [mackey_inner_sum_eq]; field_simp [hGne]
/-- Disjoint geometric conjugacy classes give orthogonal induced torus characters. -/
theorem characterPairing_ind_eq_zero_of_disjoint_conjugacy {G k : Type*} [Group G] [Fintype G]
    [Field k] [Invertible (Nat.card G : k)]
    (T₁ T₂ : Subgroup G) (θ₁ : T₁ →* kˣ) (θ₂ : T₂ →* kˣ)
    (hdisj : ∀ g : G, ¬∀ (t : T₂) (ht : g⁻¹ * (t : G) * g ∈ T₁),
      (θ₁ ⟨g⁻¹ * t * g, ht⟩ : k) = (θ₂ t : k)) :
    ClassFunction.characterPairing
        (Subgroup.indClassFunction T₁ (linearCharClassFunction θ₁))
        (Subgroup.indClassFunction T₂ (linearCharClassFunction θ₂)) = 0 := by
  rw [characterPairing_ind_linearChar_eq_sum, Finset.sum_eq_zero, mul_zero]
  intro g _; split_ifs with h <;> [exact absurd h (hdisj g); rfl]
/-- Orthogonality of disjoint Lusztig series: virtual characters in the linear spans of disjoint
families of simple `FDRep k G` characters have zero character pairing. -/
theorem characterPairing_lusztigSeries_eq_zero_of_disjoint {G k : Type*}
    [Group G] [Fintype G] [Field k] {S₁ S₂ : Set (FDRep k G)}
    (hS₁ : ∀ V ∈ S₁, CategoryTheory.Simple V) (hS₂ : ∀ W ∈ S₂, CategoryTheory.Simple W)
    (hdisj : ∀ V ∈ S₁, ∀ W ∈ S₂, IsEmpty (V ≅ W)) {χ₁ χ₂ : ClassFunction k G}
    (hχ₁ : χ₁ ∈ Submodule.span k (ClassFunction.ofFDRep '' S₁))
    (hχ₂ : χ₂ ∈ Submodule.span k (ClassFunction.ofFDRep '' S₂)) :
    ClassFunction.characterPairing χ₁ χ₂ = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
    (fun _ _ _ hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hχ₁
  rintro _ ⟨V, hV, rfl⟩; have : CategoryTheory.Simple V := hS₁ V hV
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun _ _ _ hx => by rw [map_smul, hx, smul_zero]) hχ₂
  rintro _ ⟨W, hW, rfl⟩; have : CategoryTheory.Simple W := hS₂ W hW
  exact ClassFunction.characterPairing_ofFDRep_eq_zero V W (hdisj V hV W hW)

/-! ### Non-vacuity witnesses -/
/-- Non-vacuity witness for `symplecticCartanDatum 2`. -/
theorem witness_symplecticCartan_two :
    (symplecticCartanDatum 2).cartan = !![2, -1; -2, 2] ∧
    (symplecticCartanDatum 2).symmetrizer 0 = 2 ∧
    (symplecticCartanDatum 2).symmetrizer 1 = 1 ∧
    (symplecticCartanDatum 2).symmetrizedMatrix.PosDef :=
  ⟨CartanMatrix.C_two, rfl, rfl, symplecticCartan_symmetrizedMatrix_posDef 2⟩
/-- Non-vacuity witness for `Sp₄(𝔽₃)`: Steinberg degree `81` and trivial degree `1`. -/
theorem witness_weylTorusOrderPoly_sp4_q3 :
    (sp4WeylMatrices.card : ℚ)⁻¹ * ∑ w ∈ sp4WeylMatrices, (((1 : ℤ) * torusSign w : ℤ) : ℚ) *
        deligneLusztigVirtualDim 1 (((3 : ℚ) ^ 2 - 1) * ((3 : ℚ) ^ 4 - 1)) w 3 = 81 ∧
    (sp4WeylMatrices.card : ℚ)⁻¹ * ∑ w ∈ sp4WeylMatrices,
        deligneLusztigVirtualDim 1 (((3 : ℚ) ^ 2 - 1) * ((3 : ℚ) ^ 4 - 1)) w 3 = 1 :=
  ⟨by have h := deligneLusztig_virtualDim_steinbergSum_sp4 (q := 3)
        (by norm_num) (by norm_num) (by norm_num); norm_num at h ⊢; exact h,
    deligneLusztig_virtualDim_trivialSum_sp4 (q := 3) (by norm_num) (by norm_num) (by norm_num)⟩
/-- Non-vacuity witness for `characterPairing_ind_eq_zero_of_disjoint_conjugacy`. -/
theorem witness_disjoint_torus_characters_perm2 :
    ∃ (θ₁ θ₂ : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℚˣ), θ₁ ≠ θ₂ ∧
      ClassFunction.characterPairing
        (Subgroup.indClassFunction (⊤ : Subgroup (Equiv.Perm (Fin 2))) (linearCharClassFunction θ₁))
        (Subgroup.indClassFunction (⊤ : Subgroup (Equiv.Perm (Fin 2)))
          (linearCharClassFunction θ₂)) = 0 := by
  let θ₁ : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℚˣ := 1
  let θ₂ : (⊤ : Subgroup (Equiv.Perm (Fin 2))) →* ℚˣ :=
    (Units.map (Int.castRingHom ℚ).toMonoidHom).comp
      (Equiv.Perm.sign.comp (⊤ : Subgroup (Equiv.Perm (Fin 2))).subtype)
  have : Invertible (Nat.card (Equiv.Perm (Fin 2)) : ℚ) := by
    rw [show (Nat.card (Equiv.Perm (Fin 2)) : ℚ) = 2 by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num]
    exact invertibleOfNonzero (by norm_num)
  refine ⟨θ₁, θ₂, fun heq => ?_, characterPairing_ind_eq_zero_of_disjoint_conjugacy _ _ θ₁ θ₂
    fun g hall => ?_⟩
  · have hval := congr_arg (fun f => (f ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ : ℚ)) heq
    simp [θ₁, θ₂, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hval; norm_num at hval
  · have h1 := hall ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ (Subgroup.mem_top _)
    simp [θ₁, θ₂, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h1; norm_num at h1

end DeligneLusztigAndSteinberg

end LinearAlgebra.SpinCCartanInterop
