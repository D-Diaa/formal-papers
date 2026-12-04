module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Tactic.Ring

/-!
# Third-Order Tensors, Piezoelectric and Kleinman Symmetries, and Congruence

Algebraic API for third-order tensors `PaperLib.ThirdOrderTensor I R := I → I → I → R` over
commutative semirings, rings, strict ordered rings, and fields: multilinear evaluation and its
bundled `MultilinearMap`, quadratic right and bilinear left contractions, rank-1 outer products,
Frobenius inner product and squared norm, piezoelectric and Kleinman symmetry predicates (`S₃`
permutation invariance, field rank-1 characterization, evaluation symmetries, and polarization),
matrix congruence `congrMat`, and explicit `Fin 3` separation witnesses.

## Main declarations

* `PaperLib.ThirdOrderTensor`: `abbrev` for `I → I → I → R`.
* `PaperLib.ThirdOrderTensor.eval`, `PaperLib.ThirdOrderTensor.toMultilinearMap`: trilinear
  evaluation and bundled `MultilinearMap R (fun _ : Fin 3 ↦ I → R) R`.
* `PaperLib.ThirdOrderTensor.contractRight`, `PaperLib.ThirdOrderTensor.contractLeft`:
  right/left contractions.
* `PaperLib.ThirdOrderTensor.rankOneOuter`: rank-1 outer product `u ⊗ v ⊗ w`.
* `PaperLib.ThirdOrderTensor.frobInner`, `PaperLib.ThirdOrderTensor.frobNormSq`: Frobenius inner
  product and squared norm, residual expansion, and nonnegativity/definiteness over strict
  ordered rings.
* `PaperLib.ThirdOrderTensor.IsPiezoelectric`,
  `PaperLib.ThirdOrderTensor.IsKleinmanSymmetric`: symmetry predicates,
  `isKleinmanSymmetric_iff_perm`, linear closure, `isPiezoelectric_rankOneOuter_iff`, evaluation
  symmetries, and `IsPiezoelectric.eq_zero_of_forall_eval_eq_zero`.
* `PaperLib.ThirdOrderTensor.congrMat`: multilinear congruence `(Q, Q, Q) · T`, functoriality,
  contraction intertwining, symmetry preservation, and orthogonal invariance of
  `frobInner`/`frobNormSq`.
* `PaperLib.ThirdOrderTensor.exists_isKleinmanSymmetric_ne_zero`,
  `PaperLib.ThirdOrderTensor.exists_isPiezoelectric_not_isKleinmanSymmetric`,
  `PaperLib.ThirdOrderTensor.exists_not_isPiezoelectric`: nontrivial separation witnesses on
  `Fin 3`.

## References

* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  AMS, 2011, `doi:10.1090/gsm/128`.
* W. Zou, C. Tang, and E. Pan, *Symmetry types of the piezoelectric tensor and their
  identification*, Proc. R. Soc. A 469 (2013), `doi:10.1098/rspa.2012.0755`.
* H. Che, H. Chen, and Y. Wang, *C-eigenvalue inclusion theorems for piezoelectric-type
  tensors*, Appl. Math. Lett. 87 (2018), `doi:10.1016/j.aml.2018.09.014`.
-/

public section

open scoped Matrix

namespace PaperLib

/-- A third-order tensor indexed by `I` with entries in `R`, represented as `I → I → I → R`. -/
abbrev ThirdOrderTensor (I : Type*) (R : Type*) := I → I → I → R

namespace ThirdOrderTensor

section RankOneBasic
variable {I R : Type*}

/-- The rank-1 outer product `u ⊗ v ⊗ w` with `(i, j, k)` entry `u i * v j * w k`. -/
def rankOneOuter [Mul R] (u v w : I → R) : ThirdOrderTensor I R :=
  fun i j k ↦ u i * v j * w k

/-- Definitional formula for `rankOneOuter`. -/
theorem rankOneOuter_def [Mul R] (u v w : I → R) :
    rankOneOuter u v w = fun i j k ↦ u i * v j * w k := by rfl

/-- Entrywise evaluation of `rankOneOuter u v w`. -/
@[simp, grind =] theorem rankOneOuter_apply [Mul R] (u v w : I → R) (i j k : I) :
    rankOneOuter u v w i j k = u i * v j * w k := by rfl

/-- Scalar multiplication on `rankOneOuter` scales the first vector factor. -/
theorem smul_rankOneOuter [Semigroup R] (c : R) (u v w : I → R) :
    c • rankOneOuter u v w = rankOneOuter (c • u) v w := by
  funext i j k; simp [rankOneOuter_apply, smul_eq_mul, mul_assoc]

/-- The rank-1 outer product vanishes when its first factor is zero. -/
@[simp] theorem rankOneOuter_zero_left [MulZeroClass R] (v w : I → R) :
    rankOneOuter (0 : I → R) v w = 0 := by funext i j k; simp

/-- The rank-1 outer product vanishes when its second factor is zero. -/
@[simp] theorem rankOneOuter_zero_mid [MulZeroClass R] (u w : I → R) :
    rankOneOuter u (0 : I → R) w = 0 := by funext i j k; simp

/-- The rank-1 outer product vanishes when its third factor is zero. -/
@[simp] theorem rankOneOuter_zero_right [MulZeroClass R] (u v : I → R) :
    rankOneOuter u v (0 : I → R) = 0 := by funext i j k; simp

end RankOneBasic

section CommSemiring
variable {I R : Type*} [CommSemiring R] [Fintype I]

private theorem sum_double_congr {f g : I → I → R} (h : ∀ i j, f i j = g i j) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j

private theorem sum_triple_congr {f g : I → I → I → R} (h : ∀ i j k, f i j k = g i j k) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ j, ∑ k, g i j k :=
  Finset.sum_congr rfl fun i _ ↦ sum_double_congr (h i)

private theorem sum_triple_mul_distrib (f g h : I → R) :
    ∑ i, ∑ j, ∑ k, f i * g j * h k = (∑ i, f i) * (∑ j, g j) * (∑ k, h k) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Trilinear evaluation `∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k` of a third-order tensor. -/
def eval (T : ThirdOrderTensor I R) (x y z : I → R) : R :=
  ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k

/-- Definitional formula for `eval`. -/
theorem eval_def (T : ThirdOrderTensor I R) :
    T.eval = fun x y z ↦ ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k := by rfl

/-- Coordinate sum formula for `eval`. -/
@[simp, grind =] theorem eval_apply (T : ThirdOrderTensor I R) (x y z : I → R) :
    T.eval x y z = ∑ i, ∑ j, ∑ k, T i j k * x i * y j * z k := by rfl

/-- Evaluating the zero tensor returns zero. -/
theorem eval_zero (x y z : I → R) : (0 : ThirdOrderTensor I R).eval x y z = 0 := by simp

/-- Evaluation is additive in the tensor argument. -/
theorem eval_add (T S : ThirdOrderTensor I R) (x y z : I → R) :
    (T + S).eval x y z = T.eval x y z + S.eval x y z := by
  simp only [eval_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Evaluation is homogeneous in the tensor argument. -/
theorem eval_smul (c : R) (T : ThirdOrderTensor I R) (x y z : I → R) :
    (c • T).eval x y z = c * T.eval x y z := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Evaluation is additive in its first vector argument. -/
theorem eval_add_first (T : ThirdOrderTensor I R) (x₁ x₂ y z : I → R) :
    T.eval (x₁ + x₂) y z = T.eval x₁ y z + T.eval x₂ y z := by
  simp only [eval_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Evaluation is additive in its second vector argument. -/
theorem eval_add_second (T : ThirdOrderTensor I R) (x y₁ y₂ z : I → R) :
    T.eval x (y₁ + y₂) z = T.eval x y₁ z + T.eval x y₂ z := by
  simp only [eval_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Evaluation is additive in its third vector argument. -/
theorem eval_add_third (T : ThirdOrderTensor I R) (x y z₁ z₂ : I → R) :
    T.eval x y (z₁ + z₂) = T.eval x y z₁ + T.eval x y z₂ := by
  simp only [eval_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Evaluation is homogeneous in its first vector argument. -/
theorem eval_smul_first (T : ThirdOrderTensor I R) (c : R) (x y z : I → R) :
    T.eval (c • x) y z = c * T.eval x y z := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_triple_congr fun _ _ _ ↦ by ring

/-- Evaluation is homogeneous in its second vector argument. -/
theorem eval_smul_second (T : ThirdOrderTensor I R) (c : R) (x y z : I → R) :
    T.eval x (c • y) z = c * T.eval x y z := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_triple_congr fun _ _ _ ↦ by ring

/-- Evaluation is homogeneous in its third vector argument. -/
theorem eval_smul_third (T : ThirdOrderTensor I R) (c : R) (x y z : I → R) :
    T.eval x y (c • z) = c * T.eval x y z := by
  simp only [eval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_triple_congr fun _ _ _ ↦ by ring

/-- Evaluation vanishes when the first vector argument is zero. -/
theorem eval_zero_first (T : ThirdOrderTensor I R) (y z : I → R) : T.eval 0 y z = 0 := by simp

/-- Evaluation vanishes when the second vector argument is zero. -/
theorem eval_zero_second (T : ThirdOrderTensor I R) (x z : I → R) : T.eval x 0 z = 0 := by simp

/-- Evaluation vanishes when the third vector argument is zero. -/
theorem eval_zero_third (T : ThirdOrderTensor I R) (x y : I → R) : T.eval x y 0 = 0 := by simp

private theorem eval_piSingle [DecidableEq I] (T : ThirdOrderTensor I R) (i j k : I) :
    T.eval (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = T i j k := by
  simp [eval_apply, Pi.single_apply]

/-- View a third-order tensor as a bundled trilinear map `Fin 3 → (I → R) → R`. -/
def toMultilinearMap (T : ThirdOrderTensor I R) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ I → R) R where
  toFun v := T.eval (v 0) (v 1) (v 2)
  map_update_add' := @fun inst m i x y ↦ by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i
    · exact T.eval_add_first x y (m 1) (m 2)
    · exact T.eval_add_second (m 0) x y (m 2)
    · exact T.eval_add_third (m 0) (m 1) x y
  map_update_smul' := @fun inst m i c x ↦ by
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases i
    · exact T.eval_smul_first c x (m 1) (m 2)
    · exact T.eval_smul_second c (m 0) x (m 2)
    · exact T.eval_smul_third c (m 0) (m 1) x

/-- Evaluating `toMultilinearMap` on `v : Fin 3 → I → R` equals `T.eval (v 0) (v 1) (v 2)`. -/
@[simp, grind =] theorem toMultilinearMap_apply (T : ThirdOrderTensor I R) (v : Fin 3 → I → R) :
    T.toMultilinearMap v = T.eval (v 0) (v 1) (v 2) := by rfl

/-- Quadratic right contraction `i ↦ ∑ j, ∑ k, T i j k * y j * y k`. -/
def contractRight (T : ThirdOrderTensor I R) (y : I → R) : I → R :=
  fun i ↦ ∑ j, ∑ k, T i j k * y j * y k

/-- Definitional formula for `contractRight`. -/
theorem contractRight_def (T : ThirdOrderTensor I R) (y : I → R) :
    T.contractRight y = fun i ↦ ∑ j, ∑ k, T i j k * y j * y k := by rfl

/-- Entrywise formula for `contractRight`. -/
@[simp, grind =] theorem contractRight_apply (T : ThirdOrderTensor I R) (y : I → R) (i : I) :
    T.contractRight y i = ∑ j, ∑ k, T i j k * y j * y k := by rfl

/-- Right contraction of the zero tensor is zero. -/
@[simp] theorem contractRight_zero (y : I → R) :
    (0 : ThirdOrderTensor I R).contractRight y = 0 := by funext i; simp

/-- Right contraction against the zero vector is zero. -/
@[simp] theorem contractRight_zero_vec (T : ThirdOrderTensor I R) :
    T.contractRight 0 = 0 := by funext i; simp

/-- Right contraction is additive in the tensor argument. -/
theorem contractRight_add_tensor (T S : ThirdOrderTensor I R) (y : I → R) :
    (T + S).contractRight y = T.contractRight y + S.contractRight y := by
  funext i; simp only [contractRight_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right contraction is homogeneous in the tensor argument. -/
theorem contractRight_smul_tensor (c : R) (T : ThirdOrderTensor I R) (y : I → R) :
    (c • T).contractRight y = c • T.contractRight y := by
  funext i; simp only [contractRight_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right contraction is quadratic (degree `2` homogeneous) in the vector argument. -/
theorem contractRight_smul (T : ThirdOrderTensor I R) (c : R) (y : I → R) :
    T.contractRight (c • y) = (c ^ 2) • T.contractRight y := by
  funext i; simp only [contractRight_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_double_congr fun _ _ ↦ by ring

/-- Pairing `x` with `T.contractRight y` recovers `T.eval x y y`. -/
theorem dotProduct_contractRight (T : ThirdOrderTensor I R) (x y : I → R) :
    x ⬝ᵥ T.contractRight y = T.eval x y y := by
  simp only [dotProduct, contractRight_apply, eval_apply, Finset.mul_sum]
  exact sum_triple_congr fun _ _ _ ↦ by ring

/-- Bilinear left contraction `k ↦ ∑ i, ∑ j, T i j k * x i * y j`. -/
def contractLeft (T : ThirdOrderTensor I R) (x y : I → R) : I → R :=
  fun k ↦ ∑ i, ∑ j, T i j k * x i * y j

/-- Definitional formula for `contractLeft`. -/
theorem contractLeft_def (T : ThirdOrderTensor I R) (x y : I → R) :
    T.contractLeft x y = fun k ↦ ∑ i, ∑ j, T i j k * x i * y j := by rfl

/-- Entrywise formula for `contractLeft`. -/
@[simp, grind =] theorem contractLeft_apply (T : ThirdOrderTensor I R) (x y : I → R) (k : I) :
    T.contractLeft x y k = ∑ i, ∑ j, T i j k * x i * y j := by rfl

/-- Left contraction of the zero tensor is zero. -/
@[simp] theorem contractLeft_zero (x y : I → R) :
    (0 : ThirdOrderTensor I R).contractLeft x y = 0 := by funext k; simp

/-- Left contraction is additive in the tensor argument. -/
theorem contractLeft_add_tensor (T S : ThirdOrderTensor I R) (x y : I → R) :
    (T + S).contractLeft x y = T.contractLeft x y + S.contractLeft x y := by
  funext k; simp only [contractLeft_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left contraction is homogeneous in the tensor argument. -/
theorem contractLeft_smul_tensor (c : R) (T : ThirdOrderTensor I R) (x y : I → R) :
    (c • T).contractLeft x y = c • T.contractLeft x y := by
  funext k; simp only [contractLeft_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Left contraction is homogeneous in its first vector argument. -/
theorem contractLeft_smul_left (T : ThirdOrderTensor I R) (c : R) (x y : I → R) :
    T.contractLeft (c • x) y = c • T.contractLeft x y := by
  funext k; simp only [contractLeft_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_double_congr fun _ _ ↦ by ring

/-- Left contraction is homogeneous in its second vector argument. -/
theorem contractLeft_smul_right (T : ThirdOrderTensor I R) (c : R) (x y : I → R) :
    T.contractLeft x (c • y) = c • T.contractLeft x y := by
  funext k; simp only [contractLeft_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_double_congr fun _ _ ↦ by ring

/-- Pairing `z` with `T.contractLeft x y` recovers `T.eval x y z`. -/
theorem dotProduct_contractLeft (T : ThirdOrderTensor I R) (x y z : I → R) :
    z ⬝ᵥ T.contractLeft x y = T.eval x y z := by
  simp only [dotProduct, contractLeft_apply, eval_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_double_congr fun _ _ ↦ by ring

/-- Evaluating a rank-1 outer product factors as the product of three dot products. -/
theorem rankOneOuter_eval (u v w x y z : I → R) :
    (rankOneOuter u v w).eval x y z = (u ⬝ᵥ x) * (v ⬝ᵥ y) * (w ⬝ᵥ z) := by
  rw [eval_apply, dotProduct, dotProduct, dotProduct, ← sum_triple_mul_distrib]
  exact sum_triple_congr fun _ _ _ ↦ by simp only [rankOneOuter_apply]; ring

/-- Right contraction of a rank-1 outer product scales its first vector factor. -/
theorem rankOneOuter_contractRight (u v w y : I → R) :
    (rankOneOuter u v w).contractRight y = ((v ⬝ᵥ y) * (w ⬝ᵥ y)) • u := by
  funext i
  simp only [contractRight_apply, rankOneOuter_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ j, ∑ k, u i * v j * w k * y j * y k
      = ∑ j, ∑ k, (v j * y j) * (w k * y k) * u i := sum_double_congr fun _ _ ↦ by ring
    _ = (∑ j, v j * y j) * (∑ k, w k * y k) * u i := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Frobenius inner product `∑ i, ∑ j, ∑ k, T i j k * S i j k` of two third-order tensors. -/
def frobInner (T S : ThirdOrderTensor I R) : R :=
  ∑ i, ∑ j, ∑ k, T i j k * S i j k

/-- Definitional formula for `frobInner`. -/
theorem frobInner_def (T : ThirdOrderTensor I R) :
    T.frobInner = fun S ↦ ∑ i, ∑ j, ∑ k, T i j k * S i j k := by rfl

/-- Coordinate sum formula for `frobInner`. -/
@[simp, grind =] theorem frobInner_apply (T S : ThirdOrderTensor I R) :
    T.frobInner S = ∑ i, ∑ j, ∑ k, T i j k * S i j k := by rfl

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm (T S : ThirdOrderTensor I R) : T.frobInner S = S.frobInner T :=
  sum_triple_congr fun _ _ _ ↦ mul_comm _ _

/-- The Frobenius inner product with zero on the left is zero. -/
theorem frobInner_zero_left (S : ThirdOrderTensor I R) :
    (0 : ThirdOrderTensor I R).frobInner S = 0 := by simp

/-- The Frobenius inner product with zero on the right is zero. -/
theorem frobInner_zero_right (T : ThirdOrderTensor I R) : T.frobInner 0 = 0 := by simp

/-- Left additivity of the Frobenius inner product. -/
theorem frobInner_add_left (T₁ T₂ S : ThirdOrderTensor I R) :
    (T₁ + T₂).frobInner S = T₁.frobInner S + T₂.frobInner S := by
  simp only [frobInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the Frobenius inner product. -/
theorem frobInner_add_right (T S₁ S₂ : ThirdOrderTensor I R) :
    T.frobInner (S₁ + S₂) = T.frobInner S₁ + T.frobInner S₂ := by
  simp only [frobInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left homogeneity of the Frobenius inner product. -/
theorem frobInner_smul_left (c : R) (T S : ThirdOrderTensor I R) :
    (c • T).frobInner S = c * T.frobInner S := by
  simp only [frobInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Right homogeneity of the Frobenius inner product. -/
theorem frobInner_smul_right (c : R) (T S : ThirdOrderTensor I R) :
    T.frobInner (c • S) = c * T.frobInner S := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- The Frobenius inner product of `T` with `u ⊗ v ⊗ w` equals `T.eval u v w`. -/
theorem frobInner_rankOneOuter (T : ThirdOrderTensor I R) (u v w : I → R) :
    T.frobInner (rankOneOuter u v w) = T.eval u v w :=
  sum_triple_congr fun _ _ _ ↦ by simp only [rankOneOuter_apply]; ring

/-- Squared Frobenius norm `T.frobInner T` of a third-order tensor. -/
def frobNormSq (T : ThirdOrderTensor I R) : R := T.frobInner T

/-- Definitional formula for `frobNormSq`. -/
theorem frobNormSq_def (T : ThirdOrderTensor I R) : T.frobNormSq = T.frobInner T := by rfl

/-- Explicit sum-of-squares formula for `frobNormSq`. -/
theorem frobNormSq_eq_sum_sq (T : ThirdOrderTensor I R) :
    T.frobNormSq = ∑ i, ∑ j, ∑ k, (T i j k) ^ 2 := by
  simp only [frobNormSq_def, frobInner_apply, sq]

/-- The squared Frobenius norm of the zero tensor is zero. -/
@[simp] theorem frobNormSq_zero : (0 : ThirdOrderTensor I R).frobNormSq = 0 := by
  simp [frobNormSq_def]

/-- Scaling a tensor by `c` scales its squared Frobenius norm by `c ^ 2`. -/
theorem frobNormSq_smul (c : R) (T : ThirdOrderTensor I R) :
    (c • T).frobNormSq = c ^ 2 * T.frobNormSq := by
  rw [frobNormSq_def, frobInner_smul_left, frobInner_smul_right, frobNormSq_def, sq, mul_assoc]

/-- The squared Frobenius norm of a rank-1 outer product factors into squared vector norms. -/
theorem frobNormSq_rankOneOuter (u v w : I → R) :
    (rankOneOuter u v w).frobNormSq = (u ⬝ᵥ u) * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  rw [frobNormSq_def, frobInner_rankOneOuter, rankOneOuter_eval]

end CommSemiring

section CommRing
variable {I R : Type*} [CommRing R] [Fintype I]

/-- Negating the tensor negates its trilinear evaluation. -/
theorem eval_neg (T : ThirdOrderTensor I R) (x y z : I → R) :
    (-T).eval x y z = -T.eval x y z := by
  simp only [eval_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Evaluation respects tensor subtraction. -/
theorem eval_sub (T S : ThirdOrderTensor I R) (x y z : I → R) :
    (T - S).eval x y z = T.eval x y z - S.eval x y z := by
  rw [sub_eq_add_neg, eval_add, eval_neg, ← sub_eq_add_neg]

/-- Negating the first vector argument negates `eval`. -/
theorem eval_neg_first (T : ThirdOrderTensor I R) (x y z : I → R) :
    T.eval (-x) y z = -T.eval x y z := by simp

/-- Negating the second vector argument negates `eval`. -/
theorem eval_neg_second (T : ThirdOrderTensor I R) (x y z : I → R) :
    T.eval x (-y) z = -T.eval x y z := by simp

/-- Negating the third vector argument negates `eval`. -/
theorem eval_neg_third (T : ThirdOrderTensor I R) (x y z : I → R) :
    T.eval x y (-z) = -T.eval x y z := by simp

/-- Right contraction is even in its vector argument. -/
theorem contractRight_neg_vec (T : ThirdOrderTensor I R) (y : I → R) :
    T.contractRight (-y) = T.contractRight y := by
  simpa using T.contractRight_smul (-1 : R) y

/-- Left contraction is odd in its first vector argument. -/
theorem contractLeft_neg_left (T : ThirdOrderTensor I R) (x y : I → R) :
    T.contractLeft (-x) y = -T.contractLeft x y := by
  simpa using T.contractLeft_smul_left (-1 : R) x y

/-- Left contraction is odd in its second vector argument. -/
theorem contractLeft_neg_right (T : ThirdOrderTensor I R) (x y : I → R) :
    T.contractLeft x (-y) = -T.contractLeft x y := by
  simpa using T.contractLeft_smul_right (-1 : R) x y

/-- Expansion of the squared Frobenius norm of a difference `T - S`. -/
theorem frobNormSq_sub (T S : ThirdOrderTensor I R) :
    (T - S).frobNormSq = T.frobNormSq - 2 * T.frobInner S + S.frobNormSq := by
  simp only [frobNormSq_def, frobInner_apply, Pi.sub_apply]
  have hterm (i j k : I) : (T i j k - S i j k) * (T i j k - S i j k) =
      T i j k * T i j k - 2 * (T i j k * S i j k) + S i j k * S i j k := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Expansion of the squared Frobenius norm of the rank-1 residual `T - α • (u ⊗ v ⊗ w)`. -/
theorem frobNormSq_sub_smul_rankOneOuter (T : ThirdOrderTensor I R) (α : R) (u v w : I → R) :
    (T - α • rankOneOuter u v w).frobNormSq =
      T.frobNormSq - 2 * α * T.eval u v w + α ^ 2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v) * (w ⬝ᵥ w)) := by
  rw [frobNormSq_sub, frobInner_smul_right, frobInner_rankOneOuter, frobNormSq_smul,
    frobNormSq_rankOneOuter]; ring

end CommRing

section StrictOrderedRing
variable {I R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype I]

/-- The squared Frobenius norm is nonnegative over a strict ordered commutative ring. -/
theorem frobNormSq_nonneg (T : ThirdOrderTensor I R) : 0 ≤ T.frobNormSq := by
  rw [frobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Over a strict ordered commutative ring, `T.frobNormSq = 0` if and only if `T = 0`. -/
theorem frobNormSq_eq_zero_iff (T : ThirdOrderTensor I R) : T.frobNormSq = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact frobNormSq_zero⟩
  rw [frobNormSq_eq_sum_sq] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
  funext i j k
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (hi i (Finset.mem_univ i))
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp (hj j (Finset.mem_univ j)) k (Finset.mem_univ k))

end StrictOrderedRing

section Symmetries
variable {I R : Type*}

/-- Piezoelectric symmetry: invariance under swapping the last two indices `T i j k = T i k j`. -/
def IsPiezoelectric (T : ThirdOrderTensor I R) : Prop :=
  ∀ i j k, T i j k = T i k j

/-- Kleinman (full) symmetry: invariance under cyclic shifts and swapping the last two indices. -/
def IsKleinmanSymmetric (T : ThirdOrderTensor I R) : Prop :=
  (∀ i j k, T i j k = T j k i) ∧ (∀ i j k, T i j k = T i k j)

/-- Characterization of `IsPiezoelectric`. -/
@[grind =] theorem isPiezoelectric_iff (T : ThirdOrderTensor I R) :
    T.IsPiezoelectric ↔ ∀ i j k, T i j k = T i k j := Iff.rfl

/-- Characterization of `IsKleinmanSymmetric`. -/
@[grind =] theorem isKleinmanSymmetric_iff (T : ThirdOrderTensor I R) :
    T.IsKleinmanSymmetric ↔ (∀ i j k, T i j k = T j k i) ∧ (∀ i j k, T i j k = T i k j) := Iff.rfl

/-- Every Kleinman-symmetric tensor is piezoelectric. -/
theorem IsKleinmanSymmetric.isPiezoelectric {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) : T.IsPiezoelectric := hT.2

/-- Left cyclic shift invariance for Kleinman-symmetric tensors: `T i j k = T j k i`. -/
theorem IsKleinmanSymmetric.cycle_left {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (i j k : I) : T i j k = T j k i := hT.1 i j k

/-- Right cyclic shift invariance for Kleinman-symmetric tensors: `T i j k = T k i j`. -/
theorem IsKleinmanSymmetric.cycle_right {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (i j k : I) : T i j k = T k i j :=
  (hT.1 i j k).trans (hT.1 j k i)

/-- Swapping the last two indices of a Kleinman-symmetric tensor preserves entries. -/
theorem IsKleinmanSymmetric.swap_23 {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (i j k : I) : T i j k = T i k j := hT.2 i j k

/-- Swapping the first two indices of a Kleinman-symmetric tensor preserves entries. -/
theorem IsKleinmanSymmetric.swap_12 {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (i j k : I) : T i j k = T j i k :=
  (hT.1 i j k).trans (hT.2 j k i)

/-- Swapping the first and third indices of a Kleinman-symmetric tensor preserves entries. -/
theorem IsKleinmanSymmetric.swap_13 {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (i j k : I) : T i j k = T k j i :=
  (hT.2 i j k).trans (hT.1 i k j)

/-- A third-order tensor is Kleinman-symmetric if and only if it is invariant under all
permutations in `Equiv.Perm (Fin 3)`. -/
theorem isKleinmanSymmetric_iff_perm (T : ThirdOrderTensor I R) :
    T.IsKleinmanSymmetric ↔ ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → I),
      T (v (σ 0)) (v (σ 1)) (v (σ 2)) = T (v 0) (v 1) (v 2) := by
  constructor
  · intro hT σ v
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize σ 0 = a at h01 h02; generalize σ 1 = b at h01 h12; generalize σ 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | contradiction
      | rfl
      | exact (hT.swap_23 (v 0) (v 1) (v 2)).symm
      | exact (hT.swap_12 (v 0) (v 1) (v 2)).symm
      | exact (hT.cycle_left (v 0) (v 1) (v 2)).symm
      | exact (hT.cycle_right (v 0) (v 1) (v 2)).symm
      | exact (hT.swap_13 (v 0) (v 1) (v 2)).symm
  · intro h
    refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_⟩
    · let cyc : Equiv.Perm (Fin 3) :=
        ⟨fun | 0 => 1 | 1 => 2 | 2 => 0, fun | 0 => 2 | 1 => 0 | 2 => 1,
          fun t ↦ by fin_cases t <;> rfl, fun t ↦ by fin_cases t <;> rfl⟩
      exact (h cyc fun | 0 => i | 1 => j | 2 => k).symm
    · let sw : Equiv.Perm (Fin 3) :=
        ⟨fun | 0 => 0 | 1 => 2 | 2 => 1, fun | 0 => 0 | 1 => 2 | 2 => 1,
          fun t ↦ by fin_cases t <;> rfl, fun t ↦ by fin_cases t <;> rfl⟩
      exact (h sw fun | 0 => i | 1 => j | 2 => k).symm

/-- The zero tensor is piezoelectric. -/
theorem isPiezoelectric_zero [Zero R] : (0 : ThirdOrderTensor I R).IsPiezoelectric :=
  fun _ _ _ ↦ rfl

/-- The sum of two piezoelectric tensors is piezoelectric. -/
theorem IsPiezoelectric.add [Add R] {T S : ThirdOrderTensor I R}
    (hT : T.IsPiezoelectric) (hS : S.IsPiezoelectric) : (T + S).IsPiezoelectric :=
  fun i j k ↦ congrArg₂ (· + ·) (hT i j k) (hS i j k)

/-- The negation of a piezoelectric tensor is piezoelectric. -/
theorem IsPiezoelectric.neg [Neg R] {T : ThirdOrderTensor I R}
    (hT : T.IsPiezoelectric) : (-T).IsPiezoelectric := fun i j k ↦ congrArg (- ·) (hT i j k)

/-- The difference of two piezoelectric tensors is piezoelectric. -/
theorem IsPiezoelectric.sub [Sub R] {T S : ThirdOrderTensor I R}
    (hT : T.IsPiezoelectric) (hS : S.IsPiezoelectric) : (T - S).IsPiezoelectric :=
  fun i j k ↦ congrArg₂ (· - ·) (hT i j k) (hS i j k)

/-- Scaling a piezoelectric tensor preserves piezoelectric symmetry. -/
theorem IsPiezoelectric.smul {α : Type*} [SMul α R] {T : ThirdOrderTensor I R}
    (hT : T.IsPiezoelectric) (c : α) : (c • T).IsPiezoelectric :=
  fun i j k ↦ congrArg (c • ·) (hT i j k)

/-- The zero tensor is Kleinman-symmetric. -/
theorem isKleinmanSymmetric_zero [Zero R] : (0 : ThirdOrderTensor I R).IsKleinmanSymmetric :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The sum of two Kleinman-symmetric tensors is Kleinman-symmetric. -/
theorem IsKleinmanSymmetric.add [Add R] {T S : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (hS : S.IsKleinmanSymmetric) : (T + S).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ congrArg₂ (· + ·) (hT.1 i j k) (hS.1 i j k),
    hT.isPiezoelectric.add hS.isPiezoelectric⟩

/-- The negation of a Kleinman-symmetric tensor is Kleinman-symmetric. -/
theorem IsKleinmanSymmetric.neg [Neg R] {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) : (-T).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ congrArg (- ·) (hT.1 i j k), hT.isPiezoelectric.neg⟩

/-- The difference of two Kleinman-symmetric tensors is Kleinman-symmetric. -/
theorem IsKleinmanSymmetric.sub [Sub R] {T S : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (hS : S.IsKleinmanSymmetric) : (T - S).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ congrArg₂ (· - ·) (hT.1 i j k) (hS.1 i j k),
    hT.isPiezoelectric.sub hS.isPiezoelectric⟩

/-- Scaling a Kleinman-symmetric tensor preserves Kleinman symmetry. -/
theorem IsKleinmanSymmetric.smul {α : Type*} [SMul α R] {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (c : α) : (c • T).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ congrArg (c • ·) (hT.1 i j k), hT.isPiezoelectric.smul c⟩

/-- Any rank-1 tensor `u ⊗ v ⊗ v` over a commutative semigroup is piezoelectric. -/
theorem rankOneOuter_isPiezoelectric [CommSemigroup R] (u v : I → R) :
    (rankOneOuter u v v).IsPiezoelectric := fun i j k ↦ mul_right_comm (u i) (v j) (v k)

/-- Any symmetric rank-1 tensor `u ⊗ u ⊗ u` over a commutative semigroup is Kleinman-symmetric. -/
theorem rankOneOuter_isKleinmanSymmetric [CommSemigroup R] (u : I → R) :
    (rankOneOuter u u u).IsKleinmanSymmetric :=
  ⟨fun i j k ↦ by simp only [rankOneOuter_apply]; rw [mul_assoc, mul_comm (u i)],
    rankOneOuter_isPiezoelectric u u⟩

/-- Over a field, a rank-1 tensor `u ⊗ v ⊗ w` is piezoelectric if and only if at least one factor
vanishes or `w` is a scalar multiple of `v`. -/
theorem isPiezoelectric_rankOneOuter_iff [Field R] (u v w : I → R) :
    (rankOneOuter u v w).IsPiezoelectric ↔ u = 0 ∨ v = 0 ∨ w = 0 ∨ ∃ c : R, w = c • v := by
  constructor
  · intro h; classical
    by_cases hu : u = 0; · exact Or.inl hu
    by_cases hv : v = 0; · exact Or.inr (Or.inl hv)
    by_cases hw : w = 0; · exact Or.inr (Or.inr (Or.inl hw))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    refine Or.inr (Or.inr (Or.inr ⟨w j₀ * (v j₀)⁻¹, funext fun k ↦ ?_⟩))
    have hvw : v j₀ * w k = v k * w j₀ :=
      mul_left_cancel₀ hi₀ (by simpa [rankOneOuter_apply, mul_assoc] using h i₀ j₀ k)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc w k = (v j₀)⁻¹ * (v j₀ * w k) := by rw [← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
      _ = w j₀ * (v j₀)⁻¹ * v k := by rw [hvw]; ring
  · rintro (rfl | rfl | rfl | ⟨c, rfl⟩)
    · rw [rankOneOuter_zero_left]; exact isPiezoelectric_zero
    · rw [rankOneOuter_zero_mid]; exact isPiezoelectric_zero
    · rw [rankOneOuter_zero_right]; exact isPiezoelectric_zero
    · intro i j k; simp only [rankOneOuter_apply, Pi.smul_apply, smul_eq_mul]; ring

end Symmetries

section EvalSymmetries
variable {I R : Type*} [CommSemiring R] [Fintype I]

/-- Piezoelectric evaluation is symmetric in its second and third vector arguments. -/
theorem IsPiezoelectric.eval_swap_23 {T : ThirdOrderTensor I R} (hT : T.IsPiezoelectric)
    (x y z : I → R) : T.eval x y z = T.eval x z y := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_double_congr fun j k ↦ by rw [hT i k j]; ring

/-- Quadratic perturbation formula for evaluating a piezoelectric tensor at
`(x, y + t • v, y + t • v)`. -/
theorem IsPiezoelectric.eval_add_right_pert {T : ThirdOrderTensor I R} (hT : T.IsPiezoelectric)
    (x y v : I → R) (t : R) :
    T.eval x (y + t • v) (y + t • v) =
      T.eval x y y + 2 * t * T.eval x y v + t ^ 2 * T.eval x v v := by
  rw [eval_add_second, eval_add_third, eval_add_third, eval_smul_second, eval_smul_third,
    eval_smul_second, eval_smul_third, hT.eval_swap_23 x v y]; ring

/-- Kleinman-symmetric evaluation is invariant under swapping the first two vector arguments. -/
theorem IsKleinmanSymmetric.eval_swap_12 {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (x y z : I → R) : T.eval x y z = T.eval y x z := by
  simp only [eval_apply]; rw [Finset.sum_comm]
  exact sum_triple_congr fun j i k ↦ by rw [hT.swap_12 i j k]; ring

/-- Kleinman-symmetric evaluation is invariant under swapping the first and third arguments. -/
theorem IsKleinmanSymmetric.eval_swap_13 {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (x y z : I → R) : T.eval x y z = T.eval z y x :=
  (hT.isPiezoelectric.eval_swap_23 x y z).trans
    ((hT.eval_swap_12 x z y).trans (hT.isPiezoelectric.eval_swap_23 z x y))

/-- Kleinman-symmetric evaluation is invariant under cyclic permutation of vector arguments. -/
theorem IsKleinmanSymmetric.eval_cycle {T : ThirdOrderTensor I R}
    (hT : T.IsKleinmanSymmetric) (x y z : I → R) : T.eval x y z = T.eval y z x :=
  (hT.eval_swap_12 x y z).trans (hT.isPiezoelectric.eval_swap_23 y x z)

/-- Polarization lemma: if `2` is a unit in `R` and a piezoelectric tensor `T` satisfies
`T.eval x y y = 0` for all `x y`, then `T = 0`. -/
theorem IsPiezoelectric.eq_zero_of_forall_eval_eq_zero {T : ThirdOrderTensor I R}
    (hT : T.IsPiezoelectric) (h2 : IsUnit (2 : R))
    (heval : ∀ x y, T.eval x y y = 0) : T = 0 := by
  classical
  obtain ⟨u, hu⟩ := h2
  have hall (x y v : I → R) : T.eval x y v = 0 := by
    have hpert := hT.eval_add_right_pert x y v 1
    rw [one_smul, heval x (y + v), heval x y, heval x v] at hpert
    have h2e : (u : R) * T.eval x y v = 0 := by rw [hu]; simpa using hpert.symm
    simpa [← mul_assoc] using congrArg (fun r : R ↦ (↑u⁻¹ : R) * r) h2e
  funext i j k
  have h := hall (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
  rwa [eval_piSingle] at h

end EvalSymmetries

section Congruence
variable {I R : Type*} [CommSemiring R] [Fintype I]

/-- Simultaneous multilinear congruence `(Q, Q, Q) · T` of a third-order tensor `T` by `Q`. -/
def congrMat (Q : Matrix I I R) (T : ThirdOrderTensor I R) : ThirdOrderTensor I R :=
  fun i j k ↦ ∑ a, ∑ b, ∑ c, T a b c * Q i a * Q j b * Q k c

/-- Definitional formula for `congrMat`. -/
theorem congrMat_def (Q : Matrix I I R) (T : ThirdOrderTensor I R) :
    congrMat Q T = fun i j k ↦ ∑ a, ∑ b, ∑ c, T a b c * Q i a * Q j b * Q k c := by rfl

/-- Entrywise formula for `congrMat`. -/
@[simp, grind =] theorem congrMat_apply (Q : Matrix I I R) (T : ThirdOrderTensor I R)
    (i j k : I) : congrMat Q T i j k = ∑ a, ∑ b, ∑ c, T a b c * Q i a * Q j b * Q k c := by rfl

/-- Congruence by the identity matrix fixes every third-order tensor. -/
@[simp] theorem congrMat_one [DecidableEq I] (T : ThirdOrderTensor I R) :
    congrMat (1 : Matrix I I R) T = T := by
  funext i j k; simp [congrMat_apply, Matrix.one_apply]

private theorem sum_triple_comm (F : I → I → I → I → I → I → R) :
    ∑ p, ∑ q, ∑ r, ∑ a, ∑ b, ∑ c, F p q r a b c =
      ∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, F p q r a b c := by
  have swap1 (G : I → I → I → I → R) :
      ∑ p, ∑ q, ∑ r, ∑ a, G p q r a = ∑ a, ∑ p, ∑ q, ∑ r, G p q r a := by
    calc ∑ p, ∑ q, ∑ r, ∑ a, G p q r a
        = ∑ p, ∑ q, ∑ a, ∑ r, G p q r a := sum_double_congr fun _ _ ↦ Finset.sum_comm
      _ = ∑ p, ∑ a, ∑ q, ∑ r, G p q r a := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ p, ∑ q, ∑ r, G p q r a := Finset.sum_comm
  rw [swap1 (fun p q r a ↦ ∑ b, ∑ c, F p q r a b c)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [swap1 (fun p q r b ↦ ∑ c, F p q r a b c)]
  exact Finset.sum_congr rfl fun b _ ↦ swap1 (fun p q r c ↦ F p q r a b c)

private theorem sum_triple_factor (f : I → I → I → R) (g₁ g₂ g₃ : I → I → R) :
    ∑ p, ∑ q, ∑ r, ∑ a, ∑ b, ∑ c, f a b c * g₁ p a * g₂ q b * g₃ r c =
      ∑ a, ∑ b, ∑ c, f a b c * (∑ p, g₁ p a) * (∑ q, g₂ q b) * (∑ r, g₃ r c) := by
  rw [sum_triple_comm]
  refine sum_triple_congr fun a b c ↦ ?_
  rw [sum_triple_mul_distrib (fun p ↦ f a b c * g₁ p a) (fun q ↦ g₂ q b) (fun r ↦ g₃ r c),
    ← Finset.mul_sum]

/-- Congruence is a left action of matrix multiplication:
`congrMat Q₁ (congrMat Q₂ T) = congrMat (Q₁ * Q₂) T`. -/
theorem congrMat_mul (Q₁ Q₂ : Matrix I I R) (T : ThirdOrderTensor I R) :
    congrMat Q₁ (congrMat Q₂ T) = congrMat (Q₁ * Q₂) T := by
  funext i j k
  simp only [congrMat_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [← sum_triple_factor T (fun p a ↦ Q₁ i p * Q₂ p a) (fun q b ↦ Q₁ j q * Q₂ q b)
    (fun r c ↦ Q₁ k r * Q₂ r c)]
  exact sum_triple_congr fun _ _ _ ↦ sum_triple_congr fun _ _ _ ↦ by ring

/-- Congruence preserves the zero tensor. -/
@[simp] theorem congrMat_zero (Q : Matrix I I R) :
    congrMat Q (0 : ThirdOrderTensor I R) = 0 := by funext i j k; simp

/-- Congruence is additive in the tensor argument. -/
theorem congrMat_add (Q : Matrix I I R) (T S : ThirdOrderTensor I R) :
    congrMat Q (T + S) = congrMat Q T + congrMat Q S := by
  funext i j k; simp only [congrMat_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Congruence is homogeneous in the tensor argument. -/
theorem congrMat_smul (Q : Matrix I I R) (c : R) (T : ThirdOrderTensor I R) :
    congrMat Q (c • T) = c • congrMat Q T := by
  funext i j k; simp only [congrMat_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Congruence maps a rank-1 outer product `u ⊗ v ⊗ w` to `(Q *ᵥ u) ⊗ (Q *ᵥ v) ⊗ (Q *ᵥ w)`. -/
theorem congrMat_rankOneOuter (Q : Matrix I I R) (u v w : I → R) :
    congrMat Q (rankOneOuter u v w) = rankOneOuter (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ w) := by
  funext i j k
  simp only [congrMat_apply, rankOneOuter_apply, Matrix.mulVec, dotProduct]
  rw [← sum_triple_mul_distrib]
  exact sum_triple_congr fun _ _ _ ↦ by ring

/-- Evaluating `congrMat Q T` at `(u, v, w)` equals evaluating `T` at
`(Qᵀ *ᵥ u, Qᵀ *ᵥ v, Qᵀ *ᵥ w)`. -/
theorem eval_congrMat (Q : Matrix I I R) (T : ThirdOrderTensor I R) (u v w : I → R) :
    (T.congrMat Q).eval u v w = T.eval (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) (Qᵀ *ᵥ w) := by
  simp only [eval_apply, congrMat_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
    Finset.sum_mul]
  rw [← sum_triple_factor T (fun i a ↦ Q i a * u i) (fun j b ↦ Q j b * v j)
    (fun k c ↦ Q k c * w k)]
  exact sum_triple_congr fun _ _ _ ↦ sum_triple_congr fun _ _ _ ↦ by ring

/-- If `Qᵀ * Q = 1`, evaluating `congrMat Q T` at `(Q *ᵥ x, Q *ᵥ y, Q *ᵥ z)` equals
`T.eval x y z`. -/
theorem eval_congrMat_mulVec [DecidableEq I] {Q : Matrix I I R} (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I R) (x y z : I → R) :
    (T.congrMat Q).eval (Q *ᵥ x) (Q *ᵥ y) (Q *ᵥ z) = T.eval x y z := by
  rw [eval_congrMat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

private theorem dotProduct_piSingle [DecidableEq I] (i : I) (v : I → R) :
    Pi.single i (1 : R) ⬝ᵥ v = v i := by simp [dotProduct, Pi.single_apply]

private theorem mulVec_transpose_piSingle [DecidableEq I] (Q : Matrix I I R) (i a : I) :
    (Qᵀ *ᵥ Pi.single i (1 : R)) a = Q i a := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Unconditional intertwining of right contraction with congruence:
`(T.congrMat Q).contractRight v = Q *ᵥ T.contractRight (Qᵀ *ᵥ v)`. -/
theorem contractRight_congrMat (Q : Matrix I I R) (T : ThirdOrderTensor I R) (v : I → R) :
    (T.congrMat Q).contractRight v = Q *ᵥ T.contractRight (Qᵀ *ᵥ v) := by
  classical
  funext i
  calc (T.congrMat Q).contractRight v i
      = Pi.single i (1 : R) ⬝ᵥ (T.congrMat Q).contractRight v := (dotProduct_piSingle i _).symm
    _ = (T.congrMat Q).eval (Pi.single i 1) v v := dotProduct_contractRight _ _ _
    _ = T.eval (Qᵀ *ᵥ Pi.single i 1) (Qᵀ *ᵥ v) (Qᵀ *ᵥ v) := eval_congrMat Q T _ _ _
    _ = (Qᵀ *ᵥ Pi.single i 1) ⬝ᵥ T.contractRight (Qᵀ *ᵥ v) :=
        (dotProduct_contractRight _ _ _).symm
    _ = (Q *ᵥ T.contractRight (Qᵀ *ᵥ v)) i := by
        rw [Matrix.mulVec, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [mulVec_transpose_piSingle]

/-- If `Qᵀ * Q = 1`, right contraction intertwines with matrix congruence. -/
theorem contractRight_congrMat_mulVec [DecidableEq I] {Q : Matrix I I R} (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I R) (y : I → R) :
    (T.congrMat Q).contractRight (Q *ᵥ y) = Q *ᵥ T.contractRight y := by
  rw [contractRight_congrMat, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Unconditional intertwining of left contraction with congruence:
`(T.congrMat Q).contractLeft u v = Q *ᵥ T.contractLeft (Qᵀ *ᵥ u) (Qᵀ *ᵥ v)`. -/
theorem contractLeft_congrMat (Q : Matrix I I R) (T : ThirdOrderTensor I R) (u v : I → R) :
    (T.congrMat Q).contractLeft u v = Q *ᵥ T.contractLeft (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) := by
  classical
  funext k
  calc (T.congrMat Q).contractLeft u v k
      = Pi.single k (1 : R) ⬝ᵥ (T.congrMat Q).contractLeft u v := (dotProduct_piSingle k _).symm
    _ = (T.congrMat Q).eval u v (Pi.single k 1) := dotProduct_contractLeft _ _ _ _
    _ = T.eval (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) (Qᵀ *ᵥ Pi.single k 1) := eval_congrMat Q T _ _ _
    _ = (Qᵀ *ᵥ Pi.single k 1) ⬝ᵥ T.contractLeft (Qᵀ *ᵥ u) (Qᵀ *ᵥ v) :=
        (dotProduct_contractLeft _ _ _ _).symm
    _ = (Q *ᵥ T.contractLeft (Qᵀ *ᵥ u) (Qᵀ *ᵥ v)) k := by
        rw [Matrix.mulVec, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [mulVec_transpose_piSingle]

/-- If `Qᵀ * Q = 1`, left contraction intertwines with matrix congruence. -/
theorem contractLeft_congrMat_mulVec [DecidableEq I] {Q : Matrix I I R} (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I R) (x y : I → R) :
    (T.congrMat Q).contractLeft (Q *ᵥ x) (Q *ᵥ y) = Q *ᵥ T.contractLeft x y := by
  rw [contractLeft_congrMat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec,
    Matrix.one_mulVec]

/-- Matrix congruence preserves piezoelectric symmetry unconditionally for every matrix `Q`. -/
theorem IsPiezoelectric.congrMat {T : ThirdOrderTensor I R} (hT : T.IsPiezoelectric)
    (Q : Matrix I I R) : (congrMat Q T).IsPiezoelectric := fun i j k ↦ by
  simp only [congrMat_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_double_congr fun b c ↦ by rw [hT a c b]; ring

/-- Matrix congruence preserves Kleinman symmetry unconditionally for every matrix `Q`. -/
theorem IsKleinmanSymmetric.congrMat {T : ThirdOrderTensor I R} (hT : T.IsKleinmanSymmetric)
    (Q : Matrix I I R) : (congrMat Q T).IsKleinmanSymmetric := by
  refine ⟨fun i j k ↦ ?_, hT.isPiezoelectric.congrMat Q⟩
  simp only [congrMat_apply]
  calc ∑ a, ∑ b, ∑ c, T a b c * Q i a * Q j b * Q k c
      = ∑ b, ∑ a, ∑ c, T a b c * Q i a * Q j b * Q k c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, T a b c * Q i a * Q j b * Q k c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, T b c a * Q j b * Q k c * Q i a :=
        sum_triple_congr fun b c a ↦ by rw [hT.cycle_left a b c]; ring

/-- If `Qᵀ * Q = 1`, congruence by `Q` preserves the Frobenius inner product. -/
theorem frobInner_congrMat [DecidableEq I] {Q : Matrix I I R} (hQ : Qᵀ * Q = 1)
    (T S : ThirdOrderTensor I R) :
    (T.congrMat Q).frobInner (S.congrMat Q) = T.frobInner S := by
  have hcol (a i : I) : (Q *ᵥ Pi.single a (1 : R)) i = Q i a := by simp
  simp only [frobInner_apply]
  calc ∑ i, ∑ j, ∑ k, congrMat Q T i j k * congrMat Q S i j k
      = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c,
          T a b c * (congrMat Q S i j k * Q i a * Q j b * Q k c) :=
        sum_triple_congr fun i j k ↦ by
          rw [congrMat_apply Q T i j k]; simp_rw [Finset.sum_mul]
          exact sum_triple_congr fun _ _ _ ↦ by ring
    _ = ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k,
          T a b c * (congrMat Q S i j k * Q i a * Q j b * Q k c) := sum_triple_comm _
    _ = ∑ a, ∑ b, ∑ c, T a b c *
          (S.congrMat Q).eval (Q *ᵥ Pi.single a 1) (Q *ᵥ Pi.single b 1) (Q *ᵥ Pi.single c 1) :=
        sum_triple_congr fun _ _ _ ↦ by simp only [eval_apply, hcol, Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ c, T a b c * S a b c :=
        sum_triple_congr fun _ _ _ ↦ by rw [eval_congrMat_mulVec hQ, eval_piSingle]

/-- If `Qᵀ * Q = 1`, congruence by `Q` preserves the squared Frobenius norm. -/
theorem frobNormSq_congrMat [DecidableEq I] {Q : Matrix I I R} (hQ : Qᵀ * Q = 1)
    (T : ThirdOrderTensor I R) : (T.congrMat Q).frobNormSq = T.frobNormSq :=
  frobInner_congrMat hQ T T

end Congruence

section Witnesses
variable {R : Type*} [Semiring R] [Nontrivial R]

/-- There exists a nonzero Kleinman-symmetric third-order tensor on `Fin 3`. -/
theorem exists_isKleinmanSymmetric_ne_zero :
    ∃ T : ThirdOrderTensor (Fin 3) R, T.IsKleinmanSymmetric ∧ T ≠ 0 := by
  refine ⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then (1 : R) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i j k; simp [and_comm, and_left_comm]
  · intro i j k; simp [and_comm]
  · intro h0; have hval := congrFun (congrFun (congrFun h0 0) 0) 0; simp at hval

/-- There exists a piezoelectric third-order tensor on `Fin 3` that is not Kleinman-symmetric. -/
theorem exists_isPiezoelectric_not_isKleinmanSymmetric :
    ∃ T : ThirdOrderTensor (Fin 3) R, T.IsPiezoelectric ∧ ¬ T.IsKleinmanSymmetric := by
  refine ⟨fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 1 then (1 : R) else 0, ?_, ?_⟩
  · intro i j k; simp [and_comm]
  · intro h; have hval := h.1 0 1 1; simp at hval

/-- There exists a third-order tensor on `Fin 3` that is not piezoelectric. -/
theorem exists_not_isPiezoelectric :
    ∃ T : ThirdOrderTensor (Fin 3) R, ¬ T.IsPiezoelectric := by
  refine ⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then (1 : R) else 0, ?_⟩
  intro h; have hval := h 0 0 1; simp at hval

end Witnesses

end ThirdOrderTensor

end PaperLib
