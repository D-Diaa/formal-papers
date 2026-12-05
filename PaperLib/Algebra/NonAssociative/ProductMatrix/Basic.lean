module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.Algebra.DualNumber.Basic

/-!
# Semi-Tensor Product Structure Matrices of Finite-Basis Algebras and Joint Nonsingularity

Domain-agnostic theory of semi-tensor product (STP) structure matrices of finite-basis (possibly
non-unital, non-associative) algebras over commutative rings and fields, joint nonsingularity of
matrix families, homogeneous determinantal characteristic polynomials, and STP criteria for
commutativity, associativity, unitality, change of basis, and field structure, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.ProductMatrix.stpBlockCol`, `PaperLib.ProductMatrix.stpLeftMul`: `k × k` block-column
  slices and left-multiplication matrix pencil of a `k × k²` matrix.
* `PaperLib.ProductMatrix.algProductMatrix`: STP product structure matrix of a finite-basis algebra.
* `PaperLib.ProductMatrix.toBilinMapOfProductMatrix`, `PaperLib.ProductMatrix.ProductMatrixAlg`,
  `PaperLib.ProductMatrix.productMatrixStdBasis`,
  `PaperLib.ProductMatrix.nonUnitalAlgEquivProductMatrixAlg`: canonical non-unital coordinate
  algebra attached to a `k × k²` matrix and isomorphism with arbitrary finite-basis algebras.
* `PaperLib.ProductMatrix.IsCommAssocUnitalProductMatrix`,
  `PaperLib.ProductMatrix.CommProductMatrixAlg`,
  `PaperLib.ProductMatrix.commProductMatrixLinearEquiv`,
  `PaperLib.ProductMatrix.commProductMatrixStdBasis`: commutative unital `R`-algebra upgrade.
* `PaperLib.ProductMatrix.coordChangeLinearEquiv`: coordinate change-of-basis linear equivalence.
* `PaperLib.ProductMatrix.IsJointlyNonsingularFamily`,
  `PaperLib.ProductMatrix.IsJointlyNonsingular`, `PaperLib.ProductMatrix.stpCharMvPoly`: joint
  nonsingularity predicates and homogeneous determinantal characteristic polynomial.

## Main results

* `PaperLib.ProductMatrix.repr_mul_eq_algProductMatrix_mulVec`,
  `PaperLib.ProductMatrix.repr_mul_eq_stpLeftMul_mulVec`,
  `PaperLib.ProductMatrix.stpLeftMul_algProductMatrix_eq_toMatrix`,
  `PaperLib.ProductMatrix.reindex_semiTensor_stpColMat_eq_stpLeftMul`,
  `PaperLib.ProductMatrix.stpColMat_repr_mul_eq_semiTensor_left`,
  `PaperLib.ProductMatrix.stpColMat_repr_mul_eq_semiTensor_right`: coordinate evaluation and
  semi-tensor product factorization of algebra multiplication and left-multiplication matrices.
* `PaperLib.ProductMatrix.productMatrix_sub_stpSwapMatrixSq_eq_zero_iff`,
  `PaperLib.ProductMatrix.mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq`,
  `PaperLib.ProductMatrix.semiTensor_eq_mul_kroneckerReindex_one_iff_blocks`,
  `PaperLib.ProductMatrix.mul_assoc_iff_semiTensor_algProductMatrix`: STP characterizations of
  commutativity and associativity.
* `PaperLib.ProductMatrix.left_id_iff_stpBlockCol_eq_one`,
  `PaperLib.ProductMatrix.right_id_iff_stpBlockCol_col_eq_single`,
  `PaperLib.ProductMatrix.algProductMatrix_changeBasis_iff`: unital block conditions and the
  Kronecker change-of-basis law.
* `PaperLib.ProductMatrix.isHomogeneous_stpCharMvPoly`,
  `PaperLib.ProductMatrix.det_stpLeftMul_algProductMatrix_eq_norm`,
  `PaperLib.ProductMatrix.isJointlyNonsingular_iff_forall_isUnit_stpLeftMul`,
  `PaperLib.ProductMatrix.isJointlyNonsingular_iff_forall_eval_stpCharMvPoly_ne_zero`,
  `PaperLib.ProductMatrix.isJointlyNonsingular_tfae`,
  `PaperLib.ProductMatrix.isField_iff_isJointlyNonsingular_algProductMatrix`,
  `PaperLib.ProductMatrix.exists_field_structure_iff_algProductMatrix`: degree-`k` homogeneity,
  algebra-norm bridge, field characterizations of joint nonsingularity, and the unital-free field
  structure criterion.

## References

* Daizhan Cheng, *Semi-tensor product of matrices and its application to Morgen's problem*,
  Science in China Series F: Information Sciences **44** (2001), 195–212,
  doi:10.1007/bf02714570.
* Daizhan Cheng, Hongsheng Qi, and Ancheng Xue, *A Survey on Semi-Tensor Product of Matrices*,
  Journal of Systems Science and Complexity **20** (2007), 304–322,
  doi:10.1007/s11424-007-9027-0.
* Daizhan Cheng, Hongsheng Qi, and Yin Zhao, *An Introduction to Semi-Tensor Product of Matrices
  and Its Applications*, World Scientific, Hackensack, NJ, 2011, doi:10.1142/8323.
* Nathan Jacobson, *Basic Algebra*, W. H. Freeman and Co., San Francisco, CA, 1974.
-/

public section

open scoped NonUnitalAlgEquiv
namespace PaperLib.ProductMatrix

open _root_.Matrix
open PaperLib.Matrix (kroneckerReindex kroneckerReindex_apply_finProdFinEquiv
  kroneckerReindex_mul kroneckerReindex_one_one)

/-! ### 1. Block-column slices, left-multiplication pencil, and STP bridge -/

section BlockCol
variable {k : ℕ} {S R : Type*}
/-- The `i`-th `k × k` block-column slice `(s, j) ↦ P s (finProdFinEquiv (i, j))` of `P`. -/
@[expose] def stpBlockCol (P : Matrix (Fin k) (Fin (k * k)) R) (i : Fin k) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun s j ↦ P s (finProdFinEquiv (i, j))

/-- Definitional expansion of `PaperLib.ProductMatrix.stpBlockCol`. -/
theorem stpBlockCol_def (P : Matrix (Fin k) (Fin (k * k)) R) (i : Fin k) :
    stpBlockCol P i = Matrix.of fun s j ↦ P s (finProdFinEquiv (i, j)) := rfl

@[simp, grind =] theorem stpBlockCol_apply (P : Matrix (Fin k) (Fin (k * k)) R) (i s j : Fin k) :
    stpBlockCol P i s j = P s (finProdFinEquiv (i, j)) := rfl

/-- Two `k × k²` matrices are equal iff all of their `k × k` block columns agree. -/
theorem stpBlockCol_ext_iff {P Q : Matrix (Fin k) (Fin (k * k)) R} :
    (∀ i : Fin k, stpBlockCol P i = stpBlockCol Q i) ↔ P = Q := by
  refine ⟨fun h ↦ ext fun s col ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective col; exact congr_fun (congr_fun (h i) s) j

@[simp, grind =] theorem stpBlockCol_zero [Zero R] (i : Fin k) :
    stpBlockCol (0 : Matrix (Fin k) (Fin (k * k)) R) i = 0 := by ext s j; rfl

/-- Block-column extraction preserves matrix addition. -/
theorem stpBlockCol_add [Add R] (P Q : Matrix (Fin k) (Fin (k * k)) R) (i : Fin k) :
    stpBlockCol (P + Q) i = stpBlockCol P i + stpBlockCol Q i := by ext s j; rfl

/-- Block-column extraction commutes with scalar multiplication. -/
theorem stpBlockCol_smul [SMul S R] (c : S) (P : Matrix (Fin k) (Fin (k * k)) R) (i : Fin k) :
    stpBlockCol (c • P) i = c • stpBlockCol P i := by ext s j; rfl
end BlockCol
section LeftMulSemiring
variable {k : ℕ} {S R : Type*} [Semiring R] (P : Matrix (Fin k) (Fin (k * k)) R)
/-- Linear left-multiplication matrix pencil `∑ i, x i • stpBlockCol P i`. -/
@[expose] def stpLeftMul (x : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  ∑ i : Fin k, x i • stpBlockCol P i

/-- Definitional expansion of `PaperLib.ProductMatrix.stpLeftMul`. -/
theorem stpLeftMul_def (x : Fin k → R) : stpLeftMul P x = ∑ i : Fin k, x i • stpBlockCol P i := rfl

@[simp, grind =] theorem stpLeftMul_apply (x : Fin k → R) (s j : Fin k) :
    stpLeftMul P x s j = ∑ i : Fin k, x i * P s (finProdFinEquiv (i, j)) := by
  rw [stpLeftMul_def, Matrix.sum_apply]; simp

@[simp, grind =] theorem stpLeftMul_zero : stpLeftMul P (0 : Fin k → R) = 0 := by
  simp [stpLeftMul_def]

/-- Additivity of `PaperLib.ProductMatrix.stpLeftMul` in the vector argument. -/
theorem stpLeftMul_add (x y : Fin k → R) :
    stpLeftMul P (x + y) = stpLeftMul P x + stpLeftMul P y := by
  simp [stpLeftMul_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.ProductMatrix.stpLeftMul` in the vector argument. -/
theorem stpLeftMul_smul [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (x : Fin k → R) : stpLeftMul P (c • x) = c • stpLeftMul P x := by
  simp [stpLeftMul_def, smul_assoc, Finset.smul_sum]

@[simp, grind =] theorem stpLeftMul_single_one (i : Fin k) :
    stpLeftMul P (Pi.single i 1) = stpBlockCol P i := by ext s j; simp [Pi.single_apply]
end LeftMulSemiring
section SemiTensorDimHelpers
/-- Row-dimension simplification `k * (lcm(k², k) / k²) = k`, unconditional for all `k : ℕ`. -/
theorem semiTensor_sq_row_eq (k : ℕ) : k * (Nat.lcm (k * k) k / (k * k)) = k := by
  by_cases hk : k = 0; · simp [hk]
  rw [Nat.lcm_eq_left (dvd_mul_left k k),
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hk)), mul_one]

/-- Column-dimension simplification `k² * (lcm(k², k) / k) = k * k²`, unconditional for `k : ℕ`. -/
theorem semiTensor_sq_col_eq (k : ℕ) : k * k * (Nat.lcm (k * k) k / k) = k * (k * k) := by
  by_cases hk : k = 0; · simp [hk]
  rw [Nat.lcm_eq_left (dvd_mul_left k k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hk),
    mul_assoc]

/-- Column-dimension simplification `1 * (lcm(k², k) / k) = k` for `P ⋉ stpColMat x`. -/
theorem semiTensor_stpColMat_col_eq (k : ℕ) : 1 * (Nat.lcm (k * k) k / k) = k := by
  by_cases hk : k = 0; · simp [hk]
  rw [Nat.lcm_eq_left (dvd_mul_left k k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hk),
    one_mul]

/-- Row-dimension equality for `(P ⋉ stpColMat x) ⋉ stpColMat y`. -/
theorem semiTensor_stpColMat_stpColMat_left_row_eq (k : ℕ) :
    k * (Nat.lcm (k * k) k / (k * k)) *
      (Nat.lcm (1 * (Nat.lcm (k * k) k / k)) k / (1 * (Nat.lcm (k * k) k / k))) = k := by
  by_cases hk : k = 0; · simp [hk]
  rw [semiTensor_sq_row_eq, semiTensor_stpColMat_col_eq, Nat.lcm_self,
    Nat.div_self (Nat.pos_of_ne_zero hk), mul_one]

/-- Column-dimension equality for `(P ⋉ stpColMat x) ⋉ stpColMat y` when `k ≠ 0`. -/
theorem semiTensor_stpColMat_stpColMat_left_col_eq {k : ℕ} (hk : k ≠ 0) :
    1 * (Nat.lcm (1 * (Nat.lcm (k * k) k / k)) k / k) = 1 := by
  rw [semiTensor_stpColMat_col_eq, Nat.lcm_self, Nat.div_self (Nat.pos_of_ne_zero hk), mul_one]

/-- Row-dimension equality for `P ⋉ (stpColMat x ⋉ stpColMat y)`. -/
theorem semiTensor_stpColMat_stpColMat_right_row_eq (k : ℕ) :
    k * (Nat.lcm (k * k) (k * (Nat.lcm 1 k / 1)) / (k * k)) = k := by
  by_cases hk : k = 0; · simp [hk]
  rw [Nat.lcm_one_left, Nat.div_one, Nat.lcm_self,
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hk)), mul_one]

/-- Column-dimension equality for `P ⋉ (stpColMat x ⋉ stpColMat y)` when `k ≠ 0`. -/
theorem semiTensor_stpColMat_stpColMat_right_col_eq {k : ℕ} (hk : k ≠ 0) :
    1 * (Nat.lcm 1 k / k) *
      (Nat.lcm (k * k) (k * (Nat.lcm 1 k / 1)) / (k * (Nat.lcm 1 k / 1))) = 1 := by
  rw [Nat.lcm_one_left, Nat.div_one, Nat.div_self (Nat.pos_of_ne_zero hk), Nat.lcm_self,
    Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hk hk)), mul_one, mul_one]

private lemma reindex_finCongr_comp {a a' a'' b b' b'' : ℕ} {R : Type*}
    (ha1 : a = a') (ha2 : a' = a'') (hb1 : b = b') (hb2 : b' = b'')
    (M : Matrix (Fin a) (Fin b) R) :
    reindex (finCongr ha2) (finCongr hb2) (reindex (finCongr ha1) (finCongr hb1) M) =
      reindex (finCongr (ha1.trans ha2)) (finCongr (hb1.trans hb2)) M := by
  subst ha1 ha2 hb1 hb2; rfl

private lemma semiTensor_reindex_left {m m' n n' p q : ℕ} {R : Type*} [Semiring R]
    (hm : m = m') (hn : n = n') (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    semiTensor (reindex (finCongr hm) (finCongr hn) A) B =
      reindex (finCongr (by rw [hm, hn])) (finCongr (by rw [hn])) (semiTensor A B) := by
  subst hm hn; rfl

private lemma semiTensor_mul_right_aux {m p r q q' : ℕ} {R : Type*} [Semiring R]
    (hp : p ≠ 0) (hr : r ≠ 0) (A : Matrix (Fin m) (Fin (p * r)) R) (B : Matrix (Fin p) (Fin q) R)
    (hm : m * (Nat.lcm (p * r) p / (p * r)) = m) (hq : q * (Nat.lcm (p * r) p / p) = q')
    (hq' : q * r = q') :
    reindex (finCongr hm) (finCongr hq) (semiTensor A B) =
      reindex (finCongr rfl) (finCongr hq')
        (A * kroneckerReindex B (1 : Matrix (Fin r) (Fin r) R)) := by
  subst hq'
  have h1 : Nat.lcm (p * r) p / (p * r) = 1 := by
    rw [Nat.lcm_eq_left (dvd_mul_right p r), Nat.div_self (Nat.pos_of_ne_zero (mul_ne_zero hp hr))]
  have h2 : Nat.lcm (p * r) p / p = r := by
    rw [Nat.lcm_eq_left (dvd_mul_right p r), Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hp)]
  let z₁ : Fin (Nat.lcm (p * r) p / (p * r)) := ⟨0, by omega⟩
  let e : Fin (p * r) ≃ Fin (p * r * (Nat.lcm (p * r) p / (p * r))) :=
    finCongr (by rw [h1, mul_one])
  let e₂ : Fin r ≃ Fin (Nat.lcm (p * r) p / p) := finCongr h2.symm
  ext i j; obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j; rw [semiTensor_def]
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_refl, id_eq,
    Matrix.mul_apply]; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v
  have hi : Fin.cast hm.symm i = finProdFinEquiv (i, z₁) := by
    ext; simp only [Fin.val_cast, finProdFinEquiv, z₁, h1]; dsimp; omega
  have hev : e (finProdFinEquiv (v₁, v₂)) = finProdFinEquiv (finProdFinEquiv (v₁, v₂), z₁) := by
    ext; simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, e, z₁, h1]; dsimp; omega
  have hcv : Fin.cast ((Nat.mul_div_cancel' (Nat.dvd_lcm_left (p * r) p)).trans
      (Nat.mul_div_cancel' (Nat.dvd_lcm_right (p * r) p)).symm) (e (finProdFinEquiv (v₁, v₂))) =
      finProdFinEquiv (v₁, e₂ v₂) := by
    ext; simp only [Fin.val_cast, finProdFinEquiv, e, e₂, finCongr_apply, h2]; dsimp
  have hj : Fin.cast hq.symm (finProdFinEquiv (j₁, j₂)) = finProdFinEquiv (j₁, e₂ j₂) := by
    ext; simp only [Fin.val_cast, finProdFinEquiv, e₂, finCongr_apply, h2]; dsimp
  rw [hi, hcv, hev, hj, kroneckerReindex_apply_finProdFinEquiv,
    kroneckerReindex_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv]
  by_cases hvj : v₂ = j₂ <;> simp [Matrix.one_apply, hvj]
end SemiTensorDimHelpers
section LeftMulCommSemiring
variable {k : ℕ} {R : Type*} [CommSemiring R] (P : Matrix (Fin k) (Fin (k * k)) R)
/-- Action of `PaperLib.ProductMatrix.stpLeftMul P x` on `y` equals `P *ᵥ vecKronecker x y`. -/
theorem stpLeftMul_mulVec (x y : Fin k → R) : stpLeftMul P x *ᵥ y = P *ᵥ vecKronecker x y := by
  ext s; simp only [mulVec, dotProduct, stpLeftMul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [vecKronecker_finProdFinEquiv]; ring

/-- Reindexed semi-tensor product `P ⋉ stpColMat x` equals `stpLeftMul P x`. -/
theorem reindex_semiTensor_stpColMat_eq_stpLeftMul (x : Fin k → R) :
    reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_stpColMat_col_eq k))
      (semiTensor P (stpColMat x)) = stpLeftMul P x := by
  by_cases hk : k = 0; · subst hk; ext s; exact s.elim0
  rw [semiTensor_mul_right_aux hk hk P (stpColMat x) _ _ (one_mul k)]; ext s j
  have hj : Fin.cast (one_mul k).symm j = finProdFinEquiv ((0 : Fin 1), j) := by
    ext; simp [finProdFinEquiv]
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_refl, hj,
    Matrix.mul_apply, stpLeftMul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (i : Fin k) _ ↦ ?_
  simp only [kroneckerReindex_apply_finProdFinEquiv, stpColMat_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_comm _ _
end LeftMulCommSemiring

/-! ### 2. Product structure matrix of a finite-basis algebra and canonical matrix algebra -/

section BasisHelpers
variable {k : ℕ} {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
private lemma coe_repr_basis_self (b : Module.Basis (Fin k) R A) (i : Fin k) :
    ⇑(b.repr (b i)) = Pi.single i (1 : R) := by
  ext j; simp only [b.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j; · subst h; simp
  simp [h, Ne.symm h]

private lemma eq_of_coe_repr_eq (b : Module.Basis (Fin k) R A) {x y : A}
    (h : ⇑(b.repr x) = ⇑(b.repr y)) : x = y := b.repr.injective (DFunLike.ext' h)

private lemma coe_repr_equivFun_symm (b : Module.Basis (Fin k) R A) (v : Fin k → R) :
    ⇑(b.repr (b.equivFun.symm v)) = v := by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]

private lemma repr_sum_apply {ι : Type*} (b : Module.Basis (Fin k) R A) (s : Finset ι)
    (f : ι → A) (r : Fin k) : b.repr (∑ i ∈ s, f i) r = ∑ i ∈ s, b.repr (f i) r :=
  map_sum ((Finsupp.lapply (R := R) r).comp b.repr.toLinearMap) f s
end BasisHelpers
section AlgProductMatrixDef
variable {k : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  (b : Module.Basis (Fin k) R A)
/-- STP product structure matrix `M_A ∈ R^{k × k²}` of `A` in basis `b`. -/
@[expose] noncomputable def algProductMatrix : Matrix (Fin k) (Fin (k * k)) R :=
  Matrix.of fun s col ↦ b.repr (b (finProdFinEquiv.symm col).1 * b (finProdFinEquiv.symm col).2) s

/-- Definitional expansion of `PaperLib.ProductMatrix.algProductMatrix`. -/
theorem algProductMatrix_def : algProductMatrix b = Matrix.of fun s col ↦
    b.repr (b (finProdFinEquiv.symm col).1 * b (finProdFinEquiv.symm col).2) s := rfl

@[simp, grind =] theorem algProductMatrix_apply (s : Fin k) (col : Fin (k * k)) :
    algProductMatrix b s col =
      b.repr (b (finProdFinEquiv.symm col).1 * b (finProdFinEquiv.symm col).2) s := rfl

@[grind =] theorem algProductMatrix_apply_finProdFinEquiv (s i j : Fin k) :
    algProductMatrix b s (finProdFinEquiv (i, j)) = b.repr (b i * b j) s := by simp

@[grind =] theorem stpBlockCol_algProductMatrix_apply (i s j : Fin k) :
    stpBlockCol (algProductMatrix b) i s j = b.repr (b i * b j) s := by simp

/-- Basis multiplication expansion `b i * b j = ∑ s, M_A(s, (i, j)) • b s`. -/
theorem basis_mul_eq_sum_algProductMatrix (i j : Fin k) :
    b i * b j = ∑ s : Fin k, algProductMatrix b s (finProdFinEquiv (i, j)) • b s := by
  simpa only [algProductMatrix_apply_finProdFinEquiv] using (b.sum_repr (b i * b j)).symm
end AlgProductMatrixDef
section AlgProductMatrixEval
variable {k : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Coordinate product evaluation `b.repr (x * y) = algProductMatrix b *ᵥ vecKronecker ...`. -/
theorem repr_mul_eq_algProductMatrix_mulVec (b : Module.Basis (Fin k) R A) (x y : A) :
    ⇑(b.repr (x * y)) = algProductMatrix b *ᵥ vecKronecker (b.repr x) (b.repr y) := by
  ext s
  have hL : b.repr (x * y) s =
      ∑ i : Fin k, ∑ j : Fin k, b.repr x i * b.repr y j * b.repr (b i * b j) s := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
    rw [repr_sum_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [repr_sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc, mul_left_comm]
  rw [hL, mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [algProductMatrix_apply_finProdFinEquiv, vecKronecker_finProdFinEquiv]; ring

/-- Coordinate product evaluation via the left-multiplication pencil
`PaperLib.ProductMatrix.stpLeftMul`. -/
theorem repr_mul_eq_stpLeftMul_mulVec (b : Module.Basis (Fin k) R A) (x y : A) :
    ⇑(b.repr (x * y)) = stpLeftMul (algProductMatrix b) (b.repr x) *ᵥ b.repr y := by
  rw [repr_mul_eq_algProductMatrix_mulVec, stpLeftMul_mulVec]

/-- `stpLeftMul (algProductMatrix b) (b.repr x)` equals `LinearMap.toMatrix b b (mulLeft R x)`. -/
theorem stpLeftMul_algProductMatrix_eq_toMatrix (b : Module.Basis (Fin k) R A) (x : A) :
    stpLeftMul (algProductMatrix b) (b.repr x) =
      LinearMap.toMatrix b b (LinearMap.mulLeft R x) := by
  ext s j; rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, repr_mul_eq_stpLeftMul_mulVec,
    coe_repr_basis_self]; simp [mulVec, dotProduct, Pi.single_apply]

/-- Left-associated STP column-matrix evaluation `(M_A ⋉ x) ⋉ y = stpColMat (b.repr (x * y))`. -/
theorem stpColMat_repr_mul_eq_semiTensor_left (hk : k ≠ 0) (b : Module.Basis (Fin k) R A)
    (x y : A) :
    stpColMat (b.repr (x * y)) =
      reindex (finCongr (semiTensor_stpColMat_stpColMat_left_row_eq k))
        (finCongr (semiTensor_stpColMat_stpColMat_left_col_eq hk))
        (semiTensor (semiTensor (algProductMatrix b) (stpColMat (b.repr x)))
          (stpColMat (b.repr y))) := by
  have h1 := reindex_semiTensor_stpColMat_eq_stpLeftMul (algProductMatrix b) (b.repr x)
  have h2 := semiTensor_eq_mul hk (stpLeftMul (algProductMatrix b) (b.repr x))
    (stpColMat (b.repr y))
  rw [← h1, semiTensor_reindex_left, reindex_finCongr_comp, h1] at h2
  ext s c; have hc : c = 0 := Subsingleton.elim _ _; subst hc
  calc stpColMat (b.repr (x * y)) s 0
      = (stpLeftMul (algProductMatrix b) (b.repr x) *ᵥ b.repr y) s := by
          rw [stpColMat_apply, repr_mul_eq_stpLeftMul_mulVec]
    _ = (stpLeftMul (algProductMatrix b) (b.repr x) * stpColMat (b.repr y)) s 0 := by
          simp [Matrix.mul_apply, mulVec, dotProduct]
    _ = _ := (congr_fun (congr_fun h2 s) 0).symm

/-- Right-associated STP column-matrix evaluation `M_A ⋉ (x ⋉ y) = stpColMat (b.repr (x * y))`. -/
theorem stpColMat_repr_mul_eq_semiTensor_right (hk : k ≠ 0) (b : Module.Basis (Fin k) R A)
    (x y : A) :
    stpColMat (b.repr (x * y)) =
      reindex (finCongr (semiTensor_stpColMat_stpColMat_right_row_eq k))
        (finCongr (semiTensor_stpColMat_stpColMat_right_col_eq hk))
        (semiTensor (algProductMatrix b)
          (semiTensor (stpColMat (b.repr x)) (stpColMat (b.repr y)))) := by
  rw [stpColMat_repr_mul_eq_semiTensor_left hk b x y, ← semiTensor_assoc]; ext s c; rfl
end AlgProductMatrixEval

section ProductMatrixAlg
variable {k : ℕ} {R : Type*} [CommRing R] (P : Matrix (Fin k) (Fin (k * k)) R)
/-- The `R`-bilinear multiplication `(x, y) ↦ P *ᵥ vecKronecker x y` on `Fin k → R`. -/
@[expose] def toBilinMapOfProductMatrix : (Fin k → R) →ₗ[R] (Fin k → R) →ₗ[R] (Fin k → R) :=
  LinearMap.mk₂ R (fun x y ↦ P *ᵥ vecKronecker x y)
    (fun _ _ _ ↦ by rw [vecKronecker_add_left, mulVec_add])
    (fun _ _ _ ↦ by rw [vecKronecker_smul_left, mulVec_smul])
    (fun _ _ _ ↦ by rw [vecKronecker_add_right, mulVec_add])
    (fun _ _ _ ↦ by rw [vecKronecker_smul_right, mulVec_smul])

/-- Definitional expansion of `PaperLib.ProductMatrix.toBilinMapOfProductMatrix`. -/
theorem toBilinMapOfProductMatrix_def : toBilinMapOfProductMatrix P =
    LinearMap.mk₂ R (fun x y ↦ P *ᵥ vecKronecker x y)
      (fun _ _ _ ↦ by rw [vecKronecker_add_left, mulVec_add])
      (fun _ _ _ ↦ by rw [vecKronecker_smul_left, mulVec_smul])
      (fun _ _ _ ↦ by rw [vecKronecker_add_right, mulVec_add])
      (fun _ _ _ ↦ by rw [vecKronecker_smul_right, mulVec_smul]) := rfl

@[simp, grind =] theorem toBilinMapOfProductMatrix_apply (x y : Fin k → R) :
    toBilinMapOfProductMatrix P x y = P *ᵥ vecKronecker x y := rfl

/-- Canonical non-unital non-associative `R`-algebra attached to `P`. -/
abbrev ProductMatrixAlg : Type _ := LinearMap.BilinAlg (toBilinMapOfProductMatrix P)

/-- Standard `Fin k`-indexed `R`-basis of `PaperLib.ProductMatrix.ProductMatrixAlg P`. -/
@[expose] noncomputable def productMatrixStdBasis : Module.Basis (Fin k) R (ProductMatrixAlg P) :=
  (Pi.basisFun R (Fin k)).map (LinearMap.toBilinAlg (toBilinMapOfProductMatrix P))

/-- Definitional expansion of `PaperLib.ProductMatrix.productMatrixStdBasis`. -/
theorem productMatrixStdBasis_def : productMatrixStdBasis P =
    (Pi.basisFun R (Fin k)).map (LinearMap.toBilinAlg (toBilinMapOfProductMatrix P)) := rfl

@[simp, grind =] theorem productMatrixStdBasis_val (i : Fin k) :
    (productMatrixStdBasis P i).val = Pi.single i 1 := by simp [productMatrixStdBasis_def]

@[simp, grind =] theorem productMatrixStdBasis_repr_apply (x : ProductMatrixAlg P) (i : Fin k) :
    (productMatrixStdBasis P).repr x i = x.val i := by simp [productMatrixStdBasis_def]; rfl

private lemma vecKronecker_single_single (i j : Fin k) :
    vecKronecker (Pi.single i (1 : R)) (Pi.single j (1 : R)) =
      Pi.single (finProdFinEquiv (i, j)) 1 := by
  ext col; obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective col
  rw [vecKronecker_finProdFinEquiv]
  by_cases hi : i' = i
  · subst hi; by_cases hj : j' = j; · subst hj; simp
    simp [hj]
  · simp [Pi.single_apply, hi]

@[simp, grind =] theorem algProductMatrix_productMatrixStdBasis :
    algProductMatrix (productMatrixStdBasis P) = P := by
  rw [← stpBlockCol_ext_iff]; intro i; ext s j
  simp [stpBlockCol_apply, LinearMap.BilinAlg.mul_val, vecKronecker_single_single]
end ProductMatrixAlg

section AlgEquiv
variable {k : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (b : Module.Basis (Fin k) R A)
/-- Non-unital `R`-algebra isomorphism `A ≃ₙₐ[R] ProductMatrixAlg (algProductMatrix b)`. -/
@[expose] noncomputable def nonUnitalAlgEquivProductMatrixAlg :
    A ≃ₙₐ[R] ProductMatrixAlg (algProductMatrix b) where
  toFun x := LinearMap.toBilinAlg (toBilinMapOfProductMatrix (algProductMatrix b)) (b.repr x)
  invFun y := b.equivFun.symm y.val
  left_inv x := by
    dsimp only; rw [LinearMap.toBilinAlg_val, ← b.equivFun_apply, b.equivFun.symm_apply_apply]
  right_inv y := by ext s; exact congr_fun (coe_repr_equivFun_symm b y.val) s
  map_add' x y := by ext s; simp
  map_smul' r x := by ext s; simp
  map_mul' x y := by ext s; exact congr_fun (repr_mul_eq_algProductMatrix_mulVec b x y) s

@[simp, grind =] theorem nonUnitalAlgEquivProductMatrixAlg_apply (x : A) :
    nonUnitalAlgEquivProductMatrixAlg b x =
      LinearMap.toBilinAlg (toBilinMapOfProductMatrix (algProductMatrix b)) (b.repr x) := rfl

@[simp, grind =] theorem nonUnitalAlgEquivProductMatrixAlg_symm_apply
    (y : ProductMatrixAlg (algProductMatrix b)) :
    (nonUnitalAlgEquivProductMatrixAlg b).symm y = b.equivFun.symm y.val := rfl
end AlgEquiv

/-! ### 3. STP characterizations of commutativity and associativity -/

section CommAssoc
variable {k : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
/-- Right multiplication by `stpSwapMatrixSq k k R` swaps column pair `(i, j)` to `(j, i)`. -/
theorem mul_stpSwapMatrixSq_apply_finProdFinEquiv (P : Matrix (Fin k) (Fin (k * k)) R)
    (s i j : Fin k) :
    (P * stpSwapMatrixSq k k R) s (finProdFinEquiv (i, j)) = P s (finProdFinEquiv (j, i)) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hterm : ∀ j' i' : Fin k,
      stpSwapMatrixSq k k R (finProdFinEquiv (j', i')) (finProdFinEquiv (i, j)) =
        if i' = i ∧ j' = j then 1 else 0 := fun j' i' ↦ by
    rw [stpSwapMatrixSq_apply]; exact stpSwapMatrix_apply_finProdFinEquiv k k R j' i' i j
  have hsum : ∀ j' : Fin k,
      (∑ i' : Fin k, if i' = i ∧ j' = j then P s (finProdFinEquiv (j', i')) else 0) =
        if j' = j then P s (finProdFinEquiv (j', i)) else 0 := fun j' ↦ by
    by_cases hj : j' = j <;> simp [hj]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, hsum]
  rw [Finset.sum_ite_eq' Finset.univ j]; split_ifs with hm
  · rfl
  · exact absurd (Finset.mem_univ j) hm

/-- Intrinsic matrix form of commutativity: `P * (1 - W_{[k, k]}) = 0` iff `P` is symmetric in the
two tensor factors of its column index. -/
theorem productMatrix_sub_stpSwapMatrixSq_eq_zero_iff (P : Matrix (Fin k) (Fin (k * k)) R) :
    P * (1 - stpSwapMatrixSq k k R) = 0 ↔
      ∀ i j s : Fin k, P s (finProdFinEquiv (i, j)) = P s (finProdFinEquiv (j, i)) := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  refine ⟨fun h i j s ↦ ?_, fun h ↦ (stpBlockCol_ext_iff.mp fun i ↦ ext fun s j ↦ ?_)⟩
  · simpa [mul_stpSwapMatrixSq_apply_finProdFinEquiv] using
      congr_fun (congr_fun h s) (finProdFinEquiv (i, j))
  · rw [stpBlockCol_apply, stpBlockCol_apply, mul_stpSwapMatrixSq_apply_finProdFinEquiv, h i j s]

/-- Commutativity of `A` is equivalent to `algProductMatrix b * (1 - stpSwapMatrixSq k k R) = 0`. -/
theorem mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq (b : Module.Basis (Fin k) R A) :
    (∀ x y : A, x * y = y * x) ↔ algProductMatrix b * (1 - stpSwapMatrixSq k k R) = 0 := by
  rw [productMatrix_sub_stpSwapMatrixSq_eq_zero_iff]
  simp only [algProductMatrix_apply_finProdFinEquiv]
  refine ⟨fun h i j s ↦ by rw [h (b i) (b j)],
    fun h x y ↦ b.repr.injective <| Finsupp.ext fun s ↦ ?_⟩
  rw [congr_fun (repr_mul_eq_algProductMatrix_mulVec b x y) s,
    congr_fun (repr_mul_eq_algProductMatrix_mulVec b y x) s, mulVec, mulVec, dotProduct, dotProduct,
    ← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [algProductMatrix_apply_finProdFinEquiv, algProductMatrix_apply_finProdFinEquiv,
      vecKronecker_finProdFinEquiv, vecKronecker_finProdFinEquiv, h i j s, mul_comm (b.repr x i)]

/-- Multiplication in `ProductMatrixAlg P` is commutative iff `P * (1 - W_{[k, k]}) = 0`. -/
theorem mul_comm_productMatrixAlg_iff (P : Matrix (Fin k) (Fin (k * k)) R) :
    (∀ x y : ProductMatrixAlg P, x * y = y * x) ↔ P * (1 - stpSwapMatrixSq k k R) = 0 := by
  simpa only [algProductMatrix_productMatrixStdBasis] using
    mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq (productMatrixStdBasis P)

private lemma reindex_semiTensor_self_apply (P : Matrix (Fin k) (Fin (k * k)) R)
    (r i j t : Fin k) :
    reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_sq_col_eq k))
      (semiTensor P P) r (finProdFinEquiv (i, finProdFinEquiv (j, t))) =
      (∑ s : Fin k, stpBlockCol P i s j • stpBlockCol P s) r t := by
  have hk : k ≠ 0 := (Fin.pos r).ne'
  rw [Matrix.sum_apply, semiTensor_mul_right_aux hk hk P P _ _ (Nat.mul_assoc k k k)]
  have hcol : Fin.cast (Nat.mul_assoc k k k).symm (finProdFinEquiv (i, finProdFinEquiv (j, t))) =
      finProdFinEquiv (finProdFinEquiv (i, j), t) := by
    ext; simp only [Fin.val_cast, finProdFinEquiv]; dsimp; ring
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_refl, hcol,
    Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (s : Fin k) _ ↦ ?_
  simp only [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, stpBlockCol_apply,
    smul_eq_mul, id_eq]
  exact mul_comm _ _

private lemma mul_kroneckerReindex_one_apply (P : Matrix (Fin k) (Fin (k * k)) R)
    (r i j t : Fin k) :
    (P * kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) P) r
      (finProdFinEquiv (i, finProdFinEquiv (j, t))) =
      (stpBlockCol P i * stpBlockCol P j) r t := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun (s : Fin k) _ ↦ ?_
  simp only [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stpBlockCol_apply]

/-- Block equivalence for the STP associativity equation `P ⋉ P = P * (I_k ⊗ₗ P)`. -/
theorem semiTensor_eq_mul_kroneckerReindex_one_iff_blocks (P : Matrix (Fin k) (Fin (k * k)) R) :
    reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_sq_col_eq k))
      (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) P ↔
      ∀ i j : Fin k, ∑ s : Fin k, stpBlockCol P i s j • stpBlockCol P s =
        stpBlockCol P i * stpBlockCol P j := by
  refine ⟨fun h i j ↦ ext fun r t ↦ ?_, fun h ↦ ext fun r col ↦ ?_⟩
  · have hrt := congr_fun (congr_fun h r) (finProdFinEquiv (i, finProdFinEquiv (j, t)))
    rwa [reindex_semiTensor_self_apply, mul_kroneckerReindex_one_apply] at hrt
  · obtain ⟨⟨i, col'⟩, rfl⟩ := finProdFinEquiv.surjective col
    obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective col'
    rw [reindex_semiTensor_self_apply, mul_kroneckerReindex_one_apply, h i j]

/-- Associativity of `A` is equivalent to `M_A ⋉ M_A = M_A * (I_k ⊗ₗ M_A)`. -/
theorem mul_assoc_iff_semiTensor_algProductMatrix (b : Module.Basis (Fin k) R A) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ↔
      reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_sq_col_eq k))
        (semiTensor (algProductMatrix b) (algProductMatrix b)) =
        algProductMatrix b *
          kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) (algProductMatrix b) := by
  rw [semiTensor_eq_mul_kroneckerReindex_one_iff_blocks]
  let B := stpBlockCol (algProductMatrix b)
  have hbasis : ∀ i j t r : Fin k,
      b.repr ((b i * b j) * b t) r = (∑ s : Fin k, B i s j • B s) r t ∧
      b.repr (b i * (b j * b t)) r = (B i * B j) r t := fun i j t r ↦
    ⟨by rw [basis_mul_eq_sum_algProductMatrix b i j, Finset.sum_mul, repr_sum_apply,
          Matrix.sum_apply]; exact Finset.sum_congr rfl fun s _ ↦ by simp [B, smul_mul_assoc],
     by rw [basis_mul_eq_sum_algProductMatrix b j t, Finset.mul_sum, repr_sum_apply,
          Matrix.mul_apply]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [B, mul_smul_comm, mul_comm]⟩
  refine ⟨fun h i j ↦ ext fun r t ↦ ?_, fun h x y z ↦ ?_⟩
  · rw [← (hbasis i j t r).1, ← (hbasis i j t r).2, h (b i) (b j) (b t)]
  · conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg (b.repr z t • ·) <|
      Finset.sum_congr rfl fun j _ ↦ congrArg (b.repr y j • ·) <|
        Finset.sum_congr rfl fun i _ ↦ congrArg (b.repr x i • ·) <|
          b.repr.injective <| Finsupp.ext fun r ↦ by
            rw [(hbasis i j t r).1, (hbasis i j t r).2, h i j]

/-- Multiplication in `ProductMatrixAlg P` is associative iff `P ⋉ P = P * (I_k ⊗ₗ P)`. -/
theorem mul_assoc_productMatrixAlg_iff (P : Matrix (Fin k) (Fin (k * k)) R) :
    (∀ x y z : ProductMatrixAlg P, (x * y) * z = x * (y * z)) ↔
      reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_sq_col_eq k))
        (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) P := by
  simpa only [algProductMatrix_productMatrixStdBasis] using
    mul_assoc_iff_semiTensor_algProductMatrix (productMatrixStdBasis P)
end CommAssoc

/-! ### 4. Unital block criteria, commutative `R`-algebra upgrade, and change-of-basis law -/

section UnitalCriteria
variable {k : ℕ} {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (b : Module.Basis (Fin k) R A) (i₀ : Fin k)
/-- Basis element `b i₀` is a left identity of `A` iff `stpBlockCol (algProductMatrix b) i₀ = 1`. -/
theorem left_id_iff_stpBlockCol_eq_one :
    (∀ x : A, b i₀ * x = x) ↔ stpBlockCol (algProductMatrix b) i₀ = 1 := by
  refine ⟨fun h ↦ ext fun s j ↦ ?_, fun h x ↦ eq_of_coe_repr_eq b ?_⟩
  · rw [stpBlockCol_algProductMatrix_apply, h (b j), congr_fun (coe_repr_basis_self b j) s,
      Pi.single_apply, Matrix.one_apply]
  · rw [repr_mul_eq_stpLeftMul_mulVec, coe_repr_basis_self, stpLeftMul_single_one, h, one_mulVec]

/-- Basis element `b i₀` is a right identity of `A` iff column `i₀` of `stpBlockCol ... j` equals
`Pi.single j 1` for every `j`. -/
theorem right_id_iff_stpBlockCol_col_eq_single :
    (∀ x : A, x * b i₀ = x) ↔
      ∀ j : Fin k, (fun r ↦ stpBlockCol (algProductMatrix b) j r i₀) = Pi.single j 1 := by
  refine ⟨fun h j ↦ funext fun r ↦ ?_, fun h x ↦ eq_of_coe_repr_eq b ?_⟩
  · rw [stpBlockCol_algProductMatrix_apply, h (b j)]; exact congr_fun (coe_repr_basis_self b j) r
  · ext r; rw [congr_fun (repr_mul_eq_stpLeftMul_mulVec b x (b i₀)) r, coe_repr_basis_self, mulVec,
      dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, stpLeftMul_apply, algProductMatrix_apply_finProdFinEquiv]
    have hcol : ∀ i : Fin k, b.repr (b i * b i₀) r = (Pi.single i 1 : Fin k → R) r :=
      fun i ↦ by simpa using congr_fun (h i) r
    simp_rw [hcol, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
end UnitalCriteria
section CommProductMatrixAlg
variable {n : ℕ} {R : Type*} [CommRing R] (P : Matrix (Fin (n + 1)) (Fin ((n + 1) * (n + 1))) R)
/-- STP predicate asserting that `P` defines a commutative associative unital `R`-algebra. -/
@[expose] def IsCommAssocUnitalProductMatrix : Prop :=
  stpBlockCol P 0 = 1 ∧ (∀ j : Fin (n + 1), (fun r ↦ stpBlockCol P j r 0) = Pi.single j 1) ∧
    P * (1 - stpSwapMatrixSq (n + 1) (n + 1) R) = 0 ∧
    reindex (finCongr (semiTensor_sq_row_eq (n + 1))) (finCongr (semiTensor_sq_col_eq (n + 1)))
      (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) P

/-- Definitional expansion of `PaperLib.ProductMatrix.IsCommAssocUnitalProductMatrix`. -/
theorem isCommAssocUnitalProductMatrix_def : IsCommAssocUnitalProductMatrix P =
    (stpBlockCol P 0 = 1 ∧ (∀ j : Fin (n + 1), (fun r ↦ stpBlockCol P j r 0) = Pi.single j 1) ∧
      P * (1 - stpSwapMatrixSq (n + 1) (n + 1) R) = 0 ∧
      reindex (finCongr (semiTensor_sq_row_eq (n + 1))) (finCongr (semiTensor_sq_col_eq (n + 1)))
        (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) P) := rfl

@[grind =] theorem isCommAssocUnitalProductMatrix_iff : IsCommAssocUnitalProductMatrix P ↔
    stpBlockCol P 0 = 1 ∧ (∀ j : Fin (n + 1), (fun r ↦ stpBlockCol P j r 0) = Pi.single j 1) ∧
      P * (1 - stpSwapMatrixSq (n + 1) (n + 1) R) = 0 ∧
      reindex (finCongr (semiTensor_sq_row_eq (n + 1))) (finCongr (semiTensor_sq_col_eq (n + 1)))
        (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) P :=
  Iff.rfl

/-- Coordinate carrier of the commutative unital `R`-algebra defined by `P` (`1 = e_0`). -/
@[ext] structure CommProductMatrixAlg (hP : IsCommAssocUnitalProductMatrix P) where
  /-- Coordinate vector in `Fin (n + 1) → R`. -/
  coords : Fin (n + 1) → R
namespace CommProductMatrixAlg
variable {P} {hP : IsCommAssocUnitalProductMatrix P}
instance instZero : Zero (CommProductMatrixAlg P hP) := ⟨⟨0⟩⟩

instance instOne : One (CommProductMatrixAlg P hP) := ⟨⟨Pi.single 0 1⟩⟩

instance instInhabited : Inhabited (CommProductMatrixAlg P hP) := ⟨0⟩

instance instAdd : Add (CommProductMatrixAlg P hP) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩

instance instNeg : Neg (CommProductMatrixAlg P hP) := ⟨fun x ↦ ⟨-x.coords⟩⟩

instance instSub : Sub (CommProductMatrixAlg P hP) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩

instance instSMulNat : SMul ℕ (CommProductMatrixAlg P hP) := ⟨fun m x ↦ ⟨m • x.coords⟩⟩

instance instSMulInt : SMul ℤ (CommProductMatrixAlg P hP) := ⟨fun m x ↦ ⟨m • x.coords⟩⟩

instance instSMul : SMul R (CommProductMatrixAlg P hP) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

instance instMul : Mul (CommProductMatrixAlg P hP) :=
  ⟨fun x y ↦ ⟨P *ᵥ vecKronecker x.coords y.coords⟩⟩

instance instNatCast : NatCast (CommProductMatrixAlg P hP) := ⟨fun m ↦ ⟨(m : R) • Pi.single 0 1⟩⟩

instance instIntCast : IntCast (CommProductMatrixAlg P hP) := ⟨fun m ↦ ⟨(m : R) • Pi.single 0 1⟩⟩

@[simp, grind =] theorem zero_coords : (0 : CommProductMatrixAlg P hP).coords = 0 := rfl

@[simp, grind =] theorem one_coords : (1 : CommProductMatrixAlg P hP).coords = Pi.single 0 1 := rfl

@[simp, grind =] theorem add_coords (x y : CommProductMatrixAlg P hP) :
    (x + y).coords = x.coords + y.coords := rfl

@[simp, grind =] theorem neg_coords (x : CommProductMatrixAlg P hP) : (-x).coords = -x.coords := rfl

@[simp, grind =] theorem sub_coords (x y : CommProductMatrixAlg P hP) :
    (x - y).coords = x.coords - y.coords := rfl

@[simp, grind =] theorem smul_coords (r : R) (x : CommProductMatrixAlg P hP) :
    (r • x).coords = r • x.coords := rfl

@[simp, grind =] theorem mul_coords (x y : CommProductMatrixAlg P hP) :
    (x * y).coords = P *ᵥ vecKronecker x.coords y.coords := rfl

private lemma nsc (m : ℕ) (x : CommProductMatrixAlg P hP) : (m • x).coords = m • x.coords := rfl

private lemma zsc (m : ℤ) (x : CommProductMatrixAlg P hP) : (m • x).coords = m • x.coords := rfl

private lemma nc (m : ℕ) : (m : CommProductMatrixAlg P hP).coords = (m : R) • Pi.single 0 1 := rfl

private lemma ic (m : ℤ) : (m : CommProductMatrixAlg P hP).coords = (m : R) • Pi.single 0 1 := rfl

private theorem mul_comm_aux (x y : CommProductMatrixAlg P hP) : x * y = y * x := by
  ext s; exact congr_fun (congrArg LinearMap.BilinAlg.val
    ((mul_comm_productMatrixAlg_iff P).mpr hP.2.2.1 ⟨x.coords⟩ ⟨y.coords⟩)) s

private theorem one_mul_aux (x : CommProductMatrixAlg P hP) : 1 * x = x := by
  ext s; rw [mul_coords, one_coords, ← stpLeftMul_mulVec, stpLeftMul_single_one, hP.1, one_mulVec]

/-- Commutative ring structure on `PaperLib.ProductMatrix.CommProductMatrixAlg P hP`. -/
instance instCommRing : CommRing (CommProductMatrixAlg P hP) :=
  { add_assoc := fun _ _ _ ↦ (by ext; simp [add_assoc]), zero_add := fun _ ↦ (by ext; simp)
    add_zero := fun _ ↦ (by ext; simp), nsmul := (· • ·), nsmul_zero := fun _ ↦ (by ext; simp [nsc])
    nsmul_succ := fun _ _ ↦ (by ext; simp [nsc]; ring), zsmul := (· • ·)
    zsmul_zero' := fun _ ↦ (by ext; simp [zsc]), zsmul_succ' := fun _ _ ↦ (by ext; simp [zsc]; ring)
    zsmul_neg' := fun _ _ ↦ (by ext; simp [zsc, Nat.succ_eq_add_one]; ring)
    neg_add_cancel := fun _ ↦ (by ext; simp), add_comm := fun _ _ ↦ (by ext; simp [add_comm])
    sub_eq_add_neg := fun _ _ ↦ (by ext; simp [sub_eq_add_neg])
    left_distrib := fun _ _ _ ↦ (by ext; simp [vecKronecker_add_right, mulVec_add])
    right_distrib := fun _ _ _ ↦ (by ext; simp [vecKronecker_add_left, mulVec_add])
    zero_mul := fun _ ↦ (by ext; simp), mul_zero := fun _ ↦ (by ext; simp)
    mul_assoc := fun x y z ↦ by
      ext s; exact congr_fun (congrArg LinearMap.BilinAlg.val
        ((mul_assoc_productMatrixAlg_iff P).mpr hP.2.2.2 ⟨x.coords⟩ ⟨y.coords⟩ ⟨z.coords⟩)) s
    one_mul := fun x ↦ (by exact one_mul_aux x), mul_comm := fun x y ↦ (by exact mul_comm_aux x y)
    mul_one := fun x ↦ (by exact (mul_comm_aux x 1).trans (one_mul_aux x)), natCast := (·)
    natCast_zero := (by ext; simp [nc]), natCast_succ := fun _ ↦ (by ext; simp [nc]; ring)
    intCast := (·), intCast_ofNat := fun _ ↦ (by ext; simp [ic, nc])
    intCast_negSucc := fun _ ↦ (by ext; simp [ic, nc]; ring) }

/-- `R`-module structure on `PaperLib.ProductMatrix.CommProductMatrixAlg P hP`. -/
instance instModule : Module R (CommProductMatrixAlg P hP) :=
  { one_smul := fun _ ↦ (by ext; simp), mul_smul := fun _ _ _ ↦ (by ext; simp [mul_assoc])
    smul_zero := fun _ ↦ (by ext; simp), smul_add := fun _ _ _ ↦ (by ext; simp [mul_add])
    add_smul := fun _ _ _ ↦ (by ext; simp [add_mul]), zero_smul := fun _ ↦ (by ext; simp) }

/-- Commutative `R`-algebra structure on `PaperLib.ProductMatrix.CommProductMatrixAlg P hP`. -/
instance instAlgebra : Algebra R (CommProductMatrixAlg P hP) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext; simp [vecKronecker_smul_left, mulVec_smul])
    (fun _ _ _ ↦ by ext; simp [vecKronecker_smul_right, mulVec_smul])

@[simp, grind =] theorem algebraMap_coords (r : R) :
    (algebraMap R (CommProductMatrixAlg P hP) r).coords = r • Pi.single 0 1 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_coords, one_coords]

/-- Nontriviality of `PaperLib.ProductMatrix.CommProductMatrixAlg P hP` over any nontrivial
commutative ring `R`. -/
@[expose] instance instNontrivial [Nontrivial R] : Nontrivial (CommProductMatrixAlg P hP) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R) (by simpa using congr_fun (congrArg coords h) 0)⟩⟩
end CommProductMatrixAlg
variable (hP : IsCommAssocUnitalProductMatrix P)
/-- Coordinate `R`-linear equivalence `(Fin (n + 1) → R) ≃ₗ[R] CommProductMatrixAlg P hP`. -/
@[expose] def commProductMatrixLinearEquiv : (Fin (n + 1) → R) ≃ₗ[R] CommProductMatrixAlg P hP :=
  { toFun := CommProductMatrixAlg.mk, invFun := CommProductMatrixAlg.coords
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem commProductMatrixLinearEquiv_apply_coords (v : Fin (n + 1) → R) :
    (commProductMatrixLinearEquiv P hP v).coords = v := rfl

@[simp, grind =] theorem commProductMatrixLinearEquiv_symm_apply (x : CommProductMatrixAlg P hP) :
    (commProductMatrixLinearEquiv P hP).symm x = x.coords := rfl

/-- Standard `Fin (n + 1)`-indexed `R`-basis of
`PaperLib.ProductMatrix.CommProductMatrixAlg P hP`. -/
@[expose] noncomputable def commProductMatrixStdBasis :
    Module.Basis (Fin (n + 1)) R (CommProductMatrixAlg P hP) :=
  (Pi.basisFun R (Fin (n + 1))).map (commProductMatrixLinearEquiv P hP)

@[simp, grind =] theorem commProductMatrixStdBasis_coords (i : Fin (n + 1)) :
    (commProductMatrixStdBasis P hP i).coords = Pi.single i 1 := by simp [commProductMatrixStdBasis]

@[simp, grind =] theorem commProductMatrixStdBasis_zero :
    commProductMatrixStdBasis P hP 0 = 1 := by ext j; simp

@[simp, grind =] theorem commProductMatrixStdBasis_repr_apply (x : CommProductMatrixAlg P hP)
    (i : Fin (n + 1)) : (commProductMatrixStdBasis P hP).repr x i = x.coords i := by
  simp [commProductMatrixStdBasis]

@[simp, grind =] theorem algProductMatrix_commProductMatrixStdBasis :
    algProductMatrix (commProductMatrixStdBasis P hP) = P := by
  rw [← stpBlockCol_ext_iff]; intro i; ext s j; simp [stpBlockCol_apply, vecKronecker_single_single]
end CommProductMatrixAlg

section ChangeBasis
variable {k : ℕ} {R A B : Type*} [CommRing R]
section LinearEquiv
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (bA : Module.Basis (Fin k) R A) (bB : Module.Basis (Fin k) R B)
  (T : Matrix (Fin k) (Fin k) R) (hT : IsUnit T.det)
/-- Invertible `R`-linear equivalence `A ≃ₗ[R] B` acting on coordinates by `x ↦ T⁻¹ *ᵥ x`. -/
@[expose] noncomputable def coordChangeLinearEquiv : A ≃ₗ[R] B :=
  let eMat : (Fin k → R) ≃ₗ[R] (Fin k → R) :=
    { toLinearMap := mulVecLin T⁻¹, invFun := mulVecLin T
      left_inv := fun v ↦ by simp [mulVec_mulVec, mul_nonsing_inv T hT]
      right_inv := fun v ↦ by simp [mulVec_mulVec, nonsing_inv_mul T hT] }
  bA.equivFun.trans (eMat.trans bB.equivFun.symm)

/-- Definitional expansion of `PaperLib.ProductMatrix.coordChangeLinearEquiv`. -/
theorem coordChangeLinearEquiv_def : coordChangeLinearEquiv bA bB T hT =
    (let eMat : (Fin k → R) ≃ₗ[R] (Fin k → R) :=
      { toLinearMap := mulVecLin T⁻¹, invFun := mulVecLin T
        left_inv := fun v ↦ by simp [mulVec_mulVec, mul_nonsing_inv T hT]
        right_inv := fun v ↦ by simp [mulVec_mulVec, nonsing_inv_mul T hT] }
     bA.equivFun.trans (eMat.trans bB.equivFun.symm)) := rfl

@[simp, grind =] theorem repr_coordChangeLinearEquiv (x : A) :
    ⇑(bB.repr (coordChangeLinearEquiv bA bB T hT x)) = T⁻¹ *ᵥ bA.repr x := by
  rw [← bB.equivFun_apply, coordChangeLinearEquiv_def]
  dsimp only [LinearEquiv.trans_apply]; rw [bB.equivFun.apply_symm_apply]; rfl

@[simp, grind =] theorem repr_coordChangeLinearEquiv_symm (y : B) :
    ⇑(bA.repr ((coordChangeLinearEquiv bA bB T hT).symm y)) = T *ᵥ bB.repr y := by
  rw [← bA.equivFun_apply, coordChangeLinearEquiv_def]
  dsimp only [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  rw [bA.equivFun.apply_symm_apply]; rfl
end LinearEquiv
section AlgChange
variable [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
/-- Change-of-basis law: `coordChangeLinearEquiv bA bB T hT` preserves multiplication iff
`algProductMatrix bB = T⁻¹ * algProductMatrix bA * kroneckerReindex T T`. -/
theorem algProductMatrix_changeBasis_iff (bA : Module.Basis (Fin k) R A)
    (bB : Module.Basis (Fin k) R B) (T : Matrix (Fin k) (Fin k) R) (hT : IsUnit T.det) :
    (∀ x y : A, coordChangeLinearEquiv bA bB T hT (x * y) =
      coordChangeLinearEquiv bA bB T hT x * coordChangeLinearEquiv bA bB T hT y) ↔
      algProductMatrix bB = T⁻¹ * algProductMatrix bA * kroneckerReindex T T := by
  have hTT : kroneckerReindex T T * kroneckerReindex T⁻¹ T⁻¹ = 1 := by
    rw [← kroneckerReindex_mul, mul_nonsing_inv T hT, kroneckerReindex_one_one]
  have hTT' : kroneckerReindex T⁻¹ T⁻¹ * kroneckerReindex T T = 1 := by
    rw [← kroneckerReindex_mul, nonsing_inv_mul T hT, kroneckerReindex_one_one]
  refine ⟨fun h ↦ ?_, fun h x y ↦ eq_of_coe_repr_eq bB ?_⟩
  · have hmat : algProductMatrix bB * kroneckerReindex T⁻¹ T⁻¹ = T⁻¹ * algProductMatrix bA := by
      rw [← stpBlockCol_ext_iff]; intro i; ext s j
      have hij := congr_fun (congrArg (fun z ↦ ⇑(bB.repr z)) (h (bA i) (bA j))) s
      rw [repr_coordChangeLinearEquiv, repr_mul_eq_algProductMatrix_mulVec,
        repr_mul_eq_algProductMatrix_mulVec, repr_coordChangeLinearEquiv,
        repr_coordChangeLinearEquiv, ← kroneckerReindex_mulVec_vecKronecker, mulVec_mulVec,
        mulVec_mulVec, coe_repr_basis_self, coe_repr_basis_self, vecKronecker_single_single] at hij
      simpa [stpBlockCol_apply, mulVec, dotProduct, Pi.single_apply] using hij.symm
    rw [← Matrix.mul_one (algProductMatrix bB), ← hTT', ← Matrix.mul_assoc, hmat]
  · rw [repr_coordChangeLinearEquiv, repr_mul_eq_algProductMatrix_mulVec,
      repr_mul_eq_algProductMatrix_mulVec, repr_coordChangeLinearEquiv,
      repr_coordChangeLinearEquiv, ← kroneckerReindex_mulVec_vecKronecker, h, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc _ (kroneckerReindex T T), hTT, Matrix.mul_one]
end AlgChange
end ChangeBasis

/-! ### 5. Joint nonsingularity, characteristic polynomial, and field criterion -/

section JointNonsingularityCommRing
variable {r k : ℕ} {R : Type*} [CommRing R]
/-- A family `M` is jointly nonsingular if `(∑ i, c i • M i).det = 0 → c = 0`. -/
@[expose] def IsJointlyNonsingularFamily (M : Fin r → Matrix (Fin k) (Fin k) R) : Prop :=
  ∀ c : Fin r → R, (∑ i : Fin r, c i • M i).det = 0 → c = 0

/-- Definitional expansion of `PaperLib.ProductMatrix.IsJointlyNonsingularFamily`. -/
theorem isJointlyNonsingularFamily_def (M : Fin r → Matrix (Fin k) (Fin k) R) :
    IsJointlyNonsingularFamily M = (∀ c : Fin r → R, (∑ i : Fin r, c i • M i).det = 0 → c = 0) :=
  rfl

@[grind =] theorem isJointlyNonsingularFamily_iff (M : Fin r → Matrix (Fin k) (Fin k) R) :
    IsJointlyNonsingularFamily M ↔ ∀ c : Fin r → R, (∑ i : Fin r, c i • M i).det = 0 → c = 0 :=
  Iff.rfl

/-- A `k × k²` matrix `A` is jointly nonsingular if `stpBlockCol A` is jointly nonsingular. -/
@[expose] def IsJointlyNonsingular (A : Matrix (Fin k) (Fin (k * k)) R) : Prop :=
  IsJointlyNonsingularFamily (stpBlockCol A)

/-- Definitional expansion of `PaperLib.ProductMatrix.IsJointlyNonsingular`. -/
theorem isJointlyNonsingular_def (A : Matrix (Fin k) (Fin (k * k)) R) :
    IsJointlyNonsingular A = IsJointlyNonsingularFamily (stpBlockCol A) := rfl

@[grind =] theorem isJointlyNonsingular_iff (A : Matrix (Fin k) (Fin (k * k)) R) :
    IsJointlyNonsingular A ↔ ∀ c : Fin k → R, (stpLeftMul A c).det = 0 → c = 0 := Iff.rfl

/-- Determinantal characteristic polynomial `det(∑ i, X_i • stpBlockCol A i)`. -/
@[expose] noncomputable def stpCharMvPoly (A : Matrix (Fin k) (Fin (k * k)) R) :
    MvPolynomial (Fin k) R :=
  (Matrix.of fun r c : Fin k ↦
    ∑ i : Fin k, MvPolynomial.C (stpBlockCol A i r c) * MvPolynomial.X i).det

/-- Definitional expansion of `PaperLib.ProductMatrix.stpCharMvPoly`. -/
theorem stpCharMvPoly_def (A : Matrix (Fin k) (Fin (k * k)) R) : stpCharMvPoly A =
    (Matrix.of fun r c : Fin k ↦
      ∑ i : Fin k, MvPolynomial.C (stpBlockCol A i r c) * MvPolynomial.X i).det := rfl

@[simp, grind =] theorem eval_stpCharMvPoly (A : Matrix (Fin k) (Fin (k * k)) R) (x : Fin k → R) :
    MvPolynomial.eval x (stpCharMvPoly A) = (stpLeftMul A x).det := by
  rw [stpCharMvPoly_def, RingHom.map_det]
  congr 1; ext r c; simp [RingHom.mapMatrix_apply, stpLeftMul_apply, mul_comm]

/-- `PaperLib.ProductMatrix.stpCharMvPoly A` is homogeneous of total degree `k`. -/
theorem isHomogeneous_stpCharMvPoly (A : Matrix (Fin k) (Fin (k * k)) R) :
    (stpCharMvPoly A).IsHomogeneous k := by
  rw [stpCharMvPoly_def, det_apply']
  have hsum : MvPolynomial.IsHomogeneous
      (∑ σ : Equiv.Perm (Fin k), MvPolynomial.C (↑↑(Equiv.Perm.sign σ) : R) *
        ∏ j : Fin k, ∑ i : Fin k, MvPolynomial.C (stpBlockCol A i (σ j) j) * MvPolynomial.X i)
      (0 + ∑ _ : Fin k, 1) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦ (MvPolynomial.isHomogeneous_C _ _).mul <|
      MvPolynomial.IsHomogeneous.prod _ _ _ fun _ _ ↦
        MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ _
  simpa using hsum

/-- `(stpLeftMul (algProductMatrix b) (b.repr z)).det = Algebra.norm R z`. -/
theorem det_stpLeftMul_algProductMatrix_eq_norm {B : Type*} [Ring B] [Algebra R B]
    (b : Module.Basis (Fin k) R B) (z : B) :
    (stpLeftMul (algProductMatrix b) (b.repr z)).det = Algebra.norm R z := by
  rw [stpLeftMul_algProductMatrix_eq_toMatrix, LinearMap.det_toMatrix, Algebra.norm_apply]; rfl
end JointNonsingularityCommRing

section FieldCriteria
variable {k : ℕ} {K : Type*} [Field K]
private lemma mulVec_eq_zero_of_isUnit {M : Matrix (Fin k) (Fin k) K} {y : Fin k → K}
    (hM : IsUnit M) (hy : M *ᵥ y = 0) : y = 0 := by
  have hu := (isUnit_iff_isUnit_det _).mp hM
  rw [← one_mulVec y, ← nonsing_inv_mul _ hu, ← mulVec_mulVec, hy, mulVec_zero]

/-- Over a field `K`, `IsJointlyNonsingular A` iff `stpLeftMul A x` is a unit for all `x ≠ 0`. -/
theorem isJointlyNonsingular_iff_forall_isUnit_stpLeftMul (A : Matrix (Fin k) (Fin (k * k)) K) :
    IsJointlyNonsingular A ↔ ∀ x : Fin k → K, x ≠ 0 → IsUnit (stpLeftMul A x) := by
  simp only [isJointlyNonsingular_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ⟨fun h x hx hd ↦ hx (h x hd), fun h x hd ↦ by_contra fun hx ↦ h x hx hd⟩

/-- Over a field `K`, `IsJointlyNonsingular A` iff `stpCharMvPoly A` has no nontrivial zeros. -/
theorem isJointlyNonsingular_iff_forall_eval_stpCharMvPoly_ne_zero
    (A : Matrix (Fin k) (Fin (k * k)) K) :
    IsJointlyNonsingular A ↔
      ∀ x : Fin k → K, x ≠ 0 → MvPolynomial.eval x (stpCharMvPoly A) ≠ 0 := by
  simp only [eval_stpCharMvPoly, isJointlyNonsingular_iff]
  exact ⟨fun h x hx hd ↦ hx (h x hd), fun h x hd ↦ by_contra fun hx ↦ h x hx hd⟩

/-- Five-way equivalence characterizing `PaperLib.ProductMatrix.IsJointlyNonsingular` over a
field `K`. -/
theorem isJointlyNonsingular_tfae (A : Matrix (Fin k) (Fin (k * k)) K) :
    List.TFAE [IsJointlyNonsingular A, ∀ x : Fin k → K, x ≠ 0 → IsUnit (stpLeftMul A x),
      ∀ x : Fin k → K, x ≠ 0 → (stpLeftMul A x).det ≠ 0,
      ∀ x : Fin k → K, x ≠ 0 → MvPolynomial.eval x (stpCharMvPoly A) ≠ 0,
      ∀ x y : Fin k → K, A *ᵥ vecKronecker x y = 0 → x = 0 ∨ y = 0] := by
  tfae_have 1 ↔ 2 := isJointlyNonsingular_iff_forall_isUnit_stpLeftMul A
  tfae_have 2 ↔ 3 := by simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  tfae_have 1 ↔ 4 := isJointlyNonsingular_iff_forall_eval_stpCharMvPoly_ne_zero A
  tfae_have 2 → 5 := fun h x y hxy ↦ by
    by_cases hx : x = 0; · exact Or.inl hx
    rw [← stpLeftMul_mulVec] at hxy; exact Or.inr (mulVec_eq_zero_of_isUnit (h x hx) hxy)
  tfae_have 5 → 3 := fun h x hx hdet ↦ by
    obtain ⟨y, hy, hxy⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    rw [stpLeftMul_mulVec] at hxy; exact (h x y hxy).elim hx hy
  tfae_finish

private lemma exists_mul_eq_of_isUnit_stpLeftMul {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis (Fin k) K A)
    (hJ : ∀ v : Fin k → K, v ≠ 0 → IsUnit (stpLeftMul (algProductMatrix b) v))
    {x : A} (hx : x ≠ 0) (z : A) : ∃ y : A, x * y = z := by
  have hxv : ⇑(b.repr x) ≠ 0 := fun h0 ↦ hx (eq_of_coe_repr_eq b (by rw [h0, map_zero]; rfl))
  have hu := (isUnit_iff_isUnit_det _).mp (hJ _ hxv)
  refine ⟨b.equivFun.symm ((stpLeftMul (algProductMatrix b) (b.repr x))⁻¹ *ᵥ b.repr z),
    eq_of_coe_repr_eq b ?_⟩
  rw [repr_mul_eq_stpLeftMul_mulVec, coe_repr_equivFun_symm, mulVec_mulVec,
    mul_nonsing_inv _ hu, one_mulVec]

private lemma isUnit_stpLeftMul_of_cancel {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis (Fin k) K A) {v : Fin k → K}
    {y : A} (hcancel : ∀ j : Fin k, b.equivFun.symm v * (y * b j) = b j) :
    IsUnit (stpLeftMul (algProductMatrix b) v) := by
  have hmul : stpLeftMul (algProductMatrix b) v * stpLeftMul (algProductMatrix b) (b.repr y) =
      1 := by
    rw [← coe_repr_equivFun_symm b v]; ext s j
    have hcol := congr_fun (repr_mul_eq_stpLeftMul_mulVec b (b.equivFun.symm v) (y * b j)) s
    rw [repr_mul_eq_stpLeftMul_mulVec b y (b j), hcancel j, mulVec_mulVec,
      coe_repr_basis_self] at hcol
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hcol.symm
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ (by rw [← det_mul, hmul, det_one]))

/-- Over `K`, a nontrivial commutative `K`-algebra `A` with basis `b` is a field iff
`algProductMatrix b` is jointly nonsingular. -/
theorem isField_iff_isJointlyNonsingular_algProductMatrix {A : Type*} [CommRing A] [Algebra K A]
    [Nontrivial A] (b : Module.Basis (Fin k) K A) :
    IsField A ↔ IsJointlyNonsingular (algProductMatrix b) := by
  rw [isJointlyNonsingular_iff_forall_isUnit_stpLeftMul]
  refine ⟨fun hF v hv ↦ ?_, fun hJ ↦
    { exists_pair_ne := exists_pair_ne A, mul_comm := mul_comm,
      mul_inv_cancel := fun {a} ha ↦ exists_mul_eq_of_isUnit_stpLeftMul b hJ ha 1 }⟩
  have hz : b.equivFun.symm v ≠ 0 := fun h0 ↦ hv (by rw [← coe_repr_equivFun_symm b v, h0]; simp)
  obtain ⟨w, hzw⟩ := hF.mul_inv_cancel hz
  exact isUnit_stpLeftMul_of_cancel b fun j ↦ by rw [← mul_assoc, hzw, one_mul]

/-- General STP field criterion over `K`: a nontrivial finite-basis `K`-algebra `A` admits a field
structure iff `algProductMatrix b` satisfies STP commutativity, associativity, and joint
nonsingularity. -/
theorem exists_field_structure_iff_algProductMatrix {A : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [Nontrivial A]
    (b : Module.Basis (Fin k) K A) :
    (∃ e : A, e ≠ 0 ∧ (∀ x : A, e * x = x ∧ x * e = x) ∧ (∀ x y : A, x * y = y * x) ∧
      (∀ x y z : A, (x * y) * z = x * (y * z)) ∧
      ∀ x : A, x ≠ 0 → ∃ y : A, x * y = e ∧ y * x = e) ↔
      (algProductMatrix b * (1 - stpSwapMatrixSq k k K) = 0 ∧
        reindex (finCongr (semiTensor_sq_row_eq k)) (finCongr (semiTensor_sq_col_eq k))
          (semiTensor (algProductMatrix b) (algProductMatrix b)) =
          algProductMatrix b *
            kroneckerReindex (1 : Matrix (Fin k) (Fin k) K) (algProductMatrix b) ∧
        IsJointlyNonsingular (algProductMatrix b)) := by
  rw [← mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq,
    ← mul_assoc_iff_semiTensor_algProductMatrix,
    isJointlyNonsingular_iff_forall_isUnit_stpLeftMul]
  refine ⟨fun ⟨_, _, hid, hcomm, hassoc, hinv⟩ ↦ ⟨hcomm, hassoc, fun v hv ↦ ?_⟩,
    fun ⟨hcomm, hassoc, hJ⟩ ↦ ?_⟩
  · have hx : b.equivFun.symm v ≠ 0 := fun h0 ↦ hv (by rw [← coe_repr_equivFun_symm b v, h0]; simp)
    obtain ⟨y, hxy, _⟩ := hinv _ hx
    exact isUnit_stpLeftMul_of_cancel b fun j ↦ by rw [← hassoc, hxy, (hid (b j)).1]
  · have hinj : ∀ a u : A, a ≠ 0 → a * u = 0 → u = 0 := fun a u ha hau ↦ by
      have hav : ⇑(b.repr a) ≠ 0 := fun h0 ↦ ha (eq_of_coe_repr_eq b (by rw [h0, map_zero]; rfl))
      apply eq_of_coe_repr_eq b
      have h0 : stpLeftMul (algProductMatrix b) (b.repr a) *ᵥ b.repr u = 0 := by
        rw [← repr_mul_eq_stpLeftMul_mulVec, hau, map_zero]; rfl
      simpa only [map_zero, Finsupp.coe_zero] using mulVec_eq_zero_of_isUnit (hJ _ hav) h0
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨e, hae⟩ := exists_mul_eq_of_isUnit_stpLeftMul b hJ ha a
    have hid_l : ∀ x : A, e * x = x := fun x ↦ sub_eq_zero.mp <|
      hinj a (e * x - x) ha (by rw [mul_sub, ← hassoc, hae, sub_self])
    refine ⟨e, fun h0 ↦ ha (by rw [← hae, h0, mul_zero]),
      fun x ↦ ⟨hid_l x, (hcomm x e).trans (hid_l x)⟩, hcomm, hassoc, fun x hx ↦ ?_⟩
    obtain ⟨y, hxy⟩ := exists_mul_eq_of_isUnit_stpLeftMul b hJ hx e
    exact ⟨y, hxy, (hcomm y x).trans hxy⟩
end FieldCriteria

/-! ### 6. Concrete positive and hypothesis-sharpness witnesses -/

section Witnesses
/-- The STP product matrix of `QuadraticAlgebra ℚ (-1) 0` (`ℚ[i]`) in `{1, ω}` satisfies
`IsCommAssocUnitalProductMatrix`. -/
private theorem isCommAssocUnitalProductMatrix_gaussianRat :
    IsCommAssocUnitalProductMatrix (algProductMatrix (QuadraticAlgebra.basis (-1 : ℚ) 0)) :=
  ⟨(left_id_iff_stpBlockCol_eq_one _ _).mp fun x ↦ by
     rw [QuadraticAlgebra.basis_apply_zero, one_mul],
   (right_id_iff_stpBlockCol_col_eq_single _ _).mp fun x ↦ by
     rw [QuadraticAlgebra.basis_apply_zero, mul_one],
   (mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq _).mp mul_comm,
   (mul_assoc_iff_semiTensor_algProductMatrix _).mp mul_assoc⟩

/-- Positive field witness: `QuadraticAlgebra ℚ (-1) 0` (`ℚ[i]`) satisfies all three STP field
conditions, has characteristic polynomial `x₀² + x₁²`, and is a field. -/
private theorem quadraticAlgebra_gaussianRat_witness :
    let b := QuadraticAlgebra.basis (-1 : ℚ) 0; let P := algProductMatrix b
    P * (1 - stpSwapMatrixSq 2 2 ℚ) = 0 ∧
      reindex (finCongr (semiTensor_sq_row_eq 2)) (finCongr (semiTensor_sq_col_eq 2))
        (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℚ) P ∧
      (∀ x : Fin 2 → ℚ, MvPolynomial.eval x (stpCharMvPoly P) = x 0 ^ 2 + x 1 ^ 2) ∧
      IsJointlyNonsingular P ∧ IsField (QuadraticAlgebra ℚ (-1) 0) ∧
      IsField (CommProductMatrixAlg P isCommAssocUnitalProductMatrix_gaussianRat) := by
  intro b P
  have hchar : ∀ x : Fin 2 → ℚ, MvPolynomial.eval x (stpCharMvPoly P) = x 0 ^ 2 + x 1 ^ 2 := by
    intro x; let z : QuadraticAlgebra ℚ (-1) 0 := ⟨x 0, x 1⟩
    have hz : ⇑(b.repr z) = x := by ext i; fin_cases i <;> simp [b, z]
    have hdet : (stpLeftMul P (b.repr z)).det = z.re ^ 2 + z.im ^ 2 := by
      rw [det_stpLeftMul_algProductMatrix_eq_norm, Algebra.norm_quadraticAlgebra_apply,
        QuadraticAlgebra.norm_def]; ring
    rw [eval_stpCharMvPoly, ← hz]; exact hdet
  have hJ : IsJointlyNonsingular P := by
    rw [isJointlyNonsingular_iff_forall_eval_stpCharMvPoly_ne_zero]
    intro x hx h0; rw [hchar x] at h0
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hF_comm : IsField (CommProductMatrixAlg P isCommAssocUnitalProductMatrix_gaussianRat) := by
    rwa [isField_iff_isJointlyNonsingular_algProductMatrix
      (commProductMatrixStdBasis P isCommAssocUnitalProductMatrix_gaussianRat),
      algProductMatrix_commProductMatrixStdBasis]
  exact ⟨isCommAssocUnitalProductMatrix_gaussianRat.2.2.1,
    isCommAssocUnitalProductMatrix_gaussianRat.2.2.2, hchar, hJ,
    (isField_iff_isJointlyNonsingular_algProductMatrix b).mpr hJ, hF_comm⟩

/-- Sharpness witness 1: `DualNumber ℚ` satisfies STP commutativity and STP associativity on
`TauCeti.dualNumberBasis ℚ`, yet fails `IsJointlyNonsingular` at `![0, 1]`. -/
private theorem dualNumber_rat_not_jointlyNonsingular :
    let b := TauCeti.dualNumberBasis ℚ; let P := algProductMatrix b
    P * (1 - stpSwapMatrixSq 2 2 ℚ) = 0 ∧
      reindex (finCongr (semiTensor_sq_row_eq 2)) (finCongr (semiTensor_sq_col_eq 2))
        (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℚ) P ∧
      ![(0 : ℚ), 1] ≠ 0 ∧ (stpLeftMul P ![(0 : ℚ), 1]).det = 0 ∧ ¬IsJointlyNonsingular P := by
  intro b P; have hc_ne : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
  have heps : ⇑(b.repr (DualNumber.eps : DualNumber ℚ)) = ![(0 : ℚ), 1] := by
    ext i; fin_cases i <;> simp [b]
  have hdet : (stpLeftMul P ![(0 : ℚ), 1]).det = 0 := by
    have hrow : ∀ j : Fin 2, stpLeftMul P ![(0 : ℚ), 1] 0 j = 0 := fun j ↦ by
      rw [← heps, stpLeftMul_algProductMatrix_eq_toMatrix, LinearMap.toMatrix_apply,
        LinearMap.mulLeft_apply]; simp [b]
    rw [det_fin_two, hrow 0, hrow 1, zero_mul, zero_mul, sub_self]
  exact ⟨(mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq b).mp mul_comm,
    (mul_assoc_iff_semiTensor_algProductMatrix b).mp mul_assoc, hc_ne, hdet,
    fun hJ ↦ hc_ne (hJ ![(0 : ℚ), 1] hdet)⟩

/-- Sharpness witness 2: `Quaternion ℚ` satisfies STP associativity and `IsJointlyNonsingular`,
yet fails STP commutativity `P * (1 - stpSwapMatrixSq 4 4 ℚ) = 0`. -/
private theorem quaternion_rat_sharpness_witness :
    let b := QuaternionAlgebra.basisOneIJK (-1 : ℚ) 0 (-1); let P := algProductMatrix b
    reindex (finCongr (semiTensor_sq_row_eq 4)) (finCongr (semiTensor_sq_col_eq 4))
      (semiTensor P P) = P * kroneckerReindex (1 : Matrix (Fin 4) (Fin 4) ℚ) P ∧
      IsJointlyNonsingular P ∧ P * (1 - stpSwapMatrixSq 4 4 ℚ) ≠ 0 := by
  intro b P; refine ⟨(mul_assoc_iff_semiTensor_algProductMatrix b).mp mul_assoc, ?_, ?_⟩
  · rw [isJointlyNonsingular_iff]; intro c hdet; by_contra hc
    let q : Quaternion ℚ := b.equivFun.symm c
    have hq_repr : ⇑(b.repr q) = c := coe_repr_equivFun_symm b c
    have hq : q ≠ 0 := fun h0 ↦ hc (by rw [← hq_repr, h0, map_zero]; rfl)
    rw [← hq_repr, det_stpLeftMul_algProductMatrix_eq_norm] at hdet
    exact ((isUnit_iff_ne_zero.mpr hq).map (Algebra.norm ℚ)).ne_zero hdet
  · intro hcomm
    have hc := (mul_comm_iff_algProductMatrix_sub_stpSwapMatrixSq b).mpr hcomm
      ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
    have hk := congrArg QuaternionAlgebra.imK hc; norm_num at hk
end Witnesses

end PaperLib.ProductMatrix
