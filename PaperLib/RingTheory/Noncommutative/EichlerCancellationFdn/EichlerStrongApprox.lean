module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Quaternion.NormForm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

public section

namespace PaperLib.RingTheory.Noncommutative.StrongApproximation

open scoped TensorProduct Matrix MatrixGroups Quaternion

/-!
# Reduced Norms, Eichler Condition, and Strong Approximation in Semisimple Algebras

This module develops foundational results on finite-dimensional central simple algebras,
reduced norms, the Eichler condition for quaternion algebras over number fields, and
Eichler's strong approximation theorem for special linear groups over Dedekind domains.
-/

/-! ### Section 1: Central Simple Algebras and Reduced Norms -/

/-- A `K`-algebra `A` is a finite-dimensional central simple algebra over `K` if `A` is a
simple ring, finite-dimensional as a `K`-vector space, and its center equals the image of `K`. -/
@[expose] def IsCentralSimple (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  IsSimpleRing A ∧ Module.Finite K A ∧ Subalgebra.center K A = ⊥

private lemma center_matrix_eq_bot (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    Subalgebra.center K (Matrix (Fin n) (Fin n) K) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro M hM
  rw [Algebra.mem_bot]
  refine ⟨M 0 0, ?_⟩
  ext i j
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have h := congr_fun (congr_fun (Subalgebra.mem_center_iff.mp hM (Matrix.single 0 i 1)) 0) i
    simpa [Matrix.mul_apply, Matrix.single_apply] using h.symm
  · have h := congr_fun (congr_fun (Subalgebra.mem_center_iff.mp hM (Matrix.single i i 1)) i) j
    simpa [Matrix.mul_apply, Matrix.single_apply, hij] using h.symm

/-- The matrix algebra `M_n(K)` (`n ≥ 1`) is a finite-dimensional central simple algebra
over `K`. -/
theorem isCentralSimple_matrix (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    IsCentralSimple K (Matrix (Fin n) (Fin n) K) := by
  refine ⟨inferInstance, inferInstance, center_matrix_eq_bot K n⟩

private lemma center_quaternionAlgebra_eq_bot (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (_hb : b ≠ 0) :
    Subalgebra.center K ℍ[K, a, b] = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rw [Subalgebra.mem_center_iff] at hq
  have hi := hq ⟨0, 1, 0, 0⟩
  have hj := hq ⟨0, 0, 1, 0⟩
  have hi_k : q.imJ = -q.imJ := by
    have h := congr_arg QuaternionAlgebra.imK hi
    simpa using h
  have hj_k : -q.imI = q.imI := by
    have h := congr_arg QuaternionAlgebra.imK hj
    simpa using h
  have hi_j : a * q.imK = -(a * q.imK) := by
    have h := congr_arg QuaternionAlgebra.imJ hi
    simpa using h
  have himI : q.imI = 0 := by
    have h : (2 : K) * q.imI = 0 := by linear_combination -hj_k
    exact (mul_eq_zero.mp h).resolve_left h2
  have himJ : q.imJ = 0 := by
    have h : (2 : K) * q.imJ = 0 := by linear_combination hi_k
    exact (mul_eq_zero.mp h).resolve_left h2
  have himK : q.imK = 0 := by
    have h : (2 : K) * a * q.imK = 0 := by linear_combination hi_j
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 ha)
  rw [Algebra.mem_bot]
  refine ⟨q.re, ?_⟩
  ext <;> simp [himI, himJ, himK]

private lemma isSimpleRing_quaternionAlgebra (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSimpleRing ℍ[K, a, b] := by
  have hbot_ne_top : (⊥ : TwoSidedIdeal ℍ[K, a, b]) ≠ ⊤ := by
    intro h
    have h1 : (1 : ℍ[K, a, b]) ∈ (⊥ : TwoSidedIdeal ℍ[K, a, b]) := by simp [h]
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero (congrArg QuaternionAlgebra.re h1)
  refine { simple := { toNontrivial := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩, eq_bot_or_eq_top := fun I => ?_ } }
  rw [or_iff_not_imp_left]
  intro hbot
  have hml : ∀ (x y : ℍ[K, a, b]), y ∈ I → x * y ∈ I := fun x y hy => I.mul_mem_left x y hy
  have hmr : ∀ (x y : ℍ[K, a, b]), x ∈ I → x * y ∈ I := fun x y hx => I.mul_mem_right x y hx
  have hq : ∃ q ∈ I, q ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (le_antisymm (fun x hx => by simp [h x hx]) bot_le)
  obtain ⟨q, hqI, hq0⟩ := hq
  let i : ℍ[K, a, b] := ⟨0, 1, 0, 0⟩
  let j : ℍ[K, a, b] := ⟨0, 0, 1, 0⟩
  let k : ℍ[K, a, b] := ⟨0, 0, 0, 1⟩
  have hq' : ∃ q' ∈ I, q'.re ≠ 0 := by
    by_cases hre : q.re ≠ 0
    · exact ⟨q, hqI, hre⟩
    by_cases himI : q.imI ≠ 0
    · refine ⟨i * q, hml i q hqI, ?_⟩
      simp [i, ha, himI]
    by_cases himJ : q.imJ ≠ 0
    · refine ⟨j * q, hml j q hqI, ?_⟩
      simp [j, hb, himJ]
    by_cases himK : q.imK ≠ 0
    · refine ⟨k * q, hml k q hqI, ?_⟩
      simp [k, ha, hb, himK]
    exfalso
    push Not at hre himI himJ himK
    exact hq0 (by ext <;> simp [hre, himI, himJ, himK])
  obtain ⟨q', hq'I, hq're⟩ := hq'
  let r : ℍ[K, a, b] :=
    ⟨a * b, 0, 0, 0⟩ * q' + ⟨b, 0, 0, 0⟩ * (i * q' * i) +
    ⟨a, 0, 0, 0⟩ * (j * q' * j) - k * q' * k
  have hrI : r ∈ I :=
    I.sub_mem
      (I.add_mem
        (I.add_mem
          (hml _ _ hq'I)
          (hml _ _ (hmr _ _ (hml _ _ hq'I))))
        (hml _ _ (hmr _ _ (hml _ _ hq'I))))
      (hmr _ _ (hml _ _ hq'I))
  let c : K := 4 * a * b * q'.re
  have hr_eq : r = ⟨c, 0, 0, 0⟩ := by
    ext <;> simp [r, i, j, k, c] <;> ring
  have hc : c ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 ha) hb) hq're
  have h1I : (1 : ℍ[K, a, b]) ∈ I := by
    have h1eq : (1 : ℍ[K, a, b]) = ⟨c⁻¹, 0, 0, 0⟩ * r := by
      rw [hr_eq]
      ext <;> simp [hc]
    rw [h1eq]
    exact hml _ _ hrI
  exact top_unique (fun x _ => by simpa using hml x 1 h1I)

/-- A quaternion algebra `ℍ[K, a, b]` over a field `K` of characteristic not `2` with
`a ≠ 0` and `b ≠ 0` is a finite-dimensional central simple algebra over `K`. -/
theorem isCentralSimple_quaternionAlgebra (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCentralSimple K ℍ[K, a, b] := by
  refine ⟨isSimpleRing_quaternionAlgebra K h2 a b ha hb, ?_,
    center_quaternionAlgebra_eq_bot K h2 a b ha hb⟩
  exact Module.Finite.of_basis (QuaternionAlgebra.basisOneIJK a 0 b)

/-- The quaternion reduced norm `Nrd(r + xi + yj + zk) = r² - a x² - b y² + a b z²` on a
quaternion algebra `ℍ[R, a, b]` over a commutative ring `R`, defined via
`QuaternionAlgebra.normForm a 0 b`. -/
@[expose] def quaternionNormSq {R : Type*} [CommRing R] (a b : R) : ℍ[R,a,b] →*₀ R where
  toFun := QuaternionAlgebra.normForm a 0 b
  map_zero' := map_zero _
  map_one' := by simp [QuaternionAlgebra.normForm_apply_coordinates]
  map_mul' := QuaternionAlgebra.normForm_mul a 0 b

/-- Definitional equality relating `quaternionNormSq` to `QuaternionAlgebra.normForm`. -/
theorem quaternionNormSq_eq_normForm {R : Type*} [CommRing R] (a b : R)
    (q : ℍ[R,a,b]) :
    quaternionNormSq a b q = QuaternionAlgebra.normForm a 0 b q := rfl

/-- Explicit coordinate formula for `quaternionNormSq`. -/
theorem quaternionNormSq_apply {R : Type*} [CommRing R] (a b : R) (q : ℍ[R,a,b]) :
    quaternionNormSq a b q =
      q.re * q.re - a * q.imI * q.imI - b * q.imJ * q.imJ + a * b * q.imK * q.imK := by
  change QuaternionAlgebra.normForm a 0 b q = _
  simp [QuaternionAlgebra.normForm_apply_coordinates]
  ring

/-- Quaternion conjugation preserves `quaternionNormSq`. -/
@[simp] theorem quaternionNormSq_star {R : Type*} [CommRing R] (a b : R) (q : ℍ[R,a,b]) :
    quaternionNormSq a b (star q) = quaternionNormSq a b q :=
  QuaternionAlgebra.normForm_star a 0 b q

/-- The quaternion reduced norm of a scalar `r ∈ R` is `r ^ 2`. -/
@[simp] theorem quaternionNormSq_coe {R : Type*} [CommRing R] (a b r : R) :
    quaternionNormSq a b (r : ℍ[R,a,b]) = r ^ 2 := by
  rw [quaternionNormSq_apply]
  simp [sq]

/-- The reduced norm of an algebra `A` over `K` with respect to a splitting isomorphism
`e : (L ⊗[K] A) ≃ₐ[L] M_n(L)` (`n ≥ 1`), defined by `x ↦ det (e (1 ⊗ₜ x))`. -/
@[expose] def reducedNorm {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] {n : ℕ} [NeZero n]
    (e : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) : A →*₀ L where
  toFun x := (e (1 ⊗ₜ[K] x)).det
  map_zero' := by
    rw [TensorProduct.tmul_zero, map_zero]
    exact Matrix.det_zero
  map_one' := by
    rw [← Algebra.TensorProduct.one_def, map_one, Matrix.det_one]
  map_mul' x y := by
    simp only [← Matrix.det_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Explicit evaluation formula for `reducedNorm`. -/
theorem reducedNorm_apply {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] {n : ℕ} [NeZero n]
    (e : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) (x : A) :
    reducedNorm e x = (e (1 ⊗ₜ[K] x)).det := rfl

/-- The reduced norm of a scalar `c ∈ K` is `(algebraMap K L c) ^ n`. -/
theorem reducedNorm_algebraMap {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] {n : ℕ} [NeZero n]
    (e : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) (c : K) :
    reducedNorm e (algebraMap K A c) = (algebraMap K L c) ^ n := by
  change (e (1 ⊗ₜ[K] algebraMap K A c)).det = (algebraMap K L c) ^ n
  have h : (1 : L) ⊗ₜ[K] algebraMap K A c = (algebraMap K L c) • (1 : L ⊗[K] A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, map_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- Conjugating a splitting isomorphism by an invertible matrix `U ∈ GL_n(L)` leaves the
reduced norm unchanged. -/
theorem reducedNorm_conj_invariant {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] {n : ℕ} [NeZero n]
    (e e' : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (U : GL (Fin n) L)
    (hconj : ∀ y, e' y = (U : Matrix (Fin n) (Fin n) L) * e y * (↑U⁻¹ : Matrix (Fin n) (Fin n) L))
    (x : A) :
    reducedNorm e' x = reducedNorm e x := by
  simp only [reducedNorm, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hconj]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul]

/-- The regular algebra norm on `M_n(K)` equals the `n`-th power of the determinant. -/
theorem algebraNorm_matrix (K : Type*) [Field K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    Algebra.norm K M = M.det ^ n := by
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun f i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b : Module.Basis (Fin n × Fin n) K (Matrix (Fin n) (Fin n) K) :=
    Module.Basis.ofEquivFun e
  have hrepr : ∀ A i j, b.repr A (i, j) = A i j := fun A i j => by
    simp [b, e]
    rfl
  have hb : ∀ k l x j, b (k, l) x j = if k = x ∧ l = j then 1 else 0 := by
    intro k l x j
    rw [← hrepr (b (k, l)) x j, b.repr_self]
    simp [Finsupp.single_apply, Prod.mk.injEq]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix b b (Algebra.lmul K (Matrix (Fin n) (Fin n) K) M) =
      Matrix.blockDiagonal (fun _ : Fin n => M) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply]
    change b.repr (M * b (k, l)) (i, j) = Matrix.blockDiagonal (fun _ : Fin n => M) (i, j) (k, l)
    rw [hrepr, Matrix.mul_apply, Matrix.blockDiagonal_apply]
    by_cases hjl : j = l
    · subst hjl
      simp [hb]
    · simp [hb, hjl, Ne.symm hjl]
  rw [h, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The regular algebra norm on a quaternion algebra `ℍ[K, a, b]` equals the square of
its quaternion reduced norm. -/
theorem algebraNorm_quaternionAlgebra (K : Type*) [Field K] (a b : K) (q : ℍ[K,a,b]) :
    Algebra.norm K q = (quaternionNormSq a b q) ^ 2 := by
  let e : ℍ[K,a,b] ≃ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![x.re, x.imI, x.imJ, x.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by cases x; rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  let B : Module.Basis (Fin 4) K ℍ[K,a,b] := Module.Basis.ofEquivFun e
  let M : Matrix (Fin 4) (Fin 4) K :=
    !![q.re,  a * q.imI,  b * q.imJ, -a * b * q.imK;
       q.imI, q.re,       b * q.imK, -b * q.imJ;
       q.imJ, -a * q.imK, q.re,       a * q.imI;
       q.imK, -q.imJ,     q.imI,      q.re]
  have hM : LinearMap.toMatrix B B (Algebra.lmul K ℍ[K,a,b] q) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, B, e, LinearMap.toMatrix_apply]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix B, hM, Matrix.det_succ_row_zero]
  rw [quaternionNormSq_apply]
  simp [M, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- For any algebra `A` over `K` split by `e : (L ⊗[K] A) ≃ₐ[L] M_n(L)`, the `n`-th power of
the reduced norm equals the image of the regular algebra norm in `L`. -/
theorem reducedNorm_pow_eq_algebraNorm {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] [Module.Finite K A] {n : ℕ} [NeZero n]
    (e : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) (x : A) :
    (reducedNorm e x) ^ n = algebraMap K L (Algebra.norm K x) := by
  change (e (1 ⊗ₜ[K] x)).det ^ n = algebraMap K L (Algebra.norm K x)
  rw [← algebraNorm_matrix L n (e (1 ⊗ₜ[K] x))]
  simp only [Algebra.norm_apply]
  have h1 : Algebra.lmul L (Matrix (Fin n) (Fin n) L) (e (1 ⊗ₜ[K] x)) =
      e.toLinearEquiv.conj (Algebra.lmul L (L ⊗[K] A) (1 ⊗ₜ[K] x)) := by
    ext M
    simp [LinearEquiv.conj_apply]
  have h2 : Algebra.lmul L (L ⊗[K] A) (1 ⊗ₜ[K] x) = (Algebra.lmul K A x).baseChange L := by
    apply LinearMap.restrictScalars_injective K
    apply TensorProduct.ext'
    intro l a
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h1, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, h2]
  let b := Module.finBasis K A
  rw [← LinearMap.det_toMatrix (b.baseChange L), ← LinearMap.det_toMatrix b,
    RingHom.map_det]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

/-- An element of a finite-dimensional `K`-algebra split over `L` is a unit if and only if
its reduced norm is nonzero. -/
theorem reducedNorm_ne_zero_iff_isUnit {K L A : Type*} [Field K] [Field L] [Ring A]
    [Algebra K L] [Algebra K A] [Module.Finite K A] {n : ℕ} [NeZero n]
    (e : (L ⊗[K] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) (x : A) :
    reducedNorm e x ≠ 0 ↔ IsUnit x := by
  constructor
  · intro h
    have hpow : (reducedNorm e x) ^ n ≠ 0 := pow_ne_zero n h
    rw [reducedNorm_pow_eq_algebraNorm] at hpow
    have hnorm : Algebra.norm K x ≠ 0 := fun h0 => hpow (by rw [h0, map_zero])
    rw [Algebra.norm_apply] at hnorm
    have hunit : IsUnit (Algebra.lmul K A x) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hnorm)
    obtain ⟨u, hu⟩ := hunit
    set y : A := u.inv 1
    have hxy : x * y = 1 := by
      change Algebra.lmul K A x y = 1
      rw [← hu]
      change (u.val * u.inv) 1 = 1
      simp
    have hyx : y * x = 1 := by
      have h1 : u.val (y * x) = u.val 1 := by
        rw [hu]
        change x * (y * x) = x * 1
        rw [← mul_assoc, hxy, one_mul, mul_one]
      have h2 : (u.inv * u.val) (y * x) = (u.inv * u.val) 1 :=
        congrArg u.inv h1
      simpa using h2
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  · intro hx
    exact (hx.map (reducedNorm e)).ne_zero

/-! ### Section 2: Totally Definite Quaternion Algebras and the Eichler Condition -/

/-- A quaternion algebra `ℍ[K, a, b]` over a field `K` is definite (ramified) at an infinite
place `v` of `K` if `v` is real and both `a` and `b` are negative at `v`. -/
@[expose] def IsDefiniteAtPlace {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (a b : K) : Prop :=
  v.IsReal ∧ (v.embedding a).re < 0 ∧ (v.embedding b).re < 0

/-- A quaternion algebra `ℍ[K, a, b]` over a field `K` is totally definite if `K` is a number field
and `ℍ[K, a, b]` is definite at every infinite place of `K` (which in particular forces `K` to be
totally real and `a ≠ 0`, `b ≠ 0` since `NumberField.InfinitePlace K` is nonempty). -/
@[expose] def IsTotallyDefiniteQuaternion (K : Type*) [Field K] (a b : K) : Prop :=
  NumberField K ∧ ∀ v : NumberField.InfinitePlace K, IsDefiniteAtPlace v a b

/-- If `ℍ[K, a, b]` is totally definite over `K`, then `a ≠ 0`. -/
theorem IsTotallyDefiniteQuaternion.left_ne_zero {K : Type*} [Field K]
    {a b : K} (h : IsTotallyDefiniteQuaternion K a b) : a ≠ 0 := by
  have : NumberField K := h.1
  have ⟨v⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  intro ha
  have hneg := (h.2 v).2.1
  rw [ha, map_zero, Complex.zero_re] at hneg
  exact lt_irrefl 0 hneg

/-- If `ℍ[K, a, b]` is totally definite over `K`, then `b ≠ 0`. -/
theorem IsTotallyDefiniteQuaternion.right_ne_zero {K : Type*} [Field K]
    {a b : K} (h : IsTotallyDefiniteQuaternion K a b) : b ≠ 0 := by
  have : NumberField K := h.1
  have ⟨v⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  intro hb
  have hneg := (h.2 v).2.2
  rw [hb, map_zero, Complex.zero_re] at hneg
  exact lt_irrefl 0 hneg

/-- A quaternion algebra `ℍ[K, a, b]` satisfies the Eichler condition over `K` if `K` is a number
field, `a ≠ 0`, `b ≠ 0`, and `ℍ[K, a, b]` is not totally definite (i.e., there exists an infinite
place at which it splits). -/
@[expose] def QuaternionSatisfiesEichlerCondition (K : Type*) [Field K] (a b : K) : Prop :=
  NumberField K ∧ a ≠ 0 ∧ b ≠ 0 ∧ ¬ IsTotallyDefiniteQuaternion K a b

/-- Unfolding characterization of `QuaternionSatisfiesEichlerCondition`. -/
theorem quaternionSatisfiesEichlerCondition_iff {K : Type*} [Field K] (a b : K) :
    QuaternionSatisfiesEichlerCondition K a b ↔
      NumberField K ∧ a ≠ 0 ∧ b ≠ 0 ∧ ¬ IsTotallyDefiniteQuaternion K a b := Iff.rfl

/-- If a number field `K` admits a complex (non-real) infinite place, every non-degenerate
quaternion algebra `ℍ[K, a, b]` (`a ≠ 0`, `b ≠ 0`) over `K` satisfies the Eichler condition. -/
theorem quaternionSatisfiesEichlerCondition_of_not_isReal {K : Type*} [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K) (hv : ¬ v.IsReal) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    QuaternionSatisfiesEichlerCondition K a b :=
  ⟨inferInstance, ha, hb, fun htot => hv (htot.2 v).1⟩

/-- At a definite infinite place `v` of `ℍ[K, a, b]`, the reduced norm of any nonzero
quaternion has strictly positive image at `v`. -/
theorem normSq_re_pos_of_isDefiniteAtPlace {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (a b : K) (hv : IsDefiniteAtPlace v a b)
    (q : ℍ[K,a,b]) (hq : q ≠ 0) :
    0 < (v.embedding (quaternionNormSq a b q)).re := by
  rcases hv with ⟨hreal, ha, hb⟩
  have him : ∀ x : K, (v.embedding x).im = 0 := fun x =>
    Complex.conj_eq_iff_im.mp (RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.mp hreal) x)
  have hmul : ∀ x y : K,
      (v.embedding (x * y)).re = (v.embedding x).re * (v.embedding y).re := by
    intro x y
    rw [map_mul, Complex.mul_re, him x, him y]
    ring
  have hre_ne : ∀ c : K, c ≠ 0 → (v.embedding c).re ≠ 0 := by
    intro c hc hre
    apply hc
    exact v.embedding.injective (by apply Complex.ext <;> simp [hre, him c])
  rw [quaternionNormSq_apply]
  simp only [map_add, map_sub, Complex.add_re, Complex.sub_re, hmul]
  set ra := (v.embedding a).re
  set rb := (v.embedding b).re
  set r := (v.embedding q.re).re
  set x := (v.embedding q.imI).re
  set y := (v.embedding q.imJ).re
  set z := (v.embedding q.imK).re
  have h1 : 0 ≤ r * r := mul_self_nonneg r
  have h2 : 0 ≤ -ra * (x * x) := mul_nonneg (by linarith) (mul_self_nonneg x)
  have h3 : 0 ≤ -rb * (y * y) := mul_nonneg (by linarith) (mul_self_nonneg y)
  have h4 : 0 ≤ ra * rb * (z * z) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le) (mul_self_nonneg z)
  have hneq : q.re ≠ 0 ∨ q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext <;> simp [h]
  rcases hneq with hr | hx | hy | hz
  · have : 0 < r * r := mul_self_pos.mpr (hre_ne _ hr)
    linarith
  · have : 0 < -ra * (x * x) := mul_pos (by linarith) (mul_self_pos.mpr (hre_ne _ hx))
    linarith
  · have : 0 < -rb * (y * y) := mul_pos (by linarith) (mul_self_pos.mpr (hre_ne _ hy))
    linarith
  · have : 0 < ra * rb * (z * z) :=
      mul_pos (mul_pos_of_neg_of_neg ha hb) (mul_self_pos.mpr (hre_ne _ hz))
    linarith

/-- Every nonzero element of a totally definite quaternion algebra over a number field is
invertible (so the algebra is a division ring). -/
theorem isUnit_of_ne_zero_of_totallyDefinite {K : Type*} [Field K]
    (a b : K) (h : IsTotallyDefiniteQuaternion K a b) (q : ℍ[K,a,b]) (hq : q ≠ 0) :
    IsUnit q := by
  have : NumberField K := h.1
  have ⟨v⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  have hpos := normSq_re_pos_of_isDefiniteAtPlace v a b (h.2 v) q hq
  have hn : quaternionNormSq a b q ≠ 0 := by
    intro h0
    rw [h0, map_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have h1 : q * star q = algebraMap K ℍ[K,a,b] (quaternionNormSq a b q) := by
    ext <;> simp [quaternionNormSq_apply] <;> ring
  have h2 : star q * q = algebraMap K ℍ[K,a,b] (quaternionNormSq a b q) := by
    ext <;> simp [quaternionNormSq_apply] <;> ring
  refine ⟨⟨q, (quaternionNormSq a b q)⁻¹ • star q, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, h1, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  · rw [smul_mul_assoc, h2, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]

/-- At a definite infinite place `v`, any norm-1 element of `ℍ[K, a, b]` has real part
bounded in absolute value by `1`. -/
theorem norm_re_le_one_of_normSq_eq_one_of_isDefiniteAtPlace {K : Type*} [Field K]
    (v : NumberField.InfinitePlace K) (a b : K) (hv : IsDefiniteAtPlace v a b)
    (q : ℍ[K,a,b]) (hq : quaternionNormSq a b q = 1) :
    |(v.embedding q.re).re| ≤ 1 := by
  have hreal : NumberField.ComplexEmbedding.IsReal v.embedding :=
    NumberField.InfinitePlace.isReal_iff.mp hv.1
  have him : ∀ x : K, (v.embedding x).im = 0 := fun x =>
    Complex.conj_eq_iff_im.mp (RingHom.congr_fun hreal x)
  have hmul : ∀ x y : K, (v.embedding (x * y)).re = (v.embedding x).re * (v.embedding y).re := by
    intro x y
    rw [map_mul, Complex.mul_re, him x, him y]
    ring
  have h1 : (v.embedding (quaternionNormSq a b q)).re = 1 := by
    rw [hq, map_one, Complex.one_re]
  rw [quaternionNormSq_apply] at h1
  simp only [map_add, map_sub, Complex.add_re, Complex.sub_re, hmul] at h1
  have hI : 0 ≤ -(v.embedding a).re * ((v.embedding q.imI).re * (v.embedding q.imI).re) :=
    mul_nonneg (by linarith [hv.2.1]) (mul_self_nonneg _)
  have hJ : 0 ≤ -(v.embedding b).re * ((v.embedding q.imJ).re * (v.embedding q.imJ).re) :=
    mul_nonneg (by linarith [hv.2.2]) (mul_self_nonneg _)
  have hK : 0 ≤ (v.embedding a).re * (v.embedding b).re *
      ((v.embedding q.imK).re * (v.embedding q.imK).re) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hv.2.1.le hv.2.2.le) (mul_self_nonneg _)
  have hsq : (v.embedding q.re).re ^ 2 ≤ 1 := by
    nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

-- Non-vacuity witness: Hamilton's rational quaternions `ℍ[ℚ, -1, -1]` are totally definite.
example : IsTotallyDefiniteQuaternion ℚ (-1) (-1) := by
  refine ⟨inferInstance, fun v => ?_⟩
  refine ⟨NumberField.InfinitePlace.isReal_iff.mpr (Subsingleton.elim _ _), ?_, ?_⟩
  · simp
  · simp

-- Non-vacuity witness: `ℍ[ℚ, 1, -1]` satisfies the quaternion Eichler condition.
example : QuaternionSatisfiesEichlerCondition ℚ 1 (-1) := by
  refine ⟨inferInstance, one_ne_zero, by norm_num, fun h => ?_⟩
  have ⟨v⟩ : Nonempty (NumberField.InfinitePlace ℚ) := inferInstance
  have hlt := (h.2 v).2.1
  simp at hlt
  linarith

/-! ### Section 3: Elementary Matrices and Strong Approximation for `SL_n` -/

/-- The elementary transvection `I + c E_{ij}` as an element of `SL(n, R)` for `i ≠ j`. -/
@[expose] def transvectionSL {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    Matrix.SpecialLinearGroup (Fin n) R :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩

/-- Entrywise coercion of `transvectionSL i j hij c` equals `Matrix.transvection i j c`. -/
@[simp] theorem transvectionSL_coe {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    (transvectionSL i j hij c : Matrix (Fin n) (Fin n) R) = Matrix.transvection i j c := rfl

/-- The elementary transvection with parameter `0` is the identity matrix. -/
@[simp] theorem transvectionSL_zero {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) :
    transvectionSL i j hij (0 : R) = 1 := by
  ext a b
  simp [Matrix.transvection]

/-- The elementary subgroup `E_n(R) ≤ SL(n, R)` generated by all elementary transvections. -/
@[expose] def elementarySubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  Subgroup.closure { g | ∃ (i j : Fin n) (hij : i ≠ j) (c : R), g = transvectionSL i j hij c }

/-- Every elementary transvection belongs to `elementarySubgroup n R`. -/
@[simp] theorem mem_elementarySubgroup_transvectionSL {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    transvectionSL i j hij c ∈ elementarySubgroup n R :=
  Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩

/-- A surjective ring homomorphism maps the elementary subgroup `E_n(R)` surjectively onto
`E_n(S)`. -/
theorem map_elementarySubgroup_eq_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (n : ℕ) (f : R →+* S) (hf : Function.Surjective f) :
    (elementarySubgroup n R).map (Matrix.SpecialLinearGroup.map f) = elementarySubgroup n S := by
  have hmap : ∀ (i j : Fin n) (hij : i ≠ j) (c : R),
      Matrix.SpecialLinearGroup.map f (transvectionSL i j hij c) =
        transvectionSL i j hij (f c) := by
    intro i j hij c
    ext a b
    change f (Matrix.transvection i j c a b) = Matrix.transvection i j (f c) a b
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      map_add]
    split_ifs <;> simp only [map_one, map_zero]
  rw [elementarySubgroup, elementarySubgroup, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, j, hij, c, rfl⟩, rfl⟩
    exact ⟨i, j, hij, f c, hmap i j hij c⟩
  · rintro ⟨i, j, hij, s, rfl⟩
    obtain ⟨c, rfl⟩ := hf s
    exact ⟨transvectionSL i j hij c, ⟨i, j, hij, c, rfl⟩, hmap i j hij c⟩

private lemma exists_elementary_mul_first_row_col {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin (n + 1)) R) :
    ∃ u ∈ elementarySubgroup (n + 1) R, ∃ v ∈ elementarySubgroup (n + 1) R,
      (u * g * v : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0 = 1 ∧
      (∀ i : Fin n, (u * g * v : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ 0 = 0) ∧
      (∀ j : Fin n, (u * g * v : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 j.succ = 0) := by
  cases n with
  | zero =>
    refine ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, ?_,
      fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    simpa [Matrix.det_fin_one] using g.prop
  | succ m =>
    have hmem_t : ∀ (i j : Fin (m + 2)) (hij : i ≠ j) (c : R),
        transvectionSL i j hij c ∈ elementarySubgroup (m + 2) R :=
      fun i j hij c => Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩
    have h_trans_mul : ∀ (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) (c : R)
        (r s : Fin (m + 2)),
        (Matrix.transvection i j c * M) r s = M r s + if r = i then c * M j s else 0 := by
      intro M i j c r s
      rw [Matrix.transvection, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
      congr 1
      by_cases hr : r = i
      · subst hr; simp [Matrix.single_apply]
      · simp [hr, Ne.symm hr]
    have h_mul_trans : ∀ (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) (c : R)
        (r s : Fin (m + 2)),
        (M * Matrix.transvection i j c) r s = M r s + if s = j then M r i * c else 0 := by
      intro M i j c r s
      rw [Matrix.transvection, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
      congr 1
      by_cases hs : s = j
      · subst hs; simp [Matrix.single_apply]
      · simp [hs, Ne.symm hs]
    -- Step 1: Column 0 of g contains a unit entry
    have h_unit_col : ∃ i : Fin (m + 2), IsUnit (g.1 i 0) := by
      by_contra h
      push Not at h
      let I := IsLocalRing.maximalIdeal R
      let π := Ideal.Quotient.mk I
      have hmem : ∀ i, g.1 i 0 ∈ I :=
        fun i => (IsLocalRing.mem_maximalIdeal _).mpr (h i)
      have hdet : π g.1.det = 0 := by
        rw [RingHom.map_det]
        exact Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by
          simpa [RingHom.mapMatrix_apply] using Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i))
      rw [g.prop, map_one] at hdet
      exact one_ne_zero hdet
    -- Step 2: Move a unit to position (0, 0)
    have h_pivot : ∃ u₁ ∈ elementarySubgroup (m + 2) R, IsUnit ((u₁ * g).1 0 0) := by
      by_cases h0 : IsUnit (g.1 0 0)
      · exact ⟨1, Subgroup.one_mem _, by simpa using h0⟩
      · obtain ⟨i, hi⟩ := h_unit_col
        have hi0 : i ≠ 0 := by
          rintro rfl
          exact h0 hi
        refine ⟨transvectionSL 0 i hi0.symm 1, hmem_t 0 i hi0.symm 1, ?_⟩
        have hval : (transvectionSL 0 i hi0.symm 1 * g).1 0 0 = g.1 0 0 + g.1 i 0 := by
          rw [Matrix.SpecialLinearGroup.coe_mul]
          change (Matrix.transvection (0 : Fin (m + 2)) i (1 : R) * g.1) 0 0 = _
          rw [h_trans_mul]
          simp
        rw [hval]
        by_contra hnot
        have h1 : g.1 0 0 ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal _).mpr h0
        have h2 : g.1 0 0 + g.1 i 0 ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnot
        have h3 : g.1 i 0 ∈ IsLocalRing.maximalIdeal R := by
          have := (IsLocalRing.maximalIdeal R).sub_mem h2 h1
          simpa using this
        exact ((IsLocalRing.mem_maximalIdeal _).mp h3) hi
    obtain ⟨u₁, hu₁, hu₁_unit⟩ := h_pivot
    obtain ⟨a_u, ha_u⟩ := hu₁_unit
    set g₁ : Matrix.SpecialLinearGroup (Fin (m + 2)) R := u₁ * g
    -- Step 3: Clear column 0 below (0, 0)
    have h_col_clear : ∀ s : Finset (Fin (m + 1)),
        ∃ u₂ ∈ elementarySubgroup (m + 2) R,
          (u₂ * g₁).1 0 0 = ↑a_u ∧
          ∀ i ∈ s, (u₂ * g₁).1 i.succ 0 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨1, Subgroup.one_mem _, by simpa [g₁] using ha_u.symm, fun i hi => by simp at hi⟩
      | @insert i s his ih =>
        obtain ⟨u₂, hu₂, h00, hcol⟩ := ih
        set M : Matrix (Fin (m + 2)) (Fin (m + 2)) R := (u₂ * g₁).1
        let t := transvectionSL i.succ 0 (Fin.succ_ne_zero i) (-(M i.succ 0 * (↑a_u⁻¹ : R)))
        have hM : (t * u₂ * g₁).1 =
            Matrix.transvection i.succ 0 (-(M i.succ 0 * (↑a_u⁻¹ : R))) * M := by
          rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul]; rfl
        refine ⟨t * u₂, Subgroup.mul_mem _ (hmem_t _ _ _ _) hu₂, ?_, ?_⟩
        · rw [hM, h_trans_mul, ite_eq_right (Fin.succ_ne_zero i).symm, add_zero]
          exact h00
        · intro j hj
          rw [hM, h_trans_mul]
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · rw [ite_eq_left rfl, h00]
            simp [mul_assoc]
          · have hne : j.succ ≠ i.succ := fun h => his (Fin.succ_injective _ h ▸ hjs)
            rw [ite_eq_right hne, add_zero]
            exact hcol j hjs
    obtain ⟨u₂, hu₂, h2_00, h2_col⟩ := h_col_clear Finset.univ
    set g₂ : Matrix.SpecialLinearGroup (Fin (m + 2)) R := u₂ * g₁
    -- Step 4: Clear row 0 to the right of (0, 0)
    have h_row_clear : ∀ s : Finset (Fin (m + 1)),
        ∃ v₁ ∈ elementarySubgroup (m + 2) R,
          (g₂ * v₁).1 0 0 = ↑a_u ∧
          (∀ i : Fin (m + 1), (g₂ * v₁).1 i.succ 0 = 0) ∧
          (∀ j ∈ s, (g₂ * v₁).1 0 j.succ = 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨1, Subgroup.one_mem _, by simpa [g₂] using h2_00,
          fun i => by simpa [g₂] using h2_col i (Finset.mem_univ i),
          fun j hj => by simp at hj⟩
      | @insert j s hjs ih =>
        obtain ⟨v₁, hv₁, h00, hcol, hrow⟩ := ih
        set M : Matrix (Fin (m + 2)) (Fin (m + 2)) R := (g₂ * v₁).1
        let t := transvectionSL 0 j.succ (Fin.succ_ne_zero j).symm (-((↑a_u⁻¹ : R) * M 0 j.succ))
        have hM : (g₂ * (v₁ * t)).1 =
            M * Matrix.transvection 0 j.succ (-((↑a_u⁻¹ : R) * M 0 j.succ)) := by
          rw [← mul_assoc, Matrix.SpecialLinearGroup.coe_mul]; rfl
        refine ⟨v₁ * t, Subgroup.mul_mem _ hv₁ (hmem_t _ _ _ _), ?_, ?_, ?_⟩
        · rw [hM, h_mul_trans, ite_eq_right (Fin.succ_ne_zero j).symm, add_zero]
          exact h00
        · intro i
          rw [hM, h_mul_trans, ite_eq_right (Fin.succ_ne_zero j).symm, add_zero]
          exact hcol i
        · intro k hk
          rw [hM, h_mul_trans]
          rcases Finset.mem_insert.mp hk with rfl | hks
          · rw [ite_eq_left rfl, h00]
            simp [← mul_assoc]
          · have hne : k.succ ≠ j.succ := fun h => hjs (Fin.succ_injective _ h ▸ hks)
            rw [ite_eq_right hne, add_zero]
            exact hrow k hks
    obtain ⟨v₁, hv₁, h3_00, h3_col, h3_row⟩ := h_row_clear Finset.univ
    set g₃ : Matrix.SpecialLinearGroup (Fin (m + 2)) R := g₂ * v₁
    -- Step 5: Scale (0, 0) from a_u to 1 via Whitehead's 6-transvection identity on indices 0, 1
    have h01 : (0 : Fin (m + 2)) ≠ (1 : Fin (m + 2)) := Fin.zero_ne_one
    have h10 : (1 : Fin (m + 2)) ≠ (0 : Fin (m + 2)) := h01.symm
    let w : Rˣ → Matrix.SpecialLinearGroup (Fin (m + 2)) R := fun t =>
      transvectionSL 0 1 h01 (t : R) * transvectionSL 1 0 h10 (-(↑t⁻¹ : R)) *
        transvectionSL 0 1 h01 (t : R)
    have hw_mem : ∀ t : Rˣ, w t ∈ elementarySubgroup (m + 2) R := fun t =>
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem_t _ _ _ _) (hmem_t _ _ _ _)) (hmem_t _ _ _ _)
    have hw_mul : ∀ (t : Rˣ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (r s : Fin (m + 2)),
        ((w t).1 * M) r s =
          if r = 0 then (t : R) * M 1 s
          else if r = 1 then -(↑t⁻¹ : R) * M 0 s
          else M r s := by
      intro t M r s
      have hw_eq : (w t).1 * M =
          Matrix.transvection 0 1 (t : R) *
            (Matrix.transvection 1 0 (-(↑t⁻¹ : R)) * (Matrix.transvection 0 1 (t : R) * M)) := by
        simp only [w, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]; rfl
      rw [hw_eq, h_trans_mul]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl, ite_eq_left rfl, h_trans_mul, ite_eq_right h01, add_zero,
            h_trans_mul, ite_eq_left rfl,
          h_trans_mul, ite_eq_left rfl, h_trans_mul, ite_eq_right h10, add_zero, h_trans_mul,
              ite_eq_left rfl]
        have hinv : (t : R) * (↑t⁻¹ : R) = 1 := Units.mul_inv t
        have : (t : R) * (-(↑t⁻¹ : R) * (M 0 s + (t : R) * M 1 s)) =
            -(M 0 s + (t : R) * M 1 s) := by
          calc (t : R) * (-(↑t⁻¹ : R) * (M 0 s + (t : R) * M 1 s))
              = -(((t : R) * ↑t⁻¹) * (M 0 s + (t : R) * M 1 s)) := by ring
            _ = -(M 0 s + (t : R) * M 1 s) := by rw [hinv, one_mul]
        linear_combination this
      · rw [ite_eq_right hr0, ite_eq_right hr0, add_zero, h_trans_mul]
        by_cases hr1 : r = 1
        · subst hr1
          rw [ite_eq_left rfl, ite_eq_left rfl, h_trans_mul, ite_eq_right h10, add_zero,
              h_trans_mul, ite_eq_left rfl]
          have hinv : (↑t⁻¹ : R) * (t : R) = 1 := Units.inv_mul t
          calc M 1 s + -(↑t⁻¹ : R) * (M 0 s + (t : R) * M 1 s)
              = M 1 s - ↑t⁻¹ * M 0 s - ((↑t⁻¹ : R) * t) * M 1 s := by ring
            _ = -(↑t⁻¹ : R) * M 0 s := by rw [hinv]; ring
        · rw [ite_eq_right hr1, ite_eq_right hr1, add_zero, h_trans_mul, ite_eq_right hr0, add_zero]
    let d : Matrix.SpecialLinearGroup (Fin (m + 2)) R := w a_u⁻¹ * w (-1)
    have hd_mem : d ∈ elementarySubgroup (m + 2) R :=
      Subgroup.mul_mem _ (hw_mem a_u⁻¹) (hw_mem (-1))
    refine ⟨d * u₂ * u₁,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hd_mem hu₂) hu₁,
      v₁, hv₁, ?_, ?_, ?_⟩
    · have hprod : ((d * u₂ * u₁ : Matrix.SpecialLinearGroup (Fin (m + 2)) R) * g * v₁ :
          Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
          (w a_u⁻¹).1 * ((w (-1)).1 * g₃.1) := by
        simp [d, g₃, g₂, g₁, mul_assoc]
      rw [hprod, hw_mul, ite_eq_left rfl, hw_mul, ite_eq_right h10, ite_eq_left rfl, h3_00]
      simp
    · intro i
      have hprod : ((d * u₂ * u₁ : Matrix.SpecialLinearGroup (Fin (m + 2)) R) * g * v₁ :
          Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
          (w a_u⁻¹).1 * ((w (-1)).1 * g₃.1) := by
        simp [d, g₃, g₂, g₁, mul_assoc]
      rw [hprod, hw_mul, ite_eq_right (Fin.succ_ne_zero i)]
      by_cases hi1 : i.succ = 1
      · rw [ite_eq_left hi1, hw_mul, ite_eq_left rfl]
        have hcol1 : g₃.1 1 0 = 0 := by
          rw [← hi1]; exact h3_col i
        simp [hcol1]
      · rw [ite_eq_right hi1, hw_mul, ite_eq_right (Fin.succ_ne_zero i), ite_eq_right hi1]
        exact h3_col i
    · intro j
      have hprod : ((d * u₂ * u₁ : Matrix.SpecialLinearGroup (Fin (m + 2)) R) * g * v₁ :
          Matrix (Fin (m + 2)) (Fin (m + 2)) R) =
          (w a_u⁻¹).1 * ((w (-1)).1 * g₃.1) := by
        simp [d, g₃, g₂, g₁, mul_assoc]
      rw [hprod, hw_mul, ite_eq_left rfl, hw_mul, ite_eq_right h10, ite_eq_left rfl]
      rw [h3_row j (Finset.mem_univ j)]
      simp

private lemma embedSL_mem_elementarySubgroup {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) R)
    (hg : g ∈ elementarySubgroup n R)
    (G : Matrix.SpecialLinearGroup (Fin (n + 1)) R)
    (h00 : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0 = 1)
    (hcol : ∀ i : Fin n, (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ 0 = 0)
    (hrow : ∀ j : Fin n, (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 j.succ = 0)
    (hblock : ∀ i j : Fin n,
      (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ j.succ =
        (g : Matrix (Fin n) (Fin n) R) i j) :
    G ∈ elementarySubgroup (n + 1) R := by
  have hmain : ∀ g ∈ elementarySubgroup n R,
      ∃ H ∈ elementarySubgroup (n + 1) R,
        (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0 = 1 ∧
        (∀ i : Fin n, (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ 0 = 0) ∧
        (∀ j : Fin n, (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 j.succ = 0) ∧
        (∀ i j : Fin n,
          (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ j.succ =
            (g : Matrix (Fin n) (Fin n) R) i j) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨i, j, hij, c, rfl⟩
      refine ⟨transvectionSL i.succ j.succ ((Fin.succ_injective n).ne hij) c,
        Subgroup.subset_closure ⟨i.succ, j.succ, (Fin.succ_injective n).ne hij, c, rfl⟩,
        ?_, ?_, ?_, ?_⟩
      · simp [transvectionSL, Matrix.transvection, Matrix.single]
      · intro k
        simp [transvectionSL, Matrix.transvection, Matrix.single]
      · intro k
        simp [transvectionSL, Matrix.transvection, Matrix.single, (Fin.succ_ne_zero k).symm]
      · intro k l
        simp [transvectionSL, Matrix.transvection, Matrix.one_apply, Matrix.single]
    | one =>
      refine ⟨1, Subgroup.one_mem _, ?_, ?_, ?_, ?_⟩
      · simp
      · intro i
        simp
      · intro j
        simp [(Fin.succ_ne_zero j).symm]
      · intro i j
        simp [Matrix.one_apply]
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨H₁, hH₁, h100, h1col, h1row, h1blk⟩
      rcases ih₂ with ⟨H₂, hH₂, h200, h2col, h2row, h2blk⟩
      refine ⟨H₁ * H₂, Subgroup.mul_mem _ hH₁ hH₂, ?_, ?_, ?_, ?_⟩
      · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ,
          h100, h200, h1row, h2col]
      · intro i
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ,
          h1col, h200, h2col]
      · intro j
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ,
          h100, h1row, h2row]
      · intro i j
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ,
          h1col, h2row, h1blk, h2blk]
    | inv g _ ih =>
      rcases ih with ⟨H, hH, hH00, hHcol, hHrow, hHblk⟩
      let gi : Matrix.SpecialLinearGroup (Fin n) R := g⁻¹
      let Hi : Matrix.SpecialLinearGroup (Fin (n + 1)) R := H⁻¹
      refine ⟨Hi, Subgroup.inv_mem _ hH, ?_⟩
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
        Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0))
          (fun i => Fin.cases 0 (fun j => (gi : Matrix (Fin n) (Fin n) R) i j)))
      have hgg : (g : Matrix (Fin n) (Fin n) R) * (gi : Matrix (Fin n) (Fin n) R) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul]
        change ((g * g⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
        rw [mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have hHM : (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * M = 1 := by
        ext a b
        refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
        · simp [M, Matrix.mul_apply, Fin.sum_univ_succ, hH00, hHrow]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_succ, hH00, hHrow, (Fin.succ_ne_zero j).symm]
        · simp [M, Matrix.mul_apply, Fin.sum_univ_succ, hHcol]
        · simp only [M, Matrix.mul_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
            Matrix.of_apply, hHcol, zero_mul, zero_add, hHblk]
          rw [← Matrix.mul_apply, hgg]
          simp [Matrix.one_apply]
      have hHinv : (Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = M := by
        have h1 : (Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
            (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]
          change ((H⁻¹ * H : Matrix.SpecialLinearGroup (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1
          rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        calc (Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
            = (Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * 1 := (Matrix.mul_one _).symm
          _ = (Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
                ((H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * M) := by rw [hHM]
          _ = ((Hi : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
                (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) * M := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * M := by rw [h1]
          _ = M := Matrix.one_mul _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hHinv, M]
      · intro i
        simp [hHinv, M]
      · intro j
        simp [hHinv, M]
      · intro i j
        simp [hHinv, M, gi]
  rcases hmain g hg with ⟨H, hH, hH00, hHcol, hHrow, hHblk⟩
  have hGH : G = H := by
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · rw [h00, hH00]
    · rw [hrow, hHrow]
    · rw [hcol, hHcol]
    · rw [hblock, hHblk]
  rwa [hGH]

/-- Over any commutative local ring `R`, the special linear group `SL(n, R)` is generated by
elementary transvections. -/
theorem elementarySubgroup_eq_top_of_isLocalRing (n : ℕ) (R : Type*)
    [CommRing R] [IsLocalRing R] :
    elementarySubgroup n R = ⊤ := by
  induction n with
  | zero =>
    rw [Subgroup.eq_top_iff']
    intro g
    have hg : g = 1 := by
      ext i
      exact Fin.elim0 i
    rw [hg]
    exact one_mem _
  | succ n ih =>
    rw [Subgroup.eq_top_iff']
    intro g
    obtain ⟨u, hu, v, hv, h00, hcol, hrow⟩ := exists_elementary_mul_first_row_col g
    let G : Matrix.SpecialLinearGroup (Fin (n + 1)) R := u * g * v
    let M : Matrix (Fin n) (Fin n) R :=
      (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix Fin.succ Fin.succ
    have hMdet : M.det = 1 := by
      have hGdet : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det = 1 := G.prop
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at hGdet
      have h00' : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 0 = 1 := h00
      have hcol' : ∀ i : Fin n, (G : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.succ 0 = 0 := hcol
      simpa [M, h00', hcol'] using hGdet
    let g' : Matrix.SpecialLinearGroup (Fin n) R := ⟨M, hMdet⟩
    have hg' : g' ∈ elementarySubgroup n R := ih.symm ▸ Subgroup.mem_top g'
    have hG : G ∈ elementarySubgroup (n + 1) R :=
      embedSL_mem_elementarySubgroup g' hg' G h00 hcol hrow (fun _ _ => rfl)
    have hg : g = u⁻¹ * G * v⁻¹ := by
      simp only [G]
      group
    rw [hg]
    exact mul_mem (mul_mem (inv_mem hu) hG) (inv_mem hv)

/-- Over any finite product of commutative local rings, `SL(n, ∏_i R_i)` is generated by
elementary transvections. -/
theorem elementarySubgroup_eq_top_pi {ι : Type*} [Finite ι] (n : ℕ) (R : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)] :
    elementarySubgroup n (∀ i, R i) = ⊤ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let embed (i : ι) :
      Matrix.SpecialLinearGroup (Fin n) (R i) →* Matrix.SpecialLinearGroup (Fin n) (∀ k, R k) :=
    { toFun := fun h =>
        ⟨Matrix.of fun a b k =>
            if hk : k = i then hk ▸ (h : Matrix (Fin n) (Fin n) (R i)) a b
            else (1 : Matrix (Fin n) (Fin n) (R k)) a b, by
          funext k
          change Pi.evalRingHom R k (Matrix.det (Matrix.of _)) = 1
          rw [RingHom.map_det]
          by_cases hk : k = i
          · subst hk
            convert h.2 using 2
            ext a b
            simp
          · convert Matrix.det_one (n := Fin n) (R := R k) using 2
            ext a b
            simp [hk]⟩
      map_one' := by
        ext a b k
        by_cases hk : k = i
        · subst hk
          simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.of_apply, ↓reduceDIte,
            Matrix.one_apply]
          split_ifs <;> rfl
        · simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.of_apply, hk, ↓reduceDIte,
            Matrix.one_apply]
          split_ifs <;> rfl
      map_mul' := fun h₁ h₂ => by
        ext a b k
        change (if hk : k = i then hk ▸ ((h₁ * h₂ : Matrix.SpecialLinearGroup (Fin n) (R i)) :
            Matrix (Fin n) (Fin n) (R i)) a b
          else (1 : Matrix (Fin n) (Fin n) (R k)) a b) =
          (Matrix.of (fun a b k => if hk : k = i then hk ▸ (h₁ : Matrix (Fin n) (Fin n) (R i)) a b
              else (1 : Matrix (Fin n) (Fin n) (R k)) a b) *
           Matrix.of (fun a b k => if hk : k = i then hk ▸ (h₂ : Matrix (Fin n) (Fin n) (R i)) a b
              else (1 : Matrix (Fin n) (Fin n) (R k)) a b)) a b k
        rw [Matrix.mul_apply, Finset.sum_apply]
        simp only [Pi.mul_apply, Matrix.of_apply]
        by_cases hk : k = i
        · subst hk
          simp [Matrix.mul_apply]
        · simp [hk, ← Matrix.mul_apply] }
  have embed_apply (i : ι) (h : Matrix.SpecialLinearGroup (Fin n) (R i)) (a b : Fin n) (k : ι) :
      (embed i h : Matrix (Fin n) (Fin n) (∀ k, R k)) a b k =
        if hk : k = i then hk ▸ (h : Matrix (Fin n) (Fin n) (R i)) a b
        else (1 : Matrix (Fin n) (Fin n) (R k)) a b := rfl
  have embed_eval_eq (i : ι) (h : Matrix.SpecialLinearGroup (Fin n) (R i)) :
      Matrix.SpecialLinearGroup.map (Pi.evalRingHom R i) (embed i h) = h := by
    ext a b
    simp [Matrix.SpecialLinearGroup.map_apply_coe, embed_apply]
  have embed_eval_ne (i k : ι) (hki : k ≠ i) (h : Matrix.SpecialLinearGroup (Fin n) (R i)) :
      Matrix.SpecialLinearGroup.map (Pi.evalRingHom R k) (embed i h) = 1 := by
    ext a b
    simp [Matrix.SpecialLinearGroup.map_apply_coe, embed_apply, hki]
  have embed_transvection (i : ι) (r s : Fin n) (hrs : r ≠ s) (c : R i) :
      embed i (transvectionSL r s hrs c) = transvectionSL r s hrs (Pi.single i c) := by
    ext a b k
    rw [embed_apply]
    by_cases hk : k = i
    · subst hk
      simp only [↓reduceDIte, transvectionSL, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, Pi.add_apply, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [hk, ↓reduceDIte, transvectionSL, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, Pi.add_apply, Matrix.of_apply]
      split_ifs <;> simp [hk]
  have embed_mem (i : ι) (h : Matrix.SpecialLinearGroup (Fin n) (R i)) :
      embed i h ∈ elementarySubgroup n (∀ k, R k) := by
    have hh : h ∈ elementarySubgroup n (R i) := by
      rw [elementarySubgroup_eq_top_of_isLocalRing]
      trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨r, s, hrs, c, rfl⟩
      rw [embed_transvection]
      exact Subgroup.subset_closure ⟨r, s, hrs, Pi.single i c, rfl⟩
    · rw [map_one]
      exact one_mem _
    · intro x y _ _ hx hy
      rw [map_mul]
      exact mul_mem hx hy
    · intro x _ hx
      rw [map_inv]
      exact inv_mem hx
  have aux : ∀ (s : Finset ι) (g : Matrix.SpecialLinearGroup (Fin n) (∀ k, R k)),
      (∀ k, k ∉ s → Matrix.SpecialLinearGroup.map (Pi.evalRingHom R k) g = 1) →
      g ∈ elementarySubgroup n (∀ k, R k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro g hg
      have hg1 : g = 1 := by
        ext a b k
        have h := congr_arg
          (fun (m : Matrix.SpecialLinearGroup (Fin n) (R k)) =>
            (m : Matrix (Fin n) (Fin n) (R k)) a b) (hg k (by simp))
        simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
          Matrix.map_apply, Pi.evalRingHom_apply, Matrix.one_apply] at h ⊢
        split_ifs at h ⊢ <;> exact h
      rw [hg1]
      exact one_mem _
    | @insert i s hi ih =>
      intro g hg
      let h := Matrix.SpecialLinearGroup.map (Pi.evalRingHom R i) g
      have hmem : embed i h ∈ elementarySubgroup n (∀ k, R k) := embed_mem i h
      have hg' : (embed i h)⁻¹ * g ∈ elementarySubgroup n (∀ k, R k) := by
        apply ih
        intro k hk
        rw [map_mul, map_inv]
        by_cases hki : k = i
        · subst hki
          rw [embed_eval_eq]
          exact inv_mul_cancel h
        · rw [embed_eval_ne i k hki, inv_one, one_mul]
          exact hg k (by simp [hki, hk])
      have heq : g = embed i h * ((embed i h)⁻¹ * g) := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [heq]
      exact mul_mem hmem hg'
  rw [eq_top_iff]
  intro g _
  exact aux Finset.univ g (by simp)

/-- The quotient of a Dedekind domain `R` by a positive power `p^e` of a nonzero prime ideal
`p` is a local ring. -/
theorem isLocalRing_quotient_prime_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (p : IsDedekindDomain.HeightOneSpectrum R) (e : ℕ) (he : 0 < e) :
    IsLocalRing (R ⧸ (p.asIdeal ^ e)) := by
  have hp_max : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  have hpow_le : p.asIdeal ^ e ≤ p.asIdeal := Ideal.pow_le_self he.ne'
  have hne_top : p.asIdeal ^ e ≠ ⊤ := fun h =>
    p.isPrime.ne_top (top_le_iff.mp (h ▸ hpow_le))
  have : Nontrivial (R ⧸ p.asIdeal ^ e) := by
    refine ⟨⟨0, 1, fun h => hne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (R ⧸ p.asIdeal ^ e)
  have huniq : ∀ J : Ideal (R ⧸ p.asIdeal ^ e), J.IsMaximal →
      J = Ideal.map (Ideal.Quotient.mk (p.asIdeal ^ e)) p.asIdeal := by
    intro J hJ
    have hJ_prime : (Ideal.comap (Ideal.Quotient.mk (p.asIdeal ^ e)) J).IsPrime :=
      hJ.isPrime.comap _
    have hle : p.asIdeal ≤ Ideal.comap (Ideal.Quotient.mk (p.asIdeal ^ e)) J := by
      intro x hx
      have hx_pow : x ^ e ∈ Ideal.comap (Ideal.Quotient.mk (p.asIdeal ^ e)) J := by
        simp only [Ideal.mem_comap]
        have : Ideal.Quotient.mk (p.asIdeal ^ e) (x ^ e) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx e)
        rw [this]
        exact J.zero_mem
      exact hJ_prime.mem_of_pow_mem e hx_pow
    have heq : Ideal.comap (Ideal.Quotient.mk (p.asIdeal ^ e)) J = p.asIdeal :=
      (hp_max.eq_of_le hJ_prime.ne_top hle).symm
    calc J = Ideal.map (Ideal.Quotient.mk (p.asIdeal ^ e))
              (Ideal.comap (Ideal.Quotient.mk (p.asIdeal ^ e)) J) :=
          (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J).symm
      _ = Ideal.map (Ideal.Quotient.mk (p.asIdeal ^ e)) p.asIdeal :=
          congrArg _ heq
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨M, hM, fun J hJ => ?_⟩
  rw [huniq J hJ, huniq M hM]

private lemma pairwise_isCoprime_prime_pow {R : Type*} [CommRing R]
    [IsDedekindDomain R] (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) :
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)).Pairwise
      (fun p q => IsCoprime (p.asIdeal ^ e p) (q.asIdeal ^ e q)) := by
  intro p _ q _ hpq
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  have hle : q.asIdeal ≤ p.asIdeal := by
    have heq : p.asIdeal = p.asIdeal ⊔ q.asIdeal := p.isMaximal.eq_of_le h le_sup_left
    rw [heq]
    exact le_sup_right
  have heq : q.asIdeal = p.asIdeal := q.isMaximal.eq_of_le p.isMaximal.ne_top hle
  exact hpq (IsDedekindDomain.HeightOneSpectrum.ext heq.symm)

/-- Strong approximation (surjectivity of reduction) for `SL(n, R)` modulo a finite product
of powers of nonzero prime ideals in a Dedekind domain `R`. -/
theorem strongApprox_SL_quotient {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map
        (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p)) :
        Matrix.SpecialLinearGroup (Fin n) R →*
          Matrix.SpecialLinearGroup (Fin n) (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p))) := by
  classical
  have hprod_inf : ∀ T : Finset (IsDedekindDomain.HeightOneSpectrum R),
      ∏ p ∈ T, p.asIdeal ^ e p = T.inf (fun p => p.asIdeal ^ e p) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp [Ideal.one_eq_top]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.inf_insert, ← ih]
      have hcop : IsCoprime (a.asIdeal ^ e a) (∏ p ∈ s, p.asIdeal ^ e p) :=
        IsCoprime.prod_right fun p hp =>
          pairwise_isCoprime_prime_pow (insert a s) e
            (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp)
            (fun h => ha (h ▸ hp))
      refine le_antisymm Ideal.mul_le_inf ?_
      intro x hx
      rcases hcop with ⟨u, v, huv⟩
      rw [Ideal.one_eq_top] at huv
      have h1 : (1 : R) ∈ a.asIdeal ^ e a ⊔ ∏ p ∈ s, p.asIdeal ^ e p := by
        have hle : u * (a.asIdeal ^ e a) + v * (∏ p ∈ s, p.asIdeal ^ e p) ≤
            a.asIdeal ^ e a ⊔ ∏ p ∈ s, p.asIdeal ^ e p := by
          rw [← Ideal.add_eq_sup]
          exact add_le_add Ideal.mul_le_right Ideal.mul_le_right
        exact hle (huv.symm ▸ Submodule.mem_top)
      rcases Submodule.mem_sup.mp h1 with ⟨y, hy, z, hz, hyz⟩
      have hxeq : x = y * x + x * z := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * (y + z) := by rw [hyz]
          _ = y * x + x * z := by ring
      rw [hxeq]
      exact Submodule.add_mem _ (Ideal.mul_mem_mul hy hx.2) (Ideal.mul_mem_mul hx.1 hz)
  have hprod : ∏ p ∈ S, p.asIdeal ^ e p = ⨅ p : S, p.1.asIdeal ^ e p.1 := by
    rw [hprod_inf S, Finset.inf_eq_iInf]
    refine le_antisymm ?_ ?_
    · exact le_iInf fun p => iInf₂_le p.1 p.2
    · exact le_iInf₂ fun p hp => iInf_le (fun q : S => q.1.asIdeal ^ e q.1) ⟨p, hp⟩
  have hcop_sub : Pairwise (fun p q : S => IsCoprime (p.1.asIdeal ^ e p.1) (q.1.asIdeal ^ e q.1)) :=
    fun p q hpq => pairwise_isCoprime_prime_pow S e p.2 q.2 (Subtype.coe_ne_coe.mpr hpq)
  let eCRT : (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p)) ≃+* (∀ p : S, R ⧸ (p.1.asIdeal ^ e p.1)) :=
    (Ideal.quotEquivOfEq hprod).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun p : S => p.1.asIdeal ^ e p.1) hcop_sub)
  have : ∀ p : S, IsLocalRing (R ⧸ (p.1.asIdeal ^ e p.1)) :=
    fun p => isLocalRing_quotient_prime_pow p.1 (e p.1) (he p.1 p.2)
  have htop_pi : elementarySubgroup n (∀ p : S, R ⧸ (p.1.asIdeal ^ e p.1)) = ⊤ :=
    elementarySubgroup_eq_top_pi n (fun p : S => R ⧸ (p.1.asIdeal ^ e p.1))
  have htop : elementarySubgroup n (R ⧸ (∏ p ∈ S, p.asIdeal ^ e p)) = ⊤ := by
    rw [← map_elementarySubgroup_eq_of_surjective n eCRT.symm.toRingHom eCRT.symm.surjective,
      htop_pi, eq_top_iff]
    intro g _
    refine ⟨Matrix.SpecialLinearGroup.map eCRT.toRingHom g, trivial, ?_⟩
    ext i j
    simp
  have hmap : (elementarySubgroup n R).map
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p))) = ⊤ := by
    rw [map_elementarySubgroup_eq_of_surjective n _ Ideal.Quotient.mk_surjective, htop]
  intro g
  have hg : g ∈ (elementarySubgroup n R).map
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (∏ p ∈ S, p.asIdeal ^ e p))) := by
    rw [hmap]
    trivial
  rcases hg with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Eichler's strong approximation theorem for `SL(n, R)` over a Dedekind domain `R`:
for any finite set `S` of nonzero prime ideals, exponents `e`, and local targets
`g_p ∈ SL(n, R / p^{e_p})`, there exists a global element `γ ∈ SL(n, R)` realizing all
local congruences simultaneously. -/
theorem eichler_strongApprox_SL {R : Type*} [CommRing R] [IsDedekindDomain R]
    (n : ℕ) (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (g : ∀ p ∈ S, Matrix.SpecialLinearGroup (Fin n) (R ⧸ (p.asIdeal ^ e p))) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin n) R,
      ∀ p (hp : p ∈ S),
        Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p)) γ = g p hp := by
  classical
  let S' : Finset (IsDedekindDomain.HeightOneSpectrum R) := S.filter (fun p => 0 < e p)
  have he' : ∀ p ∈ S', 0 < e p := fun p hp => (Finset.mem_filter.mp hp).2
  have hcop : (S' : Set (IsDedekindDomain.HeightOneSpectrum R)).Pairwise
      (fun p q => IsCoprime (p.asIdeal ^ e p) (q.asIdeal ^ e q)) :=
    pairwise_isCoprime_prime_pow S' e
  have hf : Pairwise (fun i j : S' => IsCoprime (i.1.asIdeal ^ e i.1) (j.1.asIdeal ^ e j.1)) := by
    intro i j hij
    exact hcop i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
  have hmul_inf : ∀ {I J : Ideal R}, IsCoprime I J → I * J = I ⊓ J := by
    intro I J hIJ
    refine le_antisymm Ideal.mul_le_inf (fun x hx => ?_)
    have htop : (1 : R) ∈ I ⊔ J := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hIJ]
      trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
    have hx' : x = a * x + x * b := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (a + b) := by rw [hab]
        _ = a * x + x * b := by ring
    rw [hx']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hx.2) (Ideal.mul_mem_mul hx.1 hb)
  have hprod_iInf : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum R)),
      (T : Set (IsDedekindDomain.HeightOneSpectrum R)).Pairwise
        (fun p q => IsCoprime (p.asIdeal ^ e p) (q.asIdeal ^ e q)) →
      ∏ p ∈ T, p.asIdeal ^ e p = ⨅ p ∈ T, p.asIdeal ^ e p := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      simp [Ideal.one_eq_top]
    · intro a s has ih hpair
      have hbiInf : ⨅ p ∈ insert a s, p.asIdeal ^ e p =
          a.asIdeal ^ e a ⊓ ⨅ p ∈ s, p.asIdeal ^ e p := by
        apply le_antisymm
        · exact le_inf (iInf₂_le a (Finset.mem_insert_self a s))
            (le_iInf₂ fun p hp => iInf₂_le p (Finset.mem_insert_of_mem hp))
        · refine le_iInf₂ fun p hp => ?_
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact inf_le_left
          · exact inf_le_right.trans (iInf₂_le p hp')
      rw [Finset.prod_insert has, hbiInf]
      have hpair_s : (s : Set (IsDedekindDomain.HeightOneSpectrum R)).Pairwise
          (fun p q => IsCoprime (p.asIdeal ^ e p) (q.asIdeal ^ e q)) :=
        hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hcop_a : IsCoprime (a.asIdeal ^ e a) (∏ p ∈ s, p.asIdeal ^ e p) :=
        IsCoprime.prod_right (fun p hp =>
          hpair (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp))
            (fun h => has (h ▸ hp)))
      rw [hmul_inf hcop_a, ih hpair_s]
  have heq : ∏ p ∈ S', p.asIdeal ^ e p = ⨅ p : S', p.1.asIdeal ^ e p.1 := by
    rw [hprod_iInf S' hcop, iInf_subtype']
  let fEq : (R ⧸ ∏ p ∈ S', p.asIdeal ^ e p) →+* (R ⧸ ⨅ p : S', p.1.asIdeal ^ e p.1) :=
    Ideal.Quotient.lift (∏ p ∈ S', p.asIdeal ^ e p)
      (Ideal.Quotient.mk (⨅ p : S', p.1.asIdeal ^ e p.1))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (heq ▸ ha))
  let gEq : (R ⧸ ⨅ p : S', p.1.asIdeal ^ e p.1) →+* (R ⧸ ∏ p ∈ S', p.asIdeal ^ e p) :=
    Ideal.Quotient.lift (⨅ p : S', p.1.asIdeal ^ e p.1)
      (Ideal.Quotient.mk (∏ p ∈ S', p.asIdeal ^ e p))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (heq.symm ▸ ha))
  let eEq : (R ⧸ ∏ p ∈ S', p.asIdeal ^ e p) ≃+* (R ⧸ ⨅ p : S', p.1.asIdeal ^ e p.1) :=
    { toFun := fEq
      invFun := gEq
      left_inv := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      right_inv := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      map_mul' := fEq.map_mul
      map_add' := fEq.map_add }
  let eCRT : (R ⧸ ⨅ p : S', p.1.asIdeal ^ e p.1) ≃+* ∀ p : S', R ⧸ p.1.asIdeal ^ e p.1 :=
    Ideal.quotientInfRingEquivPiQuotient (fun p : S' => p.1.asIdeal ^ e p.1) hf
  let eAll : (R ⧸ ∏ p ∈ S', p.asIdeal ^ e p) ≃+* ∀ p : S', R ⧸ p.1.asIdeal ^ e p.1 :=
    eEq.trans eCRT
  let G_pi : Matrix.SpecialLinearGroup (Fin n) (∀ p : S', R ⧸ p.1.asIdeal ^ e p.1) :=
    ⟨fun i j p => (g p.1 (Finset.mem_filter.mp p.2).1 : Matrix (Fin n) (Fin n) _) i j, by
      funext p
      have hdet := RingHom.map_det (Pi.evalRingHom (fun p : S' => R ⧸ p.1.asIdeal ^ e p.1) p)
        (fun i j p => (g p.1 (Finset.mem_filter.mp p.2).1 : Matrix (Fin n) (Fin n) _) i j)
      exact hdet.trans (g p.1 (Finset.mem_filter.mp p.2).1).prop⟩
  let G_quot := Matrix.SpecialLinearGroup.map eAll.symm.toRingHom G_pi
  obtain ⟨γ, hγ⟩ := strongApprox_SL_quotient n S' e he' G_quot
  refine ⟨γ, fun p hp => ?_⟩
  by_cases hpos : 0 < e p
  · have hp' : p ∈ S' := Finset.mem_filter.mpr ⟨hp, hpos⟩
    let p' : S' := ⟨p, hp'⟩
    ext i j
    have hγ_ij : Ideal.Quotient.mk (∏ q ∈ S', q.asIdeal ^ e q) (γ.1 i j) =
        eAll.symm (G_pi.1 i j) :=
      congr_fun (congr_fun (congr_arg Subtype.val hγ) i) j
    have hmk : eAll (Ideal.Quotient.mk (∏ q ∈ S', q.asIdeal ^ e q) (γ.1 i j)) p' =
        Ideal.Quotient.mk (p.asIdeal ^ e p) (γ.1 i j) := rfl
    calc (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p)) γ :
            Matrix (Fin n) (Fin n) _) i j
        = Ideal.Quotient.mk (p.asIdeal ^ e p) (γ.1 i j) := rfl
      _ = eAll (Ideal.Quotient.mk (∏ q ∈ S', q.asIdeal ^ e q) (γ.1 i j)) p' := hmk.symm
      _ = eAll (eAll.symm (G_pi.1 i j)) p' := by rw [hγ_ij]
      _ = G_pi.1 i j p' := by rw [eAll.apply_symm_apply]
      _ = (g p hp : Matrix (Fin n) (Fin n) _) i j := rfl
  · have he0 : e p = 0 := Nat.eq_zero_of_not_pos hpos
    ext i j
    have hsub : ∀ x y : R ⧸ p.asIdeal ^ e p, x = y := by
      intro x y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, he0, pow_zero, Ideal.one_eq_top]
      trivial
    exact hsub _ _

/-- Strong approximation for the norm-1 group of a split semisimple algebra
`∏_i M_{d_i}(R)` over a Dedekind domain `R`. -/
theorem eichler_strongApprox_semisimple {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} (d : ι → ℕ) (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ)
    (g : ∀ i, ∀ p ∈ S, Matrix.SpecialLinearGroup (Fin (d i)) (R ⧸ (p.asIdeal ^ e p))) :
    ∃ γ : ∀ i, Matrix.SpecialLinearGroup (Fin (d i)) R,
      ∀ i p (hp : p ∈ S),
        Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (p.asIdeal ^ e p)) (γ i) = g i p hp := by
  choose γ hγ using fun i => eichler_strongApprox_SL (d i) S e (g i)
  exact ⟨γ, hγ⟩

end PaperLib.RingTheory.Noncommutative.StrongApproximation
