module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Gram Matrices, Gram Determinants, and Orthogonal Projections for Bilinear Forms

This module develops Gram matrices, Gram determinants, nondegeneracy criteria, orthogonal
direct-sum projections, Schur-complement determinant factorizations, and row-shift invariance for
bilinear forms `LinearMap.BilinForm`.

## Main declarations

* `LinearMap.BilinForm.familyGramMatrix`, `LinearMap.BilinForm.familyGramMatrix_apply`,
  `LinearMap.BilinForm.familyGramMatrix_def`: the `n × n` Gram matrix `(B (p i) (p j))_{i, j}` of a
  finite family `p : Fin n → M` with respect to a bilinear form `B`.
* `LinearMap.BilinForm.gramDet`, `LinearMap.BilinForm.gramDet_def`: the Gram determinant
  `det (familyGramMatrix B p)` over a commutative ring.
* `LinearMap.BilinForm.linearIndependent_of_gramDet_ne_zero`,
  `LinearMap.BilinForm.gramDet_eq_zero_of_finrank_lt`: linear independence from nonvanishing Gram
  determinant and vanishing of Gram determinants of families longer than `Module.finrank K V`.
* `LinearMap.BilinForm.restrict_nondegenerate_of_gramDet_ne_zero`,
  `LinearMap.BilinForm.isCompl_orthogonal_of_gramDet_ne_zero`: nondegeneracy of the restriction
  of a symmetric bilinear form to `Submodule.span K (Set.range p)` and the resulting orthogonal
  direct-sum decomposition when `gramDet B p ≠ 0`.
* `LinearMap.BilinForm.orthPar`, `LinearMap.BilinForm.orthPar_def`,
  `LinearMap.BilinForm.orthPar_apply`, `LinearMap.BilinForm.orthPerp`,
  `LinearMap.BilinForm.orthPerp_def`, `LinearMap.BilinForm.orthPerp_apply`,
  `LinearMap.BilinForm.orthPar_add_orthPerp`, `LinearMap.BilinForm.orthPerp_mem_orthogonal`,
  `LinearMap.BilinForm.orthPar_orthPerp_eq_of_decomp`: orthogonal projections onto
  `Submodule.span K (Set.range p)` and its `B`-orthogonal complement.
* `LinearMap.BilinForm.gramDet_snoc_of_decomp`,
  `LinearMap.BilinForm.gramDet_snoc_eq_mul_orthPerp`: Schur-complement Gram determinant
  factorizations for appended vectors.
* `LinearMap.BilinForm.gramDet_snoc_shift`: invariance of bordered Gram determinants under row
  shifts by multiples of the final vector.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Matrix Submodule

section Definitions

/-- The Gram matrix `(B (p i) (p j))_{i, j}` of a finite family `p : Fin n → M` with respect to a
bilinear form `B`. -/
@[expose]
def familyGramMatrix {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ B (p i) (p j)

@[simp]
theorem familyGramMatrix_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) (i j : Fin n) :
    familyGramMatrix B p i j = B (p i) (p j) :=
  rfl

theorem familyGramMatrix_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) :
    familyGramMatrix B p = Matrix.of fun i j ↦ B (p i) (p j) :=
  rfl

/-- The Gram determinant `det (familyGramMatrix B p)` of a finite family `p : Fin n → M` with
respect to a bilinear form `B` over a commutative ring `R`. -/
@[expose]
def gramDet {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) : R :=
  (familyGramMatrix B p).det

theorem gramDet_def {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) :
    gramDet B p = (familyGramMatrix B p).det :=
  rfl

end Definitions

section NondegeneracyAndProjection

/-- If the Gram determinant of `p : Fin n → V` with respect to a bilinear form `B` over a field
`K` is nonzero, then `p` is linearly independent over `K`. -/
theorem linearIndependent_of_gramDet_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : BilinForm K V) {n : ℕ} {p : Fin n → V} (hdet : gramDet B p ≠ 0) :
    LinearIndependent K p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmul : (familyGramMatrix B p)ᵀ *ᵥ c = 0 := by
    ext j
    simp only [mulVec, dotProduct, transpose_apply, familyGramMatrix_apply, Pi.zero_apply]
    have hsum : (∑ k : Fin n, B (p k) (p j) * c k) = B (∑ k : Fin n, c k • p k) (p j) := by
      simp [map_sum, smul_eq_mul, mul_comm]
    rw [hsum, hc, map_zero, LinearMap.zero_apply]
  have hdetT : (familyGramMatrix B p)ᵀ.det ≠ 0 := by rwa [det_transpose]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul) i

/-- If `V` is finite-dimensional over `K` and `Module.finrank K V < n`, then the Gram determinant
of any family `p : Fin n → V` with respect to any bilinear form `B` vanishes. -/
theorem gramDet_eq_zero_of_finrank_lt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : BilinForm K V) {n : ℕ} (p : Fin n → V)
    (hn : Module.finrank K V < n) : gramDet B p = 0 := by
  by_contra hdet
  have hle := (linearIndependent_of_gramDet_ne_zero B hdet).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- If `B` is symmetric and `gramDet B p ≠ 0`, then `B` restricts to a nondegenerate bilinear form
on `Submodule.span K (Set.range p)`. -/
theorem restrict_nondegenerate_of_gramDet_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : BilinForm K V} (hB : B.IsSymm) {n : ℕ} {p : Fin n → V}
    (hdet : gramDet B p ≠ 0) :
    (B.restrict (Submodule.span K (Set.range p))).Nondegenerate := by
  have hli := linearIndependent_of_gramDet_ne_zero B hdet
  let b := Module.Basis.span hli
  have hb : ∀ i, (b i : V) = p i := fun i ↦ Module.Basis.coe_span_apply hli i
  have hker : ∀ x ∈ Submodule.span K (Set.range p),
      (∀ y ∈ Submodule.span K (Set.range p), B x y = 0) → x = 0 := by
    intro x hx hxy
    let x' : Submodule.span K (Set.range p) := ⟨x, hx⟩
    have hcoeff : (familyGramMatrix B p)ᵀ *ᵥ (fun i ↦ b.repr x' i) = 0 := by
      ext j
      simp only [mulVec, dotProduct, transpose_apply, familyGramMatrix_apply, Pi.zero_apply]
      have hxrep : x = ∑ i, b.repr x' i • p i := by
        have hsum := congrArg Subtype.val (b.sum_repr x')
        simp only [Submodule.coe_sum, SetLike.val_smul, hb] at hsum
        exact hsum.symm
      have hB0 : B x (p j) = 0 := hxy (p j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [hxrep, map_sum] at hB0
      simpa [smul_eq_mul, mul_comm] using hB0
    have hdetT : (familyGramMatrix B p)ᵀ.det ≠ 0 := by rwa [det_transpose]
    have hcz := Matrix.eq_zero_of_mulVec_eq_zero hdetT hcoeff
    have hx0 : x' = 0 := by
      apply b.repr.injective
      ext i
      simpa using congrFun hcz i
    exact congrArg Subtype.val hx0
  refine ⟨fun ⟨x, hx⟩ hxB ↦ Subtype.ext (hker x hx fun y hy ↦ hxB ⟨y, hy⟩),
    fun ⟨x, hx⟩ hxB ↦ Subtype.ext (hker x hx fun y hy ↦ (hB.eq_iff).mp (hxB ⟨y, hy⟩))⟩

/-- When `gramDet B p ≠ 0` and `B` is symmetric on a finite-dimensional space `V`, the span of `p`
and its `B`-orthogonal complement form a direct sum decomposition of `V`. -/
theorem isCompl_orthogonal_of_gramDet_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm) {n : ℕ} {p : Fin n → V}
    (hdet : gramDet B p ≠ 0) :
    IsCompl (Submodule.span K (Set.range p)) (B.orthogonal (Submodule.span K (Set.range p))) :=
  isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl
    (restrict_nondegenerate_of_gramDet_ne_zero hB hdet)

/-- The orthogonal projection onto `Submodule.span K (Set.range p)` along its `B`-orthogonal
complement when `gramDet B p ≠ 0`. -/
@[expose]
noncomputable def orthPar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) :
    V →ₗ[K] Submodule.span K (Set.range p) :=
  Submodule.projectionOnto (Submodule.span K (Set.range p))
    (B.orthogonal (Submodule.span K (Set.range p)))
    (isCompl_orthogonal_of_gramDet_ne_zero hB hdet)

theorem orthPar_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) :
    orthPar hB p hdet =
      Submodule.projectionOnto (Submodule.span K (Set.range p))
        (B.orthogonal (Submodule.span K (Set.range p)))
        (isCompl_orthogonal_of_gramDet_ne_zero hB hdet) :=
  rfl

@[simp]
theorem orthPar_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) (q : V) :
    orthPar hB p hdet q =
      Submodule.projectionOnto (Submodule.span K (Set.range p))
        (B.orthogonal (Submodule.span K (Set.range p)))
        (isCompl_orthogonal_of_gramDet_ne_zero hB hdet) q :=
  rfl

/-- The orthogonal projection onto `B.orthogonal (Submodule.span K (Set.range p))` along
`Submodule.span K (Set.range p)` when `gramDet B p ≠ 0`. -/
@[expose]
noncomputable def orthPerp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) :
    V →ₗ[K] B.orthogonal (Submodule.span K (Set.range p)) :=
  Submodule.projectionOnto (B.orthogonal (Submodule.span K (Set.range p)))
    (Submodule.span K (Set.range p))
    (isCompl_orthogonal_of_gramDet_ne_zero hB hdet).symm

theorem orthPerp_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) :
    orthPerp hB p hdet =
      Submodule.projectionOnto (B.orthogonal (Submodule.span K (Set.range p)))
        (Submodule.span K (Set.range p))
        (isCompl_orthogonal_of_gramDet_ne_zero hB hdet).symm :=
  rfl

@[simp]
theorem orthPerp_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) (q : V) :
    orthPerp hB p hdet q =
      Submodule.projectionOnto (B.orthogonal (Submodule.span K (Set.range p)))
        (Submodule.span K (Set.range p))
        (isCompl_orthogonal_of_gramDet_ne_zero hB hdet).symm q :=
  rfl

/-- Every vector `q : V` decomposes as the sum of its parallel projection `orthPar` onto
`Submodule.span K (Set.range p)` and its orthogonal component `orthPerp`. -/
theorem orthPar_add_orthPerp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm) {n : ℕ} (p : Fin n → V)
    (hdet : gramDet B p ≠ 0) (q : V) :
    (orthPar hB p hdet q : V) + (orthPerp hB p hdet q : V) = q :=
  Submodule.projection_add_projection_eq_self (isCompl_orthogonal_of_gramDet_ne_zero hB hdet) q

/-- The orthogonal complement component `orthPerp hB p hdet q` lies in
`B.orthogonal (Submodule.span K (Set.range p))`. -/
theorem orthPerp_mem_orthogonal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm) {n : ℕ} (p : Fin n → V)
    (hdet : gramDet B p ≠ 0) (q : V) :
    (orthPerp hB p hdet q : V) ∈ B.orthogonal (Submodule.span K (Set.range p)) :=
  (orthPerp hB p hdet q).property

/-- Uniqueness of the orthogonal direct-sum decomposition `v + w = q` with
`v ∈ Submodule.span K (Set.range p)` and `w ∈ B.orthogonal (Submodule.span K (Set.range p))`. -/
theorem orthPar_orthPerp_eq_of_decomp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm) {n : ℕ} (p : Fin n → V)
    (hdet : gramDet B p ≠ 0) {q v w : V}
    (hv : v ∈ Submodule.span K (Set.range p))
    (hw : w ∈ B.orthogonal (Submodule.span K (Set.range p))) (hq : v + w = q) :
    (orthPar hB p hdet q : V) = v ∧ (orthPerp hB p hdet q : V) = w := by
  have hc := isCompl_orthogonal_of_gramDet_ne_zero hB hdet
  let e := Submodule.prodEquivOfIsCompl _ _ hc
  have hq' : e (⟨v, hv⟩, ⟨w, hw⟩) = q := by simpa [e] using hq
  have hsymm : e.symm q = (⟨v, hv⟩, ⟨w, hw⟩) := e.symm_apply_eq.mpr hq'.symm
  have h1 : ((e.symm q).1 : V) = v := congrArg (fun z ↦ (z.1 : V)) hsymm
  have h2 : ((e.symm q).2 : V) = w := congrArg (fun z ↦ (z.2 : V)) hsymm
  have hp1 : (orthPar hB p hdet q : V) = ((e.symm q).1 : V) := rfl
  have hp2 : (orthPerp hB p hdet q : V) = ((e.symm q).2 : V) := by
    have hsum1 : (orthPar hB p hdet q : V) + (orthPerp hB p hdet q : V) = q :=
      orthPar_add_orthPerp hB p hdet q
    have hsum2 : ((e.symm q).1 : V) + ((e.symm q).2 : V) = q := by
      simpa [e] using e.apply_symm_apply q
    rw [← hp1] at hsum2
    exact add_left_cancel (hsum1.trans hsum2.symm)
  exact ⟨hp1.trans h1, hp2.trans h2⟩

end NondegeneracyAndProjection

section BlockCongruence

private theorem gramDet_snoc_congr_blocks {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : BilinForm R M) {n : ℕ} (p : Fin n → M) (q : M) :
    gramDet B (Fin.snoc p q) =
      (Matrix.fromBlocks (familyGramMatrix B p) (Matrix.of fun i _ ↦ B (p i) q)
        (Matrix.of fun _ j ↦ B q (p j)) (Matrix.of fun (_ _ : Fin 1) ↦ B q q)).det := by
  rw [gramDet_def, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext (i | i) (j | j)
  · simp [familyGramMatrix_apply, finSumFinEquiv, Fin.snoc]
  · simp [familyGramMatrix_apply, finSumFinEquiv, Fin.snoc]
  · simp [familyGramMatrix_apply, finSumFinEquiv, Fin.snoc]
  · simp [familyGramMatrix_apply, finSumFinEquiv, Fin.snoc]

private theorem gramDet_snoc_sub_sum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) (q : M) (c : Fin n → R) :
    gramDet B (Fin.snoc p (q - ∑ k, c k • p k)) = gramDet B (Fin.snoc p q) := by
  rw [gramDet_snoc_congr_blocks, gramDet_snoc_congr_blocks]
  let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
    Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) ↦ -c i) 0 1
  have hUdet : U.det = 1 := by
    simp [U]
  have hconj :
      Uᵀ * Matrix.fromBlocks (familyGramMatrix B p) (Matrix.of fun i _ ↦ B (p i) q)
        (Matrix.of fun _ j ↦ B q (p j)) (Matrix.of fun (_ _ : Fin 1) ↦ B q q) * U =
      Matrix.fromBlocks (familyGramMatrix B p)
        (Matrix.of fun i _ ↦ B (p i) (q - ∑ k, c k • p k))
        (Matrix.of fun _ j ↦ B (q - ∑ k, c k • p k) (p j))
        (Matrix.of fun (_ _ : Fin 1) ↦ B (q - ∑ k, c k • p k) (q - ∑ k, c k • p k)) := by
    simp only [U, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero]
    ext (i | i) (j | j)
    · simp
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        map_sub, map_sum, map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
      fin_cases j
      simp [sub_eq_add_neg, add_comm, mul_comm]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply,
        neg_mul, Finset.sum_neg_distrib]
      fin_cases i
      simp [sub_eq_add_neg, add_comm]
    · fin_cases i; fin_cases j
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, map_sub, map_sum, map_smul, LinearMap.sub_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_neg, neg_mul,
        Finset.sum_neg_distrib]
      have hterm :
          -∑ x : Fin n, (-∑ x_1 : Fin n, c x_1 * familyGramMatrix B p x_1 x + B q (p x)) * c x =
            -∑ x : Fin n, c x * (B q (p x) - ∑ x_1 : Fin n, c x_1 * B (p x_1) (p x)) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [familyGramMatrix_apply]
        ring
      rw [hterm]
      ring
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet, one_mul, mul_one]

/-- Schur-complement Gram determinant factorization from any orthogonal decomposition `v + w = q`
with `v ∈ Submodule.span R (Set.range p)` and `w ∈ B.orthogonal (Submodule.span R (Set.range p))`
over a commutative ring `R`. -/
theorem gramDet_snoc_of_decomp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) {q v w : M}
    (hv : v ∈ Submodule.span R (Set.range p))
    (hw : w ∈ B.orthogonal (Submodule.span R (Set.range p))) (hq : v + w = q) :
    gramDet B (Fin.snoc p q) = gramDet B p * B w w := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨c, rfl⟩
  have hw_eq : w = q - ∑ k, c k • p k := eq_sub_of_add_eq' hq
  rw [← gramDet_snoc_sub_sum B p q c, ← hw_eq, gramDet_snoc_congr_blocks]
  have hzero₁₂ : (Matrix.of fun i (_ : Fin 1) ↦ B (p i) w) = 0 := by
    ext i _
    exact (mem_orthogonal_iff.mp hw) (p i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [hzero₁₂, Matrix.det_fromBlocks_zero₁₂, gramDet_def]
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ B w w).det = B w w := by
    rw [Matrix.det_unique]
    rfl
  rw [h1]

/-- Schur-complement Gram determinant factorization: when `gramDet B p ≠ 0` and `B` is symmetric on
a finite-dimensional space `V`, `gramDet B (Fin.snoc p q) =
  gramDet B p * B (orthPerp ...) (orthPerp ...)`. -/
theorem gramDet_snoc_eq_mul_orthPerp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsSymm)
    {n : ℕ} (p : Fin n → V) (hdet : gramDet B p ≠ 0) (q : V) :
    gramDet B (Fin.snoc p q) =
      gramDet B p * B (orthPerp hB p hdet q : V) (orthPerp hB p hdet q : V) :=
  gramDet_snoc_of_decomp B p (orthPar hB p hdet q).property
    (orthPerp_mem_orthogonal hB p hdet q) (orthPar_add_orthPerp hB p hdet q)

/-- Bordered Gram determinant shift identity: subtracting `a i • (b + q)` from each row
`p i + a i • q` leaves the Gram determinant unchanged and keeps `b + q` in the final slot. -/
theorem gramDet_snoc_shift {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : BilinForm R M) {n : ℕ} (p : Fin n → M) (a : Fin n → R) (b q : M) :
    gramDet B (Fin.snoc (fun i ↦ p i + a i • q) (b + q)) =
      gramDet B (Fin.snoc (fun i ↦ p i - a i • b) (b + q)) := by
  rw [gramDet_snoc_congr_blocks, gramDet_snoc_congr_blocks]
  let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
    Matrix.fromBlocks 1 0 (Matrix.of fun (_ : Fin 1) j ↦ -(a j)) 1
  have hUdet : U.det = 1 := by
    simp [U]
  have hsub : ∀ i : Fin n, p i - a i • b = (p i + a i • q) - a i • (b + q) := by
    intro i
    rw [smul_add]
    abel
  have hconj :
      Uᵀ * Matrix.fromBlocks (familyGramMatrix B (fun i ↦ p i + a i • q))
        (Matrix.of fun i _ ↦ B (p i + a i • q) (b + q))
        (Matrix.of fun _ j ↦ B (b + q) (p j + a j • q))
        (Matrix.of fun (_ _ : Fin 1) ↦ B (b + q) (b + q)) * U =
      Matrix.fromBlocks (familyGramMatrix B (fun i ↦ p i - a i • b))
        (Matrix.of fun i _ ↦ B (p i - a i • b) (b + q))
        (Matrix.of fun _ j ↦ B (b + q) (p j - a j • b))
        (Matrix.of fun (_ _ : Fin 1) ↦ B (b + q) (b + q)) := by
    simp only [U, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, zero_add]
    ext (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, familyGramMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul]
      rw [hsub i, hsub j]
      simp [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · fin_cases j
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_const, Finset.card_singleton, one_smul]
      rw [hsub i]
      simp [map_sub, map_smul, smul_eq_mul]
      ring
    · fin_cases i
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
        Finset.card_singleton, one_smul]
      rw [hsub j]
      simp [map_sub, map_smul, smul_eq_mul]
      ring
    · fin_cases i; fin_cases j
      simp
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet, one_mul, mul_one]

end BlockCongruence

end LinearMap.BilinForm
