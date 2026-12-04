module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.Matrix.PosDef

/-!
# Bordered Gram Determinants and Orthogonal Complement Projections

This module develops the theory of bordered Gram scalar matrices, bordered Gram cofactors, and
bordered Gram vectors $D(u; v_0, \dots, v_{n-1})$ in inner product spaces over `RCLike` fields,
together with their orthogonal-projection realization onto $(\mathrm{span}_{\mathbb{K}}\,v)^\perp$,
the appended-vector last-cofactor identity, reindexing and permutation invariance, and the
orthogonal-complement union projection stability criterion.

Because Mathlib's inner product `⟪x, y⟫_𝕜` is conjugate-linear in `x` and linear in `y` (so that
papers taking $\langle x, y\rangle_{\mathrm{lin}}$ linear in the first slot satisfy
$\langle x, y\rangle_{\mathrm{lin}} = \langle y, x\rangle_{\mathbb{K}}$), the bordered scalar matrix
`PaperLib.InnerProductSpace.borderedGramScalarMatrix 𝕜 w u v` has $(p, q)$ entry
`⟪Fin.cons w v q, Fin.cons u v p⟫_𝕜` and lower-right block `(Matrix.gram 𝕜 v)ᵀ`.

## Main declarations

* `PaperLib.InnerProductSpace.borderedGramScalarMatrix`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_def`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_apply`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_zero_zero`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_zero_succ`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_succ_zero`,
  `PaperLib.InnerProductSpace.borderedGramScalarMatrix_succ_succ`,
  `PaperLib.InnerProductSpace.submatrix_succ_borderedGramScalarMatrix`: bordered $(n + 1) \times
  (n + 1)$ scalar matrix and block entry API.
* `PaperLib.InnerProductSpace.borderedGramCoeff`,
  `PaperLib.InnerProductSpace.borderedGramCoeff_def`,
  `PaperLib.InnerProductSpace.borderedGramCoeff_eq_cofactor`,
  `PaperLib.InnerProductSpace.borderedGram`, `PaperLib.InnerProductSpace.borderedGram_def`,
  `PaperLib.InnerProductSpace.borderedGram_zero`, `PaperLib.InnerProductSpace.borderedGram_one`:
  bordered Gram cofactor coefficients and bordered Gram vector $D(u; v)$.
* `PaperLib.InnerProductSpace.inner_borderedGram_eq_det`,
  `PaperLib.InnerProductSpace.inner_self_borderedGram`,
  `PaperLib.InnerProductSpace.inner_borderedGram_self`,
  `PaperLib.InnerProductSpace.borderedGram_mem_orthogonal`,
  `PaperLib.InnerProductSpace.borderedGram_mem_span_insert`,
  `PaperLib.InnerProductSpace.borderedGram_sub_det_smul_mem_span`,
  `PaperLib.InnerProductSpace.det_smul_sub_borderedGram_mem_span`,
  `PaperLib.InnerProductSpace.borderedGram_eq_zero_of_mem_span`,
  `PaperLib.InnerProductSpace.borderedGram_eq_zero_of_not_linearIndependent`: scalar determinant
  pairing, linearity in $u$, span decompositions, orthogonality to generators, and vanishing under
  linear dependence.
* `PaperLib.InnerProductSpace.instHasOrthogonalProjectionSpanRangeOfFinite`,
  `PaperLib.InnerProductSpace.re_det_gram_pos_of_linearIndependent`,
  `PaperLib.InnerProductSpace.det_gram_ne_zero_of_linearIndependent`,
  `PaperLib.InnerProductSpace.inv_det_gram_smul_borderedGram_eq_starProjection`,
  `PaperLib.InnerProductSpace.borderedGram_eq_det_gram_smul_starProjection`,
  `PaperLib.InnerProductSpace.norm_borderedGram`,
  `PaperLib.InnerProductSpace.starProjection_span_range_eq_sum_borderedGramCoeff`: orthogonal
  projection formulas in general normed inner product spaces without ambient completeness.
* `PaperLib.InnerProductSpace.borderedGramCoeff_snoc_last`: appended-vector last-cofactor identity
  on `Fin.snoc v w` for all $n \in \mathbb{N}$.
* `PaperLib.InnerProductSpace.borderedGram_comp_equiv`,
  `PaperLib.InnerProductSpace.borderedGram_comp_perm`,
  `PaperLib.InnerProductSpace.borderedGramCoeff_comp_equiv_of_linearIndependent`: reindexing and
  permutation invariance.
* `PaperLib.InnerProductSpace.starProjection_orthogonal_sup_eq_iff`,
  `PaperLib.InnerProductSpace.starProjection_orthogonal_span_union_eq_iff`,
  `PaperLib.InnerProductSpace.starProjection_orthogonal_span_union_eq_iff'`: projection stability
  under enlarging orthogonal complements of submodules and sets.
* `PaperLib.InnerProductSpace.exists_linearIndependent_borderedGram_ne_zero_fin_three`,
  `PaperLib.InnerProductSpace.exists_not_linearIndependent_borderedGram_eq_zero_fin_three`,
  `PaperLib.InnerProductSpace.exists_starProjection_orthogonal_span_union_eq_fin_three`,
  `PaperLib.InnerProductSpace.exists_starProjection_orthogonal_span_union_ne_fin_three`:
  domain-authentic positive and negative witnesses on `EuclideanSpace ℂ (Fin 3)`.
-/

public section

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace PaperLib.InnerProductSpace

/-! ### Section 1: Bordered Gram Scalar Matrix -/

section Inner
variable {𝕜 E : Type*} [Inner 𝕜 E]

variable (𝕜) in
/-- The $(n + 1) \times (n + 1)$ bordered Gram scalar matrix $B(w, u; v)$ with $(0, 0)$ entry
$\langle w, u\rangle_{\mathbb{K}}$, remaining top-row entries $\langle v_j, u\rangle_{\mathbb{K}}$,
remaining left-column entries $\langle w, v_i\rangle_{\mathbb{K}}$, and lower-right $n \times n$
block $(\langle v_j, v_i\rangle_{\mathbb{K}})_{i, j} = G(v)^\top$. -/
def borderedGramScalarMatrix {n : ℕ} (w u : E) (v : Fin n → E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun i j ↦ ⟪Fin.cons (α := fun _ ↦ E) w v j, Fin.cons (α := fun _ ↦ E) u v i⟫_𝕜

/-- Definitional formula for `PaperLib.InnerProductSpace.borderedGramScalarMatrix`. -/
theorem borderedGramScalarMatrix_def {n : ℕ} (w u : E) (v : Fin n → E) :
    borderedGramScalarMatrix 𝕜 w u v =
      Matrix.of fun i j ↦
        ⟪Fin.cons (α := fun _ ↦ E) w v j, Fin.cons (α := fun _ ↦ E) u v i⟫_𝕜 := by
  rfl

/-- Uniform entry formula for `PaperLib.InnerProductSpace.borderedGramScalarMatrix` in terms of
`Fin.cons`. -/
theorem borderedGramScalarMatrix_apply {n : ℕ} (w u : E) (v : Fin n → E) (i j : Fin (n + 1)) :
    borderedGramScalarMatrix 𝕜 w u v i j =
      ⟪Fin.cons (α := fun _ ↦ E) w v j, Fin.cons (α := fun _ ↦ E) u v i⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem borderedGramScalarMatrix_zero_zero {n : ℕ} (w u : E) (v : Fin n → E) :
    borderedGramScalarMatrix 𝕜 w u v 0 0 = ⟪w, u⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem borderedGramScalarMatrix_zero_succ {n : ℕ} (w u : E) (v : Fin n → E) (j : Fin n) :
    borderedGramScalarMatrix 𝕜 w u v 0 j.succ = ⟪v j, u⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem borderedGramScalarMatrix_succ_zero {n : ℕ} (w u : E) (v : Fin n → E) (i : Fin n) :
    borderedGramScalarMatrix 𝕜 w u v i.succ 0 = ⟪w, v i⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem borderedGramScalarMatrix_succ_succ {n : ℕ} (w u : E) (v : Fin n → E) (i j : Fin n) :
    borderedGramScalarMatrix 𝕜 w u v i.succ j.succ = ⟪v j, v i⟫_𝕜 := by
  rfl

@[simp, grind =]
theorem submatrix_succ_borderedGramScalarMatrix {n : ℕ} (w u : E) (v : Fin n → E) :
    (borderedGramScalarMatrix 𝕜 w u v).submatrix Fin.succ Fin.succ = (Matrix.gram 𝕜 v)ᵀ := by
  ext i j
  rfl

end Inner

/-! ### Section 2: Bordered Gram Cofactors, Vector, Pairing, and Appended Cofactor Identity -/

section SemiInnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- The $(i + 1, 0)$ cofactor of `borderedGramScalarMatrix`, giving the scalar coefficient of $v_i$
in the bordered Gram vector $D(u; v_0, \dots, v_{n-1})$. -/
def borderedGramCoeff {n : ℕ} (u : E) (v : Fin n → E) (i : Fin n) : 𝕜 :=
  (-1 : 𝕜) ^ ((i : ℕ) + 1) *
    ((borderedGramScalarMatrix 𝕜 (0 : E) u v).submatrix i.succ.succAbove Fin.succ).det

/-- Definitional formula for `PaperLib.InnerProductSpace.borderedGramCoeff`. -/
theorem borderedGramCoeff_def {n : ℕ} (u : E) (v : Fin n → E) (i : Fin n) :
    borderedGramCoeff 𝕜 u v i =
      (-1 : 𝕜) ^ ((i : ℕ) + 1) *
        ((borderedGramScalarMatrix 𝕜 (0 : E) u v).submatrix i.succ.succAbove Fin.succ).det := by
  rfl

/-- Replacing the placeholder vector `0` in `borderedGramCoeff` by any `w : E` leaves the cofactor
unchanged, because column `0` is removed by `Fin.succ`. -/
theorem borderedGramCoeff_eq_cofactor {n : ℕ} (w u : E) (v : Fin n → E) (i : Fin n) :
    borderedGramCoeff 𝕜 u v i =
      (-1 : 𝕜) ^ ((i : ℕ) + 1) *
        ((borderedGramScalarMatrix 𝕜 w u v).submatrix i.succ.succAbove Fin.succ).det := by
  rw [borderedGramCoeff_def]
  congr 2

@[simp, grind =]
theorem borderedGramCoeff_zero_left {n : ℕ} (v : Fin n → E) (i : Fin n) :
    borderedGramCoeff 𝕜 (0 : E) v i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  rw [borderedGramCoeff_def,
    Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun c ↦ by
      simp [borderedGramScalarMatrix_apply],
    mul_zero]

/-- For each index $i$, the cofactor $u \mapsto c_i(u; v)$ is additive in $u$. -/
theorem borderedGramCoeff_add_left {n : ℕ} (u₁ u₂ : E) (v : Fin n → E) (i : Fin n) :
    borderedGramCoeff 𝕜 (u₁ + u₂) v i =
      borderedGramCoeff 𝕜 u₁ v i + borderedGramCoeff 𝕜 u₂ v i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let M : E → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := fun u ↦
    (borderedGramScalarMatrix 𝕜 (0 : E) u v).submatrix i.succ.succAbove Fin.succ
  have hsub (u₁' u₂' : E) (c : Fin (m + 1)) :
      (M u₁').submatrix Fin.succ c.succAbove = (M u₂').submatrix Fin.succ c.succAbove := by
    ext r s
    simp [M, borderedGramScalarMatrix_apply]
  have hrow (u : E) (c : Fin (m + 1)) : M u 0 c = ⟪v c, u⟫_𝕜 := by
    simp [M, borderedGramScalarMatrix_apply]
  simp only [borderedGramCoeff_def, show ∀ u,
    (borderedGramScalarMatrix 𝕜 (0 : E) u v).submatrix i.succ.succAbove Fin.succ = M u from
      fun _ ↦ rfl]
  rw [← mul_add, Matrix.det_succ_row_zero (M (u₁ + u₂)), Matrix.det_succ_row_zero (M u₁),
    Matrix.det_succ_row_zero (M u₂), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hrow, hrow, hrow, inner_add_right, hsub (u₁ + u₂) u₁ c, hsub u₂ u₁ c]
  ring

/-- For each index $i$, the cofactor $u \mapsto c_i(u; v)$ is $\mathbb{K}$-homogeneous in $u$. -/
theorem borderedGramCoeff_smul_left {n : ℕ} (a : 𝕜) (u : E) (v : Fin n → E) (i : Fin n) :
    borderedGramCoeff 𝕜 (a • u) v i = a * borderedGramCoeff 𝕜 u v i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let M : E → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := fun x ↦
    (borderedGramScalarMatrix 𝕜 (0 : E) x v).submatrix i.succ.succAbove Fin.succ
  have hsub (c : Fin (m + 1)) :
      (M (a • u)).submatrix Fin.succ c.succAbove = (M u).submatrix Fin.succ c.succAbove := by
    ext r s
    simp [M, borderedGramScalarMatrix_apply]
  have hrow (x : E) (c : Fin (m + 1)) : M x 0 c = ⟪v c, x⟫_𝕜 := by
    simp [M, borderedGramScalarMatrix_apply]
  simp only [borderedGramCoeff_def, show ∀ x,
    (borderedGramScalarMatrix 𝕜 (0 : E) x v).submatrix i.succ.succAbove Fin.succ = M x from
      fun _ ↦ rfl]
  rw [Matrix.det_succ_row_zero (M (a • u)), Matrix.det_succ_row_zero (M u), mul_left_comm,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hrow, hrow, inner_smul_right, hsub c]
  ring

@[simp, grind =]
theorem borderedGramCoeff_singleton (u v₀ : E) :
    borderedGramCoeff 𝕜 u ![v₀] 0 = -⟪v₀, u⟫_𝕜 := by
  simp [borderedGramCoeff_def, borderedGramScalarMatrix_apply]

variable (𝕜) in
/-- The bordered Gram vector $D(u; v_0, \dots, v_{n-1})$, defined by cofactor expansion along the
vector column $(u, v_0, \dots, v_{n-1})^\top$:
$(\det G(v)) u + \sum_{i=0}^{n-1} c_i(u; v) v_i$. -/
def borderedGram {n : ℕ} (u : E) (v : Fin n → E) : E :=
  (Matrix.gram 𝕜 v).det • u + ∑ i : Fin n, borderedGramCoeff 𝕜 u v i • v i

/-- Definitional expansion of `PaperLib.InnerProductSpace.borderedGram`. -/
theorem borderedGram_def {n : ℕ} (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u v =
      (Matrix.gram 𝕜 v).det • u + ∑ i : Fin n, borderedGramCoeff 𝕜 u v i • v i := by
  rfl

@[simp, grind =]
theorem borderedGram_zero (u : E) (v : Fin 0 → E) :
    borderedGram 𝕜 u v = u := by
  simp [borderedGram_def]

/-- Explicit two-row evaluation $D(u; v_0) = \langle v_0, v_0\rangle_{\mathbb{K}} u -
\langle v_0, u\rangle_{\mathbb{K}} v_0$. -/
theorem borderedGram_one (u v₀ : E) :
    borderedGram 𝕜 u ![v₀] = ⟪v₀, v₀⟫_𝕜 • u - ⟪v₀, u⟫_𝕜 • v₀ := by
  simp [borderedGram_def, sub_eq_add_neg]

@[simp, grind =]
theorem borderedGram_zero_left {n : ℕ} (v : Fin n → E) :
    borderedGram 𝕜 (0 : E) v = 0 := by
  simp [borderedGram_def]

/-- The bordered Gram vector $u \mapsto D(u; v)$ is additive in $u$. -/
theorem borderedGram_add_left {n : ℕ} (u₁ u₂ : E) (v : Fin n → E) :
    borderedGram 𝕜 (u₁ + u₂) v = borderedGram 𝕜 u₁ v + borderedGram 𝕜 u₂ v := by
  simp only [borderedGram_def, smul_add, borderedGramCoeff_add_left, add_smul,
    Finset.sum_add_distrib]
  abel

/-- The bordered Gram vector $u \mapsto D(u; v)$ is $\mathbb{K}$-homogeneous in $u$. -/
theorem borderedGram_smul_left {n : ℕ} (a : 𝕜) (u : E) (v : Fin n → E) :
    borderedGram 𝕜 (a • u) v = a • borderedGram 𝕜 u v := by
  simp only [borderedGram_def, smul_add, Finset.smul_sum, borderedGramCoeff_smul_left, mul_smul]
  rw [smul_comm]

/-- For every test vector $w \in E$, the inner product $\langle w, D(u; v)\rangle_{\mathbb{K}}$
equals the determinant of `borderedGramScalarMatrix 𝕜 w u v`. -/
theorem inner_borderedGram_eq_det {n : ℕ} (w u : E) (v : Fin n → E) :
    ⟪w, borderedGram 𝕜 u v⟫_𝕜 = (borderedGramScalarMatrix 𝕜 w u v).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero, submatrix_succ_borderedGramScalarMatrix, Matrix.det_transpose,
    borderedGramScalarMatrix_zero_zero, borderedGram_def, inner_add_right, inner_smul_right,
    inner_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, Fin.val_succ, borderedGramCoeff_eq_cofactor w u v i,
      borderedGramScalarMatrix_succ_zero]
    ring

@[simp]
theorem inner_self_borderedGram {n : ℕ} (u : E) (v : Fin n → E) (j : Fin n) :
    ⟪v j, borderedGram 𝕜 u v⟫_𝕜 = 0 := by
  rw [inner_borderedGram_eq_det]
  exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j) fun i ↦ by
    simp [borderedGramScalarMatrix_apply]

@[simp]
theorem inner_borderedGram_self {n : ℕ} (u : E) (v : Fin n → E) (j : Fin n) :
    ⟪borderedGram 𝕜 u v, v j⟫_𝕜 = 0 :=
  inner_eq_zero_symm.mpr (inner_self_borderedGram u v j)

/-- Every vector in the linear span of $v_0, \dots, v_{n-1}$ is orthogonal to $D(u; v)$. -/
theorem inner_mem_span_borderedGram {n : ℕ} {w : E} (u : E) {v : Fin n → E}
    (hw : w ∈ Submodule.span 𝕜 (Set.range v)) :
    ⟪w, borderedGram 𝕜 u v⟫_𝕜 = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hw
  simp [sum_inner, inner_smul_left]

/-- The bordered Gram vector $D(u; v)$ lies in $\mathrm{span}_{\mathbb{K}}(\{u\} \cup
\mathrm{range}(v))$. -/
theorem borderedGram_mem_span_insert {n : ℕ} (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u v ∈ Submodule.span 𝕜 (insert u (Set.range v)) := by
  rw [borderedGram_def]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _))) ?_
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u ⟨i, rfl⟩))

/-- Subtracting $(\det G(v)) u$ from $D(u; v)$ yields a $\mathbb{K}$-linear combination of
$v_0, \dots, v_{n-1}$. -/
theorem borderedGram_sub_det_smul_mem_span {n : ℕ} (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u v - (Matrix.gram 𝕜 v).det • u ∈ Submodule.span 𝕜 (Set.range v) := by
  rw [borderedGram_def, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The difference $(\det G(v)) u - D(u; v)$ belongs to
$\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v))$. -/
theorem det_smul_sub_borderedGram_mem_span {n : ℕ} (u : E) (v : Fin n → E) :
    (Matrix.gram 𝕜 v).det • u - borderedGram 𝕜 u v ∈ Submodule.span 𝕜 (Set.range v) := by
  rw [← neg_sub]
  exact Submodule.neg_mem _ (borderedGram_sub_det_smul_mem_span u v)

/-- For any $u, w \in E$ and any tuple $v : \mathrm{Fin}\,n \to E$, the cofactor coefficient of the
last vector $w$ in $D(u; \mathrm{snoc}(v, w))$ equals $-\langle w, D(u; v)\rangle_{\mathbb{K}}$. -/
@[simp, grind =]
theorem borderedGramCoeff_snoc_last {n : ℕ} (u : E) (v : Fin n → E) (w : E) :
    borderedGramCoeff 𝕜 u (Fin.snoc v w) (Fin.last n) = -⟪w, borderedGram 𝕜 u v⟫_𝕜 := by
  have hsub :
      (borderedGramScalarMatrix 𝕜 (0 : E) u (Fin.snoc v w)).submatrix
          (Fin.last n).succ.succAbove Fin.succ =
        (borderedGramScalarMatrix 𝕜 w u v).submatrix id (finRotate (n + 1)) := by
    ext r c
    have hrow :
        Fin.cons (α := fun _ ↦ E) u (Fin.snoc (α := fun _ ↦ E) v w)
          ((Fin.last n).succ.succAbove r) = Fin.cons (α := fun _ ↦ E) u v r := by
      have := congrFun (Fin.cons_comp_succ_succAbove u (Fin.snoc v w) (Fin.last n)) r
      simpa only [Function.comp_apply, Fin.removeNth_last, Fin.init_snoc] using this
    simp only [Matrix.submatrix_apply, borderedGramScalarMatrix_apply, Fin.cons_succ, id_eq]
    rw [hrow, Fin.snoc_eq_cons_rotate]
  rw [borderedGramCoeff_def, hsub, Matrix.det_permute', _root_.sign_finRotate,
    Nat.add_sub_cancel, Fin.val_last, ← inner_borderedGram_eq_det]
  push_cast
  rw [← mul_assoc, ← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
  simp

end SemiInnerProductSpace

/-! ### Section 3: Orthogonal Projection Formulas and Reindexing Invariance -/

section NormedInnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem starProjection_congr {K₁ K₂ : Submodule 𝕜 E}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

/-- The span of any finite-indexed family in a normed inner product space is finite-dimensional and
hence complete, so both it and its orthogonal complement admit orthogonal projections without
assuming ambient completeness of $E$. -/
scoped instance instHasOrthogonalProjectionSpanRangeOfFinite {ι : Type*} [Finite ι] (v : ι → E) :
    (Submodule.span 𝕜 (Set.range v)).HasOrthogonalProjection := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range v)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have : CompleteSpace (Submodule.span 𝕜 (Set.range v)) :=
    FiniteDimensional.completeSpace 𝕜 (Submodule.span 𝕜 (Set.range v))
  infer_instance

/-- The bordered Gram vector $D(u; v)$ belongs to
$(\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v)))^\perp$. -/
theorem borderedGram_mem_orthogonal {n : ℕ} (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u v ∈ (Submodule.span 𝕜 (Set.range v))ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hw ↦ inner_mem_span_borderedGram u hw

/-- Whenever $u$ lies in $\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v))$, the bordered Gram vector
$D(u; v)$ vanishes. -/
theorem borderedGram_eq_zero_of_mem_span {n : ℕ} {u : E} {v : Fin n → E}
    (hu : u ∈ Submodule.span 𝕜 (Set.range v)) :
    borderedGram 𝕜 u v = 0 := by
  have hmem : borderedGram 𝕜 u v ∈ Submodule.span 𝕜 (Set.range v) := by
    have h := Submodule.add_mem _ (borderedGram_sub_det_smul_mem_span u v)
      (Submodule.smul_mem _ (Matrix.gram 𝕜 v).det hu)
    simpa only [sub_add_cancel] using h
  exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ hmem
    (borderedGram_mem_orthogonal u v)

@[simp]
theorem borderedGram_apply_self {n : ℕ} (v : Fin n → E) (j : Fin n) :
    borderedGram 𝕜 (v j) v = 0 :=
  borderedGram_eq_zero_of_mem_span (Submodule.subset_span ⟨j, rfl⟩)

/-- If the tuple $v : \mathrm{Fin}\,n \to E$ is not $\mathbb{K}$-linearly independent, then
$D(u; v) = 0$ for every $u \in E$. -/
theorem borderedGram_eq_zero_of_not_linearIndependent {n : ℕ} (u : E) {v : Fin n → E}
    (hv : ¬ LinearIndependent 𝕜 v) :
    borderedGram 𝕜 u v = 0 := by
  have hdet : (Matrix.gram 𝕜 v).det = 0 := by
    by_contra hne
    exact hv ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜)).mp hne)
  have hmem : borderedGram 𝕜 u v ∈ Submodule.span 𝕜 (Set.range v) := by
    simpa [hdet] using borderedGram_sub_det_smul_mem_span (𝕜 := 𝕜) u v
  exact Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ hmem
    (borderedGram_mem_orthogonal u v)

/-- For any $\mathbb{K}$-linearly independent finite family $v : \iota \to E$ in a normed inner
product space, the Gram determinant $\det G(v)$ has strictly positive real part. -/
theorem re_det_gram_pos_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}
    (hv : LinearIndependent 𝕜 v) :
    0 < RCLike.re (Matrix.gram 𝕜 v).det := by
  have hpd := Matrix.posDef_gram_of_linearIndependent hv
  rw [hpd.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i

/-- For any $\mathbb{K}$-linearly independent finite family $v : \iota \to E$ in a normed inner
product space, the Gram determinant $\det G(v)$ is nonzero. -/
theorem det_gram_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}
    (hv : LinearIndependent 𝕜 v) :
    (Matrix.gram 𝕜 v).det ≠ 0 := by
  intro hzero
  have hpos := re_det_gram_pos_of_linearIndependent hv
  simp [hzero] at hpos

/-- For any $\mathbb{K}$-linearly independent tuple $v : \mathrm{Fin}\,n \to E$ in a normed inner
product space $E$, normalizing $D(u; v)$ by $(\det G(v))^{-1}$ gives the orthogonal projection of
$u$ onto $(\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v)))^\perp$. -/
theorem inv_det_gram_smul_borderedGram_eq_starProjection {n : ℕ} (u : E) {v : Fin n → E}
    (hv : LinearIndependent 𝕜 v) :
    ((Matrix.gram 𝕜 v).det)⁻¹ • borderedGram 𝕜 u v =
      (Submodule.span 𝕜 (Set.range v))ᗮ.starProjection u := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.smul_mem _ _ (borderedGram_mem_orthogonal u v)
  · apply Submodule.le_orthogonal_orthogonal
    have hdet := det_gram_ne_zero_of_linearIndependent hv
    have hrewrite :
        u - ((Matrix.gram 𝕜 v).det)⁻¹ • borderedGram 𝕜 u v =
          ((Matrix.gram 𝕜 v).det)⁻¹ • ((Matrix.gram 𝕜 v).det • u - borderedGram 𝕜 u v) := by
      rw [smul_sub, inv_smul_smul₀ hdet]
    rw [hrewrite]
    exact Submodule.smul_mem _ _ (det_smul_sub_borderedGram_mem_span u v)

/-- For every tuple $v : \mathrm{Fin}\,n \to E$ in a normed inner product space $E$ (whether
linearly independent or not), $D(u; v)$ equals $\det G(v)$ times the orthogonal projection of $u$
onto $(\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v)))^\perp$. -/
theorem borderedGram_eq_det_gram_smul_starProjection {n : ℕ} (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u v =
      (Matrix.gram 𝕜 v).det • (Submodule.span 𝕜 (Set.range v))ᗮ.starProjection u := by
  by_cases hv : LinearIndependent 𝕜 v
  · rw [← inv_det_gram_smul_borderedGram_eq_starProjection u hv,
      smul_inv_smul₀ (det_gram_ne_zero_of_linearIndependent hv)]
  · have hdet : (Matrix.gram 𝕜 v).det = 0 := by
      by_contra hne
      exact hv ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜)).mp hne)
    rw [borderedGram_eq_zero_of_not_linearIndependent u hv, hdet, zero_smul]

/-- Norm identity for the bordered Gram vector:
$\lVert D(u; v)\rVert = \mathrm{Re}(\det G(v)) \cdot
\lVert P_{(\mathrm{span}\,v)^\perp} u\rVert$. -/
theorem norm_borderedGram {n : ℕ} (u : E) (v : Fin n → E) :
    ‖borderedGram 𝕜 u v‖ =
      RCLike.re (Matrix.gram 𝕜 v).det *
        ‖(Submodule.span 𝕜 (Set.range v))ᗮ.starProjection u‖ := by
  by_cases hv : LinearIndependent 𝕜 v
  · have hpd := Matrix.posDef_gram_of_linearIndependent hv
    have hreal : ((RCLike.re (Matrix.gram 𝕜 v).det : ℝ) : 𝕜) = (Matrix.gram 𝕜 v).det := by
      rw [hpd.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    have hpos := re_det_gram_pos_of_linearIndependent hv
    rw [borderedGram_eq_det_gram_smul_starProjection, norm_smul]
    conv_lhs => rw [← hreal]
    rw [RCLike.norm_ofReal, abs_of_pos hpos]
  · have hdet : (Matrix.gram 𝕜 v).det = 0 := by
      by_contra hne
      exact hv ((Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜)).mp hne)
    simp [borderedGram_eq_zero_of_not_linearIndependent u hv, hdet]

/-- Explicit Gram-cofactor expansion of the orthogonal projection onto
$\mathrm{span}_{\mathbb{K}}(\mathrm{range}(v))$ when $v$ is $\mathbb{K}$-linearly independent. -/
theorem starProjection_span_range_eq_sum_borderedGramCoeff {n : ℕ} (u : E) {v : Fin n → E}
    (hv : LinearIndependent 𝕜 v) :
    (Submodule.span 𝕜 (Set.range v)).starProjection u =
      -((Matrix.gram 𝕜 v).det)⁻¹ • ∑ i : Fin n, borderedGramCoeff 𝕜 u v i • v i := by
  have hdet := det_gram_ne_zero_of_linearIndependent hv
  have horth := inv_det_gram_smul_borderedGram_eq_starProjection u hv
  rw [Submodule.starProjection_orthogonal_val] at horth
  rw [show (Submodule.span 𝕜 (Set.range v)).starProjection u =
      u - (u - (Submodule.span 𝕜 (Set.range v)).starProjection u) by abel,
    ← horth, borderedGram_def, smul_add, inv_smul_smul₀ hdet, sub_add_cancel_left, neg_smul]

/-- Reindexing invariance of the bordered Gram vector: for any bijection
$e : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,n$, $D(u; v \circ e) = D(u; v)$. -/
theorem borderedGram_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u (v ∘ e) = borderedGram 𝕜 u v := by
  have hdet : (Matrix.gram 𝕜 (v ∘ e)).det = (Matrix.gram 𝕜 v).det :=
    Matrix.det_submatrix_equiv_self e (Matrix.gram 𝕜 v)
  have hspan :
      (Submodule.span 𝕜 (Set.range (v ∘ e)))ᗮ = (Submodule.span 𝕜 (Set.range v))ᗮ := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  rw [borderedGram_eq_det_gram_smul_starProjection,
    borderedGram_eq_det_gram_smul_starProjection, hdet,
    DFunLike.congr_fun (starProjection_congr hspan) u]

/-- Permutation invariance of the bordered Gram vector under any $\sigma \in S_n$. -/
@[simp, grind =]
theorem borderedGram_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : E) (v : Fin n → E) :
    borderedGram 𝕜 u (v ∘ σ) = borderedGram 𝕜 u v :=
  borderedGram_comp_equiv σ u v

/-- Equivariance of the bordered Gram cofactor coefficients under a bijection
$e : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,n$ when $v$ is $\mathbb{K}$-linearly independent. -/
theorem borderedGramCoeff_comp_equiv_of_linearIndependent {m n : ℕ} (e : Fin m ≃ Fin n) (u : E)
    {v : Fin n → E} (hv : LinearIndependent 𝕜 v) (i : Fin m) :
    borderedGramCoeff 𝕜 u (v ∘ e) i = borderedGramCoeff 𝕜 u v (e i) := by
  have heq := borderedGram_comp_equiv (𝕜 := 𝕜) e u v
  have hdet : (Matrix.gram 𝕜 (v ∘ e)).det = (Matrix.gram 𝕜 v).det :=
    Matrix.det_submatrix_equiv_self e (Matrix.gram 𝕜 v)
  rw [borderedGram_def, borderedGram_def, hdet, add_right_inj] at heq
  have hsum :
      ∑ j : Fin n, borderedGramCoeff 𝕜 u (v ∘ e) (e.symm j) • v j =
        ∑ j : Fin n, borderedGramCoeff 𝕜 u v j • v j := by
    rw [← Equiv.sum_comp e.symm] at heq
    simpa [Function.comp_apply] using heq
  have hlin := Fintype.linearIndependent_iff.mp hv
    (fun j ↦ borderedGramCoeff 𝕜 u (v ∘ e) (e.symm j) - borderedGramCoeff 𝕜 u v j)
    (by simp [sub_smul, Finset.sum_sub_distrib, hsum]) (e i)
  simpa [sub_eq_zero] using hlin

/-- Submodule form of orthogonal-complement union projection stability: if $K^\perp$ and
$(K \sqcup L)^\perp$ admit orthogonal projections, then $P_{(K \sqcup L)^\perp} v = P_{K^\perp} v$
if and only if $P_{K^\perp} v \in L^\perp$. -/
theorem starProjection_orthogonal_sup_eq_iff {K L : Submodule 𝕜 E}
    [Kᗮ.HasOrthogonalProjection] [(K ⊔ L)ᗮ.HasOrthogonalProjection] (v : E) :
    (K ⊔ L)ᗮ.starProjection v = Kᗮ.starProjection v ↔ Kᗮ.starProjection v ∈ Lᗮ := by
  constructor
  · intro h
    have hmem : (K ⊔ L)ᗮ.starProjection v ∈ Kᗮ ⊓ Lᗮ := by
      rw [Submodule.inf_orthogonal (𝕜 := 𝕜)]
      exact (K ⊔ L)ᗮ.starProjection_apply_mem v
    exact (h ▸ hmem).2
  · intro hL
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [← Submodule.inf_orthogonal (𝕜 := 𝕜)]
      exact ⟨Kᗮ.starProjection_apply_mem v, hL⟩
    · exact Submodule.orthogonal_orthogonal_monotone le_sup_left
        (Kᗮ.sub_starProjection_mem_orthogonal v)

end NormedInnerProductSpace

/-! ### Section 4: Hilbert-Space Set-Union Projection Stability -/

section HilbertSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- In a Hilbert space $E$, for any subsets $M, N \subseteq E$ and any vector $v \in E$, the
orthogonal projections of $v$ onto $(\mathrm{span}_{\mathbb{K}}(M \cup N))^\perp$ and
$(\mathrm{span}_{\mathbb{K}}\,M)^\perp$ coincide if and only if
$\langle w, P_{(\mathrm{span}\,M)^\perp} v\rangle_{\mathbb{K}} = 0$ for all $w \in N$. -/
theorem starProjection_orthogonal_span_union_eq_iff (M N : Set E) (v : E) :
    (Submodule.span 𝕜 (M ∪ N))ᗮ.starProjection v = (Submodule.span 𝕜 M)ᗮ.starProjection v ↔
      ∀ w ∈ N, ⟪w, (Submodule.span 𝕜 M)ᗮ.starProjection v⟫_𝕜 = 0 := by
  have hcongr :
      (Submodule.span 𝕜 (M ∪ N))ᗮ.starProjection v =
        (Submodule.span 𝕜 M ⊔ Submodule.span 𝕜 N)ᗮ.starProjection v :=
    DFunLike.congr_fun (starProjection_congr (by rw [Submodule.span_union])) v
  rw [hcongr, starProjection_orthogonal_sup_eq_iff]
  constructor
  · intro h w hw
    exact (Submodule.mem_orthogonal _ _).mp h w (Submodule.subset_span hw)
  · intro h
    have hle : Submodule.span 𝕜 N ≤ (𝕜 ∙ (Submodule.span 𝕜 M)ᗮ.starProjection v)ᗮ :=
      Submodule.span_le.mpr fun w hw ↦
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h w hw)
    exact (Submodule.mem_orthogonal _ _).mpr fun x hx ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx)

/-- Symmetric inner-product orientation of `starProjection_orthogonal_span_union_eq_iff`. -/
theorem starProjection_orthogonal_span_union_eq_iff' (M N : Set E) (v : E) :
    (Submodule.span 𝕜 (M ∪ N))ᗮ.starProjection v = (Submodule.span 𝕜 M)ᗮ.starProjection v ↔
      ∀ w ∈ N, ⟪(Submodule.span 𝕜 M)ᗮ.starProjection v, w⟫_𝕜 = 0 := by
  simp_rw [starProjection_orthogonal_span_union_eq_iff, inner_eq_zero_symm]

end HilbertSpace

/-! ### Section 5: Domain-Authentic Positive and Negative Witnesses on $\mathbb{C}^3$ -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℂ (Fin 3)`: there exist $u \in \mathbb{C}^3$ and a
$\mathbb{C}$-linearly independent pair $v : \mathrm{Fin}\,2 \to \mathbb{C}^3$ with
`borderedGram ℂ u v ≠ 0`. -/
theorem exists_linearIndependent_borderedGram_ne_zero_fin_three :
    ∃ (u : EuclideanSpace ℂ (Fin 3)) (v : Fin 2 → EuclideanSpace ℂ (Fin 3)),
      LinearIndependent ℂ v ∧ borderedGram ℂ u v ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let v : Fin 2 → EuclideanSpace ℂ (Fin 3) := fun i ↦ b i.castSucc
  let u : EuclideanSpace ℂ (Fin 3) := b 2 + Complex.I • b 0
  have hon : Orthonormal ℂ v := b.orthonormal.comp _ (Fin.castSucc_injective 2)
  have hv : LinearIndependent ℂ v := hon.linearIndependent
  refine ⟨u, v, hv, ?_⟩
  intro hzero
  have hgram : Matrix.gram ℂ v = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr hon
  have hinner : ⟪b 2, borderedGram ℂ u v⟫_ℂ = 1 := by
    rw [borderedGram_def, hgram, Matrix.det_one, one_smul, Fin.sum_univ_two, inner_add_right,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp [u, v]
  rw [hzero, inner_zero_right] at hinner
  exact zero_ne_one hinner

/-- Negative witness on `EuclideanSpace ℂ (Fin 3)`: there exist $u \notin
\mathrm{span}_{\mathbb{C}}(\mathrm{range}(v))$ and a $\mathbb{C}$-linearly dependent pair of
nonzero vectors $v : \mathrm{Fin}\,2 \to \mathbb{C}^3$ with `borderedGram ℂ u v = 0`. -/
theorem exists_not_linearIndependent_borderedGram_eq_zero_fin_three :
    ∃ (u : EuclideanSpace ℂ (Fin 3)) (v : Fin 2 → EuclideanSpace ℂ (Fin 3)),
      (∀ i, v i ≠ 0) ∧ u ∉ Submodule.span ℂ (Set.range v) ∧
        ¬ LinearIndependent ℂ v ∧ borderedGram ℂ u v = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let v : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![b 0, Complex.I • b 0]
  let u : EuclideanSpace ℂ (Fin 3) := b 2
  have hb0_ne : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  have hv_ne : ∀ i : Fin 2, v i ≠ 0 := by
    intro i
    fin_cases i
    · simpa [v] using hb0_ne
    · simpa [v, smul_eq_zero, Complex.I_ne_zero] using hb0_ne
  have hu_not_mem : u ∉ Submodule.span ℂ (Set.range v) := by
    intro hu_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu_mem
    have h1 : ⟪b 2, u⟫_ℂ = 1 := b.inner_eq_one 2
    rw [← hc, Fin.sum_univ_two] at h1
    simp [v, inner_add_right, inner_smul_right] at h1
  have hnot_li : ¬ LinearIndependent ℂ v := by
    intro hli
    have h := Fintype.linearIndependent_iff.mp hli ![Complex.I, (-1 : ℂ)] (by
      rw [Fin.sum_univ_two]
      simp [v]) (1 : Fin 2)
    norm_num at h
  exact ⟨u, v, hv_ne, hu_not_mem, hnot_li, borderedGram_eq_zero_of_not_linearIndependent u hnot_li⟩

/-- Positive witness on `EuclideanSpace ℂ (Fin 3)` for
`starProjection_orthogonal_span_union_eq_iff`: enlarging $M$ by an independent set $N$ preserves a
nonzero orthogonal-complement projection whenever $P_{(\mathrm{span}\,M)^\perp} v \perp N$. -/
theorem exists_starProjection_orthogonal_span_union_eq_fin_three :
    ∃ (M N : Set (EuclideanSpace ℂ (Fin 3))) (v : EuclideanSpace ℂ (Fin 3)),
      Submodule.span ℂ M < Submodule.span ℂ (M ∪ N) ∧
        (Submodule.span ℂ M)ᗮ.starProjection v ≠ 0 ∧
        (Submodule.span ℂ (M ∪ N))ᗮ.starProjection v =
          (Submodule.span ℂ M)ᗮ.starProjection v := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let M : Set (EuclideanSpace ℂ (Fin 3)) := {b 0}
  let N : Set (EuclideanSpace ℂ (Fin 3)) := {b 1}
  let v : EuclideanSpace ℂ (Fin 3) := b 0 + b 2
  have hproj : (Submodule.span ℂ M)ᗮ.starProjection v = b 2 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [Submodule.mem_orthogonal]
      intro x hx
      rw [show Submodule.span ℂ M = ℂ ∙ b 0 by rfl, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      simp [inner_smul_left]
    · apply Submodule.le_orthogonal_orthogonal
      rw [show v - b 2 = b 0 by simp [v]]
      exact Submodule.subset_span (Set.mem_singleton (b 0))
  have hlt : Submodule.span ℂ M < Submodule.span ℂ (M ∪ N) := by
    refine lt_of_le_not_ge (Submodule.span_mono Set.subset_union_left) fun hge ↦ ?_
    have hb1_mem : b 1 ∈ Submodule.span ℂ M :=
      hge (Submodule.subset_span (Set.mem_union_right M (Set.mem_singleton (b 1))))
    rw [show Submodule.span ℂ M = ℂ ∙ b 0 by rfl, Submodule.mem_span_singleton] at hb1_mem
    obtain ⟨c, hc⟩ := hb1_mem
    have h := congrArg (fun x ↦ ⟪b 1, x⟫_ℂ) hc
    simp [inner_smul_right] at h
  refine ⟨M, N, v, hlt, ?_, ?_⟩
  · rw [hproj]
    exact b.orthonormal.ne_zero 2
  · rw [starProjection_orthogonal_span_union_eq_iff, hproj]
    rintro w rfl
    simp

/-- Negative witness on `EuclideanSpace ℂ (Fin 3)` for
`starProjection_orthogonal_span_union_eq_iff`: when $P_{(\mathrm{span}\,M)^\perp} v$ is not
orthogonal to $N$, the projections onto $(\mathrm{span}_{\mathbb{C}}(M \cup N))^\perp$ and
$(\mathrm{span}_{\mathbb{C}}\,M)^\perp$ differ. -/
theorem exists_starProjection_orthogonal_span_union_ne_fin_three :
    ∃ (M N : Set (EuclideanSpace ℂ (Fin 3))) (v : EuclideanSpace ℂ (Fin 3)),
      (Submodule.span ℂ (M ∪ N))ᗮ.starProjection v ≠
        (Submodule.span ℂ M)ᗮ.starProjection v := by
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let M : Set (EuclideanSpace ℂ (Fin 3)) := {b 0}
  let N : Set (EuclideanSpace ℂ (Fin 3)) := {b 1}
  let v : EuclideanSpace ℂ (Fin 3) := b 1 + b 2
  have hproj : (Submodule.span ℂ M)ᗮ.starProjection v = v := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [Submodule.mem_orthogonal]
      intro x hx
      rw [show Submodule.span ℂ M = ℂ ∙ b 0 by rfl, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      simp [v, inner_smul_left, inner_add_right]
    · simp
  refine ⟨M, N, v, ?_⟩
  rw [ne_eq, starProjection_orthogonal_span_union_eq_iff, hproj]
  intro hall
  have h := hall (b 1) (Set.mem_singleton (b 1))
  simp [v, inner_add_right] at h

end Witnesses

end PaperLib.InnerProductSpace
