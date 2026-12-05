module

public import PaperLib.Combinatorics.Permutation.MatrixPattern.Basic

/-!
# Dihedral Symmetries of Zero-One Matrix Patterns

Row and column reflections (`reflectRows`, `reflectCols`) and quarter- and half-turn rotations
(`rotate90CW`, `rotate90CCW`, `rotate180`) on finite `0`-`1` matrices
(`Matrix (Fin m) (Fin n) Bool`), together with involution/inverse identities, transpose
decompositions, and invariance laws for patterns, permutation matrices, matrix weights,
containment, avoidance, single-entry insertion, saturation, saturation numbers, and
horizontal/vertical/two-sided witnesses.

## Main definitions

* `reflectRows`, `reflectCols`, `rotate90CW`, `rotate90CCW`, `rotate180`: dihedral reflection and
  rotation operators on finite `0`-`1` matrices.

## Main results

* **Group identities and decompositions**: `reflectRows_reflectRows`, `reflectCols_reflectCols`,
  `rotate90CCW_rotate90CW`, `rotate90CW_rotate90CCW`, `rotate180_rotate180`,
  `reflectCols_reflectRows`, `rotate90CW_rotate90CW`, `rotate90CCW_rotate90CCW`,
  `rotate90CW_eq_transpose_reflectRows`, `rotate90CCW_eq_reflectRows_transpose`, and transpose
  commutation lemmas.
* **Preservation theorems**: `@[simp, grind =]` equivalences for `IsPattern`, `NoEmptyRowCol`,
  `IsPermMatrix`, `weight`, `Contains`, `Avoids`, `insertEntry`, `IsSaturated`, `sat`,
  `IsHorizontalWitness`, `IsVerticalWitness`, and `IsWitness`.

## References

* Z. Füredi and P. Hajnal, *Davenport-Schinzel theory of matrices*, Discrete Math. 103 (1992),
  233–251, DOI: `10.1016/0012-365x(92)90316-8`.
* A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley-Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004), 153–160, DOI: `10.1016/j.jcta.2004.04.002`.
* G. Tardos, *On 0-1 matrices and small excluded submatrices*, J. Combin. Theory Ser. A 111
  (2005), 266–288, DOI: `10.1016/j.jcta.2004.11.015`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge Univ. Press, 1991,
  DOI: `10.1017/cbo9781107325708`.
* S. Kitaev, *Patterns in Permutations and Words*, Springer, 2011,
  DOI: `10.1007/978-3-642-17333-2`.
-/

public section

namespace PaperLib.MatrixPattern

open scoped Matrix

section DihedralSymmetries

private def reflectOrderEmbedding {p m : ℕ} (r : Fin p ↪o Fin m) : Fin p ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i ↦ (r i.rev).rev)
    (fun _ _ hab ↦ Fin.rev_lt_rev.mpr (r.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hab)))

private theorem reflectOrderEmbedding_apply {p m : ℕ} (r : Fin p ↪o Fin m) (i : Fin p) :
    reflectOrderEmbedding r i = (r i.rev).rev := rfl

private theorem mk_sub_eq_rev {m : ℕ} (i : Fin m) (h : m - 1 - i.val < m) :
    (⟨m - 1 - i.val, h⟩ : Fin m) = i.rev := Fin.ext (by simp [Fin.val_rev]; omega)

/-- Reflect the rows of `M` vertically (`i ↦ m - 1 - i`). -/
@[expose]
def reflectRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ M ⟨m - 1 - i.val, by omega⟩ j

theorem reflectRows_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    reflectRows M = Matrix.of fun i j ↦ M ⟨m - 1 - i.val, by omega⟩ j := rfl

@[simp, grind =] theorem reflectRows_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) : reflectRows M i j = M ⟨m - 1 - i.val, by omega⟩ j := rfl

private theorem reflectRows_apply_rev {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) : reflectRows M i j = M i.rev j := by
  rw [reflectRows_apply, mk_sub_eq_rev]

/-- Reflect the columns of `M` horizontally (`j ↦ n - 1 - j`). -/
@[expose]
def reflectCols {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ M i ⟨n - 1 - j.val, by omega⟩

theorem reflectCols_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    reflectCols M = Matrix.of fun i j ↦ M i ⟨n - 1 - j.val, by omega⟩ := rfl

@[simp, grind =] theorem reflectCols_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) : reflectCols M i j = M i ⟨n - 1 - j.val, by omega⟩ := rfl

/-- Rotate an `m × n` matrix `90°` clockwise to an `n × m` matrix. -/
@[expose]
def rotate90CW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin n) (Fin m) Bool :=
  Matrix.of fun i j ↦ M ⟨m - 1 - j.val, by omega⟩ i

theorem rotate90CW_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CW M = Matrix.of fun i j ↦ M ⟨m - 1 - j.val, by omega⟩ i := rfl

@[simp, grind =] theorem rotate90CW_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin n) (j : Fin m) : rotate90CW M i j = M ⟨m - 1 - j.val, by omega⟩ i := rfl

private theorem rotate90CW_apply_rev {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin n) (j : Fin m) : rotate90CW M i j = M j.rev i := by
  rw [rotate90CW_apply, mk_sub_eq_rev]

/-- Rotate an `m × n` matrix `90°` counterclockwise to an `n × m` matrix. -/
@[expose]
def rotate90CCW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin n) (Fin m) Bool :=
  Matrix.of fun i j ↦ M j ⟨n - 1 - i.val, by omega⟩

theorem rotate90CCW_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CCW M = Matrix.of fun i j ↦ M j ⟨n - 1 - i.val, by omega⟩ := rfl

@[simp, grind =] theorem rotate90CCW_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin n) (j : Fin m) : rotate90CCW M i j = M j ⟨n - 1 - i.val, by omega⟩ := rfl

private theorem rotate90CCW_apply_rev {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin n) (j : Fin m) : rotate90CCW M i j = M j i.rev := by
  rw [rotate90CCW_apply, mk_sub_eq_rev]

/-- Rotate an `m × n` matrix by `180°`. -/
@[expose]
def rotate180 {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  reflectRows (reflectCols M)

theorem rotate180_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate180 M = reflectRows (reflectCols M) := rfl

@[simp, grind =] theorem rotate180_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    rotate180 M i j = M ⟨m - 1 - i.val, by omega⟩ ⟨n - 1 - j.val, by omega⟩ := rfl

@[simp, grind =] theorem reflectRows_reflectRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    reflectRows (reflectRows M) = M := by
  ext i j; rw [reflectRows_apply_rev, reflectRows_apply_rev, Fin.rev_rev]

@[simp, grind =] theorem reflectCols_reflectCols {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    reflectCols (reflectCols M) = M := by
  ext i j; simp only [reflectCols_apply, mk_sub_eq_rev, Fin.rev_rev]

@[simp, grind =] theorem rotate90CCW_rotate90CW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CCW (rotate90CW M) = M := by
  ext i j; rw [rotate90CCW_apply_rev, rotate90CW_apply_rev, Fin.rev_rev]

@[simp, grind =] theorem rotate90CW_rotate90CCW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CW (rotate90CCW M) = M := by
  ext i j; rw [rotate90CW_apply_rev, rotate90CCW_apply_rev, Fin.rev_rev]

@[simp, grind =] theorem rotate180_rotate180 {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate180 (rotate180 M) = M := by
  ext i j; simp only [rotate180_apply, mk_sub_eq_rev, Fin.rev_rev]

/-- Row and column reflections commute and compose to `rotate180`. -/
theorem reflectCols_reflectRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    reflectCols (reflectRows M) = rotate180 M := rfl

@[simp, grind =] theorem rotate90CW_rotate90CW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CW (rotate90CW M) = rotate180 M := rfl

@[simp, grind =] theorem rotate90CCW_rotate90CCW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CCW (rotate90CCW M) = rotate180 M := rfl

/-- Decomposition of `rotate90CW` as transpose of `reflectRows`. -/
theorem rotate90CW_eq_transpose_reflectRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CW M = (reflectRows M)ᵀ := rfl

/-- Decomposition of `rotate90CCW` as `reflectRows` of transpose. -/
theorem rotate90CCW_eq_reflectRows_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    rotate90CCW M = reflectRows Mᵀ := rfl

@[simp, grind =] theorem reflectRows_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (reflectRows M)ᵀ = reflectCols Mᵀ := rfl

@[simp, grind =] theorem reflectCols_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (reflectCols M)ᵀ = reflectRows Mᵀ := rfl

@[simp, grind =] theorem rotate90CW_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (rotate90CW M)ᵀ = rotate90CCW Mᵀ := rfl

@[simp, grind =] theorem rotate90CCW_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (rotate90CCW M)ᵀ = rotate90CW Mᵀ := rfl

@[simp, grind =] theorem rotate180_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (rotate180 M)ᵀ = rotate180 Mᵀ := rfl

/-! #### Preservation under Dihedral Symmetries -/

@[simp, grind =] theorem isPattern_reflectRows_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern (reflectRows P) ↔ IsPattern P := by
  simp only [isPattern_iff, reflectRows_apply_rev]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨i.rev, j, h⟩, fun ⟨i, j, h⟩ ↦ ⟨i.rev, j, by simpa using h⟩⟩

@[simp, grind =] theorem isPattern_reflectCols_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern (reflectCols P) ↔ IsPattern P := by
  rw [← isPattern_transpose_iff (reflectCols P), reflectCols_transpose]
  simp only [isPattern_reflectRows_iff, isPattern_transpose_iff]

@[simp, grind =] theorem isPattern_rotate90CW_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern (rotate90CW P) ↔ IsPattern P := by
  rw [rotate90CW_eq_transpose_reflectRows]
  simp only [isPattern_transpose_iff, isPattern_reflectRows_iff]

@[simp, grind =] theorem isPattern_rotate90CCW_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern (rotate90CCW P) ↔ IsPattern P := by
  rw [rotate90CCW_eq_reflectRows_transpose]
  simp only [isPattern_reflectRows_iff, isPattern_transpose_iff]

@[simp, grind =] theorem isPattern_rotate180_iff {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsPattern (rotate180 P) ↔ IsPattern P := by
  rw [rotate180_def]
  simp only [isPattern_reflectRows_iff, isPattern_reflectCols_iff]

@[simp, grind =] theorem noEmptyRowCol_reflectRows_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol (reflectRows M) ↔ NoEmptyRowCol M := by
  simp only [noEmptyRowCol_iff, reflectRows_apply_rev]
  refine and_congr ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h i.rev⟩
    ⟨fun h j ↦ match h j with | ⟨i, hi⟩ => ⟨i.rev, hi⟩,
     fun h j ↦ match h j with | ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩

@[simp, grind =] theorem noEmptyRowCol_reflectCols_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol (reflectCols M) ↔ NoEmptyRowCol M := by
  rw [← noEmptyRowCol_transpose_iff (reflectCols M), reflectCols_transpose]
  simp only [noEmptyRowCol_reflectRows_iff, noEmptyRowCol_transpose_iff]

@[simp, grind =] theorem noEmptyRowCol_rotate90CW_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol (rotate90CW M) ↔ NoEmptyRowCol M := by
  rw [rotate90CW_eq_transpose_reflectRows]
  simp only [noEmptyRowCol_transpose_iff, noEmptyRowCol_reflectRows_iff]

@[simp, grind =] theorem noEmptyRowCol_rotate90CCW_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol (rotate90CCW M) ↔ NoEmptyRowCol M := by
  rw [rotate90CCW_eq_reflectRows_transpose]
  simp only [noEmptyRowCol_reflectRows_iff, noEmptyRowCol_transpose_iff]

@[simp, grind =] theorem noEmptyRowCol_rotate180_iff {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) : NoEmptyRowCol (rotate180 M) ↔ NoEmptyRowCol M := by
  rw [rotate180_def]
  simp only [noEmptyRowCol_reflectRows_iff, noEmptyRowCol_reflectCols_iff]

private theorem isPermMatrix_reflectRows_imp {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix P → IsPermMatrix (reflectRows P) := by
  rintro ⟨hR, hC⟩; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, hj, hj_uniq⟩ := hR i.rev
    refine ⟨j, ?_, fun y hy ↦ hj_uniq y ?_⟩
    · dsimp only; rw [reflectRows_apply_rev]; exact hj
    · dsimp only at hy; rw [reflectRows_apply_rev] at hy; exact hy
  · obtain ⟨i, hi, hi_uniq⟩ := hC j
    refine ⟨i.rev, ?_, fun x hx ↦ ?_⟩
    · dsimp only; rw [reflectRows_apply_rev, Fin.rev_rev]; exact hi
    · dsimp only at hx; rw [reflectRows_apply_rev] at hx
      exact Fin.rev_inj.mp (by simpa using hi_uniq x.rev hx)

@[simp, grind =] theorem isPermMatrix_reflectRows_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix (reflectRows P) ↔ IsPermMatrix P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using isPermMatrix_reflectRows_imp _ h,
   isPermMatrix_reflectRows_imp P⟩

@[simp, grind =] theorem isPermMatrix_reflectCols_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix (reflectCols P) ↔ IsPermMatrix P := by
  rw [← isPermMatrix_transpose_iff (reflectCols P), reflectCols_transpose]
  simp only [isPermMatrix_reflectRows_iff, isPermMatrix_transpose_iff]

@[simp, grind =] theorem isPermMatrix_rotate90CW_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix (rotate90CW P) ↔ IsPermMatrix P := by
  rw [rotate90CW_eq_transpose_reflectRows]
  simp only [isPermMatrix_transpose_iff, isPermMatrix_reflectRows_iff]

@[simp, grind =] theorem isPermMatrix_rotate90CCW_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix (rotate90CCW P) ↔ IsPermMatrix P := by
  rw [rotate90CCW_eq_reflectRows_transpose]
  simp only [isPermMatrix_reflectRows_iff, isPermMatrix_transpose_iff]

@[simp, grind =] theorem isPermMatrix_rotate180_iff {k : ℕ} (P : Matrix (Fin k) (Fin k) Bool) :
    IsPermMatrix (rotate180 P) ↔ IsPermMatrix P := by
  rw [rotate180_def]
  simp only [isPermMatrix_reflectRows_iff, isPermMatrix_reflectCols_iff]

@[simp, grind =] theorem weight_reflectRows {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight (reflectRows M) = weight M := by
  rw [weight_def, weight_def]
  refine Finset.card_bij (fun (x : Fin m × Fin n) _ ↦ (x.1.rev, x.2))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← reflectRows_apply_rev M x.1 x.2]; exact (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Fin.rev_inj.mp (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
    (fun y hy ↦ ⟨(y.1.rev, y.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [reflectRows_apply_rev, Fin.rev_rev]; exact (Finset.mem_filter.mp hy).2⟩,
      Prod.ext (Fin.rev_rev _) rfl⟩)

@[simp, grind =] theorem weight_reflectCols {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight (reflectCols M) = weight M := by
  rw [← weight_transpose (reflectCols M), reflectCols_transpose]
  simp only [weight_reflectRows, weight_transpose]

@[simp, grind =] theorem weight_rotate90CW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight (rotate90CW M) = weight M := by
  rw [rotate90CW_eq_transpose_reflectRows]; simp only [weight_transpose, weight_reflectRows]

@[simp, grind =] theorem weight_rotate90CCW {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight (rotate90CCW M) = weight M := by
  rw [rotate90CCW_eq_reflectRows_transpose]; simp only [weight_reflectRows, weight_transpose]

@[simp, grind =] theorem weight_rotate180 {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    weight (rotate180 M) = weight M := by
  rw [rotate180_def]; simp only [weight_reflectRows, weight_reflectCols]

private theorem contains_reflectRows_imp {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains M P → Contains (reflectRows M) (reflectRows P) := by
  rintro ⟨r, c, h⟩; refine ⟨reflectOrderEmbedding r, c, fun i j hij ↦ ?_⟩
  rw [reflectRows_apply_rev] at hij
  rw [reflectRows_apply_rev, reflectOrderEmbedding_apply, Fin.rev_rev]
  exact h i.rev j hij

@[simp, grind =] theorem contains_reflectRows_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains (reflectRows M) (reflectRows P) ↔ Contains M P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using contains_reflectRows_imp _ _ h,
   contains_reflectRows_imp M P⟩

@[simp, grind =] theorem contains_reflectCols_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains (reflectCols M) (reflectCols P) ↔ Contains M P := by
  rw [← contains_transpose_iff (reflectCols M) (reflectCols P), reflectCols_transpose,
    reflectCols_transpose]
  simp only [contains_reflectRows_iff, contains_transpose_iff]

@[simp, grind =] theorem contains_rotate90CW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains (rotate90CW M) (rotate90CW P) ↔ Contains M P := by
  rw [rotate90CW_eq_transpose_reflectRows, rotate90CW_eq_transpose_reflectRows]
  simp only [contains_transpose_iff, contains_reflectRows_iff]

@[simp, grind =] theorem contains_rotate90CCW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains (rotate90CCW M) (rotate90CCW P) ↔ Contains M P := by
  rw [rotate90CCW_eq_reflectRows_transpose, rotate90CCW_eq_reflectRows_transpose]
  simp only [contains_reflectRows_iff, contains_transpose_iff]

@[simp, grind =] theorem contains_rotate180_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    Contains (rotate180 M) (rotate180 P) ↔ Contains M P := by
  rw [rotate180_def, rotate180_def]
  simp only [contains_reflectRows_iff, contains_reflectCols_iff]

@[simp, grind =] theorem avoids_reflectRows_iff {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (P : Matrix (Fin p) (Fin q) Bool) : Avoids (reflectRows M) (reflectRows P) ↔ Avoids M P := by
  simp only [avoids_iff, contains_reflectRows_iff]

@[simp, grind =] theorem avoids_reflectCols_iff {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (P : Matrix (Fin p) (Fin q) Bool) : Avoids (reflectCols M) (reflectCols P) ↔ Avoids M P := by
  simp only [avoids_iff, contains_reflectCols_iff]

@[simp, grind =] theorem avoids_rotate90CW_iff {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (P : Matrix (Fin p) (Fin q) Bool) : Avoids (rotate90CW M) (rotate90CW P) ↔ Avoids M P := by
  simp only [avoids_iff, contains_rotate90CW_iff]

@[simp, grind =] theorem avoids_rotate90CCW_iff {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (P : Matrix (Fin p) (Fin q) Bool) : Avoids (rotate90CCW M) (rotate90CCW P) ↔ Avoids M P := by
  simp only [avoids_iff, contains_rotate90CCW_iff]

@[simp, grind =] theorem avoids_rotate180_iff {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (P : Matrix (Fin p) (Fin q) Bool) : Avoids (rotate180 M) (rotate180 P) ↔ Avoids M P := by
  simp only [avoids_iff, contains_rotate180_iff]

@[simp, grind =] theorem insertEntry_reflectRows {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    reflectRows (insertEntry M i j) =
      insertEntry (reflectRows M) ⟨m - 1 - i.val, by omega⟩ j := by
  rw [mk_sub_eq_rev]; ext a b
  rw [reflectRows_apply_rev, insertEntry_apply, insertEntry_apply, reflectRows_apply_rev]
  by_cases ha : a = i.rev
  · subst ha; simp [Fin.rev_rev]
  · have ha' : a.rev ≠ i := fun h ↦ ha (by rw [← h, Fin.rev_rev])
    simp [beq_false_of_ne ha, beq_false_of_ne ha']

@[simp, grind =] theorem insertEntry_reflectCols {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    reflectCols (insertEntry M i j) =
      insertEntry (reflectCols M) i ⟨n - 1 - j.val, by omega⟩ := by
  rw [mk_sub_eq_rev]; ext a b
  simp only [reflectCols_apply, mk_sub_eq_rev, insertEntry_apply]
  by_cases hb : b = j.rev
  · subst hb; simp [Fin.rev_rev]
  · have hb' : b.rev ≠ j := fun h ↦ hb (by rw [← h, Fin.rev_rev])
    simp [beq_false_of_ne hb, beq_false_of_ne hb']

@[simp, grind =] theorem insertEntry_rotate90CW {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    rotate90CW (insertEntry M i j) =
      insertEntry (rotate90CW M) j ⟨m - 1 - i.val, by omega⟩ := by
  rw [rotate90CW_eq_transpose_reflectRows, insertEntry_reflectRows, insertEntry_transpose]; rfl

@[simp, grind =] theorem insertEntry_rotate90CCW {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    rotate90CCW (insertEntry M i j) =
      insertEntry (rotate90CCW M) ⟨n - 1 - j.val, by omega⟩ i := by
  rw [rotate90CCW_eq_reflectRows_transpose, insertEntry_transpose, insertEntry_reflectRows]; rfl

@[simp, grind =] theorem insertEntry_rotate180 {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) :
    rotate180 (insertEntry M i j) =
      insertEntry (rotate180 M) ⟨m - 1 - i.val, by omega⟩ ⟨n - 1 - j.val, by omega⟩ := by
  rw [rotate180_def, insertEntry_reflectCols, insertEntry_reflectRows]; rfl

private theorem isSaturated_reflectRows_imp {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated M P → IsSaturated (reflectRows M) (reflectRows P) := by
  rintro ⟨hA, hC⟩
  refine ⟨(avoids_reflectRows_iff M P).mpr hA, fun i j hij ↦ ?_⟩
  rw [reflectRows_apply_rev] at hij
  have h1 := hC i.rev j hij
  rw [← contains_reflectRows_iff (insertEntry M i.rev j) P, insertEntry_reflectRows,
    mk_sub_eq_rev, Fin.rev_rev] at h1
  exact h1

@[simp, grind =] theorem isSaturated_reflectRows_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated (reflectRows M) (reflectRows P) ↔ IsSaturated M P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using isSaturated_reflectRows_imp _ _ h,
   isSaturated_reflectRows_imp M P⟩

@[simp, grind =] theorem isSaturated_reflectCols_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated (reflectCols M) (reflectCols P) ↔ IsSaturated M P := by
  rw [← isSaturated_transpose_iff (reflectCols M) (reflectCols P), reflectCols_transpose,
    reflectCols_transpose]
  simp only [isSaturated_reflectRows_iff, isSaturated_transpose_iff]

@[simp, grind =] theorem isSaturated_rotate90CW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated (rotate90CW M) (rotate90CW P) ↔ IsSaturated M P := by
  rw [rotate90CW_eq_transpose_reflectRows, rotate90CW_eq_transpose_reflectRows]
  simp only [isSaturated_transpose_iff, isSaturated_reflectRows_iff]

@[simp, grind =] theorem isSaturated_rotate90CCW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated (rotate90CCW M) (rotate90CCW P) ↔ IsSaturated M P := by
  rw [rotate90CCW_eq_reflectRows_transpose, rotate90CCW_eq_reflectRows_transpose]
  simp only [isSaturated_reflectRows_iff, isSaturated_transpose_iff]

@[simp, grind =] theorem isSaturated_rotate180_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsSaturated (rotate180 M) (rotate180 P) ↔ IsSaturated M P := by
  rw [rotate180_def, rotate180_def]
  simp only [isSaturated_reflectRows_iff, isSaturated_reflectCols_iff]

private theorem sat_of_symm {p q p' q' : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) (P' : Matrix (Fin p') (Fin q') Bool) (m n m' n' : ℕ)
    (f : Matrix (Fin m) (Fin n) Bool → Matrix (Fin m') (Fin n') Bool)
    (g : Matrix (Fin m') (Fin n') Bool → Matrix (Fin m) (Fin n) Bool)
    (hfg : ∀ M, f (g M) = M) (hSat : ∀ M, IsSaturated (f M) P' ↔ IsSaturated M P)
    (hW : ∀ M, weight (f M) = weight M) : sat P' m' n' = sat P m n := by
  rw [sat_def, sat_def]; congr 1; ext w; simp only [mem_satSet_iff]
  refine ⟨fun ⟨M', hM', hw⟩ ↦ ⟨g M', (hSat (g M')).mp (by simpa only [hfg M'] using hM'),
      (hW (g M')).symm.trans (by rw [hfg M', hw])⟩,
    fun ⟨M, hM, hw⟩ ↦ ⟨f M, (hSat M).mpr hM, (hW M).trans hw⟩⟩

@[simp, grind =] theorem sat_reflectRows {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat (reflectRows P) m n = sat P m n :=
  sat_of_symm P (reflectRows P) m n m n reflectRows reflectRows reflectRows_reflectRows
    (fun M ↦ isSaturated_reflectRows_iff M P) weight_reflectRows

@[simp, grind =] theorem sat_reflectCols {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat (reflectCols P) m n = sat P m n :=
  sat_of_symm P (reflectCols P) m n m n reflectCols reflectCols reflectCols_reflectCols
    (fun M ↦ isSaturated_reflectCols_iff M P) weight_reflectCols

@[simp, grind =] theorem sat_rotate90CW {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat (rotate90CW P) n m = sat P m n :=
  sat_of_symm P (rotate90CW P) m n n m rotate90CW rotate90CCW rotate90CW_rotate90CCW
    (fun M ↦ isSaturated_rotate90CW_iff M P) weight_rotate90CW

@[simp, grind =] theorem sat_rotate90CCW {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat (rotate90CCW P) n m = sat P m n :=
  sat_of_symm P (rotate90CCW P) m n n m rotate90CCW rotate90CW rotate90CCW_rotate90CW
    (fun M ↦ isSaturated_rotate90CCW_iff M P) weight_rotate90CCW

@[simp, grind =] theorem sat_rotate180 {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) (m n : ℕ) :
    sat (rotate180 P) m n = sat P m n :=
  sat_of_symm P (rotate180 P) m n m n rotate180 rotate180 rotate180_rotate180
    (fun M ↦ isSaturated_rotate180_iff M P) weight_rotate180

private theorem isHorizontalWitness_reflectRows_imp {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness M P → IsHorizontalWitness (reflectRows M) (reflectRows P) := by
  rintro ⟨hA, j, hjE, hjC⟩
  refine ⟨(avoids_reflectRows_iff M P).mpr hA, j,
    fun i ↦ by rw [reflectRows_apply_rev]; exact hjE i.rev, fun i ↦ ?_⟩
  have h1 := hjC i.rev
  rw [← contains_reflectRows_iff (insertEntry M i.rev j) P, insertEntry_reflectRows,
    mk_sub_eq_rev, Fin.rev_rev] at h1
  exact h1

@[simp, grind =] theorem isHorizontalWitness_reflectRows_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness (reflectRows M) (reflectRows P) ↔ IsHorizontalWitness M P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using isHorizontalWitness_reflectRows_imp _ _ h,
   isHorizontalWitness_reflectRows_imp M P⟩

private theorem isVerticalWitness_reflectRows_imp {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness M P → IsVerticalWitness (reflectRows M) (reflectRows P) := by
  rintro ⟨hA, i, hiE, hiC⟩
  refine ⟨(avoids_reflectRows_iff M P).mpr hA, i.rev,
    fun j ↦ by rw [reflectRows_apply_rev, Fin.rev_rev]; exact hiE j, fun j ↦ ?_⟩
  have h1 := hiC j
  rw [← contains_reflectRows_iff (insertEntry M i j) P, insertEntry_reflectRows,
    mk_sub_eq_rev] at h1
  exact h1

@[simp, grind =] theorem isVerticalWitness_reflectRows_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness (reflectRows M) (reflectRows P) ↔ IsVerticalWitness M P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using isVerticalWitness_reflectRows_imp _ _ h,
   isVerticalWitness_reflectRows_imp M P⟩

@[simp, grind =] theorem isHorizontalWitness_reflectCols_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness (reflectCols M) (reflectCols P) ↔ IsHorizontalWitness M P := by
  rw [← isVerticalWitness_transpose_iff (reflectCols M) (reflectCols P), reflectCols_transpose,
    reflectCols_transpose]
  simp only [isVerticalWitness_reflectRows_iff, isVerticalWitness_transpose_iff]

@[simp, grind =] theorem isVerticalWitness_reflectCols_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness (reflectCols M) (reflectCols P) ↔ IsVerticalWitness M P := by
  rw [← isHorizontalWitness_transpose_iff (reflectCols M) (reflectCols P), reflectCols_transpose,
    reflectCols_transpose]
  simp only [isHorizontalWitness_reflectRows_iff, isHorizontalWitness_transpose_iff]

@[simp, grind =] theorem isHorizontalWitness_rotate90CW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness (rotate90CW M) (rotate90CW P) ↔ IsVerticalWitness M P := by
  rw [rotate90CW_eq_transpose_reflectRows, rotate90CW_eq_transpose_reflectRows]
  simp only [isHorizontalWitness_transpose_iff, isVerticalWitness_reflectRows_iff]

@[simp, grind =] theorem isVerticalWitness_rotate90CW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness (rotate90CW M) (rotate90CW P) ↔ IsHorizontalWitness M P := by
  rw [rotate90CW_eq_transpose_reflectRows, rotate90CW_eq_transpose_reflectRows]
  simp only [isVerticalWitness_transpose_iff, isHorizontalWitness_reflectRows_iff]

@[simp, grind =] theorem isHorizontalWitness_rotate90CCW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness (rotate90CCW M) (rotate90CCW P) ↔ IsVerticalWitness M P := by
  rw [rotate90CCW_eq_reflectRows_transpose, rotate90CCW_eq_reflectRows_transpose]
  simp only [isHorizontalWitness_reflectRows_iff, isHorizontalWitness_transpose_iff]

@[simp, grind =] theorem isVerticalWitness_rotate90CCW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness (rotate90CCW M) (rotate90CCW P) ↔ IsHorizontalWitness M P := by
  rw [rotate90CCW_eq_reflectRows_transpose, rotate90CCW_eq_reflectRows_transpose]
  simp only [isVerticalWitness_reflectRows_iff, isVerticalWitness_transpose_iff]

@[simp, grind =] theorem isHorizontalWitness_rotate180_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsHorizontalWitness (rotate180 M) (rotate180 P) ↔ IsHorizontalWitness M P := by
  rw [rotate180_def, rotate180_def]
  simp only [isHorizontalWitness_reflectRows_iff, isHorizontalWitness_reflectCols_iff]

@[simp, grind =] theorem isVerticalWitness_rotate180_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsVerticalWitness (rotate180 M) (rotate180 P) ↔ IsVerticalWitness M P := by
  rw [rotate180_def, rotate180_def]
  simp only [isVerticalWitness_reflectRows_iff, isVerticalWitness_reflectCols_iff]

@[simp, grind =] theorem isWitness_reflectRows_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness (reflectRows M) (reflectRows P) ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_reflectRows_iff, isVerticalWitness_reflectRows_iff]

@[simp, grind =] theorem isWitness_reflectCols_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness (reflectCols M) (reflectCols P) ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_reflectCols_iff, isVerticalWitness_reflectCols_iff]

@[simp, grind =] theorem isWitness_rotate90CW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness (rotate90CW M) (rotate90CW P) ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_rotate90CW_iff, isVerticalWitness_rotate90CW_iff]
  exact and_comm

@[simp, grind =] theorem isWitness_rotate90CCW_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness (rotate90CCW M) (rotate90CCW P) ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_rotate90CCW_iff, isVerticalWitness_rotate90CCW_iff]
  exact and_comm

@[simp, grind =] theorem isWitness_rotate180_iff {m n p q : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin p) (Fin q) Bool) :
    IsWitness (rotate180 M) (rotate180 P) ↔ IsWitness M P := by
  simp only [isWitness_iff, isHorizontalWitness_rotate180_iff, isVerticalWitness_rotate180_iff]

end DihedralSymmetries

end PaperLib.MatrixPattern
