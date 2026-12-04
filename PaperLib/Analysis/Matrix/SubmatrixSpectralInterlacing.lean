/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Hollowing
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubmatrixSingularValues
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Singular Value Monotonicity Under Row, Column, and Block Zeroing

Singular-value preservation for zero-padded submatrix blocks and singular-value monotonicity and
interlacing under zeroing a row, zeroing a column, or zeroing all entries outside a rectangular
index block (Horn and Johnson, *Topics in Matrix Analysis*, Corollary 3.1.3), together with
top-$k$ singular-value sum monotonicity for submatrices and zeroed blocks under standard Lean
axioms. Single-row zeroing (`Matrix.zeroOutRow`), single-column zeroing (`Matrix.zeroOutCol`),
their transpose/conjugate-transpose API, and their spectral-norm contraction bounds are imported
from `PaperLib.Analysis.Matrix.Hollowing`.

## Main declarations

* `Matrix.zeroOutsideBlock`: entrywise zeroing outside a finite rectangular index block `S × T`,
  together with definitional, entrywise, and transpose/conjugate-transpose API lemmas
  (`zeroOutsideBlock_def`, `zeroOutsideBlock_apply`, `zeroOutsideBlock_apply_of_mem`,
  `zeroOutsideBlock_apply_of_not_mem_left`, `zeroOutsideBlock_apply_of_not_mem_right`,
  `zeroOutsideBlock_transpose`, `zeroOutsideBlock_conjTranspose`), and bridge identities
  `Matrix.zeroOutRow_eq_zeroOutsideBlock` and `Matrix.zeroOutCol_eq_zeroOutsideBlock` linking
  `Matrix.zeroOutRow` and `Matrix.zeroOutCol` (from `PaperLib.Analysis.Matrix.Hollowing`) to
  `Matrix.zeroOutsideBlock`.
* `Matrix.toEuclideanLin_eq_of_zero_outside`,
  `Matrix.singularValues_eq_submatrix_of_zero_outside`,
  `Matrix.singularValue_eq_submatrix_of_zero_outside`,
  `Matrix.singularValues_zeroOutsideBlock_image_eq_submatrix`,
  `Matrix.singularValues_zeroOutsideBlock_eq_submatrix`,
  `Matrix.singularValue_zeroOutsideBlock_eq_submatrix`: isometric embedding and co-isometric
  factorization showing that zero-padding a submatrix preserves all singular values.
* `Matrix.singularValues_zeroOutsideBlock_le`, `Matrix.le_singularValues_zeroOutsideBlock`,
  `Matrix.singularValue_zeroOutsideBlock_le`, `Matrix.le_singularValue_zeroOutsideBlock`,
  `Matrix.singularValue_le_of_zero_outside`,
  `Matrix.singularValues_zeroOutRow_le`, `Matrix.le_singularValues_zeroOutRow`,
  `Matrix.singularValue_zeroOutRow_le`, `Matrix.le_singularValue_zeroOutRow`,
  `Matrix.singularValues_zeroOutCol_le`, `Matrix.le_singularValues_zeroOutCol`,
  `Matrix.singularValue_zeroOutCol_le`, `Matrix.le_singularValue_zeroOutCol`,
  `Matrix.spectralNorm_zeroOutsideBlock_le`: two-sided singular-value interlacing and block
  spectral-norm monotonicity under block, row, and column zeroing.
* `Matrix.singularValues_submatrix_sum_le`, `Matrix.singularValue_submatrix_sum_le`,
  `Matrix.singularValue_zeroOutsideBlock_sum_le`, `Matrix.singularValue_zeroOutRow_sum_le`,
  `Matrix.singularValue_zeroOutCol_sum_le`: monotonicity of the sum of the `k` largest singular
  values under submatrix extraction and block, row, or column zeroing.
* `Matrix.singularValue_zeroOutRow_zeroOutCol_fin_two_strict`,
  `Matrix.singularValue_zeroOutsideBlock_fin_two_eq`: concrete `2 × 2` witnesses exhibiting strict
  singular-value decrease under row/column zeroing and exact equality on a zero-padded block.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Corollary 3.1.3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 7.3.9.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Rectangular-Block Zeroing Operations -/

section ZeroingDefs

variable {m n R : Type*}

/-- Matrix obtained from `A` by retaining entries `(i, j)` with `i ∈ S` and `j ∈ T` and setting
all entries outside `S × T` to zero. -/
def zeroOutsideBlock [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) (S : Finset m) (T : Finset n) : Matrix m n R :=
  Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ T then A i j else 0

/-- Definitional expansion of `Matrix.zeroOutsideBlock`. -/
theorem zeroOutsideBlock_def [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) (S : Finset m) (T : Finset n) :
    A.zeroOutsideBlock S T = Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ T then A i j else 0 := by rfl

@[simp, grind =]
theorem zeroOutsideBlock_apply [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) (S : Finset m) (T : Finset n) (i : m) (j : n) :
    (A.zeroOutsideBlock S T) i j = if i ∈ S ∧ j ∈ T then A i j else 0 := by rfl

theorem zeroOutsideBlock_apply_of_mem [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) {S : Finset m} {T : Finset n} {i : m} {j : n}
    (hi : i ∈ S) (hj : j ∈ T) : (A.zeroOutsideBlock S T) i j = A i j := by
  simp [zeroOutsideBlock_apply, hi, hj]

theorem zeroOutsideBlock_apply_of_not_mem_left [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) {S : Finset m} (T : Finset n) {i : m} (hi : i ∉ S) (j : n) :
    (A.zeroOutsideBlock S T) i j = 0 := by
  simp [zeroOutsideBlock_apply, hi]

theorem zeroOutsideBlock_apply_of_not_mem_right [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) (S : Finset m) {T : Finset n} (i : m) {j : n} (hj : j ∉ T) :
    (A.zeroOutsideBlock S T) i j = 0 := by
  simp [zeroOutsideBlock_apply, hj]

@[simp]
theorem zeroOutsideBlock_transpose [DecidableEq m] [DecidableEq n] [Zero R]
    (A : Matrix m n R) (S : Finset m) (T : Finset n) :
    (A.zeroOutsideBlock S T)ᵀ = Aᵀ.zeroOutsideBlock T S := by
  ext i j
  simp [zeroOutsideBlock_apply, and_comm]

@[simp]
theorem zeroOutsideBlock_conjTranspose [DecidableEq m] [DecidableEq n]
    [AddMonoid R] [StarAddMonoid R] (A : Matrix m n R) (S : Finset m) (T : Finset n) :
    (A.zeroOutsideBlock S T)ᴴ = Aᴴ.zeroOutsideBlock T S := by
  ext i j
  simp only [conjTranspose_apply, zeroOutsideBlock_apply, and_comm]
  split_ifs <;> simp

theorem zeroOutRow_eq_zeroOutsideBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Zero R] (A : Matrix m n R) (r₀ : m) :
    A.zeroOutRow r₀ = A.zeroOutsideBlock (Finset.univ.erase r₀) Finset.univ := by
  ext i j
  simp only [zeroOutRow_apply, zeroOutsideBlock_apply, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h : i = r₀ <;> simp [h]

theorem zeroOutCol_eq_zeroOutsideBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Zero R] (A : Matrix m n R) (c₀ : n) :
    A.zeroOutCol c₀ = A.zeroOutsideBlock Finset.univ (Finset.univ.erase c₀) := by
  ext i j
  simp only [zeroOutCol_apply, zeroOutsideBlock_apply, Finset.mem_erase, Finset.mem_univ, true_and]
  by_cases h : j = c₀ <;> simp [h]

end ZeroingDefs

/-! ### 2. Zero-Padded Submatrix Factorization and Singular Value Preservation -/

section ZeroPaddedBlocks

variable {𝕜 m n α β : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]

/-- **Euclidean operator factorization of a zero-padded submatrix**: if `B : Matrix m n 𝕜` agrees
with `A` at every `(r a, c b)` along injective maps `r : α → m` and `c : β → n` and vanishes
outside `Set.range r × Set.range c`, then `toEuclideanLin B` factors as the isometric coordinate
zero-extension along `r`, composed with `toEuclideanLin (A.submatrix r c)`, composed with the
adjoint coordinate restriction along `c`. -/
theorem toEuclideanLin_eq_of_zero_outside (A B : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hmem : ∀ a b, B (r a) (c b) = A (r a) (c b))
    (hzero : ∀ i j, (i ∉ Set.range r ∨ j ∉ Set.range c) → B i j = 0) :
    toEuclideanLin B =
      (submatrixColIsometry hr).toLinearMap ∘ₗ
        toEuclideanLin (A.submatrix r c) ∘ₗ
        (submatrixColIsometry hc).toLinearMap.adjoint := by
  classical
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hi : i ∈ Set.range r
  · obtain ⟨a, rfl⟩ := hi
    rw [LinearIsometry.coe_toLinearMap, submatrixColIsometry_apply_self hr]
    simp only [toLpLin_apply, submatrix_apply, mulVec, dotProduct,
      adjoint_submatrixColIsometry_apply hc]
    have hsum :
        ∑ j : n, B (r a) j * x j = ∑ j ∈ Finset.univ.image c, B (r a) j * x j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hj' : j ∉ Set.range c := by
        simpa [Finset.mem_image] using hj
      rw [hzero (r a) j (Or.inr hj'), zero_mul]
    rw [hsum, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hc h)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hmem a b]
  · rw [LinearIsometry.coe_toLinearMap, submatrixColIsometry_apply_eq_zero hr _ hi]
    simp only [toLpLin_apply, mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero i j (Or.inl hi), zero_mul]

/-- **Singular-value invariance under zero-padding**: any matrix `B : Matrix m n 𝕜` agreeing with
`A` on `(r a, c b)` for injective `r : α → m` and `c : β → n` and vanishing outside
`Set.range r × Set.range c` has the exact same singular values as `A.submatrix r c`. -/
theorem singularValues_eq_submatrix_of_zero_outside (A B : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hmem : ∀ a b, B (r a) (c b) = A (r a) (c b))
    (hzero : ∀ i j, (i ∉ Set.range r ∨ j ∉ Set.range c) → B i j = 0) :
    (toEuclideanLin B).singularValues = (toEuclideanLin (A.submatrix r c)).singularValues := by
  rw [toEuclideanLin_eq_of_zero_outside A B hr hc hmem hzero,
    LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_adjoint_linearIsometry]

/-- Real `Matrix.singularValue` invariance under zero-padding a submatrix along injective row and
column maps. -/
theorem singularValue_eq_submatrix_of_zero_outside (A B : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hmem : ∀ a b, B (r a) (c b) = A (r a) (c b))
    (hzero : ∀ i j, (i ∉ Set.range r ∨ j ∉ Set.range c) → B i j = 0) (i : ℕ) :
    B.singularValue i = (A.submatrix r c).singularValue i := by
  simp only [singularValue_def,
    singularValues_eq_submatrix_of_zero_outside A B hr hc hmem hzero]

/-- Singular-value equality between `A.zeroOutsideBlock (image r) (image c)` and `A.submatrix r c`
for injective `r : α → m` and `c : β → n`. -/
theorem singularValues_zeroOutsideBlock_image_eq_submatrix [DecidableEq m]
    (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    (toEuclideanLin (A.zeroOutsideBlock (Finset.univ.image r) (Finset.univ.image c))).singularValues
      = (toEuclideanLin (A.submatrix r c)).singularValues := by
  refine singularValues_eq_submatrix_of_zero_outside A _ hr hc (fun a b ↦ ?_) (fun i j hij ↦ ?_)
  · exact zeroOutsideBlock_apply_of_mem A
      (Finset.mem_image_of_mem r (Finset.mem_univ a))
      (Finset.mem_image_of_mem c (Finset.mem_univ b))
  · rcases hij with hi | hj
    · exact zeroOutsideBlock_apply_of_not_mem_left A _
        (by simpa [Finset.mem_image] using hi) j
    · exact zeroOutsideBlock_apply_of_not_mem_right A _ i
        (by simpa [Finset.mem_image] using hj)

/-- Real `Matrix.singularValue` equality between `A.zeroOutsideBlock (image r) (image c)` and
`A.submatrix r c` for injective `r : α → m` and `c : β → n`. -/
theorem singularValue_zeroOutsideBlock_eq_submatrix [DecidableEq m]
    (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (i : ℕ) :
    (A.zeroOutsideBlock (Finset.univ.image r) (Finset.univ.image c)).singularValue i =
      (A.submatrix r c).singularValue i := by
  simp only [singularValue_def, singularValues_zeroOutsideBlock_image_eq_submatrix A hr hc]

/-- Singular-value equality between `A.zeroOutsideBlock S T` and the subtype-indexed submatrix
`A.submatrix (Subtype.val : S → m) (Subtype.val : T → n)`. -/
theorem singularValues_zeroOutsideBlock_eq_submatrix [DecidableEq m]
    (A : Matrix m n 𝕜) (S : Finset m) (T : Finset n) :
    (toEuclideanLin (A.zeroOutsideBlock S T)).singularValues =
      (toEuclideanLin
        (A.submatrix (Subtype.val : S → m) (Subtype.val : T → n))).singularValues := by
  refine singularValues_eq_submatrix_of_zero_outside A _ Subtype.val_injective
    Subtype.val_injective (fun a b ↦ zeroOutsideBlock_apply_of_mem A a.2 b.2) (fun i j hij ↦ ?_)
  rcases hij with hi | hj
  · exact zeroOutsideBlock_apply_of_not_mem_left A _ (fun hS ↦ hi ⟨⟨i, hS⟩, rfl⟩) j
  · exact zeroOutsideBlock_apply_of_not_mem_right A _ i (fun hT ↦ hj ⟨⟨j, hT⟩, rfl⟩)

end ZeroPaddedBlocks

/-! ### 3. Interlacing Under Block, Row, and Column Zeroing -/

section ZeroingInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Block-zeroing singular-value monotonicity (upper bound)**: zeroing all entries outside
`S × T` never increases any singular value. -/
theorem singularValues_zeroOutsideBlock_le [DecidableEq m] (A : Matrix m n 𝕜) (S : Finset m)
    (T : Finset n) (i : ℕ) :
    (toEuclideanLin (A.zeroOutsideBlock S T)).singularValues i ≤
      (toEuclideanLin A).singularValues i := by
  rw [singularValues_zeroOutsideBlock_eq_submatrix A S T]
  exact singularValues_submatrix_le A Subtype.val_injective Subtype.val_injective i

/-- **Block-zeroing singular-value interlacing (lower bound)**: zeroing all entries outside
`S × T` shifts singular values by at most `(|m| - |S|) + (|n| - |T|)`. -/
theorem le_singularValues_zeroOutsideBlock [DecidableEq m] (A : Matrix m n 𝕜) (S : Finset m)
    (T : Finset n) (i : ℕ) :
    (toEuclideanLin A).singularValues
        (i + (Fintype.card m - S.card) + (Fintype.card n - T.card)) ≤
      (toEuclideanLin (A.zeroOutsideBlock S T)).singularValues i := by
  rw [singularValues_zeroOutsideBlock_eq_submatrix A S T]
  simpa only [Fintype.card_coe] using
    le_singularValues_submatrix A (r := (Subtype.val : S → m)) (c := (Subtype.val : T → n))
      Subtype.val_injective Subtype.val_injective i

/-- Real `Matrix.singularValue` monotonicity under zeroing all entries outside `S × T`. -/
theorem singularValue_zeroOutsideBlock_le [DecidableEq m] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) (i : ℕ) : (A.zeroOutsideBlock S T).singularValue i ≤ A.singularValue i :=
  singularValues_zeroOutsideBlock_le A S T i

/-- Real `Matrix.singularValue` lower interlacing bound under zeroing all entries outside
`S × T`. -/
theorem le_singularValue_zeroOutsideBlock [DecidableEq m] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) (i : ℕ) :
    A.singularValue (i + (Fintype.card m - S.card) + (Fintype.card n - T.card)) ≤
      (A.zeroOutsideBlock S T).singularValue i :=
  le_singularValues_zeroOutsideBlock A S T i

/-- Real `Matrix.singularValue` monotonicity for any zero-padded submatrix `B` of `A` along
injective row and column maps. -/
theorem singularValue_le_of_zero_outside {α β : Type*}
    (A B : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hmem : ∀ a b, B (r a) (c b) = A (r a) (c b))
    (hzero : ∀ i j, (i ∉ Set.range r ∨ j ∉ Set.range c) → B i j = 0) (i : ℕ) :
    B.singularValue i ≤ A.singularValue i := by
  classical
  have _ : Finite α := Finite.of_injective r hr
  have _ : Finite β := Finite.of_injective c hc
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [singularValue_eq_submatrix_of_zero_outside A B hr hc hmem hzero i]
  exact singularValue_submatrix_le A hr hc i

/-- **Row-zeroing singular-value monotonicity**: setting row `r₀` of `A` to zero never increases
any singular value. -/
theorem singularValues_zeroOutRow_le [DecidableEq m] (A : Matrix m n 𝕜) (r₀ : m) (i : ℕ) :
    (toEuclideanLin (A.zeroOutRow r₀)).singularValues i ≤ (toEuclideanLin A).singularValues i := by
  rw [zeroOutRow_eq_zeroOutsideBlock]
  exact singularValues_zeroOutsideBlock_le A (Finset.univ.erase r₀) Finset.univ i

/-- **Row-zeroing singular-value interlacing (lower bound)**: setting row `r₀` of `A` to zero
satisfies `σ_{i + 1}(A) ≤ σ_i(A.zeroOutRow r₀)`. -/
theorem le_singularValues_zeroOutRow [DecidableEq m] (A : Matrix m n 𝕜) (r₀ : m) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + 1) ≤
      (toEuclideanLin (A.zeroOutRow r₀)).singularValues i := by
  rw [zeroOutRow_eq_zeroOutsideBlock]
  have hcard : Fintype.card m - (Finset.univ.erase r₀).card = 1 := by
    have hpos : 0 < Fintype.card m := Fintype.card_pos_iff.mpr ⟨r₀⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]
    omega
  simpa only [hcard, Finset.card_univ, Nat.sub_self, add_zero] using
    le_singularValues_zeroOutsideBlock A (Finset.univ.erase r₀) Finset.univ i

/-- Real `Matrix.singularValue` monotonicity under zeroing row `r₀`. -/
theorem singularValue_zeroOutRow_le [DecidableEq m] (A : Matrix m n ℝ) (r₀ : m) (i : ℕ) :
    (A.zeroOutRow r₀).singularValue i ≤ A.singularValue i :=
  singularValues_zeroOutRow_le A r₀ i

/-- Real `Matrix.singularValue` lower interlacing bound under zeroing row `r₀`. -/
theorem le_singularValue_zeroOutRow [DecidableEq m] (A : Matrix m n ℝ) (r₀ : m) (i : ℕ) :
    A.singularValue (i + 1) ≤ (A.zeroOutRow r₀).singularValue i :=
  le_singularValues_zeroOutRow A r₀ i

/-- **Column-zeroing singular-value monotonicity**: setting column `c₀` of `A` to zero never
increases any singular value. -/
theorem singularValues_zeroOutCol_le (A : Matrix m n 𝕜) (c₀ : n) (i : ℕ) :
    (toEuclideanLin (A.zeroOutCol c₀)).singularValues i ≤ (toEuclideanLin A).singularValues i := by
  classical
  rw [zeroOutCol_eq_zeroOutsideBlock]
  exact singularValues_zeroOutsideBlock_le A Finset.univ (Finset.univ.erase c₀) i

/-- **Column-zeroing singular-value interlacing (lower bound)**: setting column `c₀` of `A` to
zero satisfies `σ_{i + 1}(A) ≤ σ_i(A.zeroOutCol c₀)`. -/
theorem le_singularValues_zeroOutCol (A : Matrix m n 𝕜) (c₀ : n) (i : ℕ) :
    (toEuclideanLin A).singularValues (i + 1) ≤
      (toEuclideanLin (A.zeroOutCol c₀)).singularValues i := by
  classical
  rw [zeroOutCol_eq_zeroOutsideBlock]
  have hcard : Fintype.card n - (Finset.univ.erase c₀).card = 1 := by
    have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨c₀⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
    omega
  simpa only [hcard, Finset.card_univ, Nat.sub_self, add_zero] using
    le_singularValues_zeroOutsideBlock A Finset.univ (Finset.univ.erase c₀) i

/-- Real `Matrix.singularValue` monotonicity under zeroing column `c₀`. -/
theorem singularValue_zeroOutCol_le (A : Matrix m n ℝ) (c₀ : n) (i : ℕ) :
    (A.zeroOutCol c₀).singularValue i ≤ A.singularValue i :=
  singularValues_zeroOutCol_le A c₀ i

/-- Real `Matrix.singularValue` lower interlacing bound under zeroing column `c₀`. -/
theorem le_singularValue_zeroOutCol (A : Matrix m n ℝ) (c₀ : n) (i : ℕ) :
    A.singularValue (i + 1) ≤ (A.zeroOutCol c₀).singularValue i :=
  le_singularValues_zeroOutCol A c₀ i

/-- Real `Matrix.spectralNorm` monotonicity under zeroing all entries outside `S × T`. -/
theorem spectralNorm_zeroOutsideBlock_le [DecidableEq m] (A : Matrix m n ℝ) (S : Finset m)
    (T : Finset n) : spectralNorm (A.zeroOutsideBlock S T) ≤ spectralNorm A := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm]
  exact singularValue_zeroOutsideBlock_le A S T 0

end ZeroingInterlacing

/-! ### 4. Top-$k$ Singular-Value Sum Monotonicity -/

section SingularValueSums

/-- **Ky Fan $k$-norm monotonicity for submatrices**: for injective row and column maps `r : α → m`
and `c : β → n`, the sum of the `k` largest singular values of `A.submatrix r c` is at most that
of `A`. -/
theorem singularValues_submatrix_sum_le {𝕜 m n α β : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix m n 𝕜) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (k : ℕ) :
    ∑ i : Fin k, (toEuclideanLin (A.submatrix r c)).singularValues i ≤
      ∑ i : Fin k, (toEuclideanLin A).singularValues i :=
  Finset.sum_le_sum fun i _ ↦ singularValues_submatrix_le A hr hc i

/-- Real top-`k` singular-value sum monotonicity for submatrices along injective index maps. -/
theorem singularValue_submatrix_sum_le {m n α β : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix m n ℝ) {r : α → m} {c : β → n}
    (hr : Function.Injective r) (hc : Function.Injective c) (k : ℕ) :
    ∑ i : Fin k, (A.submatrix r c).singularValue i ≤ ∑ i : Fin k, A.singularValue i :=
  singularValues_submatrix_sum_le A hr hc k

/-- Real top-`k` singular-value sum monotonicity under zeroing all entries outside `S × T`. -/
theorem singularValue_zeroOutsideBlock_sum_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (S : Finset m) (T : Finset n) (k : ℕ) :
    ∑ i : Fin k, (A.zeroOutsideBlock S T).singularValue i ≤ ∑ i : Fin k, A.singularValue i :=
  Finset.sum_le_sum fun i _ ↦ singularValue_zeroOutsideBlock_le A S T i

/-- Real top-`k` singular-value sum monotonicity under zeroing row `r₀`. -/
theorem singularValue_zeroOutRow_sum_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (r₀ : m) (k : ℕ) :
    ∑ i : Fin k, (A.zeroOutRow r₀).singularValue i ≤ ∑ i : Fin k, A.singularValue i :=
  Finset.sum_le_sum fun i _ ↦ singularValue_zeroOutRow_le A r₀ i

/-- Real top-`k` singular-value sum monotonicity under zeroing column `c₀`. -/
theorem singularValue_zeroOutCol_sum_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c₀ : n) (k : ℕ) :
    ∑ i : Fin k, (A.zeroOutCol c₀).singularValue i ≤ ∑ i : Fin k, A.singularValue i :=
  Finset.sum_le_sum fun i _ ↦ singularValue_zeroOutCol_le A c₀ i

end SingularValueSums

/-! ### 5. Non-Degenerate Concrete Witnesses -/

section Witnesses

private theorem singularValue_zero_fin_one_row {k : ℕ} (B : Matrix (Fin 1) (Fin k) ℝ) :
    B.singularValue 0 = ‖Bᵀ.toEuclideanLin (EuclideanSpace.single 0 1)‖ := by
  rw [← singularValue_transpose, singularValue_def]
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  rw [Bᵀ.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one h1 hu, Finsupp.single_eq_same]

/-- **Strict singular-value decrease under row and column zeroing**: for the `2 × 2` all-ones
matrix `J`, `σ_0(J) = 2`, whereas zeroing row `0` or column `0` drops the top singular value
strictly to `√2 < 2`. -/
theorem singularValue_zeroOutRow_zeroOutCol_fin_two_strict :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    J.singularValue 0 = 2 ∧
      (J.zeroOutRow 0).singularValue 0 = Real.sqrt 2 ∧
      (J.zeroOutCol 0).singularValue 0 = Real.sqrt 2 ∧
      (J.zeroOutRow 0).singularValue 0 < J.singularValue 0 ∧
      (J.zeroOutCol 0).singularValue 0 < J.singularValue 0 := by
  intro J
  have hJ0 : J.singularValue 0 = 2 := singularValue_submatrix_ones_fin_two_strict.2.2.1
  have hrow_eq : (J.zeroOutRow 0).singularValue 0 =
      (J.submatrix (fun _ : Fin 1 ↦ (1 : Fin 2)) id).singularValue 0 := by
    refine singularValue_eq_submatrix_of_zero_outside J (J.zeroOutRow 0)
      (fun a b _ ↦ Subsingleton.elim a b) Function.injective_id (fun _ b ↦ ?_) (fun i j hij ↦ ?_) 0
    · simp [J]
    · rcases hij with hi | hj
      · have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exact False.elim (hi ⟨0, rfl⟩)
        subst hi0
        exact zeroOutRow_apply_eq J 0 j
      · exact False.elim (hj ⟨j, rfl⟩)
  have hrow_val : (J.zeroOutRow 0).singularValue 0 = Real.sqrt 2 := by
    rw [hrow_eq, singularValue_zero_fin_one_row]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [J, toLpLin_apply, submatrix_apply, transpose_apply, Matrix.of_apply, mulVec,
      dotProduct, Fin.sum_univ_one]
    norm_num [PiLp.single_apply]
  have hcol_val : (J.zeroOutCol 0).singularValue 0 = Real.sqrt 2 := by
    have hT : (J.zeroOutCol 0)ᵀ = J.zeroOutRow 0 := by
      have hJT : Jᵀ = J := by ext i j; rfl
      rw [transpose_zeroOutCol, hJT]
    rw [← singularValue_transpose, hT, hrow_val]
  have hlt : Real.sqrt 2 < 2 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨hJ0, hrow_val, hcol_val, by linarith, by linarith⟩

/-- **Exact singular-value equality on a zero-padded `1 × 1` block inside a `2 × 2` matrix**:
for the `2 × 2` all-ones matrix `J`, zeroing all entries outside `{0} × {0}` produces top singular
value `1`, matching the `(0, 0)` submatrix and strictly below `σ_0(J) = 2`, while the second
singular value is `0`. -/
theorem singularValue_zeroOutsideBlock_fin_two_eq :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let r₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    (J.zeroOutsideBlock {0} {0}).singularValue 0 = (J.submatrix r₀ r₀).singularValue 0 ∧
      (J.zeroOutsideBlock {0} {0}).singularValue 0 = 1 ∧
      (J.zeroOutsideBlock {0} {0}).singularValue 1 = 0 ∧
      (J.zeroOutsideBlock {0} {0}).singularValue 0 < J.singularValue 0 := by
  intro J r₀
  have hJ0 : J.singularValue 0 = 2 := singularValue_submatrix_ones_fin_two_strict.2.2.1
  have hsub : (J.submatrix r₀ r₀).singularValue 0 = 1 :=
    singularValue_submatrix_ones_fin_two_strict.2.1
  have himg : Finset.univ.image r₀ = ({0} : Finset (Fin 2)) := by
    ext i
    simp [r₀]
  have h0 : (J.zeroOutsideBlock {0} {0}).singularValue 0 = (J.submatrix r₀ r₀).singularValue 0 := by
    rw [← himg]
    exact singularValue_zeroOutsideBlock_eq_submatrix J
      (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b) 0
  have h1 : (J.zeroOutsideBlock {0} {0}).singularValue 1 = 0 := by
    rw [← himg, singularValue_zeroOutsideBlock_eq_submatrix J
      (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b) 1,
      singularValue_def]
    exact (J.submatrix r₀ r₀).toEuclideanLin.singularValues_of_finrank_le (by simp)
  exact ⟨h0, h0.trans hsub, h1, by linarith⟩

end Witnesses

end Matrix
