module

public import PaperLib.Combinatorics.Permutation.MatrixPattern.Symmetry

/-!
# Once-Separable Zero-One Matrix Patterns

Block-diagonal (`blockDiagZero`) and block-antidiagonal (`blockAntiDiagZero`) decompositions of
Boolean `0`-`1` matrices, the `IsOnceSeparable` predicate, its explicit cut-index characterization
(`isOnceSeparable_iff_cut`), dihedral invariance laws, the corner-entry separability criterion for
permutation matrices (`isOnceSeparable_of_corner_one_of_isPermMatrix`), and computable decidability
(`instDecidableIsOnceSeparable`).

## Main definitions

* `blockDiagZero`, `blockAntiDiagZero`: block-diagonal and block-antidiagonal `0`-`1` matrix sums.
* `IsOnceSeparable`: once-separable matrix pattern predicate.
* `instDecidableIsOnceSeparable`: computable decidability instance for `IsOnceSeparable`.

## Main results

* `isOnceSeparable_iff_cut`: explicit cut-index characterization of `IsOnceSeparable`.
* `isOnceSeparable_reflectCols_iff`, `isOnceSeparable_rotate90CW_iff`,
  `isOnceSeparable_rotate90CCW_iff`, `isOnceSeparable_rotate180_iff` (along with invariance under
  transposition and row reflection): dihedral invariance of once-separability.
* `isOnceSeparable_of_corner_one_of_isPermMatrix`: every `k × k` (`k ≥ 2`) permutation matrix
  having a `true` entry in any of its four corners is once-separable.

## References

* R. Fulek and B. Keszegh, *Saturation problems about forbidden 0-1 submatrices*,
  SIAM J. Discrete Math. 35 (2021), 1964–1977, DOI: `10.1137/20m1376327`.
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

section OnceSeparable

/-- Form the `(p₁ + p₂) × (q₁ + q₂)` block-diagonal Boolean matrix with `A` in the top-left
block, `B` in the bottom-right block, and `false` in the off-diagonal blocks. -/
@[expose]
def blockDiagZero {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool) :
    Matrix (Fin (p₁ + p₂)) (Fin (q₁ + q₂)) Bool :=
  Matrix.of fun i j ↦
    if hi : i.val < p₁ then
      if hj : j.val < q₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else
      if hj : j.val < q₁ then false else B ⟨i.val - p₁, by omega⟩ ⟨j.val - q₁, by omega⟩

theorem blockDiagZero_def {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool) :
    blockDiagZero A B = Matrix.of fun i j ↦
      if hi : i.val < p₁ then
        if hj : j.val < q₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
      else if hj : j.val < q₁ then false else B ⟨i.val - p₁, by omega⟩ ⟨j.val - q₁, by omega⟩ :=
  rfl

theorem blockDiagZero_apply {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool)
    (i : Fin (p₁ + p₂)) (j : Fin (q₁ + q₂)) : blockDiagZero A B i j =
      if hi : i.val < p₁ then
        if hj : j.val < q₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
      else if hj : j.val < q₁ then false else B ⟨i.val - p₁, by omega⟩ ⟨j.val - q₁, by omega⟩ :=
  rfl

@[simp, grind =] theorem blockDiagZero_apply_topLeft {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool)
    (i : Fin p₁) (j : Fin q₁) :
    blockDiagZero A B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = A i j := by
  simp [blockDiagZero_apply]

@[simp, grind =] theorem blockDiagZero_apply_topRight {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool)
    (i : Fin p₁) (j : Fin q₂) :
    blockDiagZero A B ⟨i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩ = false := by
  simp only [blockDiagZero_apply, i.isLt, ↓reduceDIte]; split_ifs <;> [omega; rfl]

@[simp, grind =] theorem blockDiagZero_apply_botLeft {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool)
    (i : Fin p₂) (j : Fin q₁) :
    blockDiagZero A B ⟨p₁ + i.val, by omega⟩ ⟨j.val, by omega⟩ = false := by
  simp only [blockDiagZero_apply]; split_ifs <;> first | rfl | omega

@[simp, grind =] theorem blockDiagZero_apply_botRight {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool)
    (i : Fin p₂) (j : Fin q₂) :
    blockDiagZero A B ⟨p₁ + i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩ = B i j := by
  simp only [blockDiagZero_apply]
  split_ifs <;> first | omega | (congr 1 <;> exact Fin.ext (by dsimp; omega))

/-- Form the `(p₁ + p₂) × (q₁ + q₂)` block-antidiagonal Boolean matrix with `A` in the top-right
block, `B` in the bottom-left block, and `false` in the diagonal blocks. -/
@[expose]
def blockAntiDiagZero {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool) :
    Matrix (Fin (p₁ + p₂)) (Fin (q₁ + q₂)) Bool :=
  Matrix.of fun i j ↦
    if hi : i.val < p₁ then
      if hj : j.val < q₁ then false else A ⟨i.val, hi⟩ ⟨j.val - q₁, by omega⟩
    else
      if hj : j.val < q₁ then B ⟨i.val - p₁, by omega⟩ ⟨j.val, hj⟩ else false

theorem blockAntiDiagZero_def {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool) :
    blockAntiDiagZero A B = Matrix.of fun i j ↦
      if hi : i.val < p₁ then
        if hj : j.val < q₁ then false else A ⟨i.val, hi⟩ ⟨j.val - q₁, by omega⟩
      else if hj : j.val < q₁ then B ⟨i.val - p₁, by omega⟩ ⟨j.val, hj⟩ else false :=
  rfl

theorem blockAntiDiagZero_apply {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool)
    (i : Fin (p₁ + p₂)) (j : Fin (q₁ + q₂)) : blockAntiDiagZero A B i j =
      if hi : i.val < p₁ then
        if hj : j.val < q₁ then false else A ⟨i.val, hi⟩ ⟨j.val - q₁, by omega⟩
      else if hj : j.val < q₁ then B ⟨i.val - p₁, by omega⟩ ⟨j.val, hj⟩ else false :=
  rfl

@[simp, grind =] theorem blockAntiDiagZero_apply_topLeft {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool)
    (i : Fin p₁) (j : Fin q₁) :
    blockAntiDiagZero A B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = false := by
  simp [blockAntiDiagZero_apply]

@[simp, grind =] theorem blockAntiDiagZero_apply_topRight {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool)
    (i : Fin p₁) (j : Fin q₂) :
    blockAntiDiagZero A B ⟨i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩ = A i j := by
  simp only [blockAntiDiagZero_apply, i.isLt, ↓reduceDIte]
  split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp, grind =] theorem blockAntiDiagZero_apply_botLeft {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool)
    (i : Fin p₂) (j : Fin q₁) :
    blockAntiDiagZero A B ⟨p₁ + i.val, by omega⟩ ⟨j.val, by omega⟩ = B i j := by
  simp only [blockAntiDiagZero_apply]
  split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; omega))

@[simp, grind =] theorem blockAntiDiagZero_apply_botRight {p₁ q₁ p₂ q₂ : ℕ}
    (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool)
    (i : Fin p₂) (j : Fin q₂) :
    blockAntiDiagZero A B ⟨p₁ + i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩ = false := by
  simp only [blockAntiDiagZero_apply]; split_ifs <;> first | rfl | omega

/-- A `p × q` Boolean matrix `P` is once-separable if it decomposes as `blockDiagZero A B` or
`blockAntiDiagZero A B` for two nonempty patterns `A` and `B`. -/
@[expose]
def IsOnceSeparable {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) : Prop :=
  (∃ (p₁ q₁ p₂ q₂ : ℕ) (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool),
    IsPattern A ∧ IsPattern B ∧ ∃ (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q),
      ∀ i j, P (i.cast hp) (j.cast hq) = blockDiagZero A B i j) ∨
  (∃ (p₁ q₁ p₂ q₂ : ℕ) (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool),
    IsPattern A ∧ IsPattern B ∧ ∃ (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q),
      ∀ i j, P (i.cast hp) (j.cast hq) = blockAntiDiagZero A B i j)

theorem isOnceSeparable_def {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable P ↔
    (∃ (p₁ q₁ p₂ q₂ : ℕ) (A : Matrix (Fin p₁) (Fin q₁) Bool) (B : Matrix (Fin p₂) (Fin q₂) Bool),
      IsPattern A ∧ IsPattern B ∧ ∃ (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q),
        ∀ i j, P (i.cast hp) (j.cast hq) = blockDiagZero A B i j) ∨
    (∃ (p₁ q₁ p₂ q₂ : ℕ) (A : Matrix (Fin p₁) (Fin q₂) Bool) (B : Matrix (Fin p₂) (Fin q₁) Bool),
      IsPattern A ∧ IsPattern B ∧ ∃ (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q),
        ∀ i j, P (i.cast hp) (j.cast hq) = blockAntiDiagZero A B i j) :=
  Iff.rfl

/-- Cut characterization of `IsOnceSeparable`. -/
theorem isOnceSeparable_iff_cut {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsOnceSeparable P ↔
      ∃ p₁ q₁ : ℕ, 0 < p₁ ∧ p₁ < p ∧ 0 < q₁ ∧ q₁ < q ∧
        (((∃ i : Fin p, ∃ j : Fin q, i.val < p₁ ∧ j.val < q₁ ∧ P i j = true) ∧
          (∃ i : Fin p, ∃ j : Fin q, p₁ ≤ i.val ∧ q₁ ≤ j.val ∧ P i j = true) ∧
          (∀ i : Fin p, ∀ j : Fin q, i.val < p₁ → q₁ ≤ j.val → P i j = false) ∧
          (∀ i : Fin p, ∀ j : Fin q, p₁ ≤ i.val → j.val < q₁ → P i j = false)) ∨
         ((∃ i : Fin p, ∃ j : Fin q, i.val < p₁ ∧ q₁ ≤ j.val ∧ P i j = true) ∧
          (∃ i : Fin p, ∃ j : Fin q, p₁ ≤ i.val ∧ j.val < q₁ ∧ P i j = true) ∧
          (∀ i : Fin p, ∀ j : Fin q, i.val < p₁ → j.val < q₁ → P i j = false) ∧
          (∀ i : Fin p, ∀ j : Fin q, p₁ ≤ i.val → q₁ ≤ j.val → P i j = false))) := by
  constructor
  · rintro (⟨p₁, q₁, p₂, q₂, A, B, ⟨iA, jA, hA⟩, ⟨iB, jB, hB⟩, hp, hq, hEq⟩ |
      ⟨p₁, q₁, p₂, q₂, A, B, ⟨iA, jA, hA⟩, ⟨iB, jB, hB⟩, hp, hq, hEq⟩)
    · have hp₁ := iA.pos; have hp₂ := iB.pos; have hq₁ := jA.pos; have hq₂ := jB.pos
      refine ⟨p₁, q₁, hp₁, by omega, hq₁, by omega, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
      · exact ⟨⟨iA.val, by omega⟩, ⟨jA.val, by omega⟩, iA.isLt, jA.isLt,
          (hEq ⟨iA.val, by omega⟩ ⟨jA.val, by omega⟩).trans
            ((blockDiagZero_apply_topLeft A B iA jA).trans hA)⟩
      · exact ⟨⟨p₁ + iB.val, by omega⟩, ⟨q₁ + jB.val, by omega⟩,
          by dsimp; omega, by dsimp; omega,
          (hEq ⟨p₁ + iB.val, by omega⟩ ⟨q₁ + jB.val, by omega⟩).trans
            ((blockDiagZero_apply_botRight A B iB jB).trans hB)⟩
      · intro i j hi hj
        have h1 := hEq ⟨i.val, by omega⟩ ⟨q₁ + (j.val - q₁), by omega⟩
        rw [show (⟨i.val, by omega⟩ : Fin (p₁ + p₂)).cast hp = i from Fin.ext rfl,
          show (⟨q₁ + (j.val - q₁), by omega⟩ : Fin (q₁ + q₂)).cast hq = j from
            Fin.ext (by dsimp; omega)] at h1
        exact h1.trans (blockDiagZero_apply_topRight A B ⟨i.val, hi⟩ ⟨j.val - q₁, by omega⟩)
      · intro i j hi hj
        have h1 := hEq ⟨p₁ + (i.val - p₁), by omega⟩ ⟨j.val, by omega⟩
        rw [show (⟨p₁ + (i.val - p₁), by omega⟩ : Fin (p₁ + p₂)).cast hp = i from
            Fin.ext (by dsimp; omega),
          show (⟨j.val, by omega⟩ : Fin (q₁ + q₂)).cast hq = j from Fin.ext rfl] at h1
        exact h1.trans (blockDiagZero_apply_botLeft A B ⟨i.val - p₁, by omega⟩ ⟨j.val, hj⟩)
    · have hp₁ := iA.pos; have hp₂ := iB.pos; have hq₁ := jB.pos; have hq₂ := jA.pos
      refine ⟨p₁, q₁, hp₁, by omega, hq₁, by omega, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · exact ⟨⟨iA.val, by omega⟩, ⟨q₁ + jA.val, by omega⟩, iA.isLt, by dsimp; omega,
          (hEq ⟨iA.val, by omega⟩ ⟨q₁ + jA.val, by omega⟩).trans
            ((blockAntiDiagZero_apply_topRight A B iA jA).trans hA)⟩
      · exact ⟨⟨p₁ + iB.val, by omega⟩, ⟨jB.val, by omega⟩, by dsimp; omega, jB.isLt,
          (hEq ⟨p₁ + iB.val, by omega⟩ ⟨jB.val, by omega⟩).trans
            ((blockAntiDiagZero_apply_botLeft A B iB jB).trans hB)⟩
      · intro i j hi hj
        have h1 := hEq ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        rw [show (⟨i.val, by omega⟩ : Fin (p₁ + p₂)).cast hp = i from Fin.ext rfl,
          show (⟨j.val, by omega⟩ : Fin (q₁ + q₂)).cast hq = j from Fin.ext rfl] at h1
        exact h1.trans (blockAntiDiagZero_apply_topLeft A B ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      · intro i j hi hj
        have h1 := hEq ⟨p₁ + (i.val - p₁), by omega⟩ ⟨q₁ + (j.val - q₁), by omega⟩
        rw [show (⟨p₁ + (i.val - p₁), by omega⟩ : Fin (p₁ + p₂)).cast hp = i from
            Fin.ext (by dsimp; omega),
          show (⟨q₁ + (j.val - q₁), by omega⟩ : Fin (q₁ + q₂)).cast hq = j from
            Fin.ext (by dsimp; omega)] at h1
        exact h1.trans
          (blockAntiDiagZero_apply_botRight A B ⟨i.val - p₁, by omega⟩ ⟨j.val - q₁, by omega⟩)
  · rintro ⟨p₁, q₁, _, hpp, _, hqq,
      (⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTR, hBL⟩ |
       ⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTL, hBR⟩)⟩
    · left; let p₂ := p - p₁; let q₂ := q - q₁
      let A : Matrix (Fin p₁) (Fin q₁) Bool :=
        Matrix.of fun i j ↦ P ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      let B : Matrix (Fin p₂) (Fin q₂) Bool :=
        Matrix.of fun i j ↦ P ⟨p₁ + i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩
      refine ⟨p₁, q₁, p₂, q₂, A, B, ⟨⟨i₁.val, hi₁⟩, ⟨j₁.val, hj₁⟩, h1⟩,
        ⟨⟨i₂.val - p₁, by omega⟩, ⟨j₂.val - q₁, by omega⟩, ?_⟩, by omega, by omega, fun i j ↦ ?_⟩
      · simp only [B, Matrix.of_apply]
        rw [show (⟨p₁ + (i₂.val - p₁), by omega⟩ : Fin p) = i₂ from Fin.ext (by dsimp; omega),
          show (⟨q₁ + (j₂.val - q₁), by omega⟩ : Fin q) = j₂ from Fin.ext (by dsimp; omega), h2]
      · rw [blockDiagZero_apply]; split_ifs with hi hj1 hj2
        · simp only [A, Matrix.of_apply]; congr 1
        · exact hTR (i.cast _) (j.cast _) hi (by simp only [Fin.val_cast]; omega)
        · exact hBL (i.cast _) (j.cast _) (by simp only [Fin.val_cast]; omega) hj2
        · simp only [B, Matrix.of_apply]
          congr 1 <;> exact Fin.ext (by simp only [Fin.val_cast]; omega)
    · right; let p₂ := p - p₁; let q₂ := q - q₁
      let A : Matrix (Fin p₁) (Fin q₂) Bool :=
        Matrix.of fun i j ↦ P ⟨i.val, by omega⟩ ⟨q₁ + j.val, by omega⟩
      let B : Matrix (Fin p₂) (Fin q₁) Bool :=
        Matrix.of fun i j ↦ P ⟨p₁ + i.val, by omega⟩ ⟨j.val, by omega⟩
      refine ⟨p₁, q₁, p₂, q₂, A, B, ⟨⟨i₁.val, hi₁⟩, ⟨j₁.val - q₁, by omega⟩, ?_⟩,
        ⟨⟨i₂.val - p₁, by omega⟩, ⟨j₂.val, hj₂⟩, ?_⟩, by omega, by omega, fun i j ↦ ?_⟩
      · simp only [A, Matrix.of_apply]
        rw [show (⟨q₁ + (j₁.val - q₁), by omega⟩ : Fin q) = j₁ from Fin.ext (by dsimp; omega), h1]
      · simp only [B, Matrix.of_apply]
        rw [show (⟨p₁ + (i₂.val - p₁), by omega⟩ : Fin p) = i₂ from Fin.ext (by dsimp; omega), h2]
      · rw [blockAntiDiagZero_apply]; split_ifs with hi hj1 hj2
        · exact hTL (i.cast _) (j.cast _) hi hj1
        · simp only [A, Matrix.of_apply]; congr 1
          exact Fin.ext (by simp only [Fin.val_cast]; omega)
        · simp only [B, Matrix.of_apply]; congr 1
          exact Fin.ext (by simp only [Fin.val_cast]; omega)
        · exact hBR (i.cast _) (j.cast _) (by simp only [Fin.val_cast]; omega)
            (by simp only [Fin.val_cast]; omega)

private theorem isOnceSeparable_transpose_imp {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsOnceSeparable P → IsOnceSeparable Pᵀ := by
  rw [isOnceSeparable_iff_cut, isOnceSeparable_iff_cut]
  rintro ⟨p₁, q₁, hp0, hpp, hq0, hqq,
    (⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTR, hBL⟩ |
     ⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTL, hBR⟩)⟩
  · refine ⟨q₁, p₁, hq0, hqq, hp0, hpp, Or.inl ⟨⟨j₁, i₁, hj₁, hi₁, h1⟩, ⟨j₂, i₂, hj₂, hi₂, h2⟩,
      fun j i hj hi ↦ hBL i j hi hj, fun j i hj hi ↦ hTR i j hi hj⟩⟩
  · refine ⟨q₁, p₁, hq0, hqq, hp0, hpp, Or.inr ⟨⟨j₂, i₂, hj₂, hi₂, h2⟩, ⟨j₁, i₁, hj₁, hi₁, h1⟩,
      fun j i hj hi ↦ hTL i j hi hj, fun j i hj hi ↦ hBR i j hi hj⟩⟩

@[simp, grind =] theorem isOnceSeparable_transpose_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable Pᵀ ↔ IsOnceSeparable P :=
  ⟨fun h ↦ by simpa only [Matrix.transpose_transpose] using isOnceSeparable_transpose_imp Pᵀ h,
   isOnceSeparable_transpose_imp P⟩

private theorem isOnceSeparable_reflectRows_imp {p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    IsOnceSeparable P → IsOnceSeparable (reflectRows P) := by
  rw [isOnceSeparable_iff_cut, isOnceSeparable_iff_cut]
  rintro ⟨p₁, q₁, hp0, hpp, hq0, hqq,
    (⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTR, hBL⟩ |
     ⟨⟨i₁, j₁, hi₁, hj₁, h1⟩, ⟨i₂, j₂, hi₂, hj₂, h2⟩, hTL, hBR⟩)⟩
  · refine ⟨p - p₁, q₁, by omega, by omega, hq0, hqq, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
    · refine ⟨i₂.rev, j₂, by simp only [Fin.val_rev]; omega, hj₂, ?_⟩
      rw [reflectRows_apply]; convert h2 using 2
      exact Fin.ext (by dsimp only [Fin.val_rev]; omega)
    · refine ⟨i₁.rev, j₁, by simp only [Fin.val_rev]; omega, hj₁, ?_⟩
      rw [reflectRows_apply]; convert h1 using 2
      exact Fin.ext (by dsimp only [Fin.val_rev]; omega)
    · intro i j hi hj; rw [reflectRows_apply]
      exact hBL ⟨p - 1 - i.val, by omega⟩ j (by dsimp; omega) hj
    · intro i j hi hj; rw [reflectRows_apply]
      exact hTR ⟨p - 1 - i.val, by omega⟩ j (by dsimp; omega) hj
  · refine ⟨p - p₁, q₁, by omega, by omega, hq0, hqq, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · refine ⟨i₂.rev, j₂, by simp only [Fin.val_rev]; omega, hj₂, ?_⟩
      rw [reflectRows_apply]; convert h2 using 2
      exact Fin.ext (by dsimp only [Fin.val_rev]; omega)
    · refine ⟨i₁.rev, j₁, by simp only [Fin.val_rev]; omega, hj₁, ?_⟩
      rw [reflectRows_apply]; convert h1 using 2
      exact Fin.ext (by dsimp only [Fin.val_rev]; omega)
    · intro i j hi hj; rw [reflectRows_apply]
      exact hBR ⟨p - 1 - i.val, by omega⟩ j (by dsimp; omega) hj
    · intro i j hi hj; rw [reflectRows_apply]
      exact hTL ⟨p - 1 - i.val, by omega⟩ j (by dsimp; omega) hj

@[simp, grind =] theorem isOnceSeparable_reflectRows_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable (reflectRows P) ↔ IsOnceSeparable P :=
  ⟨fun h ↦ by simpa only [reflectRows_reflectRows] using isOnceSeparable_reflectRows_imp _ h,
   isOnceSeparable_reflectRows_imp P⟩

@[simp, grind =] theorem isOnceSeparable_reflectCols_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable (reflectCols P) ↔ IsOnceSeparable P := by
  rw [← isOnceSeparable_transpose_iff (reflectCols P), reflectCols_transpose]
  simp only [isOnceSeparable_reflectRows_iff, isOnceSeparable_transpose_iff]

@[simp, grind =] theorem isOnceSeparable_rotate90CW_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable (rotate90CW P) ↔ IsOnceSeparable P := by
  rw [rotate90CW_eq_transpose_reflectRows]
  simp only [isOnceSeparable_transpose_iff, isOnceSeparable_reflectRows_iff]

@[simp, grind =] theorem isOnceSeparable_rotate90CCW_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable (rotate90CCW P) ↔ IsOnceSeparable P := by
  rw [rotate90CCW_eq_reflectRows_transpose]
  simp only [isOnceSeparable_reflectRows_iff, isOnceSeparable_transpose_iff]

@[simp, grind =] theorem isOnceSeparable_rotate180_iff {p q : ℕ}
    (P : Matrix (Fin p) (Fin q) Bool) : IsOnceSeparable (rotate180 P) ↔ IsOnceSeparable P := by
  rw [rotate180_def]
  simp only [isOnceSeparable_reflectRows_iff, isOnceSeparable_reflectCols_iff]

private theorem isOnceSeparable_of_topLeft_one_of_isPermMatrix {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) Bool} (hP : IsPermMatrix P)
    (h00 : P ⟨0, by omega⟩ ⟨0, by omega⟩ = true) :
    IsOnceSeparable P := by
  rw [isOnceSeparable_iff_cut]
  refine ⟨1, 1, Nat.zero_lt_one, hk, Nat.zero_lt_one, hk, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Nat.zero_lt_one, Nat.zero_lt_one, h00⟩
  · obtain ⟨j, hj, -⟩ := hP.1 ⟨1, by omega⟩
    have hj_ne : j ≠ ⟨0, by omega⟩ := by
      rintro rfl
      obtain ⟨i₀, -, hi₀_uniq⟩ := hP.2 ⟨0, by omega⟩
      have h1 : (⟨1, by omega⟩ : Fin k) = i₀ := hi₀_uniq ⟨1, by omega⟩ hj
      have h0 : (⟨0, by omega⟩ : Fin k) = i₀ := hi₀_uniq ⟨0, by omega⟩ h00
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (h1.trans h0.symm)
      omega
    have hj_pos : 1 ≤ j.val := by
      have h0 : j.val ≠ 0 := fun h : j.val = 0 ↦ hj_ne (Fin.ext (by dsimp; exact h))
      omega
    exact ⟨⟨1, by omega⟩, j, le_rfl, hj_pos, hj⟩
  · intro i j hi hj
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi0]
    cases hij : P ⟨0, by omega⟩ j with
    | false => rfl
    | true =>
      obtain ⟨j₀, -, hj₀_uniq⟩ := hP.1 ⟨0, by omega⟩
      have hEq : j = ⟨0, by omega⟩ :=
        (hj₀_uniq j hij).trans (hj₀_uniq ⟨0, by omega⟩ h00).symm
      have hjval : j.val = (⟨0, by omega⟩ : Fin k).val := congrArg Fin.val hEq
      dsimp at hjval; omega
  · intro i j hi hj
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]
    cases hij : P i ⟨0, by omega⟩ with
    | false => rfl
    | true =>
      obtain ⟨i₀, -, hi₀_uniq⟩ := hP.2 ⟨0, by omega⟩
      have hEq : i = ⟨0, by omega⟩ :=
        (hi₀_uniq i hij).trans (hi₀_uniq ⟨0, by omega⟩ h00).symm
      have hival : i.val = (⟨0, by omega⟩ : Fin k).val := congrArg Fin.val hEq
      dsimp at hival; omega

/-- Any `k × k` permutation matrix (`k ≥ 2`) having a `true` entry in any of the four corners
`(0, 0)`, `(0, k - 1)`, `(k - 1, 0)`, or `(k - 1, k - 1)` is once-separable. -/
theorem isOnceSeparable_of_corner_one_of_isPermMatrix {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) Bool} (hP : IsPermMatrix P)
    (hcorner :
      P ⟨0, by omega⟩ ⟨0, by omega⟩ = true ∨
      P ⟨0, by omega⟩ ⟨k - 1, by omega⟩ = true ∨
      P ⟨k - 1, by omega⟩ ⟨0, by omega⟩ = true ∨
      P ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ = true) :
    IsOnceSeparable P := by
  rcases hcorner with h | h | h | h
  · exact isOnceSeparable_of_topLeft_one_of_isPermMatrix hk hP h
  · rw [← isOnceSeparable_reflectCols_iff]
    exact isOnceSeparable_of_topLeft_one_of_isPermMatrix hk
      ((isPermMatrix_reflectCols_iff P).mpr hP) (by simpa [reflectCols_apply] using h)
  · rw [← isOnceSeparable_reflectRows_iff]
    exact isOnceSeparable_of_topLeft_one_of_isPermMatrix hk
      ((isPermMatrix_reflectRows_iff P).mpr hP) (by simpa [reflectRows_apply] using h)
  · rw [← isOnceSeparable_rotate180_iff]
    exact isOnceSeparable_of_topLeft_one_of_isPermMatrix hk
      ((isPermMatrix_rotate180_iff P).mpr hP) (by simpa [rotate180_apply] using h)

/-- Computable decidability of `IsOnceSeparable`. -/
instance instDecidableIsOnceSeparable {p q : ℕ} :
    DecidablePred (IsOnceSeparable (p := p) (q := q)) := fun P ↦
  let rows := List.finRange p
  let cols := List.finRange q
  have hiff :
      ((List.range p).any fun p₁ ↦ (List.range q).any fun q₁ ↦
        decide (0 < p₁ ∧ 0 < q₁) &&
          (((rows.any fun i ↦ cols.any fun j ↦ decide (i.val < p₁ ∧ j.val < q₁ ∧ P i j = true)) &&
            (rows.any fun i ↦ cols.any fun j ↦ decide (p₁ ≤ i.val ∧ q₁ ≤ j.val ∧ P i j = true)) &&
            (rows.all fun i ↦ cols.all fun j ↦ decide (i.val < p₁ → q₁ ≤ j.val → P i j = false)) &&
            (rows.all fun i ↦ cols.all fun j ↦ decide (p₁ ≤ i.val → j.val < q₁ → P i j = false))) ||
           ((rows.any fun i ↦ cols.any fun j ↦ decide (i.val < p₁ ∧ q₁ ≤ j.val ∧ P i j = true)) &&
            (rows.any fun i ↦ cols.any fun j ↦ decide (p₁ ≤ i.val ∧ j.val < q₁ ∧ P i j = true)) &&
            (rows.all fun i ↦ cols.all fun j ↦ decide (i.val < p₁ → j.val < q₁ → P i j = false)) &&
            (rows.all fun i ↦ cols.all fun j ↦
              decide (p₁ ≤ i.val → q₁ ≤ j.val → P i j = false))))) = true ↔
      IsOnceSeparable P := by
    rw [isOnceSeparable_iff_cut]
    simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and,
      Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, forall_true_left,
      decide_eq_true_eq, and_assoc, rows, cols]
    constructor
    · rintro ⟨p₁, hp₁, q₁, hq₁, hp0, hq0, h⟩
      exact ⟨p₁, q₁, hp0, hp₁, hq0, hq₁, h⟩
    · rintro ⟨p₁, q₁, hp0, hp₁, hq0, hq₁, h⟩
      exact ⟨p₁, hp₁, q₁, hq₁, hp0, hq0, h⟩
  @decidable_of_iff _ _ hiff inferInstance

end OnceSeparable

end PaperLib.MatrixPattern
