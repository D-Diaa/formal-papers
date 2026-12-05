module

public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.MatroidRelaxation.ReducedMatrix
public import PaperLib.Combinatorics.StructuralDecomposition.ThickTeInterlace

/-!
# Complement Total Unimodularity and Truemper's Almost-Representation Theorem

Complement total unimodularity for `{0, 1}`-matrices, Truemper's bordered binary and ternary
matrices $D_2(U)$ and $D_3(U)$, the exceptional circuit–hyperplane $\mathcal{J}$ of
$M[I \mid D_2(U)]$, and both directions of Truemper's ternary almost-representation theorem.

## Main declarations

- **Complement TU (`Matrix`)**: `rowComplement_apply`, `colComplement_apply`,
  `IsBinaryMatrix.rowComplement`, `IsBinaryMatrix.colComplement`,
  `IsBinaryMatrix.of_isComplementEquiv`, `IsBinaryMatrix.rowComplement_involutive`,
  `IsBinaryMatrix.colComplement_involutive`, `IsComplementEquiv.symm`, `IsComplementEquiv.trans`,
  `IsComplementEquiv.transpose`, `IsComplementTU`, `IsComplementTU.isTotallyUnimodular`,
  `IsComplementTU.of_isComplementEquiv`, `IsComplementTU.transpose`, `IsComplementTU.submatrix`,
  `IsComplementTU.submatrix_equiv`.
- **Bordered matrices (`Matrix`)**: `truemperD2Ext`, `truemperD3Ext`, `finZeroSumEquiv`,
  `truemperD2Fin`, `truemperD3Fin`, `tuckerPivot_truemperD2Ext_inr_inl`,
  `tuckerPivot_truemperD2Ext_inl_inr`.
- **Exceptional circuit–hyperplane (`Matroid`)**:
  `reducedVectorMatroid_truemperD2Ext_isCircuit_singleExchangeSet`,
  `reducedVectorMatroid_truemperD2Ext_isHyperplane_singleExchangeSet`,
  `reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet`,
  `reducedVectorMatroid_truemperD3Ext_isBase_singleExchangeSet`, and their `Fin` counterparts.
- **Truemper's theorem (`Matrix`, `Matroid`)**:
  `IsComplementTU.truemperD2Ext_det_ne_zero_iff_truemperD3Ext`,
  `isComplementTU_of_truemperD2Ext_det_ne_zero_iff`,
  `relax_reducedVectorMatroid_truemperD2Ext_eq_truemperD3Ext`,
  `relax_truemperD2Ext_isTernary_iff`, `relax_truemperD2Fin_isTernary_iff`.
- **Witnesses**: `Matrix.isComplementTU_zero_fin_two`,
  `Matrix.not_isComplementTU_oddCycleCoreThree`,
  `Matroid.relax_truemperD2Fin_zero_fin_two_isTernary`,
  `Matroid.not_relax_truemperD2Fin_oddCycleCoreThree_isTernary`.
-/

@[expose] public section

open Set Function Matrix

namespace Matrix

/-! ### 1. Complement Operations and Complement Total Unimodularity -/

section ComplementAPI

variable {p q p' q' : Type*}

@[simp, grind =] lemma rowComplement_apply [DecidableEq p] (U : Matrix p q ℤ) (i₀ i : p) (j : q) :
    rowComplement U i₀ i j = if i = i₀ then U i₀ j else (U i j - U i₀ j) ^ 2 := rfl

@[simp, grind =] lemma colComplement_apply [DecidableEq q] (U : Matrix p q ℤ) (j₀ : q) (i : p)
    (j : q) : colComplement U j₀ i j = if j = j₀ then U i j₀ else (U i j - U i j₀) ^ 2 := rfl

lemma rowComplement_transpose [DecidableEq p] (U : Matrix p q ℤ) (i₀ : p) :
    (rowComplement U i₀)ᵀ = colComplement Uᵀ i₀ := by ext j i; rfl

lemma colComplement_transpose [DecidableEq q] (U : Matrix p q ℤ) (j₀ : q) :
    (colComplement U j₀)ᵀ = rowComplement Uᵀ j₀ := by ext j i; rfl

lemma IsBinaryMatrix.transpose {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix) : Uᵀ.IsBinaryMatrix :=
  fun i j ↦ hU j i

lemma IsBinaryMatrix.submatrix {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix) (f : p' → p)
    (g : q' → q) : (U.submatrix f g).IsBinaryMatrix := fun i j ↦ hU (f i) (g j)

lemma IsBinaryMatrix.isSignMatrix {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix) : U.IsSignMatrix :=
  isSignMatrix_iff.mpr fun i j ↦ (hU i j).imp id Or.inl

lemma IsBinaryMatrix.rowComplement [DecidableEq p] {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix)
    (i₀ : p) : (Matrix.rowComplement U i₀).IsBinaryMatrix := fun i j ↦ by
  rw [rowComplement_apply]; split_ifs
  · exact hU i₀ j
  · rcases hU i j with h1 | h1 <;> rcases hU i₀ j with h2 | h2 <;> simp [h1, h2]

lemma IsBinaryMatrix.colComplement [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix)
    (j₀ : q) : (Matrix.colComplement U j₀).IsBinaryMatrix := by
  have h := (hU.transpose.rowComplement j₀).transpose
  rwa [rowComplement_transpose, transpose_transpose] at h

/-- Complement equivalence preserves the `{0, 1}`-matrix property. -/
theorem IsBinaryMatrix.of_isComplementEquiv [DecidableEq p] [DecidableEq q] {U U' : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (heq : U.IsComplementEquiv U') : U'.IsBinaryMatrix := by
  rw [isComplementEquiv_iff] at heq
  induction heq with
  | refl => exact hU
  | tail _ hstep ih => cases hstep with
    | row i => exact ih.rowComplement i
    | col j => exact ih.colComplement j

/-- Row complementation is an involution on `{0, 1}`-matrices. -/
theorem IsBinaryMatrix.rowComplement_involutive [DecidableEq p] {U : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (i₀ : p) :
    Matrix.rowComplement (Matrix.rowComplement U i₀) i₀ = U := by
  ext i j; by_cases hi : i = i₀
  · subst hi; simp
  · simp only [rowComplement_apply, hi, ↓reduceIte]
    rcases hU i j with h1 | h1 <;> rcases hU i₀ j with h2 | h2 <;> simp [h1, h2]

/-- Column complementation is an involution on `{0, 1}`-matrices. -/
theorem IsBinaryMatrix.colComplement_involutive [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (j₀ : q) :
    Matrix.colComplement (Matrix.colComplement U j₀) j₀ = U := by
  have h := congr_arg Matrix.transpose (hU.transpose.rowComplement_involutive j₀)
  simpa [rowComplement_transpose] using h

/-- Reflexivity of `Matrix.IsComplementEquiv`. -/
theorem IsComplementEquiv.refl [DecidableEq p] [DecidableEq q] (U : Matrix p q ℤ) :
    U.IsComplementEquiv U := Relation.ReflTransGen.refl

/-- Transitivity of `Matrix.IsComplementEquiv`. -/
theorem IsComplementEquiv.trans [DecidableEq p] [DecidableEq q] {U₁ U₂ U₃ : Matrix p q ℤ}
    (h₁₂ : U₁.IsComplementEquiv U₂) (h₂₃ : U₂.IsComplementEquiv U₃) : U₁.IsComplementEquiv U₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Symmetry of `Matrix.IsComplementEquiv` on `{0, 1}`-matrices. -/
theorem IsComplementEquiv.symm [DecidableEq p] [DecidableEq q] {U U' : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (heq : U.IsComplementEquiv U') : U'.IsComplementEquiv U := by
  rw [isComplementEquiv_iff] at heq ⊢
  induction heq with
  | refl => exact .refl
  | @tail B _ hAB hBC ih =>
    have hB : B.IsBinaryMatrix := hU.of_isComplementEquiv hAB
    refine Relation.ReflTransGen.trans ?_ ih
    cases hBC with
    | row i =>
      have h1 := Relation.ReflTransGen.single
        (IsComplementEquivStep.row (Matrix.rowComplement B i) i)
      rwa [hB.rowComplement_involutive i] at h1
    | col j =>
      have h1 := Relation.ReflTransGen.single
        (IsComplementEquivStep.col (Matrix.colComplement B j) j)
      rwa [hB.colComplement_involutive j] at h1

/-- Transposition preserves `Matrix.IsComplementEquiv`. -/
theorem IsComplementEquiv.transpose [DecidableEq p] [DecidableEq q] {U U' : Matrix p q ℤ}
    (heq : U.IsComplementEquiv U') : Uᵀ.IsComplementEquiv U'ᵀ := by
  rw [isComplementEquiv_iff] at heq ⊢
  induction heq with
  | refl => exact .refl
  | tail _ hstep ih => cases hstep with
    | row i => exact ih.tail (rowComplement_transpose _ i ▸ .col _ i)
    | col j => exact ih.tail (colComplement_transpose _ j ▸ .row _ j)

lemma submatrix_rowComplement [DecidableEq p] [DecidableEq p'] (U : Matrix p q ℤ) {f : p' → p}
    (hf : Injective f) (g : q' → q) (i₀ : p') :
    (rowComplement U (f i₀)).submatrix f g = rowComplement (U.submatrix f g) i₀ := by
  ext i j; simp [hf.eq_iff]

lemma submatrix_colComplement [DecidableEq q] [DecidableEq q'] (U : Matrix p q ℤ) (f : p' → p)
    {g : q' → q} (hg : Injective g) (j₀ : q') :
    (colComplement U (g j₀)).submatrix f g = colComplement (U.submatrix f g) j₀ := by
  ext i j; simp [hg.eq_iff]

/-- Any matrix complement-equivalent to an injective submatrix `U.submatrix f g` lifts to a
submatrix of a matrix complement-equivalent to `U`. -/
theorem IsComplementEquiv.exists_submatrix [DecidableEq p] [DecidableEq q] [DecidableEq p']
    [DecidableEq q'] {U : Matrix p q ℤ} {f : p' → p} {g : q' → q} (hf : Injective f)
    (hg : Injective g) {W : Matrix p' q' ℤ} (hW : (U.submatrix f g).IsComplementEquiv W) :
    ∃ U' : Matrix p q ℤ, U.IsComplementEquiv U' ∧ U'.submatrix f g = W := by
  rw [isComplementEquiv_iff] at hW
  induction hW with
  | refl => exact ⟨U, IsComplementEquiv.refl U, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨U', hUU', hsub⟩ := ih
    cases hstep with
    | row i₀ => exact ⟨rowComplement U' (f i₀), Relation.ReflTransGen.tail hUU' (.row U' (f i₀)),
        by rw [submatrix_rowComplement U' hf g i₀, hsub]⟩
    | col j₀ => exact ⟨colComplement U' (g j₀), Relation.ReflTransGen.tail hUU' (.col U' (g j₀)),
        by rw [submatrix_colComplement U' f hg j₀, hsub]⟩

/-- A `{0, 1}`-matrix `U` is *complement totally unimodular* if every matrix in its complement orbit
is totally unimodular over `ℤ`. -/
def IsComplementTU [DecidableEq p] [DecidableEq q] (U : Matrix p q ℤ) : Prop :=
  U.IsBinaryMatrix ∧ ∀ U', U.IsComplementEquiv U' → U'.IsTotallyUnimodular

/-- Unfolded definition of `Matrix.IsComplementTU`. -/
lemma isComplementTU_def [DecidableEq p] [DecidableEq q] (U : Matrix p q ℤ) :
    U.IsComplementTU = (U.IsBinaryMatrix ∧ ∀ U', U.IsComplementEquiv U' → U'.IsTotallyUnimodular) :=
  rfl

@[simp, grind =] lemma isComplementTU_iff [DecidableEq p] [DecidableEq q] (U : Matrix p q ℤ) :
    U.IsComplementTU ↔ U.IsBinaryMatrix ∧ ∀ U', U.IsComplementEquiv U' → U'.IsTotallyUnimodular :=
  Iff.rfl

lemma IsComplementTU.isBinaryMatrix [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsComplementTU) : U.IsBinaryMatrix := hU.1

/-- Every complement totally unimodular matrix is totally unimodular. -/
theorem IsComplementTU.isTotallyUnimodular [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsComplementTU) : U.IsTotallyUnimodular := hU.2 U (IsComplementEquiv.refl U)

/-- Complement total unimodularity is invariant across a complement orbit. -/
theorem IsComplementTU.of_isComplementEquiv [DecidableEq p] [DecidableEq q] {U U' : Matrix p q ℤ}
    (hU : U.IsComplementTU) (heq : U.IsComplementEquiv U') : U'.IsComplementTU :=
  ⟨hU.1.of_isComplementEquiv heq, fun U'' h' ↦ hU.2 U'' (heq.trans h')⟩

lemma IsComplementTU.rowComplement [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsComplementTU) (i₀ : p) : (Matrix.rowComplement U i₀).IsComplementTU :=
  hU.of_isComplementEquiv (Relation.ReflTransGen.single (.row U i₀))

lemma IsComplementTU.colComplement [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsComplementTU) (j₀ : q) : (Matrix.colComplement U j₀).IsComplementTU :=
  hU.of_isComplementEquiv (Relation.ReflTransGen.single (.col U j₀))

/-- Transposition preserves `Matrix.IsComplementTU`. -/
theorem IsComplementTU.transpose [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsComplementTU) : Uᵀ.IsComplementTU :=
  ⟨hU.1.transpose, fun W hW ↦ by simpa using (hU.2 Wᵀ hW.transpose).transpose⟩

@[grind =] theorem isComplementTU_transpose_iff [DecidableEq p] [DecidableEq q]
    (U : Matrix p q ℤ) : Uᵀ.IsComplementTU ↔ U.IsComplementTU :=
  ⟨fun h ↦ h.transpose, IsComplementTU.transpose⟩

/-- Every injective submatrix of a complement TU matrix is complement TU. -/
theorem IsComplementTU.submatrix [DecidableEq p] [DecidableEq q] [DecidableEq p'] [DecidableEq q']
    {U : Matrix p q ℤ} (hU : U.IsComplementTU) {f : p' → p} {g : q' → q} (hf : Injective f)
    (hg : Injective g) : (U.submatrix f g).IsComplementTU :=
  ⟨hU.1.submatrix f g, fun _ hW ↦ let ⟨U', hUU', hEq⟩ := hW.exists_submatrix hf hg
    hEq ▸ (hU.2 U' hUU').submatrix f g⟩

/-- Reindexing rows and columns by equivalences preserves `Matrix.IsComplementTU`. -/
theorem IsComplementTU.submatrix_equiv [DecidableEq p] [DecidableEq q] [DecidableEq p']
    [DecidableEq q'] {U : Matrix p q ℤ} (hU : U.IsComplementTU) (er : p' ≃ p) (ec : q' ≃ q) :
    (U.submatrix er ec).IsComplementTU := hU.submatrix er.injective ec.injective

@[grind =] theorem isComplementTU_submatrix_equiv_iff [DecidableEq p] [DecidableEq q]
    [DecidableEq p'] [DecidableEq q'] (U : Matrix p q ℤ) (er : p' ≃ p) (ec : q' ≃ q) :
    (U.submatrix er ec).IsComplementTU ↔ U.IsComplementTU :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv er.symm ec.symm, fun h ↦ h.submatrix_equiv er ec⟩

/-- Every zero integer matrix is complement totally unimodular. -/
theorem isComplementTU_zero [DecidableEq p] [DecidableEq q] :
    (0 : Matrix p q ℤ).IsComplementTU := by
  have horb : ∀ U' : Matrix p q ℤ, (0 : Matrix p q ℤ).IsComplementEquiv U' → U' = 0 := by
    intro U' hU'; rw [isComplementEquiv_iff] at hU'
    induction hU' with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih; cases hstep with
      | row i => ext r c; by_cases h : r = i <;> simp [h]
      | col j => ext r c; by_cases h : c = j <;> simp [h]
  refine ⟨fun _ _ ↦ Or.inl rfl, fun U' hU' ↦ ?_⟩
  rw [horb U' hU']; intro k f g _ _
  cases k with | zero => exact ⟨1, by simp⟩ | succ _ => exact ⟨0, by simp⟩

end ComplementAPI

/-! ### 2. Truemper's Bordered Matrices $D_2(U)$ and $D_3(U)$ -/

section TruemperBordered

variable {p q p' q' : Type*}

/-- Truemper's binary bordered matrix $D_2(U) = \begin{bmatrix} 0 & \mathbf{1}^{\mathsf{T}} \\
\mathbf{1} & U \bmod 2 \end{bmatrix}$ on `(Unit ⊕ p) × (Unit ⊕ q)` over `ZMod 2`. -/
def truemperD2Ext (U : Matrix p q ℤ) : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => 0 | Sum.inl (), Sum.inr _ => 1
    | Sum.inr _, Sum.inl () => 1 | Sum.inr i, Sum.inr j => (U i j : ZMod 2)

/-- Unfolded definition of `Matrix.truemperD2Ext`. -/
lemma truemperD2Ext_def (U : Matrix p q ℤ) :
    truemperD2Ext U = Matrix.of fun r c ↦ match r, c with
      | Sum.inl (), Sum.inl () => 0 | Sum.inl (), Sum.inr _ => 1
      | Sum.inr _, Sum.inl () => 1 | Sum.inr i, Sum.inr j => (U i j : ZMod 2) := rfl

@[simp, grind =] lemma truemperD2Ext_inl_inl (U : Matrix p q ℤ) :
    truemperD2Ext U (Sum.inl ()) (Sum.inl ()) = 0 := rfl

@[simp, grind =] lemma truemperD2Ext_inl_inr (U : Matrix p q ℤ) (j : q) :
    truemperD2Ext U (Sum.inl ()) (Sum.inr j) = 1 := rfl

@[simp, grind =] lemma truemperD2Ext_inr_inl (U : Matrix p q ℤ) (i : p) :
    truemperD2Ext U (Sum.inr i) (Sum.inl ()) = 1 := rfl

@[simp, grind =] lemma truemperD2Ext_inr_inr (U : Matrix p q ℤ) (i : p) (j : q) :
    truemperD2Ext U (Sum.inr i) (Sum.inr j) = (U i j : ZMod 2) := rfl

/-- Truemper's ternary bordered matrix $D_3(U) = \begin{bmatrix} -1 & \mathbf{1}^{\mathsf{T}} \\
\mathbf{1} & U \bmod 3 \end{bmatrix}$ on `(Unit ⊕ p) × (Unit ⊕ q)` over `ZMod 3`. -/
def truemperD3Ext (U : Matrix p q ℤ) : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => -1 | Sum.inl (), Sum.inr _ => 1
    | Sum.inr _, Sum.inl () => 1 | Sum.inr i, Sum.inr j => (U i j : ZMod 3)

/-- Unfolded definition of `Matrix.truemperD3Ext`. -/
lemma truemperD3Ext_def (U : Matrix p q ℤ) :
    truemperD3Ext U = Matrix.of fun r c ↦ match r, c with
      | Sum.inl (), Sum.inl () => -1 | Sum.inl (), Sum.inr _ => 1
      | Sum.inr _, Sum.inl () => 1 | Sum.inr i, Sum.inr j => (U i j : ZMod 3) := rfl

@[simp, grind =] lemma truemperD3Ext_inl_inl (U : Matrix p q ℤ) :
    truemperD3Ext U (Sum.inl ()) (Sum.inl ()) = -1 := rfl

@[simp, grind =] lemma truemperD3Ext_inl_inr (U : Matrix p q ℤ) (j : q) :
    truemperD3Ext U (Sum.inl ()) (Sum.inr j) = 1 := rfl

@[simp, grind =] lemma truemperD3Ext_inr_inl (U : Matrix p q ℤ) (i : p) :
    truemperD3Ext U (Sum.inr i) (Sum.inl ()) = 1 := rfl

@[simp, grind =] lemma truemperD3Ext_inr_inr (U : Matrix p q ℤ) (i : p) (j : q) :
    truemperD3Ext U (Sum.inr i) (Sum.inr j) = (U i j : ZMod 3) := rfl

lemma truemperD2Ext_transpose (U : Matrix p q ℤ) : (truemperD2Ext U)ᵀ = truemperD2Ext Uᵀ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl

lemma truemperD3Ext_transpose (U : Matrix p q ℤ) : (truemperD3Ext U)ᵀ = truemperD3Ext Uᵀ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl

lemma truemperD2Ext_submatrix (U : Matrix p q ℤ) (f : p' → p) (g : q' → q) :
    (truemperD2Ext U).submatrix (Sum.map id f) (Sum.map id g) =
      truemperD2Ext (U.submatrix f g) := by ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl

lemma truemperD3Ext_submatrix (U : Matrix p q ℤ) (f : p' → p) (g : q' → q) :
    (truemperD3Ext U).submatrix (Sum.map id f) (Sum.map id g) =
      truemperD3Ext (U.submatrix f g) := by ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl

/-- `truemperD2Ext U` has no zero row if and only if the column index type `q` is nonempty. -/
theorem truemperD2Ext_forall_exists_ne_zero_row_iff (U : Matrix p q ℤ) :
    (∀ r, ∃ c, truemperD2Ext U r c ≠ 0) ↔ Nonempty q := by
  refine ⟨fun h ↦ ?_, fun ⟨j₀⟩ r ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (Sum.inl ())
    cases c with | inl u => cases u; simp at hc | inr j => exact ⟨j⟩
  · cases r with
    | inl u => cases u; exact ⟨Sum.inr j₀, by simp⟩
    | inr _ => exact ⟨Sum.inl (), by simp⟩

/-- `truemperD2Ext U` has no zero column if and only if the row index type `p` is nonempty. -/
theorem truemperD2Ext_forall_exists_ne_zero_col_iff (U : Matrix p q ℤ) :
    (∀ c, ∃ r, truemperD2Ext U r c ≠ 0) ↔ Nonempty p := by
  simpa [← truemperD2Ext_transpose] using truemperD2Ext_forall_exists_ne_zero_row_iff Uᵀ

/-- Canonical equivalence `Fin (n + 1) ≃ Unit ⊕ Fin n` sending `0 ↦ Sum.inl ()` and
`i.succ ↦ Sum.inr i`. -/
def finZeroSumEquiv (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv x := by cases x using Fin.cases <;> rfl
  right_inv x := by cases x with | inl u => cases u; rfl | inr _ => rfl

/-- Unfolded definition of `Matrix.finZeroSumEquiv`. -/
lemma finZeroSumEquiv_def (n : ℕ) (x : Fin (n + 1)) :
    finZeroSumEquiv n x = Fin.cases (Sum.inl ()) Sum.inr x := rfl

@[simp, grind =] lemma finZeroSumEquiv_zero (n : ℕ) : finZeroSumEquiv n 0 = Sum.inl () := rfl

@[simp, grind =] lemma finZeroSumEquiv_succ (n : ℕ) (i : Fin n) :
    finZeroSumEquiv n i.succ = Sum.inr i := rfl

@[simp, grind =] lemma finZeroSumEquiv_symm_inl (n : ℕ) :
    (finZeroSumEquiv n).symm (Sum.inl ()) = 0 := rfl

@[simp, grind =] lemma finZeroSumEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (finZeroSumEquiv n).symm (Sum.inr i) = i.succ := rfl

/-- Truemper's binary bordered matrix $D_2(U)$ on `Fin (p + 1) × Fin (q + 1)` over `ZMod 2`. -/
def truemperD2Fin {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 2) :=
  Matrix.of fun r c ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) c)
    (fun i ↦ Fin.cases 1 (fun j ↦ (U i j : ZMod 2)) c) r

/-- Unfolded definition of `Matrix.truemperD2Fin`. -/
lemma truemperD2Fin_def {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD2Fin U = Matrix.of fun r c ↦ Fin.cases (Fin.cases 0 (fun _ ↦ 1) c)
      (fun i ↦ Fin.cases 1 (fun j ↦ (U i j : ZMod 2)) c) r := rfl

@[simp, grind =] lemma truemperD2Fin_zero_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD2Fin U 0 0 = 0 := rfl

@[simp, grind =] lemma truemperD2Fin_zero_succ {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (j : Fin q) : truemperD2Fin U 0 j.succ = 1 := rfl

@[simp, grind =] lemma truemperD2Fin_succ_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (i : Fin p) : truemperD2Fin U i.succ 0 = 1 := rfl

@[simp, grind =] lemma truemperD2Fin_succ_succ {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (i : Fin p) (j : Fin q) : truemperD2Fin U i.succ j.succ = (U i j : ZMod 2) := rfl

/-- Truemper's ternary bordered matrix $D_3(U)$ on `Fin (p + 1) × Fin (q + 1)` over `ZMod 3`. -/
def truemperD3Fin {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 3) :=
  Matrix.of fun r c ↦ Fin.cases (Fin.cases (-1) (fun _ ↦ 1) c)
    (fun i ↦ Fin.cases 1 (fun j ↦ (U i j : ZMod 3)) c) r

/-- Unfolded definition of `Matrix.truemperD3Fin`. -/
lemma truemperD3Fin_def {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD3Fin U = Matrix.of fun r c ↦ Fin.cases (Fin.cases (-1) (fun _ ↦ 1) c)
      (fun i ↦ Fin.cases 1 (fun j ↦ (U i j : ZMod 3)) c) r := rfl

@[simp, grind =] lemma truemperD3Fin_zero_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD3Fin U 0 0 = -1 := rfl

@[simp, grind =] lemma truemperD3Fin_zero_succ {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (j : Fin q) : truemperD3Fin U 0 j.succ = 1 := rfl

@[simp, grind =] lemma truemperD3Fin_succ_zero {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (i : Fin p) : truemperD3Fin U i.succ 0 = 1 := rfl

@[simp, grind =] lemma truemperD3Fin_succ_succ {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ)
    (i : Fin p) (j : Fin q) : truemperD3Fin U i.succ j.succ = (U i j : ZMod 3) := rfl

lemma truemperD2Fin_eq_submatrix_truemperD2Ext {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD2Fin U = (truemperD2Ext U).submatrix (finZeroSumEquiv p) (finZeroSumEquiv q) := by
  ext r c; cases r using Fin.cases <;> cases c using Fin.cases <;> rfl

lemma truemperD3Fin_eq_submatrix_truemperD3Ext {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℤ) :
    truemperD3Fin U = (truemperD3Ext U).submatrix (finZeroSumEquiv p) (finZeroSumEquiv q) := by
  ext r c; cases r using Fin.cases <;> cases c using Fin.cases <;> rfl

/-- Tucker pivoting commutes with injective submatrix restriction containing the pivot entry. -/
lemma tuckerPivot_submatrix {r c r' c' K : Type*} [DivisionRing K] [DecidableEq r] [DecidableEq c]
    [DecidableEq r'] [DecidableEq c'] (A : Matrix r c K) {f : r' → r} {g : c' → c}
    (hf : Injective f) (hg : Injective g) (i₀ : r') (j₀ : c') :
    (A.tuckerPivot (f i₀) (g j₀)).submatrix f g = (A.submatrix f g).tuckerPivot i₀ j₀ := by
  ext i j; by_cases hi : i = i₀ <;> by_cases hj : j = j₀
  · subst hi hj; simp
  · subst hi; simp only [submatrix_apply, tuckerPivot_apply_row _ _ hj,
      tuckerPivot_apply_row _ _ (hg.ne hj)]
  · subst hj; simp only [submatrix_apply, tuckerPivot_apply_col _ _ hi,
      tuckerPivot_apply_col _ _ (hf.ne hi)]
  · simp only [submatrix_apply, tuckerPivot_apply_ne _ hi hj,
      tuckerPivot_apply_ne _ (hf.ne hi) (hg.ne hj)]

/-- Pivoting `truemperD2Ext U` on `(Sum.inr i₀, Sum.inl ())` yields
`truemperD2Ext (rowComplement U i₀)` identically. -/
theorem tuckerPivot_truemperD2Ext_inr_inl [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (i₀ : p) :
    (truemperD2Ext U).tuckerPivot (Sum.inr i₀) (Sum.inl ()) =
      truemperD2Ext (rowComplement U i₀) := by
  rw [tuckerPivot_zmod2_eq_binPivot _ (truemperD2Ext_inr_inl U i₀)]
  ext r c; cases r with
  | inl u => cases u; cases c with
    | inl v => cases v; rw [binPivot_apply_col]; rfl
    | inr j => rw [binPivot_apply_ne _ Sum.inl_ne_inr Sum.inr_ne_inl]; simp
  | inr i => cases c with
    | inl v => cases v; rw [binPivot_apply_col]; rfl
    | inr j =>
      by_cases hi : i = i₀
      · subst hi; rw [binPivot_apply_row]; simp
      · rw [binPivot_apply_ne _ (fun h ↦ hi (Sum.inr.inj h)) Sum.inr_ne_inl]
        simp only [truemperD2Ext_inr_inr, truemperD2Ext_inr_inl, rowComplement_apply, hi,
          ↓reduceIte, one_mul]
        rcases hU i j with h1 | h1 <;> rcases hU i₀ j with h2 | h2 <;> (rw [h1, h2]; decide)

/-- Pivoting `truemperD2Ext U` on `(Sum.inl (), Sum.inr j₀)` yields
`truemperD2Ext (colComplement U j₀)` identically. -/
theorem tuckerPivot_truemperD2Ext_inl_inr [DecidableEq p] [DecidableEq q] {U : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) (j₀ : q) :
    (truemperD2Ext U).tuckerPivot (Sum.inl ()) (Sum.inr j₀) =
      truemperD2Ext (colComplement U j₀) := by
  have h := congr_arg Matrix.transpose (tuckerPivot_truemperD2Ext_inr_inl hU.transpose j₀)
  rw [tuckerPivot_zmod2_eq_binPivot _ (truemperD2Ext_inr_inl Uᵀ j₀), binPivot_transpose,
    truemperD2Ext_transpose, truemperD2Ext_transpose, transpose_transpose, rowComplement_transpose,
    transpose_transpose, ← tuckerPivot_zmod2_eq_binPivot _ (truemperD2Ext_inl_inr U j₀)] at h
  exact h

end TruemperBordered

end Matrix

/-! ### 3. The Exceptional Circuit–Hyperplane $\mathcal{J}$ of $D_2(U)$ -/

namespace Matroid

section ExceptionalCircuitHyperplane

variable {p q : Type*}

/-- For any integer matrix `U` with finite `p`, `singleExchangeSet (Sum.inl ()) (Sum.inl ())` is a
circuit of `reducedVectorMatroid (ZMod 2) (truemperD2Ext U)`. -/
theorem reducedVectorMatroid_truemperD2Ext_isCircuit_singleExchangeSet [Finite p] [DecidableEq p]
    (U : Matrix p q ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsCircuit
      (singleExchangeSet (Sum.inl ()) (Sum.inl ())) := by
  have := Fintype.ofFinite p
  let A := truemperD2Ext U
  let J : Set ((Unit ⊕ p) ⊕ (Unit ⊕ q)) := singleExchangeSet (Sum.inl ()) (Sum.inl ())
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, reducedVectorMatroid_ground,
    and_iff_left (subset_univ _)]
  refine ⟨fun hind ↦ ?_, fun e heJ ↦ ?_⟩
  · have hfin : J.Finite := by
      have hEq : J = insert (Sum.inr (Sum.inl ()))
          (Set.range Sum.inl \ {Sum.inl (Sum.inl ())}) := by ext (r | c) <;> simp [J, eq_comm]
      exact hEq ▸ (Set.finite_range Sum.inl).sdiff.insert _
    exact ((reducedVectorMatroid_isBase_singleExchangeSet_iff A (Sum.inl ()) (Sum.inl ())).mp <|
      Indep.isBase_of_eRk_ge hind hfin <| by
        rw [hind.eRk_eq_encard, ← hfin.cast_ncard_eq, ncard_singleExchangeSet,
          ← reducedVectorMatroid_rank (ZMod 2) A, cast_rank_eq]) (truemperD2Ext_inl_inl U)
  · cases e with
    | inl r => cases r with
      | inl u => cases u; simp at heJ
      | inr i₀ =>
        have hsub : J \ {Sum.inl (Sum.inr i₀)} = insert (Sum.inr (Sum.inl ()))
            (Set.range Sum.inl \ {Sum.inl (Sum.inl ()), Sum.inl (Sum.inr i₀)}) := by
          ext x; cases x with
          | inl r => cases r with | inl u => cases u; simp [J] | inr i => simp [J]
          | inr c => cases c with | inl v => cases v; simp [J] | inr j => simp [J]
        rw [hsub, reducedVectorMatroid_indep_iff]
        change LinearIndepOn (ZMod 2) A.reducedCols.col _
        rw [linearIndepOn_insert (by simp)]
        refine ⟨(reducedVectorMatroid_indep_iff (ZMod 2) A).mp
          ((reducedVectorMatroid_isBase_range_inl (ZMod 2) A).indep.subset sdiff_subset),
          fun hm ↦ ?_⟩
        let P : Submodule (ZMod 2) ((Unit ⊕ p) → ZMod 2) := LinearMap.ker
          (LinearMap.proj (R := ZMod 2) (φ := fun _ : Unit ⊕ p ↦ ZMod 2) (Sum.inr i₀))
        have hker : A.reducedCols.col (Sum.inr (Sum.inl ())) ∈ P := (Submodule.span_le.mpr (by
          rintro _ ⟨x, ⟨⟨r, rfl⟩, hne⟩, rfl⟩
          have hr : r ≠ Sum.inr i₀ := fun h ↦ hne (Or.inr (congr_arg Sum.inl h))
          simp [P, LinearMap.mem_ker, hr.symm])) hm
        simp [P, A, LinearMap.mem_ker] at hker
    | inr c => cases c with
      | inl v =>
        cases v
        refine (reducedVectorMatroid_isBase_range_inl (ZMod 2) A).indep.subset fun x hx ↦ ?_
        cases x with
        | inl r => exact ⟨r, rfl⟩
        | inr c => cases c with | inl w => cases w; exact (hx.2 rfl).elim | inr j => simp at hx
      | inr j₀ => simp at heJ

/-- For any integer matrix `U` with finite `p`, `singleExchangeSet (Sum.inl ()) (Sum.inl ())` is a
hyperplane of `reducedVectorMatroid (ZMod 2) (truemperD2Ext U)`. -/
theorem reducedVectorMatroid_truemperD2Ext_isHyperplane_singleExchangeSet [Finite p] [DecidableEq p]
    (U : Matrix p q ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsHyperplane
      (singleExchangeSet (Sum.inl ()) (Sum.inl ())) := by
  have := Fintype.ofFinite p
  let A := truemperD2Ext U
  let M := reducedVectorMatroid (ZMod 2) A
  let J : Set ((Unit ⊕ p) ⊕ (Unit ⊕ q)) := singleExchangeSet (Sum.inl ()) (Sum.inl ())
  let P : Submodule (ZMod 2) ((Unit ⊕ p) → ZMod 2) :=
    LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Unit ⊕ p ↦ ZMod 2) (Sum.inl ()))
  have hcol_mem : ∀ e, A.reducedCols.col e ∈ P ↔ e ∈ J := fun e ↦ by
    cases e with
    | inl r => cases r with
      | inl u => cases u; simp [P, A, J, LinearMap.mem_ker]
      | inr i => simp [P, A, J, LinearMap.mem_ker]
    | inr c => cases c with
      | inl v => cases v; simp [P, A, J, LinearMap.mem_ker, Matrix.col_apply]
      | inr j => simp [P, A, J, LinearMap.mem_ker, Matrix.col_apply]
  have hspan_J : Submodule.span (ZMod 2) ((fun e i ↦ A.reducedCols i e) '' J) = P := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨e, heJ, heq⟩ ↦ heq ▸ (hcol_mem e).mpr heJ)
      fun v hv ↦ ?_
    rw [show v = ∑ i : p, v (Sum.inr i) • (fun k ↦ A.reducedCols k (Sum.inl (Sum.inr i))) by
      ext r; cases r with
      | inl u => cases u; rw [show v (Sum.inl ()) = 0 from hv, Finset.sum_apply]
                 exact (Finset.sum_eq_zero fun i _ ↦ by simp).symm
      | inr k => rw [Finset.sum_apply, Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
                   (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
      ⟨Sum.inl (Sum.inr i), by simp [J], rfl⟩
  have hflat : M.IsFlat J := isFlat_iff_closure_eq.mpr <| by
    ext e
    change e ∈ (vectorMatroid (ZMod 2) (fun e i ↦ A.reducedCols i e) Set.univ).closure J ↔ e ∈ J
    rw [mem_vectorMatroid_closure_iff, inter_univ, hspan_J, and_iff_right (mem_univ e)]
    exact hcol_mem e
  have hssub : J ⊂ M.E := ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ by
    have h0 : Sum.inl (Sum.inl ()) ∈ J := hEq.symm ▸ mem_univ _; simp [J] at h0⟩
  rw [isHyperplane_def, Maximal]
  refine ⟨⟨hflat, hssub⟩, fun F ⟨hFflat, hFssub⟩ hJF ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨x, hxF, hxJ⟩ := not_subset.mp hnot
  have hx1 : A.reducedCols (Sum.inl ()) x = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun h0 ↦ hxJ ((hcol_mem x).mp h0)
  refine hFssub.ne (Subset.antisymm (subset_univ _) fun y _ ↦ ?_)
  rw [← hFflat.closure]
  change y ∈ (vectorMatroid (ZMod 2) (fun e i ↦ A.reducedCols i e) Set.univ).closure F
  rw [mem_vectorMatroid_closure_iff, inter_univ]
  refine ⟨mem_univ y, ?_⟩
  let w : (Unit ⊕ p) → ZMod 2 :=
    fun k ↦ A.reducedCols k y - A.reducedCols (Sum.inl ()) y * A.reducedCols k x
  have hw_span : w ∈ Submodule.span (ZMod 2) ((fun e i ↦ A.reducedCols i e) '' F) :=
    Submodule.span_mono (image_mono hJF) (hspan_J.symm ▸ by simp [P, w, LinearMap.mem_ker, hx1])
  have hx_span : A.reducedCols (Sum.inl ()) y • (fun k ↦ A.reducedCols k x) ∈
      Submodule.span (ZMod 2) ((fun e i ↦ A.reducedCols i e) '' F) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxF, rfl⟩)
  rw [show (fun k ↦ A.reducedCols k y) = w + A.reducedCols (Sum.inl ()) y •
      (fun k ↦ A.reducedCols k x) by ext k; simp [w]]
  exact Submodule.add_mem _ hw_span hx_span

/-- For any integer matrix `U` with finite `p`, `singleExchangeSet (Sum.inl ()) (Sum.inl ())` is a
circuit–hyperplane of `reducedVectorMatroid (ZMod 2) (truemperD2Ext U)`. -/
theorem reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet [Finite p]
    [DecidableEq p] (U : Matrix p q ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsCircuitHyperplane
      (singleExchangeSet (Sum.inl ()) (Sum.inl ())) :=
  ⟨reducedVectorMatroid_truemperD2Ext_isCircuit_singleExchangeSet U,
   reducedVectorMatroid_truemperD2Ext_isHyperplane_singleExchangeSet U⟩

/-- For any integer matrix `U` with finite `p`, `singleExchangeSet (Sum.inl ()) (Sum.inl ())` is a
base of `reducedVectorMatroid (ZMod 3) (truemperD3Ext U)`. -/
theorem reducedVectorMatroid_truemperD3Ext_isBase_singleExchangeSet [Finite p] [DecidableEq p]
    (U : Matrix p q ℤ) :
    (reducedVectorMatroid (ZMod 3) (truemperD3Ext U)).IsBase
      (singleExchangeSet (Sum.inl ()) (Sum.inl ())) := by
  rw [reducedVectorMatroid_isBase_singleExchangeSet_iff, truemperD3Ext_inl_inl]; decide

private lemma sumCongr_finZeroSumEquiv_image_singleExchangeSet (p q : ℕ) :
    Equiv.sumCongr (finZeroSumEquiv p) (finZeroSumEquiv q) ''
      singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1)) =
      singleExchangeSet (Sum.inl ()) (Sum.inl ()) := by
  ext x; cases x with
  | inl r => cases r with
    | inl u =>
      cases u
      simp only [mem_image, inl_mem_singleExchangeSet_iff, ne_eq, not_true_eq_false, iff_false,
        not_exists, not_and]
      rintro (a | b) ha heq
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at heq
        have h0 : a = 0 := (finZeroSumEquiv p).injective heq
        simp [h0] at ha
      · simp at heq
    | inr i => exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨Sum.inl i.succ, by simp, by simp⟩⟩
  | inr c => cases c with
    | inl v => cases v; exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨Sum.inr 0, by simp, by simp⟩⟩
    | inr j =>
      simp only [mem_image, inr_mem_singleExchangeSet_iff, reduceCtorEq, iff_false, not_exists,
        not_and]
      rintro (a | b) hb heq
      · simp at heq
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at heq
        have h0 : b = 0 := by simpa using hb
        subst h0; simp at heq

/-- `singleExchangeSet 0 0` is a circuit–hyperplane of
`reducedVectorMatroid (ZMod 2) (truemperD2Fin U)`. -/
theorem reducedVectorMatroid_truemperD2Fin_isCircuitHyperplane_singleExchangeSet {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).IsCircuitHyperplane
      (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) := by
  let hiso := reducedVectorMatroidReindexIso (ZMod 2) (truemperD2Ext U)
    (finZeroSumEquiv p) (finZeroSumEquiv q)
  rw [truemperD2Fin_eq_submatrix_truemperD2Ext,
    ← hiso.isCircuitHyperplane_image_iff (subset_univ _)]
  simp only [hiso, reducedVectorMatroidReindexIso_image,
    sumCongr_finZeroSumEquiv_image_singleExchangeSet]
  exact reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet U

/-- `singleExchangeSet 0 0` is a circuit of `reducedVectorMatroid (ZMod 2) (truemperD2Fin U)`. -/
theorem reducedVectorMatroid_truemperD2Fin_isCircuit_singleExchangeSet {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).IsCircuit
      (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) :=
  (reducedVectorMatroid_truemperD2Fin_isCircuitHyperplane_singleExchangeSet U).isCircuit

/-- `singleExchangeSet 0 0` is a hyperplane of `reducedVectorMatroid (ZMod 2) (truemperD2Fin U)`. -/
theorem reducedVectorMatroid_truemperD2Fin_isHyperplane_singleExchangeSet {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℤ) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).IsHyperplane
      (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) :=
  (reducedVectorMatroid_truemperD2Fin_isCircuitHyperplane_singleExchangeSet U).isHyperplane

/-- `singleExchangeSet 0 0` is a base of `reducedVectorMatroid (ZMod 3) (truemperD3Fin U)`. -/
theorem reducedVectorMatroid_truemperD3Fin_isBase_singleExchangeSet {p q : ℕ}
    (U : Matrix (Fin p) (Fin q) ℤ) :
    (reducedVectorMatroid (ZMod 3) (truemperD3Fin U)).IsBase
      (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) := by
  rw [reducedVectorMatroid_isBase_singleExchangeSet_iff, truemperD3Fin_zero_zero]; decide

end ExceptionalCircuitHyperplane

end Matroid

/-! ### 4. Truemper's Almost-Representation Theorem -/

namespace Matrix

section TruemperForwardHelpers

private lemma det_map_zmod (n k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ) :
    (M.map (Int.cast : ℤ → ZMod n)).det = (M.det : ZMod n) :=
  ((Int.castRingHom (ZMod n)).map_det M).symm

private lemma det_zmod2_ne_zero_iff_zmod3_of_natAbs_le_one {d : ℤ} (hd : d.natAbs ≤ 1) :
    (d : ZMod 2) ≠ 0 ↔ (d : ZMod 3) ≠ 0 := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = -1) with rfl | rfl | rfl <;> decide

private lemma det_ne_zero_iff_perm {K : Type*} [Field K] {k : ℕ} (M : Matrix (Fin k) (Fin k) K)
    (σ τ : Equiv.Perm (Fin k)) : (M.submatrix σ τ).det ≠ 0 ↔ M.det ≠ 0 := by
  have h1 : M.submatrix σ τ = (M.submatrix σ id).submatrix id τ := by ext i j; rfl
  rw [h1, det_permute', det_permute]
  have hu : ∀ u : ℤˣ, ((u : ℤ) : K) ≠ 0 := fun u ↦ by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  simp [hu]

private lemma range_comp_singleton_iff {α β γ : Type*} {f : α → β} {e : β → γ}
    (he : Injective e) {b₀ : β} : Set.range (e ∘ f) = {e b₀} ↔ Set.range f = {b₀} := by
  constructor <;> intro h <;> ext x
  · exact ⟨by rintro ⟨a, rfl⟩; exact he (by simpa using h.subset ⟨a, rfl⟩),
      by rintro rfl; obtain ⟨a, ha⟩ := h.symm.subset rfl; exact ⟨a, he ha⟩⟩
  · exact ⟨by rintro ⟨a, rfl⟩; exact congr_arg e (by simpa using h.subset ⟨a, rfl⟩),
      by rintro rfl; obtain ⟨a, ha⟩ := h.symm.subset rfl; exact ⟨a, congr_arg e ha⟩⟩

private lemma exists_inr_of_swap_inl {α : Type*} {m : ℕ} (f : Fin (m + 1) ↪ Unit ⊕ α)
    {a₀ : Fin (m + 1)} (ha₀ : f a₀ = Sum.inl ()) (t : Fin m) :
    ∃ x : α, f (Equiv.swap 0 a₀ t.succ) = Sum.inr x := by
  cases h : f (Equiv.swap 0 a₀ t.succ) with
  | inl u => cases u
             have h0 : Equiv.swap 0 a₀ t.succ = Equiv.swap 0 a₀ 0 := by
               simpa using f.injective (h.trans ha₀.symm)
             exact (Fin.succ_ne_zero t ((Equiv.swap 0 a₀).injective h0)).elim
  | inr x => exact ⟨x, rfl⟩

private lemma det_single_border_natAbs {m : ℕ} (V : Matrix (Fin m) (Fin (m + 1)) ℤ)
    (hV : V.IsBinaryMatrix) :
    (Matrix.of fun (r c : Fin (m + 1)) ↦
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ V i c) r).det.natAbs =
      ((colComplement V 0).submatrix id Fin.succ).det.natAbs := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r c ↦ Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ V i c) r
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r c ↦ (if r = c then 1 else 0) - if r = 0 ∧ c ≠ 0 then 1 else 0
  have hR_det : R.det = 1 := by
    rw [det_of_isUpperTriangular fun r c hrc ↦ by
      have hlt : c < r := hrc
      simp [R, ne_of_gt hlt, show r ≠ 0 from fun h ↦ by subst h; exact Fin.not_lt_zero c hlt]]
    exact Finset.prod_eq_one fun r _ ↦ by simp [R]
  have hAR : A * R = Matrix.of fun r c ↦ Fin.cases (motive := fun _ ↦ ℤ)
      (if c = 0 then 1 else 0) (fun i ↦ if c = 0 then V i 0 else V i c - V i 0) r := by
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases r using Fin.cases with
    | zero => cases c using Fin.cases with
      | zero => rw [Finset.sum_eq_zero fun k _ ↦ by simp [R, Fin.succ_ne_zero k]]; simp [A, R]
      | succ c' => rw [Finset.sum_eq_single c' (fun k _ hkc ↦ by simp [R, hkc]) (by simp)]
                   simp [A, R, (Fin.succ_ne_zero c').symm]
    | succ i => cases c using Fin.cases with
      | zero => rw [Finset.sum_eq_zero fun k _ ↦ by simp [R, Fin.succ_ne_zero k]]; simp [A, R]
      | succ c' => rw [Finset.sum_eq_single c' (fun k _ hkc ↦ by simp [R, hkc]) (by simp)]
                   simp [A, R, (Fin.succ_ne_zero c').symm]; ring
  have hdet_eq : A.det = (Matrix.of fun (i j : Fin m) ↦ V i j.succ - V i 0).det := by
    calc A.det = (A * R).det := by rw [det_mul, hR_det, mul_one]
      _ = (Matrix.of fun (i j : Fin m) ↦ V i j.succ - V i 0).det := by
        rw [hAR, det_succ_row_zero, Finset.sum_eq_single 0]
        · simp only [Fin.val_zero, pow_zero, one_mul, of_apply, Fin.cases_zero, ↓reduceIte]
          congr 1
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ 0)).elim
  have hfac : (Matrix.of fun (i j : Fin m) ↦ V i j.succ - V i 0) =
      Matrix.of fun i j ↦ (1 - 2 * V i 0) * ((colComplement V 0).submatrix id Fin.succ) i j := by
    ext i j
    simp only [of_apply, submatrix_apply, id_eq, colComplement_apply, Fin.succ_ne_zero, ↓reduceIte]
    rcases hV i j.succ with h1 | h1 <;> rcases hV i 0 with h2 | h2 <;> simp [h1, h2]
  have hprod : (∏ i : Fin m, (1 - 2 * V i 0)).natAbs = 1 := by
    rw [Int.natAbs_prod]
    exact Finset.prod_eq_one fun i _ ↦ by rcases hV i 0 with h | h <;> simp [h]
  rw [hdet_eq, hfac, det_mul_column, Int.natAbs_mul, hprod, one_mul]

private def doubleBorderInt {k : ℕ} (α : ℤ) (V : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun r c ↦
    Fin.cases (motive := fun _ ↦ ℤ) (Fin.cases (motive := fun _ ↦ ℤ) α (fun _ ↦ 1) c)
      (fun i ↦ Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ V i j) c) r

private lemma det_doubleBorderInt_eq {k : ℕ} (α : ℤ) (V : Matrix (Fin k) (Fin k) ℤ) :
    (doubleBorderInt α V).det = α * V.det + (doubleBorderInt 0 V).det := by
  rw [det_succ_row_zero (doubleBorderInt α V), det_succ_row_zero (doubleBorderInt 0 V),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsub0 : (doubleBorderInt α V).submatrix Fin.succ (0 : Fin (k + 1)).succAbove = V := by
    ext i j; simp [doubleBorderInt, Fin.succAbove_zero]
  have hrest : ∀ j : Fin k,
      (-1 : ℤ) ^ j.succ.val * doubleBorderInt α V 0 j.succ *
        ((doubleBorderInt α V).submatrix Fin.succ j.succ.succAbove).det =
      (-1 : ℤ) ^ j.succ.val * doubleBorderInt 0 V 0 j.succ *
        ((doubleBorderInt 0 V).submatrix Fin.succ j.succ.succAbove).det := fun j ↦ by
    have hsub : (doubleBorderInt α V).submatrix Fin.succ j.succ.succAbove =
        (doubleBorderInt 0 V).submatrix Fin.succ j.succ.succAbove := by ext i c; rfl
    rw [hsub]; rfl
  rw [hsub0, Finset.sum_congr rfl fun j _ ↦ hrest j]; simp [doubleBorderInt]

private lemma det_double_border_natAbs {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hV : V.IsBinaryMatrix) :
    (2 * V.det + (doubleBorderInt 0 V).det).natAbs =
      (((colComplement (rowComplement V 0) 0).submatrix Fin.succ Fin.succ)).det.natAbs := by
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j ↦ 1 - 2 * V i j
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := Matrix.of fun r c ↦
    Fin.cases (motive := fun _ ↦ ℤ) 1
      (fun i ↦ Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ 2 * V i j) c) r
  let L : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
    Matrix.of fun r c ↦ (if r = c then 1 else 0) - if r ≠ 0 ∧ c = 0 then 1 else 0
  have hL_det : L.det = 1 := by
    rw [det_of_isLowerTriangular L fun r c hrc ↦ by
      have hlt : r < c := hrc
      simp [L, ne_of_lt hlt, show c ≠ 0 from fun h ↦ by subst h; exact Fin.not_lt_zero r hlt]]
    exact Finset.prod_eq_one fun r _ ↦ by simp [L]
  have hLB : L * B = Matrix.of fun r c ↦ Fin.cases (motive := fun _ ↦ ℤ) 1
      (fun i ↦ Fin.cases (motive := fun _ ↦ ℤ) 0 (fun j ↦ -S i j) c) r := by
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases r using Fin.cases with
    | zero => rw [Finset.sum_eq_zero fun k _ ↦ by simp [L, (Fin.succ_ne_zero k).symm]]; simp [L, B]
    | succ i =>
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [L, Ne.symm hki]) (by simp)]
      cases c using Fin.cases with | zero => simp [L, B] | succ j => simp [L, B, S]; ring
  have hB_det : B.det = (-1 : ℤ) ^ (n + 1) * S.det := by
    calc B.det = (L * B).det := by rw [det_mul, hL_det, one_mul]
      _ = (-1 : ℤ) ^ (n + 1) * S.det := by
        rw [hLB, det_succ_column_zero, Finset.sum_eq_single 0]
        · simp only [Fin.val_zero, pow_zero, one_mul, of_apply, Fin.cases_zero]
          rw [show (Matrix.of fun r c ↦ Fin.cases (motive := fun _ ↦ ℤ) 1
              (fun i ↦ Fin.cases (motive := fun _ ↦ ℤ) 0 (fun j ↦ -S i j) c) r).submatrix
              (0 : Fin (n + 2)).succAbove Fin.succ = (-1 : ℤ) • S by
            ext i j; simp [Fin.succAbove_zero], det_smul, Fintype.card_fin]
        · intro i _ hi; obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi; simp
        · intro h; exact (h (Finset.mem_univ 0)).elim
  have h2B : 2 * B.det = 2 ^ (n + 1) * (doubleBorderInt 2 V).det := by
    let B2 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
      Matrix.of fun r c ↦ (if r = 0 then (2 : ℤ) else 1) * B r c
    have hB2_row : B2.det = 2 * B.det := by
      rw [det_mul_column, Fin.prod_univ_succ,
        Finset.prod_eq_one fun i _ ↦ by simp [Fin.succ_ne_zero i], mul_one]; simp
    have hB2_col : B2ᵀ = Matrix.of fun c r ↦
        (if c = 0 then (1 : ℤ) else 2) * (doubleBorderInt 2 V)ᵀ c r := by
      ext c r; cases c using Fin.cases <;> cases r using Fin.cases <;> simp [B2, B, doubleBorderInt]
    have hprod2 : (∏ c : Fin (n + 2), if c = 0 then (1 : ℤ) else 2) = 2 ^ (n + 1) := by
      rw [Fin.prod_univ_succ]; simp [Fin.succ_ne_zero]
    rw [← hB2_row, ← det_transpose B2, hB2_col, det_mul_column, det_transpose, hprod2]
  have hS_nat : S.det.natAbs = 2 ^ n * (2 * V.det + (doubleBorderInt 0 V).det).natAbs := by
    have hmul : 2 * ((-1 : ℤ) ^ (n + 1) * S.det) =
        2 * (2 ^ n * (2 * V.det + (doubleBorderInt 0 V).det)) := by
      rw [← hB_det, h2B, det_doubleBorderInt_eq, pow_succ']; ring
    have heq := congr_arg Int.natAbs (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hmul)
    rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 from rfl, one_pow, one_mul,
      Int.natAbs_mul, Int.natAbs_pow] at heq
    exact heq
  let sr : Fin (n + 1) → ℤ := fun i ↦ 1 - 2 * V i 0
  let sc : Fin (n + 1) → ℤ := fun j ↦ (1 - 2 * V 0 0) * (1 - 2 * V 0 j)
  let W : Matrix (Fin n) (Fin n) ℤ :=
    (colComplement (rowComplement V 0) 0).submatrix Fin.succ Fin.succ
  have hcore : borderedCoreMatrix W = diagonal sr * S * diagonal sc := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => simp only [borderedCoreMatrix_zero_left, sr, sc, S, of_apply]
                rcases hV 0 0 with h | h <;> simp [h]
      | succ j' => simp only [borderedCoreMatrix_zero_left, sr, sc, S, of_apply]
                   rcases hV 0 0 with h1 | h1 <;> rcases hV 0 j'.succ with h2 | h2 <;> simp [h1, h2]
    | succ i' => cases j using Fin.cases with
      | zero => simp only [borderedCoreMatrix_zero_right, sr, sc, S, of_apply]
                rcases hV 0 0 with h1 | h1 <;> rcases hV i'.succ 0 with h2 | h2 <;> simp [h1, h2]
      | succ j' =>
        simp only [borderedCoreMatrix_succ_succ, W, submatrix_apply, colComplement_apply,
          Fin.succ_ne_zero, ↓reduceIte, rowComplement_apply, sr, sc, S, of_apply]
        rcases hV 0 0 with h1 | h1 <;> rcases hV 0 j'.succ with h2 | h2 <;>
          rcases hV i'.succ 0 with h3 | h3 <;> rcases hV i'.succ j'.succ with h4 | h4 <;>
          simp [h1, h2, h3, h4]
  have hprod_sr : (∏ i : Fin (n + 1), sr i).natAbs = 1 := by
    rw [Int.natAbs_prod]
    exact Finset.prod_eq_one fun i _ ↦ by rcases hV i 0 with h | h <;> simp [sr, h]
  have hprod_sc : (∏ j : Fin (n + 1), sc j).natAbs = 1 := by
    rw [Int.natAbs_prod]
    exact Finset.prod_eq_one fun j _ ↦ by
      rcases hV 0 0 with h1 | h1 <;> rcases hV 0 j with h2 | h2 <;> simp [sc, h1, h2]
  have hcore_nat : S.det.natAbs = 2 ^ n * W.det.natAbs := by
    have h1 := congr_arg (Int.natAbs ∘ Matrix.det) hcore
    simp only [Function.comp_apply, det_borderedCoreMatrix, det_mul, det_diagonal, Int.natAbs_mul,
      Int.natAbs_pow, hprod_sr, hprod_sc, one_mul, mul_one] at h1
    exact h1.symm
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) n) (hS_nat.symm.trans hcore_nat)

private lemma truemperD2Ext_det_ne_zero_iff_case_row0 {p q : Type*} [DecidableEq p] [DecidableEq q]
    {U : Matrix p q ℤ} (hU : U.IsComplementTU) {m : ℕ} (f : Fin (m + 1) ↪ Unit ⊕ p)
    (g : Fin (m + 1) ↪ Unit ⊕ q) (hf0 : Sum.inl () ∈ Set.range f)
    (hg0 : Sum.inl () ∉ Set.range g) :
    ((truemperD2Ext U).submatrix f g).det ≠ 0 ↔ ((truemperD3Ext U).submatrix f g).det ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := hf0
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 a₀
  rw [← det_ne_zero_iff_perm ((truemperD2Ext U).submatrix f g) σ (.refl _),
    ← det_ne_zero_iff_perm ((truemperD3Ext U).submatrix f g) σ (.refl _),
    submatrix_submatrix, submatrix_submatrix]
  choose f' hf' using exists_inr_of_swap_inl f ha₀
  have hg_inr : ∀ b : Fin (m + 1), ∃ j : q, g b = Sum.inr j := fun b ↦ by
    cases h : g b with | inl u => cases u; exact (hg0 ⟨b, h⟩).elim | inr j => exact ⟨j, rfl⟩
  choose g' hg' using hg_inr
  have hg'_inj : Injective g' := fun b₁ b₂ h ↦ g.injective (by rw [hg' b₁, hg' b₂, h])
  let V : Matrix (Fin m) (Fin (m + 1)) ℤ := U.submatrix f' g'
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun r c ↦ Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ V i c) r
  rw [show (truemperD2Ext U).submatrix (f ∘ σ) (g ∘ Equiv.refl _) =
        A.map (Int.cast : ℤ → ZMod 2) by
          ext r c; cases r using Fin.cases with
          | zero => simp [A, σ, ha₀, hg' c] | succ t => simp [A, V, σ, hf' t, hg' c],
    show (truemperD3Ext U).submatrix (f ∘ σ) (g ∘ Equiv.refl _) =
        A.map (Int.cast : ℤ → ZMod 3) by
          ext r c; cases r using Fin.cases with
          | zero => simp [A, σ, ha₀, hg' c] | succ t => simp [A, V, σ, hf' t, hg' c],
    det_map_zmod, det_map_zmod]
  refine det_zmod2_ne_zero_iff_zmod3_of_natAbs_le_one ?_
  rw [det_single_border_natAbs V (hU.1.submatrix f' g'),
    show (Matrix.colComplement V 0).submatrix id Fin.succ =
      (Matrix.colComplement U (g' 0)).submatrix f' (g' ∘ Fin.succ) by
        ext t b; simp [V, colComplement_apply, hg'_inj.ne (Fin.succ_ne_zero b)]]
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp (hU.colComplement (g' 0)).isTotallyUnimodular
    m f' (g' ∘ Fin.succ)
  rw [← hs]; cases s <;> decide

end TruemperForwardHelpers

/-- **Truemper's Almost-Representation Theorem (Forward Direction)**: if `U` is complement totally
unimodular, then `truemperD2Ext U` over `ZMod 2` and `truemperD3Ext U` over `ZMod 3` have the exact
same nonsingular square submatrices except at `(Sum.inl (), Sum.inl ())`. -/
theorem IsComplementTU.truemperD2Ext_det_ne_zero_iff_truemperD3Ext {p q : Type*} [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsComplementTU) {k : ℕ} (f : Fin k ↪ Unit ⊕ p)
    (g : Fin k ↪ Unit ⊕ q) (hne : ¬ (Set.range f = {Sum.inl ()} ∧ Set.range g = {Sum.inl ()})) :
    ((truemperD2Ext U).submatrix f g).det ≠ 0 ↔ ((truemperD3Ext U).submatrix f g).det ≠ 0 := by
  cases k with
  | zero => simp
  | succ m =>
    by_cases hf0 : Sum.inl () ∈ Set.range f <;> by_cases hg0 : Sum.inl () ∈ Set.range g
    · cases m with
      | zero =>
        obtain ⟨a, ha⟩ := hf0; obtain ⟨b, hb⟩ := hg0; exfalso; apply hne; refine ⟨?_, ?_⟩
        · ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, Fin.eq_zero t, ← Fin.eq_zero a, ha],
            fun hx ↦ ⟨a, ha.trans hx.symm⟩⟩
        · ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, Fin.eq_zero t, ← Fin.eq_zero b, hb],
            fun hy ↦ ⟨b, hb.trans hy.symm⟩⟩
      | succ n =>
        obtain ⟨a₀, ha₀⟩ := hf0; obtain ⟨b₀, hb₀⟩ := hg0
        let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 a₀
        let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 b₀
        rw [← det_ne_zero_iff_perm ((truemperD2Ext U).submatrix f g) σ τ,
          ← det_ne_zero_iff_perm ((truemperD3Ext U).submatrix f g) σ τ,
          submatrix_submatrix, submatrix_submatrix]
        choose f' hf' using exists_inr_of_swap_inl f ha₀
        choose g' hg' using exists_inr_of_swap_inl g hb₀
        have hf'_inj : Injective f' := fun a b h ↦ Fin.succ_injective _ <| σ.injective <|
          f.injective (by rw [hf' a, hf' b, h])
        have hg'_inj : Injective g' := fun a b h ↦ Fin.succ_injective _ <| τ.injective <|
          g.injective (by rw [hg' a, hg' b, h])
        let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := U.submatrix f' g'
        let N : ℤ := 2 * V.det + (doubleBorderInt 0 V).det
        have hN_mod2 : ((doubleBorderInt 0 V).det : ZMod 2) = (N : ZMod 2) := by
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [N, h2]
        have hN_mod3 : ((doubleBorderInt (-1) V).det : ZMod 3) = (N : ZMod 3) := by
          rw [det_doubleBorderInt_eq]; simp only [N, Int.cast_add, Int.cast_mul, Int.cast_neg,
            Int.cast_one, Int.cast_ofNat, show (-1 : ZMod 3) = 2 by decide]
        rw [show (truemperD2Ext U).submatrix (f ∘ σ) (g ∘ τ) =
              (doubleBorderInt 0 V).map (Int.cast : ℤ → ZMod 2) by
                ext r c; cases r using Fin.cases with
                | zero => cases c using Fin.cases with
                  | zero => simp [doubleBorderInt, σ, τ, ha₀, hb₀]
                  | succ s => simp [doubleBorderInt, σ, τ, ha₀, hg' s]
                | succ t => cases c using Fin.cases with
                  | zero => simp [doubleBorderInt, σ, τ, hf' t, hb₀]
                  | succ s => simp [doubleBorderInt, V, σ, τ, hf' t, hg' s],
          show (truemperD3Ext U).submatrix (f ∘ σ) (g ∘ τ) =
              (doubleBorderInt (-1) V).map (Int.cast : ℤ → ZMod 3) by
                ext r c; cases r using Fin.cases with
                | zero => cases c using Fin.cases with
                  | zero => simp [doubleBorderInt, σ, τ, ha₀, hb₀]
                  | succ s => simp [doubleBorderInt, σ, τ, ha₀, hg' s]
                | succ t => cases c using Fin.cases with
                  | zero => simp [doubleBorderInt, σ, τ, hf' t, hb₀]
                  | succ s => simp [doubleBorderInt, V, σ, τ, hf' t, hg' s],
          det_map_zmod, det_map_zmod, hN_mod2, hN_mod3]
        refine det_zmod2_ne_zero_iff_zmod3_of_natAbs_le_one ?_
        rw [det_double_border_natAbs V (hU.1.submatrix f' g'),
          show (Matrix.colComplement (Matrix.rowComplement V 0) 0).submatrix Fin.succ Fin.succ =
            (Matrix.colComplement (Matrix.rowComplement U (f' 0)) (g' 0)).submatrix
              (f' ∘ Fin.succ) (g' ∘ Fin.succ) by
                rw [show V = U.submatrix f' g' from rfl, ← submatrix_rowComplement U hf'_inj g' 0,
                  ← submatrix_colComplement _ f' hg'_inj 0, submatrix_submatrix]]
        obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp
          ((hU.rowComplement (f' 0)).colComplement (g' 0)).isTotallyUnimodular n
          (f' ∘ Fin.succ) (g' ∘ Fin.succ)
        rw [← hs]; cases s <;> decide
    · exact truemperD2Ext_det_ne_zero_iff_case_row0 hU f g hf0 hg0
    · rw [← det_transpose, transpose_submatrix, truemperD2Ext_transpose,
        ← det_transpose ((truemperD3Ext U).submatrix f g), transpose_submatrix,
        truemperD3Ext_transpose]
      exact truemperD2Ext_det_ne_zero_iff_case_row0 hU.transpose g f hg0 hf0
    · have hf_inr : ∀ a : Fin (m + 1), ∃ i : p, f a = Sum.inr i := fun a ↦ by
        cases h : f a with | inl u => cases u; exact (hf0 ⟨a, h⟩).elim | inr i => exact ⟨i, rfl⟩
      have hg_inr : ∀ b : Fin (m + 1), ∃ j : q, g b = Sum.inr j := fun b ↦ by
        cases h : g b with | inl u => cases u; exact (hg0 ⟨b, h⟩).elim | inr j => exact ⟨j, rfl⟩
      choose f' hf' using hf_inr; choose g' hg' using hg_inr
      rw [show (truemperD2Ext U).submatrix f g = (U.submatrix f' g').map (Int.cast : ℤ → ZMod 2) by
            ext a b; simp [hf' a, hg' b],
        show (truemperD3Ext U).submatrix f g = (U.submatrix f' g').map (Int.cast : ℤ → ZMod 3) by
            ext a b; simp [hf' a, hg' b], det_map_zmod, det_map_zmod]
      refine det_zmod2_ne_zero_iff_zmod3_of_natAbs_le_one ?_
      obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp hU.isTotallyUnimodular (m + 1) f' g'
      rw [← hs]; cases s <;> decide

section TruemperConverseHelpers

private def AlmostMatchesD2 {p q : Type*} (U : Matrix p q ℤ)
    (R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)) : Prop :=
  ∀ (k : ℕ) (f : Fin k ↪ Unit ⊕ p) (g : Fin k ↪ Unit ⊕ q),
    ¬ (Set.range f = {Sum.inl ()} ∧ Set.range g = {Sum.inl ()}) →
    ((R.submatrix f g).det ≠ 0 ↔ ((truemperD2Ext U).submatrix f g).det ≠ 0)

private lemma almostMatchesD2_transpose {p q : Type*} {U : Matrix p q ℤ}
    {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)} (h : AlmostMatchesD2 U R) :
    AlmostMatchesD2 Uᵀ Rᵀ := fun k f g hne ↦ by
  rw [← det_transpose, transpose_submatrix, ← det_transpose ((truemperD2Ext Uᵀ).submatrix f g),
    transpose_submatrix, truemperD2Ext_transpose, transpose_transpose]
  exact h k g f (fun ⟨hg, hf⟩ ↦ hne ⟨hf, hg⟩)

private lemma almostMatchesD2_submatrix {p q p' q' : Type*} {U : Matrix p q ℤ}
    {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)} (h : AlmostMatchesD2 U R)
    {f₀ : p' → p} {g₀ : q' → q} (hf₀ : Injective f₀) (hg₀ : Injective g₀) :
    AlmostMatchesD2 (U.submatrix f₀ g₀) (R.submatrix (Sum.map id f₀) (Sum.map id g₀)) := by
  intro k f g hne
  let ιp : Unit ⊕ p' ↪ Unit ⊕ p := ⟨Sum.map id f₀, Sum.map_injective.mpr ⟨injective_id, hf₀⟩⟩
  let ιq : Unit ⊕ q' ↪ Unit ⊕ q := ⟨Sum.map id g₀, Sum.map_injective.mpr ⟨injective_id, hg₀⟩⟩
  rw [submatrix_submatrix, ← truemperD2Ext_submatrix, submatrix_submatrix]
  refine h k (f.trans ιp) (g.trans ιq) fun ⟨hfp, hgq⟩ ↦ hne
    ⟨(range_comp_singleton_iff (b₀ := Sum.inl ()) ιp.injective).mp hfp,
     (range_comp_singleton_iff (b₀ := Sum.inl ()) ιq.injective).mp hgq⟩

private lemma almostMatchesD2_entry_ne_zero {p q : Type*} {U : Matrix p q ℤ}
    {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)} (h : AlmostMatchesD2 U R)
    {r : Unit ⊕ p} {c : Unit ⊕ q} (hne : ¬ (r = Sum.inl () ∧ c = Sum.inl ())) :
    R r c ≠ 0 ↔ truemperD2Ext U r c ≠ 0 := by
  let f : Fin 1 ↪ Unit ⊕ p := ⟨fun _ ↦ r, fun a b _ ↦ Subsingleton.elim a b⟩
  let g : Fin 1 ↪ Unit ⊕ q := ⟨fun _ ↦ c, fun a b _ ↦ Subsingleton.elim a b⟩
  have hf : ∀ t, f t = r := fun _ ↦ rfl
  have hg : ∀ t, g t = c := fun _ ↦ rfl
  have h1 := h 1 f g fun ⟨hf0, hg0⟩ ↦ hne
    ⟨by simpa [hf] using hf0.subset ⟨0, rfl⟩, by simpa [hg] using hg0.subset ⟨0, rfl⟩⟩
  simpa [hf, hg, det_fin_one] using h1

private lemma det_eq_zero_of_not_inj_left {p q : Type*} {k : ℕ} (A : Matrix p q ℤ)
    {f : Fin k → p} {g : Fin k → q} (hf : ¬ Injective f) : (A.submatrix f g).det = 0 := by
  rw [Injective] at hf; push Not at hf; obtain ⟨a, b, hab, hne⟩ := hf
  exact det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])

private lemma det_eq_zero_of_not_inj_right {p q : Type*} {k : ℕ} (A : Matrix p q ℤ)
    {f : Fin k → p} {g : Fin k → q} (hg : ¬ Injective g) : (A.submatrix f g).det = 0 := by
  rw [Injective] at hg; push Not at hg; obtain ⟨a, b, hab, hne⟩ := hg
  exact det_zero_of_column_eq hne fun r ↦ by simp [hab]

private lemma isTotallyUnimodular_of_almostMatchesD2 {p q : Type*} {U : Matrix p q ℤ}
    (hU : U.IsBinaryMatrix) {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)}
    (hmatch : AlmostMatchesD2 U R) : U.IsTotallyUnimodular := by
  classical
  by_contra hnotTU
  rw [isTotallyUnimodular_iff] at hnotTU; push Not at hnotTU
  obtain ⟨k, ⟨f, g, hdet_not⟩, hmin_raw⟩ :
      ∃ k, (∃ (f : Fin k → p) (g : Fin k → q),
          (U.submatrix f g).det ∉ Set.range (SignType.cast : SignType → ℤ)) ∧
        ∀ m < k, ¬ ∃ (f' : Fin m → p) (g' : Fin m → q),
          (U.submatrix f' g').det ∉ Set.range (SignType.cast : SignType → ℤ) :=
    ⟨Nat.find hnotTU, Nat.find_spec hnotTU, fun m hm ↦ Nat.find_min hnotTU hm⟩
  have hmin : ∀ m < k, ∀ (f' : Fin m → p) (g' : Fin m → q),
      (U.submatrix f' g').det ∈ Set.range (SignType.cast : SignType → ℤ) := fun m hm ↦ by
    have h1 := hmin_raw m hm; push Not at h1; exact h1
  rcases k with _ | _ | n
  · exact hdet_not ⟨1, by simp⟩
  · rw [det_fin_one] at hdet_not; exact hdet_not (hU.isSignMatrix (f 0) (g 0))
  have hf_inj : Injective f :=
    by_contra fun hni ↦ hdet_not ⟨0, (det_eq_zero_of_not_inj_left U hni).symm⟩
  have hg_inj : Injective g :=
    by_contra fun hni ↦ hdet_not ⟨0, (det_eq_zero_of_not_inj_right U hni).symm⟩
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := U.submatrix f g
  have hM_min : M.IsMinimalNonTU := by
    refine ⟨(hU.submatrix f g).isSignMatrix, hdet_not, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [isTotallyUnimodular_iff]; intro m f' g'
      by_cases hm : m < n + 2
      · exact hmin m hm (f ∘ i.succAbove ∘ f') (g ∘ g')
      · exact ⟨0, (det_eq_zero_of_not_inj_left _ fun h ↦ by
          have := Fintype.card_le_of_injective f' h; simp at this; omega).symm⟩
    · rw [isTotallyUnimodular_iff]; intro m f' g'
      by_cases hm : m < n + 2
      · exact hmin m hm (f ∘ f') (g ∘ j.succAbove ∘ g')
      · exact ⟨0, (det_eq_zero_of_not_inj_right _ fun h ↦ by
          have := Fintype.card_le_of_injective g' h; simp at this; omega).symm⟩
  have hM_abs : |M.det| = 2 := hM_min.abs_det_eq_two_and_minors.1
  have hM_det_ne : M.det ≠ 0 := fun h0 ↦ by simp [h0] at hM_abs
  have hcol_nz : ∀ j : q, R (Sum.inl ()) (Sum.inr j) ≠ 0 := fun j ↦
    (almostMatchesD2_entry_ne_zero hmatch (by simp)).mpr (by simp)
  let sc : Unit ⊕ q → ZMod 3 := fun | Sum.inl () => 1 | Sum.inr j => (R (Sum.inl ()) (Sum.inr j))⁻¹
  have hsc_ne : ∀ c, sc c ≠ 0 := fun c ↦ by
    cases c with | inl u => cases u; exact one_ne_zero | inr j => exact inv_ne_zero (hcol_nz j)
  let R' : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3) := Matrix.of fun r c ↦ R r c * sc c
  have hR'_match : AlmostMatchesD2 U R' := fun m f₁ g₁ hne ↦ by
    have hfac : R'.submatrix f₁ g₁ = (R.submatrix f₁ g₁) * diagonal (sc ∘ g₁) := by
      ext a b; simp [R', Matrix.mul_apply, Matrix.diagonal_apply]
    have hprod : (∏ b : Fin m, (sc ∘ g₁) b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hsc_ne _
    rw [hfac, det_mul, det_diagonal, mul_ne_zero_iff, and_iff_left hprod]
    exact hmatch m f₁ g₁ hne
  have hR'_top : ∀ j : q, R' (Sum.inl ()) (Sum.inr j) = 1 := fun j ↦ mul_inv_cancel₀ (hcol_nz j)
  have hR'_nz : ∀ i j, R' (Sum.inr (f i)) (Sum.inr (g j)) ≠ 0 ↔ M i j = 1 := fun i j ↦ by
    rw [almostMatchesD2_entry_ne_zero hR'_match (by simp), truemperD2Ext_inr_inr]
    rcases hU (f i) (g j) with h | h <;> simp [M, h]
  have hrow_ex : ∀ i : Fin (n + 2), ∃ j : Fin (n + 2), M i j = 1 := fun i ↦ by
    by_contra hall; push Not at hall
    exact hM_det_ne (det_eq_zero_of_row_eq_zero i fun j ↦ (hU (f i) (g j)).resolve_right (hall j))
  choose j₀ hj₀ using hrow_ex
  let c : Fin (n + 2) → ZMod 3 := fun i ↦ R' (Sum.inr (f i)) (Sum.inr (g (j₀ i)))
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ (hR'_nz i (j₀ i)).mpr (hj₀ i)
  have hR'_eq : R'.submatrix (Sum.inr ∘ f) (Sum.inr ∘ g) =
      Matrix.of fun i j ↦ c i * (M.map (Int.cast : ℤ → ZMod 3)) i j := by
    ext i j; rcases hU (f i) (g j) with h0 | h1
    · have hM0 : M i j = 0 := h0
      have hRz : R' (Sum.inr (f i)) (Sum.inr (g j)) = 0 :=
        not_ne_iff.mp fun hnz ↦ by have := (hR'_nz i j).mp hnz; omega
      simp [hM0, hRz]
    · have hM1 : M i j = 1 := h1
      simp only [submatrix_apply, of_apply, map_apply, hM1, Int.cast_one, mul_one]
      by_cases hjj : j = j₀ i
      · subst hjj; rfl
      · let f₂ : Fin 2 ↪ Unit ⊕ p :=
          ⟨![Sum.inl (), Sum.inr (f i)], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩
        let g₂ : Fin 2 ↪ Unit ⊕ q :=
          ⟨![Sum.inr (g (j₀ i)), Sum.inr (g j)], fun a b h ↦ by
            fin_cases a <;> fin_cases b <;> simp [hg_inj.eq_iff, hjj, Ne.symm hjj] at h ⊢⟩
        have hf₂0 : f₂ 0 = Sum.inl () := rfl; have hf₂1 : f₂ 1 = Sum.inr (f i) := rfl
        have hg₂0 : g₂ 0 = Sum.inr (g (j₀ i)) := rfl; have hg₂1 : g₂ 1 = Sum.inr (g j) := rfl
        have h2 := hR'_match 2 f₂ g₂ fun ⟨_, hg2⟩ ↦ by
          have : Sum.inr (g j) = Sum.inl () := by simpa [hg₂1] using hg2.subset ⟨1, rfl⟩
          simp at this
        have hD2_zero : ((truemperD2Ext U).submatrix f₂ g₂).det = 0 := by
          rw [det_fin_two]
          simp [hf₂0, hf₂1, hg₂0, hg₂1, show U (f i) (g (j₀ i)) = 1 from hj₀ i, h1]
        have hR2_zero : (R'.submatrix f₂ g₂).det = 0 :=
          not_ne_iff.mp (h2.not.mpr (by simp [hD2_zero]))
        rw [det_fin_two] at hR2_zero
        simp only [submatrix_apply, hf₂0, hf₂1, hg₂0, hg₂1, hR'_top, one_mul] at hR2_zero
        exact sub_eq_zero.mp hR2_zero
  let fEmb : Fin (n + 2) ↪ Unit ⊕ p := ⟨Sum.inr ∘ f, Sum.inr_injective.comp hf_inj⟩
  let gEmb : Fin (n + 2) ↪ Unit ⊕ q := ⟨Sum.inr ∘ g, Sum.inr_injective.comp hg_inj⟩
  have hfEmb : ∀ t, fEmb t = Sum.inr (f t) := fun _ ↦ rfl
  have hmatchM := hR'_match (n + 2) fEmb gEmb fun ⟨hf2, _⟩ ↦ by
    have : Sum.inr (f 0) = Sum.inl () := by simpa [hfEmb] using hf2.subset ⟨0, rfl⟩
    simp at this
  have hR_det_ne : (R'.submatrix fEmb gEmb).det ≠ 0 := by
    change (R'.submatrix (Sum.inr ∘ f) (Sum.inr ∘ g)).det ≠ 0
    rw [hR'_eq, det_mul_column, det_map_zmod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i) ?_
    rcases eq_or_eq_neg_of_abs_eq hM_abs with h | h <;> rw [h] <;> decide
  have hD2_det_zero : ((truemperD2Ext U).submatrix fEmb gEmb).det = 0 := by
    rw [show (truemperD2Ext U).submatrix fEmb gEmb = M.map (Int.cast : ℤ → ZMod 2) by ext i j; rfl,
      det_map_zmod]
    rcases eq_or_eq_neg_of_abs_eq hM_abs with h | h <;> rw [h] <;> decide
  exact hmatchM.mp hR_det_ne hD2_det_zero

private lemma pivotSwap_inr_inl_image_singleExchangeSet {p q : Type*} [DecidableEq p]
    [DecidableEq q] (i₀ : p) :
    Matroid.pivotSwap (r := Unit ⊕ p) (c := Unit ⊕ q) (Sum.inr i₀) (Sum.inl ()) ''
      Matroid.singleExchangeSet (Sum.inl ()) (Sum.inl ()) =
      Matroid.singleExchangeSet (Sum.inl ()) (Sum.inl ()) := by
  let τ := Matroid.pivotSwap (r := Unit ⊕ p) (c := Unit ⊕ q) (Sum.inr i₀) (Sum.inl ())
  have hmem : ∀ x : (Unit ⊕ p) ⊕ (Unit ⊕ q),
      τ x ∈ Matroid.singleExchangeSet (Sum.inl ()) (Sum.inl ()) ↔
      x ∈ Matroid.singleExchangeSet (Sum.inl ()) (Sum.inl ()) := fun x ↦ by
    cases x with
    | inl r => cases r with
      | inl u => cases u; rw [Matroid.pivotSwap_inl_of_ne _ Sum.inl_ne_inr]
      | inr i =>
        by_cases hi : i = i₀
        · subst hi; simp [τ]
        · rw [Matroid.pivotSwap_inl_of_ne _ (fun h ↦ hi (Sum.inr.inj h))]
    | inr c => cases c with
      | inl v => cases v; simp [τ]
      | inr j => rw [Matroid.pivotSwap_inr_of_ne _ Sum.inr_ne_inl]
  ext e; refine ⟨by rintro ⟨x, hx, rfl⟩; exact (hmem x).mpr hx, fun he ↦
    ⟨τ.symm e, by simpa [τ] using (hmem e).mpr he, τ.apply_symm_apply e⟩⟩

private lemma almostMatchesD2_rowComplement_finite {p q : Type*} [Finite p] [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix)
    {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)} (hmatch : AlmostMatchesD2 U R) (i₀ : p) :
    AlmostMatchesD2 (rowComplement U i₀) (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())) := by
  have hR_nz : R (Sum.inr i₀) (Sum.inl ()) ≠ 0 :=
    (almostMatchesD2_entry_ne_zero hmatch (by simp)).mpr (by simp)
  have hD2_nz : truemperD2Ext U (Sum.inr i₀) (Sum.inl ()) ≠ 0 := by simp
  have hB : ∀ B : Set ((Unit ⊕ p) ⊕ (Unit ⊕ q)),
      B ≠ Matroid.singleExchangeSet (Sum.inl ()) (Sum.inl ()) →
      ((Matroid.reducedVectorMatroid (ZMod 3) R).IsBase B ↔
        (Matroid.reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsBase B) :=
    (Matroid.reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff R (truemperD2Ext U)
      (Sum.inl ()) (Sum.inl ())).mpr hmatch
  unfold AlmostMatchesD2
  rw [← Matroid.reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff
      (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())) (truemperD2Ext (rowComplement U i₀))
      (Sum.inl ()) (Sum.inl ())]
  intro B hBne
  let τ := Matroid.pivotSwap (r := Unit ⊕ p) (c := Unit ⊕ q) (Sum.inr i₀) (Sum.inl ())
  rw [← tuckerPivot_truemperD2Ext_inr_inl hU i₀,
    ← Matroid.reducedVectorMatroid_mapEquiv_pivotSwap (ZMod 3) R hR_nz,
    ← Matroid.reducedVectorMatroid_mapEquiv_pivotSwap (ZMod 2) (truemperD2Ext U) hD2_nz,
    Matroid.mapEquiv_isBase_iff, Matroid.mapEquiv_isBase_iff]
  refine hB (τ.symm '' B) fun hEq ↦ hBne ?_
  have h1 := congr_arg (fun s ↦ τ '' s) hEq
  rw [Set.image_image, show (fun a ↦ τ (τ.symm a)) = id from funext τ.apply_symm_apply,
    Set.image_id] at h1
  exact h1.trans (pivotSwap_inr_inl_image_singleExchangeSet i₀)

private lemma almostMatchesD2_rowComplement {p q : Type*} [DecidableEq p] [DecidableEq q]
    {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix)
    {R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3)} (hmatch : AlmostMatchesD2 U R) (i₀ : p) :
    AlmostMatchesD2 (rowComplement U i₀) (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())) := by
  intro k f g hne
  let Pfin : Finset p := insert i₀
    (Finset.univ.biUnion fun t : Fin k ↦ match f t with | Sum.inl () => ∅ | Sum.inr i => {i})
  let Qfin : Finset q :=
    Finset.univ.biUnion fun t : Fin k ↦ match g t with | Sum.inl () => ∅ | Sum.inr j => {j}
  have hi₀_mem : i₀ ∈ Pfin := Finset.mem_insert_self i₀ _
  let ιp : {x : p // x ∈ Pfin} → p := Subtype.val
  let ιq : {y : q // y ∈ Qfin} → q := Subtype.val
  have hf_mem : ∀ t : Fin k, ∃ x : Unit ⊕ {x : p // x ∈ Pfin}, Sum.map id ιp x = f t := fun t ↦ by
    cases h : f t with
    | inl u => cases u; exact ⟨Sum.inl (), rfl⟩
    | inr i => exact ⟨Sum.inr ⟨i, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, by simp [h]⟩)⟩, rfl⟩
  have hg_mem : ∀ t : Fin k, ∃ y : Unit ⊕ {y : q // y ∈ Qfin}, Sum.map id ιq y = g t := fun t ↦ by
    cases h : g t with
    | inl u => cases u; exact ⟨Sum.inl (), rfl⟩
    | inr j => exact ⟨Sum.inr ⟨j, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, by simp [h]⟩⟩, rfl⟩
  choose f' hf' using hf_mem; choose g' hg' using hg_mem
  let fEmb : Fin k ↪ Unit ⊕ {x : p // x ∈ Pfin} :=
    ⟨f', fun a b h ↦ f.injective (by rw [← hf' a, ← hf' b, h])⟩
  let gEmb : Fin k ↪ Unit ⊕ {y : q // y ∈ Qfin} :=
    ⟨g', fun a b h ↦ g.injective (by rw [← hg' a, ← hg' b, h])⟩
  have hfp_eq : Sum.map id ιp ∘ fEmb = f := funext hf'
  have hgq_eq : Sum.map id ιq ∘ gEmb = g := funext hg'
  have hfin_match := almostMatchesD2_rowComplement_finite (hU.submatrix ιp ιq)
    (almostMatchesD2_submatrix hmatch Subtype.val_injective Subtype.val_injective) ⟨i₀, hi₀_mem⟩
  have hsubR : (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())).submatrix f g =
      ((R.submatrix (Sum.map id ιp) (Sum.map id ιq)).tuckerPivot
        (Sum.inr ⟨i₀, hi₀_mem⟩) (Sum.inl ())).submatrix fEmb gEmb := by
    rw [← tuckerPivot_submatrix R (Sum.map_injective.mpr ⟨injective_id, Subtype.val_injective⟩)
      (Sum.map_injective.mpr ⟨injective_id, Subtype.val_injective⟩) (Sum.inr ⟨i₀, hi₀_mem⟩)
      (Sum.inl ()), submatrix_submatrix]
    change (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())).submatrix f g =
      (R.tuckerPivot (Sum.inr i₀) (Sum.inl ())).submatrix (Sum.map id ιp ∘ fEmb)
        (Sum.map id ιq ∘ gEmb)
    rw [hfp_eq, hgq_eq]
  have hsubD2 : (truemperD2Ext (rowComplement U i₀)).submatrix f g =
      (truemperD2Ext (rowComplement (U.submatrix ιp ιq) ⟨i₀, hi₀_mem⟩)).submatrix fEmb gEmb := by
    rw [← submatrix_rowComplement U Subtype.val_injective ιq ⟨i₀, hi₀_mem⟩,
      ← truemperD2Ext_submatrix, submatrix_submatrix, hfp_eq, hgq_eq]
  rw [hsubR, hsubD2]
  refine hfin_match k fEmb gEmb fun ⟨hfp, hgq⟩ ↦ hne
    ⟨hfp_eq ▸ (range_comp_singleton_iff (b₀ := Sum.inl ())
      (Sum.map_injective.mpr ⟨injective_id, Subtype.val_injective⟩)).mpr hfp,
     hgq_eq ▸ (range_comp_singleton_iff (b₀ := Sum.inl ())
      (Sum.map_injective.mpr ⟨injective_id, Subtype.val_injective⟩)).mpr hgq⟩

end TruemperConverseHelpers

/-- **Truemper's Almost-Representation Theorem (Converse Direction)**: if a `{0, 1}`-matrix `U`
admits a ternary matrix `R` over `ZMod 3` having the exact same nonsingular square submatrices as
`truemperD2Ext U` over `ZMod 2` except possibly at `(Sum.inl (), Sum.inl ())`, then `U` is
complement totally unimodular. -/
theorem isComplementTU_of_truemperD2Ext_det_ne_zero_iff {p q : Type*} [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix)
    (R : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3))
    (hmatch : ∀ (k : ℕ) (f : Fin k ↪ Unit ⊕ p) (g : Fin k ↪ Unit ⊕ q),
      ¬ (Set.range f = {Sum.inl ()} ∧ Set.range g = {Sum.inl ()}) →
      ((R.submatrix f g).det ≠ 0 ↔ ((truemperD2Ext U).submatrix f g).det ≠ 0)) :
    U.IsComplementTU := by
  have horb : ∀ U' : Matrix p q ℤ, U.IsComplementEquiv U' →
      ∃ R' : Matrix (Unit ⊕ p) (Unit ⊕ q) (ZMod 3), AlmostMatchesD2 U' R' := by
    intro U' hU'; rw [isComplementEquiv_iff] at hU'
    induction hU' with
    | refl => exact ⟨R, hmatch⟩
    | @tail B _ hAB hstep ih =>
      obtain ⟨R', hR'⟩ := ih
      have hB : B.IsBinaryMatrix := hU.of_isComplementEquiv hAB
      cases hstep with
      | row i₀ => exact ⟨R'.tuckerPivot (Sum.inr i₀) (Sum.inl ()),
          almostMatchesD2_rowComplement hB hR' i₀⟩
      | col j₀ =>
        have htr := almostMatchesD2_rowComplement hB.transpose (almostMatchesD2_transpose hR') j₀
        refine ⟨(R'ᵀ.tuckerPivot (Sum.inr j₀) (Sum.inl ()))ᵀ, ?_⟩
        have htr' := almostMatchesD2_transpose htr
        rwa [rowComplement_transpose, transpose_transpose] at htr'
  refine ⟨hU, fun U' hU' ↦ ?_⟩
  obtain ⟨R', hR'⟩ := horb U' hU'
  exact isTotallyUnimodular_of_almostMatchesD2 (hU.of_isComplementEquiv hU') hR'

/-- `Fin`-indexed converse of Truemper's almost-representation theorem. -/
theorem isComplementTU_of_truemperD2Fin_det_ne_zero_iff {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℤ}
    (hU : U.IsBinaryMatrix) (R : Matrix (Fin (p + 1)) (Fin (q + 1)) (ZMod 3))
    (hmatch : ∀ (k : ℕ) (f : Fin k ↪ Fin (p + 1)) (g : Fin k ↪ Fin (q + 1)),
      ¬ (Set.range f = {0} ∧ Set.range g = {0}) →
      ((R.submatrix f g).det ≠ 0 ↔ ((truemperD2Fin U).submatrix f g).det ≠ 0)) :
    U.IsComplementTU := by
  let ep := finZeroSumEquiv p; let eq := finZeroSumEquiv q
  refine isComplementTU_of_truemperD2Ext_det_ne_zero_iff hU (R.submatrix ep.symm eq.symm)
    fun k f g hne ↦ ?_
  rw [show (truemperD2Ext U).submatrix f g =
      (truemperD2Fin U).submatrix (f.trans ep.symm.toEmbedding) (g.trans eq.symm.toEmbedding) by
        rw [truemperD2Fin_eq_submatrix_truemperD2Ext, submatrix_submatrix]; ext a b; simp [ep, eq]]
  exact hmatch k (f.trans ep.symm.toEmbedding) (g.trans eq.symm.toEmbedding) fun ⟨hf0, hg0⟩ ↦
    hne ⟨(range_comp_singleton_iff (b₀ := Sum.inl ()) ep.symm.injective).mp hf0,
      (range_comp_singleton_iff (b₀ := Sum.inl ()) eq.symm.injective).mp hg0⟩

end Matrix

namespace Matroid

section TruemperMatroidCorollaries

variable {p q : Type*}

/-- If `U` is complement totally unimodular (with finite `p`), then
`reducedVectorMatroid (ZMod 2) (truemperD2Ext U)` and
`reducedVectorMatroid (ZMod 3) (truemperD3Ext U)` have the same bases away from
`singleExchangeSet (Sum.inl ()) (Sum.inl ())`. -/
theorem reducedVectorMatroid_truemperD2Ext_isBase_iff_of_ne [Finite p] [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsComplementTU)
    {B : Set ((Unit ⊕ p) ⊕ (Unit ⊕ q))} (hB : B ≠ singleExchangeSet (Sum.inl ()) (Sum.inl ())) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsBase B ↔
      (reducedVectorMatroid (ZMod 3) (truemperD3Ext U)).IsBase B :=
  ((reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff (truemperD2Ext U)
      (truemperD3Ext U) (Sum.inl ()) (Sum.inl ())).mpr
    (fun _ f g hne ↦ hU.truemperD2Ext_det_ne_zero_iff_truemperD3Ext f g hne)) B hB

/-- If `U` is complement totally unimodular (with finite `p`), then relaxing
`reducedVectorMatroid (ZMod 2) (truemperD2Ext U)` along
`singleExchangeSet (Sum.inl ()) (Sum.inl ())` produces
`reducedVectorMatroid (ZMod 3) (truemperD3Ext U)`. -/
theorem relax_reducedVectorMatroid_truemperD2Ext_eq_truemperD3Ext [Finite p] [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsComplementTU) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).relax
        (singleExchangeSet (Sum.inl ()) (Sum.inl ())) =
      reducedVectorMatroid (ZMod 3) (truemperD3Ext U) := by
  have hJ := reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet U
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [hJ.relax_isBase_iff]
  by_cases hB : B = singleExchangeSet (Sum.inl ()) (Sum.inl ())
  · subst hB; simp [reducedVectorMatroid_truemperD3Ext_isBase_singleExchangeSet U]
  · simp [hB, reducedVectorMatroid_truemperD2Ext_isBase_iff_of_ne hU hB]

/-- If `U` is complement totally unimodular (with finite `p`), then the relaxation of
`reducedVectorMatroid (ZMod 2) (truemperD2Ext U)` at
`singleExchangeSet (Sum.inl ()) (Sum.inl ())` is ternary. -/
theorem relax_reducedVectorMatroid_truemperD2Ext_isTernary [Finite p] [DecidableEq p]
    [DecidableEq q] {U : Matrix p q ℤ} (hU : U.IsComplementTU) :
    ((reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).relax
        (singleExchangeSet (Sum.inl ()) (Sum.inl ()))).IsTernary := by
  rw [relax_reducedVectorMatroid_truemperD2Ext_eq_truemperD3Ext hU]
  exact reducedVectorMatroid_isRepresentableOver (ZMod 3) _

/-- **Truemper's Ternary Relaxation Characterization**: for any `{0, 1}`-matrix `U` with finite
row index `p`, the relaxation of `reducedVectorMatroid (ZMod 2) (truemperD2Ext U)` along
`singleExchangeSet (Sum.inl ()) (Sum.inl ())` is ternary if and only if `U` is complement totally
unimodular. -/
theorem relax_truemperD2Ext_isTernary_iff [Finite p] [DecidableEq p] [DecidableEq q]
    {U : Matrix p q ℤ} (hU : U.IsBinaryMatrix) :
    ((reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).relax
        (singleExchangeSet (Sum.inl ()) (Sum.inl ()))).IsTernary ↔ U.IsComplementTU := by
  refine ⟨fun hT ↦ ?_, relax_reducedVectorMatroid_truemperD2Ext_isTernary⟩
  have hJ := reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet U
  have hB0 : ((reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).relax
      (singleExchangeSet (Sum.inl ()) (Sum.inl ()))).IsBase (Set.range Sum.inl) :=
    hJ.relax_isBase_of_isBase (reducedVectorMatroid_isBase_range_inl (ZMod 2) _)
  obtain ⟨R, hR⟩ := IsRepresentableOver.exists_eq_reducedVectorMatroid hT (by simp) hB0
  refine isComplementTU_of_truemperD2Ext_det_ne_zero_iff hU R ?_
  rw [← reducedVectorMatroid_isBase_iff_of_ne_singleExchangeSet_iff R (truemperD2Ext U)
    (Sum.inl ()) (Sum.inl ())]
  intro B hBne; rw [← hR, hJ.relax_isBase_iff, or_iff_left hBne]

/-- `Fin`-indexed equality: for complement TU `U : Matrix (Fin p) (Fin q) ℤ`, relaxing
`reducedVectorMatroid (ZMod 2) (truemperD2Fin U)` along `singleExchangeSet 0 0` equals
`reducedVectorMatroid (ZMod 3) (truemperD3Fin U)`. -/
theorem relax_reducedVectorMatroid_truemperD2Fin_eq_truemperD3Fin {p q : ℕ}
    {U : Matrix (Fin p) (Fin q) ℤ} (hU : U.IsComplementTU) :
    (reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).relax
        (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) =
      reducedVectorMatroid (ZMod 3) (truemperD3Fin U) := by
  let ep := finZeroSumEquiv p; let eq := finZeroSumEquiv q; let e := Equiv.sumCongr ep eq
  have hJ2 := reducedVectorMatroid_truemperD2Fin_isCircuitHyperplane_singleExchangeSet U
  have hJext := reducedVectorMatroid_truemperD2Ext_isCircuitHyperplane_singleExchangeSet U
  have hmap2 := reducedVectorMatroid_submatrix_mapEquiv (ZMod 2) (truemperD2Ext U) ep eq
  have hmap3 := reducedVectorMatroid_submatrix_mapEquiv (ZMod 3) (truemperD3Ext U) ep eq
  rw [← truemperD2Fin_eq_submatrix_truemperD2Ext] at hmap2
  rw [← truemperD3Fin_eq_submatrix_truemperD3Ext] at hmap3
  refine ext_isBase (by simp) fun B _ ↦ ?_
  rw [hJ2.relax_isBase_iff,
    show (reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).IsBase B ↔
      (reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).IsBase (e '' B) by
        rw [← hmap2, mapEquiv_isBase_iff, Equiv.symm_image_image],
    show (reducedVectorMatroid (ZMod 3) (truemperD3Fin U)).IsBase B ↔
      (reducedVectorMatroid (ZMod 3) (truemperD3Ext U)).IsBase (e '' B) by
        rw [← hmap3, mapEquiv_isBase_iff, Equiv.symm_image_image],
    show (B = singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1))) ↔
      e '' B = singleExchangeSet (Sum.inl ()) (Sum.inl ()) by
        rw [← sumCongr_finZeroSumEquiv_image_singleExchangeSet p q, e.image_eq_iff_eq],
    ← hJext.relax_isBase_iff, relax_reducedVectorMatroid_truemperD2Ext_eq_truemperD3Ext hU]

/-- `Fin`-indexed sufficiency: for complement TU `U : Matrix (Fin p) (Fin q) ℤ`, the relaxation of
`reducedVectorMatroid (ZMod 2) (truemperD2Fin U)` along `singleExchangeSet 0 0` is ternary. -/
theorem relax_reducedVectorMatroid_truemperD2Fin_isTernary {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℤ}
    (hU : U.IsComplementTU) :
    ((reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).relax
        (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1)))).IsTernary := by
  rw [relax_reducedVectorMatroid_truemperD2Fin_eq_truemperD3Fin hU]
  exact reducedVectorMatroid_isRepresentableOver (ZMod 3) _

/-- `Fin`-indexed Truemper characterization: for any `{0, 1}`-matrix `U : Matrix (Fin p) (Fin q) ℤ`,
the relaxation of `reducedVectorMatroid (ZMod 2) (truemperD2Fin U)` along `singleExchangeSet 0 0`
is ternary if and only if `U` is complement totally unimodular. -/
theorem relax_truemperD2Fin_isTernary_iff {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℤ}
    (hU : U.IsBinaryMatrix) :
    ((reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).relax
        (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1)))).IsTernary ↔
      U.IsComplementTU := by
  have hiso : ((reducedVectorMatroid (ZMod 2) (truemperD2Fin U)).relax
      (singleExchangeSet (0 : Fin (p + 1)) (0 : Fin (q + 1)))).Iso
      ((reducedVectorMatroid (ZMod 2) (truemperD2Ext U)).relax
        (singleExchangeSet (Sum.inl ()) (Sum.inl ()))) := by
    have h0 := (reducedVectorMatroidReindexIso (ZMod 2) (truemperD2Ext U)
      (finZeroSumEquiv p) (finZeroSumEquiv q)).relax
      (by rw [← truemperD2Fin_eq_submatrix_truemperD2Ext]
          exact reducedVectorMatroid_truemperD2Fin_isCircuitHyperplane_singleExchangeSet U)
    rw [reducedVectorMatroidReindexIso_image,
      sumCongr_finZeroSumEquiv_image_singleExchangeSet] at h0
    simpa [truemperD2Fin_eq_submatrix_truemperD2Ext] using h0
  rw [hiso.isTernary_iff, relax_truemperD2Ext_isTernary_iff hU]

end TruemperMatroidCorollaries

end Matroid

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

namespace Matrix

/-- Positive witness: the `2 × 2` zero matrix is complement totally unimodular. -/
theorem isComplementTU_zero_fin_two : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsComplementTU :=
  isComplementTU_zero

/-- Negative witness: the `3 × 3` odd-cycle core `oddCycleCoreThree` ($C_3$) is not complement
totally unimodular. -/
theorem not_isComplementTU_oddCycleCoreThree : ¬ oddCycleCoreThree.IsComplementTU := fun h ↦ by
  have hmin : oddCycleCoreThree.IsComplementMinimallyNonTU :=
    (borderedCoreMatrix_isFullThickTeInterlace_iff oddCycleCoreThree).mp
      isFullThickTeInterlace_thickInterlaceFour
  exact hmin.2.1 h.isTotallyUnimodular

end Matrix

namespace Matroid

/-- Positive witness: relaxing `reducedVectorMatroid (ZMod 2) (truemperD2Fin 0)` on `Fin 3 ⊕ Fin 3`
along `singleExchangeSet 0 0` yields a ternary matroid. -/
theorem relax_truemperD2Fin_zero_fin_two_isTernary :
    ((reducedVectorMatroid (ZMod 2) (truemperD2Fin (0 : Matrix (Fin 2) (Fin 2) ℤ))).relax
        (singleExchangeSet (0 : Fin 3) (0 : Fin 3))).IsTernary :=
  relax_reducedVectorMatroid_truemperD2Fin_isTernary isComplementTU_zero_fin_two

/-- Negative witness: relaxing `reducedVectorMatroid (ZMod 2) (truemperD2Fin oddCycleCoreThree)` on
`Fin 4 ⊕ Fin 4` along `singleExchangeSet 0 0` yields a non-ternary matroid. -/
theorem not_relax_truemperD2Fin_oddCycleCoreThree_isTernary :
    ¬ ((reducedVectorMatroid (ZMod 2) (truemperD2Fin oddCycleCoreThree)).relax
        (singleExchangeSet (0 : Fin 4) (0 : Fin 4))).IsTernary := by
  have hbin : oddCycleCoreThree.IsBinaryMatrix :=
    ((borderedCoreMatrix_isFullThickTeInterlace_iff oddCycleCoreThree).mp
      isFullThickTeInterlace_thickInterlaceFour).1
  rw [relax_truemperD2Fin_isTernary_iff hbin]
  exact not_isComplementTU_oddCycleCoreThree

end Matroid
