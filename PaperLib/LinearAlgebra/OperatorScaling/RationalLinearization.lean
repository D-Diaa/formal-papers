module

public import PaperLib.LinearAlgebra.OperatorScaling.FreeSkewField
public import PaperLib.LinearAlgebra.OperatorScaling.HigmanLinearization

/-!
# Computable Affine Matrix-Pencil Linearization of Noncommutative Rational Expressions

Constructs a computable affine matrix-pencil linearization `NoncommRatExpr.linearize` of size
`s ≤ 2 * r.formulaSize` over `FreeAlgebra R X` (`\label{thm:la-opscaling-skewfield}(2)`), whose
inverse top-right entry recovers the rational expression across all matrix invertibility domains
and in `FreeSkewField F X`. Consequently, rational identity testing and domain non-degeneracy
reduce to matrix-pencil invertibility over `FreeSkewField F X`.

## Main declarations

- `subexprs`, `self_mem_subexprs`, `linearizeSize`, `two_le_linearizeSize`,
  `linearizeFormulaMat`, `linearizeFormula`, `linearize`,
  `linearize_fst_le_two_mul_formulaSize`.

## Source correspondence

- `thm:la-opscaling-skewfield`(1)-(3) in `OperatorScaling.tex`.
-/

@[expose] public section

/-! ### Computable affine matrix-pencil linearization -/

namespace NoncommRatExpr

/-- List of all syntactic subexpressions of `r` (including `r` itself). -/
@[simp] def subexprs {R X : Type*} : NoncommRatExpr R X → List (NoncommRatExpr R X)
  | const c => [const c] | var x => [var x] | neg r => neg r :: r.subexprs
  | add r₁ r₂ => add r₁ r₂ :: (r₁.subexprs ++ r₂.subexprs)
  | mul r₁ r₂ => mul r₁ r₂ :: (r₁.subexprs ++ r₂.subexprs)
  | inv r => inv r :: r.subexprs

/-- Definitional expansion of `NoncommRatExpr.subexprs`. -/
theorem subexprs_def {R X : Type*} (r : NoncommRatExpr R X) :
    r.subexprs = match r with
      | const c => [const c] | var x => [var x] | neg s => neg s :: s.subexprs
      | add s₁ s₂ => add s₁ s₂ :: (s₁.subexprs ++ s₂.subexprs)
      | mul s₁ s₂ => mul s₁ s₂ :: (s₁.subexprs ++ s₂.subexprs)
      | inv s => inv s :: s.subexprs := by cases r <;> rfl

/-- Every rational expression belongs to its own subexpression list. -/
theorem self_mem_subexprs {R X : Type*} (r : NoncommRatExpr R X) : r ∈ r.subexprs := by
  cases r <;> simp

/-- Dimension of the affine matrix-pencil linearization of `r`. -/
@[reducible, simp] def linearizeSize {R X : Type*} : NoncommRatExpr R X → ℕ
  | const _ => 2 | var _ => 2 | neg r => r.linearizeSize
  | mul r₁ r₂ => r₁.linearizeSize + r₂.linearizeSize
  | add r₁ r₂ => 1 + ((r₁.linearizeSize + r₂.linearizeSize) + 1)
  | inv r => 1 + (r.linearizeSize + 1)

/-- Definitional expansion of `NoncommRatExpr.linearizeSize`. -/
theorem linearizeSize_def {R X : Type*} (r : NoncommRatExpr R X) :
    r.linearizeSize = match r with
      | const _ => 2 | var _ => 2 | neg s => s.linearizeSize
      | mul s₁ s₂ => s₁.linearizeSize + s₂.linearizeSize
      | add s₁ s₂ => 1 + ((s₁.linearizeSize + s₂.linearizeSize) + 1)
      | inv s => 1 + (s.linearizeSize + 1) := by cases r <;> rfl

/-- Every linearization matrix has dimension at least `2`. -/
theorem two_le_linearizeSize {R X : Type*} (r : NoncommRatExpr R X) : 2 ≤ r.linearizeSize := by
  induction r <;> simp only [linearizeSize] <;> omega

/-- Underlying `NoncommPolyFormula` matrix of `NoncommRatExpr.linearizeFormula`. -/
def linearizeFormulaMat {R X : Type*} [Ring R] :
    (r : NoncommRatExpr R X) →
      Matrix (Fin r.linearizeSize) (Fin r.linearizeSize) (NoncommPolyFormula R X)
  | const c =>
    Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then .const 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then .neg (.const c)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then .const 1 else .const 0
  | var x =>
    Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then .const 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then .neg (.var x)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then .const 1 else .const 0
  | neg r =>
    Matrix.of fun i j ↦
      if (i : ℕ) = r.linearizeSize - 1 then .neg (r.linearizeFormulaMat i j)
      else r.linearizeFormulaMat i j
  | mul r₁ r₂ =>
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks r₁.linearizeFormulaMat
        (Matrix.of fun i j ↦
          if (i : ℕ) = r₁.linearizeSize - 1 ∧ (j : ℕ) = 0 then .const (-1) else .const 0)
        (Matrix.of fun _ _ ↦ .const 0) r₂.linearizeFormulaMat)
  | add r₁ r₂ =>
    let L₁₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks r₁.linearizeFormulaMat (Matrix.of fun _ _ ↦ .const 0)
        (Matrix.of fun _ _ ↦ .const 0) r₂.linearizeFormulaMat)
    let Lr := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks L₁₂
        (Matrix.of fun (i : Fin (r₁.linearizeSize + r₂.linearizeSize)) (_ : Fin 1) ↦
          if (i : ℕ) = r₁.linearizeSize - 1 ∨ (i : ℕ) = r₁.linearizeSize + (r₂.linearizeSize - 1)
            then .const 1 else .const 0)
        (Matrix.of fun _ _ ↦ .const 0) (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1))
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1)
        (Matrix.of fun (_ : Fin 1) j ↦
          if (j : ℕ) = 0 ∨ (j : ℕ) = r₁.linearizeSize then .const 1 else .const 0)
        (Matrix.of fun _ _ ↦ .const 0) Lr)
  | inv r =>
    let K := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks r.linearizeFormulaMat
        (Matrix.of fun (i : Fin r.linearizeSize) (_ : Fin 1) ↦
          if (i : ℕ) = r.linearizeSize - 1 then .const (-1) else .const 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin r.linearizeSize) ↦
          if (j : ℕ) = 0 then .const 1 else .const 0)
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 0))
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1)
        (Matrix.of fun (_ : Fin 1) (j : Fin (r.linearizeSize + 1)) ↦
          if (j : ℕ) = r.linearizeSize then .const (-1) else .const 0)
        (Matrix.of fun _ _ ↦ .const 0) K)

/-- Definitional expansion of `NoncommRatExpr.linearizeFormulaMat`. -/
theorem linearizeFormulaMat_def {R X : Type*} [Ring R] (r : NoncommRatExpr R X) :
    r.linearizeFormulaMat = match r with
      | const c =>
        Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then .const 1
          else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then .neg (.const c)
          else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then .const 1 else .const 0
      | var x =>
        Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
          if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then .const 1
          else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then .neg (.var x)
          else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then .const 1 else .const 0
      | neg u =>
        Matrix.of fun i j ↦
          if (i : ℕ) = u.linearizeSize - 1 then .neg (u.linearizeFormulaMat i j)
          else u.linearizeFormulaMat i j
      | mul r₁ r₂ =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks r₁.linearizeFormulaMat
            (Matrix.of fun i j ↦
              if (i : ℕ) = r₁.linearizeSize - 1 ∧ (j : ℕ) = 0 then .const (-1) else .const 0)
            (Matrix.of fun _ _ ↦ .const 0) r₂.linearizeFormulaMat)
      | add r₁ r₂ =>
        let L₁₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks r₁.linearizeFormulaMat (Matrix.of fun _ _ ↦ .const 0)
            (Matrix.of fun _ _ ↦ .const 0) r₂.linearizeFormulaMat)
        let Lr := Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks L₁₂
            (Matrix.of fun (i : Fin (r₁.linearizeSize + r₂.linearizeSize)) (_ : Fin 1) ↦
              if (i : ℕ) = r₁.linearizeSize - 1 ∨
                  (i : ℕ) = r₁.linearizeSize + (r₂.linearizeSize - 1)
                then .const 1 else .const 0)
            (Matrix.of fun _ _ ↦ .const 0) (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1))
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1)
            (Matrix.of fun (_ : Fin 1) j ↦
              if (j : ℕ) = 0 ∨ (j : ℕ) = r₁.linearizeSize then .const 1 else .const 0)
            (Matrix.of fun _ _ ↦ .const 0) Lr)
      | inv u =>
        let K := Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks u.linearizeFormulaMat
            (Matrix.of fun (i : Fin u.linearizeSize) (_ : Fin 1) ↦
              if (i : ℕ) = u.linearizeSize - 1 then .const (-1) else .const 0)
            (Matrix.of fun (_ : Fin 1) (j : Fin u.linearizeSize) ↦
              if (j : ℕ) = 0 then .const 1 else .const 0)
            (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 0))
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ .const 1)
            (Matrix.of fun (_ : Fin 1) (j : Fin (u.linearizeSize + 1)) ↦
              if (j : ℕ) = u.linearizeSize then .const (-1) else .const 0)
            (Matrix.of fun _ _ ↦ .const 0) K) := by cases r <;> rfl

/-- Computable multiplication-free `NoncommPolyFormula` matrix gadget for `r : NoncommRatExpr R
X`. -/
def linearizeFormula {R X : Type*} [Ring R] (r : NoncommRatExpr R X) :
    Σ s : ℕ, Σ' _ : 2 ≤ s, Matrix (Fin s) (Fin s) (NoncommPolyFormula R X) :=
  ⟨r.linearizeSize, ⟨r.two_le_linearizeSize, r.linearizeFormulaMat⟩⟩

/-- Definitional expansion of `NoncommRatExpr.linearizeFormula`. -/
theorem linearizeFormula_def {R X : Type*} [Ring R] (r : NoncommRatExpr R X) :
    r.linearizeFormula = ⟨r.linearizeSize, ⟨r.two_le_linearizeSize, r.linearizeFormulaMat⟩⟩ := rfl

/-- Computable affine matrix-pencil linearization of `r : NoncommRatExpr R X` over `FreeAlgebra
R X`. -/
def linearize {R X : Type*} [CommRing R] (r : NoncommRatExpr R X) :
    Σ s : ℕ, Σ' _ : 2 ≤ s, Matrix (Fin s) (Fin s) (FreeAlgebra R X) :=
  ⟨r.linearizeSize, ⟨r.two_le_linearizeSize, r.linearizeFormulaMat.map NoncommPolyFormula.eval⟩⟩

/-- Definitional expansion of `NoncommRatExpr.linearize`. -/
theorem linearize_def {R X : Type*} [CommRing R] (r : NoncommRatExpr R X) :
    r.linearize =
      ⟨r.linearizeSize,
        ⟨r.two_le_linearizeSize, r.linearizeFormulaMat.map NoncommPolyFormula.eval⟩⟩ := rfl

/-- Dimension bound `(r.linearize).1 ≤ 2 * r.formulaSize`. -/
theorem linearize_fst_le_two_mul_formulaSize {R X : Type*} [CommRing R] (r : NoncommRatExpr R X) :
    (r.linearize).1 ≤ 2 * r.formulaSize := by
  change r.linearizeSize ≤ 2 * r.formulaSize
  induction r <;> simp <;> omega

/-- Dimension bound `(r.linearize).1 ≤ 2 * r.formulaSize + 2`. -/
theorem linearize_fst_le {R X : Type*} [CommRing R] (r : NoncommRatExpr R X) :
    (r.linearize).1 ≤ 2 * r.formulaSize + 2 :=
  le_trans r.linearize_fst_le_two_mul_formulaSize (Nat.le_add_right _ 2)

private lemma mulGates_linearizeFormula_eq_zero {R X : Type*} [Ring R] (r : NoncommRatExpr R X) :
    ∀ i j : Fin r.linearizeSize, (r.linearizeFormulaMat i j).mulGates = 0 := by
  induction r with
  | const c =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]; dsimp only; rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
  | var x =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]; dsimp only; rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
  | neg r ih =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.mulGates_def]; exact ih i j
    · exact ih i j
  | mul r₁ r₂ ih1 ih2 =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i'⟩ | ⟨i'⟩ := finSumFinEquiv.symm i <;> obtain ⟨j'⟩ | ⟨j'⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · exact ih1 _ _
    · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
    · exact ih2 _ _
  | add r₁ r₂ ih1 ih2 =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;> obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · rw [NoncommPolyFormula.mulGates_def]
    · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
    · obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
        obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
      · obtain ⟨i₃⟩ | ⟨i₃⟩ := finSumFinEquiv.symm i₂ <;>
          obtain ⟨j₃⟩ | ⟨j₃⟩ := finSumFinEquiv.symm j₂ <;>
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply]
        · exact ih1 _ _
        · rw [NoncommPolyFormula.mulGates_def]
        · rw [NoncommPolyFormula.mulGates_def]
        · exact ih2 _ _
      · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
      · rw [NoncommPolyFormula.mulGates_def]
      · rw [NoncommPolyFormula.mulGates_def]
  | inv r ih =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;> obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · rw [NoncommPolyFormula.mulGates_def]
    · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
    · rw [NoncommPolyFormula.mulGates_def]
    · obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
        obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
      · exact ih _ _
      · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
      · split_ifs <;> rw [NoncommPolyFormula.mulGates_def]
      · rw [NoncommPolyFormula.mulGates_def]

/-- Every entry of `NoncommRatExpr.linearize` has total degree `≤ 1` in `FreeAlgebra R X`. -/
theorem totalDegree_linearize_le_one {R X : Type*} [CommRing R] (r : NoncommRatExpr R X)
    (i j : Fin (r.linearize).1) : (((r.linearize).2.2) i j).totalDegree ≤ 1 :=
  NoncommPolyFormula.totalDegree_eval_le_one_of_mulGates_eq_zero
    (mulGates_linearizeFormula_eq_zero r i j)

/-- Every entry of `linearizeFormula` uses only constants from `{0, 1, -1}` and constants of `r`. -/
theorem allConsts_linearizeFormula {R X : Type*} [Ring R] {P : R → Prop}
    (h0 : P 0) (h1 : P 1) (hm1 : P (-1)) {r : NoncommRatExpr R X} (hr : r.AllConsts P)
    (i j : Fin (r.linearizeFormula).1) : (((r.linearizeFormula).2.2) i j).AllConsts P := by
  revert i j
  change ∀ i j : Fin r.linearizeSize, (r.linearizeFormulaMat i j).AllConsts P
  induction r with
  | const c =>
    rw [allConsts_def] at hr
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · rw [NoncommPolyFormula.allConsts_def]; dsimp only
      rw [NoncommPolyFormula.allConsts_def]; exact hr
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · rw [NoncommPolyFormula.allConsts_def]; exact h0
  | var x =>
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · rw [NoncommPolyFormula.allConsts_def]; dsimp only
      rw [NoncommPolyFormula.allConsts_def]; trivial
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · rw [NoncommPolyFormula.allConsts_def]; exact h0
  | neg r ih =>
    rw [allConsts_def] at hr
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · rw [NoncommPolyFormula.allConsts_def]; exact ih hr i j
    · exact ih hr i j
  | mul r₁ r₂ ih1 ih2 =>
    rw [allConsts_def] at hr
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i'⟩ | ⟨i'⟩ := finSumFinEquiv.symm i <;> obtain ⟨j'⟩ | ⟨j'⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · exact ih1 hr.1 _ _
    · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
    · rw [NoncommPolyFormula.allConsts_def]; exact h0
    · exact ih2 hr.2 _ _
  | add r₁ r₂ ih1 ih2 =>
    rw [allConsts_def] at hr
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;> obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
    · rw [NoncommPolyFormula.allConsts_def]; exact h0
    · obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
        obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
      · obtain ⟨i₃⟩ | ⟨i₃⟩ := finSumFinEquiv.symm i₂ <;>
          obtain ⟨j₃⟩ | ⟨j₃⟩ := finSumFinEquiv.symm j₂ <;>
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply]
        · exact ih1 hr.1 _ _
        · rw [NoncommPolyFormula.allConsts_def]; exact h0
        · rw [NoncommPolyFormula.allConsts_def]; exact h0
        · exact ih2 hr.2 _ _
      · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
      · rw [NoncommPolyFormula.allConsts_def]; exact h0
      · rw [NoncommPolyFormula.allConsts_def]; exact h1
  | inv r ih =>
    rw [allConsts_def] at hr
    dsimp only [linearizeSize, linearizeFormulaMat]; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;> obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
      dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
    · rw [NoncommPolyFormula.allConsts_def]; exact h1
    · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
    · rw [NoncommPolyFormula.allConsts_def]; exact h0
    · obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
        obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
      · exact ih hr _ _
      · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
      · split_ifs <;> (rwa [NoncommPolyFormula.allConsts_def])
      · rw [NoncommPolyFormula.allConsts_def]; exact h0

/-- Block-matrix specialization of a matrix over `FreeAlgebra R X` along `B : X → A`. -/
def evalLinearBlock {R X A : Type*} [CommRing R] [Ring A] [Algebra R A] (B : X → A) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (FreeAlgebra R X)) : Matrix (Fin s) (Fin s) A :=
  L.map (FreeAlgebra.lift R B)

/-- Definitional expansion of `NoncommRatExpr.evalLinearBlock`. -/
theorem evalLinearBlock_def {R X A : Type*} [CommRing R] [Ring A] [Algebra R A] (B : X → A) {s : ℕ}
    (L : Matrix (Fin s) (Fin s) (FreeAlgebra R X)) :
    evalLinearBlock B L = L.map (FreeAlgebra.lift R B) := rfl

section LinearizeProofs

private noncomputable def evalAlg {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) : NoncommRatExpr R X → Option A
  | const c => some (algebraMap R A c)
  | var x => some (φ (FreeAlgebra.ι R x))
  | neg r => (evalAlg φ r).map Neg.neg
  | add r₁ r₂ => match evalAlg φ r₁, evalAlg φ r₂ with
    | some a, some b => some (a + b) | _, _ => none
  | mul r₁ r₂ => match evalAlg φ r₁, evalAlg φ r₂ with
    | some a, some b => some (a * b) | _, _ => none
  | inv r => (evalAlg φ r).bind fun a ↦
    @ite _ (IsUnit a) (Classical.propDecidable _) (some (Ring.inverse a)) none

private lemma isUnit_and_ringInverse_eq {R₀ : Type*} [MonoidWithZero R₀] {x y : R₀}
    (hxy : x * y = 1) (hyx : y * x = 1) : IsUnit x ∧ Ring.inverse x = y := by
  let u : R₀ˣ := ⟨x, y, hxy, hyx⟩
  exact ⟨⟨u, rfl⟩, by change Ring.inverse (u : R₀) = ↑u⁻¹; rw [Ring.inverse_unit]⟩

private lemma reindex_isUnit_and_inv {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Ring A] (e : α ≃ β) {M U : Matrix α α A} (hMU : M * U = 1) (hUM : U * M = 1) :
    IsUnit (Matrix.reindex e e M) ∧ Ring.inverse (Matrix.reindex e e M) = Matrix.reindex e e U :=
  isUnit_and_ringInverse_eq
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hMU, Matrix.submatrix_one_equiv])
    (by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hUM, Matrix.submatrix_one_equiv])

private lemma isUnit_reindex_iff {α β A : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Ring A] (e : α ≃ β) (M : Matrix α α A) :
    IsUnit (Matrix.reindex e e M) ↔ IsUnit M := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : Matrix.reindex e.symm e.symm (u : Matrix β β A) *
        Matrix.reindex e.symm e.symm (↑u⁻¹ : Matrix β β A) = 1 := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_one_equiv]
    have h2 : Matrix.reindex e.symm e.symm (↑u⁻¹ : Matrix β β A) *
        Matrix.reindex e.symm e.symm (u : Matrix β β A) = 1 := by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_one_equiv]
    have hM : Matrix.reindex e.symm e.symm (u : Matrix β β A) = M := by
      rw [hu]; ext i j; simp
    rw [hM] at h1 h2; exact (isUnit_and_ringInverse_eq h1 h2).1
  · rintro ⟨u, rfl⟩; exact (reindex_isUnit_and_inv e u.mul_inv u.inv_mul).1

private lemma upper2_spec {A : Type*} [Ring A] (m : A) :
    let L : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -m
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0
    IsUnit L ∧ Ring.inverse L ⟨0, by omega⟩ ⟨1, by omega⟩ = m := by
  intro L
  let U : Matrix (Fin 2) (Fin 2) A := Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then m
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0
  have hLU : L * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hUL : U * L = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, U, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hu, hinv⟩ := isUnit_and_ringInverse_eq hLU hUL
  exact ⟨hu, by rw [hinv]; simp [U]⟩

private lemma upperBlock_mul_inv {m n : ℕ} {A : Type*} [Ring A]
    {L₁ U₁ : Matrix (Fin m) (Fin m) A} {L₂ U₂ : Matrix (Fin n) (Fin n) A}
    (B : Matrix (Fin m) (Fin n) A) (h₁ : L₁ * U₁ = 1) (h₁' : U₁ * L₁ = 1)
    (h₂ : L₂ * U₂ = 1) (h₂' : U₂ * L₂ = 1) :
    Matrix.fromBlocks L₁ B 0 L₂ * Matrix.fromBlocks U₁ (-(U₁ * B * U₂)) 0 U₂ = 1 ∧
      Matrix.fromBlocks U₁ (-(U₁ * B * U₂)) 0 U₂ * Matrix.fromBlocks L₁ B 0 L₂ = 1 := by
  have hc1 : -(L₁ * (U₁ * B * U₂)) + B * U₂ = 0 := by
    rw [← Matrix.mul_assoc L₁, ← Matrix.mul_assoc L₁, h₁, Matrix.one_mul, neg_add_cancel]
  have hc2 : U₁ * B + -(U₁ * B * U₂ * L₂) = 0 := by
    rw [Matrix.mul_assoc (U₁ * B), h₂', Matrix.mul_one, add_neg_cancel]
  exact ⟨by rw [Matrix.fromBlocks_multiply]; simp [h₁, h₂, hc1, Matrix.fromBlocks_one],
    by rw [Matrix.fromBlocks_multiply]; simp [h₁', h₂', hc2, Matrix.fromBlocks_one]⟩

private lemma finSumFinEquiv_zero {m n : ℕ} (hm : 1 ≤ m) :
    finSumFinEquiv (Sum.inl (⟨0, hm⟩ : Fin m) : Fin m ⊕ Fin n) = ⟨0, by omega⟩ := by
  ext; simp

private lemma finSumFinEquiv_last {m n : ℕ} (hn : 1 ≤ n) :
    finSumFinEquiv (Sum.inr (⟨n - 1, by omega⟩ : Fin n) : Fin m ⊕ Fin n) =
      ⟨m + n - 1, by omega⟩ := by
  ext; simp; omega

private lemma schurGadget_spec {s : ℕ} {A : Type*} [Ring A] (hs : 2 ≤ s)
    {L : Matrix (Fin s) (Fin s) A} (hL : IsUnit L) :
    let col : Matrix (Fin s) (Fin 1) A := Matrix.of fun i _ ↦ if (i : ℕ) = s - 1 then -1 else 0
    let row : Matrix (Fin 1) (Fin s) A := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
    let K₀ := Matrix.fromBlocks L col row (0 : Matrix (Fin 1) (Fin 1) A)
    let M := Ring.inverse L ⟨0, by omega⟩ ⟨s - 1, by omega⟩
    (IsUnit K₀ ↔ IsUnit M) ∧
    (∀ _ : IsUnit M, Ring.inverse K₀ (Sum.inr 0) (Sum.inr 0) = Ring.inverse M) := by
  intro col row K₀ M
  obtain ⟨u, rfl⟩ := hL
  set U : Matrix (Fin s) (Fin s) A := ↑u⁻¹
  have hU_eq : Ring.inverse (u : Matrix (Fin s) (Fin s) A) = U := Ring.inverse_unit u
  have hMU : M = U ⟨0, by omega⟩ ⟨s - 1, by omega⟩ := by dsimp only [M]; rw [hU_eq]
  let S : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ M
  have hrUc : row * U * col = -S := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Fin.mk_zero, row, col, S, Matrix.of_apply, Matrix.neg_apply]
    rw [Finset.sum_eq_single ⟨s - 1, by omega⟩]
    · simp only [↓reduceIte, mul_neg, mul_one]; congr 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [hMU]
      · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro i _ hi; simp [show (i : ℕ) ≠ s - 1 from fun h ↦ hi (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  let E₁ : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) A := Matrix.fromBlocks 1 0 (row * U) 1
  let E₁' : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) A := Matrix.fromBlocks 1 0 (-(row * U)) 1
  let E₃ : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) A := Matrix.fromBlocks 1 (U * col) 0 1
  let E₃' : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) A := Matrix.fromBlocks 1 (-(U * col)) 0 1
  have hE₁ : E₁ * E₁' = 1 ∧ E₁' * E₁ = 1 := by
    constructor <;> { rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  have hE₃ : E₃ * E₃' = 1 ∧ E₃' * E₃ = 1 := by
    constructor <;> { rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  have hK₀_ldu : E₁ * Matrix.fromBlocks (u : Matrix (Fin s) (Fin s) A) 0 0 S * E₃ = K₀ := by
    dsimp only [E₁, E₃, K₀]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hUu : row * U * (u : Matrix (Fin s) (Fin s) A) = row := by
      rw [Matrix.mul_assoc, u.inv_mul, Matrix.mul_one]
    have huU : (u : Matrix (Fin s) (Fin s) A) * (U * col) = col := by
      rw [← Matrix.mul_assoc, u.mul_inv, Matrix.one_mul]
    have hbot : row * (U * col) + S = 0 := by rw [← Matrix.mul_assoc, hrUc, neg_add_cancel]
    simp [hUu, huU, hbot]
  have hinv_fn : ∀ (huM : IsUnit M),
      IsUnit K₀ ∧ Ring.inverse K₀ (Sum.inr 0) (Sum.inr 0) = Ring.inverse M := fun huM ↦ by
    obtain ⟨m, hm⟩ := huM
    let S' : Matrix (Fin 1) (Fin 1) A := Matrix.of fun _ _ ↦ (↑m⁻¹ : A)
    have hSS' : S * S' = 1 ∧ S' * S = 1 := by
      constructor <;>
        { ext a b; fin_cases a; fin_cases b; simp [S, S', Matrix.mul_apply, ← hm] }
    let D' := Matrix.fromBlocks U 0 0 S'
    have hDD' : Matrix.fromBlocks (u : Matrix (Fin s) (Fin s) A) 0 0 S * D' = 1 ∧
        D' * Matrix.fromBlocks (u : Matrix (Fin s) (Fin s) A) 0 0 S = 1 := by
      dsimp only [D']
      exact ⟨by rw [Matrix.fromBlocks_multiply]; simp [U, hSS'.1, Matrix.fromBlocks_one],
        by rw [Matrix.fromBlocks_multiply]; simp [U, hSS'.2, Matrix.fromBlocks_one]⟩
    let K₀' := E₃' * D' * E₁'
    have hKK' : K₀ * K₀' = 1 := by
      calc K₀ * K₀'
          = E₁ * (Matrix.fromBlocks (u : Matrix _ _ A) 0 0 S *
              (E₃ * E₃') * D') * E₁' := by rw [← hK₀_ldu]; simp only [K₀', Matrix.mul_assoc]
        _ = 1 := by rw [hE₃.1, Matrix.mul_one, hDD'.1, Matrix.mul_one, hE₁.1]
    have hK'K : K₀' * K₀ = 1 := by
      calc K₀' * K₀
          = E₃' * (D' * (E₁' * E₁) *
              Matrix.fromBlocks (u : Matrix _ _ A) 0 0 S) * E₃ := by
            rw [← hK₀_ldu]; simp only [K₀', Matrix.mul_assoc]
        _ = 1 := by rw [hE₁.2, Matrix.mul_one, hDD'.2, Matrix.mul_one, hE₃.2]
    obtain ⟨huK, hinvK⟩ := isUnit_and_ringInverse_eq hKK' hK'K
    refine ⟨huK, ?_⟩
    rw [hinvK]; dsimp only [K₀', E₃', D', E₁']
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hrm : Ring.inverse M = ↑m⁻¹ := by rw [← hm, Ring.inverse_unit]
    simp [S', hrm]
  refine ⟨⟨fun huK ↦ ?_, fun huM ↦ (hinv_fn huM).1⟩, fun huM ↦ (hinv_fn huM).2⟩
  have huE₁' : IsUnit E₁' := (isUnit_and_ringInverse_eq hE₁.2 hE₁.1).1
  have huE₃' : IsUnit E₃' := (isUnit_and_ringInverse_eq hE₃.2 hE₃.1).1
  have hdiag_eq : E₁' * K₀ * E₃' = Matrix.fromBlocks (u : Matrix (Fin s) (Fin s) A) 0 0 S := by
    calc E₁' * K₀ * E₃'
        = (E₁' * E₁) * Matrix.fromBlocks (u : Matrix _ _ A) 0 0 S * (E₃ * E₃') := by
          rw [← hK₀_ldu]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE₁.2, hE₃.1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨w, hw⟩ := (huE₁'.mul huK).mul huE₃'
  rw [hdiag_eq] at hw
  let W' : Matrix (Fin s ⊕ Fin 1) (Fin s ⊕ Fin 1) A := ↑w⁻¹
  have hw1 : Matrix.fromBlocks (u : Matrix _ _ A) 0 0 S *
      Matrix.fromBlocks W'.toBlocks₁₁ W'.toBlocks₁₂ W'.toBlocks₂₁ W'.toBlocks₂₂ = 1 := by
    rw [Matrix.fromBlocks_toBlocks, ← hw]; exact w.mul_inv
  have hw2 : Matrix.fromBlocks W'.toBlocks₁₁ W'.toBlocks₁₂ W'.toBlocks₂₁ W'.toBlocks₂₂ *
      Matrix.fromBlocks (u : Matrix _ _ A) 0 0 S = 1 := by
    rw [Matrix.fromBlocks_toBlocks, ← hw]; exact w.inv_mul
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hw1 hw2
  have hs1 : S 0 0 * W'.toBlocks₂₂ 0 0 = 1 := by
    simpa [S, Matrix.mul_apply] using congrArg (fun N : Matrix (Fin 1) (Fin 1) A ↦ N 0 0) hw1.2.2.2
  have hs2 : W'.toBlocks₂₂ 0 0 * S 0 0 = 1 := by
    simpa [S, Matrix.mul_apply] using congrArg (fun N : Matrix (Fin 1) (Fin 1) A ↦ N 0 0) hw2.2.2.2
  exact (isUnit_and_ringInverse_eq hs1 hs2).1

private lemma isUnit_borderTopOne_iff {n : ℕ} {A : Type*} [Ring A]
    (row : Matrix (Fin 1) (Fin n) A) (K : Matrix (Fin n) (Fin n) A) :
    IsUnit (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A) row 0 K) ↔ IsUnit K := by
  constructor
  · rintro ⟨w, hw⟩
    let W' : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) A := ↑w⁻¹
    have hw1 : Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A) row 0 K *
        Matrix.fromBlocks W'.toBlocks₁₁ W'.toBlocks₁₂ W'.toBlocks₂₁ W'.toBlocks₂₂ = 1 := by
      rw [Matrix.fromBlocks_toBlocks, ← hw]; exact w.mul_inv
    have hw2 : Matrix.fromBlocks W'.toBlocks₁₁ W'.toBlocks₁₂ W'.toBlocks₂₁ W'.toBlocks₂₂ *
        Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A) row 0 K = 1 := by
      rw [Matrix.fromBlocks_toBlocks, ← hw]; exact w.inv_mul
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hw1 hw2
    have h21 : W'.toBlocks₂₁ = 0 := by
      simpa only [Matrix.mul_one, Matrix.mul_zero, add_zero] using hw2.2.2.1
    have hKR : K * W'.toBlocks₂₂ = 1 := by
      simpa only [Matrix.zero_mul, zero_add] using hw1.2.2.2
    have hRK : W'.toBlocks₂₂ * K = 1 := by
      have h := hw2.2.2.2; rw [h21, Matrix.zero_mul, zero_add] at h; exact h
    exact (isUnit_and_ringInverse_eq hKR hRK).1
  · rintro ⟨u, rfl⟩
    obtain ⟨h1, h2⟩ := upperBlock_mul_inv row (mul_one (1 : Matrix (Fin 1) (Fin 1) A))
      (mul_one 1) u.mul_inv u.inv_mul
    exact (isUnit_and_ringInverse_eq h1 h2).1

private def linEval {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r : NoncommRatExpr R X) :
    Matrix (Fin r.linearizeSize) (Fin r.linearizeSize) A :=
  (r.linearizeFormulaMat.map NoncommPolyFormula.eval).map φ

private lemma map_inv_linearize {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r : NoncommRatExpr R X) :
    linEval φ (inv r) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A)
          (Matrix.of fun (_ : Fin 1) (j : Fin (r.linearizeSize + 1)) ↦
            if (j : ℕ) = r.linearizeSize then -1 else 0) 0
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (linEval φ r)
              (Matrix.of fun (i : Fin r.linearizeSize) (_ : Fin 1) ↦
                if (i : ℕ) = r.linearizeSize - 1 then -1 else 0)
              (Matrix.of fun (_ : Fin 1) (j : Fin r.linearizeSize) ↦
                if (j : ℕ) = 0 then 1 else 0) 0))) := by
  ext i j
  simp only [linEval, linearizeFormulaMat, Matrix.map_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;> obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  · rw [NoncommPolyFormula.eval_def]; fin_cases i₁; fin_cases j₁; simp
  · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
  · rw [NoncommPolyFormula.eval_def]; simp
  · dsimp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
      obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
      dsimp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
    · rfl
    · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
    · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
    · rw [NoncommPolyFormula.eval_def]; simp

private lemma map_add_linearize {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r₁ r₂ : NoncommRatExpr R X) :
    linEval φ (add r₁ r₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A)
          (Matrix.of fun _ j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = r₁.linearizeSize then 1 else 0) 0
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks
              (Matrix.reindex finSumFinEquiv finSumFinEquiv
                (Matrix.fromBlocks (linEval φ r₁) 0 0 (linEval φ r₂)))
              (Matrix.of fun i _ ↦
                if (i : ℕ) = r₁.linearizeSize - 1 ∨
                    (i : ℕ) = r₁.linearizeSize + (r₂.linearizeSize - 1)
                  then 1 else 0)
              0 (1 : Matrix (Fin 1) (Fin 1) A)))) := by
  ext i j
  simp only [linEval, linearizeFormulaMat, Matrix.map_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  obtain ⟨i₁⟩ | ⟨i₁⟩ := finSumFinEquiv.symm i <;>
    obtain ⟨j₁⟩ | ⟨j₁⟩ := finSumFinEquiv.symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
  · rw [NoncommPolyFormula.eval_def]; fin_cases i₁; fin_cases j₁; simp
  · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
  · rw [NoncommPolyFormula.eval_def]; simp
  · simp only [Matrix.submatrix_apply]
    obtain ⟨i₂⟩ | ⟨i₂⟩ := finSumFinEquiv.symm i₁ <;>
      obtain ⟨j₂⟩ | ⟨j₂⟩ := finSumFinEquiv.symm j₁ <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
    · simp only [Matrix.submatrix_apply]
      obtain ⟨i₃⟩ | ⟨i₃⟩ := finSumFinEquiv.symm i₂ <;>
        obtain ⟨j₃⟩ | ⟨j₃⟩ := finSumFinEquiv.symm j₂ <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply]
      · rfl
      · rw [NoncommPolyFormula.eval_def]; simp
      · rw [NoncommPolyFormula.eval_def]; simp
      · rfl
    · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
    · rw [NoncommPolyFormula.eval_def]; simp
    · rw [NoncommPolyFormula.eval_def]; fin_cases i₂; fin_cases j₂; simp

private lemma add_block_col_entries {A : Type*} [Ring A] {s₁ s₂ : ℕ}
    (hs₁ : 2 ≤ s₁) (hs₂ : 2 ≤ s₂) (U₁ : Matrix (Fin s₁) (Fin s₁) A)
    (U₂ : Matrix (Fin s₂) (Fin s₂) A) {M₁ M₂ : A}
    (hM₁ : U₁ ⟨0, by omega⟩ ⟨s₁ - 1, by omega⟩ = M₁)
    (hM₂ : U₂ ⟨0, by omega⟩ ⟨s₂ - 1, by omega⟩ = M₂) :
    let U₁₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U₁ 0 0 U₂)
    let col : Matrix (Fin (s₁ + s₂)) (Fin 1) A := Matrix.of fun i _ ↦
      if (i : ℕ) = s₁ - 1 ∨ (i : ℕ) = s₁ + (s₂ - 1) then 1 else 0
    (U₁₂ * col) ⟨0, by omega⟩ (0 : Fin 1) = M₁ ∧
      (U₁₂ * col) ⟨s₁, by omega⟩ (0 : Fin 1) = M₂ := by
  intro U₁₂ col
  have hk_pair : ∀ (x k : Fin (s₁ + s₂)), k ≠ ⟨s₁ - 1, by omega⟩ →
      k ≠ ⟨s₁ + (s₂ - 1), by omega⟩ → U₁₂ x k * col k (0 : Fin 1) = 0 := fun x k hk1 hk2 ↦ by
    simp [col, show (k : ℕ) ≠ s₁ - 1 from fun h ↦ hk1 (Fin.ext h),
      show (k : ℕ) ≠ s₁ + (s₂ - 1) from fun h ↦ hk2 (Fin.ext h)]
  have hk_ne : (⟨s₁ - 1, by omega⟩ : Fin (s₁ + s₂)) ≠ ⟨s₁ + (s₂ - 1), by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
  have hk1_eq : (⟨s₁ - 1, by omega⟩ : Fin (s₁ + s₂)) =
      finSumFinEquiv (Sum.inl (⟨s₁ - 1, by omega⟩ : Fin s₁)) := by ext; simp
  have hk2_eq : (⟨s₁ + (s₂ - 1), by omega⟩ : Fin (s₁ + s₂)) =
      finSumFinEquiv (Sum.inr (⟨s₂ - 1, by omega⟩ : Fin s₂)) := by ext; simp
  have hcol1 : col ⟨s₁ - 1, by omega⟩ (0 : Fin 1) = 1 := by simp [col]
  have hcol2 : col ⟨s₁ + (s₂ - 1), by omega⟩ (0 : Fin 1) = 1 := by simp [col]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_add ⟨s₁ - 1, by omega⟩ ⟨s₁ + (s₂ - 1), by omega⟩ hk_ne
      (fun k _ ⟨h1, h2⟩ ↦ hk_pair _ k h1 h2)
      (fun habs ↦ absurd (Finset.mem_univ _) habs) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    have hi0 : (⟨0, by omega⟩ : Fin (s₁ + s₂)) =
        finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin s₁)) := by ext; simp
    rw [hcol1, hcol2, mul_one, mul_one]
    simp only [U₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, hi0, hk1_eq, hk2_eq,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, add_zero, hM₁]
  · rw [Matrix.mul_apply, Finset.sum_eq_add ⟨s₁ - 1, by omega⟩ ⟨s₁ + (s₂ - 1), by omega⟩ hk_ne
      (fun k _ ⟨h1, h2⟩ ↦ hk_pair _ k h1 h2)
      (fun habs ↦ absurd (Finset.mem_univ _) habs) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    have his1 : (⟨s₁, by omega⟩ : Fin (s₁ + s₂)) =
        finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin s₂)) := by ext; simp
    rw [hcol1, hcol2, mul_one, mul_one]
    simp only [U₁₂, Matrix.reindex_apply, Matrix.submatrix_apply, his1, hk1_eq, hk2_eq,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_add, hM₂]

private lemma evalAlg_linearize_add_step {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r₁ r₂ : NoncommRatExpr R X) {M₁ M₂ : A}
    (hu₁ : IsUnit (linEval φ r₁))
    (hinv₁ : Ring.inverse (linEval φ r₁)
      ⟨0, by have := r₁.two_le_linearizeSize; omega⟩
      ⟨r₁.linearizeSize - 1, by have := r₁.two_le_linearizeSize; omega⟩ = M₁)
    (hu₂ : IsUnit (linEval φ r₂))
    (hinv₂ : Ring.inverse (linEval φ r₂)
      ⟨0, by have := r₂.two_le_linearizeSize; omega⟩
      ⟨r₂.linearizeSize - 1, by have := r₂.two_le_linearizeSize; omega⟩ = M₂) :
    IsUnit (linEval φ (add r₁ r₂)) ∧
      Ring.inverse (linEval φ (add r₁ r₂))
        ⟨0, by have := (add r₁ r₂).two_le_linearizeSize; omega⟩
        ⟨(add r₁ r₂).linearizeSize - 1,
          by have := (add r₁ r₂).two_le_linearizeSize; omega⟩ = M₁ + M₂ := by
  have hs₁ : 2 ≤ r₁.linearizeSize := r₁.two_le_linearizeSize
  have hs₂ : 2 ≤ r₂.linearizeSize := r₂.two_le_linearizeSize
  obtain ⟨u₁, hu₁_eq⟩ := hu₁; obtain ⟨u₂, hu₂_eq⟩ := hu₂
  let U₁ : Matrix (Fin r₁.linearizeSize) (Fin r₁.linearizeSize) A := ↑u₁⁻¹
  let U₂ : Matrix (Fin r₂.linearizeSize) (Fin r₂.linearizeSize) A := ↑u₂⁻¹
  have hM₁ : U₁ ⟨0, by omega⟩ ⟨r₁.linearizeSize - 1, by omega⟩ = M₁ := by
    rw [← hinv₁, ← hu₁_eq, Ring.inverse_unit]
  have hM₂ : U₂ ⟨0, by omega⟩ ⟨r₂.linearizeSize - 1, by omega⟩ = M₂ := by
    rw [← hinv₂, ← hu₂_eq, Ring.inverse_unit]
  let L₁₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (u₁ : Matrix (Fin r₁.linearizeSize) (Fin r₁.linearizeSize) A) 0 0
      (u₂ : Matrix (Fin r₂.linearizeSize) (Fin r₂.linearizeSize) A))
  let U₁₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks U₁ 0 0 U₂)
  have h₁₂_inv : L₁₂ * U₁₂ = 1 ∧ U₁₂ * L₁₂ = 1 := by
    obtain ⟨h1, h2⟩ := upperBlock_mul_inv (0 : Matrix (Fin r₁.linearizeSize)
      (Fin r₂.linearizeSize) A) u₁.mul_inv u₁.inv_mul u₂.mul_inv u₂.inv_mul
    simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero] at h1 h2
    exact ⟨by
        simp only [L₁₂, U₁₂, U₁, U₂, Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, h1, Matrix.submatrix_one_equiv],
      by
        simp only [L₁₂, U₁₂, U₁, U₂, Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, h2, Matrix.submatrix_one_equiv]⟩
  let col : Matrix (Fin (r₁.linearizeSize + r₂.linearizeSize)) (Fin 1) A := Matrix.of fun i _ ↦
    if (i : ℕ) = r₁.linearizeSize - 1 ∨ (i : ℕ) = r₁.linearizeSize + (r₂.linearizeSize - 1)
      then 1 else 0
  let Lr := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks L₁₂ col 0 (1 : Matrix (Fin 1) (Fin 1) A))
  let Ur := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks U₁₂ (-(U₁₂ * col * (1 : Matrix (Fin 1) (Fin 1) A))) 0
      (1 : Matrix (Fin 1) (Fin 1) A))
  have hr_inv : Lr * Ur = 1 ∧ Ur * Lr = 1 := by
    obtain ⟨h1, h2⟩ := upperBlock_mul_inv col h₁₂_inv.1 h₁₂_inv.2
      (mul_one (1 : Matrix (Fin 1) (Fin 1) A)) (mul_one 1)
    exact ⟨by
        simp only [Lr, Ur, Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, h1, Matrix.submatrix_one_equiv],
      by
        simp only [Lr, Ur, Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, h2, Matrix.submatrix_one_equiv]⟩
  let row : Matrix (Fin 1) (Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)) A :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = r₁.linearizeSize then 1 else 0
  let La := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) A) row 0 Lr)
  have hmat : linEval φ (add r₁ r₂) = La := by
    dsimp only [La, Lr, L₁₂, row, col]; rw [hu₁_eq, hu₂_eq]; exact map_add_linearize φ r₁ r₂
  obtain ⟨ha1, ha2⟩ := upperBlock_mul_inv row (mul_one (1 : Matrix (Fin 1) (Fin 1) A))
    (mul_one 1) hr_inv.1 hr_inv.2
  obtain ⟨hu_a, hinv_a⟩ := reindex_isUnit_and_inv finSumFinEquiv ha1 ha2
  refine ⟨hmat ▸ hu_a, ?_⟩
  change Ring.inverse (linEval φ (add r₁ r₂))
    ⟨0, by dsimp only [linearizeSize]; omega⟩
    ⟨1 + ((r₁.linearizeSize + r₂.linearizeSize) + 1) - 1,
      by dsimp only [linearizeSize]; omega⟩ = M₁ + M₂
  rw [hmat, hinv_a,
    ← finSumFinEquiv_zero (m := 1) (n := (r₁.linearizeSize + r₂.linearizeSize) + 1) le_rfl,
    ← finSumFinEquiv_last (m := 1) (n := (r₁.linearizeSize + r₂.linearizeSize) + 1) (by omega),
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  dsimp only [Matrix.fromBlocks_apply₁₂]
  rw [Matrix.one_mul, Matrix.neg_apply, Matrix.mul_apply]
  have hj_pair : ∀ (z : Fin 1) (j : Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)),
      j ≠ ⟨0, by omega⟩ → j ≠ ⟨r₁.linearizeSize, by omega⟩ →
      row z j *
        Ur j ⟨(r₁.linearizeSize + r₂.linearizeSize) + 1 - 1, by omega⟩ = 0 :=
    fun z j hj0 hjs ↦ by
      have h1 : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h2 : (j : ℕ) ≠ r₁.linearizeSize := fun h ↦ hjs (Fin.ext h)
      dsimp only [row, Matrix.of_apply]; simp [h1, h2]
  have h0_ne_s1 : (⟨0, by omega⟩ : Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)) ≠
      ⟨r₁.linearizeSize, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega
  rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨r₁.linearizeSize, by omega⟩ h0_ne_s1
    (fun j _ ⟨h1, h2⟩ ↦ hj_pair _ j h1 h2)
    (fun habs ↦ absurd (Finset.mem_univ _) habs) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  have hlast_r : (⟨(r₁.linearizeSize + r₂.linearizeSize) + 1 - 1, by omega⟩ :
      Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)) =
      finSumFinEquiv (Sum.inr (0 : Fin 1)) := by ext; simp
  have h0_r : (⟨0, by omega⟩ : Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)) =
      finSumFinEquiv (Sum.inl (⟨0, by omega⟩ :
        Fin (r₁.linearizeSize + r₂.linearizeSize))) := by ext; simp
  have hs1_r : (⟨r₁.linearizeSize, by omega⟩ :
      Fin ((r₁.linearizeSize + r₂.linearizeSize) + 1)) =
      finSumFinEquiv (Sum.inl (⟨r₁.linearizeSize, by omega⟩ :
        Fin (r₁.linearizeSize + r₂.linearizeSize))) := by ext; simp
  have hrow0 : ∀ z : Fin 1, row z ⟨0, by omega⟩ = 1 :=
    fun _ ↦ by dsimp only [row, Matrix.of_apply]; simp
  have hrows1 : ∀ z : Fin 1, row z ⟨r₁.linearizeSize, by omega⟩ = 1 :=
    fun _ ↦ by dsimp only [row, Matrix.of_apply]; simp
  rw [hrow0, hrows1, one_mul, one_mul, hlast_r, h0_r, hs1_r]
  dsimp only [Ur]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₂, Matrix.mul_one, Matrix.neg_apply, neg_add_rev, neg_neg]
  obtain ⟨hc1, hc2⟩ := add_block_col_entries hs₁ hs₂ U₁ U₂ hM₁ hM₂
  rw [hc1, hc2, add_comm]

private lemma evalAlg_linearize_inv_step {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r : NoncommRatExpr R X) {M : A}
    (ih : ∀ {M₀ : A}, evalAlg φ r = some M₀ →
      IsUnit (linEval φ r) ∧
        Ring.inverse (linEval φ r)
          ⟨0, by have := r.two_le_linearizeSize; omega⟩
          ⟨r.linearizeSize - 1, by have := r.two_le_linearizeSize; omega⟩ = M₀)
    (hM : evalAlg φ (inv r) = some M) :
    IsUnit (linEval φ (inv r)) ∧
      Ring.inverse (linEval φ (inv r))
        ⟨0, by have := (inv r).two_le_linearizeSize; omega⟩
        ⟨(inv r).linearizeSize - 1,
          by have := (inv r).two_le_linearizeSize; omega⟩ = M := by
  rw [evalAlg] at hM
  cases hr_ev : evalAlg φ r with
  | none => rw [hr_ev] at hM; simp at hM
  | some M₀ =>
    rw [hr_ev] at hM; dsimp only [Option.bind] at hM
    by_cases huM₀ : IsUnit M₀
    · rw [ite_eq_left huM₀, Option.some.injEq] at hM; subst hM
      obtain ⟨huL, hinvL⟩ := ih hr_ev
      have hs : 2 ≤ r.linearizeSize := r.two_le_linearizeSize
      obtain ⟨hschur_iff, hschur_inv⟩ := schurGadget_spec hs huL
      have huM₀' : IsUnit (Ring.inverse (linEval φ r)
          ⟨0, by omega⟩ ⟨r.linearizeSize - 1, by omega⟩) := by rwa [hinvL]
      have huK₀ := hschur_iff.mpr huM₀'
      obtain ⟨uK₀, huK₀_eq⟩ := huK₀
      have hK₀_entry : (↑uK₀⁻¹ : Matrix (Fin r.linearizeSize ⊕ Fin 1)
          (Fin r.linearizeSize ⊕ Fin 1) A) (Sum.inr 0) (Sum.inr 0) = Ring.inverse M₀ := by
        have h := hschur_inv huM₀'; rw [hinvL, ← huK₀_eq, Ring.inverse_unit] at h; exact h
      obtain ⟨huK, hinvK⟩ := reindex_isUnit_and_inv finSumFinEquiv uK₀.mul_inv uK₀.inv_mul
      obtain ⟨uK, huK_eq⟩ := huK
      have hUK_eq : (↑uK⁻¹ : Matrix (Fin (r.linearizeSize + 1))
          (Fin (r.linearizeSize + 1)) A) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv (↑uK₀⁻¹ : Matrix _ _ A) := by
        rw [← Ring.inverse_unit uK, huK_eq, hinvK]
      let topRow : Matrix (Fin 1) (Fin (r.linearizeSize + 1)) A :=
        Matrix.of fun _ j ↦ if (j : ℕ) = r.linearizeSize then -1 else 0
      obtain ⟨hb1, hb2⟩ := upperBlock_mul_inv topRow (mul_one (1 : Matrix (Fin 1) (Fin 1) A))
        (mul_one 1) uK.mul_inv uK.inv_mul
      obtain ⟨hu_i, hinv_i⟩ := reindex_isUnit_and_inv finSumFinEquiv hb1 hb2
      have hmat := map_inv_linearize φ r
      rw [← huK₀_eq, ← huK_eq] at hmat
      refine ⟨hmat ▸ hu_i, ?_⟩
      change Ring.inverse (linEval φ (inv r))
        ⟨0, by dsimp only [linearizeSize]; omega⟩
        ⟨1 + (r.linearizeSize + 1) - 1, by dsimp only [linearizeSize]; omega⟩ = Ring.inverse M₀
      rw [hmat, hinv_i, ← finSumFinEquiv_zero (m := 1) (n := r.linearizeSize + 1) le_rfl,
        ← finSumFinEquiv_last (m := 1) (n := r.linearizeSize + 1) (by omega),
        Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      dsimp only [Matrix.fromBlocks_apply₁₂]
      rw [Matrix.one_mul, Matrix.neg_apply, Matrix.mul_apply,
        Finset.sum_eq_single ⟨(r.linearizeSize + 1) - 1, by omega⟩]
      · have hs_eq : (⟨(r.linearizeSize + 1) - 1, by omega⟩ : Fin (r.linearizeSize + 1)) =
            finSumFinEquiv (Sum.inr (0 : Fin 1)) := by ext; simp
        have htop : ∀ z : Fin 1, topRow z ⟨(r.linearizeSize + 1) - 1, by omega⟩ = -1 :=
          fun _ ↦ by dsimp only [topRow, Matrix.of_apply]; simp
        rw [htop, hUK_eq, hs_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, hK₀_entry]; simp
      · intro j _ hj
        have hne : (j : ℕ) ≠ r.linearizeSize := fun h ↦ hj (Fin.ext (by simp [h]))
        dsimp only [topRow, Matrix.of_apply]; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [ite_eq_right huM₀] at hM; cases hM

private lemma evalAlg_linearize_forward {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r : NoncommRatExpr R X) {M : A} (hM : evalAlg φ r = some M) :
    IsUnit (linEval φ r) ∧
      Ring.inverse (linEval φ r)
        ⟨0, by have := r.two_le_linearizeSize; omega⟩
        ⟨r.linearizeSize - 1, by have := r.two_le_linearizeSize; omega⟩ = M := by
  induction r generalizing M with
  | const c =>
    rw [evalAlg, Option.some.injEq] at hM; subst hM
    have hmat : linEval φ (const c) = Matrix.of fun i j : Fin 2 ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
        else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -algebraMap R A c
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0 := by
      ext i j; simp only [linEval, linearizeFormulaMat, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp [NoncommPolyFormula.eval_def]
    simpa [hmat] using upper2_spec (algebraMap R A c)
  | var x =>
    rw [evalAlg, Option.some.injEq] at hM; subst hM
    have hmat : linEval φ (var x) = Matrix.of fun i j : Fin 2 ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
        else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -φ (FreeAlgebra.ι R x)
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0 := by
      ext i j; simp only [linEval, linearizeFormulaMat, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp [NoncommPolyFormula.eval_def]
    simpa [hmat] using upper2_spec (φ (FreeAlgebra.ι R x))
  | neg r ih =>
    rw [evalAlg, Option.map_eq_some_iff] at hM; obtain ⟨M₀, hM₀, rfl⟩ := hM
    obtain ⟨hu₀, hinv₀⟩ := ih hM₀
    have hs : 2 ≤ r.linearizeSize := r.two_le_linearizeSize
    obtain ⟨u, hu⟩ := hu₀
    let U : Matrix (Fin r.linearizeSize) (Fin r.linearizeSize) A := ↑u⁻¹
    have hU_eq : M₀ = U ⟨0, by omega⟩ ⟨r.linearizeSize - 1, by omega⟩ := by
      rw [← hinv₀, ← hu, Ring.inverse_unit]
    let D : Matrix (Fin r.linearizeSize) (Fin r.linearizeSize) A :=
      Matrix.diagonal fun i ↦ if (i : ℕ) = r.linearizeSize - 1 then -1 else 1
    have hDD : D * D = 1 := by
      ext i j; simp only [D, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; by_cases hlast : (i : ℕ) = r.linearizeSize - 1 <;> simp [hlast]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hmat : linEval φ (neg r) =
        D * (u : Matrix (Fin r.linearizeSize) (Fin r.linearizeSize) A) := by
      dsimp only [linEval] at hu ⊢; rw [hu]; ext i j
      simp only [D, Matrix.diagonal_mul, linearizeFormulaMat, Matrix.map_apply, Matrix.of_apply]
      by_cases hi : (i : ℕ) = r.linearizeSize - 1
      · simp only [hi, ↓reduceIte]; rw [NoncommPolyFormula.eval_def, map_neg, neg_one_mul]
      · simp [hi]
    have h1 : (D * (u : Matrix _ _ A)) * (U * D) = 1 := by
      calc D * u * (U * D) = D * (u * U) * D := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [u.mul_inv, Matrix.mul_one, hDD]
    have h2 : (U * D) * (D * (u : Matrix _ _ A)) = 1 := by
      calc U * D * (D * u) = U * (D * D) * u := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, u.inv_mul]
    obtain ⟨hu_neg, hinv_neg⟩ := isUnit_and_ringInverse_eq h1 h2
    refine ⟨hmat ▸ hu_neg, ?_⟩
    change Ring.inverse (linEval φ (neg r))
      ⟨0, by dsimp only [linearizeSize]; omega⟩
      ⟨r.linearizeSize - 1, by dsimp only [linearizeSize]; omega⟩ = -M₀
    rw [hmat, hinv_neg, Matrix.mul_diagonal]; simp [hU_eq]
  | mul r₁ r₂ ih1 ih2 =>
    rw [evalAlg] at hM
    cases h1_ev : evalAlg φ r₁ <;> cases h2_ev : evalAlg φ r₂ <;>
      rw [h1_ev, h2_ev] at hM <;> simp only [Option.some.injEq, reduceCtorEq] at hM
    subst hM; rename_i M₁ M₂
    obtain ⟨hu₁, hinv₁⟩ := ih1 h1_ev; obtain ⟨hu₂, hinv₂⟩ := ih2 h2_ev
    have hs₁ : 2 ≤ r₁.linearizeSize := r₁.two_le_linearizeSize
    have hs₂ : 2 ≤ r₂.linearizeSize := r₂.two_le_linearizeSize
    obtain ⟨u₁, hu₁_eq⟩ := hu₁; obtain ⟨u₂, hu₂_eq⟩ := hu₂
    set U₁ : Matrix (Fin r₁.linearizeSize) (Fin r₁.linearizeSize) A := ↑u₁⁻¹
    set U₂ : Matrix (Fin r₂.linearizeSize) (Fin r₂.linearizeSize) A := ↑u₂⁻¹
    have hM₁ : U₁ ⟨0, by omega⟩ ⟨r₁.linearizeSize - 1, by omega⟩ = M₁ := by
      rw [← hinv₁, ← hu₁_eq, Ring.inverse_unit]
    have hM₂ : U₂ ⟨0, by omega⟩ ⟨r₂.linearizeSize - 1, by omega⟩ = M₂ := by
      rw [← hinv₂, ← hu₂_eq, Ring.inverse_unit]
    let B : Matrix (Fin r₁.linearizeSize) (Fin r₂.linearizeSize) A :=
      Matrix.of fun i j ↦ if (i : ℕ) = r₁.linearizeSize - 1 ∧ (j : ℕ) = 0 then -1 else 0
    have hmat : linEval φ (mul r₁ r₂) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (u₁ : Matrix (Fin r₁.linearizeSize) (Fin r₁.linearizeSize) A) B 0
            (u₂ : Matrix (Fin r₂.linearizeSize) (Fin r₂.linearizeSize) A)) := by
      rw [hu₁_eq, hu₂_eq]; ext i j
      simp only [linEval, linearizeFormulaMat, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, B]
      obtain ⟨i'⟩ | ⟨i'⟩ := finSumFinEquiv.symm i <;>
        obtain ⟨j'⟩ | ⟨j'⟩ := finSumFinEquiv.symm j <;>
        dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply]
      · rfl
      · split_ifs <;> rw [NoncommPolyFormula.eval_def] <;> simp
      · rw [NoncommPolyFormula.eval_def]; simp
      · rfl
    obtain ⟨hm1, hm2⟩ := upperBlock_mul_inv B u₁.mul_inv u₁.inv_mul u₂.mul_inv u₂.inv_mul
    obtain ⟨hu_m, hinv_m⟩ := reindex_isUnit_and_inv finSumFinEquiv hm1 hm2
    refine ⟨hmat ▸ hu_m, ?_⟩
    change Ring.inverse (linEval φ (mul r₁ r₂))
      ⟨0, by dsimp only [linearizeSize]; omega⟩
      ⟨r₁.linearizeSize + r₂.linearizeSize - 1, by dsimp only [linearizeSize]; omega⟩ = M₁ * M₂
    rw [hmat, hinv_m,
      ← finSumFinEquiv_zero (m := r₁.linearizeSize) (n := r₂.linearizeSize) (by omega),
      ← finSumFinEquiv_last (m := r₁.linearizeSize) (n := r₂.linearizeSize) (by omega),
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only [Matrix.fromBlocks_apply₁₂]
    simp only [Matrix.neg_apply, Matrix.mul_apply, B, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [Finset.sum_eq_single ⟨r₁.linearizeSize - 1, by omega⟩]
      · dsimp only [U₁, U₂] at hM₁ hM₂; simp [hM₁, hM₂]
      · intro i _ hi; simp [show (i : ℕ) ≠ r₁.linearizeSize - 1 from fun h ↦ hi (Fin.ext h)]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | add r₁ r₂ ih1 ih2 =>
    rw [evalAlg] at hM
    cases h1_ev : evalAlg φ r₁ <;> cases h2_ev : evalAlg φ r₂ <;>
      rw [h1_ev, h2_ev] at hM <;> simp only [Option.some.injEq, reduceCtorEq] at hM
    subst hM; rename_i M₁ M₂
    obtain ⟨hu₁, hinv₁⟩ := ih1 h1_ev; obtain ⟨hu₂, hinv₂⟩ := ih2 h2_ev
    exact evalAlg_linearize_add_step φ r₁ r₂ hu₁ hinv₁ hu₂ hinv₂
  | inv r ih =>
    exact evalAlg_linearize_inv_step φ r ih hM

private lemma evalAlg_inv_isSome_iff {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) {r : NoncommRatExpr R X} (hr : (evalAlg φ r).isSome) :
    (evalAlg φ (inv r)).isSome ↔ IsUnit (linEval φ (inv r)) := by
  obtain ⟨M₀, hM₀⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨huL, hinvL⟩ := evalAlg_linearize_forward φ r hM₀
  have hschur := (schurGadget_spec r.two_le_linearizeSize huL).1
  rw [map_inv_linearize φ r, isUnit_reindex_iff, isUnit_borderTopOne_iff,
    isUnit_reindex_iff, hschur, hinvL, evalAlg, hM₀]
  dsimp only [Option.bind]
  by_cases hu : IsUnit M₀ <;> simp [hu]

private lemma evalAlg_isSome_of_subexpr {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) {r u : NoncommRatExpr R X}
    (hr : (evalAlg φ r).isSome) (hu : u ∈ r.subexprs) : (evalAlg φ u).isSome := by
  induction r with
  | const c => simp only [subexprs, List.mem_singleton] at hu; subst hu; exact hr
  | var x => simp only [subexprs, List.mem_singleton] at hu; subst hu; exact hr
  | neg s ih =>
    simp only [subexprs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hr
    · rw [evalAlg, Option.isSome_map] at hr; exact ih hr hu
  | add s₁ s₂ ih1 ih2 =>
    simp only [subexprs, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hu | hu
    · exact hr
    · rw [evalAlg] at hr
      cases hs₁ : evalAlg φ s₁ with
      | none => rw [hs₁] at hr; cases hr
      | some _ => exact ih1 (by simp [hs₁]) hu
    · rw [evalAlg] at hr
      cases hs₁ : evalAlg φ s₁ <;> cases hs₂ : evalAlg φ s₂
      · rw [hs₁, hs₂] at hr; cases hr
      · rw [hs₁, hs₂] at hr; cases hr
      · rw [hs₁, hs₂] at hr; cases hr
      · exact ih2 (by simp [hs₂]) hu
  | mul s₁ s₂ ih1 ih2 =>
    simp only [subexprs, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hu | hu
    · exact hr
    · rw [evalAlg] at hr
      cases hs₁ : evalAlg φ s₁ with
      | none => rw [hs₁] at hr; cases hr
      | some _ => exact ih1 (by simp [hs₁]) hu
    · rw [evalAlg] at hr
      cases hs₁ : evalAlg φ s₁ <;> cases hs₂ : evalAlg φ s₂
      · rw [hs₁, hs₂] at hr; cases hr
      · rw [hs₁, hs₂] at hr; cases hr
      · rw [hs₁, hs₂] at hr; cases hr
      · exact ih2 (by simp [hs₂]) hu
  | inv s ih =>
    simp only [subexprs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hr
    · rw [evalAlg] at hr; cases hs : evalAlg φ s with
      | none => rw [hs] at hr; simp at hr
      | some M => exact ih (by simp [hs]) hu

private lemma evalAlg_isSome_iff_forall_subexprs {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (φ : FreeAlgebra R X →ₐ[R] A) (r : NoncommRatExpr R X) :
    (evalAlg φ r).isSome ↔ ∀ u ∈ r.subexprs, IsUnit (linEval φ u) := by
  refine ⟨fun hr u hu ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp (evalAlg_isSome_of_subexpr φ hr hu)
    exact (evalAlg_linearize_forward φ u hM).1
  · induction r with
    | const _ => rfl
    | var _ => rfl
    | neg s ih =>
      rw [evalAlg, Option.isSome_map]
      exact ih fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)
    | add s₁ s₂ ih1 ih2 =>
      have h1 := ih1 fun u hu ↦ hall u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
      have h2 := ih2 fun u hu ↦ hall u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))
      obtain ⟨M₁, hM₁⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨M₂, hM₂⟩ := Option.isSome_iff_exists.mp h2
      simp [evalAlg, hM₁, hM₂]
    | mul s₁ s₂ ih1 ih2 =>
      have h1 := ih1 fun u hu ↦ hall u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))
      have h2 := ih2 fun u hu ↦ hall u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))
      obtain ⟨M₁, hM₁⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨M₂, hM₂⟩ := Option.isSome_iff_exists.mp h2
      simp [evalAlg, hM₁, hM₂]
    | inv s ih =>
      have hs := ih fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)
      exact (evalAlg_inv_isSome_iff φ hs).mpr (hall (inv s) (self_mem_subexprs _))

private lemma evalAlg_eq_evalMatrix {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    evalAlg (FreeAlgebra.lift F B) r = r.evalMatrix K B := by
  induction r with
  | const c =>
    rw [evalAlg, evalMatrix_def, Option.some.injEq]
    ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij]
  | var x => simp [evalAlg]
  | neg r ih => simp [evalAlg, ih]
  | add r₁ r₂ ih1 ih2 =>
    rw [evalAlg, evalMatrix_def]; dsimp only; rw [ih1, ih2]
    cases r₁.evalMatrix K B <;> cases r₂.evalMatrix K B <;> rfl
  | mul r₁ r₂ ih1 ih2 =>
    rw [evalAlg, evalMatrix_def]; dsimp only; rw [ih1, ih2]
    cases r₁.evalMatrix K B <;> cases r₂.evalMatrix K B <;> rfl
  | inv r ih =>
    rw [evalAlg, evalMatrix_def]; dsimp only; rw [ih]
    cases r.evalMatrix K B with
    | none => rfl
    | some M =>
      dsimp only [Option.bind]
      by_cases hu : IsUnit M.det
      · have huM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hu
        rw [ite_eq_left huM, ite_eq_left hu, Option.some.injEq]
        obtain ⟨u, rfl⟩ := huM
        rw [Ring.inverse_unit]
        exact Matrix.inv_eq_right_inv u.mul_inv |>.symm
      · have huM : ¬ IsUnit M := fun h ↦ hu ((Matrix.isUnit_iff_isUnit_det M).mp h)
        rw [ite_eq_right huM, ite_eq_right hu]

private lemma evalAlg_freeSkewField_spec {F X : Type*} [Field F] [CharZero F]
    (r : NoncommRatExpr F X) :
    ((evalAlg (FreeAlgebra.toFreeSkewField (F := F) (X := X)) r).isSome ↔ r.IsNonDegenerate) ∧
    (∀ hr : r.IsNonDegenerate,
      evalAlg (FreeAlgebra.toFreeSkewField (F := F) (X := X)) r =
        some (toFreeSkewField ⟨r, hr⟩)) := by
  let φ : FreeAlgebra F X →ₐ[F] FreeSkewField F X := FreeAlgebra.toFreeSkewField
  induction r with
  | const c =>
    refine ⟨by simp [evalAlg, isNonDegenerate_const], fun _ ↦ ?_⟩
    rw [evalAlg, Option.some.injEq, toFreeSkewField_const]
  | var x =>
    refine ⟨by simp [evalAlg, isNonDegenerate_var], fun _ ↦ ?_⟩
    rw [evalAlg, FreeAlgebra.toFreeSkewField_ι, FreeSkewField.var_def, Option.some.injEq]
  | neg s ih =>
    obtain ⟨hiff, hev⟩ := ih
    have hnd_iff : (neg s).IsNonDegenerate ↔ s.IsNonDegenerate := by
      refine ⟨fun h ↦ ?_, IsNonDegenerate.neg⟩
      rw [isNonDegenerate_def] at h ⊢; rcases h with ⟨d, hd, B, hB⟩
      exact ⟨d, hd, B, by simpa [inDomain_def] using hB⟩
    refine ⟨by rw [evalAlg, Option.isSome_map, hiff, hnd_iff], fun hr ↦ ?_⟩
    have hs : s.IsNonDegenerate := hnd_iff.mp hr
    rw [evalAlg, hev hs, Option.map_some, Option.some.injEq, toFreeSkewField_neg hs hr]
  | add s₁ s₂ ih1 ih2 =>
    obtain ⟨hiff₁, hev₁⟩ := ih1; obtain ⟨hiff₂, hev₂⟩ := ih2
    have hnd_iff : (add s₁ s₂).IsNonDegenerate ↔ s₁.IsNonDegenerate ∧ s₂.IsNonDegenerate := by
      refine ⟨fun hnd ↦ ?_, fun ⟨h1, h2⟩ ↦ h1.add h2⟩
      rw [isNonDegenerate_def] at hnd; rcases hnd with ⟨d, hd, B, hB⟩
      rw [inDomain_def, evalMatrix_def] at hB; dsimp only at hB
      cases ha : s₁.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : s₂.evalMatrix (AlgebraicClosure F) B <;> rw [ha, hb] at hB <;>
        simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true] at hB
      exact ⟨(isNonDegenerate_def _).mpr ⟨d, hd, B, by simp [inDomain_def, ha]⟩,
        (isNonDegenerate_def _).mpr ⟨d, hd, B, by simp [inDomain_def, hb]⟩⟩
    refine ⟨?_, fun hr ↦ ?_⟩
    · rw [hnd_iff, ← hiff₁, ← hiff₂, evalAlg]
      cases evalAlg φ s₁ <;> cases evalAlg φ s₂ <;> simp
    · obtain ⟨hs₁, hs₂⟩ := hnd_iff.mp hr
      rw [evalAlg, hev₁ hs₁, hev₂ hs₂, Option.some.injEq, toFreeSkewField_add hs₁ hs₂ hr]
  | mul s₁ s₂ ih1 ih2 =>
    obtain ⟨hiff₁, hev₁⟩ := ih1; obtain ⟨hiff₂, hev₂⟩ := ih2
    have hnd_iff : (mul s₁ s₂).IsNonDegenerate ↔ s₁.IsNonDegenerate ∧ s₂.IsNonDegenerate := by
      refine ⟨fun hnd ↦ ?_, fun ⟨h1, h2⟩ ↦ h1.mul h2⟩
      rw [isNonDegenerate_def] at hnd; rcases hnd with ⟨d, hd, B, hB⟩
      rw [inDomain_def, evalMatrix_def] at hB; dsimp only at hB
      cases ha : s₁.evalMatrix (AlgebraicClosure F) B <;>
        cases hb : s₂.evalMatrix (AlgebraicClosure F) B <;> rw [ha, hb] at hB <;>
        simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true] at hB
      exact ⟨(isNonDegenerate_def _).mpr ⟨d, hd, B, by simp [inDomain_def, ha]⟩,
        (isNonDegenerate_def _).mpr ⟨d, hd, B, by simp [inDomain_def, hb]⟩⟩
    refine ⟨?_, fun hr ↦ ?_⟩
    · rw [hnd_iff, ← hiff₁, ← hiff₂, evalAlg]
      cases evalAlg φ s₁ <;> cases evalAlg φ s₂ <;> simp
    · obtain ⟨hs₁, hs₂⟩ := hnd_iff.mp hr
      rw [evalAlg, hev₁ hs₁, hev₂ hs₂, Option.some.injEq, toFreeSkewField_mul hs₁ hs₂ hr]
  | inv s ih =>
    obtain ⟨hiff, hev⟩ := ih
    have hnd_iff : (inv s).IsNonDegenerate ↔ s.IsNonDegenerate ∧ ¬ s.IsRatIdentity := by
      refine ⟨fun hnd ↦ ?_,
        fun ⟨_, hnot⟩ ↦ isNonDegenerate_inv_of_not_isRatIdentity hnot⟩
      rw [isNonDegenerate_def] at hnd; rcases hnd with ⟨d, hd, B, hB⟩
      rw [inDomain_def] at hB
      obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hB
      obtain ⟨M, hM, hu, _⟩ := (evalMatrix_inv_eq_some_iff _ _ _ _).mp hN
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      refine ⟨(isNonDegenerate_def _).mpr ⟨d, hd, B, by simp [inDomain_def, hM]⟩, fun hid ↦ ?_⟩
      rw [isRatIdentity_def] at hid
      exact not_isUnit_zero (by rwa [hid d hd B M hM, Matrix.det_zero] at hu)
    refine ⟨?_, fun hr ↦ ?_⟩
    · rw [hnd_iff]; constructor
      · intro hsome; rw [evalAlg] at hsome
        cases hs_ev : evalAlg φ s with
        | none => rw [hs_ev] at hsome; simp at hsome
        | some x =>
          have hs : s.IsNonDegenerate := hiff.mp (by rw [hs_ev]; rfl)
          have hx : x = toFreeSkewField ⟨s, hs⟩ := Option.some.inj (hs_ev.symm.trans (hev hs))
          rw [hs_ev] at hsome; dsimp only [Option.bind] at hsome
          by_cases hux : IsUnit x
          · exact ⟨hs, fun hid ↦ hux.ne_zero
              (hx.trans ((toFreeSkewField_eq_zero_iff_isRatIdentity ⟨s, hs⟩).mpr hid))⟩
          · rw [ite_eq_right hux] at hsome; cases hsome
      · rintro ⟨hs, hnot⟩
        have hne : toFreeSkewField ⟨s, hs⟩ ≠ 0 := fun h0 ↦
          hnot ((toFreeSkewField_eq_zero_iff_isRatIdentity ⟨s, hs⟩).mp h0)
        rw [evalAlg, hev hs]; dsimp only [Option.bind]
        rw [ite_eq_left (isUnit_iff_ne_zero.mpr hne)]; rfl
    · obtain ⟨hs, hnot⟩ := hnd_iff.mp hr
      have hne : toFreeSkewField ⟨s, hs⟩ ≠ 0 := fun h0 ↦
        hnot ((toFreeSkewField_eq_zero_iff_isRatIdentity ⟨s, hs⟩).mp h0)
      have hu : IsUnit (toFreeSkewField ⟨s, hs⟩) := isUnit_iff_ne_zero.mpr hne
      rw [evalAlg, hev hs]; dsimp only [Option.bind]
      rw [ite_eq_left hu, Option.some.injEq, Ring.inverse_eq_inv]
      exact toFreeSkewField_inv hs hnot hr

end LinearizeProofs

/-- Domain membership implies block-matrix invertibility of `NoncommRatExpr.linearize`. -/
theorem InDomain.isUnit_evalLinearBlock {F X : Type*} [Field F] {K : Type*} [Field K]
    [Algebra F K] {d : ℕ} {B : X → Matrix (Fin d) (Fin d) K} {r : NoncommRatExpr F X}
    (hdom : r.InDomain K B) : IsUnit (evalLinearBlock B (r.linearize).2.2) := by
  rw [inDomain_def, ← evalAlg_eq_evalMatrix] at hdom
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hdom
  exact (evalAlg_linearize_forward (FreeAlgebra.lift F B) r hM).1

/-- Matrix evaluation `r.evalMatrix K B = some M` is recovered as the `(0, s - 1)` block of
`Ring.inverse (evalLinearBlock B (r.linearize).2.2)`. -/
theorem evalMatrix_eq_ringInverse_evalLinearBlock {F X : Type*} [Field F] (K : Type*) [Field K]
    [Algebra F K] {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X)
    {M : Matrix (Fin d) (Fin d) K} (heval : r.evalMatrix K B = some M) :
    Ring.inverse (evalLinearBlock B (r.linearize).2.2)
      ⟨0, by have := (r.linearize).2.1; omega⟩
      ⟨(r.linearize).1 - 1, by have := (r.linearize).2.1; omega⟩ = M := by
  rw [← evalAlg_eq_evalMatrix] at heval
  exact (evalAlg_linearize_forward (FreeAlgebra.lift F B) r heval).2

/-- Single-step inversion domain criterion via `evalLinearBlock`. -/
theorem InDomain.inDomain_inv_iff_isUnit_evalLinearBlock {F X : Type*} [Field F] {K : Type*}
    [Field K] [Algebra F K] {d : ℕ} {B : X → Matrix (Fin d) (Fin d) K} {r : NoncommRatExpr F X}
    (hdom : r.InDomain K B) :
    (inv r).InDomain K B ↔ IsUnit (evalLinearBlock B ((inv r).linearize).2.2) := by
  rw [inDomain_def, ← evalAlg_eq_evalMatrix] at hdom ⊢
  exact evalAlg_inv_isSome_iff (FreeAlgebra.lift F B) hdom

/-- Exact subexpression characterization of `InDomain` via `evalLinearBlock`. -/
theorem inDomain_iff_forall_subexprs_isUnit_evalLinearBlock {F X : Type*} [Field F] (K : Type*)
    [Field K] [Algebra F K] {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    r.InDomain K B ↔ ∀ u ∈ r.subexprs, IsUnit (evalLinearBlock B (u.linearize).2.2) := by
  rw [inDomain_def, ← evalAlg_eq_evalMatrix]
  exact evalAlg_isSome_iff_forall_subexprs (FreeAlgebra.lift F B) r

/-- Every non-degenerate rational expression has an invertible linearization over
`FreeSkewField`. -/
theorem IsNonDegenerate.isUnit_map_linearize {F X : Type*} [Field F] [CharZero F]
    {r : NoncommRatExpr F X} (hr : r.IsNonDegenerate) :
    IsUnit (((r.linearize).2.2).map FreeAlgebra.toFreeSkewField) :=
  (evalAlg_linearize_forward FreeAlgebra.toFreeSkewField r
    ((evalAlg_freeSkewField_spec r).2 hr)).1

/-- The `FreeSkewField` image of any non-degenerate rational expression equals entry `(0, s - 1)`
of the inverse of its linearized matrix pencil. -/
theorem toFreeSkewField_eq_ringInverse_linearize {F X : Type*} [Field F] [CharZero F]
    (r : { r : NoncommRatExpr F X // r.IsNonDegenerate }) :
    toFreeSkewField r =
      Ring.inverse (((r.1.linearize).2.2).map FreeAlgebra.toFreeSkewField)
        ⟨0, by have := (r.1.linearize).2.1; omega⟩
        ⟨(r.1.linearize).1 - 1, by have := (r.1.linearize).2.1; omega⟩ :=
  ((evalAlg_linearize_forward FreeAlgebra.toFreeSkewField r.1
    ((evalAlg_freeSkewField_spec r.1).2 r.2)).2).symm

/-- Rational identity criterion via non-invertibility of `((inv r).linearize)` over
`FreeSkewField F X`. -/
theorem IsNonDegenerate.isRatIdentity_iff_not_isUnit_inv_linearize {F X : Type*} [Field F]
    [CharZero F] {r : NoncommRatExpr F X} (hr : r.IsNonDegenerate) :
    r.IsRatIdentity ↔ ¬ IsUnit ((((inv r).linearize).2.2).map FreeAlgebra.toFreeSkewField) := by
  have hsome : (evalAlg (FreeAlgebra.toFreeSkewField (F := F) (X := X)) r).isSome :=
    (evalAlg_freeSkewField_spec r).1.mpr hr
  change r.IsRatIdentity ↔ ¬ IsUnit (linEval FreeAlgebra.toFreeSkewField (inv r))
  rw [← evalAlg_inv_isSome_iff FreeAlgebra.toFreeSkewField hsome,
    (evalAlg_freeSkewField_spec (inv r)).1]
  refine ⟨fun hid hnd ↦ ?_, fun hnot ↦ ?_⟩
  · rw [isNonDegenerate_def] at hnd; rcases hnd with ⟨d, hd, B, hB⟩
    rw [inDomain_def] at hB; rw [isRatIdentity_def] at hid
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hB
    obtain ⟨M, hM, hu, _⟩ := (evalMatrix_inv_eq_some_iff _ _ _ _).mp hN
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    exact not_isUnit_zero (by rwa [hid d hd B M hM, Matrix.det_zero] at hu)
  · by_contra hni
    exact hnot (isNonDegenerate_inv_of_not_isRatIdentity hni)

/-- Exact subexpression characterization of `IsNonDegenerate` via `FreeSkewField` invertibility of
`NoncommRatExpr.linearize`. -/
theorem isNonDegenerate_iff_forall_subexprs_isUnit_map_linearize {F X : Type*} [Field F]
    [CharZero F] (r : NoncommRatExpr F X) :
    r.IsNonDegenerate ↔
      ∀ u ∈ r.subexprs, IsUnit (((u.linearize).2.2).map FreeAlgebra.toFreeSkewField) := by
  rw [← (evalAlg_freeSkewField_spec r).1]
  exact evalAlg_isSome_iff_forall_subexprs FreeAlgebra.toFreeSkewField r

end NoncommRatExpr

