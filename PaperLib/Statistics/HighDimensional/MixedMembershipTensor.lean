/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerConditioning
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Statistics.HighDimensional.SuccessiveProjection.Basic

import PaperLib.Analysis.Matrix.SparsityNorm
import PaperLib.Analysis.Matrix.SymmetricDavisKahan

/-!
# Mixed-Membership Tensor Models, Pure-Node Selectors, and Row-Stochastic Matrix Geometry

Simplex pure-node predicates (`Matrix.HasPureNodes`, `Matrix.IsPureNodeSelector`), algebraic and
$(2, \infty)$-norm contraction properties of rectangular row-stochastic matrices, and bundled
order-$d$ mixed-membership tensor models (`Matrix.MixedMembershipTensor`) inside `namespace Matrix`.

## Main declarations

* `Matrix.HasPureNodes`, `Matrix.hasPureNodes_def`, `Matrix.hasPureNodes_iff`,
  `Matrix.IsPureNodeSelector`, `Matrix.isPureNodeSelector_def`, `Matrix.isPureNodeSelector_iff`:
  pure-node existence and selector predicates for rectangular matrices over `ℝ`, with
  injectivity (`Matrix.IsPureNodeSelector.injective`), identity submatrix extraction
  (`Matrix.IsPureNodeSelector.submatrix_id_eq_one`, `Matrix.IsPureNodeSelector.submatrix_id_mul`),
  and full column rank (`Matrix.IsPureNodeSelector.rank_eq_card`,
  `Matrix.IsPureNodeSelector.card_le`).
* `Matrix.isStochasticMatrix_le_one`, `Matrix.isStochasticMatrix_maxRowEuclideanNorm_le_one`,
  `Matrix.isStochasticMatrix_maxRowEuclideanNorm_mul_le`, `Matrix.isStochasticMatrix_mul`,
  `Matrix.isStochasticMatrix_mul_permMatrix`,
  `Matrix.isStochasticMatrix_transpose_mul_self_posSemidef`: entrywise unit bounds,
  $(2, \infty)$-norm unit and contraction inequalities, multiplication and right permutation
  closure, and positive-semidefiniteness of Gram matrices for rectangular row-stochastic matrices.
* `Matrix.MixedMembershipTensor`, `Matrix.MixedMembershipTensor.eval`,
  `Matrix.MixedMembershipTensor.eval_def`, `Matrix.MixedMembershipTensor.modeUnfold_eval`,
  `Matrix.MixedMembershipTensor.HasAllPureNodes`,
  `Matrix.MixedMembershipTensor.hasAllPureNodes_def`,
  `Matrix.MixedMembershipTensor.hasAllPureNodes_iff`,
  `Matrix.MixedMembershipTensor.rank_pi_eq`: bundled order-$d$ mixed-membership tensor structure,
  multilinear evaluation, mode-$k$ unfolding factorization, all-mode pure-node condition, and
  mode-wise full column rank of membership matrices.
* `Matrix.mixedMembershipTensor_fin_three_witness`,
  `Matrix.not_hasPureNodes_interior_fin_three_witness`: explicit $3 \times 3 \times 3$
  rank-$(2,2,2)$ mixed-membership tensor witness and $3 \times 2$ interior row-stochastic matrix
  negative witness.
-/

public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Pure-Node Predicates and Selectors -/

section PureNodes

/-- A matrix `P : Matrix m r ℝ` has *pure nodes* if every column index `l : r` appears as a
standard basis row vector `Pi.single l 1` at some row `i : m`. -/
def HasPureNodes {m r : Type*} [DecidableEq r]
    (P : Matrix m r ℝ) : Prop :=
  ∀ l : r, ∃ i : m, P i = Pi.single l 1

/-- Definitional expansion of `Matrix.HasPureNodes`. -/
theorem hasPureNodes_def {m r : Type*} [DecidableEq r]
    (P : Matrix m r ℝ) :
    HasPureNodes P ↔ ∀ l : r, ∃ i : m, P i = Pi.single l 1 := Iff.rfl

/-- Simplification characterization of `Matrix.HasPureNodes`. -/
@[simp, grind =] theorem hasPureNodes_iff {m r : Type*} [DecidableEq r]
    {P : Matrix m r ℝ} :
    HasPureNodes P ↔ ∀ l : r, ∃ i : m, P i = Pi.single l 1 := Iff.rfl

/-- A map `idx : r → m` is a *pure-node selector* for `P : Matrix m r ℝ` if row `idx l` equals
the `l`-th standard basis vector `Pi.single l 1` for every `l : r`. -/
def IsPureNodeSelector {m r : Type*} [DecidableEq r]
    (P : Matrix m r ℝ) (idx : r → m) : Prop :=
  ∀ l : r, P (idx l) = Pi.single l 1

/-- Definitional expansion of `Matrix.IsPureNodeSelector`. -/
theorem isPureNodeSelector_def {m r : Type*} [DecidableEq r]
    (P : Matrix m r ℝ) (idx : r → m) :
    IsPureNodeSelector P idx ↔ ∀ l : r, P (idx l) = Pi.single l 1 := Iff.rfl

/-- Simplification characterization of `Matrix.IsPureNodeSelector`. -/
@[simp, grind =] theorem isPureNodeSelector_iff {m r : Type*} [DecidableEq r]
    {P : Matrix m r ℝ} {idx : r → m} :
    IsPureNodeSelector P idx ↔ ∀ l : r, P (idx l) = Pi.single l 1 := Iff.rfl

/-- Every matrix satisfying `Matrix.HasPureNodes` admits a pure-node selector `idx : r → m`. -/
theorem HasPureNodes.exists_selector {m r : Type*} [DecidableEq r]
    {P : Matrix m r ℝ} (hP : HasPureNodes P) :
    ∃ idx : r → m, IsPureNodeSelector P idx := by
  classical
  choose idx hidx using hP
  exact ⟨idx, hidx⟩

/-- Every pure-node selector `idx : r → m` is injective. -/
theorem IsPureNodeSelector.injective {m r : Type*} [DecidableEq r]
    {P : Matrix m r ℝ} {idx : r → m} (hidx : IsPureNodeSelector P idx) :
    Function.Injective idx := by
  intro l₁ l₂ heq
  have h1 : (Pi.single l₁ (1 : ℝ) : r → ℝ) l₁ = (Pi.single l₂ (1 : ℝ) : r → ℝ) l₁ := by
    rw [← hidx l₁, ← hidx l₂, heq]
  by_contra hne
  simp [hne] at h1

/-- Extracting the rows selected by `idx` yields the `r × r` identity matrix:
`P.submatrix idx id = 1`. -/
@[grind =] theorem IsPureNodeSelector.submatrix_id_eq_one {m r : Type*} [DecidableEq r]
    {P : Matrix m r ℝ} {idx : r → m} (hidx : IsPureNodeSelector P idx) :
    P.submatrix idx id = 1 := by
  ext l j
  rw [submatrix_apply, id_eq, show P (idx l) j = (Pi.single l (1 : ℝ) : r → ℝ) j from
    congrFun (hidx l) j, Pi.single_apply, Matrix.one_apply]
  by_cases h : l = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Selecting the pure-node rows of `P * M` recovers `M` identically:
`(P * M).submatrix idx id = M`. -/
@[grind =] theorem IsPureNodeSelector.submatrix_id_mul {m r n : Type*} [Fintype r]
    [DecidableEq r] {P : Matrix m r ℝ} {idx : r → m} (hidx : IsPureNodeSelector P idx)
    (M : Matrix r n ℝ) :
    (P * M).submatrix idx id = M := by
  ext l j
  rw [submatrix_apply, id_eq, Matrix.mul_apply]
  rw [Finset.sum_eq_single l
    (fun k _ hk ↦ by
      have h0 : P (idx l) k = 0 := by
        have hk' := congrFun (hidx l) k
        simpa [hk] using hk'
      rw [h0, zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  have h1 : P (idx l) l = 1 := by simpa using congrFun (hidx l) l
  rw [h1, one_mul]

/-- A matrix `P : Matrix m r ℝ` admitting a pure-node selector has full column rank
`Fintype.card r`. -/
theorem IsPureNodeSelector.rank_eq_card {m r : Type*} [Finite m] [Fintype r] [DecidableEq r]
    {P : Matrix m r ℝ} {idx : r → m} (hidx : IsPureNodeSelector P idx) :
    P.rank = Fintype.card r := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let Q : Matrix r m ℝ := Matrix.of fun l i ↦ if i = idx l then 1 else 0
  have hQP : Q * P = 1 := by
    ext l j
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (idx l)
      (fun i _ hi ↦ by simp [Q, hi])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [Q, ← hidx.submatrix_id_eq_one]
  refine le_antisymm P.rank_le_card_width ?_
  calc Fintype.card r = (1 : Matrix r r ℝ).rank := Matrix.rank_one.symm
    _ = (Q * P).rank := by rw [hQP]
    _ ≤ P.rank := Matrix.rank_mul_le_right Q P

/-- If `P : Matrix m r ℝ` admits a pure-node selector, then `Fintype.card r ≤ Fintype.card m`. -/
theorem IsPureNodeSelector.card_le {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {P : Matrix m r ℝ} {idx : r → m} (hidx : IsPureNodeSelector P idx) :
    Fintype.card r ≤ Fintype.card m :=
  hidx.rank_eq_card ▸ P.rank_le_card_height

end PureNodes

/-! ### 2. Row-Stochastic Matrix Geometry and Algebraic Closure -/

section StochasticMatrices

/-- Every entry of a rectangular row-stochastic matrix over `ℝ` lies in `[0, 1]`. -/
theorem isStochasticMatrix_le_one {m r : Type*} [Fintype r] {P : Matrix m r ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i : m) (l : r) :
    0 ≤ P i l ∧ P i l ≤ 1 := by
  refine ⟨hP.nonneg i l, ?_⟩
  rw [← hP.row_sum i]
  exact Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ l)

/-- Every row-stochastic matrix `P : Matrix m r ℝ` satisfies `P.maxRowEuclideanNorm ≤ 1`. -/
theorem isStochasticMatrix_maxRowEuclideanNorm_le_one {m r : Type*} [Fintype m] [Fintype r]
    {P : Matrix m r ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    P.maxRowEuclideanNorm ≤ 1 := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ zero_le_one]
  intro i
  rw [rowL2Norm_def, Real.sqrt_le_one]
  calc ∑ l : r, P i l ^ 2
      ≤ ∑ l : r, P i l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        obtain ⟨h0, h1⟩ := isStochasticMatrix_le_one hP i l
        nlinarith
    _ = 1 := hP.row_sum i

/-- Left multiplication by a row-stochastic matrix `P : Matrix m r ℝ` (`[Nonempty r]`) is a
$(2, \infty)$-norm contraction: `(P * M).maxRowEuclideanNorm ≤ M.maxRowEuclideanNorm`. -/
theorem isStochasticMatrix_maxRowEuclideanNorm_mul_le {m r n : Type*} [Fintype m] [Fintype r]
    [Nonempty r] [Fintype n] {P : Matrix m r ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (M : Matrix r n ℝ) :
    (P * M).maxRowEuclideanNorm ≤ M.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ M.maxRowEuclideanNorm_nonneg]
  intro i
  have hrow : (P * M).rowL2Norm i = vecL2Norm (fun j : n ↦ ∑ l : r, P i l * M l j) := by
    rw [rowL2Norm_def, vecL2Norm_def, vecL2NormSq_def]
    simp [Matrix.mul_apply]
  rw [hrow]
  refine (simplex_convex_comb_vecL2Norm_le_max (hP.nonneg i) (hP.row_sum i) M).trans ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
  simpa only [rowL2Norm_def, vecL2Norm_def, vecL2NormSq_def] using
    M.rowL2Norm_le_maxRowEuclideanNorm l

/-- The product of two composable rectangular row-stochastic matrices over `ℝ` is row-stochastic.
-/
theorem isStochasticMatrix_mul {m r n : Type*} [Fintype r] [Fintype n]
    {P₁ : Matrix m r ℝ} {P₂ : Matrix r n ℝ}
    (h₁ : ProbabilityTheory.IsStochasticMatrix P₁)
    (h₂ : ProbabilityTheory.IsStochasticMatrix P₂) :
    ProbabilityTheory.IsStochasticMatrix (P₁ * P₂) :=
  h₁.mul h₂

/-- Right multiplication of a rectangular row-stochastic matrix by a permutation matrix preserves
row-stochasticity. -/
theorem isStochasticMatrix_mul_permMatrix {m r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix m r ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) (σ : Equiv.Perm r) :
    ProbabilityTheory.IsStochasticMatrix (P * Equiv.Perm.permMatrix ℝ σ) :=
  hP.mul ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic _).mpr
    Matrix.permMatrix_mem_rowStochastic)

/-- For any rectangular matrix `P : Matrix m r ℝ` (in particular any row-stochastic matrix), the
Gram matrix `Pᵀ * P` is positive semidefinite. -/
theorem isStochasticMatrix_transpose_mul_self_posSemidef {m r : Type*} [Fintype m]
    (P : Matrix m r ℝ) :
    (Pᵀ * P).PosSemidef := by
  have hconj : Pᴴ = Pᵀ := Matrix.conjTranspose_eq_transpose_of_trivial P
  simpa only [hconj] using Matrix.posSemidef_conjTranspose_mul_self P

end StochasticMatrices

/-! ### 3. Order-$d$ Mixed-Membership Tensor Model -/

section MixedMembershipTensor

/-- A bundled order-`d` *mixed-membership tensor* of ambient shape `p : Fin d → ℕ` and latent
community dimensions `r : Fin d → ℕ`, consisting of a multilinear core tensor `core` and
row-stochastic mode membership matrices `Pi k : Matrix (Fin (p k)) (Fin (r k)) ℝ`. -/
@[ext] structure MixedMembershipTensor (d : ℕ) (p r : Fin d → ℕ) : Type where
  /-- Multilinear latent core tensor of dimensions `r 0 × ⋯ × r (d - 1)`. -/
  core : ((k : Fin d) → Fin (r k)) → ℝ
  /-- Mode-`k` membership matrix of dimensions `p k × r k`. -/
  Pi : (k : Fin d) → Matrix (Fin (p k)) (Fin (r k)) ℝ
  /-- Row-stochasticity of each mode-`k` membership matrix `Pi k`. -/
  isStochastic : ∀ k : Fin d, ProbabilityTheory.IsStochasticMatrix (Pi k)

variable {d : ℕ} {p r : Fin d → ℕ}

/-- Evaluated order-`d` mixed-membership tensor `multilinearContract M.Pi M.core`. -/
@[expose] def MixedMembershipTensor.eval (M : MixedMembershipTensor d p r) :
    ((k : Fin d) → Fin (p k)) → ℝ :=
  multilinearContract M.Pi M.core

/-- Definitional expansion of `Matrix.MixedMembershipTensor.eval`. -/
theorem MixedMembershipTensor.eval_def (M : MixedMembershipTensor d p r) :
    M.eval = multilinearContract M.Pi M.core := rfl

/-- Mode-`k` unfolding factorization of `M.eval`:
`modeUnfold k M.eval = M.Pi k * modeUnfold k M.core * (modeKronOp (fun j ↦ M.Pi j.1))ᵀ`. -/
theorem MixedMembershipTensor.modeUnfold_eval (M : MixedMembershipTensor d p r) (k : Fin d) :
    modeUnfold k M.eval =
      M.Pi k * modeUnfold k M.core *
        (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ M.Pi j.1))ᵀ := by
  rw [MixedMembershipTensor.eval_def]
  exact modeUnfold_multilinearContract k M.Pi M.core

/-- A mixed-membership tensor `M` *has all pure nodes* if every mode membership matrix `M.Pi k`
satisfies `Matrix.HasPureNodes`. -/
def MixedMembershipTensor.HasAllPureNodes (M : MixedMembershipTensor d p r) : Prop :=
  ∀ k : Fin d, HasPureNodes (M.Pi k)

/-- Definitional expansion of `Matrix.MixedMembershipTensor.HasAllPureNodes`. -/
theorem MixedMembershipTensor.hasAllPureNodes_def (M : MixedMembershipTensor d p r) :
    M.HasAllPureNodes ↔ ∀ k : Fin d, HasPureNodes (M.Pi k) := Iff.rfl

/-- Simplification characterization of `Matrix.MixedMembershipTensor.HasAllPureNodes`. -/
@[simp, grind =] theorem MixedMembershipTensor.hasAllPureNodes_iff
    {M : MixedMembershipTensor d p r} :
    M.HasAllPureNodes ↔ ∀ k : Fin d, HasPureNodes (M.Pi k) := Iff.rfl

/-- Under `M.HasAllPureNodes`, every mode membership matrix `M.Pi k` has full column rank `r k`.
-/
theorem MixedMembershipTensor.rank_pi_eq {M : MixedMembershipTensor d p r}
    (hpure : M.HasAllPureNodes) (k : Fin d) :
    (M.Pi k).rank = r k := by
  obtain ⟨idx, hidx⟩ := (hpure k).exists_selector
  simpa only [Fintype.card_fin] using hidx.rank_eq_card

end MixedMembershipTensor

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

private noncomputable def witnessPiMat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 1)
    else 1 / 2

private lemma witnessPiMat_isStochastic :
    ProbabilityTheory.IsStochasticMatrix witnessPiMat := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [witnessPiMat]
  · fin_cases i <;> norm_num [witnessPiMat, Fin.sum_univ_two]

private lemma witnessPiMat_hasPureNodes : HasPureNodes witnessPiMat := by
  intro l
  fin_cases l
  · exact ⟨0, by ext j; fin_cases j <;> simp [witnessPiMat]⟩
  · exact ⟨1, by ext j; fin_cases j <;> simp [witnessPiMat]⟩

private def witnessCoreTensor : ((k : Fin 3) → Fin 2) → ℝ :=
  fun θ ↦ if θ = (fun _ ↦ 0) then 2 else if θ = (fun _ ↦ 1) then 1 else 0

private lemma witnessCoreTensor_gram (k : Fin 3) :
    modeUnfold k witnessCoreTensor * (modeUnfold k witnessCoreTensor)ᵀ =
      Matrix.diagonal ![4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
    · simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor]; norm_num
    · intro rest _ hne
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
      have h1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
          fun _ ↦ 0 := fun heq ↦ ha (by
        have := congrFun heq a.1
        simpa only [a.2, ↓reduceDIte] using this)
      have h2 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
          fun _ ↦ 1 := fun heq ↦ by
        have := congrFun heq k
        simp at this
      simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ (by decide)]
    refine Finset.sum_eq_zero fun rest _ ↦ ?_
    let m₀ : {m : Fin 3 // m ≠ k} := ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
    have ha : (modeUnfold k witnessCoreTensor 0 rest = 0) ∨
        ((modeUnfold k witnessCoreTensor)ᵀ rest 1 = 0) := by
      by_cases hr0 : rest m₀ = 0
      · right
        have hne0 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ by have := congrFun heq k; simp at this
        have hne1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ by
          have := congrFun heq m₀.1
          simp only [m₀, modeCyclicNext_ne k, ↓reduceDIte, hr0] at this
          exact absurd this (by decide)
        simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor, hne0, hne1]
      · left
        have hne0 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ hr0 (by
          have := congrFun heq m₀.1
          simpa only [m₀, modeCyclicNext_ne k, ↓reduceDIte] using this)
        have hne1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ by have := congrFun heq k; simp at this
        simp [Matrix.modeUnfold_apply, witnessCoreTensor, hne0, hne1]
    change modeUnfold k witnessCoreTensor 0 rest *
      (modeUnfold k witnessCoreTensor)ᵀ rest 1 = 0
    rcases ha with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ (by decide)]
    refine Finset.sum_eq_zero fun rest _ ↦ ?_
    let m₀ : {m : Fin 3 // m ≠ k} := ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
    have ha : (modeUnfold k witnessCoreTensor 1 rest = 0) ∨
        ((modeUnfold k witnessCoreTensor)ᵀ rest 0 = 0) := by
      by_cases hr0 : rest m₀ = 0
      · left
        have hne0 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ by have := congrFun heq k; simp at this
        have hne1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ by
          have := congrFun heq m₀.1
          simp only [m₀, modeCyclicNext_ne k, ↓reduceDIte, hr0] at this
          exact absurd this (by decide)
        simp [Matrix.modeUnfold_apply, witnessCoreTensor, hne0, hne1]
      · right
        have hne0 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ hr0 (by
          have := congrFun heq m₀.1
          simpa only [m₀, modeCyclicNext_ne k, ↓reduceDIte] using this)
        have hne1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ by have := congrFun heq k; simp at this
        simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor, hne0, hne1]
    change modeUnfold k witnessCoreTensor 1 rest *
      (modeUnfold k witnessCoreTensor)ᵀ rest 0 = 0
    rcases ha with h | h
    · rw [h, zero_mul]
    · rw [h, mul_zero]
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (fun _ ↦ (1 : Fin 2))]
    · have h01 : (fun _ : Fin 3 ↦ (1 : Fin 2)) ≠ fun _ ↦ 0 := fun heq ↦ by
        have := congrFun heq 0; simp at this
      simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor, h01]
    · intro rest _ hne
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
      have h1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
          fun _ ↦ 0 := fun heq ↦ by
        have := congrFun heq k; simp at this
      have h2 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
          fun _ ↦ 1 := fun heq ↦ ha (by
        have := congrFun heq a.1
        simpa only [a.2, ↓reduceDIte] using this)
      simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, witnessCoreTensor, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma witnessCoreTensor_singularValues (k : Fin 3) :
    (modeUnfold k witnessCoreTensor).singularValue 0 = 2 ∧
      (modeUnfold k witnessCoreTensor).singularValue 1 = 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hMM : (modeUnfold k witnessCoreTensor * (modeUnfold k witnessCoreTensor)ᵀ).IsHermitian := by
    rw [witnessCoreTensor_gram k]; exact hD
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  have heig : ∀ i : Fin 2, D.toEuclideanLin (e i) = (![4, 1] i : ℝ) • e i := fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;> simp [D, e, Matrix.toLpLin_apply]
  have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hfun := (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace e hanti heig
  have h0sq : (modeUnfold k witnessCoreTensor).singularValue 0 ^ 2 = 4 := by
    rw [sq_singularValue_eq_eigenvalues₀_mul_transpose_self _ hMM (by decide)]
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
      (congrArg Matrix.toEuclideanLin (witnessCoreTensor_gram k))
      (isSymmetric_toEuclideanLin_iff.mpr hMM) (isSymmetric_toEuclideanLin_iff.mpr hD)
      finrank_euclideanSpace
    change (isSymmetric_toEuclideanLin_iff.mpr hMM).eigenvalues finrank_euclideanSpace 0 = 4
    exact ((congrFun hcongr 0).trans (congrFun hfun 0)).trans (by simp)
  have h1sq : (modeUnfold k witnessCoreTensor).singularValue 1 ^ 2 = 1 := by
    rw [sq_singularValue_eq_eigenvalues₀_mul_transpose_self _ hMM (by decide)]
    have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
      (congrArg Matrix.toEuclideanLin (witnessCoreTensor_gram k))
      (isSymmetric_toEuclideanLin_iff.mpr hMM) (isSymmetric_toEuclideanLin_iff.mpr hD)
      finrank_euclideanSpace
    change (isSymmetric_toEuclideanLin_iff.mpr hMM).eigenvalues finrank_euclideanSpace 1 = 1
    exact ((congrFun hcongr 1).trans (congrFun hfun 1)).trans (by simp)
  exact ⟨(sq_eq_sq₀ (Matrix.singularValue_nonneg _ _) (by norm_num)).mp
      (h0sq.trans (by norm_num)),
    (sq_eq_sq₀ (Matrix.singularValue_nonneg _ _) zero_le_one).mp
      (h1sq.trans (one_pow 2).symm)⟩

private lemma witness_transport (p r : Fin 3 → ℕ)
    (hp : (fun _ : Fin 3 ↦ 3) = p) (hr : (fun _ : Fin 3 ↦ 2) = r) :
    ∃ M : MixedMembershipTensor 3 p r,
      M.HasAllPureNodes ∧
      tuckerMinSingularValue M.core r = 1 ∧
      tuckerCondNum M.core r = 2 ∧
      ∀ k : Fin 3, (M.Pi k).rank = 2 := by
  rcases hp with rfl
  rcases hr with rfl
  let M : MixedMembershipTensor 3 (fun _ ↦ 3) (fun _ ↦ 2) :=
    { core := witnessCoreTensor
      Pi := fun _ ↦ witnessPiMat
      isStochastic := fun _ ↦ witnessPiMat_isStochastic }
  have hpure : M.HasAllPureNodes := fun _ ↦ witnessPiMat_hasPureNodes
  have hmin : tuckerMinSingularValue M.core (fun _ ↦ 2) = 1 := by
    simp only [tuckerMinSingularValue_def, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    have hfn : modeMinSingularValue M.core (fun _ ↦ 2) = fun _ : Fin 3 ↦ (1 : ℝ) := by
      funext k
      simp only [modeMinSingularValue_def, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
        Nat.add_one_sub_one]
      exact (witnessCoreTensor_singularValues k).2
    rw [hfn]
    exact Finset.inf'_const _ 1
  have hcond : tuckerCondNum M.core (fun _ ↦ 2) = 2 := by
    simp only [tuckerCondNum_def, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    have hfn : (fun k : Fin 3 ↦ if ((fun _ : Fin 3 ↦ 2) k) = 0 then 0 else
        spectralNorm (modeUnfold k M.core) /
          (modeUnfold k M.core).singularValue (((fun _ : Fin 3 ↦ 2) k) - 1)) =
        fun _ ↦ (2 : ℝ) := by
      funext k
      simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.add_one_sub_one]
      rw [← singularValue_zero_eq_spectralNorm,
        (witnessCoreTensor_singularValues k).1, (witnessCoreTensor_singularValues k).2]
      norm_num
    rw [hfn]
    exact Finset.sup'_const _ 2
  have hrank : ∀ k : Fin 3, (M.Pi k).rank = 2 := fun k ↦ M.rank_pi_eq hpure k
  exact ⟨M, hpure, hmin, hcond, hrank⟩

/-- **Positive witness on `Fin 3`**: there exists a $3$-mode mixed-membership tensor
`M : MixedMembershipTensor 3 ![3, 3, 3] ![2, 2, 2]` with pure rows `[1, 0]`, `[0, 1]`, mixed row
`[1/2, 1/2]`, and diagonal core `2 e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁`, satisfying `M.HasAllPureNodes`,
`tuckerMinSingularValue M.core ![2, 2, 2] = 1`, `tuckerCondNum M.core ![2, 2, 2] = 2`, and
`(M.Pi k).rank = 2` for every mode `k : Fin 3`. -/
theorem mixedMembershipTensor_fin_three_witness :
    ∃ M : MixedMembershipTensor 3 ![3, 3, 3] ![2, 2, 2],
      M.HasAllPureNodes ∧
      tuckerMinSingularValue M.core ![2, 2, 2] = 1 ∧
      tuckerCondNum M.core ![2, 2, 2] = 2 ∧
      ∀ k : Fin 3, (M.Pi k).rank = 2 :=
  witness_transport ![3, 3, 3] ![2, 2, 2]
    (funext fun k ↦ by fin_cases k <;> rfl)
    (funext fun k ↦ by fin_cases k <;> rfl)

/-- **Negative witness**: there exists a $3 \times 2$ row-stochastic matrix `P` with strictly
interior rows `[3/4, 1/4]`, `[1/2, 1/2]`, and `[1/4, 3/4]` that fails `Matrix.HasPureNodes`. -/
theorem not_hasPureNodes_interior_fin_three_witness :
    ∃ P : Matrix (Fin 3) (Fin 2) ℝ,
      ProbabilityTheory.IsStochasticMatrix P ∧ ¬ HasPureNodes P := by
  let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 / 4 else 1 / 4)
    else if i = 1 then 1 / 2
    else (if j = 0 then 1 / 4 else 3 / 4)
  refine ⟨P, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun hpure ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [P]
  · fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  · obtain ⟨i, hi⟩ := hpure 0
    have h0 := congrFun hi 0
    fin_cases i <;> simp [P] at h0; norm_num at h0

end Witnesses

end Matrix
