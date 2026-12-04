module

public import PaperLib.InformationTheory.Coding.RankMetric
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Matrix Rank-Metric Invariants, Trace Duality, Tensor Anticodes, and Singleton Bound

This module develops the foundational linear-algebraic infrastructure for matrix rank-metric
codes over an arbitrary field $F$:

1. **Rank-metric code invariants (`RankMetric`)**:
   - `RankMetric.maxRank`: maximum matrix rank $\mathrm{maxRank}(S)$ of a subset
     $S \subseteq M_{m \times n}(F)$, with attainment and monotonicity.
   - `RankMetric.matrixMinRankDist`: minimum rank distance $d_{\mathrm{rk}}(C)$ of a linear code
     $C \le M_{m \times n}(F)$, with attainment and connection to
     `RankMetric.IsLinearConstantRankDistSet`.
2. **Trace duality**:
   - `RankMetric.traceBilin`: the nondegenerate symmetric trace bilinear form
     $(A, B) \mapsto \sum_{i, j} A_{i, j} B_{i, j}$.
   - `RankMetric.traceDual`: the trace orthogonal complement $C^\perp$ with double-duality
     involution, complementary dimension $\dim_F C + \dim_F C^\perp = m n$, and lattice
     anti-isomorphism properties.
3. **Tensor-space anticodes**:
   - `RankMetric.colSpaceSubmodule`, `RankMetric.rowSpaceSubmodule`: column-space and row-space
     anticodes, their exact dimensions, maximum ranks, and preservation under trace duality.
4. **Rank-metric Singleton bound**:
   - `RankMetric.finrank_le_mul_sub_matrixMinRankDist_add_one`,
     `RankMetric.finrank_le_max_mul_min_sub_matrixMinRankDist_add_one`, and
     `RankMetric.matrixMinRankDist_le_singleton`.

## Main declarations

* `RankMetric.maxRank`, `RankMetric.maxRank_def`, `RankMetric.le_maxRank_of_mem`,
  `RankMetric.maxRank_le_iff`, `RankMetric.maxRank_bot`, `RankMetric.maxRank_le_min`,
  `RankMetric.exists_rank_eq_maxRank`, `RankMetric.maxRank_top`.
* `RankMetric.matrixMinRankDist`, `RankMetric.matrixMinRankDist_def`,
  `RankMetric.exists_rank_eq_matrixMinRankDist`,
  `RankMetric.matrixMinRankDist_le_of_ne_zero`, `RankMetric.le_matrixMinRankDist_iff`,
  `RankMetric.matrixMinRankDist_eq_of_isLinearConstantRankDistSet`.
* `RankMetric.traceBilin`, `RankMetric.nondegenerate_traceBilin`, `RankMetric.traceDual`,
  `RankMetric.traceDual_traceDual`, `RankMetric.finrank_traceDual`, `RankMetric.traceDual_inf`,
  `RankMetric.traceDual_sup`.
* `RankMetric.colSpaceSubmodule`, `RankMetric.rowSpaceSubmodule`,
  `RankMetric.finrank_colSpaceSubmodule`, `RankMetric.finrank_rowSpaceSubmodule`,
  `RankMetric.maxRank_colSpaceSubmodule`, `RankMetric.maxRank_rowSpaceSubmodule`,
  `RankMetric.traceDual_colSpaceSubmodule`, `RankMetric.traceDual_rowSpaceSubmodule`.
* `RankMetric.finrank_le_mul_sub_matrixMinRankDist_add_one`,
  `RankMetric.finrank_le_max_mul_min_sub_matrixMinRankDist_add_one`,
  `RankMetric.matrixMinRankDist_le_singleton`.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

section Invariants

variable {F : Type*} [Field F] {m n : ℕ}

/-- The maximum rank `sSup {r | ∃ A ∈ S, A.rank = r}` of a set of matrices `S`. Returns `0` when
`S` is empty. -/
noncomputable def maxRank (S : Set (Matrix (Fin m) (Fin n) F)) : ℕ :=
  sSup {r | ∃ A ∈ S, A.rank = r}

/-- Definitional unfolding of `RankMetric.maxRank`. -/
lemma maxRank_def (S : Set (Matrix (Fin m) (Fin n) F)) :
    maxRank S = sSup {r | ∃ A ∈ S, A.rank = r} := rfl

private lemma bddAbove_rank_set (S : Set (Matrix (Fin m) (Fin n) F)) :
    BddAbove {r : ℕ | ∃ A ∈ S, A.rank = r} :=
  ⟨min m n, by rintro _ ⟨A, -, rfl⟩; exact le_min A.rank_le_height A.rank_le_width⟩

/-- Every matrix in `S` has rank at most `RankMetric.maxRank S`. -/
lemma le_maxRank_of_mem {S : Set (Matrix (Fin m) (Fin n) F)} {A : Matrix (Fin m) (Fin n) F}
    (hA : A ∈ S) : A.rank ≤ maxRank S :=
  le_csSup (bddAbove_rank_set S) ⟨A, hA, rfl⟩

/-- `RankMetric.maxRank S ≤ u` if and only if every matrix in `S` has rank at most `u`. -/
lemma maxRank_le_iff {S : Set (Matrix (Fin m) (Fin n) F)} {u : ℕ} :
    maxRank S ≤ u ↔ ∀ A ∈ S, A.rank ≤ u := by
  refine ⟨fun h A hA ↦ (le_maxRank_of_mem hA).trans h, fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · simp [maxRank]
  · exact csSup_le ⟨A.rank, A, hA, rfl⟩ (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

/-- The empty set of matrices has `maxRank` equal to `0`. -/
@[simp] lemma maxRank_empty : maxRank (∅ : Set (Matrix (Fin m) (Fin n) F)) = 0 := by
  simp [maxRank]

/-- The singleton zero matrix set `{0}` has `maxRank` equal to `0`. -/
@[simp] lemma maxRank_singleton_zero :
    maxRank ({0} : Set (Matrix (Fin m) (Fin n) F)) = 0 := by
  apply le_antisymm
  · rw [maxRank_le_iff]
    intro A hA
    rw [Set.mem_singleton_iff.mp hA, Matrix.rank_zero]
  · exact Nat.zero_le _

/-- The zero submodule has `maxRank` equal to `0`. -/
lemma maxRank_bot :
    maxRank ((⊥ : Submodule F (Matrix (Fin m) (Fin n) F)) :
      Set (Matrix (Fin m) (Fin n) F)) = 0 := by
  rw [Submodule.bot_coe, maxRank_singleton_zero]

/-- `RankMetric.maxRank S` is always at most `min m n`. -/
lemma maxRank_le_min (S : Set (Matrix (Fin m) (Fin n) F)) : maxRank S ≤ min m n :=
  maxRank_le_iff.mpr fun A _ ↦ le_min A.rank_le_height A.rank_le_width

/-- A nonempty set of matrices attains `RankMetric.maxRank S`. -/
lemma exists_rank_eq_maxRank {S : Set (Matrix (Fin m) (Fin n) F)} (hS : S.Nonempty) :
    ∃ A ∈ S, A.rank = maxRank S := by
  obtain ⟨A, hA⟩ := hS
  exact Nat.sSup_mem (s := {r | ∃ A ∈ S, A.rank = r}) ⟨A.rank, A, hA, rfl⟩ (bddAbove_rank_set S)

/-- `RankMetric.maxRank` is monotone under set inclusion. -/
lemma maxRank_mono {S T : Set (Matrix (Fin m) (Fin n) F)} (hST : S ⊆ T) :
    maxRank S ≤ maxRank T :=
  maxRank_le_iff.mpr fun _ hA ↦ le_maxRank_of_mem (hST hA)

/-- Transposing every matrix in `S` preserves `RankMetric.maxRank`. -/
@[simp] lemma maxRank_transpose (S : Set (Matrix (Fin m) (Fin n) F)) :
    maxRank (Matrix.transpose '' S) = maxRank S := by
  apply le_antisymm
  · rw [maxRank_le_iff]; rintro _ ⟨A, hA, rfl⟩
    rw [Matrix.rank_transpose]; exact le_maxRank_of_mem hA
  · rw [maxRank_le_iff]; intro A hA
    rw [← Matrix.rank_transpose]; exact le_maxRank_of_mem ⟨A, hA, rfl⟩

/-- The full space `Matrix (Fin m) (Fin n) F` has `maxRank` equal to `min m n`. -/
@[simp] lemma maxRank_top :
    maxRank (Set.univ : Set (Matrix (Fin m) (Fin n) F)) = min m n := by
  apply le_antisymm (maxRank_le_min _)
  let r := min m n
  let M : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦ if i.1 = j.1 ∧ i.1 < r then 1 else 0
  have hM : M.rank = r := by
    let idxR : Fin r → Fin m := Fin.castLE (min_le_left m n)
    let idxC : Fin r → Fin n := Fin.castLE (min_le_right m n)
    have hsub : M.submatrix idxR idxC = (1 : Matrix (Fin r) (Fin r) F) := by
      ext i j; simp [M, idxR, idxC, Matrix.one_apply, Fin.ext_iff, i.isLt]
    have hle : r ≤ M.rank := by
      have hr1 : (M.submatrix idxR idxC).rank = r := by
        rw [hsub, Matrix.rank_one, Fintype.card_fin]
      exact hr1 ▸ M.rank_submatrix_le idxR idxC
    exact le_antisymm (le_min M.rank_le_height M.rank_le_width) hle
  calc min m n = r := rfl
    _ = M.rank := hM.symm
    _ ≤ maxRank (Set.univ : Set (Matrix (Fin m) (Fin n) F)) := le_maxRank_of_mem (Set.mem_univ M)

/-- The minimum rank distance `sInf {r | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r}` of a linear matrix code
`C`. Returns `0` when `C = ⊥` (guarded by `C ≠ ⊥` in theorems). -/
noncomputable def matrixMinRankDist (C : Submodule F (Matrix (Fin m) (Fin n) F)) : ℕ :=
  sInf {r | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r}

/-- Definitional unfolding of `RankMetric.matrixMinRankDist`. -/
lemma matrixMinRankDist_def (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    matrixMinRankDist C = sInf {r | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r} := rfl

/-- The zero code has `matrixMinRankDist` equal to `0`. -/
@[simp] lemma matrixMinRankDist_bot :
    matrixMinRankDist (⊥ : Submodule F (Matrix (Fin m) (Fin n) F)) = 0 := by
  have hem : {r : ℕ | ∃ A ∈ (⊥ : Submodule F (Matrix (Fin m) (Fin n) F)),
      A ≠ 0 ∧ A.rank = r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA hne; exact (hne ((Submodule.mem_bot F).mp hA)).elim
  rw [matrixMinRankDist_def, hem, Nat.sInf_empty]

/-- Every nonzero linear matrix code `C` contains a nonzero matrix of rank `matrixMinRankDist C`. -/
lemma exists_rank_eq_matrixMinRankDist {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) :
    ∃ A ∈ C, A ≠ 0 ∧ A.rank = matrixMinRankDist C := by
  obtain ⟨A, hA, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Nat.sInf_mem (s := {r | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r}) ⟨A.rank, A, hA, hne, rfl⟩

/-- Every nonzero codeword in `C` has rank at least `RankMetric.matrixMinRankDist C`. -/
lemma matrixMinRankDist_le_of_ne_zero {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    {A : Matrix (Fin m) (Fin n) F} (hA : A ∈ C) (hne : A ≠ 0) : matrixMinRankDist C ≤ A.rank :=
  Nat.sInf_le ⟨A, hA, hne, rfl⟩

/-- For a nonzero linear code `C`, `d ≤ matrixMinRankDist C` iff every nonzero codeword has rank
`≥ d`. -/
lemma le_matrixMinRankDist_iff {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ matrixMinRankDist C ↔ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank := by
  refine ⟨fun h A hA hne ↦ h.trans (matrixMinRankDist_le_of_ne_zero hA hne), fun h ↦ ?_⟩
  obtain ⟨A, hA, hne, hr⟩ := exists_rank_eq_matrixMinRankDist hC
  exact hr ▸ h A hA hne

private lemma matrix_eq_zero_of_rank_eq_zero {A : Matrix (Fin m) (Fin n) F}
    (h : A.rank = 0) : A = 0 := by
  classical
  have hr : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : A.mulVec (Pi.single j (1 : F)) ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j (1 : F), rfl⟩
  rw [hr, Submodule.mem_bot] at hmem
  have hi := congr_fun hmem i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi

/-- Every nonzero linear code has minimum rank distance at least `1`. -/
lemma one_le_matrixMinRankDist {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) :
    1 ≤ matrixMinRankDist C := by
  rw [le_matrixMinRankDist_iff hC]
  intro A _ hne
  exact Nat.pos_of_ne_zero fun hr0 ↦ hne (matrix_eq_zero_of_rank_eq_zero hr0)

/-- `RankMetric.matrixMinRankDist C` is at most `min m n`. -/
lemma matrixMinRankDist_le_min (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    matrixMinRankDist C ≤ min m n := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · obtain ⟨A, _, _, hr⟩ := exists_rank_eq_matrixMinRankDist hC
    exact hr ▸ le_min A.rank_le_height A.rank_le_width

/-- `RankMetric.matrixMinRankDist` is antitone on nonzero linear codes. -/
lemma matrixMinRankDist_antitone {C₁ C₂ : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC₁ : C₁ ≠ ⊥) (hsub : C₁ ≤ C₂) : matrixMinRankDist C₂ ≤ matrixMinRankDist C₁ := by
  obtain ⟨A, hA, hne, hr⟩ := exists_rank_eq_matrixMinRankDist hC₁
  exact hr ▸ matrixMinRankDist_le_of_ne_zero (hsub hA) hne

/-- A nonzero `F`-linear constant rank-distance `k` code has `matrixMinRankDist C = k`. -/
lemma matrixMinRankDist_eq_of_isLinearConstantRankDistSet
    {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) {k : ℕ}
    (hk : IsLinearConstantRankDistSet F k C) : matrixMinRankDist C = k := by
  obtain ⟨A, hA, hne, hr⟩ := exists_rank_eq_matrixMinRankDist hC
  rw [← hr]
  exact (isLinearConstantRankDistSet_iff_forall_ne_zero C).mp hk A hA hne

end Invariants

section TraceDuality

variable (m n : ℕ) (F : Type*) [Field F]

/-- The standard trace bilinear form `(A, B) ↦ ∑ i, ∑ j, A i j * B i j` on
`Matrix (Fin m) (Fin n) F`. -/
noncomputable def traceBilin : LinearMap.BilinForm F (Matrix (Fin m) (Fin n) F) :=
  LinearMap.mk₂ F (fun A B ↦ ∑ i : Fin m, ∑ j : Fin n, A i j * B i j)
    (fun A₁ A₂ B ↦ by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c A B ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun A B₁ B₂ ↦ by
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c A B ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])

/-- Definitional unfolding of `RankMetric.traceBilin`. -/
lemma traceBilin_def :
    traceBilin m n F =
      LinearMap.mk₂ F (fun A B ↦ ∑ i : Fin m, ∑ j : Fin n, A i j * B i j)
        (fun A₁ A₂ B ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
        (fun c A B ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
        (fun A B₁ B₂ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
        (fun c A B ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]) :=
  rfl

/-- Evaluation formula for `RankMetric.traceBilin`. -/
@[simp, grind =] lemma traceBilin_apply (A B : Matrix (Fin m) (Fin n) F) :
    traceBilin m n F A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := rfl

/-- `RankMetric.traceBilin` is symmetric. -/
lemma isSymm_traceBilin : (traceBilin m n F).IsSymm := by
  refine ⟨fun A B ↦ ?_⟩
  simp only [traceBilin_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `RankMetric.traceBilin` is reflexive. -/
lemma isRefl_traceBilin : (traceBilin m n F).IsRefl :=
  (isSymm_traceBilin m n F).isRefl

/-- `RankMetric.traceBilin` is nondegenerate over any field `F`. -/
lemma nondegenerate_traceBilin : (traceBilin m n F).Nondegenerate := by
  classical
  have hsep : (traceBilin m n F).SeparatingLeft := fun A hA ↦ by
    ext i j
    have h := hA (Matrix.single i j (1 : F))
    rw [traceBilin_apply, Finset.sum_eq_single i
      (fun x _ hx ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hx.symm])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim), Finset.sum_eq_single j
      (fun k _ hk ↦ by simp [hk.symm])
      (fun hj ↦ (hj (Finset.mem_univ _)).elim)] at h
    simpa using h
  refine ⟨hsep, fun B hB ↦ hsep B fun A ↦ ?_⟩
  rw [(isSymm_traceBilin m n F).eq B A]
  exact hB A

variable {m n F}

/-- The trace orthogonal complement `C⊥` of a linear code `C ≤ M_{m × n}(F)` with respect to
`RankMetric.traceBilin`. -/
noncomputable def traceDual (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Submodule F (Matrix (Fin m) (Fin n) F) :=
  (traceBilin m n F).orthogonal C

/-- Definitional unfolding of `RankMetric.traceDual`. -/
lemma traceDual_def (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    traceDual C = (traceBilin m n F).orthogonal C := rfl

/-- Membership characterization of `RankMetric.traceDual`. -/
@[simp, grind =] lemma mem_traceDual_iff {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    {B : Matrix (Fin m) (Fin n) F} :
    B ∈ traceDual C ↔ ∀ A ∈ C, ∑ i : Fin m, ∑ j : Fin n, A i j * B i j = 0 :=
  Iff.rfl

/-- Double trace duality recovers the original linear code. -/
@[simp] lemma traceDual_traceDual (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    traceDual (traceDual C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_traceBilin m n F)
    (isRefl_traceBilin m n F) C

/-- Dimension complementarity for `RankMetric.traceDual`: `dim C + dim C⊥ = m * n`. -/
lemma finrank_add_finrank_traceDual (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Module.finrank F C + Module.finrank F (traceDual C) = m * n := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := traceBilin m n F) C
  rw [(nondegenerate_traceBilin m n F).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at h
  exact h

/-- Dimension formula `dim C⊥ = m * n - dim C`. -/
lemma finrank_traceDual (C : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Module.finrank F (traceDual C) = m * n - Module.finrank F C := by
  have h := finrank_add_finrank_traceDual C; omega

/-- `RankMetric.traceDual` reverses inclusion as an order anti-isomorphism. -/
lemma traceDual_le_traceDual_iff {C₁ C₂ : Submodule F (Matrix (Fin m) (Fin n) F)} :
    traceDual C₂ ≤ traceDual C₁ ↔ C₁ ≤ C₂ :=
  ⟨fun h ↦ by
      have h' := LinearMap.BilinForm.orthogonal_le (B := traceBilin m n F) h
      change traceDual (traceDual C₁) ≤ traceDual (traceDual C₂) at h'
      simpa only [traceDual_traceDual] using h',
    fun h ↦ LinearMap.BilinForm.orthogonal_le (B := traceBilin m n F) h⟩

@[simp] lemma traceDual_bot :
    traceDual (⊥ : Submodule F (Matrix (Fin m) (Fin n) F)) = ⊤ := by
  rw [traceDual_def, LinearMap.BilinForm.orthogonal_bot]

@[simp] lemma traceDual_top :
    traceDual (⊤ : Submodule F (Matrix (Fin m) (Fin n) F)) = ⊥ := by
  rw [traceDual_def, LinearMap.BilinForm.orthogonal_top_eq_bot (nondegenerate_traceBilin m n F)]

/-- The trace dual of a sum equals the intersection of the trace duals. -/
@[simp] lemma traceDual_sup (C₁ C₂ : Submodule F (Matrix (Fin m) (Fin n) F)) :
    traceDual (C₁ ⊔ C₂) = traceDual C₁ ⊓ traceDual C₂ := by
  apply le_antisymm
  · exact le_inf (traceDual_le_traceDual_iff.mpr le_sup_left)
      (traceDual_le_traceDual_iff.mpr le_sup_right)
  · intro B hB
    rw [Submodule.mem_inf, mem_traceDual_iff, mem_traceDual_iff] at hB
    rw [mem_traceDual_iff]
    intro A hA
    obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := Submodule.mem_sup.mp hA
    have hsum : traceBilin m n F (A₁ + A₂) B = traceBilin m n F A₁ B + traceBilin m n F A₂ B :=
      LinearMap.add_apply (traceBilin m n F A₁) (traceBilin m n F A₂) B ▸
        congrArg (fun f ↦ f B) (map_add (traceBilin m n F) A₁ A₂)
    simp only [traceBilin_apply] at hsum
    rw [hsum, hB.1 A₁ hA₁, hB.2 A₂ hA₂, add_zero]

/-- The trace dual of an intersection equals the sum of the trace duals. -/
@[simp] lemma traceDual_inf (C₁ C₂ : Submodule F (Matrix (Fin m) (Fin n) F)) :
    traceDual (C₁ ⊓ C₂) = traceDual C₁ ⊔ traceDual C₂ := by
  have h := traceDual_sup (traceDual C₁) (traceDual C₂)
  rw [traceDual_traceDual, traceDual_traceDual] at h
  rw [← h, traceDual_traceDual]

end TraceDuality

section TensorAnticodes

variable {F : Type*} [Field F] {m n : ℕ}

/-- Column-space tensor anticode: matrices in `M_{m × n}(F)` whose columns all lie in
`U ≤ F^m`. -/
def colSpaceSubmodule (U : Submodule F (Fin m → F)) :
    Submodule F (Matrix (Fin m) (Fin n) F) where
  carrier := {A | ∀ j : Fin n, A.col j ∈ U}
  zero_mem' j := by
    have : (0 : Matrix (Fin m) (Fin n) F).col j = 0 := rfl
    rw [this]; exact U.zero_mem
  add_mem' {A B} hA hB j := by
    have : (A + B).col j = A.col j + B.col j := rfl
    rw [this]; exact U.add_mem (hA j) (hB j)
  smul_mem' c {A} hA j := by
    have : (c • A).col j = c • A.col j := rfl
    rw [this]; exact U.smul_mem c (hA j)

/-- Definitional unfolding of `RankMetric.colSpaceSubmodule`. -/
lemma colSpaceSubmodule_def (U : Submodule F (Fin m → F)) :
    (colSpaceSubmodule (n := n) U : Set (Matrix (Fin m) (Fin n) F)) =
      {A | ∀ j : Fin n, A.col j ∈ U} := rfl

/-- Membership characterization of `RankMetric.colSpaceSubmodule`. -/
@[simp, grind =] lemma mem_colSpaceSubmodule {U : Submodule F (Fin m → F)}
    {A : Matrix (Fin m) (Fin n) F} :
    A ∈ colSpaceSubmodule U ↔ ∀ j : Fin n, A.col j ∈ U := Iff.rfl

/-- Row-space tensor anticode: matrices in `M_{m × n}(F)` whose rows all lie in `V ≤ F^n`. -/
def rowSpaceSubmodule (V : Submodule F (Fin n → F)) :
    Submodule F (Matrix (Fin m) (Fin n) F) where
  carrier := {A | ∀ i : Fin m, A.row i ∈ V}
  zero_mem' i := by
    have : (0 : Matrix (Fin m) (Fin n) F).row i = 0 := rfl
    rw [this]; exact V.zero_mem
  add_mem' {A B} hA hB i := by
    have : (A + B).row i = A.row i + B.row i := rfl
    rw [this]; exact V.add_mem (hA i) (hB i)
  smul_mem' c {A} hA i := by
    have : (c • A).row i = c • A.row i := rfl
    rw [this]; exact V.smul_mem c (hA i)

/-- Definitional unfolding of `RankMetric.rowSpaceSubmodule`. -/
lemma rowSpaceSubmodule_def (V : Submodule F (Fin n → F)) :
    (rowSpaceSubmodule (m := m) V : Set (Matrix (Fin m) (Fin n) F)) =
      {A | ∀ i : Fin m, A.row i ∈ V} := rfl

/-- Membership characterization of `RankMetric.rowSpaceSubmodule`. -/
@[simp, grind =] lemma mem_rowSpaceSubmodule {V : Submodule F (Fin n → F)}
    {A : Matrix (Fin m) (Fin n) F} :
    A ∈ rowSpaceSubmodule V ↔ ∀ i : Fin m, A.row i ∈ V := Iff.rfl

/-- Dimension of a column-space anticode: `dim (colSpaceSubmodule U) = n * dim U`. -/
lemma finrank_colSpaceSubmodule (U : Submodule F (Fin m → F)) :
    Module.finrank F (colSpaceSubmodule (n := n) U) = n * Module.finrank F U := by
  let e : colSpaceSubmodule (n := n) U ≃ₗ[F] (Fin n → U) :=
    { toFun := fun A j ↦ ⟨A.1.col j, A.2 j⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f j).1 i, fun j ↦ by
        have : (Matrix.of fun i j ↦ (f j).1 i).col j = (f j).1 := by ext i; rfl
        rw [this]; exact (f j).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by ext j i; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Dimension of a row-space anticode: `dim (rowSpaceSubmodule V) = m * dim V`. -/
lemma finrank_rowSpaceSubmodule (V : Submodule F (Fin n → F)) :
    Module.finrank F (rowSpaceSubmodule (m := m) V) = m * Module.finrank F V := by
  let e : rowSpaceSubmodule (m := m) V ≃ₗ[F] (Fin m → V) :=
    { toFun := fun A i ↦ ⟨A.1.row i, A.2 i⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ (f i).1 j, fun i ↦ by
        have : (Matrix.of fun i j ↦ (f i).1 j).row i = (f i).1 := by ext j; rfl
        rw [this]; exact (f i).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by ext i j; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Maximum rank of a column-space anticode: `maxRank (colSpaceSubmodule U) = min n (dim U)`. -/
lemma maxRank_colSpaceSubmodule (U : Submodule F (Fin m → F)) :
    maxRank (colSpaceSubmodule (n := n) U : Set (Matrix (Fin m) (Fin n) F)) =
      min n (Module.finrank F U) := by
  apply le_antisymm
  · rw [maxRank_le_iff]
    intro A hA
    rw [SetLike.mem_coe, mem_colSpaceSubmodule] at hA
    refine le_min A.rank_le_width ?_
    rw [Matrix.rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hA j))
  · set r := min n (Module.finrank F U)
    let bU := Module.finBasis F U
    let A : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦
      if hj : j.1 < r then (bU ⟨j.1, hj.trans_le (min_le_right _ _)⟩).1 i else 0
    have hA : A ∈ colSpaceSubmodule (n := n) U := by
      intro j
      by_cases hj : j.1 < r
      · have hcol : A.col j = (bU ⟨j.1, hj.trans_le (min_le_right _ _)⟩).1 := by
          ext i; simp [A, hj]
        rw [hcol]; exact (bU _).2
      · have hcol : A.col j = 0 := by ext i; simp [A, hj]
        rw [hcol]; exact U.zero_mem
    have hli : LinearIndependent F fun k : Fin r ↦ A.col (Fin.castLE (min_le_left _ _) k) := by
      have hsub : (fun k : Fin r ↦ A.col (Fin.castLE (min_le_left _ _) k)) =
          fun k : Fin r ↦ (bU (Fin.castLE (min_le_right _ _) k)).1 := by
        ext k i; simp [A, k.isLt]; rfl
      rw [hsub]
      have h1 : LinearIndependent F (fun k : Fin r ↦ bU (Fin.castLE (min_le_right _ _) k)) :=
        bU.linearIndependent.comp _ (Fin.castLE_injective _)
      exact (LinearMap.linearIndependent_iff U.subtype (Submodule.ker_subtype U)).mpr h1
    have hle : r ≤ A.rank := by
      rw [Matrix.rank_eq_finrank_span_cols, ← Fintype.card_fin r, ← finrank_span_eq_card hli]
      exact Submodule.finrank_mono (Submodule.span_mono (by
        rintro _ ⟨k, rfl⟩; exact ⟨Fin.castLE (min_le_left _ _) k, rfl⟩))
    exact hle.trans (le_maxRank_of_mem hA)

/-- When `m ≤ n`, `maxRank (colSpaceSubmodule U) = Module.finrank F U`. -/
lemma maxRank_colSpaceSubmodule_of_le (hmn : m ≤ n) (U : Submodule F (Fin m → F)) :
    maxRank (colSpaceSubmodule (n := n) U : Set (Matrix (Fin m) (Fin n) F)) =
      Module.finrank F U := by
  rw [maxRank_colSpaceSubmodule]
  have hle : Module.finrank F U ≤ m := by simpa using Submodule.finrank_le U
  exact min_eq_right (hle.trans hmn)

/-- Maximum rank of a row-space anticode: `maxRank (rowSpaceSubmodule V) = min m (dim V)`. -/
lemma maxRank_rowSpaceSubmodule (V : Submodule F (Fin n → F)) :
    maxRank (rowSpaceSubmodule (m := m) V : Set (Matrix (Fin m) (Fin n) F)) =
      min m (Module.finrank F V) := by
  have himg : (colSpaceSubmodule (n := m) V : Set (Matrix (Fin n) (Fin m) F)) =
      Matrix.transpose '' (rowSpaceSubmodule (m := m) V : Set (Matrix (Fin m) (Fin n) F)) := by
    ext B; simp only [SetLike.mem_coe, mem_colSpaceSubmodule, Set.mem_image, mem_rowSpaceSubmodule]
    constructor
    · intro hB; refine ⟨Bᵀ, fun i ↦ ?_, Matrix.transpose_transpose B⟩
      simpa [Matrix.row_transpose] using hB i
    · rintro ⟨A, hA, rfl⟩ i; simpa [Matrix.col_transpose] using hA i
  rw [← maxRank_transpose (rowSpaceSubmodule (m := m) V : Set (Matrix (Fin m) (Fin n) F)),
    ← himg, maxRank_colSpaceSubmodule]

/-- When `n ≤ m`, `maxRank (rowSpaceSubmodule V) = Module.finrank F V`. -/
lemma maxRank_rowSpaceSubmodule_of_le (hnm : n ≤ m) (V : Submodule F (Fin n → F)) :
    maxRank (rowSpaceSubmodule (m := m) V : Set (Matrix (Fin m) (Fin n) F)) =
      Module.finrank F V := by
  rw [maxRank_rowSpaceSubmodule]
  have hle : Module.finrank F V ≤ n := by simpa using Submodule.finrank_le V
  exact min_eq_right (hle.trans hnm)

private noncomputable def dotBilin (k : ℕ) (K : Type*) [Field K] :
    LinearMap.BilinForm K (Fin k → K) :=
  LinearMap.mk₂ K (fun u v ↦ u ⬝ᵥ v)
    (fun u₁ u₂ v ↦ add_dotProduct u₁ u₂ v)
    (fun c u v ↦ smul_dotProduct c u v)
    (fun u v₁ v₂ ↦ dotProduct_add u v₁ v₂)
    (fun c u v ↦ dotProduct_smul c u v)

private lemma nondegenerate_dotBilin (k : ℕ) (K : Type*) [Field K] :
    (dotBilin k K).Nondegenerate := by
  classical
  have hsep : (dotBilin k K).SeparatingLeft := fun u hu ↦ by
    ext i
    have h := hu (Pi.single i (1 : K))
    simpa [dotBilin, dotProduct, Pi.single_apply] using h
  refine ⟨hsep, fun v hv ↦ hsep v fun u ↦ ?_⟩
  rw [show dotBilin k K v u = dotBilin k K u v from dotProduct_comm v u]
  exact hv u

/-- The trace dual of a column-space anticode is a column-space anticode of complementary column
dimension `m - dim U`. -/
lemma traceDual_colSpaceSubmodule (U : Submodule F (Fin m → F)) :
    ∃ U' : Submodule F (Fin m → F),
      Module.finrank F U' = m - Module.finrank F U ∧
      traceDual (colSpaceSubmodule (n := n) U) = colSpaceSubmodule (n := n) U' := by
  classical
  set U' : Submodule F (Fin m → F) := (dotBilin m F).orthogonal U
  refine ⟨U', ?_, ?_⟩
  · have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dotBilin m F) U
    rw [(nondegenerate_dotBilin m F).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    change Module.finrank F U + Module.finrank F U' = m at h
    omega
  · apply le_antisymm
    · intro B hB j u hu
      rw [mem_traceDual_iff] at hB
      let A : Matrix (Fin m) (Fin n) F := Matrix.of fun i k ↦ if k = j then u i else 0
      have hA : A ∈ colSpaceSubmodule (n := n) U := fun k ↦ by
        by_cases hk : k = j
        · have hcol : A.col k = u := by ext i; simp [A, hk]
          exact hcol ▸ hu
        · have hcol : A.col k = 0 := by ext i; simp [A, hk]
          exact hcol ▸ U.zero_mem
      have h0 := hB A hA
      have hsum : (∑ i : Fin m, ∑ k : Fin n, A i k * B i k) = u ⬝ᵥ B.col j := by
        simp only [A, Matrix.of_apply, dotProduct, Matrix.col_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
          (fun hj ↦ (hj (Finset.mem_univ _)).elim)]
        simp
      exact hsum.symm.trans h0
    · intro B hB A hA
      have hcol : ∀ j : Fin n, ∑ i : Fin m, A i j * B i j = 0 := fun j ↦ by
        simpa [dotBilin, dotProduct, Matrix.col_apply] using hB j (A.col j) (hA j)
      rw [traceBilin_apply, Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ hcol j

/-- The trace dual of a row-space anticode is a row-space anticode of complementary row dimension
`n - dim V`. -/
lemma traceDual_rowSpaceSubmodule (V : Submodule F (Fin n → F)) :
    ∃ V' : Submodule F (Fin n → F),
      Module.finrank F V' = n - Module.finrank F V ∧
      traceDual (rowSpaceSubmodule (m := m) V) = rowSpaceSubmodule (m := m) V' := by
  classical
  set V' : Submodule F (Fin n → F) := (dotBilin n F).orthogonal V
  refine ⟨V', ?_, ?_⟩
  · have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dotBilin n F) V
    rw [(nondegenerate_dotBilin n F).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    change Module.finrank F V + Module.finrank F V' = n at h
    omega
  · apply le_antisymm
    · intro B hB i v hv
      rw [mem_traceDual_iff] at hB
      let A : Matrix (Fin m) (Fin n) F := Matrix.of fun k j ↦ if k = i then v j else 0
      have hA : A ∈ rowSpaceSubmodule (m := m) V := fun k ↦ by
        by_cases hk : k = i
        · have hrow : A.row k = v := by ext j; simp [A, hk]
          exact hrow ▸ hv
        · have hrow : A.row k = 0 := by ext j; simp [A, hk]
          exact hrow ▸ V.zero_mem
      have h0 := hB A hA
      have hsum : (∑ k : Fin m, ∑ j : Fin n, A k j * B k j) = v ⬝ᵥ B.row i := by
        simp only [A, Matrix.of_apply, dotProduct, Matrix.row_apply]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
          (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
        simp
      exact hsum.symm.trans h0
    · intro B hB A hA
      rw [traceBilin_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simpa [dotBilin, dotProduct, Matrix.row_apply] using hB i (A.row i) (hA i)

end TensorAnticodes

section SingletonBound

variable {F : Type*} [Field F] {m n : ℕ}

/-- Row-puncturing Singleton bound: for any nonzero linear code `C ≤ M_{m × n}(F)`,
`dim C ≤ n * (m - matrixMinRankDist C + 1)`. -/
theorem finrank_le_mul_sub_matrixMinRankDist_add_one {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : C ≠ ⊥) : Module.finrank F C ≤ n * (m - matrixMinRankDist C + 1) := by
  set d := matrixMinRankDist C
  have hd1 : 1 ≤ d := one_le_matrixMinRankDist hC
  have hdm : d ≤ m := (matrixMinRankDist_le_min C).trans (min_le_left _ _)
  let r := m - d + 1
  have hrm : r ≤ m := by omega
  let π : C →ₗ[F] Matrix (Fin r) (Fin n) F :=
    { toFun := fun A ↦ A.1.submatrix (Fin.castLE hrm) id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : LinearMap.ker π = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨A, hA⟩ hker
    have hzero : ∀ i : Fin m, i.1 < r → A.row i = 0 := fun i hi ↦ by
      ext j
      have h0 : π ⟨A, hA⟩ = 0 := hker
      have h0ij : A.submatrix (Fin.castLE hrm) id ⟨i.1, hi⟩ j = 0 :=
        congr_fun (congr_fun h0 ⟨i.1, hi⟩) j
      simpa using h0ij
    have hr_le : A.rank ≤ d - 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      let f : {i : Fin m // r ≤ i.1} → (Fin n → F) := fun i ↦ A.row i.1
      have hspan : Submodule.span F (Set.range A.row) ≤ Submodule.span F (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i.1 < r
        · rw [hzero i hi]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨⟨i, Nat.le_of_not_lt hi⟩, rfl⟩
      refine (Submodule.finrank_mono hspan).trans ?_
      have hcard : Fintype.card {i : Fin m // r ≤ i.1} = d - 1 := by
        let e : {i : Fin m // r ≤ i.1} ≃ Fin (d - 1) :=
          { toFun := fun i ↦ ⟨i.1.1 - r, by have := i.1.2; omega⟩
            invFun := fun k ↦ ⟨⟨r + k.1, by omega⟩, by simp⟩
            left_inv := fun i ↦ by ext; simp [Nat.add_sub_cancel' i.2]
            right_inv := fun k ↦ by ext; simp }
        rw [Fintype.card_congr e, Fintype.card_fin]
      exact (finrank_range_le_card f).trans hcard.le
    by_contra hAne
    have hAne' : A ≠ 0 := fun h ↦ hAne (Subtype.ext h)
    have hle := matrixMinRankDist_le_of_ne_zero hA hAne'
    omega
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hinj)
  simpa [Module.finrank_matrix, r, mul_comm] using hle

/-- General Singleton bound without `m ≤ n`:
`dim C ≤ max m n * (min m n - matrixMinRankDist C + 1)`. -/
theorem finrank_le_max_mul_min_sub_matrixMinRankDist_add_one
    {C : Submodule F (Matrix (Fin m) (Fin n) F)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ max m n * (min m n - matrixMinRankDist C + 1) := by
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn, min_eq_left hmn]
    exact finrank_le_mul_sub_matrixMinRankDist_add_one hC
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    rw [max_eq_left hnm, min_eq_right hnm]
    let τ : Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
      { toFun := Matrix.transpose, invFun := Matrix.transpose,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let C' := C.map τ.toLinearMap
    have hC' : C' ≠ ⊥ := by
      intro h0
      obtain ⟨A, hA, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      have : Aᵀ ∈ C' := ⟨A, hA, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact hne (by rw [← Matrix.transpose_transpose A, this, Matrix.transpose_zero])
    have hd : matrixMinRankDist C' = matrixMinRankDist C := by
      apply le_antisymm
      · obtain ⟨A, hA, hne, hr⟩ := exists_rank_eq_matrixMinRankDist hC
        have hne' : Aᵀ ≠ 0 :=
          fun h ↦ hne (by rw [← Matrix.transpose_transpose A, h, Matrix.transpose_zero])
        exact hr ▸ (Matrix.rank_transpose A ▸ matrixMinRankDist_le_of_ne_zero ⟨A, hA, rfl⟩ hne')
      · obtain ⟨B, ⟨A, hA, rfl⟩, hne, hr⟩ := exists_rank_eq_matrixMinRankDist hC'
        have : A ≠ 0 := fun h ↦ hne (by simp [h])
        exact hr ▸ (Matrix.rank_transpose A ▸ matrixMinRankDist_le_of_ne_zero hA this)
    have hfin : Module.finrank F C' = Module.finrank F C :=
      (Submodule.equivMapOfInjective _ τ.injective C).symm.finrank_eq
    rw [← hfin, ← hd]
    exact finrank_le_mul_sub_matrixMinRankDist_add_one hC'

/-- Distance-form Singleton bound: for `C ≠ ⊥` and `m ≤ n`,
`matrixMinRankDist C ≤ m - (Module.finrank F C - 1) / n`. -/
theorem matrixMinRankDist_le_singleton {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : C ≠ ⊥) (hmn : m ≤ n) :
    matrixMinRankDist C ≤ m - (Module.finrank F C - 1) / n := by
  have hk1 : 1 ≤ Module.finrank F C := by
    rw [Nat.one_le_iff_ne_zero]
    exact fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have h0 : Module.finrank F C ≤ 0 := by
      have hle := Submodule.finrank_le C
      simpa [Module.finrank_matrix] using hle
    omega
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hbound := finrank_le_mul_sub_matrixMinRankDist_add_one hC
  have hdm : matrixMinRankDist C ≤ m := (matrixMinRankDist_le_min C).trans (min_le_left _ _)
  have hd1 : 1 ≤ matrixMinRankDist C := one_le_matrixMinRankDist hC
  have hdiv : (Module.finrank F C - 1) / n ≤ m - matrixMinRankDist C := by
    rw [Nat.div_le_iff_le_mul_add_pred hn1]
    have hmul : n * (m - matrixMinRankDist C + 1) = n * (m - matrixMinRankDist C) + n := by ring
    omega
  omega

end SingletonBound

end RankMetric
