module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.ConsensusSeminorm
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix `ℓ^2` Consensus Seminorm and Doubly Stochastic Spectral Contraction

The matrix `ℓ^2` consensus seminorm `Matrix.consensusL2Seminorm` on `Matrix.equalRowSumSubalgebra`,
its best constant-column approximation in the `L2Operator` norm, submultiplicativity, the quadratic
energy-dissipation identity for doubly stochastic matrices, equality with the second singular value
`(toEuclideanLin S).singularValues 1`, and the weak-connectivity contraction equivalence for doubly
stochastic matrices with strictly positive diagonal.

## Main declarations

* `Matrix.consensusL2Seminorm`: matrix `ℓ^2` consensus seminorm `‖consensusProjMatrix ι * M.1‖`,
  with `Matrix.isLeast_consensusL2Seminorm`, `Matrix.consensusL2Seminorm_eq_sInf`,
  `Matrix.instIsConsensusSeminormConsensusL2Seminorm`,
  `Matrix.consensusProjMatrix_mul_of_mem_equalRowSumSubalgebra`, and
  `Matrix.isSubmultiplicativeSeminorm_consensusL2Seminorm`.
* `Matrix.sum_sq_sub_sum_mulVec_sq_of_mem_doublyStochastic`: quadratic energy-dissipation identity
  for doubly stochastic matrices.
* `Matrix.consensusL2Seminorm_eq_secondSingularValue`: equality between `consensusL2Seminorm` and
  `(toEuclideanLin S).singularValues 1` on doubly stochastic matrices when `2 ≤ Fintype.card ι`.
* `Matrix.consensusL2Seminorm_lt_one_iff_weaklyConnected`: `consensusL2Seminorm < 1` if and only if
  the support graph is weakly connected, for doubly stochastic matrices with positive diagonal.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

private lemma consensusProjMatrix_mul_constColMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) :
    consensusProjMatrix ι * constColMatrix c = 0 := by
  ext i j
  cases isEmpty_or_nonempty ι with
  | inl _ => exact isEmptyElim i
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.mul_apply, consensusProjMatrix_apply, constColMatrix_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.zero_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]

private lemma consensusProjMatrix_mul_eq_sub_colAvg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    consensusProjMatrix ι * M =
      M - constColMatrix (fun j ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k, M k j) := by
  ext i j
  simp only [Matrix.mul_apply, consensusProjMatrix_apply, Matrix.sub_apply, constColMatrix_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

private lemma sum_sq_consensusProjMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) :
    ∑ i : ι, ((consensusProjMatrix ι *ᵥ y) i) ^ 2 =
      y ⬝ᵥ y - (consensusUnitVec ι ⬝ᵥ y) ^ 2 := by
  have h1 : (consensusProjMatrix ι *ᵥ y) ⬝ᵥ (consensusProjMatrix ι *ᵥ y) =
      ((consensusProjMatrix ι *ᵥ y) ᵥ* consensusProjMatrix ι) ⬝ᵥ y := by rw [dotProduct_mulVec]
  have h2 : (consensusProjMatrix ι *ᵥ y) ᵥ* consensusProjMatrix ι =
      (consensusProjMatrix ι)ᵀ *ᵥ (consensusProjMatrix ι *ᵥ y) :=
    (mulVec_transpose (consensusProjMatrix ι) (consensusProjMatrix ι *ᵥ y)).symm
  have h3 : (consensusProjMatrix ι)ᵀ *ᵥ (consensusProjMatrix ι *ᵥ y) =
      consensusProjMatrix ι *ᵥ y := by
    rw [transpose_consensusProjMatrix, mulVec_mulVec, consensusProjMatrix_mul_self]
  calc ∑ i : ι, ((consensusProjMatrix ι *ᵥ y) i) ^ 2
      = (consensusProjMatrix ι *ᵥ y) ⬝ᵥ (consensusProjMatrix ι *ᵥ y) := by simp [dotProduct, sq]
    _ = y ⬝ᵥ (consensusProjMatrix ι *ᵥ y) := by rw [h1, h2, h3, dotProduct_comm]
    _ = y ⬝ᵥ y - (consensusUnitVec ι ⬝ᵥ y) ^ 2 := dotProduct_consensusProjMatrix_mulVec_eq_sub y

private lemma l2_opNorm_consensusProjMatrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖consensusProjMatrix ι‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  set y : ι → ℝ := x.ofLp
  have hsq := sum_sq_consensusProjMatrix_mulVec y
  have hyy : ∑ i : ι, ‖y i‖ ^ 2 = y ⬝ᵥ y := by simp [y, dotProduct, sq]
  have hnorm : ∀ i : ι,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusProjMatrix ι) x).ofLp i‖ ^ 2 =
        ((consensusProjMatrix ι *ᵥ y) i) ^ 2 := fun i ↦ by
    rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm, hsq, hyy]
  linarith [sq_nonneg (consensusUnitVec ι ⬝ᵥ y)]

/-- The matrix `ℓ^2` consensus seminorm on `Matrix.equalRowSumSubalgebra ι`, defined as the
`L2Operator` norm of `consensusProjMatrix ι * M.1`. -/
noncomputable def consensusL2Seminorm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Seminorm ℝ (equalRowSumSubalgebra ι) :=
  Seminorm.of
    (fun M ↦ ‖consensusProjMatrix ι * M.1‖)
    (fun M₁ M₂ ↦ by rw [Subalgebra.coe_add, mul_add]; exact norm_add_le _ _)
    (fun a M ↦ by rw [SetLike.val_smul, Matrix.mul_smul, norm_smul, Real.norm_eq_abs])

/-- Definitional equation for `Matrix.consensusL2Seminorm`. -/
theorem consensusL2Seminorm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) :
    consensusL2Seminorm ι M = ‖consensusProjMatrix ι * M.1‖ := by rfl

/-- Evaluation of `Matrix.consensusL2Seminorm`. -/
@[simp, grind =]
theorem consensusL2Seminorm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) :
    consensusL2Seminorm ι M = ‖consensusProjMatrix ι * M.1‖ := by rfl

/-- Best constant-column approximation in the `L2Operator` norm: `consensusL2Seminorm ι M` is
the least `r` of the form `‖M.1 - constColMatrix c‖`. -/
theorem isLeast_consensusL2Seminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) :
    IsLeast {r : ℝ | ∃ c : ι → ℝ, r = ‖M.1 - constColMatrix c‖} (consensusL2Seminorm ι M) := by
  refine ⟨⟨fun j ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k, M.1 k j, ?_⟩, ?_⟩
  · rw [consensusL2Seminorm_apply, consensusProjMatrix_mul_eq_sub_colAvg]
  · rintro r ⟨c, rfl⟩
    rw [consensusL2Seminorm_apply,
      show consensusProjMatrix ι * M.1 = consensusProjMatrix ι * (M.1 - constColMatrix c) by
        rw [mul_sub, consensusProjMatrix_mul_constColMatrix, sub_zero]]
    calc ‖consensusProjMatrix ι * (M.1 - constColMatrix c)‖
        ≤ ‖consensusProjMatrix ι‖ * ‖M.1 - constColMatrix c‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖M.1 - constColMatrix c‖ :=
          mul_le_mul_of_nonneg_right l2_opNorm_consensusProjMatrix_le_one (norm_nonneg _)
      _ = ‖M.1 - constColMatrix c‖ := one_mul _

/-- Infimum characterization of `Matrix.consensusL2Seminorm`. -/
theorem consensusL2Seminorm_eq_sInf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : equalRowSumSubalgebra ι) :
    consensusL2Seminorm ι M = sInf {r : ℝ | ∃ c : ι → ℝ, r = ‖M.1 - constColMatrix c‖} :=
  (isLeast_consensusL2Seminorm M).csInf_eq.symm

/-- `Matrix.consensusL2Seminorm ι` is a consensus seminorm. -/
instance instIsConsensusSeminormConsensusL2Seminorm {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsConsensusSeminorm (consensusL2Seminorm ι) where
  eq_zero_iff M := by
    rw [consensusL2Seminorm_apply, norm_eq_zero]
    refine ⟨fun h ↦ ⟨fun j ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ k, M.1 k j, ?_⟩, ?_⟩
    · have hsub := consensusProjMatrix_mul_eq_sub_colAvg M.1
      rw [h] at hsub; exact sub_eq_zero.mp hsub.symm
    · rintro ⟨c, hc⟩; rw [hc, consensusProjMatrix_mul_constColMatrix]

/-- For any matrix `M` with equal row sums, `consensusProjMatrix ι * M * consensusProjMatrix ι =
consensusProjMatrix ι * M`. -/
theorem consensusProjMatrix_mul_of_mem_equalRowSumSubalgebra {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M ∈ equalRowSumSubalgebra ι) :
    consensusProjMatrix ι * M * consensusProjMatrix ι = consensusProjMatrix ι * M := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    obtain ⟨r, hr⟩ := mem_equalRowSumSubalgebra_iff_exists_rowSum.mp hM
    have hMPi : M * consensusProjMatrix ι =
        M - constColMatrix (fun _ ↦ (Fintype.card ι : ℝ)⁻¹ * r) := by
      ext i j
      simp only [Matrix.mul_apply, consensusProjMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hr i, Matrix.sub_apply, constColMatrix_apply]
      ring
    rw [Matrix.mul_assoc, hMPi, mul_sub, consensusProjMatrix_mul_constColMatrix, sub_zero]

/-- `Matrix.consensusL2Seminorm ι` is submultiplicative on `Matrix.equalRowSumSubalgebra ι`. -/
theorem isSubmultiplicativeSeminorm_consensusL2Seminorm {ι : Type*} [Fintype ι]
    [DecidableEq ι] : IsSubmultiplicativeSeminorm (consensusL2Seminorm ι) := by
  rw [isSubmultiplicativeSeminorm_def]
  intro M₁ M₂
  rw [consensusL2Seminorm_apply, consensusL2Seminorm_apply, consensusL2Seminorm_apply,
    Subalgebra.coe_mul]
  have hmul : consensusProjMatrix ι * (M₁.1 * M₂.1) =
      (consensusProjMatrix ι * M₁.1) * (consensusProjMatrix ι * M₂.1) := by
    calc consensusProjMatrix ι * (M₁.1 * M₂.1)
        = (consensusProjMatrix ι * M₁.1) * M₂.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (consensusProjMatrix ι * M₁.1 * consensusProjMatrix ι) * M₂.1 := by
          rw [consensusProjMatrix_mul_of_mem_equalRowSumSubalgebra M₁.2]
      _ = (consensusProjMatrix ι * M₁.1) * (consensusProjMatrix ι * M₂.1) :=
          Matrix.mul_assoc _ _ _
  rw [hmul]
  exact Matrix.l2_opNorm_mul _ _

/-- Energy-dissipation identity for doubly stochastic matrices:
`∑ i, x i ^ 2 - ∑ i, (S *ᵥ x) i ^ 2 = (1 / 2) * ∑ i, ∑ j, ∑ k, S i j * S i k * (x j - x k) ^ 2`. -/
theorem sum_sq_sub_sum_mulVec_sq_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) (x : ι → ℝ) :
    (∑ i, x i ^ 2) - (∑ i, (S *ᵥ x) i ^ 2) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, ∑ k, S i j * S i k * (x j - x k) ^ 2 := by
  have hinner : ∀ i : ι, ∑ j, ∑ k, S i j * S i k * (x j - x k) ^ 2 =
      2 * (∑ j, S i j * x j ^ 2) - 2 * ((S *ᵥ x) i) ^ 2 := fun i ↦ by
    have hexp : ∑ j, ∑ k, S i j * S i k * (x j - x k) ^ 2 =
        ∑ j, ∑ k, ((S i j * x j ^ 2) * S i k - 2 * ((S i j * x j) * (S i k * x k)) +
          S i j * (S i k * x k ^ 2)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : ∑ j, ∑ k, (S i j * x j ^ 2) * S i k = ∑ j, S i j * x j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hS i, mul_one]
    have h2 : ∑ j, ∑ k, 2 * ((S i j * x j) * (S i k * x k)) = 2 * ((S *ᵥ x) i) ^ 2 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; simp only [mulVec, dotProduct]; ring
    have h3 : ∑ j, ∑ k, S i j * (S i k * x k ^ 2) = ∑ k, S i k * x k ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hS i, one_mul]
    rw [hexp]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]; ring
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∑ j : ι, ∑ i : ι, S i j * x j ^ 2 = ∑ j : ι, x j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hS j, one_mul]
  rw [hcol]; ring

private lemma singularValues_toEuclideanLin_eq_sqrt_eigenvalues₀ {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (i : Fin (Fintype.card ι)) :
    (toEuclideanLin A).singularValues i =
      √((isHermitian_conjTranspose_mul_self A).eigenvalues₀ i) := by
  rw [LinearMap.singularValues_fin (toEuclideanLin A) finrank_euclideanSpace i]
  have hsym : (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin A = toEuclideanLin (Aᴴ * A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A, ← Matrix.toLpLin_mul_same]
  have heig : (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvalues
      finrank_euclideanSpace = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ :=
    (LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff
      (toEuclideanLin A).isSymmetric_adjoint_comp_self finrank_euclideanSpace
      (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A))
      finrank_euclideanSpace).mpr (by rw [hsym])
  rw [heig]

private lemma eigenvectorBasis_dotProduct_self_fin {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (k : Fin (Fintype.card α)) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
    (hM.eigenvectorBasis (e k) : α → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis (e k)) = 1 := by
  intro e
  have h : ‖hM.eigenvectorBasis (e k)‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 (e k), one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [dotProduct, sq] using h

private lemma sort_zero_cons_ge {s : Multiset ℝ} (hs : ∀ b ∈ s, 0 ≤ b) :
    (0 ::ₘ s).sort (· ≥ ·) = s.sort (· ≥ ·) ++ [0] := by
  refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort (0 ::ₘ s) (· ≥ ·)) ?_ ?_
  · refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort s (· ≥ ·),
      List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy; rw [Multiset.mem_sort] at hx; exact hy ▸ hs x hx
  · have hperm : List.Perm ((0 ::ₘ s).sort (· ≥ ·)) (0 :: s.sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      exact congrArg (0 ::ₘ ·) (Multiset.sort_eq s (· ≥ ·)).symm
    exact hperm.trans (List.perm_append_singleton 0 (s.sort (· ≥ ·))).symm

private lemma charpoly_conj_eq {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (hcard : Fintype.card α = Fintype.card ι)
    (A : Matrix ι ι ℝ) (Q : Matrix ι α ℝ) (hQ : Q * Qᵀ = 1) :
    A.charpoly = (Qᵀ * A * Q).charpoly := by
  have hcomm : ((A * Q) * Qᵀ).charpoly = (Qᵀ * (A * Q)).charpoly := by
    have h := Matrix.charpoly_mul_comm' (A * Q) Qᵀ
    rw [hcard] at h
    exact (Polynomial.isRegular_X_pow (Fintype.card ι)).left.eq_iff.mp h
  calc A.charpoly = (A * (Q * Qᵀ)).charpoly := by rw [hQ, Matrix.mul_one]
    _ = ((A * Q) * Qᵀ).charpoly := by rw [Matrix.mul_assoc]
    _ = (Qᵀ * (A * Q)).charpoly := hcomm
    _ = (Qᵀ * A * Q).charpoly := by rw [Matrix.mul_assoc]

private lemma charpoly_eq_sub_mul_reduced {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (hcard : Fintype.card (Unit ⊕ κ) = Fintype.card ι) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) {A : Matrix ι ι ℝ} (hAsymm : Aᵀ = A) {d : ℝ}
    (hAr : A *ᵥ consensusUnitVec ι = d • consensusUnitVec ι) :
    A.charpoly = (Polynomial.X - Polynomial.C d) * (Rᵀ * A * R).charpoly := by
  set r : ι → ℝ := consensusUnitVec ι
  let Q : Matrix ι (Unit ⊕ κ) ℝ := Matrix.of fun i ↦ Sum.elim (fun _ ↦ r i) (R i)
  have hQ_inl : ∀ (y : ι) (u : Unit), Q y (Sum.inl u) = r y := fun _ _ ↦ rfl
  have hQ_inr : ∀ (y : ι) (j : κ), Q y (Sum.inr j) = R y j := fun _ _ ↦ rfl
  have hQQt : Q * Qᵀ = 1 := by
    ext i₁ i₂
    have hmul : (R * Rᵀ) i₁ i₂ = consensusProjMatrix ι i₁ i₂ :=
      congrFun (congrFun hR.mul_transpose i₁) i₂
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, hQ_inl, hQ_inr]
    have hsumR : ∑ j : κ, R i₁ j * R i₂ j = (R * Rᵀ) i₁ i₂ := by simp [Matrix.mul_apply]
    rw [hsumR, hmul, consensusProjMatrix_eq_one_sub_vecMulVec]
    simp [r, vecMulVec_apply, consensusUnitVec_apply]
  have hchar : A.charpoly = (Qᵀ * A * Q).charpoly := charpoly_conj_eq hcard A Q hQQt
  have hrA : ∀ x : ι, (∑ y : ι, r y * A y x) = d * r x := fun x ↦ by
    have h1 : (Aᵀ *ᵥ r) x = (A *ᵥ r) x := by rw [hAsymm]
    simpa [mulVec, dotProduct, mul_comm] using h1.trans (congrFun hAr x)
  have hAr_pt : ∀ y : ι, (∑ x : ι, A y x * r x) = d * r y := fun y ↦ congrFun hAr y
  have hQAQ : Qᵀ * A * Q =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ d) 0 0 (Rᵀ * A * R) := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rcases a with u | j <;> rcases b with v | k
    · rw [Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.of_apply, hQ_inl, hrA, mul_assoc, ← Finset.mul_sum]
      have hrr : (∑ x : ι, r x * r x) = 1 := consensusUnitVec_dotProduct_self (ι := ι)
      rw [hrr, mul_one]
    · rw [Matrix.fromBlocks_apply₁₂]
      simp only [Matrix.zero_apply, hQ_inl, hQ_inr, hrA, mul_assoc, ← Finset.mul_sum]
      have hrk : (∑ x : ι, r x * R x k) = 0 := hR.dotProduct_consensusUnitVec_col k
      rw [hrk, mul_zero]
    · rw [Matrix.fromBlocks_apply₂₁]
      simp only [Matrix.zero_apply, hQ_inl, hQ_inr, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hAr_pt, mul_left_comm, ← Finset.mul_sum]
      have hjr : (∑ y : ι, R y j * r y) = 0 := by
        dsimp only [r]; simpa [dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col j
      rw [hjr, mul_zero]
    · rw [Matrix.fromBlocks_apply₂₂]
      simp only [hQ_inr, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hchar, hQAQ, Matrix.charpoly_fromBlocks_zero₁₂]
  congr 1
  have hdiag : Matrix.of (fun (_ _ : Unit) ↦ d) = Matrix.diagonal (fun _ : Unit ↦ d) := by
    ext ⟨⟩ ⟨⟩; rfl
  rw [hdiag, Matrix.charpoly_diagonal, Fintype.prod_unique]

private lemma triple_sum_nonneg_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hS)
      (nonneg_of_mem_doublyStochastic hS)) (sq_nonneg _)

private lemma triple_term_eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) (v : ι → ℝ)
    (hsum : ∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2 = 0) (i j k : ι) :
    S i j * S i k * (v j - v k) ^ 2 = 0 := by
  have hnn : ∀ a b c : ι, 0 ≤ S a b * S a c * (v b - v c) ^ 2 := fun a b c ↦
    mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hS)
      (nonneg_of_mem_doublyStochastic hS)) (sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn i' _ _).mp
    hsum i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    Finset.sum_nonneg fun _ _ ↦ hnn i j' _).mp hi j (Finset.mem_univ j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hnn i j k').mp hj k (Finset.mem_univ k)

/-- For a doubly stochastic matrix `S` on an index type of cardinality at least `2`,
`consensusL2Seminorm` equals the second singular value `(toEuclideanLin S).singularValues 1`. -/
theorem consensusL2Seminorm_eq_secondSingularValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hcard : 2 ≤ Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) :
    consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) =
      (toEuclideanLin S).singularValues 1 := by
  let B₂ : Matrix ι ι ℝ := Sᴴ * S
  let B₁ : Matrix ι ι ℝ := (consensusProjMatrix ι * S)ᴴ * (consensusProjMatrix ι * S)
  have hB₂ : B₂.IsHermitian := isHermitian_conjTranspose_mul_self S
  have hB₁ : B₁.IsHermitian := isHermitian_conjTranspose_mul_self (consensusProjMatrix ι * S)
  have hnorm : consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) =
      (toEuclideanLin (consensusProjMatrix ι * S)).singularValues 0 := by
    rw [consensusL2Seminorm_apply, doublyStochastic.coe_toEqualRowSum, Matrix.l2_opNorm_def]
    exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero _
  have hsing₁ : (toEuclideanLin (consensusProjMatrix ι * S)).singularValues 0 =
      √(hB₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
    singularValues_toEuclideanLin_eq_sqrt_eigenvalues₀ (consensusProjMatrix ι * S)
      ⟨0, Fintype.card_pos⟩
  have hsing₂ : (toEuclideanLin S).singularValues 1 =
      √(hB₂.eigenvalues₀ ⟨1, by omega⟩) :=
    singularValues_toEuclideanLin_eq_sqrt_eigenvalues₀ S ⟨1, by omega⟩
  rw [hnorm, hsing₁, hsing₂]
  congr 1
  set r : ι → ℝ := consensusUnitVec ι
  have hSr : S *ᵥ r = r := by
    have h1 : S *ᵥ (1 : ι → ℝ) = 1 := mulVec_one_of_mem_doublyStochastic hS
    dsimp only [r]; rw [consensusUnitVec_def, mulVec_smul]; exact congrArg (_ • ·) h1
  have hStr : Sᵀ *ᵥ r = r := by
    have h1 : Sᵀ *ᵥ (1 : ι → ℝ) = 1 := by
      rw [mulVec_transpose, one_vecMul_of_mem_doublyStochastic hS]
    dsimp only [r]; rw [consensusUnitVec_def, mulVec_smul]; exact congrArg (_ • ·) h1
  have hB₂_eq : B₂ = Sᵀ * S := by simp [B₂, conjTranspose_eq_transpose_of_trivial]
  have hB₂r : B₂ *ᵥ r = r := by rw [hB₂_eq, ← mulVec_mulVec, hSr, hStr]
  have hB₁_eq : B₁ = B₂ - vecMulVec r r := by
    have h1 : B₁ = Sᵀ * consensusProjMatrix ι * S := by
      simp only [B₁, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_consensusProjMatrix]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (consensusProjMatrix ι),
        consensusProjMatrix_mul_self, ← Matrix.mul_assoc]
    have h2 : Sᵀ * vecMulVec r r * S = vecMulVec r r := by
      ext i j
      have hrow : (∑ a : ι, Sᵀ i a * r a) = r i := congrFun hStr i
      have hcol : (∑ b : ι, r b * S b j) = r j := by
        rw [← congrFun hStr j]; simp [mulVec, dotProduct, mul_comm]
      calc (Sᵀ * vecMulVec r r * S) i j
          = ∑ b : ι, (∑ a : ι, Sᵀ i a * (r a * r b)) * S b j := by
            simp [Matrix.mul_apply, vecMulVec_apply]
        _ = ∑ b : ι, (∑ a : ι, Sᵀ i a * r a) * r b * S b j := by
            refine Finset.sum_congr rfl fun b _ ↦ congrArg (· * S b j) ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
        _ = r i * ∑ b : ι, r b * S b j := by simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
        _ = vecMulVec r r i j := by rw [hcol, vecMulVec_apply]
    rw [h1, consensusProjMatrix_eq_one_sub_vecMulVec, mul_sub, sub_mul, Matrix.mul_one, h2, hB₂_eq]
  obtain ⟨R, hR⟩ := exists_isDisagreementBasis (ι := ι)
  let Mred : Matrix (Fin (Fintype.card ι - 1)) (Fin (Fintype.card ι - 1)) ℝ := Rᵀ * B₂ * R
  have hMred : Mred.IsHermitian := isHermitian_reducedMatrix hB₂ R
  have hred_eq : Rᵀ * B₁ * R = Mred := by
    have hRrrR : Rᵀ * vecMulVec r r * R = 0 := by
      ext j k
      have hj : (∑ x : ι, R x j * r x) = 0 := by
        dsimp only [r]; simpa [dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col j
      calc (Rᵀ * vecMulVec r r * R) j k
          = (∑ x : ι, R x j * r x) * (∑ y : ι, r y * R y k) := by
            simp [Matrix.mul_apply, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hj, zero_mul]
    rw [hB₁_eq, Matrix.mul_sub, Matrix.sub_mul, hRrrR, sub_zero]
  have hsum_card : Fintype.card (Unit ⊕ Fin (Fintype.card ι - 1)) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  have hcp₂ : B₂.charpoly = (Polynomial.X - Polynomial.C 1) * Mred.charpoly :=
    charpoly_eq_sub_mul_reduced hsum_card hR (isHermitian_iff_isSymm.mp hB₂) (by simpa using hB₂r)
  have hB₁r : B₁ *ᵥ r = (0 : ℝ) • r := by
    have hrr : vecMulVec r r *ᵥ r = r := by
      ext i
      have h1 : (∑ j : ι, r j * r j) = 1 := consensusUnitVec_dotProduct_self (ι := ι)
      simp [mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, h1]
    rw [hB₁_eq, sub_mulVec, hB₂r, hrr, sub_self, zero_smul]
  have hcp₁ : B₁.charpoly = (Polynomial.X - Polynomial.C 0) * Mred.charpoly := by
    rw [← hred_eq]
    exact charpoly_eq_sub_mul_reduced hsum_card hR (isHermitian_iff_isSymm.mp hB₁) hB₁r
  have hroots₂ : B₂.charpoly.roots = 1 ::ₘ Mred.charpoly.roots := by
    rw [hcp₂, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (Matrix.charpoly_monic Mred).ne_zero), Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hroots₁ : B₁.charpoly.roots = 0 ::ₘ Mred.charpoly.roots := by
    rw [hcp₁, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
      (Matrix.charpoly_monic Mred).ne_zero), Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hMred_roots : Mred.charpoly.roots = Multiset.map hMred.eigenvalues₀ Finset.univ.val := by
    simpa [Function.comp_def] using hMred.roots_charpoly_eq_eigenvalues₀
  have hbounds : ∀ k : Fin (Fintype.card (Fin (Fintype.card ι - 1))),
      0 ≤ hMred.eigenvalues₀ k ∧ hMred.eigenvalues₀ k ≤ 1 := fun k ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (Fintype.card ι - 1))))
    let v : Fin (Fintype.card ι - 1) → ℝ := ⇑(hMred.eigenvectorBasis (e k))
    have hvv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self_fin hMred k
    have heig_val : hMred.eigenvalues₀ k = v ⬝ᵥ (Mred *ᵥ v) := by
      have hmv : Mred *ᵥ v = hMred.eigenvalues₀ k • v := by
        simpa [v, e, IsHermitian.eigenvalues] using hMred.mulVec_eigenvectorBasis (e k)
      rw [hmv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have hquad : v ⬝ᵥ (Mred *ᵥ v) = ∑ i, (S *ᵥ (R *ᵥ v)) i ^ 2 := by
      calc v ⬝ᵥ (Mred *ᵥ v)
          = (R *ᵥ v) ⬝ᵥ ((Sᵀ * S) *ᵥ (R *ᵥ v)) := by
            rw [show Mred = Rᵀ * B₂ * R from rfl, hB₂_eq, Matrix.mul_assoc, ← mulVec_mulVec,
              ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
        _ = (S *ᵥ (R *ᵥ v)) ⬝ᵥ (S *ᵥ (R *ᵥ v)) := by
            rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
        _ = ∑ i, (S *ᵥ (R *ᵥ v)) i ^ 2 := by simp [dotProduct, sq]
    have hsub := sum_sq_sub_sum_mulVec_sq_of_mem_doublyStochastic hS (R *ᵥ v)
    have hsub_nn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (triple_sum_nonneg_of_mem_doublyStochastic hS (R *ᵥ v))
    have hRv : ∑ i, (R *ᵥ v) i ^ 2 = 1 := by
      simpa [dotProduct, sq] using (hR.dotProduct_mulVec_self v).trans hvv
    rw [heig_val, hquad]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, by linarith⟩
  have hmem_bounds : ∀ b ∈ Mred.charpoly.roots, 0 ≤ b ∧ b ≤ 1 := by
    rw [hMred_roots]; intro b hb; obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hb; exact hbounds k
  have hsort₂ : (B₂.charpoly.roots.map id).sort (· ≥ ·) =
      1 :: Mred.charpoly.roots.sort (· ≥ ·) := by
    rw [Multiset.map_id, hroots₂]
    exact Multiset.sort_cons 1 Mred.charpoly.roots (· ≥ ·) fun b hb ↦ (hmem_bounds b hb).2
  have hsort₁ : (B₁.charpoly.roots.map id).sort (· ≥ ·) =
      Mred.charpoly.roots.sort (· ≥ ·) ++ [0] := by
    rw [Multiset.map_id, hroots₁]; exact sort_zero_cons_ge fun b hb ↦ (hmem_bounds b hb).1
  have hlist₂ : List.ofFn hB₂.eigenvalues₀ = 1 :: Mred.charpoly.roots.sort (· ≥ ·) := by
    simpa using (hB₂.sort_roots_charpoly_eq_eigenvalues₀).symm.trans hsort₂
  have hlist₁ : List.ofFn hB₁.eigenvalues₀ = Mred.charpoly.roots.sort (· ≥ ·) ++ [0] := by
    simpa using (hB₁.sort_roots_charpoly_eq_eigenvalues₀).symm.trans hsort₁
  have hlen : 0 < (Mred.charpoly.roots.sort (· ≥ ·)).length := by
    have hlen_eq : (Mred.charpoly.roots.sort (· ≥ ·)).length = Fintype.card ι - 1 := by
      simp [hMred_roots]
    omega
  have h1 : hB₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (Mred.charpoly.roots.sort (· ≥ ·))[0] := by
    have hget : (List.ofFn hB₁.eigenvalues₀)[0]'(by
        simp only [List.length_ofFn]; exact Fintype.card_pos) =
        hB₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := List.getElem_ofFn ..
    rw [← hget]; simp_rw [hlist₁]; exact List.getElem_append_left hlen
  have h2 : hB₂.eigenvalues₀ ⟨1, by omega⟩ =
      (Mred.charpoly.roots.sort (· ≥ ·))[0] := by
    have hget : (List.ofFn hB₂.eigenvalues₀)[1]'(by simp only [List.length_ofFn]; omega) =
        hB₂.eigenvalues₀ ⟨1, by omega⟩ := List.getElem_ofFn ..
    rw [← hget]; simp_rw [hlist₂]; rfl
  exact h1.trans h2.symm

private lemma consensusProjMatrix_mul_norm_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) (v : ι → ℝ) :
    (v ⬝ᵥ v) - ∑ i, ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 =
      (2 : ℝ)⁻¹ * (∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2) +
        (consensusUnitVec ι ⬝ᵥ v) ^ 2 := by
  set y : ι → ℝ := S *ᵥ v
  have hPi : ∑ i, ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 =
      y ⬝ᵥ y - (consensusUnitVec ι ⬝ᵥ y) ^ 2 := by
    rw [← mulVec_mulVec]; exact sum_sq_consensusProjMatrix_mulVec y
  have hdot : consensusUnitVec ι ⬝ᵥ y = consensusUnitVec ι ⬝ᵥ v := by
    have h1 : Sᵀ *ᵥ (1 : ι → ℝ) = 1 := by
      rw [mulVec_transpose, one_vecMul_of_mem_doublyStochastic hS]
    have hStr : Sᵀ *ᵥ consensusUnitVec ι = consensusUnitVec ι := by
      rw [consensusUnitVec_def, mulVec_smul]; exact congrArg (_ • ·) h1
    rw [dotProduct_mulVec, ← mulVec_transpose, hStr]
  have hsub := sum_sq_sub_sum_mulVec_sq_of_mem_doublyStochastic hS v
  have hvv : ∑ i, v i ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
  have hyy : ∑ i, y i ^ 2 = y ⬝ᵥ y := by simp [y, dotProduct, sq]
  rw [hPi, hdot, ← hyy, ← hvv]; linarith

/-- Every doubly stochastic matrix has `consensusL2Seminorm ≤ 1`. -/
theorem consensusL2Seminorm_doublyStochastic_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) :
    consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) ≤ 1 := by
  rw [consensusL2Seminorm_apply, doublyStochastic.coe_toEqualRowSum,
    ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  set v : ι → ℝ := x.ofLp
  have hnorm : ∀ i : ι,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusProjMatrix ι * S) x).ofLp i‖ ^ 2 =
        ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 := fun i ↦ by
    rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  have hvv : ∑ i : ι, ‖v i‖ ^ 2 = v ⬝ᵥ v := by simp [v, dotProduct, sq]
  simp_rw [hnorm, hvv]
  have hid := consensusProjMatrix_mul_norm_sq_eq hS v
  have hnn : 0 ≤ (2 : ℝ)⁻¹ * (∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2) +
      (consensusUnitVec ι ⬝ᵥ v) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (triple_sum_nonneg_of_mem_doublyStochastic hS v))
      (sq_nonneg _)
  linarith

/-- A doubly stochastic matrix with strictly positive diagonal has `consensusL2Seminorm < 1` if
and only if its undirected support graph is weakly connected. -/
theorem consensusL2Seminorm_lt_one_iff_weaklyConnected {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S ∈ doublyStochastic ℝ ι) (hdiag : ∀ i, 0 < S i i) :
    consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) < 1 ↔
      ∀ i j : ι, Relation.ReflTransGen (fun u v ↦ 0 < S v u ∨ 0 < S u v) i j := by
  let R : ι → ι → Prop := fun u v ↦ 0 < S v u ∨ 0 < S u v
  constructor
  · intro hlt
    by_contra hnot; push Not at hnot
    obtain ⟨i₀, j₀, hij₀⟩ := hnot
    classical
    let C : Finset ι := Finset.univ.filter (fun j ↦ Relation.ReflTransGen R i₀ j)
    have hi₀C : i₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Relation.ReflTransGen.refl⟩
    have hj₀C : j₀ ∉ C := fun h ↦ hij₀ (Finset.mem_filter.mp h).2
    let w : ι → ℝ := fun i ↦ if i ∈ C then 1 else 0
    let v : ι → ℝ := consensusProjMatrix ι *ᵥ w
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨c, hc⟩ := (consensusProjMatrix_mulVec_eq_zero_iff w).mp hv0
      have h1 : (1 : ℝ) = c := by simpa [w, hi₀C] using congrFun hc i₀
      have h0 : (0 : ℝ) = c := by simpa [w, hj₀C] using congrFun hc j₀
      linarith
    have hrv : consensusUnitVec ι ⬝ᵥ v = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix,
        consensusProjMatrix_mulVec_consensusUnitVec, zero_dotProduct]
    have htrip : ∀ i j k : ι, S i j * S i k * (v j - v k) ^ 2 = 0 := fun i j k ↦ by
      by_cases hij : S i j = 0
      · simp [hij]
      · by_cases hik : S i k = 0
        · simp [hik]
        · have hij_pos : 0 < S i j :=
            lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hS) (Ne.symm hij)
          have hik_pos : 0 < S i k :=
            lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hS) (Ne.symm hik)
          have hjkC : j ∈ C ↔ k ∈ C := by
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ (h.trans (.single (Or.inl hij_pos))).trans (.single (Or.inr hik_pos)),
              fun h ↦ (h.trans (.single (Or.inl hik_pos))).trans (.single (Or.inr hij_pos))⟩
          have hvjk : v j = v k := by simp only [v, consensusProjMatrix_mulVec_apply, w, hjkC]
          simp [hvjk]
    have hid := consensusProjMatrix_mul_norm_sq_eq hS v
    have hsum0 : ∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ htrip i j k
    rw [hsum0, mul_zero, hrv] at hid
    let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦
      hv_ne (by simpa [x] using congrArg (EuclideanSpace.equiv ι ℝ) hx0)
    have hnorm_eq : ‖(EuclideanSpace.equiv ι ℝ).symm ((consensusProjMatrix ι * S) *ᵥ x)‖ =
        ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      have hvv : ∑ i : ι, ‖x.ofLp i‖ ^ 2 = v ⬝ᵥ v := by simp [x, dotProduct, sq]
      have hlhs : ∑ i : ι, ‖((EuclideanSpace.equiv ι ℝ).symm
          ((consensusProjMatrix ι * S) *ᵥ x)).ofLp i‖ ^ 2 =
          ∑ i : ι, ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 := by simp [x, Real.norm_eq_abs]
      rw [hvv, hlhs]; linarith
    have hop := Matrix.l2_opNorm_mulVec (consensusProjMatrix ι * S) x
    rw [hnorm_eq, ← doublyStochastic.coe_toEqualRowSum hS,
      ← consensusL2Seminorm_apply (doublyStochastic.toEqualRowSum hS)] at hop
    have hle1 : 1 ≤ consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) :=
      le_of_mul_le_mul_right (by simpa using hop) hx_pos
    linarith
  · intro hconn
    by_contra hge; push Not at hge
    have heq1 : consensusL2Seminorm ι (doublyStochastic.toEqualRowSum hS) = 1 :=
      le_antisymm (consensusL2Seminorm_doublyStochastic_le_one hS) hge
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusProjMatrix ι * S)
    have hTnorm : ‖T‖ = 1 := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]; simpa [consensusL2Seminorm_apply] using heq1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hnontriv : Nontrivial (EuclideanSpace ℝ ι) :=
      ⟨⟨PiLp.single 2 i₀ (1 : ℝ), 0, fun h ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ ι ↦ z i₀) h; simp at this⟩⟩
    obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
    have hx1 : ‖x‖ = 1 := by simpa using hx_mem
    have hTx1 : ‖T x‖ = 1 := by
      refine le_antisymm ((T.le_opNorm x).trans_eq (by rw [hTnorm, hx1, mul_one])) ?_
      rw [← hTnorm]
      refine T.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hys : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
        have hle : ‖T (‖y‖⁻¹ • y)‖ ≤ ‖T x‖ := hx_max hys
        rw [map_smul, norm_smul, norm_inv, norm_norm] at hle
        exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr hy0)).mp hle).trans_eq (mul_comm _ _)
    let v : ι → ℝ := x.ofLp
    have hvv : v ⬝ᵥ v = 1 := by
      have h : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [v, dotProduct, sq] using h
    have hTv : ∑ i, ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 = 1 := by
      have h : ‖T x‖ ^ 2 = 1 := by rw [hTx1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h
      have hnorm : ∀ i : ι, ‖(T x).ofLp i‖ ^ 2 = ((consensusProjMatrix ι * S) *ᵥ v) i ^ 2 :=
        fun i ↦ by rw [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm] at h; exact h
    have hid := consensusProjMatrix_mul_norm_sq_eq hS v
    rw [hvv, hTv, sub_self] at hid
    have hsum_nn := triple_sum_nonneg_of_mem_doublyStochastic hS v
    have hsum_zero : ∑ i, ∑ j, ∑ k, S i j * S i k * (v j - v k) ^ 2 = 0 := by
      linarith [sq_nonneg (consensusUnitVec ι ⬝ᵥ v)]
    have hrv_zero : consensusUnitVec ι ⬝ᵥ v = 0 :=
      sq_eq_zero_iff.mp (by linarith : (consensusUnitVec ι ⬝ᵥ v) ^ 2 = 0)
    have hterm_zero := triple_term_eq_zero_of_sum_eq_zero hS v hsum_zero
    have hadj : ∀ a b : ι, R a b → v a = v b := fun a b hab ↦ by
      rcases hab with hba | hab
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (hterm_zero b a b)).resolve_left (mul_pos hba (hdiag b)).ne'))
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (hterm_zero a a b)).resolve_left (mul_pos (hdiag a) hab).ne'))
    have hconst : ∀ i j : ι, v i = v j := fun i j ↦ by
      induction hconn i j using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hadj_step _ ih => exact (hadj _ _ hadj_step).trans ih
    have hsum_v : ∑ i : ι, v i = 0 := by
      rw [dotProduct_consensusUnitVec_eq_div, div_eq_zero_iff] at hrv_zero
      exact hrv_zero.resolve_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hv0 : ∀ i : ι, v i = 0 := fun i ↦ by
      have hmul : (Fintype.card ι : ℝ) * v i = 0 := by
        calc (Fintype.card ι : ℝ) * v i
            = ∑ _j : ι, v i := by simp
          _ = ∑ j : ι, v j := Finset.sum_congr rfl fun j _ ↦ hconst i j
          _ = 0 := hsum_v
      exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hvv0 : v ⬝ᵥ v = 0 := by simp [dotProduct, hv0]
    linarith

end Matrix
