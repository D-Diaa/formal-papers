/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.EigenvalueSubspaceContinuity.Projector
public import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamard
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Symmetric Matrix Inner-Product Space Extensions and Ascending Eigenvalue API

Frobenius inner-product extensions for the canonical real symmetric matrix space
`Matrix.SymMatrix` (from `PaperLib.Geometry.Riemannian.PositiveDefiniteHadamard`),
rank-one symmetric outer products `Matrix.rankOneSymMatrix`, ascending eigenvalue functions
`Matrix.eigValInc`, global `1`-Lipschitz continuity (`Matrix.lipschitzWith_one_eigValInc`) via
Hoffman–Wielandt, eigenbasis extension for multiplicity-`m` eigenspaces, and diagonal symmetric
matrices `Matrix.diagSymMatrix`.

## Main declarations

- `Matrix.SymMatrix.val_sum`, `Matrix.SymMatrix.isHermitian`, `Matrix.SymMatrix.inner_eq`,
  `Matrix.SymMatrix.norm_sq_eq`, `Matrix.continuous_symMatrix_val`.
- `Matrix.rankOneSymMatrix`, `Matrix.inner_rankOneSymMatrix`,
  `Matrix.rankOneSymMatrix_toEuclideanLin_apply`, `Matrix.norm_rankOneSymMatrix_sq`,
  `Matrix.continuous_rankOneSymMatrix`.
- `Matrix.eigValInc`, `Matrix.lipschitzWith_one_eigValInc`, `Matrix.continuous_eigValInc`.
- `Matrix.diagSymMatrix`, `Matrix.eigValInc_diagSymMatrix`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Real

namespace Matrix

section SymMatrixSpace

@[simp]
theorem SymMatrix.val_sum {α : Type*} {ι : Type*} (s : Finset ι) (f : ι → SymMatrix α) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymMatrix.val_add, ih]

/-- Hermiticity witness for a real symmetric matrix `A : SymMatrix α`. -/
theorem SymMatrix.isHermitian {α : Type*} (A : SymMatrix α) : A.val.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr A.isSymm

/-- Entrywise Frobenius inner-product formula on `SymMatrix α`. -/
theorem SymMatrix.inner_eq {α : Type*} [Fintype α] (A B : SymMatrix α) :
    ⟪A, B⟫_ℝ = ∑ i : α, ∑ j : α, A.val i j * B.val i j := by
  rw [SymMatrix.inner_eq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show B.val j i = B.val i j from congrFun (congrFun B.isSymm.eq i) j]

/-- Squared Frobenius norm as a double sum of squared matrix entries on `SymMatrix α`. -/
theorem SymMatrix.norm_sq_eq {α : Type*} [Fintype α] (A : SymMatrix α) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : α, A.val i j ^ 2 :=
  SymMatrix.norm_sq_eq_sum_sq A

/-- Continuity of the matrix-entry inclusion `SymMatrix α → Matrix α α ℝ`. -/
theorem continuous_symMatrix_val {α : Type*} [Fintype α] :
    Continuous (SymMatrix.val : SymMatrix α → Matrix α α ℝ) :=
  SymMatrix.continuous_val

/-- Rank-one symmetric matrix `v ⊗ v` (`Matrix.vecMulVec v v`) in `SymMatrix (Fin n)`. -/
def rankOneSymMatrix {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : SymMatrix (Fin n) :=
  ⟨Matrix.vecMulVec v.ofLp v.ofLp,
    Matrix.IsSymm.ext fun i j ↦ mul_comm (v.ofLp j) (v.ofLp i)⟩

/-- Definitional unfolding of `rankOneSymMatrix`. -/
theorem rankOneSymMatrix_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    rankOneSymMatrix v = ⟨Matrix.vecMulVec v.ofLp v.ofLp,
      Matrix.IsSymm.ext fun i j ↦ mul_comm (v.ofLp j) (v.ofLp i)⟩ := rfl

@[simp, grind =]
theorem rankOneSymMatrix_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (rankOneSymMatrix v).val i j = v.ofLp i * v.ofLp j := rfl

theorem inner_rankOneSymMatrix {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (B : SymMatrix (Fin n)) :
    ⟪rankOneSymMatrix v, B⟫_ℝ = ⟪v, B.val.toEuclideanLin v⟫_ℝ := by
  rw [SymMatrix.inner_eq, PiLp.inner_apply]
  simp only [rankOneSymMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem rankOneSymMatrix_toEuclideanLin_apply {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    (rankOneSymMatrix v).val.toEuclideanLin x = ⟪v, x⟫_ℝ • v := by
  refine PiLp.ext fun i ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneSymMatrix_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_assoc]
  rw [← Finset.mul_sum, mul_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
theorem rankOneSymMatrix_neg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    rankOneSymMatrix (-v) = rankOneSymMatrix v := by ext i j; simp [rankOneSymMatrix_apply]

theorem norm_rankOneSymMatrix_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖rankOneSymMatrix v‖ ^ 2 = ‖v‖ ^ 4 := by
  have hv4 : ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 := by ring
  rw [SymMatrix.norm_sq_eq, hv4, EuclideanSpace.norm_sq_eq]
  simp only [rankOneSymMatrix_apply, Real.norm_eq_abs, sq_abs]
  have hprod : (∑ i : Fin n, ∑ j : Fin n, (v.ofLp i * v.ofLp j) ^ 2) =
      (∑ i : Fin n, v.ofLp i ^ 2) * (∑ j : Fin n, v.ofLp j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod]; ring

private lemma norm_rankOneSymMatrix_sub_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖rankOneSymMatrix u - rankOneSymMatrix v‖ ≤ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hsq :
      ‖rankOneSymMatrix u - rankOneSymMatrix v‖ ^ 2 ≤ (2 * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by
    rw [SymMatrix.norm_sq_eq]
    have hpt : ∀ i j : Fin n, ((rankOneSymMatrix u - rankOneSymMatrix v).val i j) ^ 2 ≤
        2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) := by
      intro i j
      have hsub : (rankOneSymMatrix u - rankOneSymMatrix v).val i j =
          (u - v).ofLp i * u.ofLp j + v.ofLp i * (u - v).ofLp j := by
        change u.ofLp i * u.ofLp j - v.ofLp i * v.ofLp j =
          (u.ofLp i - v.ofLp i) * u.ofLp j + v.ofLp i * (u.ofLp j - v.ofLp j)
        ring
      rw [hsub]; nlinarith [sq_nonneg ((u - v).ofLp i * u.ofLp j - v.ofLp i * (u - v).ofLp j)]
    have huv : 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ (2 * (‖u‖ + ‖v‖)) ^ 2 := by
      nlinarith [norm_nonneg u, norm_nonneg v]
    calc ∑ i : Fin n, ∑ j : Fin n, ((rankOneSymMatrix u - rankOneSymMatrix v).val i j) ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            2 * ((u - v).ofLp i ^ 2 * u.ofLp j ^ 2 + v.ofLp i ^ 2 * (u - v).ofLp j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = ‖u - v‖ ^ 2 * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
          simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum,
            Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      _ ≤ ‖u - v‖ ^ 2 * (2 * (‖u‖ + ‖v‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left huv (sq_nonneg _)
      _ = (2 * (‖u‖ + ‖v‖) * ‖u - v‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

theorem continuous_rankOneSymMatrix {n : ℕ} : Continuous (rankOneSymMatrix (n := n)) := by
  rw [Metric.continuous_iff]; intro v ε hε
  refine ⟨min 1 (ε / (4 * (‖v‖ + 1))), lt_min zero_lt_one (by positivity), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu2 : ‖u - v‖ < ε / (4 * (‖v‖ + 1)) := hu.trans_le (min_le_right _ _)
  have hunorm : ‖u‖ + ‖v‖ ≤ 2 * (‖v‖ + 1) := by
    have htr : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by simpa using norm_add_le (u - v) v
    linarith
  calc ‖rankOneSymMatrix u - rankOneSymMatrix v‖
      ≤ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := norm_rankOneSymMatrix_sub_le u v
    _ ≤ 4 * (‖v‖ + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
    _ < 4 * (‖v‖ + 1) * (ε / (4 * (‖v‖ + 1))) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- The `k`-th ascending eigenvalue `eigValInc k A` of a real symmetric matrix
`A : SymMatrix (Fin n)`. -/
noncomputable def eigValInc {n : ℕ} (k : Fin n) (A : SymMatrix (Fin n)) : ℝ :=
  A.isHermitian.eigenvaluesInc (k.cast (Fintype.card_fin n).symm)

/-- Definitional unfolding of `eigValInc`. -/
theorem eigValInc_def {n : ℕ} (k : Fin n) (A : SymMatrix (Fin n)) :
    eigValInc k A = A.isHermitian.eigenvaluesInc (k.cast (Fintype.card_fin n).symm) := rfl

/-- By the Hoffman–Wielandt inequality, `eigValInc k : SymMatrix (Fin n) → ℝ` is `1`-Lipschitz. -/
theorem lipschitzWith_one_eigValInc {n : ℕ} (k : Fin n) :
    LipschitzWith 1 (eigValInc k : SymMatrix (Fin n) → ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, eigValInc_def, eigValInc_def]
  set k' : Fin (Fintype.card (Fin n)) := k.cast (Fintype.card_fin n).symm
  have hhw := Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
    A.isHermitian B.isHermitian
  have hsingle : (A.isHermitian.eigenvalues₀ k'.rev - B.isHermitian.eigenvalues₀ k'.rev) ^ 2 ≤
      ∑ i : Fin (Fintype.card (Fin n)),
        (A.isHermitian.eigenvalues₀ i - B.isHermitian.eigenvalues₀ i) ^ 2 :=
    Finset.single_le_sum
      (f := fun i ↦ (A.isHermitian.eigenvalues₀ i - B.isHermitian.eigenvalues₀ i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k'.rev)
  have hnorm_sq :
      (let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
       ‖A.val - B.val‖ ^ 2) = ‖A - B‖ ^ 2 := by
    let : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusInnerProductSpace
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, SymMatrix.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (sq (A.val i j - B.val i j)).symm
  have hle_sq : (A.isHermitian.eigenvaluesInc k' - B.isHermitian.eigenvaluesInc k') ^ 2 ≤
      ‖A - B‖ ^ 2 := by rw [← hnorm_sq]; exact hsingle.trans hhw
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle_sq (norm_nonneg _))

theorem continuous_eigValInc {n : ℕ} (k : Fin n) :
    Continuous (eigValInc k : SymMatrix (Fin n) → ℝ) := (lipschitzWith_one_eigValInc k).continuous

theorem norm_toEuclideanLin_le_norm {n : ℕ} (H : SymMatrix (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ‖H.val.toEuclideanLin x‖ ≤ ‖H‖ * ‖x‖ := by
  have hsq : ‖H.val.toEuclideanLin x‖ ^ 2 ≤ (‖H‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, SymMatrix.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (H.val i) x.ofLp
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg H) (norm_nonneg x))

open scoped Matrix.Norms.L2Operator in
theorem l2_opNorm_le_symMatrix_norm {n : ℕ} (H : SymMatrix (Fin n)) : ‖H.val‖ ≤ ‖H‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) H.val]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun x ↦ by
    rw [Matrix.toEuclideanCLM_apply]; exact norm_toEuclideanLin_le_norm H x

theorem exists_orthonormalBasis_eigenvaluesInc_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (k : Fin n)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Matrix.normEigenspaceInc hA (k.cast (Fintype.card_fin n).symm)) :
    ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      u k = v ∧ ∀ i : Fin n, A.toEuclideanLin (u i) =
        hA.eigenvaluesInc (i.cast (Fintype.card_fin n).symm) • u i := by
  classical
  have : Nonempty (Fin n) := ⟨k⟩
  let castF : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  let lam : Fin n → ℝ := fun i ↦ hA.eigenvaluesInc (castF i)
  let μ : ℝ := lam k
  let E_μ := Matrix.eigenspaceInc hA (castF k)
  let I_μ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lam i = μ
  have hk_mem : k ∈ I_μ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
  let S_μ : Set (Fin (Fintype.card (Fin n))) := castF '' (I_μ : Set (Fin n))
  have hE_eq : E_μ = Matrix.mergedEigenspace hA S_μ := by
    have hkS : castF k ∈ S_μ := ⟨k, hk_mem, rfl⟩
    have hle : E_μ ≤ Matrix.mergedEigenspace hA S_μ := fun x hx ↦ by
      rw [Matrix.mergedEigenspace_def]
      exact Submodule.mem_iSup_of_mem (castF k) (Submodule.mem_iSup_of_mem hkS hx)
    refine le_antisymm hle ?_
    rw [Matrix.mergedEigenspace_def]
    refine iSup₂_le fun j hj ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hj
    have hlam : hA.eigenvaluesInc (castF i) = μ := (Finset.mem_filter.mp hi).2
    rw [Matrix.eigenspaceInc_def, hlam]; rfl
  have hsat_eq : Matrix.spectralSaturation hA S_μ = S_μ := by
    ext j
    simp only [Matrix.mem_spectralSaturation_iff, S_μ, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hji⟩
      refine ⟨castF.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        castF.apply_symm_apply j⟩
      change hA.eigenvaluesInc (castF (castF.symm j)) = μ
      rw [castF.apply_symm_apply, hji]; exact (Finset.mem_filter.mp hi).2
    · rintro ⟨i, hi, rfl⟩; exact ⟨castF k, ⟨k, hk_mem, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  have hfin : Module.finrank ℝ E_μ = I_μ.card := by
    rw [hE_eq, Matrix.finrank_mergedEigenspace, hsat_eq,
      Set.ncard_image_of_injective _ castF.injective, Set.ncard_coe_finset]
  let v₀ : E_μ := ⟨v, hv.1⟩
  have hv₀_ne : v₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by change ‖v‖ ≠ 0; rw [hv.2]; exact one_ne_zero)
  let K₀ : Submodule ℝ E_μ := (ℝ ∙ v₀)ᗮ
  have hdim_K : Module.finrank ℝ K₀ = (I_μ.erase k).card := by
    have hsum : Module.finrank ℝ (ℝ ∙ v₀) + Module.finrank ℝ K₀ = Module.finrank ℝ E_μ :=
      Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
    have hspan1 : Module.finrank ℝ (ℝ ∙ v₀) = 1 := finrank_span_singleton hv₀_ne
    have hk_card : (I_μ.erase k).card + 1 = I_μ.card := Finset.card_erase_add_one hk_mem
    omega
  let b_K := stdOrthonormalBasis ℝ K₀
  let e_K : {i : Fin n // i ∈ I_μ.erase k} ≃ Fin (Module.finrank ℝ K₀) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hdim_K])
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b₀ := hT.eigenvectorBasis finrank_euclideanSpace
  let u_fun : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : i ∈ I_μ then
      if hik : i = k then v
      else ((b_K (e_K ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩) : K₀) : EuclideanSpace ℝ (Fin n))
    else b₀ (castF i).rev
  have hu_eig : ∀ i : Fin n, A.toEuclideanLin (u_fun i) = lam i • u_fun i := by
    intro i; dsimp only [u_fun]; split_ifs with hi hik
    · subst hik; exact (Matrix.mem_eigenspaceInc_iff hA (castF i)).mp hv.1
    · rw [(Finset.mem_filter.mp hi).2]
      exact (Matrix.mem_eigenspaceInc_iff hA (castF k)).mp
        ((b_K (e_K ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩) : K₀) : E_μ).2
    · exact hT.apply_eigenvectorBasis finrank_euclideanSpace (castF i).rev
  have horth_cross : ∀ {i j : Fin n}, i ∈ I_μ → j ∉ I_μ → ⟪u_fun i, u_fun j⟫_ℝ = 0 := by
    intro i j hi hj
    have hne : lam i ≠ lam j := by
      rw [(Finset.mem_filter.mp hi).2]
      exact fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩)
    have hrel : lam i * ⟪u_fun i, u_fun j⟫_ℝ = lam j * ⟪u_fun i, u_fun j⟫_ℝ := by
      calc lam i * ⟪u_fun i, u_fun j⟫_ℝ
          = ⟪lam i • u_fun i, u_fun j⟫_ℝ := by rw [inner_smul_left, conj_trivial]
        _ = ⟪A.toEuclideanLin (u_fun i), u_fun j⟫_ℝ := by rw [hu_eig i]
        _ = ⟪u_fun i, A.toEuclideanLin (u_fun j)⟫_ℝ := hT (u_fun i) (u_fun j)
        _ = ⟪u_fun i, lam j • u_fun j⟫_ℝ := by rw [hu_eig j]
        _ = lam j * ⟪u_fun i, u_fun j⟫_ℝ := by rw [inner_smul_right, mul_comm]
    by_contra h0; exact hne (mul_right_cancel₀ h0 hrel)
  have hu_orth : Orthonormal ℝ u_fun := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i ∈ I_μ <;> by_cases hj : j ∈ I_μ
    · dsimp only [u_fun]; rw [dite_eq_left hi, dite_eq_left hj]
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik hjk; simp [hv.2]
      · subst hik
        rw [dite_eq_left rfl, dite_eq_right hjk, ite_eq_right (Ne.symm hjk), real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp
          (b_K (e_K ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩⟩)).2 v₀
          (Submodule.mem_span_singleton_self v₀)
      · subst hjk
        rw [dite_eq_right hik, dite_eq_left rfl, ite_eq_right hik]
        exact (Submodule.mem_orthogonal' _ _).mp
          (b_K (e_K ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩)).2 v₀
          (Submodule.mem_span_singleton_self v₀)
      · rw [dite_eq_right hik, dite_eq_right hjk]
        have hb := orthonormal_iff_ite.mp b_K.orthonormal
          (e_K ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩) (e_K ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩⟩)
        rw [← Submodule.coe_inner, ← Submodule.coe_inner, hb]; congr 1; simp [Subtype.ext_iff]
    · rw [ite_eq_right (fun (h : i = j) ↦ hj (h ▸ hi))]; exact horth_cross hi hj
    · rw [ite_eq_right (fun (h : i = j) ↦ hi (h ▸ hj)), real_inner_comm]; exact horth_cross hj hi
    · dsimp only [u_fun]; rw [dite_eq_right hi, dite_eq_right hj]
      have hb := orthonormal_iff_ite.mp b₀.orthonormal (castF i).rev (castF j).rev
      simpa [Fin.rev_inj] using hb
  let u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hu_orth
      (le_of_eq (hu_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).symm)
  refine ⟨u, ?_, fun i ↦ ?_⟩
  · rw [OrthonormalBasis.coe_mk]; dsimp only [u_fun]; rw [dite_eq_left hk_mem, dite_eq_left rfl]
  · rw [OrthonormalBasis.coe_mk]; exact hu_eig i

theorem eigenvaluesInc_add_sum_rankOneSymMatrix {n : ℕ} (B : SymMatrix (Fin n))
    (u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (d : Fin n → ℝ)
    (hu : ∀ i, B.val.toEuclideanLin (u i) = d i • u i) (c : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hmono : Monotone (fun j ↦ d (σ j) + c (σ j))) (j : Fin n) :
    eigValInc j (B + ∑ i : Fin n, c i • rankOneSymMatrix (u i)) = d (σ j) + c (σ j) := by
  let M : SymMatrix (Fin n) := B + ∑ i : Fin n, c i • rankOneSymMatrix (u i)
  have hM_eig : ∀ m : Fin n, M.val.toEuclideanLin (u m) = (d m + c m) • u m := by
    intro m
    have hcoe : M.val = B.val + ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val := by
      dsimp only [M]
      rw [SymMatrix.val_add, SymMatrix.val_sum]
      simp_rw [SymMatrix.val_smul]
    have hlin : (B.val + ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val).toEuclideanLin =
        B.val.toEuclideanLin + ∑ i : Fin n, c i • (rankOneSymMatrix (u i)).val.toEuclideanLin := by
      ext x i
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hcoe, hlin, LinearMap.add_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, rankOneSymMatrix_toEuclideanLin_apply]
    have hsum : (∑ i : Fin n, c i • (⟪u i, u m⟫_ℝ • u i)) = c m • u m := by
      have hite : ∀ i : Fin n, c i • (⟪u i, u m⟫_ℝ • u i) =
          if i = m then c m • u m else 0 := fun i ↦ by
        rw [orthonormal_iff_ite.mp u.orthonormal i m]; split_ifs with him <;> simp [him]
      simp [hite]
    rw [hu m, hsum, ← add_smul]
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n))
  set w := (u.reindex σ.symm).reindex e.symm
  set μ : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ d (σ (e r)) + c (σ (e r))
  have hw : ∀ r, M.val.toEuclideanLin (w r) = μ r • w r := fun r ↦ by
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm]; exact hM_eig _
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr M.isHermitian) finrank_euclideanSpace w
    (fun _ _ hrs ↦ hmono (by simpa only [e, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_apply, Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hrs))
    hw
  have he_cast : e (j.cast (Fintype.card_fin n).symm).rev = j := by ext; simp [e]
  simpa only [eigValInc_def, Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvalues₀, μ, he_cast] using
    congrFun heq (j.cast (Fintype.card_fin n).symm).rev

/-- Diagonal `n × n` real symmetric matrix `diag(d)` in `SymMatrix (Fin n)`. -/
def diagSymMatrix {n : ℕ} (d : Fin n → ℝ) : SymMatrix (Fin n) :=
  ⟨Matrix.diagonal d, Matrix.isSymm_diagonal d⟩

/-- Definitional unfolding of `diagSymMatrix`. -/
theorem diagSymMatrix_def {n : ℕ} (d : Fin n → ℝ) :
    diagSymMatrix d = ⟨Matrix.diagonal d, Matrix.isSymm_diagonal d⟩ := rfl

@[simp, grind =]
theorem diagSymMatrix_apply {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    (diagSymMatrix d).val i j = if i = j then d i else 0 := by
  simp [diagSymMatrix, Matrix.diagonal_apply]

@[simp]
theorem diagSymMatrix_toEuclideanLin_apply {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((diagSymMatrix d).val.toEuclideanLin x).ofLp i = d i * x.ofLp i := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem eigenvalues₀_diagSymMatrix_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (r : Fin (Fintype.card (Fin n))) :
    (diagSymMatrix d).isHermitian.eigenvalues₀ r = d (r.cast (Fintype.card_fin n)) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let w : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).reindex e.symm
  have hw : ∀ q, (diagSymMatrix d).val.toEuclideanLin (w q) = d (e q) • w q := by
    intro q
    ext i
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      EuclideanSpace.basisFun_apply, diagSymMatrix_toEuclideanLin_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply]
    split_ifs with hi
    · subst hi; simp
    · simp
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (diagSymMatrix d).isHermitian)
    finrank_euclideanSpace w
    (fun _ _ hqr ↦ hd (by simpa only [e, finCongr_apply, Fin.le_def, Fin.val_cast] using hqr)) hw
  exact congrFun heq r

theorem eigValInc_diagSymMatrix {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) (k : Fin n) :
    eigValInc k (diagSymMatrix d) = d k := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n))
  let w : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).reindex e.symm
  have hw : ∀ q, (diagSymMatrix d).val.toEuclideanLin (w q) = d (e q) • w q := by
    intro q
    ext i
    simp only [w, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
      EuclideanSpace.basisFun_apply, diagSymMatrix_toEuclideanLin_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply]
    split_ifs with hi
    · subst hi; simp
    · simp
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (diagSymMatrix d).isHermitian)
    finrank_euclideanSpace w
    (fun _ _ hqr ↦ hd (by simpa only [e, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_apply, Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hqr)) hw
  have he_cast : e (k.cast (Fintype.card_fin n).symm).rev = k := by ext; simp [e]
  simpa only [eigValInc_def, Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvalues₀, he_cast] using
    congrFun heq (k.cast (Fintype.card_fin n).symm).rev

end SymMatrixSpace

end Matrix
