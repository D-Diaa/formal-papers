/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex

/-!
# Classification of Rank-One Preserving Linear Maps on Rectangular Matrices

Over an arbitrary field $F$, this module characterizes rank-one matrices via outer products and
$2 \times 2$ minors, classifies linear subspaces of `Matrix (Fin n) (Fin k) F` consisting entirely
of matrices of rank at most one into column-rank-one and row-rank-one maximal subspaces, and
derives both an off-subspace two-sided matrix factorization theorem and the classification of
bijective rank-one-preserving linear maps on non-square rectangular matrices.

## Main declarations

- `Matrix.rank_le_one_iff_exists_vecMulVec` (re-exported from
  `PaperLib.Analysis.CalculusOfVariations.RankOneConvex`): outer-product characterization of
  matrices of rank at most one over any field.
- `Matrix.rank_eq_one_iff_exists_vecMulVec`, `Matrix.rank_le_one_iff_det_two_submatrix_eq_zero`,
  `Matrix.vecMulVec_eq_vecMulVec_iff`, `Matrix.rank_vecMulVec_add_vecMulVec_le_one_iff`:
  outer-product, $2 \times 2$ minor, scaling-uniqueness, and two-term rank-one-sum
  characterizations on `Matrix (Fin n) (Fin k) F`.
- `Matrix.colRankOneSubmodule`, `Matrix.rowRankOneSubmodule`,
  `Matrix.le_colRankOneSubmodule_or_le_rowRankOneSubmodule`: column-rank-one and row-rank-one
  subspaces, their dimensions and equality criteria, and the classification of subspaces of
  rank-at-most-one matrices over any field.
- `Matrix.exists_mul_mul_of_preserves_colRankOne_and_offSubspace_rowRankOne`: two-sided invertible
  factorization $T(X) = A X B$ for linear automorphisms preserving all column-rank-one subspaces
  and all row-rank-one subspaces outside a proper subspace $V$.
- `Matrix.exists_mul_mul_of_bijective_preserves_rank_one`: classification of bijective
  rank-one-preserving linear maps on non-square rectangular matrices ($n \ne k$, $n, k \ge 2$).
- `Matrix.exists_nonidentity_rankOne_preserver_fin_three_two`,
  `Matrix.exists_transpose_rankOne_preserver_not_mul_mul_fin_two`: concrete positive witness on
  $3 \times 2$ rational matrices and sharpness counterexample ($X \mapsto X^{\mathsf{T}}$) on
  $2 \times 2$ rational matrices showing $n \ne k$ is necessary.
-/

public section

namespace Matrix

/-! ### Rank-one outer-product and minor characterizations -/

section RankOneCharacterization

variable {F : Type*} [Field F] {n k : ℕ}

private lemma vecMulVec_zero_right (u : Fin n → F) : vecMulVec u (0 : Fin k → F) = 0 := by
  ext i j; simp [vecMulVec_apply]

private lemma rank_eq_zero_iff_eq_zero (X : Matrix (Fin n) (Fin k) F) :
    X.rank = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ rank_zero⟩
  have hmem : X.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (Fin n → F)) :=
    Submodule.finrank_eq_zero.mp h ▸ ⟨Pi.single j 1, rfl⟩
  rw [Submodule.mem_bot] at hmem
  simpa [mulVecLin_apply, mulVec, dotProduct, Pi.single_apply] using congr_fun hmem i

/-- A matrix `X : Matrix (Fin n) (Fin k) F` over a field has rank `1` if and only if it is the
outer product `vecMulVec u v` of two nonzero vectors `u : Fin n → F` and `v : Fin k → F`. -/
theorem rank_eq_one_iff_exists_vecMulVec (X : Matrix (Fin n) (Fin k) F) :
    X.rank = 1 ↔ ∃ (u : Fin n → F) (v : Fin k → F), u ≠ 0 ∧ v ≠ 0 ∧ X = vecMulVec u v := by
  constructor
  · intro hrank
    obtain ⟨u, v, hX⟩ := rank_le_one_iff_exists_vecMulVec.mp hrank.le
    refine ⟨u, v, fun hu ↦ ?_, fun hv ↦ ?_, hX⟩
    · rw [hu, zero_vecMulVec] at hX; rw [hX, rank_zero] at hrank; exact zero_ne_one hrank
    · rw [hv, vecMulVec_zero_right] at hX; rw [hX, rank_zero] at hrank; exact zero_ne_one hrank
  · rintro ⟨u, v, hu, hv, rfl⟩
    have hle : (vecMulVec u v).rank ≤ 1 := rank_vecMulVec_le u v
    have hne : (vecMulVec u v).rank ≠ 0 := by
      rw [ne_eq, rank_eq_zero_iff_eq_zero]
      intro h0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
      exact mul_ne_zero hi₀ hj₀ (by simpa [vecMulVec_apply] using congr_fun (congr_fun h0 i₀) j₀)
    omega

/-- A matrix `X : Matrix (Fin n) (Fin k) F` over a field has rank at most `1` if and only if every
$2 \times 2$ minor `X i₁ j₁ * X i₂ j₂ - X i₁ j₂ * X i₂ j₁` vanishes. -/
theorem rank_le_one_iff_det_two_submatrix_eq_zero (X : Matrix (Fin n) (Fin k) F) :
    X.rank ≤ 1 ↔
      ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin k), X i₁ j₁ * X i₂ j₂ - X i₁ j₂ * X i₂ j₁ = 0 := by
  constructor
  · intro hrank i₁ i₂ j₁ j₂
    obtain ⟨u, v, rfl⟩ := rank_le_one_iff_exists_vecMulVec.mp hrank
    simp only [vecMulVec_apply]; ring
  · intro hdet
    rw [rank_le_one_iff_exists_vecMulVec]
    by_cases hX : X = 0
    · exact ⟨0, 0, by simp [hX]⟩
    · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, X i₀ j₀ ≠ 0 := by
        by_contra! hall; exact hX (Matrix.ext hall)
      refine ⟨fun i ↦ X i j₀, fun j ↦ (X i₀ j₀)⁻¹ * X i₀ j, Matrix.ext fun i j ↦ ?_⟩
      rw [vecMulVec_apply]
      refine (mul_left_cancel₀ hij₀ ?_).symm
      calc
        X i₀ j₀ * (X i j₀ * ((X i₀ j₀)⁻¹ * X i₀ j))
            = (X i₀ j₀ * (X i₀ j₀)⁻¹) * (X i₀ j * X i j₀) := by ring
        _ = X i₀ j₀ * X i j := by
          rw [mul_inv_cancel₀ hij₀, one_mul, (sub_eq_zero.mp (hdet i₀ i j₀ j)).symm]

/-- Two nonzero outer products `vecMulVec u₁ v₁` and `vecMulVec u₂ v₂` over a field are equal if
and only if `u₂ = c • u₁` and `v₂ = c⁻¹ • v₁` for some nonzero scalar `c`. -/
theorem vecMulVec_eq_vecMulVec_iff {u₁ u₂ : Fin n → F} {v₁ v₂ : Fin k → F}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) :
    vecMulVec u₁ v₁ = vecMulVec u₂ v₂ ↔ ∃ c : F, c ≠ 0 ∧ u₂ = c • u₁ ∧ v₂ = c⁻¹ • v₁ := by
  constructor
  · intro heq
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu₁
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv₁
    have h00 : u₁ i₀ * v₁ j₀ = u₂ i₀ * v₂ j₀ := by
      simpa [vecMulVec_apply] using congr_fun (congr_fun heq i₀) j₀
    have hu₂₀ : u₂ i₀ ≠ 0 := fun h0 ↦ mul_ne_zero hi₀ hj₀ (by rwa [h0, zero_mul] at h00)
    have hv₂₀ : v₂ j₀ ≠ 0 := fun h0 ↦ mul_ne_zero hi₀ hj₀ (by rwa [h0, mul_zero] at h00)
    refine ⟨u₂ i₀ * (u₁ i₀)⁻¹, mul_ne_zero hu₂₀ (inv_ne_zero hi₀), funext fun i ↦ ?_,
      funext fun j ↦ ?_⟩
    · have hi : u₁ i * v₁ j₀ = u₂ i * v₂ j₀ := by
        simpa [vecMulVec_apply] using congr_fun (congr_fun heq i) j₀
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_right_cancel₀ hv₂₀ ?_
      calc
        u₂ i * v₂ j₀ = u₁ i * (u₁ i₀)⁻¹ * (u₁ i₀ * v₁ j₀) := by
          rw [← hi, mul_assoc, ← mul_assoc (u₁ i₀)⁻¹, inv_mul_cancel₀ hi₀, one_mul]
        _ = u₂ i₀ * (u₁ i₀)⁻¹ * u₁ i * v₂ j₀ := by rw [h00]; ring
    · have hj : u₁ i₀ * v₁ j = u₂ i₀ * v₂ j := by
        simpa [vecMulVec_apply] using congr_fun (congr_fun heq i₀) j
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hu₂₀ ?_
      rw [← hj, mul_inv, inv_inv]
      calc
        u₁ i₀ * v₁ j = (u₂ i₀ * (u₂ i₀)⁻¹) * (u₁ i₀ * v₁ j) := by rw [mul_inv_cancel₀ hu₂₀, one_mul]
        _ = u₂ i₀ * ((u₂ i₀)⁻¹ * u₁ i₀ * v₁ j) := by ring
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc
      u₁ i * v₁ j = (c * c⁻¹) * (u₁ i * v₁ j) := by rw [mul_inv_cancel₀ hc, one_mul]
      _ = c * u₁ i * (c⁻¹ * v₁ j) := by ring

private lemma exists_smul_or_exists_smul_of_det_two {α : Type*} {a b : α → F}
    (h : ∀ i₁ i₂ : α, a i₁ * b i₂ - b i₁ * a i₂ = 0) :
    (∃ c : F, b = c • a) ∨ (∃ c : F, a = c • b) := by
  by_cases ha : a = 0
  · exact Or.inr ⟨0, by simp [ha]⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    refine Or.inl ⟨b i₀ * (a i₀)⁻¹, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_left_cancel₀ hi₀ ?_
    rw [sub_eq_zero.mp (h i₀ i)]
    calc
      b i₀ * a i = (a i₀ * (a i₀)⁻¹) * (b i₀ * a i) := by rw [mul_inv_cancel₀ hi₀, one_mul]
      _ = a i₀ * (b i₀ * (a i₀)⁻¹ * a i) := by ring

/-- The sum of two outer products `vecMulVec u₁ v₁ + vecMulVec u₂ v₂` over a field has rank at
most `1` if and only if either `u₁, u₂` are collinear or `v₁, v₂` are collinear. -/
theorem rank_vecMulVec_add_vecMulVec_le_one_iff {u₁ u₂ : Fin n → F} {v₁ v₂ : Fin k → F} :
    (vecMulVec u₁ v₁ + vecMulVec u₂ v₂).rank ≤ 1 ↔
      (∃ c : F, u₂ = c • u₁) ∨ (∃ c : F, u₁ = c • u₂) ∨
      (∃ c : F, v₂ = c • v₁) ∨ (∃ c : F, v₁ = c • v₂) := by
  constructor
  · intro hrank
    have hfact : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin k),
        (u₁ i₁ * u₂ i₂ - u₂ i₁ * u₁ i₂) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁) = 0 := fun i₁ i₂ j₁ j₂ ↦
      by
        have h := (rank_le_one_iff_det_two_submatrix_eq_zero _).mp hrank i₁ i₂ j₁ j₂
        simp only [Matrix.add_apply, vecMulVec_apply] at h; linear_combination h
    by_cases hu : ∀ i₁ i₂ : Fin n, u₁ i₁ * u₂ i₂ - u₂ i₁ * u₁ i₂ = 0
    · exact (exists_smul_or_exists_smul_of_det_two hu).imp id Or.inl
    · push Not at hu
      obtain ⟨i₁, i₂, hi⟩ := hu
      exact Or.inr (Or.inr (exists_smul_or_exists_smul_of_det_two fun j₁ j₂ ↦ by
        linear_combination (mul_eq_zero.mp (hfact i₁ i₂ j₁ j₂)).resolve_left hi))
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [smul_vecMulVec, ← vecMulVec_smul, ← vecMulVec_add]; exact rank_vecMulVec_le _ _
    · rw [smul_vecMulVec, ← vecMulVec_smul, ← vecMulVec_add]; exact rank_vecMulVec_le _ _
    · rw [vecMulVec_smul, ← smul_vecMulVec, ← add_vecMulVec]; exact rank_vecMulVec_le _ _
    · rw [vecMulVec_smul, ← smul_vecMulVec, ← add_vecMulVec]; exact rank_vecMulVec_le _ _

end RankOneCharacterization

/-! ### Column-rank-one and row-rank-one subspaces -/

section RankOneSubmodules

variable {F : Type*} [Field F] {n k : ℕ}

private def colRankOneLinearMap (n : ℕ) (v : Fin k → F) :
    (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin k) F where
  toFun u := vecMulVec u v
  map_add' u₁ u₂ := add_vecMulVec u₁ u₂ v
  map_smul' c u := smul_vecMulVec c u v

private def rowRankOneLinearMap (u : Fin n → F) (k : ℕ) :
    (Fin k → F) →ₗ[F] Matrix (Fin n) (Fin k) F where
  toFun v := vecMulVec u v
  map_add' v₁ v₂ := vecMulVec_add u v₁ v₂
  map_smul' c v := vecMulVec_smul c u v

/-- The column-rank-one subspace `colRankOneSubmodule n v` of `Matrix (Fin n) (Fin k) F`, defined
as the image of the linear map `u ↦ vecMulVec u v`. -/
def colRankOneSubmodule (n : ℕ) (v : Fin k → F) : Submodule F (Matrix (Fin n) (Fin k) F) :=
  LinearMap.range (colRankOneLinearMap n v)

@[simp]
theorem mem_colRankOneSubmodule_iff {v : Fin k → F} {X : Matrix (Fin n) (Fin k) F} :
    X ∈ colRankOneSubmodule n v ↔ ∃ u : Fin n → F, X = vecMulVec u v := by
  simp only [colRankOneSubmodule, LinearMap.mem_range, colRankOneLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, eq_comm]

/-- Every matrix in `colRankOneSubmodule n v` has rank at most `1`. -/
theorem rank_le_one_of_mem_colRankOneSubmodule {v : Fin k → F} {X : Matrix (Fin n) (Fin k) F}
    (hX : X ∈ colRankOneSubmodule n v) : X.rank ≤ 1 := by
  obtain ⟨u, rfl⟩ := mem_colRankOneSubmodule_iff.mp hX; exact rank_vecMulVec_le u v

private lemma colRankOneLinearMap_injective {v : Fin k → F} (hv : v ≠ 0) :
    Function.Injective (colRankOneLinearMap n v) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  intro u₁ u₂ h; ext i
  exact mul_right_cancel₀ hj₀
    (by simpa [colRankOneLinearMap, vecMulVec_apply] using congr_fun (congr_fun h i) j₀)

/-- For a nonzero vector `v : Fin k → F`, the column-rank-one subspace `colRankOneSubmodule n v`
has dimension `n`. -/
theorem finrank_colRankOneSubmodule {v : Fin k → F} (hv : v ≠ 0) :
    Module.finrank F (colRankOneSubmodule n v) = n := by
  rw [colRankOneSubmodule, LinearMap.finrank_range_of_inj (colRankOneLinearMap_injective hv),
    Module.finrank_fin_fun]

/-- When `0 < n` and `v₁ ≠ 0`, `colRankOneSubmodule n v₁ = colRankOneSubmodule n v₂` if and only
if `v₂ = c • v₁` for some nonzero scalar `c`. -/
theorem colRankOneSubmodule_eq_iff {v₁ v₂ : Fin k → F} (hv₁ : v₁ ≠ 0) (hn : 0 < n) :
    colRankOneSubmodule n v₁ = colRankOneSubmodule n v₂ ↔ ∃ c : F, c ≠ 0 ∧ v₂ = c • v₁ := by
  constructor
  · intro heq
    have hu₀ : (fun _ : Fin n ↦ (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ⟨0, hn⟩)
    obtain ⟨_, hvec⟩ := mem_colRankOneSubmodule_iff.mp
      (heq ▸ mem_colRankOneSubmodule_iff.mpr ⟨fun _ ↦ 1, rfl⟩)
    obtain ⟨c, hc, -, hv⟩ := (vecMulVec_eq_vecMulVec_iff hu₀ hv₁).mp hvec
    exact ⟨c⁻¹, inv_ne_zero hc, hv⟩
  · rintro ⟨c, hc, rfl⟩
    ext X; simp only [mem_colRankOneSubmodule_iff]
    exact ⟨fun ⟨u, h⟩ ↦ ⟨c⁻¹ • u, by
        rw [h, smul_vecMulVec, vecMulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩,
      fun ⟨u, h⟩ ↦ ⟨c • u, by rw [h, vecMulVec_smul, smul_vecMulVec]⟩⟩

/-- The row-rank-one subspace `rowRankOneSubmodule u k` of `Matrix (Fin n) (Fin k) F`, defined as
the image of the linear map `v ↦ vecMulVec u v`. -/
def rowRankOneSubmodule (u : Fin n → F) (k : ℕ) : Submodule F (Matrix (Fin n) (Fin k) F) :=
  LinearMap.range (rowRankOneLinearMap u k)

@[simp]
theorem mem_rowRankOneSubmodule_iff {u : Fin n → F} {X : Matrix (Fin n) (Fin k) F} :
    X ∈ rowRankOneSubmodule u k ↔ ∃ v : Fin k → F, X = vecMulVec u v := by
  simp only [rowRankOneSubmodule, LinearMap.mem_range, rowRankOneLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, eq_comm]

/-- Every matrix in `rowRankOneSubmodule u k` has rank at most `1`. -/
theorem rank_le_one_of_mem_rowRankOneSubmodule {u : Fin n → F} {X : Matrix (Fin n) (Fin k) F}
    (hX : X ∈ rowRankOneSubmodule u k) : X.rank ≤ 1 := by
  obtain ⟨v, rfl⟩ := mem_rowRankOneSubmodule_iff.mp hX; exact rank_vecMulVec_le u v

private lemma rowRankOneLinearMap_injective {u : Fin n → F} (hu : u ≠ 0) :
    Function.Injective (rowRankOneLinearMap u k) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  intro v₁ v₂ h; ext j
  exact mul_left_cancel₀ hi₀
    (by simpa [rowRankOneLinearMap, vecMulVec_apply] using congr_fun (congr_fun h i₀) j)

/-- For a nonzero vector `u : Fin n → F`, the row-rank-one subspace `rowRankOneSubmodule u k` has
dimension `k`. -/
theorem finrank_rowRankOneSubmodule {u : Fin n → F} (hu : u ≠ 0) :
    Module.finrank F (rowRankOneSubmodule u k) = k := by
  rw [rowRankOneSubmodule, LinearMap.finrank_range_of_inj (rowRankOneLinearMap_injective hu),
    Module.finrank_fin_fun]

/-- When `0 < k` and `u₁ ≠ 0`, `rowRankOneSubmodule u₁ k = rowRankOneSubmodule u₂ k` if and only
if `u₂ = c • u₁` for some nonzero scalar `c`. -/
theorem rowRankOneSubmodule_eq_iff {u₁ u₂ : Fin n → F} (hu₁ : u₁ ≠ 0) (hk : 0 < k) :
    rowRankOneSubmodule u₁ k = rowRankOneSubmodule u₂ k ↔ ∃ c : F, c ≠ 0 ∧ u₂ = c • u₁ := by
  constructor
  · intro heq
    have hv₀ : (fun _ : Fin k ↦ (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ⟨0, hk⟩)
    obtain ⟨_, hvec⟩ := mem_rowRankOneSubmodule_iff.mp
      (heq ▸ mem_rowRankOneSubmodule_iff.mpr ⟨fun _ ↦ 1, rfl⟩)
    obtain ⟨c, hc, hu, -⟩ := (vecMulVec_eq_vecMulVec_iff hu₁ hv₀).mp hvec
    exact ⟨c, hc, hu⟩
  · rintro ⟨c, hc, rfl⟩
    ext X; simp only [mem_rowRankOneSubmodule_iff]
    exact ⟨fun ⟨v, h⟩ ↦ ⟨c⁻¹ • v, by
        rw [h, smul_vecMulVec, vecMulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩,
      fun ⟨v, h⟩ ↦ ⟨c • v, by rw [h, smul_vecMulVec, vecMulVec_smul]⟩⟩

private lemma submodule_le_or_le_of_subset_union {E : Type*} [AddCommGroup E] [Module F E]
    {U A B : Submodule F E} (h : ∀ x ∈ U, x ∈ A ∨ x ∈ B) : U ≤ A ∨ U ≤ B := by
  by_contra! hnot
  obtain ⟨a, haU, haA⟩ : ∃ a ∈ U, a ∉ A := by by_contra! hall; exact hnot.1 hall
  obtain ⟨b, hbU, hbB⟩ : ∃ b ∈ U, b ∉ B := by by_contra! hall; exact hnot.2 hall
  rcases h (a + b) (U.add_mem haU hbU) with habA | habB
  · exact haA (by simpa using A.sub_mem habA ((h b hbU).resolve_right hbB))
  · exact hbB (by simpa using B.sub_mem habB ((h a haU).resolve_left haA))

/-- Every subspace `U` of `Matrix (Fin n) (Fin k) F` (with `0 < n ∨ 0 < k`) consisting entirely of
matrices of rank at most `1` is contained either in a column-rank-one subspace
`colRankOneSubmodule n v` (`v ≠ 0`) or in a row-rank-one subspace `rowRankOneSubmodule u k`
(`u ≠ 0`). Holds over every field `F`, including `ZMod 2`. -/
theorem le_colRankOneSubmodule_or_le_rowRankOneSubmodule (hnk : 0 < n ∨ 0 < k)
    (U : Submodule F (Matrix (Fin n) (Fin k) F)) (hU : ∀ X ∈ U, X.rank ≤ 1) :
    (∃ v : Fin k → F, v ≠ 0 ∧ U ≤ colRankOneSubmodule n v) ∨
    (∃ u : Fin n → F, u ≠ 0 ∧ U ≤ rowRankOneSubmodule u k) := by
  by_cases hbot : U = ⊥
  · subst hbot
    exact hnk.symm.imp
      (fun hk ↦ ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h ⟨0, hk⟩), bot_le⟩)
      (fun hn ↦ ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h ⟨0, hn⟩), bot_le⟩)
  · obtain ⟨X₀, hX₀U, hX₀ne⟩ : ∃ X₀ ∈ U, X₀ ≠ 0 := by
      by_contra! hall
      exact hbot (eq_bot_iff.mpr fun X hX ↦ (Submodule.mem_bot F).mpr (hall X hX))
    have hX₀rank : X₀.rank = 1 := by
      have := hU X₀ hX₀U; have := mt (rank_eq_zero_iff_eq_zero X₀).mp hX₀ne; omega
    obtain ⟨u₀, v₀, hu₀, hv₀, hX₀eq⟩ := (rank_eq_one_iff_exists_vecMulVec X₀).mp hX₀rank
    have hcover : ∀ X ∈ U, X ∈ colRankOneSubmodule n v₀ ∨ X ∈ rowRankOneSubmodule u₀ k := by
      intro X hXU
      obtain ⟨u, v, hXeq⟩ := rank_le_one_iff_exists_vecMulVec.mp (hU X hXU)
      have hsum : (vecMulVec u₀ v₀ + vecMulVec u v).rank ≤ 1 := by
        rw [← hX₀eq, ← hXeq]; exact hU _ (U.add_mem hX₀U hXU)
      rcases rank_vecMulVec_add_vecMulVec_le_one_iff.mp hsum with
          ⟨c, rfl⟩ | ⟨c, hu₀eq⟩ | ⟨c, rfl⟩ | ⟨c, hv₀eq⟩
      · exact Or.inr (mem_rowRankOneSubmodule_iff.mpr
          ⟨c • v, by rw [hXeq, smul_vecMulVec, vecMulVec_smul]⟩)
      · have hc : c ≠ 0 := fun h ↦ hu₀ (by rwa [h, zero_smul] at hu₀eq)
        exact Or.inr (mem_rowRankOneSubmodule_iff.mpr ⟨c⁻¹ • v, by
          rw [hXeq, vecMulVec_smul, ← smul_vecMulVec, hu₀eq, smul_smul, inv_mul_cancel₀ hc,
            one_smul]⟩)
      · exact Or.inl (mem_colRankOneSubmodule_iff.mpr
          ⟨c • u, by rw [hXeq, vecMulVec_smul, smul_vecMulVec]⟩)
      · have hc : c ≠ 0 := fun h ↦ hv₀ (by rwa [h, zero_smul] at hv₀eq)
        exact Or.inl (mem_colRankOneSubmodule_iff.mpr ⟨c⁻¹ • u, by
          rw [hXeq, smul_vecMulVec, ← vecMulVec_smul, hv₀eq, smul_smul, inv_mul_cancel₀ hc,
            one_smul]⟩)
    exact (submodule_le_or_le_of_subset_union hcover).imp (⟨v₀, hv₀, ·⟩) (⟨u₀, hu₀, ·⟩)

end RankOneSubmodules

/-! ### Two-sided factorization and rectangular rank-one preserver classification -/

section RankOnePreserver

variable {F : Type*} [Field F] {n k : ℕ}

private lemma map_eq_smul_of_indep_add {E : Type*} [AddCommGroup E] [Module F E]
    (M : E →ₗ[F] E) {u u₀ : E} {c₀ b : F} (hu₀ne : u₀ ≠ 0) (hb0 : b ≠ 0)
    (hMu₀ : M u₀ = c₀ • u₀) (hdep : ¬ ∃ α : F, u = α • u₀)
    (h1 : ∃ c₁ : F, M u = c₁ • u) (h2 : ∃ c₂ : F, M (u + b • u₀) = c₂ • (u + b • u₀)) :
    M u = c₀ • u := by
  obtain ⟨c₁, hMu⟩ := h1; obtain ⟨c₂, hMub⟩ := h2
  have hlin : (c₂ - c₁) • u = ((c₀ - c₂) * b) • u₀ := by
    have hsum : c₂ • u + (c₂ * b) • u₀ = c₁ • u + (c₀ * b) • u₀ := by
      rw [map_add, map_smul, hMu, hMu₀, smul_add, smul_smul, smul_smul, mul_comm b c₀] at hMub
      exact hMub.symm
    rw [sub_smul, sub_mul, sub_smul, sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm ((c₀ * b) • u₀)] using hsum
  have hc₂₁ : c₂ = c₁ := by
    by_contra hne
    exact hdep ⟨(c₂ - c₁)⁻¹ * ((c₀ - c₂) * b), by
      rw [mul_smul, ← hlin, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]⟩
  rw [hc₂₁, sub_self, zero_smul] at hlin
  rw [hMu, sub_eq_zero.mp
    ((mul_eq_zero.mp ((smul_eq_zero.mp hlin.symm).resolve_right hu₀ne)).resolve_right hb0)]

private lemma exists_smul_id_of_offSubspace {E : Type*} [AddCommGroup E] [Module F E]
    (M : E →ₗ[F] E) (V : Submodule F E) (hV : V ≠ ⊤)
    (hcard : V = ⊥ ∨ (2 : ENat) < ENat.card F)
    (hM : ∀ u : E, u ∉ V → ∃ c : F, M u = c • u) :
    ∃ c₀ : F, ∀ u : E, M u = c₀ • u := by
  obtain ⟨u₀, hu₀V⟩ : ∃ u₀ : E, u₀ ∉ V := by
    by_contra! hall; exact hV (eq_top_iff.mpr fun x _ ↦ hall x)
  have hu₀ne : u₀ ≠ 0 := fun h ↦ hu₀V (h ▸ V.zero_mem)
  obtain ⟨c₀, hMu₀⟩ := hM u₀ hu₀V
  refine ⟨c₀, fun u ↦ ?_⟩
  rcases hcard with rfl | hgt
  · by_cases hdep : ∃ α : F, u = α • u₀
    · obtain ⟨α, rfl⟩ := hdep; rw [map_smul, hMu₀, smul_comm]
    · exact map_eq_smul_of_indep_add M hu₀ne one_ne_zero hMu₀ hdep
        (hM u (by simpa using fun h ↦ hdep ⟨0, by simp [h]⟩))
        (hM _ (by simpa using fun h ↦ hdep ⟨-1, by
          rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h⟩))
  · have h3 : (3 : ENat) ≤ ENat.card F := by
      have := Order.add_one_le_of_lt hgt; norm_num at this; exact this
    obtain ⟨a, ha0, ha1⟩ := ENat.exists_ne_ne_of_three_le h3 (0 : F) 1
    by_cases huV : u ∈ V
    · by_cases hu0 : u = 0
      · simp [hu0]
      · obtain ⟨c₁, hM1⟩ := hM (u₀ + u) (fun h ↦ hu₀V (by simpa using V.sub_mem h huV))
        obtain ⟨c₂, hM2⟩ :=
          hM (u₀ + a • u) (fun h ↦ hu₀V (by simpa using V.sub_mem h (V.smul_mem a huV)))
        have hMu_eq : M u = (c₁ - c₀) • u₀ + c₁ • u := by
          rw [sub_smul, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm (M u)]
          rw [← hMu₀, ← map_add, hM1, smul_add]
        have h2 : (c₀ + a * (c₁ - c₀) - c₂) • u₀ = (a * (c₂ - c₁)) • u := by
          rw [map_add, map_smul, hMu₀, hMu_eq, smul_add, smul_add, smul_smul, smul_smul,
            smul_smul, ← add_assoc, ← add_smul, mul_comm c₂ a] at hM2
          rw [sub_smul, mul_sub a c₂ c₁, sub_smul, sub_eq_sub_iff_add_eq_add]
          simpa only [add_comm ((a * c₂) • u)] using hM2
        have hcoeff_u₀ : c₀ + a * (c₁ - c₀) - c₂ = 0 := by
          by_contra hne
          have hmem : (c₀ + a * (c₁ - c₀) - c₂) • u₀ ∈ V := h2 ▸ V.smul_mem _ huV
          exact hu₀V (by
            simpa [smul_smul, inv_mul_cancel₀ hne] using
              V.smul_mem (c₀ + a * (c₁ - c₀) - c₂)⁻¹ hmem)
        rw [hcoeff_u₀, zero_smul] at h2
        have hc₂₁ : c₂ = c₁ := sub_eq_zero.mp
          ((mul_eq_zero.mp ((smul_eq_zero.mp h2.symm).resolve_right hu0)).resolve_left ha0)
        rw [hc₂₁] at hcoeff_u₀
        have hc₁₀ : c₁ = c₀ := sub_eq_zero.mp ((mul_eq_zero.mp
          (show (a - 1) * (c₁ - c₀) = 0 by linear_combination hcoeff_u₀)).resolve_left
            (sub_ne_zero.mpr ha1))
        rw [hMu_eq, hc₁₀, sub_self, zero_smul, zero_add]
    · by_cases hdep : ∃ α : F, u = α • u₀
      · obtain ⟨α, rfl⟩ := hdep; rw [map_smul, hMu₀, smul_comm]
      · obtain ⟨b, hb0, hubV⟩ : ∃ b : F, b ≠ 0 ∧ u + b • u₀ ∉ V := by
          by_cases h1 : u + (1 : F) • u₀ ∉ V
          · exact ⟨1, one_ne_zero, h1⟩
          · push Not at h1
            refine ⟨a, ha0, fun haV ↦ ?_⟩
            have hdiff : (1 - a) • u₀ ∈ V :=
              (show (1 - a) • u₀ = (u + (1 : F) • u₀) - (u + a • u₀) by
                rw [sub_smul, one_smul]; abel) ▸ V.sub_mem h1 haV
            have h1a : (1 : F) - a ≠ 0 := sub_ne_zero.mpr ha1.symm
            exact hu₀V (by simpa [smul_smul, inv_mul_cancel₀ h1a] using V.smul_mem (1 - a)⁻¹ hdiff)
        exact map_eq_smul_of_indep_add M hu₀ne hb0 hMu₀ hdep (hM u huV) (hM _ hubV)

private noncomputable def colLinearEquivOfMapEq
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    {v w : Fin k → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (hmap : (colRankOneSubmodule n v).map T.toLinearMap = colRankOneSubmodule n w) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  ((LinearEquiv.ofInjective (colRankOneLinearMap n v) (colRankOneLinearMap_injective hv)).trans
    (T.ofSubmodules (colRankOneSubmodule n v) (colRankOneSubmodule n w) hmap)).trans
    (LinearEquiv.ofInjective (colRankOneLinearMap n w) (colRankOneLinearMap_injective hw)).symm

private lemma colLinearEquivOfMapEq_spec
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    {v w : Fin k → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (hmap : (colRankOneSubmodule n v).map T.toLinearMap = colRankOneSubmodule n w)
    (u : Fin n → F) :
    T (vecMulVec u v) = vecMulVec (colLinearEquivOfMapEq T hv hw hmap u) w :=
  let ev : (Fin n → F) ≃ₗ[F] colRankOneSubmodule n v :=
    LinearEquiv.ofInjective (colRankOneLinearMap n v) (colRankOneLinearMap_injective hv)
  let ew : (Fin n → F) ≃ₗ[F] colRankOneSubmodule n w :=
    LinearEquiv.ofInjective (colRankOneLinearMap n w) (colRankOneLinearMap_injective hw)
  (congrArg Subtype.val (ew.apply_symm_apply (T.ofSubmodules _ _ hmap (ev u)))).symm

private lemma isUnit_toMatrix'_of_linearEquiv {m : ℕ}
    (e : (Fin m → F) ≃ₗ[F] (Fin m → F)) : IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
  refine ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

private lemma isUnit_transpose_of_isUnit {m : ℕ} {M : Matrix (Fin m) (Fin m) F}
    (hM : IsUnit M) : IsUnit Mᵀ := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨(u : Matrix (Fin m) (Fin m) F)ᵀ, (↑u⁻¹ : Matrix (Fin m) (Fin m) F)ᵀ,
    by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩, rfl⟩

private lemma matrix_eq_sum_col_vecMulVec (X : Matrix (Fin n) (Fin k) F) :
    X = ∑ j : Fin k, vecMulVec (X.col j) (Pi.single j 1) := by
  ext i l; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Matrix.col_apply]

/-- If a linear automorphism `T` of `Matrix (Fin n) (Fin k) F` (with `1 ≤ k`) maps every
column-rank-one subspace `colRankOneSubmodule n v` (`v ≠ 0`) onto a column-rank-one subspace and
maps every row-rank-one subspace `rowRankOneSubmodule u k` outside a proper subspace `V ≠ ⊤` onto
a row-rank-one subspace, where either `V = ⊥` or `2 < ENat.card F`, then there exist invertible
matrices `A : Matrix (Fin n) (Fin n) F` and `B : Matrix (Fin k) (Fin k) F` such that
`T X = A * X * B` for all `X`. -/
theorem exists_mul_mul_of_preserves_colRankOne_and_offSubspace_rowRankOne
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (V : Submodule F (Fin n → F)) (hV : V ≠ ⊤) (hk : 1 ≤ k)
    (hcol : ∀ v : Fin k → F, v ≠ 0 →
      ∃ w : Fin k → F, w ≠ 0 ∧
        (colRankOneSubmodule n v).map T.toLinearMap = colRankOneSubmodule n w)
    (hrow : ∀ u : Fin n → F, u ∉ V →
      ∃ u' : Fin n → F, u' ≠ 0 ∧
        (rowRankOneSubmodule u k).map T.toLinearMap = rowRankOneSubmodule u' k)
    (hcard : V = ⊥ ∨ (2 : ENat) < ENat.card F) :
    ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
      IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  classical
  let v₀ : Fin k → F := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ⟨0, hk⟩)
  obtain ⟨w₀, hw₀, hmap₀⟩ := hcol v₀ hv₀
  let L₀ := colLinearEquivOfMapEq T hv₀ hw₀ hmap₀
  have hL₀ := colLinearEquivOfMapEq_spec T hv₀ hw₀ hmap₀
  have hfactor : ∀ v : Fin k → F, ∃ y : Fin k → F, ∀ u : Fin n → F,
      T (vecMulVec u v) = vecMulVec (L₀ u) y := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, fun u ↦ by rw [hv, vecMulVec_zero_right, map_zero, vecMulVec_zero_right]⟩
    · obtain ⟨w, hw, hmap⟩ := hcol v hv
      let Lv := colLinearEquivOfMapEq T hv hw hmap
      have hLv := colLinearEquivOfMapEq_spec T hv hw hmap
      have hM : ∀ u : Fin n → F, u ∉ V → ∃ c : F, (Lv.trans L₀.symm).toLinearMap u = c • u := by
        intro u huV
        have hune : u ≠ 0 := fun h ↦ huV (h ▸ V.zero_mem)
        obtain ⟨u', -, hrmap⟩ := hrow u huV
        obtain ⟨_, hy₀⟩ := mem_rowRankOneSubmodule_iff.mp (show vecMulVec (L₀ u) w₀ ∈
          rowRankOneSubmodule u' k from
            hL₀ u ▸ hrmap ▸ ⟨vecMulVec u v₀, mem_rowRankOneSubmodule_iff.mpr ⟨v₀, rfl⟩, rfl⟩)
        obtain ⟨_, hyv⟩ := mem_rowRankOneSubmodule_iff.mp (show vecMulVec (Lv u) w ∈
          rowRankOneSubmodule u' k from
            hLv u ▸ hrmap ▸ ⟨vecMulVec u v, mem_rowRankOneSubmodule_iff.mpr ⟨v, rfl⟩, rfl⟩)
        obtain ⟨α, -, hu'₀, -⟩ := (vecMulVec_eq_vecMulVec_iff
          (fun h ↦ hune (L₀.injective (by simpa using h))) hw₀).mp hy₀
        obtain ⟨β, hβ, hu'v, -⟩ := (vecMulVec_eq_vecMulVec_iff
          (fun h ↦ hune (Lv.injective (by simpa using h))) hw).mp hyv
        have hLveq : Lv u = (β⁻¹ * α) • L₀ u := by
          rw [mul_smul, ← hu'v.symm.trans hu'₀, smul_smul, inv_mul_cancel₀ hβ, one_smul]
        exact ⟨β⁻¹ * α, by
          change L₀.symm (Lv u) = (β⁻¹ * α) • u; rw [hLveq, map_smul, L₀.symm_apply_apply]⟩
      obtain ⟨c, hc⟩ := exists_smul_id_of_offSubspace (Lv.trans L₀.symm).toLinearMap V hV hcard hM
      refine ⟨c • w, fun u ↦ ?_⟩
      rw [hLv u, ← L₀.apply_symm_apply (Lv u), show L₀.symm (Lv u) = c • u from hc u, map_smul,
        smul_vecMulVec, vecMulVec_smul]
  choose g hg using hfactor
  obtain ⟨u₀, hu₀V⟩ : ∃ u₀ : Fin n → F, u₀ ∉ V := by
    by_contra! hall; exact hV (eq_top_iff.mpr fun x _ ↦ hall x)
  have hu₀ne : u₀ ≠ 0 := fun h ↦ hu₀V (h ▸ V.zero_mem)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (show L₀ u₀ ≠ 0 from
    fun h ↦ hu₀ne (L₀.injective (by simpa using h)))
  let G : (Fin k → F) →ₗ[F] (Fin k → F) :=
    { toFun := g
      map_add' := fun v₁ v₂ ↦ by
        have h := hg (v₁ + v₂) u₀
        rw [vecMulVec_add, map_add, hg v₁ u₀, hg v₂ u₀, ← vecMulVec_add] at h
        exact funext fun j ↦ mul_left_cancel₀ hi₀
          (by simpa only [vecMulVec_apply] using (congr_fun (congr_fun h i₀) j).symm)
      map_smul' := fun c v ↦ by
        have h := hg (c • v) u₀
        rw [vecMulVec_smul, map_smul, hg v u₀, ← vecMulVec_smul] at h
        refine funext fun j ↦ ?_; simp only [RingHom.id_apply]
        exact mul_left_cancel₀ hi₀ (by
          simpa only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] using
            (congr_fun (congr_fun h i₀) j).symm) }
  have hGinj : Function.Injective G := fun v₁ v₂ hGeq ↦
    rowRankOneLinearMap_injective hu₀ne (T.injective (by
      change T (vecMulVec u₀ v₁) = T (vecMulVec u₀ v₂)
      rw [hg v₁ u₀, hg v₂ u₀]; exact congrArg (vecMulVec (L₀ u₀)) hGeq))
  let Ge := LinearEquiv.ofBijective G ⟨hGinj, LinearMap.injective_iff_surjective.mp hGinj⟩
  let A := LinearMap.toMatrix' L₀.toLinearMap
  let B := (LinearMap.toMatrix' Ge.toLinearMap)ᵀ
  have hvec : ∀ (u : Fin n → F) (v : Fin k → F), T (vecMulVec u v) = A * vecMulVec u v * B := by
    intro u v
    rw [hg v u, mul_vecMulVec, vecMulVec_mul, LinearMap.toMatrix'_mulVec, ← mulVec_transpose,
      transpose_transpose, LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨A, B, isUnit_toMatrix'_of_linearEquiv L₀,
    isUnit_transpose_of_isUnit (isUnit_toMatrix'_of_linearEquiv Ge), fun X ↦ ?_⟩
  conv_lhs => rw [matrix_eq_sum_col_vecMulVec X]
  conv_rhs => rw [matrix_eq_sum_col_vecMulVec X]
  rw [map_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ hvec (X.col j) (Pi.single j 1)

private lemma not_rowRankOneSubmodule_le_colRankOneSubmodule
    (hk : 2 ≤ k) {u : Fin n → F} {v : Fin k → F} (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ rowRankOneSubmodule u k ≤ colRankOneSubmodule n v := by
  intro hle
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin k, j₁ ≠ j₀ := by
    by_cases h0 : j₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun heq ↦ Nat.one_ne_zero (congrArg Fin.val (heq.trans h0))⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  let y : Fin k → F := Pi.single j₁ (1 : F)
  have hy : y ≠ 0 := fun h ↦ (one_ne_zero (α := F)) (by simpa [y] using congr_fun h j₁)
  obtain ⟨_, hvec⟩ := mem_colRankOneSubmodule_iff.mp
    (hle (mem_rowRankOneSubmodule_iff.mpr ⟨y, rfl⟩))
  obtain ⟨_, _, _, hv_eq⟩ := (vecMulVec_eq_vecMulVec_iff hu hy).mp hvec
  exact hj₀ (by simpa [y, Pi.single_apply, hj₁.symm] using congr_fun hv_eq j₀)

private lemma rank_le_one_iff_of_rank_eq_one_iff
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, (T X).rank = 1 ↔ X.rank = 1) (X : Matrix (Fin n) (Fin k) F) :
    (T X).rank ≤ 1 ↔ X.rank ≤ 1 := by
  by_cases hX : X = 0
  · simp [hX]
  · have hTX : T X ≠ 0 := fun h ↦ hX (T.injective (by simpa using h))
    have hX0 : X.rank ≠ 0 := mt (rank_eq_zero_iff_eq_zero X).mp hX
    have hTX0 : (T X).rank ≠ 0 := mt (rank_eq_zero_iff_eq_zero (T X)).mp hTX
    rw [show ((T X).rank ≤ 1 ↔ (T X).rank = 1) from ⟨fun h ↦ by omega, le_of_eq⟩,
      show (X.rank ≤ 1 ↔ X.rank = 1) from ⟨fun h ↦ by omega, le_of_eq⟩, hT]

private lemma exists_mul_mul_of_bijective_preserves_rank_one_of_lt
    (hkn : k < n) (hk : 2 ≤ k)
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, (T X).rank = 1 ↔ X.rank = 1) :
    ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
      IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  have hT_le := rank_le_one_iff_of_rank_eq_one_iff T hT
  have hTsymm_le := rank_le_one_iff_of_rank_eq_one_iff T.symm fun Y ↦ by
    simpa only [LinearEquiv.apply_symm_apply] using (hT (T.symm Y)).symm
  have hcol_of : ∀ (S : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F),
      (∀ X, (S X).rank ≤ 1 ↔ X.rank ≤ 1) → ∀ v : Fin k → F, v ≠ 0 →
        ∃ w : Fin k → F, w ≠ 0 ∧
          (colRankOneSubmodule n v).map S.toLinearMap = colRankOneSubmodule n w := by
    intro S hS v hv
    let U := (colRankOneSubmodule n v).map S.toLinearMap
    have hU : ∀ Y ∈ U, Y.rank ≤ 1 := by
      rintro _ ⟨X, hX, rfl⟩; exact (hS X).mpr (rank_le_one_of_mem_colRankOneSubmodule hX)
    have hdimU : Module.finrank F U = n := by
      rw [LinearEquiv.finrank_map_eq, finrank_colRankOneSubmodule hv]
    rcases le_colRankOneSubmodule_or_le_rowRankOneSubmodule (Or.inr (by omega)) U hU with
        ⟨w, hw, hle⟩ | ⟨u, hu, hle⟩
    · exact ⟨w, hw, Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdimU, finrank_colRankOneSubmodule hw])⟩
    · have := Submodule.finrank_mono hle
      rw [hdimU, finrank_rowRankOneSubmodule hu] at this; omega
  have hrow : ∀ u : Fin n → F, u ∉ (⊥ : Submodule F (Fin n → F)) →
      ∃ u' : Fin n → F, u' ≠ 0 ∧
        (rowRankOneSubmodule u k).map T.toLinearMap = rowRankOneSubmodule u' k := by
    intro u hu
    have hune : u ≠ 0 := by simpa using hu
    let W := (rowRankOneSubmodule u k).map T.toLinearMap
    have hW : ∀ Y ∈ W, Y.rank ≤ 1 := by
      rintro _ ⟨X, hX, rfl⟩; exact (hT_le X).mpr (rank_le_one_of_mem_rowRankOneSubmodule hX)
    have hdimW : Module.finrank F W = k := by
      rw [LinearEquiv.finrank_map_eq, finrank_rowRankOneSubmodule hune]
    rcases le_colRankOneSubmodule_or_le_rowRankOneSubmodule (Or.inr (by omega)) W hW with
        ⟨w, hw, hle⟩ | ⟨u', hu', hle⟩
    · obtain ⟨v, hv, hsymm⟩ := hcol_of T.symm hTsymm_le w hw
      exact absurd (by
        rw [← hsymm]; intro X hX; exact ⟨T X, hle ⟨X, hX, rfl⟩, T.symm_apply_apply X⟩)
        (not_rowRankOneSubmodule_le_colRankOneSubmodule hk hune hv)
    · exact ⟨u', hu', Submodule.eq_of_le_of_finrank_eq hle
        (by rw [hdimW, finrank_rowRankOneSubmodule hu'])⟩
  have hbot_ne_top : (⊥ : Submodule F (Fin n → F)) ≠ ⊤ := fun h ↦ by
    have hmem : (fun _ : Fin n ↦ (1 : F)) ∈ (⊥ : Submodule F (Fin n → F)) := by rw [h]; trivial
    exact one_ne_zero (congr_fun ((Submodule.mem_bot F).mp hmem) ⟨0, by omega⟩)
  exact exists_mul_mul_of_preserves_colRankOne_and_offSubspace_rowRankOne T ⊥ hbot_ne_top
    (by omega) (hcol_of T hT_le) hrow (Or.inl rfl)

/-- Every bijective linear map `T` on non-square rectangular matrices `Matrix (Fin n) (Fin k) F`
(`n ≠ k`, `2 ≤ n`, `2 ≤ k`) over an arbitrary field `F` that preserves rank-one matrices has the
two-sided multiplication form `T X = A * X * B` for invertible matrices `A` and `B`. -/
theorem exists_mul_mul_of_bijective_preserves_rank_one
    (hnk : n ≠ k) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (T : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F)
    (hT : ∀ X, (T X).rank = 1 ↔ X.rank = 1) :
    ∃ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin k) (Fin k) F),
      IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  rcases lt_or_gt_of_ne hnk with hlt | hgt
  · let tr := Matrix.transposeLinearEquiv (Fin k) (Fin n) F F
    let T' := (tr.trans T).trans tr.symm
    have hT'app : ∀ Y, T' Y = (T Yᵀ)ᵀ := fun _ ↦ rfl
    have hT' : ∀ Y, (T' Y).rank = 1 ↔ Y.rank = 1 := fun Y ↦ by
      rw [hT'app, rank_transpose, hT, rank_transpose]
    obtain ⟨A', B', hA', hB', hmul⟩ :=
      exists_mul_mul_of_bijective_preserves_rank_one_of_lt hlt hn T' hT'
    refine ⟨B'ᵀ, A'ᵀ, isUnit_transpose_of_isUnit hB', isUnit_transpose_of_isUnit hA', fun X ↦ ?_⟩
    have hX := congrArg Matrix.transpose (hmul Xᵀ)
    rw [hT'app, transpose_transpose, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc] at hX
    exact hX
  · exact exists_mul_mul_of_bijective_preserves_rank_one_of_lt hgt hk T hT

end RankOnePreserver

/-! ### Concrete positive witness and sharpness counterexample -/

section ConcreteWitnesses

/-- Concrete positive witness on `Matrix (Fin 3) (Fin 2) ℚ`: explicit non-identity invertible
matrices `A` and `B` define a bijective rank-one-preserving linear map `T X = A * X * B`. -/
theorem exists_nonidentity_rankOne_preserver_fin_three_two :
    ∃ (T : Matrix (Fin 3) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 3) (Fin 2) ℚ),
      (∀ X, (T X).rank = 1 ↔ X.rank = 1) ∧
      ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (B : Matrix (Fin 2) (Fin 2) ℚ),
        A ≠ 1 ∧ B ≠ 1 ∧ IsUnit A ∧ IsUnit B ∧ ∀ X, T X = A * X * B := by
  let A : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then 1 else 0
  let Ainv : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ if i = j then (1 / 2 : ℚ) else if i = 0 ∧ j = 1 then -(1 / 4 : ℚ) else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 3 else if i = 1 ∧ j = 0 then 1 else 0
  let Binv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (1 / 3 : ℚ) else if i = 1 ∧ j = 0 then -(1 / 9 : ℚ) else 0
  have hAA : A * Ainv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hAA' : Ainv * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hBB : B * Binv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  have hBB' : Binv * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
  have hAunit : IsUnit A := ⟨⟨A, Ainv, hAA, hAA'⟩, rfl⟩
  have hBunit : IsUnit B := ⟨⟨B, Binv, hBB, hBB'⟩, rfl⟩
  let T : Matrix (Fin 3) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 3) (Fin 2) ℚ :=
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      invFun := fun Y ↦ Ainv * Y * Binv
      left_inv := fun X ↦ by
        simp only [← Matrix.mul_assoc, hAA', Matrix.one_mul]
        rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
      right_inv := fun Y ↦ by
        simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
        rw [Matrix.mul_assoc, hBB', Matrix.mul_one] }
  refine ⟨T, fun X ↦ ?_, A, B,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [A] at this,
    fun h ↦ by have := congr_fun (congr_fun h 0) 0; norm_num [B] at this,
    hAunit, hBunit, fun _ ↦ rfl⟩
  change (A * X * B).rank = 1 ↔ X.rank = 1
  rw [rank_mul_eq_left_of_isUnit_det B (A * X) ((Matrix.isUnit_iff_isUnit_det B).mp hBunit),
    rank_mul_eq_right_of_isUnit_det A X ((Matrix.isUnit_iff_isUnit_det A).mp hAunit)]

/-- Sharpness counterexample on `Matrix (Fin 2) (Fin 2) ℚ`: transposition `X ↦ Xᵀ` is a bijective
linear rank-one preserver on square $2 \times 2$ matrices that cannot be written as `X ↦ A * X * B`
for any matrices `A, B`, showing that the non-square hypothesis `n ≠ k` in
`Matrix.exists_mul_mul_of_bijective_preserves_rank_one` is necessary. -/
theorem exists_transpose_rankOne_preserver_not_mul_mul_fin_two :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ),
      (∀ X, (T X).rank = 1 ↔ X.rank = 1) ∧
      ¬ ∃ (A B : Matrix (Fin 2) (Fin 2) ℚ), ∀ X, T X = A * X * B := by
  let T := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ
  refine ⟨T, fun X ↦ by simp [T], ?_⟩
  rintro ⟨A, B, h⟩
  have hmul_single : ∀ (p q r s : Fin 2),
      (A * Matrix.single p q (1 : ℚ) * B) r s = A r p * B q s := fun p q r s ↦ by
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
  have h00 : (1 : ℚ) = A 0 0 * B 0 0 := by
    have := congr_fun (congr_fun (h (Matrix.single 0 0 1)) 0) 0
    rw [hmul_single] at this; simpa [T, Matrix.single_apply] using this
  have h10 : (0 : ℚ) = A 1 0 * B 0 0 := by
    have := congr_fun (congr_fun (h (Matrix.single 0 0 1)) 1) 0
    rw [hmul_single] at this; simpa [T, Matrix.single_apply] using this
  have hA10 : A 1 0 = 0 :=
    (mul_eq_zero.mp h10.symm).resolve_right (fun h0 ↦ one_ne_zero (by rwa [h0, mul_zero] at h00))
  have h01 : (1 : ℚ) = A 1 0 * B 1 0 := by
    have := congr_fun (congr_fun (h (Matrix.single 0 1 1)) 1) 0
    rw [hmul_single] at this; simpa [T, Matrix.single_apply] using this
  rw [hA10, zero_mul] at h01
  exact one_ne_zero h01

end ConcreteWitnesses

end Matrix
