module

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.InformationTheory.QuantumEntropy.Multipartite
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bipartite Pure-State Schmidt Rank, Support Projectors, and Tensor-Bond Rank Cut Bounds

This module develops outer-product operators `Matrix.ketBraVec`, pure-state Schmidt rank
`Matrix.schmidtRank` via `Matrix.unflattenBipartite`, reduced-state rank equality, support
projectors, and tensor-bond matrix rank cut bounds over `ℝ` and `ℂ` (`[RCLike 𝕜]`).

## Main declarations

* Outer-product density operators: `Matrix.ketBraVec`, `Matrix.ketBraVec_def`,
  `Matrix.ketBraVec_apply`, `Matrix.ketBraVec_zero`, `Matrix.isHermitian_ketBraVec`,
  `Matrix.posSemidef_ketBraVec`, `Matrix.trace_ketBraVec`, `Matrix.rank_ketBraVec_le_one`,
  `Matrix.rank_ketBraVec_eq_one_of_ne_zero`, `Matrix.mul_ketBraVec_mul`,
  `Matrix.ketBraVec_eq_pureVecDensity`.
* Bipartite reshaping & reduced-rank equality: `Matrix.partialTraceRight_ketBraVec_eq`,
  `Matrix.partialTraceLeft_ketBraVec_eq`, `Matrix.schmidtRank`, `Matrix.schmidtRank_def`,
  `Matrix.schmidtRank_zero`, `Matrix.rank_unflattenBipartite_eq_schmidtRank`,
  `Matrix.rank_partialTraceRight_ketBraVec_eq`, `Matrix.schmidtRank_le_left`,
  `Matrix.schmidtRank_le_right`, `Matrix.schmidtRank_product_le_one`.
* Support projectors & support rank ceiling: `Matrix.exists_supportProj_ketBraVec`,
  `Matrix.rank_kronecker_proj_sandwich_le`.
* Tensor-bond rank cut bounds: `Matrix.rank_sum_kronecker_ketBraVec_le`,
  `Matrix.rank_quantum_memory_cut_le`, `Matrix.ceil_sqrt_rank_le_of_quantum_memory_cut`,
  `Matrix.rank_classical_memory_cut_le`, `Matrix.rank_hybrid_memory_cut_le`.
* Concrete witnesses on `Fin 2 × Fin 2`: `Matrix.trace_ketBraVec_bellState`,
  `Matrix.schmidtRank_bellState`, `Matrix.schmidtRank_product_fin_two`,
  `Matrix.schmidtRank_zero_fin_two`, `Matrix.exists_schmidtRank_witnesses_fin_two`,
  `Matrix.exists_quantum_memory_cut_sharp_fin_two`.

## Formalization notes

None.
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix

/-! ### 1. Outer-product density operator `ketBraVec` -/

section KetBra

/-- Outer-product operator `|ψ⟩⟨ψ| = Matrix.vecMulVec ψ (star ψ)` of a vector `ψ : ι → 𝕜`. -/
def ketBraVec {ι 𝕜 : Type*} [Mul 𝕜] [Star 𝕜] (ψ : ι → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.vecMulVec ψ (star ψ)

/-- Definitional expansion of `Matrix.ketBraVec`. -/
theorem ketBraVec_def {ι 𝕜 : Type*} [Mul 𝕜] [Star 𝕜] (ψ : ι → 𝕜) :
    ketBraVec ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

@[simp, grind =]
theorem ketBraVec_apply {ι 𝕜 : Type*} [Mul 𝕜] [Star 𝕜] (ψ : ι → 𝕜) (i j : ι) :
    ketBraVec ψ i j = ψ i * star (ψ j) := by rfl

@[simp]
theorem ketBraVec_zero {ι 𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜] [StarRing 𝕜] :
    ketBraVec (0 : ι → 𝕜) = 0 := by
  rw [ketBraVec_def, star_zero, zero_vecMulVec]

/-- Every outer-product matrix `ketBraVec ψ` is Hermitian. -/
theorem isHermitian_ketBraVec {ι 𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜] [StarRing 𝕜]
    (ψ : ι → 𝕜) : (ketBraVec ψ).IsHermitian := by
  rw [IsHermitian, ketBraVec_def, conjTranspose_vecMulVec, star_star]

/-- Every outer-product matrix `ketBraVec ψ` is positive semidefinite. -/
theorem posSemidef_ketBraVec {ι 𝕜 : Type*} [RCLike 𝕜] (ψ : ι → 𝕜) :
    (ketBraVec ψ).PosSemidef := by
  refine ⟨isHermitian_ketBraVec ψ, fun x ↦ ?_⟩
  let s : 𝕜 := ∑ i ∈ x.support, star (x i) * ψ i
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ketBraVec ψ i j * xj) = s * star s := by
    dsimp only [s]
    rw [star_sum, Finset.sum_mul_sum]
    simp only [ketBraVec_apply, Finsupp.sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact mul_star_self_nonneg s

/-- The trace of `ketBraVec ψ` equals the squared Euclidean norm `∑ i, ψ i * star (ψ i)`. -/
theorem trace_ketBraVec {ι 𝕜 : Type*} [Fintype ι] [AddCommMonoid 𝕜] [Mul 𝕜] [Star 𝕜]
    (ψ : ι → 𝕜) : (ketBraVec ψ).trace = ∑ i, ψ i * star (ψ i) := by
  rfl

/-- Every outer-product matrix `ketBraVec ψ` has matrix rank at most `1`. -/
theorem rank_ketBraVec_le_one {ι 𝕜 : Type*} [Fintype ι] [CommSemiring 𝕜]
    [StrongRankCondition 𝕜] [Star 𝕜] (ψ : ι → 𝕜) : (ketBraVec ψ).rank ≤ 1 :=
  rank_vecMulVec_le ψ (star ψ)

/-- For any nonzero vector `ψ`, the outer-product matrix `ketBraVec ψ` has matrix rank `1`. -/
theorem rank_ketBraVec_eq_one_of_ne_zero {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [StarRing 𝕜]
    {ψ : ι → 𝕜} (hψ : ψ ≠ 0) : (ketBraVec ψ).rank = 1 := by
  classical
  refine le_antisymm (rank_ketBraVec_le_one ψ) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  rw [rank, Submodule.one_le_finrank_iff]
  intro hbot
  have hmem : (ketBraVec ψ) *ᵥ Pi.single i 1 ∈ LinearMap.range (ketBraVec ψ).mulVecLin :=
    ⟨Pi.single i 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hi0 := congr_fun hmem i
  simp only [mulVec_single_one, col_apply, ketBraVec_apply, Pi.zero_apply,
    mul_eq_zero, star_eq_zero] at hi0
  rcases hi0 with h | h <;> exact hi h

/-- Two-sided matrix multiplication of `ketBraVec ψ`:
`A * ketBraVec ψ * B = Matrix.vecMulVec (A *ᵥ ψ) (star (Bᴴ *ᵥ ψ))`. -/
theorem mul_ketBraVec_mul {m n ι 𝕜 : Type*} [Fintype ι] [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix m ι 𝕜) (ψ : ι → 𝕜) (B : Matrix ι n 𝕜) :
    A * ketBraVec ψ * B = Matrix.vecMulVec (A *ᵥ ψ) (star (Bᴴ *ᵥ ψ)) := by
  rw [ketBraVec_def, mul_vecMulVec, vecMulVec_mul, star_mulVec, conjTranspose_conjTranspose]

/-- Over `[RCLike 𝕜]`, `Matrix.ketBraVec ψ` coincides with `Matrix.pureVecDensity ψ`. -/
theorem ketBraVec_eq_pureVecDensity {ι 𝕜 : Type*} [RCLike 𝕜] (ψ : ι → 𝕜) :
    ketBraVec ψ = pureVecDensity ψ := by
  ext i j
  simp [ketBraVec_apply, pureVecDensity_apply]

end KetBra

/-! ### 2. Bipartite reshaping and reduced-state rank equality -/

section BipartiteSchmidt

/-- Tracing out the right subsystem of `ketBraVec ψ` yields
`unflattenBipartite ψ * (unflattenBipartite ψ)ᴴ`. -/
theorem partialTraceRight_ketBraVec_eq {k₁ k₂ 𝕜 : Type*} [Fintype k₂]
    [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    partialTraceRight (ketBraVec ψ) = unflattenBipartite ψ * (unflattenBipartite ψ)ᴴ := by
  ext i₁ i₂
  simp [partialTraceRight_apply, Matrix.mul_apply]

/-- Tracing out the left subsystem of `ketBraVec ψ` yields
`((unflattenBipartite ψ)ᴴ * unflattenBipartite ψ)ᵀ`. -/
theorem partialTraceLeft_ketBraVec_eq {k₁ k₂ 𝕜 : Type*} [Fintype k₁]
    [CommSemiring 𝕜] [Star 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    partialTraceLeft (ketBraVec ψ) = ((unflattenBipartite ψ)ᴴ * unflattenBipartite ψ)ᵀ := by
  ext j₁ j₂
  simp [partialTraceLeft_apply, Matrix.mul_apply, mul_comm]

/-- The Schmidt rank of a bipartite vector `ψ : k₁ × k₂ → 𝕜`, defined as the matrix rank of
its left partial trace `partialTraceLeft (ketBraVec ψ)`. -/
noncomputable def schmidtRank {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [CommSemiring 𝕜] [Star 𝕜] (ψ : k₁ × k₂ → 𝕜) : ℕ :=
  (partialTraceLeft (ketBraVec ψ)).rank

/-- Definitional unfolding of `Matrix.schmidtRank`. -/
theorem schmidtRank_def {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [CommSemiring 𝕜] [Star 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    schmidtRank ψ = (partialTraceLeft (ketBraVec ψ)).rank := by rfl

@[simp]
theorem schmidtRank_zero {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [CommRing 𝕜] [Nontrivial 𝕜] [StarRing 𝕜] :
    schmidtRank (0 : k₁ × k₂ → 𝕜) = 0 := by
  simp [schmidtRank_def]

/-- The matrix rank of `unflattenBipartite ψ` equals the Schmidt rank of `ψ`. -/
theorem rank_unflattenBipartite_eq_schmidtRank {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [RCLike 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    (unflattenBipartite ψ).rank = schmidtRank ψ := by
  rw [schmidtRank_def, partialTraceLeft_ketBraVec_eq, rank_transpose, rank_conjTranspose_mul_self]

/-- Equality of left and right reduced-state ranks for any pure bipartite state `ψ`:
`(partialTraceRight (ketBraVec ψ)).rank = schmidtRank ψ`. -/
theorem rank_partialTraceRight_ketBraVec_eq {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [RCLike 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    (partialTraceRight (ketBraVec ψ)).rank = schmidtRank ψ := by
  rw [partialTraceRight_ketBraVec_eq, rank_self_mul_conjTranspose,
    rank_unflattenBipartite_eq_schmidtRank]

/-- The Schmidt rank of `ψ : k₁ × k₂ → 𝕜` is at most the left dimension `Fintype.card k₁`. -/
theorem schmidtRank_le_left {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [RCLike 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    schmidtRank ψ ≤ Fintype.card k₁ :=
  (rank_unflattenBipartite_eq_schmidtRank ψ).symm.trans_le
    (unflattenBipartite ψ).rank_le_card_height

/-- The Schmidt rank of `ψ : k₁ × k₂ → 𝕜` is at most the right dimension `Fintype.card k₂`. -/
theorem schmidtRank_le_right {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [CommSemiring 𝕜] [StrongRankCondition 𝕜] [Star 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    schmidtRank ψ ≤ Fintype.card k₂ :=
  (partialTraceLeft (ketBraVec ψ)).rank_le_card_width

/-- Any product state `p ↦ ψ₁ p.1 * ψ₂ p.2` has Schmidt rank at most `1`. -/
theorem schmidtRank_product_le_one {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [RCLike 𝕜] (ψ₁ : k₁ → 𝕜) (ψ₂ : k₂ → 𝕜) :
    schmidtRank (fun p : k₁ × k₂ ↦ ψ₁ p.1 * ψ₂ p.2) ≤ 1 := by
  rw [← rank_unflattenBipartite_eq_schmidtRank]
  exact rank_vecMulVec_le ψ₁ ψ₂

end BipartiteSchmidt

/-! ### 3. Support projectors and support rank ceiling -/

section SupportProjector

private lemma mulVec_kronecker_one_eq_unflattenBipartite_mul {k₁ k₂ 𝕜 : Type*} [Fintype k₁]
    [Fintype k₂] [DecidableEq k₂] [CommSemiring 𝕜]
    (P : Matrix k₁ k₁ 𝕜) (ψ : k₁ × k₂ → 𝕜) (i : k₁) (j : k₂) :
    ((P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) *ᵥ ψ) (i, j) = (P * unflattenBipartite ψ) i j := by
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, unflattenBipartite_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j
    (fun j' _ hj' ↦ by simp [Ne.symm hj'])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- Existence of a left orthogonal support projector for any pure bipartite state `ψ`: there
exists a Hermitian idempotent `P : Matrix k₁ k₁ 𝕜` of rank `schmidtRank ψ` whose lift `P ⊗ₖ 1`
acts as a two-sided identity on `ketBraVec ψ`. -/
theorem exists_supportProj_ketBraVec {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₂] [RCLike 𝕜] (ψ : k₁ × k₂ → 𝕜) :
    ∃ P : Matrix k₁ k₁ 𝕜,
      P.IsHermitian ∧ P * P = P ∧ P.rank = schmidtRank ψ ∧
        (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * ketBraVec ψ = ketBraVec ψ ∧
        ketBraVec ψ * (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) = ketBraVec ψ := by
  classical
  let ρ₁ : Matrix k₁ k₁ 𝕜 := partialTraceRight (ketBraVec ψ)
  have hρ₁ : ρ₁.PosSemidef := (posSemidef_ketBraVec ψ).partialTraceRight
  let W : Matrix k₁ (SupportIdx hρ₁) 𝕜 := supportIsometry hρ₁
  let P : Matrix k₁ k₁ 𝕜 := W * Wᴴ
  have hWiso : Wᴴ * W = 1 := conjTranspose_mul_supportIsometry hρ₁
  have hPherm : P.IsHermitian := isHermitian_mul_conjTranspose_self W
  have hPidem : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W Wᴴ, hWiso, Matrix.one_mul]
  have hWrank : W.rank = Fintype.card (SupportIdx hρ₁) := by
    refine le_antisymm W.rank_le_card_width ?_
    rw [← Matrix.rank_one (R := 𝕜), ← hWiso]
    exact rank_mul_le_right Wᴴ W
  have hPrank : P.rank = schmidtRank ψ := by
    rw [← rank_partialTraceRight_ketBraVec_eq ψ]
    change P.rank = ρ₁.rank
    rw [rank_self_mul_conjTranspose, hWrank, hρ₁.isHermitian.rank_eq_card_non_zero_eigs]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
    exact ⟨ne_of_gt, fun ha ↦ lt_of_le_of_ne (hρ₁.eigenvalues_nonneg a) ha.symm⟩
  have hPB_zero : (1 - P) * unflattenBipartite ψ = 0 := by
    let Q : Matrix k₁ k₁ 𝕜 := 1 - P
    have hQherm : Qᴴ = Q := by simp [Q, conjTranspose_sub, hPherm.eq]
    have hQrho : Q * ρ₁ = 0 := one_sub_supportIsometry_mul_conjTranspose_mul hρ₁
    have hgram' : (Q * unflattenBipartite ψ) * (Q * unflattenBipartite ψ)ᴴ = 0 := by
      calc (Q * unflattenBipartite ψ) * (Q * unflattenBipartite ψ)ᴴ
          = Q * (unflattenBipartite ψ * (unflattenBipartite ψ)ᴴ) * Qᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Q * ρ₁ * Q := by rw [← partialTraceRight_ketBraVec_eq ψ, hQherm]
        _ = 0 := by rw [hQrho, Matrix.zero_mul]
    have hconj : (Q * unflattenBipartite ψ)ᴴ = 0 :=
      conjTranspose_mul_self_eq_zero.mp (by simpa [conjTranspose_conjTranspose] using hgram')
    simpa using congrArg conjTranspose hconj
  have hPB : P * unflattenBipartite ψ = unflattenBipartite ψ := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hPB_zero
    exact hPB_zero.symm
  have hmulVec : (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) *ᵥ ψ = ψ := by
    ext ⟨i, j⟩
    rw [mulVec_kronecker_one_eq_unflattenBipartite_mul, hPB, unflattenBipartite_apply]
  have hleft : (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * ketBraVec ψ = ketBraVec ψ := by
    rw [← Matrix.mul_one ((P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * ketBraVec ψ),
      mul_ketBraVec_mul, hmulVec, conjTranspose_one, one_mulVec, ← ketBraVec_def]
  have hright : ketBraVec ψ * (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) = ketBraVec ψ := by
    have hconj := congrArg conjTranspose hleft
    simpa [conjTranspose_mul, conjTranspose_kronecker, (isHermitian_ketBraVec ψ).eq, hPherm.eq]
      using hconj
  exact ⟨P, hPherm, hPidem, hPrank, hleft, hright⟩

/-- Support rank ceiling: if `(P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * M * (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) = M`
and `P.rank ≤ s`, then `M.rank ≤ s * Fintype.card k₂`. -/
theorem rank_kronecker_proj_sandwich_le {k₁ k₂ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [DecidableEq k₂] [Field 𝕜]
    {P : Matrix k₁ k₁ 𝕜} {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {s : ℕ}
    (hM : (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * M * (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) = M)
    (hP : P.rank ≤ s) :
    M.rank ≤ s * Fintype.card k₂ := by
  calc M.rank
      = ((P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * M * (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜))).rank := by rw [hM]
    _ ≤ ((P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)) * M).rank := rank_mul_le_left _ _
    _ ≤ (P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)).rank := rank_mul_le_left _ _
    _ = P.rank * (1 : Matrix k₂ k₂ 𝕜).rank := rank_kronecker P 1
    _ = P.rank * Fintype.card k₂ := by rw [rank_one]
    _ ≤ s * Fintype.card k₂ := Nat.mul_le_mul_right _ hP

end SupportProjector

/-! ### 4. Tensor-bond rank cut bounds -/

section TensorBondCut

private lemma rank_smul_le {m n 𝕜 : Type*} [Fintype n] [CommRing 𝕜]
    [StrongRankCondition 𝕜] (c : 𝕜) (X : Matrix m n 𝕜) :
    (c • X).rank ≤ X.rank := by
  classical
  rw [show c • X = X * (c • (1 : Matrix n n 𝕜)) by rw [Matrix.mul_smul, Matrix.mul_one]]
  exact rank_mul_le_left X _

private lemma rank_sum_le {ι m n 𝕜 : Type*} [Fintype n] [Field 𝕜]
    (s : Finset ι) (f : ι → Matrix m n 𝕜) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le (f i) (∑ j ∈ s, f j)).trans (Nat.add_le_add_left ih _)

/-- General tensor-bond rank cut bound: if
`M = c • ∑ γ : Γ, ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)`,
then `M.rank ≤ Fintype.card Γ`, `M.rank ≤ schmidtRank ψ * Fintype.card k₂`, and
`M.rank ≤ Fintype.card k₂ ^ 2`. -/
theorem rank_sum_kronecker_ketBraVec_le {k₁ k₂ Γ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [Fintype Γ] [DecidableEq k₁] [RCLike 𝕜]
    {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {A B : Γ → Matrix k₂ k₂ 𝕜} {c : 𝕜}
    {ψ : k₁ × k₂ → 𝕜}
    (hM : M = c • ∑ γ : Γ,
      ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) :
    M.rank ≤ Fintype.card Γ ∧
      M.rank ≤ schmidtRank ψ * Fintype.card k₂ ∧
      M.rank ≤ Fintype.card k₂ ^ 2 := by
  classical
  let T : Γ → Matrix (k₁ × k₂) (k₁ × k₂) 𝕜 := fun γ ↦
    ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)
  change M = c • ∑ γ : Γ, T γ at hM
  have hcard : M.rank ≤ Fintype.card Γ := by
    rw [hM]
    refine (rank_smul_le c _).trans ((rank_sum_le Finset.univ T).trans ?_)
    calc ∑ γ : Γ, (T γ).rank
        ≤ ∑ _γ : Γ, 1 := Finset.sum_le_sum fun γ _ ↦
          (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_ketBraVec_le_one ψ))
      _ = Fintype.card Γ := by simp
  obtain ⟨P, -, -, hPrank, hPleft, hPright⟩ := exists_supportProj_ketBraVec ψ
  let Q : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜 := P ⊗ₖ (1 : Matrix k₂ k₂ 𝕜)
  have hQT (γ : Γ) : Q * T γ * Q = T γ := by
    have hcommA : Q * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) = ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * Q := by
      simp only [Q, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hcommB : ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ) * Q = Q * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ) := by
      simp only [Q, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc Q * T γ * Q
        = (Q * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ)) * ketBraVec ψ *
            (((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ) * Q) := by
          simp only [T, Matrix.mul_assoc]
      _ = (((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * Q) * ketBraVec ψ *
            (Q * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) := by
          rw [hcommA, hcommB]
      _ = ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * (Q * ketBraVec ψ) *
            (Q * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * (ketBraVec ψ * Q) *
            ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ) := by
          rw [hPleft]
          simp only [Matrix.mul_assoc]
      _ = T γ := by
          rw [hPright]
  have hQM : Q * M * Q = M := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun γ _ ↦ hQT γ
  have hschmidt : M.rank ≤ schmidtRank ψ * Fintype.card k₂ :=
    rank_kronecker_proj_sandwich_le hQM hPrank.le
  have hright : M.rank ≤ Fintype.card k₂ ^ 2 := by
    calc M.rank
        ≤ schmidtRank ψ * Fintype.card k₂ := hschmidt
      _ ≤ Fintype.card k₂ * Fintype.card k₂ :=
        Nat.mul_le_mul_right _ (schmidtRank_le_right ψ)
      _ = Fintype.card k₂ ^ 2 := (sq _).symm
  exact ⟨hcard, hschmidt, hright⟩

/-- Doubled quantum memory bond cut bound (`Γ = ι × ι`): `M.rank ≤ Fintype.card ι ^ 2`. -/
theorem rank_quantum_memory_cut_le {k₁ k₂ ι 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [Fintype ι] [DecidableEq k₁] [RCLike 𝕜]
    {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {A B : ι × ι → Matrix k₂ k₂ 𝕜} {c : 𝕜}
    {ψ : k₁ × k₂ → 𝕜}
    (hM : M = c • ∑ γ : ι × ι,
      ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) :
    M.rank ≤ Fintype.card ι ^ 2 := by
  simpa [Fintype.card_prod, sq] using (rank_sum_kronecker_ketBraVec_le hM).1

/-- Square-root memory dimension lower bound from a doubled quantum memory cut (`Γ = ι × ι`):
`Nat.ceil (Real.sqrt M.rank) ≤ Fintype.card ι`. -/
theorem ceil_sqrt_rank_le_of_quantum_memory_cut {k₁ k₂ ι 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [Fintype ι] [DecidableEq k₁] [RCLike 𝕜]
    {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {A B : ι × ι → Matrix k₂ k₂ 𝕜} {c : 𝕜}
    {ψ : k₁ × k₂ → 𝕜}
    (hM : M = c • ∑ γ : ι × ι,
      ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) :
    Nat.ceil (Real.sqrt M.rank) ≤ Fintype.card ι := by
  refine Nat.ceil_le.mpr ?_
  have hrank : (M.rank : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    exact_mod_cast rank_quantum_memory_cut_le hM
  exact (Real.sqrt_le_sqrt hrank).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

/-- Classical memory bond cut bound (`Γ = κ`): `M.rank ≤ Fintype.card κ`. -/
theorem rank_classical_memory_cut_le {k₁ k₂ κ 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [Fintype κ] [DecidableEq k₁] [RCLike 𝕜]
    {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {A B : κ → Matrix k₂ k₂ 𝕜} {c : 𝕜}
    {ψ : k₁ × k₂ → 𝕜}
    (hM : M = c • ∑ γ : κ,
      ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) :
    M.rank ≤ Fintype.card κ :=
  (rank_sum_kronecker_ketBraVec_le hM).1

/-- Hybrid classical-quantum memory bond cut bound (`Γ = κ × (ι × ι)`):
`M.rank ≤ Fintype.card κ * Fintype.card ι ^ 2`. -/
theorem rank_hybrid_memory_cut_le {k₁ k₂ κ ι 𝕜 : Type*} [Fintype k₁] [Fintype k₂]
    [Fintype κ] [Fintype ι] [DecidableEq k₁] [RCLike 𝕜]
    {M : Matrix (k₁ × k₂) (k₁ × k₂) 𝕜} {A B : κ × (ι × ι) → Matrix k₂ k₂ 𝕜} {c : 𝕜}
    {ψ : k₁ × k₂ → 𝕜}
    (hM : M = c • ∑ γ : κ × (ι × ι),
      ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ A γ) * ketBraVec ψ * ((1 : Matrix k₁ k₁ 𝕜) ⊗ₖ B γ)) :
    M.rank ≤ Fintype.card κ * Fintype.card ι ^ 2 := by
  simpa [Fintype.card_prod, sq] using (rank_sum_kronecker_ketBraVec_le hM).1

end TensorBondCut

/-! ### 5. Concrete witnesses on `Fin 2 × Fin 2` -/

section Witnesses

private lemma trace_ketBraVec_bellVec {𝕜 : Type*} [RCLike 𝕜] :
    (ketBraVec (fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) else 0)).trace = 1 := by
  rw [trace_ketBraVec, Fintype.sum_prod_type]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, ↓reduceIte, h01, h10, RCLike.star_def,
    map_zero, mul_zero, add_zero, zero_add, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← RCLike.ofReal_add, hsq, RCLike.ofReal_one]

private lemma schmidtRank_bellVec {𝕜 : Type*} [RCLike 𝕜] :
    schmidtRank (fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) else 0) = 2 := by
  let ψ : Fin 2 × Fin 2 → 𝕜 := fun p ↦
    if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) else 0
  have hmat : unflattenBipartite ψ =
      (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext i j
    by_cases hij : i = j <;> simp [ψ, hij]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [← rank_unflattenBipartite_eq_schmidtRank, hmat,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc), rank_one,
    Fintype.card_fin]

/-- The canonical complex Bell state outer product `ketBraVec bellState` has unit trace. -/
theorem trace_ketBraVec_bellState :
    (ketBraVec bellState).trace = 1 := by
  have hbell : bellState = fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
    funext bellState_apply
  rw [hbell]
  exact trace_ketBraVec_bellVec

/-- The canonical complex Bell state on `Fin 2 × Fin 2` has Schmidt rank `2`. -/
theorem schmidtRank_bellState :
    schmidtRank bellState = 2 := by
  have hbell : bellState = fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
    funext bellState_apply
  rw [hbell]
  exact schmidtRank_bellVec

/-- A nonzero product state on `Fin 2 × Fin 2` has Schmidt rank `1`. -/
theorem schmidtRank_product_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    schmidtRank (fun p : Fin 2 × Fin 2 ↦
      (if p.1 = 0 then (1 : 𝕜) else 0) * (if p.2 = 0 then (1 : 𝕜) else 0)) = 1 := by
  let ψ₁ : Fin 2 → 𝕜 := fun i ↦ if i = 0 then 1 else 0
  let ψ₂ : Fin 2 → 𝕜 := fun j ↦ if j = 0 then 1 else 0
  have hle : schmidtRank (fun p : Fin 2 × Fin 2 ↦ ψ₁ p.1 * ψ₂ p.2) ≤ 1 :=
    schmidtRank_product_le_one ψ₁ ψ₂
  have hpos : 1 ≤ schmidtRank (fun p : Fin 2 × Fin 2 ↦ ψ₁ p.1 * ψ₂ p.2) := by
    rw [← rank_unflattenBipartite_eq_schmidtRank, rank, Submodule.one_le_finrank_iff]
    intro hbot
    have hmem : unflattenBipartite (fun p : Fin 2 × Fin 2 ↦ ψ₁ p.1 * ψ₂ p.2) *ᵥ Pi.single 0 1 ∈
        LinearMap.range
          (unflattenBipartite (fun p : Fin 2 × Fin 2 ↦ ψ₁ p.1 * ψ₂ p.2)).mulVecLin :=
      ⟨Pi.single 0 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h00 := congr_fun hmem 0
    simp [ψ₁, ψ₂] at h00
  exact le_antisymm hle hpos

/-- The zero state on `Fin 2 × Fin 2` has Schmidt rank `0`. -/
theorem schmidtRank_zero_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    schmidtRank (0 : Fin 2 × Fin 2 → 𝕜) = 0 :=
  schmidtRank_zero

/-- Combined Schmidt rank witnesses on `Fin 2 × Fin 2`: Bell-type state (`2`), product state
(`1`), and zero state (`0`). -/
theorem exists_schmidtRank_witnesses_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    (∃ ψ₂ : Fin 2 × Fin 2 → 𝕜, (ketBraVec ψ₂).trace = 1 ∧ schmidtRank ψ₂ = 2) ∧
    (∃ ψ₁ : Fin 2 × Fin 2 → 𝕜, (ketBraVec ψ₁).trace = 1 ∧ schmidtRank ψ₁ = 1) ∧
    (∃ ψ₀ : Fin 2 × Fin 2 → 𝕜, (ketBraVec ψ₀).trace = 0 ∧ schmidtRank ψ₀ = 0) := by
  let ψ₂ : Fin 2 × Fin 2 → 𝕜 := fun p ↦
    if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : 𝕜) else 0
  let ψ₁ : Fin 2 × Fin 2 → 𝕜 := fun p ↦
    (if p.1 = 0 then (1 : 𝕜) else 0) * (if p.2 = 0 then (1 : 𝕜) else 0)
  have htr₁ : (ketBraVec ψ₁).trace = 1 := by
    rw [trace_ketBraVec, Fintype.sum_prod_type]
    simp [ψ₁]
  exact ⟨⟨ψ₂, trace_ketBraVec_bellVec, schmidtRank_bellVec⟩,
    ⟨ψ₁, htr₁, schmidtRank_product_fin_two⟩,
    ⟨0, by simp, schmidtRank_zero_fin_two⟩⟩

/-- Sharpness witness for `rank_quantum_memory_cut_le` on `Fin 2 × Fin 2`: with `ι = Fin 2`
(`d_m = 2`), there exists a tensor-bond operator attaining `M.rank = 4 = 2 ^ 2` and
`Nat.ceil (Real.sqrt M.rank) = 2`. -/
theorem exists_quantum_memory_cut_sharp_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A B : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜) (ψ : Fin 2 × Fin 2 → 𝕜),
      let M := (1 : 𝕜) • ∑ γ : Fin 2 × Fin 2,
        ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ A γ) * ketBraVec ψ *
          ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ B γ)
      M.rank = 4 ∧ Nat.ceil (Real.sqrt M.rank) = 2 := by
  let A : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 := fun γ ↦ Matrix.single γ.2 γ.1 1
  let B : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 := fun γ ↦ Matrix.single γ.1 γ.2 1
  let ψ : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  refine ⟨A, B, ψ, ?_⟩
  dsimp only
  have hM : (1 : 𝕜) • ∑ γ : Fin 2 × Fin 2,
      ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ A γ) * ketBraVec ψ *
        ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ B γ) =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) := by
    rw [one_smul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
      ketBraVec_apply, Fintype.sum_prod_type]
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [A, B, ψ, Fin.sum_univ_two]
  rw [hM, rank_one, Fintype.card_prod, Fintype.card_fin]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Witnesses

end Matrix
