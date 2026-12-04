module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Matrix.PinvPerturbation
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Constant-Rank Continuity of the Moore–Penrose Pseudoinverse

Lower semicontinuity of matrix rank, the Stewart–Wedin–Koliha constant-rank continuity equivalence
for the Moore–Penrose pseudoinverse `Matrix.pinv` over `[RCLike 𝕜]`, asymptotic rank stabilization
and entrywise pseudoinverse consistency in probability under congruence `C * VHat n ω * Cᴴ`, and
`Fin 2` positive and rank-jump sharpness witnesses under standard Lean axioms.

## Main declarations

- **Lower semicontinuity of matrix rank**:
  `Matrix.isOpen_setOf_le_rank`, `Matrix.eventually_nhds_rank_ge`, `Matrix.rank_ge_of_norm_sub_lt`,
  `Matrix.eventually_rank_ge_of_tendsto`, `Matrix.eventually_rank_ge_of_tendsto_entrywise`.
- **Stewart–Wedin–Koliha constant-rank continuity of `Matrix.pinv`**:
  `Matrix.continuousWithinAt_pinv_setOf_rank_eq`,
  `Matrix.continuousWithinAt_pinv_setOf_rank_le`, `Matrix.tendsto_pinv_of_rank_eq`,
  `Matrix.tendsto_pinv_of_rank_le`, `Matrix.tendsto_pinv_entrywise_of_rank_eq`,
  `Matrix.tendsto_norm_pinv_sub_of_rank_eq`,
  `Matrix.exists_pos_pinv_norm_sub_lt_of_rank_le`.
- **Congruence constant-rank convergence in probability**:
  `Matrix.tendsto_measureReal_rank_eq_one`, `Matrix.tendsto_measureReal_pinv_sub_ge`,
  `Matrix.tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one_of_tendsto`,
  `Matrix.tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one`,
  `Matrix.tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge_of_tendsto`,
  `Matrix.tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge`,
  `Matrix.tendsto_measureReal_rank_mul_mul_transpose_eq_one`,
  `Matrix.tendsto_measureReal_pinv_mul_mul_transpose_sub_ge`.
- **`Fin 2` positive and sharpness witnesses (under standard Lean axioms)**:
  `Matrix.exists_fin_two_constant_rank_pinv_tendsto`,
  `Matrix.exists_fin_two_pinv_not_tendsto_of_rank_jump`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Lower Semicontinuity of Matrix Rank -/

section RankLowerSemicontinuity

private lemma continuous_submatrix_apply {R m k m' k' : Type*} [TopologicalSpace R]
    (f : m' → m) (g : k' → k) :
    Continuous (fun A : Matrix m k R ↦ A.submatrix f g) :=
  continuous_id.matrix_submatrix f g

private lemma continuousAt_matrix_iff {X R m k : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → Matrix m k R} {x : X} :
    ContinuousAt f x ↔ ∀ i j, ContinuousAt (fun y ↦ f y i j) x := by
  refine ⟨fun hf i j ↦ (continuous_apply_apply i j).continuousAt.comp hf, fun h ↦ ?_⟩
  have hpi : ContinuousAt (fun y i j ↦ f y i j) x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ h i j
  have hof : Continuous (Matrix.of : (m → k → R) → Matrix m k R) := continuous_id.matrixOf
  exact hof.continuousAt.comp hpi

private lemma continuousAt_matrix_mul {X R m n p : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Fintype n] [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R]
    {f : X → Matrix m n R} {g : X → Matrix n p R} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk_nhds hg)

private lemma tendsto_matrix_iff_forall_tendsto {R ι m k : Type*} [TopologicalSpace R]
    {l : Filter ι} {A : ι → Matrix m k R} {A₀ : Matrix m k R} :
    Tendsto A l (𝓝 A₀) ↔ ∀ i j, Tendsto (fun n ↦ A n i j) l (𝓝 (A₀ i j)) := by
  refine ⟨fun h i j ↦ (continuous_apply_apply i j).continuousAt.tendsto.comp h, fun h ↦ ?_⟩
  have hpi : Tendsto (fun n i j ↦ A n i j) l (𝓝 (fun i j ↦ A₀ i j)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
  have hof : Continuous (Matrix.of : (m → k → R) → Matrix m k R) := continuous_id.matrixOf
  exact hof.continuousAt.tendsto.comp hpi

private lemma tendsto_matrix_mul {R ι m n p : Type*} [TopologicalSpace R] [Fintype n]
    [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R] {l : Filter ι}
    {f : ι → Matrix m n R} {g : ι → Matrix n p R} {f₀ : Matrix m n R} {g₀ : Matrix n p R}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun t ↦ f t * g t) l (𝓝 (f₀ * g₀)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

/-- Over a `T₁` topological field `𝕜`, for every `r : ℕ`, the set of rectangular matrices
`A : Matrix m k 𝕜` of rank at least `r` is open in the entrywise topology. -/
theorem isOpen_setOf_le_rank {𝕜 m k : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [T1Space 𝕜] [Finite m] [Fintype k] (r : ℕ) :
    IsOpen {A : Matrix m k 𝕜 | r ≤ A.rank} := by
  have hset : {A : Matrix m k 𝕜 | r ≤ A.rank} =
      ⋃ (r_emb : Fin r ↪ m), ⋃ (c_emb : Fin r ↪ k),
        {A : Matrix m k 𝕜 | (A.submatrix r_emb c_emb).det ≠ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, le_rank_iff_exists_det_submatrix_ne_zero, Set.mem_iUnion]
  rw [hset]
  refine isOpen_iUnion fun r_emb ↦ isOpen_iUnion fun c_emb ↦ ?_
  have hcont : Continuous (fun A : Matrix m k 𝕜 ↦ (A.submatrix r_emb c_emb).det) :=
    continuous_id.matrix_det.comp (continuous_submatrix_apply r_emb c_emb)
  exact isOpen_compl_singleton.preimage hcont

/-- Matrix rank is lower semicontinuous in the entrywise topology: for every `A₀ : Matrix m k 𝕜`
over a `T₁` topological field, `A₀.rank ≤ B.rank` holds for `B` in a neighborhood of `A₀`. -/
theorem eventually_nhds_rank_ge {𝕜 m k : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] [Finite m] [Fintype k] (A₀ : Matrix m k 𝕜) :
    ∀ᶠ B in 𝓝 A₀, A₀.rank ≤ B.rank :=
  (isOpen_setOf_le_rank A₀.rank).mem_nhds (show A₀.rank ≤ A₀.rank from le_rfl)

private lemma exists_pos_forall_mem_of_mem_nhds {𝕜 m n : Type*} [SeminormedAddCommGroup 𝕜]
    [Finite m] [Finite n] {X₀ : Matrix m n 𝕜} {U : Set (Matrix m n 𝕜)} (hU : U ∈ 𝓝 X₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix m n 𝕜, (∀ a b, ‖B a b - X₀ a b‖ < δ) → B ∈ U := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hcont : Continuous (Matrix.of : (m → n → 𝕜) → Matrix m n 𝕜) := continuous_id.matrixOf
  have hpre : Matrix.of ⁻¹' U ∈ 𝓝 (fun a b ↦ X₀ a b) := hcont.continuousAt.preimage_mem_nhds hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨δ, hδ, fun B hB ↦ ?_⟩
  have hmem : (fun a b ↦ B a b) ∈ Metric.ball (fun a b ↦ X₀ a b) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro a
    rw [dist_pi_lt_iff hδ]
    intro b
    simpa only [dist_eq_norm] using hB a b
  exact hball hmem

/-- Quantitative entrywise lower semicontinuity of matrix rank over a normed field `𝕜`: for every
`A₀ : Matrix m k 𝕜`, there exists `δ > 0` such that any `B : Matrix m k 𝕜` satisfying
`∀ i j, ‖B i j - A₀ i j‖ < δ` satisfies `A₀.rank ≤ B.rank`. -/
theorem rank_ge_of_norm_sub_lt {𝕜 m k : Type*} [NormedField 𝕜] [Finite m] [Fintype k]
    (A₀ : Matrix m k 𝕜) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix m k 𝕜, (∀ i j, ‖B i j - A₀ i j‖ < δ) → A₀.rank ≤ B.rank :=
  exists_pos_forall_mem_of_mem_nhds (eventually_nhds_rank_ge A₀)

/-- If `A : ι → Matrix m k 𝕜` converges to `A₀` along a filter `l` over a `T₁` topological field,
then eventually `A₀.rank ≤ (A n).rank` along `l`. -/
theorem eventually_rank_ge_of_tendsto {𝕜 ι m k : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] [Finite m] [Fintype k] {l : Filter ι}
    {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜} (hA : Tendsto A l (𝓝 A₀)) :
    ∀ᶠ n in l, A₀.rank ≤ (A n).rank :=
  hA.eventually (eventually_nhds_rank_ge A₀)

/-- Entrywise filter lower semicontinuity of matrix rank: if every entry `A n i j` tends to
`A₀ i j` along `l`, then eventually `A₀.rank ≤ (A n).rank` along `l`. -/
theorem eventually_rank_ge_of_tendsto_entrywise {𝕜 ι m k : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] [Finite m] [Fintype k] {l : Filter ι}
    {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : ∀ i j, Tendsto (fun n ↦ A n i j) l (𝓝 (A₀ i j))) :
    ∀ᶠ n in l, A₀.rank ≤ (A n).rank :=
  eventually_rank_ge_of_tendsto (tendsto_matrix_iff_forall_tendsto.mpr hA)

end RankLowerSemicontinuity

/-! ### 2. Stewart–Wedin–Koliha Constant-Rank Continuity of `Matrix.pinv` -/

section MoorePenroseContinuity

private lemma pinv_submatrix_equiv {R m k m' k' : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (A : Matrix m k R) (e₁ : m' ≃ m) (e₂ : k' ≃ k) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, mul_pinv_mul_self]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_submatrix, (isHermitian_mul_pinv A).eq]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_submatrix, (isHermitian_pinv_mul A).eq]

private lemma rank_submatrix_equiv_both {R m k m' k' : Type*} [CommRing R]
    [Fintype k] [Fintype k'] (A : Matrix m k R) (e₁ : m' ≃ m) (e₂ : k' ≃ k) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  let φ : (m' → R) ≃ₗ[R] (m → R) := LinearEquiv.funCongrLeft R R e₁.symm
  have hmul : ∀ x : k' → R, φ ((A.submatrix e₁ e₂) *ᵥ x) = A *ᵥ (x ∘ e₂.symm) := fun x ↦ by
    ext i
    change ∑ j' : k', A (e₁ (e₁.symm i)) (e₂ j') * x j' = ∑ j : k, A i j * x (e₂.symm j)
    rw [e₁.apply_symm_apply, ← e₂.sum_comp]
    simp only [e₂.symm_apply_apply]
  have hmap : Submodule.map φ.toLinearMap (LinearMap.range (A.submatrix e₁ e₂).mulVecLin) =
      LinearMap.range A.mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, mulVecLin_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x ∘ e₂.symm, (hmul x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(A.submatrix e₁ e₂) *ᵥ (x ∘ e₂), ⟨x ∘ e₂, rfl⟩, ?_⟩
      rw [hmul (x ∘ e₂)]
      congr 1; ext j; simp
  have heq : LinearMap.range (A.submatrix e₁ e₂).mulVecLin ≃ₗ[R] LinearMap.range A.mulVecLin :=
    (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).trans (LinearEquiv.ofEq _ _ hmap)
  exact LinearEquiv.finrank_eq heq

private def schurLeftFactor {R r m₂ k₂ : Type*} [CommRing R] [Fintype r] [DecidableEq r]
    (M : Matrix (r ⊕ m₂) (r ⊕ k₂) R) : Matrix (r ⊕ m₂) r R :=
  fromRows 1 (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹)

private def schurRightFactor {R r m₂ k₂ : Type*}
    (M : Matrix (r ⊕ m₂) (r ⊕ k₂) R) : Matrix r (r ⊕ k₂) R :=
  fromCols M.toBlocks₁₁ M.toBlocks₁₂

private def schurPinvFormula {R r m₂ k₂ : Type*} [CommRing R] [StarRing R]
    [Fintype r] [DecidableEq r] [Fintype m₂] [Fintype k₂]
    (M : Matrix (r ⊕ m₂) (r ⊕ k₂) R) : Matrix (r ⊕ k₂) (r ⊕ m₂) R :=
  (schurRightFactor M)ᴴ * (schurRightFactor M * (schurRightFactor M)ᴴ)⁻¹ *
    ((schurLeftFactor M)ᴴ * schurLeftFactor M)⁻¹ * (schurLeftFactor M)ᴴ

private lemma rank_schurLeftFactor {K r m₂ k₂ : Type*} [Field K] [Fintype r] [DecidableEq r]
    (M : Matrix (r ⊕ m₂) (r ⊕ k₂) K) :
    (schurLeftFactor M).rank = Fintype.card r := by
  rw [rank_eq_card_iff_mulVec_injective]
  intro x y hxy
  ext i
  simpa [schurLeftFactor, mulVec, dotProduct, Matrix.one_apply] using congrFun hxy (Sum.inl i)

private lemma rank_schurRightFactor_of_isUnit {K r m₂ k₂ : Type*} [Field K]
    [Fintype r] [DecidableEq r] [Fintype k₂]
    {M : Matrix (r ⊕ m₂) (r ⊕ k₂) K} (h11 : IsUnit M.toBlocks₁₁) :
    (schurRightFactor M).rank = Fintype.card r := by
  rw [rank_eq_card_iff_vecMul_injective]
  have hdet : IsUnit M.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).mp h11
  intro x y hxy
  have hmul : ∀ z : r → K,
      (fun j ↦ vecMul z (schurRightFactor M) (Sum.inl j)) = vecMul z M.toBlocks₁₁ := by
    intro z; ext j; simp [schurRightFactor, vecMul, dotProduct]
  have hxy1 : vecMul x M.toBlocks₁₁ = vecMul y M.toBlocks₁₁ := by
    rw [← hmul x, ← hmul y]
    exact congrArg (fun v ↦ fun j ↦ v (Sum.inl j)) hxy
  have hinj : vecMul (vecMul x M.toBlocks₁₁) M.toBlocks₁₁⁻¹ =
      vecMul (vecMul y M.toBlocks₁₁) M.toBlocks₁₁⁻¹ := congrArg (fun v ↦ vecMul v _) hxy1
  simpa only [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one] using hinj

private lemma eq_schurFactors_of_isUnit_and_rank_eq {K r m₂ k₂ : Type*} [Field K]
    [Fintype r] [DecidableEq r] [Finite m₂] [Fintype k₂]
    {M : Matrix (r ⊕ m₂) (r ⊕ k₂) K} (h11 : IsUnit M.toBlocks₁₁)
    (hrank : M.rank = Fintype.card r) :
    M = schurLeftFactor M * schurRightFactor M := by
  have hdet : IsUnit M.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).mp h11
  have h11_rank : M.toBlocks₁₁.rank = Fintype.card r := by
    rw [rank_eq_card_iff_mulVec_injective]
    intro x y hxy
    have h := congrArg M.toBlocks₁₁⁻¹.mulVec hxy
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] using h
  have hfb_rank :
      (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).rank =
        M.toBlocks₁₁.rank := by
    rw [fromBlocks_toBlocks, hrank, h11_rank]
  have hSchur : M.toBlocks₂₂ = M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ :=
    (rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ h11).mp hfb_rank
  have hprod : schurLeftFactor M * schurRightFactor M =
      fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · change ((1 : Matrix r r K) * M.toBlocks₁₁) i j = M.toBlocks₁₁ i j
      rw [Matrix.one_mul]
    · change ((1 : Matrix r r K) * M.toBlocks₁₂) i j = M.toBlocks₁₂ i j
      rw [Matrix.one_mul]
    · change (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₁) i j = M.toBlocks₂₁ i j
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
    · change (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) i j = M.toBlocks₂₂ i j
      rw [hSchur]
  rw [hprod, fromBlocks_toBlocks]

private lemma pinv_eq_schurPinvFormula {R r m₂ k₂ : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype r] [DecidableEq r] [Fintype m₂] [Fintype k₂]
    {M : Matrix (r ⊕ m₂) (r ⊕ k₂) R} (h11 : IsUnit M.toBlocks₁₁)
    (hrank : M.rank = Fintype.card r) :
    M.pinv = schurPinvFormula M :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_of_full_rank_mul
      (eq_schurFactors_of_isUnit_and_rank_eq h11 hrank)
      (rank_schurLeftFactor M)
      (rank_schurRightFactor_of_isUnit h11))

private lemma continuousAt_schurPinvFormula {𝕜 r m₂ k₂ : Type*} [RCLike 𝕜]
    [Fintype r] [DecidableEq r] [Fintype m₂] [Fintype k₂]
    {M₀ : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜} (h11 : IsUnit M₀.toBlocks₁₁) :
    ContinuousAt schurPinvFormula M₀ := by
  have hcont11 : Continuous (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦ M.toBlocks₁₁) :=
    continuous_id.matrix_submatrix Sum.inl Sum.inl
  have hcont12 : Continuous (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦ M.toBlocks₁₂) :=
    continuous_id.matrix_submatrix Sum.inl Sum.inr
  have hcont21 : Continuous (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦ M.toBlocks₂₁) :=
    continuous_id.matrix_submatrix Sum.inr Sum.inl
  have hdet11 : M₀.toBlocks₁₁.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp h11)
  have hinv11 : ContinuousAt (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦ M.toBlocks₁₁⁻¹) M₀ :=
    hcont11.continuousAt.matrix_inv hdet11
  have hL : ContinuousAt (schurLeftFactor (R := 𝕜) (r := r) (m₂ := m₂) (k₂ := k₂)) M₀ := by
    have hbot : ContinuousAt (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦
        M.toBlocks₂₁ * M.toBlocks₁₁⁻¹) M₀ :=
      continuousAt_matrix_mul hcont21.continuousAt hinv11
    rw [continuousAt_matrix_iff]
    rintro (i | i) j
    · exact continuousAt_const
    · exact (continuous_apply_apply i j).continuousAt.comp hbot
  have hR : Continuous (schurRightFactor (R := 𝕜) (r := r) (m₂ := m₂) (k₂ := k₂)) := by
    refine continuous_matrix fun i j ↦ ?_
    cases j with
    | inl j => exact hcont11.matrix_elem i j
    | inr j => exact hcont12.matrix_elem i j
  have hLH : ContinuousAt (fun M ↦ (schurLeftFactor M)ᴴ) M₀ :=
    continuous_id.matrix_conjTranspose.continuousAt.comp hL
  have hRH : Continuous (fun M : Matrix (r ⊕ m₂) (r ⊕ k₂) 𝕜 ↦ (schurRightFactor M)ᴴ) :=
    hR.matrix_conjTranspose
  have hLL_det : ((schurLeftFactor M₀)ᴴ * schurLeftFactor M₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp <| (isUnit_iff_isUnit_det _).mp <|
      (isUnit_conjTranspose_mul_self_iff_rank_eq_card _).mpr (rank_schurLeftFactor M₀)
  have hRR_det : (schurRightFactor M₀ * (schurRightFactor M₀)ᴴ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp <| (isUnit_iff_isUnit_det _).mp <|
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mpr
        (rank_schurRightFactor_of_isUnit h11)
  have hLL_inv : ContinuousAt (fun M ↦ ((schurLeftFactor M)ᴴ * schurLeftFactor M)⁻¹) M₀ :=
    (continuousAt_matrix_mul hLH hL).matrix_inv hLL_det
  have hRR_inv : ContinuousAt (fun M ↦ (schurRightFactor M * (schurRightFactor M)ᴴ)⁻¹) M₀ :=
    (hR.matrix_mul hRH).continuousAt.matrix_inv hRR_det
  exact continuousAt_matrix_mul
    (continuousAt_matrix_mul (continuousAt_matrix_mul hRH.continuousAt hRR_inv) hLL_inv) hLH

/-- **Stewart–Wedin–Koliha local constant-rank continuity**: over `[RCLike 𝕜]`, the Moore–Penrose
pseudoinverse `Matrix.pinv` is continuous at `A₀` within the constant-rank stratum
`{B : Matrix m k 𝕜 | B.rank = A₀.rank}`. -/
theorem continuousWithinAt_pinv_setOf_rank_eq {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    (A₀ : Matrix m k 𝕜) :
    ContinuousWithinAt Matrix.pinv {B : Matrix m k 𝕜 | B.rank = A₀.rank} A₀ := by
  classical
  let r := A₀.rank
  obtain ⟨r_emb, c_emb, hdet₀⟩ :=
    (le_rank_iff_exists_det_submatrix_ne_zero (A := A₀) (p := r)).mp le_rfl
  let m₂ := {i : m // i ∉ Set.range r_emb}
  let k₂ := {j : k // j ∉ Set.range c_emb}
  let e_m : Fin r ⊕ m₂ ≃ m :=
    ((Equiv.ofInjective r_emb r_emb.injective).sumCongr (Equiv.refl m₂)).trans
      (Equiv.sumCompl (fun i ↦ i ∈ Set.range r_emb))
  let e_k : Fin r ⊕ k₂ ≃ k :=
    ((Equiv.ofInjective c_emb c_emb.injective).sumCongr (Equiv.refl k₂)).trans
      (Equiv.sumCompl (fun j ↦ j ∈ Set.range c_emb))
  let sub : Matrix m k 𝕜 → Matrix (Fin r ⊕ m₂) (Fin r ⊕ k₂) 𝕜 := fun B ↦ B.submatrix e_m e_k
  let unsub : Matrix (Fin r ⊕ k₂) (Fin r ⊕ m₂) 𝕜 → Matrix k m 𝕜 :=
    fun N ↦ N.submatrix e_k.symm e_m.symm
  have hsub_cont : Continuous sub := continuous_submatrix_apply e_m e_k
  have hunsub_cont : Continuous unsub := continuous_submatrix_apply e_k.symm e_m.symm
  have h11_eq : (sub A₀).toBlocks₁₁ = A₀.submatrix r_emb c_emb := by
    ext a b; rfl
  have h11_unit : IsUnit (sub A₀).toBlocks₁₁ := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, h11_eq]
    exact hdet₀
  have hΦ_cont : ContinuousAt (fun B : Matrix m k 𝕜 ↦ unsub (schurPinvFormula (sub B))) A₀ :=
    hunsub_cont.continuousAt.comp
      ((continuousAt_schurPinvFormula h11_unit).comp hsub_cont.continuousAt)
  have hdet_cont : Continuous (fun B : Matrix m k 𝕜 ↦ ((sub B).toBlocks₁₁).det) :=
    (hsub_cont.matrix_submatrix Sum.inl Sum.inl).matrix_det
  have hev_unit : ∀ᶠ B in 𝓝 A₀, IsUnit (sub B).toBlocks₁₁ := by
    have hmem₀ : A₀ ∈ (fun B : Matrix m k 𝕜 ↦ ((sub B).toBlocks₁₁).det) ⁻¹' {0}ᶜ := by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, h11_eq]
      exact hdet₀
    have hne : ∀ᶠ B in 𝓝 A₀, ((sub B).toBlocks₁₁).det ≠ 0 :=
      (isOpen_compl_singleton.preimage hdet_cont).mem_nhds hmem₀
    filter_upwards [hne] with B hB
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB)
  have hA₀_eq : A₀.pinv = unsub (schurPinvFormula (sub A₀)) := by
    have hrank₀ : (sub A₀).rank = Fintype.card (Fin r) := by
      rw [rank_submatrix_equiv_both, Fintype.card_fin]
    rw [← pinv_eq_schurPinvFormula h11_unit hrank₀]
    ext i j
    simp [sub, unsub, pinv_submatrix_equiv]
  have hev_eq : Matrix.pinv =ᶠ[𝓝[{B : Matrix m k 𝕜 | B.rank = A₀.rank}] A₀]
      (fun B : Matrix m k 𝕜 ↦ unsub (schurPinvFormula (sub B))) := by
    have hev_within : ∀ᶠ B in 𝓝[{B : Matrix m k 𝕜 | B.rank = A₀.rank}] A₀,
        IsUnit (sub B).toBlocks₁₁ ∧ B.rank = A₀.rank :=
      (hev_unit.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    filter_upwards [hev_within] with B ⟨hBu, hBr⟩
    have hsub_rank : (sub B).rank = Fintype.card (Fin r) := by
      rw [rank_submatrix_equiv_both, hBr, Fintype.card_fin]
    rw [← pinv_eq_schurPinvFormula hBu hsub_rank]
    ext i j
    simp [sub, unsub, pinv_submatrix_equiv]
  exact hΦ_cont.continuousWithinAt.congr_of_eventuallyEq hev_eq hA₀_eq

/-- Over `[RCLike 𝕜]`, `Matrix.pinv` is continuous at `A₀` within the bounded-rank sublevel set
`{B : Matrix m k 𝕜 | B.rank ≤ A₀.rank}`. -/
theorem continuousWithinAt_pinv_setOf_rank_le {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    (A₀ : Matrix m k 𝕜) :
    ContinuousWithinAt Matrix.pinv {B : Matrix m k 𝕜 | B.rank ≤ A₀.rank} A₀ := by
  refine (continuousWithinAt_pinv_setOf_rank_eq A₀).mono_of_mem_nhdsWithin ?_
  filter_upwards [(eventually_nhds_rank_ge A₀).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with B hge hle
  exact le_antisymm hle hge

/-- **Stewart–Wedin–Koliha theorem**: over `[RCLike 𝕜]`, if `A : ι → Matrix m k 𝕜` tends to `A₀`
along a filter `l` and eventually `(A n).rank = A₀.rank`, then `(A n).pinv` tends to `A₀.pinv`
along `l`. -/
theorem tendsto_pinv_of_rank_eq {𝕜 ι m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    {l : Filter ι} {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hrank : ∀ᶠ n in l, (A n).rank = A₀.rank) :
    Tendsto (fun n ↦ (A n).pinv) l (𝓝 A₀.pinv) :=
  (continuousWithinAt_pinv_setOf_rank_eq A₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hA, hrank⟩)

/-- Over `[RCLike 𝕜]`, if `A : ι → Matrix m k 𝕜` tends to `A₀` along `l` and eventually
`(A n).rank ≤ A₀.rank`, then `(A n).pinv` tends to `A₀.pinv` along `l`. -/
theorem tendsto_pinv_of_rank_le {𝕜 ι m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    {l : Filter ι} {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hrank : ∀ᶠ n in l, (A n).rank ≤ A₀.rank) :
    Tendsto (fun n ↦ (A n).pinv) l (𝓝 A₀.pinv) :=
  tendsto_pinv_of_rank_eq hA <| by
    filter_upwards [hrank, eventually_rank_ge_of_tendsto hA] with n hle hge
    exact le_antisymm hle hge

/-- Entrywise formulation of Stewart–Wedin–Koliha constant-rank continuity: if every entry
`A n a b` tends to `A₀ a b` along `l` and eventually `(A n).rank = A₀.rank`, then every entry
`(A n).pinv i j` tends to `A₀.pinv i j` along `l`. -/
theorem tendsto_pinv_entrywise_of_rank_eq {𝕜 ι m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    {l : Filter ι} {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : ∀ a b, Tendsto (fun n ↦ A n a b) l (𝓝 (A₀ a b)))
    (hrank : ∀ᶠ n in l, (A n).rank = A₀.rank) (i : k) (j : m) :
    Tendsto (fun n ↦ (A n).pinv i j) l (𝓝 (A₀.pinv i j)) :=
  tendsto_matrix_iff_forall_tendsto.mp
    (tendsto_pinv_of_rank_eq (tendsto_matrix_iff_forall_tendsto.mpr hA) hrank) i j

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

/-- Elementwise-norm formulation of Stewart–Wedin–Koliha constant-rank continuity: over
`[RCLike 𝕜]`, if `‖A n - A₀‖` tends to `0` along `l` under the elementwise supremum norm and
eventually `(A n).rank = A₀.rank`, then `‖(A n).pinv - A₀.pinv‖` tends to `0` along `l`. -/
theorem tendsto_norm_pinv_sub_of_rank_eq {𝕜 ι m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    {l : Filter ι} {A : ι → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : Tendsto (fun n ↦ ‖A n - A₀‖) l (𝓝 0)) (hrank : ∀ᶠ n in l, (A n).rank = A₀.rank) :
    Tendsto (fun n ↦ ‖(A n).pinv - A₀.pinv‖) l (𝓝 0) := by
  have hA_entry : ∀ a b, Tendsto (fun n ↦ A n a b) l (𝓝 (A₀ a b)) := fun a b ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
        (fun _ ↦ norm_nonneg _) fun n ↦ norm_apply_le_norm (A n - A₀)
  have hpinv_entry : ∀ i j, Tendsto (fun n ↦ ‖(A n).pinv i j - A₀.pinv i j‖) l (𝓝 0) :=
    fun i j ↦ tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_pinv_entrywise_of_rank_eq hA_entry hrank i j)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ n in l, ∀ i j, ‖(A n).pinv i j - A₀.pinv i j‖ < ε :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      filter_upwards [(Metric.tendsto_nhds.mp (hpinv_entry i j)) ε hε] with n hn
      simpa only [Real.dist_eq, sub_zero, abs_norm] using hn
  filter_upwards [hall] with n hn
  have hlt : ‖(A n).pinv - A₀.pinv‖ < ε := (Matrix.norm_lt_iff hε).mpr hn
  simpa only [Real.dist_eq, sub_zero, abs_norm] using hlt

end ElementwiseNorm

private lemma exists_pos_forall_norm_sub_lt_of_continuousWithinAt {𝕜₁ 𝕜₂ m n : Type*}
    [SeminormedAddCommGroup 𝕜₁] [SeminormedAddCommGroup 𝕜₂] [Finite m] [Finite n]
    {S : Set (Matrix m n 𝕜₁)} {X₀ : Matrix m n 𝕜₁} {f : Matrix m n 𝕜₁ → 𝕜₂}
    (hf : ContinuousWithinAt f S X₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B ∈ S, (∀ a b, ‖B a b - X₀ a b‖ < δ) → ‖f B - f X₀‖ < ε := by
  have hmem : f ⁻¹' Metric.ball (f X₀) ε ∈ 𝓝[S] X₀ :=
    hf.tendsto (Metric.ball_mem_nhds (f X₀) hε)
  obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_mem_of_mem_nhds hU
  refine ⟨δ, hδ, fun B hBS hB ↦ ?_⟩
  have hfb : f B ∈ Metric.ball (f X₀) ε := hUS ⟨hball B hB, hBS⟩
  simpa only [Metric.mem_ball, dist_eq_norm] using hfb

/-- Quantitative entrywise bounded-rank continuity of `Matrix.pinv` over `[RCLike 𝕜]`: for every
`A₀ : Matrix m k 𝕜` and `ε > 0`, there exists `δ > 0` such that every `B : Matrix m k 𝕜` with
`B.rank ≤ A₀.rank` and `∀ a b, ‖B a b - A₀ a b‖ < δ` satisfies
`∀ i j, ‖B.pinv i j - A₀.pinv i j‖ < ε`. -/
theorem exists_pos_pinv_norm_sub_lt_of_rank_le {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    (A₀ : Matrix m k 𝕜) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Matrix m k 𝕜, B.rank ≤ A₀.rank →
      (∀ a b, ‖B a b - A₀ a b‖ < δ) → ∀ i j, ‖B.pinv i j - A₀.pinv i j‖ < ε := by
  have hset : ∀ᶠ B in 𝓝[{B : Matrix m k 𝕜 | B.rank ≤ A₀.rank}] A₀,
      ∀ i j, ‖B.pinv i j - A₀.pinv i j‖ < ε := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    have hij : ContinuousWithinAt (fun B : Matrix m k 𝕜 ↦ B.pinv i j)
        {B : Matrix m k 𝕜 | B.rank ≤ A₀.rank} A₀ :=
      (continuous_apply_apply i j).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_pinv_setOf_rank_le A₀)
    filter_upwards [hij.tendsto.eventually (Metric.ball_mem_nhds (A₀.pinv i j) hε)] with B hB
    simpa only [Metric.mem_ball, dist_eq_norm] using hB
  obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hset
  obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_mem_of_mem_nhds hU
  exact ⟨δ, hδ, fun B hBr hB ↦ hUS ⟨hball B hB, hBr⟩⟩

end MoorePenroseContinuity

/-! ### 3. Congruence Constant-Rank Convergence in Probability -/

section ProbabilityConvergence

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_measureReal_continuousWithinAt {𝕜₁ 𝕜₂ ι Ω m n p q : Type*}
    [SeminormedAddCommGroup 𝕜₁] [SeminormedAddCommGroup 𝕜₂] [Finite m] [Finite n]
    [MeasurableSpace Ω] {l : Filter ι} {P : ι → Measure Ω} [∀ t, IsFiniteMeasure (P t)]
    {X : ι → Ω → Matrix m n 𝕜₁} {X₀ : Matrix m n 𝕜₁}
    {S : Set (Matrix m n 𝕜₁)} {g : Matrix m n 𝕜₁ → Matrix p q 𝕜₂}
    (hg : ContinuousWithinAt g S X₀)
    (hX : ∀ (a : m) (b : n) (η : ℝ), 0 < η →
      Tendsto (fun t ↦ (P t).real {ω | η ≤ ‖X t ω a b - X₀ a b‖}) l (𝓝 0))
    (hS : Tendsto (fun t ↦ (P t).real {ω | X t ω ∉ S}) l (𝓝 0))
    (i : p) (j : q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ (P t).real {ω | ε ≤ ‖g (X t ω) i j - g X₀ i j‖}) l (𝓝 0) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hg_ij : ContinuousWithinAt (fun B ↦ g B i j) S X₀ :=
    (continuous_apply_apply i j).continuousAt.comp_continuousWithinAt hg
  obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_norm_sub_lt_of_continuousWithinAt hg_ij hε
  have hle : ∀ t, (P t).real {ω | ε ≤ ‖g (X t ω) i j - g X₀ i j‖} ≤
      (P t).real {ω | X t ω ∉ S} +
        ∑ a : m, ∑ b : n, (P t).real {ω | δ ≤ ‖X t ω a b - X₀ a b‖} := fun t ↦ by
    have hsub : {ω | ε ≤ ‖g (X t ω) i j - g X₀ i j‖} ⊆
        {ω | X t ω ∉ S} ∪ ⋃ a : m, ⋃ b : n, {ω | δ ≤ ‖X t ω a b - X₀ a b‖} := by
      intro ω hω
      by_cases hmem : X t ω ∈ S
      · right
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        exact not_lt_of_ge hω (hball (X t ω) hmem hnot)
      · exact Or.inl hmem
    calc (P t).real {ω | ε ≤ ‖g (X t ω) i j - g X₀ i j‖}
        ≤ (P t).real ({ω | X t ω ∉ S} ∪ ⋃ a : m, ⋃ b : n, {ω | δ ≤ ‖X t ω a b - X₀ a b‖}) :=
          measureReal_mono hsub
      _ ≤ (P t).real {ω | X t ω ∉ S} +
            (P t).real (⋃ a : m, ⋃ b : n, {ω | δ ≤ ‖X t ω a b - X₀ a b‖}) :=
          measureReal_union_le _ _
      _ ≤ (P t).real {ω | X t ω ∉ S} +
            ∑ a : m, ∑ b : n, (P t).real {ω | δ ≤ ‖X t ω a b - X₀ a b‖} := by
          gcongr
          exact (measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun a _ ↦ measureReal_iUnion_fintype_le _)
  have hsum_zero : Tendsto (fun t ↦ (P t).real {ω | X t ω ∉ S} +
      ∑ a : m, ∑ b : n, (P t).real {ω | δ ≤ ‖X t ω a b - X₀ a b‖}) l (𝓝 0) := by
    simpa using hS.add (tendsto_finset_sum_zero Finset.univ fun a _ ↦
      tendsto_finset_sum_zero Finset.univ fun b _ ↦ hX a b δ hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ measureReal_nonneg) hle

/-- If `A : ι → Ω → Matrix m k 𝕜` converges entrywise in `(P n).real`-probability to `A₀` and
`(P n).real {ω | A₀.rank < (A n ω).rank}` tends to `0`, then the probability
`(P n).real {ω | (A n ω).rank = A₀.rank}` tends to `1`. -/
theorem tendsto_measureReal_rank_eq_one {𝕜 ι Ω m k : Type*} [NormedField 𝕜]
    [Finite m] [Fintype k] [MeasurableSpace Ω] {l : Filter ι} {P : ι → Measure Ω}
    [∀ n, IsProbabilityMeasure (P n)] {A : ι → Ω → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : ∀ (i : m) (j : k) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖A n ω i j - A₀ i j‖}) l (𝓝 0))
    (hrank : Tendsto (fun n ↦ (P n).real {ω | A₀.rank < (A n ω).rank}) l (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | (A n ω).rank = A₀.rank}) l (𝓝 1) := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨δ, hδ, hball⟩ := rank_ge_of_norm_sub_lt A₀
  have hcompl_le : ∀ n, (P n).real {ω | (A n ω).rank = A₀.rank}ᶜ ≤
      (P n).real {ω | A₀.rank < (A n ω).rank} +
        ∑ i : m, ∑ j : k, (P n).real {ω | δ ≤ ‖A n ω i j - A₀ i j‖} := fun n ↦ by
    have hsub : {ω | (A n ω).rank = A₀.rank}ᶜ ⊆
        {ω | A₀.rank < (A n ω).rank} ∪ ⋃ i : m, ⋃ j : k, {ω | δ ≤ ‖A n ω i j - A₀ i j‖} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · right
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        exact not_le_of_gt hlt (hball (A n ω) hnot)
      · exact Or.inl hgt
    calc (P n).real {ω | (A n ω).rank = A₀.rank}ᶜ
        ≤ (P n).real ({ω | A₀.rank < (A n ω).rank} ∪
            ⋃ i : m, ⋃ j : k, {ω | δ ≤ ‖A n ω i j - A₀ i j‖}) := measureReal_mono hsub
      _ ≤ (P n).real {ω | A₀.rank < (A n ω).rank} +
            (P n).real (⋃ i : m, ⋃ j : k, {ω | δ ≤ ‖A n ω i j - A₀ i j‖}) :=
          measureReal_union_le _ _
      _ ≤ (P n).real {ω | A₀.rank < (A n ω).rank} +
            ∑ i : m, ∑ j : k, (P n).real {ω | δ ≤ ‖A n ω i j - A₀ i j‖} := by
          gcongr
          exact (measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _)
  have hcompl_zero : Tendsto (fun n ↦ (P n).real {ω | (A n ω).rank = A₀.rank}ᶜ) l (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ (P n).real {ω | A₀.rank < (A n ω).rank} +
        ∑ i : m, ∑ j : k, (P n).real {ω | δ ≤ ‖A n ω i j - A₀ i j‖}) l (𝓝 0) := by
      simpa using hrank.add (tendsto_finset_sum_zero Finset.univ fun i _ ↦
        tendsto_finset_sum_zero Finset.univ fun j _ ↦ hA i j δ hδ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) hcompl_le
  have hlow : ∀ n, 1 - (P n).real {ω | (A n ω).rank = A₀.rank}ᶜ ≤
      (P n).real {ω | (A n ω).rank = A₀.rank} := fun n ↦ by
    have huniv : (1 : ℝ) = (P n).real ({ω | (A n ω).rank = A₀.rank} ∪
        {ω | (A n ω).rank = A₀.rank}ᶜ) := by
      rw [Set.union_compl_self, probReal_univ]
    linarith [measureReal_union_le (μ := P n) {ω | (A n ω).rank = A₀.rank}
      {ω | (A n ω).rank = A₀.rank}ᶜ]
  have hhigh : ∀ n, (P n).real {ω | (A n ω).rank = A₀.rank} ≤ 1 := fun n ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsub1 : Tendsto (fun n ↦ 1 - (P n).real {ω | (A n ω).rank = A₀.rank}ᶜ) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hcompl_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub1 tendsto_const_nhds hlow hhigh

/-- Over `[RCLike 𝕜]`, if `A : ι → Ω → Matrix m k 𝕜` converges entrywise in `(P n).real`-measure
to `A₀` for finite measures `P n` and `(P n).real {ω | A₀.rank < (A n ω).rank}` tends to `0`, then
`(A n ω).pinv` converges entrywise in `(P n).real`-measure to `A₀.pinv`. -/
theorem tendsto_measureReal_pinv_sub_ge {𝕜 ι Ω m k : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [MeasurableSpace Ω] {l : Filter ι} {P : ι → Measure Ω}
    [∀ n, IsFiniteMeasure (P n)] {A : ι → Ω → Matrix m k 𝕜} {A₀ : Matrix m k 𝕜}
    (hA : ∀ (a : m) (b : k) (η : ℝ), 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖A n ω a b - A₀ a b‖}) l (𝓝 0))
    (hrank : Tendsto (fun n ↦ (P n).real {ω | A₀.rank < (A n ω).rank}) l (𝓝 0))
    (i : k) (j : m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖(A n ω).pinv i j - A₀.pinv i j‖}) l (𝓝 0) := by
  have hS : Tendsto (fun n ↦ (P n).real {ω | A n ω ∉ {B : Matrix m k 𝕜 | B.rank ≤ A₀.rank}})
      l (𝓝 0) := by
    simpa only [Set.mem_ofPred_eq, not_le] using hrank
  exact tendsto_measureReal_continuousWithinAt
    (continuousWithinAt_pinv_setOf_rank_le A₀) hA hS i j hε

private lemma tendsto_measureReal_mul_mul_conjTranspose_sub_ge {𝕜 ι Ω p m : Type*} [RCLike 𝕜]
    [Fintype m] [MeasurableSpace Ω] {l : Filter ι} {P : ι → Measure Ω}
    [∀ n, IsFiniteMeasure (P n)] {VHat : ι → Ω → Matrix m m 𝕜} {V₀ : Matrix m m 𝕜}
    (C : Matrix p m 𝕜)
    (hV : ∀ (a b : m) (η : ℝ), 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (i j : p) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖(C * VHat n ω * Cᴴ) i j - (C * V₀ * Cᴴ) i j‖})
      l (𝓝 0) := by
  have hcont : Continuous (fun B : Matrix m m 𝕜 ↦ C * B * Cᴴ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact tendsto_measureReal_continuousWithinAt (S := Set.univ) hcont.continuousWithinAt hV
    (by simpa using tendsto_const_nhds) i j hε

/-- Asymptotic rank stabilization under congruence in probability: if `VHat` converges entrywise
in `(P n).real`-probability to `V₀` and
`(P n).real {ω | (C * V₀ * Cᴴ).rank < (C * VHat n ω * Cᴴ).rank}` tends to `0`, then
`(P n).real {ω | (C * VHat n ω * Cᴴ).rank = (C * V₀ * Cᴴ).rank}` tends to `1`. -/
theorem tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one_of_tendsto
    {𝕜 ι Ω p m : Type*} [RCLike 𝕜] [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {VHat : ι → Ω → Matrix m m 𝕜} {V₀ : Matrix m m 𝕜} {C : Matrix p m 𝕜}
    (hV : ∀ (a b : m) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : Tendsto (fun n ↦
      (P n).real {ω | (C * V₀ * Cᴴ).rank < (C * VHat n ω * Cᴴ).rank}) l (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | (C * VHat n ω * Cᴴ).rank = (C * V₀ * Cᴴ).rank}) l (𝓝 1) :=
  tendsto_measureReal_rank_eq_one
    (tendsto_measureReal_mul_mul_conjTranspose_sub_ge C hV) hrank

/-- Asymptotic rank stabilization under congruence: if `VHat` converges entrywise in
`(P n).real`-probability to `V₀` and `(C * VHat n ω * Cᴴ).rank ≤ (C * V₀ * Cᴴ).rank` holds for all
`n` and `ω`, then `(P n).real {ω | (C * VHat n ω * Cᴴ).rank = (C * V₀ * Cᴴ).rank}` tends to `1`. -/
theorem tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one
    {𝕜 ι Ω p m : Type*} [RCLike 𝕜] [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {VHat : ι → Ω → Matrix m m 𝕜} {V₀ : Matrix m m 𝕜} {C : Matrix p m 𝕜}
    (hV : ∀ (a b : m) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : ∀ n ω, (C * VHat n ω * Cᴴ).rank ≤ (C * V₀ * Cᴴ).rank) :
    Tendsto (fun n ↦ (P n).real {ω | (C * VHat n ω * Cᴴ).rank = (C * V₀ * Cᴴ).rank}) l (𝓝 1) :=
  tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one_of_tendsto hV <| by
    have hempty : ∀ n, {ω | (C * V₀ * Cᴴ).rank < (C * VHat n ω * Cᴴ).rank} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun ω hlt ↦ not_le_of_gt hlt (hrank n ω)
    simpa [hempty] using tendsto_const_nhds

/-- Entrywise consistency in probability of `(C * VHat n ω * Cᴴ).pinv` under an in-probability
rank upper bound. -/
theorem tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge_of_tendsto
    {𝕜 ι Ω p m : Type*} [RCLike 𝕜] [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsFiniteMeasure (P n)]
    {VHat : ι → Ω → Matrix m m 𝕜} {V₀ : Matrix m m 𝕜} {C : Matrix p m 𝕜}
    (hV : ∀ (a b : m) (η : ℝ), 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : Tendsto (fun n ↦
      (P n).real {ω | (C * V₀ * Cᴴ).rank < (C * VHat n ω * Cᴴ).rank}) l (𝓝 0))
    (i j : p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (P n).real {ω | ε ≤ ‖(C * VHat n ω * Cᴴ).pinv i j - (C * V₀ * Cᴴ).pinv i j‖}) l (𝓝 0) :=
  tendsto_measureReal_pinv_sub_ge
    (tendsto_measureReal_mul_mul_conjTranspose_sub_ge C hV) hrank i j hε

/-- Entrywise consistency in probability of `(C * VHat n ω * Cᴴ).pinv`: if `VHat` converges
entrywise in `(P n).real`-measure to `V₀` for finite measures `P n` and
`(C * VHat n ω * Cᴴ).rank ≤ (C * V₀ * Cᴴ).rank` for all `n` and `ω`, then every entry of
`(C * VHat n ω * Cᴴ).pinv` converges in `(P n).real`-measure to the corresponding entry of
`(C * V₀ * Cᴴ).pinv`. -/
theorem tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge
    {𝕜 ι Ω p m : Type*} [RCLike 𝕜] [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsFiniteMeasure (P n)]
    {VHat : ι → Ω → Matrix m m 𝕜} {V₀ : Matrix m m 𝕜} {C : Matrix p m 𝕜}
    (hV : ∀ (a b : m) (η : ℝ), 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : ∀ n ω, (C * VHat n ω * Cᴴ).rank ≤ (C * V₀ * Cᴴ).rank)
    (i j : p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (P n).real {ω | ε ≤ ‖(C * VHat n ω * Cᴴ).pinv i j - (C * V₀ * Cᴴ).pinv i j‖}) l (𝓝 0) :=
  tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge_of_tendsto hV
    (by
      have hempty : ∀ n, {ω | (C * V₀ * Cᴴ).rank < (C * VHat n ω * Cᴴ).rank} = ∅ := fun n ↦
        Set.eq_empty_iff_forall_notMem.mpr fun ω hlt ↦ not_le_of_gt hlt (hrank n ω)
      simpa [hempty] using tendsto_const_nhds) i j hε

/-- Real-matrix specialization of `tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one` for
congruence `C * VHat n ω * Cᵀ`. -/
theorem tendsto_measureReal_rank_mul_mul_transpose_eq_one
    {ι Ω p m : Type*} [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {VHat : ι → Ω → Matrix m m ℝ} {V₀ : Matrix m m ℝ} {C : Matrix p m ℝ}
    (hV : ∀ (a b : m) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : ∀ n ω, (C * VHat n ω * Cᵀ).rank ≤ (C * V₀ * Cᵀ).rank) :
    Tendsto (fun n ↦ (P n).real {ω | (C * VHat n ω * Cᵀ).rank = (C * V₀ * Cᵀ).rank}) l (𝓝 1) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    tendsto_measureReal_rank_mul_mul_conjTranspose_eq_one hV
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hrank)

/-- Real-matrix specialization of `tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge` for
congruence `C * VHat n ω * Cᵀ`. -/
theorem tendsto_measureReal_pinv_mul_mul_transpose_sub_ge
    {ι Ω p m : Type*} [Fintype p] [Fintype m] [MeasurableSpace Ω]
    {l : Filter ι} {P : ι → Measure Ω} [∀ n, IsFiniteMeasure (P n)]
    {VHat : ι → Ω → Matrix m m ℝ} {V₀ : Matrix m m ℝ} {C : Matrix p m ℝ}
    (hV : ∀ (a b : m) (η : ℝ), 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ‖VHat n ω a b - V₀ a b‖}) l (𝓝 0))
    (hrank : ∀ n ω, (C * VHat n ω * Cᵀ).rank ≤ (C * V₀ * Cᵀ).rank)
    (i j : p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (P n).real {ω | ε ≤ ‖(C * VHat n ω * Cᵀ).pinv i j - (C * V₀ * Cᵀ).pinv i j‖}) l (𝓝 0) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    tendsto_measureReal_pinv_mul_mul_conjTranspose_sub_ge hV
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hrank) i j hε

end ProbabilityConvergence

/-! ### 4. Standard Lean Axioms `Fin 2` Positive and Rank-Jump Sharpness Witnesses -/

section Witnesses

private lemma rank_diagonal_one_zero :
    (diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 := by
  rw [rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  simp

private lemma pinv_diagonal_real {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) :
    (diagonal d).pinv = diagonal (fun i ↦ (d i)⁻¹) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 0 <;> simp [hi]
    · simp [hij]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]
  · rw [diagonal_mul_diagonal]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [hi]

/-- Positive `2 × 2` constant-rank witness: there exists a sequence of distinct rank-`1` real
`2 × 2` matrices converging to `diagonal ![1, 0]` whose Moore–Penrose pseudoinverses converge to
`(diagonal ![1, 0]).pinv = diagonal ![1, 0]`. -/
theorem exists_fin_two_constant_rank_pinv_tendsto :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ n, A n ≠ diagonal ![1, 0]) ∧
      (∀ n, (A n).rank = 1) ∧
      (diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 ∧
      Tendsto A atTop (𝓝 (diagonal ![1, 0])) ∧
      (diagonal (![1, 0] : Fin 2 → ℝ)).pinv = diagonal ![1, 0] ∧
      Tendsto (fun n ↦ (A n).pinv) atTop (𝓝 (diagonal ![1, 0])) := by
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ Matrix.of ![![1, ((n : ℝ) + 1)⁻¹], ![0, 0]]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hne : ∀ n, A n ≠ A₀ := fun n h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp only [A, A₀, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact inv_ne_zero (by positivity) h01
  have hrank : ∀ n, (A n).rank = 1 := fun n ↦ by
    have hfac : A n = (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) *
        (Matrix.of ![![1, ((n : ℝ) + 1)⁻¹]] : Matrix (Fin 1) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
    have hle : (A n).rank ≤ 1 := by
      rw [hfac]
      exact (rank_mul_le_left _ _).trans
        ((rank_le_width _).trans_eq (Fintype.card_fin 1))
    have hge : 1 ≤ (A n).rank := by
      rw [le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
        ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
      rw [det_fin_one]
      change A n 0 0 ≠ 0
      simp [A]
    exact le_antisymm hle hge
  have htend : Tendsto A atTop (𝓝 A₀) := by
    rw [tendsto_matrix_iff_forall_tendsto]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [A, A₀]
    · simpa [A, A₀, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp [A, A₀]
    · simp [A, A₀]
  have hpinv₀ : A₀.pinv = A₀ := by
    rw [show A₀ = diagonal (![1, 0] : Fin 2 → ℝ) from rfl, pinv_diagonal_real]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htend_pinv : Tendsto (fun n ↦ (A n).pinv) atTop (𝓝 A₀) := by
    rw [← hpinv₀]
    exact tendsto_pinv_of_rank_eq htend
      (Filter.Eventually.of_forall fun n ↦ (hrank n).trans rank_diagonal_one_zero.symm)
  exact ⟨A, hne, hrank, rank_diagonal_one_zero, htend, hpinv₀, htend_pinv⟩

/-- Sharpness witness for the constant-rank hypothesis: `A n = diagonal ![1, (n + 1)⁻¹]` has
constant rank `2` and converges to the rank-`1` matrix `diagonal ![1, 0]`, while
`(A n).pinv 1 1 = n + 1` diverges and `(A n).pinv` fails to converge to
`(diagonal ![1, 0]).pinv`. -/
theorem exists_fin_two_pinv_not_tendsto_of_rank_jump :
    ∃ A : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ n, A n = diagonal ![1, ((n : ℝ) + 1)⁻¹]) ∧
      (∀ n, (A n).rank = 2) ∧
      (diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 ∧
      Tendsto A atTop (𝓝 (diagonal ![1, 0])) ∧
      (∀ n, (A n).pinv 1 1 = (n : ℝ) + 1) ∧
      ¬ Tendsto (fun n ↦ (A n).pinv) atTop (𝓝 (diagonal (![1, 0] : Fin 2 → ℝ)).pinv) := by
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ diagonal ![1, ((n : ℝ) + 1)⁻¹]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hrank : ∀ n, (A n).rank = 2 := fun n ↦ by
    rw [show A n = diagonal ![1, ((n : ℝ) + 1)⁻¹] from rfl, rank_diagonal,
      Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    simp [hpos]
  have htend : Tendsto A atTop (𝓝 A₀) := by
    rw [tendsto_matrix_iff_forall_tendsto]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [A, A₀]
    · simp [A, A₀]
    · simp [A, A₀]
    · simpa [A, A₀, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpinv11 : ∀ n, (A n).pinv 1 1 = (n : ℝ) + 1 := fun n ↦ by
    rw [show A n = diagonal ![1, ((n : ℝ) + 1)⁻¹] from rfl, pinv_diagonal_real]
    simp
  have hnot : ¬ Tendsto (fun n ↦ (A n).pinv) atTop (𝓝 A₀.pinv) := fun h ↦ by
    have hev := (Matrix.tendsto_pinv_iff_eventually_rank_eq htend).mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have h21 : 2 = 1 := (hrank N).symm.trans ((hN N le_rfl).trans rank_diagonal_one_zero)
    omega
  exact ⟨A, fun _ ↦ rfl, hrank, rank_diagonal_one_zero, htend, hpinv11, hnot⟩

end Witnesses

end Matrix
