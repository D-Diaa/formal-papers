module

public import PaperLib.Optimization.BurerMonteiro.ConstantTangentSegment

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Schur-Complement Block Criteria and Minimal Intersection for Burer–Monteiro SDPs

Three-block Schur-complement dual-slack criteria, minimal-intersection geometry, and gauge-fixed
local KKT branch theorems for smooth Burer–Monteiro factorizations of semidefinite programs.

## Main declarations

- `Optimization.exists_dualSlack_pair_iff_block_negDef`.
- `Optimization.sdpMinRank`, `Optimization.eq_sdpMinRank_of_forall_rank_le`.
- `Optimization.HasBMMinimalIntersection`,
  `Optimization.card_ge_of_hasBMMinimalIntersection`.
- `Optimization.eq_zero_of_posDef_mul_skewSymm`,
  `Optimization.posDef_gram_and_leftInv_of_rank_eq`,
  `Optimization.psi_adj_injective_and_phi_surjective`,
  `Optimization.exists_posDef_nhds`,
  `Optimization.bmGaugeSlice`, `Optimization.bmVertSubmodule`,
  `Optimization.bmGaugeSlice_mem_iff_forall_vert_inner_eq_zero`,
  `Optimization.skewSymmSubmodule`,
  `Optimization.continuousAt_frobeniusMatrix_of_entry`,
  `Optimization.rank_congr_of_mul_eq_one`,
  `Optimization.exists_two_sided_inv_of_posDef_gram`,
  `Optimization.exists_local_kkt_branch`,
  `Optimization.exists_three_block_basis_matrix`.
- `Optimization.elliptopeConstraint`, `Optimization.elliptopeRhs`,
  `Optimization.isSymm_elliptopeConstraint`,
  `Optimization.sdpLinearMap_elliptopeConstraint`,
  `Optimization.isCompact_sdpFeasible_elliptope`,
  `Optimization.isRegularBMManifold_elliptope`.
-/

@[expose] public section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius

namespace Optimization

/-- Local Frobenius-norm topological space instance on finite real matrices. -/
noncomputable local instance (priority := 2000) instTopologicalSpaceMatrixFrobeniusMinInter
    (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  frobeniusMatrixTopology m n

/-! ### 1. Schur-Complement Block Decomposition Criterion -/

section BlockDecompositionCriterion

private lemma schur_congruence_posDef {p k : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (Q : Matrix (Fin p) (Fin k) ℝ) :
    (Matrix.fromBlocks P Q Qᵀ (Qᵀ * P⁻¹ * Q + 1)).PosDef := by
  have hP_symm : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hPinv_symm : P⁻¹.IsSymm := by
    have h1 : P * P⁻¹ = 1 := mul_nonsing_inv P hP_unit
    calc (P⁻¹)ᵀ = (P⁻¹)ᵀ * (P * P⁻¹) := by rw [h1, Matrix.mul_one]
      _ = ((Pᵀ * P⁻¹)ᵀ) * P⁻¹ := by rw [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((P * P⁻¹)ᵀ) * P⁻¹ := by rw [hP_symm.eq]
      _ = P⁻¹ := by rw [h1, transpose_one, Matrix.one_mul]
  let U : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ := Matrix.fromBlocks 1 (P⁻¹ * Q) 0 1
  let Uinv : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ := Matrix.fromBlocks 1 (-(P⁻¹ * Q)) 0 1
  have hU_inv : Uinv * U = 1 := by
    dsimp [U, Uinv]; rw [fromBlocks_multiply]; simp [fromBlocks_one]
  let D : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ := Matrix.fromBlocks P 0 0 1
  have hM_eq : Matrix.fromBlocks P Q Qᵀ (Qᵀ * P⁻¹ * Q + 1) = Uᵀ * D * U := by
    dsimp [U, D]
    rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul, hPinv_symm.eq,
      fromBlocks_multiply, fromBlocks_multiply]
    have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hP_unit
    have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hP_unit
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
    · rw [Matrix.mul_assoc Qᵀ P⁻¹ P, hPinvP, Matrix.mul_one]
    · rw [Matrix.mul_assoc Qᵀ P⁻¹ P, hPinvP, Matrix.mul_one, Matrix.mul_assoc, transpose_one]
  rw [hM_eq]
  have hH : (Uᵀ * D * U).IsHermitian := by
    refine isHermitian_iff_isSymm.mpr ?_
    have hD_symm : D.IsSymm := by
      dsimp [D]
      rw [Matrix.IsSymm, fromBlocks_transpose, hP_symm.eq, transpose_zero, transpose_one]
      rfl
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hD_symm.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  rw [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  let w := U *ᵥ z
  have hw_ne : w ≠ 0 := fun hw0 ↦ hz <| by
    calc z = (Uinv * U) *ᵥ z := by rw [hU_inv, one_mulVec]
      _ = Uinv *ᵥ w := (mulVec_mulVec z Uinv U).symm
      _ = 0 := by rw [hw0, mulVec_zero]
  let w₁ : Fin p → ℝ := w ∘ Sum.inl
  let w₂ : Fin k → ℝ := w ∘ Sum.inr
  have hw_sum : w = Sum.elim w₁ w₂ := by ext (i | s) <;> rfl
  have hquad_D : w ⬝ᵥ (D *ᵥ w) = w₁ ⬝ᵥ (P *ᵥ w₁) + w₂ ⬝ᵥ w₂ := by
    rw [hw_sum]; dsimp [D]; rw [fromBlocks_mulVec]; simp [dotProduct, Fintype.sum_sum_type]
  have hpos_goal : 0 < w ⬝ᵥ (D *ᵥ w) := by
    rw [hquad_D]
    by_cases hw₁ : w₁ = 0
    · have hw₂ : w₂ ≠ 0 := fun hw₂ ↦ hw_ne (by rw [hw_sum, hw₁, hw₂]; ext (i | s) <;> rfl)
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hw₂
      have hpos₂ : 0 < w₂ ⬝ᵥ w₂ := Finset.sum_pos' (fun t _ ↦ mul_self_nonneg (w₂ t))
        ⟨s, Finset.mem_univ s, mul_self_pos.mpr hs⟩
      rw [hw₁, mulVec_zero, dotProduct_zero, zero_add]
      exact hpos₂
    · have hpos₁ : 0 < w₁ ⬝ᵥ (P *ᵥ w₁) := by simpa using hP.dotProduct_mulVec_pos hw₁
      have hnn₂ : 0 ≤ w₂ ⬝ᵥ w₂ := Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (w₂ s)
      linarith
  simpa only [w, mulVec_mulVec] using hpos_goal

private lemma rank_fromBlocks_zero_diag {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β β ℝ) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 M).rank = M.rank := by
  change Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks 0 0 0 M).mulVecLin) =
    Module.finrank ℝ (LinearMap.range M.mulVecLin)
  let f : LinearMap.range M.mulVecLin →ₗ[ℝ]
      LinearMap.range (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 M).mulVecLin :=
    { toFun := fun v ↦ ⟨Sum.elim (0 : α → ℝ) v.1, by
        obtain ⟨x, hx⟩ := v.2
        refine ⟨Sum.elim (0 : α → ℝ) x, ?_⟩
        change Matrix.fromBlocks 0 0 0 M *ᵥ Sum.elim (0 : α → ℝ) x = Sum.elim (0 : α → ℝ) v.1
        rw [fromBlocks_mulVec]; simp [← hx]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun ⟨v₁, _⟩ ⟨v₂, _⟩ h ↦ Subtype.ext (by
      ext y; exact congr_fun (congr_arg Subtype.val h) (Sum.inr y)), fun ⟨v, u, hu⟩ ↦ ?_⟩
    have hu' : Matrix.fromBlocks 0 0 0 M *ᵥ u = v := hu
    have hv_inr : v ∘ Sum.inr ∈ LinearMap.range M.mulVecLin := ⟨u ∘ Sum.inr, by
      ext y
      have hy := congr_fun hu' (Sum.inr y)
      rw [show u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) by ext (_ | _) <;> rfl,
        fromBlocks_mulVec] at hy
      simpa using hy⟩
    refine ⟨⟨v ∘ Sum.inr, hv_inr⟩, Subtype.ext ?_⟩
    ext (i | y)
    · have hi := congr_fun hu' (Sum.inl i)
      rw [show u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) by ext (_ | _) <;> rfl,
        fromBlocks_mulVec] at hi
      change (0 : ℝ) = v (Sum.inl i)
      simpa using hi
    · rfl
  exact (LinearEquiv.ofBijective f hf_bij).finrank_eq.symm

/-- **Three-block Schur-complement criterion for dual-slack pairs**: on the block index type
$\iota = \mathrm{Fin}\;r_0 \oplus (\mathrm{Fin}\;p \oplus \mathrm{Fin}\;k)$ where
$\mathrm{range}(X_0) = \mathbb{R}^{r_0} \times \{0\} \times \{0\}$ and
$\mathrm{range}(V) = \{0\} \times \mathbb{R}^p \times \{0\}$, a multiplier
$g_1 \in \mathbb{R}^\kappa$ admits symmetric matrices $C_1, C_2$ satisfying
$\mathcal{A}^*(g_1) + C_1 = C_2$, $C_1 X_0 = 0$, $C_1 \succeq 0$, $\mathrm{rank}(C_1) = p + k$,
and $C_2 V = 0$ if and only if the $(1, 2)$ block of $\mathcal{A}^*(g_1)$ vanishes and its $(2, 2)$
block $G_3$ satisfies $(-G_3).\mathrm{PosDef}$. -/
theorem exists_dualSlack_pair_iff_block_negDef {r₀ p k : ℕ} {κ : Type*} [Fintype κ]
    {A : κ → Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ}
    (hA : ∀ m, (A m).IsSymm)
    {X₀ : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ}
    {V : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin p) ℝ}
    (hrangeX₀ : ∀ v : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ,
      v ∈ LinearMap.range X₀.mulVecLin ↔ ∀ x : Fin p ⊕ Fin k, v (Sum.inr x) = 0)
    (hrangeV : ∀ v : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ,
      v ∈ LinearMap.range V.mulVecLin ↔
        (∀ i : Fin r₀, v (Sum.inl i) = 0) ∧ (∀ s : Fin k, v (Sum.inr (Sum.inr s)) = 0))
    (g₁ : κ → ℝ) :
    (∃ C₁ C₂ : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ,
      C₁.IsSymm ∧ C₂.IsSymm ∧ sdpAdjoint A g₁ + C₁ = C₂ ∧ C₁ * X₀ = 0 ∧
      C₁.PosSemidef ∧ C₁.rank = p + k ∧ C₂ * V = 0) ↔
    (sdpAdjoint A g₁).submatrix Sum.inl (Sum.inr ∘ Sum.inl) = 0 ∧
      (-(sdpAdjoint A g₁).submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).PosDef := by
  classical
  let ι := Fin r₀ ⊕ (Fin p ⊕ Fin k)
  let G := sdpAdjoint A g₁
  have hG_symm : G.IsSymm := isSymm_sdpAdjoint hA g₁
  refine ⟨?_, ?_⟩
  · rintro ⟨C₁, C₂, hC₁_symm, _, hsum, hC₁X₀, hC₁_psd, hC₁_rk, hC₂V⟩
    have hC₁_inl : ∀ (i : Fin r₀) (u : ι), C₁ (Sum.inl i) u = 0 ∧ C₁ u (Sum.inl i) = 0 := by
      intro i u
      obtain ⟨z, hz⟩ : Pi.single (Sum.inl i) (1 : ℝ) ∈ LinearMap.range X₀.mulVecLin :=
        (hrangeX₀ _).mpr fun _ ↦ by simp
      have hz' : X₀ *ᵥ z = Pi.single (Sum.inl i) (1 : ℝ) := hz
      have hcol0 : C₁ *ᵥ Pi.single (Sum.inl i) (1 : ℝ) = 0 := by
        rw [← hz', mulVec_mulVec, hC₁X₀, zero_mulVec]
      have h2 : C₁ u (Sum.inl i) = 0 := by simpa [mulVec_single_one] using congr_fun hcol0 u
      exact ⟨by calc C₁ (Sum.inl i) u = C₁ᵀ u (Sum.inl i) := rfl
        _ = C₁ u (Sum.inl i) := by rw [hC₁_symm.eq]
        _ = 0 := h2, h2⟩
    have hC₂_mid : ∀ (j : Fin p) (u : ι), C₂ u (Sum.inr (Sum.inl j)) = 0 := by
      intro j u
      obtain ⟨z, hz⟩ : Pi.single (Sum.inr (Sum.inl j)) (1 : ℝ) ∈ LinearMap.range V.mulVecLin :=
        (hrangeV _).mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
      have hz' : V *ᵥ z = Pi.single (Sum.inr (Sum.inl j)) (1 : ℝ) := hz
      have hcol0 : C₂ *ᵥ Pi.single (Sum.inr (Sum.inl j)) (1 : ℝ) = 0 := by
        rw [← hz', mulVec_mulVec, hC₂V, zero_mulVec]
      simpa [mulVec_single_one] using congr_fun hcol0 u
    have hG₁₂ : G.submatrix Sum.inl (Sum.inr ∘ Sum.inl) = 0 := by
      ext i j
      have h1 := congr_fun (congr_fun hsum (Sum.inl i)) (Sum.inr (Sum.inl j))
      rwa [Matrix.add_apply, (hC₁_inl i _).1, add_zero, hC₂_mid j (Sum.inl i)] at h1
    let M : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ := C₁.submatrix Sum.inr Sum.inr
    have hC₁_blk : C₁ = Matrix.fromBlocks 0 0 0 M := by
      ext (i | x) (i' | y)
      · exact (hC₁_inl i (Sum.inl i')).1
      · exact (hC₁_inl i (Sum.inr y)).1
      · exact (hC₁_inl i' (Sum.inr x)).2
      · rfl
    have hM_rk : M.rank = p + k := by rwa [hC₁_blk, rank_fromBlocks_zero_diag] at hC₁_rk
    have hM_psd : M.PosSemidef := hC₁_psd.submatrix Sum.inr
    have hM_inj : LinearMap.ker M.mulVecLin = ⊥ := by
      have hadd := M.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hadd
      have hMr : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hM_pd : M.PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos hM_psd.isHermitian fun z hz ↦ ?_
      have hnn := hM_psd.dotProduct_mulVec_nonneg z
      rw [star_trivial] at hnn ⊢
      refine lt_of_le_of_ne hnn fun h0 ↦ hz ?_
      have htr0 : (M * vecMulVec z z).trace = 0 := by
        have htr : (M * vecMulVec z z).trace = z ⬝ᵥ (M *ᵥ z) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
            dotProduct, mulVec]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [htr, h0.symm]
      have hzz_psd : (vecMulVec z z).PosSemidef := by
        simpa only [star_trivial] using posSemidef_vecMulVec_self_star z
      have hMzz : M * vecMulVec z z = 0 := (hM_psd.trace_mul_eq_zero_iff hzz_psd).mp htr0
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hz
      have hMz : M *ᵥ z = 0 := by
        ext s
        have hst := congr_fun (congr_fun hMzz s) t
        simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply] at hst
        have hst' : (∑ x : Fin p ⊕ Fin k, M s x * z x) * z t = 0 := by
          simpa only [Finset.sum_mul, mul_assoc] using hst
        exact (mul_eq_zero.mp hst').resolve_right ht
      exact (Submodule.eq_bot_iff _).mp hM_inj z hMz
    have hG₃_eq : -G.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) =
        M.submatrix Sum.inl Sum.inl := by
      ext i j
      have h1 := congr_fun (congr_fun hsum (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j))
      rw [Matrix.add_apply, hC₂_mid j (Sum.inr (Sum.inl i))] at h1
      simp only [Matrix.neg_apply, submatrix_apply, Function.comp_apply, M]; linarith
    exact ⟨hG₁₂, hG₃_eq ▸ hM_pd.submatrix Sum.inl_injective⟩
  · rintro ⟨hG₁₂, hG₃_pd⟩
    let P : Matrix (Fin p) (Fin p) ℝ := -G.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    let Q : Matrix (Fin p) (Fin k) ℝ := -G.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    let M : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ :=
      Matrix.fromBlocks P Q Qᵀ (Qᵀ * P⁻¹ * Q + 1)
    have hM_pd : M.PosDef := schur_congruence_posDef hG₃_pd Q
    have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM_pd.isHermitian
    let C₁ : Matrix ι ι ℝ := Matrix.fromBlocks 0 0 0 M
    let C₂ : Matrix ι ι ℝ := G + C₁
    have hC₁_symm : C₁.IsSymm := by
      dsimp [C₁]; rw [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, hM_symm.eq]; rfl
    have hC₂_symm : C₂.IsSymm := hG_symm.add hC₁_symm
    have hC₁_psd : C₁.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hC₁_symm) fun v ↦ ?_
      rw [star_trivial, show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext (_ | _) <;> rfl]
      dsimp [C₁]; rw [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      simpa [dotProduct] using hM_pd.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    have hC₁X₀ : C₁ * X₀ = 0 := by
      ext u w
      have hw_inr := (hrangeX₀ _).mp ⟨Pi.single w 1, rfl⟩
      have hsplit : X₀ *ᵥ Pi.single w 1 =
          Sum.elim ((X₀ *ᵥ Pi.single w 1) ∘ Sum.inl) (0 : Fin p ⊕ Fin k → ℝ) := by
        ext (i | x)
        · rfl
        · simpa using hw_inr x
      have hcol : (C₁ * X₀) *ᵥ Pi.single w 1 = 0 := by
        rw [← mulVec_mulVec, hsplit]; dsimp [C₁]; rw [fromBlocks_mulVec]; simp
      simpa [mulVec_single_one] using congr_fun hcol u
    have hC₁_rk : C₁.rank = p + k := by
      dsimp [C₁]
      rw [rank_fromBlocks_zero_diag, ← Matrix.mul_one M,
        rank_mul_eq_right_of_isUnit_det M 1 (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'),
        rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hC₂V : C₂ * V = 0 := by
      ext u j
      let ej : Fin p → ℝ := Pi.single j 1
      obtain ⟨hj_inl, hj_inr⟩ := (hrangeV _).mp ⟨ej, rfl⟩
      have hcol : (C₂ * V) *ᵥ ej = 0 := by
        rw [← mulVec_mulVec]
        have hV_inl : ∀ i' : Fin r₀, ∑ x : Fin p, V (Sum.inl i') x * ej x = 0 := hj_inl
        have hV_inr : ∀ s' : Fin k, ∑ x : Fin p, V (Sum.inr (Sum.inr s')) x * ej x = 0 := hj_inr
        ext (i | (j' | s)) <;>
          (simp only [mulVec, dotProduct, Pi.zero_apply]; refine Finset.sum_eq_zero fun i' _ ↦ ?_;
            rcases i' with i' | (j'' | s'))
        · rw [hV_inl i', mul_zero]
        · have hG0 := congr_fun (congr_fun hG₁₂ i) j''
          simp only [C₂, C₁, Matrix.add_apply, fromBlocks_apply₁₂, Matrix.zero_apply, add_zero]
          change G (Sum.inl i) (Sum.inr (Sum.inl j'')) * _ = 0
          rw [show G (Sum.inl i) (Sum.inr (Sum.inl j'')) = 0 from hG0, zero_mul]
        · rw [hV_inr s', mul_zero]
        · rw [hV_inl i', mul_zero]
        · simp [C₂, C₁, M, P]
        · rw [hV_inr s', mul_zero]
        · rw [hV_inl i', mul_zero]
        · have hsym_G : G (Sum.inr (Sum.inr s)) (Sum.inr (Sum.inl j'')) =
              G (Sum.inr (Sum.inl j'')) (Sum.inr (Sum.inr s)) := hG_symm.apply _ _
          simp only [C₂, C₁, M, Q, Matrix.add_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₁,
            transpose_apply, Matrix.neg_apply, submatrix_apply, Function.comp_apply, hsym_G,
            add_neg_cancel, zero_mul]
        · rw [hV_inr s', mul_zero]
      simpa [ej, mulVec_single_one] using congr_fun hcol u
    exact ⟨C₁, C₂, hC₁_symm, hC₂_symm, rfl, hC₁X₀, hC₁_psd, hC₁_rk, hC₂V⟩

end BlockDecompositionCriterion

/-! ### 2. Minimal Intersection and Local KKT Branches -/

section MinimalIntersectionGeometry

/-- Minimum rank $r_0 = \min \{\mathrm{rank}(X) : X \in \mathrm{sdpFeasible}\;A\;b\}$ over the
primal semidefinite feasible set. -/
noncomputable def sdpMinRank {ι κ : Type*} [Fintype ι] (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) : ℕ :=
  sInf (Matrix.rank '' sdpFeasible A b)

theorem sdpMinRank_def {ι κ : Type*} [Fintype ι] (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) :
    sdpMinRank A b = sInf (Matrix.rank '' sdpFeasible A b) := rfl

/-- Any feasible matrix $X_0$ whose rank is $\le \mathrm{rank}(X)$ for all feasible $X$ attains
`sdpMinRank A b`. -/
theorem eq_sdpMinRank_of_forall_rank_le {ι κ : Type*} [Fintype ι] {A : κ → Matrix ι ι ℝ}
    {b : κ → ℝ} {X₀ : Matrix ι ι ℝ} (hX₀ : X₀ ∈ sdpFeasible A b)
    (hmin : ∀ X ∈ sdpFeasible A b, X₀.rank ≤ X.rank) :
    X₀.rank = sdpMinRank A b :=
  le_antisymm (le_csInf ⟨X₀.rank, X₀, hX₀, rfl⟩ (by rintro _ ⟨X, hX, rfl⟩; exact hmin X hX))
    (Nat.sInf_le ⟨X₀, hX₀, rfl⟩)

/-- **Minimal-intersection condition** at factorization rank $p$: there exist a minimum-rank primal
feasible matrix $X_0 \in \mathrm{sdpFeasible}\;A\;b$ and a full-rank factor
$V \in \mathrm{bmManifold}\;A\;b\;(\mathrm{Fin}\;p)$ with $\mathrm{range}(X_0) \cap
\mathrm{range}(V) = \{0\}$ such that every tangent vector $W \in T_V\mathcal{M}_p$ satisfying
$\mathrm{range}(W) \subseteq \mathrm{range}(X_0) + \mathrm{range}(V)$ is vertical ($W = V \Omega$
with $\Omega^\top = -\Omega$). -/
def HasBMMinimalIntersection {ι κ : Type*} [Fintype ι]
    (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (p : ℕ) : Prop :=
  ∃ (X₀ : Matrix ι ι ℝ) (V : Matrix ι (Fin p) ℝ),
    X₀ ∈ sdpFeasible A b ∧
    (∀ X ∈ sdpFeasible A b, X₀.rank ≤ X.rank) ∧
    V ∈ bmManifold A b (Fin p) ∧
    V.rank = p ∧
    Disjoint (LinearMap.range X₀.mulVecLin) (LinearMap.range V.mulVecLin) ∧
    ∀ W ∈ bmLinearizedTangent A V,
      LinearMap.range W.mulVecLin ≤ LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin →
        ∃ Ω : Matrix (Fin p) (Fin p) ℝ, Ωᵀ = -Ω ∧ W = V * Ω

theorem hasBMMinimalIntersection_def {ι κ : Type*} [Fintype ι]
    (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (p : ℕ) :
    HasBMMinimalIntersection A b p =
      ∃ (X₀ : Matrix ι ι ℝ) (V : Matrix ι (Fin p) ℝ),
        X₀ ∈ sdpFeasible A b ∧ (∀ X ∈ sdpFeasible A b, X₀.rank ≤ X.rank) ∧
        V ∈ bmManifold A b (Fin p) ∧ V.rank = p ∧
        Disjoint (LinearMap.range X₀.mulVecLin) (LinearMap.range V.mulVecLin) ∧
        ∀ W ∈ bmLinearizedTangent A V,
          LinearMap.range W.mulVecLin ≤
            LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin →
            ∃ Ω : Matrix (Fin p) (Fin p) ℝ, Ωᵀ = -Ω ∧ W = V * Ω := rfl

@[simp, grind =]
theorem hasBMMinimalIntersection_iff {ι κ : Type*} [Fintype ι]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {p : ℕ} :
    HasBMMinimalIntersection A b p ↔
      ∃ (X₀ : Matrix ι ι ℝ) (V : Matrix ι (Fin p) ℝ),
        X₀ ∈ sdpFeasible A b ∧ (∀ X ∈ sdpFeasible A b, X₀.rank ≤ X.rank) ∧
        V ∈ bmManifold A b (Fin p) ∧ V.rank = p ∧
        Disjoint (LinearMap.range X₀.mulVecLin) (LinearMap.range V.mulVecLin) ∧
        ∀ W ∈ bmLinearizedTangent A V,
          LinearMap.range W.mulVecLin ≤
            LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin →
            ∃ Ω : Matrix (Fin p) (Fin p) ℝ, Ωᵀ = -Ω ∧ W = V * Ω := Iff.rfl

/-- If $S \succ 0$ and $\Omega^\top = -\Omega$ satisfy $(S \Omega)^\top = S \Omega$, then
$\Omega = 0$. -/
theorem eq_zero_of_posDef_mul_skewSymm {q : ℕ} {S Ω : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosDef) (hΩ : Ωᵀ = -Ω) (hSO : (S * Ω).IsSymm) : Ω = 0 := by
  have htr_neg : (Ωᵀ * (S * Ω)).trace = -(Ωᵀ * (S * Ω)).trace := by
    calc (Ωᵀ * (S * Ω)).trace = ((Ωᵀ * (S * Ω))ᵀ).trace := (trace_transpose _).symm
      _ = ((S * Ω) * Ω).trace := by rw [transpose_mul, transpose_transpose, hSO.eq]
      _ = (Ω * (S * Ω)).trace := trace_mul_comm (S * Ω) Ω
      _ = ((-Ωᵀ) * (S * Ω)).trace := by rw [hΩ, neg_neg]
      _ = -(Ωᵀ * (S * Ω)).trace := by rw [Matrix.neg_mul, trace_neg]
  have htr0 : (Ωᵀ * (S * Ω)).trace = 0 := by linarith
  have htr_sum : (Ωᵀ * (S * Ω)).trace =
      ∑ j : Fin q, (fun i ↦ Ω i j) ⬝ᵥ (S *ᵥ fun i ↦ Ω i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, dotProduct,
      mulVec]
  rw [htr_sum] at htr0
  have hall0 : ∀ j : Fin q, (fun i ↦ Ω i j) ⬝ᵥ (S *ᵥ fun i ↦ Ω i j) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      by simpa using hS.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ Ω i j')).mp htr0 j
      (Finset.mem_univ j)
  ext i j
  by_contra hij
  have hcol_ne : (fun i' ↦ Ω i' j) ≠ 0 := fun h0 ↦ hij (congr_fun h0 i)
  have hpos : 0 < (fun i' ↦ Ω i' j) ⬝ᵥ (S *ᵥ fun i' ↦ Ω i' j) := by
    simpa using hS.dotProduct_mulVec_pos hcol_ne
  exact hpos.ne' (hall0 j)

/-- A full-column-rank matrix $V \in \mathbb{R}^{\iota \times p}$ has positive definite Gram matrix
$V^\top V \succ 0$ and admits a left inverse $L_V V = I_p$. -/
theorem posDef_gram_and_leftInv_of_rank_eq {ι : Type*} [Fintype ι] {p : ℕ}
    {V : Matrix ι (Fin p) ℝ} (hrk : V.rank = p) :
    (Vᵀ * V).PosDef ∧ ∃ L_V : Matrix (Fin p) ι ℝ, L_V * V = 1 := by
  classical
  have hker0 : LinearMap.ker V.mulVecLin = ⊥ := by
    have hadd := V.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hadd
    have hVrk : V.rank = Module.finrank ℝ (LinearMap.range V.mulVecLin) := rfl
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hH : (Vᵀ * V).IsHermitian :=
    isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose])
  have hpd : (Vᵀ * V).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hVx : V *ᵥ x ≠ 0 := fun h0 ↦ hx ((Submodule.eq_bot_iff _).mp hker0 x h0)
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hVx
    exact Finset.sum_pos' (fun b _ ↦ mul_self_nonneg _)
      ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩
  have hunit : IsUnit (Vᵀ * V).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  exact ⟨hpd, (Vᵀ * V)⁻¹ * Vᵀ, by rw [Matrix.mul_assoc, nonsing_inv_mul _ hunit]⟩

/-- Under minimal intersection, the primal cross-map $\Psi : \mathbb{R}^{r_0 \times p} \times
\mathbb{S}^p \to \mathbb{R}^\kappa$ is injective and its adjoint $\Phi(g) =
(U_0^\top \mathcal{A}^*(g) V, V^\top \mathcal{A}^*(g) V)$ is surjective onto
$\mathbb{R}^{r_0 \times p} \times \mathbb{S}^p$. -/
theorem psi_adj_injective_and_phi_surjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} (hA : ∀ m, (A m).IsSymm) {r₀ p : ℕ}
    {X₀ : Matrix ι ι ℝ} {U₀ : Matrix ι (Fin r₀) ℝ} {L₀ : Matrix (Fin r₀) ι ℝ}
    (hLU₀ : L₀ * U₀ = 1) (hU₀_range : LinearMap.range U₀.mulVecLin = LinearMap.range X₀.mulVecLin)
    {V : Matrix ι (Fin p) ℝ} {L_V : Matrix (Fin p) ι ℝ} (hLV : L_V * V = 1)
    (hdisj : Disjoint (LinearMap.range X₀.mulVecLin) (LinearMap.range V.mulVecLin))
    (hmin_tan : ∀ W ∈ bmLinearizedTangent A V,
      LinearMap.range W.mulVecLin ≤ LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin →
        ∃ Ω : Matrix (Fin p) (Fin p) ℝ, Ωᵀ = -Ω ∧ W = V * Ω) :
    (∃ Ψ : (Matrix (Fin r₀) (Fin p) ℝ × Matrix.SymmFrobenius (Fin p)) →ₗ[ℝ] (κ → ℝ),
      Function.Injective Ψ) ∧
    ∀ (T₁₂ : Matrix (Fin r₀) (Fin p) ℝ) (T₂₂ : Matrix (Fin p) (Fin p) ℝ), T₂₂.IsSymm →
      ∃ g : κ → ℝ, U₀ᵀ * sdpAdjoint A g * V = T₁₂ ∧ Vᵀ * sdpAdjoint A g * V = T₂₂ := by
  classical
  let E_cod := Matrix (Fin r₀) (Fin p) ℝ × Matrix.SymmFrobenius (Fin p)
  let Ψ : E_cod →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun m ↦ sdpLinearMap A ((U₀ * m.1 + V * m.2.toMatrix) * Vᵀ)
      map_add' := fun m₁ m₂ ↦ by
        change sdpLinearMap A ((U₀ * (m₁.1 + m₂.1) + V * (m₁.2 + m₂.2).toMatrix) * Vᵀ) = _
        rw [map_add, Matrix.mul_add, Matrix.mul_add, add_add_add_comm, Matrix.add_mul,
          sdpLinearMap_add]
      map_smul' := fun c m ↦ by
        change sdpLinearMap A ((U₀ * (c • m.1) + V * (c • m.2).toMatrix) * Vᵀ) =
          c • sdpLinearMap A ((U₀ * m.1 + V * m.2.toMatrix) * Vᵀ)
        rw [map_smul, Matrix.mul_smul, Matrix.mul_smul, ← smul_add, Matrix.smul_mul,
          sdpLinearMap_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨M₁₂, M₂₂⟩ hker
    let W : Matrix ι (Fin p) ℝ := U₀ * M₁₂ + V * M₂₂.toMatrix
    have hW_tan : W ∈ bmLinearizedTangent A V :=
      (mem_bmLinearizedTangent_iff_normal_orth hA V W).1.mpr hker
    have hW_range : LinearMap.range W.mulVecLin ≤
        LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin := by
      rw [← hU₀_range]
      rintro _ ⟨x, rfl⟩
      change (U₀ * M₁₂ + V * M₂₂.toMatrix) *ᵥ x ∈ _
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact Submodule.add_mem_sup ⟨M₁₂ *ᵥ x, rfl⟩ ⟨M₂₂.toMatrix *ᵥ x, rfl⟩
    obtain ⟨Ω, hΩ_skew, hW_eq⟩ := hmin_tan W hW_tan hW_range
    have heq_UV : U₀ * M₁₂ = V * (Ω - M₂₂.toMatrix) := by
      dsimp [W] at hW_eq
      rw [Matrix.mul_sub, ← hW_eq, add_sub_cancel_right]
    have hUM0 : U₀ * M₁₂ = 0 := by
      ext a j
      let ej : Fin p → ℝ := Pi.single j 1
      have hmemX : (U₀ * M₁₂) *ᵥ ej ∈ LinearMap.range X₀.mulVecLin := by
        rw [← hU₀_range, ← mulVec_mulVec]; exact ⟨M₁₂ *ᵥ ej, rfl⟩
      have hmemV : (U₀ * M₁₂) *ᵥ ej ∈ LinearMap.range V.mulVecLin := by
        rw [heq_UV, ← mulVec_mulVec]; exact ⟨(Ω - M₂₂.toMatrix) *ᵥ ej, rfl⟩
      have h0 : (U₀ * M₁₂) *ᵥ ej = 0 := hdisj.le_bot ⟨hmemX, hmemV⟩
      simpa [ej, mulVec_single_one] using congr_fun h0 a
    have hM₁₂ : M₁₂ = 0 := by
      calc M₁₂ = (L₀ * U₀) * M₁₂ := by rw [hLU₀, Matrix.one_mul]
        _ = L₀ * (U₀ * M₁₂) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hUM0, Matrix.mul_zero]
    have hVO0 : V * (Ω - M₂₂.toMatrix) = 0 := heq_UV.symm.trans hUM0
    have hOM : Ω - M₂₂.toMatrix = 0 := by
      calc Ω - M₂₂.toMatrix = (L_V * V) * (Ω - M₂₂.toMatrix) := by rw [hLV, Matrix.one_mul]
        _ = L_V * (V * (Ω - M₂₂.toMatrix)) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hVO0, Matrix.mul_zero]
    have hΩ_eq : Ω = M₂₂.toMatrix := sub_eq_zero.mp hOM
    have hM₂₂_mat : M₂₂.toMatrix = 0 := by
      have hsym : M₂₂.toMatrixᵀ = M₂₂.toMatrix := M₂₂.isSymm_toMatrix.eq
      rw [hΩ_eq, hsym] at hΩ_skew
      ext j₁ j₂
      have h := congr_fun (congr_fun hΩ_skew j₁) j₂
      simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢; linarith
    exact Prod.ext hM₁₂ (SymmFrobenius.toMatrix_injective (by simpa using hM₂₂_mat))
  let Φ : (κ → ℝ) →ₗ[ℝ] E_cod :=
    { toFun := fun g ↦
        (U₀ᵀ * sdpAdjoint A g * V,
          SymmFrobenius.ofIsSymm (Vᵀ * sdpAdjoint A g * V)
            (by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
                  (isSymm_sdpAdjoint hA g).eq, Matrix.mul_assoc]))
      map_add' := fun g₁ g₂ ↦ Prod.ext
        (by change U₀ᵀ * sdpAdjoint A (g₁ + g₂) * V =
              U₀ᵀ * sdpAdjoint A g₁ * V + U₀ᵀ * sdpAdjoint A g₂ * V
            rw [sdpAdjoint_add, Matrix.mul_add, Matrix.add_mul])
        (SymmFrobenius.toMatrix_injective
          (by change Vᵀ * sdpAdjoint A (g₁ + g₂) * V =
                Vᵀ * sdpAdjoint A g₁ * V + Vᵀ * sdpAdjoint A g₂ * V
              rw [sdpAdjoint_add, Matrix.mul_add, Matrix.add_mul]))
      map_smul' := fun c g ↦ Prod.ext
        (by change U₀ᵀ * sdpAdjoint A (c • g) * V = c • (U₀ᵀ * sdpAdjoint A g * V)
            rw [sdpAdjoint_smul, Matrix.mul_smul, Matrix.smul_mul])
        (SymmFrobenius.toMatrix_injective
          (by change Vᵀ * sdpAdjoint A (c • g) * V = c • (Vᵀ * sdpAdjoint A g * V)
              rw [sdpAdjoint_smul, Matrix.mul_smul, Matrix.smul_mul])) }
  have hpair : ∀ (g : κ → ℝ) (m : E_cod),
      g ⬝ᵥ Ψ m = ((Φ g).1ᵀ * m.1).trace + ((Φ g).2.toMatrix * m.2.toMatrix).trace := by
    intro g ⟨M₁₂, M₂₂⟩
    dsimp [Ψ, Φ]
    rw [← trace_sdpAdjoint_mul, Matrix.add_mul, Matrix.mul_add, trace_add]
    congr 1
    · calc (sdpAdjoint A g * (U₀ * M₁₂ * Vᵀ)).trace
          = ((sdpAdjoint A g * (U₀ * M₁₂)) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Vᵀ * (sdpAdjoint A g * (U₀ * M₁₂))).trace := trace_mul_comm _ Vᵀ
        _ = ((Vᵀ * sdpAdjoint A g * U₀) * M₁₂).trace := by
            rw [← Matrix.mul_assoc Vᵀ (sdpAdjoint A g) (U₀ * M₁₂),
              ← Matrix.mul_assoc (Vᵀ * sdpAdjoint A g) U₀ M₁₂]
        _ = ((U₀ᵀ * sdpAdjoint A g * V)ᵀ * M₁₂).trace := by
            rw [transpose_mul, transpose_mul, transpose_transpose, (isSymm_sdpAdjoint hA g).eq]
            simp only [Matrix.mul_assoc]
    · calc (sdpAdjoint A g * (V * M₂₂.toMatrix * Vᵀ)).trace
          = ((sdpAdjoint A g * (V * M₂₂.toMatrix)) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Vᵀ * (sdpAdjoint A g * (V * M₂₂.toMatrix))).trace := trace_mul_comm _ Vᵀ
        _ = ((Vᵀ * sdpAdjoint A g * V) * M₂₂.toMatrix).trace := by simp only [Matrix.mul_assoc]
  refine ⟨⟨Ψ, hΨ_inj⟩, fun T₁₂ T₂₂ hT₂₂ ↦ ?_⟩
  have hcomp_inj : Function.Injective (Φ.comp Ψ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have hm0 : Φ (Ψ m) = 0 := hm
    have hp0 := hpair (Ψ m) m
    rw [hm0] at hp0
    simp only [Prod.fst_zero, transpose_zero, Matrix.zero_mul, trace_zero, Prod.snd_zero, map_zero,
      add_zero] at hp0
    have hΨm0 : Ψ m = 0 := by
      ext k
      have hsq : ∑ k' : κ, Ψ m k' * Ψ m k' = 0 := hp0
      exact mul_self_eq_zero.mp (le_antisymm
        ((Finset.single_le_sum (fun k' _ ↦ mul_self_nonneg _) (Finset.mem_univ k)).trans_eq hsq)
        (mul_self_nonneg _))
    exact hΨ_inj (hΨm0.trans (map_zero Ψ).symm)
  have hΦ_surj : Function.Surjective Φ :=
    Function.Surjective.of_comp (LinearMap.surjective_of_injective hcomp_inj)
  obtain ⟨g, hg⟩ := hΦ_surj (T₁₂, SymmFrobenius.ofIsSymm T₂₂ hT₂₂)
  exact ⟨g, congr_arg Prod.fst hg, by
    simpa [Φ, SymmFrobenius.toMatrix_ofIsSymm] using
      congr_arg (fun x : E_cod ↦ x.2.toMatrix) hg⟩

/-- **Constraint-count lower bound under minimal intersection**: if `HasBMMinimalIntersection A b p`
holds with symmetric $A_k$, then $p(p + 1) / 2 + p \cdot r_0 \le |\kappa|$ where
$r_0 = \mathrm{sdpMinRank}\;A\;b$. -/
theorem card_ge_of_hasBMMinimalIntersection {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {p : ℕ}
    (hA : ∀ k, (A k).IsSymm) (hmin : HasBMMinimalIntersection A b p) :
    p * (p + 1) / 2 + p * sdpMinRank A b ≤ Fintype.card κ := by
  obtain ⟨X₀, V, hX₀, hX₀_min, _, hV_rk, hdisj, hmin_tan⟩ := hmin
  have hr₀ : X₀.rank = sdpMinRank A b := eq_sdpMinRank_of_forall_rank_le hX₀ hX₀_min
  obtain ⟨U₀, L₀, _, hLU₀, _, hU₀_range⟩ := exists_fullColRank_factor_of_posSemidef hX₀.1 hr₀
  obtain ⟨_, L_V, hLV⟩ := posDef_gram_and_leftInv_of_rank_eq hV_rk
  obtain ⟨⟨Ψ, hΨ_inj⟩, _⟩ :=
    psi_adj_injective_and_phi_surjective hA hLU₀ hU₀_range hLV hdisj hmin_tan
  have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one,
    Fintype.card_fin, Fintype.card_fin, (SymmFrobenius.svecLinearEquiv p).finrank_eq,
    Module.finrank_pi, card_upperTriIdx, Module.finrank_pi,
    Nat.mul_comm (sdpMinRank A b) p] at hle
  omega

/-- Openness of positive definiteness in Frobenius norm on symmetric matrices. -/
theorem exists_posDef_nhds {α : Type*} [Fintype α] {M : Matrix α α ℝ} (hM : M.PosDef) :
    ∃ δ > 0, ∀ M' : Matrix α α ℝ, M'.IsSymm → ‖M' - M‖ < δ → M'.PosDef := by
  classical
  by_cases hα : IsEmpty α
  · exact ⟨1, zero_lt_one, fun M' hM' _ ↦
      PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM') fun x hx ↦
        False.elim (hx (Subsingleton.elim _ _))⟩
  · rw [not_isEmpty_iff] at hα
    let S : Set (EuclideanSpace ℝ α) := Metric.sphere 0 1
    have hq_cont : Continuous (fun u : EuclideanSpace ℝ α ↦ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) :=
      Continuous.dotProduct (PiLp.continuous_ofLp 2 _)
        (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
    obtain ⟨u₀, hu₀_S, hu₀_min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
        hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_S
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      simp [show u₀ = 0 from WithLp.ofLp_injective 2 h0] at hu₀_norm
    let c : ℝ := u₀.ofLp ⬝ᵥ (M *ᵥ u₀.ofLp)
    have hc_pos : 0 < c := by simpa [c] using hM.dotProduct_mulVec_pos hu₀_ne
    refine ⟨c, hc_pos, fun M' hM' hdist ↦ ?_⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM') fun x hx ↦ ?_
    rw [star_trivial]
    let ux : EuclideanSpace ℝ α := WithLp.toLp 2 x
    have hux_pos : 0 < ‖ux‖ := norm_pos_iff.mpr fun h0 ↦
      hx (by ext i; exact congr_fun (congr_arg WithLp.ofLp h0) i)
    have hux_sq : ‖ux‖ ^ 2 = x ⬝ᵥ x := by
      simpa [ux, dotProduct, sq] using EuclideanSpace.norm_sq_eq ux
    have hxx_pos : 0 < x ⬝ᵥ x := by rw [← hux_sq]; positivity
    have hunit_mem : (‖ux‖⁻¹ • ux) ∈ S := by
      simp [S, norm_smul, inv_mul_cancel₀ hux_pos.ne']
    have hmin_le : c ≤ (‖ux‖⁻¹ • x) ⬝ᵥ (M *ᵥ (‖ux‖⁻¹ • x)) := hu₀_min hunit_mem
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, hux_sq] at hmin_le
    have hM_lb : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
      have hm := mul_le_mul_of_nonneg_right hmin_le hxx_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hxx_pos.ne', one_mul] at hm
    have hdiff := abs_dotProduct_mulVec_le_frobenius_norm (M' - M) x
    rw [sub_mulVec, dotProduct_sub] at hdiff
    linarith [(abs_le.mp hdiff).1, mul_lt_mul_of_pos_right hdist hxx_pos]

/-- Horizontal gauge-slice submodule
$\{Z \in \mathbb{R}^{\iota \times q} : (Y^\top Z)^\top = Y^\top Z\}$. -/
def bmGaugeSlice {ι : Type*} [Fintype ι] {q : ℕ} (Y : Matrix ι (Fin q) ℝ) :
    Submodule ℝ (Matrix ι (Fin q) ℝ) where
  carrier := {Z | (Yᵀ * Z).IsSymm}
  add_mem' {Z₁ Z₂} h₁ h₂ := by
    change (Yᵀ * (Z₁ + Z₂)).IsSymm
    rw [Matrix.mul_add]; exact h₁.add h₂
  zero_mem' := by
    change (Yᵀ * (0 : Matrix ι (Fin q) ℝ)).IsSymm
    rw [Matrix.mul_zero]; exact isSymm_zero
  smul_mem' c {Z} hZ := by
    change (Yᵀ * (c • Z)).IsSymm
    rw [Matrix.mul_smul]; exact hZ.smul c

/-- Vertical orbit-tangent submodule $\{Y \Omega : \Omega^\top = -\Omega\}$. -/
def bmVertSubmodule {ι : Type*} {q : ℕ} (Y : Matrix ι (Fin q) ℝ) :
    Submodule ℝ (Matrix ι (Fin q) ℝ) where
  carrier := {M | ∃ Ω : Matrix (Fin q) (Fin q) ℝ, Ωᵀ = -Ω ∧ M = Y * Ω}
  add_mem' := by
    rintro _ _ ⟨Ω₁, h₁, rfl⟩ ⟨Ω₂, h₂, rfl⟩
    exact ⟨Ω₁ + Ω₂, by rw [transpose_add, h₁, h₂, neg_add], (Matrix.mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨Ω, hΩ, rfl⟩
    exact ⟨c • Ω, by rw [transpose_smul, hΩ, smul_neg], (Matrix.mul_smul _ _ _).symm⟩

/-- Frobenius orthogonality characterization of `bmGaugeSlice Y` against `bmVertSubmodule Y`. -/
theorem bmGaugeSlice_mem_iff_forall_vert_inner_eq_zero {ι : Type*} [Fintype ι] {q : ℕ}
    (Y Z : Matrix ι (Fin q) ℝ) :
    Z ∈ bmGaugeSlice Y ↔ ∀ M ∈ bmVertSubmodule Y, ⟪Z, M⟫_ℝ = 0 := by
  refine ⟨?_, fun horth ↦ ?_⟩
  · rintro hZ _ ⟨Ω, hΩ, rfl⟩
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, trace_mul_comm, Matrix.mul_assoc]
    have hsym : (Yᵀ * Z).IsSymm := hZ
    have htr : (Y * (Ω * Zᵀ)).trace = -(Y * (Ω * Zᵀ)).trace := by
      calc (Y * (Ω * Zᵀ)).trace
          = ((Ω * Zᵀ) * Y).trace := trace_mul_comm Y _
        _ = (Ω * (Zᵀ * Y)).trace := Matrix.mul_assoc _ _ _ |> congrArg Matrix.trace
        _ = (((Ω * (Zᵀ * Y))ᵀ)).trace := (trace_transpose _).symm
        _ = ((Yᵀ * Z) * (-Ω)).trace := by rw [transpose_mul, transpose_mul, transpose_transpose, hΩ]
        _ = -(Ω * (Yᵀ * Z)).trace := by rw [Matrix.mul_neg, trace_neg, trace_mul_comm]
        _ = -(Ω * (Zᵀ * Y)).trace := by rw [← hsym.eq, transpose_mul, transpose_transpose]
        _ = -(Y * (Ω * Zᵀ)).trace := by rw [← Matrix.mul_assoc, trace_mul_comm _ Y]
    linarith
  · change (Yᵀ * Z).IsSymm; rw [Matrix.IsSymm]
    let Ω : Matrix (Fin q) (Fin q) ℝ := Yᵀ * Z - (Yᵀ * Z)ᵀ
    have hΩ : Ωᵀ = -Ω := by dsimp [Ω]; rw [transpose_sub, transpose_transpose, neg_sub]
    have h1 : (Ωᵀ * (Yᵀ * Z)).trace = 0 := by
      have hz := horth (Y * Ω) ⟨Ω, hΩ, rfl⟩
      rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc] at hz
      exact hz
    have h2 : (Ωᵀ * (Yᵀ * Z)ᵀ).trace = 0 := by
      calc (Ωᵀ * (Yᵀ * Z)ᵀ).trace = (((Yᵀ * Z) * Ω)ᵀ).trace := by
            rw [transpose_mul (Yᵀ * Z) Ω]
        _ = (Ω * (Yᵀ * Z)).trace := by rw [trace_transpose, trace_mul_comm]
        _ = -(Ωᵀ * (Yᵀ * Z)).trace := by
            conv_lhs => rw [show Ω = -Ωᵀ by rw [hΩ, neg_neg]]
            rw [Matrix.neg_mul, trace_neg]
        _ = 0 := by rw [h1, neg_zero]
    have hsq : ⟪Ω, Ω⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial]
      change (Ωᵀ * (Yᵀ * Z - (Yᵀ * Z)ᵀ)).trace = 0
      rw [Matrix.mul_sub, trace_sub, h1, h2, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hsq)).symm

private lemma symmFrobenius_norm_toMatrix {ι : Type*} [Fintype ι] (S : Matrix.SymmFrobenius ι) :
    ‖S.toMatrix‖ = ‖S‖ := by
  have hsq : ‖S.toMatrix‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      SymmFrobenius.norm_sq_eq_sum_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  nlinarith [norm_nonneg S.toMatrix, norm_nonneg S]

/-- Submodule $\{Ω \in \mathbb{R}^{q \times q} : Ω^\top = -Ω\}$ of skew-symmetric $q \times q$ real
matrices. -/
def skewSymmSubmodule (q : ℕ) : Submodule ℝ (Matrix (Fin q) (Fin q) ℝ) where
  carrier := {Ω | Ωᵀ = -Ω}
  add_mem' {Ω₁ Ω₂} h₁ h₂ := by change (Ω₁ + Ω₂)ᵀ = -(Ω₁ + Ω₂); rw [transpose_add, h₁, h₂, neg_add]
  zero_mem' := by change (0 : Matrix (Fin q) (Fin q) ℝ)ᵀ = -0; simp
  smul_mem' c {Ω} hΩ := by change (c • Ω)ᵀ = -(c • Ω); rw [transpose_smul, hΩ, smul_neg]

private lemma continuousAt_finsetSum {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {g : ι → X → M} {x₀ : X}
    (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Continuity at a point into Frobenius-norm matrices from entrywise continuity. -/
theorem continuousAt_frobeniusMatrix_of_entry {X m n : Type*} [TopologicalSpace X]
    [Fintype m] [Fintype n] {f : X → Matrix m n ℝ} {x₀ : X}
    (hf : ∀ (i : m) (j : n), ContinuousAt (fun x ↦ f x i j) x₀) :
    ContinuousAt f x₀ := by
  classical
  have heq : f = fun x ↦ ∑ i : m, ∑ j : n, f x i j • Matrix.single i j (1 : ℝ) := by
    ext x i₀ j₀
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  exact continuousAt_finsetSum Finset.univ fun i _ ↦
    continuousAt_finsetSum Finset.univ fun j _ ↦ (hf i j).smul continuousAt_const

/-- Two-sided factor rank invariance `(L * M * R).rank = M.rank` when `L` has a left inverse and
`R` has a right inverse. -/
theorem rank_congr_of_mul_eq_one {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₁]
    {L : Matrix m₁ m₂ ℝ} {L_inv : Matrix m₂ m₁ ℝ}
    {R : Matrix n₁ n₂ ℝ} {R_inv : Matrix n₂ n₁ ℝ}
    (hL : L_inv * L = 1) (hR : R * R_inv = 1) (M : Matrix m₂ n₁ ℝ) :
    (L * M * R).rank = M.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ R).trans (rank_mul_le_right L M)
  · have hM : M = L_inv * (L * M * R) * R_inv := by
      calc M = (L_inv * L) * M * (R * R_inv) := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
        _ = L_inv * (L * M * R) * R_inv := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hM]
    exact (rank_mul_le_left _ R_inv).trans (rank_mul_le_right L_inv _)

/-- Two-sided matrix inverse from positive definiteness of `Qᵀ * Q` on equicardinal finite types. -/
theorem exists_two_sided_inv_of_posDef_gram {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (hcard : Fintype.card m = Fintype.card n)
    {Q : Matrix m n ℝ} (hpd : (Qᵀ * Q).PosDef) :
    ∃ Q_inv : Matrix n m ℝ, Q_inv * Q = 1 ∧ Q * Q_inv = 1 := by
  have hunit : IsUnit (Qᵀ * Q).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  let Q_inv : Matrix n m ℝ := (Qᵀ * Q)⁻¹ * Qᵀ
  have hleft : Q_inv * Q = 1 := by
    dsimp [Q_inv]; rw [Matrix.mul_assoc, nonsing_inv_mul _ hunit]
  refine ⟨Q_inv, hleft, ?_⟩
  have hinj : Function.Injective Q.mulVecLin := fun x₁ x₂ hx ↦ by
    have hx' : Q *ᵥ x₁ = Q *ᵥ x₂ := hx
    calc x₁ = (Q_inv * Q) *ᵥ x₁ := by rw [hleft, one_mulVec]
      _ = Q_inv *ᵥ (Q *ᵥ x₁) := (mulVec_mulVec _ _ _).symm
      _ = Q_inv *ᵥ (Q *ᵥ x₂) := by rw [hx']
      _ = (Q_inv * Q) *ᵥ x₂ := mulVec_mulVec _ _ _
      _ = x₂ := by rw [hleft, one_mulVec]
  have hdim_eq : Module.finrank ℝ (n → ℝ) = Module.finrank ℝ (m → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard]
  have hsurj : Function.Surjective Q.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  have hmulVec_id : ∀ y : m → ℝ, (Q * Q_inv) *ᵥ y = y := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    change (Q * Q_inv) *ᵥ (Q *ᵥ x) = Q *ᵥ x
    rw [mulVec_mulVec, Matrix.mul_assoc, hleft, Matrix.mul_one]
  ext i₁ i₂
  have hi := congr_fun (hmulVec_id (Pi.single i₂ 1)) i₁
  rw [mulVec_single_one] at hi
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hi

/-- **Gauge-fixed KKT implicit-function branch theorem**: near a regular full-rank KKT pair
$(Y_0, g_0)$ whose dual-slack quadratic form has trivial isotropic horizontal tangent vectors,
perturbations $C'$ of the symmetric cost matrix admit a continuous local KKT branch
$(Y(C'), g(C'))$. -/
theorem exists_local_kkt_branch {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) {b : κ → ℝ} {q : ℕ}
    {Y₀ : Matrix ι (Fin q) ℝ} (hY₀ : Y₀ ∈ bmManifold A b (Fin q))
    (hreg₀ : IsRegularBMPoint A Y₀) (hY₀_pd : (Y₀ᵀ * Y₀).PosDef)
    {C₀_symm : Matrix.SymmFrobenius ι} {g₀ : κ → ℝ}
    (hkkt₀ : (C₀_symm.toMatrix - sdpAdjoint A g₀) * Y₀ = 0)
    (hquad0 : ∀ Z ∈ bmLinearizedTangent A Y₀, (Y₀ᵀ * Z).IsSymm →
      (Zᵀ * ((C₀_symm.toMatrix - sdpAdjoint A g₀) * Z)).trace = 0 → Z = 0) :
    ∃ (Y_fn : Matrix.SymmFrobenius ι → Matrix ι (Fin q) ℝ)
      (g_fn : Matrix.SymmFrobenius ι → (κ → ℝ)),
      Y_fn C₀_symm = Y₀ ∧ g_fn C₀_symm = g₀ ∧
      ContinuousAt Y_fn C₀_symm ∧ ContinuousAt g_fn C₀_symm ∧
      ∀ᶠ C' in 𝓝 C₀_symm,
        Y_fn C' ∈ bmManifold A b (Fin q) ∧
        (C'.toMatrix - sdpAdjoint A (g_fn C')) * Y_fn C' = 0 := by
  classical
  let Skew := skewSymmSubmodule q
  let E_Z := bmGaugeSlice Y₀
  let vertEmbed : Skew →ₗ[ℝ] Matrix ι (Fin q) ℝ :=
    { toFun := fun u ↦ Y₀ * u.1
      map_add' := fun u₁ u₂ ↦ Matrix.mul_add Y₀ u₁.1 u₂.1
      map_smul' := fun c u ↦ Matrix.mul_smul Y₀ c u.1 }
  let ψ_map : E_Z × Skew →ₗ[ℝ] Matrix ι (Fin q) ℝ := LinearMap.coprod E_Z.subtype vertEmbed
  have hdecomp_bij : Function.Bijective ψ_map := by
    have hψ_inj : Function.Injective ψ_map := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, u⟩ hker
      have hzu : z.1 + Y₀ * u.1 = 0 := hker
      have hsym_z : (Y₀ᵀ * z.1).IsSymm := z.2
      have hskew_u : u.1ᵀ = -u.1 := u.2
      have hz_eq : z.1 = -(Y₀ * u.1) := eq_neg_of_add_eq_zero_left hzu
      have hGO_symm : ((Y₀ᵀ * Y₀) * u.1).IsSymm := by
        have h1 : (Y₀ᵀ * Y₀) * u.1 = -(Y₀ᵀ * z.1) := by
          rw [hz_eq, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [Matrix.IsSymm, h1, transpose_neg, hsym_z.eq]
      have hu0 : u.1 = 0 := eq_zero_of_posDef_mul_skewSymm hY₀_pd hskew_u hGO_symm
      have hz0 : z.1 = 0 := by rw [hz_eq, hu0, Matrix.mul_zero, neg_zero]
      exact Prod.ext (Subtype.ext hz0) (Subtype.ext hu0)
    refine ⟨hψ_inj, ?_⟩
    let L_skew : Matrix ι (Fin q) ℝ →ₗ[ℝ] Skew :=
      { toFun := fun M ↦ ⟨Y₀ᵀ * M - (Y₀ᵀ * M)ᵀ, by
          change (Y₀ᵀ * M - (Y₀ᵀ * M)ᵀ)ᵀ = -(Y₀ᵀ * M - (Y₀ᵀ * M)ᵀ)
          rw [transpose_sub, transpose_transpose, neg_sub]⟩
        map_add' := fun M₁ M₂ ↦ Subtype.ext (by
          change Y₀ᵀ * (M₁ + M₂) - (Y₀ᵀ * (M₁ + M₂))ᵀ =
            (Y₀ᵀ * M₁ - (Y₀ᵀ * M₁)ᵀ) + (Y₀ᵀ * M₂ - (Y₀ᵀ * M₂)ᵀ)
          rw [Matrix.mul_add, transpose_add]; abel)
        map_smul' := fun c M ↦ Subtype.ext (by
          change Y₀ᵀ * (c • M) - (Y₀ᵀ * (c • M))ᵀ = c • (Y₀ᵀ * M - (Y₀ᵀ * M)ᵀ)
          rw [Matrix.mul_smul, transpose_smul, smul_sub]) }
    have hker_L : LinearMap.ker L_skew = E_Z := by
      ext M
      simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, L_skew,
        LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hfin_add := L_skew.finrank_range_add_finrank_ker
    rw [hker_L] at hfin_add
    have hrange_le : Module.finrank ℝ (LinearMap.range L_skew) ≤ Module.finrank ℝ Skew :=
      Submodule.finrank_le _
    have hdom_ge : Module.finrank ℝ (Matrix ι (Fin q) ℝ) ≤ Module.finrank ℝ (E_Z × Skew) := by
      rw [Module.finrank_prod]; omega
    have hdom_le : Module.finrank ℝ (E_Z × Skew) ≤ Module.finrank ℝ (Matrix ι (Fin q) ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hψ_inj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm hdom_le hdom_ge)).mp hψ_inj
  let e_mat : (E_Z × Skew) ≃ₗ[ℝ] Matrix ι (Fin q) ℝ :=
    LinearEquiv.ofBijective _ hdecomp_bij
  let Amb := Matrix.SymmFrobenius ι × Matrix ι (Fin q) ℝ × (κ → ℝ)
  have : FiniteDimensional ℝ Amb := inferInstance
  have : CompleteSpace Amb := FiniteDimensional.completeSpace ℝ Amb
  let zPart : Matrix ι (Fin q) ℝ →ₗ[ℝ] Matrix ι (Fin q) ℝ :=
    E_Z.subtype.comp ((LinearMap.fst ℝ E_Z Skew).comp e_mat.symm.toLinearMap)
  let ωPart : Matrix ι (Fin q) ℝ →ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ :=
    Skew.subtype.comp ((LinearMap.snd ℝ E_Z Skew).comp e_mat.symm.toLinearMap)
  have hzPart_mem : ∀ w : Matrix ι (Fin q) ℝ, (Y₀ᵀ * zPart w).IsSymm := fun w ↦
    ((e_mat.symm w).1).2
  have hωPart_skew : ∀ w : Matrix ι (Fin q) ℝ, (ωPart w)ᵀ = -(ωPart w) := fun w ↦
    ((e_mat.symm w).2).2
  have hw_decomp : ∀ w : Matrix ι (Fin q) ℝ, zPart w + Y₀ * ωPart w = w := fun w ↦
    e_mat.apply_symm_apply w
  let zPartCLM : Matrix ι (Fin q) ℝ →L[ℝ] Matrix ι (Fin q) ℝ := zPart.toContinuousLinearMap
  let S₀ : Matrix ι ι ℝ := C₀_symm.toMatrix - sdpAdjoint A g₀
  let Φ_IFT : Amb → Amb := fun ⟨C', w, γ⟩ ↦
    (C', (C'.toMatrix - sdpAdjoint A (g₀ + γ)) * (Y₀ + zPart w) - Y₀ * ωPart w,
      sdpLinearMap A ((Y₀ + zPart w) * (Y₀ + zPart w)ᵀ) - b)
  have hΦ_pt : Φ_IFT (C₀_symm, 0, 0) = (C₀_symm, 0, 0) := by
    dsimp [Φ_IFT]
    rw [map_zero, map_zero, add_zero, add_zero, Matrix.mul_zero, sub_zero, hkkt₀, hY₀, sub_self]
  let J_lin : Amb →ₗ[ℝ] Amb :=
    { toFun := fun ⟨dC, dw, dγ⟩ ↦
        (dC, (dC.toMatrix - sdpAdjoint A dγ) * Y₀ + S₀ * zPart dw - Y₀ * ωPart dw,
          sdpLinearMap A (zPart dw * Y₀ᵀ + Y₀ * (zPart dw)ᵀ))
      map_add' := fun ⟨dC₁, dw₁, dγ₁⟩ ⟨dC₂, dw₂, dγ₂⟩ ↦ Prod.ext rfl (Prod.ext
        (by change ((dC₁ + dC₂).toMatrix - sdpAdjoint A (dγ₁ + dγ₂)) * Y₀ +
              S₀ * zPart (dw₁ + dw₂) - Y₀ * ωPart (dw₁ + dw₂) =
              ((dC₁.toMatrix - sdpAdjoint A dγ₁) * Y₀ + S₀ * zPart dw₁ - Y₀ * ωPart dw₁) +
                ((dC₂.toMatrix - sdpAdjoint A dγ₂) * Y₀ + S₀ * zPart dw₂ - Y₀ * ωPart dw₂)
            rw [map_add, sdpAdjoint_add, map_add zPart, map_add ωPart]
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add]; abel)
        (by change sdpLinearMap A (zPart (dw₁ + dw₂) * Y₀ᵀ + Y₀ * (zPart (dw₁ + dw₂))ᵀ) =
              sdpLinearMap A (zPart dw₁ * Y₀ᵀ + Y₀ * (zPart dw₁)ᵀ) +
                sdpLinearMap A (zPart dw₂ * Y₀ᵀ + Y₀ * (zPart dw₂)ᵀ)
            rw [map_add zPart, Matrix.add_mul, transpose_add, Matrix.mul_add,
              add_add_add_comm, sdpLinearMap_add]))
      map_smul' := fun c ⟨dC, dw, dγ⟩ ↦ Prod.ext rfl (Prod.ext
        (by change ((c • dC).toMatrix - sdpAdjoint A (c • dγ)) * Y₀ +
              S₀ * zPart (c • dw) - Y₀ * ωPart (c • dw) =
              c • ((dC.toMatrix - sdpAdjoint A dγ) * Y₀ + S₀ * zPart dw - Y₀ * ωPart dw)
            rw [map_smul, sdpAdjoint_smul, map_smul zPart, map_smul ωPart, ← smul_sub,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_sub, smul_add])
        (by change sdpLinearMap A (zPart (c • dw) * Y₀ᵀ + Y₀ * (zPart (c • dw))ᵀ) =
              c • sdpLinearMap A (zPart dw * Y₀ᵀ + Y₀ * (zPart dw)ᵀ)
            rw [map_smul zPart, Matrix.smul_mul, transpose_smul, Matrix.mul_smul,
              ← smul_add, sdpLinearMap_smul])) }
  have hJ_inj : Function.Injective J_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨dC, dw, dγ⟩ hker
    have hdC : dC = 0 := congr_arg Prod.fst hker
    have h2 : (dC.toMatrix - sdpAdjoint A dγ) * Y₀ + S₀ * zPart dw - Y₀ * ωPart dw = 0 :=
      congr_arg (Prod.fst ∘ Prod.snd) hker
    have hdz_tan : zPart dw ∈ bmLinearizedTangent A Y₀ :=
      congr_arg (Prod.snd ∘ Prod.snd) hker
    rw [hdC, map_zero, zero_sub, Matrix.neg_mul, sub_eq_zero] at h2
    have hin0 : ⟪S₀ * zPart dw - sdpAdjoint A dγ * Y₀, zPart dw⟫_ℝ = 0 := by
      rw [show S₀ * zPart dw - sdpAdjoint A dγ * Y₀ =
          -(sdpAdjoint A dγ * Y₀) + S₀ * zPart dw by abel, h2, real_inner_comm]
      exact (bmGaugeSlice_mem_iff_forall_vert_inner_eq_zero Y₀ (zPart dw)).mp
        (hzPart_mem dw) (Y₀ * ωPart dw) ⟨ωPart dw, hωPart_skew dw, rfl⟩
    have hadj_dz : ⟪sdpAdjoint A dγ * Y₀, zPart dw⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, transpose_mul,
        Matrix.mul_assoc Y₀ᵀ, trace_mul_comm Y₀ᵀ, (isSymm_sdpAdjoint hA dγ).eq,
        Matrix.mul_assoc (sdpAdjoint A dγ), trace_sdpAdjoint_mul,
        (mem_bmLinearizedTangent_iff_normal_orth hA Y₀ (zPart dw)).1.mp hdz_tan, dotProduct_zero]
    rw [inner_sub_left, hadj_dz, sub_zero, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, transpose_mul,
      (C₀_symm.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA g₀)).eq, Matrix.mul_assoc] at hin0
    have hdz0 : zPart dw = 0 := hquad0 (zPart dw) hdz_tan (hzPart_mem dw) hin0
    rw [hdz0, Matrix.mul_zero, add_zero] at h2
    have hskew_prod : sdpAdjoint A dγ * (Y₀ * Y₀ᵀ) = -(Y₀ * ωPart dw * Y₀ᵀ) := by
      rw [← Matrix.mul_assoc, ← neg_neg (sdpAdjoint A dγ * Y₀), h2, Matrix.neg_mul]
    have hskew_tr : (Y₀ * ωPart dw * Y₀ᵀ)ᵀ = -(Y₀ * ωPart dw * Y₀ᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hωPart_skew dw,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hgram0 : bmGramMatrix A Y₀ *ᵥ dγ = 0 := by
      rw [(bmGramMatrix_quad_and_mulVec hA Y₀ dγ).2, hskew_prod]
      have h1 := sdpLinearMap_transpose hA (Y₀ * ωPart dw * Y₀ᵀ)
      rw [hskew_tr, show -(Y₀ * ωPart dw * Y₀ᵀ) = (-1 : ℝ) • (Y₀ * ωPart dw * Y₀ᵀ) by simp,
        sdpLinearMap_smul] at h1
      have h0_sdp : sdpLinearMap A (Y₀ * ωPart dw * Y₀ᵀ) = 0 := by
        ext k; have hk := congr_fun h1 k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢; linarith
      rw [show -(Y₀ * ωPart dw * Y₀ᵀ) = (-1 : ℝ) • (Y₀ * ωPart dw * Y₀ᵀ) by simp,
        sdpLinearMap_smul, h0_sdp, smul_zero]
    have hG_pd := (isRegularBMPoint_iff_posDef_bmGramMatrix A Y₀).mp hreg₀
    have hdγ0 : dγ = 0 := by
      calc dγ = ((bmGramMatrix A Y₀)⁻¹ * bmGramMatrix A Y₀) *ᵥ dγ := by
            rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), one_mulVec]
        _ = (bmGramMatrix A Y₀)⁻¹ *ᵥ (bmGramMatrix A Y₀ *ᵥ dγ) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hgram0, mulVec_zero]
    rw [hdγ0, sdpAdjoint_zero, Matrix.zero_mul, neg_zero] at h2
    have hdw0 : dw = 0 := by rw [← hw_decomp dw, hdz0, ← h2, add_zero]
    exact Prod.ext hdC (Prod.ext hdw0 hdγ0)
  let e_J : Amb ≃L[ℝ] Amb :=
    (LinearEquiv.ofBijective J_lin ⟨hJ_inj, LinearMap.surjective_of_injective hJ_inj⟩)
      |>.toContinuousLinearEquiv
  have hfderiv : HasStrictFDerivAt Φ_IFT (e_J : Amb →L[ℝ] Amb) (C₀_symm, 0, 0) := by
    rw [hasStrictFDerivAt_iff_isLittleO]
    let K_A : ℝ := ∑ k : κ, ‖A k‖
    have hKA_nn : 0 ≤ K_A := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)
    have hadj_le : ∀ γ : κ → ℝ, ‖sdpAdjoint A γ‖ ≤ K_A * ‖γ‖ := fun γ ↦ by
      rw [sdpAdjoint_def]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum, mul_comm]))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm γ k) (norm_nonneg _)
    let K_z : ℝ := ‖zPartCLM‖
    have hKz_nn : 0 ≤ K_z := norm_nonneg zPartCLM
    have hz_le : ∀ w : Matrix ι (Fin q) ℝ, ‖zPart w‖ ≤ K_z * ‖w‖ := fun w ↦
      zPartCLM.le_opNorm w
    let K_tot : ℝ := 2 * (1 + K_A) * K_z + 2 * K_A * K_z ^ 2 + 1
    have hK_pos : 0 < K_tot := by positivity
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    let r : ℝ := ε / K_tot
    have hr_pos : 0 < r := div_pos hε hK_pos
    let p₀ : Amb := (C₀_symm, 0, 0)
    have hball_prod : Metric.ball p₀ r ×ˢ Metric.ball p₀ r ∈ 𝓝 (p₀, p₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds p₀ hr_pos) (Metric.ball_mem_nhds p₀ hr_pos)
    filter_upwards [hball_prod] with ⟨⟨C₁, w₁, γ₁⟩, ⟨C₂, w₂, γ₂⟩⟩ ⟨hp₁, hp₂⟩
    have hrem_eq : Φ_IFT (C₁, w₁, γ₁) - Φ_IFT (C₂, w₂, γ₂) -
        (e_J : Amb →L[ℝ] Amb) ((C₁, w₁, γ₁) - (C₂, w₂, γ₂)) =
        (0, ((C₁ - C₀_symm).toMatrix - sdpAdjoint A γ₁) * zPart (w₁ - w₂) +
            ((C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)) * zPart w₂,
          sdpLinearMap A (zPart w₁ * (zPart (w₁ - w₂))ᵀ + zPart (w₁ - w₂) * (zPart w₂)ᵀ)) :=
      Prod.ext (by change C₁ - C₂ - (C₁ - C₂) = 0; exact sub_self _) (Prod.ext
        (by change ((C₁.toMatrix - sdpAdjoint A (g₀ + γ₁)) * (Y₀ + zPart w₁) - Y₀ * ωPart w₁) -
              ((C₂.toMatrix - sdpAdjoint A (g₀ + γ₂)) * (Y₀ + zPart w₂) - Y₀ * ωPart w₂) -
              (((C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)) * Y₀ +
                S₀ * zPart (w₁ - w₂) - Y₀ * ωPart (w₁ - w₂)) = _
            dsimp [S₀]
            simp only [map_sub, sdpAdjoint_add, sdpAdjoint_sub,
              Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul]
            abel)
        (by change (sdpLinearMap A ((Y₀ + zPart w₁) * (Y₀ + zPart w₁)ᵀ) - b) -
              (sdpLinearMap A ((Y₀ + zPart w₂) * (Y₀ + zPart w₂)ᵀ) - b) -
              sdpLinearMap A (zPart (w₁ - w₂) * Y₀ᵀ + Y₀ * (zPart (w₁ - w₂))ᵀ) = _
            rw [sub_sub_sub_cancel_right, ← sdpLinearMap_sub, ← sdpLinearMap_sub]; congr 1
            simp only [map_sub, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_sub]; abel))
    rw [hrem_eq]
    let d : Amb := (C₁, w₁, γ₁) - (C₂, w₂, γ₂)
    have hp₁_le := (Metric.mem_ball.mp hp₁).le
    have hp₂_le := (Metric.mem_ball.mp hp₂).le
    have hC₁₀ : ‖(C₁ - C₀_symm).toMatrix‖ ≤ r := by
      rw [symmFrobenius_norm_toMatrix, ← dist_eq_norm]
      exact (le_max_left _ _).trans hp₁_le
    have hγ₁ : ‖γ₁‖ ≤ r := by
      rw [← dist_zero_right]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hp₁_le)
    have hw₁ : ‖w₁‖ ≤ r := by
      rw [← dist_zero_right]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hp₁_le)
    have hw₂ : ‖w₂‖ ≤ r := by
      rw [← dist_zero_right]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hp₂_le)
    have hdC : ‖(C₁ - C₂).toMatrix‖ ≤ ‖d‖ := by
      rw [symmFrobenius_norm_toMatrix]; exact le_max_left _ _
    have hdw : ‖w₁ - w₂‖ ≤ ‖d‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hdγ : ‖γ₁ - γ₂‖ ≤ ‖d‖ := (le_max_right _ _).trans (le_max_right _ _)
    have hz₁ : ‖zPart w₁‖ ≤ K_z * r := (hz_le w₁).trans (mul_le_mul_of_nonneg_left hw₁ hKz_nn)
    have hz₂ : ‖zPart w₂‖ ≤ K_z * r := (hz_le w₂).trans (mul_le_mul_of_nonneg_left hw₂ hKz_nn)
    have hdz : ‖zPart (w₁ - w₂)‖ ≤ K_z * ‖d‖ :=
      (hz_le (w₁ - w₂)).trans (mul_le_mul_of_nonneg_left hdw hKz_nn)
    have hterm2 : ‖((C₁ - C₀_symm).toMatrix - sdpAdjoint A γ₁) * zPart (w₁ - w₂) +
        ((C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)) * zPart w₂‖ ≤ K_tot * r * ‖d‖ := by
      have hn1 : ‖(C₁ - C₀_symm).toMatrix - sdpAdjoint A γ₁‖ ≤ (1 + K_A) * r := by
        have h1 := norm_sub_le (C₁ - C₀_symm).toMatrix (sdpAdjoint A γ₁)
        have h2 := hadj_le γ₁
        have h3 := mul_le_mul_of_nonneg_left hγ₁ hKA_nn
        linarith
      have ha1 : ‖((C₁ - C₀_symm).toMatrix - sdpAdjoint A γ₁) * zPart (w₁ - w₂)‖ ≤
          (1 + K_A) * K_z * r * ‖d‖ :=
        (Matrix.frobenius_norm_mul _ _).trans <|
          (mul_le_mul hn1 hdz (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hn2 : ‖(C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)‖ ≤ (1 + K_A) * ‖d‖ := by
        have h1 := norm_sub_le (C₁ - C₂).toMatrix (sdpAdjoint A (γ₁ - γ₂))
        have h2 := hadj_le (γ₁ - γ₂)
        have h3 := mul_le_mul_of_nonneg_left hdγ hKA_nn
        linarith
      have ha2 : ‖((C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)) * zPart w₂‖ ≤
          (1 + K_A) * K_z * r * ‖d‖ :=
        (Matrix.frobenius_norm_mul _ _).trans <|
          (mul_le_mul hn2 hz₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hle : 2 * (1 + K_A) * K_z * r * ‖d‖ ≤ K_tot * r * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp [K_tot]; nlinarith [sq_nonneg K_z]) hr_pos.le) (norm_nonneg d)
      linarith [norm_add_le (((C₁ - C₀_symm).toMatrix - sdpAdjoint A γ₁) * zPart (w₁ - w₂))
        (((C₁ - C₂).toMatrix - sdpAdjoint A (γ₁ - γ₂)) * zPart w₂)]
    have hterm3 : ‖sdpLinearMap A (zPart w₁ * (zPart (w₁ - w₂))ᵀ + zPart (w₁ - w₂) * (zPart w₂)ᵀ)‖ ≤
        K_tot * r * ‖d‖ := by
      rw [sdpLinearMap_add]
      have hb1 : ‖sdpLinearMap A (zPart w₁ * (zPart (w₁ - w₂))ᵀ)‖ ≤ K_A * K_z ^ 2 * r * ‖d‖ :=
        (norm_sdpLinearMap_mul_transpose_le A (zPart w₁) (zPart (w₁ - w₂))).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left hz₁ hKA_nn) hdz (norm_nonneg _)
            (by positivity)).trans_eq (by ring))
      have hb2 : ‖sdpLinearMap A (zPart (w₁ - w₂) * (zPart w₂)ᵀ)‖ ≤ K_A * K_z ^ 2 * r * ‖d‖ :=
        (norm_sdpLinearMap_mul_transpose_le A (zPart (w₁ - w₂)) (zPart w₂)).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left hdz hKA_nn) hz₂ (norm_nonneg _)
            (by positivity)).trans_eq (by ring))
      have hle : 2 * K_A * K_z ^ 2 * r * ‖d‖ ≤ K_tot * r * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp [K_tot]; nlinarith) hr_pos.le) (norm_nonneg d)
      linarith [norm_add_le (sdpLinearMap A (zPart w₁ * (zPart (w₁ - w₂))ᵀ))
        (sdpLinearMap A (zPart (w₁ - w₂) * (zPart w₂)ᵀ))]
    have hKr : K_tot * r = ε := mul_div_cancel₀ ε hK_pos.ne'
    rw [← hKr]
    exact max_le (by rw [norm_zero]; positivity) (max_le hterm2 hterm3)
  let inv := hfderiv.localInverse Φ_IFT e_J (C₀_symm, 0, 0)
  let emb : Matrix.SymmFrobenius ι → Amb := fun C' ↦ (C', 0, 0)
  have hemb_cont : ContinuousAt emb C₀_symm :=
    continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
  have hemb_pt : emb C₀_symm = Φ_IFT (C₀_symm, 0, 0) := hΦ_pt.symm
  have hinv_pt : inv (emb C₀_symm) = (C₀_symm, 0, 0) := by
    rw [hemb_pt]; exact hfderiv.localInverse_apply_image
  have hinv_cont : ContinuousAt (inv ∘ emb) C₀_symm :=
    (hemb_pt ▸ hfderiv.localInverse_continuousAt).comp hemb_cont
  let Y_fn : Matrix.SymmFrobenius ι → Matrix ι (Fin q) ℝ :=
    fun C' ↦ Y₀ + zPartCLM (inv (emb C')).2.1
  let g_fn : Matrix.SymmFrobenius ι → (κ → ℝ) := fun C' ↦ g₀ + (inv (emb C')).2.2
  have hY_pt : Y_fn C₀_symm = Y₀ := by simp [Y_fn, hinv_pt]
  have hg_pt : g_fn C₀_symm = g₀ := by simp [g_fn, hinv_pt]
  have hY_cont : ContinuousAt Y_fn C₀_symm :=
    continuousAt_const.add (zPartCLM.continuous.continuousAt.comp
      (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hinv_cont)))
  have hg_cont : ContinuousAt g_fn C₀_symm :=
    continuousAt_const.add (continuous_snd.continuousAt.comp
      (continuous_snd.continuousAt.comp hinv_cont))
  have hev_rinv : ∀ᶠ C' in 𝓝 C₀_symm, Φ_IFT (inv (emb C')) = emb C' :=
    hemb_cont.eventually (hemb_pt ▸ hfderiv.eventually_right_inverse)
  obtain ⟨δ_pd, hδ_pd, hpd_ball⟩ := exists_posDef_nhds hY₀_pd
  have hYY_cont : ContinuousAt (fun C' ↦ Y₀ᵀ * Y_fn C') C₀_symm :=
    (continuous_const.matrix_mul continuous_id).continuousAt.comp hY_cont
  have hev_pd : ∀ᶠ C' in 𝓝 C₀_symm, (Y₀ᵀ * Y_fn C').PosDef := by
    have hmem : ∀ᶠ C' in 𝓝 C₀_symm, ‖Y₀ᵀ * Y_fn C' - Y₀ᵀ * Y₀‖ < δ_pd := by
      have ht := hYY_cont.tendsto
      rw [hY_pt] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hδ_pd)
    filter_upwards [hmem] with C' hC'
    have hsym : (Y₀ᵀ * Y_fn C').IsSymm := by
      dsimp [Y_fn]; rw [Matrix.mul_add]
      exact (isHermitian_iff_isSymm.mp hY₀_pd.isHermitian).add (hzPart_mem _)
    exact hpd_ball _ hsym hC'
  refine ⟨Y_fn, g_fn, hY_pt, hg_pt, hY_cont, hg_cont, ?_⟩
  filter_upwards [hev_rinv, hev_pd] with C' hrinv hpdC'
  have hC'_eq : (inv (emb C')).1 = C' := by
    have h1 : (Φ_IFT (inv (emb C'))).1 = C' := congr_arg Prod.fst hrinv
    simpa [Φ_IFT] using h1
  let Ω_C' : Matrix (Fin q) (Fin q) ℝ := ωPart (inv (emb C')).2.1
  have hvert : (C'.toMatrix - sdpAdjoint A (g_fn C')) * Y_fn C' = Y₀ * Ω_C' := by
    have h2 : ((inv (emb C')).1.toMatrix - sdpAdjoint A (g_fn C')) * Y_fn C' - Y₀ * Ω_C' = 0 := by
      have h2' : (Φ_IFT (inv (emb C'))).2.1 = 0 := congr_arg (fun x : Amb ↦ x.2.1) hrinv
      simpa [Φ_IFT, Y_fn, g_fn, Ω_C', zPartCLM] using h2'
    rw [hC'_eq] at h2
    exact sub_eq_zero.mp h2
  have hfeas : sdpLinearMap A (Y_fn C' * (Y_fn C')ᵀ) = b := by
    have h3 : sdpLinearMap A (Y_fn C' * (Y_fn C')ᵀ) - b = 0 := by
      have h3' : (Φ_IFT (inv (emb C'))).2.2 = 0 := congr_arg (fun x : Amb ↦ x.2.2) hrinv
      simpa [Φ_IFT, Y_fn, zPartCLM] using h3'
    exact sub_eq_zero.mp h3
  have hsym_Y₀Y : (Y₀ᵀ * Y_fn C').IsSymm :=
    isHermitian_iff_isSymm.mp hpdC'.isHermitian
  have hSO_symm : ((Y₀ᵀ * Y_fn C') * Ω_C').IsSymm := by
    have h1 : (Y₀ᵀ * Y_fn C') * Ω_C' =
        (Y_fn C')ᵀ * (C'.toMatrix - sdpAdjoint A (g_fn C')) * Y_fn C' := by
      rw [← hsym_Y₀Y.eq, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← hvert,
        Matrix.mul_assoc]
    rw [h1, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (C'.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA _)).eq, Matrix.mul_assoc]
  have hΩ0 : Ω_C' = 0 := eq_zero_of_posDef_mul_skewSymm hpdC' (hωPart_skew _) hSO_symm
  rw [hΩ0, Matrix.mul_zero] at hvert
  exact ⟨hfeas, hvert⟩

/-- Extending disjoint full-column-rank factors $U_0 \in \mathbb{R}^{\iota \times r_0}$ and
$V \in \mathbb{R}^{\iota \times p}$ to an invertible three-block change-of-basis matrix
$P \in \mathbb{R}^{\iota \times (r_0 + p + k)}$. -/
theorem exists_three_block_basis_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {r₀ p : ℕ}
    {U₀ : Matrix ι (Fin r₀) ℝ} {L₀ : Matrix (Fin r₀) ι ℝ} (hLU₀ : L₀ * U₀ = 1)
    {V : Matrix ι (Fin p) ℝ} {L_V : Matrix (Fin p) ι ℝ} (hLV : L_V * V = 1)
    (hdisj : Disjoint (LinearMap.range U₀.mulVecLin) (LinearMap.range V.mulVecLin)) :
    ∃ (k : ℕ) (P : Matrix ι (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ)
      (P_inv : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ι ℝ),
      r₀ + p + k = Fintype.card ι ∧
      P_inv * P = 1 ∧ P * P_inv = 1 ∧
      (∀ (i : ι) (q : Fin r₀), P i (Sum.inl q) = U₀ i q) ∧
      (∀ (i : ι) (j : Fin p), P i (Sum.inr (Sum.inl j)) = V i j) := by
  let W₁₂ := LinearMap.range U₀.mulVecLin ⊔ LinearMap.range V.mulVecLin
  obtain ⟨W₃, hcompl⟩ := Submodule.exists_isCompl W₁₂
  let k := Module.finrank ℝ W₃
  let b₃ : Module.Basis (Fin k) ℝ W₃ := Module.finBasis ℝ W₃
  let emb₃ : (Fin k → ℝ) →ₗ[ℝ] (ι → ℝ) := W₃.subtype.comp b₃.equivFun.symm.toLinearMap
  let f : ((Fin r₀ ⊕ (Fin p ⊕ Fin k)) → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c ↦
        U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl) + emb₃ (c ∘ Sum.inr ∘ Sum.inr)
      map_add' := fun c₁ c₂ ↦ by
        have h1 : (c₁ + c₂) ∘ Sum.inl = c₁ ∘ Sum.inl + c₂ ∘ Sum.inl := rfl
        have h2 : (c₁ + c₂) ∘ Sum.inr ∘ Sum.inl =
            c₁ ∘ Sum.inr ∘ Sum.inl + c₂ ∘ Sum.inr ∘ Sum.inl := rfl
        have h3 : (c₁ + c₂) ∘ Sum.inr ∘ Sum.inr =
            c₁ ∘ Sum.inr ∘ Sum.inr + c₂ ∘ Sum.inr ∘ Sum.inr := rfl
        rw [h1, h2, h3, mulVec_add, mulVec_add, map_add]; abel
      map_smul' := fun r c ↦ by
        have h1 : (r • c) ∘ Sum.inl = r • (c ∘ Sum.inl) := rfl
        have h2 : (r • c) ∘ Sum.inr ∘ Sum.inl = r • (c ∘ Sum.inr ∘ Sum.inl) := rfl
        have h3 : (r • c) ∘ Sum.inr ∘ Sum.inr = r • (c ∘ Sum.inr ∘ Sum.inr) := rfl
        rw [h1, h2, h3, mulVec_smul, mulVec_smul, map_smul, RingHom.id_apply, smul_add, smul_add] }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hc0 : U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl) +
        emb₃ (c ∘ Sum.inr ∘ Sum.inr) = 0 := hc
    have hmem₁₂ : U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl) ∈ W₁₂ :=
      Submodule.add_mem_sup ⟨c ∘ Sum.inl, rfl⟩ ⟨c ∘ Sum.inr ∘ Sum.inl, rfl⟩
    have hmem₃ : -(U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl)) ∈ W₃ := by
      have heq : -(U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl)) =
          emb₃ (c ∘ Sum.inr ∘ Sum.inr) := by
        ext i; have hi := congr_fun hc0 i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      rw [heq]; exact (b₃.equivFun.symm (c ∘ Sum.inr ∘ Sum.inr)).2
    have hsum12_0 : U₀ *ᵥ (c ∘ Sum.inl) + V *ᵥ (c ∘ Sum.inr ∘ Sum.inl) = 0 :=
      hcompl.disjoint.le_bot ⟨hmem₁₂, by simpa using W₃.neg_mem hmem₃⟩
    rw [hsum12_0, zero_add] at hc0
    have hc3_sub : b₃.equivFun.symm (c ∘ Sum.inr ∘ Sum.inr) = 0 := Subtype.ext hc0
    have hc3 : c ∘ Sum.inr ∘ Sum.inr = 0 := by
      simpa using (b₃.equivFun.symm.injective (hc3_sub.trans (map_zero _).symm))
    have heq_UV : U₀ *ᵥ (c ∘ Sum.inl) = -(V *ᵥ (c ∘ Sum.inr ∘ Sum.inl)) :=
      eq_neg_of_add_eq_zero_left hsum12_0
    have hU_mem_V : U₀ *ᵥ (c ∘ Sum.inl) ∈ LinearMap.range V.mulVecLin := by
      rw [heq_UV, ← mulVec_neg]; exact ⟨_, rfl⟩
    have hU0 : U₀ *ᵥ (c ∘ Sum.inl) = 0 := hdisj.le_bot ⟨⟨_, rfl⟩, hU_mem_V⟩
    have hc1 : c ∘ Sum.inl = 0 := by
      calc c ∘ Sum.inl = (L₀ * U₀) *ᵥ (c ∘ Sum.inl) := by rw [hLU₀, one_mulVec]
        _ = L₀ *ᵥ (U₀ *ᵥ (c ∘ Sum.inl)) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hU0, mulVec_zero]
    rw [hU0, zero_add] at hsum12_0
    have hc2 : c ∘ Sum.inr ∘ Sum.inl = 0 := by
      calc c ∘ Sum.inr ∘ Sum.inl = (L_V * V) *ᵥ (c ∘ Sum.inr ∘ Sum.inl) := by rw [hLV, one_mulVec]
        _ = L_V *ᵥ (V *ᵥ (c ∘ Sum.inr ∘ Sum.inl)) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hsum12_0, mulVec_zero]
    ext (q | (j | s))
    · exact congr_fun hc1 q
    · exact congr_fun hc2 j
    · exact congr_fun hc3 s
  have hf_surj : Function.Surjective f := by
    intro y
    have hy_top : y ∈ W₁₂ ⊔ W₃ := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨w₁₂, hw₁₂, w₃, hw₃, rfl⟩ := Submodule.mem_sup.mp hy_top
    obtain ⟨u, ⟨c₁, rfl⟩, v, ⟨c₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw₁₂
    let c₃ : Fin k → ℝ := b₃.equivFun ⟨w₃, hw₃⟩
    refine ⟨Sum.elim c₁ (Sum.elim c₂ c₃), ?_⟩
    have h1 : Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inl = c₁ := rfl
    have h2 : Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inr ∘ Sum.inl = c₂ := rfl
    have h3 : Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inr ∘ Sum.inr = c₃ := rfl
    change U₀ *ᵥ (Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inl) +
      V *ᵥ (Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inr ∘ Sum.inl) +
      emb₃ (Sum.elim c₁ (Sum.elim c₂ c₃) ∘ Sum.inr ∘ Sum.inr) = _
    rw [h1, h2, h3]
    have hemb : emb₃ c₃ = w₃ := congr_arg Subtype.val (b₃.equivFun.symm_apply_apply ⟨w₃, hw₃⟩)
    rw [hemb]; rfl
  let e_lin : ((Fin r₀ ⊕ (Fin p ⊕ Fin k)) → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcard : r₀ + p + k = Fintype.card ι := by
    have hfin := e_lin.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hfin
    omega
  let P : Matrix ι (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ := LinearMap.toMatrix' f
  let P_inv : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ι ℝ := LinearMap.toMatrix' e_lin.symm.toLinearMap
  have hP_inv_P : P_inv * P = 1 := by
    dsimp [P, P_inv]
    rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (e_lin.symm.toLinearMap.comp e_lin.toLinearMap) = 1
    rw [e_lin.symm_comp, LinearMap.toMatrix'_id]
  have hP_P_inv : P * P_inv = 1 := by
    dsimp [P, P_inv]
    rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (e_lin.toLinearMap.comp e_lin.symm.toLinearMap) = 1
    rw [e_lin.comp_symm, LinearMap.toMatrix'_id]
  refine ⟨k, P, P_inv, hcard, hP_inv_P, hP_P_inv, fun i q ↦ ?_, fun i j ↦ ?_⟩
  · change f (Pi.single (Sum.inl q) 1) i = U₀ i q
    have h1 : Pi.single (Sum.inl q : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘ Sum.inl =
        Pi.single q 1 := by ext q'; by_cases h : q' = q <;> simp [h]
    have h2 : Pi.single (Sum.inl q : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘ Sum.inr ∘ Sum.inl = 0 := by
      ext j'; simp
    have h3 : Pi.single (Sum.inl q : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘ Sum.inr ∘ Sum.inr = 0 := by
      ext s; simp
    change (U₀ *ᵥ _ + V *ᵥ _ + emb₃ _) i = U₀ i q
    rw [h1, h2, h3, mulVec_zero, map_zero, add_zero, add_zero, mulVec_single_one]
    rfl
  · change f (Pi.single (Sum.inr (Sum.inl j)) 1) i = V i j
    have h1 : Pi.single (Sum.inr (Sum.inl j) : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘ Sum.inl = 0 := by
      ext q'; simp
    have h2 : Pi.single (Sum.inr (Sum.inl j) : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘
        Sum.inr ∘ Sum.inl = Pi.single j 1 := by ext j'; by_cases h : j' = j <;> simp [h]
    have h3 : Pi.single (Sum.inr (Sum.inl j) : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (1 : ℝ) ∘
        Sum.inr ∘ Sum.inr = 0 := by ext s; simp
    change (U₀ *ᵥ _ + V *ᵥ _ + emb₃ _) i = V i j
    rw [h1, h2, h3, mulVec_zero, zero_add, map_zero, add_zero, mulVec_single_one]
    rfl

end MinimalIntersectionGeometry

/-! ### 4. MaxCut / PhaseCut Elliptope Regularity and Compactness -/

section ElliptopeGeometry

/-- Diagonal MaxCut / PhaseCut constraint matrices $A_k = E_{k, k}$ (`Matrix.single k k 1`). -/
def elliptopeConstraint (ι : Type*) [DecidableEq ι] (k : ι) : Matrix ι ι ℝ :=
  Matrix.single k k 1

theorem elliptopeConstraint_def (ι : Type*) [DecidableEq ι] (k : ι) :
    elliptopeConstraint ι k = Matrix.single k k 1 := rfl

/-- Right-hand side $b_k = 1$ for the MaxCut / PhaseCut elliptope constraints $X_{k, k} = 1$. -/
def elliptopeRhs (ι : Type*) : ι → ℝ := fun _ ↦ 1

@[simp, grind =]
theorem elliptopeRhs_apply (ι : Type*) (k : ι) : elliptopeRhs ι k = 1 := rfl

/-- Symmetry of every MaxCut / PhaseCut constraint matrix `elliptopeConstraint ι k`. -/
theorem isSymm_elliptopeConstraint (ι : Type*) [DecidableEq ι] (k : ι) :
    (elliptopeConstraint ι k).IsSymm := by
  ext i j
  simp only [transpose_apply, elliptopeConstraint, Matrix.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 ⟨h1.2, h1.1⟩
  · exfalso; exact h1 ⟨h2.2, h2.1⟩
  · rfl

/-- Diagonal evaluation of `sdpLinearMap` on the MaxCut / PhaseCut elliptope constraints. -/
@[grind =]
theorem sdpLinearMap_elliptopeConstraint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (k : ι) :
    sdpLinearMap (elliptopeConstraint ι) X k = X k k := by
  simp only [sdpLinearMap_apply, elliptopeConstraint, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hik.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ k))

/-- Compactness of the MaxCut / PhaseCut elliptope $\{X \succeq 0 : X_{k, k} = 1\;\forall k\}$. -/
theorem isCompact_sdpFeasible_elliptope (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (sdpFeasible (elliptopeConstraint ι) (elliptopeRhs ι)) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hclosed_psd : IsClosed {X : Matrix ι ι ℝ | X.PosSemidef} := by
      have heq : {X : Matrix ι ι ℝ | X.PosSemidef} =
          {X | X.IsSymm} ∩ ⋂ v : ι → ℝ, {X | 0 ≤ v ⬝ᵥ (X *ᵥ v)} := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        refine ⟨fun hX ↦ ⟨isHermitian_iff_isSymm.mp hX.isHermitian,
          fun v ↦ by simpa using hX.dotProduct_mulVec_nonneg v⟩,
          fun ⟨hsym, hnn⟩ ↦ PosSemidef.of_dotProduct_mulVec_nonneg
            (isHermitian_iff_isSymm.mpr hsym) fun v ↦ by simpa using hnn v⟩
      rw [heq]
      refine IsClosed.inter ?_ (isClosed_iInter fun v ↦ ?_)
      · exact isClosed_eq (Continuous.matrix_transpose continuous_id) continuous_id
      · exact isClosed_le continuous_const
          (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    have hclosed_eq : IsClosed {X : Matrix ι ι ℝ |
        sdpLinearMap (elliptopeConstraint ι) X = elliptopeRhs ι} := by
      refine isClosed_eq (continuous_pi fun k ↦ ?_) continuous_const
      simp only [sdpLinearMap_elliptopeConstraint]
      exact continuous_id.matrix_elem k k
    exact hclosed_psd.inter hclosed_eq
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Fintype.card ι, fun X ⟨hX_psd, hX_eq⟩ ↦ ?_⟩
    have hdiag : ∀ i : ι, X i i = 1 := fun i ↦ by
      have hi := congr_fun hX_eq i
      rwa [sdpLinearMap_elliptopeConstraint, elliptopeRhs_apply] at hi
    have hentry : ∀ i j : ι, |X i j| ≤ 1 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [hdiag i, abs_one]
      · have hsym : X.IsSymm := isHermitian_iff_isSymm.mp hX_psd.isHermitian
        have hpos : ∀ t : ℝ, 0 ≤ (Pi.single i 1 + t • Pi.single j 1) ⬝ᵥ
            (X *ᵥ (Pi.single i 1 + t • Pi.single j 1)) := fun t ↦ by
          have hp := hX_psd.dotProduct_mulVec_nonneg (Pi.single i 1 + t • Pi.single j 1)
          rwa [star_trivial] at hp
        have hexp : ∀ t : ℝ, (Pi.single i 1 + t • Pi.single j 1) ⬝ᵥ
            (X *ᵥ (Pi.single i 1 + t • Pi.single j 1)) = 1 + 2 * t * X i j + t ^ 2 := fun t ↦ by
          rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
            dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
            mulVec_single_one, mulVec_single_one]
          simp [Matrix.col_apply, hdiag i, hdiag j, hsym.apply j i]
          ring
        have hp1 := (hexp 1) ▸ (hpos 1)
        have hm1 := (hexp (-1)) ▸ (hpos (-1))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ‖X‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      calc ∑ i : ι, ∑ j : ι, X i j * X i j
          ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hb := hentry i j
              nlinarith [abs_le.mp hb]
        _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]
    nlinarith [norm_nonneg X, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]

/-- Regularity of the MaxCut / PhaseCut Burer–Monteiro manifold $\mathcal{M}_\tau$ (product of unit
spheres) for every factor index type `τ`. -/
theorem isRegularBMManifold_elliptope (ι τ : Type*) [Fintype ι] [DecidableEq ι] [Fintype τ] :
    IsRegularBMManifold (elliptopeConstraint ι) (elliptopeRhs ι) τ := by
  intro Y hY
  rw [isRegularBMPoint_iff, linearIndependent_iff']
  intro s c hc k hk
  have hdiag : ∀ i : ι, (Y * Yᵀ) i i = 1 := fun i ↦ by
    have hi := congr_fun hY i
    rwa [sdpLinearMap_elliptopeConstraint, elliptopeRhs_apply] at hi
  have hrow_ne : ∃ r : τ, Y k r ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hk1 := hdiag k
    simp [Matrix.mul_apply, hall0] at hk1
  obtain ⟨r₀, hr₀⟩ := hrow_ne
  have hentry : (∑ x ∈ s, (c x • (elliptopeConstraint ι x * Y)) k r₀) = 0 := by
    have h0 := congr_fun (congr_fun hc k) r₀
    rwa [Matrix.sum_apply, Matrix.zero_apply] at h0
  have hsingle : (∑ x ∈ s, (c x • (elliptopeConstraint ι x * Y)) k r₀) = c k * Y k r₀ := by
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.smul_apply, smul_eq_mul, elliptopeConstraint, Matrix.mul_apply,
        Matrix.single_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
    · intro x _ hxk
      simp only [Matrix.smul_apply, smul_eq_mul, elliptopeConstraint, Matrix.mul_apply,
        Matrix.single_apply, ite_mul, one_mul, zero_mul]
      have hsum0 : (∑ j : ι, if x = k ∧ x = j then Y j r₀ else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hxk]
      rw [hsum0, mul_zero]
    · intro hnot; exact False.elim (hnot hk)
  rw [hsingle] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right hr₀

end ElliptopeGeometry

end Optimization
