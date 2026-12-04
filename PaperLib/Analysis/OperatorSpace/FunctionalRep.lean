module

public import PaperLib.Analysis.OperatorSpace.BimoduleRep

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Effros–Ruan and Winkler Functional Representations for Abstract Operator Spaces

Separation-based functional representations on `OpMatrix ℂ n n V`: Effros–Ruan's representation
of contractive matrix functionals by pairs of matrix states and complete contractions, and
Winkler's representation by a single matrix state and a support mapping satisfying $\rho^*$.

## Main declarations

- `OpMatrix.exists_state_pair_bound`, `OpMatrix.exists_completeContraction_inner_eq`:
  Effros–Ruan functional representation by matrix-state pairs and complete contractions
  (Effros–Ruan 2000, Lemmas 2.3.2–2.3.3).
- `OpMatrix.exists_state_re_bound`, `OpMatrix.exists_supportMapping_inner_eq`,
  `OperatorSpace.exists_isSupportMapping`: Winkler's single-state real-part bound and
  support-mapping representation theorem (Winkler 1996, Lemma 2.3.5 and Theorem 3.3.2).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology

/-! ### Section 1: Effros–Ruan Functional Representation -/

private lemma state_pair_scale_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [OperatorSpace ℂ V] {n k : ℕ} (L₁ L₂ : selfAdjoint (OpMatrix.FinOp n) →ₗ[ℝ] ℝ)
    (c r₀ P Q : ℝ) (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (u' : Matrix (Fin k) (Fin k) V) (A B : Matrix (Fin k) (Fin n) ℂ)
    (hre : (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u' B))).re = r₀)
    (hL₁ : L₁ ⟨(CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM,
      IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
        (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg A))⟩ = L₁ 1 * P)
    (hL₂ : L₂ ⟨(CStarMatrix.ofMatrix (Bᴴ * B)).toEuclideanCLM,
      IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
        (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg B))⟩ = L₂ 1 * Q)
    (hS : ∀ (A₀ B₀ : Matrix (Fin k) (Fin n) ℂ) (z₁ z₂ : selfAdjoint (OpMatrix.FinOp n)),
      z₁.1 = (F (OpMatrix.ofMatrix (Matrix.opBimodule A₀ᴴ u' B₀))).re • (1 : OpMatrix.FinOp n) -
        (CStarMatrix.ofMatrix (A₀ᴴ * A₀)).toEuclideanCLM →
      z₂.1 = (F (OpMatrix.ofMatrix (Matrix.opBimodule A₀ᴴ u' B₀))).re • (1 : OpMatrix.FinOp n) -
        (CStarMatrix.ofMatrix (B₀ᴴ * B₀)).toEuclideanCLM →
      L₁ z₁ + L₂ z₂ ≤ c)
    (s : ℝ) (hs : 0 < s) :
    r₀ * (L₁ 1 + L₂ 1) ≤ s ^ 2 * (L₁ 1 * P) + s⁻¹ ^ 2 * (L₂ 1 * Q) := by
  have htoA_sa : IsSelfAdjoint (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM :=
    IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
      (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg A))
  have htoB_sa : IsSelfAdjoint (CStarMatrix.ofMatrix (Bᴴ * B)).toEuclideanCLM :=
    IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
      (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg B))
  have hlin (t : ℝ) :
      t ^ 2 * (r₀ * (L₁ 1 + L₂ 1) - (s ^ 2 * (L₁ 1 * P) + s⁻¹ ^ 2 * (L₂ 1 * Q))) ≤ c := by
    let zA : selfAdjoint (OpMatrix.FinOp n) :=
      (r₀ * t ^ 2) • 1 - (t ^ 2 * s ^ 2) •
        ⟨(CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM, htoA_sa⟩
    let zB : selfAdjoint (OpMatrix.FinOp n) :=
      (r₀ * t ^ 2) • 1 - (t ^ 2 * s⁻¹ ^ 2) •
        ⟨(CStarMatrix.ofMatrix (Bᴴ * B)).toEuclideanCLM, htoB_sa⟩
    have hbim : Matrix.opBimodule (((t * s : ℝ) : ℂ) • A)ᴴ u' (((t * s⁻¹ : ℝ) : ℂ) • B) =
        ((t ^ 2 : ℝ) : ℂ) • Matrix.opBimodule Aᴴ u' B := by
      rw [Matrix.conjTranspose_smul, Matrix.opBimodule_smul_left,
        Matrix.opBimodule_smul_right, smul_smul, RCLike.star_def, Complex.conj_ofReal]
      have hts : ((t * s : ℝ) : ℂ) * ((t * s⁻¹ : ℝ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [hs.ne']
      rw [hts]
    have hre_t : (F (OpMatrix.ofMatrix (Matrix.opBimodule (((t * s : ℝ) : ℂ) • A)ᴴ u'
        (((t * s⁻¹ : ℝ) : ℂ) • B)))).re = t ^ 2 * r₀ := by
      rw [hbim, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    have htoA : (CStarMatrix.ofMatrix ((((t * s : ℝ) : ℂ) • A)ᴴ *
        (((t * s : ℝ) : ℂ) • A))).toEuclideanCLM =
        (t ^ 2 * s ^ 2) • (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM := by
      rw [OpMatrix.toOp_real_smul (t * s) A, mul_pow]
    have htoB : (CStarMatrix.ofMatrix ((((t * s⁻¹ : ℝ) : ℂ) • B)ᴴ *
        (((t * s⁻¹ : ℝ) : ℂ) • B))).toEuclideanCLM =
        (t ^ 2 * s⁻¹ ^ 2) • (CStarMatrix.ofMatrix (Bᴴ * B)).toEuclideanCLM := by
      rw [OpMatrix.toOp_real_smul (t * s⁻¹) B, mul_pow]
    have hle := hS (((t * s : ℝ) : ℂ) • A) (((t * s⁻¹ : ℝ) : ℂ) • B) zA zB
      (by simp only [zA, AddSubgroup.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_one,
            hre_t, htoA, mul_comm (t ^ 2) r₀])
      (by simp only [zB, AddSubgroup.coe_sub, selfAdjoint.val_smul, selfAdjoint.val_one,
            hre_t, htoB, mul_comm (t ^ 2) r₀])
    change L₁ zA + L₂ zB ≤ c at hle
    dsimp only [zA, zB] at hle
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hL₁, hL₂] at hle
    linarith
  by_contra hgt; push Not at hgt
  let d := r₀ * (L₁ 1 + L₂ 1) - (s ^ 2 * (L₁ 1 * P) + s⁻¹ ^ 2 * (L₂ 1 * Q))
  have hd_pos : 0 < d := sub_pos.mpr hgt
  have hc_nn : 0 ≤ c := by have := hlin 0; norm_num at this; exact this
  have hbad := hlin (Real.sqrt ((c + 1) / d))
  rw [Real.sq_sqrt (div_nonneg (by linarith) hd_pos.le)] at hbad
  change ((c + 1) / d) * d ≤ c at hbad
  rw [div_mul_cancel₀ _ hd_pos.ne'] at hbad; linarith

/-- **Effros–Ruan functional representation (state-pair bound, Effros–Ruan Lemma 2.3.2)**:
for any contractive linear functional `F : StrongDual ℂ (OpMatrix ℂ n n V)` with `[NeZero n]`,
there exist matrix states `p q : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ` such that for all `k`,
`u : Matrix (Fin k) (Fin k) V`, and `A B : Matrix (Fin k) (Fin n) ℂ`,
`‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤ √(p (Aᴴ * A)).re * √(q (Bᴴ * B)).re * ‖u‖_k`.
-/
theorem OpMatrix.exists_state_pair_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [OperatorSpace ℂ V] {n : ℕ} [NeZero n] (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (hF : ‖F‖ ≤ 1) :
    ∃ p q : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ,
      ((∀ M, 0 ≤ M → 0 ≤ p M) ∧ p 1 = 1) ∧
      ((∀ M, 0 ≤ M → 0 ≤ q M) ∧ q 1 = 1) ∧
      ∀ (k : ℕ) (u : Matrix (Fin k) (Fin k) V) (A B : Matrix (Fin k) (Fin n) ℂ),
        ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
          √(p (CStarMatrix.ofMatrix (Aᴴ * A))).re *
            √(q (CStarMatrix.ofMatrix (Bᴴ * B))).re *
            OperatorSpace.matrixNorm ℂ k k u := by
  classical
  by_cases hF0 : F = 0
  · let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let p : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ M i₀ i₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨p, p, ⟨fun M hM ↦ CStarMatrix.nonneg_diag_of_nonneg hM i₀,
        by change (1 : CStarMatrix (Fin n) (Fin n) ℂ) i₀ i₀ = 1; simp⟩,
      ⟨fun M hM ↦ CStarMatrix.nonneg_diag_of_nonneg hM i₀,
        by change (1 : CStarMatrix (Fin n) (Fin n) ℂ) i₀ i₀ = 1; simp⟩,
      fun k u A B ↦ ?_⟩
    rw [hF0, _root_.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (OperatorSpace.matrixNorm_nonneg _)
  · let toOp {k : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) : OpMatrix.FinOp n :=
      (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM
    have htoOp_sa {k : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) : IsSelfAdjoint (toOp A) :=
      IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
        (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg A))
    let S : Set (selfAdjoint (OpMatrix.FinOp n) × selfAdjoint (OpMatrix.FinOp n)) :=
      { z | ∃ (k : ℕ) (u : Matrix (Fin k) (Fin k) V) (A B : Matrix (Fin k) (Fin n) ℂ),
        OperatorSpace.matrixNorm ℂ k k u ≤ 1 ∧
          let r : ℝ := (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))).re
          z.1.1 = r • (1 : OpMatrix.FinOp n) - toOp A ∧
            z.2.1 = r • (1 : OpMatrix.FinOp n) - toOp B }
    have hS_conv : Convex ℝ S := by
      rintro z₁ ⟨k₁, u₁, A₁, B₁, hu₁, hz₁1, hz₁2⟩ z₂ ⟨k₂, u₂, A₂, B₂, hu₂, hz₂1, hz₂2⟩
        a b ha hb hab
      let u := Matrix.finBlockDiag u₁ u₂
      let A := OpMatrix.stackVert ((Real.sqrt a : ℂ) • A₁) ((Real.sqrt b : ℂ) • A₂)
      let B := OpMatrix.stackVert ((Real.sqrt a : ℂ) • B₁) ((Real.sqrt b : ℂ) • B₂)
      have hbim : Matrix.opBimodule Aᴴ u B =
          (a : ℂ) • Matrix.opBimodule A₁ᴴ u₁ B₁ + (b : ℂ) • Matrix.opBimodule A₂ᴴ u₂ B₂ := by
        simp only [A, B, u, OpMatrix.opBimodule_stackVert_finBlockDiag, Matrix.conjTranspose_smul,
          Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right, smul_smul, RCLike.star_def,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      have hr_eq : (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))).re =
          a * (F (OpMatrix.ofMatrix (Matrix.opBimodule A₁ᴴ u₁ B₁))).re +
            b * (F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u₂ B₂))).re := by
        simp only [hbim, OpMatrix.ofMatrix_add, OpMatrix.ofMatrix_smul, map_add, map_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      refine ⟨k₁ + k₂, u, A, B, by rw [OperatorSpace.ruan_blockDiag]; exact max_le hu₁ hu₂, ?_, ?_⟩
      · have htoA : toOp A = a • toOp A₁ + b • toOp A₂ :=
          OpMatrix.toOp_stackVert_smul ha hb A₁ A₂
        change a • z₁.1.1 + b • z₂.1.1 = _
        rw [hz₁1, hz₂1, hr_eq, htoA, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]; abel
      · have htoB : toOp B = a • toOp B₁ + b • toOp B₂ :=
          OpMatrix.toOp_stackVert_smul ha hb B₁ B₂
        change a • z₁.2.1 + b • z₂.2.1 = _
        rw [hz₁2, hz₂2, hr_eq, htoB, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]; abel
    have hdisj : Disjoint ((OpMatrix.posDefOpCone n) ×ˢ (OpMatrix.posDefOpCone n)) S := by
      rw [Set.disjoint_left]
      rintro ⟨H₁, H₂⟩ ⟨⟨ε₁, hε₁, hH₁⟩, ⟨ε₂, hε₂, hH₂⟩⟩ ⟨k, u, A, B, hu, hz1, hz2⟩
      let r : ℝ := (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))).re
      let ε := min ε₁ ε₂
      have hle₁ : ε • (1 : OpMatrix.FinOp n) ≤ r • 1 - toOp A := by
        rw [← hz1]
        exact (smul_le_smul_of_nonneg_right (min_le_left ε₁ ε₂) zero_le_one).trans hH₁
      have hle₂ : ε • (1 : OpMatrix.FinOp n) ≤ r • 1 - toOp B := by
        rw [← hz2]
        exact (smul_le_smul_of_nonneg_right (min_le_right ε₁ ε₂) zero_le_one).trans hH₂
      obtain ⟨hre_nn, hAnorm⟩ := OpMatrix.l2OpNorm_le_sqrt_sub_of_le (r := r) (ε := ε) A hle₁
      obtain ⟨_, hBnorm⟩ := OpMatrix.l2OpNorm_le_sqrt_sub_of_le (r := r) (ε := ε) B hle₂
      have hrb : r ≤ ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ := Complex.re_le_norm _
      have hFb : ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
          OperatorSpace.matrixNorm ℂ n n (Matrix.opBimodule Aᴴ u B) := by
        simpa using (F.le_opNorm (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))).trans
          (mul_le_of_le_one_left (norm_nonneg _) hF)
      have hmb := OperatorSpace.ruan_bimodule_le (𝕜 := ℂ) (E := V) Aᴴ u B
      rw [Matrix.l2OpNorm_conjTranspose] at hmb
      have hle_prod : Matrix.l2OpNorm A * OperatorSpace.matrixNorm ℂ k k u * Matrix.l2OpNorm B ≤
          √(r - ε) * 1 * √(r - ε) :=
        mul_le_mul (mul_le_mul hAnorm hu (OperatorSpace.matrixNorm_nonneg _) (Real.sqrt_nonneg _))
          hBnorm (Matrix.l2OpNorm_nonneg B) (mul_nonneg (Real.sqrt_nonneg _) zero_le_one)
      rw [mul_one, Real.mul_self_sqrt hre_nn] at hle_prod
      have hε : 0 < ε := lt_min hε₁ hε₂
      linarith [hrb.trans (hFb.trans (hmb.trans hle_prod))]
    obtain ⟨L₁, L₂, c, hK_strict, hS_le⟩ := OpMatrix.separate_posDefOpCone_pair hS_conv hdisj
    have hc_nonneg : 0 ≤ c := by
      simpa using hS_le 0 ⟨0, 0, 0, 0, by simp, by simp [toOp], by simp [toOp]⟩
    have h1_mem : (1 : selfAdjoint (OpMatrix.FinOp n)) ∈ OpMatrix.posDefOpCone n :=
      ⟨1, zero_lt_one, (one_smul ℝ (1 : OpMatrix.FinOp n)).le⟩
    have hsum_pos : 0 < L₁ 1 + L₂ 1 := hc_nonneg.trans_lt (hK_strict 1 1 h1_mem h1_mem)
    have hL₁_pos_cone : ∀ H : selfAdjoint (OpMatrix.FinOp n), 0 ≤ H.1 → 0 ≤ L₁ H := by
      intro H hH; by_contra hneg; push Not at hneg
      let ε := (-L₁ H) / (2 * (L₁ 1 + L₂ 1))
      have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (mul_pos two_pos hsum_pos)
      have h0_mem : ε • (1 : selfAdjoint (OpMatrix.FinOp n)) ∈ OpMatrix.posDefOpCone n :=
        ⟨ε, hε, le_refl _⟩
      have hk := hK_strict (H + ε • 1) (ε • 1)
        (OpMatrix.add_pos_smul_one_mem_posDefOpCone hH hε) h0_mem
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hk
      have heq : ε * (L₁ 1 + L₂ 1) = (-L₁ H) / 2 := by
        dsimp [ε]; rw [mul_comm 2, ← div_div, div_right_comm, div_mul_cancel₀ _ hsum_pos.ne']
      linarith
    have hL₂_pos_cone : ∀ H : selfAdjoint (OpMatrix.FinOp n), 0 ≤ H.1 → 0 ≤ L₂ H := by
      intro H hH; by_contra hneg; push Not at hneg
      let ε := (-L₂ H) / (2 * (L₁ 1 + L₂ 1))
      have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (mul_pos two_pos hsum_pos)
      have h0_mem : ε • (1 : selfAdjoint (OpMatrix.FinOp n)) ∈ OpMatrix.posDefOpCone n :=
        ⟨ε, hε, le_refl _⟩
      have hk := hK_strict (ε • 1) (H + ε • 1)
        h0_mem (OpMatrix.add_pos_smul_one_mem_posDefOpCone hH hε)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hk
      have heq : ε * (L₁ 1 + L₂ 1) = (-L₂ H) / 2 := by
        dsimp [ε]; rw [mul_comm 2, ← div_div, div_right_comm, div_mul_cancel₀ _ hsum_pos.ne']
      linarith
    obtain ⟨u_nz, hu_nz⟩ : ∃ u_nz : Matrix (Fin n) (Fin n) V,
        OperatorSpace.matrixNorm ℂ n n u_nz ≤ 1 ∧ 0 < (F (OpMatrix.ofMatrix u_nz)).re := by
      have hex : ∃ w : OpMatrix ℂ n n V, F w ≠ 0 := by
        by_contra h; push Not at h; exact hF0 (ContinuousLinearMap.ext h)
      obtain ⟨w, hw⟩ := hex
      let ζ : ℂ := star (F w) / ‖F w‖; let w' : OpMatrix ℂ n n V := (‖w‖⁻¹ • ζ) • w
      have hw'_norm : ‖w'‖ ≤ 1 := by
        rw [norm_smul, norm_smul, Complex.norm_div, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw),
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_one]
        exact inv_mul_le_one
      have hw'_re : 0 < (F w').re := by
        have hF_w : F w' = ((‖w‖⁻¹ * ‖F w‖ : ℝ) : ℂ) := by
          simp only [w', ζ, map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
          have hmul : star (F w) * F w = ((‖F w‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
          rw [mul_assoc, div_mul_eq_mul_div, hmul]; push_cast
          field_simp [norm_ne_zero_iff.mpr hw]
        rw [hF_w, Complex.ofReal_re]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (by rintro rfl; simp at hw)))
          (norm_pos_iff.mpr hw)
      exact ⟨OpMatrix.ofMatrix.symm w',
        by rw [← OpMatrix.norm_ofMatrix, Equiv.apply_symm_apply]; exact hw'_norm,
        by simpa using hw'_re⟩
    let s₀ := (F (OpMatrix.ofMatrix u_nz)).re
    have hto1 : toOp (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : OpMatrix.FinOp n) := by
      change (CStarMatrix.ofMatrix ((1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * 1)).toEuclideanCLM = 1
      rw [Matrix.conjTranspose_one, one_mul,
        show CStarMatrix.ofMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 from rfl,
        CStarMatrix.toEuclideanCLM_one]
    have hL₁_1_pos : 0 < L₁ 1 := by
      rcases (hL₁_pos_cone 1 zero_le_one).eq_or_lt with h0 | hpos
      · exfalso; have hL₂_1_pos : 0 < L₂ 1 := by linarith
        let t : ℝ := (c / L₂ 1 + 2) / s₀
        have hre : (F (OpMatrix.ofMatrix (Matrix.opBimodule
            ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ u_nz 1))).re = t * s₀ := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.opBimodule_smul_left,
            Matrix.opBimodule_one_one, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul,
            RCLike.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        have hzS : ((t * s₀ - t ^ 2) • (1 : selfAdjoint (OpMatrix.FinOp n)),
            (t * s₀ - 1) • (1 : selfAdjoint (OpMatrix.FinOp n))) ∈ S := by
          refine ⟨n, u_nz, (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ), 1, hu_nz.1, ?_, ?_⟩
          · have hto_t : toOp ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
                t ^ 2 • (1 : OpMatrix.FinOp n) := by
              rw [show toOp ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
                t ^ 2 • toOp 1 from OpMatrix.toOp_real_smul t 1, hto1]
            change (t * s₀ - t ^ 2) • (1 : OpMatrix.FinOp n) = _
            rw [hre, hto_t, sub_smul]
          · change (t * s₀ - 1) • (1 : OpMatrix.FinOp n) = _
            rw [hre, hto1, sub_smul, one_smul]
        have hle := hS_le _ hzS
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h0, mul_zero, zero_add] at hle
        have hts : t * s₀ = c / L₂ 1 + 2 := by dsimp [t]; exact div_mul_cancel₀ _ hu_nz.2.ne'
        have hprod : (t * s₀ - 1) * L₂ 1 = c + L₂ 1 := by
          rw [hts, show (c / L₂ 1 + 2 - 1) * L₂ 1 = (c / L₂ 1) * L₂ 1 + L₂ 1 by ring,
            div_mul_cancel₀ _ hL₂_1_pos.ne']
        linarith
      · exact hpos
    have hL₂_1_pos : 0 < L₂ 1 := by
      rcases (hL₂_pos_cone 1 zero_le_one).eq_or_lt with h0 | hpos
      · exfalso; let t : ℝ := (c / L₁ 1 + 2) / s₀
        have hre : (F (OpMatrix.ofMatrix (Matrix.opBimodule (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ
            u_nz ((t : ℂ) • 1)))).re = t * s₀ := by
          rw [Matrix.conjTranspose_one, Matrix.opBimodule_smul_right,
            Matrix.opBimodule_one_one, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hzS : ((t * s₀ - 1) • (1 : selfAdjoint (OpMatrix.FinOp n)),
            (t * s₀ - t ^ 2) • (1 : selfAdjoint (OpMatrix.FinOp n))) ∈ S := by
          refine ⟨n, u_nz, 1, (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ), hu_nz.1, ?_, ?_⟩
          · change (t * s₀ - 1) • (1 : OpMatrix.FinOp n) = _
            rw [hre, hto1, sub_smul, one_smul]
          · have hto_t : toOp ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
                t ^ 2 • (1 : OpMatrix.FinOp n) := by
              rw [show toOp ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
                t ^ 2 • toOp 1 from OpMatrix.toOp_real_smul t 1, hto1]
            change (t * s₀ - t ^ 2) • (1 : OpMatrix.FinOp n) = _
            rw [hre, hto_t, sub_smul]
        have hle := hS_le _ hzS
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← h0, mul_zero, add_zero] at hle
        have hts : t * s₀ = c / L₁ 1 + 2 := by dsimp [t]; exact div_mul_cancel₀ _ hu_nz.2.ne'
        have hprod : (t * s₀ - 1) * L₁ 1 = c + L₁ 1 := by
          rw [hts, show (c / L₁ 1 + 2 - 1) * L₁ 1 = (c / L₁ 1) * L₁ 1 + L₁ 1 by ring,
            div_mul_cancel₀ _ hL₁_1_pos.ne']
        linarith
      · exact hpos
    let p := OpMatrix.pullbackCStarState L₁; let q := OpMatrix.pullbackCStarState L₂
    refine ⟨p, q, OpMatrix.pullbackCStarState_isState L₁ hL₁_pos_cone hL₁_1_pos,
      OpMatrix.pullbackCStarState_isState L₂ hL₂_pos_cone hL₂_1_pos, fun k u A B ↦ ?_⟩
    by_cases hu0 : OperatorSpace.matrixNorm ℂ k k u = 0
    · rw [OpMatrix.norm_dual_bimodule_eq_zero_of_matrixNorm_zero F A B hu0, hu0, mul_zero]
    · have hu_pos : 0 < OperatorSpace.matrixNorm ℂ k k u :=
        lt_of_le_of_ne (OperatorSpace.matrixNorm_nonneg _) (Ne.symm hu0)
      let Fval := F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))
      by_cases hFz : Fval = 0
      · rw [show F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B)) = 0 from hFz, norm_zero]
        positivity
      · let ζ : ℂ := star Fval / ‖Fval‖
        let u' : Matrix (Fin k) (Fin k) V := ((OperatorSpace.matrixNorm ℂ k k u)⁻¹ • ζ) • u
        have hu'_norm : OperatorSpace.matrixNorm ℂ k k u' ≤ 1 := by
          rw [OperatorSpace.matrixNorm_smul, norm_smul, Complex.norm_div, norm_star,
            Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hFz), Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hu_pos.le), mul_one, inv_mul_cancel₀ hu_pos.ne']
        have hre_u' : (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u' B))).re =
            ‖Fval‖ / OperatorSpace.matrixNorm ℂ k k u := by
          have hu'_eq : F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u' B)) =
              ((‖Fval‖ / OperatorSpace.matrixNorm ℂ k k u : ℝ) : ℂ) := by
            rw [Matrix.opBimodule_smul_mid, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul,
              Complex.real_smul, Complex.ofReal_inv]
            change ((OperatorSpace.matrixNorm ℂ k k u : ℂ)⁻¹ * (star Fval / ‖Fval‖)) * Fval = _
            have hmul : star Fval * Fval = ((‖Fval‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
            rw [mul_assoc, div_mul_eq_mul_div, hmul]; push_cast
            field_simp [norm_ne_zero_iff.mpr hFz, hu_pos.ne']
          rw [hu'_eq, Complex.ofReal_re]
        let P := (p (CStarMatrix.ofMatrix (Aᴴ * A))).re
        let Q := (q (CStarMatrix.ofMatrix (Bᴴ * B))).re
        have hP_nn : 0 ≤ P := (Complex.nonneg_iff.mp
          ((OpMatrix.pullbackCStarState_isState L₁ hL₁_pos_cone hL₁_1_pos).1 _
            (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg A))).1
        have hQ_nn : 0 ≤ Q := (Complex.nonneg_iff.mp
          ((OpMatrix.pullbackCStarState_isState L₂ hL₂_pos_cone hL₂_1_pos).1 _
            (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg B))).1
        have hL₁_P := OpMatrix.pullbackCStarState_re_eq L₁ hL₁_1_pos (htoOp_sa A)
        have hL₂_Q := OpMatrix.pullbackCStarState_re_eq L₂ hL₂_1_pos (htoOp_sa B)
        have hscale_bound : ∀ s : ℝ, 0 < s →
            (‖Fval‖ / OperatorSpace.matrixNorm ℂ k k u) * (L₁ 1 + L₂ 1) ≤
              s ^ 2 * (L₁ 1 * P) + s⁻¹ ^ 2 * (L₂ 1 * Q) :=
          fun s hs ↦ state_pair_scale_bound L₁ L₂ c
            (‖Fval‖ / OperatorSpace.matrixNorm ℂ k k u) P Q F u' A B hre_u' hL₁_P hL₂_Q
            (fun A₀ B₀ z₁ z₂ hz₁ hz₂ ↦ hS_le (z₁, z₂) ⟨k, u', A₀, B₀, hu'_norm, hz₁, hz₂⟩) s hs
        exact (div_le_iff₀ hu_pos).mp
          (OpMatrix.sq_am_gm_bound_of_quad_sum hP_nn hQ_nn hL₁_1_pos hL₂_1_pos hscale_bound)

/-- **Effros–Ruan functional representation (complete contraction inner product,
Effros–Ruan Lemma 2.3.3)**: any contractive linear functional `F : StrongDual ℂ (OpMatrix ℂ n n V)`
with `[NeZero n]` has the form `F (OpMatrix.ofMatrix u) = ⟪ξ, (block (u.map φ)).toEuclideanCLM η⟫_ℂ`
for a complete contraction `φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` and unit vectors
`ξ η : EuclideanSpace ℂ (Fin n × Fin n)`. -/
theorem OpMatrix.exists_completeContraction_inner_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ} [NeZero n]
    (F : StrongDual ℂ (OpMatrix ℂ n n V)) (hF : ‖F‖ ≤ 1) :
    ∃ (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
      (η ξ : EuclideanSpace ℂ (Fin n × Fin n)),
      φ.IsCompleteContraction ℂ ∧ ‖η‖ = 1 ∧ ‖ξ‖ = 1 ∧
      ∀ u : Matrix (Fin n) (Fin n) V,
        F (OpMatrix.ofMatrix u) =
          ⟪ξ, (CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM η⟫_ℂ := by
  obtain ⟨p, q, ⟨hp_pos, hp1⟩, ⟨hq_pos, hq1⟩, hbound⟩ := OpMatrix.exists_state_pair_bound F hF
  obtain ⟨ξ, hξ, hξ_norm⟩ := CStarMatrix.exists_unit_vector_of_state p hp_pos hp1
  obtain ⟨η, hη, hη_norm⟩ := CStarMatrix.exists_unit_vector_of_state q hq_pos hq1
  have hcb_bound : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (u : Matrix (Fin n) (Fin n) V),
      ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
        1 * ‖OpMatrix.kronLeftCLM A ξ‖ * ‖OpMatrix.kronLeftCLM B η‖ *
          OperatorSpace.matrixNorm ℂ n n u := by
    intro A B u
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (OpMatrix.kronLeftCLM A ξ)),
      ← Real.sqrt_sq (norm_nonneg (OpMatrix.kronLeftCLM B η)), hξ_norm n A, hη_norm n B]
    exact hbound n u A B
  obtain ⟨φ, hφ_proj, hφ_bim, hφ_base⟩ :=
    OpMatrix.exists_bimodule_inner_eq_of_bound F ξ η zero_le_one hcb_bound
  have hsq_contr : ∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V),
      OperatorSpace.matrixNorm ℂ k k (w.map φ) ≤ OperatorSpace.matrixNorm ℂ k k w := by
    intro k w
    rw [CStarAlgebra.matrixNorm_apply,
      ← StarAlgEquiv.norm_map CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (w.map φ)),
      ← CStarMatrix.norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (OperatorSpace.matrixNorm_nonneg _) fun v₂ ↦ ?_
    let T :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM
    by_cases hTv₂ : T v₂ = 0
    · rw [hTv₂, norm_zero]; exact mul_nonneg (OperatorSpace.matrixNorm_nonneg _) (norm_nonneg _)
    let U₁ := Submodule.span ℂ (Set.range fun j : Fin n ↦ OpMatrix.rowSlice ξ j)
    let U₂ := Submodule.span ℂ (Set.range fun j : Fin n ↦ OpMatrix.rowSlice η j)
    let v₁ : EuclideanSpace ℂ (Fin k × Fin n) := ((‖T v₂‖⁻¹ : ℝ) : ℂ) • (T v₂)
    have hv₁_norm : ‖v₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTv₂)]
    have hT_eq : ‖T v₂‖ = ‖⟪v₁, T v₂⟫_ℂ‖ := by
      have hself : ⟪T v₂, T v₂⟫_ℂ = ((‖T v₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [inner_smul_left, Complex.conj_ofReal, hself,
        Complex.norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.norm_of_nonneg (sq_nonneg _)]
      field_simp [norm_ne_zero_iff.mpr hTv₂]
    have hinner_eq : ⟪v₁, T v₂⟫_ℂ =
        ⟪OpMatrix.idKron U₁.starProjection v₁, T (OpMatrix.idKron U₂.starProjection v₂)⟫_ℂ :=
      OpMatrix.inner_idKron_block_idKron w φ U₁ U₂ hφ_proj v₁ v₂
    obtain ⟨A, hA⟩ := OpMatrix.exists_kronLeftCLM_of_starProj ξ v₁
    obtain ⟨B, hB⟩ := OpMatrix.exists_kronLeftCLM_of_starProj η v₂
    have hnorm_A : ‖OpMatrix.kronLeftCLM A ξ‖ ≤ 1 := by
      rw [← hA]
      exact (((OpMatrix.idKron (k := k) U₁.starProjection).le_opNorm v₁).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (OpMatrix.opNorm_idKron_le U₁.starProjection_norm_le))).trans hv₁_norm.le
    have hnorm_B : ‖OpMatrix.kronLeftCLM B η‖ ≤ ‖v₂‖ := by
      rw [← hB]
      exact ((OpMatrix.idKron (k := k) U₂.starProjection).le_opNorm v₂).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (OpMatrix.opNorm_idKron_le U₂.starProjection_norm_le))
    rw [hT_eq, hinner_eq, hA, hB, hφ_bim]
    have hval := hbound k w A B
    rw [← hξ_norm k A, Real.sqrt_sq (norm_nonneg _),
      ← hη_norm k B, Real.sqrt_sq (norm_nonneg _)] at hval
    calc ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ w B))‖
        ≤ ‖OpMatrix.kronLeftCLM A ξ‖ * ‖OpMatrix.kronLeftCLM B η‖ *
            OperatorSpace.matrixNorm ℂ k k w := hval
      _ ≤ 1 * ‖v₂‖ * OperatorSpace.matrixNorm ℂ k k w :=
          mul_le_mul (mul_le_mul hnorm_A hnorm_B (norm_nonneg _) zero_le_one) (le_refl _)
            (OperatorSpace.matrixNorm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = OperatorSpace.matrixNorm ℂ k k w * ‖v₂‖ := by ring
  refine ⟨φ, η, ξ, ?_, hη, hξ, hφ_base⟩
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro k l x; let d := max k l
  have hpad : OperatorSpace.matrixNorm ℂ k l (x.map φ) =
      OperatorSpace.matrixNorm ℂ d d (OperatorSpace.padMatrix (le_max_left k l) (le_max_right k l)
        (x.map φ)) :=
    (OperatorSpace.matrixNorm_padMatrix (le_max_left k l) (le_max_right k l) _).symm
  rw [hpad, ← OperatorSpace.map_padMatrix]
  exact (hsq_contr d _).trans_eq (OperatorSpace.matrixNorm_padMatrix (le_max_left k l)
    (le_max_right k l) x)

/-! ### Section 2: Winkler Support-Mapping Representation -/

/-- **Winkler single-state real-part bound (Winkler 1996, Lemma 2.3.5)**:
for any contractive linear functional `F : StrongDual ℂ (OpMatrix ℂ n n V)` with `[NeZero n]`,
there exists a matrix state `p : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ` such that for all `k`,
`u : Matrix (Fin k) (Fin k) V`, and `A : Matrix (Fin k) (Fin n) ℂ`,
`(F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re ≤ (p (Aᴴ * A)).re * ‖u‖_k`. -/
theorem OpMatrix.exists_state_re_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [OperatorSpace ℂ V] {n : ℕ} [NeZero n] (F : StrongDual ℂ (OpMatrix ℂ n n V))
    (hF : ‖F‖ ≤ 1) :
    ∃ p : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ,
      ((∀ M, 0 ≤ M → 0 ≤ p M) ∧ p 1 = 1) ∧
      ∀ (k : ℕ) (u : Matrix (Fin k) (Fin k) V) (A : Matrix (Fin k) (Fin n) ℂ),
        (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re ≤
          (p (CStarMatrix.ofMatrix (Aᴴ * A))).re * OperatorSpace.matrixNorm ℂ k k u := by
  classical
  let toOp {k : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) : OpMatrix.FinOp n :=
    (CStarMatrix.ofMatrix (Aᴴ * A)).toEuclideanCLM
  have htoOp_sa {k : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) : IsSelfAdjoint (toOp A) :=
    IsSelfAdjoint.of_nonneg ((CStarMatrix.toEuclideanCLM_nonneg_iff _).mpr
      (OpMatrix.ofMatrix_conjTranspose_mul_self_nonneg A))
  let S : Set (selfAdjoint (OpMatrix.FinOp n)) :=
    { z | ∃ (k : ℕ) (u : Matrix (Fin k) (Fin k) V) (A : Matrix (Fin k) (Fin n) ℂ),
      OperatorSpace.matrixNorm ℂ k k u ≤ 1 ∧
        z.1 = (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re •
          (1 : OpMatrix.FinOp n) - toOp A }
  have hS_conv : Convex ℝ S := by
    rintro z₁ ⟨k₁, u₁, A₁, hu₁, hz₁⟩ z₂ ⟨k₂, u₂, A₂, hu₂, hz₂⟩ a b ha hb hab
    let u := Matrix.finBlockDiag u₁ u₂
    let A := OpMatrix.stackVert ((Real.sqrt a : ℂ) • A₁) ((Real.sqrt b : ℂ) • A₂)
    have hbim : Matrix.opBimodule Aᴴ u A =
        (a : ℂ) • Matrix.opBimodule A₁ᴴ u₁ A₁ + (b : ℂ) • Matrix.opBimodule A₂ᴴ u₂ A₂ := by
      simp only [A, u, OpMatrix.opBimodule_stackVert_finBlockDiag, Matrix.conjTranspose_smul,
        Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right, smul_smul, RCLike.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    have hr_eq : (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re =
        a * (F (OpMatrix.ofMatrix (Matrix.opBimodule A₁ᴴ u₁ A₁))).re +
          b * (F (OpMatrix.ofMatrix (Matrix.opBimodule A₂ᴴ u₂ A₂))).re := by
      simp only [hbim, OpMatrix.ofMatrix_add, OpMatrix.ofMatrix_smul, map_add, map_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    refine ⟨k₁ + k₂, u, A, by rw [OperatorSpace.ruan_blockDiag]; exact max_le hu₁ hu₂, ?_⟩
    have hto : toOp A = a • toOp A₁ + b • toOp A₂ :=
      OpMatrix.toOp_stackVert_smul ha hb A₁ A₂
    change a • z₁.1 + b • z₂.1 = _
    rw [hz₁, hz₂, hr_eq, hto, smul_sub, smul_sub, smul_smul, smul_smul, add_smul]; abel
  have hdisj : Disjoint (OpMatrix.posDefOpCone n) S := by
    rw [Set.disjoint_left]; rintro H ⟨ε, hε, hH⟩ ⟨k, u, A, hu, hz⟩
    let r : ℝ := (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re
    obtain ⟨hre_nn, hAnorm⟩ := OpMatrix.l2OpNorm_le_sqrt_sub_of_le A (hz ▸ hH)
    have hrb : r ≤ ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))‖ := Complex.re_le_norm _
    have hFb : ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))‖ ≤
        OperatorSpace.matrixNorm ℂ n n (Matrix.opBimodule Aᴴ u A) := by
      simpa using (F.le_opNorm (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).trans
        (mul_le_of_le_one_left (norm_nonneg _) hF)
    have hmb := OperatorSpace.ruan_bimodule_le (𝕜 := ℂ) (E := V) Aᴴ u A
    rw [Matrix.l2OpNorm_conjTranspose] at hmb
    have hle_prod : Matrix.l2OpNorm A * OperatorSpace.matrixNorm ℂ k k u * Matrix.l2OpNorm A ≤
        √(r - ε) * 1 * √(r - ε) :=
      mul_le_mul (mul_le_mul hAnorm hu (OperatorSpace.matrixNorm_nonneg _) (Real.sqrt_nonneg _))
        hAnorm (Matrix.l2OpNorm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) zero_le_one)
    rw [mul_one, Real.mul_self_sqrt hre_nn] at hle_prod
    linarith [hrb.trans (hFb.trans (hmb.trans hle_prod))]
  obtain ⟨L₁, c, hK_strict, hS_le⟩ := OpMatrix.separate_posDefOpCone hS_conv hdisj
  have hc_nonneg : 0 ≤ c := by simpa using hS_le 0 ⟨0, 0, 0, by simp, by simp [toOp]⟩
  have hL₁_1_pos : 0 < L₁ 1 :=
    hc_nonneg.trans_lt (hK_strict 1 ⟨1, zero_lt_one, (one_smul ℝ (1 : OpMatrix.FinOp n)).le⟩)
  have hL₁_pos_cone : ∀ H : selfAdjoint (OpMatrix.FinOp n), 0 ≤ H.1 → 0 ≤ L₁ H := by
    intro H hH; by_contra hneg; push Not at hneg
    let ε := (-L₁ H) / (2 * L₁ 1)
    have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (mul_pos two_pos hL₁_1_pos)
    have hk := hK_strict (H + ε • 1) (OpMatrix.add_pos_smul_one_mem_posDefOpCone hH hε)
    simp only [map_add, map_smul, smul_eq_mul] at hk
    have heq : ε * L₁ 1 = (-L₁ H) / 2 := by dsimp [ε]; field_simp [hL₁_1_pos.ne']
    linarith
  let p := OpMatrix.pullbackCStarState L₁
  refine ⟨p, OpMatrix.pullbackCStarState_isState L₁ hL₁_pos_cone hL₁_1_pos, fun k u A ↦ ?_⟩
  by_cases hu0 : OperatorSpace.matrixNorm ℂ k k u = 0
  · have hre0 : (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re = 0 := by
      have hle := Complex.abs_re_le_norm (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A)))
      rw [OpMatrix.norm_dual_bimodule_eq_zero_of_matrixNorm_zero F A A hu0] at hle
      exact abs_nonpos_iff.mp hle
    rw [hre0, hu0, mul_zero]
  · have hu_pos : 0 < OperatorSpace.matrixNorm ℂ k k u :=
      lt_of_le_of_ne (OperatorSpace.matrixNorm_nonneg _) (Ne.symm hu0)
    let u' : Matrix (Fin k) (Fin k) V := (((OperatorSpace.matrixNorm ℂ k k u)⁻¹ : ℝ) : ℂ) • u
    have hu'_norm : OperatorSpace.matrixNorm ℂ k k u' ≤ 1 := by
      rw [OperatorSpace.matrixNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let r' : ℝ := (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u' A))).re
    have hS_t (t : ℝ) :
        (⟨(r' * t ^ 2) • (1 : OpMatrix.FinOp n) - toOp ((t : ℂ) • A),
          (OpMatrix.isSelfAdjoint_real_smul_one _).sub (htoOp_sa _)⟩ :
          selfAdjoint (OpMatrix.FinOp n)) ∈ S := by
      refine ⟨k, u', (t : ℂ) • A, hu'_norm, ?_⟩
      have hbim : Matrix.opBimodule ((t : ℂ) • A)ᴴ u' ((t : ℂ) • A) =
          ((t ^ 2 : ℝ) : ℂ) • Matrix.opBimodule Aᴴ u' A := by
        rw [Matrix.conjTranspose_smul, Matrix.opBimodule_smul_left, Matrix.opBimodule_smul_right,
          smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
      rw [hbim, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm (t ^ 2)]
    have hL₁_P := OpMatrix.pullbackCStarState_re_eq L₁ hL₁_1_pos (htoOp_sa A)
    have hle0 : r' ≤ (p (CStarMatrix.ofMatrix (Aᴴ * A))).re := by
      by_contra hgt; push Not at hgt
      let d := L₁ 1 * (r' - (p (CStarMatrix.ofMatrix (Aᴴ * A))).re)
      have hd_pos : 0 < d := mul_pos hL₁_1_pos (sub_pos.mpr hgt)
      have hle := hS_le _ (hS_t (Real.sqrt ((c + 1) / d)))
      have hfst : (⟨(r' * (Real.sqrt ((c + 1) / d)) ^ 2) • (1 : OpMatrix.FinOp n) -
          toOp ((Real.sqrt ((c + 1) / d) : ℂ) • A),
          (OpMatrix.isSelfAdjoint_real_smul_one _).sub (htoOp_sa _)⟩ :
          selfAdjoint (OpMatrix.FinOp n)) =
          (r' * (Real.sqrt ((c + 1) / d)) ^ 2) • 1 -
            (Real.sqrt ((c + 1) / d)) ^ 2 • ⟨toOp A, htoOp_sa A⟩ := by
        have hto : toOp ((Real.sqrt ((c + 1) / d) : ℂ) • A) =
            (Real.sqrt ((c + 1) / d)) ^ 2 • toOp A := OpMatrix.toOp_real_smul _ A
        apply Subtype.ext
        change (r' * (Real.sqrt ((c + 1) / d)) ^ 2) • (1 : OpMatrix.FinOp n) -
            toOp ((Real.sqrt ((c + 1) / d) : ℂ) • A) =
          (r' * (Real.sqrt ((c + 1) / d)) ^ 2) • (1 : OpMatrix.FinOp n) -
            (Real.sqrt ((c + 1) / d)) ^ 2 • toOp A
        rw [hto]
      have hL₁_P' : L₁ ⟨toOp A, htoOp_sa A⟩ =
          L₁ 1 * (p (CStarMatrix.ofMatrix (Aᴴ * A))).re := hL₁_P
      rw [hfst, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL₁_P'] at hle
      have heq : (r' * (Real.sqrt ((c + 1) / d)) ^ 2) * L₁ 1 -
          (Real.sqrt ((c + 1) / d)) ^ 2 * (L₁ 1 * (p (CStarMatrix.ofMatrix (Aᴴ * A))).re) =
          (Real.sqrt ((c + 1) / d)) ^ 2 * d := by simp [d]; ring
      rw [heq, Real.sq_sqrt (div_nonneg (by linarith) hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne'] at hle
      linarith
    have hr'_eq : r' = (F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u A))).re /
        OperatorSpace.matrixNorm ℂ k k u := by
      simp only [r', u', Matrix.opBimodule_smul_mid, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
    rw [hr'_eq] at hle0
    exact (div_le_iff₀ hu_pos).mp hle0

/-- **Winkler support-mapping inner-product representation (Winkler 1996)**:
any contractive linear functional `F : StrongDual ℂ (OpMatrix ℂ n n V)` with `[NeZero n]` has the
form `F (OpMatrix.ofMatrix u) = ⟪η, (block (u.map φ)).toEuclideanCLM η⟫_ℂ` for a unit vector `η`
and a map `φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` satisfying `rhoStar (block (w.map φ)) ≤ ‖w‖_k`
for all `k`. -/
theorem OpMatrix.exists_supportMapping_inner_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ} [NeZero n]
    (F : StrongDual ℂ (OpMatrix ℂ n n V)) (hF : ‖F‖ ≤ 1) :
    ∃ (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
      (η : EuclideanSpace ℂ (Fin n × Fin n)),
      (∀ (k : ℕ) (w : Matrix (Fin k) (Fin k) V),
        CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (w.map φ))) ≤ OperatorSpace.matrixNorm ℂ k k w) ∧
      ‖η‖ = 1 ∧
      ∀ u : Matrix (Fin n) (Fin n) V,
        F (OpMatrix.ofMatrix u) =
          ⟪η, (CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM η⟫_ℂ := by
  obtain ⟨p, ⟨hp_pos, hp1⟩, hbound⟩ := OpMatrix.exists_state_re_bound F hF
  obtain ⟨η, hη, hη_norm⟩ := CStarMatrix.exists_unit_vector_of_state p hp_pos hp1
  have h2_bound : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (u : Matrix (Fin n) (Fin n) V),
      ‖F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))‖ ≤
        2 * ‖OpMatrix.kronLeftCLM A η‖ * ‖OpMatrix.kronLeftCLM B η‖ *
          OperatorSpace.matrixNorm ℂ n n u := by
    intro A B u
    by_cases hu0 : OperatorSpace.matrixNorm ℂ n n u = 0
    · rw [OpMatrix.norm_dual_bimodule_eq_zero_of_matrixNorm_zero F A B hu0, hu0, mul_zero]
    · have hu_pos : 0 < OperatorSpace.matrixNorm ℂ n n u :=
        lt_of_le_of_ne (OperatorSpace.matrixNorm_nonneg _) (Ne.symm hu0)
      let Fval := F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B))
      by_cases hFz : Fval = 0
      · rw [show F (OpMatrix.ofMatrix (Matrix.opBimodule Aᴴ u B)) = 0 from hFz, norm_zero]
        positivity
      · let ζ : ℂ := star Fval / ‖Fval‖
        have hζ : ‖ζ‖ = 1 := by
          rw [Complex.norm_div, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hFz)]
        let L := OpMatrix.stackVert (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)
        let R := OpMatrix.stackVert (0 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)
        have hL_norm : Matrix.l2OpNorm L ≤ 1 :=
          Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (by
            dsimp only [L]; rw [OpMatrix.stackVert_conjTranspose_mul_self]; simp)
        have hR_norm : Matrix.l2OpNorm Rᴴ ≤ 1 := by
          rw [Matrix.l2OpNorm_conjTranspose]
          exact Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (by
            dsimp only [R]; rw [OpMatrix.stackVert_conjTranspose_mul_self]; simp)
        let W : Matrix (Fin (n + n)) (Fin (n + n)) V := Matrix.opBimodule L (ζ • u) Rᴴ
        have hW_norm : OperatorSpace.matrixNorm ℂ (n + n) (n + n) W ≤
            OperatorSpace.matrixNorm ℂ n n u := by
          have hm := OperatorSpace.ruan_bimodule_le (𝕜 := ℂ) (E := V) L (ζ • u) Rᴴ
          rw [OperatorSpace.matrixNorm_smul, hζ, one_mul] at hm
          exact hm.trans (by
            calc Matrix.l2OpNorm L * OperatorSpace.matrixNorm ℂ n n u * Matrix.l2OpNorm Rᴴ
                ≤ 1 * OperatorSpace.matrixNorm ℂ n n u * 1 :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_right hL_norm (OperatorSpace.matrixNorm_nonneg _))
                    hR_norm (Matrix.l2OpNorm_nonneg _)
                    (mul_nonneg zero_le_one (OperatorSpace.matrixNorm_nonneg _))
              _ = OperatorSpace.matrixNorm ℂ n n u := by ring)
        have hsum_bound (s : ℝ) (hs : 0 < s) :
            (‖Fval‖ / OperatorSpace.matrixNorm ℂ n n u / 2) * (1 + 1) ≤
              s ^ 2 * (1 * ‖OpMatrix.kronLeftCLM A η‖ ^ 2) +
                s⁻¹ ^ 2 * (1 * ‖OpMatrix.kronLeftCLM B η‖ ^ 2) := by
          let X := OpMatrix.stackVert ((s : ℂ) • A) ((s⁻¹ : ℂ) • B)
          have hLX : Lᴴ * X = (s : ℂ) • A := by
            ext i j; simp [L, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_add, Fin.addCases, Matrix.one_apply]
          have hRX : Rᴴ * X = (s⁻¹ : ℂ) • B := by
            ext i j; simp [R, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_add, Fin.addCases, Matrix.one_apply]
          have hbim_W : Matrix.opBimodule Xᴴ W X = Matrix.opBimodule Aᴴ (ζ • u) B := by
            have h1 := Matrix.opBimodule_opBimodule Xᴴ L (ζ • u) Rᴴ X
            have hXL : Xᴴ * L = ((s : ℂ) • A)ᴴ := by
              rw [← hLX, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            change Matrix.opBimodule Xᴴ (Matrix.opBimodule L (ζ • u) Rᴴ) X = _
            rw [h1, hXL, hRX, Matrix.conjTranspose_smul, Matrix.opBimodule_smul_left,
              Matrix.opBimodule_smul_right, smul_smul, RCLike.star_def, Complex.conj_ofReal]
            have hss : (s : ℂ) * (s⁻¹ : ℂ) = 1 := by
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
                Complex.ofReal_one]
            rw [hss, one_smul]
          have hF_re : (F (OpMatrix.ofMatrix (Matrix.opBimodule Xᴴ W X))).re = ‖Fval‖ := by
            rw [hbim_W, Matrix.opBimodule_smul_mid, OpMatrix.ofMatrix_smul, map_smul, smul_eq_mul]
            change ((star Fval / ‖Fval‖) * Fval).re = ‖Fval‖
            have hmul : star Fval * Fval = ((‖Fval‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
            have hdiv : ((‖Fval‖ ^ 2 : ℝ) : ℂ) / (‖Fval‖ : ℂ) = ((‖Fval‖ : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow]; field_simp [norm_ne_zero_iff.mpr hFz]
            rw [div_mul_eq_mul_div, hmul, hdiv, Complex.ofReal_re]
          have hb := hbound (n + n) W X; rw [hF_re] at hb
          have hpX : (p (CStarMatrix.ofMatrix (Xᴴ * X))).re =
              s ^ 2 * ‖OpMatrix.kronLeftCLM A η‖ ^ 2 +
                s⁻¹ ^ 2 * ‖OpMatrix.kronLeftCLM B η‖ ^ 2 := by
            have hXX : CStarMatrix.ofMatrix (Xᴴ * X) =
                s ^ 2 • CStarMatrix.ofMatrix (Aᴴ * A) +
                  s⁻¹ ^ 2 • CStarMatrix.ofMatrix (Bᴴ * B) := by
              have hmat : Xᴴ * X = ((s ^ 2 : ℝ) : ℂ) • (Aᴴ * A) +
                  ((s⁻¹ ^ 2 : ℝ) : ℂ) • (Bᴴ * B) := by
                simp only [X, OpMatrix.stackVert_conjTranspose_mul_self, Matrix.conjTranspose_smul,
                  Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_inv,
                  RCLike.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow]
              rw [hmat]; ext i j; simp [Complex.real_smul]
            rw [hXX, map_add,
              show (s ^ 2 • CStarMatrix.ofMatrix (Aᴴ * A)) =
                  ((s ^ 2 : ℝ) : ℂ) • CStarMatrix.ofMatrix (Aᴴ * A) by
                ext i j; simp [Complex.real_smul],
              show (s⁻¹ ^ 2 • CStarMatrix.ofMatrix (Bᴴ * B)) =
                  ((s⁻¹ ^ 2 : ℝ) : ℂ) • CStarMatrix.ofMatrix (Bᴴ * B) by
                ext i j; simp [Complex.real_smul]]
            simp only [map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, ← hη_norm n A, ← hη_norm n B]
          rw [hpX] at hb
          have hb2 := hb.trans (mul_le_mul_of_nonneg_left hW_norm (by positivity))
          rw [show (‖Fval‖ / OperatorSpace.matrixNorm ℂ n n u / 2) * (1 + 1) =
              ‖Fval‖ / OperatorSpace.matrixNorm ℂ n n u by ring, one_mul, one_mul]
          exact (div_le_iff₀ hu_pos).mpr hb2
        have ham := OpMatrix.sq_am_gm_bound_of_quad_sum (sq_nonneg _) (sq_nonneg _)
          zero_lt_one zero_lt_one hsum_bound
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at ham
        have h1 : ‖Fval‖ / OperatorSpace.matrixNorm ℂ n n u ≤
            2 * ‖OpMatrix.kronLeftCLM A η‖ * ‖OpMatrix.kronLeftCLM B η‖ := by linarith
        exact (div_le_iff₀ hu_pos).mp h1
  obtain ⟨φ, hφ_proj, hφ_bim, hφ_base⟩ :=
    OpMatrix.exists_bimodule_inner_eq_of_bound F η η zero_le_two h2_bound
  refine ⟨φ, η, ?_, hη, hφ_base⟩
  intro k w
  refine CStarMatrix.rhoStar_le_of_forall_re_inner_le (OperatorSpace.matrixNorm_nonneg _)
    fun v hv ↦ ?_
  let U := Submodule.span ℂ (Set.range fun j : Fin n ↦ OpMatrix.rowSlice η j)
  let T := (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (w.map φ))).toEuclideanCLM
  have hinner_eq : ⟪v, T v⟫_ℂ =
      ⟪OpMatrix.idKron U.starProjection v, T (OpMatrix.idKron U.starProjection v)⟫_ℂ :=
    OpMatrix.inner_idKron_block_idKron w φ U U hφ_proj v v
  obtain ⟨A, hA⟩ := OpMatrix.exists_kronLeftCLM_of_starProj η v
  have hnorm_A : ‖OpMatrix.kronLeftCLM A η‖ ≤ 1 := by
    rw [← hA]
    exact (((OpMatrix.idKron (k := k) U.starProjection).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (OpMatrix.opNorm_idKron_le U.starProjection_norm_le))).trans hv.le
  rw [hinner_eq, hA, hφ_bim]
  have hb := hbound k w A; rw [← hη_norm k A] at hb
  exact hb.trans (mul_le_of_le_one_left (OperatorSpace.matrixNorm_nonneg _)
    (by nlinarith [norm_nonneg (OpMatrix.kronLeftCLM A η)]))

/-- **Winkler's support-mapping representation theorem (Winkler 1996, Theorem 3.3.2)**:
for every complex operator space `V`, `[NeZero n]`, and `v : Matrix (Fin n) (Fin n) V`, there
exist a support mapping `φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` for `v` and a unit vector
`η : EuclideanSpace ℂ (Fin n × Fin n)` witnessing `⟪η, φ_n(v) η⟫_ℂ = ‖v‖_n`. -/
theorem OperatorSpace.exists_isSupportMapping {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [OperatorSpace ℂ V] {n : ℕ} [NeZero n] (v : Matrix (Fin n) (Fin n) V) :
    ∃ (φ : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)
      (η : EuclideanSpace ℂ (Fin n × Fin n)),
      OperatorSpace.IsSupportMapping n v φ ∧ ‖η‖ = 1 ∧
      ∀ u : Matrix (Fin n) (Fin n) V,
        (⟪η, (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (u.map φ))).toEuclideanCLM η⟫_ℂ).re ≤
          OperatorSpace.matrixNorm ℂ n n u ∧
        ⟪η, (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.ofMatrix (v.map φ))).toEuclideanCLM η⟫_ℂ =
          (OperatorSpace.matrixNorm ℂ n n v : ℂ) := by
  by_cases hv : OperatorSpace.matrixNorm ℂ n n v = 0
  · let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let η : EuclideanSpace ℂ (Fin n × Fin n) := PiLp.single 2 (i₀, i₀) 1
    have hzero {k : ℕ} (w : Matrix (Fin k) (Fin k) V) :
        CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix
          (w.map (0 : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ))) = 0 := by
      have hz : CStarMatrix.ofMatrix
          (w.map (0 : V →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ)) = 0 := by
        ext i j a b; simp [Matrix.map_apply]
      rw [hz, map_zero]
    refine ⟨0, η, ⟨fun k w ↦ ?_, ?_⟩, by simp [η], fun u ↦ ⟨?_, ?_⟩⟩
    · rw [hzero w, CStarMatrix.rhoStar_zero]; exact OperatorSpace.matrixNorm_nonneg _
    · rw [hzero v, CStarMatrix.rhoStar_zero, hv]
    · rw [hzero u, CStarMatrix.toEuclideanCLM_zero, _root_.zero_apply, inner_zero_right,
        Complex.zero_re]
      exact OperatorSpace.matrixNorm_nonneg _
    · rw [hzero v, CStarMatrix.toEuclideanCLM_zero, _root_.zero_apply, inner_zero_right, hv,
        Complex.ofReal_zero]
  · have hv_ne : OpMatrix.ofMatrix (𝕜 := ℂ) v ≠ 0 := by
      intro h0; have := congrArg norm h0; simp [hv] at this
    obtain ⟨F, hF_norm, hF_val⟩ :=
      exists_dual_vector ℂ (OpMatrix.ofMatrix (𝕜 := ℂ) v) (norm_ne_zero_iff.mpr hv_ne)
    obtain ⟨φ, η, hrho_le, hη, hF_eq⟩ :=
      OpMatrix.exists_supportMapping_inner_eq F hF_norm.le
    have hinner_v : ⟪η, (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (v.map φ))).toEuclideanCLM η⟫_ℂ =
        (OperatorSpace.matrixNorm ℂ n n v : ℂ) := by
      rw [← hF_eq v, hF_val]; rfl
    have hrho_v : CStarMatrix.rhoStar (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.ofMatrix (v.map φ))) = OperatorSpace.matrixNorm ℂ n n v := by
      refine le_antisymm (hrho_le n v) ?_
      have hre := CStarMatrix.re_inner_le_rhoStar
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (v.map φ))) η
      rw [hη, one_pow, mul_one, hinner_v, Complex.ofReal_re] at hre
      exact hre
    refine ⟨φ, η, ⟨hrho_le, hrho_v⟩, hη, fun u ↦ ⟨?_, hinner_v⟩⟩
    have hre := CStarMatrix.re_inner_le_rhoStar
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix (u.map φ))) η
    rw [hη, one_pow, mul_one] at hre
    exact hre.trans (hrho_le n u)

end
