/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simultaneous Unitary Diagonalization of Commuting Hermitian Matrices

This module proves the simultaneous unitary diagonalization theorem for arbitrary pairwise
commuting families of Hermitian (and real symmetric) matrices over `[RCLike 𝕜]`: a family
`ℱ : Set (Matrix n n 𝕜)` of Hermitian matrices is simultaneously diagonalizable by a single
unitary matrix `Q ∈ unitaryGroup n 𝕜` if and only if all matrices in `ℱ` commute pairwise.

## Main declarations

- `Matrix.exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute`: every pairwise commuting
  set of Hermitian matrices over `𝕜` is simultaneously unitarily diagonalizable with real
  diagonal entries.
- `Matrix.exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute`: full `iff`
  characterization of simultaneous unitary diagonalizability via pairwise commutativity.
- `Matrix.exists_mem_unitaryGroup_forall_diagonal_of_pairwise_commute`: indexed-family version
  (for arbitrary index types `ι`).
- `Matrix.exists_mem_unitaryGroup_diagonal_pair_iff_commute`: two-matrix specialization.
- `Matrix.exists_orthonormal_eigenvectors_of_isHermitian_commute`: column-eigenvector and spectral
  reconstruction form `A = Q * diagonal (fun j ↦ (d j : 𝕜)) * Qᴴ`.
- `Matrix.simultaneousHermitianDiag_fin_two_witness`,
  `Matrix.not_simultaneousHermitianDiag_fin_two_witness`: explicit `Fin 2` commuting and
  non-commuting complex Hermitian witnesses.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

private lemma block_diag_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {k r d : ℕ}
    (e : Fin k ⊕ Fin r ≃ Fin d)
    {Q1 : Matrix (Fin k) (Fin k) 𝕜} {Q2 : Matrix (Fin r) (Fin r) 𝕜}
    (hQ1 : Q1 ∈ unitaryGroup (Fin k) 𝕜) (hQ2 : Q2 ∈ unitaryGroup (Fin r) 𝕜) :
    (fromBlocks Q1 0 0 Q2).submatrix e.symm e.symm ∈ unitaryGroup (Fin d) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hQ1t : Q1 * Q1ᴴ = 1 := (mem_unitaryGroup_iff).mp hQ1
  have hQ2t : Q2 * Q2ᴴ = 1 := (mem_unitaryGroup_iff).mp hQ2
  have htr : ((fromBlocks Q1 0 0 Q2).submatrix e.symm e.symm)ᴴ =
      (fromBlocks Q1ᴴ 0 0 Q2ᴴ).submatrix e.symm e.symm := by
    ext i j
    simp only [conjTranspose_apply, submatrix_apply]
    rcases e.symm j with a | a <;> rcases e.symm i with b | b <;> simp
  rw [htr]
  change (reindexRingEquiv 𝕜 e) (fromBlocks Q1 0 0 Q2) *
      (reindexRingEquiv 𝕜 e) (fromBlocks Q1ᴴ 0 0 Q2ᴴ) = 1
  rw [← map_mul, fromBlocks_multiply]
  simp [hQ1t, hQ2t, fromBlocks_one]

private lemma conj_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (e : m ≃ n) (Q : Matrix n n 𝕜) (A : Matrix m m 𝕜) :
    (Q.submatrix e e)ᴴ * A * Q.submatrix e e =
      (Qᴴ * reindex e e A * Q).submatrix e e := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [e.symm_apply_apply]

private lemma fin_simultaneous_hermitian_diag_aux {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (d : ℕ) (ℱ : Set (Matrix (Fin d) (Fin d) 𝕜)),
      (∀ A ∈ ℱ, A.IsHermitian) →
      ℱ.Pairwise Commute →
      ∃ Q ∈ unitaryGroup (Fin d) 𝕜,
        ∀ A ∈ ℱ, ∃ f : Fin d → ℝ, Qᴴ * A * Q = diagonal (fun i ↦ (f i : 𝕜)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ℱ hHerm hcomm
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨1, Submonoid.one_mem _, fun A _ ↦ ⟨Fin.elim0, ?_⟩⟩
      ext i j; exact Fin.elim0 i
    · by_cases hscalar : ∀ A ∈ ℱ, ∃ c : 𝕜, A = c • (1 : Matrix (Fin d) (Fin d) 𝕜)
      · refine ⟨1, Submonoid.one_mem _, fun A hA ↦ ?_⟩
        obtain ⟨c, rfl⟩ := hscalar A hA
        have h00 := congrFun
          (congrFun (hHerm _ hA).eq ⟨0, Nat.pos_of_ne_zero hd0⟩)
          ⟨0, Nat.pos_of_ne_zero hd0⟩
        have h00' : starRingEnd 𝕜 c = c := by simpa [RCLike.star_def] using h00
        have him : RCLike.im c = 0 := by
          have := congrArg RCLike.im h00'
          rw [RCLike.conj_im] at this
          linarith
        have hcre : (RCLike.re c : 𝕜) = c := by
          apply RCLike.ext
          · simp
          · simp [him]
        refine ⟨fun _ ↦ RCLike.re c, ?_⟩
        ext i j; by_cases hij : i = j <;> simp [hij, hcre]
      · push Not at hscalar
        obtain ⟨A0, hA0_mem, hA0_nonscalar⟩ := hscalar
        have hA0_herm : A0.IsHermitian := hHerm A0 hA0_mem
        let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
        let μ : ℝ := hA0_herm.eigenvalues i0
        let E := EuclideanSpace 𝕜 (Fin d)
        let T0 : Module.End 𝕜 E := toEuclideanLin A0
        let W : Submodule 𝕜 E := Module.End.eigenspace T0 (μ : 𝕜)
        let v0 : E := hA0_herm.eigenvectorBasis i0
        have hv0_ne : v0 ≠ 0 := hA0_herm.eigenvectorBasis.orthonormal.ne_zero i0
        have hv0_eig : A0 *ᵥ v0.ofLp = (μ : 𝕜) • v0.ofLp := by
          rw [hA0_herm.mulVec_eigenvectorBasis i0]
          ext i; simp only [Pi.smul_apply, Algebra.smul_def, μ]; rfl
        have hv0_mem : v0 ∈ W := by
          rw [Module.End.mem_eigenspace_iff]
          ext i
          change (A0 *ᵥ v0.ofLp) i = ((μ : 𝕜) • v0.ofLp) i
          rw [hv0_eig]
        have hW_ne_top : W ≠ ⊤ := fun htop ↦
          hA0_nonscalar (μ : 𝕜) <| toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
            have hx := Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top : x ∈ W)
            ext i
            have hx_i := congrArg (fun v : E ↦ v.ofLp i) hx
            simp only [T0, toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at hx_i
            simp only [toLpLin_apply, hx_i, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
        let k := Module.finrank 𝕜 W
        have hk_pos : 0 < k := Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v0, hv0_mem⟩, fun h ↦ hv0_ne (congrArg Subtype.val h)⟩
        have hk_lt : k < d := by
          have hlt := Submodule.finrank_lt hW_ne_top
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hlt
        let r := Module.finrank 𝕜 ↥Wᗮ
        have hkr : k + r = d := by
          have hsum := W.finrank_add_finrank_orthogonal
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hsum
        have hr_lt : r < d := by omega
        have hW_inv : ∀ B ∈ ℱ, ∀ w ∈ W, toEuclideanLin B w ∈ W := fun B hB w hw ↦ by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          have hAB : A0 * B = B * A0 :=
            if hBA : A0 = B then hBA ▸ rfl else (hcomm hA0_mem hB hBA).eq
          have hmul_eq : ∀ X Y : Matrix (Fin d) (Fin d) 𝕜, ∀ z : E,
              toEuclideanLin (X * Y) z = toEuclideanLin X (toEuclideanLin Y z) := fun X Y z ↦ by
            simp
          calc T0 (toEuclideanLin B w)
              = toEuclideanLin (A0 * B) w := (hmul_eq A0 B w).symm
            _ = toEuclideanLin (B * A0) w := by rw [hAB]
            _ = toEuclideanLin B (T0 w) := hmul_eq B A0 w
            _ = (μ : 𝕜) • toEuclideanLin B w := by rw [hw, map_smul]
        let e_sum : Fin k ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hkr)
        obtain ⟨Q, hQ, h_block_zero⟩ : ∃ Q ∈ unitaryGroup (Fin d) 𝕜,
            ∀ B ∈ ℱ, ∀ (j : Fin r) (i : Fin k),
              (Qᴴ * B * Q) (e_sum (Sum.inr j)) (e_sum (Sum.inl i)) = 0 := by
          let bW := stdOrthonormalBasis 𝕜 W
          let bWp := stdOrthonormalBasis 𝕜 ↥Wᗮ
          let v_fam : Fin d → E :=
            fun idx ↦ Sum.elim (fun i ↦ (bW i : E)) (fun j ↦ (bWp j : E)) (e_sum.symm idx)
          have hv_orth : Orthonormal 𝕜 v_fam := by
            rw [orthonormal_iff_ite]; intro i j; simp only [v_fam]
            rcases hi : e_sum.symm i with i1 | i2 <;> rcases hj : e_sum.symm j with j1 | j2
            · have hij : (i = j) ↔ (i1 = j1) := by
                rw [← e_sum.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
              rw [Sum.elim_inl, Sum.elim_inl, ← Submodule.coe_inner,
                orthonormal_iff_ite.mp bW.orthonormal i1 j1]
              by_cases h : i1 = j1 <;> [simp [h, hij.mpr h]; simp [h, mt hij.mp h]]
            · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hj] at hi; cases hi]
              exact Submodule.inner_right_of_mem_orthogonal (bW i1).2 (bWp j2).2
            · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hj] at hi; cases hi]
              exact Submodule.inner_left_of_mem_orthogonal (bW j1).2 (bWp i2).2
            · have hij : (i = j) ↔ (i2 = j2) := by
                rw [← e_sum.symm.injective.eq_iff, hi, hj, Sum.inr.injEq]
              rw [Sum.elim_inr, Sum.elim_inr, ← Submodule.coe_inner,
                orthonormal_iff_ite.mp bWp.orthonormal i2 j2]
              by_cases h : i2 = j2 <;> [simp [h, hij.mpr h]; simp [h, mt hij.mp h]]
          have : Nonempty (Fin d) := ⟨i0⟩
          let b_all := (basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
            (by rw [finrank_euclideanSpace])).toOrthonormalBasis (by simpa using hv_orth)
          let Q := (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis.toMatrix b_all.toBasis
          have hQ := (EuclideanSpace.basisFun (Fin d) 𝕜).toMatrix_orthonormalBasis_mem_unitary b_all
          refine ⟨Q, hQ, fun B hB j i ↦ ?_⟩
          have hQ_ap : ∀ a b_idx, Q a b_idx = (v_fam b_idx).ofLp a := fun a b_idx ↦ by
            simp [Q, Module.Basis.toMatrix_apply, b_all]
          have hBQ : ∀ a, (B * Q) a (e_sum (Sum.inl i)) =
              (toEuclideanLin B (bW i : E)).ofLp a := fun a ↦ by
            simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, hQ_ap, v_fam]
          have hinner : starRingEnd 𝕜 ⟪toEuclideanLin B (bW i : E), (bWp j : E)⟫_𝕜 = 0 := by
            rw [Submodule.inner_right_of_mem_orthogonal (hW_inv B hB _ (bW i).2) (bWp j).2,
              map_zero]
          rw [Matrix.mul_assoc, Matrix.mul_apply, ← hinner, PiLp.inner_apply, map_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [conjTranspose_apply, hQ_ap, hBQ, RCLike.inner_apply, map_mul,
            RingHomCompTriple.comp_apply]
          simp [v_fam, RCLike.star_def]
        have h_block_zero_herm : ∀ B ∈ ℱ, ∀ (i : Fin k) (j : Fin r),
            (Qᴴ * B * Q) (e_sum (Sum.inl i)) (e_sum (Sum.inr j)) = 0 := by
          intro B hB i j
          have hhermQ : (Qᴴ * B * Q).IsHermitian := by
            rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              (hHerm B hB).eq, Matrix.mul_assoc]
          have h := congrFun (congrFun hhermQ.eq (e_sum (Sum.inl i))) (e_sum (Sum.inr j))
          rw [← h, conjTranspose_apply, h_block_zero B hB j i, star_zero]
        let f1 : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun B ↦
          (Qᴴ * B * Q).submatrix (e_sum ∘ Sum.inl) (e_sum ∘ Sum.inl)
        let f2 : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin r) (Fin r) 𝕜 := fun B ↦
          (Qᴴ * B * Q).submatrix (e_sum ∘ Sum.inr) (e_sum ∘ Sum.inr)
        have hconj_mul_Q : ∀ X Y : Matrix (Fin d) (Fin d) 𝕜,
            Qᴴ * (X * Y) * Q = (Qᴴ * X * Q) * (Qᴴ * Y * Q) := fun X Y ↦ by
          have hQQ : Q * Qᴴ = 1 := by
            simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᴴ, hQQ, Matrix.one_mul]
        have h_f1_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f1 (B1 * B2) = f1 B1 * f1 B2 :=
          fun B1 _ B2 hB2 ↦ by
            ext i1 i2
            change (Qᴴ * (B1 * B2) * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inl i2)) =
              (f1 B1 * f1 B2) i1 i2
            rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
              Matrix.mul_apply]
            have hzero : ∑ x : Fin r, (Qᴴ * B1 * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inr x)) *
                (Qᴴ * B2 * Q) (e_sum (Sum.inr x)) (e_sum (Sum.inl i2)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B2 hB2 x i2, mul_zero]
            rw [hzero, add_zero]; rfl
        have h_f2_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f2 (B1 * B2) = f2 B1 * f2 B2 :=
          fun B1 hB1 B2 _ ↦ by
            ext j1 j2
            change (Qᴴ * (B1 * B2) * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inr j2)) =
              (f2 B1 * f2 B2) j1 j2
            rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
              Matrix.mul_apply]
            have hzero : ∑ x : Fin k, (Qᴴ * B1 * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inl x)) *
                (Qᴴ * B2 * Q) (e_sum (Sum.inl x)) (e_sum (Sum.inr j2)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B1 hB1 j1 x, zero_mul]
            rw [hzero, zero_add]; rfl
        have hherm1 : ∀ M ∈ f1 '' ℱ, M.IsHermitian := by
          rintro _ ⟨B, hB, rfl⟩
          ext i j
          simp only [f1, conjTranspose_apply, submatrix_apply, Function.comp_apply]
          have hhermQ : (Qᴴ * B * Q).IsHermitian := by
            rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              (hHerm B hB).eq, Matrix.mul_assoc]
          exact hhermQ.apply (e_sum (Sum.inl i)) (e_sum (Sum.inl j))
        have hherm2 : ∀ M ∈ f2 '' ℱ, M.IsHermitian := by
          rintro _ ⟨B, hB, rfl⟩
          ext i j
          simp only [f2, conjTranspose_apply, submatrix_apply, Function.comp_apply]
          have hhermQ : (Qᴴ * B * Q).IsHermitian := by
            rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
              (hHerm B hB).eq, Matrix.mul_assoc]
          exact hhermQ.apply (e_sum (Sum.inr i)) (e_sum (Sum.inr j))
        have hcomm1 : (f1 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f1_mul B1 hB1 B2 hB2, ← h_f1_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f1 h)).eq]
        have hcomm2 : (f2 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f2_mul B1 hB1 B2 hB2, ← h_f2_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f2 h)).eq]
        obtain ⟨Q1, hQ1, hQ1_diag⟩ := ih k hk_lt (f1 '' ℱ) hherm1 hcomm1
        obtain ⟨Q2, hQ2, hQ2_diag⟩ := ih r hr_lt (f2 '' ℱ) hherm2 hcomm2
        let Q_sum := (fromBlocks Q1 0 0 Q2).submatrix e_sum.symm e_sum.symm
        refine ⟨Q * Q_sum, Submonoid.mul_mem _ hQ (block_diag_mem_unitaryGroup e_sum hQ1 hQ2),
          fun B hB ↦ ?_⟩
        obtain ⟨d1, hd1⟩ := hQ1_diag (f1 B) ⟨B, hB, rfl⟩
        obtain ⟨d2, hd2⟩ := hQ2_diag (f2 B) ⟨B, hB, rfl⟩
        refine ⟨Sum.elim d1 d2 ∘ e_sum.symm, ?_⟩
        let M := Qᴴ * B * Q
        have hM_sub : M.submatrix e_sum e_sum = fromBlocks (f1 B) 0 0 (f2 B) := by
          ext (i | i) (j | j)
          · rfl
          · exact h_block_zero_herm B hB i j
          · exact h_block_zero B hB i j
          · rfl
        have hQ_sum_sub : Q_sum.submatrix e_sum e_sum = fromBlocks Q1 0 0 Q2 := by
          ext x y; simp [Q_sum]
        have hQ_sum_h_sub : Q_sumᴴ.submatrix e_sum e_sum = fromBlocks Q1ᴴ 0 0 Q2ᴴ := by
          ext (i | i) (j | j) <;> simp [Q_sum]
        have htot_sub : ((Q * Q_sum)ᴴ * B * (Q * Q_sum)).submatrix e_sum e_sum =
            fromBlocks (diagonal fun i ↦ (d1 i : 𝕜)) 0 0 (diagonal fun i ↦ (d2 i : 𝕜)) := by
          have hrew : (Q * Q_sum)ᴴ * B * (Q * Q_sum) = Q_sumᴴ * M * Q_sum := by
            simp only [M, conjTranspose_mul, Matrix.mul_assoc]
          rw [hrew]
          change (reindexRingEquiv 𝕜 e_sum.symm) (Q_sumᴴ * M * Q_sum) = _
          rw [map_mul, map_mul]
          change Q_sumᴴ.submatrix e_sum e_sum * M.submatrix e_sum e_sum *
              Q_sum.submatrix e_sum e_sum = _
          rw [hQ_sum_h_sub, hM_sub, hQ_sum_sub, fromBlocks_multiply, fromBlocks_multiply]
          simp [hd1, hd2]
        ext a b
        have hab := congrArg (fun X : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) 𝕜 ↦
          X (e_sum.symm a) (e_sum.symm b)) htot_sub
        simp only [submatrix_apply, Equiv.apply_symm_apply] at hab
        rw [hab]
        by_cases heq : a = b
        · subst heq
          rcases h : e_sum.symm a with i | i <;> simp [h]
        · have hne : e_sum.symm a ≠ e_sum.symm b := fun h ↦ heq (e_sum.symm.injective h)
          rcases ha : e_sum.symm a with i | i <;> rcases hb : e_sum.symm b with j | j
          · have hij : i ≠ j := fun h ↦ hne (by rw [ha, hb, h])
            simp [diagonal_apply_ne _ hij, heq]
          · simp [heq]
          · simp [heq]
          · have hij : i ≠ j := fun h ↦ hne (by rw [ha, hb, h])
            simp [diagonal_apply_ne _ hij, heq]

/-- **Simultaneous unitary diagonalization of commuting Hermitian matrices**: any pairwise
commuting set `ℱ` of Hermitian `n × n` matrices over `𝕜` (`[RCLike 𝕜]`) is simultaneously
diagonalizable by a single unitary matrix `Q ∈ unitaryGroup n 𝕜` with real eigenvalues. -/
theorem exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)}
    (hHerm : ∀ A ∈ ℱ, A.IsHermitian) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ unitaryGroup n 𝕜, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᴴ * A * Q = diagonal (fun i ↦ (d i : 𝕜)) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let φ := reindexRingEquiv 𝕜 e.symm
  have hHerm_fin : ∀ M ∈ φ '' ℱ, M.IsHermitian := by
    rintro _ ⟨A, hA, rfl⟩
    ext i j
    change star ((reindex e.symm e.symm A) j i) = (reindex e.symm e.symm A) i j
    simp only [reindex_apply, submatrix_apply]
    exact (hHerm A hA).apply (e i) (e j)
  have hcomm_fin : (φ '' ℱ).Pairwise Commute := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact (hcomm hA hB fun h ↦ hne (congrArg φ h)).map φ
  obtain ⟨Q_fin, hQ_fin, hdiag_fin⟩ :=
    fin_simultaneous_hermitian_diag_aux (Fintype.card n) (φ '' ℱ) hHerm_fin hcomm_fin
  have hQ : Q_fin.submatrix e.symm e.symm ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have htr : (Q_fin.submatrix e.symm e.symm)ᴴ = Q_finᴴ.submatrix e.symm e.symm := by
      ext i j; rfl
    rw [htr]
    change (reindexRingEquiv 𝕜 e) Q_fin * (reindexRingEquiv 𝕜 e) Q_finᴴ = 1
    rw [← map_mul, show Q_fin * Q_finᴴ = 1 from by
      simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hQ_fin, map_one]
  refine ⟨Q_fin.submatrix e.symm e.symm, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d_fin, hd_fin⟩ := hdiag_fin (φ A) ⟨A, hA, rfl⟩
  refine ⟨d_fin ∘ e.symm, ?_⟩
  have hconj : Q_finᴴ * reindex e.symm e.symm A * Q_fin = diagonal (fun i ↦ (d_fin i : 𝕜)) :=
    hd_fin
  rw [conj_submatrix_equiv e.symm Q_fin A, hconj]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.symm.injective.ne hij]

/-- **Characterization of simultaneous unitary diagonalizability**: a set `ℱ` of Hermitian `n × n`
matrices over `𝕜` is simultaneously unitarily diagonalizable if and only if its elements commute
pairwise. -/
theorem exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)} (hHerm : ∀ A ∈ ℱ, A.IsHermitian) :
    (∃ Q ∈ unitaryGroup n 𝕜, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᴴ * A * Q = diagonal (fun i ↦ (d i : 𝕜))) ↔
      ℱ.Pairwise Commute := by
  refine ⟨?_, exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHerm⟩
  rintro ⟨Q, hQ, hdiag⟩ A hA B hB _
  obtain ⟨dA, hdA⟩ := hdiag A hA
  obtain ⟨dB, hdB⟩ := hdiag B hB
  have hQQ : Q * Qᴴ = 1 := (mem_unitaryGroup_iff).mp hQ
  have hQhQ : Qᴴ * Q = 1 := (mem_unitaryGroup_iff').mp hQ
  have hA_eq : A = Q * diagonal (fun i ↦ (dA i : 𝕜)) * Qᴴ := by
    calc A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (dA i : 𝕜)) * Qᴴ := by rw [hdA]
  have hB_eq : B = Q * diagonal (fun i ↦ (dB i : 𝕜)) * Qᴴ := by
    calc B = (Q * Qᴴ) * B * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * B * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (dB i : 𝕜)) * Qᴴ := by rw [hdB]
  rw [commute_iff_eq, hA_eq, hB_eq]
  have hdiag_comm : diagonal (fun i ↦ (dA i : 𝕜)) * diagonal (fun i ↦ (dB i : 𝕜)) =
      diagonal (fun i ↦ (dB i : 𝕜)) * diagonal (fun i ↦ (dA i : 𝕜)) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
  calc (Q * diagonal (fun i ↦ (dA i : 𝕜)) * Qᴴ) * (Q * diagonal (fun i ↦ (dB i : 𝕜)) * Qᴴ)
      = Q * diagonal (fun i ↦ (dA i : 𝕜)) * (Qᴴ * Q) *
          diagonal (fun i ↦ (dB i : 𝕜)) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = Q * (diagonal (fun i ↦ (dA i : 𝕜)) * diagonal (fun i ↦ (dB i : 𝕜))) * Qᴴ := by
        rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * (diagonal (fun i ↦ (dB i : 𝕜)) * diagonal (fun i ↦ (dA i : 𝕜))) * Qᴴ := by
        rw [hdiag_comm]
    _ = Q * diagonal (fun i ↦ (dB i : 𝕜)) * (Qᴴ * Q) *
          diagonal (fun i ↦ (dA i : 𝕜)) * Qᴴ := by
        rw [hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Q * diagonal (fun i ↦ (dB i : 𝕜)) * Qᴴ) *
          (Q * diagonal (fun i ↦ (dA i : 𝕜)) * Qᴴ) := by simp only [Matrix.mul_assoc]

/-- Indexed-family version of simultaneous unitary diagonalization for pairwise commuting
Hermitian matrices over `𝕜` (the index type `ι` need not be finite). -/
theorem exists_mem_unitaryGroup_forall_diagonal_of_pairwise_commute {𝕜 n ι : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (F : ι → Matrix n n 𝕜)
    (hHerm : ∀ r : ι, (F r).IsHermitian) (hcomm : Pairwise fun r s ↦ Commute (F r) (F s)) :
    ∃ Q ∈ unitaryGroup n 𝕜, ∀ r : ι, ∃ d : n → ℝ, Qᴴ * F r * Q = diagonal (fun i ↦ (d i : 𝕜)) := by
  have hHermSet : ∀ A ∈ Set.range F, A.IsHermitian := by
    rintro _ ⟨r, rfl⟩; exact hHerm r
  have hcommSet : (Set.range F).Pairwise Commute := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact hcomm fun h ↦ hne (congrArg F h)
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHermSet hcommSet
  exact ⟨Q, hQ, fun r ↦ hdiag (F r) ⟨r, rfl⟩⟩

/-- Two-matrix characterization of simultaneous unitary diagonalizability for Hermitian matrices
`A, B` over `𝕜`. -/
theorem exists_mem_unitaryGroup_diagonal_pair_iff_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∃ Q ∈ unitaryGroup n 𝕜, ∃ dA dB : n → ℝ,
      Qᴴ * A * Q = diagonal (fun i ↦ (dA i : 𝕜)) ∧
      Qᴴ * B * Q = diagonal (fun i ↦ (dB i : 𝕜))) ↔ Commute A B := by
  have hHerm : ∀ M ∈ ({A, B} : Set (Matrix n n 𝕜)), M.IsHermitian := by
    rintro M (rfl | rfl) <;> assumption
  have hiff := exists_mem_unitaryGroup_forall_diagonal_iff_pairwise_commute hHerm
  have hpair : ({A, B} : Set (Matrix n n 𝕜)).Pairwise Commute ↔ Commute A B := by
    refine ⟨fun h ↦ ?_, fun h M hM N hN hne ↦ ?_⟩
    · by_cases hAB : A = B
      · subst hAB; rfl
      · exact h (by simp) (by simp) hAB
    · rcases hM with rfl | rfl <;> rcases hN with rfl | rfl
      · exact absurd rfl hne
      · exact h
      · exact h.symm
      · exact absurd rfl hne
  rw [hpair] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨Q, hQ, dA, dB, hQA, hQB⟩
    refine ⟨Q, hQ, ?_⟩
    rintro M (rfl | rfl)
    · exact ⟨dA, hQA⟩
    · exact ⟨dB, hQB⟩
  · rintro ⟨Q, hQ, hdiag⟩
    obtain ⟨dA, hQA⟩ := hdiag A (by simp)
    obtain ⟨dB, hQB⟩ := hdiag B (by simp)
    exact ⟨Q, hQ, dA, dB, hQA, hQB⟩

/-- Column-eigenvector and spectral reconstruction form of simultaneous unitary diagonalization
for a pairwise commuting set of Hermitian matrices over `𝕜`. -/
theorem exists_orthonormal_eigenvectors_of_isHermitian_commute {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n 𝕜)}
    (hHerm : ∀ A ∈ ℱ, A.IsHermitian) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ unitaryGroup n 𝕜, ∀ A ∈ ℱ, ∃ d : n → ℝ,
      A = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ ∧
      ∀ j : n, A *ᵥ (fun i ↦ Q i j) = (d j : 𝕜) • (fun i ↦ Q i j) := by
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_unitaryGroup_forall_diagonal_of_isHermitian_commute hHerm hcomm
  have hQQ : Q * Qᴴ = 1 := (mem_unitaryGroup_iff).mp hQ
  refine ⟨Q, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdiag A hA
  have hA_eq : A = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ := by
    calc A = (Q * Qᴴ) * A * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ := by rw [hd]
  refine ⟨d, hA_eq, fun j ↦ ?_⟩
  have hmul : A * Q = Q * diagonal (fun i ↦ (d i : 𝕜)) := by
    have hQhQ : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hQ
    calc A * Q = (Q * diagonal (fun i ↦ (d i : 𝕜)) * Qᴴ) * Q := by rw [hA_eq]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal (fun i ↦ (d i : 𝕜)) := by rw [hQhQ, Matrix.mul_one]
  ext i
  have hij := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hij
  simpa [mulVec, dotProduct, mul_comm] using hij

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2` -/

/-- Positive `Fin 2` witness: two non-diagonal commuting complex Hermitian matrices (e.g., Pauli
`Y` and `I + 2Y`) are simultaneously unitarily diagonalizable. -/
theorem simultaneousHermitianDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, -2 * Complex.I; 2 * Complex.I, 1]
    A.IsHermitian ∧ B.IsHermitian ∧ Commute A B ∧
      ∃ Q ∈ unitaryGroup (Fin 2) ℂ, ∃ dA dB : Fin 2 → ℝ,
        Qᴴ * A * Q = diagonal (fun i ↦ (dA i : ℂ)) ∧
        Qᴴ * B * Q = diagonal (fun i ↦ (dB i : ℂ)) := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hcomm : Commute A B := by
    rw [commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply] <;> ring
  exact ⟨hA, hB, hcomm, (exists_mem_unitaryGroup_diagonal_pair_iff_commute hA hB).mpr hcomm⟩

/-- Negative `Fin 2` witness: two non-commuting complex Hermitian matrices (Pauli `Z` and `Y`) are
not simultaneously unitarily diagonalizable. -/
theorem not_simultaneousHermitianDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    A.IsHermitian ∧ B.IsHermitian ∧ ¬ Commute A B ∧
      ¬ ∃ Q ∈ unitaryGroup (Fin 2) ℂ, ∃ dA dB : Fin 2 → ℝ,
        Qᴴ * A * Q = diagonal (fun i ↦ (dA i : ℂ)) ∧
        Qᴴ * B * Q = diagonal (fun i ↦ (dB i : ℂ)) := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hnc : ¬ Commute A B := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  exact ⟨hA, hB, hnc, mt (exists_mem_unitaryGroup_diagonal_pair_iff_commute hA hB).mp hnc⟩

end Matrix
