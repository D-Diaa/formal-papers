/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Normal

/-!
# Simultaneous Orthogonal Diagonalization of Commuting Real Symmetric Matrices

This module proves the simultaneous orthogonal diagonalization theorem for arbitrary pairwise
commuting families of real symmetric matrices: a family `ℱ : Set (Matrix n n ℝ)` of symmetric
matrices is simultaneously diagonalizable by a single real orthogonal matrix `Q ∈ orthogonalGroup
n ℝ` if and only if all matrices in `ℱ` commute pairwise.

## Main declarations

- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute`: every pairwise commuting
  set of real symmetric matrices is simultaneously orthogonally diagonalizable.
- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute`: full `iff`
  characterization of simultaneous orthogonal diagonalizability via pairwise commutativity.
- `Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute`: indexed-family
  version (for arbitrary index types `ι`).
- `Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute`: two-matrix specialization.
- `Matrix.exists_orthonormal_eigenvectors_of_isSymm_commute`: column-eigenvector and spectral
  reconstruction form `A = Q * diagonal d * Qᵀ`.
- `Matrix.simultaneousSymmDiag_fin_two_witness`,
  `Matrix.not_simultaneousSymmDiag_fin_two_witness`: explicit `Fin 2` commuting and
  non-commuting sharpness witnesses.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

private lemma mem_orthogonalGroup_of_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ unitaryGroup m ℝ) : Q ∈ orthogonalGroup m ℝ := by
  rw [mem_orthogonalGroup_iff]
  simpa [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    hQ

private lemma block_diag_mem_orthogonalGroup {k r d : ℕ} (e : Fin k ⊕ Fin r ≃ Fin d)
    {Q1 : Matrix (Fin k) (Fin k) ℝ} {Q2 : Matrix (Fin r) (Fin r) ℝ}
    (hQ1 : Q1 ∈ orthogonalGroup (Fin k) ℝ) (hQ2 : Q2 ∈ orthogonalGroup (Fin r) ℝ) :
    (fromBlocks Q1 0 0 Q2).submatrix e.symm e.symm ∈ orthogonalGroup (Fin d) ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hQ1t : Q1 * Q1ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ1
  have hQ2t : Q2 * Q2ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ2
  have htr : ((fromBlocks Q1 0 0 Q2).submatrix e.symm e.symm)ᵀ =
      (fromBlocks Q1ᵀ 0 0 Q2ᵀ).submatrix e.symm e.symm := by
    ext i j
    simp only [transpose_apply, submatrix_apply]
    rcases e.symm j with a | a <;> rcases e.symm i with b | b <;> simp
  rw [htr]
  change (reindexRingEquiv ℝ e) (fromBlocks Q1 0 0 Q2) *
      (reindexRingEquiv ℝ e) (fromBlocks Q1ᵀ 0 0 Q2ᵀ) = 1
  rw [← map_mul, fromBlocks_multiply]
  simp [hQ1t, hQ2t, fromBlocks_one]

private lemma conj_submatrix_equiv_real {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (Q : Matrix n n ℝ) (A : Matrix m m ℝ) :
    (Q.submatrix e e)ᵀ * A * Q.submatrix e e =
      (Qᵀ * reindex e e A * Q).submatrix e e := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [e.symm_apply_apply]

private lemma fin_simultaneous_symm_diag_aux :
    ∀ (d : ℕ) (ℱ : Set (Matrix (Fin d) (Fin d) ℝ)),
      (∀ A ∈ ℱ, A.IsSymm) →
      ℱ.Pairwise Commute →
      ∃ Q ∈ orthogonalGroup (Fin d) ℝ, ∀ A ∈ ℱ, ∃ f : Fin d → ℝ, Qᵀ * A * Q = diagonal f := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ℱ hSymm hcomm
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨1, Submonoid.one_mem _, fun A _ ↦ ⟨Fin.elim0, ?_⟩⟩
      ext i j; exact Fin.elim0 i
    · by_cases hscalar : ∀ A ∈ ℱ, ∃ c : ℝ, A = c • (1 : Matrix (Fin d) (Fin d) ℝ)
      · refine ⟨1, Submonoid.one_mem _, fun A hA ↦ ?_⟩
        obtain ⟨c, rfl⟩ := hscalar A hA
        refine ⟨fun _ ↦ c, ?_⟩
        ext i j; by_cases hij : i = j <;> simp [hij]
      · push Not at hscalar
        obtain ⟨A0, hA0_mem, hA0_nonscalar⟩ := hscalar
        have hA0_symm : A0.IsSymm := hSymm A0 hA0_mem
        have hA0_herm : A0.IsHermitian := isHermitian_iff_isSymm.mpr hA0_symm
        let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
        let μ : ℝ := hA0_herm.eigenvalues i0
        let E := EuclideanSpace ℝ (Fin d)
        let T0 : Module.End ℝ E := toEuclideanLin A0
        let W : Submodule ℝ E := Module.End.eigenspace T0 μ
        let v0 : E := hA0_herm.eigenvectorBasis i0
        have hv0_ne : v0 ≠ 0 := hA0_herm.eigenvectorBasis.orthonormal.ne_zero i0
        have hv0_eig : A0 *ᵥ v0.ofLp = μ • v0.ofLp := hA0_herm.mulVec_eigenvectorBasis i0
        have hv0_mem : v0 ∈ W := by
          rw [Module.End.mem_eigenspace_iff]
          ext i
          change (A0 *ᵥ v0.ofLp) i = (μ • v0.ofLp) i
          rw [hv0_eig]
        have hW_ne_top : W ≠ ⊤ := fun htop ↦
          hA0_nonscalar μ <| toEuclideanLin.injective <| LinearMap.ext fun x ↦
            (Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top : x ∈ W)).trans
              (by ext i; simp)
        let k := Module.finrank ℝ W
        have hk_pos : 0 < k := Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v0, hv0_mem⟩, fun h ↦ hv0_ne (congrArg Subtype.val h)⟩
        have hk_lt : k < d := by
          have hlt := Submodule.finrank_lt hW_ne_top
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hlt
        let r := Module.finrank ℝ ↥Wᗮ
        have hkr : k + r = d := by
          have hsum := W.finrank_add_finrank_orthogonal
          rwa [finrank_euclideanSpace, Fintype.card_fin] at hsum
        have hr_lt : r < d := by omega
        have hW_inv : ∀ B ∈ ℱ, ∀ w ∈ W, toEuclideanLin B w ∈ W := fun B hB w hw ↦ by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          have hAB : A0 * B = B * A0 :=
            if hBA : A0 = B then hBA ▸ rfl else (hcomm hA0_mem hB hBA).eq
          calc T0 (toEuclideanLin B w)
              = toEuclideanLin (A0 * B) w := by simp [T0, toEuclideanLin, toLpLin_mul_same]
            _ = toEuclideanLin B (T0 w) := by rw [hAB]; simp [T0, toEuclideanLin, toLpLin_mul_same]
            _ = μ • toEuclideanLin B w := by rw [hw, map_smul]
        let e_sum : Fin k ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hkr)
        obtain ⟨Q, hQ, h_block_zero⟩ : ∃ Q ∈ orthogonalGroup (Fin d) ℝ,
            ∀ B ∈ ℱ, ∀ (j : Fin r) (i : Fin k),
              (Qᵀ * B * Q) (e_sum (Sum.inr j)) (e_sum (Sum.inl i)) = 0 := by
          let bW := stdOrthonormalBasis ℝ W
          let bWp := stdOrthonormalBasis ℝ ↥Wᗮ
          let v_fam : Fin d → E :=
            fun idx ↦ Sum.elim (fun i ↦ (bW i : E)) (fun j ↦ (bWp j : E)) (e_sum.symm idx)
          have hv_orth : Orthonormal ℝ v_fam := by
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
          let Q := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b_all.toBasis
          have hQ := mem_orthogonalGroup_of_unitary
            ((EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary b_all)
          refine ⟨Q, hQ, fun B hB j i ↦ ?_⟩
          have hQ_ap : ∀ a b_idx, Q a b_idx = (v_fam b_idx).ofLp a := fun a b_idx ↦ by
            simp [Q, Module.Basis.toMatrix_apply, b_all]
          have hBQ : ∀ a, (B * Q) a (e_sum (Sum.inl i)) =
              (toEuclideanLin B (bW i : E)).ofLp a := fun a ↦ by
            simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, hQ_ap, v_fam]
          rw [Matrix.mul_assoc, Matrix.mul_apply,
            ← Submodule.inner_left_of_mem_orthogonal (hW_inv B hB _ (bW i).2) (bWp j).2,
            PiLp.inner_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [transpose_apply, hQ_ap, hBQ, RCLike.inner_apply, mul_comm]
          simp [v_fam]
        have h_block_zero_symm : ∀ B ∈ ℱ, ∀ (i : Fin k) (j : Fin r),
            (Qᵀ * B * Q) (e_sum (Sum.inl i)) (e_sum (Sum.inr j)) = 0 := by
          intro B hB i j
          have hsymmQ : (Qᵀ * B * Q).IsSymm := by
            rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (hSymm B hB).eq,
              Matrix.mul_assoc]
          rw [← hsymmQ.apply (e_sum (Sum.inl i)) (e_sum (Sum.inr j))]
          exact h_block_zero B hB j i
        let f1 : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin k) (Fin k) ℝ := fun B ↦
          (Qᵀ * B * Q).submatrix (e_sum ∘ Sum.inl) (e_sum ∘ Sum.inl)
        let f2 : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin r) (Fin r) ℝ := fun B ↦
          (Qᵀ * B * Q).submatrix (e_sum ∘ Sum.inr) (e_sum ∘ Sum.inr)
        have hconj_mul_Q : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
            Qᵀ * (X * Y) * Q = (Qᵀ * X * Q) * (Qᵀ * Y * Q) := fun X Y ↦ by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Qᵀ, (mem_orthogonalGroup_iff _ _).mp hQ, Matrix.one_mul]
        have h_f1_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f1 (B1 * B2) = f1 B1 * f1 B2 :=
          fun B1 _ B2 hB2 ↦ by
            ext i1 i2
            change (Qᵀ * (B1 * B2) * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inl i2)) =
              (f1 B1 * f1 B2) i1 i2
            rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
              Matrix.mul_apply]
            have hzero : ∑ x : Fin r, (Qᵀ * B1 * Q) (e_sum (Sum.inl i1)) (e_sum (Sum.inr x)) *
                (Qᵀ * B2 * Q) (e_sum (Sum.inr x)) (e_sum (Sum.inl i2)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B2 hB2 x i2, mul_zero]
            rw [hzero, add_zero]; rfl
        have h_f2_mul : ∀ B1 ∈ ℱ, ∀ B2 ∈ ℱ, f2 (B1 * B2) = f2 B1 * f2 B2 :=
          fun B1 hB1 B2 _ ↦ by
            ext j1 j2
            change (Qᵀ * (B1 * B2) * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inr j2)) =
              (f2 B1 * f2 B2) j1 j2
            rw [hconj_mul_Q, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type,
              Matrix.mul_apply]
            have hzero : ∑ x : Fin k, (Qᵀ * B1 * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inl x)) *
                (Qᵀ * B2 * Q) (e_sum (Sum.inl x)) (e_sum (Sum.inr j2)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero B1 hB1 j1 x, zero_mul]
            rw [hzero, zero_add]; rfl
        have hsymm1 : ∀ M ∈ f1 '' ℱ, M.IsSymm := by
          rintro _ ⟨B, hB, rfl⟩
          ext i j
          simp only [f1, transpose_apply, submatrix_apply, Function.comp_apply]
          have hsymmQ : (Qᵀ * B * Q).IsSymm := by
            rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (hSymm B hB).eq,
              Matrix.mul_assoc]
          exact hsymmQ.apply (e_sum (Sum.inl i)) (e_sum (Sum.inl j))
        have hsymm2 : ∀ M ∈ f2 '' ℱ, M.IsSymm := by
          rintro _ ⟨B, hB, rfl⟩
          ext i j
          simp only [f2, transpose_apply, submatrix_apply, Function.comp_apply]
          have hsymmQ : (Qᵀ * B * Q).IsSymm := by
            rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (hSymm B hB).eq,
              Matrix.mul_assoc]
          exact hsymmQ.apply (e_sum (Sum.inr i)) (e_sum (Sum.inr j))
        have hcomm1 : (f1 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f1_mul B1 hB1 B2 hB2, ← h_f1_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f1 h)).eq]
        have hcomm2 : (f2 '' ℱ).Pairwise Commute := by
          rintro _ ⟨B1, hB1, rfl⟩ _ ⟨B2, hB2, rfl⟩ hne
          rw [commute_iff_eq, ← h_f2_mul B1 hB1 B2 hB2, ← h_f2_mul B2 hB2 B1 hB1,
            (hcomm hB1 hB2 fun h ↦ hne (congrArg f2 h)).eq]
        obtain ⟨Q1, hQ1, hQ1_diag⟩ := ih k hk_lt (f1 '' ℱ) hsymm1 hcomm1
        obtain ⟨Q2, hQ2, hQ2_diag⟩ := ih r hr_lt (f2 '' ℱ) hsymm2 hcomm2
        let Q_sum := (fromBlocks Q1 0 0 Q2).submatrix e_sum.symm e_sum.symm
        refine ⟨Q * Q_sum, Submonoid.mul_mem _ hQ (block_diag_mem_orthogonalGroup e_sum hQ1 hQ2),
          fun B hB ↦ ?_⟩
        obtain ⟨d1, hd1⟩ := hQ1_diag (f1 B) ⟨B, hB, rfl⟩
        obtain ⟨d2, hd2⟩ := hQ2_diag (f2 B) ⟨B, hB, rfl⟩
        refine ⟨Sum.elim d1 d2 ∘ e_sum.symm, ?_⟩
        let M := Qᵀ * B * Q
        have hM_sub : M.submatrix e_sum e_sum = fromBlocks (f1 B) 0 0 (f2 B) := by
          ext (i | i) (j | j)
          · rfl
          · exact h_block_zero_symm B hB i j
          · exact h_block_zero B hB i j
          · rfl
        have hQ_sum_sub : Q_sum.submatrix e_sum e_sum = fromBlocks Q1 0 0 Q2 := by
          ext x y; simp [Q_sum]
        have hQ_sum_t_sub : Q_sumᵀ.submatrix e_sum e_sum = fromBlocks Q1ᵀ 0 0 Q2ᵀ := by
          ext (i | i) (j | j) <;> simp [Q_sum]
        have htot_sub : ((Q * Q_sum)ᵀ * B * (Q * Q_sum)).submatrix e_sum e_sum =
            fromBlocks (diagonal d1) 0 0 (diagonal d2) := by
          have hrew : (Q * Q_sum)ᵀ * B * (Q * Q_sum) = Q_sumᵀ * M * Q_sum := by
            simp only [M, transpose_mul, Matrix.mul_assoc]
          rw [hrew]
          change (reindexRingEquiv ℝ e_sum.symm) (Q_sumᵀ * M * Q_sum) = _
          rw [map_mul, map_mul]
          change Q_sumᵀ.submatrix e_sum e_sum * M.submatrix e_sum e_sum *
              Q_sum.submatrix e_sum e_sum = _
          rw [hQ_sum_t_sub, hM_sub, hQ_sum_sub, fromBlocks_multiply, fromBlocks_multiply]
          simp [hd1, hd2]
        ext a b
        have hab := congrArg (fun X : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ ↦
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

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**:
any pairwise commuting set `ℱ` of real symmetric `n × n` matrices is simultaneously diagonalizable
by a single orthogonal matrix `Q ∈ orthogonalGroup n ℝ`. -/
theorem exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)}
    (hSymm : ∀ A ∈ ℱ, A.IsSymm) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᵀ * A * Q = diagonal d := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let φ := reindexRingEquiv ℝ e.symm
  have hSymm_fin : ∀ M ∈ φ '' ℱ, M.IsSymm := by
    rintro _ ⟨A, hA, rfl⟩
    ext i j
    change (reindex e.symm e.symm A) j i = (reindex e.symm e.symm A) i j
    simp only [reindex_apply, submatrix_apply]
    exact (hSymm A hA).apply (e i) (e j)
  have hcomm_fin : (φ '' ℱ).Pairwise Commute := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact (hcomm hA hB fun h ↦ hne (congrArg φ h)).map φ
  obtain ⟨Q_fin, hQ_fin, hdiag_fin⟩ :=
    fin_simultaneous_symm_diag_aux (Fintype.card n) (φ '' ℱ) hSymm_fin hcomm_fin
  have hQ : Q_fin.submatrix e.symm e.symm ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff]
    have htr : (Q_fin.submatrix e.symm e.symm)ᵀ = Q_finᵀ.submatrix e.symm e.symm := by
      ext i j; rfl
    rw [htr]
    change (reindexRingEquiv ℝ e) Q_fin * (reindexRingEquiv ℝ e) Q_finᵀ = 1
    rw [← map_mul, (mem_orthogonalGroup_iff _ _).mp hQ_fin, map_one]
  refine ⟨Q_fin.submatrix e.symm e.symm, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d_fin, hd_fin⟩ := hdiag_fin (φ A) ⟨A, hA, rfl⟩
  refine ⟨d_fin ∘ e.symm, ?_⟩
  have hconj : Q_finᵀ * reindex e.symm e.symm A * Q_fin = diagonal d_fin := hd_fin
  rw [conj_submatrix_equiv_real e.symm Q_fin A, hconj]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.symm.injective.ne hij]

/-- **Characterization of simultaneous orthogonal diagonalizability**:
a set `ℱ` of real symmetric `n × n` matrices is simultaneously orthogonally diagonalizable if and
only if its elements commute pairwise. -/
theorem exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)} (hSymm : ∀ A ∈ ℱ, A.IsSymm) :
    (∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ, Qᵀ * A * Q = diagonal d) ↔
      ℱ.Pairwise Commute := by
  refine ⟨?_, exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymm⟩
  rintro ⟨Q, hQ, hdiag⟩ A hA B hB _
  obtain ⟨dA, hdA⟩ := hdiag A hA
  obtain ⟨dB, hdB⟩ := hdiag B hB
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hA_eq : A = Q * diagonal dA * Qᵀ := by
    calc A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal dA * Qᵀ := by rw [hdA]
  have hB_eq : B = Q * diagonal dB * Qᵀ := by
    calc B = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * B * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal dB * Qᵀ := by rw [hdB]
  rw [commute_iff_eq, hA_eq, hB_eq]
  have hdiag_comm : diagonal dA * diagonal dB = diagonal dB * diagonal dA := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
  calc (Q * diagonal dA * Qᵀ) * (Q * diagonal dB * Qᵀ)
      = Q * diagonal dA * (Qᵀ * Q) * diagonal dB * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (diagonal dA * diagonal dB) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * (diagonal dB * diagonal dA) * Qᵀ := by rw [hdiag_comm]
    _ = Q * diagonal dB * (Qᵀ * Q) * diagonal dA * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Q * diagonal dB * Qᵀ) * (Q * diagonal dA * Qᵀ) := by simp only [Matrix.mul_assoc]

/-- Indexed-family version of simultaneous orthogonal diagonalization for pairwise commuting real
symmetric matrices (the index type `ι` need not be finite). -/
theorem exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute {n ι : Type*}
    [Fintype n] [DecidableEq n] (F : ι → Matrix n n ℝ)
    (hSymm : ∀ r : ι, (F r).IsSymm) (hcomm : Pairwise fun r s ↦ Commute (F r) (F s)) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ r : ι, ∃ d : n → ℝ, Qᵀ * F r * Q = diagonal d := by
  have hSymmSet : ∀ A ∈ Set.range F, A.IsSymm := by
    rintro _ ⟨r, rfl⟩; exact hSymm r
  have hcommSet : (Set.range F).Pairwise Commute := by
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hne
    exact hcomm fun h ↦ hne (congrArg F h)
  obtain ⟨Q, hQ, hdiag⟩ :=
    exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymmSet hcommSet
  exact ⟨Q, hQ, fun r ↦ hdiag (F r) ⟨r, rfl⟩⟩

/-- Two-matrix characterization of simultaneous orthogonal diagonalizability for real symmetric
matrices `A, B`. -/
theorem exists_mem_orthogonalGroup_diagonal_pair_iff_commute {n : Type*}
    [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∃ Q ∈ orthogonalGroup n ℝ, ∃ dA dB : n → ℝ,
      Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB) ↔ Commute A B := by
  have hSymm : ∀ M ∈ ({A, B} : Set (Matrix n n ℝ)), M.IsSymm := by
    rintro M (rfl | rfl) <;> assumption
  have hiff := exists_mem_orthogonalGroup_forall_diagonal_iff_pairwise_commute hSymm
  have hpair : ({A, B} : Set (Matrix n n ℝ)).Pairwise Commute ↔ Commute A B := by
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

/-- Column-eigenvector and spectral reconstruction form of simultaneous orthogonal diagonalization
for a pairwise commuting set of real symmetric matrices. -/
theorem exists_orthonormal_eigenvectors_of_isSymm_commute {n : Type*}
    [Fintype n] [DecidableEq n] {ℱ : Set (Matrix n n ℝ)}
    (hSymm : ∀ A ∈ ℱ, A.IsSymm) (hcomm : ℱ.Pairwise Commute) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∀ A ∈ ℱ, ∃ d : n → ℝ,
      A = Q * diagonal d * Qᵀ ∧ ∀ j : n, A *ᵥ (fun i ↦ Q i j) = d j • (fun i ↦ Q i j) := by
  obtain ⟨Q, hQ, hdiag⟩ := exists_mem_orthogonalGroup_forall_diagonal_of_isSymm_commute hSymm hcomm
  have hQQ : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  refine ⟨Q, hQ, fun A hA ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdiag A hA
  have hA_eq : A = Q * diagonal d * Qᵀ := by
    calc A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal d * Qᵀ := by rw [hd]
  refine ⟨d, hA_eq, fun j ↦ ?_⟩
  have hmul : A * Q = Q * diagonal d := by
    calc A * Q = (Q * diagonal d * Qᵀ) * Q := by rw [hA_eq]
      _ = Q * diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal d := by rw [(mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.mul_one]
  ext i
  have hij := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hij
  simpa [mulVec, dotProduct, mul_comm] using hij

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2` -/

/-- Positive `Fin 2` witness: two non-diagonal commuting symmetric matrices are simultaneously
orthogonally diagonalizable. -/
theorem simultaneousSymmDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    A.IsSymm ∧ B.IsSymm ∧ Commute A B ∧
      ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, ∃ dA dB : Fin 2 → ℝ,
        Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB := by
  intro A B
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcomm : Commute A B := by
    rw [commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply]
  exact ⟨hA, hB, hcomm, (exists_mem_orthogonalGroup_diagonal_pair_iff_commute hA hB).mpr hcomm⟩

/-- Negative `Fin 2` witness: two non-commuting symmetric matrices are not simultaneously
orthogonally diagonalizable. -/
theorem not_simultaneousSymmDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    A.IsSymm ∧ B.IsSymm ∧ ¬ Commute A B ∧
      ¬ ∃ Q ∈ orthogonalGroup (Fin 2) ℝ, ∃ dA dB : Fin 2 → ℝ,
        Qᵀ * A * Q = diagonal dA ∧ Qᵀ * B * Q = diagonal dB := by
  intro A B
  have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hnc : ¬ Commute A B := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [A, B, Matrix.mul_apply] at h01
  exact ⟨hA, hB, hnc, mt (exists_mem_orthogonalGroup_diagonal_pair_iff_commute hA hB).mp hnc⟩

end Matrix
