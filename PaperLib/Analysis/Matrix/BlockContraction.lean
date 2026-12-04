module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.RowCol

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# Block Positive Semidefinite Contraction Characterization

Complex and real block positive-semidefinite matrix characterization via square-root contractions
(Horn–Johnson Theorem 7.7.9) over any `[RCLike 𝕜]`, built on the Hermitian Moore–Penrose
pseudoinverse (`PaperLib.Analysis.Matrix.SpectralPseudoinverse`) and the Schur-complement
contraction equivalence (`PaperLib.Analysis.Matrix.OrthogonalProcrustes`):

1. **Gram-factor block contraction**: if `fromBlocks (L * Lᴴ) B Bᴴ (M * Mᴴ)` is positive
   semidefinite, then `B = L * P * Mᴴ` for a contraction `P` (`‖P‖ ≤ 1` in
   `Matrix.Norms.L2Operator`).
2. **Square-root contraction factorization (`Horn–Johnson`)**: `fromBlocks A B Bᴴ C` is positive
   semidefinite if and only if `A` and `C` are positive semidefinite and
   `B = CFC.sqrt A * X * CFC.sqrt C` for some contraction `X` (`‖X‖ ≤ 1`).
3. **Rank-one vector-block PSD corollary**: for any positive-semidefinite `D` and vector `h`,
   the bordered block matrix `fromBlocks D (replicateCol Unit (D *ᵥ h)) ... (star h ⬝ᵥ D *ᵥ h)`
   is positive semidefinite.
4. **Non-vacuity & sharpness witnesses (`Fin 2`)**: a non-degenerate complex witness with singular
   nonzero `A`, nonsingular `C`, `B ≠ 0`, and `0 < ‖X‖ ≤ 1`, and a sharpness witness with
   `‖X‖ > 1` where `fromBlocks A B Bᴴ C` fails to be positive semidefinite.

## Main declarations

* `Matrix.exists_contraction_of_posSemidef_fromBlocks`
* `Matrix.posSemidef_fromBlocks_of_exists_contraction_sqrt`
* `Matrix.posSemidef_fromBlocks_iff_exists_contraction_sqrt`
* `Matrix.posSemidef_fromBlocks_cfc_sqrt_mulVec`
* `Matrix.exists_posSemidef_fromBlocks_contraction_fin_two`
* `Matrix.exists_not_posSemidef_fromBlocks_contraction_gt_one_fin_two`

## Source correspondence

* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed., Cambridge University Press, 2012),
  Theorem 7.7.9.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

section BlockContraction

open scoped Matrix.Norms.L2Operator

/-- **Gram-factor block contraction factorization**: if `fromBlocks (L * Lᴴ) B Bᴴ (M * Mᴴ)` is
positive semidefinite for arbitrary rectangular matrices `L, M` over an `RCLike` field, then
there exists an `ℓ²` contraction `P` (`‖P‖ ≤ 1`) such that `B = L * P * Mᴴ`. -/
theorem exists_contraction_of_posSemidef_fromBlocks {𝕜 m n p q : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [Finite p] [Fintype q] [DecidableEq q]
    (L : Matrix m n 𝕜) (M : Matrix p q 𝕜) {B : Matrix m p 𝕜}
    (h : (fromBlocks (L * Lᴴ) B Bᴴ (M * Mᴴ)).PosSemidef) :
    ∃ P : Matrix n q 𝕜, ‖P‖ ≤ 1 ∧ B = L * P * Mᴴ := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite p
  classical
  set S₁ : Matrix m m 𝕜 := L * Lᴴ
  set S₂ : Matrix p p 𝕜 := M * Mᴴ
  set S₁i : Matrix m m 𝕜 := S₁.hermitianPseudoInverse
  set S₂i : Matrix p p 𝕜 := S₂.hermitianPseudoInverse
  have hS₁iH : S₁iᴴ = S₁i := (isHermitian_hermitianPseudoInverse S₁).eq
  have hS₂iH : S₂iᴴ = S₂i := (isHermitian_hermitianPseudoInverse S₂).eq
  have hpen₁ : S₁i * S₁ * S₁i = S₁i := hermitianPseudoInverse_mul_self_mul S₁
  have hpen₂ : S₂i * S₂ * S₂i = S₂i := hermitianPseudoInverse_mul_self_mul S₂
  have h11 := posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁.mp h
  have h22 := posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂.mp h
  have hS₁B : S₁ * S₁i * B = B := by
    have hker := h11.2.1
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hker
    exact hker.symm
  have hBS₂ : B * S₂i * S₂ = B := by
    have hker := h22.2.1
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hker
    calc
      B * S₂i * S₂ = B * (S₂i * S₂) := by simp only [Matrix.mul_assoc]
      _ = B * (S₂ * S₂i) := by rw [(commute_hermitianPseudoInverse S₂).eq]
      _ = B := hker.symm
  let P : Matrix n q 𝕜 := Lᴴ * S₁i * B * S₂i * M
  refine ⟨P, ?_, ?_⟩
  · rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    set Q : Matrix q q 𝕜 := Mᴴ * S₂i * M
    have hQH : Qᴴ = Q := by
      simp [Q, Matrix.conjTranspose_mul, hS₂iH, Matrix.mul_assoc]
    have hQQ : Q * Q = Q := by
      calc
        Q * Q = Mᴴ * (S₂i * S₂ * S₂i) * M := by simp only [Q, S₂, Matrix.mul_assoc]
        _ = Q := by rw [hpen₂]
    have hproj : (1 - Q).PosSemidef := by
      have heq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
        rw [conjTranspose_sub, conjTranspose_one, hQH, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hQQ]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
      rw [← heq]
      exact posSemidef_conjTranspose_mul_self (1 - Q)
    have hPhP : Pᴴ * P = Mᴴ * S₂i * Bᴴ * S₁i * B * S₂i * M := by
      have hPh : Pᴴ = Mᴴ * S₂i * Bᴴ * S₁i * L := by
        simp [P, Matrix.conjTranspose_mul, hS₁iH, hS₂iH, Matrix.mul_assoc]
      calc
        Pᴴ * P = Mᴴ * S₂i * Bᴴ * (S₁i * S₁ * S₁i) * B * S₂i * M := by
          rw [hPh]
          simp only [P, S₁, Matrix.mul_assoc]
        _ = Mᴴ * S₂i * Bᴴ * S₁i * B * S₂i * M := by rw [hpen₁]
    have hconj : (Q - Pᴴ * P).PosSemidef := by
      have heq : (Mᴴ * S₂i) * (S₂ - Bᴴ * S₁i * B) * (Mᴴ * S₂i)ᴴ = Q - Pᴴ * P := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, hS₂iH, Matrix.mul_sub,
          Matrix.sub_mul, hPhP, show (Mᴴ * S₂i) * S₂ * (S₂i * M) = Q by
            calc
              (Mᴴ * S₂i) * S₂ * (S₂i * M) = Mᴴ * (S₂i * S₂ * S₂i) * M := by
                simp only [Matrix.mul_assoc]
              _ = Q := by rw [hpen₂]]
        simp only [Matrix.mul_assoc]
      rw [← heq]
      exact h11.2.2.mul_mul_conjTranspose_same (Mᴴ * S₂i)
    rw [show (1 : Matrix q q 𝕜) - Pᴴ * P = (1 - Q) + (Q - Pᴴ * P) by abel]
    exact hproj.add hconj
  · calc
      B = (S₁ * S₁i * B) * S₂i * S₂ := by rw [hS₁B, hBS₂]
      _ = L * P * Mᴴ := by simp only [S₁, S₂, P, Matrix.mul_assoc]

section
local instance instNonUnitalCFCBlockContraction {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

private lemma sqrt_conjTranspose_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  classical
  exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

/-- **Sufficient condition for block positive semidefiniteness**: if `A` and `C` are positive
semidefinite and `B = CFC.sqrt A * X * CFC.sqrt C` for an `ℓ²` contraction `X` (`‖X‖ ≤ 1`), then
`fromBlocks A B Bᴴ C` is positive semidefinite. -/
theorem posSemidef_fromBlocks_of_exists_contraction_sqrt {𝕜 m p : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix m m 𝕜} {B : Matrix m p 𝕜} {C : Matrix p p 𝕜}
    (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hX : ∃ X : Matrix m p 𝕜, ‖X‖ ≤ 1 ∧ B = CFC.sqrt A * X * CFC.sqrt C) :
    (fromBlocks A B Bᴴ C).PosSemidef := by
  classical
  obtain ⟨X, hX_norm, rfl⟩ := hX
  let SA : Matrix m m 𝕜 := CFC.sqrt A
  let SC : Matrix p p 𝕜 := CFC.sqrt C
  have hSAH : SAᴴ = SA := sqrt_conjTranspose_eq A
  have hSCH : SCᴴ = SC := sqrt_conjTranspose_eq C
  have hSA2 : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSC2 : SC * SC = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  let D : Matrix (m ⊕ p) (m ⊕ p) 𝕜 := fromBlocks SA 0 0 SC
  have hDH : Dᴴ = D := by
    simp [D, fromBlocks_conjTranspose, conjTranspose_zero, hSAH, hSCH]
  have hmid : (fromBlocks (1 : Matrix m m 𝕜) X Xᴴ (1 : Matrix p p 𝕜)).PosSemidef :=
    (posSemidef_fromBlocks_one_conjTranspose_iff_l2_opNorm_le_one X).mpr hX_norm
  have hfac : D * fromBlocks (1 : Matrix m m 𝕜) X Xᴴ (1 : Matrix p p 𝕜) * Dᴴ =
      fromBlocks A (SA * X * SC) (SA * X * SC)ᴴ C := by
    rw [hDH]
    simp only [D, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, hSA2, hSC2, conjTranspose_mul, hSAH, hSCH, Matrix.mul_assoc]
  rw [← hfac]
  exact hmid.mul_mul_conjTranspose_same D

/-- **Block positive semidefinite contraction characterization** over an `RCLike` field:
`fromBlocks A B Bᴴ C` is positive semidefinite if and only if `A` and `C` are positive
semidefinite and `B = CFC.sqrt A * X * CFC.sqrt C` for some `ℓ²` contraction `X` (`‖X‖ ≤ 1`). -/
theorem posSemidef_fromBlocks_iff_exists_contraction_sqrt {𝕜 m p : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix m m 𝕜} {B : Matrix m p 𝕜} {C : Matrix p p 𝕜} :
    (fromBlocks A B Bᴴ C).PosSemidef ↔
      A.PosSemidef ∧ C.PosSemidef ∧
        ∃ X : Matrix m p 𝕜, ‖X‖ ≤ 1 ∧ B = CFC.sqrt A * X * CFC.sqrt C := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨hA, hC, hX⟩ ↦
    posSemidef_fromBlocks_of_exists_contraction_sqrt hA hC hX⟩
  have hA : A.PosSemidef := by
    convert h.submatrix Sum.inl using 1
    ext i j
    simp
  have hC : C.PosSemidef := by
    convert h.submatrix Sum.inr using 1
    ext i j
    simp
  have hSA : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
    rw [sqrt_conjTranspose_eq A]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSC : CFC.sqrt C * (CFC.sqrt C)ᴴ = C := by
    rw [sqrt_conjTranspose_eq C]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  obtain ⟨X, hX_norm, hB⟩ := exists_contraction_of_posSemidef_fromBlocks (CFC.sqrt A) (CFC.sqrt C)
    (show (fromBlocks (CFC.sqrt A * (CFC.sqrt A)ᴴ) B Bᴴ
      (CFC.sqrt C * (CFC.sqrt C)ᴴ)).PosSemidef by rwa [hSA, hSC])
  refine ⟨hA, hC, X, hX_norm, ?_⟩
  simpa only [sqrt_conjTranspose_eq C] using hB

end

end BlockContraction

section RankOneCorollary

open scoped Matrix.Norms.L2Operator in
/-- **Rank-one vector block positive semidefinite corollary**: for any positive-semidefinite
matrix `D` over an `RCLike` field and any vector `h`, the bordered block matrix with off-diagonal
column `D *ᵥ h` and bottom-right scalar entry `star h ⬝ᵥ D *ᵥ h` is positive semidefinite. -/
theorem posSemidef_fromBlocks_cfc_sqrt_mulVec {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {D : Matrix n n 𝕜} (hD : D.PosSemidef) (h : n → 𝕜) :
    (fromBlocks D (replicateCol Unit (D *ᵥ h)) (replicateCol Unit (D *ᵥ h))ᴴ
      (Matrix.of fun _ _ : Unit ↦ star h ⬝ᵥ D *ᵥ h)).PosSemidef := by
  classical
  let S : Matrix n n 𝕜 := CFC.sqrt D
  let v : n → 𝕜 := S *ᵥ h
  let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  let r : ℝ := ‖u‖
  have hSH : Sᴴ = S := sqrt_conjTranspose_eq D
  have hSS : S * S = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hDv : D *ᵥ h = S *ᵥ v := by
    rw [← hSS, mulVec_mulVec]
  have hstar_v : star h ᵥ* S = star v := by
    ext i
    simp only [v, vecMul, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (S i j) = S j i := by
      simpa only [conjTranspose_apply] using congrFun (congrFun hSH j) i
    rw [hij, mul_comm]
  have hvv : star v ⬝ᵥ v = ((r ^ 2 : ℝ) : 𝕜) := by
    calc
      star v ⬝ᵥ v = ∑ i : n, ((‖v i‖ ^ 2 : ℝ) : 𝕜) := by
          simp only [dotProduct, Pi.star_apply, ← starRingEnd_apply, RCLike.conj_mul,
            ← RCLike.ofReal_pow]
      _ = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
          simp only [← RCLike.ofReal_sum]
      _ = ((r ^ 2 : ℝ) : 𝕜) := by
          congr 1
          simpa [r, u] using (EuclideanSpace.norm_sq_eq u).symm
  have hquad : star h ⬝ᵥ D *ᵥ h = ((r ^ 2 : ℝ) : 𝕜) := by
    calc
      star h ⬝ᵥ D *ᵥ h = star h ⬝ᵥ (S *ᵥ v) := by rw [hDv]
      _ = (star h ᵥ* S) ⬝ᵥ v := (dotProduct_mulVec (star h) S v)
      _ = star v ⬝ᵥ v := by rw [hstar_v]
      _ = ((r ^ 2 : ℝ) : 𝕜) := hvv
  let C : Matrix Unit Unit 𝕜 := Matrix.of fun _ _ : Unit ↦ star h ⬝ᵥ D *ᵥ h
  let R : Matrix Unit Unit 𝕜 := r • (1 : Matrix Unit Unit 𝕜)
  have hR_psd : R.PosSemidef := PosSemidef.one.smul (norm_nonneg u)
  have hRR : R ^ 2 = C := by
    rw [pow_two]
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    ext i j
    simp [C, hquad, Subsingleton.elim i j, RCLike.real_smul_eq_coe_mul, pow_two]
  have hC_psd : C.PosSemidef := by
    rw [← hRR, pow_two]
    have hRH : Rᴴ = R := by
      simp [R, conjTranspose_smul, conjTranspose_one]
    simpa only [hRH] using posSemidef_conjTranspose_mul_self R
  have hsqrtC : CFC.sqrt C = R := by
    rw [← hRR]
    exact CFC.sqrt_sq R hR_psd.nonneg
  let a : n → 𝕜 := ((r⁻¹ : ℝ) : 𝕜) • v
  let X : Matrix n Unit 𝕜 := replicateCol Unit a
  refine posSemidef_fromBlocks_iff_exists_contraction_sqrt.mpr ⟨hD, hC_psd, X, ?_, ?_⟩
  · rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    by_cases hr : r = 0
    · have ha0 : a = 0 := by simp [a, hr]
      have hX0 : X = 0 := by simp [X, ha0]
      rw [hX0, conjTranspose_zero, Matrix.mul_zero, sub_zero]
      exact PosSemidef.one
    · have hnorm_a : star a ⬝ᵥ a = 1 := by
        calc
          star a ⬝ᵥ a = (star ((r⁻¹ : ℝ) : 𝕜) * ((r⁻¹ : ℝ) : 𝕜)) * (star v ⬝ᵥ v) := by
            simp only [a, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            ring
          _ = (((r⁻¹ : ℝ) ^ 2 : ℝ) : 𝕜) * ((r ^ 2 : ℝ) : 𝕜) := by
            rw [hvv, ← starRingEnd_apply, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← pow_two]
          _ = 1 := by
            rw [← RCLike.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hr, one_pow, RCLike.ofReal_one]
      have hXhX : Xᴴ * X = 1 := by
        ext i j
        simp only [X, conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply, hnorm_a,
          Matrix.one_apply, Subsingleton.elim i j, ↓reduceIte]
      rw [hXhX, sub_self]
      exact PosSemidef.zero
  · rw [hsqrtC]
    by_cases hr : r = 0
    · have hu0 : u = 0 := norm_eq_zero.mp hr
      have hv0 : v = 0 := by
        ext i
        simpa [u] using congrFun (congrArg WithLp.ofLp hu0) i
      have hDv0 : D *ᵥ h = 0 := by
        rw [hDv, hv0, mulVec_zero]
      simp [R, X, a, hr, hDv0]
    · symm
      calc
        S * X * R = r • (S * replicateCol Unit (((r⁻¹ : ℝ) : 𝕜) • v)) := by
          simp [R, X, a, Matrix.mul_smul]
        _ = r • replicateCol Unit (S *ᵥ (((r⁻¹ : ℝ) : 𝕜) • v)) := by
          rw [← replicateCol_mulVec]
        _ = replicateCol Unit (r • (S *ᵥ (((r⁻¹ : ℝ) : 𝕜) • v))) := by
          rw [replicateCol_smul]
        _ = replicateCol Unit (((r : 𝕜) * ((r⁻¹ : ℝ) : 𝕜)) • (S *ᵥ v)) := by
          rw [mulVec_smul, ← IsScalarTower.smul_assoc, RCLike.real_smul_eq_coe_mul]
        _ = replicateCol Unit (D *ᵥ h) := by
          have hrk : (r : 𝕜) * ((r⁻¹ : ℝ) : 𝕜) = 1 := by
            rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hr, RCLike.ofReal_one]
          rw [hrk, one_smul, hDv]

end RankOneCorollary

section FinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- **Non-degenerate complex `2 × 2` block contraction witness**: exhibits a singular nonzero
rank-1 complex positive-semidefinite matrix `A` (`A.det = 0`, `A ≠ 0`), a nonsingular complex
matrix `C` (`C.det ≠ 0`), a nonzero off-diagonal block `B ≠ 0`, and an explicit strict contraction
`X` with `0 < ‖X‖ ≤ 1` satisfying `B = CFC.sqrt A * X * CFC.sqrt C` and
`(fromBlocks A B Bᴴ C).PosSemidef`. -/
theorem exists_posSemidef_fromBlocks_contraction_fin_two :
    ∃ (A B C X : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ C.PosSemidef ∧ A.det = 0 ∧ A ≠ 0 ∧ C.det ≠ 0 ∧ B ≠ 0 ∧
        0 < ‖X‖ ∧ ‖X‖ ≤ 1 ∧ B = CFC.sqrt A * X * CFC.sqrt C ∧
        (fromBlocks A B Bᴴ C).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let SA : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else Complex.I) else (if j = 0 then -Complex.I else 1)
  have hSA_eq : SA = Lᴴ * L := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SA, L, Matrix.mul_apply, conjTranspose_apply]
  have hSA_psd : SA.PosSemidef := hSA_eq ▸ posSemidef_conjTranspose_mul_self L
  let A : Matrix (Fin 2) (Fin 2) ℂ := SA * SA
  have hSA_sq : A = (2 : ℂ) • SA := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, SA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  have hA_psd : A.PosSemidef := by
    rw [hSA_sq]
    change ((2 : ℝ) • SA).PosSemidef
    exact hSA_psd.smul (by norm_num)
  have hsqrtA : CFC.sqrt A = SA := by
    rw [show A = SA ^ 2 from (pow_two SA).symm]
    exact CFC.sqrt_sq SA hSA_psd.nonneg
  let SC : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(1 : ℂ), 2] : Fin 2 → ℂ)
  have hSC_psd : SC.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  let C : Matrix (Fin 2) (Fin 2) ℂ := SC * SC
  have hC_psd : C.PosSemidef := by
    have hSC_herm : SCᴴ = SC := hSC_psd.isHermitian.eq
    rw [show C = SCᴴ * SC by rw [hSC_herm]]
    exact posSemidef_conjTranspose_mul_self SC
  have hsqrtC : CFC.sqrt C = SC := by
    rw [show C = SC ^ 2 from (pow_two SC).symm]
    exact CFC.sqrt_sq SC hSC_psd.nonneg
  let X : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (![((2 : ℝ)⁻¹ : ℂ) * Complex.I, ((2 : ℝ)⁻¹ : ℂ)] : Fin 2 → ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := CFC.sqrt A * X * CFC.sqrt C
  have hX_norm : ‖X‖ = (2 : ℝ)⁻¹ := by
    dsimp only [X]
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp
    · calc
        (2 : ℝ)⁻¹ = ‖(![((2 : ℝ)⁻¹ : ℂ) * Complex.I, ((2 : ℝ)⁻¹ : ℂ)] : Fin 2 → ℂ) 1‖ := by
          simp
        _ ≤ ‖(![((2 : ℝ)⁻¹ : ℂ) * Complex.I, ((2 : ℝ)⁻¹ : ℂ)] : Fin 2 → ℂ)‖ :=
          norm_le_pi_norm _ 1
  have hA_det : A.det = 0 := by
    simp [Matrix.det_fin_two, hSA_sq, SA]
    ring_nf
    simp [Complex.I_sq]
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [hSA_sq, SA] at h00
  have hC_det : C.det ≠ 0 := by
    simp [C, SC]
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [B, hsqrtA, hsqrtC, Matrix.mul_apply, Fin.sum_univ_two, SA, SC, X,
      Matrix.diagonal_apply, Matrix.of_apply] at h00
    have h00im := congrArg Complex.im h00
    norm_num at h00im
  exact ⟨A, B, C, X, hA_psd, hC_psd, hA_det, hA_ne, hC_det, hB_ne,
    by rw [hX_norm]; norm_num, by rw [hX_norm]; norm_num, rfl,
    posSemidef_fromBlocks_of_exists_contraction_sqrt hA_psd hC_psd
      ⟨X, by rw [hX_norm]; norm_num, rfl⟩⟩

/-- **Complex `2 × 2` sharpness witness**: exhibits positive-semidefinite matrices `A, C` and
`X` with `‖X‖ > 1` such that `B = CFC.sqrt A * X * CFC.sqrt C ≠ 0` yet `fromBlocks A B Bᴴ C`
fails to be positive semidefinite. -/
theorem exists_not_posSemidef_fromBlocks_contraction_gt_one_fin_two :
    ∃ (A B C X : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ C.PosSemidef ∧ B ≠ 0 ∧ 1 < ‖X‖ ∧
        B = CFC.sqrt A * X * CFC.sqrt C ∧ ¬ (fromBlocks A B Bᴴ C).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let SA : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else Complex.I) else (if j = 0 then -Complex.I else 2)
  have hSA_eq : SA = 1 + Lᴴ * L := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SA, L, Matrix.mul_apply, conjTranspose_apply] <;> norm_num
  have hSA_psd : SA.PosSemidef := hSA_eq ▸ PosSemidef.one.add (posSemidef_conjTranspose_mul_self L)
  let A : Matrix (Fin 2) (Fin 2) ℂ := SA * SA
  have hA_psd : A.PosSemidef := by
    have hSAH : SAᴴ = SA := hSA_psd.isHermitian.eq
    rw [show A = SAᴴ * SA by rw [hSAH]]
    exact posSemidef_conjTranspose_mul_self SA
  have hsqrtA : CFC.sqrt A = SA := by
    rw [show A = SA ^ 2 from (pow_two SA).symm]
    exact CFC.sqrt_sq SA hSA_psd.nonneg
  let C : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hC_psd : C.PosSemidef := PosSemidef.one
  have hsqrtC : CFC.sqrt C = 1 := CFC.sqrt_one
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(2 : ℂ) * Complex.I, 1] : Fin 2 → ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := CFC.sqrt A * X * CFC.sqrt C
  have hX_norm : ‖X‖ = 2 := by
    dsimp only [X]
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · calc
        (2 : ℝ) = ‖(![(2 : ℂ) * Complex.I, 1] : Fin 2 → ℂ) 0‖ := by norm_num
        _ ≤ ‖(![(2 : ℂ) * Complex.I, 1] : Fin 2 → ℂ)‖ := norm_le_pi_norm _ 0
  have hB_ne : B ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp only [B, hsqrtA, hsqrtC, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two, SA, X,
      Matrix.diagonal_apply, Matrix.of_apply] at h00
    have h00im := congrArg Complex.im h00
    norm_num at h00im
  have hSA_unit : IsUnit SA := by
    rw [isUnit_iff_isUnit_det]
    have hdet : SA.det = 3 := by
      simp [SA, Matrix.det_fin_two]
      norm_num
    rw [hdet]
    norm_num
  refine ⟨A, B, C, X, hA_psd, hC_psd, hB_ne, by rw [hX_norm]; norm_num, rfl, fun hpsd ↦ ?_⟩
  obtain ⟨Y, hY_norm, hBY⟩ :=
    (posSemidef_fromBlocks_iff_exists_contraction_sqrt.mp hpsd).2.2
  have hXY : SA * X = SA * Y := by
    simpa only [B, hsqrtA, hsqrtC, Matrix.mul_one] using hBY
  have hX_eq_Y : X = Y := by
    have hinv := congrArg (fun M ↦ SA⁻¹ * M) hXY
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul SA ((isUnit_iff_isUnit_det SA).mp hSA_unit),
      Matrix.one_mul] using hinv
  rw [← hX_eq_Y, hX_norm] at hY_norm
  norm_num at hY_norm

end FinTwoWitnesses

end Matrix

end
