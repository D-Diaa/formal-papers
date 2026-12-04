module

public import PaperLib.Probability.Concentration.RidgeLeverageNystrom.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Ridge Leverage Scores, Effective Dimension, and Nyström Spectral-Tail Bounds

For a real positive semidefinite matrix `K : Matrix n n ℝ` and regularization parameter `lam > 0`,
this module (building on `PaperLib.Probability.Concentration.RidgeLeverageNystrom.Basic`)
develops ridge-leverage Nyström spectral and trace error guarantees,
dimension-free eigenvalue-tail bounds, exact recovery bounds, and finite witnesses.

## Main declarations

- **Deterministic Nyström error bridges**:
  `Matrix.ridgeLeverage_nystrom_opNorm_le_of_le_sum`,
  `Matrix.ridgeLeverage_nystrom_trace_le_of_le_sum`.
- **Randomized ridge-leverage Nyström bounds and exact recovery**:
  `Matrix.probReal_ridgeLeverage_nystrom_trace_le`,
  `Matrix.probReal_kernelRidgeLeveragePMF_nystrom_trace_le`, `Matrix.ne_zero_of_tailSum_pos`,
  `Matrix.probReal_ridgeLeverage_nystrom_eigenTail_le`,
  `Matrix.probReal_ridgeLeverage_nystrom_eigenTail_of_ge_log`,
  `Matrix.posEigenBasisMatrix`, `Matrix.posEigenBasisMatrix_transpose_mul_self`,
  `Matrix.range_toEuclideanLin_posEigenBasisMatrix`,
  `Matrix.probReal_ridgeLeverage_nystrom_exact_of_tailSum_eq_zero`,
  `Matrix.probReal_ridgeLeverage_nystrom_exact_of_ge_log`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.ridgeLeverage_eigenTail_witness_fin_two`,
  `Matrix.nystrom_duplicate_and_small_sample_witness_fin_two`,
  `Matrix.nystrom_lam_zero_failure_witness_fin_two`,
  `Matrix.nystrom_exact_recovery_witness_fin_three`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 4. Randomized Ridge-Leverage Nyström Bounds and Exact Recovery -/

section RidgeLeverageNystrom

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Deterministic spectral-norm Nyström error bridge**: if
`K * (K + lam • 1)⁻¹ - ε • 1 ≤ ∑ t, ridgeLeverageSummand ...` with `0 ≤ ε < 1`, then
`‖K - nystromMatrix K ω‖ ≤ (ε / (1 - ε)) * lam`. -/
theorem ridgeLeverage_nystrom_opNorm_le_of_le_sum {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0) {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {ω : Fin m → n}
    (hle : K * (K + lam • (1 : Matrix n n ℝ))⁻¹ - ε • (1 : Matrix n n ℝ) ≤
      ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) :
    ‖K - nystromMatrix K ω‖ ≤ (ε / (1 - ε)) * lam := by
  set Φ := ridgeNormalizedSqrt K lam
  set S := sampleSelectMatrix ω
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun t : Fin m ↦
    ((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹
  set H := CFC.sqrt (K + lam • (1 : Matrix n n ℝ))
  have hH_herm : H.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hH_sq : H * H = K + lam • (1 : Matrix n n ℝ) :=
    CFC.sqrt_mul_sqrt_self _ (posDef_add_smul_one hK hlam).posSemidef.nonneg
  have hHΦ : H * Φ = CFC.sqrt K := sqrt_add_smul_one_mul_ridgeNormalizedSqrt hK hlam
  have hΦH : Φ * H = CFC.sqrt K := ridgeNormalizedSqrt_mul_sqrt_add_smul_one hK hlam
  have hconjH : H * (K * (K + lam • (1 : Matrix n n ℝ))⁻¹ - ε • (1 : Matrix n n ℝ)) * H ≤
      H * (Φ * S * D * Sᵀ * Φ) * H := by
    rw [Matrix.le_iff]
    have hdiff := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same H
    rw [hH_herm.eq, Matrix.mul_sub, Matrix.sub_mul,
      sum_ridgeLeverageSummand_eq_mul_diagonal_mul hK hlam hK_ne m ω] at hdiff
    exact hdiff
  have hLHS : H * (K * (K + lam • (1 : Matrix n n ℝ))⁻¹ - ε • (1 : Matrix n n ℝ)) * H =
      K - ε • (K + lam • (1 : Matrix n n ℝ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hH_sq,
      ← ridgeNormalizedSqrt_mul_self hK hlam, ← Matrix.mul_assoc H Φ, Matrix.mul_assoc (H * Φ),
      hHΦ, hΦH, CFC.sqrt_mul_sqrt_self K hK.nonneg]
  have hRHS : H * (Φ * S * D * Sᵀ * Φ) * H = (CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ := by
    have hST : (CFC.sqrt K)ᵀ = CFC.sqrt K := by
      rw [← conjTranspose_eq_transpose_of_trivial,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq]
    calc H * (Φ * S * D * Sᵀ * Φ) * H
        = (H * Φ * S) * D * (Sᵀ * (Φ * H)) := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ := by rw [hHΦ, hΦH, transpose_mul, hST]
  rw [hLHS, hRHS] at hconjH
  set Q := (1 : Matrix n n ℝ) - nystromSqrtProj K ω
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub (isHermitian_nystromSqrtProj K ω)
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      nystromSqrtProj_mul_self]
    abel
  have hQS : Q * (CFC.sqrt K * S) = 0 := by
    simp only [Q, S, Matrix.sub_mul, Matrix.one_mul, nystromSqrtProj_mul_sqrt_sampleSelectMatrix,
      sub_self]
  have hQST : (CFC.sqrt K * S)ᵀ * Q = 0 := by
    have hq : Qᵀ = Q := by rw [← conjTranspose_eq_transpose_of_trivial, hQ_herm.eq]
    rw [← hq, ← transpose_mul, hQS, transpose_zero]
  have hconjQ : Q * (K - ε • (K + lam • (1 : Matrix n n ℝ))) * Q ≤ 0 := by
    have hdiff := (Matrix.le_iff.mp hconjH).conjTranspose_mul_mul_same Q
    rw [hQ_herm.eq] at hdiff
    have hzero : Q * ((CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ) * Q = 0 := by
      calc Q * ((CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ) * Q
          = (Q * (CFC.sqrt K * S)) * D * ((CFC.sqrt K * S)ᵀ * Q) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQS, Matrix.zero_mul, Matrix.zero_mul]
    have hsub_eq : Q * ((CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ -
          (K - ε • (K + lam • (1 : Matrix n n ℝ)))) * Q =
        -(Q * (K - ε • (K + lam • (1 : Matrix n n ℝ))) * Q) := by
      calc Q * ((CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ -
            (K - ε • (K + lam • (1 : Matrix n n ℝ)))) * Q
          = Q * ((CFC.sqrt K * S) * D * (CFC.sqrt K * S)ᵀ) * Q -
              Q * (K - ε • (K + lam • (1 : Matrix n n ℝ))) * Q := by
                rw [Matrix.mul_sub Q, Matrix.sub_mul _ _ Q]
        _ = -(Q * (K - ε • (K + lam • (1 : Matrix n n ℝ))) * Q) := by rw [hzero, zero_sub]
    rw [hsub_eq] at hdiff
    rw [Matrix.le_iff, zero_sub]
    exact hdiff
  have hQKQ : (1 - ε) • (Q * K * Q) ≤ (ε * lam) • Q := by
    have hsimp : Q * (K - ε • (K + lam • (1 : Matrix n n ℝ))) * Q =
        (1 - ε) • (Q * K * Q) - (ε * lam) • Q := by
      rw [Matrix.mul_sub Q, Matrix.sub_mul _ _ Q, Matrix.mul_smul Q, Matrix.smul_mul _ _ Q,
        Matrix.mul_add Q, Matrix.add_mul _ _ Q, Matrix.mul_smul Q, Matrix.smul_mul _ _ Q,
        Matrix.mul_one Q, hQ_idem, smul_add, smul_smul, sub_smul, one_smul]
      abel
    rw [hsimp, Matrix.le_iff, zero_sub, neg_sub] at hconjQ
    exact hconjQ
  have hQ_le_one : Q ≤ (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff, show (1 : Matrix n n ℝ) - Q = nystromSqrtProj K ω by simp [Q],
      show nystromSqrtProj K ω = (nystromSqrtProj K ω)ᴴ * nystromSqrtProj K ω by
        rw [(isHermitian_nystromSqrtProj K ω).eq, nystromSqrtProj_mul_self]]
    exact posSemidef_conjTranspose_mul_self _
  have hQKQ_le_one : Q * K * Q ≤ ((ε / (1 - ε)) * lam) • (1 : Matrix n n ℝ) := by
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have hstep1 : (1 - ε) • (Q * K * Q) ≤ (ε * lam) • (1 : Matrix n n ℝ) :=
      hQKQ.trans (by
        rw [Matrix.le_iff, ← smul_sub]
        exact (Matrix.le_iff.mp hQ_le_one).smul (mul_nonneg hε0 hlam.le))
    rw [Matrix.le_iff] at hstep1 ⊢
    have hdiv := hstep1.smul (inv_nonneg.mpr h1e.le)
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1e.ne', one_smul,
      show (1 - ε)⁻¹ * (ε * lam) = (ε / (1 - ε)) * lam by ring] at hdiv
    exact hdiv
  set A := Q * CFC.sqrt K
  have hS : (CFC.sqrt K)ᴴ = CFC.sqrt K :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hAAH : A * Aᴴ = Q * K * Q := by
    simp only [A, conjTranspose_mul, hS, hQ_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt K), CFC.sqrt_mul_sqrt_self K hK.nonneg, ← Matrix.mul_assoc]
  have hAHA : Aᴴ * A = K - nystromMatrix K ω := by
    rw [sub_nystromMatrix_eq_sqrt_mul_one_sub_nystromSqrtProj_mul_sqrt hK ω]
    simp only [A, conjTranspose_mul, hS, hQ_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q, hQ_idem]
  have hnorm_AAH : ‖A * Aᴴ‖ ≤ (ε / (1 - ε)) * lam := by
    have hpsd : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
    rw [hAAH] at hpsd ⊢
    by_cases hn : Nonempty n
    · have : Nonempty n := hn
      have hsym := isHermitian_iff_isSymm.mp hpsd.isHermitian
      rw [hsym.norm_le_iff_lambdaMax_le, hsym.lambdaMax_le_iff_le_smul_one,
        hsym.neg.lambdaMax_le_iff_le_smul_one]
      refine ⟨hQKQ_le_one, ?_⟩
      rw [Matrix.le_iff, sub_neg_eq_add]
      exact (PosSemidef.one.smul (mul_nonneg (div_nonneg hε0 (sub_pos.mpr hε1).le) hlam.le)).add
        hpsd
    · have : IsEmpty n := not_nonempty_iff.mp hn
      rw [show Q * K * Q = 0 from Subsingleton.elim _ _, norm_zero]
      exact mul_nonneg (div_nonneg hε0 (sub_pos.mpr hε1).le) hlam.le
  have hnorm_eq : ‖K - nystromMatrix K ω‖ = ‖A * Aᴴ‖ := by
    rw [← hAHA, l2_opNorm_conjTranspose_mul_self]
    have h1 := l2_opNorm_conjTranspose_mul_self Aᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h1
    exact h1.symm
  exact hnorm_eq ▸ hnorm_AAH

private lemma card_filter_lt_le {N : ℕ} (S : ℕ) :
    (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < S)).card ≤ S := by
  have hinj : Set.InjOn (fun j : Fin N ↦ (j : ℕ))
      ↑(Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < S)) := fun _ _ _ _ h ↦ Fin.ext h
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (fun j : Fin N ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) hinj

private lemma sum_ite_le_eq_sum_filter_not {N : ℕ} (S : ℕ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if S ≤ (j : ℕ) then f j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < S), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ (j : ℕ) < S)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < S),
      (if S ≤ (j : ℕ) then f j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [not_le.mpr (Finset.mem_filter.mp hj).2]
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦
    ite_eq_left (not_lt.mp (Finset.mem_filter.mp hj).2)

/-- **Deterministic trace Nyström error bridge**: if
`K * (K + lam • 1)⁻¹ - ε • 1 ≤ ∑ t, ridgeLeverageSummand ...` with `0 ≤ ε < 1`, then for
every rank cutoff `S : ℕ`,
`(K - nystromMatrix K ω).trace ≤ S * ((ε / (1 - ε)) * lam) + tailSum S`. -/
theorem ridgeLeverage_nystrom_trace_le_of_le_sum {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0) {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (S : ℕ) {ω : Fin m → n}
    (hle : K * (K + lam • (1 : Matrix n n ℝ))⁻¹ - ε • (1 : Matrix n n ℝ) ≤
      ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) :
    (K - nystromMatrix K ω).trace ≤
      (S : ℝ) * ((ε / (1 - ε)) * lam) +
        ∑ j : Fin (Fintype.card n),
          if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0 := by
  set M := K - nystromMatrix K ω
  set r := (ε / (1 - ε)) * lam
  have hr0 : 0 ≤ r := mul_nonneg (div_nonneg hε0 (sub_pos.mpr hε1).le) hlam.le
  have hM_le_r : M ≤ r • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff]
    have hop := (posSemidef_sub_nystromMatrix hK ω).l2_opNorm_smul_one_sub_posSemidef
    have hdiff : ((r - ‖M‖) • (1 : Matrix n n ℝ)).PosSemidef :=
      PosSemidef.one.smul (sub_nonneg.mpr
        (ridgeLeverage_nystrom_opNorm_le_of_le_sum hK hlam hK_ne hε0 hε1 hle))
    simpa [M, sub_smul, add_sub_cancel] using hdiff.add hop
  have hM_le_K : M ≤ K := by
    rw [Matrix.le_iff, show K - M = nystromMatrix K ω by simp [M]]
    exact posSemidef_nystromMatrix hK ω
  set U : Matrix n n ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have htrace_eq : M.trace = ∑ j : Fin (Fintype.card n), (star U * M * U) (e j) (e j) := by
    have hU_mul : U * star U = 1 := by
      simpa only [U, Unitary.coe_star] using
        Unitary.coe_mul_star_self hK.isHermitian.eigenvectorUnitary
    have htr : M.trace = (star U * M * U).trace := by
      calc M.trace = (M * (U * star U)).trace := by rw [hU_mul, Matrix.mul_one]
        _ = (M * U * star U).trace := by rw [Matrix.mul_assoc]
        _ = (star U * M * U).trace := by rw [trace_mul_cycle]
    rw [htr, Matrix.trace]
    exact (Equiv.sum_comp e fun i ↦ (star U * M * U) i i).symm
  have hentry (j : Fin (Fintype.card n)) :
      (star U * M * U) (e j) (e j) =
        (hK.isHermitian.eigenvectorBasis (e j)).ofLp ⬝ᵥ
          M *ᵥ (hK.isHermitian.eigenvectorBasis (e j)).ofLp := by
    simp only [Matrix.mul_apply, dotProduct, mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hUa : (star U) (e j) a = (hK.isHermitian.eigenvectorBasis (e j)).ofLp a := by
      rw [Matrix.star_apply, star_trivial]; rfl
    have hUb : U b (e j) = (hK.isHermitian.eigenvectorBasis (e j)).ofLp b := rfl
    rw [hUa, hUb]; ring
  have hnorm1 (j : Fin (Fintype.card n)) :
      (hK.isHermitian.eigenvectorBasis (e j)).ofLp ⬝ᵥ
          (hK.isHermitian.eigenvectorBasis (e j)).ofLp = 1 := by
    have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hK.isHermitian.eigenvectorBasis (e j))
    rw [EuclideanSpace.inner_eq_star_dotProduct, hK.isHermitian.eigenvectorBasis.norm_eq_one,
      star_trivial] at hn
    simpa [dotProduct_comm] using hn
  have hle_r (j : Fin (Fintype.card n)) : (star U * M * U) (e j) (e j) ≤ r := by
    rw [hentry j]
    have hq := (Matrix.le_iff.mp hM_le_r).dotProduct_mulVec_nonneg
      (hK.isHermitian.eigenvectorBasis (e j)).ofLp
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, hnorm1 j, mul_one, sub_nonneg] at hq
    exact hq
  have hle_eig (j : Fin (Fintype.card n)) :
      (star U * M * U) (e j) (e j) ≤ hK.isHermitian.eigenvalues₀ j := by
    rw [hentry j]
    have hq := (Matrix.le_iff.mp hM_le_K).dotProduct_mulVec_nonneg
      (hK.isHermitian.eigenvectorBasis (e j)).ofLp
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] at hq
    rw [hK.isHermitian.mulVec_eigenvectorBasis (e j), dotProduct_smul, smul_eq_mul, hnorm1 j,
      mul_one, hK.isHermitian.eigenvalues_apply_equivOfCardEq] at hq
    exact hq
  rw [htrace_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S),
    sum_ite_le_eq_sum_filter_not S]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ hle_eig j)
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S),
        (star U * M * U) (e j) (e j)
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S), r :=
        Finset.sum_le_sum fun j _ ↦ hle_r j
    _ ≤ (S : ℝ) * r := by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_lt_le S)) hr0

omit [Fintype n] [DecidableEq n] in
private lemma nonempty_of_ne_zero {K : Matrix n n ℝ} (hK_ne : K ≠ 0) : Nonempty n := by
  by_contra h
  have : IsEmpty n := not_nonempty_iff.mp h
  exact hK_ne (Subsingleton.elim _ _)

private lemma probReal_ridgeLeverage_concentration [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ := kernelRidgeLeverageProductMeasure hK hlam hK_ne m
    let d_eff := ridgeEffectiveDim K lam
    μ.real {ω : Fin m → n | ε ≤ (K * (K + lam • (1 : Matrix n n ℝ))⁻¹ -
        ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω).lambdaMax} ≤
      2 * (d_eff + 1) * Real.exp (-3 * (m : ℝ) * ε ^ 2 / (14 * d_eff)) := by
  intro μ d_eff
  have _ : Nonempty n := nonempty_of_ne_zero hK_ne
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set R₀ := K * (K + lam • (1 : Matrix n n ℝ))⁻¹
  have hR₀_psd : R₀.PosSemidef := posSemidef_mul_add_smul_one_inv hK hlam
  have hR₀_norm_le1 : ‖R₀‖ ≤ 1 := by
    have hsym := isHermitian_iff_isSymm.mp hR₀_psd.isHermitian
    rw [hsym.norm_le_iff_lambdaMax_le, hsym.lambdaMax_le_iff_le_smul_one,
      hsym.neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨by simpa only [one_smul] using mul_add_smul_one_inv_le_one hK hlam, ?_⟩
    rw [Matrix.le_iff, sub_neg_eq_add]
    simpa only [one_smul] using PosSemidef.one.add hR₀_psd
  have hdeff_pos : 0 < d_eff := ridgeEffectiveDim_pos hK hlam hK_ne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set b : ℝ := d_eff / (m : ℝ)
  have hb_pos : 0 < b := div_pos hdeff_pos hm_pos
  let Z : Fin m → (Fin m → n) → Matrix n n ℝ := fun t ω ↦
    ((m : ℝ)⁻¹) • R₀ - ridgeLeverageSummand hK hlam hK_ne m t ω
  have hZ_ind : iIndepFun Z μ := by
    rw [show μ = Measure.pi fun _ : Fin m ↦ (kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure from
      kernelRidgeLeverageProductMeasure_def hK hlam hK_ne m]
    simpa only [Z, ridgeLeverageSummand_def, Function.comp_def, id_eq] using
      (iIndepFun_pi (X := fun _ : Fin m ↦ (id : n → n)) (fun _ ↦ aemeasurable_id)).comp
        (fun _ i ↦ ((m : ℝ)⁻¹) • R₀ -
          (((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal)⁻¹) •
            Matrix.vecMulVec (ridgeNormalizedSqrt K lam i) (ridgeNormalizedSqrt K lam i))
        (fun _ ↦ measurable_of_finite _)
  have hZ_meas (t : Fin m) : AEMeasurable (Z t) μ := (measurable_of_finite (Z t)).aemeasurable
  have hZ_symm (t : Fin m) : ∀ᵐ ω ∂μ, (Z t ω).IsSymm := Filter.Eventually.of_forall fun ω ↦
    isHermitian_iff_isSymm.mp (((hR₀_psd.smul (inv_nonneg.mpr hm_pos.le)).isHermitian).sub
      (Matrix.nonneg_iff_posSemidef.mp
        (ridgeLeverageSummand_nonneg hK hlam hK_ne m t ω)).isHermitian)
  have hZ_mean (t : Fin m) : ∫ ω, Z t ω ∂μ = 0 := by
    rw [show Z t = fun ω ↦ ((m : ℝ)⁻¹) • R₀ - ridgeLeverageSummand hK hlam hK_ne m t ω from rfl,
      integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, single_integral_ridgeLeverageSummand_eq hK hlam hK_ne hm t, sub_self]
  have hZ_bdd (t : Fin m) : ∀ᵐ ω ∂μ, ‖Z t ω‖ ≤ b := Filter.Eventually.of_forall fun ω ↦ by
    have hZ_s : (Z t ω).IsSymm := isHermitian_iff_isSymm.mp
      ((hR₀_psd.smul (inv_nonneg.mpr hm_pos.le)).isHermitian.sub
        (Matrix.nonneg_iff_posSemidef.mp
          (ridgeLeverageSummand_nonneg hK hlam hK_ne m t ω)).isHermitian)
    rw [hZ_s.norm_le_iff_lambdaMax_le, hZ_s.lambdaMax_le_iff_le_smul_one,
      hZ_s.neg.lambdaMax_le_iff_le_smul_one]
    have hR₀_scaled : ((m : ℝ)⁻¹) • R₀ ≤ b • (1 : Matrix n n ℝ) := by
      have h1 : R₀ ≤ d_eff • (1 : Matrix n n ℝ) := by
        rw [Matrix.le_iff]
        convert (PosSemidef.one.smul (sub_nonneg.mpr hR₀_psd.l2_opNorm_le_trace)).add
          hR₀_psd.l2_opNorm_smul_one_sub_posSemidef using 1
        simp [d_eff, ridgeEffectiveDim_def, R₀, sub_smul]
      rw [Matrix.le_iff, show b • (1 : Matrix n n ℝ) - ((m : ℝ)⁻¹) • R₀ =
        ((m : ℝ)⁻¹) • (d_eff • 1 - R₀) by
          rw [smul_sub, smul_smul, show (m : ℝ)⁻¹ * d_eff = b by
            simp [b, div_eq_mul_inv, mul_comm]]]
      exact (Matrix.le_iff.mp h1).smul (inv_nonneg.mpr hm_pos.le)
    refine ⟨(Matrix.le_iff.mpr (by
      simpa [Z] using Matrix.nonneg_iff_posSemidef.mp
        (ridgeLeverageSummand_nonneg hK hlam hK_ne m t ω))).trans hR₀_scaled,
      (Matrix.le_iff.mpr (by simpa [Z] using hR₀_psd.smul (inv_nonneg.mpr hm_pos.le))).trans
        (ridgeLeverageSummand_le hK hlam hK_ne hm t ω)⟩
  set e₀ : n → ℝ := Pi.single i₀ 1
  set E₀ : Matrix n n ℝ := Matrix.vecMulVec e₀ e₀
  have hE₀_psd : E₀.PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star e₀
  have hE₀_tr : E₀.trace = 1 := by
    simp [E₀, Matrix.trace, Matrix.vecMulVec_apply, e₀, Pi.single_apply]
  have hE₀_norm : ‖E₀‖ ≤ 1 := by simpa [hE₀_tr] using hE₀_psd.l2_opNorm_le_trace
  set V : Matrix n n ℝ := b • R₀ + b • E₀
  have hV_psd : V.PosSemidef := (hR₀_psd.smul hb_pos.le).add (hE₀_psd.smul hb_pos.le)
  have hV_norm_ge : b ≤ ‖V‖ := by
    have hnorm_e₀ : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    have hq1 := hV_psd.l2_opNorm_smul_one_sub_posSemidef.dotProduct_mulVec_nonneg e₀
    have hq2 := (hR₀_psd.smul hb_pos.le).dotProduct_mulVec_nonneg e₀
    have hE_val : e₀ ⬝ᵥ E₀ *ᵥ e₀ = 1 := by simp [E₀, vecMulVec_mulVec, hnorm_e₀]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, hnorm_e₀, mul_one, sub_nonneg, V, Matrix.add_mulVec,
      dotProduct_add, hE_val] at hq1 hq2
    linarith
  have hV_norm_le : ‖V‖ ≤ 2 * b := by
    calc ‖V‖ ≤ ‖b • R₀‖ + ‖b • E₀‖ := norm_add_le _ _
      _ = b * ‖R₀‖ + b * ‖E₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb_pos.le]
      _ ≤ b * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hR₀_norm_le1 hb_pos.le)
          (mul_le_mul_of_nonneg_left hE₀_norm hb_pos.le)
      _ = 2 * b := by ring
  have hV_dim_le : V.intrinsicDim ≤ d_eff + 1 := by
    rw [Matrix.intrinsicDim_def, show V.trace = b * (d_eff + 1) by
      simp [V, trace_add, trace_smul, R₀, d_eff, ridgeEffectiveDim_def, hE₀_tr]; ring]
    calc b * (d_eff + 1) / ‖V‖
        ≤ b * (d_eff + 1) / b :=
          div_le_div_of_nonneg_left (mul_nonneg hb_pos.le (by linarith)) hb_pos hV_norm_ge
      _ = d_eff + 1 := mul_div_cancel_left₀ _ hb_pos.ne'
  have hV_var : ∑ t ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z t ω) ^ 2 ∂μ ≤ V := by
    set μ₀ : Matrix n n ℝ := ((m : ℝ)⁻¹) • R₀
    have hterm_le (t : Fin m) : ∫ ω, (Z t ω) ^ 2 ∂μ ≤ (b * (m : ℝ)⁻¹) • R₀ := by
      let X := ridgeLeverageSummand hK hlam hK_ne m t
      let Lm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ μ₀ * M, map_add' := fun A B ↦ Matrix.mul_add μ₀ A B,
          map_smul' := fun c A ↦ by simp }
      let Rm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M * μ₀, map_add' := fun A B ↦ Matrix.add_mul A B μ₀,
          map_smul' := fun c A ↦ by simp }
      have hEX : ∫ ω, X ω ∂μ = μ₀ := single_integral_ridgeLeverageSummand_eq hK hlam hK_ne hm t
      have hEZsq : ∫ ω, (Z t ω) ^ 2 ∂μ = ∫ ω, (X ω) ^ 2 ∂μ - μ₀ ^ 2 := by
        have hZsq : ∀ ω, (Z t ω) ^ 2 = μ₀ ^ 2 - μ₀ * X ω - X ω * μ₀ + (X ω) ^ 2 := fun ω ↦ by
          simp only [Z, X, μ₀, pow_two, Matrix.sub_mul, Matrix.mul_sub]; abel
        simp_rw [hZsq]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_sub Integrable.of_finite Integrable.of_finite,
          integral_sub (integrable_const _) Integrable.of_finite,
          integral_const, probReal_univ, one_smul]
        have h1 : ∫ ω, μ₀ * X ω ∂μ = μ₀ ^ 2 := by
          have hL := Lm.integral_comp_comm (φ := X) (Integrable.of_finite (μ := μ))
          change ∫ ω, μ₀ * X ω ∂μ = μ₀ * ∫ ω, X ω ∂μ at hL
          rw [hL, hEX, pow_two]
        have h2 : ∫ ω, X ω * μ₀ ∂μ = μ₀ ^ 2 := by
          have hR := Rm.integral_comp_comm (φ := X) (Integrable.of_finite (μ := μ))
          change ∫ ω, X ω * μ₀ ∂μ = (∫ ω, X ω ∂μ) * μ₀ at hR
          rw [hR, hEX, pow_two]
        rw [h1, h2]; abel
      have hle_Xsq : ∫ ω, (X ω) ^ 2 ∂μ ≤ b • μ₀ := by
        rw [Matrix.le_iff, ← hEX, ← integral_smul,
          ← integral_sub Integrable.of_finite Integrable.of_finite,
          integral_fintype (μ := μ) Integrable.of_finite]
        exact posSemidef_sum _ fun ω _ ↦
          (Matrix.le_iff.mp (ridgeLeverageSummand_sq_le hK hlam hK_ne hm t ω)).smul
            measureReal_nonneg
      calc ∫ ω, (Z t ω) ^ 2 ∂μ
          = ∫ ω, (X ω) ^ 2 ∂μ - μ₀ ^ 2 := hEZsq
        _ ≤ ∫ ω, (X ω) ^ 2 ∂μ := by
            rw [Matrix.le_iff]
            simpa using (hR₀_psd.smul (inv_nonneg.mpr hm_pos.le)).pow 2
        _ ≤ b • μ₀ := hle_Xsq
        _ = (b * (m : ℝ)⁻¹) • R₀ := by rw [smul_smul]
    calc ∑ t ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z t ω) ^ 2 ∂μ
        ≤ ∑ _t : Fin m, (b * (m : ℝ)⁻¹) • R₀ := Finset.sum_le_sum fun t _ ↦ hterm_le t
      _ = b • R₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, mul_left_comm, mul_inv_cancel₀ hm_pos.ne', mul_one]
      _ ≤ V := by
          rw [Matrix.le_iff, show V - b • R₀ = b • E₀ by simp [V]]
          exact hE₀_psd.smul hb_pos.le
  have hbern := Matrix.intrinsic_matrix_bernstein_lambdaMax (s_idx := Finset.univ) hZ_ind hZ_meas
    hb_pos.le (fun t _ ↦ hZ_symm t) (fun t _ ↦ hZ_mean t) (fun t _ ↦ hZ_bdd t) hV_psd hV_var
    hε0.le (Or.inl hε0)
  have hsum_Z : ∀ ω : Fin m → n,
      ∑ t : Fin m, Z t ω = R₀ - ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω := fun ω ↦ by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  simp_rw [hsum_Z] at hbern
  refine hbern.trans ?_
  have hden_pos : 0 < ‖V‖ + b * ε / 3 := by positivity
  have hexp_le : -(ε ^ 2 / 2) / (‖V‖ + b * ε / 3) ≤ -3 * (m : ℝ) * ε ^ 2 / (14 * d_eff) := by
    rw [show -3 * (m : ℝ) * ε ^ 2 / (14 * d_eff) = -(3 * (m : ℝ) * ε ^ 2 / (14 * d_eff)) by ring,
      neg_div, neg_le_neg_iff]
    have hbε : b * ε ≤ b := mul_le_of_le_one_right hb_pos.le hε1.le
    calc 3 * (m : ℝ) * ε ^ 2 / (14 * d_eff)
        = (ε ^ 2 / 2) / ((7 / 3 : ℝ) * b) := by
          simp only [b]; field_simp [hm_pos.ne', hdeff_pos.ne']; ring
      _ ≤ (ε ^ 2 / 2) / (‖V‖ + b * ε / 3) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hV_dim_le zero_le_two)
    (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (by positivity)

/-- **Randomized ridge-leverage Nyström trace-error bound** for arbitrary regularization `lam > 0`
and cutoff `S : ℕ`: with failure probability at most
`2 * (d_eff + 1) * exp (-3 * m * ε ^ 2 / (14 * d_eff))`,
`(K - nystromMatrix K ω).trace ≤ S * ((ε / (1 - ε)) * lam) + tailSum S`. -/
theorem probReal_ridgeLeverage_nystrom_trace_le [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0)
    (m S : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ := kernelRidgeLeverageProductMeasure hK hlam hK_ne m
    let d_eff := ridgeEffectiveDim K lam
    let tailSum := ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0
    1 - 2 * (d_eff + 1) * Real.exp (-3 * (m : ℝ) * ε ^ 2 / (14 * d_eff)) ≤
      μ.real {ω : Fin m → n |
        (K - nystromMatrix K ω).trace ≤ (S : ℝ) * ((ε / (1 - ε)) * lam) + tailSum} := by
  intro μ d_eff tailSum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdeff_nn := ridgeEffectiveDim_nonneg hK hlam
    have h0 : 1 - 2 * (d_eff + 1) * Real.exp (-3 * ((0 : ℕ) : ℝ) * ε ^ 2 / (14 * d_eff)) ≤ 0 := by
      simp; linarith
    exact h0.trans (measureReal_nonneg (μ := μ))
  · have _ : Nonempty n := nonempty_of_ne_zero hK_ne
    set R₀ := K * (K + lam • (1 : Matrix n n ℝ))⁻¹
    have hbad := probReal_ridgeLeverage_concentration hK hlam hK_ne hm hε0 hε1
    set E := {ω : Fin m → n |
      (K - nystromMatrix K ω).trace ≤ (S : ℝ) * ((ε / (1 - ε)) * lam) + tailSum}
    have hcompl : Eᶜ ⊆ {ω : Fin m → n | ε ≤ (R₀ -
        ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω).lambdaMax} := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_ofPred_eq, not_le] at hnot
      have hsymm : (R₀ - ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω).IsHermitian :=
        (posSemidef_mul_add_smul_one_inv hK hlam).isHermitian.sub
          (Finset.sum_induction _ (fun A : Matrix n n ℝ ↦ A.IsHermitian)
            (fun _ _ h1 h2 ↦ h1.add h2) isHermitian_zero fun t _ ↦
              (Matrix.nonneg_iff_posSemidef.mp
                (ridgeLeverageSummand_nonneg hK hlam hK_ne m t ω)).isHermitian)
      have hle_sum : R₀ - ε • (1 : Matrix n n ℝ) ≤
          ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω := by
        have hlam_le := (hsymm.lambdaMax_le_iff_le_smul_one ε).mp hnot.le
        rw [Matrix.le_iff] at hlam_le ⊢
        simpa [sub_eq_add_neg, add_assoc, add_comm] using hlam_le
      exact hω (ridgeLeverage_nystrom_trace_le_of_le_sum hK hlam hK_ne hε0.le hε1 S hle_sum)
    have hcm := (measureReal_mono hcompl).trans hbad
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcm
    linarith

/-- **Rank-cutoff ridge-leverage Nyström trace-error bound** (`S = K.rank`, where `tailSum = 0`):
`(K - nystromMatrix K ω).trace ≤ K.rank * ((ε / (1 - ε)) * lam)` with failure probability at most
`2 * (d_eff + 1) * exp (-3 * m * ε ^ 2 / (14 * d_eff))`. -/
theorem probReal_kernelRidgeLeveragePMF_nystrom_trace_le [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ := kernelRidgeLeverageProductMeasure hK hlam hK_ne m
    let d_eff := ridgeEffectiveDim K lam
    1 - 2 * (d_eff + 1) * Real.exp (-3 * (m : ℝ) * ε ^ 2 / (14 * d_eff)) ≤
      μ.real {ω : Fin m → n |
        (K - nystromMatrix K ω).trace ≤ (K.rank : ℝ) * ((ε / (1 - ε)) * lam)} := by
  have h := probReal_ridgeLeverage_nystrom_trace_le hK hlam hK_ne m K.rank hε0 hε1
  have htail0 : ∑ j : Fin (Fintype.card n),
      (if K.rank ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hj
      · exact hK.eigenvalues₀_eq_zero_of_rank_le le_rfl j hj
      · rfl
  simpa only [htail0, add_zero] using h

/-- A PSD matrix with strictly positive eigenvalue tail sum is nonzero. -/
theorem ne_zero_of_tailSum_pos {K : Matrix n n ℝ} (hK : K.PosSemidef) {S : ℕ}
    (htail : 0 < ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) :
    K ≠ 0 := by
  intro h0
  subst h0
  have hzero : ∀ j : Fin (Fintype.card n), hK.isHermitian.eigenvalues₀ j = 0 := fun j ↦ by
    rw [← hK.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact congrFun (hK.isHermitian.eigenvalues_eq_zero_iff.mpr rfl) _
  have hsum0 : (∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
  linarith

/-- **Dimension-free eigenvalue-tail Nyström theorem**: for any positive cutoff `S > 0` with
positive tail `tailSum = ∑ j ≥ S, λ_j(K) > 0` and regularization `lam = tailSum / S`,
`(K - nystromMatrix K ω).trace ≤ (1 / (1 - ε)) * tailSum` holds with probability at least
`1 - 2 * (2 * S + 1) * exp (-3 * m * ε ^ 2 / (28 * S))`. -/
theorem probReal_ridgeLeverage_nystrom_eigenTail_le [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {S : ℕ} (hS : 0 < S)
    (htail : 0 < ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0)
    (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let tailSum := ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0
    let hlam : 0 < tailSum / (S : ℝ) := div_pos htail (Nat.cast_pos.mpr hS)
    let hK_ne : K ≠ 0 := ne_zero_of_tailSum_pos hK htail
    1 - 2 * (2 * (S : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ))) ≤
      (kernelRidgeLeverageProductMeasure hK hlam hK_ne m).real
        {ω : Fin m → n | (K - nystromMatrix K ω).trace ≤ (1 / (1 - ε)) * tailSum} := by
  intro tailSum hlam hK_ne
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hdeff_le : ridgeEffectiveDim K (tailSum / (S : ℝ)) ≤ 2 * (S : ℝ) :=
    ridgeEffectiveDim_div_le_two_mul hK hS htail
  have hdeff_pos : 0 < ridgeEffectiveDim K (tailSum / (S : ℝ)) :=
    ridgeEffectiveDim_pos hK hlam hK_ne
  have hbase := probReal_ridgeLeverage_nystrom_trace_le hK hlam hK_ne m S hε0 hε1
  dsimp only at hbase
  have herr : (S : ℝ) * ((ε / (1 - ε)) * (tailSum / (S : ℝ))) + tailSum =
      (1 / (1 - ε)) * tailSum := by
    field_simp [hS_pos.ne', (sub_pos.mpr hε1).ne']; ring
  rw [herr] at hbase
  have hexp : -3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K (tailSum / (S : ℝ))) ≤
      -3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ)) := by
    rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    calc 3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ))
        = 3 * (m : ℝ) * ε ^ 2 / (14 * (2 * (S : ℝ))) := by ring
      _ ≤ 3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K (tailSum / (S : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hdeff_le (by norm_num))
  have hfail : 2 * (ridgeEffectiveDim K (tailSum / (S : ℝ)) + 1) *
      Real.exp (-3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K (tailSum / (S : ℝ)))) ≤
      2 * (2 * (S : ℝ) + 1) * Real.exp (-3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hdeff_le le_rfl) zero_le_two)
      (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
  linarith

/-- **Dimension-free sample-complexity corollary**: when
`(28 / 3) * ε⁻¹ ^ 2 * S * log (2 * (2 * S + 1) / δ) ≤ m`, the relative-error eigenvalue-tail
bound `(K - nystromMatrix K ω).trace ≤ (1 / (1 - ε)) * tailSum` holds with probability at least
`1 - δ`. -/
theorem probReal_ridgeLeverage_nystrom_eigenTail_of_ge_log [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {S : ℕ} (hS : 0 < S)
    (htail : 0 < ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0)
    {m : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hm_log : (28 / 3 : ℝ) * ε⁻¹ ^ 2 * (S : ℝ) * Real.log (2 * (2 * (S : ℝ) + 1) / δ) ≤
      (m : ℝ)) :
    let tailSum := ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0
    let hlam : 0 < tailSum / (S : ℝ) := div_pos htail (Nat.cast_pos.mpr hS)
    let hK_ne : K ≠ 0 := ne_zero_of_tailSum_pos hK htail
    1 - δ ≤ (kernelRidgeLeverageProductMeasure hK hlam hK_ne m).real
      {ω : Fin m → n | (K - nystromMatrix K ω).trace ≤ (1 / (1 - ε)) * tailSum} := by
  intro tailSum hlam hK_ne
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlog : Real.log (2 * (2 * (S : ℝ) + 1) / δ) ≤ 3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hm_log
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg ε))
        (by positivity : (0 : ℝ) ≤ 28 * S))
    rw [show (28 / 3 : ℝ) * ε⁻¹ ^ 2 * (S : ℝ) * Real.log (2 * (2 * (S : ℝ) + 1) / δ) *
        (3 * ε ^ 2 / (28 * (S : ℝ))) = Real.log (2 * (2 * (S : ℝ) + 1) / δ) by
          field_simp [hε0.ne', hS_pos.ne']] at hm
    exact hm.trans_eq (by ring)
  have hexp : Real.exp (-3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ))) ≤
      δ / (2 * (2 * (S : ℝ) + 1)) := by
    rw [show -3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ)) =
      -(3 * (m : ℝ) * ε ^ 2 / (28 * (S : ℝ))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * (2 * (S : ℝ) + 1) / δ),
        inv_div])
  have hfail := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * (2 * (S : ℝ) + 1))
  rw [show 2 * (2 * (S : ℝ) + 1) * (δ / (2 * (2 * (S : ℝ) + 1))) = δ by
    field_simp [(by positivity : (0 : ℝ) < 2 * (2 * (S : ℝ) + 1)).ne']] at hfail
  exact (sub_le_sub_left hfail 1).trans
    (probReal_ridgeLeverage_nystrom_eigenTail_le hK hS htail m hε0 hε1)

omit [DecidableEq n] in
private lemma rank_le_card {K : Matrix n n ℝ} : K.rank ≤ Fintype.card n :=
  K.rank_le_card_width

private lemma eigenvalues₀_pos_of_lt_rank {K : Matrix n n ℝ} (hK : K.PosSemidef)
    (j : Fin K.rank) :
    0 < hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card j) := by
  set j' : Fin (Fintype.card n) := Fin.castLE rank_le_card j
  refine (hK.eigenvalues₀_nonneg j').lt_of_ne' fun h0 ↦ ?_
  have hle : K.rank ≤ (j' : ℕ) := (hK.rank_le_iff_eigenvalues₀_eq_zero (j' : ℕ)).mpr fun k hk ↦
    le_antisymm ((hK.isHermitian.eigenvalues₀_antitone hk).trans_eq h0) (hK.eigenvalues₀_nonneg k)
  exact (j.2.trans_le hle).false

/-- Matrix `U : Matrix n (Fin K.rank) ℝ` whose columns are the orthonormal eigenvectors of `K`
corresponding to its strictly positive eigenvalues. -/
def posEigenBasisMatrix {K : Matrix n n ℝ} (hK : K.PosSemidef) : Matrix n (Fin K.rank) ℝ :=
  Matrix.of fun a j ↦
    (hK.isHermitian.eigenvectorBasis
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
        (Fin.castLE rank_le_card j))).ofLp a

/-- The positive-eigenvalue eigenvector matrix `posEigenBasisMatrix hK` has orthonormal columns
(`Uᵀ * U = 1`). -/
theorem posEigenBasisMatrix_transpose_mul_self {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    (posEigenBasisMatrix hK)ᵀ * posEigenBasisMatrix hK = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, posEigenBasisMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have horth := hK.isHermitian.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at horth
  have hjk := horth
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) (Fin.castLE rank_le_card j))
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) (Fin.castLE rank_le_card k))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct] at hjk
  simpa only [Fin.ext_iff, Equiv.apply_eq_iff_eq, Fin.val_castLE] using hjk

/-- The range of `(posEigenBasisMatrix hK).toEuclideanLin` equals
`LinearMap.range K.toEuclideanLin`. -/
theorem range_toEuclideanLin_posEigenBasisMatrix {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    LinearMap.range (posEigenBasisMatrix hK).toEuclideanLin = LinearMap.range K.toEuclideanLin := by
  set U := posEigenBasisMatrix hK
  have hle : LinearMap.range U.toEuclideanLin ≤ LinearMap.range K.toEuclideanLin := by
    rintro _ ⟨x, rfl⟩
    have hUcol (j : Fin K.rank) :
        U.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
          hK.isHermitian.eigenvectorBasis
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
              (Fin.castLE rank_le_card j)) := by
      ext a
      simp [U, posEigenBasisMatrix, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
    have hKcol (j : Fin K.rank) :
        hK.isHermitian.eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
            (Fin.castLE rank_le_card j)) ∈ LinearMap.range K.toEuclideanLin := by
      set idx :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) (Fin.castLE rank_le_card j)
      have hpos : 0 < hK.isHermitian.eigenvalues idx := by
        simpa only [idx, hK.isHermitian.eigenvalues_apply_equivOfCardEq] using
          eigenvalues₀_pos_of_lt_rank hK j
      refine ⟨(hK.isHermitian.eigenvalues idx)⁻¹ • hK.isHermitian.eigenvectorBasis idx, ?_⟩
      apply WithLp.ofLp_injective 2
      simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
        hK.isHermitian.mulVec_eigenvectorBasis, smul_smul]
      rw [inv_mul_cancel₀ hpos.ne', one_smul]
    have hsum : U.toEuclideanLin x =
        ∑ j : Fin K.rank, x j • U.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) := by
      have hx : x = ∑ j : Fin K.rank, x j • EuclideanSpace.single j (1 : ℝ) := by
        ext j
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [EuclideanSpace.single, PiLp.single_apply]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (by rw [hUcol j]; exact hKcol j)
  have hinj : Function.Injective U.toEuclideanLin := by
    intro x y hxy
    have h1 : (Uᵀ * U).toEuclideanLin x = (Uᵀ * U).toEuclideanLin y := by
      rw [show (Uᵀ * U).toEuclideanLin = Uᵀ.toEuclideanLin ∘ₗ U.toEuclideanLin by
          rw [show (Uᵀ * U).toEuclideanLin = toLpLin 2 2 (Uᵀ * U) from rfl, toLpLin_mul_same],
        LinearMap.comp_apply, LinearMap.comp_apply, hxy]
    rw [show Uᵀ * U = 1 from posEigenBasisMatrix_transpose_mul_self hK, toEuclideanLin,
      toLpLin_one, LinearMap.id_apply] at h1
    exact h1
  have hfin : Module.finrank ℝ (LinearMap.range K.toEuclideanLin) ≤
      Module.finrank ℝ (LinearMap.range U.toEuclideanLin) := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin,
      ← rank_eq_finrank_range_toEuclideanLin]
  ext v
  simp only [Submodule.eq_of_le_of_finrank_le hle hfin]

/-- **Dimension-free exact Nyström recovery theorem**: when `tailSum S = 0` (`K.rank ≤ S`) and
`0 < lam` is at most every positive eigenvalue of `K`, sampling `m` indices from
`kernelRidgeLeverageProductMeasure` recovers `K` exactly (`nystromMatrix K ω = K`) with
probability at least `1 - 2 * (S + 1) * exp (-m / (30 * S))`. -/
theorem probReal_ridgeLeverage_nystrom_exact_of_tailSum_eq_zero [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) {S : ℕ} (hS : 0 < S)
    (htail0 : ∑ j : Fin (Fintype.card n),
      (if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0)
    (hlam_le : ∀ i : n, 0 < hK.isHermitian.eigenvalues i → lam ≤ hK.isHermitian.eigenvalues i)
    (m : ℕ) :
    let μ := kernelRidgeLeverageProductMeasure hK hlam hK_ne m
    1 - 2 * ((S : ℝ) + 1) * Real.exp (-(m : ℝ) / (30 * (S : ℝ))) ≤
      μ.real {ω : Fin m → n | nystromMatrix K ω = K} := by
  intro μ
  have hdeff_le : ridgeEffectiveDim K lam ≤ (S : ℝ) := by
    have h := ridgeEffectiveDim_le_add_tailSum_div hK hlam S
    rw [htail0, zero_div, add_zero] at h; exact h
  have hdeff_pos : 0 < ridgeEffectiveDim K lam := ridgeEffectiveDim_pos hK hlam hK_ne
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : 1 - 2 * ((S : ℝ) + 1) * Real.exp (-((0 : ℕ) : ℝ) / (30 * (S : ℝ))) ≤ 0 := by
      simp; linarith
    exact h0.trans (measureReal_nonneg (μ := μ))
  · have _ : Nonempty n := nonempty_of_ne_zero hK_ne
    set ε : ℝ := 2 / 5
    have hε0 : (0 : ℝ) < ε := by norm_num
    have hε1 : ε < 1 := by norm_num
    have hbad := probReal_ridgeLeverage_concentration hK hlam hK_ne hm hε0 hε1
    set R₀ := K * (K + lam • (1 : Matrix n n ℝ))⁻¹
    set E := {ω : Fin m → n | nystromMatrix K ω = K}
    have hcompl : Eᶜ ⊆ {ω : Fin m → n | ε ≤ (R₀ -
        ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω).lambdaMax} := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_ofPred_eq, not_le] at hnot
      have hsymm : (R₀ - ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω).IsHermitian :=
        (posSemidef_mul_add_smul_one_inv hK hlam).isHermitian.sub
          (Finset.sum_induction _ (fun A : Matrix n n ℝ ↦ A.IsHermitian)
            (fun _ _ h1 h2 ↦ h1.add h2) isHermitian_zero fun t _ ↦
              (Matrix.nonneg_iff_posSemidef.mp
                (ridgeLeverageSummand_nonneg hK hlam hK_ne m t ω)).isHermitian)
      have hle_sum : R₀ - ε • (1 : Matrix n n ℝ) ≤
          ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω := by
        have hlam_le' := (hsymm.lambdaMax_le_iff_le_smul_one ε).mp hnot.le
        rw [Matrix.le_iff] at hlam_le' ⊢
        simpa [sub_eq_add_neg, add_assoc, add_comm] using hlam_le'
      set U := posEigenBasisMatrix hK
      have hU : Uᵀ * U = 1 := posEigenBasisMatrix_transpose_mul_self hK
      have hR₀_eig (j : Fin K.rank) :
          R₀ *ᵥ (hK.isHermitian.eigenvectorBasis
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
              (Fin.castLE rank_le_card j))).ofLp =
            (hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card j) /
              (hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card j) + lam)) •
              (hK.isHermitian.eigenvectorBasis
                ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
                  (Fin.castLE rank_le_card j))).ofLp := by
        set idx :=
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) (Fin.castLE rank_le_card j)
        have hvec := hK.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
          (fun t : ℝ ↦ t / (t + lam)) (x := hK.isHermitian.eigenvectorBasis idx) (by
            apply WithLp.ofLp_injective 2
            simpa [toEuclideanLin, toLpLin_apply] using hK.isHermitian.mulVec_eigenvectorBasis idx)
        have heq := congrArg WithLp.ofLp hvec
        rw [← mul_add_smul_one_inv_eq_cfc hK hlam] at heq
        simpa [R₀, toEuclideanLin, toLpLin_apply, idx,
          hK.isHermitian.eigenvalues_apply_equivOfCardEq] using heq
      have hUR₀U_eq : Uᵀ * R₀ * U = Matrix.diagonal (fun j : Fin K.rank ↦
          hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card j) /
            (hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card j) + lam)) := by
        ext j k
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
        have hcol (a : n) : (R₀ * U) a k =
            (hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card k) /
              (hK.isHermitian.eigenvalues₀ (Fin.castLE rank_le_card k) + lam)) * U a k := by
          rw [Matrix.mul_apply]
          have h1 := congrFun (hR₀_eig k) a
          simpa [Matrix.mulVec, dotProduct, U, posEigenBasisMatrix, Matrix.of_apply] using h1
        simp_rw [hcol, Matrix.transpose_apply, ← mul_assoc, mul_comm (U _ j), mul_assoc,
          ← Finset.mul_sum]
        have hUU := congrFun (congrFun hU j) k
        rw [Matrix.mul_apply] at hUU
        simp only [Matrix.transpose_apply, Matrix.one_apply] at hUU
        split_ifs with hjk
        · subst hjk; simp [hUU]
        · rw [hUU, ite_eq_right hjk, mul_zero]
      have hUR₀U : (1 / 2 : ℝ) • (1 : Matrix (Fin K.rank) (Fin K.rank) ℝ) ≤ Uᵀ * R₀ * U := by
        rw [hUR₀U_eq, Matrix.le_iff,
          show (1 / 2 : ℝ) • (1 : Matrix (Fin K.rank) (Fin K.rank) ℝ) =
            Matrix.diagonal (fun _ ↦ (1 / 2 : ℝ)) by
              ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
          diagonal_sub, posSemidef_diagonal_iff]
        intro j
        have hpos := eigenvalues₀_pos_of_lt_rank hK j
        have hpos' : 0 < hK.isHermitian.eigenvalues
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
              (Fin.castLE rank_le_card j)) := by
          simpa only [hK.isHermitian.eigenvalues_apply_equivOfCardEq] using hpos
        have hlam_j := hlam_le _ hpos'
        rw [hK.isHermitian.eigenvalues_apply_equivOfCardEq] at hlam_j
        rw [sub_nonneg, le_div_iff₀ (by positivity)]
        linarith
      have hconjU : (1 / 10 : ℝ) • (1 : Matrix (Fin K.rank) (Fin K.rank) ℝ) ≤
          Uᵀ * (∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) * U := by
        have hdiff : Uᵀ * (R₀ - ε • (1 : Matrix n n ℝ)) * U ≤
            Uᵀ * (∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) * U := by
          have h1 := (Matrix.le_iff.mp hle_sum).conjTranspose_mul_mul_same U
          rw [conjTranspose_eq_transpose_of_trivial] at h1
          rw [Matrix.le_iff]
          simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h1
        refine le_trans ?_ hdiff
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU,
          Matrix.le_iff, sub_sub, ← add_smul, show ε + (1 / 10 : ℝ) = 1 / 2 by norm_num]
        exact Matrix.le_iff.mp hUR₀U
      have hU_pd : (Uᵀ * (∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) * U).PosDef := by
        have h10 : ((1 / 10 : ℝ) • (1 : Matrix (Fin K.rank) (Fin K.rank) ℝ)).PosDef :=
          PosDef.one.smul (by norm_num)
        simpa [sub_add_cancel] using h10.posSemidef_add (Matrix.le_iff.mp hconjU)
      have hrank_eq :
          (Uᵀ * (∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) * U).rank = K.rank := by
        simpa using Matrix.rank_of_isUnit _ hU_pd.isUnit
      set H := CFC.sqrt (K + lam • (1 : Matrix n n ℝ))
      have hH_det : IsUnit H.det := by
        have hsq := congrArg Matrix.det
          (CFC.sqrt_mul_sqrt_self (K + lam • (1 : Matrix n n ℝ))
            (posDef_add_smul_one hK hlam).posSemidef.nonneg)
        rw [Matrix.det_mul] at hsq
        exact isUnit_iff_ne_zero.mpr fun h0 ↦ by
          rw [h0, mul_zero] at hsq
          exact (posDef_add_smul_one hK hlam).det_pos.ne hsq
      have hΦ_eq : ridgeNormalizedSqrt K lam = H⁻¹ * CFC.sqrt K := by
        calc ridgeNormalizedSqrt K lam
            = (H⁻¹ * H) * ridgeNormalizedSqrt K lam := by
              rw [Matrix.nonsing_inv_mul H hH_det, Matrix.one_mul]
          _ = H⁻¹ * CFC.sqrt K := by
              rw [Matrix.mul_assoc, sqrt_add_smul_one_mul_ridgeNormalizedSqrt hK hlam]
      have hrank_le :
          (Uᵀ * (∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω) * U).rank ≤
            (CFC.sqrt K * sampleSelectMatrix ω).rank := by
        rw [sum_ridgeLeverageSummand_eq_mul_diagonal_mul hK hlam hK_ne m ω, hΦ_eq]
        have hfac : Uᵀ * (H⁻¹ * CFC.sqrt K * sampleSelectMatrix ω *
            Matrix.diagonal (fun t : Fin m ↦
              ((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹) *
            (sampleSelectMatrix ω)ᵀ * (H⁻¹ * CFC.sqrt K)) * U =
            (Uᵀ * H⁻¹) * ((CFC.sqrt K * sampleSelectMatrix ω) *
              (Matrix.diagonal (fun t : Fin m ↦
                ((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹) *
                (sampleSelectMatrix ω)ᵀ * (H⁻¹ * CFC.sqrt K) * U)) := by
          simp only [Matrix.mul_assoc]
        rw [hfac]
        exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
      have hAK : LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin ≤
          LinearMap.range (CFC.sqrt K).toEuclideanLin := by
        rw [range_toEuclideanLin_sqrt_mul_sampleSelectMatrix, ← LinearMap.range_comp]
        exact LinearMap.range_comp_le_range _ _
      have hfin : Module.finrank ℝ (LinearMap.range (CFC.sqrt K).toEuclideanLin) ≤
          Module.finrank ℝ
            (LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin) := by
        rw [← rank_eq_finrank_range_toEuclideanLin, ← rank_eq_finrank_range_toEuclideanLin,
          hK.rank_sqrt]
        exact hrank_eq ▸ hrank_le
      exact hω (nystromMatrix_eq_self_of_range_sqrt_le hK ω
        (Submodule.eq_of_le_of_finrank_le hAK hfin).symm.le)
    have hcm := (measureReal_mono hcompl).trans hbad
    have hexp : -3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K lam) ≤
        -(m : ℝ) / (30 * (S : ℝ)) := by
      have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      rw [show (-3 : ℝ) * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K lam) =
          -(3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K lam)) by ring,
        neg_div, neg_le_neg_iff]
      calc (m : ℝ) / (30 * (S : ℝ))
          ≤ (m : ℝ) / (30 * ridgeEffectiveDim K lam) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity)
              (mul_le_mul_of_nonneg_left hdeff_le (by norm_num))
        _ ≤ 3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K lam) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hnum : (14 : ℝ) ≤ 3 * ε ^ 2 * 30 := by simp only [ε]; norm_num
            nlinarith [mul_nonneg (Nat.cast_nonneg m) hdeff_pos.le, hnum]
    have hfail : 2 * (ridgeEffectiveDim K lam + 1) *
        Real.exp (-3 * (m : ℝ) * ε ^ 2 / (14 * ridgeEffectiveDim K lam)) ≤
        2 * ((S : ℝ) + 1) * Real.exp (-(m : ℝ) / (30 * (S : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hdeff_le le_rfl) zero_le_two)
        (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcm
    linarith

/-- **Dimension-free exact-recovery sample complexity**: when `tailSum S = 0`,
`0 < lam` is at most every positive eigenvalue of `K`, and
`30 * S * log (2 * (S + 1) / δ) ≤ m`, `nystromMatrix K ω = K` holds with probability at least
`1 - δ`. -/
theorem probReal_ridgeLeverage_nystrom_exact_of_ge_log [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) {S : ℕ} (hS : 0 < S)
    (htail0 : ∑ j : Fin (Fintype.card n),
      (if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0)
    (hlam_le : ∀ i : n, 0 < hK.isHermitian.eigenvalues i → lam ≤ hK.isHermitian.eigenvalues i)
    {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hm_log : 30 * (S : ℝ) * Real.log (2 * ((S : ℝ) + 1) / δ) ≤ (m : ℝ)) :
    1 - δ ≤ (kernelRidgeLeverageProductMeasure hK hlam hK_ne m).real
      {ω : Fin m → n | nystromMatrix K ω = K} := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlog : Real.log (2 * ((S : ℝ) + 1) / δ) ≤ (m : ℝ) / (30 * (S : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp : Real.exp (-(m : ℝ) / (30 * (S : ℝ))) ≤ δ / (2 * ((S : ℝ) + 1)) := by
    rw [show -(m : ℝ) / (30 * (S : ℝ)) = -((m : ℝ) / (30 * (S : ℝ))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * ((S : ℝ) + 1) / δ), inv_div])
  have hfail := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * ((S : ℝ) + 1))
  rw [show 2 * ((S : ℝ) + 1) * (δ / (2 * ((S : ℝ) + 1))) = δ by
    field_simp [(by positivity : (0 : ℝ) < 2 * ((S : ℝ) + 1)).ne']] at hfail
  exact (sub_le_sub_left hfail 1).trans
    (probReal_ridgeLeverage_nystrom_exact_of_tailSum_eq_zero hK hlam hK_ne hS htail0 hlam_le m)

end RidgeLeverageNystrom

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma seven_lt_exp_two : (7 : ℝ) < Real.exp 2 := by
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    norm_num at hs; exact hs
  have hsq : (64 / 9 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq ⊢; linarith

/-- Non-vacuity witness on `Fin 2`: for `K = diagonal ![4, 1]` and `S = 1`, the eigenvalue tail
sum is `1`, `ridgeEffectiveDim K 1 = 13 / 10 ≤ 2 * 1`, and for `m = 100`, `ε = 1 / 2`, the
eigenvalue-tail Nyström bound `(K - nystromMatrix K ω).trace ≤ 2` holds with strictly positive
probability. -/
theorem ridgeLeverage_eigenTail_witness_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    have hK : K.PosSemidef :=
      posSemidef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
    let tailSum := ∑ j : Fin (Fintype.card (Fin 2)),
      if 1 ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0
    tailSum = 1 ∧ ridgeEffectiveDim K (tailSum / (1 : ℝ)) = 13 / 10 ∧
      ∃ (htail : 0 < tailSum) (hlam : 0 < tailSum / (1 : ℝ)) (hK_ne : K ≠ 0),
        0 < 1 - 2 * (2 * (1 : ℝ) + 1) *
          Real.exp (-3 * (100 : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * (1 : ℝ))) ∧
        1 - 2 * (2 * (1 : ℝ) + 1) *
          Real.exp (-3 * (100 : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * (1 : ℝ))) ≤
          (kernelRidgeLeverageProductMeasure hK hlam hK_ne 100).real
            {ω : Fin 100 → Fin 2 | (K - nystromMatrix K ω).trace ≤ 2} := by
  intro K hK tailSum
  have hK_ne : K ≠ 0 := fun h ↦ by simpa [K] using congrFun (congrFun h 0) 0
  let i0 : Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm 0
  let i1 : Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm 1
  have hi0_val : (i0 : ℕ) = 0 := rfl
  have hi1_val : (i1 : ℕ) = 1 := rfl
  have htr : hK.isHermitian.eigenvalues₀ i0 + hK.isHermitian.eigenvalues₀ i1 = 5 := by
    have ht := hK.isHermitian.trace_eq_sum_eigenvalues
    rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))] at ht
    simp_rw [hK.isHermitian.eigenvalues_apply_equivOfCardEq] at ht
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two] at ht
    have htrK : K.trace = 5 := by simp [K, Matrix.trace, Fin.sum_univ_two]; norm_num
    exact ht.symm.trans htrK
  have hmem : ∀ j : Fin (Fintype.card (Fin 2)),
      hK.isHermitian.eigenvalues₀ j = 4 ∨ hK.isHermitian.eigenvalues₀ j = 1 := by
    intro j
    have hroot := hK.isHermitian.roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] at hroot
    have hchar :
        K.charpoly = (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1) := by
      simp [K, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have hm : hK.isHermitian.eigenvalues₀ j ∈ K.charpoly.roots := by
      rw [hroot]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hm
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
    exact hm
  have heig1 : hK.isHermitian.eigenvalues₀ i1 = 1 := by
    have hanti : hK.isHermitian.eigenvalues₀ i1 ≤ hK.isHermitian.eigenvalues₀ i0 :=
      hK.isHermitian.eigenvalues₀_antitone (by simp [Fin.le_def, hi0_val, hi1_val])
    rcases hmem i0 with h0 | h0 <;> rcases hmem i1 with h1 | h1 <;> linarith
  have htail_eq : tailSum = 1 := by
    change ∑ j : Fin (Fintype.card (Fin 2)),
      (if 1 ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 1
    rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two]
    change (if 1 ≤ (i0 : ℕ) then hK.isHermitian.eigenvalues₀ i0 else 0) +
      (if 1 ≤ (i1 : ℕ) then hK.isHermitian.eigenvalues₀ i1 else 0) = 1
    rw [hi0_val, hi1_val]
    simp [heig1]
  have htail_pos : 0 < tailSum := by rw [htail_eq]; exact one_pos
  have hdeff_eq : ridgeEffectiveDim K (tailSum / 1) = 13 / 10 := by
    rw [htail_eq, div_one, ridgeEffectiveDim_eq_sum_eigenvalues hK one_pos,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm, Fin.sum_univ_two]
    change hK.isHermitian.eigenvalues₀ i0 / (hK.isHermitian.eigenvalues₀ i0 + 1) +
      hK.isHermitian.eigenvalues₀ i1 / (hK.isHermitian.eigenvalues₀ i1 + 1) = 13 / 10
    have heig0 : hK.isHermitian.eigenvalues₀ i0 = 4 := by linarith [htr, heig1]
    rw [heig0, heig1]; norm_num
  have hpos_exp : 0 < 1 - 2 * (2 * (1 : ℝ) + 1) *
      Real.exp (-3 * (100 : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * (1 : ℝ))) := by
    have hexp_le : Real.exp (-3 * (100 : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * (1 : ℝ))) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg] at hexp_le
    nlinarith [seven_lt_exp_two,
      inv_mul_cancel₀ (by linarith [seven_lt_exp_two] : (0 : ℝ) < Real.exp 2).ne']
  have hprob := probReal_ridgeLeverage_nystrom_eigenTail_le hK one_pos htail_pos 100
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  dsimp only at hprob
  have hmeas_congr :
      ∀ {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hne1 hne2 : K ≠ 0),
        lam₁ = lam₂ →
          kernelRidgeLeverageProductMeasure hK h1 hne1 100 =
            kernelRidgeLeverageProductMeasure hK h2 hne2 100 := by
    rintro lam₁ lam₂ h1 h2 hne1 hne2 rfl; rfl
  have hset : {ω : Fin 100 → Fin 2 | (K - nystromMatrix K ω).trace ≤
      (1 / (1 - (1 / 2 : ℝ))) *
        (∑ j : Fin (Fintype.card (Fin 2)),
          if 1 ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0)} =
      {ω : Fin 100 → Fin 2 | (K - nystromMatrix K ω).trace ≤ 2} := by
    ext ω
    change _ ≤ (1 / (1 - (1 / 2 : ℝ))) * tailSum ↔ _
    rw [htail_eq]; norm_num
  have hnum : (1 : ℝ) - 2 * (2 * ((1 : ℕ) : ℝ) + 1) *
      Real.exp (-3 * ((100 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * ((1 : ℕ) : ℝ))) =
      1 - 2 * (2 * (1 : ℝ) + 1) *
        Real.exp (-3 * (100 : ℝ) * (1 / 2 : ℝ) ^ 2 / (28 * (1 : ℝ))) := by
    norm_num
  rw [hset, hnum, hmeas_congr _ (div_pos htail_pos one_pos) _ hK_ne (by rw [Nat.cast_one])] at hprob
  exact ⟨htail_eq, hdeff_eq, htail_pos, div_pos htail_pos one_pos, hK_ne, hpos_exp, hprob⟩

/-- Duplicate-sample invariance and small-sample residual witness on `Fin 2` for the non-diagonal
positive definite matrix `K = !![2, 1; 1, 2]`: repeating index `0` leaves `nystromMatrix K`
unchanged with positive residual trace `3 / 2`. -/
theorem nystrom_duplicate_and_small_sample_witness_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let ω₁ : Fin 1 → Fin 2 := fun _ ↦ 0
    let ω₂ : Fin 2 → Fin 2 := fun _ ↦ 0
    K.PosDef ∧ nystromMatrix K ω₁ = nystromMatrix K ω₂ ∧
      (K - nystromMatrix K ω₁).trace = 3 / 2 := by
  intro K ω₁ ω₂
  have hK_herm : K.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK_pd : K.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hK_herm, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hq : star x ⬝ᵥ K *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [K, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hx_ne with h | h <;> positivity
  have him : Set.range ω₁ = Set.range ω₂ := by
    ext i; simp [ω₁, ω₂]
  have hsub1 : K.submatrix ω₁ ω₁ = !![2] := by ext i j; simp [K, ω₁]
  have hinv1 : (K.submatrix ω₁ ω₁).covariancePseudoInverse = !![(2 : ℝ)⁻¹] := by
    rw [covariancePseudoInverse_eq_inv_of_unique (hK_pd.posSemidef.submatrix ω₁), hsub1]
    ext i j; fin_cases i; fin_cases j; simp
  have hnys : nystromMatrix K ω₁ = !![2, 1; 1, 1 / 2] := by
    rw [nystromMatrix_def, hinv1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, ω₁, Matrix.mul_apply]
  refine ⟨hK_pd, nystromMatrix_eq_image hK_pd.posSemidef him, ?_⟩
  rw [hnys]
  simp [K, Matrix.trace, Fin.sum_univ_two]; norm_num

/-- Regularization-positivity sharpness witness on `Fin 2`: for `K = diagonal ![1, 0]` (`PosSemidef`
and nonzero), at `lam = 0` we have `¬ (K + 0 • 1).PosDef` and `ridgeEffectiveDim K 0 = 0` (violating
positivity), while at `lam = -(1 / 2)` we have `kernelRidgeLeverageScore K (-(1 / 2)) 0 = 2 > 1`. -/
theorem nystrom_lam_zero_failure_witness_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    K.PosSemidef ∧ K ≠ 0 ∧
      ¬ (K + (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      ridgeEffectiveDim K 0 = 0 ∧
      1 < kernelRidgeLeverageScore K (-(1 / 2)) 0 := by
  intro K
  have hK : K.PosSemidef :=
    posSemidef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨zero_le_one, le_rfl⟩)
  have hK_ne : K ≠ 0 := fun h ↦ by simpa [K] using congrFun (congrFun h 0) 0
  have hnot0 : ¬ (K + (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := fun h ↦ by
    have hp := h.diag_pos (i := (1 : Fin 2))
    simp [K] at hp
  have hdeff0 : ridgeEffectiveDim K 0 = 0 := by
    have hdet : (K + (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      simp [K, Matrix.det_diagonal, Fin.prod_univ_two]
    have hinv : (K + (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rw [hdet]; simp)
    rw [ridgeEffectiveDim_def, hinv, Matrix.mul_zero, Matrix.trace_zero]
  have hneg : kernelRidgeLeverageScore K (-(1 / 2)) 0 = 2 := by
    have heq : K + (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![1 / 2, -(1 / 2)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K]; norm_num
    have hinv_diag : (Matrix.diagonal (![1 / 2, -(1 / 2)] : Fin 2 → ℝ))⁻¹ =
        Matrix.diagonal ![2, -2] := by
      rw [Matrix.inv_eq_left_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [kernelRidgeLeverageScore_def, heq, hinv_diag]
    simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hK, hK_ne, hnot0, hdeff0, by linarith⟩

/-- Exact-recovery witness on `Fin 3`: for the rank-2 matrix `K = diagonal ![2, 1, 0]` (`S = 2`,
`tailSum 2 = 0`, `lam = 1`), sampling `m = 200` coordinates from `kernelRidgeLeverageProductMeasure`
recovers `K` exactly with strictly positive probability. -/
theorem nystrom_exact_recovery_witness_fin_three :
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 0]
    have hK : K.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    have hK_ne : K ≠ 0 := fun h ↦ by simpa [K] using congrFun (congrFun h 0) 0
    K.rank = 2 ∧
      (∑ j : Fin (Fintype.card (Fin 3)),
        if 2 ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0 ∧
      0 < (kernelRidgeLeverageProductMeasure hK one_pos hK_ne 200).real
        {ω : Fin 200 → Fin 3 | nystromMatrix K ω = K} := by
  intro K hK hK_ne
  have hrank : K.rank = 2 := by
    rw [show K = Matrix.diagonal ![2, 1, 0] from rfl, Matrix.rank_diagonal]
    have hsub : {i : Fin 3 // (![2, 1, 0] : Fin 3 → ℝ) i ≠ 0} ≃ Fin 2 :=
      { toFun := fun ⟨i, hi⟩ ↦ match i with
          | 0 => 0
          | 1 => 1
          | 2 => False.elim (hi (by simp))
        invFun := fun j ↦ match j with
          | 0 => ⟨0, by norm_num⟩
          | 1 => ⟨1, by norm_num⟩
        left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [rfl; rfl; exact False.elim (hi (by simp))]
        right_inv := fun j ↦ by fin_cases j <;> rfl }
    simpa using Fintype.card_congr hsub
  have htail0 : (∑ j : Fin (Fintype.card (Fin 3)),
      if 2 ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hj
      · exact hK.eigenvalues₀_eq_zero_of_rank_le hrank.le j hj
      · rfl
  have hlam_le : ∀ i : Fin 3,
      0 < hK.isHermitian.eigenvalues i → (1 : ℝ) ≤ hK.isHermitian.eigenvalues i := by
    intro i hi
    have hchar : K.charpoly = (Polynomial.X - Polynomial.C 2) *
        ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 0)) := by
      simp [K, Matrix.charpoly_diagonal, Fin.prod_univ_three, mul_assoc]
    have h1 := hK.isHermitian.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] at h1
    have hmem : hK.isHermitian.eigenvalues i ∈ K.charpoly.roots := by
      rw [h1]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hmem
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem
    rcases hmem with h2 | h1' | h0 <;> linarith
  have hpos_lb : 0 < 1 - 2 * ((2 : ℝ) + 1) * Real.exp (-(200 : ℝ) / (30 * (2 : ℝ))) := by
    have hexp_le : Real.exp (-(200 : ℝ) / (30 * (2 : ℝ))) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [Real.exp_neg] at hexp_le
    nlinarith [seven_lt_exp_two,
      inv_mul_cancel₀ (by linarith [seven_lt_exp_two] : (0 : ℝ) < Real.exp 2).ne']
  have hprob := probReal_ridgeLeverage_nystrom_exact_of_tailSum_eq_zero hK one_pos hK_ne
    (by decide : 0 < 2) htail0 hlam_le 200
  exact ⟨hrank, htail0, hpos_lb.trans_le hprob⟩

end Witnesses

end Matrix
