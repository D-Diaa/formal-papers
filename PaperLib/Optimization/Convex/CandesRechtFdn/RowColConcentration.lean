module

public import PaperLib.Optimization.Conic.MatrixCompletion.TangentOperators

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Optimization.Conic.MatrixCompletion.MatrixBernstein

/-!
# Single-Batch Row, Column, and Spectral Concentration under Subspace Incoherence

This module establishes the five single-batch Matrix Bernstein concentration bounds required for
incoherence-optimal exact matrix completion under the subspace coherence condition (A0) alone
(without the joint coherence hypothesis (A1)), under standard Lean axioms.

## Main declarations

* `l2_opNorm_fin_one_row`: exact spectral norm `‖A‖ = √(∑ j, A 0 j ^ 2)` of a `1 × n₂` matrix.
* `l2_opNorm_le_trace_of_posSemidef`: trace bound `‖S‖ ≤ S.trace` for real PSD matrices.
* `sum_sq_tangentProjMatrix_row_le`: row-norm bound for tangent-projected standard basis matrices.
* `card_tangentRIP_bad_le`: single-batch tangent-space restricted isometry tail bound.
* `card_samplingOp_opNorm_bad_le`: single-batch spectral-norm concentration from row/column bounds.
* `card_tangentSampling_infNorm_bad_le`: single-batch entrywise `ℓ_∞` contraction on `T`.
* `card_tangentSampling_rowNorm_bad_le`: single-batch row `ℓ_{2,∞}` contraction on `T`.
* `card_tangentSampling_colNorm_bad_le`: single-batch column `ℓ_{2,∞}` contraction on `T`.

## References

* E. J. Candès and B. Recht, "Exact matrix completion via convex optimization," *Found. Comput.
  Math.* **9** (2009), no. 6, 717–772.
* D. Gross, "Recovering low-rank matrices from few coefficients in any basis," *IEEE Trans.
  Inform. Theory* **57** (2011), no. 3, 1548–1566.
* B. Recht, "A simpler approach to matrix completion," *J. Mach. Learn. Res.* **12** (2011),
  3413–3430.
* Y. Chen, "Incoherence-optimal matrix completion," *IEEE Trans. Inform. Theory* **61** (2015),
  no. 5, 2909–2923.
-/

public section

namespace PaperLib.Optimization.Convex.CandesRechtFdn.RowColConcentration

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open PaperLib.MatrixCompletion

/-! ### Private Algebraic and Analytic Helpers -/

private lemma exp_neg_mul_log_eq_zpow {n k : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(k : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (Nat.cast_pos.mpr hn)]

private lemma mul_exp_neg_ten_log {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.exp (-10 * Real.log (n : ℝ)) = (n : ℝ) ^ (-9 : ℤ) := by
  have h10 := exp_neg_mul_log_eq_zpow (n := n) (k := 10) hn
  push_cast at h10; rw [h10]
  conv_lhs => arg 1; rw [← zpow_one (n : ℝ)]
  rw [← zpow_add₀ (Nat.cast_pos.mpr hn).ne']; norm_num

private lemma sq_mul_exp_neg_ten_log {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * Real.exp (-10 * Real.log (n : ℝ)) = (n : ℝ) ^ (-8 : ℤ) := by
  have h10 := exp_neg_mul_log_eq_zpow (n := n) (k := 10) hn
  push_cast at h10; rw [h10, ← zpow_natCast (n : ℝ) 2, ← zpow_add₀ (Nat.cast_pos.mpr hn).ne']
  norm_num

private lemma max_dim_props {n₁ n₂ : ℕ} (n : ℕ) (N : ℝ) (hn : n = max n₁ n₂)
    (hN : N = (n₁ : ℝ) * (n₂ : ℝ)) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hnmax : 2 ≤ max n₁ n₂) :
    (2 : ℝ) ≤ n ∧ (0 : ℝ) < n ∧ (1 / 2 : ℝ) < Real.log (n : ℝ) ∧ 0 < N := by
  subst hn hN
  have hge2 : (2 : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast hnmax
  have hlog : (1 / 2 : ℝ) < Real.log (max n₁ n₂ : ℕ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hge2)
  exact ⟨hge2, by linarith, hlog, mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)⟩

private lemma batch_setup_props {n₁ n₂ r s : ℕ} {μ₀ : ℝ} (n : ℕ) (N : ℝ)
    (hn : n = max n₁ n₂) (hN : N = (n₁ : ℝ) * (n₂ : ℝ))
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂) (hμ₀_ge : 1 ≤ μ₀)
    (hs_ge : 1600 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ)) :
    Nonempty (Fin n₁) ∧ Nonempty (Fin n₂) ∧ (2 : ℝ) ≤ n ∧ (0 : ℝ) < n ∧
      (1 / 2 : ℝ) < Real.log (n : ℝ) ∧ 0 < N ∧ (1 : ℝ) ≤ r ∧ (0 : ℝ) < s := by
  obtain ⟨hge2, hpos, hlog, hNpos⟩ := max_dim_props n N hn hN hn₁ hn₂ hnmax
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨⟨⟨0, hn₁⟩⟩, ⟨⟨0, hn₂⟩⟩, hge2, hpos, hlog, hNpos, hr1,
    lt_of_lt_of_le (by positivity) hs_ge⟩

private lemma neg_div_le_neg_ten_log {s μ₀ n r C W : ℝ}
    (hs : 0 < s) (hμ : 0 < μ₀) (hn : 0 < n) (hr : 0 < r) (hC : 0 < C) (hW : 0 < W)
    (hlog : 0 < Real.log n) (hC_le : 10 * C ≤ 1600)
    (hs_ge : 1600 * μ₀ * n * r * Real.log n ≤ s) :
    -W / (C * W * μ₀ * n * r / s) ≤ -10 * Real.log n := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hs
  rw [show s * (-10 * Real.log n * (C * W * μ₀ * n * r / s)) =
    -(10 * C * μ₀ * n * r * Real.log n) * W by field_simp]
  have hnn : 0 ≤ μ₀ * n * r * Real.log n := by positivity
  have h2 : 10 * C * μ₀ * n * r * Real.log n ≤ s :=
    (by nlinarith : 10 * C * μ₀ * n * r * Real.log n ≤ 1600 * μ₀ * n * r * Real.log n).trans hs_ge
  nlinarith

private lemma sum_sq_orthProj_row_eq_diag {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (i : Fin n) : ∑ j : Fin n, ((U * Uᵀ) i j) ^ 2 = (U * Uᵀ) i i := by
  have hidem : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
  have h := congrFun (congrFun hidem i) i; rw [Matrix.mul_apply] at h; rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (U * Uᵀ) j i = (U * Uᵀ) i j by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (Matrix.transpose_mul U Uᵀ) i) j, sq]

private lemma orthProj_diag_nonneg {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    0 ≤ (U * Uᵀ) i i := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ by
    simp [Matrix.transpose_apply, mul_self_nonneg]

private lemma abs_orthProj_le_of_coh {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} {μ₀ : ℝ}
    (hn : 1 ≤ n) (hU_coh : ∀ i : Fin n, (n : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ)) (i a : Fin n) :
    |(U * Uᵀ) i a| ≤ μ₀ * (r : ℝ) / (n : ℝ) := by
  have hdiag (k : Fin n) : (U * Uᵀ) k k ≤ μ₀ * (r : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]; exact hU_coh k
  have hcs : ((U * Uᵀ) i a) ^ 2 ≤ (U * Uᵀ) i i * (U * Uᵀ) a a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ U i k) (fun k ↦ U a k)
  have hnn : 0 ≤ μ₀ * (r : ℝ) / (n : ℝ) := (orthProj_diag_nonneg U i).trans (hdiag i)
  exact abs_le_of_sq_le_sq (hcs.trans
    ((mul_le_mul (hdiag i) (hdiag a) (orthProj_diag_nonneg U a) hnn).trans_eq (sq _).symm)) hnn

private lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [show 0 ≤ 2 * Real.sqrt x * Real.sqrt y by positivity]

private lemma projT_transpose {n₁ n₂ r : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (projT U V X)ᵀ = projT V U Xᵀ := by
  simp only [projT_def, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]; abel

private lemma samplingOp_transpose {n₁ n₂ s : ℕ} (ω : Fin s → Fin n₁ × Fin n₂)
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) : (samplingOp ω Z)ᵀ = samplingOp (Prod.swap ∘ ω) Zᵀ := by
  simp only [samplingOp_def, Matrix.transpose_smul, Matrix.transpose_sum, mul_comm (n₁ : ℝ)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  ext j i; simp [Matrix.transpose_apply, Matrix.single, and_comm]

private lemma tangentSampling_entry_sum_zero {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} (hZT : projT U V Z = Z) (i : Fin n₁) (j : Fin n₂) :
    ∑ a : Fin n₁ × Fin n₂, (s : ℝ)⁻¹ * (Z i j -
        ((n₁ : ℝ) * (n₂ : ℝ)) * Z a.1 a.2 * tangentProjMatrix U V (i, j) a) = 0 := by
  have hPZ : ∑ a : Fin n₁ × Fin n₂, Z a.1 a.2 * tangentProjMatrix U V (i, j) a = Z i j := by
    have h := tangentProjMatrix_mulVec U V Z (i, j); rw [hZT, Matrix.mulVec, dotProduct] at h
    rw [← h]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    show ∑ a : Fin n₁ × Fin n₂, ((n₁ : ℝ) * (n₂ : ℝ)) * Z a.1 a.2 *
        tangentProjMatrix U V (i, j) a = ((n₁ : ℝ) * (n₂ : ℝ)) * Z i j by
      rw [← hPZ, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
    Nat.cast_mul, sub_self, mul_zero]

private lemma tangentSampling_entry_sum_eq {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} (hZT : projT U V Z = Z) (hs_pos : (0 : ℝ) < s)
    (ω : Fin s → Fin n₁ × Fin n₂) (i : Fin n₁) (j : Fin n₂) :
    ∑ k : Fin s, (s : ℝ)⁻¹ * (Z i j -
        ((n₁ : ℝ) * (n₂ : ℝ)) * Z (ω k).1 (ω k).2 * tangentProjMatrix U V (i, j) (ω k)) =
      projT U V (Z - samplingOp ω Z) i j := by
  rw [projT_sub, hZT, Matrix.sub_apply, samplingOp_def, projT_smul, projT_sum,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hs_pos.ne']
  congr 1; rw [div_eq_inv_mul, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [projT_smul, Matrix.smul_apply, smul_eq_mul, tangentProjMatrix_def, Matrix.of_apply]; ring

private lemma sum_sq_tangentSampling_entry_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} (hZT : projT U V Z = Z) (i : Fin n₁) (j : Fin n₂) :
    ∑ a : Fin n₁ × Fin n₂, ((s : ℝ)⁻¹ * (Z i j -
          ((n₁ : ℝ) * (n₂ : ℝ)) * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)) ^ 2 ≤
      (s : ℝ)⁻¹ ^ 2 * (((n₁ : ℝ) * (n₂ : ℝ)) ^ 2 *
        ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (tangentProjMatrix U V (i, j) a) ^ 2) := by
  let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ); let P := tangentProjMatrix U V
  have hPZ : ∑ a : Fin n₁ × Fin n₂, Z a.1 a.2 * P (i, j) a = Z i j := by
    have h := tangentProjMatrix_mulVec U V Z (i, j); rw [hZT, Matrix.mulVec, dotProduct] at h
    rw [← h]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hexp : ∑ a : Fin n₁ × Fin n₂, ((s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * P (i, j) a)) ^ 2 =
      (s : ℝ)⁻¹ ^ 2 *
        (N ^ 2 * ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (P (i, j) a) ^ 2 - N * (Z i j) ^ 2) := by
    simp_rw [show ∀ a : Fin n₁ × Fin n₂,
        ((s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * P (i, j) a)) ^ 2 =
          (s : ℝ)⁻¹ ^ 2 * ((Z i j) ^ 2 - 2 * N * Z i j * (Z a.1 a.2 * P (i, j) a) +
            N ^ 2 * ((Z a.1 a.2) ^ 2 * (P (i, j) a) ^ 2)) from fun a ↦ by ring, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hPZ]
    rw [show ((n₁ * n₂ : ℕ) : ℝ) = N by dsimp only [N]; push_cast; rfl]; ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg (by positivity : 0 ≤ N) (sq_nonneg (Z i j))]) (sq_nonneg _)

private lemma l2_opNorm_samplingOp_row_var_le {n₁ n₂ s : ℕ}
    (Z : Matrix (Fin n₁) (Fin n₂) ℝ) {C : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hC : 0 ≤ C)
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ C) :
    let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
    let f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun a ↦ (s : ℝ)⁻¹ • ((N * Z a.1 a.2) • Matrix.single a.1 a.2 (1 : ℝ) - Z)
    ‖N⁻¹ • ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ (N / (s : ℝ) ^ 2) * C := by
  intro N f
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  let A : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun a ↦ (N * Z a.1 a.2) • Matrix.single a.1 a.2 (1 : ℝ)
  have hsum_A : ∑ a : Fin n₁ × Fin n₂, A a = N • Z := by
    dsimp only [A]; simp_rw [mul_smul, ← Finset.smul_sum, ← matrix_eq_sum_single Z]
  let V1 := N⁻¹ • ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ
  let D1 : Matrix (Fin n₁) (Fin n₁) ℝ :=
    (N / (s : ℝ) ^ 2) • Matrix.diagonal (fun i : Fin n₁ ↦ ∑ j : Fin n₂, (Z i j) ^ 2)
  have hV1_psd : V1.PosSemidef :=
    (Matrix.posSemidef_sum _ fun a _ ↦ by
      simpa using Matrix.posSemidef_self_mul_conjTranspose (f a)).smul (inv_nonneg.mpr hN_pos.le)
  have hsum_AA : ∑ a : Fin n₁ × Fin n₂, A a * (A a)ᵀ =
      N ^ 2 • Matrix.diagonal (fun i : Fin n₁ ↦ ∑ j : Fin n₂, (Z i j) ^ 2) := by
    ext i₁ i₂
    rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    have hterm (i : Fin n₁) (j : Fin n₂) :
        (A (i, j) * (A (i, j))ᵀ) i₁ i₂ = if i₁ = i ∧ i₂ = i then N ^ 2 * (Z i j) ^ 2 else 0 := by
      dsimp only [A]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply]
      have hsing : (∑ k : Fin n₂, Matrix.single i j (1 : ℝ) i₁ k *
          (Matrix.single i j (1 : ℝ))ᵀ k i₂) = if i₁ = i ∧ i₂ = i then 1 else 0 := by
        by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i
        · subst h1 h2; simp [Matrix.single]
        · subst h1; simp [Matrix.single, h2, Ne.symm h2]
        · simp [Matrix.single, h1, Ne.symm h1]
        · simp [Matrix.single, h1, Ne.symm h1]
      rw [hsing]; split_ifs <;> ring
    simp_rw [hterm]
    by_cases h12 : i₁ = i₂
    · subst h12; rw [Finset.sum_comm]
      simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    · simp only [h12, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show ¬ (i₁ = i ∧ i₂ = i) from fun ⟨h1, h2⟩ ↦ h12 (h1.trans h2.symm)]
  have hD1_sub : D1 - V1 = (s : ℝ)⁻¹ ^ 2 • (Z * Zᵀ) := by
    have hV1_eq : V1 = (s : ℝ)⁻¹ ^ 2 • (N⁻¹ • (∑ a, A a * (A a)ᵀ) - Z * Zᵀ) := by
      dsimp only [V1]
      have hterm (a : Fin n₁ × Fin n₂) :
          f a * (f a)ᵀ = (s : ℝ)⁻¹ ^ 2 • (A a * (A a)ᵀ - A a * Zᵀ - Z * (A a)ᵀ + Z * Zᵀ) := by
        dsimp only [f, A]; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← sq]; congr 1; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      simp_rw [hterm, ← Finset.smul_sum, smul_comm N⁻¹ ((s : ℝ)⁻¹ ^ 2)]; congr 1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
        ← Matrix.mul_sum, ← Matrix.transpose_sum, hsum_A, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        show ((n₁ * n₂ : ℕ) : ℝ) = N by dsimp only [N]; push_cast; rfl, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ hN_pos.ne', one_smul]; abel
    rw [hV1_eq, hsum_AA, smul_smul, show N⁻¹ * N ^ 2 = N by field_simp]
    dsimp only [D1]; rw [div_eq_mul_inv, ← inv_pow, mul_comm N ((s : ℝ)⁻¹ ^ 2), ← smul_smul,
      smul_sub, sub_sub_cancel]
  have hD1_sub_psd : (D1 - V1).PosSemidef := by
    rw [hD1_sub]; exact (show (Z * Zᵀ).PosSemidef by
      simpa using Matrix.posSemidef_self_mul_conjTranspose Z).smul (sq_nonneg _)
  refine (l2_opNorm_le_of_posSemidef_sub hV1_psd hD1_sub_psd).trans ?_
  rw [show ‖D1‖ = (N / (s : ℝ) ^ 2) *
    ‖Matrix.diagonal (fun i : Fin n₁ ↦ ∑ j : Fin n₂, (Z i j) ^ 2)‖ by
    dsimp only [D1]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
  exact mul_le_mul_of_nonneg_left (l2_opNorm_diagonal_le _ hC fun i ↦ by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]; exact hZ_row i) (by positivity)

/-! ### 1. Spectral Norm of Row Vectors and Trace Bound for Positive Semidefinite Matrices -/

/-- Exact spectral norm of a `1 × n₂` real matrix: `‖A‖ = √(∑ j, A 0 j ^ 2)`. -/
theorem l2_opNorm_fin_one_row {n₂ : ℕ} (A : Matrix (Fin 1) (Fin n₂) ℝ) :
    ‖A‖ = Real.sqrt (∑ j : Fin n₂, (A 0 j) ^ 2) := by
  refine le_antisymm (by simpa only [Fin.sum_univ_one] using l2_opNorm_le_sqrt_sum_sq A) ?_
  let x : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 (fun j ↦ A 0 j)
  have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin n₂, (A 0 j) ^ 2 := EuclideanSpace.real_norm_sq_eq x
  rw [← show ‖x‖ = Real.sqrt (∑ j : Fin n₂, (A 0 j) ^ 2) by
    rw [← hx_sq, Real.sqrt_sq (norm_nonneg x)]]
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; exact norm_nonneg A
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
        show (A.toEuclideanLin x).ofLp 0 = ‖x‖ ^ 2 by
          rw [hx_sq]; change ∑ j : Fin n₂, A 0 j * x.ofLp j = ∑ j : Fin n₂, (A 0 j) ^ 2
          exact Finset.sum_congr rfl fun j _ ↦ by simp [x, sq]]
    have hAx : ‖A.toEuclideanLin x‖ = ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg (A.toEuclideanLin x), sq_nonneg ‖x‖]
    have hle : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap x
    rw [hAx, sq] at hle; exact le_of_mul_le_mul_right hle hx_pos

/-- Spectral-norm trace bound: for every real positive semidefinite matrix `S`, `‖S‖ ≤ S.trace`. -/
theorem l2_opNorm_le_trace_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) : ‖S‖ ≤ S.trace := by
  have hSh : S.IsHermitian := hS.isHermitian
  have heig_nn (i : α) : 0 ≤ hSh.eigenvalues i := hS.eigenvalues_nonneg i
  have htr_eq : S.trace = ∑ i : α, hSh.eigenvalues i := hSh.trace_eq_sum_eigenvalues
  have htr_nn : 0 ≤ S.trace := by rw [htr_eq]; exact Finset.sum_nonneg fun i _ ↦ heig_nn i
  let D : Matrix α α ℝ := Matrix.diagonal (fun _ : α ↦ S.trace)
  have hsub_psd : (D - S).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(show D.IsHermitian by
        ext i j; simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, eq_comm]).sub hSh,
        fun v ↦ ?_⟩
    let x : EuclideanSpace ℝ α := WithLp.toLp 2 v
    have hnorm_x : star v ⬝ᵥ v = ∑ i : α, (hSh.eigenvectorBasis.repr x i) ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ∑ i : α, (hSh.eigenvectorBasis.repr x i) ^ 2 := by
        rw [← hSh.eigenvectorBasis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
      rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa [dotProduct, sq, x] using h1
    have hSx_vec : S.toEuclideanLin x =
        ∑ i : α,
          (hSh.eigenvalues i * hSh.eigenvectorBasis.repr x i) • hSh.eigenvectorBasis i := by
      conv_lhs => rw [← hSh.eigenvectorBasis.sum_repr' x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← hSh.eigenvectorBasis.repr_apply_apply x i, mul_comm, mul_smul]; congr 1
      apply PiLp.ext; intro j
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrFun (hSh.mulVec_eigenvectorBasis i) j
    have hSv : star v ⬝ᵥ S.mulVec v =
        ∑ i : α, hSh.eigenvalues i * (hSh.eigenvectorBasis.repr x i) ^ 2 := by
      have hinner : star v ⬝ᵥ S.mulVec v = inner ℝ x (S.toEuclideanLin x) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm, x]
      rw [hinner, ← hSh.eigenvectorBasis.repr.inner_map_map, hSx_vec,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (hSh.eigenvectorBasis.repr (∑ i : α, (hSh.eigenvalues i *
          hSh.eigenvectorBasis.repr x i) • hSh.eigenvectorBasis i)).ofLp j =
          hSh.eigenvalues j * hSh.eigenvectorBasis.repr x j by
        rw [map_sum]; simp [map_smul, hSh.eigenvectorBasis.repr_self, Pi.single_apply]]
      simp [sq]; ring
    have hDv : star v ⬝ᵥ D.mulVec v = S.trace * (star v ⬝ᵥ v) := by
      simp only [D, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Matrix.sub_mulVec, dotProduct_sub, hDv, hnorm_x, hSv, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle : hSh.eigenvalues i ≤ S.trace :=
      htr_eq ▸ Finset.single_le_sum (f := hSh.eigenvalues) (fun j _ ↦ heig_nn j) (Finset.mem_univ i)
    rw [show S.trace * (hSh.eigenvectorBasis.repr x i) ^ 2 -
        hSh.eigenvalues i * (hSh.eigenvectorBasis.repr x i) ^ 2 =
        (S.trace - hSh.eigenvalues i) * (hSh.eigenvectorBasis.repr x i) ^ 2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  exact (l2_opNorm_le_of_posSemidef_sub hS hsub_psd).trans
    (l2_opNorm_diagonal_le _ htr_nn fun _ ↦ by rw [abs_of_nonneg htr_nn])

/-! ### 2. Row-Norm Bound for Tangent-Projected Basis Matrices -/

/-- Row-norm bound for tangent-projected standard basis matrices: if `Vᵀ * V = 1`, then
`∑ j, (P_T)_{(i,j),(a,b)} ^ 2 ≤ ((U * Uᵀ) i a) ^ 2 + if i = a then (V * Vᵀ) b b else 0`. -/
theorem sum_sq_tangentProjMatrix_row_le {n₁ n₂ r : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) {V : Matrix (Fin n₂) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) (i a : Fin n₁) (b : Fin n₂) :
    ∑ j : Fin n₂, (tangentProjMatrix U V (i, j) (a, b)) ^ 2 ≤
      ((U * Uᵀ) i a) ^ 2 + if i = a then (V * Vᵀ) b b else 0 := by
  let u : ℝ := (U * Uᵀ) i a; let v : Fin n₂ → ℝ := fun j ↦ (V * Vᵀ) b j
  let δi : ℝ := if i = a then 1 else 0
  have hv_sum_sq : ∑ j : Fin n₂, (v j) ^ 2 = v b := sum_sq_orthProj_row_eq_diag hV b
  have hentry (j : Fin n₂) :
      tangentProjMatrix U V (i, j) (a, b) =
        u * ((if j = b then (1 : ℝ) else 0) - v j) + δi * v j := by
    rw [tangentProjMatrix_def, Matrix.of_apply, projT_def, Matrix.sub_apply, Matrix.add_apply]
    have h1 (j : Fin n₂) : (U * Uᵀ * Matrix.single a b (1 : ℝ)) i j = if j = b then u else 0 := by
      rw [Matrix.mul_apply]; by_cases h : j = b
      · subst h; simp [Matrix.single, u]
      · simp [Matrix.single, h, Ne.symm h]
    have h2 : (Matrix.single a b (1 : ℝ) * (V * Vᵀ)) i j = if i = a then v j else 0 := by
      rw [Matrix.mul_apply]; by_cases h : i = a
      · subst h; simp [Matrix.single, v]
      · simp [Matrix.single, h, Ne.symm h]
    have h3 : (U * Uᵀ * Matrix.single a b (1 : ℝ) * (V * Vᵀ)) i j = u * v j := by
      rw [Matrix.mul_apply]; simp_rw [h1]; simp [v]
    rw [h1 j, h2, h3]; dsimp only [δi]; split_ifs <;> ring
  have hsum_eq :
      ∑ j : Fin n₂, (tangentProjMatrix U V (i, j) (a, b)) ^ 2 = u ^ 2 * (1 - v b) + δi * v b := by
    simp_rw [hentry, show ∀ j : Fin n₂,
        (u * ((if j = b then (1 : ℝ) else 0) - v j) + δi * v j) ^ 2 =
          u ^ 2 * (if j = b then (1 : ℝ) else 0) - 2 * u ^ 2 * (if j = b then v j else 0)
            + u ^ 2 * (v j) ^ 2 + 2 * u * δi * (if j = b then v j else 0)
            - 2 * u * δi * (v j) ^ 2 + δi ^ 2 * (v j) ^ 2 from fun j ↦ by split_ifs <;> ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv_sum_sq]
    rw [show δi ^ 2 = δi by dsimp only [δi]; split_ifs <;> norm_num]; ring
  rw [hsum_eq, show δi * v b = if i = a then (V * Vᵀ) b b else 0 by
    dsimp only [δi, v]; split_ifs <;> ring]
  linarith [mul_nonneg (sq_nonneg u) (orthProj_diag_nonneg V b)]

/-! ### 3. Single-Batch Tangent-Space Restricted Isometry -/

/-- **Single-batch tangent-space restricted isometry** under subspace coherence (A0):
for `s ≥ 1600 μ₀ n r log n`, `ℙ(‖S_ω - P_T‖ ≥ 1/2) ≤ 2 n⁻⁸`. -/
theorem card_tangentRIP_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 2 : ℝ) ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨_, _, hn_ge2, hn_pos, hlog_gt, hN_pos, hr_ge1, hs_pos⟩ :=
    batch_setup_props n N rfl rfl hn₁ hn₂ hr hnmax hμ₀_ge hs_ge
  let P := tangentProjMatrix U V
  have hP_idem : P * P = P := tangentProjMatrix_mul_self hU hV
  have hP_symm : Pᵀ = P := tangentProjMatrix_symm U V
  let A : (Fin n₁ × Fin n₂) → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun a ↦ N • Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun a ↦ (s : ℝ)⁻¹ • (A a - P)
  have hsum_A : ∑ a : Fin n₁ × Fin n₂, A a = N • P := by
    dsimp only [A]; rw [← Finset.smul_sum]; congr 1; ext p q
    rw [Matrix.sum_apply, ← congrFun (congrFun hP_idem p) q, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsym := congrFun (congrFun hP_symm a) q
    rw [Matrix.transpose_apply] at hsym; rw [Matrix.vecMulVec_apply, ← hsym]
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    dsimp only [f]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_A, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      show ((n₁ * n₂ : ℕ) : ℝ) = N by dsimp only [N]; push_cast; rfl, sub_self, smul_zero]
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_tangentProjMatrix_le_one hU hV
  let B : ℝ := 2 * μ₀ * (n : ℝ) * (r : ℝ)
  have hμnr : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have : 1 ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  have hdiag (a : Fin n₁ × Fin n₂) : P a a ≤ B / N := by
    simpa only [P, B, N, hn_cast] using tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh a
  let R : ℝ := 3 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ)
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    dsimp only [f]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have hAa : ‖A a‖ ≤ B := by
      dsimp only [A]; rw [norm_smul, Real.norm_of_nonneg hN_pos.le]
      calc N * ‖Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a)‖
          ≤ N * (∑ p : Fin n₁ × Fin n₂, (P p a) ^ 2) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le _) hN_pos.le
        _ = N * P a a := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV a]
        _ ≤ N * (B / N) := mul_le_mul_of_nonneg_left (hdiag a) hN_pos.le
        _ = B := mul_div_cancel₀ B hN_pos.ne'
    calc ‖A a - P‖ ≤ ‖A a‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ B + 1 := add_le_add hAa hP_norm
      _ ≤ 3 * μ₀ * (n : ℝ) * (r : ℝ) := by dsimp only [B]; linarith
  have hf_sym (a : Fin n₁ × Fin n₂) : (f a)ᵀ = f a := by
    dsimp only [f, A]; rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
      hP_symm]; congr 2; ext p q; simp [Matrix.vecMulVec_apply]
  let v : ℝ := B / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v, B]; positivity
  have hvar : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    rw [show (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N by simp [N, Fintype.card_prod]]
    let Vsum := N⁻¹ • ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ
    have hV_psd : Vsum.PosSemidef :=
      (Matrix.posSemidef_sum _ fun a _ ↦ by
        simpa using Matrix.posSemidef_self_mul_conjTranspose (f a)).smul (inv_nonneg.mpr hN_pos.le)
    have hA_sq (a : Fin n₁ × Fin n₂) : A a * A a = (N * P a a) • A a := by
      dsimp only [A]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hvv : Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) *
          Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) =
          (P a a) • Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) := by
        ext p q; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
        simp_rw [Matrix.vecMulVec_apply]
        calc ∑ x : Fin n₁ × Fin n₂, (P p a * P x a) * (P x a * P q a)
            = (∑ x : Fin n₁ × Fin n₂, (P x a) ^ 2) * (P p a * P q a) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
          _ = P a a * (P p a * P q a) := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV a]
      rw [hvv, smul_smul, smul_smul]; congr 1; ring
    have hV_eq : Vsum = (s : ℝ)⁻¹ ^ 2 • (N⁻¹ • (∑ a, A a * A a) - P) := by
      dsimp only [Vsum]
      have hterm (a : Fin n₁ × Fin n₂) :
          f a * (f a)ᵀ = (s : ℝ)⁻¹ ^ 2 • (A a * A a - A a * P - P * A a + P) := by
        rw [hf_sym a]; dsimp only [f]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
        congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, hP_idem]; abel
      simp_rw [hterm, ← Finset.smul_sum, smul_comm N⁻¹ ((s : ℝ)⁻¹ ^ 2)]; congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum_A, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [show ((n₁ * n₂ : ℕ) : ℝ) = N by dsimp only [N]; push_cast; rfl,
        Matrix.smul_mul, Matrix.mul_smul, hP_idem, smul_add, smul_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ hN_pos.ne', one_smul]; abel
    have hB_sub_V : (v • P - Vsum).PosSemidef := by
      have hv_eq : v = (s : ℝ)⁻¹ ^ 2 * B := by
        dsimp only [v]; rw [div_eq_mul_inv, ← inv_pow, mul_comm]
      have h1 : v • P - Vsum = (s : ℝ)⁻¹ ^ 2 •
          (N⁻¹ • (∑ a : Fin n₁ × Fin n₂, (B - N * P a a) • A a) + P) := by
        rw [hV_eq, hv_eq, mul_smul, ← smul_sub]; congr 1
        have hsum_diff : ∑ a : Fin n₁ × Fin n₂, (B - N * P a a) • A a =
            B • (N • P) - ∑ a, A a * A a := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_A, ← hA_sq]
        rw [hsum_diff, smul_sub, smul_smul B N P, smul_smul,
          show N⁻¹ * (B * N) = B by field_simp]; abel
      rw [h1]
      refine (((Matrix.posSemidef_sum _ fun a _ ↦ ?_).smul
        (inv_nonneg.mpr hN_pos.le)).add ?_).smul (sq_nonneg _)
      · have hle : N * P a a ≤ B := (mul_le_mul_of_nonneg_left (hdiag a) hN_pos.le).trans_eq
          (mul_div_cancel₀ B hN_pos.ne')
        exact ((posSemidef_vecMulVec_self (fun p ↦ P p a)).smul hN_pos.le).smul (by linarith)
      · rw [show P = P * Pᴴ by change P = P * Pᵀ; rw [hP_symm, hP_idem]]
        exact Matrix.posSemidef_self_mul_conjTranspose P
    calc ‖Vsum‖ ≤ ‖v • P‖ := l2_opNorm_le_of_posSemidef_sub hV_psd hB_sub_V
      _ = v * ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg hv_nn]
      _ ≤ v := (mul_le_mul_of_nonneg_left hP_norm hv_nn).trans_eq (mul_one v)
  have hbern := card_l2_opNorm_sum_ge_le f s hmean (by dsimp only [R]; positivity) hbound hv_nn
    hvar (by simpa only [hf_sym] using hvar) (t := 1 / 2) (by norm_num)
  have hsum_eq (ω : Fin s → Fin n₁ × Fin n₂) :
      ∑ k : Fin s, f (ω k) = tangentSamplingMatrix U V ω - tangentProjMatrix U V := by
    dsimp only [f, A]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, tangentSamplingMatrix_eq_sum]
    congr 1; rw [div_eq_inv_mul]
  simp_rw [hsum_eq] at hbern
  rw [show (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = (n₁ : ℝ) * (n₂ : ℝ) by
    simp [Fintype.card_prod]] at hbern
  have hdim : (((Fintype.card (Fin n₁ × Fin n₂) +
      Fintype.card (Fin n₁ × Fin n₂) : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hn_pos.le]
  have hexp : -(1 / 2 : ℝ) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * (1 / 2)) ≤ -10 * Real.log n := by
    rw [show 4 * ((s : ℝ) * v) + 2 * R * (1 / 2) =
        44 * (1 / 2 : ℝ) ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) by
      dsimp only [v, B, R]; field_simp; ring]
    exact neg_div_le_neg_ten_log hs_pos (by linarith) hn_pos (by positivity)
      (by norm_num) (by norm_num) (by linarith) (by norm_num) hs_ge
  exact (hbern.trans (mul_le_mul hdim (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _)
    (by positivity))).trans_eq (by rw [mul_assoc, sq_mul_exp_neg_ten_log (by omega)])

/-! ### 4. Single-Batch Spectral Concentration from Row–Column Norms -/

/-- **Single-batch spectral-norm concentration** from entrywise, row, and column `ℓ₂` bounds:
for `s ≥ 1600 μ₀ n r log n`, `ℙ(‖R_ω(Z) - Z‖ ≥ d / 4) ≤ 2 n⁻⁹`. -/
theorem card_samplingOp_opNorm_bad_le {n₁ n₂ r s : ℕ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hμ₀_ge : 1 ≤ μ₀) (hd : 0 < d)
    (hZ_inf : ∀ i j, |Z i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)))
    (hZ_col : ∀ j : Fin n₂, ∑ i : Fin n₁, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 4 : ℝ) * d ≤ ‖samplingOp ω Z - Z‖).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-9 : ℤ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨_, _, hn_ge2, hn_pos, hlog_gt, hN_pos, hr_ge1, hs_pos⟩ :=
    batch_setup_props n N rfl rfl hn₁ hn₂ hr hnmax hμ₀_ge hs_ge
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have h1_le : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
  have h2_le : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
  let A : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun a ↦ (N * Z a.1 a.2) • Matrix.single a.1 a.2 (1 : ℝ)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ := fun a ↦ (s : ℝ)⁻¹ • (A a - Z)
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    dsimp only [f]
    have hsum_A : ∑ a : Fin n₁ × Fin n₂, A a = N • Z := by
      dsimp only [A]; simp_rw [mul_smul, ← Finset.smul_sum, ← matrix_eq_sum_single Z]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_A, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      show ((n₁ * n₂ : ℕ) : ℝ) = N by dsimp only [N]; push_cast; rfl, sub_self, smul_zero]
  let R : ℝ := 2 * d * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ)
  have hZ_norm : ‖Z‖ ≤ d * μ₀ * (n : ℝ) * (r : ℝ) := by
    have hfrob : ∑ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * μ₀ * (r : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hZ_row i).trans_eq (by simp; field_simp)
    have hsq_le : d ^ 2 * μ₀ * (r : ℝ) ≤ (d * μ₀ * (n : ℝ) * (r : ℝ)) ^ 2 := by
      have hμr1 : 1 ≤ μ₀ * (r : ℝ) := by nlinarith
      have hμnr : μ₀ * (r : ℝ) ≤ μ₀ * (n : ℝ) * (r : ℝ) := by nlinarith
      have hμr_le : μ₀ * (r : ℝ) ≤ (μ₀ * (n : ℝ) * (r : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg d]
    exact (l2_opNorm_le_sqrt_sum_sq Z).trans
      ((Real.sqrt_le_sqrt (hfrob.trans hsq_le)).trans_eq (Real.sqrt_sq (by positivity)))
  have hsqrtN_le : Real.sqrt N ≤ (n : ℝ) := by
    have hN_le : N ≤ (n : ℝ) ^ 2 := by
      dsimp only [N]; nlinarith [mul_le_mul h1_le h2_le hn₂_pos.le hn_pos.le]
    exact (Real.sqrt_le_sqrt hN_le).trans_eq (Real.sqrt_sq hn_pos.le)
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    dsimp only [f, R]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have hAa : ‖A a‖ ≤ d * μ₀ * (n : ℝ) * (r : ℝ) := by
      dsimp only [A]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hN_pos]
      have hNsqrt : N * (d * μ₀ * (r : ℝ) / Real.sqrt N) = Real.sqrt N * (d * μ₀ * (r : ℝ)) := by
        have hsq := Real.mul_self_sqrt hN_pos.le
        field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; nlinarith [hsq]
      calc N * |Z a.1 a.2| * ‖Matrix.single a.1 a.2 (1 : ℝ)‖
          ≤ N * (d * μ₀ * (r : ℝ) / Real.sqrt N) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hZ_inf a.1 a.2) hN_pos.le)
              (l2_opNorm_single_one_le a.1 a.2) (norm_nonneg _) (by positivity)
        _ = Real.sqrt N * (d * μ₀ * (r : ℝ)) := by rw [mul_one, hNsqrt]
        _ ≤ d * μ₀ * (n : ℝ) * (r : ℝ) :=
            (mul_le_mul_of_nonneg_right hsqrtN_le (by positivity)).trans_eq (by ring)
    linarith [norm_sub_le (A a) Z, hAa, hZ_norm]
  let v : ℝ := d ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by simp [N, Fintype.card_prod]
  have hvar₁ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    rw [hcardN]
    have hrow_var := l2_opNorm_samplingOp_row_var_le (s := s) Z hn₁ hn₂ (by positivity) hZ_row
    have heq : (N / (s : ℝ) ^ 2) * (d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ))) =
        d ^ 2 * μ₀ * (n₂ : ℝ) * (r : ℝ) / (s : ℝ) ^ 2 := by dsimp only [N]; field_simp
    refine (hrow_var.trans_eq heq).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have : 0 ≤ d ^ 2 * μ₀ * (r : ℝ) := by positivity
    nlinarith
  have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
    rw [hcardN]
    have hZ_col' : ∀ j : Fin n₂, ∑ i : Fin n₁, (Zᵀ j i) ^ 2 ≤
        d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) :=
      fun j ↦ by simpa only [Matrix.transpose_apply] using hZ_col j
    have hcol_var := l2_opNorm_samplingOp_row_var_le (s := s) Zᵀ hn₂ hn₁ (by positivity) hZ_col'
    let g : Fin n₂ × Fin n₁ → Matrix (Fin n₂) (Fin n₁) ℝ := fun b ↦
      (s : ℝ)⁻¹ • (((n₂ : ℝ) * (n₁ : ℝ) * Zᵀ b.1 b.2) • Matrix.single b.1 b.2 (1 : ℝ) - Zᵀ)
    have hswap_eq : N⁻¹ • ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a =
        ((n₂ : ℝ) * (n₁ : ℝ))⁻¹ • ∑ b : Fin n₂ × Fin n₁, g b * (g b)ᵀ := by
      have hNcomm : N = (n₂ : ℝ) * (n₁ : ℝ) := mul_comm _ _
      rw [hNcomm]; congr 1
      refine Fintype.sum_equiv (Equiv.prodComm (Fin n₁) (Fin n₂)) _ _ fun a ↦ ?_
      have hft : (f a)ᵀ = g (a.2, a.1) := by
        dsimp only [f, A, g]
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, hNcomm]
        congr 2; congr 1; ext j i; simp [Matrix.transpose_apply, Matrix.single, and_comm]
      dsimp only [Equiv.prodComm_apply, Prod.swap]; rw [← hft, Matrix.transpose_transpose]
    rw [hswap_eq]
    have heq : (((n₂ : ℝ) * (n₁ : ℝ)) / (s : ℝ) ^ 2) * (d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ))) =
        d ^ 2 * μ₀ * (n₁ : ℝ) * (r : ℝ) / (s : ℝ) ^ 2 := by field_simp
    refine (hcol_var.trans_eq heq).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have : 0 ≤ d ^ 2 * μ₀ * (r : ℝ) := by positivity
    nlinarith
  have hbern := card_l2_opNorm_sum_ge_le f s hmean (by dsimp only [R]; positivity) hbound hv_nn
    hvar₁ hvar₂ (t := (1 / 4 : ℝ) * d) (by positivity)
  have hsum_eq (ω : Fin s → Fin n₁ × Fin n₂) : ∑ k : Fin s, f (ω k) = samplingOp ω Z - Z := by
    dsimp only [f, A]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hs_pos.ne', one_smul, samplingOp_def]
    congr 1; simp_rw [mul_smul, ← Finset.smul_sum, smul_smul, div_eq_inv_mul]; dsimp only [N]
  simp_rw [hsum_eq] at hbern; rw [hcardN] at hbern
  have hdim : (((Fintype.card (Fin n₁) + Fintype.card (Fin n₂) : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_add]; linarith
  have hexp : -((1 / 4 : ℝ) * d) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d)) ≤
      -10 * Real.log (n : ℝ) := by
    rw [show 4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d) =
        80 * ((1 / 4 : ℝ) * d) ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) by
      dsimp only [v, R]; field_simp; ring]
    exact neg_div_le_neg_ten_log hs_pos (by linarith) hn_pos (by positivity)
      (by norm_num) (by positivity) (by linarith) (by norm_num) hs_ge
  exact (hbern.trans (mul_le_mul hdim (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _)
    (by positivity))).trans_eq (by rw [mul_assoc, mul_exp_neg_ten_log (by omega)])

/-! ### 5. Single-Batch Entrywise `ℓ_∞` Contraction -/

private lemma card_tangentSampling_singleEntry_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ α : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hα : 0 < α) (hZ : ∀ i j, |Z i j| ≤ α)
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ))
    (p : Fin n₁ × Fin n₂) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-10 : ℤ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨_, _, hn_ge2, hn_pos, hlog_gt, hN_pos, hr_ge1, hs_pos⟩ :=
    batch_setup_props n N rfl rfl hn₁ hn₂ hr hnmax hμ₀_ge hs_ge
  have hμnr : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have : 1 ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  let P := tangentProjMatrix U V
  have hP_symm : Pᵀ = P := tangentProjMatrix_symm U V
  let g : (Fin n₁ × Fin n₂) → ℝ := fun a ↦ (s : ℝ)⁻¹ * (Z p.1 p.2 - N * Z a.1 a.2 * P p a)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin 1) (Fin 1) ℝ := fun a ↦ Matrix.of fun _ _ ↦ g a
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    ext i j; rw [Matrix.sum_apply, Matrix.zero_apply]
    exact tangentSampling_entry_sum_zero hZT p.1 p.2
  let R : ℝ := 3 * μ₀ * (n : ℝ) * (r : ℝ) * α / (s : ℝ)
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    rw [l2_opNorm_fin_one]; dsimp only [g, R]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have hP_le : |P p a| ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) / N := by
      simpa only [P, N, hn_cast] using abs_tangentProjMatrix_le hU hV hn₁ hn₂ hU_coh hV_coh p a
    have hterm2 : |N * Z a.1 a.2 * P p a| ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) * α := by
      rw [abs_mul, abs_mul, abs_of_pos hN_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hZ a.1 a.2) hN_pos.le) hP_le (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp)
    have habs := (abs_sub (Z p.1 p.2) (N * Z a.1 a.2 * P p a)).trans
      (add_le_add (hZ p.1 p.2) hterm2)
    nlinarith
  let v : ℝ := 2 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by simp [N, Fintype.card_prod]
  have hvar_val : N⁻¹ * ∑ a : Fin n₁ × Fin n₂, (g a) ^ 2 ≤ v := by
    have hsum_Z2P2 : ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 ≤ α ^ 2 * P p p := by
      calc ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (P p a) ^ 2
          ≤ ∑ a : Fin n₁ × Fin n₂, α ^ 2 * (P p a) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
              (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hZ a.1 a.2) 2) (sq_nonneg _)
        _ = α ^ 2 * ∑ a : Fin n₁ × Fin n₂, (P a p) ^ 2 := by
            rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hsym := congrFun (congrFun hP_symm p) a
            rw [Matrix.transpose_apply] at hsym; rw [hsym]
        _ = α ^ 2 * P p p := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV p]
    have hPpp : P p p ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) / N := by
      simpa only [P, N, hn_cast] using tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh p
    refine ((mul_le_mul_of_nonneg_left (sum_sq_tangentSampling_entry_le hZT p.1 p.2)
      (inv_nonneg.mpr hN_pos.le)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hsum_Z2P2.trans (mul_le_mul_of_nonneg_left hPpp (sq_nonneg α)))
      (sq_nonneg N)) (sq_nonneg _)) (inv_nonneg.mpr hN_pos.le))).trans_eq
      (by dsimp only [v, N]; field_simp)
  have hvar₁ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    have heq : ((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) • ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ =
        Matrix.of fun (_ _ : Fin 1) ↦ N⁻¹ * ∑ a : Fin n₁ × Fin n₂, (g a) ^ 2 := by
      rw [hcardN]; ext i j; fin_cases i; fin_cases j
      simp [f, Matrix.sum_apply, Matrix.mul_apply, sq]
    rw [heq, l2_opNorm_fin_one, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun a _ ↦ sq_nonneg (g a)))]
    exact hvar_val
  have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
    simpa only [show ∀ a, (f a)ᵀ = f a from fun a ↦ by ext i j; fin_cases i; fin_cases j; simp [f]]
      using hvar₁
  have hbern := card_l2_opNorm_sum_ge_le f s hmean (by dsimp only [R]; positivity) hbound hv_nn
    hvar₁ hvar₂ (t := (1 / 2 : ℝ) * α) (by positivity)
  have hsum_norm (ω : Fin s → Fin n₁ × Fin n₂) :
      ‖∑ k : Fin s, f (ω k)‖ = |projT U V (Z - samplingOp ω Z) p.1 p.2| := by
    rw [show ∑ k : Fin s, f (ω k) =
        Matrix.of fun (_ _ : Fin 1) ↦ projT U V (Z - samplingOp ω Z) p.1 p.2 by
      ext i j; fin_cases i; fin_cases j; rw [Matrix.sum_apply, Matrix.of_apply]
      exact tangentSampling_entry_sum_eq hZT hs_pos ω p.1 p.2, l2_opNorm_fin_one]
  simp_rw [hsum_norm] at hbern; rw [hcardN] at hbern
  have hexp : -((1 / 2 : ℝ) * α) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * α)) ≤
      -10 * Real.log (n : ℝ) := by
    rw [show 4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * α) =
        44 * ((1 / 2 : ℝ) * α) ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) by
      dsimp only [v, R]; field_simp; ring]
    exact neg_div_le_neg_ten_log hs_pos (by linarith) hn_pos (by positivity)
      (by norm_num) (by positivity) (by linarith) (by norm_num) hs_ge
  have h10 : 2 * Real.exp (-10 * Real.log (n : ℝ)) = 2 * (n : ℝ) ^ (-10 : ℤ) := by
    have h := exp_neg_mul_log_eq_zpow (n := n) (k := 10) (by omega)
    push_cast at h; rw [h]
  refine (hbern.trans ?_).trans_eq h10
  simp only [Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- **Single-batch entrywise `ℓ_∞` contraction** on the tangent space under subspace coherence
(A0): if `P_T(Z) = Z` and `|Z_{i,j}| ≤ α`, then for `s ≥ 1600 μ₀ n r log n`,
`ℙ(∃ p, |P_T(Z - R_ω(Z))_p| ≥ α / 2) ≤ 2 n⁻⁸`. -/
theorem card_tangentSampling_infNorm_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ α : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hα : 0 < α) (hZ : ∀ i j, |Z i j| ≤ α)
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ p : Fin n₁ × Fin n₂,
          (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  obtain ⟨_, hn_pos, _, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hunion :
      (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ∃ p : Fin n₁ × Fin n₂,
            (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card ≤
        ∑ p : Fin n₁ × Fin n₂, (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨p, hp⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hN_le : N ≤ (n : ℝ) ^ 2 := by
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
    dsimp only [N]; nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hn_pos.le]
  rw [hn_cast]
  have hs1 : ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ p : Fin n₁ × Fin n₂,
          (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s) ≤
      ∑ p : Fin n₁ × Fin n₂, ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hunion) (pow_nonneg hN_pos.le s)).trans_eq
      (Finset.sum_div _ _ _)
  have hs2 : (∑ p : Fin n₁ × Fin n₂, ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
      (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s)) ≤
      N * (2 * (n : ℝ) ^ (-10 : ℤ)) :=
    (Finset.sum_le_sum (g := fun _ ↦ 2 * (n : ℝ) ^ (-10 : ℤ)) fun p _ ↦ by
      rw [← hn_cast]
      exact card_tangentSampling_singleEntry_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge
        hU_coh hV_coh hZT hα hZ hs_ge p).trans_eq (by simp [N])
  refine (hs1.trans hs2).trans ((mul_le_mul_of_nonneg_right hN_le (by positivity)).trans_eq ?_)
  rw [← mul_assoc, mul_comm ((n : ℝ) ^ 2) 2, mul_assoc, ← zpow_natCast (n : ℝ) 2,
    ← zpow_add₀ hn_pos.ne']; norm_num

/-! ### 6. Single-Batch Row and Column `ℓ_{2,∞}` Contraction -/

private lemma singleRow_norm_bound {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hd : 0 < d) (hs_pos : (0 : ℝ) < s)
    (hZ_inf : ∀ i j, |Z i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)))
    (i : Fin n₁) (a : Fin n₁ × Fin n₂) :
    ‖Matrix.of fun (_ : Fin 1) (j : Fin n₂) ↦
        (s : ℝ)⁻¹ * (Z i j - ((n₁ : ℝ) * (n₂ : ℝ)) * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)‖ ≤
      3 * (d * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))) * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) / (s : ℝ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  rw [(Nat.cast_max n₁ n₂).symm]
  obtain ⟨hn_ge2, hn_pos, _, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1_le : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
  have h2_le : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
  have hμnr : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have : 1 ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  let β : ℝ := d * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_sq : β ^ 2 = d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) := by
    dsimp only [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  let B_row : Matrix (Fin 1) (Fin n₂) ℝ := Matrix.of fun _ j ↦ Z i j
  let A_row : Matrix (Fin 1) (Fin n₂) ℝ :=
    (N * Z a.1 a.2) • Matrix.of fun _ j ↦ tangentProjMatrix U V (i, j) a
  have hfa : (Matrix.of fun (_ : Fin 1) (j : Fin n₂) ↦
      (s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)) =
      (s : ℝ)⁻¹ • (B_row - A_row) := by
    ext k j; fin_cases k; simp [B_row, A_row, mul_sub, mul_assoc]
  rw [hfa, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hs_pos.le
  have hB_norm : ‖B_row‖ ≤ β := by
    rw [l2_opNorm_fin_one_row]
    exact (Real.sqrt_le_sqrt (by rw [hβ_sq]; exact hZ_row i)).trans_eq (Real.sqrt_sq hβ_pos.le)
  have hProw_sqrt : Real.sqrt (∑ j : Fin n₂, (tangentProjMatrix U V (i, j) a) ^ 2) ≤
      μ₀ * (r : ℝ) / (n₁ : ℝ) + Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ)) := by
    have hif_nn : 0 ≤ if i = a.1 then (V * Vᵀ) a.2 a.2 else 0 := by
      split_ifs; · exact orthProj_diag_nonneg V a.2
      · exact le_rfl
    have hif_le : (if i = a.1 then (V * Vᵀ) a.2 a.2 else 0) ≤ μ₀ * (r : ℝ) / (n₂ : ℝ) := by
      split_ifs; · rw [le_div_iff₀ hn₂_pos, mul_comm]; exact hV_coh a.2
      · positivity
    calc Real.sqrt (∑ j : Fin n₂, (tangentProjMatrix U V (i, j) a) ^ 2)
        ≤ Real.sqrt (((U * Uᵀ) i a.1) ^ 2 + if i = a.1 then (V * Vᵀ) a.2 a.2 else 0) :=
          Real.sqrt_le_sqrt (sum_sq_tangentProjMatrix_row_le U hV i a.1 a.2)
      _ ≤ Real.sqrt (((U * Uᵀ) i a.1) ^ 2) +
            Real.sqrt (if i = a.1 then (V * Vᵀ) a.2 a.2 else 0) :=
          sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) hif_nn
      _ ≤ μ₀ * (r : ℝ) / (n₁ : ℝ) + Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ)) := by
          rw [Real.sqrt_sq_eq_abs]
          exact add_le_add (abs_orthProj_le_of_coh hn₁ hU_coh i a.1) (Real.sqrt_le_sqrt hif_le)
  have hNZ_le : N * |Z a.1 a.2| ≤ Real.sqrt N * (d * μ₀ * (r : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hZ_inf a.1 a.2) hN_pos.le).trans_eq (by
      have hsq := Real.mul_self_sqrt hN_pos.le
      field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; nlinarith [hsq])
  have hterm1 : Real.sqrt N * (d * μ₀ * (r : ℝ)) * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
      β * μ₀ * (n : ℝ) * (r : ℝ) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    simp only [mul_pow, Real.sq_sqrt hN_pos.le, hβ_sq]
    rw [show N * (d ^ 2 * μ₀ ^ 2 * (r : ℝ) ^ 2) * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ^ 2 =
          (d ^ 2 * (μ₀ * (r : ℝ)) ^ 3 / (n₁ : ℝ)) * ((n₂ : ℝ) * (μ₀ * (r : ℝ))) by
          dsimp only [N]; field_simp,
        show d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) * μ₀ ^ 2 * (n : ℝ) ^ 2 * (r : ℝ) ^ 2 =
          (d ^ 2 * (μ₀ * (r : ℝ)) ^ 3 / (n₁ : ℝ)) * (n : ℝ) ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hμr₂, h2_le]) (by positivity)
  have hterm2 : Real.sqrt N * (d * μ₀ * (r : ℝ)) * Real.sqrt (μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
      β * μ₀ * (n : ℝ) * (r : ℝ) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    simp only [mul_pow, Real.sq_sqrt hN_pos.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ μ₀ * (r : ℝ) / (n₂ : ℝ)), hβ_sq]
    rw [show N * (d ^ 2 * μ₀ ^ 2 * (r : ℝ) ^ 2) * (μ₀ * (r : ℝ) / (n₂ : ℝ)) =
          (d ^ 2 * (μ₀ * (r : ℝ)) ^ 3 / (n₁ : ℝ)) * (n₁ : ℝ) ^ 2 by dsimp only [N]; field_simp,
        show d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) * μ₀ ^ 2 * (n : ℝ) ^ 2 * (r : ℝ) ^ 2 =
          (d ^ 2 * (μ₀ * (r : ℝ)) ^ 3 / (n₁ : ℝ)) * (n : ℝ) ^ 2 by field_simp]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hA_norm : ‖A_row‖ ≤ 2 * β * μ₀ * (n : ℝ) * (r : ℝ) := by
    dsimp only [A_row]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hN_pos, l2_opNorm_fin_one_row]
    simp only [Matrix.of_apply]
    have h1 := mul_le_mul hNZ_le hProw_sqrt (Real.sqrt_nonneg _) (by positivity)
    rw [mul_add] at h1; linarith [h1, hterm1, hterm2]
  have hsub := (norm_sub_le B_row A_row).trans (add_le_add hB_norm hA_norm)
  nlinarith

private lemma singleRow_sum_sq_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hμ₀_ge : 1 ≤ μ₀)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hd : 0 < d) (hs_pos : (0 : ℝ) < s)
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)))
    (i : Fin n₁) :
    let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ); let β : ℝ := d * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))
    N⁻¹ * ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂,
        ((s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)) ^ 2 ≤
      2 * β ^ 2 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) / (s : ℝ) ^ 2 := by
  intro N β; let n : ℕ := max n₁ n₂; rw [(Nat.cast_max n₁ n₂).symm]
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hN_pos : 0 < N := mul_pos hn₁_pos hn₂_pos
  have h1_le : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
  have h2_le : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
  have hβ_sq : β ^ 2 = d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) := by
    dsimp only [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hZ2P2 : ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂,
        (Z a.1 a.2) ^ 2 * (tangentProjMatrix U V (i, j) a) ^ 2 ≤
      β ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ)) := by
    have hstep1 : ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂,
          (Z a.1 a.2) ^ 2 * (tangentProjMatrix U V (i, j) a) ^ 2 ≤
        ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 *
          (((U * Uᵀ) i a.1) ^ 2 + if i = a.1 then (V * Vᵀ) a.2 a.2 else 0) :=
      Finset.sum_le_sum fun a _ ↦ by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_sq_tangentProjMatrix_row_le U hV i a.1 a.2) (sq_nonneg _)
    have hsplit :
        ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 *
            (((U * Uᵀ) i a.1) ^ 2 + if i = a.1 then (V * Vᵀ) a.2 a.2 else 0) =
          (∑ a₁ : Fin n₁, ((U * Uᵀ) i a₁) ^ 2 * ∑ a₂ : Fin n₂, (Z a₁ a₂) ^ 2) +
            ∑ a₂ : Fin n₂, (Z i a₂) ^ 2 * (V * Vᵀ) a₂ a₂ := by
      simp_rw [mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]; congr 1
      · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ ↦ mul_comm _ _
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        have hite (a₁ : Fin n₁) :
            (Z a₁ a₂) ^ 2 * (if i = a₁ then (V * Vᵀ) a₂ a₂ else 0) =
              if a₁ = i then (Z i a₂) ^ 2 * (V * Vᵀ) a₂ a₂ else 0 := by
          by_cases h : a₁ = i; · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hite]; simp
    have hpart1 : ∑ a₁ : Fin n₁, ((U * Uᵀ) i a₁) ^ 2 * ∑ a₂ : Fin n₂, (Z a₁ a₂) ^ 2 ≤
        β ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) :=
      calc ∑ a₁ : Fin n₁, ((U * Uᵀ) i a₁) ^ 2 * ∑ a₂ : Fin n₂, (Z a₁ a₂) ^ 2
          ≤ ∑ a₁ : Fin n₁, ((U * Uᵀ) i a₁) ^ 2 * β ^ 2 :=
            Finset.sum_le_sum fun a₁ _ ↦ mul_le_mul_of_nonneg_left
              (by rw [hβ_sq]; exact hZ_row a₁) (sq_nonneg _)
        _ = β ^ 2 * (U * Uᵀ) i i := by
            rw [← Finset.sum_mul, mul_comm, sum_sq_orthProj_row_eq_diag hU i]
        _ ≤ β ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) := mul_le_mul_of_nonneg_left
            (by rw [le_div_iff₀ hn₁_pos, mul_comm]; exact hU_coh i) (sq_nonneg β)
    have hpart2 : ∑ a₂ : Fin n₂, (Z i a₂) ^ 2 * (V * Vᵀ) a₂ a₂ ≤
        β ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) :=
      calc ∑ a₂ : Fin n₂, (Z i a₂) ^ 2 * (V * Vᵀ) a₂ a₂
          ≤ ∑ a₂ : Fin n₂, (Z i a₂) ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) :=
            Finset.sum_le_sum fun a₂ _ ↦ mul_le_mul_of_nonneg_left
              (by rw [le_div_iff₀ hn₂_pos, mul_comm]; exact hV_coh a₂) (sq_nonneg _)
        _ = (∑ a₂ : Fin n₂, (Z i a₂) ^ 2) * (μ₀ * (r : ℝ) / (n₂ : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ β ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right (by rw [hβ_sq]; exact hZ_row i) (by positivity)
    exact ((hstep1.trans_eq hsplit).trans (add_le_add hpart1 hpart2)).trans_eq (by ring)
  calc N⁻¹ * ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂,
          ((s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)) ^ 2
      = N⁻¹ * ∑ j : Fin n₂, ∑ a : Fin n₁ × Fin n₂,
          ((s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)) ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ N⁻¹ * ∑ j : Fin n₂, ((s : ℝ)⁻¹ ^ 2 * (N ^ 2 *
          ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (tangentProjMatrix U V (i, j) a) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ sum_sq_tangentSampling_entry_le hZT i j)
          (inv_nonneg.mpr hN_pos.le)
    _ = (N / (s : ℝ) ^ 2) * ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂,
          (Z a.1 a.2) ^ 2 * (tangentProjMatrix U V (i, j) a) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; field_simp
    _ ≤ (N / (s : ℝ) ^ 2) * (β ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ) + μ₀ * (r : ℝ) / (n₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left hZ2P2 (by positivity)
    _ = β ^ 2 * μ₀ * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) / (s : ℝ) ^ 2 := by
        dsimp only [N]; field_simp; ring
    _ ≤ 2 * β ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (by have : 0 ≤ β ^ 2 * μ₀ * (r : ℝ) := by positivity
              nlinarith) (sq_nonneg _)

private lemma card_tangentSampling_singleRow_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hd : 0 < d)
    (hZ_inf : ∀ i j, |Z i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ))
    (i : Fin n₁) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
          ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-9 : ℤ) := by
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨_, _, hn_ge2, hn_pos, hlog_gt, hN_pos, _, hs_pos⟩ :=
    batch_setup_props n N rfl rfl hn₁ hn₂ hr hnmax hμ₀_ge hs_ge
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have h2_le : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
  let β : ℝ := d * Real.sqrt (μ₀ * (r : ℝ) / (n₁ : ℝ))
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_sq : β ^ 2 = d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) := by
    dsimp only [β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  let g : (Fin n₁ × Fin n₂) → Fin n₂ → ℝ :=
    fun a j ↦ (s : ℝ)⁻¹ * (Z i j - N * Z a.1 a.2 * tangentProjMatrix U V (i, j) a)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin 1) (Fin n₂) ℝ := fun a ↦ Matrix.of fun _ j ↦ g a j
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    ext k j; fin_cases k; rw [Matrix.sum_apply, Matrix.zero_apply]
    exact tangentSampling_entry_sum_zero hZT i j
  let R : ℝ := 3 * β * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ)
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    simpa only [f, g, N, β, R, hn_cast] using
      singleRow_norm_bound hn₁ hn₂ hr hnmax hV hμ₀_ge hμr₂ hU_coh hV_coh hd hs_pos hZ_inf hZ_row i a
  let v : ℝ := 2 * β ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by simp [N, Fintype.card_prod]
  have hsum_sq : N⁻¹ * ∑ a : Fin n₁ × Fin n₂, ∑ j : Fin n₂, (g a j) ^ 2 ≤ v := by
    simpa only [g, N, β, v, hn_cast] using
      singleRow_sum_sq_le hn₁ hn₂ hr hU hV hμ₀_ge hU_coh hV_coh hZT hd hs_pos hZ_row i
  have hvar₁ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    rw [hcardN]
    refine (l2_opNorm_le_trace_of_posSemidef ((Matrix.posSemidef_sum _ fun a _ ↦ by
      simpa using Matrix.posSemidef_self_mul_conjTranspose (f a)).smul
      (inv_nonneg.mpr hN_pos.le))).trans ?_
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]; convert hsum_sq using 2
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, f, sq]
  have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
    rw [hcardN]
    refine (l2_opNorm_le_trace_of_posSemidef ((Matrix.posSemidef_sum _ fun a _ ↦ by
      simpa using Matrix.posSemidef_conjTranspose_mul_self (f a)).smul
      (inv_nonneg.mpr hN_pos.le))).trans ?_
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]; convert hsum_sq using 2
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, f, sq]
  have hbern := card_l2_opNorm_sum_ge_le f s hmean (by dsimp only [R]; positivity) hbound hv_nn
    hvar₁ hvar₂ (t := (1 / 2 : ℝ) * β) (by positivity)
  have hfilt_eq :
      (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 2 : ℝ) * β ≤ ‖∑ k : Fin s, f (ω k)‖) =
        (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
            ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnorm : ‖∑ k : Fin s, f (ω k)‖ =
        Real.sqrt (∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2) := by
      rw [show ∑ k : Fin s, f (ω k) =
          Matrix.of fun (_ : Fin 1) (j : Fin n₂) ↦ projT U V (Z - samplingOp ω Z) i j by
        ext k j; fin_cases k; rw [Matrix.sum_apply, Matrix.of_apply]
        exact tangentSampling_entry_sum_eq hZT hs_pos ω i j, l2_opNorm_fin_one_row]; rfl
    rw [hnorm, Real.le_sqrt (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
      mul_pow, hβ_sq]; ring_nf
  rw [hfilt_eq, hcardN] at hbern
  have hdim : (((Fintype.card (Fin 1) + Fintype.card (Fin n₂) : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; linarith
  have hexp : -((1 / 2 : ℝ) * β) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * β)) ≤
      -10 * Real.log (n : ℝ) := by
    rw [show 4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * β) =
        44 * ((1 / 2 : ℝ) * β) ^ 2 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) by
      dsimp only [v, R]; field_simp; ring]
    exact neg_div_le_neg_ten_log hs_pos (by linarith) hn_pos (by positivity)
      (by norm_num) (by positivity) (by linarith) (by norm_num) hs_ge
  exact (hbern.trans (mul_le_mul hdim (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _)
    (by positivity))).trans_eq (by rw [mul_assoc, mul_exp_neg_ten_log (by omega)])

/-- **Single-batch row `ℓ_{2,∞}` contraction** on the tangent space under subspace coherence (A0):
for `s ≥ 1600 μ₀ n r log n`,
`ℙ(∃ i, ∑ j, P_T(Z - R_ω(Z))_{i,j}^2 ≥ (1/4) d^2 μ₀ r / n₁) ≤ 2 n⁻⁸`. -/
theorem card_tangentSampling_rowNorm_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hμr₁ : μ₀ * (r : ℝ) ≤ (n₁ : ℝ)) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hd : 0 < d)
    (hZ_inf : ∀ i j, |Z i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
    (hZ_row : ∀ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ i : Fin n₁, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
          ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  have _ := hμr₁
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  obtain ⟨_, hn_pos, _, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hunion :
      (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ∃ i : Fin n₁, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
            ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card ≤
        ∑ i : Fin n₁, (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
            ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro ω hω; rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have h1_le : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
  rw [hn_cast]
  have hs1 : ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ i : Fin n₁, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
          ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) / (N ^ s) ≤
      ∑ i : Fin n₁, ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
          ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) / (N ^ s) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hunion) (pow_nonneg hN_pos.le s)).trans_eq
      (Finset.sum_div _ _ _)
  have hs2 : (∑ i : Fin n₁, ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
      (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₁ : ℝ)) ≤
        ∑ j : Fin n₂, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) / (N ^ s)) ≤
      (n₁ : ℝ) * (2 * (n : ℝ) ^ (-9 : ℤ)) :=
    (Finset.sum_le_sum (g := fun _ ↦ 2 * (n : ℝ) ^ (-9 : ℤ)) fun i _ ↦ by
      rw [← hn_cast]
      exact card_tangentSampling_singleRow_bad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge hμr₂
        hU_coh hV_coh hZT hd hZ_inf hZ_row hs_ge i).trans_eq (by simp)
  refine (hs1.trans hs2).trans ((mul_le_mul_of_nonneg_right h1_le (by positivity)).trans_eq ?_)
  have hpow : (n : ℝ) * (n : ℝ) ^ (-9 : ℤ) = (n : ℝ) ^ (-8 : ℤ) := by
    conv_lhs => arg 1; rw [← zpow_one (n : ℝ)]
    rw [← zpow_add₀ hn_pos.ne']; norm_num
  rw [← mul_assoc, mul_comm (n : ℝ) 2, mul_assoc, hpow]

/-- **Single-batch column `ℓ_{2,∞}` contraction** on the tangent space under subspace coherence
(A0): for `s ≥ 1600 μ₀ n r log n`,
`ℙ(∃ j, ∑ i, P_T(Z - R_ω(Z))_{i,j}^2 ≥ (1/4) d^2 μ₀ r / n₂) ≤ 2 n⁻⁸`. -/
theorem card_tangentSampling_colNorm_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hμ₀_ge : 1 ≤ μ₀)
    (hμr₁ : μ₀ * (r : ℝ) ≤ (n₁ : ℝ)) (hμr₂ : μ₀ * (r : ℝ) ≤ (n₂ : ℝ))
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hd : 0 < d)
    (hZ_inf : ∀ i j, |Z i j| ≤ d * μ₀ * (r : ℝ) / Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)))
    (hZ_col : ∀ j : Fin n₂, ∑ i : Fin n₁, (Z i j) ^ 2 ≤ d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)))
    (hs_ge : 1600 * μ₀ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤ (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ j : Fin n₂, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
          ∑ i : Fin n₁, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card : ℝ) /
      (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤ 2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  have hmax : max n₂ n₁ = max n₁ n₂ := Nat.max_comm n₂ n₁
  have hmaxR : max (n₂ : ℝ) (n₁ : ℝ) = max (n₁ : ℝ) (n₂ : ℝ) := max_comm _ _
  have hrow := card_tangentSampling_rowNorm_bad_le (s := s) hn₂ hn₁ hr (by rwa [hmax])
    hV hU hμ₀_ge hμr₂ hμr₁ hV_coh hU_coh (by rw [← projT_transpose, hZT]) hd
    (fun j i ↦ by rw [Matrix.transpose_apply, mul_comm (n₂ : ℝ)]; exact hZ_inf i j)
    (fun j ↦ by simpa only [Matrix.transpose_apply] using hZ_col j) (by rwa [hmaxR])
  rw [hmaxR, mul_comm (n₂ : ℝ) (n₁ : ℝ)] at hrow
  have hcard :
      (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ∃ j : Fin n₂, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
            ∑ i : Fin n₁, (projT U V (Z - samplingOp ω Z) i j) ^ 2).card =
        (Finset.univ.filter fun ω' : Fin s → Fin n₂ × Fin n₁ ↦
          ∃ j : Fin n₂, (1 / 4 : ℝ) * d ^ 2 * (μ₀ * (r : ℝ) / (n₂ : ℝ)) ≤
            ∑ i : Fin n₁, (projT V U (Zᵀ - samplingOp ω' Zᵀ) j i) ^ 2).card := by
    refine Finset.card_bij (fun ω _ ↦ Prod.swap ∘ ω) ?_
      (fun _ _ _ _ heq ↦ by funext k; simpa using congrArg Prod.swap (congrFun heq k)) ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rcases hω with ⟨j, hj⟩
      refine ⟨j, hj.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
      rw [← samplingOp_transpose, ← Matrix.transpose_sub, ← projT_transpose, Matrix.transpose_apply]
    · intro ω' hω'; refine ⟨Prod.swap ∘ ω', ?_, by funext k; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω' ⊢
      rcases hω' with ⟨j, hj⟩
      refine ⟨j, hj.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
      have hswap : Prod.swap ∘ (Prod.swap ∘ ω') = ω' := by funext k; simp
      conv_lhs => rw [← hswap]
      rw [← samplingOp_transpose, ← Matrix.transpose_sub, ← projT_transpose, Matrix.transpose_apply]
  rw [hcard]; exact hrow

end PaperLib.Optimization.Convex.CandesRechtFdn.RowColConcentration
