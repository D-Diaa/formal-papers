module

public import PaperLib.Optimization.MatrixCompletion.Basic
import PaperLib.Optimization.Conic.MatrixCompletion.MatrixBernstein
import PaperLib.Optimization.Conic.MatrixCompletion.TangentOperators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gross Golfing Scheme and Unconditional Incoherent Matrix Completion

This module proves the three single-batch Matrix Bernstein concentration estimates
for incoherent matrix completion and combines them via Gross's golfing scheme to
establish an unconditional proof of Candès–Recht–Tao–Recht incoherent matrix completion
(`PaperLib.MatrixCompletion.candes_recht_incoherent_matrix_completion_proof`) under
standard Lean axioms.

## References

- E. J. Candès and B. Recht, *Exact matrix completion via convex optimization*,
  Foundations of Computational Mathematics 9 (2009), no. 6, 717–772.
- D. Gross, *Recovering low-rank matrices from few coefficients in any basis*,
  IEEE Transactions on Information Theory 57 (2011), no. 3, 1548–1566.
- B. Recht, *A simpler approach to matrix completion*,
  Journal of Machine Learning Research 12 (2011), 3413–3430.
-/

public section

namespace PaperLib.MatrixCompletion

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-! ### 4. Single-Batch Concentration Lemmas via Matrix Bernstein -/

section SingleBatchConcentration

open scoped Matrix.Norms.L2Operator

private lemma exp_neg_mul_log_eq_zpow {n k : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(k : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(k : ℤ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]

private lemma log_gt_half_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) < Real.log (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact h2.trans_le (Real.log_le_log (by norm_num) hn_ge2)

private lemma max_dim_props {n₁ n₂ : ℕ} (n : ℕ) (N : ℝ) (hn : n = max n₁ n₂)
    (hN : N = (n₁ : ℝ) * (n₂ : ℝ)) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hnmax : 2 ≤ max n₁ n₂) :
    (2 : ℝ) ≤ n ∧ (0 : ℝ) < n ∧ (1 / 2 : ℝ) < Real.log (n : ℝ) ∧ 0 < N := by
  subst hn hN
  have hge2 : (2 : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast hnmax
  exact ⟨hge2, by linarith, log_gt_half_of_two_le hnmax,
    mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)⟩

private lemma card_tangentRIP_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ} {μ₀ μ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hμ₀_ge : 1 ≤ μ₀) (hμ₀_le : μ₀ ≤ μ)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hs_ge : 800 * μ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤
      (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 2 : ℝ) ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤
      2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩; let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨hn_ge2, hn_pos, hlog_gt, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs_pos : (0 : ℝ) < s := by
    have h1 : 0 < 800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
      have hμ_ge : 1 ≤ μ := hμ₀_ge.trans hμ₀_le
      positivity
    linarith
  let P : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ := tangentProjMatrix U V
  have hP_idem : P * P = P := tangentProjMatrix_mul_self hU hV
  have hP_symm : Pᵀ = P := tangentProjMatrix_symm U V
  let A : (Fin n₁ × Fin n₂) → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun a ↦ N • Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun a ↦ (s : ℝ)⁻¹ • (A a - P)
  have hsum_vec :
      ∑ a : Fin n₁ × Fin n₂, Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) = P := by
    ext p q
    rw [Matrix.sum_apply]
    have h := congrFun (congrFun hP_idem p) q
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsym := congrFun (congrFun hP_symm a) q
    rw [Matrix.transpose_apply] at hsym
    rw [Matrix.vecMulVec_apply, ← hsym]
  have hsum_A : ∑ a : Fin n₁ × Fin n₂, A a = N • P := by
    dsimp only [A]; rw [← Finset.smul_sum, hsum_vec]
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    dsimp only [f]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_A, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
    rw [hcast, sub_self, smul_zero]
  have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_tangentProjMatrix_le_one hU hV
  let B : ℝ := 2 * μ₀ * (n : ℝ) * (r : ℝ)
  have hμnr : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have h1 : 1 ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith
  have hdiag (a : Fin n₁ × Fin n₂) : P a a ≤ B / N := by
    simpa only [P, B, N, hn_cast] using tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh a
  have hA_norm (a : Fin n₁ × Fin n₂) : ‖A a‖ ≤ B := by
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg hN_pos.le]
    calc N * ‖Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a)‖
        ≤ N * (∑ p : Fin n₁ × Fin n₂, (P p a) ^ 2) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le _) hN_pos.le
      _ = N * P a a := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV a]
      _ ≤ N * (B / N) := mul_le_mul_of_nonneg_left (hdiag a) hN_pos.le
      _ = B := mul_div_cancel₀ B hN_pos.ne'
  let R : ℝ := 3 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    calc ‖A a - P‖ ≤ ‖A a‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ B + 1 := add_le_add (hA_norm a) hP_norm
      _ ≤ 3 * μ₀ * (n : ℝ) * (r : ℝ) := by dsimp only [B]; linarith
  have hf_sym (a : Fin n₁ × Fin n₂) : (f a)ᵀ = f a := by
    dsimp only [f, A]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, hP_symm]
    congr 2; ext p q; simp [Matrix.vecMulVec_apply]
  let v : ℝ := B / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hvar : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by
      simp [N, Fintype.card_prod]
    rw [hcardN]
    let Vsum := N⁻¹ • ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ
    have hV_psd : Vsum.PosSemidef := by
      refine (Matrix.posSemidef_sum _ fun a _ ↦ ?_).smul (inv_nonneg.mpr hN_pos.le)
      simpa using Matrix.posSemidef_self_mul_conjTranspose (f a)
    have hA_sq (a : Fin n₁ × Fin n₂) : A a * A a = (N * P a a) • A a := by
      dsimp only [A]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hvv : Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) *
          Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) =
          (P a a) • Matrix.vecMulVec (fun p ↦ P p a) (fun q ↦ P q a) := by
        ext p q
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
        simp_rw [Matrix.vecMulVec_apply]
        calc ∑ x : Fin n₁ × Fin n₂, (P p a * P x a) * (P x a * P q a)
            = (∑ x : Fin n₁ × Fin n₂, (P x a) ^ 2) * (P p a * P q a) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ ↦ by ring
          _ = P a a * (P p a * P q a) := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV a]
      rw [hvv, smul_smul, smul_smul]; congr 1; ring
    have hV_eq : Vsum = (s : ℝ)⁻¹ ^ 2 • (N⁻¹ • (∑ a, A a * A a) - P) := by
      dsimp only [Vsum]
      have hterm (a : Fin n₁ × Fin n₂) :
          f a * (f a)ᵀ = (s : ℝ)⁻¹ ^ 2 • (A a * A a - A a * P - P * A a + P) := by
        rw [hf_sym a]; dsimp only [f]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
        congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, hP_idem]; abel
      simp_rw [hterm, ← Finset.smul_sum, smul_comm N⁻¹ ((s : ℝ)⁻¹ ^ 2)]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum_A, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
      rw [hcast, Matrix.smul_mul, Matrix.mul_smul, hP_idem,
        smul_add, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
      abel
    have hB_sub_V : (v • P - Vsum).PosSemidef := by
      have h1 : v • P - Vsum = (s : ℝ)⁻¹ ^ 2 •
          (N⁻¹ • (∑ a : Fin n₁ × Fin n₂, (B - N * P a a) • A a) + P) := by
        rw [hV_eq]
        have hv_eq : v = (s : ℝ)⁻¹ ^ 2 * B := by
          dsimp only [v]; rw [div_eq_mul_inv, ← inv_pow, mul_comm]
        have hsum_diff : ∑ a : Fin n₁ × Fin n₂, (B - N * P a a) • A a =
            B • (N • P) - ∑ a, A a * A a := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_A, ← hA_sq]
        rw [hv_eq, mul_smul, ← smul_sub]; congr 1
        rw [hsum_diff, smul_sub, smul_smul B N P, smul_smul,
          show N⁻¹ * (B * N) = B by field_simp]
        abel
      rw [h1]
      refine (((Matrix.posSemidef_sum _ fun a _ ↦ ?_).smul
        (inv_nonneg.mpr hN_pos.le)).add ?_).smul (sq_nonneg _)
      · have hle : N * P a a ≤ B := by
          calc N * P a a ≤ N * (B / N) := mul_le_mul_of_nonneg_left (hdiag a) hN_pos.le
            _ = B := mul_div_cancel₀ B hN_pos.ne'
        exact ((posSemidef_vecMulVec_self (fun p ↦ P p a)).smul hN_pos.le).smul (by linarith)
      · have hPP : P = P * Pᴴ := by change P = P * Pᵀ; rw [hP_symm, hP_idem]
        rw [hPP]; exact Matrix.posSemidef_self_mul_conjTranspose P
    calc ‖Vsum‖ ≤ ‖v • P‖ := l2_opNorm_le_of_posSemidef_sub hV_psd hB_sub_V
      _ = v * ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg hv_nn]
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left hP_norm hv_nn
      _ = v := mul_one v
  have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
    simpa only [hf_sym] using hvar
  have hbern := card_l2_opNorm_sum_ge_le f s hmean hR_pos hbound hv_nn hvar hvar₂
    (t := 1 / 2) (by norm_num)
  have hsum_eq (ω : Fin s → Fin n₁ × Fin n₂) :
      ∑ k : Fin s, f (ω k) = tangentSamplingMatrix U V ω - tangentProjMatrix U V := by
    dsimp only [f, A]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, tangentSamplingMatrix_eq_sum]
    congr 1; rw [div_eq_inv_mul]
  simp_rw [hsum_eq] at hbern
  have hcard_cast : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = (n₁ : ℝ) * (n₂ : ℝ) := by
    simp [Fintype.card_prod]
  rw [hcard_cast] at hbern
  have hdim : (((Fintype.card (Fin n₁ × Fin n₂) +
      Fintype.card (Fin n₁ × Fin n₂) : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hn_pos.le]
  have hexp : -(1 / 2 : ℝ) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * (1 / 2)) ≤
      -10 * Real.log (n : ℝ) := by
    have hden_eq : 4 * ((s : ℝ) * v) + 2 * R * (1 / 2) =
        11 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by
      dsimp only [v, B, R]; field_simp; ring
    have hden_pos : 0 < 11 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by positivity
    rw [hden_eq, div_le_iff₀ hden_pos]
    have hs_le : 800 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) := by
      have : 800 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤
          800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
        have hnn : 0 ≤ 800 * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith
      exact this.trans hs_ge
    have hmul : (s : ℝ) * (-(1 / 2 : ℝ) ^ 2) ≤
        (s : ℝ) *
          (-10 * Real.log (n : ℝ) * (11 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ))) := by
      have hsimp : (s : ℝ) * (-10 * Real.log (n : ℝ) *
            (11 * μ₀ * (n : ℝ) * (r : ℝ) / (s : ℝ))) =
          -110 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
        field_simp; ring
      rw [hsimp]; linarith
    exact le_of_mul_le_mul_left hmul hs_pos
  calc ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 2 : ℝ) ≤
            ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ s)
      ≤ ((Fintype.card (Fin n₁ × Fin n₂) +
            Fintype.card (Fin n₁ × Fin n₂) : ℕ) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * (1 / 2))) := hbern
    _ ≤ (2 * (n : ℝ) ^ 2) * Real.exp (-10 * Real.log (n : ℝ)) :=
        mul_le_mul hdim (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
    _ = 2 * (n : ℝ) ^ (-8 : ℤ) := by
        have h10 := exp_neg_mul_log_eq_zpow (n := n) (k := 10) (by omega)
        push_cast at h10
        rw [h10]
        have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-10 : ℤ) = (n : ℝ) ^ (-8 : ℤ) := by
          rw [← zpow_natCast (n : ℝ) 2, ← zpow_add₀ hn_pos.ne']; norm_num
        rw [mul_assoc, hpow]

private lemma card_samplingOp_sub_id_opNorm_bad_le {n₁ n₂ r s : ℕ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₁ μ d : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hμ₁_ge : 1 ≤ μ₁) (hμ₁_le : μ₁ ^ 2 ≤ μ) (hd : 0 < d)
    (hZ : ∀ i j, |Z i j| ≤ d * μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))))
    (hs_ge : 800 * μ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤
      (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        (1 / 4 : ℝ) * d ≤ ‖samplingOp ω Z - Z‖).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤
      2 * (max n₁ n₂ : ℝ) ^ (-9 : ℤ) := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩; let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨hn_ge2, hn_pos, hlog_gt, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    have h2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
    dsimp only [N]; nlinarith
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ_ge : 1 ≤ μ := (by nlinarith : (1 : ℝ) ≤ μ₁ ^ 2).trans hμ₁_le
  have hs_pos : (0 : ℝ) < s := by
    have h1 : 0 < 800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  let α : ℝ := d * μ₁ * Real.sqrt ((r : ℝ) / N)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hZ_sq (i : Fin n₁) (j : Fin n₂) : (Z i j) ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hZ i j) 2
  let A : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun a ↦ (N * Z a.1 a.2) • Matrix.single a.1 a.2 (1 : ℝ)
  let f : (Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun a ↦ (s : ℝ)⁻¹ • (A a - Z)
  have hsum_A : ∑ a : Fin n₁ × Fin n₂, A a = N • Z := by
    dsimp only [A]
    simp_rw [mul_smul, ← Finset.smul_sum, ← matrix_eq_sum_single Z]
  have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
    dsimp only [f]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_A, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
    rw [hcast, sub_self, smul_zero]
  let R : ℝ := 2 * N * α / (s : ℝ)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hZ_norm : ‖Z‖ ≤ N * α := by
    calc ‖Z‖ ≤ Real.sqrt (∑ i : Fin n₁, ∑ j : Fin n₂, (Z i j) ^ 2) :=
          l2_opNorm_le_sqrt_sum_sq Z
      _ ≤ Real.sqrt (∑ _i : Fin n₁, ∑ _j : Fin n₂, α ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hZ_sq i j)
      _ = Real.sqrt (N * α ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [N]; ring
      _ ≤ Real.sqrt (N ^ 2 * α ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg α))
      _ = N * α := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
    dsimp only [f, R]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have hAa : ‖A a‖ ≤ N * α := by
      dsimp only [A]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hN_pos]
      calc N * |Z a.1 a.2| * ‖Matrix.single a.1 a.2 (1 : ℝ)‖
          ≤ N * α * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hZ a.1 a.2) hN_pos.le)
            (l2_opNorm_single_one_le a.1 a.2) (norm_nonneg _) (by positivity)
        _ = N * α := mul_one _
    calc ‖A a - Z‖ ≤ ‖A a‖ + ‖Z‖ := norm_sub_le _ _
      _ ≤ N * α + N * α := add_le_add hAa hZ_norm
      _ = 2 * N * α := by ring
  let v : ℝ := N * (n : ℝ) * α ^ 2 / (s : ℝ) ^ 2
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by simp [N, Fintype.card_prod]
  have hvar₁ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
    rw [hcardN]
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
          (A (i, j) * (A (i, j))ᵀ) i₁ i₂ =
            if i₁ = i ∧ i₂ = i then N ^ 2 * (Z i j) ^ 2 else 0 := by
        dsimp only [A]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply]
        have hsing : (∑ k : Fin n₂, Matrix.single i j (1 : ℝ) i₁ k *
            (Matrix.single i j (1 : ℝ))ᵀ k i₂) = if i₁ = i ∧ i₂ = i then 1 else 0 := by
          by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i
          · subst h1; subst h2; simp [Matrix.single]
          · subst h1; simp [Matrix.single, h2, Ne.symm h2]
          · simp [Matrix.single, h1, Ne.symm h1]
          · simp [Matrix.single, h1, Ne.symm h1]
        rw [hsing]; split_ifs <;> ring
      simp_rw [hterm]
      by_cases h12 : i₁ = i₂
      · subst h12
        rw [Finset.sum_comm]
        simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      · simp only [h12, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (i₁ = i ∧ i₂ = i) := fun ⟨h1, h2⟩ ↦ h12 (h1.trans h2.symm)
        simp [hnot]
    have hD1_sub : D1 - V1 = (s : ℝ)⁻¹ ^ 2 • (Z * Zᵀ) := by
      have hV1_eq :
          V1 = (s : ℝ)⁻¹ ^ 2 • (N⁻¹ • (∑ a, A a * (A a)ᵀ) - Z * Zᵀ) := by
        dsimp only [V1]
        have hterm (a : Fin n₁ × Fin n₂) :
            f a * (f a)ᵀ =
              (s : ℝ)⁻¹ ^ 2 • (A a * (A a)ᵀ - A a * Zᵀ - Z * (A a)ᵀ + Z * Zᵀ) := by
          dsimp only [f]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
          congr 1; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        simp_rw [hterm, ← Finset.smul_sum, smul_comm N⁻¹ ((s : ℝ)⁻¹ ^ 2)]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hsum_A,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
        rw [hcast, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
        abel
      rw [hV1_eq, hsum_AA, smul_smul]
      have hNsimp : N⁻¹ * N ^ 2 = N := by field_simp
      rw [hNsimp]; dsimp only [D1]
      rw [div_eq_mul_inv, ← inv_pow, mul_comm N ((s : ℝ)⁻¹ ^ 2), ← smul_smul, smul_sub,
        sub_sub_cancel]
    have hD1_sub_psd : (D1 - V1).PosSemidef := by
      rw [hD1_sub]
      exact (show (Z * Zᵀ).PosSemidef by
        simpa using Matrix.posSemidef_self_mul_conjTranspose Z).smul (sq_nonneg _)
    calc ‖V1‖ ≤ ‖D1‖ := l2_opNorm_le_of_posSemidef_sub hV1_psd hD1_sub_psd
      _ = (N / (s : ℝ) ^ 2) *
            ‖Matrix.diagonal (fun i : Fin n₁ ↦ ∑ j : Fin n₂, (Z i j) ^ 2)‖ := by
          dsimp only [D1]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (N / (s : ℝ) ^ 2) * ((n : ℝ) * α ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            (l2_opNorm_diagonal_le _ (by positivity) fun i ↦ ?_) (by positivity)
          rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
          calc ∑ j : Fin n₂, (Z i j) ^ 2
              ≤ ∑ _j : Fin n₂, α ^ 2 := Finset.sum_le_sum fun j _ ↦ hZ_sq i j
            _ = (n₂ : ℝ) * α ^ 2 := by simp
            _ ≤ (n : ℝ) * α ^ 2 := mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_right n₁ n₂) (sq_nonneg α)
      _ = v := by dsimp only [v]; ring
  have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
      ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
    rw [hcardN]
    let V2 := N⁻¹ • ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a
    let D2 : Matrix (Fin n₂) (Fin n₂) ℝ :=
      (N / (s : ℝ) ^ 2) • Matrix.diagonal (fun j : Fin n₂ ↦ ∑ i : Fin n₁, (Z i j) ^ 2)
    have hV2_psd : V2.PosSemidef :=
      (Matrix.posSemidef_sum _ fun a _ ↦ by
        simpa using Matrix.posSemidef_conjTranspose_mul_self (f a)).smul (inv_nonneg.mpr hN_pos.le)
    have hsum_AA : ∑ a : Fin n₁ × Fin n₂, (A a)ᵀ * A a =
        N ^ 2 • Matrix.diagonal (fun j : Fin n₂ ↦ ∑ i : Fin n₁, (Z i j) ^ 2) := by
      ext j₁ j₂
      rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      have hterm (i : Fin n₁) (j : Fin n₂) :
          ((A (i, j))ᵀ * A (i, j)) j₁ j₂ =
            if j₁ = j ∧ j₂ = j then N ^ 2 * (Z i j) ^ 2 else 0 := by
        dsimp only [A]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply]
        have hsing : (∑ k : Fin n₁, (Matrix.single i j (1 : ℝ))ᵀ j₁ k *
            Matrix.single i j (1 : ℝ) k j₂) = if j₁ = j ∧ j₂ = j then 1 else 0 := by
          by_cases h1 : j₁ = j <;> by_cases h2 : j₂ = j
          · subst h1; subst h2; simp [Matrix.single]
          · subst h1; simp [Matrix.single, h2, Ne.symm h2]
          · simp [Matrix.single, h1, Ne.symm h1]
          · simp [Matrix.single, h1, Ne.symm h1]
        rw [hsing]; split_ifs <;> ring
      simp_rw [hterm]
      by_cases h12 : j₁ = j₂
      · subst h12
        simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      · simp only [h12, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (j₁ = j ∧ j₂ = j) := fun ⟨h1, h2⟩ ↦ h12 (h1.trans h2.symm)
        simp [hnot]
    have hD2_sub : D2 - V2 = (s : ℝ)⁻¹ ^ 2 • (Zᵀ * Z) := by
      have hV2_eq :
          V2 = (s : ℝ)⁻¹ ^ 2 • (N⁻¹ • (∑ a, (A a)ᵀ * A a) - Zᵀ * Z) := by
        dsimp only [V2]
        have hterm (a : Fin n₁ × Fin n₂) :
            (f a)ᵀ * f a =
              (s : ℝ)⁻¹ ^ 2 • ((A a)ᵀ * A a - (A a)ᵀ * Z - Zᵀ * A a + Zᵀ * Z) := by
          dsimp only [f]
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
          congr 1; simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        simp_rw [hterm, ← Finset.smul_sum, smul_comm N⁻¹ ((s : ℝ)⁻¹ ^ 2)]
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hsum_A,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
        rw [hcast, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
        abel
      rw [hV2_eq, hsum_AA, smul_smul]
      have hNsimp : N⁻¹ * N ^ 2 = N := by field_simp
      rw [hNsimp]; dsimp only [D2]
      rw [div_eq_mul_inv, ← inv_pow, mul_comm N ((s : ℝ)⁻¹ ^ 2), ← smul_smul, smul_sub,
        sub_sub_cancel]
    have hD2_sub_psd : (D2 - V2).PosSemidef := by
      rw [hD2_sub]
      exact (show (Zᵀ * Z).PosSemidef by
        simpa using Matrix.posSemidef_conjTranspose_mul_self Z).smul (sq_nonneg _)
    calc ‖V2‖ ≤ ‖D2‖ := l2_opNorm_le_of_posSemidef_sub hV2_psd hD2_sub_psd
      _ = (N / (s : ℝ) ^ 2) *
            ‖Matrix.diagonal (fun j : Fin n₂ ↦ ∑ i : Fin n₁, (Z i j) ^ 2)‖ := by
          dsimp only [D2]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (N / (s : ℝ) ^ 2) * ((n : ℝ) * α ^ 2) := by
          refine mul_le_mul_of_nonneg_left
            (l2_opNorm_diagonal_le _ (by positivity) fun j ↦ ?_) (by positivity)
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
          calc ∑ i : Fin n₁, (Z i j) ^ 2
              ≤ ∑ _i : Fin n₁, α ^ 2 := Finset.sum_le_sum fun i _ ↦ hZ_sq i j
            _ = (n₁ : ℝ) * α ^ 2 := by simp
            _ ≤ (n : ℝ) * α ^ 2 := mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_left n₁ n₂) (sq_nonneg α)
      _ = v := by dsimp only [v]; ring
  have hbern := card_l2_opNorm_sum_ge_le f s hmean hR_pos hbound hv_nn hvar₁ hvar₂
    (t := (1 / 4 : ℝ) * d) (by positivity)
  have hsum_eq (ω : Fin s → Fin n₁ × Fin n₂) :
      ∑ k : Fin s, f (ω k) = samplingOp ω Z - Z := by
    dsimp only [f, A]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hs_pos.ne', one_smul, samplingOp_def]
    congr 1; simp_rw [mul_smul, ← Finset.smul_sum, smul_smul, div_eq_inv_mul]; dsimp only [N]
  simp_rw [hsum_eq] at hbern
  rw [hcardN] at hbern
  have hdim :
      (((Fintype.card (Fin n₁) + Fintype.card (Fin n₂) : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_add]
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
    linarith
  have hexp : -((1 / 4 : ℝ) * d) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d)) ≤
      -10 * Real.log (n : ℝ) := by
    have hden_pos : 0 < 4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d) := by positivity
    have hα_sq : α ^ 2 = d ^ 2 * μ₁ ^ 2 * ((r : ℝ) / N) := by
      dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hsv : (s : ℝ) * v = d ^ 2 * μ₁ ^ 2 * (n : ℝ) * (r : ℝ) / (s : ℝ) := by
      dsimp only [v]; rw [hα_sq]; field_simp
    have hRt : 2 * R * ((1 / 4 : ℝ) * d) ≤ d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by
      dsimp only [R, α]
      have hsqrt_le : N * Real.sqrt ((r : ℝ) / N) ≤ (n : ℝ) * (r : ℝ) := by
        have hsq : (N * Real.sqrt ((r : ℝ) / N)) ^ 2 ≤ ((n : ℝ) * (r : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), sq, mul_assoc, mul_div_cancel₀ _ hN_pos.ne']
          have hN_le : N ≤ (n : ℝ) ^ 2 := by
            have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
            have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
            dsimp only [N]; nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hn_pos.le]
          have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
          calc N * (r : ℝ) ≤ (n : ℝ) ^ 2 * (r : ℝ) ^ 2 :=
                mul_le_mul hN_le hr_sq (by positivity) (by positivity)
            _ = ((n : ℝ) * (r : ℝ)) ^ 2 := by ring
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hμ₁_le_μ : μ₁ ≤ μ := (by nlinarith : μ₁ ≤ μ₁ ^ 2).trans hμ₁_le
      calc 2 * (2 * N * (d * μ₁ * Real.sqrt ((r : ℝ) / N)) / (s : ℝ)) * ((1 / 4 : ℝ) * d)
          = d ^ 2 * μ₁ * (N * Real.sqrt ((r : ℝ) / N)) / (s : ℝ) := by ring
        _ ≤ d ^ 2 * μ * ((n : ℝ) * (r : ℝ)) / (s : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hμ₁_le_μ (sq_nonneg d)) hsqrt_le
                (by positivity) (by positivity)) hs_pos.le
        _ = d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by ring
    have hsv_le : (s : ℝ) * v ≤ d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by
      rw [hsv]; refine div_le_div_of_nonneg_right ?_ hs_pos.le
      calc d ^ 2 * μ₁ ^ 2 * (n : ℝ) * (r : ℝ)
          = μ₁ ^ 2 * (d ^ 2 * (n : ℝ) * (r : ℝ)) := by ring
        _ ≤ μ * (d ^ 2 * (n : ℝ) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hμ₁_le (by positivity)
        _ = d ^ 2 * μ * (n : ℝ) * (r : ℝ) := by ring
    have hden_le : 4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d) ≤
        5 * d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by
      calc 4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d)
          ≤ 4 * (d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ)) +
              d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hsv_le (by norm_num)) hRt
        _ = 5 * d ^ 2 * μ * (n : ℝ) * (r : ℝ) / (s : ℝ) := by ring
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) hlog_gt
    have hden_le2 : 4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d) ≤
        (5 / 800 : ℝ) * d ^ 2 / Real.log (n : ℝ) := by
      refine hden_le.trans ?_
      rw [div_le_div_iff₀ hs_pos hlog_pos]
      calc 5 * d ^ 2 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)
          = ((5 / 800 : ℝ) * d ^ 2) *
              (800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ ((5 / 800 : ℝ) * d ^ 2) * (s : ℝ) :=
            mul_le_mul_of_nonneg_left hs_ge (by positivity)
    rw [div_le_iff₀ hden_pos]
    have h1 : -10 * Real.log (n : ℝ) * ((5 / 800 : ℝ) * d ^ 2 / Real.log (n : ℝ)) ≤
        -10 * Real.log (n : ℝ) * (4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d)) :=
      mul_le_mul_of_nonpos_left hden_le2 (by linarith only [hlog_pos])
    have h2 : -10 * Real.log (n : ℝ) * ((5 / 800 : ℝ) * d ^ 2 / Real.log (n : ℝ)) =
        -((1 / 4 : ℝ) * d) ^ 2 := by
      calc -10 * Real.log (n : ℝ) * ((5 / 800 : ℝ) * d ^ 2 / Real.log (n : ℝ))
          = (-10 * ((5 / 800 : ℝ) * d ^ 2)) * (Real.log (n : ℝ) / Real.log (n : ℝ)) := by ring
        _ = (-10 * ((5 / 800 : ℝ) * d ^ 2)) * 1 := by rw [div_self hlog_pos.ne']
        _ = -((1 / 4 : ℝ) * d) ^ 2 := by ring
    exact h2.symm.le.trans h1
  calc ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 4 : ℝ) * d ≤ ‖samplingOp ω Z - Z‖).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ s)
      ≤ ((Fintype.card (Fin n₁) + Fintype.card (Fin n₂) : ℕ) : ℝ) *
          Real.exp (-((1 / 4 : ℝ) * d) ^ 2 /
            (4 * ((s : ℝ) * v) + 2 * R * ((1 / 4 : ℝ) * d))) := hbern
    _ ≤ (2 * (n : ℝ)) * Real.exp (-10 * Real.log (n : ℝ)) :=
        mul_le_mul hdim (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
    _ = 2 * (n : ℝ) ^ (-9 : ℤ) := by
        have h10 := exp_neg_mul_log_eq_zpow (n := n) (k := 10) (by omega)
        push_cast at h10
        rw [h10]
        have hpow : (n : ℝ) * (n : ℝ) ^ (-10 : ℤ) = (n : ℝ) ^ (-9 : ℤ) := by
          conv_lhs => arg 1; rw [← zpow_one (n : ℝ)]
          rw [← zpow_add₀ hn_pos.ne']; norm_num
        rw [mul_assoc, hpow]

private lemma card_tangentSampling_infNorm_bad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {Z : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ μ α : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hμ₀_ge : 1 ≤ μ₀) (hμ₀_le : μ₀ ≤ μ)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hZT : projT U V Z = Z) (hα : 0 < α) (hZ : ∀ i j, |Z i j| ≤ α)
    (hs_ge : 800 * μ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤
      (s : ℝ)) :
    ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
        ∃ p : Fin n₁ × Fin n₂, (1 / 2 : ℝ) * α ≤
          |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) /
        (((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ≤
      2 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ) := by
  let _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  let _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  let n : ℕ := max n₁ n₂; let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm; rw [hn_cast] at hs_ge ⊢
  obtain ⟨hn_ge2, hn_pos, hlog_gt, hN_pos⟩ := max_dim_props n N rfl rfl hn₁ hn₂ hnmax
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμnr : 1 ≤ μ₀ * (n : ℝ) * (r : ℝ) := by
    have h1 : 1 ≤ μ₀ * (n : ℝ) := by nlinarith
    nlinarith
  have hs_pos : (0 : ℝ) < s := by
    have h1 : 0 < 800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
      have hμ_ge : 1 ≤ μ := hμ₀_ge.trans hμ₀_le
      positivity
    linarith
  let P := tangentProjMatrix U V
  have hP_symm : Pᵀ = P := tangentProjMatrix_symm U V
  have hentry (p : Fin n₁ × Fin n₂) :
      ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) /
          (N ^ s) ≤
        2 * (n : ℝ) ^ (-10 : ℤ) := by
    let g : (Fin n₁ × Fin n₂) → ℝ :=
      fun a ↦ (s : ℝ)⁻¹ * (Z p.1 p.2 - N * Z a.1 a.2 * P p a)
    let f : (Fin n₁ × Fin n₂) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun a ↦ Matrix.of fun _ _ ↦ g a
    have hsum_g : ∑ a : Fin n₁ × Fin n₂, g a = 0 := by
      dsimp only [g]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      have hPZ : ∑ a : Fin n₁ × Fin n₂, Z a.1 a.2 * P p a = Z p.1 p.2 := by
        have h := tangentProjMatrix_mulVec U V Z p
        rw [hZT, Matrix.mulVec, dotProduct] at h
        rw [← h]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hsum2 : ∑ a : Fin n₁ × Fin n₂, N * Z a.1 a.2 * P p a = N * Z p.1 p.2 := by
        calc ∑ a : Fin n₁ × Fin n₂, N * Z a.1 a.2 * P p a
            = N * ∑ a : Fin n₁ × Fin n₂, Z a.1 a.2 * P p a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = N * Z p.1 p.2 := by rw [hPZ]
      rw [hsum2]
      have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
      rw [hcast, sub_self, mul_zero]
    have hmean : ∑ a : Fin n₁ × Fin n₂, f a = 0 := by
      ext i j; simp [f, Matrix.sum_apply, hsum_g]
    let R : ℝ := 3 * μ₀ * (n : ℝ) * (r : ℝ) * α / (s : ℝ)
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hbound (a : Fin n₁ × Fin n₂) : ‖f a‖ ≤ R := by
      rw [l2_opNorm_fin_one]
      dsimp only [g, R]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hs_pos.le
      have hP_le : |P p a| ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) / N := by
        simpa only [P, N, hn_cast] using
          abs_tangentProjMatrix_le hU hV hn₁ hn₂ hU_coh hV_coh p a
      have hterm2 : |N * Z a.1 a.2 * P p a| ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) * α := by
        rw [abs_mul, abs_mul, abs_of_pos hN_pos]
        calc N * |Z a.1 a.2| * |P p a|
            ≤ N * α * (2 * μ₀ * (n : ℝ) * (r : ℝ) / N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hZ a.1 a.2) hN_pos.le) hP_le
                (abs_nonneg _) (by positivity)
          _ = 2 * μ₀ * (n : ℝ) * (r : ℝ) * α := by field_simp
      calc |Z p.1 p.2 - N * Z a.1 a.2 * P p a|
          ≤ |Z p.1 p.2| + |N * Z a.1 a.2 * P p a| := abs_sub _ _
        _ ≤ α + 2 * μ₀ * (n : ℝ) * (r : ℝ) * α := add_le_add (hZ p.1 p.2) hterm2
        _ ≤ 3 * μ₀ * (n : ℝ) * (r : ℝ) * α := by nlinarith
    let v : ℝ := 2 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ) ^ 2
    have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
    have hcardN : (Fintype.card (Fin n₁ × Fin n₂) : ℝ) = N := by simp [N, Fintype.card_prod]
    have hvar_val : N⁻¹ * ∑ a : Fin n₁ × Fin n₂, (g a) ^ 2 ≤ v := by
      have hexp_sq : ∑ a : Fin n₁ × Fin n₂, (g a) ^ 2 =
          (s : ℝ)⁻¹ ^ 2 *
            (N ^ 2 * ∑ a, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 - N * (Z p.1 p.2) ^ 2) := by
        have hPZ : ∑ a : Fin n₁ × Fin n₂, Z a.1 a.2 * P p a = Z p.1 p.2 := by
          have h := tangentProjMatrix_mulVec U V Z p
          rw [hZT, Matrix.mulVec, dotProduct] at h
          rw [← h]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        have hterm (a : Fin n₁ × Fin n₂) :
            (g a) ^ 2 = (s : ℝ)⁻¹ ^ 2 * ((Z p.1 p.2) ^ 2 -
              2 * N * Z p.1 p.2 * (Z a.1 a.2 * P p a) +
                N ^ 2 * ((Z a.1 a.2) ^ 2 * (P p a) ^ 2)) := by
          dsimp only [g]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          hPZ]
        have hcast : ((n₁ * n₂ : ℕ) : ℝ) = N := by dsimp only [N]; push_cast; rfl
        rw [hcast]; ring
      rw [hexp_sq]
      have hsum_Z2P2 : ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 ≤
          α ^ 2 * P p p := by
        calc ∑ a : Fin n₁ × Fin n₂, (Z a.1 a.2) ^ 2 * (P p a) ^ 2
            ≤ ∑ a : Fin n₁ × Fin n₂, α ^ 2 * (P p a) ^ 2 :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
                (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hZ a.1 a.2) 2)
                (sq_nonneg _)
          _ = α ^ 2 * ∑ a : Fin n₁ × Fin n₂, (P a p) ^ 2 := by
              rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hsym := congrFun (congrFun hP_symm p) a
              rw [Matrix.transpose_apply] at hsym; rw [hsym]
          _ = α ^ 2 * P p p := by rw [sum_sq_tangentProjMatrix_eq_diag hU hV p]
      have hPpp : P p p ≤ 2 * μ₀ * (n : ℝ) * (r : ℝ) / N := by
        simpa only [P, N, hn_cast] using tangentProjMatrix_diag_le hn₁ hn₂ hU_coh hV_coh p
      have hinner : N ^ 2 * ∑ a, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 - N * (Z p.1 p.2) ^ 2 ≤
          N * (2 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2) := by
        have h1 : N ^ 2 * ∑ a, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 ≤
            N ^ 2 * (α ^ 2 * (2 * μ₀ * (n : ℝ) * (r : ℝ) / N)) :=
          mul_le_mul_of_nonneg_left
            (hsum_Z2P2.trans (mul_le_mul_of_nonneg_left hPpp (sq_nonneg α))) (sq_nonneg N)
        have h2 : N ^ 2 * (α ^ 2 * (2 * μ₀ * (n : ℝ) * (r : ℝ) / N)) =
            N * (2 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2) := by field_simp
        nlinarith [mul_nonneg hN_pos.le (sq_nonneg (Z p.1 p.2))]
      calc N⁻¹ * ((s : ℝ)⁻¹ ^ 2 * (N ^ 2 * ∑ a, (Z a.1 a.2) ^ 2 * (P p a) ^ 2 -
              N * (Z p.1 p.2) ^ 2))
          ≤ N⁻¹ * ((s : ℝ)⁻¹ ^ 2 * (N * (2 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (sq_nonneg _))
              (inv_nonneg.mpr hN_pos.le)
        _ = v := by dsimp only [v]; field_simp
    have hvar₁ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
        ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ‖ ≤ v := by
      have heq : ((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
          ∑ a : Fin n₁ × Fin n₂, f a * (f a)ᵀ =
          Matrix.of fun (_ _ : Fin 1) ↦ N⁻¹ * ∑ a : Fin n₁ × Fin n₂, (g a) ^ 2 := by
        rw [hcardN]
        ext i j; fin_cases i; fin_cases j
        simp [f, Matrix.sum_apply, Matrix.mul_apply, sq]
      rw [heq, l2_opNorm_fin_one,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (Finset.sum_nonneg fun a _ ↦ sq_nonneg (g a)))]
      exact hvar_val
    have hvar₂ : ‖((Fintype.card (Fin n₁ × Fin n₂) : ℝ)⁻¹) •
        ∑ a : Fin n₁ × Fin n₂, (f a)ᵀ * f a‖ ≤ v := by
      have hsym (a : Fin n₁ × Fin n₂) : (f a)ᵀ = f a := by
        ext i j; fin_cases i; fin_cases j; simp [f]
      simpa only [hsym] using hvar₁
    have hbern := card_l2_opNorm_sum_ge_le f s hmean hR_pos hbound hv_nn hvar₁ hvar₂
      (t := (1 / 2 : ℝ) * α) (by positivity)
    have hsum_norm (ω : Fin s → Fin n₁ × Fin n₂) :
        ‖∑ k : Fin s, f (ω k)‖ = |projT U V (Z - samplingOp ω Z) p.1 p.2| := by
      have heq : ∑ k : Fin s, f (ω k) =
          Matrix.of fun (_ _ : Fin 1) ↦ projT U V (Z - samplingOp ω Z) p.1 p.2 := by
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.sum_apply, Matrix.of_apply]
        simp_rw [f, Matrix.of_apply, g]
        rw [projT_sub, hZT, Matrix.sub_apply, samplingOp_def, projT_smul, projT_sum,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hs_pos.ne']
        congr 1
        rw [div_eq_inv_mul, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [N, P]
        rw [projT_smul, Matrix.smul_apply, smul_eq_mul, tangentProjMatrix_def, Matrix.of_apply]
        ring
      rw [heq, l2_opNorm_fin_one]
    simp_rw [hsum_norm] at hbern
    rw [hcardN] at hbern
    have hexp : -((1 / 2 : ℝ) * α) ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * α)) ≤
        -10 * Real.log (n : ℝ) := by
      have hden_eq : 4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * α) =
          11 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ) := by
        dsimp only [v, R]; field_simp; ring
      have hden_pos : 0 < 11 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ) := by positivity
      rw [hden_eq, div_le_iff₀ hden_pos]
      have hs_le : 800 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) := by
        have : 800 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤
            800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
          have hnn : 0 ≤ 800 * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by positivity
          nlinarith
        exact this.trans hs_ge
      have hmul : (s : ℝ) * (-((1 / 2 : ℝ) * α) ^ 2) ≤
          (s : ℝ) * (-10 * Real.log (n : ℝ) *
            (11 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ))) := by
        have hsimp : (s : ℝ) * (-10 * Real.log (n : ℝ) *
              (11 * μ₀ * (n : ℝ) * (r : ℝ) * α ^ 2 / (s : ℝ))) =
            -110 * μ₀ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) * α ^ 2 := by
          field_simp; ring
        rw [hsimp]
        have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
        nlinarith
      exact le_of_mul_le_mul_left hmul hs_pos
    calc ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
            (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s)
        ≤ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℕ) : ℝ) *
            Real.exp (-((1 / 2 : ℝ) * α) ^ 2 /
              (4 * ((s : ℝ) * v) + 2 * R * ((1 / 2 : ℝ) * α))) := hbern
      _ ≤ 2 * Real.exp (-10 * Real.log (n : ℝ)) := by
          simp only [Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
      _ = 2 * (n : ℝ) ^ (-10 : ℤ) := by
          have h10 := exp_neg_mul_log_eq_zpow (n := n) (k := 10) (by omega)
          push_cast at h10; rw [h10]
  have hunion :
      (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ∃ p : Fin n₁ × Fin n₂, (1 / 2 : ℝ) * α ≤
            |projT U V (Z - samplingOp ω Z) p.1 p.2|).card ≤
        ∑ p : Fin n₁ × Fin n₂,
          (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
            (1 / 2 : ℝ) * α ≤ |projT U V (Z - samplingOp ω Z) p.1 p.2|).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨p, hp⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hN_le : N ≤ (n : ℝ) ^ 2 := by
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
    have h2 : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
    dsimp only [N]; nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n₂) hn_pos.le]
  calc ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
          ∃ p : Fin n₁ × Fin n₂, (1 / 2 : ℝ) * α ≤
            |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s)
      ≤ (∑ p : Fin n₁ × Fin n₂,
          ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
            (1 / 2 : ℝ) * α ≤
              |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ)) / (N ^ s) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hunion) (pow_nonneg hN_pos.le s)
    _ = ∑ p : Fin n₁ × Fin n₂,
          ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
            (1 / 2 : ℝ) * α ≤
              |projT U V (Z - samplingOp ω Z) p.1 p.2|).card : ℝ) / (N ^ s) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _p : Fin n₁ × Fin n₂, (2 * (n : ℝ) ^ (-10 : ℤ)) :=
        Finset.sum_le_sum fun p _ ↦ hentry p
    _ = N * (2 * (n : ℝ) ^ (-10 : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]; simp [N]
    _ ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ (-10 : ℤ)) :=
        mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = 2 * (n : ℝ) ^ (-8 : ℤ) := by
        have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-10 : ℤ) = (n : ℝ) ^ (-8 : ℤ) := by
          rw [← zpow_natCast (n : ℝ) 2, ← zpow_add₀ hn_pos.ne']; norm_num
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ 2) 2, mul_assoc, hpow]

end SingleBatchConcentration

/-! ### 5. Gross's Golfing Scheme and Main Unconditional Proof -/

section GolfingSchemeProof

open scoped Matrix.Norms.L2Operator

private noncomputable def golfW {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0, _ => U * Vᵀ
  | t + 1, ωs =>
      let W := golfW U V t (fun i ↦ ωs i.castSucc)
      projT U V (W - samplingOp (ωs (Fin.last t)) W)

private noncomputable def golfY {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Matrix (Fin n₁) (Fin n₂) ℝ
  | 0, _ => 0
  | t + 1, ωs =>
      let W := golfW U V t (fun i ↦ ωs i.castSucc)
      golfY U V t (fun i ↦ ωs i.castSucc) + samplingOp (ωs (Fin.last t)) W

private def GolfGood {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) (α₀ : ℝ) :
    ∀ t : ℕ, (Fin t → Fin s → Fin n₁ × Fin n₂) → Prop
  | 0, _ => True
  | t + 1, ωs =>
      let prev := fun i : Fin t ↦ ωs i.castSucc
      let ω := ωs (Fin.last t)
      let W := golfW U V t prev
      GolfGood U V α₀ t prev ∧
        ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ < 1 / 2 ∧
        ‖samplingOp ω W - W‖ < (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t ∧
        ∀ p : Fin n₁ × Fin n₂,
          |golfW U V (t + 1) ωs p.1 p.2| < (2 : ℝ)⁻¹ ^ (t + 1) * α₀

private noncomputable instance instDecidableGolfGood {n₁ n₂ r s : ℕ}
    (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ) (α₀ : ℝ) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      Decidable (GolfGood U V α₀ t ωs)
  | 0, _ => isTrue trivial
  | t + 1, ωs =>
      @instDecidableAnd _ _ (instDecidableGolfGood U V α₀ t (fun i ↦ ωs i.castSucc))
        (@instDecidableAnd _ _ inferInstance
          (@instDecidableAnd _ _ inferInstance inferInstance))

private lemma golfW_in_T {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      projT U V (golfW U V t ωs) = golfW U V t ωs
  | 0, _ => projT_polar hU hV
  | _t + 1, _ωs => projT_idem hU hV _

private lemma golfY_projT_add_golfW {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      projT U V (golfY U V t ωs) + golfW U V t ωs = U * Vᵀ
  | 0, _ => by simp [golfY, golfW, projT_zero]
  | t + 1, ωs => by
      dsimp only [golfY, golfW]
      rw [projT_add, projT_sub, golfW_in_T hU hV]
      have ih := golfY_projT_add_golfW hU hV t (fun i ↦ ωs i.castSucc)
      rw [← ih]; abel

private lemma golfY_supp {n₁ n₂ r s : ℕ} (U : Matrix (Fin n₁) (Fin r) ℝ)
    (V : Matrix (Fin n₂) (Fin r) ℝ) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂) (i : Fin n₁) (j : Fin n₂),
      (∀ (a : Fin t) (k : Fin s), ωs a k ≠ (i, j)) → golfY U V t ωs i j = 0
  | 0, _, _, _, _ => rfl
  | t + 1, ωs, i, j, hnot => by
      dsimp only [golfY]
      rw [Matrix.add_apply,
        golfY_supp U V t (fun a ↦ ωs a.castSucc) i j fun a k ↦ hnot a.castSucc k,
        zero_add]
      refine samplingOp_supp (ωs (Fin.last t)) _ fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      exact hnot (Fin.last t) k hk

private lemma golfGood_infNorm {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {α₀ : ℝ}
    (hW0 : ∀ i j, |(U * Vᵀ) i j| ≤ α₀) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      GolfGood U V α₀ t ωs →
      ∀ i j, |golfW U V t ωs i j| ≤ (2 : ℝ)⁻¹ ^ t * α₀
  | 0, _, _, i, j => by simpa [golfW] using hW0 i j
  | t + 1, ωs, hgood, i, j => (hgood.2.2.2 (i, j)).le

private lemma golfGood_frob_le {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {α₀ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      GolfGood U V α₀ t ωs →
      Real.sqrt (((golfW U V t ωs)ᵀ * golfW U V t ωs).trace) ≤
        (2 : ℝ)⁻¹ ^ t * Real.sqrt (r : ℝ)
  | 0, _, _ => by
      have hsq : ((U * Vᵀ)ᵀ * (U * Vᵀ)).trace = (r : ℝ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, Matrix.trace_mul_comm, hV,
          Matrix.trace_one, Fintype.card_fin]
      dsimp only [golfW]; rw [hsq, pow_zero, one_mul]
  | t + 1, ωs, hgood => by
      let prev := fun i : Fin t ↦ ωs i.castSucc
      let W := golfW U V t prev
      let ω := ωs (Fin.last t)
      have ih := golfGood_frob_le hU hV t prev hgood.1
      have hrip : ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ ≤ 1 / 2 :=
        hgood.2.1.le
      let v : EuclideanSpace ℝ (Fin n₁ × Fin n₂) := WithLp.toLp 2 (fun p ↦ W p.1 p.2)
      have hv_norm : ‖v‖ = Real.sqrt ((Wᵀ * W).trace) := by
        have hsq : ‖v‖ ^ 2 = (Wᵀ * W).trace := by
          rw [EuclideanSpace.real_norm_sq_eq, trace_transpose_mul_eq_sum_sq]
        rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
      have hWnext_norm :
          Real.sqrt (((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace) =
            ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ := by
        have hsq : ((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace =
            ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ ^ 2 := by
          rw [trace_transpose_mul_eq_sum_sq, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.sub_mulVec, Pi.sub_apply]
          change (golfW U V (t + 1) ωs p.1 p.2) ^ 2 =
            ((tangentSamplingMatrix U V ω).mulVec (fun q ↦ W q.1 q.2) p -
              (tangentProjMatrix U V).mulVec (fun q ↦ W q.1 q.2) p) ^ 2
          rw [tangentSamplingMatrix_mulVec, tangentProjMatrix_mulVec, golfW_in_T hU hV]
          dsimp only [golfW]
          rw [projT_sub, golfW_in_T hU hV, Matrix.sub_apply]
          ring
        rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      have hop : ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ ≤
          ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (tangentSamplingMatrix U V ω - tangentProjMatrix U V)).le_opNorm v
      calc Real.sqrt (((golfW U V (t + 1) ωs)ᵀ * golfW U V (t + 1) ωs).trace)
          = ‖(tangentSamplingMatrix U V ω - tangentProjMatrix U V).toEuclideanLin v‖ :=
            hWnext_norm
        _ ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖ * ‖v‖ := hop
        _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Wᵀ * W).trace) := by
            rw [hv_norm]; exact mul_le_mul_of_nonneg_right hrip (Real.sqrt_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ t * Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ)⁻¹ ^ (t + 1) * Real.sqrt (r : ℝ) := by rw [pow_succ]; ring

private lemma golfGood_perp_le {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {α₀ : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∀ (t : ℕ) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      GolfGood U V α₀ t ωs →
      ‖projTPerp U V (golfY U V t ωs)‖ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t)
  | 0, _, _ => by simp [golfY]
  | t + 1, ωs, hgood => by
      let prev := fun i : Fin t ↦ ωs i.castSucc
      let W := golfW U V t prev
      let ω := ωs (Fin.last t)
      have ih := golfGood_perp_le hU hV t prev hgood.1
      have hperp_step : projTPerp U V (samplingOp ω W) = projTPerp U V (samplingOp ω W - W) := by
        have hW0 : projTPerp U V W = 0 := by
          dsimp only [W]; rw [← golfW_in_T hU hV t prev]; exact projTPerp_projT hU hV _
        have hsub : projTPerp U V (samplingOp ω W - W) =
            projTPerp U V (samplingOp ω W) - projTPerp U V W := by
          rw [projTPerp_def, projTPerp_def, projTPerp_def]
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hsub, hW0, sub_zero]
      dsimp only [golfY]
      rw [projTPerp_add, hperp_step]
      calc ‖projTPerp U V (golfY U V t prev) + projTPerp U V (samplingOp ω W - W)‖
          ≤ ‖projTPerp U V (golfY U V t prev)‖ + ‖projTPerp U V (samplingOp ω W - W)‖ :=
            norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t) + ‖samplingOp ω W - W‖ :=
            add_le_add ih (l2_opNorm_projTPerp_le hU hV _)
        _ ≤ (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ t) + (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t := by
            linarith [hgood.2.2.1]
        _ = (1 / 2 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (t + 1)) := by rw [pow_succ]; ring

private lemma golfGood_step0_rip {n₁ n₂ r s : ℕ} {U : Matrix (Fin n₁) (Fin r) ℝ}
    {V : Matrix (Fin n₂) (Fin r) ℝ} {α₀ : ℝ} :
    ∀ (t : ℕ) (ht : 0 < t) (ωs : Fin t → Fin s → Fin n₁ × Fin n₂),
      GolfGood U V α₀ t ωs →
      ‖tangentSamplingMatrix U V (ωs ⟨0, ht⟩) - tangentProjMatrix U V‖ < 1 / 2
  | 0, ht, _, _ => absurd ht (lt_irrefl 0)
  | 1, _, _ωs, hgood => hgood.2.1
  | t + 2, _, ωs, hgood =>
      golfGood_step0_rip (t + 1) (Nat.succ_pos t) (fun i ↦ ωs i.castSucc) hgood.1

private lemma card_golfBad_le {n₁ n₂ r s : ℕ}
    {U : Matrix (Fin n₁) (Fin r) ℝ} {V : Matrix (Fin n₂) (Fin r) ℝ}
    {μ₀ μ₁ μ : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 1 ≤ r) (hnmax : 2 ≤ max n₁ n₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hμ₀_ge : 1 ≤ μ₀) (hμ₁_ge : 1 ≤ μ₁)
    (hμ₀_le : μ₀ ≤ μ) (hμ₁_le : μ₁ ^ 2 ≤ μ)
    (hU_coh : ∀ i : Fin n₁, (n₁ : ℝ) * (U * Uᵀ) i i ≤ μ₀ * (r : ℝ))
    (hV_coh : ∀ j : Fin n₂, (n₂ : ℝ) * (V * Vᵀ) j j ≤ μ₀ * (r : ℝ))
    (hUV_coh : ∀ i j,
      |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))))
    (hs_ge : 800 * μ * (max n₁ n₂ : ℝ) * (r : ℝ) * Real.log (max n₁ n₂ : ℝ) ≤
      (s : ℝ)) :
    ∀ t : ℕ,
      let α₀ := μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
      ((Finset.univ.filter fun ωs : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ t ωs).card : ℝ) /
        ((((n₁ : ℝ) * (n₂ : ℝ)) ^ s) ^ t) ≤
        (t : ℝ) * (6 * (max n₁ n₂ : ℝ) ^ (-8 : ℤ))
  | 0 => by
      dsimp only
      let α₀ := μ₁ * Real.sqrt ((r : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
      have hempty : (Finset.univ.filter fun ωs : Fin 0 → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ 0 ωs) = ∅ := by ext ωs; simp [GolfGood]
      rw [hempty]; simp
  | t + 1 => by
      let n : ℕ := max n₁ n₂
      let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
      let α₀ : ℝ := μ₁ * Real.sqrt ((r : ℝ) / N)
      have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
      have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
      have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hnmax
      have hn_pos : (0 : ℝ) < n := by linarith
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
      let e : (Fin (t + 1) → Fin s → Fin n₁ × Fin n₂) ≃
          (Fin t → Fin s → Fin n₁ × Fin n₂) × (Fin s → Fin n₁ × Fin n₂) :=
        { toFun := fun ωs ↦ (fun i ↦ ωs i.castSucc, ωs (Fin.last t))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun ωs ↦ by
            funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [Fin.snoc]
          right_inv := fun ⟨prev, ω⟩ ↦ by ext k <;> simp [Fin.snoc] }
      have hbad_card :
          ((Finset.univ.filter fun ωs : Fin (t + 1) → Fin s → Fin n₁ × Fin n₂ ↦
              ¬ GolfGood U V α₀ (t + 1) ωs).card : ℝ) ≤
            ((Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ t prev).card : ℝ) * (N ^ s) +
              ((N ^ s) ^ t) * ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
        let Bad := Finset.univ.filter fun ωs : Fin (t + 1) → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ (t + 1) ωs
        let BadPrev := Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ t prev
        have hcount :
            (Bad.card : ℝ) =
              ∑ prev : Fin t → Fin s → Fin n₁ × Fin n₂,
                ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) := by
          have hnat : Bad.card =
              ∑ prev : Fin t → Fin s → Fin n₁ × Fin n₂,
                (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card := by
            have hbi : Bad.card =
                (Finset.univ.filter fun p : (Fin t → Fin s → Fin n₁ × Fin n₂) ×
                    (Fin s → Fin n₁ × Fin n₂) ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc p.1 p.2)).card :=
              Finset.card_bij (fun ωs _ ↦ e ωs)
                (fun ωs hωs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hinv : Fin.snoc (e ωs).1 (e ωs).2 = ωs := e.left_inv ωs
                  rw [hinv]; exact (Finset.mem_filter.mp hωs).2⟩)
                (fun _ _ _ _ h ↦ e.injective h)
                (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
            rw [hbi, Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun prev _ ↦ ?_
            rw [Finset.card_filter]
          exact_mod_cast hnat
        rw [hcount, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun prev ↦ ¬ GolfGood U V α₀ t prev)]
        have hpart1 :
            ∑ prev ∈ BadPrev,
              ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
              (BadPrev.card : ℝ) * (N ^ s) := by
          calc ∑ prev ∈ BadPrev,
                ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ)
              ≤ ∑ _prev ∈ BadPrev, (N ^ s) := by
                refine Finset.sum_le_sum fun prev _ ↦ ?_
                have hle : (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                    ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card ≤
                      (n₁ * n₂) ^ s := by
                  calc _ ≤ (Finset.univ : Finset (Fin s → Fin n₁ × Fin n₂)).card :=
                        Finset.card_le_univ _
                    _ = (n₁ * n₂) ^ s := by simp [Fintype.card_prod]
                dsimp only [N]; exact_mod_cast hle
            _ = (BadPrev.card : ℝ) * (N ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hpart2 :
            ∑ prev ∈ Finset.univ.filter (fun prev ↦ ¬ ¬ GolfGood U V α₀ t prev),
              ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
              ((N ^ s) ^ t) * ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
          have hstep (prev : Fin t → Fin s → Fin n₁ × Fin n₂)
              (hprev : GolfGood U V α₀ t prev) :
              ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
                (6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) := by
            let W := golfW U V t prev
            have hW_T : projT U V W = W := golfW_in_T hU hV t prev
            have hW_inf : ∀ i j, |W i j| ≤ (2 : ℝ)⁻¹ ^ t * α₀ :=
              golfGood_infNorm hUV_coh t prev hprev
            let BadA := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
              (1 / 2 : ℝ) ≤ ‖tangentSamplingMatrix U V ω - tangentProjMatrix U V‖
            let BadB := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
              (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ t ≤ ‖samplingOp ω W - W‖
            let BadC := Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
              ∃ p : Fin n₁ × Fin n₂,
                (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ t * α₀) ≤
                  |projT U V (W - samplingOp ω W) p.1 p.2|
            have hsub_union :
                (Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)) ⊆
                    (BadA ∪ BadB) ∪ BadC := by
              intro ω hω
              have hnot := (Finset.mem_filter.mp hω).2
              by_contra hnotmem
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                not_or, not_le, not_exists, BadA, BadB, BadC] at hnotmem
              rcases hnotmem with ⟨⟨hA, hB⟩, hC⟩
              apply hnot
              dsimp only [GolfGood]
              have hprev_eq :
                  (fun i : Fin t ↦ Fin.snoc (α := fun _ ↦ Fin s → Fin n₁ × Fin n₂)
                    prev ω i.castSucc) = prev := by funext i; simp [Fin.snoc]
              have hlast_eq :
                  Fin.snoc (α := fun _ ↦ Fin s → Fin n₁ × Fin n₂)
                    prev ω (Fin.last t) = ω := by simp [Fin.snoc]
              rw [hprev_eq, hlast_eq]
              refine ⟨hprev, hA, hB, fun p ↦ ?_⟩
              dsimp only [golfW]
              rw [hprev_eq, hlast_eq]
              have hpow : (2 : ℝ)⁻¹ ^ (t + 1) * α₀ =
                  (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ t * α₀) := by rw [pow_succ]; ring
              rw [hpow]
              exact hC p
            have hcard_le :
                ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ) ≤
                  (BadA.card : ℝ) + (BadB.card : ℝ) + (BadC.card : ℝ) := by
              have h1 := Finset.card_le_card hsub_union
              have h2 := Finset.card_union_le (BadA ∪ BadB) BadC
              have h3 := Finset.card_union_le BadA BadB
              exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
            have hA_le : (BadA.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
              (div_le_iff₀ (pow_pos hN_pos s)).mp (by
                simpa only [hn_cast] using card_tangentRIP_bad_le hn₁ hn₂ hr hnmax hU hV
                  hμ₀_ge hμ₀_le hU_coh hV_coh hs_ge)
            have hB_le : (BadB.card : ℝ) ≤ (2 * (n : ℝ) ^ (-9 : ℤ)) * (N ^ s) := by
              refine (div_le_iff₀ (pow_pos hN_pos s)).mp ?_
              simpa only [hn_cast] using card_samplingOp_sub_id_opNorm_bad_le hn₁ hn₂ hr hnmax
                hμ₁_ge hμ₁_le (d := (2 : ℝ)⁻¹ ^ t) (by positivity)
                (fun i j ↦ by
                  have h := hW_inf i j; dsimp only [α₀, N] at h; rwa [mul_assoc]) hs_ge
            have hC_le : (BadC.card : ℝ) ≤ (2 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s) :=
              (div_le_iff₀ (pow_pos hN_pos s)).mp (by
                simpa only [hn_cast] using card_tangentSampling_infNorm_bad_le hn₁ hn₂ hr hnmax
                  hU hV hμ₀_ge hμ₀_le hU_coh hV_coh hW_T (α := (2 : ℝ)⁻¹ ^ t * α₀)
                  (by positivity) hW_inf hs_ge)
            have hn9_le : (n : ℝ) ^ (-9 : ℤ) ≤ (n : ℝ) ^ (-8 : ℤ) := by
              have hn1 : (1 : ℝ) ≤ n := by linarith
              exact zpow_le_zpow_right₀ hn1 (by decide)
            have hNs_nn : 0 ≤ N ^ s := pow_nonneg hN_pos.le s
            nlinarith
          calc ∑ prev ∈ Finset.univ.filter (fun prev ↦ ¬ ¬ GolfGood U V α₀ t prev),
                ((Finset.univ.filter fun ω : Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ GolfGood U V α₀ (t + 1) (Fin.snoc prev ω)).card : ℝ)
              ≤ ∑ _prev ∈ Finset.univ.filter (fun prev ↦ ¬ ¬ GolfGood U V α₀ t prev),
                  ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) :=
                Finset.sum_le_sum fun prev hp ↦
                  hstep prev (not_not.mp (Finset.mem_filter.mp hp).2)
            _ = ((Finset.univ.filter (fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
                  ¬ ¬ GolfGood U V α₀ t prev)).card : ℝ) *
                  ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N ^ s) ^ t) * ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle :
                    (Finset.univ.filter (fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
                    ¬ ¬ GolfGood U V α₀ t prev)).card ≤ ((n₁ * n₂) ^ s) ^ t := by
                  calc _ ≤
                        (Finset.univ : Finset (Fin t → Fin s → Fin n₁ × Fin n₂)).card :=
                        Finset.card_le_univ _
                    _ = ((n₁ * n₂) ^ s) ^ t := by simp [Fintype.card_prod]
                dsimp only [N]; exact_mod_cast hle
        exact add_le_add hpart1 hpart2
      have hih := card_golfBad_le hn₁ hn₂ hr hnmax hU hV hμ₀_ge hμ₁_ge hμ₀_le hμ₁_le
        hU_coh hV_coh hUV_coh hs_ge t
      dsimp only at hih ⊢
      rw [hn_cast] at hih ⊢
      have hpow_pos : 0 < (N ^ s) ^ t := pow_pos (pow_pos hN_pos s) t
      have hNs_pos : 0 < N ^ s := pow_pos hN_pos s
      calc ((Finset.univ.filter fun ωs : Fin (t + 1) → Fin s → Fin n₁ × Fin n₂ ↦
              ¬ GolfGood U V α₀ (t + 1) ωs).card : ℝ) / ((N ^ s) ^ (t + 1))
          ≤ (((Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ t prev).card : ℝ) * (N ^ s) +
              ((N ^ s) ^ t) * ((6 * (n : ℝ) ^ (-8 : ℤ)) * (N ^ s))) /
              (((N ^ s) ^ t) * (N ^ s)) := by
            rw [pow_succ]; exact div_le_div_of_nonneg_right hbad_card (by positivity)
        _ = ((Finset.univ.filter fun prev : Fin t → Fin s → Fin n₁ × Fin n₂ ↦
                ¬ GolfGood U V α₀ t prev).card : ℝ) / ((N ^ s) ^ t) +
              6 * (n : ℝ) ^ (-8 : ℤ) := by
            rw [add_div, mul_div_mul_right _ _ hNs_pos.ne',
              mul_div_mul_left _ _ hpow_pos.ne', mul_div_cancel_right₀ _ hNs_pos.ne']
        _ ≤ (t : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) + 6 * (n : ℝ) ^ (-8 : ℤ) :=
            add_le_add hih le_rfl
        _ = ((t + 1 : ℕ) : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) := by push_cast; ring

/-- **Gross–Recht Golfing Scheme for Incoherent Matrix Completion** (Gross 2011;
Recht 2011, Thm. 2): universal constants `C = 13000` and `c = 100` witness
`Matrix.candes_recht_incoherent_matrix_completion`
unconditionally under standard Lean axioms. -/
theorem candes_recht_incoherent_matrix_completion_proof :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {n₁ n₂ r m : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → 1 ≤ r → r ≤ min n₁ n₂ →
        2 ≤ max n₁ n₂ → m ≤ n₁ * n₂ →
        ∀ {M : Matrix (Fin n₁) (Fin n₂) ℝ} {μ₀ μ₁ : ℝ},
          M.HasSubspaceCoherence r μ₀ → M.HasJointCoherence r μ₁ →
          C * max μ₀ (μ₁ ^ 2) * (max n₁ n₂ : ℝ) * (r : ℝ) *
            (Real.log (max n₁ n₂ : ℝ)) ^ 2 ≤ (m : ℝ) →
          1 - c * (max n₁ n₂ : ℝ) ^ (-3 : ℤ) ≤
            (Matrix.uniformSampleMeasure n₁ n₂ m).real
              {Ω : Finset (Fin n₁ × Fin n₂) |
                ∀ X,
                  Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔
                    X = M} := by
  classical
  refine ⟨13000, 100, by norm_num, by norm_num, ?_⟩
  intro n₁ n₂ r m hn₁ hn₂ hr hrmin hnmax hm M μ₀ μ₁ hA0 hA1 hm_ge
  let n : ℕ := max n₁ n₂
  let N : ℝ := (n₁ : ℝ) * (n₂ : ℝ)
  let μ : ℝ := max μ₀ (μ₁ ^ 2)
  have hn_cast : (max n₁ n₂ : ℝ) = (n : ℝ) := (Nat.cast_max n₁ n₂).symm
  rw [hn_cast] at hm_ge ⊢
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hnmax
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_half_of_two_le hnmax
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_le_n : (r : ℝ) ≤ n := by
    exact_mod_cast (hrmin.trans (min_le_left n₁ n₂)).trans (le_max_left n₁ n₂)
  have hμ₀_ge : 1 ≤ μ₀ := hA0.one_le hn₁ hr
  have hμ₁_ge : 1 ≤ μ₁ := hA1.one_le hn₁ hn₂ hr
  have hμ_ge : 1 ≤ μ := hμ₀_ge.trans (le_max_left μ₀ (μ₁ ^ 2))
  obtain ⟨_, U, σ, V, hsvd, hU_coh, hV_coh⟩ := hA0
  have hUV_coh : ∀ i j, |(U * Vᵀ) i j| ≤ μ₁ * Real.sqrt ((r : ℝ) / N) :=
    (hsvd.hasJointCoherence_iff.mp hA1).2
  let L : ℕ := ⌈4 * Real.log (n : ℝ)⌉₊ + 5
  let s : ℕ := ⌈800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)⌉₊
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hL_le : (L : ℝ) ≤ 16 * Real.log (n : ℝ) := by
    dsimp only [L]; push_cast
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.log (n : ℝ) by positivity)
    linarith
  have hs_ge : 800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hμnrl : 1 ≤ μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
    have hnl : 1 ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have hμr : 1 ≤ μ * (r : ℝ) := by nlinarith
    have hprod : 1 ≤ (μ * (r : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) := by nlinarith
    linarith
  have hs_pos : 1 ≤ s := by
    have h2 : (1 : ℝ) ≤ (s : ℝ) := (by linarith : (1 : ℝ) ≤
      800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)).trans hs_ge
    exact_mod_cast h2
  have hs_le : (s : ℝ) ≤ 801 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) := by
    have hc := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 800 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) by positivity)
    linarith
  have hLs_le_m : L * s ≤ m := by
    have hreal : ((L * s : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      calc (L : ℝ) * (s : ℝ)
          ≤ (16 * Real.log (n : ℝ)) * (801 * μ * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul hL_le hs_le (Nat.cast_nonneg s) (by positivity)
        _ = 12816 * μ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ 13000 * μ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            have hnn : 0 ≤ μ * (n : ℝ) * (r : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
            nlinarith
        _ ≤ (m : ℝ) := hm_ge
    exact_mod_cast hreal
  have h2L : 8 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := by
    have hL3 : L = 3 + (⌈4 * Real.log (n : ℝ)⌉₊ + 2) := by dsimp only [L]; omega
    have hge : 2 * Real.log (n : ℝ) ≤
        ((⌈4 * Real.log (n : ℝ)⌉₊ + 2 : ℕ) : ℝ) * Real.log 2 := by
      have hc : 4 * Real.log (n : ℝ) ≤ (⌈4 * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast; nlinarith
    have hexp : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (⌈4 * Real.log (n : ℝ)⌉₊ + 2) := by
      have h1 : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 := by
        rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
              norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      have h2 : Real.exp (((⌈4 * Real.log (n : ℝ)⌉₊ + 2 : ℕ) : ℝ) * Real.log 2) =
          (2 : ℝ) ^ (⌈4 * Real.log (n : ℝ)⌉₊ + 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← h1, ← h2]
      exact Real.exp_le_exp.mpr hge
    rw [hL3, pow_add]; norm_num; linarith
  let α₀ : ℝ := μ₁ * Real.sqrt ((r : ℝ) / N)
  let Rec : Finset (Fin n₁ × Fin n₂) → Prop := fun Ω ↦
    ∀ X, Matrix.IsNuclearCompletionMinimizer (Ω : Set (Fin n₁ × Fin n₂)) M X ↔ X = M
  have hRec_mono : ∀ Ω₁ Ω₂, Ω₁ ⊆ Ω₂ → Rec Ω₁ → Rec Ω₂ :=
    fun _ _ hsub h₁ ↦ uniqueNuclearCompletionMinimizer_mono (Finset.coe_subset.mpr hsub) h₁
  have hgood_implies_rec (ωs : Fin L → Fin s → Fin n₁ × Fin n₂)
      (hgood : GolfGood U V α₀ L ωs) :
      Rec (Finset.univ.image fun k : Fin (L * s) ↦
        ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    let Ωf : Finset (Fin n₁ × Fin n₂) := Finset.univ.image fun k : Fin (L * s) ↦
      ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hmem_of (a : Fin L) (k : Fin s) : ωs a k ∈ (Ωf : Set (Fin n₁ × Fin n₂)) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨finProdFinEquiv (a, k), Finset.mem_univ _, by simp⟩
    have hY_supp :
        ∀ i j, (i, j) ∉ (Ωf : Set (Fin n₁ × Fin n₂)) → golfY U V L ωs i j = 0 :=
      fun i j hnot ↦ golfY_supp U V L ωs i j fun a k hEq ↦ hnot (hEq ▸ hmem_of a k)
    have hY_T : Real.sqrt (((projT U V (golfY U V L ωs) - U * Vᵀ)ᵀ *
        (projT U V (golfY U V L ωs) - U * Vᵀ)).trace) ≤ 1 / (8 * (n : ℝ)) := by
      have hsub : projT U V (golfY U V L ωs) - U * Vᵀ = -(golfW U V L ωs) := by
        rw [← golfY_projT_add_golfW hsvd.1 hsvd.2.1 L ωs]; abel
      rw [hsub, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have hfrob := golfGood_frob_le hsvd.1 hsvd.2.1 L ωs hgood
      have hsqrt_r : Real.sqrt (r : ℝ) ≤ (n : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
      calc Real.sqrt (((golfW U V L ωs)ᵀ * golfW U V L ωs).trace)
          ≤ (2 : ℝ)⁻¹ ^ L * Real.sqrt (r : ℝ) := hfrob
        _ ≤ (2 : ℝ)⁻¹ ^ L * (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
        _ ≤ 1 / (8 * (n : ℝ)) := by
            rw [inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hY_perp : ‖projTPerp U V (golfY U V L ωs)‖ ≤ 1 / 2 :=
      (golfGood_perp_le hsvd.1 hsvd.2.1 L ωs hgood).trans (by
        have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ L := by positivity
        linarith)
    intro X
    exact isNuclearCompletionMinimizer_iff_eq_of_approxDualCert hn₁ hn₂ hs_pos hsvd
      (fun k ↦ hmem_of ⟨0, hL_pos⟩ k) (golfGood_step0_rip L hL_pos ωs hgood).le
      hY_supp (by rw [hn_cast]; exact hY_T) hY_perp
  let eIdx :
      (Fin L → Fin s → Fin n₁ × Fin n₂) ≃ (Fin (L * s) → Fin n₁ × Fin n₂) :=
    { toFun := fun ωs k ↦ ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun ω a k ↦ ω (finProdFinEquiv (a, k))
      left_inv := fun ωs ↦ by funext a k; simp
      right_inv := fun ω ↦ by funext k; exact congrArg ω (finProdFinEquiv.apply_symm_apply k) }
  have hbad_bound_raw := card_golfBad_le hn₁ hn₂ hr hnmax hsvd.1 hsvd.2.1
    hμ₀_ge hμ₁_ge (le_max_left μ₀ (μ₁ ^ 2)) (le_max_right μ₀ (μ₁ ^ 2))
    hU_coh hV_coh hUV_coh (by rwa [hn_cast]) L
  dsimp only at hbad_bound_raw
  rw [hn_cast] at hbad_bound_raw
  have hbad_bound :
      ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ L ωs).card : ℝ) / ((N ^ s) ^ L) ≤
        (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) := by
    have hfeq : (Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ L ωs) =
        @Finset.filter _ (fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
          ¬ GolfGood U V α₀ L ωs) _ Finset.univ := by ext ωs; simp
    simpa only [hfeq] using hbad_bound_raw
  have hgood_frac :
      1 - (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) ≤
        ((Finset.univ.filter fun ω : Fin (L * s) → Fin n₁ × Fin n₂ ↦
            Rec (Finset.univ.image ω)).card : ℝ) / (N ^ (L * s)) := by
    have hpow_eq : ((N ^ s) ^ L) = N ^ (L * s) := by rw [← pow_mul, mul_comm]
    rw [← hpow_eq]
    have hcard_ge :
        ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            GolfGood U V α₀ L ωs).card : ℝ) ≤
          ((Finset.univ.filter fun ω : Fin (L * s) → Fin n₁ × Fin n₂ ↦
              Rec (Finset.univ.image ω)).card : ℝ) := by
      have hnat :
          (Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
              GolfGood U V α₀ L ωs).card ≤
            (Finset.univ.filter fun ω : Fin (L * s) → Fin n₁ × Fin n₂ ↦
                Rec (Finset.univ.image ω)).card := by
        rw [← Finset.card_image_of_injective _ eIdx.injective]
        refine Finset.card_le_card fun ω hω ↦ ?_
        rcases Finset.mem_image.mp hω with ⟨ωs, hωs, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hgood_implies_rec ωs (Finset.mem_filter.mp hωs).2⟩
      exact_mod_cast hnat
    have hcompl :
        ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            GolfGood U V α₀ L ωs).card : ℝ) +
          ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
              ¬ GolfGood U V α₀ L ωs).card : ℝ) = (N ^ s) ^ L := by
      have hnat :
          (Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            GolfGood U V α₀ L ωs).card +
          (Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            ¬ GolfGood U V α₀ L ωs).card = ((n₁ * n₂) ^ s) ^ L := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
          Finset.filter_union_filter_not_eq]
        simp [Fintype.card_prod]
      dsimp only [N]; exact_mod_cast hnat
    have hdiv_pos : 0 < (N ^ s) ^ L := pow_pos (pow_pos hN_pos s) L
    have h1 : 1 - ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            ¬ GolfGood U V α₀ L ωs).card : ℝ) / ((N ^ s) ^ L) =
          ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            GolfGood U V α₀ L ωs).card : ℝ) / ((N ^ s) ^ L) := by
      rw [sub_eq_iff_eq_add, ← add_div, hcompl, div_self hdiv_pos.ne']
    calc 1 - (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ))
        ≤ 1 - ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
              ¬ GolfGood U V α₀ L ωs).card : ℝ) / ((N ^ s) ^ L) := by linarith
      _ = ((Finset.univ.filter fun ωs : Fin L → Fin s → Fin n₁ × Fin n₂ ↦
            GolfGood U V α₀ L ωs).card : ℝ) / ((N ^ s) ^ L) := h1
      _ ≤ ((Finset.univ.filter fun ω : Fin (L * s) → Fin n₁ × Fin n₂ ↦
            Rec (Finset.univ.image ω)).card : ℝ) / ((N ^ s) ^ L) :=
          div_le_div_of_nonneg_right hcard_ge hdiv_pos.le
  have htail : (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) ≤ 100 * (n : ℝ) ^ (-3 : ℤ) := by
    have h1 : (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ)) ≤
        (16 * (n : ℝ)) * (6 * (n : ℝ) ^ (-8 : ℤ)) :=
      mul_le_mul_of_nonneg_right (hL_le.trans (by linarith)) (by positivity)
    have hpow : (n : ℝ) * (n : ℝ) ^ (-8 : ℤ) = (n : ℝ) ^ (-7 : ℤ) := by
      conv_lhs => arg 1; rw [← zpow_one (n : ℝ)]
      rw [← zpow_add₀ hn_pos.ne']; norm_num
    have h73 : (n : ℝ) ^ (-7 : ℤ) ≤ (n : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by decide)
    calc (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ))
        ≤ 96 * ((n : ℝ) * (n : ℝ) ^ (-8 : ℤ)) := by linarith
      _ = 96 * (n : ℝ) ^ (-7 : ℤ) := by rw [hpow]
      _ ≤ 100 * (n : ℝ) ^ (-3 : ℤ) := by nlinarith [zpow_nonneg hn_pos.le (-3 : ℤ)]
  have hcoupl :=
    card_image_mem_div_le_uniformSampleMeasure_real hn₁ hn₂ hLs_le_m hm Rec hRec_mono
  exact (by linarith :
    1 - 100 * (n : ℝ) ^ (-3 : ℤ) ≤ 1 - (L : ℝ) * (6 * (n : ℝ) ^ (-8 : ℤ))).trans
    (hgood_frac.trans hcoupl)

end GolfingSchemeProof

end PaperLib.MatrixCompletion
