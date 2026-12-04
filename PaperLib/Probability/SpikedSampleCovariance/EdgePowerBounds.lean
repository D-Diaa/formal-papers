module

public import PaperLib.Probability.SpikedSampleCovariance.EdgeMomentBounds
public import PaperLib.Probability.SpikedSampleCovariance.EdgeBiasBounds

/-!
# Stage 2 Pointwise Power-Counting Bounds

This module assembles the non-asymptotic bounds of `EdgeMomentBounds` and `EdgeBiasBounds` along
the spectral-edge strip `v ≥ n ^ (-1 / 12)`:

1. `ProbabilityTheory.stage2_pointwise_moment32_le`: proves the 32nd central moment bound
   `∫ ‖m_n(z) - E[m_n(z)]‖ ^ 32 ∂P ≤ stage2Mom32Const ... * n ^ (-32)`.
2. `ProbabilityTheory.stage2_pointwise_residual_le`: proves the Stage-2 Silverstein residual bound
   `‖Δ_S2‖ ≤ stage2ResConst ... * n⁻¹`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Elementary `rpow` and Stage-2 power-counting helpers -/

/-- Constant prefactor for the Stage-2 single-column bad-event probability `p_bad_u`. -/
private def stage2PbuConst (M4 U gap_β C_F1 : ℝ) : ℝ :=
  ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
    ((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1))) / (gap_β / 2) ^ 128

private theorem stage2PbuConst_nonneg {M4 U gap_β C_F1 : ℝ}
    (hgap : 0 < gap_β) (hCF1 : 0 ≤ C_F1) :
    0 ≤ stage2PbuConst M4 U gap_β C_F1 := by
  have hq6 := (quadMomentConst_pos 6).le
  dsimp only [stage2PbuConst]; positivity

/-- Elementary bound `B_ent² * (U / (n * v)) ≤ (16 * U) * n ^ (-11 / 30)` at
`B_ent = 4 * n ^ (11 / 40)` and `n ^ (-1 / 12) ≤ v`. -/
private theorem stage2_bent_sq_mul_u_div_nv_le {n : ℕ} {U vim : ℝ} (hn_pos : (0 : ℝ) < n)
    (hU : 0 ≤ U) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ vim) :
    (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 * (U / ((n : ℝ) * vim)) ≤
      (16 * U) * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
  have h1 : vim⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
    calc vim⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
      _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have h2 : (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h3 : U / ((n : ℝ) * vim) ≤ U * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
    rw [div_eq_mul_inv, mul_inv]
    calc U * ((n : ℝ)⁻¹ * vim⁻¹)
        ≤ U * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hU
      _ = U * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
          congr 1
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          congr 1; norm_num
  calc (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 * (U / ((n : ℝ) * vim))
      = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * (U / ((n : ℝ) * vim)) := by rw [h2]
    _ ≤ 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * (U * (n : ℝ) ^ (-(11 : ℝ) / 12)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (16 * U) * ((n : ℝ) ^ ((11 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 12)) := by ring
    _ = (16 * U) * (n : ℝ) ^ (-(11 : ℝ) / 30) := by
        rw [← Real.rpow_add hn_pos]; congr 2; norm_num

/-- Elementary bound `B_ent² * (U / (n * v²)) ≤ (16 * U) * n ^ (-17 / 60)` at
`B_ent = 4 * n ^ (11 / 40)` and `n ^ (-1 / 12) ≤ v`. -/
private theorem stage2_bent_sq_mul_u_div_nv2_le {n : ℕ} {U vim : ℝ} (hn_pos : (0 : ℝ) < n)
    (hU : 0 ≤ U) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ vim) :
    (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 * (U / ((n : ℝ) * vim ^ 2)) ≤
      (16 * U) * (n : ℝ) ^ (-(17 : ℝ) / 60) := by
  have h1 : (vim ^ 2)⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hv2 : (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ vim ^ 2 := by
      have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 12)) 2, ← Real.rpow_mul hn_pos.le] at h
      exact (by congr 1; norm_num : (n : ℝ) ^ (-(1 : ℝ) / 6) =
        (n : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ))).trans_le h
    calc (vim ^ 2)⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 6))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv2
      _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have h2 : (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h3 : U / ((n : ℝ) * vim ^ 2) ≤ U * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
    rw [div_eq_mul_inv, mul_inv]
    calc U * ((n : ℝ)⁻¹ * (vim ^ 2)⁻¹)
        ≤ U * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hU
      _ = U * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
          congr 1
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          congr 1; norm_num
  calc (4 * (n : ℝ) ^ ((11 : ℝ) / 40)) ^ 2 * (U / ((n : ℝ) * vim ^ 2))
      = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * (U / ((n : ℝ) * vim ^ 2)) := by rw [h2]
    _ ≤ 16 * (n : ℝ) ^ ((11 : ℝ) / 20) * (U * (n : ℝ) ^ (-(5 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (16 * U) * ((n : ℝ) ^ ((11 : ℝ) / 20) * (n : ℝ) ^ (-(5 : ℝ) / 6)) := by ring
    _ = (16 * U) * (n : ℝ) ^ (-(17 : ℝ) / 60) := by
        rw [← Real.rpow_add hn_pos]; congr 2; norm_num

/-- Power bound for the Stage-2 single-column bad-event probability `p_bad_u ≤ C_pbu * n^(-47)`. -/
private theorem stage2_pointwise_pbad_u_le {n : ℕ} {M4 U F1_bd vim gap_β C_F1 : ℝ}
    (hn1 : (1 : ℝ) ≤ n) (hU : 0 ≤ U) (hF1_nn : 0 ≤ F1_bd)
    (hCF1 : 0 ≤ C_F1) (hF1_le : F1_bd ≤ C_F1 * (n : ℝ)) (hvim : 0 < vim)
    (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ vim) (hgap : 0 < gap_β) :
    let B_ent := 4 * (n : ℝ) ^ ((11 : ℝ) / 40)
    let q := 2 ^ (6 + 1)
    let q1_mom6 := (2 : ℝ) ^ (2 ^ 6) * quadMomentConst 6 * M4 ^ (2 ^ 6) *
      ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
        B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) *
          (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
    q1_mom6 / (gap_β / 2) ^ 128 ≤ stage2PbuConst M4 U gap_β C_F1 * (n : ℝ) ^ (-(47 : ℝ)) := by
  intro B_ent q q1_mom6
  have hn_pos : (0 : ℝ) < n := by linarith
  have hF1_div : U ^ 2 * F1_bd / (n : ℝ) ^ 2 ≤ (U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    calc U ^ 2 * F1_bd / (n : ℝ) ^ 2
        ≤ U ^ 2 * (C_F1 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have ht1 : (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) ≤
      (U ^ 2 * C_F1) ^ 64 * (n : ℝ) ^ (-(47 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hF1_div 64
    rw [mul_pow (U ^ 2 * C_F1), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 64,
      ← Real.rpow_mul hn_pos.le] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      (by positivity)
  have hbu := stage2_bent_sq_mul_u_div_nv_le hn_pos hU hv_lb
  have ht2 : B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) *
        (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ≤
      (16 * U) ^ 126 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) := by
    have hpow_eq : B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) =
        (B_ent ^ 2 * (U / ((n : ℝ) * vim))) ^ 126 := by
      have h2q : 2 * q - 4 = 2 * 126 := by norm_num [q]
      have hq2 : q - 2 = 126 := by norm_num [q]
      rw [h2q, hq2, pow_mul, ← mul_pow]
    rw [hpow_eq]
    have h1 : (B_ent ^ 2 * (U / ((n : ℝ) * vim))) ^ 126 ≤
        (16 * U) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5) := by
      have h := pow_le_pow_left₀ (by positivity) hbu 126
      rw [mul_pow (16 * U), ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 30)) 126,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans_eq (by congr 2; norm_num)
    calc (B_ent ^ 2 * (U / ((n : ℝ) * vim))) ^ 126 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)
        ≤ ((16 * U) ^ 126 * (n : ℝ) ^ (-(231 : ℝ) / 5)) *
            ((U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul h1 hF1_div (by positivity) (by positivity)
      _ = (16 * U) ^ 126 * (U ^ 2 * C_F1) *
            ((n : ℝ) ^ (-(231 : ℝ) / 5) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
      _ = (16 * U) ^ 126 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(236 : ℝ) / 5) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (16 * U) ^ 126 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(47 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (by positivity)
  have hsum : (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
        B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ≤
      ((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1)) * (n : ℝ) ^ (-(47 : ℝ)) :=
    (add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm
  have hq6_nn := (quadMomentConst_pos 6).le
  have hcoef_nn : 0 ≤ (2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 := by positivity
  have hq1_le : q1_mom6 ≤ (2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
      ((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1)) * (n : ℝ) ^ (-(47 : ℝ)) := by
    dsimp only [q1_mom6]
    have h64 : (2 ^ 6 : ℕ) = 64 := by norm_num
    rw [h64] at hsum ⊢
    calc (2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ 64 +
              B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * vim)) ^ (q - 2) *
                (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
        ≤ (2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            (((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1)) *
              (n : ℝ) ^ (-(47 : ℝ))) := mul_le_mul_of_nonneg_left hsum hcoef_nn
      _ = (2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            ((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1)) *
            (n : ℝ) ^ (-(47 : ℝ)) :=
          (mul_assoc ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64) _ _).symm
  calc q1_mom6 / (gap_β / 2) ^ 128
      ≤ ((2 : ℝ) ^ 64 * quadMomentConst 6 * M4 ^ 64 *
            ((U ^ 2 * C_F1) ^ 64 + (16 * U) ^ 126 * (U ^ 2 * C_F1)) *
            (n : ℝ) ^ (-(47 : ℝ))) / (gap_β / 2) ^ 128 := by gcongr
    _ = stage2PbuConst M4 U gap_β C_F1 * (n : ℝ) ^ (-(47 : ℝ)) := by
        dsimp only [stage2PbuConst]; rw [mul_div_right_comm]

/-- Explicit `n`-independent constant for the Stage-2 32nd central moment bound `C_32 * n^(-32)`. -/
def stage2Mom32Const (M4 U gap_β C_F1 C_F2 C_pby : ℝ) : ℝ :=
  let C_Du := 1 + U * C_F1 / gap_β
  let C_pbu := stage2PbuConst M4 U gap_β C_F1
  let C_q10 := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)
  let C_q20 := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F2)
  let C_q14 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F1) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F1))
  let C_q24 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F2) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F2))
  let C_Mg2 := 2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10) +
    C_Du ^ 2 * C_pbu
  let C_Mg32 := (2 : ℝ) ^ 31 *
    ((2 / gap_β) ^ 32 * C_q24 + (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14) + C_Du ^ 32 * C_pbu
  (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
    (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) + 1

theorem stage2Mom32Const_pos {M4 U gap_β C_F1 C_F2 C_pby : ℝ} (hM4 : 0 ≤ M4) (hU : 0 ≤ U)
    (hgap : 0 < gap_β) (hCF1 : 0 ≤ C_F1) (hCF2 : 0 ≤ C_F2) (hCpby : 0 ≤ C_pby) :
    0 < stage2Mom32Const M4 U gap_β C_F1 C_F2 C_pby := by
  have hb16 := (burkholderEvenConst_pos 16).le
  have hq0 := (quadMomentConst_pos 0).le
  have hq4 := (quadMomentConst_pos 4).le
  set C_Du := 1 + U * C_F1 / gap_β
  set C_pbu := stage2PbuConst M4 U gap_β C_F1
  set C_q10 := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)
  set C_q20 := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F2)
  set C_q14 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F1) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F1))
  set C_q24 := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F2) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F2))
  set C_Mg2 := 2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10) +
    C_Du ^ 2 * C_pbu
  set C_Mg32 := (2 : ℝ) ^ 31 *
    ((2 / gap_β) ^ 32 * C_q24 + (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14) + C_Du ^ 32 * C_pbu
  have hCDu : 0 ≤ C_Du := by positivity
  have hpbu : 0 ≤ C_pbu := stage2PbuConst_nonneg hgap hCF1
  have hq10 : 0 ≤ C_q10 := by positivity
  have hq20 : 0 ≤ C_q20 := by positivity
  have hq14 : 0 ≤ C_q14 := by positivity
  have hq24 : 0 ≤ C_q24 := by positivity
  have hMg2 : 0 ≤ C_Mg2 := by positivity
  have hMg32 : 0 ≤ C_Mg32 := by positivity
  have hmain : 0 ≤ (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
      (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) := by positivity
  exact add_pos_of_nonneg_of_pos hmain one_pos

/-- Pointwise Stage-2 32nd central moment bound `∫ ‖m - E[m]‖^32 ≤ C_32 * n^(-32)`. -/
theorem stage2_pointwise_moment32_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 40)) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ z.im)
    {U a₁ δ_gap N₁ p₁ gap_β C_F1 C_F2 C_pby : ℝ}
    (hB_U : ‖B‖ ≤ U) (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β)
    (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby)
    (hF1_le : (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2 ≤ C_F1 * (n : ℝ))
    (hF2_le : (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4 ≤ C_F2 * (n : ℝ))
    (hpby_le : p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) ≤
      C_pby * (n : ℝ) ^ (-(50 : ℝ)))
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 32 ∂P ≤
      stage2Mom32Const M4 U gap_β C_F1 C_F2 C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
  intro m
  have hn_posN : 0 < n := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_posN
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  set B_ent : ℝ := 4 * (n : ℝ) ^ ((11 : ℝ) / 40)
  have hB1 : 1 ≤ B_ent := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 40) := Real.one_le_rpow hn1 (by norm_num)
    dsimp only [B_ent]; linarith only [h1]
  set F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
  set F2_bd : ℝ := (p : ℝ) / δ_gap ^ 4 + N₁ / z.im ^ 4
  set T2_bd : ℝ := U * (F1_bd / (n : ℝ))
  set D_univ : ℝ := ((n : ℝ) * z.im)⁻¹ + T2_bd / ((n : ℝ) * gap_β)
  set q1_mom : ℕ → ℝ := fun k_q ↦
    let q := 2 ^ (k_q + 1)
    (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
      ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
        B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
          (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
  set q2_mom : ℕ → ℝ := fun k_q ↦
    let q := 2 ^ (k_q + 1)
    (2 : ℝ) ^ (2 ^ k_q) * quadMomentConst k_q * M4 ^ (2 ^ k_q) *
      ((U ^ 2 * F2_bd / (n : ℝ) ^ 2) ^ (2 ^ k_q) +
        B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im ^ 2)) ^ (q - 2) *
          (U ^ 2 * F2_bd / (n : ℝ) ^ 2))
  set p_bad_u : ℝ := q1_mom 6 / (gap_β / 2) ^ 128
  set M_good2 : ℝ :=
    2 * ((2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 +
        (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0) +
      D_univ ^ 2 * p_bad_u
  set M_good32 : ℝ :=
    (2 : ℝ) ^ 31 * ((2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 +
        (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4) +
      D_univ ^ 32 * p_bad_u
  set p_bad_y : ℝ :=
    p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))
  -- Power bounds for every piece
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hF2_nn : 0 ≤ F2_bd := by positivity
  have hT2_le : T2_bd ≤ U * C_F1 := by
    dsimp only [T2_bd]
    calc U * (F1_bd / (n : ℝ)) ≤ U * (C_F1 * (n : ℝ) / (n : ℝ)) := by gcongr
      _ = U * C_F1 := by field_simp [hn_pos.ne']
  have hF1_div : U ^ 2 * F1_bd / (n : ℝ) ^ 2 ≤ (U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    calc U ^ 2 * F1_bd / (n : ℝ) ^ 2 ≤ U ^ 2 * (C_F1 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  have hF2_div : U ^ 2 * F2_bd / (n : ℝ) ^ 2 ≤ (U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    calc U ^ 2 * F2_bd / (n : ℝ) ^ 2 ≤ U ^ 2 * (C_F2 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = (U ^ 2 * C_F2) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
  set C_Du : ℝ := 1 + U * C_F1 / gap_β
  have hDu_le : D_univ ≤ C_Du * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
    have h1 : ((n : ℝ) * z.im)⁻¹ ≤ (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      have hinv : z.im⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
        calc z.im⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
          _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
      rw [mul_inv]
      calc (n : ℝ)⁻¹ * z.im⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    have h2 : T2_bd / ((n : ℝ) * gap_β) ≤ (U * C_F1 / gap_β) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      calc T2_bd / ((n : ℝ) * gap_β)
          ≤ (U * C_F1) / ((n : ℝ) * gap_β) := by gcongr
        _ = (U * C_F1 / gap_β) * (n : ℝ) ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hn_pos.ne', hgap.ne']
        _ ≤ (U * C_F1 / gap_β) * (n : ℝ) ^ (-(11 : ℝ) / 12) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (by positivity)
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C_Du]; rw [add_mul, one_mul])
  set C_pbu : ℝ := stage2PbuConst M4 U gap_β C_F1
  have hCpbu_nn : 0 ≤ C_pbu := stage2PbuConst_nonneg hgap hCF1
  have hpbu_le : p_bad_u ≤ C_pbu * (n : ℝ) ^ (-(47 : ℝ)) :=
    stage2_pointwise_pbad_u_le hn1 hU_nn hF1_nn hCF1 hF1_le hz hv_lb hgap
  set C_q10 : ℝ := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)
  set C_q20 : ℝ := 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F2)
  have hq0_nn := (quadMomentConst_pos 0).le
  have hq4_nn := (quadMomentConst_pos 4).le
  have hq10_le : q1_mom 0 ≤ C_q10 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have heq : q1_mom 0 = 4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) := by
      dsimp only [q1_mom]; norm_num; ring
    rw [heq]; dsimp only [C_q10]
    calc 4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)
        ≤ 4 * quadMomentConst 0 * M4 * ((U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hF1_div (by positivity)
      _ = 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) :=
          (mul_assoc (4 * quadMomentConst 0 * M4) _ _).symm
  have hq20_le : q2_mom 0 ≤ C_q20 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have heq : q2_mom 0 = 4 * quadMomentConst 0 * M4 * (U ^ 2 * F2_bd / (n : ℝ) ^ 2) := by
      dsimp only [q2_mom]; norm_num; ring
    rw [heq]; dsimp only [C_q20]
    calc 4 * quadMomentConst 0 * M4 * (U ^ 2 * F2_bd / (n : ℝ) ^ 2)
        ≤ 4 * quadMomentConst 0 * M4 * ((U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hF2_div (by positivity)
      _ = 4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) :=
          (mul_assoc (4 * quadMomentConst 0 * M4) _ _).symm
  set C_q14 : ℝ := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F1) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F1))
  set C_q24 : ℝ := (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
    ((U ^ 2 * C_F2) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F2))
  have hq14_le : q1_mom 4 ≤ C_q14 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hbu := stage2_bent_sq_mul_u_div_nv_le hn_pos hU_nn hv_lb
    have ht1 : (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ 16 ≤ (U ^ 2 * C_F1) ^ 16 * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h := pow_le_pow_left₀ (by positivity) hF1_div 16
      rw [mul_pow (U ^ 2 * C_F1), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 16,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have ht2 : B_ent ^ 60 * (U / ((n : ℝ) * z.im)) ^ 30 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ≤
        (16 * U) ^ 30 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h1 : B_ent ^ 60 * (U / ((n : ℝ) * z.im)) ^ 30 ≤ (16 * U) ^ 30 := by
        rw [show (60 : ℕ) = 2 * 30 by norm_num, pow_mul, ← mul_pow]
        have h := pow_le_pow_left₀ (by positivity) hbu 30
        rw [mul_pow (16 * U), ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 30)) 30,
          ← Real.rpow_mul hn_pos.le] at h
        refine h.trans ?_
        have hr1 : (n : ℝ) ^ (-(11 : ℝ) / 30 * (30 : ℕ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show -(11 : ℝ) / 30 * (30 : ℕ) ≤ 0 by
            norm_num)
        simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ (16 * U) ^ 30)
      calc B_ent ^ 60 * (U / ((n : ℝ) * z.im)) ^ 30 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)
          ≤ (16 * U) ^ 30 * ((U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul h1 hF1_div (by positivity) (by positivity)
        _ = (16 * U) ^ 30 * (U ^ 2 * C_F1) * (n : ℝ) ^ (-(1 : ℝ)) :=
            (mul_assoc ((16 * U) ^ 30) _ _).symm
    dsimp only [q1_mom, C_q14]
    have hnorm : (2 ^ 4 : ℕ) = 16 ∧ 2 * 2 ^ (4 + 1) - 4 = 60 ∧ 2 ^ (4 + 1) - 2 = 30 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2]
    calc (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ 16 +
              B_ent ^ 60 * (U / ((n : ℝ) * z.im)) ^ 30 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
        ≤ (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            (((U ^ 2 * C_F1) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F1)) * (n : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm)
            (by positivity)
      _ = (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            ((U ^ 2 * C_F1) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F1)) * (n : ℝ) ^ (-(1 : ℝ)) :=
          (mul_assoc ((2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16) _ _).symm
  have hq24_le : q2_mom 4 ≤ C_q24 * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hbu := stage2_bent_sq_mul_u_div_nv2_le hn_pos hU_nn hv_lb
    have ht1 : (U ^ 2 * F2_bd / (n : ℝ) ^ 2) ^ 16 ≤ (U ^ 2 * C_F2) ^ 16 * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h := pow_le_pow_left₀ (by positivity) hF2_div 16
      rw [mul_pow (U ^ 2 * C_F2), ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ))) 16,
        ← Real.rpow_mul hn_pos.le] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
    have ht2 : B_ent ^ 60 * (U / ((n : ℝ) * z.im ^ 2)) ^ 30 * (U ^ 2 * F2_bd / (n : ℝ) ^ 2) ≤
        (16 * U) ^ 30 * (U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h1 : B_ent ^ 60 * (U / ((n : ℝ) * z.im ^ 2)) ^ 30 ≤ (16 * U) ^ 30 := by
        rw [show (60 : ℕ) = 2 * 30 by norm_num, pow_mul, ← mul_pow]
        have h := pow_le_pow_left₀ (by positivity) hbu 30
        rw [mul_pow (16 * U), ← Real.rpow_natCast ((n : ℝ) ^ (-(17 : ℝ) / 60)) 30,
          ← Real.rpow_mul hn_pos.le] at h
        refine h.trans ?_
        have hr1 : (n : ℝ) ^ (-(17 : ℝ) / 60 * (30 : ℕ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show -(17 : ℝ) / 60 * (30 : ℕ) ≤ 0 by
            norm_num)
        simpa using mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ (16 * U) ^ 30)
      calc B_ent ^ 60 * (U / ((n : ℝ) * z.im ^ 2)) ^ 30 * (U ^ 2 * F2_bd / (n : ℝ) ^ 2)
          ≤ (16 * U) ^ 30 * ((U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul h1 hF2_div (by positivity) (by positivity)
        _ = (16 * U) ^ 30 * (U ^ 2 * C_F2) * (n : ℝ) ^ (-(1 : ℝ)) :=
            (mul_assoc ((16 * U) ^ 30) _ _).symm
    dsimp only [q2_mom, C_q24]
    have hnorm : (2 ^ 4 : ℕ) = 16 ∧ 2 * 2 ^ (4 + 1) - 4 = 60 ∧ 2 ^ (4 + 1) - 2 = 30 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2]
    calc (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            ((U ^ 2 * F2_bd / (n : ℝ) ^ 2) ^ 16 +
              B_ent ^ 60 * (U / ((n : ℝ) * z.im ^ 2)) ^ 30 * (U ^ 2 * F2_bd / (n : ℝ) ^ 2))
        ≤ (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            (((U ^ 2 * C_F2) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F2)) * (n : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm)
            (by positivity)
      _ = (2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16 *
            ((U ^ 2 * C_F2) ^ 16 + (16 * U) ^ 30 * (U ^ 2 * C_F2)) * (n : ℝ) ^ (-(1 : ℝ)) :=
          (mul_assoc ((2 : ℝ) ^ 16 * quadMomentConst 4 * M4 ^ 16) _ _).symm
  have hT2_nn : 0 ≤ T2_bd := by dsimp only [T2_bd]; positivity
  have hDu_nn : 0 ≤ D_univ := by dsimp only [D_univ]; positivity
  have hCDu_nn : 0 ≤ C_Du := by dsimp only [C_Du]; positivity
  have hq1_nn (k_q : ℕ) : 0 ≤ q1_mom k_q := by
    have := (quadMomentConst_pos k_q).le; dsimp only [q1_mom]; positivity
  have hq2_nn (k_q : ℕ) : 0 ≤ q2_mom k_q := by
    have := (quadMomentConst_pos k_q).le; dsimp only [q2_mom]; positivity
  have hpbu_nn : 0 ≤ p_bad_u := div_nonneg (hq1_nn 6) (by positivity)
  have hpby_nn : 0 ≤ p_bad_y := by dsimp only [p_bad_y]; positivity
  have hMg2_nn : 0 ≤ M_good2 := by
    dsimp only [M_good2]
    have := hq1_nn 0; have := hq2_nn 0; positivity
  set C_Mg2 : ℝ := 2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10) +
    C_Du ^ 2 * C_pbu
  have hMg2_le : M_good2 ≤ C_Mg2 * (n : ℝ) ^ (-(3 : ℝ)) := by
    have h1 : (2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 ≤
        (2 / gap_β) ^ 2 * C_q20 * (n : ℝ) ^ (-(3 : ℝ)) := by
      have hfac : (2 / ((n : ℝ) * gap_β)) ^ 2 = (2 / gap_β) ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
        rw [show 2 / ((n : ℝ) * gap_β) = (2 / gap_β) * (n : ℝ)⁻¹ by
            field_simp [hn_pos.ne', hgap.ne'],
          mul_pow, inv_pow, ← Real.rpow_two (n : ℝ), ← Real.rpow_neg hn_pos.le]
      calc (2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0
          ≤ (2 / ((n : ℝ) * gap_β)) ^ 2 * (C_q20 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq20_le (by positivity)
        _ = (2 / gap_β) ^ 2 * C_q20 * ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [hfac, mul_mul_mul_comm]
        _ = (2 / gap_β) ^ 2 * C_q20 * (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0 ≤
        (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10 * (n : ℝ) ^ (-(3 : ℝ)) := by
      have hcoef : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 ≤
          (2 * U * C_F1 / gap_β ^ 2) ^ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
        have ha : 2 * T2_bd / ((n : ℝ) * gap_β ^ 2) ≤
            (2 * U * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
          calc 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
              ≤ 2 * (U * C_F1) / ((n : ℝ) * gap_β ^ 2) := by gcongr
            _ = (2 * U * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
                field_simp [hn_pos.ne', hgap.ne']
        have hb := pow_le_pow_left₀ (by positivity) ha 2
        rw [mul_pow (2 * U * C_F1 / gap_β ^ 2), inv_pow, ← Real.rpow_two (n : ℝ),
          ← Real.rpow_neg hn_pos.le] at hb
        exact hb
      calc (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0
          ≤ ((2 * U * C_F1 / gap_β ^ 2) ^ 2 * (n : ℝ) ^ (-(2 : ℝ))) *
              (C_q10 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul hcoef hq10_le (hq1_nn 0) (by positivity)
        _ = (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10 *
              ((n : ℝ) ^ (-(2 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10 * (n : ℝ) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h3 : D_univ ^ 2 * p_bad_u ≤ C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(3 : ℝ)) := by
      have hd2 : D_univ ^ 2 ≤ C_Du ^ 2 * (n : ℝ) ^ (-(11 : ℝ) / 6) := by
        have h := pow_le_pow_left₀ hDu_nn hDu_le 2
        rw [mul_pow C_Du, ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 12)) 2,
          ← Real.rpow_mul hn_pos.le] at h
        exact h.trans_eq (by congr 2; norm_num)
      calc D_univ ^ 2 * p_bad_u
          ≤ (C_Du ^ 2 * (n : ℝ) ^ (-(11 : ℝ) / 6)) * (C_pbu * (n : ℝ) ^ (-(47 : ℝ))) :=
            mul_le_mul hd2 hpbu_le hpbu_nn (by positivity)
        _ = C_Du ^ 2 * C_pbu * ((n : ℝ) ^ (-(11 : ℝ) / 6) * (n : ℝ) ^ (-(47 : ℝ))) := by
            rw [mul_mul_mul_comm]
        _ = C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(293 : ℝ) / 6) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ C_Du ^ 2 * C_pbu * (n : ℝ) ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (mul_nonneg (pow_nonneg hCDu_nn 2) hCpbu_nn)
    have h12 : 2 * ((2 / ((n : ℝ) * gap_β)) ^ 2 * q2_mom 0 +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 2 * q1_mom 0) ≤
        2 * ((2 / gap_β) ^ 2 * C_q20 + (2 * U * C_F1 / gap_β ^ 2) ^ 2 * C_q10) *
          (n : ℝ) ^ (-(3 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)
        (by norm_num : (0 : ℝ) ≤ 2)
      exact h.trans_eq (mul_assoc (2 : ℝ) _ _).symm
    exact (add_le_add h12 h3).trans_eq (add_mul _ _ _).symm
  set C_Mg32 : ℝ := (2 : ℝ) ^ 31 *
    ((2 / gap_β) ^ 32 * C_q24 + (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14) + C_Du ^ 32 * C_pbu
  have hDu32_le : D_univ ^ 32 ≤ C_Du ^ 32 := by
    have h := pow_le_pow_left₀ hDu_nn hDu_le 32
    rw [mul_pow C_Du, ← Real.rpow_natCast ((n : ℝ) ^ (-(11 : ℝ) / 12)) 32,
      ← Real.rpow_mul hn_pos.le] at h
    refine h.trans ?_
    have hr1 : (n : ℝ) ^ (-(11 : ℝ) / 12 * (32 : ℕ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1
        (show -(11 : ℝ) / 12 * (32 : ℕ) ≤ 0 by norm_num)
    simpa using mul_le_mul_of_nonneg_left hr1 (pow_nonneg hCDu_nn 32)
  have hMg32_le : M_good32 ≤ C_Mg32 * (n : ℝ) ^ (-(33 : ℝ)) := by
    have h1 : (2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 ≤
        (2 / gap_β) ^ 32 * C_q24 * (n : ℝ) ^ (-(33 : ℝ)) := by
      have hfac : (2 / ((n : ℝ) * gap_β)) ^ 32 = (2 / gap_β) ^ 32 * (n : ℝ) ^ (-(32 : ℝ)) := by
        rw [show 2 / ((n : ℝ) * gap_β) = (2 / gap_β) * (n : ℝ)⁻¹ by
            field_simp [hn_pos.ne', hgap.ne'],
          mul_pow, inv_pow, ← Real.rpow_natCast (n : ℝ) 32, ← Real.rpow_neg hn_pos.le,
          Nat.cast_ofNat]
      calc (2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4
          ≤ (2 / ((n : ℝ) * gap_β)) ^ 32 * (C_q24 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left hq24_le (by positivity)
        _ = (2 / gap_β) ^ 32 * C_q24 * ((n : ℝ) ^ (-(32 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by
            rw [hfac, mul_mul_mul_comm]
        _ = (2 / gap_β) ^ 32 * C_q24 * (n : ℝ) ^ (-(33 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4 ≤
        (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14 * (n : ℝ) ^ (-(33 : ℝ)) := by
      have ha : 2 * T2_bd / ((n : ℝ) * gap_β ^ 2) ≤
          (2 * U * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
        calc 2 * T2_bd / ((n : ℝ) * gap_β ^ 2)
            ≤ 2 * (U * C_F1) / ((n : ℝ) * gap_β ^ 2) := by gcongr
          _ = (2 * U * C_F1 / gap_β ^ 2) * (n : ℝ)⁻¹ := by
              field_simp [hn_pos.ne', hgap.ne']
      have hcoef : (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 ≤
          (2 * U * C_F1 / gap_β ^ 2) ^ 32 * (n : ℝ) ^ (-(32 : ℝ)) := by
        have hb := pow_le_pow_left₀ (by positivity) ha 32
        rw [mul_pow (2 * U * C_F1 / gap_β ^ 2), inv_pow, ← Real.rpow_natCast (n : ℝ) 32,
          ← Real.rpow_neg hn_pos.le] at hb
        exact hb
      calc (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4
          ≤ ((2 * U * C_F1 / gap_β ^ 2) ^ 32 * (n : ℝ) ^ (-(32 : ℝ))) *
              (C_q14 * (n : ℝ) ^ (-(1 : ℝ))) :=
            mul_le_mul hcoef hq14_le (hq1_nn 4) (by positivity)
        _ = (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14 *
              ((n : ℝ) ^ (-(32 : ℝ)) * (n : ℝ) ^ (-(1 : ℝ))) := by rw [mul_mul_mul_comm]
        _ = (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14 * (n : ℝ) ^ (-(33 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h3 : D_univ ^ 32 * p_bad_u ≤ C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(33 : ℝ)) := by
      calc D_univ ^ 32 * p_bad_u
          ≤ C_Du ^ 32 * (C_pbu * (n : ℝ) ^ (-(47 : ℝ))) :=
            mul_le_mul hDu32_le hpbu_le hpbu_nn (pow_nonneg hCDu_nn 32)
        _ = C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(47 : ℝ)) := (mul_assoc (C_Du ^ 32) _ _).symm
        _ ≤ C_Du ^ 32 * C_pbu * (n : ℝ) ^ (-(33 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
              (mul_nonneg (pow_nonneg hCDu_nn 32) hCpbu_nn)
    have h12 : (2 : ℝ) ^ 31 * ((2 / ((n : ℝ) * gap_β)) ^ 32 * q2_mom 4 +
          (2 * T2_bd / ((n : ℝ) * gap_β ^ 2)) ^ 32 * q1_mom 4) ≤
        (2 : ℝ) ^ 31 * ((2 / gap_β) ^ 32 * C_q24 + (2 * U * C_F1 / gap_β ^ 2) ^ 32 * C_q14) *
          (n : ℝ) ^ (-(33 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 31)
      exact h.trans_eq (mul_assoc ((2 : ℝ) ^ 31) _ _).symm
    exact (add_le_add h12 h3).trans_eq (add_mul _ _ _).symm
  have htermA : (n : ℝ) ^ 16 * M_good2 ^ 16 ≤ C_Mg2 ^ 16 * (n : ℝ) ^ (-(32 : ℝ)) := by
    have h1 := pow_le_pow_left₀ hMg2_nn hMg2_le 16
    rw [mul_pow C_Mg2, ← Real.rpow_natCast ((n : ℝ) ^ (-(3 : ℝ))) 16,
      ← Real.rpow_mul hn_pos.le] at h1
    have hpow16 : (n : ℝ) ^ (16 : ℕ) = (n : ℝ) ^ (16 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 16, Nat.cast_ofNat]
    calc (n : ℝ) ^ 16 * M_good2 ^ 16
        ≤ (n : ℝ) ^ 16 * (C_Mg2 ^ 16 * (n : ℝ) ^ (-(3 : ℝ) * (16 : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_Mg2 ^ 16 * ((n : ℝ) ^ (16 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) * (16 : ℕ))) := by
          rw [mul_left_comm, hpow16]
      _ = C_Mg2 ^ 16 * (n : ℝ) ^ (-(32 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have htermB : (n : ℝ) * M_good32 ≤ C_Mg32 * (n : ℝ) ^ (-(32 : ℝ)) := by
    calc (n : ℝ) * M_good32
        ≤ (n : ℝ) * (C_Mg32 * (n : ℝ) ^ (-(33 : ℝ))) :=
          mul_le_mul_of_nonneg_left hMg32_le hn_pos.le
      _ = C_Mg32 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(33 : ℝ))) := by
          rw [mul_left_comm, Real.rpow_one]
      _ = C_Mg32 * (n : ℝ) ^ (-(32 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have htermC : (n : ℝ) ^ 16 * (D_univ ^ 32 * p_bad_y) ≤
      C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
    have h1 : D_univ ^ 32 * p_bad_y ≤ C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(50 : ℝ)) := by
      calc D_univ ^ 32 * p_bad_y
          ≤ C_Du ^ 32 * (C_pby * (n : ℝ) ^ (-(50 : ℝ))) :=
            mul_le_mul hDu32_le hpby_le hpby_nn (pow_nonneg hCDu_nn 32)
        _ = C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(50 : ℝ)) := (mul_assoc (C_Du ^ 32) _ _).symm
    have hpow16 : (n : ℝ) ^ (16 : ℕ) = (n : ℝ) ^ (16 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 16, Nat.cast_ofNat]
    calc (n : ℝ) ^ 16 * (D_univ ^ 32 * p_bad_y)
        ≤ (n : ℝ) ^ 16 * (C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(50 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_Du ^ 32 * C_pby * ((n : ℝ) ^ (16 : ℝ) * (n : ℝ) ^ (-(50 : ℝ))) := by
          rw [mul_left_comm, hpow16]
      _ = C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(34 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (mul_nonneg (pow_nonneg hCDu_nn 32) hCpby)
  have htermD : (n : ℝ) * (D_univ ^ 32 * p_bad_y) ≤
      C_Du ^ 32 * C_pby * (n : ℝ) ^ (-(32 : ℝ)) := by
    have hn_le16 : (n : ℝ) ≤ (n : ℝ) ^ 16 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 16 := pow_le_pow_right₀ hn1 (by norm_num)
    exact (mul_le_mul_of_nonneg_right hn_le16 (mul_nonneg (pow_nonneg hDu_nn 32) hpby_nn)).trans
      htermC
  have hb16 := (burkholderEvenConst_pos 16).le
  have hsum : (n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p_bad_y) +
        (n : ℝ) * (M_good32 + D_univ ^ 32 * p_bad_y) ≤
      (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) * (n : ℝ) ^ (-(32 : ℝ)) := by
    rw [mul_add ((n : ℝ) ^ 16), mul_add (n : ℝ)]
    have hfac (a b c d r : ℝ) : (a * r + c * d * r) + (b * r + c * d * r) =
        (a + b + 2 * c * d) * r := by ring
    exact (add_le_add (add_le_add htermA htermC) (add_le_add htermB htermD)).trans_eq
      (hfac (C_Mg2 ^ 16) C_Mg32 (C_Du ^ 32) C_pby ((n : ℝ) ^ (-(32 : ℝ))))
  have hmain := mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ (2 : ℝ) ^ 48 * burkholderEvenConst 16)
  rw [← mul_assoc] at hmain
  have hconst_eq :
      (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
          (C_Mg2 ^ 16 + C_Mg32 + 2 * C_Du ^ 32 * C_pby) + 1 =
        stage2Mom32Const M4 U gap_β C_F1 C_F2 C_pby := rfl
  have hbase : ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 32 ∂P ≤
      (2 : ℝ) ^ 48 * burkholderEvenConst 16 *
        ((n : ℝ) ^ 16 * (M_good2 ^ 16 + D_univ ^ 32 * p_bad_y) +
          (n : ℝ) * (M_good32 + D_univ ^ 32 * p_bad_y)) :=
    stage2_fluc_moment32_le hB hZ hZ_bdd hB1 hM4 hz hB_U ha₁ hδ hre hN₁ hp₁_nn hgap
      hStage1 hmean_tD hstep_tD
  refine hbase.trans ?_
  rw [← hconst_eq, add_mul, one_mul]
  exact le_add_of_le_of_nonneg hmain (Real.rpow_pos_of_pos hn_pos _).le

/-- Explicit `n`-independent constant for the Stage-2 Silverstein residual bound `C_res2 * n⁻¹`. -/
def stage2ResConst (M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 : ℝ) : ℝ :=
  let C_pbu := stage2PbuConst M4 U gap_β C_F1
  let C_D1 := (Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0)
  let C_D2 := Z_max * U * M_R0
  Z_max *
    (((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) +
      (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) +
      (C_D1 + C_D2) * (C_pbu + C_pby) +
      Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2))

theorem stage2ResConst_nonneg {M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 : ℝ}
    (hM4 : 0 ≤ M4) (hU : 0 ≤ U) (hc : 0 ≤ c_hi) (hZ : 0 ≤ Z_max) (hgap : 0 < gap_β)
    (hMR0 : 0 ≤ M_R0) (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby) :
    0 ≤ stage2ResConst M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 := by
  have hq0 := (quadMomentConst_pos 0).le
  set C_pbu := stage2PbuConst M4 U gap_β C_F1
  set C_D1 := (Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0)
  set C_D2 := Z_max * U * M_R0
  have hpbu : 0 ≤ C_pbu := stage2PbuConst_nonneg hgap hCF1
  have hCD1 : 0 ≤ C_D1 := by positivity
  have hCD2 : 0 ≤ C_D2 := by positivity
  have hmain : 0 ≤ Z_max *
      (((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) +
        (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) +
        (C_D1 + C_D2) * (C_pbu + C_pby) +
        Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) := by
    positivity
  exact hmain

/-- Pointwise Stage-2 Silverstein residual bound `‖Δ_S2‖ ≤ C_res2 * n⁻¹`. -/
theorem stage2_pointwise_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] [Nonempty (Fin n)]
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) {M4 : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M4)
    (hZ_bdd : ∀ ω i j, |Z ω i j| ≤ 4 * (n : ℝ) ^ ((11 : ℝ) / 40)) (hM4 : 1 ≤ M4)
    {z : ℂ} (hz : 0 < z.im) (hv_lb : (n : ℝ) ^ (-(1 : ℝ) / 12) ≤ z.im)
    {U c_hi Z_max a₁ δ_gap N₁ p₁ gap_β M_R0 C_F1 C_pby C_V2 : ℝ}
    (hB_U : ‖B‖ ≤ U) (hc_hi : (p : ℝ) / (n : ℝ) ≤ c_hi) (hz_le : ‖z‖ ≤ Z_max)
    (ha₁ : 0 < a₁) (hδ : 0 < δ_gap) (hre : a₁ + δ_gap ≤ z.re)
    (hN₁ : 0 ≤ N₁) (hp₁_nn : 0 ≤ p₁) (hgap : 0 < gap_β) (hM_R0 : 0 ≤ M_R0)
    (hCF1 : 0 ≤ C_F1) (hCpby : 0 ≤ C_pby) (hCV2 : 0 ≤ C_V2)
    (hF1_le : (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2 ≤ C_F1 * (n : ℝ))
    (hpby_le : p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2)) ≤
      C_pby * (n : ℝ) ^ (-(50 : ℝ)))
    (hStage1 : P {ω | N₁ < (eigCountGt
        (Matrix.isHermitian_anisotropicSampleCovariance B (Z ω)) a₁ : ℝ)} ≤
      ENNReal.ofReal p₁)
    (hmean_tD : 2 * gap_β ≤
      ‖1 + ((n : ℂ)⁻¹) *
        ∫ ω, (gramRes (scaledSqrtMul B (Z ω)) z * B.map Complex.ofReal).trace ∂P‖)
    (hstep_tD : U / ((n : ℝ) * z.im) ≤ gap_β / 2)
    (hR0_norm : ‖silversteinApproxInv B z (∫ ω, resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z ∂P)‖ ≤ M_R0)
    (hm_L2 : ∫ ω, ‖resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z -
      ∫ ω', resolventTransform
        ((Matrix.companionSampleCovariance B (Z ω')).spectralMeasure
          (Matrix.isHermitian_companionSampleCovariance hB (Z ω')) : Measure ℝ) z ∂P‖ ^ 2 ∂P ≤
      C_V2 * (n : ℝ) ^ (-(2 : ℝ))) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform
      ((Matrix.companionSampleCovariance B (Z ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance hB (Z ω)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    ‖1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
          ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)‖ ≤
      stage2ResConst M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 * (n : ℝ)⁻¹ := by
  intro m mbar
  have hn_posN : 0 < n := Fin.pos_iff_nonempty.mpr ‹_›
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_posN
  have hU_nn : 0 ≤ U := (norm_nonneg B).trans hB_U
  have hc_nn : 0 ≤ c_hi := le_trans (by positivity) hc_hi
  have hZ_nn : 0 ≤ Z_max := (norm_nonneg z).trans hz_le
  set B_ent : ℝ := 4 * (n : ℝ) ^ ((11 : ℝ) / 40)
  have hB1 : 1 ≤ B_ent := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 40) := Real.one_le_rpow hn1 (by norm_num)
    dsimp only [B_ent]; linarith only [h1]
  set F1_bd : ℝ := (p : ℝ) / δ_gap ^ 2 + N₁ / z.im ^ 2
  set q1_mom6 : ℝ :=
    let q := 2 ^ (6 + 1)
    (2 : ℝ) ^ (2 ^ 6) * quadMomentConst 6 * M4 ^ (2 ^ 6) *
      ((U ^ 2 * F1_bd / (n : ℝ) ^ 2) ^ (2 ^ 6) +
        B_ent ^ (2 * q - 4) * (U / ((n : ℝ) * z.im)) ^ (q - 2) *
          (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
  set p_bad_u : ℝ := q1_mom6 / (gap_β / 2) ^ 128
  set p_bad_y : ℝ :=
    p₁ + 4 * Real.exp (-(n : ℝ) * z.im ^ 2 * (gap_β / 2) ^ 2 / (4 * (U + 1) ^ 2))
  set C_qR : ℝ := ((p : ℝ) * B_ent ^ 2 + (p : ℝ)) * (U * M_R0 / ((n : ℝ) * z.im))
  set D1_univ : ℝ := (‖z‖ / z.im + gap_β⁻¹) * C_qR
  set D2_univ : ℝ := (‖z‖ / z.im) * (U * M_R0 / ((n : ℝ) * z.im))
  have hF1_nn : 0 ≤ F1_bd := by positivity
  have hF1_div : U ^ 2 * F1_bd / (n : ℝ) ^ 2 ≤ (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by
    calc U ^ 2 * F1_bd / (n : ℝ) ^ 2 ≤ U ^ 2 * (C_F1 * (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
      _ = (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by
          rw [← mul_assoc, div_eq_mul_inv, sq (n : ℝ), mul_inv, mul_assoc (U ^ 2 * C_F1),
            mul_inv_cancel_left₀ hn_pos.ne']
  have hvinv : z.im⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
    calc z.im⁻¹ ≤ ((n : ℝ) ^ (-(1 : ℝ) / 12))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hv_lb
      _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  have hp_le : (p : ℝ) ≤ c_hi * (n : ℝ) := (div_le_iff₀ hn_pos).mp hc_hi
  have hCqR_le : C_qR ≤ (17 * c_hi * U * M_R0) * (n : ℝ) ^ (1 : ℝ) := by
    have hBsq : B_ent ^ 2 = 16 * (n : ℝ) ^ ((11 : ℝ) / 20) := by
      dsimp only [B_ent]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((11 : ℝ) / 40)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have h1 : (p : ℝ) * B_ent ^ 2 + (p : ℝ) ≤ 17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 20) := Real.one_le_rpow hn1 (by norm_num)
      calc (p : ℝ) * B_ent ^ 2 + (p : ℝ)
          = (p : ℝ) * (16 * (n : ℝ) ^ ((11 : ℝ) / 20) + 1) := by rw [hBsq]; ring
        _ ≤ (c_hi * (n : ℝ)) * (17 * (n : ℝ) ^ ((11 : ℝ) / 20)) := by
            refine mul_le_mul hp_le (by linarith only [hge1]) (by positivity) (by positivity)
        _ = 17 * c_hi * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((11 : ℝ) / 20)) := by
            rw [Real.rpow_one]; ring
        _ = 17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    have h2 : U * M_R0 / ((n : ℝ) * z.im) ≤ (U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      rw [div_eq_mul_inv, mul_inv]
      calc U * M_R0 * ((n : ℝ)⁻¹ * z.im⁻¹)
          ≤ U * M_R0 * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvinv (by positivity))
              (by positivity)
        _ = (U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            congr 1; rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc C_qR ≤ (17 * c_hi * (n : ℝ) ^ ((31 : ℝ) / 20)) *
            ((U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (17 * c_hi * U * M_R0) * ((n : ℝ) ^ ((31 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 12)) := by
          ring
      _ = (17 * c_hi * U * M_R0) * (n : ℝ) ^ ((19 : ℝ) / 30) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (17 * c_hi * U * M_R0) * (n : ℝ) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (by positivity)
  have hD1_le : D1_univ ≤ ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0)) * (n : ℝ) ^ (2 : ℝ) := by
    have h1 : ‖z‖ / z.im + gap_β⁻¹ ≤ (Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ) := by
      have hvinv1 : z.im⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) :=
        hvinv.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by simpa using hn1
      calc ‖z‖ / z.im + gap_β⁻¹ = ‖z‖ * z.im⁻¹ + gap_β⁻¹ * 1 := by rw [div_eq_mul_inv, mul_one]
        _ ≤ Z_max * (n : ℝ) ^ (1 : ℝ) + gap_β⁻¹ * (n : ℝ) ^ (1 : ℝ) :=
            add_le_add (mul_le_mul hz_le hvinv1 (by positivity) hZ_nn)
              (mul_le_mul_of_nonneg_left h1le (by positivity))
        _ = (Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ) := (add_mul _ _ _).symm
    calc D1_univ ≤ ((Z_max + gap_β⁻¹) * (n : ℝ) ^ (1 : ℝ)) *
            ((17 * c_hi * U * M_R0) * (n : ℝ) ^ (1 : ℝ)) :=
          mul_le_mul h1 hCqR_le (by positivity) (by positivity)
      _ = ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0)) *
            ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by rw [mul_mul_mul_comm]
      _ = ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0)) * (n : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have hD2_le : D2_univ ≤ (Z_max * U * M_R0) * (n : ℝ) ^ (2 : ℝ) := by
    have h1 : ‖z‖ / z.im ≤ Z_max * (n : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [div_eq_mul_inv]; exact mul_le_mul hz_le hvinv (by positivity) hZ_nn
    have h2 : U * M_R0 / ((n : ℝ) * z.im) ≤ (U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
      rw [div_eq_mul_inv, mul_inv]
      calc U * M_R0 * ((n : ℝ)⁻¹ * z.im⁻¹)
          ≤ U * M_R0 * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 12)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvinv (by positivity))
              (by positivity)
        _ = (U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
            congr 1; rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc D2_univ ≤ (Z_max * (n : ℝ) ^ ((1 : ℝ) / 12)) *
            ((U * M_R0) * (n : ℝ) ^ (-(11 : ℝ) / 12)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (Z_max * U * M_R0) * ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-(11 : ℝ) / 12)) := by ring
      _ = (Z_max * U * M_R0) * (n : ℝ) ^ (-(5 : ℝ) / 6) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (Z_max * U * M_R0) * (n : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (by positivity)
  set C_pbu : ℝ := stage2PbuConst M4 U gap_β C_F1
  have hCpbu_nn : 0 ≤ C_pbu := stage2PbuConst_nonneg hgap hCF1
  have hq1_6_nn : 0 ≤ q1_mom6 := by
    have := (quadMomentConst_pos 6).le; dsimp only [q1_mom6]; positivity
  have hpbu_nn : 0 ≤ p_bad_u := div_nonneg hq1_6_nn (by positivity)
  have hpby_nn : 0 ≤ p_bad_y := by dsimp only [p_bad_y]; positivity
  have hD1_nn : 0 ≤ D1_univ := by dsimp only [D1_univ, C_qR]; positivity
  have hD2_nn : 0 ≤ D2_univ := by dsimp only [D2_univ]; positivity
  have hpbu_le : p_bad_u ≤ C_pbu * (n : ℝ) ^ (-(47 : ℝ)) :=
    stage2_pointwise_pbad_u_le hn1 hU_nn hF1_nn hCF1 hF1_le hz hv_lb hgap
  have hp_sum : p_bad_u + p_bad_y ≤ (C_pbu + C_pby) * (n : ℝ) ^ (-(47 : ℝ)) := by
    have hpby47 : p_bad_y ≤ C_pby * (n : ℝ) ^ (-(47 : ℝ)) :=
      hpby_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hCpby)
    exact (add_le_add hpbu_le hpby47).trans_eq (add_mul _ _ _).symm
  have htail_le : D1_univ * (p_bad_u + p_bad_y) + D2_univ * (p_bad_u + p_bad_y) ≤
      (((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby)) *
        (n : ℝ)⁻¹ := by
    have hD12 : D1_univ + D2_univ ≤
        ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (n : ℝ) ^ (2 : ℝ) :=
      (add_le_add hD1_le hD2_le).trans_eq (add_mul _ _ _).symm
    have hcoef_nn : 0 ≤ ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) *
        (C_pbu + C_pby) := mul_nonneg (by positivity) (add_nonneg hCpbu_nn hCpby)
    calc D1_univ * (p_bad_u + p_bad_y) + D2_univ * (p_bad_u + p_bad_y)
        = (D1_univ + D2_univ) * (p_bad_u + p_bad_y) := (add_mul _ _ _).symm
      _ ≤ (((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (n : ℝ) ^ (2 : ℝ)) *
            ((C_pbu + C_pby) * (n : ℝ) ^ (-(47 : ℝ))) :=
          mul_le_mul hD12 hp_sum (add_nonneg hpbu_nn hpby_nn) (by positivity)
      _ = (((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby)) *
            ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(47 : ℝ))) := by rw [mul_mul_mul_comm]
      _ = (((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby)) *
            (n : ℝ) ^ (-(45 : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ ≤ (((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby)) *
            (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one (n : ℝ)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            hcoef_nn
  have ht3_le : ‖z‖ * Real.sqrt (C_V2 * (n : ℝ) ^ (-(2 : ℝ))) *
        Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) ≤
      (Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) *
        (n : ℝ)⁻¹ := by
    have hsq1 : Real.sqrt (C_V2 * (n : ℝ) ^ (-(2 : ℝ))) = Real.sqrt C_V2 * (n : ℝ)⁻¹ := by
      rw [Real.sqrt_mul hCV2, show (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ)⁻¹) ^ 2 by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_two, inv_pow], Real.sqrt_sq (by positivity)]
    have hnv2 : 1 ≤ (n : ℝ) * z.im ^ 2 := by
      have hv2 : (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ z.im ^ 2 := by
        have h := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn_pos _).le hv_lb 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 12)) 2, ← Real.rpow_mul hn_pos.le] at h
        exact (by congr 1; norm_num :
          (n : ℝ) ^ (-(1 : ℝ) / 6) = (n : ℝ) ^ (-(1 : ℝ) / 12 * (2 : ℕ))).trans_le h
      calc (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.one_le_rpow hn1 (by norm_num)
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by rw [Real.rpow_one]
        _ ≤ (n : ℝ) * z.im ^ 2 := mul_le_mul_of_nonneg_left hv2 hn_pos.le
    have hb1 := (burkholderEvenConst_pos 1).le
    have hsq2 : Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) ≤
        Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2) :=
      Real.sqrt_le_sqrt (div_le_self (by positivity) hnv2)
    rw [hsq1]
    calc ‖z‖ * (Real.sqrt C_V2 * (n : ℝ)⁻¹) *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2))
        ≤ Z_max * (Real.sqrt C_V2 * (n : ℝ)⁻¹) *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hz_le (by positivity)) hsq2 (by positivity)
            (by positivity)
      _ = (Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) *
            (n : ℝ)⁻¹ := by ring
  have hq0_nn := (quadMomentConst_pos 0).le
  have hmain1 : ((1 + M_R0 ^ 2) / gap_β ^ 2) *
        (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) ≤
      ((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) *
        (n : ℝ)⁻¹ := by
    calc ((1 + M_R0 ^ 2) / gap_β ^ 2) *
            (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2))
        ≤ ((1 + M_R0 ^ 2) / gap_β ^ 2) *
            (4 * quadMomentConst 0 * M4 * ((U ^ 2 * C_F1) * (n : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF1_div (by positivity))
            (by positivity)
      _ = ((1 + M_R0 ^ 2) / gap_β ^ 2) *
            (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) * (n : ℝ)⁻¹ := by
          rw [← mul_assoc (4 * quadMomentConst 0 * M4), ← mul_assoc]
  have hmain2 : (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) ≤
      (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by
    calc (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)
        ≤ (2 / gap_β) ^ 2 * M_R0 * ((U ^ 2 * C_F1) * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hF1_div (by positivity)
      _ = (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) * (n : ℝ)⁻¹ := by rw [← mul_assoc]
  have hbase : ‖1 + z * mbar - (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) * mbar *
        ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar)
          ∂(B.spectralMeasure hB.isHermitian : Measure ℝ)‖ ≤
      ‖z‖ *
        (((1 + M_R0 ^ 2) / gap_β ^ 2) *
            (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) +
          D1_univ * (p_bad_u + p_bad_y) +
          ((2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
            D2_univ * (p_bad_u + p_bad_y)) +
          ‖z‖ * Real.sqrt (C_V2 * (n : ℝ) ^ (-(2 : ℝ))) *
            Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2))) :=
    stage2_silverstein_residual_le hB hZ hZ_bdd hB1 hM4 hz hB_U ha₁ hδ hre hN₁ hp₁_nn
      hgap hM_R0 (by positivity) hStage1 hmean_tD hstep_tD hR0_norm hm_L2
  refine hbase.trans ?_
  have hinner :
      ((1 + M_R0 ^ 2) / gap_β ^ 2) *
          (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) +
        D1_univ * (p_bad_u + p_bad_y) +
        ((2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
          D2_univ * (p_bad_u + p_bad_y)) +
        ‖z‖ * Real.sqrt (C_V2 * (n : ℝ) ^ (-(2 : ℝ))) *
          Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) ≤
      (((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) +
        (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) +
        ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby) +
        Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) *
        (n : ℝ)⁻¹ := by
    have hrearr (a b c d e : ℝ) : a + b + (c + d) + e = (a + c) + ((b + d) + e) := by ring
    rw [hrearr]
    have hfac (a b c d r : ℝ) : (a * r + b * r) + (c * r + d * r) = (a + b + c + d) * r := by ring
    exact (add_le_add (add_le_add hmain1 hmain2) (add_le_add htail_le ht3_le)).trans_eq
      (hfac _ _ _ _ _)
  have hconst_eq :
      Z_max *
          (((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) +
            (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) +
            ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby) +
            Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) =
        stage2ResConst M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 := rfl
  have hinner_nn : 0 ≤
      ((1 + M_R0 ^ 2) / gap_β ^ 2) *
          (4 * quadMomentConst 0 * M4 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2)) +
        D1_univ * (p_bad_u + p_bad_y) +
        ((2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * F1_bd / (n : ℝ) ^ 2) +
          D2_univ * (p_bad_u + p_bad_y)) +
        ‖z‖ * Real.sqrt (C_V2 * (n : ℝ) ^ (-(2 : ℝ))) *
          Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2 / ((n : ℝ) * z.im ^ 2)) := by
    have hp_nn : 0 ≤ p_bad_u + p_bad_y := add_nonneg hpbu_nn hpby_nn
    exact add_nonneg (add_nonneg (add_nonneg (by positivity) (mul_nonneg hD1_nn hp_nn))
      (add_nonneg (by positivity) (mul_nonneg hD2_nn hp_nn))) (by positivity)
  calc ‖z‖ * _
      ≤ Z_max *
          ((((1 + M_R0 ^ 2) / gap_β ^ 2) * (4 * quadMomentConst 0 * M4 * (U ^ 2 * C_F1)) +
            (2 / gap_β) ^ 2 * M_R0 * (U ^ 2 * C_F1) +
            ((Z_max + gap_β⁻¹) * (17 * c_hi * U * M_R0) + Z_max * U * M_R0) * (C_pbu + C_pby) +
            Z_max * Real.sqrt C_V2 * Real.sqrt (16 * burkholderEvenConst 1 * (U * M_R0) ^ 2)) *
            (n : ℝ)⁻¹) :=
        mul_le_mul hz_le hinner hinner_nn hZ_nn
    _ = stage2ResConst M4 U c_hi Z_max gap_β M_R0 C_F1 C_pby C_V2 * (n : ℝ)⁻¹ := by
        rw [← mul_assoc, hconst_eq]

end ProbabilityTheory
