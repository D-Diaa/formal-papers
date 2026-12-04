module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonL2Helper

import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonGnsHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMatrixHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonMicrostateHelper
import PaperLib.Analysis.OperatorAlgebraClassification.TsirelsonSpectralHelper

/-!
# `3 × 3` Matrix Amplification and Jordan Microstate Extraction for Tsirelson's Problem

This module carries out $3 \times 3$ matrix amplification and Jordan/Lie microstate extraction to
deduce Connes's embedding problem from a positive answer to Tsirelson's problem.

## Main declarations
* `VonNeumannAlgebra.jordan_sign_split_from_pvm_microstate`: extracts finite-dimensional matrix
  approximants `(B, Cp, Cm, J)` satisfying approximate Jordan, commutator, trace, and real-linear
  relations from `CStarAlgebra.TsirelsonProblem`.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix BigOperators
open TauCeti

namespace VonNeumannAlgebra

section JordanHelpers

private lemma starAlgHom_isSelfAdjoint {A B : Type*} [Ring A] [Ring B] [Star A] [Star B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (f a) := by
  rw [IsSelfAdjoint, ← map_star, ha.star_eq]

private lemma isSelfAdjoint_comm_smul {A : Type*} [CStarAlgebra A] {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    IsSelfAdjoint ((-Complex.I / 2 : ℂ) • (x * y - y * x)) := by
  rw [IsSelfAdjoint, star_smul, star_sub, star_mul, star_mul, hx.star_eq, hy.star_eq,
    show star (-Complex.I / 2 : ℂ) = -(-Complex.I / 2 : ℂ) by simp [neg_div],
    neg_smul, ← smul_neg, neg_sub]

private lemma ofMatrix_smul_norm {K : ℕ} (c : ℂ) (X : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (c • X)‖ = ‖c‖ * ‖CStarMatrix.ofMatrix X‖ := by
  change ‖c • CStarMatrix.ofMatrix X‖ = _; exact norm_smul c _

private lemma ofMatrix_add_norm_le {K : ℕ} (X Y : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (X + Y)‖ ≤ ‖CStarMatrix.ofMatrix X‖ + ‖CStarMatrix.ofMatrix Y‖ := by
  change ‖CStarMatrix.ofMatrix X + CStarMatrix.ofMatrix Y‖ ≤ _; exact norm_add_le _ _

private lemma ofMatrix_sub_norm_le {K : ℕ} (X Y : Matrix (Fin K) (Fin K) ℂ) :
    ‖CStarMatrix.ofMatrix (X - Y)‖ ≤ ‖CStarMatrix.ofMatrix X‖ + ‖CStarMatrix.ofMatrix Y‖ := by
  change ‖CStarMatrix.ofMatrix X - CStarMatrix.ofMatrix Y‖ ≤ _; exact norm_sub_le _ _

private lemma ofMatrix_one_norm_le {K : ℕ} :
    ‖CStarMatrix.ofMatrix (1 : Matrix (Fin K) (Fin K) ℂ)‖ ≤ 1 := by
  exact cstarMatrix_norm_le_one_of_proj Matrix.isHermitian_one (Matrix.mul_one _)

private lemma trL2_zero {K : ℕ} : trL2 (0 : Matrix (Fin K) (Fin K) ℂ) = 0 := by
  rw [trL2_def, frobNormSq_def]; simp

private lemma trL2_add3_le {K : ℕ} (hK : 1 ≤ K) (A B C : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A + B + C) ≤ trL2 A + trL2 B + trL2 C := by
  linarith [trL2_add_le hK (A + B) C, trL2_add_le hK A B]

private lemma trL2_add4_le {K : ℕ} (hK : 1 ≤ K) (A B C D : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A + B + C + D) ≤ trL2 A + trL2 B + trL2 C + trL2 D := by
  linarith [trL2_add_le hK (A + B + C) D, trL2_add3_le hK A B C]

private lemma trL2_add_sub2_le {K : ℕ} (hK : 1 ≤ K) (A B C D : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A + B - C - D) ≤ trL2 A + trL2 B + trL2 C + trL2 D := by
  linarith [trL2_sub_le hK (A + B - C) D, trL2_sub_le hK (A + B) C, trL2_add_le hK A B]

private lemma trL2_sub2_le {K : ℕ} (hK : 1 ≤ K) (A B C : Matrix (Fin K) (Fin K) ℂ) :
    trL2 (A - B - C) ≤ trL2 A + trL2 B + trL2 C := by
  linarith [trL2_sub_le hK (A - B) C, trL2_sub_le hK A B]

private lemma jordan_J_sq_bounds {K K₀ : ℕ} (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀)
    {P u v Q0 Q1 : Matrix (Fin K) (Fin K) ℂ}
    {comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {s : ℝ} (hs_pos : 0 < s) (hP2 : P * P = P) (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1)
    (hcomp_P : comp P = 1) (hcomp_star : ∀ X, (comp X)ᴴ = comp Xᴴ)
    (hcomp_mul : ∀ X Y, comp X * comp Y = comp (P * X * P * Y * P))
    (hcomp_norm : ∀ X, ‖CStarMatrix.ofMatrix (comp X)‖ ≤ ‖CStarMatrix.ofMatrix X‖)
    (htrL2_comp' : ∀ X, trL2 (comp X) ≤ 3 * trL2 X)
    (huh : u.IsHermitian) (hvh : v.IsHermitian)
    (hu_norm : ‖CStarMatrix.ofMatrix u‖ ≤ 1) (hv_norm : ‖CStarMatrix.ofMatrix v‖ ≤ 1)
    (huv_anti : trL2 (u * v + v * u) ≤ 18 * s) (hPuP : trL2 (P * u * P) ≤ 27 * s)
    (hPv_sym : trL2 (P * v + v * P - v) ≤ 27 * s)
    (hu2_Q : trL2 (u * u - (Q0 + Q1)) ≤ 4 * s) (hv2_Q : trL2 (v * v - (Q0 + Q1)) ≤ 4 * s)
    (hPQ01 : trL2 (P * (Q0 + Q1) - P) ≤ 5 * s) :
    let J : Matrix (Fin K₀) (Fin K₀) ℂ := (Complex.I / 2) • comp (u * v - v * u)
    J.IsHermitian ∧ ‖CStarMatrix.ofMatrix J‖ ≤ 1 ∧
    trL2 (J - Complex.I • comp (u * v)) ≤ 27 * s ∧
    trL2 (J + Complex.I • comp (v * u)) ≤ 27 * s ∧ trL2 (J * J - 1) ≤ 400 * s := by
  intro J
  have hJh : J.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp [J]
    rw [Matrix.conjTranspose_smul, hcomp_star, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, huh.eq, hvh.eq, ← neg_sub, map_neg, smul_neg]
    simp [neg_div]
  have hJ_norm : ‖CStarMatrix.ofMatrix J‖ ≤ 1 := by
    dsimp [J]; rw [ofMatrix_smul_norm, show ‖Complex.I / 2‖ = 1 / 2 by simp]
    have hsub : ‖CStarMatrix.ofMatrix (comp (u * v - v * u))‖ ≤ 2 :=
      (hcomp_norm _).trans ((ofMatrix_sub_norm_le _ _).trans (by
        linarith [ofMatrix_mul_norm_le hu_norm hv_norm, ofMatrix_mul_norm_le hv_norm hu_norm]))
    linarith
  have hJ_Iuv : trL2 (J - Complex.I • comp (u * v)) ≤ 27 * s := by
    rw [show J - Complex.I • comp (u * v) = (-Complex.I / 2) • comp (u * v + v * u) by
      dsimp [J]; rw [map_sub, map_add]; ext r s'; simp [sub_eq_add_neg]; ring,
      trL2_smul, show ‖-Complex.I / 2‖ = 1 / 2 by simp]
    linarith [htrL2_comp' (u * v + v * u), huv_anti]
  have hJ_Ivu : trL2 (J + Complex.I • comp (v * u)) ≤ 27 * s := by
    rw [show J + Complex.I • comp (v * u) = (Complex.I / 2) • comp (u * v + v * u) by
      dsimp [J]; rw [map_sub, map_add]; ext r s'; simp; ring,
      trL2_smul, show ‖Complex.I / 2‖ = 1 / 2 by simp]
    linarith [htrL2_comp' (u * v + v * u), huv_anti]
  have hJ2 : trL2 (J * J - 1) ≤ 400 * s := by
    have hPu_n : ‖CStarMatrix.ofMatrix (P * u)‖ ≤ 1 := by
      simpa using ofMatrix_mul_norm_le hP_norm hu_norm
    have hPuv_P : trL2 (P * u * v * P - P * u * v) ≤ 54 * s := by
      rw [show P * u * v * P - P * u * v = P * u * (P * v + v * P - v) - (P * u * P) * v by
        noncomm_ring]
      exact (trL2_sub_le hK _ _).trans (by
        linarith [trL2_mul_left_bound hK hPu_n hPv_sym, trL2_mul_right_bound hK hPuP hv_norm])
    have hPuv2 : trL2 (P * u * v * P * u * v * P + P) ≤ 90 * s := by
      have h1 : trL2 (P * u * v * P * u * v * P - P * u * v * u * v * P) ≤ 54 * s := by
        rw [show P * u * v * P * u * v * P - P * u * v * u * v * P =
          (P * u * v * P - P * u * v) * (u * v * P) by noncomm_ring]
        have hn : ‖CStarMatrix.ofMatrix (u * v * P)‖ ≤ 1 := by
          simpa using ofMatrix_mul_norm_le (by simpa using ofMatrix_mul_norm_le hu_norm hv_norm)
            hP_norm
        simpa using trL2_mul_right_bound hK hPuv_P hn
      have h2 : trL2 (P * u * v * u * v * P + P * u * u * v * v * P) ≤ 18 * s := by
        rw [show P * u * v * u * v * P + P * u * u * v * v * P =
          (P * u) * (v * u + u * v) * (v * P) by noncomm_ring]
        have ha : trL2 ((P * u) * (v * u + u * v)) ≤ 18 * s := by
          rw [add_comm (v * u)]; simpa using trL2_mul_left_bound hK hPu_n huv_anti
        have hn2 : ‖CStarMatrix.ofMatrix (v * P)‖ ≤ 1 := by
          simpa using ofMatrix_mul_norm_le hv_norm hP_norm
        simpa using trL2_mul_right_bound hK ha hn2
      have h3 : trL2 (P * u * u * v * v * P - P * v * v * P) ≤ 9 * s := by
        rw [show P * u * u * v * v * P - P * v * v * P =
          (P * (u * u - (Q0 + Q1)) + (P * (Q0 + Q1) - P)) * (v * v * P) by noncomm_ring]
        have hn : ‖CStarMatrix.ofMatrix (v * v * P)‖ ≤ 1 := by
          simpa using ofMatrix_mul_norm_le (by simpa using ofMatrix_mul_norm_le hv_norm hv_norm)
            hP_norm
        have ha : trL2 (P * (u * u - (Q0 + Q1)) + (P * (Q0 + Q1) - P)) ≤ 9 * s :=
          (trL2_add_le hK _ _).trans (by linarith [trL2_mul_left_bound hK hP_norm hu2_Q, hPQ01])
        simpa using trL2_mul_right_bound hK ha hn
      have h4 : trL2 (P * v * v * P - P) ≤ 9 * s := by
        rw [show P * v * v * P - P = P * (v * v - (Q0 + Q1)) * P + (P * (Q0 + Q1) - P) * P by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hP2]; noncomm_ring]
        have ha := trL2_mul_right_bound hK (by simpa using trL2_mul_left_bound hK hP_norm hv2_Q)
          hP_norm
        exact (trL2_add_le hK _ _).trans (by linarith [trL2_mul_right_bound hK hPQ01 hP_norm])
      rw [show P * u * v * P * u * v * P + P =
          (P * u * v * P * u * v * P - P * u * v * u * v * P) +
          (P * u * v * u * v * P + P * u * u * v * v * P) -
          (P * u * u * v * v * P - P * v * v * P) - (P * v * v * P - P) by abel]
      exact (trL2_add_sub2_le hK _ _ _ _).trans (by linarith)
    let K_uv : Matrix (Fin K₀) (Fin K₀) ℂ := Complex.I • comp (u * v)
    have hKuv_norm : ‖CStarMatrix.ofMatrix K_uv‖ ≤ 1 := by
      dsimp [K_uv]; rw [ofMatrix_smul_norm, Complex.norm_I, one_mul]
      exact (hcomp_norm _).trans (by simpa using ofMatrix_mul_norm_le hu_norm hv_norm)
    have hJ_K2 : trL2 (J * J - K_uv * K_uv) ≤ 54 * s := by
      rw [show J * J - K_uv * K_uv = (J - K_uv) * J + K_uv * (J - K_uv) by noncomm_ring]
      exact (trL2_add_le hK₀ _ _).trans (by
        linarith [trL2_mul_right_bound hK₀ hJ_Iuv hJ_norm,
          trL2_mul_left_bound hK₀ hKuv_norm hJ_Iuv])
    have hK2_1 : trL2 (K_uv * K_uv - 1) ≤ 270 * s := by
      rw [show K_uv * K_uv - 1 = -comp (P * u * v * P * u * v * P + P) by
        dsimp [K_uv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
          neg_one_smul, hcomp_mul, map_add, hcomp_P,
          show P * (u * v) * P * (u * v) * P = P * u * v * P * u * v * P by
            simp only [Matrix.mul_assoc]]; abel,
        trL2_neg]
      exact (htrL2_comp' _).trans (by linarith)
    exact (trL2_sub_trans hK₀ (J * J) (K_uv * K_uv) 1).trans (by linarith)
  exact ⟨hJh, hJ_norm, hJ_Iuv, hJ_Ivu, hJ2⟩

private lemma jordan_Cp_bound {K K₀ d : ℕ} (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀)
    {P Cp_raw : Matrix (Fin K) (Fin K) ℂ}
    {comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {A : Fin d → Matrix (Fin K) (Fin K) ℂ} {B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {R_b s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs_pos : 0 < s)
    (hP2 : P * P = P) (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1)
    (hcomp_PMP : ∀ X, comp (P * X * P) = comp X)
    (hcomp_mul : ∀ X Y, comp X * comp Y = comp (P * X * P * Y * P))
    (htrL2_comp' : ∀ X, trL2 (comp X) ≤ 3 * trL2 X)
    (hA_n : ∀ r, ‖CStarMatrix.ofMatrix (A r)‖ ≤ R_b)
    (hAt_n : ∀ r, ‖CStarMatrix.ofMatrix (comp (A r))‖ ≤ R_b)
    (hB_n : ∀ r, ‖CStarMatrix.ofMatrix (B r)‖ ≤ R_b)
    (hBA : ∀ r, trL2 (B r - comp (A r)) ≤ 12 * s)
    (hA_supp : ∀ r, trL2 (A r - P * A r * P) ≤ 12 * R_b * s) {j k : Fin d}
    (hj' : trL2 (A j * A k + A k * A j - (2 : ℂ) • Cp_raw) ≤ 20 * R_b * s) :
    trL2 ((2 : ℂ) • comp Cp_raw - (B j * B k + B k * B j)) ≤ 400 * R_b ^ 2 * s := by
  have hcomp_mul_err (p q : Fin d) :
      trL2 (comp (A p * A q) - comp (A p) * comp (A q)) ≤ 36 * R_b ^ 2 * s := by
    rw [show comp (A p * A q) - comp (A p) * comp (A q) =
      comp (P * (A p - P * A p * P) * A q * P) by
        rw [hcomp_mul, ← hcomp_PMP (A p * A q), ← map_sub]; congr 1
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P, hP2]]
    refine (htrL2_comp' _).trans ?_
    have ha := trL2_mul_left_bound hK hP_norm (hA_supp p)
    have hb := trL2_mul_right_bound hK ha (hA_n q)
    linarith [trL2_mul_right_bound hK hb hP_norm]
  have hR2 : R_b ≤ R_b ^ 2 := by nlinarith
  have hAt : trL2 ((2 : ℂ) • comp Cp_raw - (comp (A j) * comp (A k) + comp (A k) * comp (A j))) ≤
      132 * R_b ^ 2 * s := by
    rw [show (2 : ℂ) • comp Cp_raw - (comp (A j) * comp (A k) + comp (A k) * comp (A j)) =
      -comp (A j * A k + A k * A j - (2 : ℂ) • Cp_raw) +
      (comp (A j * A k) - comp (A j) * comp (A k)) +
      (comp (A k * A j) - comp (A k) * comp (A j)) by rw [map_sub, map_add, map_smul]; abel]
    have h1 : trL2 (-comp (A j * A k + A k * A j - (2 : ℂ) • Cp_raw)) ≤ 60 * R_b * s := by
      rw [trL2_neg]; exact (htrL2_comp' _).trans (by linarith)
    exact (trL2_add3_le hK₀ _ _ _).trans
      (by nlinarith [h1, hR2, hs_pos, hcomp_mul_err j k, hcomp_mul_err k j])
  have hAB_mul (p q : Fin d) : trL2 (B p * B q - comp (A p) * comp (A q)) ≤ 24 * R_b * s := by
    rw [show B p * B q - comp (A p) * comp (A q) =
      (B p - comp (A p)) * B q + comp (A p) * (B q - comp (A q)) by noncomm_ring]
    exact (trL2_add_le hK₀ _ _).trans (by
      linarith [trL2_mul_right_bound hK₀ (hBA p) (hB_n q),
        trL2_mul_left_bound hK₀ (hAt_n p) (hBA q)])
  rw [show (2 : ℂ) • comp Cp_raw - (B j * B k + B k * B j) =
    ((2 : ℂ) • comp Cp_raw - (comp (A j) * comp (A k) + comp (A k) * comp (A j))) -
    (B j * B k - comp (A j) * comp (A k)) - (B k * B j - comp (A k) * comp (A j)) by abel]
  exact (trL2_sub2_le hK₀ _ _ _).trans (by nlinarith [hAt, hAB_mul j k, hAB_mul k j, hR2, hs_pos])

private lemma jordan_Lie_raw_bound {K K₀ : ℕ} (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀)
    {P u v Aj Ak Ub Vk D0cm D1cm : Matrix (Fin K) (Fin K) ℂ}
    {comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {J : Matrix (Fin K₀) (Fin K₀) ℂ} {R_b s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs_pos : 0 < s)
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1)
    (hcomp_PMP : ∀ X, comp (P * X * P) = comp X)
    (hcomp_mul : ∀ X Y, comp X * comp Y = comp (P * X * P * Y * P))
    (htrL2_comp' : ∀ X, trL2 (comp X) ≤ 3 * trL2 X)
    (huh : u.IsHermitian) (hvh : v.IsHermitian)
    (hu_norm : ‖CStarMatrix.ofMatrix u‖ ≤ 1) (hv_norm : ‖CStarMatrix.ofMatrix v‖ ≤ 1)
    (hAjh : Aj.IsHermitian) (hAkh : Ak.IsHermitian) (hUbh : Ub.IsHermitian) (hVkh : Vk.IsHermitian)
    (hUb_n : ‖CStarMatrix.ofMatrix Ub‖ ≤ R_b) (hVk_n : ‖CStarMatrix.ofMatrix Vk‖ ≤ R_b)
    (hPAPj : ‖CStarMatrix.ofMatrix (P * Aj * P)‖ ≤ R_b)
    (hPAPk : ‖CStarMatrix.ofMatrix (P * Ak * P)‖ ≤ R_b)
    (hAtj : ‖CStarMatrix.ofMatrix (comp Aj)‖ ≤ R_b) (hAtk : ‖CStarMatrix.ofMatrix (comp Ak)‖ ≤ R_b)
    (hJ_Iuv : trL2 (J - Complex.I • comp (u * v)) ≤ 27 * s)
    (hJ_Ivu : trL2 (J + Complex.I • comp (v * u)) ≤ 27 * s)
    (hPUb : trL2 (P * Ub - (P * Aj * P) * u) ≤ 70 * R_b * s)
    (hPVk : trL2 (P * Vk - (P * Ak * P) * v) ≤ 70 * R_b * s)
    (hD1_supp : trL2 (P * D1cm * P) ≤ (2 * R_b ^ 2 + 2) * s)
    (hj' : trL2 (Ub * Vk + Vk * Ub - ((2 : ℂ) • D0cm - (2 : ℂ) • D1cm)) ≤ 22 * R_b * s) :
    trL2 ((2 : ℂ) • comp D0cm -
      ((-Complex.I) • (comp Aj * J * comp Ak) + Complex.I • (comp Ak * J * comp Aj))) ≤
      990 * R_b ^ 2 * s := by
  have hprod_err {T1 T2 W1 W2 Ap Aq : Matrix (Fin K) (Fin K) ℂ}
      (hT2h : T2.IsHermitian) (hW2h : W2.IsHermitian) (hAqh : Aq.IsHermitian)
      (h1L : trL2 (P * T1 - (P * Ap * P) * W1) ≤ 70 * R_b * s)
      (h2L : trL2 (P * T2 - (P * Aq * P) * W2) ≤ 70 * R_b * s)
      (hn2 : ‖CStarMatrix.ofMatrix T2‖ ≤ R_b) (hw1n : ‖CStarMatrix.ofMatrix W1‖ ≤ 1)
      (hPAPp : ‖CStarMatrix.ofMatrix (P * Ap * P)‖ ≤ R_b) :
      trL2 (P * T1 * T2 * P - (P * Ap * P) * (P * W1 * W2 * P) * (P * Aq * P)) ≤
        140 * R_b ^ 2 * s := by
    have h2R : trL2 (T2 * P - W2 * (P * Aq * P)) ≤ 70 * R_b * s := by
      rw [← trL2_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hPh.eq, hT2h.eq, hW2h.eq, hAqh.eq]
      simpa only [Matrix.mul_assoc] using h2L
    rw [show P * T1 * T2 * P - (P * Ap * P) * (P * W1 * W2 * P) * (P * Aq * P) =
      (P * T1 - (P * Ap * P) * W1) * (T2 * P) +
      ((P * Ap * P) * W1) * (T2 * P - W2 * (P * Aq * P)) by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P, hP2, ← Matrix.mul_assoc P P, hP2]; abel]
    exact (trL2_add_le hK _ _).trans (by
      linarith [trL2_mul_right_bound hK h1L (by simpa using ofMatrix_mul_norm_le hn2 hP_norm),
        trL2_mul_left_bound hK (by simpa using ofMatrix_mul_norm_le hPAPp hw1n) h2R])
  have hUV_prod := hprod_err hVkh hvh hAkh hPUb hPVk hVk_n hu_norm hPAPj
  have hVU_prod := hprod_err hUbh huh hAjh hPVk hPUb hUb_n hv_norm hPAPk
  have hcomp_trip (X Y Z : Matrix (Fin K) (Fin K) ℂ) :
      comp ((P * X * P) * (P * Y * P) * (P * Z * P)) = comp X * comp Y * comp Z := by
    rw [hcomp_mul, hcomp_mul]; congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP2, ← Matrix.mul_assoc P P, hP2, ← Matrix.mul_assoc P P, hP2]
  have hstep1 : trL2 ((2 : ℂ) • comp D0cm -
      (comp Aj * comp (u * v) * comp Ak + comp Ak * comp (v * u) * comp Aj)) ≤
      930 * R_b ^ 2 * s := by
    rw [show (2 : ℂ) • comp D0cm -
      (comp Aj * comp (u * v) * comp Ak + comp Ak * comp (v * u) * comp Aj) =
      -comp (P * (Ub * Vk + Vk * Ub - ((2 : ℂ) • D0cm - (2 : ℂ) • D1cm)) * P) +
      (2 : ℂ) • comp (P * D1cm * P) +
      comp (P * Ub * Vk * P - (P * Aj * P) * (P * u * v * P) * (P * Ak * P)) +
      comp (P * Vk * Ub * P - (P * Ak * P) * (P * v * u * P) * (P * Aj * P)) by
        rw [map_sub, map_sub,
          show P * u * v * P = P * (u * v) * P by simp only [Matrix.mul_assoc],
          show P * v * u * P = P * (v * u) * P by simp only [Matrix.mul_assoc],
          hcomp_trip, hcomp_trip]
        have h1 : P * (Ub * Vk) * P = P * Ub * Vk * P := by simp only [Matrix.mul_assoc]
        have h2 : P * (Vk * Ub) * P = P * Vk * Ub * P := by simp only [Matrix.mul_assoc]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, map_add, map_sub, map_smul, h1, h2, hcomp_PMP]; abel]
    have h1 : trL2 (-comp (P * (Ub * Vk + Vk * Ub - ((2 : ℂ) • D0cm - (2 : ℂ) • D1cm)) * P)) ≤
        66 * R_b * s := by rw [trL2_neg, hcomp_PMP]; exact (htrL2_comp' _).trans (by linarith)
    have h2 : trL2 ((2 : ℂ) • comp (P * D1cm * P)) ≤ 6 * (2 * R_b ^ 2 + 2) * s := by
      rw [trL2_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith [htrL2_comp' (P * D1cm * P), hD1_supp]
    have h3 := (htrL2_comp' _).trans (mul_le_mul_of_nonneg_left hUV_prod (by norm_num))
    have h4 := (htrL2_comp' _).trans (mul_le_mul_of_nonneg_left hVU_prod (by norm_num))
    have hR2 : R_b ≤ R_b ^ 2 := by nlinarith
    have h1R : 1 ≤ R_b ^ 2 := by nlinarith
    exact (trL2_add4_le hK₀ _ _ _ _).trans (by nlinarith [h1, h2, h3, h4, hR2, h1R, hs_pos])
  have hstep2 : trL2 ((comp Aj * comp (u * v) * comp Ak + comp Ak * comp (v * u) * comp Aj) -
      ((-Complex.I) • (comp Aj * J * comp Ak) + Complex.I • (comp Ak * J * comp Aj))) ≤
      54 * R_b ^ 2 * s := by
    rw [show (comp Aj * comp (u * v) * comp Ak + comp Ak * comp (v * u) * comp Aj) -
      ((-Complex.I) • (comp Aj * J * comp Ak) + Complex.I • (comp Ak * J * comp Aj)) =
      comp Aj * (comp (u * v) - (-Complex.I) • J) * comp Ak +
      comp Ak * (comp (v * u) - Complex.I • J) * comp Aj by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; abel]
    have h1 : trL2 (comp (u * v) - (-Complex.I) • J) ≤ 27 * s := by
      rw [show comp (u * v) - (-Complex.I) • J = (-Complex.I) • (Complex.I • comp (u * v) - J) by
        ext r s'; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -(comp (u * v) r s') * (by simp : -Complex.I * Complex.I = 1),
        trL2_smul, norm_neg, Complex.norm_I, one_mul, trL2_sub_comm]; exact hJ_Iuv
    have h2 : trL2 (comp (v * u) - Complex.I • J) ≤ 27 * s := by
      rw [show comp (v * u) - Complex.I • J = (-Complex.I) • (J + Complex.I • comp (v * u)) by
        ext r s'; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -(comp (v * u) r s') * (by simp : -Complex.I * Complex.I = 1),
        trL2_smul, norm_neg, Complex.norm_I, one_mul]; exact hJ_Ivu
    exact (trL2_add_le hK₀ _ _).trans (by
      linarith [trL2_mul_right_bound hK₀ (trL2_mul_left_bound hK₀ hAtj h1) hAtk,
        trL2_mul_right_bound hK₀ (trL2_mul_left_bound hK₀ hAtk h2) hAtj])
  exact (trL2_sub_trans hK₀ ((2 : ℂ) • comp D0cm)
    (comp Aj * comp (u * v) * comp Ak + comp Ak * comp (v * u) * comp Aj) _).trans
    (by nlinarith [sq_nonneg R_b])

private lemma jordan_comm_and_Cm_bounds {K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 1 ≤ d)
    {Atilde B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ} {J : Matrix (Fin K₀) (Fin K₀) ℂ}
    {R_b s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs_pos : 0 < s)
    (hB0 : B ⟨0, hd⟩ = 1) (hBk_eq : ∀ k, k ≠ ⟨0, hd⟩ → B k = Atilde k)
    (hAt_n : ∀ r, ‖CStarMatrix.ofMatrix (Atilde r)‖ ≤ R_b)
    (hB_n : ∀ r, ‖CStarMatrix.ofMatrix (B r)‖ ≤ R_b) (hJ_norm : ‖CStarMatrix.ofMatrix J‖ ≤ 1)
    (hBA : ∀ r, trL2 (B r - Atilde r) ≤ 12 * s) (hCm0 : ∀ k, trL2 (Cm ⟨0, hd⟩ k) ≤ 3 * s)
    (hLie_raw : ∀ j k, trL2 ((2 : ℂ) • Cm j k -
      ((-Complex.I) • (Atilde j * J * Atilde k) + Complex.I • (Atilde k * J * Atilde j))) ≤
      990 * R_b ^ 2 * s) :
    (∀ k, trL2 (J * B k - B k * J) ≤ 1020 * R_b ^ 2 * s) ∧
    (∀ j k, trL2 ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))) ≤
      3200 * R_b ^ 3 * s) := by
  have hJB_comm (k : Fin d) : trL2 (J * B k - B k * J) ≤ 1020 * R_b ^ 2 * s := by
    by_cases hk : k = ⟨0, hd⟩
    · subst hk; rw [hB0, Matrix.mul_one, Matrix.one_mul, sub_self, trL2_zero]; positivity
    · have hBk : B k = Atilde k := hBk_eq k hk
      have hA0_1 : trL2 (Atilde ⟨0, hd⟩ - 1) ≤ 12 * s := by
        rw [trL2_sub_comm, ← hB0]; exact hBA ⟨0, hd⟩
      have h1 : trL2 (Atilde ⟨0, hd⟩ * J * Atilde k - J * Atilde k) ≤ 12 * R_b * s := by
        rw [show Atilde ⟨0, hd⟩ * J * Atilde k - J * Atilde k =
          (Atilde ⟨0, hd⟩ - 1) * (J * Atilde k) by noncomm_ring]
        have hn : ‖CStarMatrix.ofMatrix (J * Atilde k)‖ ≤ R_b := by
          simpa using ofMatrix_mul_norm_le hJ_norm (hAt_n k)
        linarith [trL2_mul_right_bound hK₀ hA0_1 hn]
      have h2 : trL2 (Atilde k * J * Atilde ⟨0, hd⟩ - Atilde k * J) ≤ 12 * R_b * s := by
        rw [show Atilde k * J * Atilde ⟨0, hd⟩ - Atilde k * J =
          (Atilde k * J) * (Atilde ⟨0, hd⟩ - 1) by noncomm_ring]
        have hn : ‖CStarMatrix.ofMatrix (Atilde k * J)‖ ≤ R_b := by
          simpa using ofMatrix_mul_norm_le (hAt_n k) hJ_norm
        linarith [trL2_mul_left_bound hK₀ hn hA0_1]
      have hI_comm : trL2 ((-Complex.I) • (J * Atilde k - Atilde k * J)) ≤ 1020 * R_b ^ 2 * s := by
        rw [show (-Complex.I) • (J * Atilde k - Atilde k * J) =
          -((2 : ℂ) • Cm ⟨0, hd⟩ k - ((-Complex.I) • (Atilde ⟨0, hd⟩ * J * Atilde k) +
            Complex.I • (Atilde k * J * Atilde ⟨0, hd⟩))) +
          (2 : ℂ) • Cm ⟨0, hd⟩ k - (-Complex.I) • (Atilde ⟨0, hd⟩ * J * Atilde k - J * Atilde k) -
          Complex.I • (Atilde k * J * Atilde ⟨0, hd⟩ - Atilde k * J) by
            ext r s'; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
              Matrix.smul_apply, smul_eq_mul]; ring]
        have hR2 : R_b ≤ R_b ^ 2 := by nlinarith
        have h1R : 1 ≤ R_b ^ 2 := by nlinarith
        have hneg : trL2 (-((2 : ℂ) • Cm ⟨0, hd⟩ k -
            ((-Complex.I) • (Atilde ⟨0, hd⟩ * J * Atilde k) +
              Complex.I • (Atilde k * J * Atilde ⟨0, hd⟩)))) ≤ 990 * R_b ^ 2 * s := by
          rw [trL2_neg]; exact hLie_raw ⟨0, hd⟩ k
        have h2c : trL2 ((2 : ℂ) • Cm ⟨0, hd⟩ k) ≤ 6 * s := by
          rw [trL2_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [hCm0 k]
        have ha : trL2 ((-Complex.I) • (Atilde ⟨0, hd⟩ * J * Atilde k - J * Atilde k)) ≤
            12 * R_b * s := by rw [trL2_smul, norm_neg, Complex.norm_I, one_mul]; exact h1
        have hb : trL2 (Complex.I • (Atilde k * J * Atilde ⟨0, hd⟩ - Atilde k * J)) ≤
            12 * R_b * s := by rw [trL2_smul, Complex.norm_I, one_mul]; exact h2
        exact (trL2_add_sub2_le hK₀ _ _ _ _).trans
          (by nlinarith [hneg, h2c, ha, hb, hR2, h1R, hs_pos])
      rw [hBk]; rwa [trL2_smul, norm_neg, Complex.norm_I, one_mul] at hI_comm
  refine ⟨hJB_comm, fun j k ↦ ?_⟩
  have htrip (p q : Fin d) :
      trL2 (Atilde p * J * Atilde q - J * (B p * B q)) ≤ 1044 * R_b ^ 3 * s := by
    rw [show Atilde p * J * Atilde q - J * (B p * B q) = (Atilde p - B p) * (J * Atilde q) +
      (B p * J - J * B p) * Atilde q + (J * B p) * (Atilde q - B q) by noncomm_ring]
    have h1 := trL2_mul_right_bound hK₀ ((trL2_sub_comm (Atilde p) (B p)).trans_le (hBA p))
      (by simpa using ofMatrix_mul_norm_le hJ_norm (hAt_n q))
    have h2 := trL2_mul_right_bound hK₀
      ((trL2_sub_comm (B p * J) (J * B p)).trans_le (hJB_comm p)) (hAt_n q)
    have h3 := trL2_mul_left_bound hK₀ (by simpa using ofMatrix_mul_norm_le hJ_norm (hB_n p))
      ((trL2_sub_comm (Atilde q) (B q)).trans_le (hBA q))
    have hR3 : R_b ≤ R_b ^ 3 := by nlinarith
    exact (trL2_add3_le hK₀ _ _ _).trans (by nlinarith [h1, h2, h3, hR3, hs_pos])
  rw [show (2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j))) =
    ((2 : ℂ) • Cm j k - ((-Complex.I) • (Atilde j * J * Atilde k) +
      Complex.I • (Atilde k * J * Atilde j))) +
    (-Complex.I) • (Atilde j * J * Atilde k - J * (B j * B k)) +
    Complex.I • (Atilde k * J * Atilde j - J * (B k * B j)) by
      ext r s'; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_sub, smul_eq_mul]; ring]
  have ha : trL2 ((-Complex.I) • (Atilde j * J * Atilde k - J * (B j * B k))) ≤
      1044 * R_b ^ 3 * s := by rw [trL2_smul, norm_neg, Complex.norm_I, one_mul]; exact htrip j k
  have hb : trL2 (Complex.I • (Atilde k * J * Atilde j - J * (B k * B j))) ≤
      1044 * R_b ^ 3 * s := by rw [trL2_smul, Complex.norm_I, one_mul]; exact htrip k j
  have hR23 : R_b ^ 2 ≤ R_b ^ 3 := by nlinarith
  exact (trL2_add3_le hK₀ _ _ _).trans (by nlinarith [ha, hb, hR23, hs_pos, hLie_raw j k])

private lemma jordan_trace_bound {K K₀ : ℕ} (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀)
    {P Q0 Aj : Matrix (Fin K) (Fin K) ℂ}
    {comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    {t : ℂ} {R_b δ s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs_pos : 0 < s)
    (hδ_le : δ ≤ 1 / 4096) (hδ_le_s : δ ≤ s) (hs_eq : s = Real.sqrt δ)
    (hP2 : P * P = P) (hAjh : Aj.IsHermitian)
    (hcomp_star : ∀ X, (comp X)ᴴ = comp Xᴴ) (hcomp_tr : ∀ X, (comp X).trace = (P * X * P).trace)
    (hK₀_eq : (K₀ : ℝ) = P.trace.re) (htrL2_PQ : trL2 (P - Q0) ≤ 2 * s)
    (hQ0_tr_approx : |(Q0).trace.re / (K : ℝ) - 1 / 3| ≤ 3 * δ)
    (hAj_n : ‖CStarMatrix.ofMatrix Aj‖ ≤ R_b) (ht_real : t.im = 0) (ht_le : |t.re| ≤ R_b)
    (hQ0Aj : |(Q0 * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re| ≤ δ) :
    ‖(K₀ : ℂ)⁻¹ * (comp Aj).trace - t‖ ≤ 40 * R_b * s := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
  have hinvK₀ : (K₀ : ℂ)⁻¹ = (((K₀ : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have hKcast : (K : ℂ) = ((K : ℝ) : ℂ) := (Complex.ofReal_natCast K).symm
  have hratio_approx : |(K : ℝ) / (K₀ : ℝ) - 3| ≤ 60 * s ∧ (K : ℝ) / (K₀ : ℝ) ≤ 4 := by
    have hP_Q : |(K₀ : ℝ) / (K : ℝ) - Q0.trace.re / (K : ℝ)| ≤ 2 * s := by
      rw [hK₀_eq, ← sub_div, ← Complex.sub_re, ← Matrix.trace_sub]
      have h1 := norm_trace_div_le_trL2 hK (P - Q0)
      rw [show (K : ℂ)⁻¹ * (P - Q0).trace = (P - Q0).trace / ((K : ℝ) : ℂ) by
        rw [div_eq_inv_mul, hKcast]] at h1
      have hre := Complex.abs_re_le_norm ((P - Q0).trace / ((K : ℝ) : ℂ))
      rw [Complex.div_ofReal_re] at hre; exact hre.trans (h1.trans htrL2_PQ)
    have hK₀K : |(K₀ : ℝ) / (K : ℝ) - 1 / 3| ≤ 5 * s := by
      have h1 := abs_add_le ((K₀ : ℝ) / (K : ℝ) - Q0.trace.re / (K : ℝ))
        (Q0.trace.re / (K : ℝ) - 1 / 3)
      rw [sub_add_sub_cancel] at h1; linarith [h1, hP_Q, hQ0_tr_approx, hδ_le_s]
    have hs_le : s ≤ 1 / 64 := hs_eq ▸
      (Real.sqrt_le_sqrt (by linarith : δ ≤ (1 / 64 : ℝ) ^ 2)).trans
        (by rw [Real.sqrt_sq (by norm_num)])
    have hK₀K_lb : 1 / 4 ≤ (K₀ : ℝ) / (K : ℝ) := by linarith [(abs_le.mp hK₀K).1, hs_le]
    have hKK₀_ub : (K : ℝ) / (K₀ : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hK₀_pos]; rw [le_div_iff₀ hK_pos] at hK₀K_lb; linarith
    refine ⟨?_, hKK₀_ub⟩
    rw [show (K : ℝ) / (K₀ : ℝ) - 3 = -(3 * ((K : ℝ) / (K₀ : ℝ))) * ((K₀ : ℝ) / (K : ℝ) - 1 / 3) by
      field_simp [hK_pos.ne', hK₀_pos.ne']; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * ((K : ℝ) / (K₀ : ℝ)))]
    linarith [mul_le_mul (show 3 * ((K : ℝ) / (K₀ : ℝ)) ≤ 12 by linarith) hK₀K (abs_nonneg _)
      (by norm_num)]
  have hB_real : ((K₀ : ℂ)⁻¹ * (comp Aj).trace).im = 0 := by
    have htr_r : (comp Aj).trace.im = 0 := by
      have hAh : (comp Aj).IsHermitian := by rw [Matrix.IsHermitian, hcomp_star, hAjh.eq]
      have := congrArg (fun M : Matrix _ _ ℂ ↦ M.trace.im) hAh.eq
      simp [Matrix.trace_conjTranspose] at this; linarith
    rw [hinvK₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, htr_r]; ring
  have hPA_tr : |(P * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re| ≤ (2 * R_b + 1) * s := by
    have h1 : |((P - Q0) * Aj).trace.re / (K : ℝ)| ≤ 2 * R_b * s := by
      have hn := norm_trace_div_le_trL2 hK ((P - Q0) * Aj)
      rw [show (K : ℂ)⁻¹ * ((P - Q0) * Aj).trace = ((P - Q0) * Aj).trace / ((K : ℝ) : ℂ) by
        rw [div_eq_inv_mul, hKcast]] at hn
      have hre := Complex.abs_re_le_norm (((P - Q0) * Aj).trace / ((K : ℝ) : ℂ))
      rw [Complex.div_ofReal_re] at hre
      exact hre.trans (hn.trans (by linarith [trL2_mul_right_bound hK htrL2_PQ hAj_n]))
    rw [show (P * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re =
      ((P - Q0) * Aj).trace.re / (K : ℝ) + ((Q0 * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re) by
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_div]; ring]
    linarith [abs_add_le (((P - Q0) * Aj).trace.re / (K : ℝ))
      ((Q0 * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re), h1, hQ0Aj, hδ_le_s]
  have hAt_tr_eq : ((K₀ : ℂ)⁻¹ * (comp Aj).trace).re =
      ((K : ℝ) / (K₀ : ℝ)) * ((P * Aj).trace.re / (K : ℝ)) := by
    rw [hinvK₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hcomp_tr, Matrix.trace_mul_comm (P * Aj) P, ← Matrix.mul_assoc P P, hP2]
    field_simp [hK_pos.ne', hK₀_pos.ne']
  rw [show (K₀ : ℂ)⁻¹ * (comp Aj).trace - t = (((K₀ : ℂ)⁻¹ * (comp Aj).trace - t).re : ℂ) by
      apply Complex.ext <;> simp [hB_real, ht_real],
    Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, hAt_tr_eq,
    show ((K : ℝ) / (K₀ : ℝ)) * ((P * Aj).trace.re / (K : ℝ)) - t.re =
      ((K : ℝ) / (K₀ : ℝ)) * ((P * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re) +
      ((K : ℝ) / (K₀ : ℝ) - 3) * ((1 / 3 : ℝ) * t.re) by ring]
  have ha : |((K : ℝ) / (K₀ : ℝ)) * ((P * Aj).trace.re / (K : ℝ) - (1 / 3 : ℝ) * t.re)| ≤
      12 * R_b * s := by
    rw [abs_mul, abs_of_pos (div_pos hK_pos hK₀_pos)]
    nlinarith [mul_le_mul hratio_approx.2 hPA_tr (abs_nonneg _) (by norm_num), hR_ge1, hs_pos]
  have hb : |((K : ℝ) / (K₀ : ℝ) - 3) * ((1 / 3 : ℝ) * t.re)| ≤ 20 * R_b * s := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    nlinarith [hratio_approx.1, ht_le, abs_nonneg ((K : ℝ) / (K₀ : ℝ) - 3)]
  exact (abs_add_le _ _).trans (by nlinarith [ha, hb, hR_ge1, hs_pos])

end JordanHelpers

section JordanExtraction

private lemma liftDiag_eq_single {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (i : Fin 3) (X : H₀ →L[ℂ] H₀) : liftDiag i X = mat3LeftCLM (Matrix.single i i X) := rfl

private lemma liftPi_eq_liftDiag {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (i : Fin 3) : liftPi (H₀ := H₀) i = liftDiag i 1 := rfl

private inductive Mat3Tag (d : ℕ) : Type
  | tU1 | tV1 | tU1V1 | tP0U1 | tP0V1
  | tD0b (j : Fin d) | tUb (j : Fin d) | tVb (j : Fin d)
  | tD0U1 (j : Fin d) | tD0V1 (j : Fin d)
  | tD0cp (j k : Fin d) | tD0cm (j k : Fin d) | tD1cm (j k : Fin d)
  | tD0D0 (j k : Fin d) | tUV (j k : Fin d)

private lemma finite_mat3Tag (d : ℕ) : Finite (Mat3Tag d) :=
  Finite.of_injective (f := fun t : Mat3Tag d ↦ match t with
    | .tU1 => Sum.inl (Sum.inl (0 : Fin 5)) | .tV1 => Sum.inl (Sum.inl 1)
    | .tU1V1 => Sum.inl (Sum.inl 2) | .tP0U1 => Sum.inl (Sum.inl 3)
    | .tP0V1 => Sum.inl (Sum.inl 4) | .tD0b j => Sum.inl (Sum.inr ((0 : Fin 5), j))
    | .tUb j => Sum.inl (Sum.inr (1, j)) | .tVb j => Sum.inl (Sum.inr (2, j))
    | .tD0U1 j => Sum.inl (Sum.inr (3, j)) | .tD0V1 j => Sum.inl (Sum.inr (4, j))
    | .tD0cp j k => Sum.inr ((0 : Fin 5), j, k) | .tD0cm j k => Sum.inr (1, j, k)
    | .tD1cm j k => Sum.inr (2, j, k) | .tD0D0 j k => Sum.inr (3, j, k)
    | .tUV j k => Sum.inr (4, j, k))
    (by intro a b h; cases a <;> cases b <;> simp_all)

private lemma jordan_antiprod_bound {K d : ℕ} (hK : 1 ≤ K)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ : H) {δ s : ℝ} (hδ_le_s : δ ≤ s) (hs_eq : s = Real.sqrt δ)
    {M_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Matrix (Fin K) (Fin K) ℂ}
    {O_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → H →L[ℂ] H}
    (hMall_h : ∀ α, (M_all α).IsHermitian)
    (hMall_corr : ∀ α β, |(M_all α * M_all β).trace.re / (K : ℝ) -
      (⟪ξ, (O_all α * O_all β) ξ⟫_ℂ).re| ≤ δ)
    (hΨ_norm : ∀ t, ‖CStarMatrix.ofMatrix (M_all (Sum.inr (Sum.inl t)))‖ ≤
      ‖O_all (Sum.inr (Sum.inl t))‖)
    (hΨ_sq : ∀ t, trL2 (M_all (Sum.inr (Sum.inl t)) * M_all (Sum.inr (Sum.inl t)) -
      M_all (Sum.inr (Sum.inr t))) ≤ δ)
    (hO_sq : ∀ t, O_all (Sum.inr (Sum.inr t)) =
      O_all (Sum.inr (Sum.inl t)) * O_all (Sum.inr (Sum.inl t)))
    {tx ty txy : Mat3Tag d} {m : ℕ}
    (idx : Fin m → Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d) (w : Fin m → ℝ)
    (hsum_T : O_all (Sum.inr (Sum.inl txy)) =
      O_all (Sum.inr (Sum.inl tx)) + O_all (Sum.inr (Sum.inl ty)))
    (hrel : O_all (Sum.inr (Sum.inl tx)) * O_all (Sum.inr (Sum.inl ty)) +
      O_all (Sum.inr (Sum.inl ty)) * O_all (Sum.inr (Sum.inl tx)) =
      ∑ r : Fin m, (w r : ℂ) • O_all (idx r)) :
    trL2 (M_all (Sum.inr (Sum.inl tx)) * M_all (Sum.inr (Sum.inl ty)) +
      M_all (Sum.inr (Sum.inl ty)) * M_all (Sum.inr (Sum.inl tx)) -
      ∑ r : Fin m, (w r : ℂ) • M_all (idx r)) ≤
      (3 * (2 * ‖O_all (Sum.inr (Sum.inl tx))‖ + 2 * ‖O_all (Sum.inr (Sum.inl ty))‖) +
        6 + ∑ r : Fin m, |w r|) * s := by
  let Ψ := fun t ↦ M_all (Sum.inr (Sum.inl t)); let Ψ₂ := fun t ↦ M_all (Sum.inr (Sum.inr t))
  let T := fun t ↦ O_all (Sum.inr (Sum.inl t))
  have hlin_sum : trL2 (Ψ txy - (Ψ tx + Ψ ty)) ≤ 3 * s := by
    let f3 : Fin 3 → Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d :=
      ![Sum.inr (Sum.inl txy), Sum.inr (Sum.inl tx), Sum.inr (Sum.inl ty)]
    let w3 : Fin 3 → ℝ := ![1, -1, -1]
    have hb := frobNormSq_linComb_le_of_eq_zero ξ M_all O_all hMall_h hMall_corr f3 w3
      (by rw [Fin.sum_univ_three]; simp [f3, w3, hsum_T])
    have hM : ∑ r : Fin 3, (w3 r : ℂ) • M_all (f3 r) = Ψ txy - (Ψ tx + Ψ ty) := by
      rw [Fin.sum_univ_three]; simp [f3, w3, Ψ]; abel
    have hw : ∑ r : Fin 3, |w3 r| = 3 := by rw [Fin.sum_univ_three]; simp [w3]; norm_num
    rwa [hM, hw, ← hs_eq] at hb
  have hlin_sq : trL2 (Ψ₂ txy - Ψ₂ tx - Ψ₂ ty - ∑ r : Fin m, (w r : ℂ) • M_all (idx r)) ≤
      (3 + ∑ r : Fin m, |w r|) * s := by
    let idx' := Fin.append ![Sum.inr (Sum.inr txy), Sum.inr (Sum.inr tx), Sum.inr (Sum.inr ty)] idx
    let w' : Fin (3 + m) → ℝ := Fin.append ![1, -1, -1] (fun r ↦ -w r)
    have h0 : ∑ r : Fin (3 + m), (w' r : ℂ) • O_all (idx' r) = 0 := by
      rw [Fin.sum_univ_add]; simp only [idx', w', Fin.append_left, Fin.append_right]
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
        Finset.sum_neg_distrib, hO_sq]
      rw [hsum_T, ← hrel]; noncomm_ring
    have hb := frobNormSq_linComb_le_of_eq_zero ξ M_all O_all hMall_h hMall_corr idx' w' h0
    have hM : ∑ r : Fin (3 + m), (w' r : ℂ) • M_all (idx' r) =
        Ψ₂ txy - Ψ₂ tx - Ψ₂ ty - ∑ r : Fin m, (w r : ℂ) • M_all (idx r) := by
      rw [Fin.sum_univ_add]; simp only [idx', w', Fin.append_left, Fin.append_right]
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul,
        Finset.sum_neg_distrib]
      dsimp [Ψ₂]; abel
    have hw : ∑ r : Fin (3 + m), |w' r| = 3 + ∑ r : Fin m, |w r| := by
      rw [Fin.sum_univ_add]; simp only [w', Fin.append_left, Fin.append_right, abs_neg]
      congr 1; rw [Fin.sum_univ_three]; norm_num
    rwa [hM, hw, ← hs_eq] at hb
  have hnorm_sum : ‖CStarMatrix.ofMatrix (Ψ tx + Ψ ty)‖ ≤ ‖T tx‖ + ‖T ty‖ :=
    (ofMatrix_add_norm_le _ _).trans (add_le_add (hΨ_norm tx) (hΨ_norm ty))
  have hnorm_xy : ‖CStarMatrix.ofMatrix (Ψ txy)‖ ≤ ‖T tx‖ + ‖T ty‖ :=
    (hΨ_norm txy).trans (by dsimp [T]; rw [hsum_T]; exact norm_add_le _ _)
  have hsq_diff :
      trL2 ((Ψ tx + Ψ ty) * (Ψ tx + Ψ ty) - Ψ txy * Ψ txy) ≤ 6 * (‖T tx‖ + ‖T ty‖) * s := by
    rw [show (Ψ tx + Ψ ty) * (Ψ tx + Ψ ty) - Ψ txy * Ψ txy =
      (Ψ tx + Ψ ty) * ((Ψ tx + Ψ ty) - Ψ txy) + ((Ψ tx + Ψ ty) - Ψ txy) * Ψ txy by noncomm_ring]
    have hsub : trL2 ((Ψ tx + Ψ ty) - Ψ txy) ≤ 3 * s := by rw [trL2_sub_comm]; exact hlin_sum
    exact (trL2_add_le hK _ _).trans
      (by linarith [trL2_mul_left_bound hK hnorm_sum hsub, trL2_mul_right_bound hK hsub hnorm_xy])
  change trL2 (Ψ tx * Ψ ty + Ψ ty * Ψ tx - ∑ r : Fin m, (w r : ℂ) • M_all (idx r)) ≤ _
  rw [show Ψ tx * Ψ ty + Ψ ty * Ψ tx - ∑ r : Fin m, (w r : ℂ) • M_all (idx r) =
    ((Ψ tx + Ψ ty) * (Ψ tx + Ψ ty) - Ψ txy * Ψ txy) + (Ψ txy * Ψ txy - Ψ₂ txy) -
    (Ψ tx * Ψ tx - Ψ₂ tx) - (Ψ ty * Ψ ty - Ψ₂ ty) +
    (Ψ₂ txy - Ψ₂ tx - Ψ₂ ty - ∑ r : Fin m, (w r : ℂ) • M_all (idx r)) by noncomm_ring]
  have htri1 := trL2_add_le hK (((Ψ tx + Ψ ty) * (Ψ tx + Ψ ty) - Ψ txy * Ψ txy) +
    (Ψ txy * Ψ txy - Ψ₂ txy) - (Ψ tx * Ψ tx - Ψ₂ tx) - (Ψ ty * Ψ ty - Ψ₂ ty))
    (Ψ₂ txy - Ψ₂ tx - Ψ₂ ty - ∑ r : Fin m, (w r : ℂ) • M_all (idx r))
  have htri2 := trL2_add_sub2_le hK ((Ψ tx + Ψ ty) * (Ψ tx + Ψ ty) - Ψ txy * Ψ txy)
    (Ψ txy * Ψ txy - Ψ₂ txy) (Ψ tx * Ψ tx - Ψ₂ tx) (Ψ ty * Ψ ty - Ψ₂ ty)
  linarith [htri1, htri2, hsq_diff, hΨ_sq txy, hΨ_sq tx, hΨ_sq ty, hlin_sq, hδ_le_s]

private lemma jordan_lin_rel_bound {K K₀ d : ℕ} (hK₀ : 1 ≤ K₀) (hd : 1 ≤ d)
    {M : Type*} [CStarAlgebra M]
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀) {ξ_N : Mat3Hilbert H₀} {δ s : ℝ} (hs_eq : s = Real.sqrt δ)
    {comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ}
    (htrL2_comp' : ∀ X, trL2 (comp X) ≤ 3 * trL2 X)
    {M_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Matrix (Fin K) (Fin K) ℂ}
    {O_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀}
    (hMall_h : ∀ α, (M_all α).IsHermitian)
    (hMall_corr : ∀ α β, |(M_all α * M_all β).trace.re / (K : ℝ) -
      (⟪ξ_N, (O_all α * O_all β) ξ_N⟫_ℂ).re| ≤ δ)
    {b : Fin d → M} {cp cm : Fin d → Fin d → M} {B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    {Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ}
    (hOb : ∀ j, O_all (Sum.inr (Sum.inl (.tD0b j))) = liftDiag 0 (π (b j)))
    (hOcp : ∀ j k, O_all (Sum.inr (Sum.inl (.tD0cp j k))) = liftDiag 0 (π (cp j k)))
    (hOcm : ∀ j k, O_all (Sum.inr (Sum.inl (.tD0cm j k))) = liftDiag 0 (π (cm j k)))
    (hCp : ∀ j k, Cp j k = comp (M_all (Sum.inr (Sum.inl (.tD0cp j k)))))
    (hCm : ∀ j k, Cm j k = comp (M_all (Sum.inr (Sum.inl (.tD0cm j k)))))
    (hBk_eq : ∀ j, j ≠ ⟨0, hd⟩ → B j = comp (M_all (Sum.inr (Sum.inl (.tD0b j)))))
    (hBA0 : trL2 (B ⟨0, hd⟩ - comp (M_all (Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩))))) ≤ 12 * s)
    (cb : Fin d → ℝ) (cpw cmw : Fin d → Fin d → ℝ)
    (hzero : ∑ j : Fin d, (cb j : ℂ) • b j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • cm j k = 0) :
    trL2 (∑ j : Fin d, (cb j : ℂ) • B j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) ≤
      (3 * (∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
        ∑ j : Fin d, ∑ k : Fin d, |cmw j k|) + 12 * |cb ⟨0, hd⟩|) * s := by
  let κ := Fin d ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d)
  let idx : κ → Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d := fun x ↦ match x with
    | Sum.inl j => Sum.inr (Sum.inl (.tD0b j))
    | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl (.tD0cp p.1 p.2))
    | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl (.tD0cm p.1 p.2))
  let w : κ → ℝ := fun x ↦ match x with
    | Sum.inl j => cb j | Sum.inr (Sum.inl p) => cpw p.1 p.2 | Sum.inr (Sum.inr p) => cmw p.1 p.2
  let Atilde : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ :=
    fun j ↦ comp (M_all (Sum.inr (Sum.inl (.tD0b j))))
  have hO_zero : ∑ r : κ, (w r : ℂ) • O_all (idx r) = 0 := by
    have hlift_add (X Y : H₀ →L[ℂ] H₀) : liftDiag 0 (X + Y) = liftDiag 0 X + liftDiag 0 Y := by
      rw [liftDiag_eq_single, liftDiag_eq_single, liftDiag_eq_single, ← mat3LeftCLM_add]; congr 1
      refine Matrix.ext fun r s' ↦ ?_; fin_cases r <;> fin_cases s' <;> simp
    have hlift_smul (c : ℂ) (X : H₀ →L[ℂ] H₀) : liftDiag 0 (c • X) = c • liftDiag 0 X := by
      rw [liftDiag_eq_single, liftDiag_eq_single, ← mat3LeftCLM_smul, Matrix.smul_single]
    have hlift_zero : liftDiag 0 (0 : H₀ →L[ℂ] H₀) = 0 := by
      ext v p; rw [liftDiag_eq_single]; simp [mat3LeftCLM_apply]
    have hlift_sum {α : Type} (S : Finset α) (f : α → H₀ →L[ℂ] H₀) :
        liftDiag 0 (∑ a ∈ S, f a) = ∑ a ∈ S, liftDiag 0 (f a) := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using hlift_zero
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hlift_add, ih]
    rw [show ∑ r : κ, (w r : ℂ) • O_all (idx r) =
      liftDiag 0 (π (∑ j : Fin d, (cb j : ℂ) • b j +
        ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • cp j k +
        ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • cm j k)) by
        simp only [κ, Fintype.sum_sum_type, Fintype.sum_prod_type, idx, w, hOb, hOcp, hOcm]
        rw [map_add, map_add, map_sum, map_sum, map_sum, hlift_add, hlift_add, hlift_sum,
          hlift_sum, hlift_sum]
        simp_rw [map_sum, hlift_sum, map_smul, hlift_smul]; abel, hzero, map_zero, hlift_zero]
  have hlin := frobNormSq_linComb_le_of_eq_zero ξ_N M_all O_all hMall_h hMall_corr idx w hO_zero
  rw [← hs_eq] at hlin
  have hcomp_bd : trL2 (∑ j : Fin d, (cb j : ℂ) • Atilde j +
      ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) ≤
      3 * (∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
        ∑ j : Fin d, ∑ k : Fin d, |cmw j k|) * s := by
    rw [show ∑ j : Fin d, (cb j : ℂ) • Atilde j +
      ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k =
      comp (∑ r : κ, (w r : ℂ) • M_all (idx r)) by
        simp only [κ, Fintype.sum_sum_type, Fintype.sum_prod_type, idx, w, map_add, map_sum,
          map_smul, Atilde, hCp, hCm]; abel]
    rw [show ∑ r : κ, |w r| = ∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
      ∑ j : Fin d, ∑ k : Fin d, |cmw j k| by
        simp only [κ, Fintype.sum_sum_type, Fintype.sum_prod_type, w]; abel] at hlin
    exact (htrL2_comp' _).trans (by linarith)
  have hdiff_bd :
      trL2 ((cb ⟨0, hd⟩ : ℂ) • (B ⟨0, hd⟩ - Atilde ⟨0, hd⟩)) ≤ 12 * |cb ⟨0, hd⟩| * s := by
    rw [trL2_smul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [hBA0, abs_nonneg (cb ⟨0, hd⟩)]
  rw [show ∑ j : Fin d, (cb j : ℂ) • B j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
    ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k =
    (∑ j : Fin d, (cb j : ℂ) • Atilde j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
      ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) +
    (cb ⟨0, hd⟩ : ℂ) • (B ⟨0, hd⟩ - Atilde ⟨0, hd⟩) by
      have hsub : ∑ j : Fin d, (cb j : ℂ) • B j - ∑ j : Fin d, (cb j : ℂ) • Atilde j =
          (cb ⟨0, hd⟩ : ℂ) • (B ⟨0, hd⟩ - Atilde ⟨0, hd⟩) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, hd⟩]
        · rw [smul_sub]
        · intro j _ hj; rw [hBk_eq j hj, sub_self]
        · simp
      rw [← hsub]; abel]
  exact (trL2_add_le hK₀ _ _).trans (by linarith)

private lemma jordan_pwb_bound {K : ℕ} (hK : 1 ≤ K)
    {P Aj W Wb : Matrix (Fin K) (Fin K) ℂ} {R_b s : ℝ}
    (hP2 : P * P = P) (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1)
    (hwn' : ‖CStarMatrix.ofMatrix W‖ ≤ 1)
    (hPAPj : ‖CStarMatrix.ofMatrix (P * Aj * P)‖ ≤ R_b)
    (hA_supp : trL2 (Aj - P * Aj * P) ≤ 12 * R_b * s)
    (hPwP : trL2 (P * W * P) ≤ 27 * s)
    (hW_approx : trL2 (Aj * W + W * Aj - Wb) ≤ 19 * R_b * s) :
    trL2 (P * Wb - (P * Aj * P) * W) ≤ 70 * R_b * s := by
  have hid : P * Wb - (P * Aj * P) * W =
      -P * (Aj * W + W * Aj - Wb) + P * (Aj - P * Aj * P) * W +
      (P * W * P) * (P * Aj * P) + P * W * (Aj - P * Aj * P) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P, hP2, ← Matrix.mul_assoc P P, hP2]; abel
  rw [hid]
  have h1 : trL2 (-P * (Aj * W + W * Aj - Wb)) ≤ 19 * R_b * s := by
    rw [Matrix.neg_mul, trL2_neg]; simpa using trL2_mul_left_bound hK hP_norm hW_approx
  have h2 : trL2 (P * (Aj - P * Aj * P) * W) ≤ 12 * R_b * s := by
    simpa using trL2_mul_right_bound hK (by simpa using trL2_mul_left_bound hK hP_norm hA_supp) hwn'
  have h3 : trL2 ((P * W * P) * (P * Aj * P)) ≤ 27 * R_b * s := by
    have := trL2_mul_right_bound hK hPwP hPAPj; linarith
  have h4 : trL2 (P * W * (Aj - P * Aj * P)) ≤ 12 * R_b * s := by
    have hPwn : ‖CStarMatrix.ofMatrix (P * W)‖ ≤ 1 := by
      simpa using ofMatrix_mul_norm_le hP_norm hwn'
    simpa using trL2_mul_left_bound hK hPwn hA_supp
  exact (trL2_add4_le hK _ _ _ _).trans (by linarith)

private lemma jordan_pw_sym_sq_bound {K d : ℕ} (hK : 1 ≤ K)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ξ : H) {δ s : ℝ}
    (hδ_le_s : δ ≤ s) (hs_eq : s = Real.sqrt δ) {P A0 : Matrix (Fin K) (Fin K) ℂ}
    (hP2 : P * P = P) (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1) (hA0_P : trL2 (A0 - P) ≤ 4 * s)
    {M_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Matrix (Fin K) (Fin K) ℂ}
    {O_all : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → H →L[ℂ] H} (hMall_h : ∀ α, (M_all α).IsHermitian)
    (hMall_corr : ∀ α β, |(M_all α * M_all β).trace.re / (K : ℝ) -
      (⟪ξ, (O_all α * O_all β) ξ⟫_ℂ).re| ≤ δ) (tw : Mat3Tag d)
    (hwn' : ‖CStarMatrix.ofMatrix (M_all (Sum.inr (Sum.inl tw)))‖ ≤ 1)
    (hsq_diff : trL2 (M_all (Sum.inr (Sum.inl tw)) * M_all (Sum.inr (Sum.inl tw)) -
      M_all (Sum.inr (Sum.inr tw))) ≤ δ)
    (hA0w : trL2 (A0 * M_all (Sum.inr (Sum.inl tw)) + M_all (Sum.inr (Sum.inl tw)) * A0 -
      M_all (Sum.inr (Sum.inl tw))) ≤ 19 * s)
    (hO_sq : O_all (Sum.inr (Sum.inr tw)) = O_all (Sum.inl 0) + O_all (Sum.inl 1)) :
    let W := M_all (Sum.inr (Sum.inl tw))
    trL2 (P * W + W * P - W) ≤ 27 * s ∧ trL2 (P * W * P) ≤ 27 * s ∧
    trL2 (W * W - (M_all (Sum.inl 0) + M_all (Sum.inl 1))) ≤ 4 * s := by
  intro W
  have hsym : trL2 (P * W + W * P - W) ≤ 27 * s := by
    rw [show P * W + W * P - W = (A0 * W + W * A0 - W) + (P - A0) * W + W * (P - A0) by
      noncomm_ring]
    have hPA : trL2 (P - A0) ≤ 4 * s := by rw [trL2_sub_comm]; exact hA0_P
    exact (trL2_add3_le hK _ _ _).trans
      (by linarith [trL2_mul_right_bound hK hPA hwn', trL2_mul_left_bound hK hwn' hPA])
  have hPwP : trL2 (P * W * P) ≤ 27 * s := by
    rw [show P * W * P = P * (P * W + W * P - W) * P by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, hP2]; abel]
    simpa using trL2_mul_right_bound hK (by simpa using trL2_mul_left_bound hK hP_norm hsym) hP_norm
  have hsq_Q : trL2 (W * W - (M_all (Sum.inl 0) + M_all (Sum.inl 1))) ≤ 4 * s := by
    let f3 : Fin 3 → Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d := ![Sum.inr (Sum.inr tw), Sum.inl 0, Sum.inl 1]
    let w3 : Fin 3 → ℝ := ![1, -1, -1]
    have hb := frobNormSq_linComb_le_of_eq_zero ξ M_all O_all hMall_h hMall_corr f3 w3
      (by rw [Fin.sum_univ_three]; simp [f3, w3, hO_sq])
    have hM : ∑ r : Fin 3, (w3 r : ℂ) • M_all (f3 r) =
        M_all (Sum.inr (Sum.inr tw)) - (M_all (Sum.inl 0) + M_all (Sum.inl 1)) := by
      rw [Fin.sum_univ_three]; simp [f3, w3]; abel
    have hw : ∑ r : Fin 3, |w3 r| = 3 := by rw [Fin.sum_univ_three]; simp [w3]; norm_num
    rw [hM, hw, ← hs_eq] at hb
    exact (trL2_sub_trans hK _ (M_all (Sum.inr (Sum.inr tw))) _).trans (by linarith)
  exact ⟨hsym, hPwP, hsq_Q⟩

private lemma jordan_A_supp_bound {K : ℕ} (hK : 1 ≤ K)
    {P Q0 Q1 Q2 Aj : Matrix (Fin K) (Fin K) ℂ} {R_b s : ℝ} (hR_ge1 : 1 ≤ R_b) (hs_pos : 0 < s)
    (hPh : P.IsHermitian) (hAjh : Aj.IsHermitian)
    (hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1) (hAj_n : ‖CStarMatrix.ofMatrix Aj‖ ≤ R_b)
    (hQ_sum : Q0 + Q1 + Q2 = 1)
    (htrL2_PQ : trL2 (P - Q0) ≤ 2 * s)
    (hQ1 : trL2 (Q1 * Aj) ≤ 2 * s) (hQ2 : trL2 (Q2 * Aj) ≤ 2 * s) :
    trL2 (Aj - P * Aj * P) ≤ 12 * R_b * s := by
  have h1Q0 : (1 : Matrix (Fin K) (Fin K) ℂ) - Q0 = Q1 + Q2 := by rw [← hQ_sum]; abel
  have h1P : trL2 ((1 - P) * Aj) ≤ 6 * R_b * s := by
    rw [show (1 - P) * Aj = (Q0 - P) * Aj + (Q1 * Aj + Q2 * Aj) by
      rw [← Matrix.add_mul, ← h1Q0, ← Matrix.add_mul]; congr 1; abel]
    have hQP : trL2 (Q0 - P) ≤ 2 * s := by rw [trL2_sub_comm]; exact htrL2_PQ
    have ha := trL2_mul_right_bound hK hQP hAj_n
    exact (trL2_add_le hK _ _).trans (by nlinarith [trL2_add_le hK (Q1 * Aj) (Q2 * Aj)])
  have hR1P : trL2 (Aj * (1 - P)) ≤ 6 * R_b * s := by
    rw [← trL2_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hPh.eq, hAjh.eq]; exact h1P
  rw [show Aj - P * Aj * P = (1 - P) * Aj + P * (Aj * (1 - P)) by noncomm_ring]
  exact (trL2_add_le hK _ _).trans (by linarith [trL2_mul_left_bound hK hP_norm hR1P])

private def mat3TagOp {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {M : Type*} [CStarAlgebra M] (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀)
    {d : ℕ} (b : Fin d → M) (cp cm : Fin d → Fin d → M) :
    Mat3Tag d → Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀
  | .tU1 => liftU01 1 | .tV1 => liftV01 1 | .tU1V1 => liftU01 1 + liftV01 1
  | .tP0U1 => liftPi 0 + liftU01 1 | .tP0V1 => liftPi 0 + liftV01 1
  | .tD0b j => liftDiag 0 (π (b j)) | .tUb j => liftU01 (π (b j)) | .tVb j => liftV01 (π (b j))
  | .tD0U1 j => liftDiag 0 (π (b j)) + liftU01 1 | .tD0V1 j => liftDiag 0 (π (b j)) + liftV01 1
  | .tD0cp j k => liftDiag 0 (π (cp j k)) | .tD0cm j k => liftDiag 0 (π (cm j k))
  | .tD1cm j k => liftDiag 1 (π (cm j k))
  | .tD0D0 j k => liftDiag 0 (π (b j)) + liftDiag 0 (π (b k))
  | .tUV j k => liftU01 (π (b j)) + liftV01 (π (b k))

private lemma mat3TagOp_mem_and_sa {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {M : Type*} [CStarAlgebra M] (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀)
    {d : ℕ} (b : Fin d → M) (cp cm : Fin d → Fin d → M)
    (hb_sa : ∀ j, IsSelfAdjoint (b j)) (hcp_sa : ∀ j k, IsSelfAdjoint (cp j k))
    (hcm_sa : ∀ j k, IsSelfAdjoint (cm j k)) :
    let M₀ : VonNeumannAlgebra H₀ := adjoin (Set.range π)
    let N : VonNeumannAlgebra (Mat3Hilbert H₀) := adjoin {T | ∃ X : Matrix (Fin 3) (Fin 3)
      (H₀ →L[ℂ] H₀), (∀ i j, X i j ∈ M₀) ∧ T = mat3LeftCLM X}
    (∀ i : Fin 3, liftPi (H₀ := H₀) i ∈ N) ∧
    (∀ tag : Mat3Tag d, mat3TagOp π b cp cm tag ∈ N) ∧
    (∀ tag : Mat3Tag d, IsSelfAdjoint (mat3TagOp π b cp cm tag)) := by
  intro M₀ N
  have hmem_M₀ (a : M) : π a ∈ M₀ := subset_adjoin _ ⟨a, rfl⟩
  have hmem_N_mat (X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀)) (hX : ∀ i j, X i j ∈ M₀) :
      mat3LeftCLM X ∈ N := subset_adjoin _ ⟨X, hX, rfl⟩
  have hDiag_mem (i : Fin 3) (a : M) : liftDiag i (π a) ∈ N := hmem_N_mat _ fun r s' ↦ by
    by_cases h : i = r ∧ i = s'
    · rcases h with ⟨rfl, rfl⟩; simpa using hmem_M₀ a
    · simp [h, zero_mem]
  have hPi_mem (i : Fin 3) : liftPi (H₀ := H₀) i ∈ N := by
    rw [liftPi_eq_liftDiag]; simpa [map_one] using hDiag_mem i 1
  have hU01_mem (a : M) : liftU01 (π a) ∈ N := hmem_N_mat _ fun r s' ↦ by
    rw [mat3OffDiag_apply]; split_ifs
    · exact hmem_M₀ a
    · exact star_mem (hmem_M₀ a)
    · exact zero_mem M₀
  have hV01_mem (a : M) : liftV01 (π a) ∈ N := hmem_N_mat _ fun r s' ↦ by
    rw [mat3OffDiag_apply]; split_ifs
    · exact SMulMemClass.smul_mem _ (hmem_M₀ a)
    · exact star_mem (SMulMemClass.smul_mem _ (hmem_M₀ a))
    · exact zero_mem M₀
  have hU1_mem : liftU01 (1 : H₀ →L[ℂ] H₀) ∈ N := by simpa [map_one] using hU01_mem 1
  have hV1_mem : liftV01 (1 : H₀ →L[ℂ] H₀) ∈ N := by simpa [map_one] using hV01_mem 1
  have hU1_sa : IsSelfAdjoint (liftU01 (1 : H₀ →L[ℂ] H₀)) := mat3OffDiag_isSelfAdjoint (by decide) 1
  have hV1_sa : IsSelfAdjoint (liftV01 (1 : H₀ →L[ℂ] H₀)) :=
    mat3OffDiag_isSelfAdjoint (by decide) (Complex.I • 1)
  have hπ_sa {a : M} (ha : IsSelfAdjoint a) : IsSelfAdjoint (π a) := starAlgHom_isSelfAdjoint π ha
  have hboth (tag : Mat3Tag d) :
      mat3TagOp π b cp cm tag ∈ N ∧ IsSelfAdjoint (mat3TagOp π b cp cm tag) := by
    have hDsa (i : Fin 3) {a : M} (ha : IsSelfAdjoint a) : IsSelfAdjoint (liftDiag i (π a)) :=
      liftDiag_sa i (hπ_sa ha)
    have hUsa (a : M) : IsSelfAdjoint (liftU01 (π a)) := mat3OffDiag_isSelfAdjoint (by decide) _
    have hVsa (a : M) : IsSelfAdjoint (liftV01 (π a)) := mat3OffDiag_isSelfAdjoint (by decide) _
    cases tag with
    | tU1 => exact ⟨hU1_mem, hU1_sa⟩
    | tV1 => exact ⟨hV1_mem, hV1_sa⟩
    | tU1V1 => exact ⟨add_mem hU1_mem hV1_mem, hU1_sa.add hV1_sa⟩
    | tP0U1 => exact ⟨add_mem (hPi_mem 0) hU1_mem, (liftDiag_sa 0 (IsSelfAdjoint.one _)).add hU1_sa⟩
    | tP0V1 => exact ⟨add_mem (hPi_mem 0) hV1_mem, (liftDiag_sa 0 (IsSelfAdjoint.one _)).add hV1_sa⟩
    | tD0b j => exact ⟨hDiag_mem 0 (b j), hDsa 0 (hb_sa j)⟩
    | tUb j => exact ⟨hU01_mem (b j), hUsa (b j)⟩
    | tVb j => exact ⟨hV01_mem (b j), hVsa (b j)⟩
    | tD0U1 j => exact ⟨add_mem (hDiag_mem 0 (b j)) hU1_mem, (hDsa 0 (hb_sa j)).add hU1_sa⟩
    | tD0V1 j => exact ⟨add_mem (hDiag_mem 0 (b j)) hV1_mem, (hDsa 0 (hb_sa j)).add hV1_sa⟩
    | tD0cp j k => exact ⟨hDiag_mem 0 (cp j k), hDsa 0 (hcp_sa j k)⟩
    | tD0cm j k => exact ⟨hDiag_mem 0 (cm j k), hDsa 0 (hcm_sa j k)⟩
    | tD1cm j k => exact ⟨hDiag_mem 1 (cm j k), hDsa 1 (hcm_sa j k)⟩
    | tD0D0 j k =>
        exact ⟨add_mem (hDiag_mem 0 (b j)) (hDiag_mem 0 (b k)),
          (hDsa 0 (hb_sa j)).add (hDsa 0 (hb_sa k))⟩
    | tUV j k => exact ⟨add_mem (hU01_mem (b j)) (hV01_mem (b k)), (hUsa (b j)).add (hVsa (b k))⟩
  exact ⟨hPi_mem, fun t ↦ (hboth t).1, fun t ↦ (hboth t).2⟩

private def mat3MAll {K d : ℕ} (Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ)
    (Ψ Ψ₂ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ) :
    Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Matrix (Fin K) (Fin K) ℂ
  | Sum.inl i => Q i
  | Sum.inr (Sum.inl t) => Ψ t
  | Sum.inr (Sum.inr t) => Ψ₂ t

private def mat3OAll {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    {d : ℕ} (T_tag : Mat3Tag d → Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀) :
    Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d → Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀
  | Sum.inl i => liftPi i
  | Sum.inr (Sum.inl t) => T_tag t
  | Sum.inr (Sum.inr t) => T_tag t * T_tag t

private lemma liftPi_mul_self_zero {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] : liftPi (H₀ := H₀) 0 * liftPi 0 = liftPi 0 := by
  have h := isCompletePVMSystem_liftPi (H₀ := H₀)
  rw [CStarAlgebra.isCompletePVMSystem_iff] at h
  exact (h.1 () 0).isIdempotentElem

private lemma liftPi_mul_of_ne {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {i j : Fin 3} (hij : i ≠ j) : liftPi (H₀ := H₀) i * liftPi j = 0 := by
  have h := isCompletePVMSystem_liftPi (H₀ := H₀)
  rw [CStarAlgebra.isCompletePVMSystem_iff] at h
  exact h.2.1 () i j hij

private lemma inner_mat3TraceVector_liftDiag0 {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (ξ₀ : H₀) (T : H₀ →L[ℂ] H₀) :
    ⟪mat3TraceVector ξ₀, liftDiag 0 T (mat3TraceVector ξ₀)⟫_ℂ = (1 / 3 : ℂ) * ⟪ξ₀, T ξ₀⟫_ℂ := by
  rw [liftDiag_eq_single, inner_mat3TraceVector_mat3LeftCLM, Fin.sum_univ_three]
  simp [one_div]

private lemma jordan_compress_and_J
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (M : VonNeumannAlgebra H) (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀) (τ : M →ₚ[ℂ] ℂ) (hτ1 : τ 1 = 1)
    (ξ_N : Mat3Hilbert H₀) (hinner_D0 : ∀ a : M, ⟪ξ_N, liftDiag 0 (π a) ξ_N⟫_ℂ = (1 / 3 : ℂ) * τ a)
    {d : ℕ} (hd : 1 ≤ d) (b : Fin d → M) (cp cm : Fin d → Fin d → M) (hb0 : b ⟨0, hd⟩ = 1)
    (hb_sa : ∀ j, IsSelfAdjoint (b j))
    (hcm_def : ∀ j k, cm j k = ((-Complex.I / 2 : ℂ)) • (b j * b k - b k * b j))
    {δ s R_b : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4096) (hs_eq : s = Real.sqrt δ)
    (hδ_le_s : δ ≤ s) (hR_ge1 : 1 ≤ R_b) (hb_le_R : ∀ j, ‖b j‖ ≤ R_b)
    {K : ℕ} (hK : 1 ≤ K) {Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ}
    {Ψ Ψ₂ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ}
    (hQ_h : ∀ i, (Q i).IsHermitian) (hQ_pos : ∀ i v, 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re)
    (hQ_norm : ∀ i, ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1) (hQ_sum : ∑ i : Fin 3, Q i = 1)
    (hQ_proj : ∀ i, ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ)
    (hQ_corr : ∀ i j, |(Q i * Q j).trace.re / (K : ℝ) -
      (⟪ξ_N, (liftPi (H₀ := H₀) i * liftPi (H₀ := H₀) j) ξ_N⟫_ℂ).re| ≤ δ)
    (hΨ_h' : ∀ x, (Ψ x).IsHermitian ∧ (Ψ₂ x).IsHermitian)
    (hΨ_norm' : ∀ x, ‖CStarMatrix.ofMatrix (Ψ x)‖ ≤ ‖mat3TagOp π b cp cm x‖)
    (hΨ_sq : ∀ x, Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x))) ≤ δ)
    (hMall_h : ∀ α, (mat3MAll Q Ψ Ψ₂ α).IsHermitian)
    (hMall_corr : ∀ α β, |(mat3MAll Q Ψ Ψ₂ α * mat3MAll Q Ψ Ψ₂ β).trace.re / (K : ℝ) -
      (⟪ξ_N, (mat3OAll (mat3TagOp π b cp cm) α *
        mat3OAll (mat3TagOp π b cp cm) β) ξ_N⟫_ℂ).re| ≤ δ) :
    ∃ (K₀ : ℕ) (_ : 1 ≤ K₀) (P : Matrix (Fin K) (Fin K) ℂ)
      (comp : Matrix (Fin K) (Fin K) ℂ →ₗ[ℂ] Matrix (Fin K₀) (Fin K₀) ℂ),
      let u := Ψ .tU1; let v := Ψ .tV1; let A := fun j ↦ Ψ (.tD0b j)
      let J := (Complex.I / 2) • comp (u * v - v * u)
      P.IsHermitian ∧ P * P = P ∧ ‖CStarMatrix.ofMatrix P‖ ≤ 1 ∧ comp P = 1 ∧
      (∀ X, comp (P * X * P) = comp X) ∧ (∀ X, (comp X)ᴴ = comp Xᴴ) ∧
      (∀ X Y, comp X * comp Y = comp (P * X * P * Y * P)) ∧
      (∀ X, (comp X).trace = (P * X * P).trace) ∧
      (∀ X, ‖CStarMatrix.ofMatrix (comp X)‖ ≤ ‖CStarMatrix.ofMatrix X‖) ∧
      (∀ X, trL2 (comp X) ≤ 3 * trL2 X) ∧ (K₀ : ℝ) = P.trace.re ∧ trL2 (P - Q 0) ≤ 2 * s ∧
      |(Q 0).trace.re / (K : ℝ) - 1 / 3| ≤ 3 * δ ∧ trL2 (A ⟨0, hd⟩ - P) ≤ 4 * s ∧
      (∀ j, trL2 (A j - P * A j * P) ≤ 12 * R_b * s) ∧
      (∀ j k, trL2 (P * Ψ (.tD1cm j k) * P) ≤ (2 * R_b ^ 2 + 2) * s) ∧
      J.IsHermitian ∧ ‖CStarMatrix.ofMatrix J‖ ≤ 1 ∧
      trL2 (J - Complex.I • comp (u * v)) ≤ 27 * s ∧
      trL2 (J + Complex.I • comp (v * u)) ≤ 27 * s ∧ trL2 (J * J - 1) ≤ 400 * s ∧
      (∀ j, trL2 (P * Ψ (.tUb j) - (P * A j * P) * u) ≤ 70 * R_b * s) ∧
      (∀ j, trL2 (P * Ψ (.tVb j) - (P * A j * P) * v) ≤ 70 * R_b * s) ∧
      ‖CStarMatrix.ofMatrix u‖ ≤ 1 ∧ ‖CStarMatrix.ofMatrix v‖ ≤ 1 ∧
      (∀ j, ‖CStarMatrix.ofMatrix (A j)‖ ≤ ‖b j‖) ∧
      (∀ r, ‖CStarMatrix.ofMatrix (P * A r * P)‖ ≤ R_b) := by
  classical
  have hs_pos : 0 < s := hs_eq ▸ Real.sqrt_pos.mpr hδ_pos
  have h1_op : ‖(1 : H₀ →L[ℂ] H₀)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hI1_op : ‖(Complex.I • (1 : H₀ →L[ℂ] H₀))‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact h1_op
  have hsqrt2δ : Real.sqrt (2 * δ) ≤ 2 * s := by
    rw [Real.sqrt_mul zero_le_two, hs_eq]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans (by rw [Real.sqrt_sq zero_le_two]))
      (Real.sqrt_nonneg _)
  have hπ_norm (a : M) : ‖π a‖ ≤ ‖a‖ :=
    NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
  have hπ_sa {a : M} (ha : IsSelfAdjoint a) : IsSelfAdjoint (π a) := starAlgHom_isSelfAdjoint π ha
  let T_tag := mat3TagOp π b cp cm; let M_all := mat3MAll Q Ψ Ψ₂; let O_all := mat3OAll T_tag
  have hΨ_sq' (t : Mat3Tag d) : trL2 (Ψ t * Ψ t - Ψ₂ t) ≤ δ := by
    have h := hΨ_sq t; rwa [matrixTracialL2NormSq_ofMatrix hK] at h
  have hQ_le1 (i : Fin 3) (v : Fin K → ℂ) : (star v ⬝ᵥ (Q i *ᵥ v)).re ≤ ∑ r : Fin K, ‖v r‖ ^ 2 := by
    have hsum1 : ∑ j : Fin 3, (star v ⬝ᵥ (Q j *ᵥ v)).re = ∑ r : Fin K, ‖v r‖ ^ 2 := by
      have h1 : ∑ j : Fin 3, star v ⬝ᵥ (Q j *ᵥ v) = star v ⬝ᵥ v := by
        rw [← dotProduct_sum, ← Matrix.sum_mulVec, hQ_sum, Matrix.one_mulVec]
      rw [← Complex.re_sum, h1, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Pi.star_apply, re_star_mul_self]
    rw [← hsum1]; exact Finset.single_le_sum (fun j _ ↦ hQ_pos j v) (Finset.mem_univ i)
  have hQ0_tr_approx : |(Q 0).trace.re / (K : ℝ) - 1 / 3| ≤ 3 * δ := by
    have hQ0_eq : (Q 0).trace.re / (K : ℝ) = ∑ j : Fin 3, (Q 0 * Q j).trace.re / (K : ℝ) := by
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hQ_sum,
        Matrix.mul_one]
    have hP0_eq : (1 / 3 : ℝ) =
        ∑ j : Fin 3, (⟪ξ_N, (liftPi (H₀ := H₀) 0 * liftPi (H₀ := H₀) j) ξ_N⟫_ℂ).re := by
      rw [Fin.sum_univ_three, liftPi_mul_self_zero,
        liftPi_mul_of_ne (i := 0) (j := 1) (by decide),
        liftPi_mul_of_ne (i := 0) (j := 2) (by decide)]
      have h1 : liftPi (H₀ := H₀) 0 = liftDiag 0 (π 1) := by rw [liftPi_eq_liftDiag, map_one]
      rw [h1, hinner_D0, hτ1]; norm_num
    rw [hQ0_eq, hP0_eq, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hQ_corr 0 j).trans (by simp))
  have hQ0_lb : 1 / 4 ≤ (Q 0).trace.re / (K : ℝ) := by linarith [(abs_le.mp hQ0_tr_approx).1]
  obtain ⟨K₀, hK₀, P, comp, hPh, hP2, hcomp_P, hcomp_PMP, hcomp_star, hcomp_mul, hcomp_tr,
    hcomp_frob, hcomp_norm, hPQ_frob, hK₀_eq, hratio⟩ :=
    spectral_proj_compress hK (hQ_h 0) (hQ_pos 0) (hQ_le1 0) (by linarith) (hQ_proj 0) hQ0_lb
  have hP_norm : ‖CStarMatrix.ofMatrix P‖ ≤ 1 := cstarMatrix_norm_le_one_of_proj hPh hP2
  have htrL2_PQ : trL2 (P - Q 0) ≤ 2 * s := (Real.sqrt_le_sqrt hPQ_frob).trans hsqrt2δ
  have htrL2_comp' (X : Matrix (Fin K) (Fin K) ℂ) : trL2 (comp X) ≤ 3 * trL2 X := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀
    have hstep : trL2 (comp X) ≤ 3 * trL2 (P * X * P) := by
      rw [trL2_def, trL2_def, hcomp_frob, show frobNormSq (P * X * P) / (K₀ : ℝ) =
        ((K : ℝ) / (K₀ : ℝ)) * (frobNormSq (P * X * P) / (K : ℝ)) by
          field_simp [hK_pos.ne', hK₀_pos.ne'], Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt (by linarith : (K : ℝ) / (K₀ : ℝ) ≤ 3 ^ 2)).trans
          (by rw [Real.sqrt_sq (by norm_num)])) (Real.sqrt_nonneg _)
    have h1 : trL2 (P * X) ≤ trL2 X := by
      simpa using trL2_mul_left_bound hK hP_norm (le_refl (trL2 X))
    have h2 : trL2 (P * X * P) ≤ trL2 X := by
      simpa using trL2_mul_right_bound hK h1 hP_norm
    linarith
  let u := Ψ .tU1; let v := Ψ .tV1; let A := fun j ↦ Ψ (.tD0b j)
  have hu_norm : ‖CStarMatrix.ofMatrix u‖ ≤ 1 :=
    (hΨ_norm' .tU1).trans ((norm_mat3OffDiag_le (by decide) _).trans h1_op)
  have hv_norm : ‖CStarMatrix.ofMatrix v‖ ≤ 1 :=
    (hΨ_norm' .tV1).trans ((norm_mat3OffDiag_le (by decide) _).trans hI1_op)
  have hA_norm (j : Fin d) : ‖CStarMatrix.ofMatrix (A j)‖ ≤ ‖b j‖ :=
    (hΨ_norm' (.tD0b j)).trans ((norm_liftDiag_le 0 _).trans (hπ_norm (b j)))
  have hPAP_norm (r : Fin d) : ‖CStarMatrix.ofMatrix (P * A r * P)‖ ≤ R_b := by
    have h1 := ofMatrix_mul_norm_le hP_norm ((hA_norm r).trans (hb_le_R r))
    simpa using ofMatrix_mul_norm_le h1 hP_norm
  have hA0_P : trL2 (A ⟨0, hd⟩ - P) ≤ 4 * s := by
    have hA0_Q0 : trL2 (A ⟨0, hd⟩ - Q 0) ≤ 2 * s := by
      let f2 : Fin 2 → Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d :=
        ![Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩)), Sum.inl 0]
      let w2 : Fin 2 → ℝ := ![1, -1]
      have h0 : ∑ r : Fin 2, (w2 r : ℂ) • O_all (f2 r) = 0 := by
        rw [Fin.sum_univ_two]; change ((1 : ℝ) : ℂ) • liftDiag 0 (π (b ⟨0, hd⟩)) +
          ((-1 : ℝ) : ℂ) • liftPi 0 = 0
        rw [hb0, map_one, liftPi_eq_liftDiag]; simp
      have hb := frobNormSq_linComb_le_of_eq_zero ξ_N M_all O_all hMall_h hMall_corr f2 w2 h0
      have hM : ∑ r : Fin 2, (w2 r : ℂ) • M_all (f2 r) = A ⟨0, hd⟩ - Q 0 := by
        rw [Fin.sum_univ_two]; simp [f2, w2, M_all, mat3MAll, A]; abel
      have hw : ∑ r : Fin 2, |w2 r| = 2 := by rw [Fin.sum_univ_two]; simp [w2]; norm_num
      rwa [hM, hw, ← hs_eq] at hb
    exact (trL2_sub_trans hK _ (Q 0) _).trans (by rw [trL2_sub_comm (Q 0) P]; linarith)
  have hA_supp (j : Fin d) : trL2 (A j - P * A j * P) ≤ 12 * R_b * s :=
    jordan_A_supp_bound hK hR_ge1 hs_pos hPh (hΨ_h' (.tD0b j)).1 hP_norm
      ((hA_norm j).trans (hb_le_R j)) (by simpa [Fin.sum_univ_three] using hQ_sum) htrL2_PQ
      ((frobNormSq_mul_le_of_ortho hK ξ_N (hQ_h 1) (hQ_pos 1) (hQ_le1 1) (hQ_norm 1)
        (hΨ_h' (.tD0b j)).1 (hΨ_sq (.tD0b j)) (hMall_corr (Sum.inl 1) (Sum.inr (Sum.inr (.tD0b j))))
        (liftPi_mul_liftDiag_eq_zero (by decide) _)).trans hsqrt2δ)
      ((frobNormSq_mul_le_of_ortho hK ξ_N (hQ_h 2) (hQ_pos 2) (hQ_le1 2) (hQ_norm 2)
        (hΨ_h' (.tD0b j)).1 (hΨ_sq (.tD0b j)) (hMall_corr (Sum.inl 2) (Sum.inr (Sum.inr (.tD0b j))))
        (liftPi_mul_liftDiag_eq_zero (by decide) _)).trans hsqrt2δ)
  have hD1_supp (j k : Fin d) : trL2 (P * Ψ (.tD1cm j k) * P) ≤ (2 * R_b ^ 2 + 2) * s := by
    have hQ0 : trL2 (Q 0 * Ψ (.tD1cm j k)) ≤ 2 * s :=
      (frobNormSq_mul_le_of_ortho hK ξ_N (hQ_h 0) (hQ_pos 0) (hQ_le1 0) (hQ_norm 0)
        (hΨ_h' (.tD1cm j k)).1 (hΨ_sq (.tD1cm j k))
        (hMall_corr (Sum.inl 0) (Sum.inr (Sum.inr (.tD1cm j k))))
        (liftPi_mul_liftDiag_eq_zero (by decide) _)).trans hsqrt2δ
    have hcm_n : ‖cm j k‖ ≤ R_b ^ 2 := by
      rw [hcm_def, norm_smul, show ‖-Complex.I / 2‖ = 1 / 2 by simp]
      have h1 : ‖b j * b k - b k * b j‖ ≤ 2 * R_b ^ 2 :=
        (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
          (by nlinarith [hb_le_R j, hb_le_R k, norm_nonneg (b j), norm_nonneg (b k)]))
      linarith
    have hnorm_D1 : ‖CStarMatrix.ofMatrix (Ψ (.tD1cm j k))‖ ≤ R_b ^ 2 :=
      (hΨ_norm' (.tD1cm j k)).trans ((norm_liftDiag_le 1 _).trans ((hπ_norm _).trans hcm_n))
    have hP_left : trL2 (P * Ψ (.tD1cm j k)) ≤ (2 * R_b ^ 2 + 2) * s := by
      rw [show P * Ψ (.tD1cm j k) = (P - Q 0) * Ψ (.tD1cm j k) + Q 0 * Ψ (.tD1cm j k) by
        noncomm_ring]
      exact (trL2_add_le hK _ _).trans (by linarith [trL2_mul_right_bound hK htrL2_PQ hnorm_D1])
    simpa using trL2_mul_right_bound hK hP_left hP_norm
  have hjordan := @jordan_antiprod_bound K d hK _ _ _ ξ_N δ s hδ_le_s hs_eq M_all O_all
    hMall_h hMall_corr hΨ_norm' hΨ_sq' (fun _ ↦ rfl)
  have hU1n : ‖O_all (Sum.inr (Sum.inl .tU1))‖ ≤ 1 :=
    (norm_mat3OffDiag_le (by decide) _).trans h1_op
  have hV1n : ‖O_all (Sum.inr (Sum.inl .tV1))‖ ≤ 1 :=
    (norm_mat3OffDiag_le (by decide) _).trans hI1_op
  have hP0n : ‖O_all (Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩)))‖ ≤ 1 :=
    (norm_liftDiag_le 0 _).trans (by rw [hb0, map_one]; exact h1_op)
  have hD0n (r : Fin d) : ‖O_all (Sum.inr (Sum.inl (.tD0b r)))‖ ≤ R_b :=
    (norm_liftDiag_le 0 _).trans ((hπ_norm _).trans (hb_le_R r))
  have huv_anti : trL2 (u * v + v * u) ≤ 18 * s := by
    have h := hjordan (tx := .tU1) (ty := .tV1) (txy := .tU1V1) (m := 0)
      Fin.elim0 Fin.elim0 rfl (by
        rw [Finset.univ_eq_empty, Finset.sum_empty]; exact liftU01_anti_liftV01_one)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hU1n, hV1n]) hs_pos.le)
  have hW_sym {tw tp : Mat3Tag d} (hsum : O_all (Sum.inr (Sum.inl tp)) =
      O_all (Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩))) + O_all (Sum.inr (Sum.inl tw)))
      (hrel : O_all (Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩))) * O_all (Sum.inr (Sum.inl tw)) +
        O_all (Sum.inr (Sum.inl tw)) * O_all (Sum.inr (Sum.inl (.tD0b ⟨0, hd⟩))) =
        O_all (Sum.inr (Sum.inl tw))) (hWn : ‖O_all (Sum.inr (Sum.inl tw))‖ ≤ 1) :
      trL2 (A ⟨0, hd⟩ * Ψ tw + Ψ tw * A ⟨0, hd⟩ - Ψ tw) ≤ 19 * s := by
    have h := hjordan (tx := .tD0b ⟨0, hd⟩) (ty := tw) (txy := tp) (m := 1)
      (fun _ ↦ Sum.inr (Sum.inl tw)) (fun _ ↦ 1) hsum (by simpa [Fin.sum_univ_one] using hrel)
    simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, abs_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hP0n, hWn]) hs_pos.le)
  have hU1_sym : trL2 (A ⟨0, hd⟩ * u + u * A ⟨0, hd⟩ - u) ≤ 19 * s :=
    hW_sym (tp := .tP0U1)
      (by change liftPi 0 + liftU01 1 = liftDiag 0 (π (b ⟨0, hd⟩)) + liftU01 1
          rw [hb0, map_one, liftPi_eq_liftDiag])
      (by change liftDiag 0 (π (b ⟨0, hd⟩)) * liftU01 1 +
            liftU01 1 * liftDiag 0 (π (b ⟨0, hd⟩)) = liftU01 1
          rw [hb0, map_one]; exact liftD0_jordan_U1 (H₀ := H₀) (IsSelfAdjoint.one _)) hU1n
  have hV1_sym : trL2 (A ⟨0, hd⟩ * v + v * A ⟨0, hd⟩ - v) ≤ 19 * s :=
    hW_sym (tp := .tP0V1)
      (by change liftPi 0 + liftV01 1 = liftDiag 0 (π (b ⟨0, hd⟩)) + liftV01 1
          rw [hb0, map_one, liftPi_eq_liftDiag])
      (by change liftDiag 0 (π (b ⟨0, hd⟩)) * liftV01 1 +
            liftV01 1 * liftDiag 0 (π (b ⟨0, hd⟩)) = liftV01 1
          rw [hb0, map_one]; exact liftD0_jordan_V1 (H₀ := H₀) (IsSelfAdjoint.one _)) hV1n
  obtain ⟨_, hPuP, hu2_Q⟩ := jordan_pw_sym_sq_bound hK ξ_N hδ_le_s hs_eq hP2 hP_norm hA0_P
    hMall_h hMall_corr .tU1 hu_norm (hΨ_sq' .tU1) hU1_sym liftU01_sq_one
  obtain ⟨hPv_sym, hPvP, hv2_Q⟩ := jordan_pw_sym_sq_bound hK ξ_N hδ_le_s hs_eq hP2 hP_norm hA0_P
    hMall_h hMall_corr .tV1 hv_norm (hΨ_sq' .tV1) hV1_sym liftV01_sq_one
  have hPQ01 : trL2 (P * (Q 0 + Q 1) - P) ≤ 5 * s := by
    have hQ0Q1 : trL2 (Q 0 * Q 1) ≤ s := by
      have hle := frobNormSq_mul_le_trace_pos_pos (hQ_h 0) (hQ_pos 0) (hQ_le1 0)
        (hQ_h 1) (hQ_pos 1) (hQ_le1 1)
      have hc := hQ_corr 0 1; rw [liftPi_mul_of_ne (i := 0) (j := 1) (by decide)] at hc
      simp only [zero_apply, inner_zero_right, Complex.zero_re, sub_zero] at hc
      rw [hs_eq]; exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hle
        (Nat.cast_pos.mpr hK).le).trans ((le_abs_self _).trans hc))
    have hPQ1 : trL2 (P * Q 1) ≤ 3 * s := by
      rw [show P * Q 1 = (P - Q 0) * Q 1 + Q 0 * Q 1 by noncomm_ring]
      exact (trL2_add_le hK _ _).trans (by linarith [trL2_mul_right_bound hK htrL2_PQ (hQ_norm 1)])
    rw [show P * (Q 0 + Q 1) - P = P * (Q 0 - P) + P * Q 1 by
      rw [Matrix.mul_add, Matrix.mul_sub, hP2]; abel]
    have hQP : trL2 (Q 0 - P) ≤ 2 * s := by rw [trL2_sub_comm]; exact htrL2_PQ
    exact (trL2_add_le hK _ _).trans (by linarith [trL2_mul_left_bound hK hP_norm hQP])
  obtain ⟨hJh, hJ_norm, hJ_Iuv, hJ_Ivu, hJ2⟩ := jordan_J_sq_bounds hK hK₀ hs_pos hP2 hP_norm hcomp_P
    hcomp_star hcomp_mul hcomp_norm htrL2_comp' (hΨ_h' .tU1).1 (hΨ_h' .tV1).1 hu_norm hv_norm
    huv_anti hPuP hPv_sym hu2_Q hv2_Q hPQ01
  have hPWb {tw : Mat3Tag d} {tb tsum : Fin d → Mat3Tag d}
      (hwn : ‖CStarMatrix.ofMatrix (Ψ tw)‖ ≤ 1) (hWn : ‖O_all (Sum.inr (Sum.inl tw))‖ ≤ 1)
      (hPwP : trL2 (P * Ψ tw * P) ≤ 27 * s) (hsum : ∀ j, O_all (Sum.inr (Sum.inl (tsum j))) =
        O_all (Sum.inr (Sum.inl (.tD0b j))) + O_all (Sum.inr (Sum.inl tw)))
      (hrel : ∀ j, O_all (Sum.inr (Sum.inl (.tD0b j))) * O_all (Sum.inr (Sum.inl tw)) +
        O_all (Sum.inr (Sum.inl tw)) * O_all (Sum.inr (Sum.inl (.tD0b j))) =
        O_all (Sum.inr (Sum.inl (tb j)))) (j : Fin d) :
      trL2 (P * Ψ (tb j) - (P * A j * P) * Ψ tw) ≤ 70 * R_b * s := by
    have hj := hjordan (tx := .tD0b j) (ty := tw) (txy := tsum j) (m := 1)
      (fun _ ↦ Sum.inr (Sum.inl (tb j))) (fun _ ↦ 1) (hsum j)
      (by simpa [Fin.sum_univ_one] using hrel j)
    simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, abs_one] at hj
    exact jordan_pwb_bound hK hP2 hP_norm hwn (hPAP_norm j) (hA_supp j) hPwP
      (hj.trans (mul_le_mul_of_nonneg_right (by linarith [hD0n j, hWn, hR_ge1]) hs_pos.le))
  exact ⟨K₀, hK₀, P, comp, hPh, hP2, hP_norm, hcomp_P, hcomp_PMP, hcomp_star, hcomp_mul, hcomp_tr,
    hcomp_norm, htrL2_comp', hK₀_eq, htrL2_PQ, hQ0_tr_approx, hA0_P, hA_supp, hD1_supp, hJh,
    hJ_norm, hJ_Iuv, hJ_Ivu, hJ2,
    hPWb (tsum := .tD0U1) hu_norm hU1n hPuP (fun _ ↦ rfl)
      (fun j ↦ liftD0_jordan_U1 (hπ_sa (hb_sa j))),
    hPWb (tsum := .tD0V1) hv_norm hV1n hPvP (fun _ ↦ rfl)
      (fun j ↦ liftD0_jordan_V1 (hπ_sa (hb_sa j))), hu_norm, hv_norm, hA_norm, hPAP_norm⟩

private lemma jordan_microstate_extract
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (M : VonNeumannAlgebra H) (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀) (τ : M →ₚ[ℂ] ℂ) (hτ1 : τ 1 = 1)
    (ξ₀ : H₀) (hξ₀ : ‖ξ₀‖ = 1) (hinner₀ : ∀ a : M, ⟪ξ₀, π a ξ₀⟫_ℂ = τ a)
    (ξ_N : Mat3Hilbert H₀) (hinner_D0 : ∀ a : M, ⟪ξ_N, liftDiag 0 (π a) ξ_N⟫_ℂ = (1 / 3 : ℂ) * τ a)
    {d : ℕ} (hd : 1 ≤ d) (b : Fin d → M) (cp cm : Fin d → Fin d → M) (hb0 : b ⟨0, hd⟩ = 1)
    (hb_sa : ∀ j, IsSelfAdjoint (b j))
    (hcp_def : ∀ j k, cp j k = ((1 / 2 : ℝ) : ℂ) • (b j * b k + b k * b j))
    (hcm_def : ∀ j k, cm j k = ((-Complex.I / 2 : ℂ)) • (b j * b k - b k * b j))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 128)
    {K : ℕ} (hK : 1 ≤ K) {Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ}
    {Ψ Ψ₂ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ}
    (hQ_h : ∀ i, (Q i).IsHermitian) (hQ_pos : ∀ i v, 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re)
    (hQ_norm : ∀ i, ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1) (hQ_sum : ∑ i : Fin 3, Q i = 1)
    (hQ_proj : ∀ i, ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ / 32)
    (hQ_corr : ∀ i j, |(Q i * Q j).trace.re / (K : ℝ) -
      (⟪ξ_N, (liftPi (H₀ := H₀) i * liftPi (H₀ := H₀) j) ξ_N⟫_ℂ).re| ≤ δ / 32)
    (hΨ_h' : ∀ x, (Ψ x).IsHermitian ∧ (Ψ₂ x).IsHermitian)
    (hΨ_norm' : ∀ x, ‖CStarMatrix.ofMatrix (Ψ x)‖ ≤ ‖mat3TagOp π b cp cm x‖)
    (hΨ_sq : ∀ x, Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x))) ≤
      δ / 32)
    (hMall_corr : ∀ α β, |(mat3MAll Q Ψ Ψ₂ α * mat3MAll Q Ψ Ψ₂ β).trace.re / (K : ℝ) -
      (⟪ξ_N, (mat3OAll (mat3TagOp π b cp cm) α *
        mat3OAll (mat3TagOp π b cp cm) β) ξ_N⟫_ℂ).re| ≤ δ / 32) :
    let R_b : ℝ := 1 + ∑ j : Fin d, ‖b j‖; let s_out : ℝ := Real.sqrt δ
    ∃ (K₀ : ℕ) (_ : 1 ≤ K₀) (B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ)
      (Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ) (J : Matrix (Fin K₀) (Fin K₀) ℂ),
      B ⟨0, hd⟩ = 1 ∧ (∀ j, (B j).IsHermitian) ∧
      (∀ j, ‖CStarMatrix.ofMatrix (B j)‖ ≤ ‖b j‖) ∧ J.IsHermitian ∧
      ‖CStarMatrix.ofMatrix J‖ ≤ 1 ∧ trL2 (J * J - 1) ≤ 400 * s_out ∧
      (∀ j, trL2 (J * B j - B j * J) ≤ 1000 * R_b ^ 2 * s_out) ∧
      (∀ j k, trL2 ((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) ≤ 400 * R_b ^ 2 * s_out) ∧
      (∀ j k, trL2 ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))) ≤
        3200 * R_b ^ 3 * s_out) ∧
      (∀ j, ‖(K₀ : ℂ)⁻¹ * (B j).trace - τ (b j)‖ ≤ 40 * R_b * s_out) ∧
      (∀ (cb : Fin d → ℝ) (cpw cmw : Fin d → Fin d → ℝ),
        (∑ j : Fin d, (cb j : ℂ) • b j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • cp j k +
          ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • cm j k = 0) →
        trL2 (∑ j : Fin d, (cb j : ℂ) • B j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
          ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) ≤
          (3 * (∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
            ∑ j : Fin d, ∑ k : Fin d, |cmw j k|) + 12 * |cb ⟨0, hd⟩|) * s_out) := by
  classical
  intro R_b s_out
  let δ' : ℝ := δ / 32; let s : ℝ := Real.sqrt δ'
  have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
  have hδ'_le : δ' ≤ 1 / 4096 := by dsimp [δ']; linarith
  have hs_le_out : s ≤ s_out / 4 :=
    (Real.sqrt_le_sqrt (by dsimp [δ']; linarith : δ' ≤ δ / 16)).trans (by
      rw [Real.sqrt_div hδ_pos.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hR_ge1 : 1 ≤ R_b := by
    have : 0 ≤ ∑ j : Fin d, ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hb_le_R (j : Fin d) : ‖b j‖ ≤ R_b := by
    linarith [Finset.single_le_sum (f := fun k : Fin d ↦ ‖b k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ'_pos
  have hδ_le_s : δ' ≤ s := by
    have hs1 : s ≤ 1 := (Real.sqrt_le_sqrt (by linarith : δ' ≤ 1)).trans (by rw [Real.sqrt_one])
    have := mul_le_mul_of_nonneg_left hs1 hs_pos.le
    rwa [Real.mul_self_sqrt hδ'_pos.le, mul_one] at this
  have hπ_norm (a : M) : ‖π a‖ ≤ ‖a‖ :=
    NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a
  have hπ_sa {a : M} (ha : IsSelfAdjoint a) : IsSelfAdjoint (π a) := starAlgHom_isSelfAdjoint π ha
  let T_tag := mat3TagOp π b cp cm; let M_all := mat3MAll Q Ψ Ψ₂; let O_all := mat3OAll T_tag
  have hΨ_sq' (t : Mat3Tag d) : trL2 (Ψ t * Ψ t - Ψ₂ t) ≤ δ' := by
    have h := hΨ_sq t; rwa [matrixTracialL2NormSq_ofMatrix hK] at h
  have hMall_h : ∀ idx : Fin 3 ⊕ Mat3Tag d ⊕ Mat3Tag d, (M_all idx).IsHermitian
    | Sum.inl i => hQ_h i | Sum.inr (Sum.inl t) => (hΨ_h' t).1 | Sum.inr (Sum.inr t) => (hΨ_h' t).2
  obtain ⟨K₀, hK₀, P, comp, hPh, hP2, hP_norm, hcomp_P, hcomp_PMP, hcomp_star, hcomp_mul, hcomp_tr,
    hcomp_norm, htrL2_comp', hK₀_eq, htrL2_PQ, hQ0_tr_approx, hA0_P, hA_supp, hD1_supp, hJh,
    hJ_norm, hJ_Iuv, hJ_Ivu, hJ2, hPUb, hPVb, hu_norm, hv_norm, hA_norm, hPAP_norm⟩ :=
    jordan_compress_and_J M π τ hτ1 ξ_N hinner_D0 hd b cp cm hb0 hb_sa hcm_def
      hδ'_pos hδ'_le rfl hδ_le_s hR_ge1 hb_le_R hK hQ_h hQ_pos hQ_norm hQ_sum hQ_proj hQ_corr hΨ_h'
      hΨ_norm' hΨ_sq hMall_h hMall_corr
  let u := Ψ .tU1; let v := Ψ .tV1; let A := fun j ↦ Ψ (.tD0b j)
  let Atilde := fun j ↦ comp (A j); let B := fun j ↦ if j = ⟨0, hd⟩ then 1 else Atilde j
  let Cp := fun j k ↦ comp (Ψ (.tD0cp j k)); let Cm := fun j k ↦ comp (Ψ (.tD0cm j k))
  let J := (Complex.I / 2) • comp (u * v - v * u)
  have hAt_n (r : Fin d) : ‖CStarMatrix.ofMatrix (Atilde r)‖ ≤ R_b :=
    (hcomp_norm _).trans ((hA_norm r).trans (hb_le_R r))
  have hB0 : B ⟨0, hd⟩ = 1 := by simp [B]
  have hBh (j : Fin d) : (B j).IsHermitian := by
    dsimp [B]; split_ifs
    · exact Matrix.isHermitian_one
    · rw [Matrix.IsHermitian, hcomp_star, (hΨ_h' (.tD0b j)).1.eq]
  have hB_norm (j : Fin d) : ‖CStarMatrix.ofMatrix (B j)‖ ≤ ‖b j‖ := by
    dsimp [B]; split_ifs with h
    · subst h; rw [hb0]
      have h1M : (1 : ℝ) ≤ ‖(1 : M)‖ := by
        have hne : (1 : M) ≠ 0 := fun h0 ↦ by
          have := hτ1; rw [h0, map_zero] at this; exact zero_ne_one this
        have h1sq : ‖(1 : M)‖ * ‖(1 : M)‖ ≥ ‖(1 : M)‖ := by simpa using norm_mul_le (1 : M) 1
        nlinarith [norm_pos_iff.mpr hne]
      exact ofMatrix_one_norm_le.trans h1M
    · exact (hcomp_norm (A j)).trans (hA_norm j)
  have hBA (j : Fin d) : trL2 (B j - Atilde j) ≤ 12 * s := by
    dsimp [B]; split_ifs with h
    · subst h; rw [← hcomp_P, ← map_sub]
      exact (htrL2_comp' _).trans (by rw [trL2_sub_comm]; linarith [hA0_P])
    · rw [sub_self, trL2_zero]; positivity
  have hjordan := @jordan_antiprod_bound K d hK _ _ _ ξ_N δ' s hδ_le_s rfl M_all O_all
    hMall_h hMall_corr hΨ_norm' hΨ_sq' (fun _ ↦ rfl)
  have hCp_approx (j k : Fin d) :
      trL2 ((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) ≤ 400 * R_b ^ 2 * s := by
    have hj := hjordan (tx := .tD0b j) (ty := .tD0b k) (txy := .tD0D0 j k) (m := 1)
      (fun _ ↦ Sum.inr (Sum.inl (.tD0cp j k))) (fun _ ↦ 2) rfl
      (by
        rw [Fin.sum_univ_one]
        change liftDiag 0 (π (b j)) * liftDiag 0 (π (b k)) +
          liftDiag 0 (π (b k)) * liftDiag 0 (π (b j)) = ((2 : ℝ) : ℂ) • liftDiag 0 (π (cp j k))
        rw [liftD0_jordan_D0, liftDiag_eq_single, liftDiag_eq_single, ← mat3LeftCLM_smul]; congr 1
        rw [hcp_def, map_smul, map_add, map_mul, map_mul, Matrix.smul_single, smul_smul]; norm_num)
    simp only [Fin.sum_univ_one, abs_of_pos (zero_lt_two (α := ℝ))] at hj
    have hD0n (r : Fin d) : ‖O_all (Sum.inr (Sum.inl (.tD0b r)))‖ ≤ R_b :=
      (norm_liftDiag_le 0 _).trans ((hπ_norm _).trans (hb_le_R r))
    exact jordan_Cp_bound hK hK₀ hR_ge1 hs_pos hP2 hP_norm hcomp_PMP hcomp_mul htrL2_comp'
      (fun r ↦ (hA_norm r).trans (hb_le_R r)) hAt_n (fun r ↦ (hB_norm r).trans (hb_le_R r))
      hBA hA_supp
      (hj.trans (mul_le_mul_of_nonneg_right (by linarith [hD0n j, hD0n k, hR_ge1]) hs_pos.le))
  have hLie_raw (j k : Fin d) :
      trL2 ((2 : ℂ) • Cm j k -
        ((-Complex.I) • (Atilde j * J * Atilde k) + Complex.I • (Atilde k * J * Atilde j))) ≤
        990 * R_b ^ 2 * s := by
    have hj := hjordan (tx := .tUb j) (ty := .tVb k) (txy := .tUV j k) (m := 2)
      ![Sum.inr (Sum.inl (.tD0cm j k)), Sum.inr (Sum.inl (.tD1cm j k))] ![2, -2] rfl
      (by
        rw [Fin.sum_univ_two]
        change liftU01 (π (b j)) * liftV01 (π (b k)) + liftV01 (π (b k)) * liftU01 (π (b j)) =
          ((2 : ℝ) : ℂ) • liftDiag 0 (π (cm j k)) + ((-2 : ℝ) : ℂ) • liftDiag 1 (π (cm j k))
        rw [liftU01_jordan_V01 (hπ_sa (hb_sa j)) (hπ_sa (hb_sa k))]
        have hcm_eq : ((2 : ℝ) : ℂ) • π (cm j k) =
            (-Complex.I) • (π (b j) * π (b k) - π (b k) * π (b j)) := by
          rw [hcm_def, map_smul, map_sub, map_mul, map_mul, smul_smul]; congr 1; push_cast; ring
        have hcm_eq2 : ((-2 : ℝ) : ℂ) • π (cm j k) =
            -((-Complex.I) • (π (b j) * π (b k) - π (b k) * π (b j))) := by
          rw [show ((-2 : ℝ) : ℂ) = -((2 : ℝ) : ℂ) by norm_num, neg_smul, hcm_eq]
        rw [liftDiag_eq_single, liftDiag_eq_single, liftDiag_eq_single, liftDiag_eq_single,
          ← mat3LeftCLM_smul, ← mat3LeftCLM_smul, Matrix.smul_single, Matrix.smul_single, hcm_eq,
          hcm_eq2, ← Matrix.single_neg, ← neg_one_smul ℂ (Matrix.single 1 1 _), mat3LeftCLM_smul,
          neg_one_smul, sub_eq_add_neg])
    have hUb_n (r : Fin d) : ‖O_all (Sum.inr (Sum.inl (.tUb r)))‖ ≤ R_b :=
      (norm_mat3OffDiag_le (by decide) _).trans ((hπ_norm _).trans (hb_le_R r))
    have hVb_n (r : Fin d) : ‖O_all (Sum.inr (Sum.inl (.tVb r)))‖ ≤ R_b :=
      (norm_mat3OffDiag_le (by decide) _).trans (by
        rw [norm_smul, Complex.norm_I, one_mul]; exact (hπ_norm _).trans (hb_le_R r))
    have hw2 : ∑ r : Fin 2, |(![2, -2] : Fin 2 → ℝ) r| = 4 := by rw [Fin.sum_univ_two]; norm_num
    have hM2 : ∑ r : Fin 2, ((![2, -2] : Fin 2 → ℝ) r : ℂ) •
        M_all (![Sum.inr (Sum.inl (.tD0cm j k)), Sum.inr (Sum.inl (.tD1cm j k))] r) =
        (2 : ℂ) • Ψ (.tD0cm j k) - (2 : ℂ) • Ψ (.tD1cm j k) := by
      rw [Fin.sum_univ_two]; simp [M_all, mat3MAll, sub_eq_add_neg]
    rw [hw2, hM2] at hj
    exact jordan_Lie_raw_bound hK hK₀ hR_ge1 hs_pos hPh hP2 hP_norm hcomp_PMP hcomp_mul
      htrL2_comp' (hΨ_h' .tU1).1 (hΨ_h' .tV1).1 hu_norm hv_norm (hΨ_h' (.tD0b j)).1
      (hΨ_h' (.tD0b k)).1 (hΨ_h' (.tUb j)).1 (hΨ_h' (.tVb k)).1
      ((hΨ_norm' (.tUb j)).trans (hUb_n j)) ((hΨ_norm' (.tVb k)).trans (hVb_n k))
      (hPAP_norm j) (hPAP_norm k) (hAt_n j) (hAt_n k) hJ_Iuv hJ_Ivu (hPUb j) (hPVb k)
      (hD1_supp j k)
      (hj.trans (mul_le_mul_of_nonneg_right (by linarith [hUb_n j, hVb_n k, hR_ge1]) hs_pos.le))
  have hCm0 (k : Fin d) : trL2 (Cm ⟨0, hd⟩ k) ≤ 3 * s := by
    have hcm0 : cm ⟨0, hd⟩ k = 0 := by rw [hcm_def, hb0, one_mul, mul_one, sub_self, smul_zero]
    have h0 : ∑ _r : Fin 1, ((1 : ℝ) : ℂ) • O_all (Sum.inr (Sum.inl (.tD0cm ⟨0, hd⟩ k))) = 0 := by
      rw [Fin.sum_univ_one]
      change ((1 : ℝ) : ℂ) • liftDiag 0 (π (cm ⟨0, hd⟩ k)) = 0
      rw [hcm0, map_zero, Complex.ofReal_one, one_smul]
      ext w p; rw [liftDiag_eq_single]; simp [mat3LeftCLM_apply]
    have hb := frobNormSq_linComb_le_of_eq_zero ξ_N M_all O_all hMall_h hMall_corr
      (fun _ : Fin 1 ↦ Sum.inr (Sum.inl (.tD0cm ⟨0, hd⟩ k))) (fun _ ↦ 1) h0
    simp only [Fin.sum_univ_one, Complex.ofReal_one, one_smul, abs_one, one_mul, M_all,
      mat3MAll] at hb
    exact (htrL2_comp' _).trans (by linarith)
  obtain ⟨hJB_comm, hCm_approx⟩ := jordan_comm_and_Cm_bounds hK₀ hd hR_ge1 hs_pos hB0
    (fun k hk ↦ by simp [B, hk]) hAt_n (fun r ↦ (hB_norm r).trans (hb_le_R r))
    hJ_norm hBA hCm0 hLie_raw
  have hTr_approx (j : Fin d) : ‖(K₀ : ℂ)⁻¹ * (B j).trace - τ (b j)‖ ≤ 40 * R_b * s := by
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; rw [hB0, hb0, hτ1, Matrix.trace_one, Fintype.card_fin]
      have hK₀ne : (K₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hK₀ne, sub_self, norm_zero]; positivity
    · rw [show B j = Atilde j by simp [B, hj]]
      have hτ_real : (τ (b j)).im = 0 := by
        have hc : starRingEnd ℂ (τ (b j)) = τ (b j) := by
          rw [← hinner₀, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            show (π (b j)).adjoint = π (b j) from (hπ_sa (hb_sa j)).star_eq]
        have him := congrArg Complex.im hc; simp at him; linarith
      have hτ_le : |(τ (b j)).re| ≤ R_b := by
        have h1 : ‖τ (b j)‖ ≤ ‖b j‖ := by
          rw [← hinner₀]
          exact (norm_inner_le_norm _ _).trans (by
            rw [hξ₀, one_mul]
            exact ((π (b j)).le_opNorm _).trans (by rw [hξ₀, mul_one]; exact hπ_norm _))
        exact (Complex.abs_re_le_norm _).trans (h1.trans (hb_le_R j))
      have hQ0Aj : |(Q 0 * A j).trace.re / (K : ℝ) - (1 / 3 : ℝ) * (τ (b j)).re| ≤ δ' := by
        have hc := hMall_corr (Sum.inl 0) (Sum.inr (Sum.inl (.tD0b j)))
        have hP0D0 : liftPi (H₀ := H₀) 0 * liftDiag 0 (π (b j)) = liftDiag 0 (π (b j)) := by
          rw [liftPi_eq_liftDiag, liftDiag_eq_single, liftDiag_eq_single, ← mat3LeftCLM_mul]
          congr 1; refine Matrix.ext fun r s' ↦ ?_; simp only [Matrix.mul_apply, Fin.sum_univ_three]
          fin_cases r <;> fin_cases s' <;> simp
        change |(Q 0 * A j).trace.re / (K : ℝ) -
          (⟪ξ_N, (liftPi (H₀ := H₀) 0 * liftDiag 0 (π (b j))) ξ_N⟫_ℂ).re| ≤ δ' at hc
        rw [hP0D0, hinner_D0, Complex.mul_re] at hc
        simpa [show ((1 / 3 : ℂ)).re = 1 / 3 by norm_num,
          show ((1 / 3 : ℂ)).im = 0 by norm_num] using hc
      exact jordan_trace_bound hK hK₀ hR_ge1 hs_pos hδ'_le hδ_le_s rfl hP2 (hΨ_h' (.tD0b j)).1
        hcomp_star hcomp_tr hK₀_eq htrL2_PQ hQ0_tr_approx ((hA_norm j).trans (hb_le_R j))
        hτ_real hτ_le hQ0Aj
  have hs_out_nn : 0 ≤ s_out := Real.sqrt_nonneg δ
  have hs_le_sout : s ≤ s_out := by linarith
  refine ⟨K₀, hK₀, B, Cp, Cm, J, hB0, hBh, hB_norm, hJh, hJ_norm, hJ2.trans (by linarith),
    fun j ↦ (hJB_comm j).trans (by nlinarith [sq_nonneg R_b]),
    fun j k ↦ (hCp_approx j k).trans (mul_le_mul_of_nonneg_left hs_le_sout (by positivity)),
    fun j k ↦ (hCm_approx j k).trans (mul_le_mul_of_nonneg_left hs_le_sout (by positivity)),
    fun j ↦ (hTr_approx j).trans (mul_le_mul_of_nonneg_left hs_le_sout (by positivity)),
    fun cb cpw cmw hzero ↦
      (jordan_lin_rel_bound hK₀ hd π rfl htrL2_comp' hMall_h hMall_corr
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun j hj ↦ by simp [B, hj]; rfl) (hBA ⟨0, hd⟩) cb cpw cmw hzero).trans
        (mul_le_mul_of_nonneg_left hs_le_sout (by positivity))⟩

private def mat3Adjoin {M : Type*} [CStarAlgebra M] {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀) :
    VonNeumannAlgebra (Mat3Hilbert H₀) :=
  adjoin {T | ∃ X : Matrix (Fin 3) (Fin 3) (H₀ →L[ℂ] H₀),
    (∀ i j, X i j ∈ adjoin (Set.range π)) ∧ T = mat3LeftCLM X}

private lemma pvm_microstate_from_modular_setup (hT : CStarAlgebra.TsirelsonProblem)
    {M : Type*} [CStarAlgebra M]
    {H₀ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (π : M →⋆ₐ[ℂ] H₀ →L[ℂ] H₀) (ξ₀ : H₀) (hξ₀ : ‖ξ₀‖ = 1)
    (J₀ : H₀ ≃ₗᵢ⋆[ℂ] H₀) (hJ₀ : ∀ v, J₀ (J₀ v) = v)
    (hN_comm : ∀ T ∈ mat3Adjoin π, jConj (mat3ModularConj J₀ hJ₀) T ∈ (mat3Adjoin π).commutant)
    (hN_tr : ∀ T₁ ∈ mat3Adjoin π, ∀ T₂ ∈ mat3Adjoin π,
      ⟪mat3TraceVector ξ₀, (T₁ * T₂) (mat3TraceVector ξ₀)⟫_ℂ =
        ⟪mat3TraceVector ξ₀, (T₂ * T₁) (mat3TraceVector ξ₀)⟫_ℂ)
    (hN_syn : ∀ T₁ ∈ mat3Adjoin π, ∀ T₂ ∈ mat3Adjoin π,
      ⟪mat3TraceVector ξ₀, (T₁ * jConj (mat3ModularConj J₀ hJ₀) T₂) (mat3TraceVector ξ₀)⟫_ℂ =
        ⟪mat3TraceVector ξ₀, (T₁ * star T₂) (mat3TraceVector ξ₀)⟫_ℂ)
    {d : ℕ} (b : Fin d → M) (cp cm : Fin d → Fin d → M) (hb_sa : ∀ j, IsSelfAdjoint (b j))
    (hcp_sa : ∀ j k, IsSelfAdjoint (cp j k)) (hcm_sa : ∀ j k, IsSelfAdjoint (cm j k))
    {δ' : ℝ} (hδ'_pos : 0 < δ') :
    let ξ_N := mat3TraceVector ξ₀
    ∃ (K : ℕ) (_ : 1 ≤ K) (Q : Fin 3 → Matrix (Fin K) (Fin K) ℂ)
      (Ψ Ψ₂ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ),
      (∀ i, (Q i).IsHermitian) ∧ (∀ i v, 0 ≤ (star v ⬝ᵥ (Q i *ᵥ v)).re) ∧
      (∀ i, ‖CStarMatrix.ofMatrix (Q i)‖ ≤ 1) ∧ (∑ i : Fin 3, Q i = 1) ∧
      (∀ i, ((Q i - Q i * Q i).trace.re) / (K : ℝ) ≤ δ') ∧
      (∀ i j, |(Q i * Q j).trace.re / (K : ℝ) -
        (⟪ξ_N, (liftPi (H₀ := H₀) i * liftPi (H₀ := H₀) j) ξ_N⟫_ℂ).re| ≤ δ') ∧
      (∀ x, (Ψ x).IsHermitian ∧ (Ψ₂ x).IsHermitian) ∧
      (∀ x, ‖CStarMatrix.ofMatrix (Ψ x)‖ ≤ ‖mat3TagOp π b cp cm x‖) ∧
      (∀ x, Real.sqrt (matrixTracialL2NormSq (CStarMatrix.ofMatrix (Ψ x * Ψ x - Ψ₂ x))) ≤ δ') ∧
      (∀ α β, |(mat3MAll Q Ψ Ψ₂ α * mat3MAll Q Ψ Ψ₂ β).trace.re / (K : ℝ) -
        (⟪ξ_N, (mat3OAll (mat3TagOp π b cp cm) α *
          mat3OAll (mat3TagOp π b cp cm) β) ξ_N⟫_ℂ).re| ≤ δ') := by
  classical
  let N := mat3Adjoin π; let ξ_N := mat3TraceVector ξ₀; let T_tag := mat3TagOp π b cp cm
  obtain ⟨hPi_mem, hT_mem, hT_sa⟩ := mat3TagOp_mem_and_sa π b cp cm hb_sa hcp_sa hcm_sa
  obtain ⟨nTag, ⟨eTag⟩⟩ := @Finite.exists_equiv_fin (Mat3Tag d) (finite_mat3Tag d)
  obtain ⟨K, hK, Q, Ψf, Ψ₂f, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj, hQ_corr,
    hΨ_h, hΨ_norm, hΨ_sqf, hΨΨ, hΨΨ₂, hΨ₂Ψ₂, hQΨ, hQΨ₂⟩ :=
    tsirelson_matrix_pvm_extraction hT N (mat3ModularConj J₀ hJ₀) (mat3ModularConj_invol J₀ hJ₀)
      ξ_N (norm_mat3TraceVector hξ₀) hN_comm hN_syn nTag (fun x ↦ T_tag (eTag.symm x))
      (fun _ ↦ hT_mem _) (fun _ ↦ hT_sa _) liftPi hPi_mem isCompletePVMSystem_liftPi hδ'_pos
  let Ψ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ := fun t ↦ Ψf (eTag t)
  let Ψ₂ : Mat3Tag d → Matrix (Fin K) (Fin K) ℂ := fun t ↦ Ψ₂f (eTag t)
  have hsym (A B : Matrix (Fin K) (Fin K) ℂ) (S T : Mat3Hilbert H₀ →L[ℂ] Mat3Hilbert H₀)
      (hS : S ∈ N) (hT' : T ∈ N)
      (h : |(A * B).trace.re / (K : ℝ) - (⟪ξ_N, (S * T) ξ_N⟫_ℂ).re| ≤ δ') :
      |(B * A).trace.re / (K : ℝ) - (⟪ξ_N, (T * S) ξ_N⟫_ℂ).re| ≤ δ' := by
    rw [Matrix.trace_mul_comm B A, hN_tr T hT' S hS]; exact h
  refine ⟨K, hK, Q, Ψ, Ψ₂, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj, hQ_corr,
    fun x ↦ hΨ_h (eTag x),
    fun x ↦ by have h := hΨ_norm (eTag x); rwa [eTag.symm_apply_apply] at h,
    fun x ↦ hΨ_sqf (eTag x), fun α β ↦ ?_⟩
  rcases α with i | t | t <;> rcases β with j | u | u <;> dsimp only [mat3MAll, mat3OAll, Ψ, Ψ₂]
  · exact hQ_corr i j
  · have h := hQΨ i (eTag u); rwa [eTag.symm_apply_apply] at h
  · have h := hQΨ₂ i (eTag u); rwa [eTag.symm_apply_apply] at h
  · exact hsym _ _ _ _ (hPi_mem j) (hT_mem t)
      (by have h := hQΨ j (eTag t); rwa [eTag.symm_apply_apply] at h)
  · have h := hΨΨ (eTag t) (eTag u); rwa [eTag.symm_apply_apply, eTag.symm_apply_apply] at h
  · have h := hΨΨ₂ (eTag t) (eTag u); rwa [eTag.symm_apply_apply, eTag.symm_apply_apply] at h
  · exact hsym _ _ _ _ (hPi_mem j) (mul_mem (hT_mem t) (hT_mem t))
      (by have h := hQΨ₂ j (eTag t); rwa [eTag.symm_apply_apply] at h)
  · exact hsym _ _ _ _ (hT_mem u) (mul_mem (hT_mem t) (hT_mem t)) (by
      have h := hΨΨ₂ (eTag u) (eTag t); rwa [eTag.symm_apply_apply, eTag.symm_apply_apply] at h)
  · have h := hΨ₂Ψ₂ (eTag t) (eTag u); rwa [eTag.symm_apply_apply, eTag.symm_apply_apply] at h

/-- **Jordan/Lie sign-split microstate extraction**: assuming `CStarAlgebra.TsirelsonProblem`,
for any concrete von Neumann algebra `M` with a tracial state `τ`, any finite self-adjoint family
`b : Fin d → M` (`1 ≤ d`, `b 0 = 1`), and `0 < δ ≤ 1 / 128`, there exist `K₀ ≥ 1`, Hermitian
matrices `B : Fin d → M_{K₀}(ℂ)` with `B 0 = 1` and `‖B j‖ ≤ ‖b j‖`, matrix approximants
`Cp, Cm` to the Jordan products `cp j k = (1 / 2) • (b j * b k + b k * b j)` and commutators
`cm j k = (-I / 2) • (b j * b k - b k * b j)`, and a Hermitian almost-symmetry `J ∈ M_{K₀}(ℂ)`
(`‖J‖ ≤ 1`, `trL2 (J * J - 1) ≤ 400 √δ`) that approximately commutes with each `B j`, encodes
`Cm` via `(-I) • (J * (B j * B k - B k * B j))`, matches the traces `τ (b j)`, and preserves
real-linear relations among `b`, `cp`, and `cm` in normalized tracial $L^2$-norm. -/
theorem jordan_sign_split_from_pvm_microstate (hT : CStarAlgebra.TsirelsonProblem)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState)
    {d : ℕ} (hd : 1 ≤ d) (b : Fin d → M) (hb0 : b ⟨0, hd⟩ = 1)
    (hb_sa : ∀ j, IsSelfAdjoint (b j))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 128) :
    let R_b : ℝ := 1 + ∑ j : Fin d, ‖b j‖
    let cp : Fin d → Fin d → M := fun j k ↦ ((1 / 2 : ℝ) : ℂ) • (b j * b k + b k * b j)
    let cm : Fin d → Fin d → M := fun j k ↦ ((-Complex.I / 2 : ℂ)) • (b j * b k - b k * b j)
    let s : ℝ := Real.sqrt δ
    ∃ (K₀ : ℕ) (_ : 1 ≤ K₀)
      (B : Fin d → Matrix (Fin K₀) (Fin K₀) ℂ)
      (Cp Cm : Fin d → Fin d → Matrix (Fin K₀) (Fin K₀) ℂ)
      (J : Matrix (Fin K₀) (Fin K₀) ℂ),
      B ⟨0, hd⟩ = 1 ∧ (∀ j, (B j).IsHermitian) ∧
      (∀ j, ‖CStarMatrix.ofMatrix (B j)‖ ≤ ‖b j‖) ∧ J.IsHermitian ∧
      ‖CStarMatrix.ofMatrix J‖ ≤ 1 ∧ trL2 (J * J - 1) ≤ 400 * s ∧
      (∀ j, trL2 (J * B j - B j * J) ≤ 1000 * R_b ^ 2 * s) ∧
      (∀ j k, trL2 ((2 : ℂ) • Cp j k - (B j * B k + B k * B j)) ≤ 400 * R_b ^ 2 * s) ∧
      (∀ j k, trL2 ((2 : ℂ) • Cm j k - ((-Complex.I) • (J * (B j * B k - B k * B j)))) ≤
        3200 * R_b ^ 3 * s) ∧
      (∀ j, ‖(K₀ : ℂ)⁻¹ * (B j).trace - τ (b j)‖ ≤ 40 * R_b * s) ∧
      (∀ (cb : Fin d → ℝ) (cpw cmw : Fin d → Fin d → ℝ),
        (∑ j : Fin d, (cb j : ℂ) • b j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • cp j k +
          ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • cm j k = 0) →
        trL2 (∑ j : Fin d, (cb j : ℂ) • B j + ∑ j : Fin d, ∑ k : Fin d, (cpw j k : ℂ) • Cp j k +
          ∑ j : Fin d, ∑ k : Fin d, (cmw j k : ℂ) • Cm j k) ≤
          (3 * (∑ j : Fin d, |cb j| + ∑ j : Fin d, ∑ k : Fin d, |cpw j k| +
            ∑ j : Fin d, ∑ k : Fin d, |cmw j k|) + 12 * |cb ⟨0, hd⟩|) * s) := by
  intro R_b cp cm s
  have hcp_sa (j k : Fin d) : IsSelfAdjoint (cp j k) := by
    rw [IsSelfAdjoint]; dsimp [cp]
    rw [star_smul, star_add, star_mul, star_mul, (hb_sa j).star_eq, (hb_sa k).star_eq, add_comm]
    simp
  have hcm_sa (j k : Fin d) : IsSelfAdjoint (cm j k) := isSelfAdjoint_comm_smul (hb_sa j) (hb_sa k)
  obtain ⟨hN_comm, _, hN_tr, hN_syn⟩ := mat3_modular_setup τ hτ
  obtain ⟨K, hK, Q, Ψ, Ψ₂, hQ_h, hQ_pos, hQ_norm, hQ_sum, hQ_proj, hQ_corr, hΨ_h, hΨ_norm, hΨ_sq,
    hMall_corr⟩ := pvm_microstate_from_modular_setup hT τ.gnsStarAlgHom τ.gnsVector
      (τ.norm_gnsVector hτ.map_one) (gnsModularConj τ hτ) (gnsModularConj_invol τ hτ) hN_comm
      hN_tr hN_syn b cp cm hb_sa hcp_sa hcm_sa (by positivity : 0 < δ / 32)
  exact jordan_microstate_extract M τ.gnsStarAlgHom τ hτ.map_one τ.gnsVector
    (τ.norm_gnsVector hτ.map_one) (fun a ↦ by simp) (mat3TraceVector τ.gnsVector)
    (fun a ↦ (inner_mat3TraceVector_liftDiag0 τ.gnsVector (τ.gnsStarAlgHom a)).trans (by simp))
    hd b cp cm hb0 hb_sa (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hδ_pos hδ_le hK hQ_h hQ_pos hQ_norm
    hQ_sum hQ_proj hQ_corr hΨ_h hΨ_norm hΨ_sq hMall_corr

end JordanExtraction

end VonNeumannAlgebra
