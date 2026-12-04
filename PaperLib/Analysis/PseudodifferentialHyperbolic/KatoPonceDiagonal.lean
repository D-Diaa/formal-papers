/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceSquare

/-!
# Diagonal Paraproduct Estimate for the Kato–Ponce Commutator

This module proves the uniform `L²` bound `exists_norm_diagonal_le` on the diagonal paraproduct

`kpDiagTerm hp uF uG hMf hf_le N = ∑_{j=4}^N ∑_{k ≤ N, |k - j| ≤ 3} Δₖ f · Pⱼ(Δⱼ g)`

for every order `s > 0` and nontrivial `CoordinateSpace n`, splitting into the 7 fixed shifts
`k = j + d - 3` (`0 ≤ d < 7`) and dispatching between:

* `s ≠ 1`: the elementary `L^∞`–`L²` cross-term bound `lintegral_sum_sq_le_of_linf_l1`;
* `s = 1`: the `L⁴` Fefferman–Stein + Littlewood–Paley square-function inequality
  `exists_lintegral_tsum_maximalFunction_kpDelta_sq_le` together with the inverse-gradient
  multiplier identity `two_pow_smul_kpDelta_succ_eq_sum`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set Real FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff

namespace TauCeti

open PaperLib.Analysis.PseudodifferentialHyperbolic

/-! ### Elementary Cauchy–Schwarz inequality in `ℝ≥0∞` -/

private theorem two_mul_mul_le_sq_add_sq_ennreal (x y : ℝ≥0∞) :
    2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hxt : x = ⊤
  · simp [hxt, ENNReal.top_pow two_ne_zero]
  by_cases hyt : y = ⊤
  · simp [hyt, ENNReal.top_pow two_ne_zero]
  rw [← ENNReal.ofReal_toReal hxt, ← ENNReal.ofReal_toReal hyt,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x.toReal - y.toReal)])

private theorem sq_sum_le_card_mul_sum_sq_ennreal {ι : Type*} (t : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ t, a i) ^ 2 ≤ (t.card : ℝ≥0∞) * ∑ i ∈ t, a i ^ 2 := by
  have h2 : 2 * (∑ i ∈ t, a i) ^ 2 ≤ 2 * ((t.card : ℝ≥0∞) * ∑ i ∈ t, a i ^ 2) := by
    calc 2 * (∑ i ∈ t, a i) ^ 2
        = 2 * ((∑ i ∈ t, a i) * (∑ j ∈ t, a j)) := by rw [sq]
      _ = ∑ i ∈ t, ∑ j ∈ t, 2 * (a i * a j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ i ∈ t, ∑ j ∈ t, (a i ^ 2 + a j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            two_mul_mul_le_sq_add_sq_ennreal (a i) (a j)
      _ = (∑ i ∈ t, ∑ _j ∈ t, a i ^ 2) + (∑ _i ∈ t, ∑ j ∈ t, a j ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (t.card : ℝ≥0∞) * ∑ i ∈ t, a i ^ 2 + (t.card : ℝ≥0∞) * ∑ j ∈ t, a j ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ = 2 * ((t.card : ℝ≥0∞) * ∑ i ∈ t, a i ^ 2) := by rw [two_mul]
  have hhalf := mul_le_mul_right h2 (2 : ℝ≥0∞)⁻¹
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
    one_mul] using hhalf

private theorem add_add_sq_le_three_mul_ennreal (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq_ennreal (Finset.univ : Finset (Fin 3)) ![a, b, c]
  simpa [Fin.sum_univ_three, add_assoc] using h

/-! ### Diagonal paraproduct term and fixed-shift index set -/

/-- The diagonal paraproduct sum `∑_{j=4}^N ∑_{k ≤ N, |k - j| ≤ 3} Δₖ f · Pⱼ(Δⱼ g)`. -/
@[expose] def kpDiagTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (N : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  ∑ j ∈ Finset.Ico 4 (N + 1),
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
      lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
        ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
          (dyadicBlock (unitDyadicBump n) j uG))

/-- The index set of scales `j ∈ [4, N]` such that `j + d - 3 ≤ N`. -/
private def kpShiftSet (N d : ℕ) : Finset ℕ :=
  (Finset.Ico 4 (N + 1)).filter (fun j ↦ j + d - 3 ≤ N)

/-! ### Fixed-shift diagonal bound for `s ≠ 1` -/

private theorem diag_ne_one_A_bound {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    {C_F : ℝ}
    (hsum_F : ∀ {t : ℝ} (ht : 0 ≤ t) (hr : s ≤ t) (F : H^{t}(CoordinateSpace n, ℂ)) (N : ℕ),
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * s) *
          ‖dyadicBlock (unitDyadicBump n) j (BesselPotentialSpace.inclusion ht F).toLp‖ ^ 2 ≤
        C_F * ‖BesselPotentialSpace.inclusion hr F‖ ^ 2)
    (F : H^{s}(CoordinateSpace n, ℂ)) (f : CoordinateSpace n → ℂ)
    {M_gradf : ℝ} (hMgf : 0 ≤ M_gradf)
    (hf_c1 : ContDiff ℝ 1 f) (hf_grad : ∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf)
    (hf_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (N d : ℕ) :
    let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
    let γ : ℝ := 2 * (1 - (2 : ℝ) ^ (-|s - 1|))⁻¹
    let C_A : ℝ :=
      γ * (8 * dyadicFirstMoment (unitDyadicBump n)) ^ 2 * ((2 : ℝ) ^ (6 * s) * C_F)
    ∫⁻ x, (∑ j ∈ kpShiftSet N d,
        ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2)) ^ 2) *
          ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2) := by
  intro uF γ C_A
  have hα : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hγ_pos : 0 < γ := by
    have h1 : (2 : ℝ) ^ (-|s - 1|) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (abs_pos.mpr hα))
    exact mul_pos zero_lt_two (inv_pos.mpr (sub_pos.mpr h1))
  have hw_sq : ∀ j : ℕ, (((2 : ℝ) ^ j) ^ ((s + 1) / 2)) ^ 2 = ((2 : ℝ) ^ j) ^ (s + 1) := fun j ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  set cA : ℕ → ℝ := fun j ↦
    (2 : ℝ) ^ (6 * s) * (((2 : ℝ) ^ (j + d - 3)) ^ (2 * s) *
      ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2)
  have hstep := lintegral_sum_sq_le_of_linf_l1 (kpShiftSet N d)
    (fun j x ↦ ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2)) ^ 2) *
      ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2)
    (fun j _ ↦ aemeasurable_const.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2))
    (α := s - 1) (M := (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) ^ 2) hα
    (sq_nonneg _) cA (fun j _ ↦ by positivity) ?_ ?_
  · refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_cA : ∑ j ∈ kpShiftSet N d, cA j ≤ (2 : ℝ) ^ (6 * s) * C_F * ‖F‖ ^ 2 := by
      have hF := hsum_F hs.le le_rfl F (N + 1)
      rw [BesselPotentialSpace.inclusion_self] at hF
      have hsub : ∑ j ∈ kpShiftSet N d,
          ((2 : ℝ) ^ (j + d - 3)) ^ (2 * s) *
            ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2 ≤
          ∑ k ∈ Finset.range (N + 1),
            ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k uF‖ ^ 2 := by
        have himg : ∑ j ∈ kpShiftSet N d,
            ((2 : ℝ) ^ (j + d - 3)) ^ (2 * s) *
              ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2 =
            ∑ k ∈ (kpShiftSet N d).image (fun j ↦ j + d - 3),
              ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k uF‖ ^ 2 := by
          rw [Finset.sum_image]
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
          dsimp only at heq; omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
        intro k hk
        rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
        simp only [kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj
        rw [Finset.mem_range]; omega
      calc ∑ j ∈ kpShiftSet N d, cA j
          = (2 : ℝ) ^ (6 * s) * ∑ j ∈ kpShiftSet N d,
              ((2 : ℝ) ^ (j + d - 3)) ^ (2 * s) *
                ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (6 * s) * (C_F * ‖F‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsub.trans hF) (by positivity)
        _ = (2 : ℝ) ^ (6 * s) * C_F * ‖F‖ ^ 2 := by ring
    calc γ * (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) ^ 2 *
          ∑ j ∈ kpShiftSet N d, cA j
        ≤ γ * (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) ^ 2 *
            ((2 : ℝ) ^ (6 * s) * C_F * ‖F‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_cA (by positivity)
      _ = C_A * M_gradf ^ 2 * ‖F‖ ^ 2 := by simp only [C_A]; ring
  · intro j hj
    simp only [kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj
    have hk1 : 1 ≤ j + d - 3 := by omega
    filter_upwards
      [ae_norm_dyadicBlock_le_of_fderiv (unitDyadicBump n) hk1 hf_c1 hf_grad hf_ae] with x hx
    have hpow_le : ((2 : ℝ) ^ (j + d - 3))⁻¹ ≤ 8 * ((2 : ℝ) ^ j)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + d - 3 + 3) :=
        pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at h1
      have h2 : (2 : ℝ) ^ j * ((2 : ℝ) ^ j)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      nlinarith [inv_pos.mpr (pow_pos (two_pos (α := ℝ)) j)]
    have hnorm : ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ ≤
        (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j)⁻¹ := by
      calc ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖
          ≤ dyadicFirstMoment (unitDyadicBump n) * ((2 : ℝ) ^ (j + d - 3))⁻¹ * M_gradf := hx
        _ ≤ dyadicFirstMoment (unitDyadicBump n) * (8 * ((2 : ℝ) ^ j)⁻¹) * M_gradf :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (dyadicFirstMoment_nonneg (unitDyadicBump n)))
              hMgf
        _ = (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j)⁻¹ := by ring
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hw_sq]
    calc ((2 : ℝ) ^ j) ^ (s + 1) * ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ ^ 2
        ≤ ((2 : ℝ) ^ j) ^ (s + 1) *
            ((8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
      _ = (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) ^ 2 *
            (((2 : ℝ) ^ j) ^ (s + 1) * ((2 : ℝ) ^ j) ^ (-2 : ℝ)) := by
          rw [mul_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ j) 2,
            ← Real.rpow_neg (by positivity)]
          norm_num; ring
      _ = (8 * dyadicFirstMoment (unitDyadicBump n) * M_gradf) ^ 2 *
            ((2 : ℝ) ^ j) ^ (s - 1) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  · intro j hj
    simp only [kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj
    rw [lintegral_const_mul' _ _ (by simp), ← ofReal_norm_sq_eq_lintegral_enorm_sq,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hw_sq]
    have hpow : ((2 : ℝ) ^ j) ^ (2 * s) ≤
        (2 : ℝ) ^ (6 * s) * ((2 : ℝ) ^ (j + d - 3)) ^ (2 * s) := by
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ (j + d - 3) := by
        rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ 2 * s)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul zero_le_two] at h2
      simpa [show (3 : ℝ) * (2 * s) = 6 * s by ring] using h2
    have hexp : ((2 : ℝ) ^ j) ^ (s + 1) =
        ((2 : ℝ) ^ j) ^ (-(s - 1)) * ((2 : ℝ) ^ j) ^ (2 * s) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hexp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((2 : ℝ) ^ j) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2
        ≤ ((2 : ℝ) ^ (6 * s) * ((2 : ℝ) ^ (j + d - 3)) ^ (2 * s)) *
            ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = cA j := by simp only [cA]; ring

private theorem diag_ne_one_B_bound {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    {C_op C_G : ℝ} (hCop_pos : 0 < C_op)
    (hP_l2 : ∀ j : ℕ, ‖(kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)‖ ≤
      C_op * ((2 : ℝ) ^ j) ^ s)
    (hP_linf : ∀ (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
      (∀ᵐ x, ‖v x‖ ≤ M) → ∀ᵐ x,
        ‖(kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) v x‖ ≤
          C_op * ((2 : ℝ) ^ j) ^ s * M)
    (hsum_G : ∀ {t : ℝ} (ht : 0 ≤ t) (hr : s - 1 ≤ t) (G : H^{t}(CoordinateSpace n, ℂ)) (N : ℕ),
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j) ^ (2 * (s - 1)) *
          ‖dyadicBlock (unitDyadicBump n) j (BesselPotentialSpace.inclusion ht G).toLp‖ ^ 2 ≤
        C_G * ‖BesselPotentialSpace.inclusion hr G‖ ^ 2)
    (G : H^{s}(CoordinateSpace n, ℂ)) (g : CoordinateSpace n → ℂ)
    {M_g : ℝ} (hMg : 0 ≤ M_g) (hg_le : ∀ᵐ x, ‖g x‖ ≤ M_g)
    (hg_ae : ((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g)
    (N d : ℕ) :
    let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
    let Pj := fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
    let γ : ℝ := 2 * (1 - (2 : ℝ) ^ (-|s - 1|))⁻¹
    let C_B : ℝ := γ * (2 * C_op * dyadicKernelL1 (unitDyadicBump n)) ^ 2 * (C_op ^ 2 * C_G)
    ∫⁻ x, (∑ j ∈ kpShiftSet N d,
        ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2))⁻¹ ^ 2) *
          ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (C_B * M_g ^ 2 *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) := by
  intro uG Pj γ C_B
  have hα : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hγ_pos : 0 < γ := by
    have h1 : (2 : ℝ) ^ (-|s - 1|) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (abs_pos.mpr hα))
    exact mul_pos zero_lt_two (inv_pos.mpr (sub_pos.mpr h1))
  have hwinv_sq : ∀ j : ℕ,
      ((((2 : ℝ) ^ j) ^ ((s + 1) / 2))⁻¹) ^ 2 = ((2 : ℝ) ^ j) ^ (-(s + 1)) := fun j ↦ by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  set cB : ℕ → ℝ := fun j ↦
    C_op ^ 2 * (((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2)
  have hstep := lintegral_sum_sq_le_of_linf_l1 (kpShiftSet N d)
    (fun j x ↦ ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2))⁻¹ ^ 2) *
      ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2)
    (fun j _ ↦ aemeasurable_const.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2))
    (α := s - 1) (M := (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) ^ 2) hα
    (sq_nonneg _) cB (fun j _ ↦ by positivity) ?_ ?_
  · refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_cB : ∑ j ∈ kpShiftSet N d, cB j ≤
        C_op ^ 2 * C_G * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2 := by
      have hG := hsum_G hs.le (by linarith : s - 1 ≤ s) G (N + 1)
      have hsub : ∑ j ∈ kpShiftSet N d,
            ((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 ≤
          ∑ j ∈ Finset.range (N + 1),
            ((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ by positivity)
        intro j hj
        simp only [kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj
        exact Finset.mem_range.2 hj.1.2
      calc ∑ j ∈ kpShiftSet N d, cB j
          = C_op ^ 2 * ∑ j ∈ kpShiftSet N d,
              ((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ C_op ^ 2 * (C_G *
              ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsub.trans hG) (sq_nonneg _)
        _ = C_op ^ 2 * C_G *
              ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2 := by ring
    calc γ * (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) ^ 2 * ∑ j ∈ kpShiftSet N d, cB j
        ≤ γ * (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) ^ 2 *
            (C_op ^ 2 * C_G *
              ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_cB (by positivity)
      _ = C_B * M_g ^ 2 *
            ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2 := by
          simp only [C_B]; ring
  · intro j _
    have huG_le : ∀ᵐ x, ‖uG x‖ ≤ M_g := by
      filter_upwards [hg_ae, hg_le] with x hx1 hx2
      rw [hx1]; exact hx2
    have hdel_le := ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg huG_le
    filter_upwards [hP_linf j (dyadicBlock (unitDyadicBump n) j uG) hdel_le] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hwinv_sq]
    calc ((2 : ℝ) ^ j) ^ (-(s + 1)) * ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ ^ 2
        ≤ ((2 : ℝ) ^ j) ^ (-(s + 1)) *
            (C_op * ((2 : ℝ) ^ j) ^ s * (2 * dyadicKernelL1 (unitDyadicBump n) * M_g)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)
      _ = (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) ^ 2 *
            (((2 : ℝ) ^ j) ^ (-(s + 1)) * ((2 : ℝ) ^ j) ^ (2 * s)) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ s) 2,
            ← Real.rpow_mul (by positivity)]
          ring_nf
      _ = (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) ^ 2 *
            ((2 : ℝ) ^ j) ^ (s - 1) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  · intro j _
    rw [lintegral_const_mul' _ _ (by simp), ← ofReal_norm_sq_eq_lintegral_enorm_sq,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hwinv_sq]
    have hnorm : ‖Pj j (dyadicBlock (unitDyadicBump n) j uG)‖ ≤
        C_op * ((2 : ℝ) ^ j) ^ s * ‖dyadicBlock (unitDyadicBump n) j uG‖ :=
      (Pj j).le_of_opNorm_le (hP_l2 j) _
    calc ((2 : ℝ) ^ j) ^ (-(s + 1)) * ‖Pj j (dyadicBlock (unitDyadicBump n) j uG)‖ ^ 2
        ≤ ((2 : ℝ) ^ j) ^ (-(s + 1)) *
            (C_op * ((2 : ℝ) ^ j) ^ s * ‖dyadicBlock (unitDyadicBump n) j uG‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
      _ = C_op ^ 2 *
            (((2 : ℝ) ^ j) ^ (-(s + 1)) * ((2 : ℝ) ^ j) ^ (2 * s)) *
            ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ s) 2,
            ← Real.rpow_mul (by positivity)]
          ring_nf
      _ = ((2 : ℝ) ^ j) ^ (-(s - 1)) * cB j := by
          have hexp : ((2 : ℝ) ^ j) ^ (-(s + 1)) * ((2 : ℝ) ^ j) ^ (2 * s) =
              ((2 : ℝ) ^ j) ^ (-(s - 1)) * ((2 : ℝ) ^ j) ^ (2 * (s - 1)) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
            congr 1; ring
          rw [hexp]; simp only [cB]; ring

/-- Fixed-shift diagonal bound for `s ≠ 1` (`0 < s`). -/
private theorem exists_norm_shift_diag_le_of_ne_one {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_gradf M_g : ℝ) (hMf : 0 ≤ M_f),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∀ (N d : ℕ), d < 7 →
          ‖∑ j ∈ (kpShiftSet N d).attach,
            lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3)
                (BesselPotentialSpace.inclusion hs.le F).toLp)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
              ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
                (dyadicBlock (unitDyadicBump n) j.1
                  (BesselPotentialSpace.inclusion hs.le G).toLp))‖ ≤
            C * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) := by
  obtain ⟨C_op, hCop_pos, hP_l2, _, _, hP_linf, _, _⟩ := exists_kpOp_bounds hp
  obtain ⟨C_F, hCF_pos, hsum_F⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) s
  obtain ⟨C_G, hCG_pos, hsum_G⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) (s - 1)
  have hα : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set γ : ℝ := 2 * (1 - (2 : ℝ) ^ (-|s - 1|))⁻¹
  have hγ_pos : 0 < γ := by
    have h1 : (2 : ℝ) ^ (-|s - 1|) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (abs_pos.mpr hα))
    exact mul_pos zero_lt_two (inv_pos.mpr (sub_pos.mpr h1))
  set C_A : ℝ := γ * (8 * dyadicFirstMoment (unitDyadicBump n)) ^ 2 * ((2 : ℝ) ^ (6 * s) * C_F)
  set C_B : ℝ := γ * (2 * C_op * dyadicKernelL1 (unitDyadicBump n)) ^ 2 * (C_op ^ 2 * C_G)
  have hCA_nn : 0 ≤ C_A := by positivity
  have hCB_nn : 0 ≤ C_B := by positivity
  set C : ℝ := max (Real.sqrt (Real.sqrt C_A * Real.sqrt C_B)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun F G f g M_f M_gradf M_g hMf hMgf hMg hf_c1 hf_grad hf_le hg_le hf_ae hg_ae N d _ ↦ ?_⟩
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
  let Pj := fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
  let W := ∑ j ∈ (kpShiftSet N d).attach,
    lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
      (Pj j.1 (dyadicBlock (unitDyadicBump n) j.1 uG))
  change ‖W‖ ≤ _
  have hred := lintegral_enorm_sum_lpMulLp_sq_le (kpShiftSet N d)
    (fun j ↦ dyadicBlock (unitDyadicBump n) (j + d - 3) uF)
    (fun j ↦ Pj j (dyadicBlock (unitDyadicBump n) j uG))
    (fun _ ↦ 2 * dyadicKernelL1 (unitDyadicBump n) * M_f)
    (fun j _ ↦ ae_norm_dyadicBlock_le (unitDyadicBump n) (j + d - 3) hMf hf_le)
    (fun j ↦ ((2 : ℝ) ^ j) ^ ((s + 1) / 2)) (fun _ _ ↦ by positivity)
  have hA_bound := diag_ne_one_A_bound hs hs1 hsum_F F f hMgf hf_c1 hf_grad hf_ae N d
  have hB_bound := diag_ne_one_B_bound hs hs1 hp hCop_pos hP_l2 hP_linf hsum_G G g hMg
    hg_le hg_ae N d
  have hprod : ENNReal.ofReal (‖W‖ ^ 2) ≤
      ENNReal.ofReal (Real.sqrt C_A * Real.sqrt C_B *
        (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) *
        (‖F‖ * M_g)) := by
    have hA12 : (∫⁻ x, (∑ j ∈ kpShiftSet N d,
          ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2)) ^ 2) *
            ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hA_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hB12 : (∫⁻ x, (∑ j ∈ kpShiftSet N d,
          ENNReal.ofReal ((((2 : ℝ) ^ j) ^ ((s + 1) / 2))⁻¹ ^ 2) *
            ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (C_B * M_g ^ 2 *
          ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hB_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hA_r : (ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt C_A * M_gradf * ‖F‖) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul hCA_nn,
        Real.sqrt_sq hMgf, Real.sqrt_sq (norm_nonneg F)]
    have hB_r : (ENNReal.ofReal (C_B * M_g ^ 2 *
          ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt C_B * M_g *
          ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul hCB_nn,
        Real.sqrt_sq hMg, Real.sqrt_sq (norm_nonneg _)]
    rw [hA_r] at hA12
    rw [hB_r] at hB12
    refine hred.trans ((mul_le_mul' hA12 hB12).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hreal : ‖W‖ ^ 2 ≤
      Real.sqrt C_A * Real.sqrt C_B *
        (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) *
        (‖F‖ * M_g) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hprod
  set X : ℝ := M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖
  set Y : ℝ := ‖F‖ * M_g
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hsq : ‖W‖ ^ 2 ≤ (C * (X + Y)) ^ 2 := by
    have hXY : X * Y ≤ (X + Y) ^ 2 := by nlinarith
    have hCge : Real.sqrt (Real.sqrt C_A * Real.sqrt C_B) ≤ C := le_max_left _ _
    have hCsq : Real.sqrt C_A * Real.sqrt C_B ≤ C ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    calc ‖W‖ ^ 2
        ≤ (Real.sqrt C_A * Real.sqrt C_B) * (X * Y) := by linarith
      _ ≤ C ^ 2 * (X + Y) ^ 2 :=
          mul_le_mul hCsq hXY (mul_nonneg hX hY) (sq_nonneg C)
      _ = (C * (X + Y)) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg W) (by positivity)).1 hsq

/-! ### Fixed-shift diagonal bound for `s = 1` -/

private theorem diag_eq_one_B_bound {n : ℕ}
    {p : Symbol n ℂ ℂ 1} (hp : p.IsUniform)
    {C_P : ℝ≥0} {C_LP : ℝ}
    (hP_max : ∀ (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖(kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) v x‖ₑ ≤
        (C_P : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) *
          maximalFunction volume (v : CoordinateSpace n → ℂ) x)
    (hLP : ∀ (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ}, 0 ≤ M →
      (∀ᵐ x, ‖u x‖ ≤ M) →
        ∫⁻ x, (∑' j, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) j u : CoordinateSpace n → ℂ) x ^ 2) ^ (2 : ℝ)
            ∂volume ≤
          ENNReal.ofReal (C_LP * M ^ 2 * ‖u‖ ^ 2))
    (G : H^{1}(CoordinateSpace n, ℂ)) (g : CoordinateSpace n → ℂ)
    {M_g : ℝ} (hMg : 0 ≤ M_g) (hg_le : ∀ᵐ x, ‖g x‖ ≤ M_g)
    (hg_ae : ((BesselPotentialSpace.inclusion zero_le_one G).toLp :
      CoordinateSpace n → ℂ) =ᵐ[volume] g)
    (N d : ℕ) :
    let uG := (BesselPotentialSpace.inclusion zero_le_one G).toLp
    let Pj := fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
    let C_B : ℝ := (C_P : ℝ) ^ 4 * C_LP
    ∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
        ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (C_B * M_g ^ 2 *
        ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ ^ 2) := by
  intro uG Pj C_B
  have hpt : ∀ᵐ x,
      ∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
          ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2 ≤
        (C_P : ℝ≥0∞) ^ 2 *
          ∑' j, maximalFunction volume
            ((dyadicBlock (unitDyadicBump n) j uG :
                Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
              CoordinateSpace n → ℂ) x ^ 2 := by
    filter_upwards [(ae_ball_iff (kpShiftSet N d).countable_toSet).2 fun j _ ↦
      hP_max j (dyadicBlock (unitDyadicBump n) j uG)] with x hx
    calc ∑ j ∈ kpShiftSet N d,
            ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
              ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2
        ≤ ∑ j ∈ kpShiftSet N d, (C_P : ℝ≥0∞) ^ 2 *
            maximalFunction volume
              ((dyadicBlock (unitDyadicBump n) j uG :
                  Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
                CoordinateSpace n → ℂ) x ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h1 := hx j hj
          rw [Real.rpow_one] at h1
          have hsq := pow_le_pow_left' h1 2
          rw [mul_pow, mul_pow] at hsq
          refine (mul_le_mul_right hsq _).trans_eq ?_
          have hcancel : ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
              (ENNReal.ofReal ((2 : ℝ) ^ j)) ^ 2 = 1 := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
              inv_pow, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
          calc ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
                ((C_P : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((2 : ℝ) ^ j) ^ 2 *
                  maximalFunction volume
                    (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2)
              = (C_P : ℝ≥0∞) ^ 2 *
                  (ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ j) ^ 2) *
                  maximalFunction volume
                    (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2 := by
                ring
            _ = (C_P : ℝ≥0∞) ^ 2 *
                  maximalFunction volume
                    (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2 := by
                rw [hcancel, mul_one]
      _ = (C_P : ℝ≥0∞) ^ 2 * ∑ j ∈ kpShiftSet N d,
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (C_P : ℝ≥0∞) ^ 2 * ∑' j,
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2 :=
          mul_le_mul_right (sum_le_tsum (kpShiftSet N d)) _
  have huG_le : ∀ᵐ x, ‖uG x‖ ≤ M_g := by
    filter_upwards [hg_ae, hg_le] with x hx1 hx2
    rw [hx1]; exact hx2
  have hnormG : ‖uG‖ = ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ := by
    rw [BesselPotentialSpace.norm_toLp_eq]
    refine le_antisymm ?_ ?_
    · rw [← BesselPotentialSpace.inclusion_inclusion (by linarith : (1 : ℝ) - 1 ≤ 1)
        (by linarith : (0 : ℝ) ≤ 1 - 1)]
      exact BesselPotentialSpace.norm_inclusion_apply_le _ _
    · rw [← BesselPotentialSpace.inclusion_inclusion zero_le_one
        (by linarith : (1 : ℝ) - 1 ≤ 0)]
      exact BesselPotentialSpace.norm_inclusion_apply_le _ _
  calc ∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
          ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume
      ≤ ∫⁻ x, ((C_P : ℝ≥0∞) ^ 2 *
          ∑' j, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2) ^
            (2 : ℝ) ∂volume :=
        lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.rpow_le_rpow hx zero_le_two)
    _ = (C_P : ℝ≥0∞) ^ 4 * ∫⁻ x, (∑' j, maximalFunction volume
          (dyadicBlock (unitDyadicBump n) j uG : CoordinateSpace n → ℂ) x ^ 2) ^
            (2 : ℝ) ∂volume := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        rw [lintegral_const_mul' _ _ (by finiteness)]
        congr 1
        rw [ENNReal.rpow_two, ← pow_mul]
    _ ≤ (C_P : ℝ≥0∞) ^ 4 * ENNReal.ofReal (C_LP * M_g ^ 2 * ‖uG‖ ^ 2) :=
        mul_le_mul_right (hLP uG hMg huG_le) _
    _ = ENNReal.ofReal (C_B * M_g ^ 2 *
          ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ ^ 2) := by
        rw [← hnormG, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [C_B]; ring

private theorem ennreal_sq_sum_triple_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (a b c : Fin n → ℝ≥0∞) :
    (ENNReal.ofReal (8 * M) * ∑ l : Fin n, (a l + b l + c l)) ^ 2 ≤
      ENNReal.ofReal (192 * (n : ℝ) * M ^ 2) *
        ∑ l : Fin n, (a l ^ 2 + b l ^ 2 + c l ^ 2) := by
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)]
  have hsq2 := sq_sum_le_card_mul_sum_sq_ennreal (Finset.univ : Finset (Fin n))
    (fun l ↦ a l + b l + c l)
  rw [Finset.card_univ, Fintype.card_fin] at hsq2
  calc ENNReal.ofReal ((8 * M) ^ 2) * (∑ l : Fin n, (a l + b l + c l)) ^ 2
      ≤ ENNReal.ofReal ((8 * M) ^ 2) * ((n : ℝ≥0∞) * ∑ l : Fin n, (a l + b l + c l) ^ 2) :=
        mul_le_mul_right hsq2 _
    _ ≤ ENNReal.ofReal ((8 * M) ^ 2) *
          ((n : ℝ≥0∞) * ∑ l : Fin n, 3 * (a l ^ 2 + b l ^ 2 + c l ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun l _ ↦
          add_add_sq_le_three_mul_ennreal _ _ _) _) _
    _ = ENNReal.ofReal (192 * (n : ℝ) * M ^ 2) * ∑ l : Fin n, (a l ^ 2 + b l ^ 2 + c l ^ 2) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 3,
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private theorem ae_enorm_two_pow_mul_kpDelta_succ_le {n : ℕ}
    {C_mul : Fin n → ℝ≥0} {M_mul : ℝ}
    (hC_mul : ∀ (l : Fin n) (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume) v x‖ₑ ≤
        (C_mul l : ℝ≥0∞) * maximalFunction volume (v : CoordinateSpace n → ℂ) x)
    (hC_mul_le : ∀ l : Fin n, (C_mul l : ℝ≥0∞) ≤ ENNReal.ofReal M_mul)
    (F : H^{1}(CoordinateSpace n, ℂ)) (m : ℕ) :
    let uF := (BesselPotentialSpace.inclusion zero_le_one F).toLp
    let dF : Fin n → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun l ↦
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
        (BesselPotentialSpace.besselLineDerivCLM 1 (EuclideanSpace.single l 1) F)).toLp
    ∀ᵐ x, ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * ‖dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ ≤
      ENNReal.ofReal M_mul *
        ∑ l : Fin n,
          (maximalFunction volume
              (dyadicBlock (unitDyadicBump n) m (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 1) (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 2) (dF l) : CoordinateSpace n → ℂ) x) := by
  intro uF dF
  let Tm : Fin n → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
    fun l ↦ Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n m l).toLp ∞ volume)
  have hid' : (((2 : ℝ) ^ (m + 1) : ℂ)) • dyadicBlock (unitDyadicBump n) (m + 1) uF =
      ∑ l : Fin n,
        (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) +
          Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) +
          Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l))) := by
    refine (two_pow_smul_kpDelta_succ_eq_sum F m).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    simp only [Tm, dF, map_add]
  filter_upwards
    [Lp.coeFn_smul (((2 : ℝ) ^ (m + 1) : ℂ)) (dyadicBlock (unitDyadicBump n) (m + 1) uF),
    Lp.coeFn_fun_finsetSum Finset.univ (fun l : Fin n ↦
      Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) +
        Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) +
        Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l))),
    ae_all_iff.2 (fun l : Fin n ↦
      Lp.coeFn_add
        (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) +
          Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)))
        (Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l)))),
    ae_all_iff.2 (fun l : Fin n ↦
      Lp.coeFn_add (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)))
        (Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)))),
    ae_all_iff.2 (fun l : Fin n ↦ hC_mul l m (dyadicBlock (unitDyadicBump n) m (dF l))),
    ae_all_iff.2 (fun l : Fin n ↦ hC_mul l m (dyadicBlock (unitDyadicBump n) (m + 1) (dF l))),
    ae_all_iff.2 (fun l : Fin n ↦ hC_mul l m (dyadicBlock (unitDyadicBump n) (m + 2) (dF l)))]
    with x hsmul hsum hadd1 hadd2 hm0 hm1 hm2
  have heval : (((2 : ℝ) ^ (m + 1) : ℂ)) • dyadicBlock (unitDyadicBump n) (m + 1) uF x =
      ∑ l : Fin n,
        (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) x +
          Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) x +
          Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l)) x) := by
    have hfun : ((((((2 : ℝ) ^ (m + 1) : ℂ)) • dyadicBlock (unitDyadicBump n) (m + 1) uF :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n)))) : CoordinateSpace n → ℂ) x =
        (((∑ l : Fin n,
            (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) +
              Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) +
              Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l))) :
            Lp ℂ 2 (volume : Measure (CoordinateSpace n)))) : CoordinateSpace n → ℂ) x :=
      congrFun (congrArg (fun z : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) ↦
        (z : CoordinateSpace n → ℂ)) hid') x
    rw [hsmul, Pi.smul_apply] at hfun
    rw [hfun, hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hadd1 l, Pi.add_apply, hadd2 l, Pi.add_apply]
  have hsc : ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * ‖dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ =
      ‖(((2 : ℝ) ^ (m + 1) : ℂ)) • dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ := by
    rw [eNorm_smul]; congr 1
    rw [← ofReal_norm, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hsc, heval]
  calc ‖∑ l : Fin n,
          (Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) x +
            Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) x +
            Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l)) x)‖ₑ
      ≤ ∑ l : Fin n,
          (‖Tm l (dyadicBlock (unitDyadicBump n) m (dF l)) x‖ₑ +
            ‖Tm l (dyadicBlock (unitDyadicBump n) (m + 1) (dF l)) x‖ₑ +
            ‖Tm l (dyadicBlock (unitDyadicBump n) (m + 2) (dF l)) x‖ₑ) :=
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
          (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _))
    _ ≤ ∑ l : Fin n, ENNReal.ofReal M_mul *
          (maximalFunction volume
              (dyadicBlock (unitDyadicBump n) m (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 1) (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 2) (dF l) : CoordinateSpace n → ℂ) x) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [mul_add, mul_add]
        exact add_le_add
          (add_le_add ((hm0 l).trans (mul_le_mul_left (hC_mul_le l) _))
            ((hm1 l).trans (mul_le_mul_left (hC_mul_le l) _)))
          ((hm2 l).trans (mul_le_mul_left (hC_mul_le l) _))
    _ = ENNReal.ofReal M_mul * ∑ l : Fin n,
          (maximalFunction volume
              (dyadicBlock (unitDyadicBump n) m (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 1) (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 2) (dF l) : CoordinateSpace n → ℂ) x) :=
        (Finset.mul_sum _ _ _).symm

private theorem diag_eq_one_A_pt {n : ℕ}
    {C_mul : Fin n → ℝ≥0} {M_mul : ℝ} (hM_mul_pos : 0 < M_mul)
    (hC_mul : ∀ (l : Fin n) (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume) v x‖ₑ ≤
        (C_mul l : ℝ≥0∞) * maximalFunction volume (v : CoordinateSpace n → ℂ) x)
    (hC_mul_le : ∀ l : Fin n, (C_mul l : ℝ≥0∞) ≤ ENNReal.ofReal M_mul)
    (F : H^{1}(CoordinateSpace n, ℂ)) (N d j : ℕ) (hj : j ∈ kpShiftSet N d) :
    let uF := (BesselPotentialSpace.inclusion zero_le_one F).toLp
    let dF : Fin n → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun l ↦
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
        (BesselPotentialSpace.besselLineDerivCLM 1 (EuclideanSpace.single l 1) F)).toLp
    ∀ᵐ x, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
        ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2 ≤
      ENNReal.ofReal (192 * (n : ℝ) * M_mul ^ 2) *
        ∑ l : Fin n,
          (maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (j + d - 4) (dF l) : CoordinateSpace n → ℂ) x ^ 2 +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (j + d - 4 + 1) (dF l) :
                CoordinateSpace n → ℂ) x ^ 2 +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (j + d - 4 + 2) (dF l) :
                CoordinateSpace n → ℂ) x ^ 2) := by
  intro uF dF
  simp only [kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj
  set m : ℕ := j + d - 4
  have hkm : j + d - 3 = m + 1 := by omega
  have h2le : (2 : ℝ) ^ j ≤ 8 * (2 : ℝ) ^ (m + 1) := by
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (3 + (m + 1)) :=
      pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_add] at h1
    norm_num at h1 ⊢
    exact h1
  filter_upwards [ae_enorm_two_pow_mul_kpDelta_succ_le hC_mul hC_mul_le F m] with x hx
  have hlin : ENNReal.ofReal ((2 : ℝ) ^ j) *
        ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ≤
      ENNReal.ofReal (8 * M_mul) *
        ∑ l : Fin n,
          (maximalFunction volume
              (dyadicBlock (unitDyadicBump n) m (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 1) (dF l) : CoordinateSpace n → ℂ) x +
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) (m + 2) (dF l) : CoordinateSpace n → ℂ) x) := by
    rw [hkm]
    calc ENNReal.ofReal ((2 : ℝ) ^ j) * ‖dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ
        ≤ ENNReal.ofReal (8 * (2 : ℝ) ^ (m + 1)) *
            ‖dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal h2le) _
      _ = ENNReal.ofReal 8 *
            (ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
              ‖dyadicBlock (unitDyadicBump n) (m + 1) uF x‖ₑ) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      _ ≤ ENNReal.ofReal 8 * (ENNReal.ofReal M_mul * _) := mul_le_mul_right hx _
      _ = ENNReal.ofReal (8 * M_mul) * _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  have hsq := pow_le_pow_left' hlin 2
  rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)] at hsq
  exact hsq.trans (ennreal_sq_sum_triple_le hM_mul_pos.le _ _ _)

private theorem diag_eq_one_A_bound {n : ℕ}
    {C_LP : ℝ} (hCLP_pos : 0 < C_LP)
    (hLP : ∀ (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ}, 0 ≤ M →
      (∀ᵐ x, ‖u x‖ ≤ M) →
        ∫⁻ x, (∑' j, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) j u : CoordinateSpace n → ℂ) x ^ 2) ^ (2 : ℝ)
            ∂volume ≤
          ENNReal.ofReal (C_LP * M ^ 2 * ‖u‖ ^ 2))
    {C_mul : Fin n → ℝ≥0} {M_mul : ℝ} (hM_mul_pos : 0 < M_mul)
    (hC_mul : ∀ (l : Fin n) (j : ℕ) (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume) v x‖ₑ ≤
        (C_mul l : ℝ≥0∞) * maximalFunction volume (v : CoordinateSpace n → ℂ) x)
    (hC_mul_le : ∀ l : Fin n, (C_mul l : ℝ≥0∞) ≤ ENNReal.ofReal M_mul)
    (F : H^{1}(CoordinateSpace n, ℂ)) (f : CoordinateSpace n → ℂ)
    {M_gradf : ℝ} (hMgf : 0 ≤ M_gradf)
    (hf_c1 : ContDiff ℝ 1 f) (hf_grad : ∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf)
    (hf_ae : ((BesselPotentialSpace.inclusion zero_le_one F).toLp :
      CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (N d : ℕ) :
    let uF := (BesselPotentialSpace.inclusion zero_le_one F).toLp
    let C_A : ℝ := (576 * (n : ℝ) * M_mul ^ 2) ^ 2 * (n : ℝ) ^ 2 * C_LP * (2 * π) ^ 2
    ∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
        ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2) := by
  intro uF C_A
  set dF : Fin n → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun l ↦
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 1 - 1)
      (BesselPotentialSpace.besselLineDerivCLM 1 (EuclideanSpace.single l 1) F)).toLp
  have hdF_ae : ∀ l : Fin n, ∀ᵐ x, ‖dF l x‖ ≤ M_gradf := fun l ↦ by
    filter_upwards [ae_eq_fderiv_besselLineDerivCLM F hf_c1 hf_ae
      (EuclideanSpace.single l (1 : ℝ))] with x hx
    rw [hx]
    refine ((fderiv ℝ f x).le_opNorm _).trans ?_
    have h1 : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [h1, mul_one]
    exact hf_grad x
  have hdF_norm : ∀ l : Fin n, ‖dF l‖ ≤ 2 * π * ‖F‖ := fun l ↦ by
    rw [BesselPotentialSpace.norm_toLp_eq]
    have hinc := BesselPotentialSpace.norm_inclusion_apply_le (by linarith : (0 : ℝ) ≤ 1 - 1)
      (BesselPotentialSpace.besselLineDerivCLM 1 (EuclideanSpace.single l (1 : ℝ)) F)
    refine hinc.trans ?_
    have hop := (BesselPotentialSpace.besselLineDerivCLM (E := CoordinateSpace n) (F := ℂ)
      1 (EuclideanSpace.single l (1 : ℝ))).le_of_opNorm_le
      (BesselPotentialSpace.norm_besselLineDerivCLM_le 1 (EuclideanSpace.single l (1 : ℝ))) F
    have h1 : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [h1, mul_one] at hop
    exact hop
  have hpt_sum : ∀ᵐ x,
      ∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
          ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2 ≤
        ENNReal.ofReal (576 * (n : ℝ) * M_mul ^ 2) *
          ∑ l : Fin n, ∑' q,
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2 := by
    filter_upwards [(ae_ball_iff (kpShiftSet N d).countable_toSet).2
      fun j hj ↦ diag_eq_one_A_pt hM_mul_pos hC_mul hC_mul_le F N d j hj] with x hx
    have hshift_le : ∀ (l : Fin n) (r : ℕ),
        ∑ j ∈ kpShiftSet N d, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) (j + d - 4 + r) (dF l) :
              CoordinateSpace n → ℂ) x ^ 2 ≤
          ∑' q, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2 := by
      intro l r
      have himg : ∑ j ∈ kpShiftSet N d, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) (j + d - 4 + r) (dF l) :
              CoordinateSpace n → ℂ) x ^ 2 =
          ∑ q ∈ (kpShiftSet N d).image (fun j ↦ j + d - 4 + r),
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2 := by
        rw [Finset.sum_image]
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, kpShiftSet, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
        dsimp only at heq; omega
      rw [himg]
      exact sum_le_tsum _
    calc ∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
            ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2
        ≤ ∑ j ∈ kpShiftSet N d, ENNReal.ofReal (192 * (n : ℝ) * M_mul ^ 2) *
            ∑ l : Fin n,
              (maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2 +
                maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4 + 1) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2 +
                maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4 + 2) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2) :=
          Finset.sum_le_sum fun j hj ↦ hx j hj
      _ = ENNReal.ofReal (192 * (n : ℝ) * M_mul ^ 2) *
            ∑ l : Fin n,
              ((∑ j ∈ kpShiftSet N d, maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4 + 0) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2) +
                (∑ j ∈ kpShiftSet N d, maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4 + 1) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2) +
                (∑ j ∈ kpShiftSet N d, maximalFunction volume
                  (dyadicBlock (unitDyadicBump n) (j + d - 4 + 2) (dF l) :
                    CoordinateSpace n → ℂ) x ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by
            simp only [Finset.sum_add_distrib, add_zero]
      _ ≤ ENNReal.ofReal (192 * (n : ℝ) * M_mul ^ 2) *
            ∑ l : Fin n, 3 * ∑' q,
              maximalFunction volume
                (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2 := by
          refine mul_le_mul_right (Finset.sum_le_sum fun l _ ↦ ?_) _
          set T := ∑' q, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2
          have h3 : (3 : ℝ≥0∞) * T = T + T + T := by ring
          rw [h3]
          exact add_le_add (add_le_add (hshift_le l 0) (hshift_le l 1)) (hshift_le l 2)
      _ = ENNReal.ofReal (576 * (n : ℝ) * M_mul ^ 2) *
            ∑ l : Fin n, ∑' q,
              maximalFunction volume
                (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_ofNat 3,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hmeas_l : ∀ l : Fin n, AEMeasurable (fun x ↦
      (∑' q, maximalFunction volume
        (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2) ^
        (2 : ℝ)) volume := fun l ↦
    (AEMeasurable.tsum fun q ↦
      ((measurable_maximalFunction volume _).pow_const 2).aemeasurable).pow_const (2 : ℝ)
  calc ∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
          ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume
      ≤ ∫⁻ x, (ENNReal.ofReal (576 * (n : ℝ) * M_mul ^ 2) *
          ∑ l : Fin n, ∑' q,
            maximalFunction volume
              (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2) ^
            (2 : ℝ) ∂volume :=
        lintegral_mono_ae (hpt_sum.mono fun x hx ↦ ENNReal.rpow_le_rpow hx zero_le_two)
    _ ≤ ∫⁻ x, ENNReal.ofReal ((576 * (n : ℝ) * M_mul ^ 2) ^ 2) *
          ((n : ℝ≥0∞) * ∑ l : Fin n,
            (∑' q, maximalFunction volume
              (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2) ^
              (2 : ℝ)) ∂volume := by
        refine lintegral_mono fun x ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (by positivity)]
        refine mul_le_mul_right ?_ _
        have h := sq_sum_le_card_mul_sum_sq_ennreal (Finset.univ : Finset (Fin n))
          (fun l ↦ ∑' q, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2)
        rw [Finset.card_univ, Fintype.card_fin] at h
        simpa only [ENNReal.rpow_two] using h
    _ = ENNReal.ofReal ((576 * (n : ℝ) * M_mul ^ 2) ^ 2) * (n : ℝ≥0∞) *
          ∑ l : Fin n, ∫⁻ x, (∑' q, maximalFunction volume
            (dyadicBlock (unitDyadicBump n) q (dF l) : CoordinateSpace n → ℂ) x ^ 2) ^
            (2 : ℝ) ∂volume := by
        simp_rw [← mul_assoc]
        rw [lintegral_const_mul' _ _ (by finiteness),
          lintegral_finsetSum' Finset.univ (fun l _ ↦ hmeas_l l)]
    _ ≤ ENNReal.ofReal ((576 * (n : ℝ) * M_mul ^ 2) ^ 2) * (n : ℝ≥0∞) *
          ∑ l : Fin n, ENNReal.ofReal (C_LP * M_gradf ^ 2 * (2 * π * ‖F‖) ^ 2) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun l _ ↦ ?_) _
        refine (hLP (dF l) hMgf (hdF_ae l)).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hdF_norm l) 2) (by positivity)
    _ = ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [C_A]; ring

/-- Fixed-shift diagonal bound for `s = 1` (`n ≥ 1`), via `L⁴` Fefferman–Stein and
Littlewood–Paley square-function inequalities. -/
private theorem exists_norm_shift_diag_le_of_eq_one {n : ℕ} [Nontrivial (CoordinateSpace n)]
    {p : Symbol n ℂ ℂ 1} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{1}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_gradf M_g : ℝ) (hMf : 0 ≤ M_f),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion zero_le_one F).toLp x‖ ≤ M_f) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion zero_le_one F).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion zero_le_one G).toLp :
          CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∀ (N d : ℕ), d < 7 →
          ‖∑ j ∈ (kpShiftSet N d).attach,
            lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3)
                (BesselPotentialSpace.inclusion zero_le_one F).toLp)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
              ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
                (dyadicBlock (unitDyadicBump n) j.1
                  (BesselPotentialSpace.inclusion zero_le_one G).toLp))‖ ≤
            C * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ +
              ‖F‖ * M_g) := by
  obtain ⟨C_P, hP_max⟩ := exists_ae_enorm_quantizeLp_kpPiece_le_maximalFunction hp
  obtain ⟨C_LP, hCLP_pos, hLP⟩ := exists_lintegral_tsum_maximalFunction_kpDelta_sq_le n
  have hmul_max : ∀ l : Fin n, ∃ C : ℝ≥0, ∀ (j : ℕ)
      (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))),
      ∀ᵐ x, ‖Lp.fourierMultiplierCLM ℂ ((kpDerivMulDil n j l).toLp ∞ volume) v x‖ₑ ≤
        (C : ℝ≥0∞) * maximalFunction volume (v : CoordinateSpace n → ℂ) x :=
    exists_ae_enorm_kpDerivMulDil_le_maximalFunction n
  choose C_mul hC_mul using hmul_max
  set M_mul : ℝ := (∑ l : Fin n, (C_mul l : ℝ)) + 1
  have hM_mul_pos : 0 < M_mul := by
    have : 0 ≤ ∑ l : Fin n, (C_mul l : ℝ) := Finset.sum_nonneg fun l _ ↦ NNReal.coe_nonneg _
    linarith
  have hC_mul_le : ∀ l : Fin n, (C_mul l : ℝ≥0∞) ≤ ENNReal.ofReal M_mul := fun l ↦ by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (C_mul l : ℝ) ≤ ∑ l' : Fin n, (C_mul l' : ℝ) :=
      Finset.single_le_sum (fun l' _ ↦ NNReal.coe_nonneg (C_mul l')) (Finset.mem_univ l)
    linarith
  set C_A : ℝ := (576 * (n : ℝ) * M_mul ^ 2) ^ 2 * (n : ℝ) ^ 2 * C_LP * (2 * π) ^ 2
  set C_B : ℝ := (C_P : ℝ) ^ 4 * C_LP
  have hCA_nn : 0 ≤ C_A := by positivity
  have hCB_nn : 0 ≤ C_B := by positivity
  set C : ℝ := max (Real.sqrt (Real.sqrt C_A * Real.sqrt C_B)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun F G f g M_f M_gradf M_g hMf hMgf hMg hf_c1 hf_grad hf_le hg_le hf_ae hg_ae N d _ ↦ ?_⟩
  let uF := (BesselPotentialSpace.inclusion zero_le_one F).toLp
  let uG := (BesselPotentialSpace.inclusion zero_le_one G).toLp
  let Pj := fun j ↦ (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
  let W := ∑ j ∈ (kpShiftSet N d).attach,
    lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
      (Pj j.1 (dyadicBlock (unitDyadicBump n) j.1 uG))
  change ‖W‖ ≤ _
  have hred := lintegral_enorm_sum_lpMulLp_sq_le (kpShiftSet N d)
    (fun j ↦ dyadicBlock (unitDyadicBump n) (j + d - 3) uF)
    (fun j ↦ Pj j (dyadicBlock (unitDyadicBump n) j uG))
    (fun _ ↦ 2 * dyadicKernelL1 (unitDyadicBump n) * M_f)
    (fun j _ ↦ ae_norm_dyadicBlock_le (unitDyadicBump n) (j + d - 3) hMf hf_le)
    (fun j ↦ (2 : ℝ) ^ j) (fun _ _ ↦ by positivity)
  have hB_bound := diag_eq_one_B_bound hp hP_max hLP G g hMg hg_le hg_ae N d
  have hA_bound := diag_eq_one_A_bound hCLP_pos hLP hM_mul_pos hC_mul hC_mul_le F f hMgf hf_c1
    hf_grad hf_ae N d
  have hprod : ENNReal.ofReal (‖W‖ ^ 2) ≤
      ENNReal.ofReal (Real.sqrt C_A * Real.sqrt C_B *
        (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖) *
        (‖F‖ * M_g)) := by
    have hA12 : (∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) *
          ‖dyadicBlock (unitDyadicBump n) (j + d - 3) uF x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hA_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hB12 : (∫⁻ x, (∑ j ∈ kpShiftSet N d, ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹ ^ 2) *
          ‖Pj j (dyadicBlock (unitDyadicBump n) j uG) x‖ₑ ^ 2) ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (C_B * M_g ^ 2 *
          ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ ^ 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hB_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hA_r : (ENNReal.ofReal (C_A * M_gradf ^ 2 * ‖F‖ ^ 2)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt C_A * M_gradf * ‖F‖) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul hCA_nn,
        Real.sqrt_sq hMgf, Real.sqrt_sq (norm_nonneg F)]
    have hB_r : (ENNReal.ofReal (C_B * M_g ^ 2 *
          ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖ ^ 2)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt C_B * M_g *
          ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul hCB_nn,
        Real.sqrt_sq hMg, Real.sqrt_sq (norm_nonneg _)]
    rw [hA_r] at hA12
    rw [hB_r] at hB12
    refine hred.trans ((mul_le_mul' hA12 hB12).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hreal : ‖W‖ ^ 2 ≤
      Real.sqrt C_A * Real.sqrt C_B *
        (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖) *
        (‖F‖ * M_g) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hprod
  set X : ℝ := M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : (1 : ℝ) - 1 ≤ 1) G‖
  set Y : ℝ := ‖F‖ * M_g
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hsq : ‖W‖ ^ 2 ≤ (C * (X + Y)) ^ 2 := by
    have hXY : X * Y ≤ (X + Y) ^ 2 := by nlinarith
    have hCge : Real.sqrt (Real.sqrt C_A * Real.sqrt C_B) ≤ C := le_max_left _ _
    have hCsq : Real.sqrt C_A * Real.sqrt C_B ≤ C ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    calc ‖W‖ ^ 2
        ≤ (Real.sqrt C_A * Real.sqrt C_B) * (X * Y) := by linarith
      _ ≤ C ^ 2 * (X + Y) ^ 2 :=
          mul_le_mul hCsq hXY (mul_nonneg hX hY) (sq_nonneg C)
      _ = (C * (X + Y)) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg W) (by positivity)).1 hsq

/-! ### Splitting `kpDiagTerm` into shifts and unified diagonal bound -/

/-- Splitting `kpDiagTerm` into the 7 fixed shifts `k = j + d - 3` (`0 ≤ d < 7`). -/
private theorem kpDiagTerm_eq_sum_shifts {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (N : ℕ) :
    kpDiagTerm hp uF uG hMf hf_le N =
      ∑ d ∈ Finset.range 7,
        ∑ j ∈ (kpShiftSet N d).attach,
          lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3) uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
            ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
              (dyadicBlock (unitDyadicBump n) j.1 uG)) := by
  set term : ℕ → ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun j k ↦
    lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
      ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
        (dyadicBlock (unitDyadicBump n) j uG))
  have hinner : ∀ j ∈ Finset.Ico 4 (N + 1),
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
        term j k =
      ∑ d ∈ (Finset.range 7).filter (fun d ↦ j + d - 3 ≤ N), term j (j + d - 3) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    refine Finset.sum_bij (fun k _ ↦ k + 3 - j) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      refine ⟨j + d - 3, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      congr 1; omega
  calc kpDiagTerm hp uF uG hMf hf_le N
      = ∑ j ∈ Finset.Ico 4 (N + 1),
          ∑ d ∈ (Finset.range 7).filter (fun d ↦ j + d - 3 ≤ N), term j (j + d - 3) :=
        Finset.sum_congr rfl hinner
    _ = ∑ j ∈ Finset.Ico 4 (N + 1),
          ∑ d ∈ Finset.range 7, if j + d - 3 ≤ N then term j (j + d - 3) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter _ _
    _ = ∑ d ∈ Finset.range 7,
          ∑ j ∈ Finset.Ico 4 (N + 1), if j + d - 3 ≤ N then term j (j + d - 3) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.range 7,
          ∑ j ∈ kpShiftSet N d, term j (j + d - 3) := by
        refine Finset.sum_congr rfl fun d _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ d ∈ Finset.range 7,
          ∑ j ∈ (kpShiftSet N d).attach, term j.1 (j.1 + d - 3) := by
        refine Finset.sum_congr rfl fun d _ ↦
          (Finset.sum_attach _ (fun j ↦ term j (j + d - 3))).symm

/-- Unified `L²` bound on `kpDiagTerm` for all `0 < s` (when `CoordinateSpace n` is nontrivial). -/
theorem exists_norm_diagonal_le {n : ℕ} [Nontrivial (CoordinateSpace n)] {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_gradf M_g : ℝ) (hMf : 0 ≤ M_f),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∀ N : ℕ,
          ‖kpDiagTerm hp (BesselPotentialSpace.inclusion hs.le F).toLp
              (BesselPotentialSpace.inclusion hs.le G).toLp hMf hf_le N‖ ≤
            C * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) := by
  have hshift : ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) (f g : CoordinateSpace n → ℂ)
        (M_f M_gradf M_g : ℝ) (hMf : 0 ≤ M_f),
        0 ≤ M_gradf → 0 ≤ M_g →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f) →
        (∀ᵐ x, ‖g x‖ ≤ M_g) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (((BesselPotentialSpace.inclusion hs.le G).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] g) →
        ∀ (N d : ℕ), d < 7 →
          ‖∑ j ∈ (kpShiftSet N d).attach,
            lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3)
                (BesselPotentialSpace.inclusion hs.le F).toLp)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
              ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
                (dyadicBlock (unitDyadicBump n) j.1
                  (BesselPotentialSpace.inclusion hs.le G).toLp))‖ ≤
            C₁ * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
              ‖F‖ * M_g) := by
    by_cases hs1 : s = 1
    · subst hs1
      exact exists_norm_shift_diag_le_of_eq_one hp
    · exact exists_norm_shift_diag_le_of_ne_one hs hs1 hp
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hshift
  refine ⟨7 * C₁, by positivity,
    fun F G f g M_f M_gradf M_g hMf hMgf hMg hf_c1 hf_grad hf_le hg_le hf_ae hg_ae N ↦ ?_⟩
  rw [kpDiagTerm_eq_sum_shifts]
  calc ‖∑ d ∈ Finset.range 7,
          ∑ j ∈ (kpShiftSet N d).attach,
            lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3)
                (BesselPotentialSpace.inclusion hs.le F).toLp)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
              ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
                (dyadicBlock (unitDyadicBump n) j.1
                  (BesselPotentialSpace.inclusion hs.le G).toLp))‖
      ≤ ∑ d ∈ Finset.range 7,
          ‖∑ j ∈ (kpShiftSet N d).attach,
            lpMulLp (dyadicBlock (unitDyadicBump n) (j.1 + d - 3)
                (BesselPotentialSpace.inclusion hs.le F).toLp)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) (j.1 + d - 3) hMf hf_le)
              ((kpPiece p j.1).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j.1)
                (dyadicBlock (unitDyadicBump n) j.1
                  (BesselPotentialSpace.inclusion hs.le G).toLp))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.range 7,
          C₁ * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
            ‖F‖ * M_g) :=
        Finset.sum_le_sum fun d hd ↦
          hC₁ F G f g M_f M_gradf M_g hMf hMgf hMg hf_c1 hf_grad hf_le hg_le hf_ae hg_ae N d
            (Finset.mem_range.1 hd)
    _ = (7 * C₁) * (M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ +
          ‖F‖ * M_g) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end TauCeti
