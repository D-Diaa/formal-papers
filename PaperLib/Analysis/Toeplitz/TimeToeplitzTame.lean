module

public import PaperLib.Analysis.Toeplitz.TimeToeplitzOperator
public import PaperLib.Analysis.TorusSobolev.SplitSobolevNorm

import Mathlib.Analysis.MeanInequalities

/-!
# Reconstruction and Tame Off-Diagonal Estimates for Time-Toeplitz Operators

Constructs continuous linear time-Toeplitz operators from off-diagonal square-summable Fourier
kernels (`mkTimeToeplitzOp`) and establishes tame Sobolev composition and action inequalities
(`offDiagTameConst`, `HasOffDiagBound.comp`, `offDiagNorm_comp_le`, `applyToeplitzOp`,
`splitNorm_applyToeplitzOp_le`).

## Main declarations

* `UnitAddTorus.mkTimeToeplitzOp`, `UnitAddTorus.mFourierCoeff_mkTimeToeplitzOp`,
  `UnitAddTorus.fourierMatrixCoeff_mkTimeToeplitzOp`,
  `UnitAddTorus.eq_mkTimeToeplitzOp_of_fourierMatrixCoeff_eq`,
  `UnitAddTorus.isTimeToeplitz_mkTimeToeplitzOp`.
* `UnitAddTorus.offDiagTameConst`, `UnitAddTorus.HasOffDiagBound.comp`,
  `UnitAddTorus.offDiagNorm_comp_le`, `UnitAddTorus.offDiagNorm_comp_le_mul`.
* `UnitAddTorus.memFracSobolev_apply_of_hasOffDiagBound`,
  `UnitAddTorus.splitNorm_apply_le_of_hasOffDiagBound`,
  `UnitAddTorus.applyToeplitzOp`, `UnitAddTorus.splitNorm_applyToeplitzOp_le`.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace UnitAddTorus

open FracSobolev

/-! ### 1. Operator Reconstruction from Off-Diagonal Square-Summable Kernels -/

section Reconstruction

private def sumElimEquiv (ι₁ ι₂ : Type*) : (ι₁ → ℤ) × (ι₂ → ℤ) ≃ (ι₁ ⊕ ι₂ → ℤ) where
  toFun p := Sum.elim p.1 p.2
  invFun k := (fun i ↦ k (Sum.inl i), fun j ↦ k (Sum.inr j))
  left_inv _ := by ext <;> rfl
  right_inv k := by ext x; cases x <;> rfl

@[simp] private theorem sumElimEquiv_apply {ι₁ ι₂ : Type*} (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    sumElimEquiv ι₁ ι₂ p = Sum.elim p.1 p.2 := by rfl

@[simp] private theorem sumElimEquiv_symm_elim {ι₁ ι₂ : Type*} (l : ι₁ → ℤ) (j : ι₂ → ℤ) :
    (sumElimEquiv ι₁ ι₂).symm (Sum.elim l j) = (l, j) := by rfl

private def fstZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) : ι₁ → ℤ := fun i ↦ k (Sum.inl i)

private def sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) : ι₂ → ℤ := fun j ↦ k (Sum.inr j)

private theorem sumElim_fstZ_sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) :
    Sum.elim (fstZ k) (sndZ k) = k := by ext x; cases x <;> rfl

private theorem sumElim_sub_fstZ_sndZ {ι₁ ι₂ : Type*} (k : ι₁ ⊕ ι₂ → ℤ) (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    Sum.elim (fstZ k - p.1) (sndZ k - p.2) = k - Sum.elim p.1 p.2 := by ext x; cases x <;> rfl

private theorem rpow_le_max_mul_rpow_od {a b c₁ c₂ s : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (h1 : a ≤ c₁ * b) (h2 : b ≤ c₂ * a) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a) :
    a ^ s ≤ max (c₁ ^ s) (c₂ ^ (-s)) * b ^ s := by
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow ha0 h1 hs).trans ((Real.mul_rpow hc1.le hb0).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb0 s))
  · rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · have ha' : a = 0 := le_antisymm (by simpa using h1) ha0
      subst ha'; by_cases hs0 : s = 0 <;> simp [hs0]
    · have hr := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hc2) hbpos)
        ((inv_mul_le_iff₀ hc2).2 h2) hs
      rw [Real.mul_rpow (inv_pos.2 hc2).le hb0, ← Real.rpow_neg_one, ← Real.rpow_mul hc2.le,
        neg_one_mul] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb0 s))

private theorem torusBracketSq_rpow_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : ℝ) (k : ι₁ ⊕ ι₂ → ℤ) :
    let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
    torusBracketSq k ^ s ≤ max (3 ^ s) (C ^ (-2 * s)) * torusSplitBracket k ^ (2 * s) ∧
      torusSplitBracket k ^ (2 * s) ≤ max (C ^ (2 * s)) (3 ^ (-s)) * torusBracketSq k ^ s := by
  let C : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  have hC : 1 ≤ C := le_max_left _ _
  have hsq : torusSplitBracket k ^ 2 ≤ C ^ 2 * torusBracketSq k := by
    have h := pow_le_pow_left₀ (torusSplitBracket_pos k).le
      (torusSplitBracket_le_mul_sqrt_torusBracketSq k) 2
    rwa [mul_pow, Real.sq_sqrt (torusBracketSq_pos k).le] at h
  have h1 := rpow_le_max_mul_rpow_od (by norm_num) (pow_pos (by linarith : 0 < C) 2)
    (torusBracketSq_le_three_mul_torusSplitBracket_sq k) hsq (sq_nonneg _)
    (torusBracketSq_pos k).le (s := s)
  have h2 := rpow_le_max_mul_rpow_od (pow_pos (by linarith : 0 < C) 2) (by norm_num)
    hsq (torusBracketSq_le_three_mul_torusSplitBracket_sq k) (torusBracketSq_pos k).le
    (sq_nonneg _) (s := s)
  have h2s (x : ℝ) (hx : 0 ≤ x) (t : ℝ) : (x ^ (2 : ℕ)) ^ t = x ^ (2 * t) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; simp
  rw [h2s _ (torusSplitBracket_pos k).le] at h1 h2
  rw [h2s _ (by linarith : 0 ≤ C)] at h1 h2
  rw [show (2 : ℝ) * -s = -2 * s by ring] at h1
  exact ⟨h1, h2⟩

private theorem norm_ofCoefficients_le {d : Type*} [Fintype d] {s : ℝ} (c : (d → ℤ) → ℂ)
    (hs : Summable fun k : d → ℤ ↦ torusBracketSq k ^ s * ‖c k‖ ^ 2)
    (hl2 : Summable fun k : d → ℤ ↦ ‖c k‖ ^ 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∑' k : d → ℤ, torusBracketSq k ^ s * ‖c k‖ ^ 2 ≤ M ^ 2) :
    ‖ofCoefficients c hs hl2‖ ≤ M := by
  have hsq : ‖ofCoefficients c hs hl2‖ ^ 2 ≤ M ^ 2 := by
    rw [norm_sq_eq_tsum]
    exact (tsum_congr fun k ↦ by rw [mFourierCoeff_ofCoefficients]).trans_le hbd
  nlinarith [norm_nonneg (ofCoefficients c hs hl2)]

private theorem rpow_two_mul_sq_od {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm r 2]

private theorem l1_sq_le_of_weighted_l2_od {κ : Type*} {w a : κ → ℝ} {s₀ : ℝ}
    (hw1 : ∀ k, 1 ≤ w k) (ha0 : ∀ k, 0 ≤ a k)
    (hw : Summable fun k ↦ w k ^ (-2 * s₀)) (ha : Summable fun k ↦ w k ^ (2 * s₀) * a k ^ 2) :
    Summable a ∧
      (∑' k, a k) ^ 2 ≤ (∑' k, w k ^ (-2 * s₀)) * ∑' k, w k ^ (2 * s₀) * a k ^ 2 := by
  have hwpos (k : κ) : 0 < w k := zero_lt_one.trans_le (hw1 k)
  have hu2 : Summable fun k ↦ (w k ^ (-s₀)) ^ 2 :=
    hw.congr fun k ↦ by rw [rpow_two_mul_sq_od (hwpos k).le]; ring_nf
  have hv2 : Summable fun k ↦ (w k ^ s₀ * a k) ^ 2 :=
    ha.congr fun k ↦ by rw [mul_pow, rpow_two_mul_sq_od (hwpos k).le]
  have hbound (S : Finset κ) : ∑ k ∈ S, a k ≤
      Real.sqrt (∑' k, w k ^ (-2 * s₀)) * Real.sqrt (∑' k, w k ^ (2 * s₀) * a k ^ 2) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun k ↦ w k ^ (-s₀)) fun k ↦ w k ^ s₀ * a k
    simp_rw [fun k ↦ show w k ^ (-s₀) * (w k ^ s₀ * a k) = a k by
      rw [← mul_assoc, ← Real.rpow_add (hwpos k), neg_add_cancel, Real.rpow_zero, one_mul]] at hcs
    exact hcs.trans (mul_le_mul
      (Real.sqrt_le_sqrt ((hu2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq
        (tsum_congr fun k ↦ by rw [rpow_two_mul_sq_od (hwpos k).le]; ring_nf)))
      (Real.sqrt_le_sqrt ((hv2.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq
        (tsum_congr fun k ↦ by rw [mul_pow, rpow_two_mul_sq_od (hwpos k).le])))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨summable_of_sum_le ha0 hbound, ?_⟩
  have hsq := pow_le_pow_left₀ (tsum_nonneg ha0) (Real.tsum_le_of_sum_le ha0 hbound) 2
  rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun k ↦ Real.rpow_nonneg (hwpos k).le _),
    Real.sq_sqrt (tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _)
      (sq_nonneg _))] at hsq

private theorem tame_rpow_seqConv_nonneg {κ : Type*} [AddCommGroup κ] {w a b : κ → ℝ}
    {s₀ s r : ℝ} (hw1 : ∀ k, 1 ≤ w k) (hw_add : ∀ k₁ k₂, w (k₁ + k₂) ≤ w k₁ + w k₂)
    (hs₀ : 0 ≤ s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) (hw : Summable fun k ↦ w k ^ (-2 * s₀))
    (ha : Summable fun k ↦ w k ^ (2 * s) * a k ^ 2)
    (hb : Summable fun k ↦ w k ^ (2 * r) * b k ^ 2) :
    Summable (fun k ↦ w k ^ (2 * r) * nnSeqConv a b k ^ 2) ∧
      ∑' k, w k ^ (2 * r) * nnSeqConv a b k ^ 2 ≤ 4 * 2 ^ (2 * r) * (∑' k, w k ^ (-2 * s₀)) *
        (∑' k, w k ^ (2 * s) * a k ^ 2) * (∑' k, w k ^ (2 * r) * b k ^ 2) := by
  have hwpos (k : κ) : 0 < w k := zero_lt_one.trans_le (hw1 k)
  have hw_s : Summable fun k ↦ w k ^ (-2 * s) := Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (hwpos k).le _)
    (fun k ↦ Real.rpow_le_rpow_of_exponent_le (hw1 k) (by linarith)) hw
  have ha_s₀ : Summable fun k ↦ w k ^ (2 * s₀) * a k ^ 2 := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hw1 k) (by linarith)) (sq_nonneg _)) ha
  obtain ⟨ha_l1, ha_l1_sq⟩ := l1_sq_le_of_weighted_l2_od hw1 ha0 hw ha_s₀
  let B₁ : κ → ℝ := fun k ↦ w k ^ r * b k
  let A₂ : κ → ℝ := fun k ↦ w k ^ s * a k
  let B₂ : κ → ℝ := fun k ↦ w k ^ (-s) * B₁ k
  have hB1_0 (k : κ) : 0 ≤ B₁ k := mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (hb0 k)
  have hA2_0 (k : κ) : 0 ≤ A₂ k := mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (ha0 k)
  have hB2_0 (k : κ) : 0 ≤ B₂ k := mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (hB1_0 k)
  have hB1_l2 : Summable fun k ↦ B₁ k ^ 2 :=
    hb.congr fun k ↦ by simp only [B₁, mul_pow, rpow_two_mul_sq_od (hwpos k).le]
  have hA2_l2 : Summable fun k ↦ A₂ k ^ 2 :=
    ha.congr fun k ↦ by simp only [A₂, mul_pow, rpow_two_mul_sq_od (hwpos k).le]
  have hB2_ws : Summable fun k ↦ w k ^ (2 * s) * B₂ k ^ 2 := hB1_l2.congr fun k ↦ by
    simp only [B₂, mul_pow, rpow_two_mul_sq_od (hwpos k).le, ← mul_assoc,
      ← Real.rpow_add (hwpos k), show 2 * s + 2 * (-s) = 0 by ring, Real.rpow_zero, one_mul]
  obtain ⟨hB2_l1, hB2_l1_sq⟩ := l1_sq_le_of_weighted_l2_od hw1 hB2_0 hw_s hB2_ws
  have hpt (k : κ) : w k ^ (2 * r) * nnSeqConv a b k ^ 2 ≤ 2 * 2 ^ (2 * r) *
      (nnSeqConv a B₁ k ^ 2 + nnSeqConv B₂ A₂ k ^ 2) := by
    have hs1 : Summable fun m ↦ a m * b (k - m) := by
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (hb0 _)) (fun m ↦ ?_)
        ((hA2_l2.add ((Equiv.subLeft k).summable_iff.2 hB1_l2)).mul_left (1 / 2))
      have h1 : a m ≤ A₂ m :=
        le_mul_of_one_le_left (ha0 m) (Real.one_le_rpow (hw1 m) (hs₀.trans hss))
      have h2 : b (k - m) ≤ B₁ (k - m) :=
        le_mul_of_one_le_left (hb0 _) (Real.one_le_rpow (hw1 _) hr0)
      change a m * b (k - m) ≤ 1 / 2 * (A₂ m ^ 2 + B₁ (k - m) ^ 2)
      nlinarith [sq_nonneg (A₂ m - B₁ (k - m)), mul_le_mul h1 h2 (hb0 _) (hA2_0 m)]
    have hs2 := summable_mul_sub_of_l1_l2 ha0 hB1_0 ha_l1 hB1_l2 k
    have hs3 : Summable fun m ↦ A₂ m * B₂ (k - m) :=
      ((Equiv.subLeft k).summable_iff.2
        (summable_mul_sub_of_l1_l2 hB2_0 hA2_0 hB2_l1 hA2_l2 k)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
    have hts : w k ^ r * nnSeqConv a b k ≤ 2 ^ r * (nnSeqConv a B₁ k + nnSeqConv B₂ A₂ k) := by
      rw [nnSeqConv_apply, ← tsum_mul_left, nnSeqConv_comm B₂ A₂ k, nnSeqConv_apply,
        nnSeqConv_apply, ← hs2.tsum_add hs3, ← tsum_mul_left]
      refine (hs1.mul_left _).tsum_le_tsum (fun m ↦ ?_) ((hs2.add hs3).mul_left _)
      have hadd_km : w k ≤ w m + w (k - m) := by simpa [add_sub_cancel] using hw_add m (k - m)
      rcases le_total (w m) (w (k - m)) with hwm | hwm
      · have hpr : w k ^ r ≤ 2 ^ r * w (k - m) ^ r :=
          (Real.rpow_le_rpow (hwpos k).le (by linarith) hr0).trans_eq
            (Real.mul_rpow zero_le_two (hwpos _).le)
        calc w k ^ r * (a m * b (k - m)) ≤ 2 ^ r * (a m * B₁ (k - m)) :=
              (mul_le_mul_of_nonneg_right hpr (mul_nonneg (ha0 m) (hb0 _))).trans_eq
                (by simp only [B₁]; ring)
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (mul_nonneg (hA2_0 m) (hB2_0 _))) (by positivity)
      · have hpr : w k ^ r ≤ 2 ^ r * w m ^ r :=
          (Real.rpow_le_rpow (hwpos k).le (by linarith) hr0).trans_eq
            (Real.mul_rpow zero_le_two (hwpos _).le)
        have h1 : w m ^ r * (a m * b (k - m)) ≤ A₂ m * B₂ (k - m) := by
          have hsr := Real.rpow_le_rpow_of_nonpos (hwpos _) hwm
            (neg_nonpos.2 (sub_nonneg.2 hrs))
          have hwm_r : w m ^ r = w m ^ s * w m ^ (-(s - r)) := by
            rw [← Real.rpow_add (hwpos m)]; congr 1; ring
          have hB2_eq : w (k - m) ^ (-(s - r)) * b (k - m) = B₂ (k - m) := by
            simp only [B₂, B₁, ← mul_assoc, ← Real.rpow_add (hwpos _)]; congr 2; ring
          calc w m ^ r * (a m * b (k - m))
              = (w m ^ s * a m) * (w m ^ (-(s - r)) * b (k - m)) := by rw [hwm_r]; ring
            _ ≤ (w m ^ s * a m) * (w (k - m) ^ (-(s - r)) * b (k - m)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr (hb0 _)) (hA2_0 m)
            _ = _ := by rw [hB2_eq]
        exact (mul_le_mul_of_nonneg_right hpr (mul_nonneg (ha0 m) (hb0 _))).trans <|
          (le_of_eq (by ring : 2 ^ r * w m ^ r * (a m * b (k - m)) =
            2 ^ r * (w m ^ r * (a m * b (k - m))))).trans <|
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (mul_nonneg (ha0 m) (hB1_0 _)) h1)
              (by positivity)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (hwpos k).le r)
      (nnSeqConv_nonneg ha0 hb0 k)) hts 2
    rw [mul_pow, rpow_two_mul_sq_od (hwpos k).le, mul_pow, rpow_two_mul_sq_od zero_le_two] at hsq
    have h2 : (nnSeqConv a B₁ k + nnSeqConv B₂ A₂ k) ^ 2 ≤
        2 * (nnSeqConv a B₁ k ^ 2 + nnSeqConv B₂ A₂ k ^ 2) := by
      nlinarith [sq_nonneg (nnSeqConv a B₁ k - nnSeqConv B₂ A₂ k)]
    exact hsq.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have h1 := summable_nnSeqConv_sq ha0 hB1_0 ha_l1 hB1_l2
  have h2 := summable_nnSeqConv_sq hB2_0 hA2_0 hB2_l1 hA2_l2
  have hsum := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (hwpos _).le _) (sq_nonneg _)) hpt
    ((h1.add h2).mul_left (2 * 2 ^ (2 * r)))
  refine ⟨hsum, ?_⟩
  have hB1_sum : ∑' k, B₁ k ^ 2 = ∑' k, w k ^ (2 * r) * b k ^ 2 :=
    tsum_congr fun k ↦ by simp only [B₁, mul_pow, rpow_two_mul_sq_od (hwpos k).le]
  have hA2_sum : ∑' k, A₂ k ^ 2 = ∑' k, w k ^ (2 * s) * a k ^ 2 :=
    tsum_congr fun k ↦ by simp only [A₂, mul_pow, rpow_two_mul_sq_od (hwpos k).le]
  have hB2_sum : ∑' k, w k ^ (2 * s) * B₂ k ^ 2 = ∑' k, w k ^ (2 * r) * b k ^ 2 :=
    hB1_sum ▸ tsum_congr fun k ↦ by
      simp only [B₂, mul_pow, rpow_two_mul_sq_od (hwpos k).le, ← mul_assoc,
        ← Real.rpow_add (hwpos k), show 2 * s + 2 * (-s) = 0 by ring, Real.rpow_zero, one_mul]
  have hts_w : ∑' k, w k ^ (-2 * s) ≤ ∑' k, w k ^ (-2 * s₀) :=
    hw_s.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow_of_exponent_le (hw1 k) (by linarith)) hw
  have ha_le : ∑' k, w k ^ (2 * s₀) * a k ^ 2 ≤ ∑' k, w k ^ (2 * s) * a k ^ 2 :=
    ha_s₀.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hw1 k) (by linarith)) (sq_nonneg _)) ha
  have hsum_w_nn : 0 ≤ ∑' k, w k ^ (-2 * s₀) := tsum_nonneg fun k ↦ Real.rpow_nonneg (hwpos k).le _
  have hA_nn : 0 ≤ ∑' k, w k ^ (2 * s) * a k ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _)
  have hB_nn : 0 ≤ ∑' k, w k ^ (2 * r) * b k ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _)
  have hterm1 : (∑' k, a k) ^ 2 * ∑' k, B₁ k ^ 2 ≤ (∑' k, w k ^ (-2 * s₀)) *
      (∑' k, w k ^ (2 * s) * a k ^ 2) * (∑' k, w k ^ (2 * r) * b k ^ 2) := by
    rw [hB1_sum]
    exact mul_le_mul_of_nonneg_right (ha_l1_sq.trans (mul_le_mul_of_nonneg_left ha_le hsum_w_nn))
      hB_nn
  have hterm2 : (∑' k, B₂ k) ^ 2 * ∑' k, A₂ k ^ 2 ≤ (∑' k, w k ^ (-2 * s₀)) *
      (∑' k, w k ^ (2 * s) * a k ^ 2) * (∑' k, w k ^ (2 * r) * b k ^ 2) := by
    rw [hA2_sum]
    nlinarith [mul_le_mul_of_nonneg_right (hB2_l1_sq.trans
      (mul_le_mul hts_w hB2_sum.le (tsum_nonneg fun k ↦ mul_nonneg
        (Real.rpow_nonneg (hwpos k).le _) (sq_nonneg _)) hsum_w_nn)) hA_nn]
  calc ∑' k, w k ^ (2 * r) * nnSeqConv a b k ^ 2
      ≤ 2 * 2 ^ (2 * r) * (∑' k, nnSeqConv a B₁ k ^ 2 + ∑' k, nnSeqConv B₂ A₂ k ^ 2) := by
        rw [← h1.tsum_add h2, ← tsum_mul_left]
        exact hsum.tsum_le_tsum hpt ((h1.add h2).mul_left _)
    _ ≤ 2 * 2 ^ (2 * r) * ((∑' k, a k) ^ 2 * ∑' k, B₁ k ^ 2 +
          (∑' k, B₂ k) ^ 2 * ∑' k, A₂ k ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (tsum_nnSeqConv_sq_le ha0 hB1_0 ha_l1 hB1_l2)
          (tsum_nnSeqConv_sq_le hB2_0 hA2_0 hB2_l1 hA2_l2)) (by positivity)
    _ ≤ 2 * 2 ^ (2 * r) * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
        (by positivity)
    _ = _ := by ring

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Reconstruct a time-Toeplitz continuous linear operator on `FracSobolev (ι₁ ⊕ ι₂) r`
from a Toeplitz kernel `K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ` with finite `H^s`
off-diagonal norm (`(card ι₁ + card ι₂) / 2 < s₀ ≤ s`, `0 ≤ r ≤ s`). -/
def mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2) :
    FracSobolev (ι₁ ⊕ ι₂) r →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r :=
  let e := sumElimEquiv ι₁ ι₂
  let a : (ι₁ ⊕ ι₂ → ℤ) → ℝ := fun k ↦ ⨆ j₀ : ι₂ → ℤ, ‖K (fstZ k) j₀ (j₀ + sndZ k)‖
  have ha0 (k : ι₁ ⊕ ι₂ → ℤ) : 0 ≤ a k := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have ha_sum : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (2 * s) * a k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s) * a k ^ 2)).1
      (hK_sum.congr fun p ↦ by rw [Function.comp_apply, sumElimEquiv_apply]; rfl)
  have hs₀_nn : 0 ≤ s₀ := le_trans (by positivity) hs₀.le
  have hw_sum : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ torusSplitBracket k ^ (-2 * s₀) :=
    summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have hK_le (l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) : ‖K l j₀ j‖ ≤ a (Sum.elim l (j - j₀)) := by
    have h := le_ciSup (hK_bdd (l, j - j₀)) j₀
    rw [show j₀ + (j - j₀) = j by abel] at h
    exact h
  let c (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) : ℂ :=
    ∑' q : (ι₁ → ℤ) × (ι₂ → ℤ),
      K (fstZ k - q.1) q.2 (sndZ k) * mFourierCoeff u.val (Sum.elim q.1 q.2)
  have hb_sum (u : FracSobolev (ι₁ ⊕ ι₂) r) : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦
      torusSplitBracket k ^ (2 * r) * ‖mFourierCoeff u.val k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
      (fun k ↦ (mul_le_mul_of_nonneg_right (torusBracketSq_rpow_equiv r k).2 (sq_nonneg _)).trans_eq
        (by ring)) (((memFracSobolev_iff r u.val).1 u.mem).mul_left _)
  have ha_l1 : Summable a := (l1_sq_le_of_weighted_l2_od one_le_torusSplitBracket ha0 hw_sum
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (torusSplitBracket_rpow_le_rpow (by linarith) _)
        (sq_nonneg _)) ha_sum)).1
  have hc_dom (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) :
      Summable fun q : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
        a (k - Sum.elim q.1 q.2) * ‖mFourierCoeff u.val (Sum.elim q.1 q.2)‖ := by
    have hb_l2 : Summable fun m : ι₁ ⊕ ι₂ → ℤ ↦ ‖mFourierCoeff u.val m‖ ^ 2 := by
      simpa only [Real.rpow_zero, one_mul] using
        (memFracSobolev_iff 0 u.val).1 (memFracSobolev_zero_order u.val)
    have hdom_m : Summable fun m : ι₁ ⊕ ι₂ → ℤ ↦ a (k - m) * ‖mFourierCoeff u.val m‖ :=
      ((Equiv.subLeft k).summable_iff (f := fun m ↦ a m * ‖mFourierCoeff u.val (k - m)‖)).2
        (summable_mul_sub_of_l1_l2 ha0 (fun _ ↦ norm_nonneg _) ha_l1 hb_l2 k) |>.congr
        fun m ↦ by simp
    exact (e.summable_iff (f := fun m ↦ a (k - m) * ‖mFourierCoeff u.val m‖)).2 hdom_m
  have hterm_le (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) (q : (ι₁ → ℤ) × (ι₂ → ℤ)) :
      ‖K (fstZ k - q.1) q.2 (sndZ k) * mFourierCoeff u.val (Sum.elim q.1 q.2)‖ ≤
        a (k - Sum.elim q.1 q.2) * ‖mFourierCoeff u.val (Sum.elim q.1 q.2)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hK_le _ _ _).trans_eq
      (congrArg a (sumElim_sub_fstZ_sndZ k q))) (norm_nonneg _)
  have hc_sum_term (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) :
      Summable fun q : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
        K (fstZ k - q.1) q.2 (sndZ k) * mFourierCoeff u.val (Sum.elim q.1 q.2) :=
    Summable.of_norm_bounded (hc_dom u k) (hterm_le u k)
  have hc_le (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) :
      ‖c u k‖ ≤ nnSeqConv a (fun m ↦ ‖mFourierCoeff u.val m‖) k := by
    refine (norm_tsum_le_tsum_norm (hc_sum_term u k).norm).trans
      (((hc_sum_term u k).norm.tsum_le_tsum (hterm_le u k) (hc_dom u k)).trans_eq ?_)
    rw [nnSeqConv_comm, nnSeqConv_apply, ← e.tsum_eq]
    exact tsum_congr fun q ↦ by simp only [e, sumElimEquiv_apply, mul_comm]
  have hconv (u : FracSobolev (ι₁ ⊕ ι₂) r) :=
    tame_rpow_seqConv_nonneg one_le_torusSplitBracket torusSplitBracket_add_le
      hs₀_nn hss hr0 hrs ha0 (fun _ ↦ norm_nonneg _) hw_sum ha_sum (hb_sum u)
  let C₀ : ℝ := max 1 (max (Real.sqrt (Fintype.card ι₁)) (Real.sqrt (Fintype.card ι₂)))
  have hmx1 : 0 ≤ max ((3 : ℝ) ^ r) (C₀ ^ (-2 * r)) :=
    le_trans (by positivity) (le_max_left _ _)
  have hmx2 : 0 ≤ max (C₀ ^ (2 * r)) ((3 : ℝ) ^ (-r)) :=
    le_trans (by positivity) (le_max_right _ _)
  have hpt_r (u : FracSobolev (ι₁ ⊕ ι₂) r) (k : ι₁ ⊕ ι₂ → ℤ) :
      torusBracketSq k ^ r * ‖c u k‖ ^ 2 ≤ max ((3 : ℝ) ^ r) (C₀ ^ (-2 * r)) *
        (torusSplitBracket k ^ (2 * r) *
          nnSeqConv a (fun m ↦ ‖mFourierCoeff u.val m‖) k ^ 2) :=
    calc torusBracketSq k ^ r * ‖c u k‖ ^ 2
        ≤ (max ((3 : ℝ) ^ r) (C₀ ^ (-2 * r)) * torusSplitBracket k ^ (2 * r)) *
            nnSeqConv a (fun m ↦ ‖mFourierCoeff u.val m‖) k ^ 2 :=
          mul_le_mul (torusBracketSq_rpow_equiv r k).1
            (pow_le_pow_left₀ (norm_nonneg _) (hc_le u k) 2) (sq_nonneg _)
            (mul_nonneg hmx1 (torusSplitBracket_rpow_nonneg _ _))
      _ = _ := by ring
  have hcs_w (u : FracSobolev (ι₁ ⊕ ι₂) r) :
      Summable fun k ↦ torusBracketSq k ^ r * ‖c u k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (sq_nonneg _))
      (hpt_r u) ((hconv u).1.mul_left _)
  have hcs_l2 (u : FracSobolev (ι₁ ⊕ ι₂) r) : Summable fun k ↦ ‖c u k‖ ^ 2 := by
    have hb_l2 : Summable fun k : ι₁ ⊕ ι₂ → ℤ ↦ ‖mFourierCoeff u.val k‖ ^ 2 := by
      simpa only [Real.rpow_zero, one_mul] using
        (memFracSobolev_iff 0 u.val).1 (memFracSobolev_zero_order u.val)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (hc_le u k) 2)
      (summable_nnSeqConv_sq ha0 (fun _ ↦ norm_nonneg _) ha_l1 hb_l2)
  have hmid_nn : 0 ≤ 4 * 2 ^ (2 * r) *
      (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀)) *
      (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * a k ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_two _))
      (tsum_nonneg fun _ ↦ torusSplitBracket_rpow_nonneg _ _))
      (tsum_nonneg fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
  let M : ℝ := Real.sqrt (max ((3 : ℝ) ^ r) (C₀ ^ (-2 * r)) *
    (4 * 2 ^ (2 * r) * (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀)) *
      (∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * a k ^ 2)) *
    max (C₀ ^ (2 * r)) ((3 : ℝ) ^ (-r)))
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofCoefficients (c u) (hcs_w u) (hcs_l2 u)
      map_add' := fun u v ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        rw [mFourierCoeff_ofCoefficients, ← mFourierCoeffCLM_apply, map_add,
          mFourierCoeffCLM_apply, mFourierCoeffCLM_apply, mFourierCoeff_ofCoefficients,
          mFourierCoeff_ofCoefficients]
        dsimp only [c]; rw [← (hc_sum_term u k).tsum_add (hc_sum_term v k)]
        exact tsum_congr fun q ↦ by
          rw [← mFourierCoeffCLM_apply, map_add, mFourierCoeffCLM_apply, mFourierCoeffCLM_apply,
            mul_add]
      map_smul' := fun α u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
        rw [RingHom.id_apply, mFourierCoeff_ofCoefficients, ← mFourierCoeffCLM_apply, map_smul,
          mFourierCoeffCLM_apply, mFourierCoeff_ofCoefficients, smul_eq_mul]
        dsimp only [c]; rw [← tsum_mul_left]
        exact tsum_congr fun q ↦ by
          rw [← mFourierCoeffCLM_apply, map_smul, mFourierCoeffCLM_apply, smul_eq_mul]; ring }
    M fun u ↦ norm_ofCoefficients_le (c u) (hcs_w u) (hcs_l2 u)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) <| by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hmx1 hmid_nn) hmx2)]
      have h1 : ∑' k, torusBracketSq k ^ r * ‖c u k‖ ^ 2 ≤
          max ((3 : ℝ) ^ r) (C₀ ^ (-2 * r)) * ∑' k, torusSplitBracket k ^ (2 * r) * nnSeqConv a
            (fun m ↦ ‖mFourierCoeff u.val m‖) k ^ 2 := by
        rw [← tsum_mul_left]
        exact (hcs_w u).tsum_le_tsum (hpt_r u) ((hconv u).1.mul_left _)
      have h2 : ∑' k, torusSplitBracket k ^ (2 * r) * ‖mFourierCoeff u.val k‖ ^ 2 ≤
          max (C₀ ^ (2 * r)) ((3 : ℝ) ^ (-r)) * ‖u‖ ^ 2 := by
        rw [norm_sq_eq_tsum, ← tsum_mul_left]
        exact (hb_sum u).tsum_le_tsum (fun k ↦ (mul_le_mul_of_nonneg_right
          (torusBracketSq_rpow_equiv r k).2 (sq_nonneg _)).trans_eq (by ring))
          (((memFracSobolev_iff r u.val).1 u.mem).mul_left _)
      exact (h1.trans (mul_le_mul_of_nonneg_left (hconv u).2 hmx1)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hmid_nn) hmx1).trans_eq
          (by ring))

@[simp, grind =]
theorem mFourierCoeff_mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2)
    (u : FracSobolev (ι₁ ⊕ ι₂) r) (l : ι₁ → ℤ) (j : ι₂ → ℤ) :
    mFourierCoeff (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum u).val (Sum.elim l j) =
      ∑' q : (ι₁ → ℤ) × (ι₂ → ℤ), K (l - q.1) q.2 j * mFourierCoeff u.val (Sum.elim q.1 q.2) := by
  dsimp only [mkTimeToeplitzOp, LinearMap.mkContinuous_apply, ContinuousLinearMap.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [mFourierCoeff_ofCoefficients]; rfl

@[simp, grind =]
theorem fourierMatrixCoeff_mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2)
    (l₀ l : ι₁ → ℤ) (j₀ j : ι₂ → ℤ) :
    fourierMatrixCoeff (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum) l₀ l j₀ j =
      K (l - l₀) j₀ j := by
  rw [fourierMatrixCoeff_apply, mFourierCoeff_mkTimeToeplitzOp]
  have heq : (fun q : (ι₁ → ℤ) × (ι₂ → ℤ) ↦ K (l - q.1) q.2 j *
      mFourierCoeff (singleMode r (Sum.elim l₀ j₀) 1).val (Sum.elim q.1 q.2)) =
      fun q ↦ if q = (l₀, j₀) then K (l - l₀) j₀ j else 0 := by
    ext q; rw [mFourierCoeff_singleMode]
    by_cases hq : q = (l₀, j₀)
    · subst hq; simp
    · have hne : Sum.elim q.1 q.2 ≠ Sum.elim l₀ j₀ := fun h ↦ hq (Prod.ext
        (funext fun i ↦ congrFun h (Sum.inl i)) (funext fun i ↦ congrFun h (Sum.inr i)))
      simp [hq, hne]
  rw [heq, tsum_ite_eq]

theorem isTimeToeplitz_mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2) :
    IsTimeToeplitz (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum) :=
  (isTimeToeplitz_iff _).2 fun l l₀ j j₀ ↦ by
  simp only [fourierMatrixCoeff_mkTimeToeplitzOp, sub_zero]

theorem offDiagProfile_mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum) p =
      ⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖ := by
  simp only [offDiagProfile_apply, toeplitzKernel_apply, fourierMatrixCoeff_mkTimeToeplitzOp,
    sub_zero]

theorem hasOffDiagBound_mkTimeToeplitzOp {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2) :
    HasOffDiagBound s (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum) :=
  HasOffDiagBound.of_summable (hK_sum.congr fun p ↦ by rw [offDiagProfile_mkTimeToeplitzOp])

theorem offDiagNorm_mkTimeToeplitzOp_le {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2) :
    offDiagNorm s (mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum) ≤
      Real.sqrt (∑' p : (ι₁ → ℤ) × (ι₂ → ℤ),
        torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
          (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2) := by
  rw [offDiagNorm_apply]
  exact le_of_eq (congrArg Real.sqrt (tsum_congr fun p ↦ by rw [offDiagProfile_mkTimeToeplitzOp]))

/-- Uniqueness of `mkTimeToeplitzOp`: a continuous linear operator on `FracSobolev (ι₁ ⊕ ι₂) r`
with Fourier matrix coefficients `K (l - l₀) j₀ j` equals `mkTimeToeplitzOp`. -/
theorem eq_mkTimeToeplitzOp_of_fourierMatrixCoeff_eq {s₀ s r : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (K : (ι₁ → ℤ) → (ι₂ → ℤ) → (ι₂ → ℤ) → ℂ)
    (hK_bdd : ∀ p : (ι₁ → ℤ) × (ι₂ → ℤ),
      BddAbove (Set.range fun j₀ : ι₂ → ℤ ↦ ‖K p.1 j₀ (j₀ + p.2)‖))
    (hK_sum : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        (⨆ j₀ : ι₂ → ℤ, ‖K p.1 j₀ (j₀ + p.2)‖) ^ 2)
    {A : FracSobolev (ι₁ ⊕ ι₂) r →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r}
    (hA : ∀ l₀ l j₀ j, fourierMatrixCoeff A l₀ l j₀ j = K (l - l₀) j₀ j) :
    A = mkTimeToeplitzOp hs₀ hss hr0 hrs K hK_bdd hK_sum :=
  ContinuousLinearMap.ext fun u ↦ FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [← sumElim_fstZ_sndZ k, mFourierCoeff_mkTimeToeplitzOp, mFourierCoeff_apply_eq_tsum]
    exact tsum_congr fun q ↦ by rw [hA]

end Reconstruction

/-! ### 2. Tame Composition and Action Bounds -/

section CompAndApply

/-- Tame off-diagonal Sobolev composition and action constant depending on `ι₁, ι₂, s₀, s`. -/
def offDiagTameConst (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (s₀ s : ℝ) : ℝ :=
  Real.sqrt (2 * 2 ^ (2 * s) * ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀))

theorem offDiagTameConst_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (s₀ s : ℝ) :
    offDiagTameConst ι₁ ι₂ s₀ s = Real.sqrt (2 * 2 ^ (2 * s) *
      ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀)) := by rfl

@[simp, grind =]
theorem offDiagTameConst_apply (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] (s₀ s : ℝ) :
    offDiagTameConst ι₁ ι₂ s₀ s = Real.sqrt (2 * 2 ^ (2 * s) *
      ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀)) := by rfl

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {r₀ : ℝ}

theorem offDiagTameConst_nonneg (s₀ s : ℝ) : 0 ≤ offDiagTameConst ι₁ ι₂ s₀ s :=
  Real.sqrt_nonneg _

theorem offDiagTameConst_pos {s₀ : ℝ} (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀)
    (s : ℝ) : 0 < offDiagTameConst ι₁ ι₂ s₀ s := by
  have hw := summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have h1 : 1 ≤ ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀) := by
    simpa only [torusSplitBracket_zero, Real.one_rpow] using hw.le_tsum (0 : ι₁ ⊕ ι₂ → ℤ)
      fun _ _ ↦ torusSplitBracket_rpow_nonneg _ _
  exact Real.sqrt_pos.2 (by positivity)

theorem offDiagTameConst_mono_s {s₀ s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    offDiagTameConst ι₁ ι₂ s₀ s₁ ≤ offDiagTameConst ι₁ ι₂ s₀ s₂ :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) zero_le_two)
    (tsum_nonneg fun _ ↦ torusSplitBracket_rpow_nonneg _ _))

private theorem offDiagProfile_comp_le_nnSeqConv {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁) (hA₂ : HasOffDiagBound s A₂)
    (p : (ι₁ → ℤ) × (ι₂ → ℤ)) :
    offDiagProfile (A₁.comp A₂) p ≤ nnSeqConv
      (fun k ↦ offDiagProfile A₁ ((sumElimEquiv ι₁ ι₂).symm k))
      (fun k ↦ offDiagProfile A₂ ((sumElimEquiv ι₁ ι₂).symm k)) (Sum.elim p.1 p.2) := by
  let e := sumElimEquiv ι₁ ι₂
  let a₁ (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := offDiagProfile A₁ (e.symm k)
  let a₂ (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := offDiagProfile A₂ (e.symm k)
  have hw := summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have ha₁_s₀ : Summable fun k ↦ torusSplitBracket k ^ (2 * s₀) * a₁ k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s₀) * a₁ k ^ 2)).1
      ((hA₁.of_le hss).summable.congr fun _ ↦ by simp [a₁, e])
  have ha₂_s₀ : Summable fun k ↦ torusSplitBracket k ^ (2 * s₀) * a₂ k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s₀) * a₂ k ^ 2)).1
      ((hA₂.of_le hss).summable.congr fun _ ↦ by simp [a₂, e])
  have ha₁_l1 : Summable a₁ := (l1_sq_le_of_weighted_l2_od one_le_torusSplitBracket
    (fun _ ↦ offDiagProfile_nonneg _ _) hw ha₁_s₀).1
  have ha₂_l2 : Summable fun k ↦ a₂ k ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_torusSplitBracket_rpow
      (by linarith [show 0 ≤ s₀ from le_trans (by positivity) hs₀.le]) k)) ha₂_s₀
  have hconv_m : Summable fun m : ι₁ ⊕ ι₂ → ℤ ↦ a₁ (Sum.elim p.1 p.2 - m) * a₂ m :=
    ((Equiv.subLeft (Sum.elim p.1 p.2)).summable_iff
      (f := fun m ↦ a₁ m * a₂ (Sum.elim p.1 p.2 - m))).2
      (summable_mul_sub_of_l1_l2 (fun _ ↦ offDiagProfile_nonneg _ _)
        (fun _ ↦ offDiagProfile_nonneg _ _) ha₁_l1 ha₂_l2 (Sum.elim p.1 p.2)) |>.congr
      fun m ↦ by simp
  have hconv_sum : Summable fun q : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      a₁ (Sum.elim p.1 p.2 - e q) * a₂ (e q) :=
    (e.summable_iff (f := fun m ↦ a₁ (Sum.elim p.1 p.2 - m) * a₂ m)).2 hconv_m
  rw [offDiagProfile_apply]
  refine ciSup_le fun j₀ ↦ ?_
  rw [toeplitzKernel_apply, fourierMatrixCoeff_comp]
  let sh : (ι₁ → ℤ) × (ι₂ → ℤ) ≃ (ι₁ → ℤ) × (ι₂ → ℤ) :=
    { toFun := fun q ↦ (q.1, q.2 - j₀), invFun := fun q ↦ (q.1, j₀ + q.2)
      left_inv := fun q ↦ Prod.ext rfl (by ext j; dsimp; ring)
      right_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_left j₀ q.2) }
  rw [← sh.symm.tsum_eq]
  have hdom (q : (ι₁ → ℤ) × (ι₂ → ℤ)) :
      ‖fourierMatrixCoeff A₁ (sh.symm q).1 p.1 (sh.symm q).2 (j₀ + p.2) *
          fourierMatrixCoeff A₂ 0 (sh.symm q).1 j₀ (sh.symm q).2‖ ≤
        a₁ (Sum.elim p.1 p.2 - e q) * a₂ (e q) := by
    have hsh : sh.symm q = (q.1, j₀ + q.2) := by rfl
    rw [hsh, h₁.fourierMatrixCoeff_eq, ← toeplitzKernel_apply, norm_mul]
    have hsub : Sum.elim p.1 p.2 - e q = e (p.1 - q.1, j₀ + p.2 - (j₀ + q.2)) := by
      rw [sumElimEquiv_apply]; ext x; cases x <;> simp [e]
    have h1 := norm_toeplitzKernel_sub_le_offDiagProfile A₁ (p.1 - q.1) (j₀ + q.2) (j₀ + p.2)
    have h2 := norm_toeplitzKernel_le_offDiagProfile A₂ q.1 j₀ q.2
    refine mul_le_mul (h1.trans_eq ?_) (h2.trans_eq ?_) (norm_nonneg _)
      (offDiagProfile_nonneg _ _)
    · dsimp only [a₁]; rw [hsub, Equiv.symm_apply_apply]
    · dsimp only [a₂]; rw [Equiv.symm_apply_apply]
  refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hconv_sum hdom).norm).trans ?_
  refine ((Summable.of_norm_bounded hconv_sum hdom).norm.tsum_le_tsum hdom hconv_sum).trans_eq ?_
  rw [nnSeqConv_comm, nnSeqConv_apply, ← e.tsum_eq]
  exact tsum_congr fun q ↦ by simp only [a₁, a₂, e, sumElimEquiv_apply, mul_comm]

private theorem hasOffDiagBound_and_offDiagNorm_comp_le {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁) (hA₂ : HasOffDiagBound s A₂) :
    HasOffDiagBound s (A₁.comp A₂) ∧
      offDiagNorm s (A₁.comp A₂) ≤ offDiagTameConst ι₁ ι₂ s₀ s *
        (offDiagNorm s₀ A₁ * offDiagNorm s A₂ + offDiagNorm s A₁ * offDiagNorm s₀ A₂) := by
  let e := sumElimEquiv ι₁ ι₂
  let a₁ (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := offDiagProfile A₁ (e.symm k)
  let a₂ (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := offDiagProfile A₂ (e.symm k)
  have hs₀_nn : 0 ≤ s₀ := le_trans (by positivity) hs₀.le
  have hw := summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have ha₁_s : Summable fun k ↦ torusSplitBracket k ^ (2 * s) * a₁ k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s) * a₁ k ^ 2)).1
      (hA₁.summable.congr fun _ ↦ by simp [a₁, e])
  have ha₂_s : Summable fun k ↦ torusSplitBracket k ^ (2 * s) * a₂ k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s) * a₂ k ^ 2)).1
      (hA₂.summable.congr fun _ ↦ by simp [a₂, e])
  have hconv_sum := summable_weight_mul_nnSeqConv_sq one_le_torusSplitBracket
    torusSplitBracket_add_le hs₀_nn hss (fun _ ↦ offDiagProfile_nonneg _ _)
    (fun _ ↦ offDiagProfile_nonneg _ _) hw ha₁_s ha₂_s
  have hconv_sum_prod : Summable fun p : (ι₁ → ℤ) × (ι₂ → ℤ) ↦
      torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) * nnSeqConv a₁ a₂ (Sum.elim p.1 p.2) ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s) * nnSeqConv a₁ a₂ k ^ 2)).2
      hconv_sum
  have hcomp_bound : HasOffDiagBound s (A₁.comp A₂) :=
    HasOffDiagBound.of_summable <| Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
      (fun p ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (offDiagProfile_nonneg _ _)
        (offDiagProfile_comp_le_nnSeqConv hs₀ hss h₁ hA₁ hA₂ p) 2)
        (torusSplitBracket_rpow_nonneg _ _)) hconv_sum_prod
  refine ⟨hcomp_bound, ?_⟩
  have hconv_le := tsum_weight_mul_nnSeqConv_sq_le one_le_torusSplitBracket
    torusSplitBracket_add_le hs₀_nn hss (fun _ ↦ offDiagProfile_nonneg _ _)
    (fun _ ↦ offDiagProfile_nonneg _ _) hw ha₁_s ha₂_s
  have heq (X : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀) (r : ℝ) :
      ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * r) * offDiagProfile X (e.symm k) ^ 2 =
        offDiagNorm r X ^ 2 := by
    rw [offDiagNorm_sq, ← e.tsum_eq]
    exact tsum_congr fun p ↦ by simp [e]
  rw [heq A₁ s₀, heq A₂ s, heq A₁ s, heq A₂ s₀] at hconv_le
  have h1 := hcomp_bound.summable.tsum_le_tsum (fun p ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (offDiagProfile_nonneg _ _)
      (offDiagProfile_comp_le_nnSeqConv hs₀ hss h₁ hA₁ hA₂ p) 2)
    (torusSplitBracket_rpow_nonneg _ _)) hconv_sum_prod
  have h1' : ∑' p : (ι₁ → ℤ) × (ι₂ → ℤ), torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
        offDiagProfile (A₁.comp A₂) p ^ 2 ≤
      ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (2 * s) * nnSeqConv a₁ a₂ k ^ 2 :=
    h1.trans_eq (e.tsum_eq (fun k ↦ torusSplitBracket k ^ (2 * s) * nnSeqConv a₁ a₂ k ^ 2))
  have hsq_add : offDiagNorm s₀ A₁ ^ 2 * offDiagNorm s A₂ ^ 2 +
      offDiagNorm s A₁ ^ 2 * offDiagNorm s₀ A₂ ^ 2 ≤
      (offDiagNorm s₀ A₁ * offDiagNorm s A₂ + offDiagNorm s A₁ * offDiagNorm s₀ A₂) ^ 2 := by
    have h0 : 0 ≤ offDiagNorm s₀ A₁ * offDiagNorm s A₂ *
        (offDiagNorm s A₁ * offDiagNorm s₀ A₂) := by
      exact mul_nonneg (mul_nonneg (offDiagNorm_nonneg _ _) (offDiagNorm_nonneg _ _))
        (mul_nonneg (offDiagNorm_nonneg _ _) (offDiagNorm_nonneg _ _))
    linarith [show (offDiagNorm s₀ A₁ * offDiagNorm s A₂ +
        offDiagNorm s A₁ * offDiagNorm s₀ A₂) ^ 2 =
      offDiagNorm s₀ A₁ ^ 2 * offDiagNorm s A₂ ^ 2 +
      2 * (offDiagNorm s₀ A₁ * offDiagNorm s A₂ * (offDiagNorm s A₁ * offDiagNorm s₀ A₂)) +
      offDiagNorm s A₁ ^ 2 * offDiagNorm s₀ A₂ ^ 2 by ring]
  have hsum_le : ∑' p, torusSplitBracket (Sum.elim p.1 p.2) ^ (2 * s) *
      offDiagProfile (A₁.comp A₂) p ^ 2 ≤ (offDiagTameConst ι₁ ι₂ s₀ s *
        (offDiagNorm s₀ A₁ * offDiagNorm s A₂ + offDiagNorm s A₁ * offDiagNorm s₀ A₂)) ^ 2 := by
    refine (h1'.trans hconv_le).trans ?_
    have hc_nn : 0 ≤ 2 * 2 ^ (2 * s) * ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_two _))
        (tsum_nonneg fun _ ↦ torusSplitBracket_rpow_nonneg _ _)
    rw [mul_pow, offDiagTameConst_apply, Real.sq_sqrt hc_nn]
    exact mul_le_mul_of_nonneg_left hsq_add hc_nn
  rw [offDiagNorm_apply]
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (mul_nonneg
    (offDiagTameConst_nonneg _ _) (add_nonneg (mul_nonneg (offDiagNorm_nonneg _ _)
    (offDiagNorm_nonneg _ _)) (mul_nonneg (offDiagNorm_nonneg _ _) (offDiagNorm_nonneg _ _)))))

/-- Tame off-diagonal Sobolev bound is closed under composition
(`IsTimeToeplitz` on left factor). -/
theorem HasOffDiagBound.comp {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁) (hA₂ : HasOffDiagBound s A₂) :
    HasOffDiagBound s (A₁.comp A₂) :=
  (hasOffDiagBound_and_offDiagNorm_comp_le hs₀ hss h₁ hA₁ hA₂).1

/-- **Tame off-diagonal Sobolev composition inequality**. -/
theorem offDiagNorm_comp_le {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁) (hA₂ : HasOffDiagBound s A₂) :
    offDiagNorm s (A₁.comp A₂) ≤ offDiagTameConst ι₁ ι₂ s₀ s *
      (offDiagNorm s₀ A₁ * offDiagNorm s A₂ + offDiagNorm s A₁ * offDiagNorm s₀ A₂) :=
  (hasOffDiagBound_and_offDiagNorm_comp_le hs₀ hss h₁ hA₁ hA₂).2

/-- Multiplicative off-diagonal Sobolev composition inequality (`s₀ = s`). -/
theorem offDiagNorm_comp_le_mul {s : ℝ}
    (hs : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁) (hA₂ : HasOffDiagBound s A₂) :
    offDiagNorm s (A₁.comp A₂) ≤
      2 * offDiagTameConst ι₁ ι₂ s s * offDiagNorm s A₁ * offDiagNorm s A₂ :=
  (offDiagNorm_comp_le hs le_rfl h₁ hA₁ hA₂).trans_eq (by ring)

private theorem summable_split_apply_of_hasOffDiagBound {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    Summable (fun k : ι₁ ⊕ ι₂ → ℤ ↦
      torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff (A (toLower hrs u)).val k‖ ^ 2) ∧
      ∑' k : ι₁ ⊕ ι₂ → ℤ,
        torusSplitBracket k ^ (2 * s) * ‖mFourierCoeff (A (toLower hrs u)).val k‖ ^ 2 ≤
        (offDiagTameConst ι₁ ι₂ s₀ s * (offDiagNorm s₀ A * splitNorm s u +
          offDiagNorm s A * splitNorm s₀ (toLower hss u))) ^ 2 := by
  let e := sumElimEquiv ι₁ ι₂
  let a (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := offDiagProfile A (e.symm k)
  let b (k : ι₁ ⊕ ι₂ → ℤ) : ℝ := ‖mFourierCoeff u.val k‖
  have hs₀_nn : 0 ≤ s₀ := le_trans (by positivity) hs₀.le
  have hw := summable_torusSplitBracket_rpow_neg_two_mul hs₀
  have ha_s : Summable fun k ↦ torusSplitBracket k ^ (2 * s) * a k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s) * a k ^ 2)).1
      (hA.summable.congr fun _ ↦ by simp [a, e])
  have ha_s₀ : Summable fun k ↦ torusSplitBracket k ^ (2 * s₀) * a k ^ 2 :=
    (e.summable_iff (f := fun k ↦ torusSplitBracket k ^ (2 * s₀) * a k ^ 2)).1
      ((hA.of_le hss).summable.congr fun _ ↦ by simp [a, e])
  have hb_s : Summable fun k ↦ torusSplitBracket k ^ (2 * s) * b k ^ 2 :=
    summable_torusSplitBracket_mul_norm_sq u
  have ha_l1 : Summable a := (l1_sq_le_of_weighted_l2_od one_le_torusSplitBracket
    (fun _ ↦ offDiagProfile_nonneg _ _) hw ha_s₀).1
  have hb_l2 : Summable fun k ↦ b k ^ 2 := by
    simpa only [b, Real.rpow_zero, one_mul] using
      (memFracSobolev_iff 0 u.val).1 (memFracSobolev_zero_order u.val)
  have hpt_le (k : ι₁ ⊕ ι₂ → ℤ) : ‖mFourierCoeff (A (toLower hrs u)).val k‖ ≤ nnSeqConv a b k := by
    rw [← sumElim_fstZ_sndZ k, mFourierCoeff_apply_eq_tsum]
    have hdom_m : Summable fun m : ι₁ ⊕ ι₂ → ℤ ↦ a (k - m) * b m :=
      ((Equiv.subLeft k).summable_iff (f := fun m ↦ a m * b (k - m))).2
        (summable_mul_sub_of_l1_l2 (fun _ ↦ offDiagProfile_nonneg _ _)
          (fun _ ↦ norm_nonneg _) ha_l1 hb_l2 k) |>.congr fun m ↦ by simp
    have hdom_sum : Summable fun q : (ι₁ → ℤ) × (ι₂ → ℤ) ↦ a (k - e q) * b (e q) :=
      (e.summable_iff (f := fun m ↦ a (k - m) * b m)).2 hdom_m
    have hdom (q : (ι₁ → ℤ) × (ι₂ → ℤ)) :
        ‖fourierMatrixCoeff A q.1 (fstZ k) q.2 (sndZ k) *
            mFourierCoeff (toLower hrs u).val (Sum.elim q.1 q.2)‖ ≤ a (k - e q) * b (e q) := by
      rw [hAtt.fourierMatrixCoeff_eq, val_toLower, norm_mul]
      refine mul_le_mul ((norm_toeplitzKernel_sub_le_offDiagProfile A _ q.2 _).trans_eq ?_)
        le_rfl (norm_nonneg _) (offDiagProfile_nonneg _ _)
      dsimp only [a]; exact congrArg (offDiagProfile A) (by ext <;> rfl)
    refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom_sum hdom).norm).trans ?_
    refine ((Summable.of_norm_bounded hdom_sum hdom).norm.tsum_le_tsum hdom hdom_sum).trans_eq ?_
    rw [nnSeqConv_comm, nnSeqConv_apply, ← e.tsum_eq]
    exact tsum_congr fun q ↦ by simp only [e, sumElimEquiv_apply, sumElim_fstZ_sndZ, mul_comm]
  have hconv_s := summable_weight_mul_nnSeqConv_sq one_le_torusSplitBracket torusSplitBracket_add_le
    hs₀_nn hss (fun _ ↦ offDiagProfile_nonneg _ _) (fun _ ↦ norm_nonneg _) hw ha_s hb_s
  have hconv_le := tsum_weight_mul_nnSeqConv_sq_le one_le_torusSplitBracket
    torusSplitBracket_add_le hs₀_nn hss (fun _ ↦ offDiagProfile_nonneg _ _)
    (fun _ ↦ norm_nonneg _) hw ha_s hb_s
  have hsum : Summable fun k ↦ torusSplitBracket k ^ (2 * s) *
      ‖mFourierCoeff (A (toLower hrs u)).val k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpt_le k) 2)
        (torusSplitBracket_rpow_nonneg _ _)) hconv_s
  refine ⟨hsum, ?_⟩
  have ha_ts (r : ℝ) : ∑' k, torusSplitBracket k ^ (2 * r) * a k ^ 2 = offDiagNorm r A ^ 2 := by
    rw [offDiagNorm_sq, ← e.tsum_eq]
    exact tsum_congr fun p ↦ by rw [sumElimEquiv_apply]; simp [a, e]
  have hb_ts : ∑' k, torusSplitBracket k ^ (2 * s) * b k ^ 2 = splitNorm s u ^ 2 := by
    rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
      mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
  have hb_ts₀ : ∑' k, torusSplitBracket k ^ (2 * s₀) * b k ^ 2 =
      splitNorm s₀ (toLower hss u) ^ 2 := by
    rw [splitNorm_apply, Real.sq_sqrt (tsum_nonneg fun _ ↦
      mul_nonneg (torusSplitBracket_rpow_nonneg _ _) (sq_nonneg _))]
    exact tsum_congr fun _ ↦ by simp [b, val_toLower]
  rw [ha_ts s₀, ha_ts s, hb_ts, hb_ts₀] at hconv_le
  have hsq_add : offDiagNorm s₀ A ^ 2 * splitNorm s u ^ 2 +
      offDiagNorm s A ^ 2 * splitNorm s₀ (toLower hss u) ^ 2 ≤
      (offDiagNorm s₀ A * splitNorm s u + offDiagNorm s A * splitNorm s₀ (toLower hss u)) ^ 2 := by
    have h0 : 0 ≤ offDiagNorm s₀ A * splitNorm s u *
        (offDiagNorm s A * splitNorm s₀ (toLower hss u)) := by
      exact mul_nonneg (mul_nonneg (offDiagNorm_nonneg _ _) (splitNorm_nonneg _ _))
        (mul_nonneg (offDiagNorm_nonneg _ _) (splitNorm_nonneg _ _))
    linarith [show (offDiagNorm s₀ A * splitNorm s u +
        offDiagNorm s A * splitNorm s₀ (toLower hss u)) ^ 2 =
        offDiagNorm s₀ A ^ 2 * splitNorm s u ^ 2 +
        2 * (offDiagNorm s₀ A * splitNorm s u * (offDiagNorm s A * splitNorm s₀ (toLower hss u))) +
        offDiagNorm s A ^ 2 * splitNorm s₀ (toLower hss u) ^ 2 by ring]
  refine (hsum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hpt_le k) 2) (torusSplitBracket_rpow_nonneg _ _))
    hconv_s).trans (hconv_le.trans ?_)
  have hc_nn : 0 ≤ 2 * 2 ^ (2 * s) * ∑' k : ι₁ ⊕ ι₂ → ℤ, torusSplitBracket k ^ (-2 * s₀) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_two _))
      (tsum_nonneg fun _ ↦ torusSplitBracket_rpow_nonneg _ _)
  rw [mul_pow, offDiagTameConst_apply, Real.sq_sqrt hc_nn]
  exact mul_le_mul_of_nonneg_left hsq_add hc_nn

/-- Action regularity: a time-Toeplitz operator with `HasOffDiagBound s` maps `H^s` into `H^s`. -/
theorem memFracSobolev_apply_of_hasOffDiagBound {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    MemFracSobolev s (A (toLower hrs u)).val := by
  rw [memFracSobolev_iff]
  have hsum := (summable_split_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u).1
  exact Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (sq_nonneg _))
    (fun k ↦ (mul_le_mul_of_nonneg_right (torusBracketSq_rpow_equiv s k).1
      (sq_nonneg _)).trans_eq (by ring)) (hsum.mul_left _)

/-- **Tame off-diagonal Sobolev action estimate**. -/
theorem splitNorm_apply_le_of_hasOffDiagBound {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s)
    (hmem : MemFracSobolev s (A (toLower hrs u)).val :=
      memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u) :
    splitNorm s ⟨(A (toLower hrs u)).val, hmem⟩ ≤ offDiagTameConst ι₁ ι₂ s₀ s *
      (offDiagNorm s₀ A * splitNorm s u + offDiagNorm s A * splitNorm s₀ (toLower hss u)) := by
  rw [splitNorm_apply]
  exact (Real.sqrt_le_sqrt (summable_split_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u).2
    ).trans_eq (Real.sqrt_sq (mul_nonneg (offDiagTameConst_nonneg _ _) (add_nonneg
      (mul_nonneg (offDiagNorm_nonneg _ _) (splitNorm_nonneg _ _))
      (mul_nonneg (offDiagNorm_nonneg _ _) (splitNorm_nonneg _ _)))))

/-- Multiplicative off-diagonal Sobolev action estimate (`s₀ = s`). -/
theorem splitNorm_apply_le_mul_of_hasOffDiagBound {s : ℝ}
    (hs : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s)
    (hmem : MemFracSobolev s (A (toLower hrs u)).val :=
      memFracSobolev_apply_of_hasOffDiagBound hs le_rfl hrs hAtt hA u) :
    splitNorm s ⟨(A (toLower hrs u)).val, hmem⟩ ≤
      2 * offDiagTameConst ι₁ ι₂ s s * offDiagNorm s A * splitNorm s u :=
  (splitNorm_apply_le_of_hasOffDiagBound hs le_rfl hrs hAtt hA u hmem).trans_eq (by simp; ring)

/-- Action of `A : B(H^{r₀}, H^{r₀})` on `H^s` (`r₀ ≤ s`), returning `0` when outside `H^s`. -/
def applyToeplitzOp {s : ℝ} (hrs : r₀ ≤ s)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) s) : FracSobolev (ι₁ ⊕ ι₂) s :=
  @dite _ (MemFracSobolev s (A (toLower hrs u)).val) (Classical.propDecidable _)
    (fun h ↦ ⟨_, h⟩) (fun _ ↦ 0)

theorem applyToeplitzOp_def {s : ℝ} (hrs : r₀ ≤ s) :
    applyToeplitzOp (ι₁ := ι₁) (ι₂ := ι₂) (r₀ := r₀) hrs = fun A u ↦
      @dite _ (MemFracSobolev s (A (toLower hrs u)).val) (Classical.propDecidable _)
        (fun h ↦ ⟨_, h⟩) (fun _ ↦ 0) := by rfl

@[grind =]
theorem applyToeplitzOp_apply {s : ℝ} (hrs : r₀ ≤ s)
    (A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀)
    (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    applyToeplitzOp hrs A u =
      @dite _ (MemFracSobolev s (A (toLower hrs u)).val) (Classical.propDecidable _)
        (fun h ↦ ⟨_, h⟩) (fun _ ↦ 0) := by rfl

theorem applyToeplitzOp_of_mem {s : ℝ} (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    {u : FracSobolev (ι₁ ⊕ ι₂) s} (h : MemFracSobolev s (A (toLower hrs u)).val) :
    applyToeplitzOp hrs A u = ⟨_, h⟩ := by
  rw [applyToeplitzOp_apply]
  exact dite_eq_left (h := Classical.propDecidable _) h

theorem applyToeplitzOp_of_not_mem {s : ℝ} (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    {u : FracSobolev (ι₁ ⊕ ι₂) s} (h : ¬ MemFracSobolev s (A (toLower hrs u)).val) :
    applyToeplitzOp hrs A u = 0 := by
  rw [applyToeplitzOp_apply]
  exact dite_eq_right (h := Classical.propDecidable _) h

theorem val_applyToeplitzOp_of_mem {s : ℝ} (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    {u : FracSobolev (ι₁ ⊕ ι₂) s} (h : MemFracSobolev s (A (toLower hrs u)).val) :
    (applyToeplitzOp hrs A u).val = (A (toLower hrs u)).val := by
  rw [applyToeplitzOp_of_mem hrs h]

theorem toLower_applyToeplitzOp_of_mem {s₁ s₂ : ℝ} (h₁ : r₀ ≤ s₁) (h₁₂ : s₁ ≤ s₂)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    {u : FracSobolev (ι₁ ⊕ ι₂) s₂}
    (h : MemFracSobolev s₂ (A (toLower (h₁.trans h₁₂) u)).val) :
    toLower h₁₂ (applyToeplitzOp (h₁.trans h₁₂) A u) = applyToeplitzOp h₁ A (toLower h₁₂ u) := by
  have h' : MemFracSobolev s₁ (A (toLower h₁ (toLower h₁₂ u))).val := by
    simpa only [toLower_toLower] using h.of_le h₁₂
  exact FracSobolev.ext (by simp only [val_toLower, val_applyToeplitzOp_of_mem _ h,
    val_applyToeplitzOp_of_mem _ h', toLower_toLower])

theorem splitNorm_applyToeplitzOp_le {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (applyToeplitzOp hrs A u) ≤ offDiagTameConst ι₁ ι₂ s₀ s *
      (offDiagNorm s₀ A * splitNorm s u + offDiagNorm s A * splitNorm s₀ (toLower hss u)) := by
  have hmem := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u
  have heq : applyToeplitzOp hrs A u = ⟨(A (toLower hrs u)).val, hmem⟩ :=
    FracSobolev.ext (val_applyToeplitzOp_of_mem hrs hmem)
  simpa only [heq] using splitNorm_apply_le_of_hasOffDiagBound hs₀ hss hrs hAtt hA u hmem

theorem splitNorm_applyToeplitzOp_le_mul {s : ℝ}
    (hs : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    splitNorm s (applyToeplitzOp hrs A u) ≤
      2 * offDiagTameConst ι₁ ι₂ s s * offDiagNorm s A * splitNorm s u :=
  (splitNorm_applyToeplitzOp_le hs le_rfl hrs hAtt hA u).trans_eq (by simp; ring)

theorem applyToeplitzOp_add_right {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A) (u v : FracSobolev (ι₁ ⊕ ι₂) s) :
    applyToeplitzOp hrs A (u + v) = applyToeplitzOp hrs A u + applyToeplitzOp hrs A v := by
  have h1 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u
  have h2 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA v
  have h12 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA (u + v)
  exact FracSobolev.ext (by simp only [val_add, val_applyToeplitzOp_of_mem hrs h1,
    val_applyToeplitzOp_of_mem hrs h2, val_applyToeplitzOp_of_mem hrs h12, map_add])

theorem applyToeplitzOp_smul_right {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A)
    (c : ℂ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    applyToeplitzOp hrs A (c • u) = c • applyToeplitzOp hrs A u := by
  have h1 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u
  have hc := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA (c • u)
  exact FracSobolev.ext (by simp only [val_smul, val_applyToeplitzOp_of_mem hrs h1,
    val_applyToeplitzOp_of_mem hrs hc, map_smul])

theorem applyToeplitzOp_add_left {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A₁ A₂ : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (h₁ : IsTimeToeplitz A₁) (hA₁ : HasOffDiagBound s A₁)
    (h₂ : IsTimeToeplitz A₂) (hA₂ : HasOffDiagBound s A₂) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    applyToeplitzOp hrs (A₁ + A₂) u = applyToeplitzOp hrs A₁ u + applyToeplitzOp hrs A₂ u := by
  have hm1 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs h₁ hA₁ u
  have hm2 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs h₂ hA₂ u
  have hm12 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs (h₁.add h₂) (hA₁.add hA₂) u
  exact FracSobolev.ext (by simp only [val_add, val_applyToeplitzOp_of_mem hrs hm1,
    val_applyToeplitzOp_of_mem hrs hm2, val_applyToeplitzOp_of_mem hrs hm12, add_apply])

theorem applyToeplitzOp_smul_left {s₀ s : ℝ}
    (hs₀ : (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) / 2 < s₀) (hss : s₀ ≤ s) (hrs : r₀ ≤ s)
    {A : FracSobolev (ι₁ ⊕ ι₂) r₀ →L[ℂ] FracSobolev (ι₁ ⊕ ι₂) r₀}
    (hAtt : IsTimeToeplitz A) (hA : HasOffDiagBound s A)
    (c : ℂ) (u : FracSobolev (ι₁ ⊕ ι₂) s) :
    applyToeplitzOp hrs (c • A) u = c • applyToeplitzOp hrs A u := by
  have hm1 := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs hAtt hA u
  have hmc := memFracSobolev_apply_of_hasOffDiagBound hs₀ hss hrs (hAtt.smul c) (hA.smul c) u
  exact FracSobolev.ext (by simp only [val_smul, val_applyToeplitzOp_of_mem hrs hm1,
    val_applyToeplitzOp_of_mem hrs hmc, smul_apply])

end CompAndApply

end UnitAddTorus
