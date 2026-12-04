module

public import PaperLib.Analysis.Sobolev.BochnerInterval.DividedDifferences

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Backward Euler, BDF2 Consistency, and Sharpness Witnesses

Integral Taylor consistency bounds for Backward Euler (`H^2` and `W^{2,∞}`) and `BDF2` (`H^3`),
infinite-dimensional `ℓ^2(ℕ)` regularity witness, and the periodic seam-jump obstruction showing
that endpoint derivative matching up to `k - 1` is indispensable for `k`-th order periodic
divided-difference control.

## Main declarations

* `BochnerSobolev.IsBochnerHm.norm_bochnerGridBackwardDiff_sub_bochnerTimeDeriv_le`,
  `BochnerSobolev.IsBochnerHm.norm_bochnerGridBackwardDiff_sub_bochnerTimeDeriv_le_of_ae`:
  Backward Euler integral Taylor consistency bounds in `H^2(a, b; X)` and `W^{2,∞}(a, b; X)`.
* `BochnerSobolev.bdf2GridDiff`, `BochnerSobolev.bdf2GridDiff_def`,
  `BochnerSobolev.compCLM_bdf2GridDiff`: second-order backward differentiation (`BDF2`) operator
  and continuous linear map commutation.
* `BochnerSobolev.IsBochnerHm.sq_norm_bdf2GridDiff_sub_bochnerTimeDeriv_le`,
  `BochnerSobolev.IsBochnerHm.norm_bdf2GridDiff_sub_bochnerTimeDeriv_le`,
  `BochnerSobolev.IsBochnerHm.sqrt_sum_sq_bdf2GridDiff_sub_bochnerTimeDeriv_le`: `BDF2`
  Peano-kernel consistency bounds in `H^3(a, b; X)`.
* `BochnerSobolev.bochnerWitnessCurve`, `BochnerSobolev.isPeriodicBochnerHm_bochnerWitnessCurve`,
  `BochnerSobolev.bochnerHmNorm_bochnerWitnessCurve_pos`: smooth periodic `ℓ^2(ℕ)` trajectory
  witness.
* `BochnerSobolev.periodicSeamJumpCurve`,
  `BochnerSobolev.isPeriodicBochnerHm_one_periodicSeamJumpCurve`,
  `BochnerSobolev.not_isPeriodicBochnerHm_two_periodicSeamJumpCurve`,
  `BochnerSobolev.bochnerHmNorm_deriv_three_periodicSeamJumpCurve_eq_zero`,
  `BochnerSobolev.lt_sqrt_sum_sq_bochnerGridBackwardDiff_periodicSeamJumpCurve`: periodic
  seam-jump counterexample showing `H^k_per` cannot be relaxed to `T`-periodicity + interior
  `H^k(0, T)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace BochnerSobolev

section Consistency

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Backward Euler integral Taylor consistency in `H^2(a, b; X)`.** -/
theorem IsBochnerHm.norm_bochnerGridBackwardDiff_sub_bochnerTimeDeriv_le {a b : ℝ} {M n : ℕ}
    {u : ℝ → X} (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm 2 a b u) (hn1 : 1 ≤ n)
    (hnM : n ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ≤
      Real.sqrt τ *
        bochnerHmNorm 0 (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ)
          (bochnerTimeDeriv 2 a b u) := by
  intro τ u_grid
  have : CompleteSpace X :=
    (hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 0) (by omega)).completeSpace
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  set p : ℝ := a + ((n - 1 : ℕ) : ℝ) * τ
  set q : ℝ := a + (n : ℝ) * τ
  have hpq_eq : p + τ = q := by
    dsimp only [p, q]
    have hn1_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hn1_r]; ring
  have ha_le_p : a ≤ p := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have hq_le_b : q ≤ b := by
    have hn_le : (n : ℝ) * τ ≤ (M : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnM) hτ.le
    have hMτ : (M : ℝ) * τ = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')
    dsimp only [q]; linarith
  have hp_lt_q : p < q := by linarith
  have hM_pq : MemLp (bochnerTimeDeriv 2 a b u) 2 (volume.restrict (Ioo p q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo ha_le_p hq_le_b) le_rfl)
  have hI_norm : IntegrableOn (fun t ↦ ‖bochnerTimeDeriv 2 a b u t‖) (Ioo p q) volume :=
    (hM_pq.integrable one_le_two).norm
  have hI_sq : IntegrableOn (fun t ↦ ‖bochnerTimeDeriv 2 a b u t‖ ^ 2) (Ioo p q) volume :=
    (memLp_two_iff_integrable_sq_norm hM_pq.aestronglyMeasurable).1 hM_pq
  have hibp := (hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 1) (by omega)).mono
    (Ω' := ⟨Ioo p q, isOpen_Ioo⟩) (Ioo_subset_Ioo ha_le_p hq_le_b)
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ t - p) := contDiff_id.sub contDiff_const
  have hibp_eq := hibp.integral_deriv_smul_eq_sub (hM_pq.integrable one_le_two)
    ((hu.continuousOn_bochnerTimeDeriv hab (by omega)).mono (Icc_subset_Icc ha_le_p hq_le_b))
    EventuallyEq.rfl hp_lt_q.le hφ
  have hderiv_phi : ∀ t, deriv (fun s : ℝ ↦ s - p) t = 1 := fun t ↦ by simp
  simp_rw [hderiv_phi, one_smul] at hibp_eq
  have hu_diff : u q - u p = ∫ t in p..q, bochnerTimeDeriv 1 a b u t := by
    simpa [bochnerTimeDeriv_zero] using hu.bochnerTimeDeriv_sub_eq_intervalIntegral hab (k := 0)
      (by omega) ⟨ha_le_p, hp_lt_q.le.trans hq_le_b⟩ ⟨ha_le_p.trans hp_lt_q.le, hq_le_b⟩
  have hgrid_diff : bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) = τ⁻¹ • (u q - u p) := by
    have hshift : a + ((n - 1 : ℤ) : ℝ) * τ = p := by
      dsimp only [p]
      have hn1_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      push_cast; rw [hn1_r]
    simp only [bochnerGridBackwardDiff_succ, bochnerGridBackwardDiff_zero, u_grid, q]
    rw [Int.cast_natCast, hshift]
  have hrem : bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u q =
      (-τ⁻¹) • ∫ t in p..q, (t - p) • bochnerTimeDeriv 2 a b u t := by
    rw [hgrid_diff, hu_diff, hibp_eq]
    have hqp : q - p = τ := by linarith
    simp only [sub_self, zero_smul, sub_zero, hqp]
    have hsm : τ⁻¹ • (τ • bochnerTimeDeriv 1 a b u q -
          ∫ t in p..q, (t - p) • bochnerTimeDeriv 2 a b u t) =
        bochnerTimeDeriv 1 a b u q - τ⁻¹ • ∫ t in p..q, (t - p) • bochnerTimeDeriv 2 a b u t := by
      rw [smul_sub, ← mul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [hsm, sub_sub_cancel_left, neg_smul]
  have hnorm_le : ‖bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u q‖ ≤
      ∫ t in Ioo p q, ‖bochnerTimeDeriv 2 a b u t‖ := by
    rw [hrem, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hτ),
      intervalIntegral.integral_of_le hp_lt_q.le, integral_Ioc_eq_integral_Ioo]
    calc
      τ⁻¹ * ‖∫ t in Ioo p q, (t - p) • bochnerTimeDeriv 2 a b u t‖
          ≤ τ⁻¹ * ∫ t in Ioo p q, ‖(t - p) • bochnerTimeDeriv 2 a b u t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hτ.le)
      _ ≤ τ⁻¹ * ∫ t in Ioo p q, τ * ‖bochnerTimeDeriv 2 a b u t‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hτ.le)
        refine setIntegral_mono_on ?_ (hI_norm.const_mul τ) measurableSet_Ioo fun t ht ↦ ?_
        · have hc : ContinuousOn (fun t : ℝ ↦ |t - p|) (Icc p q) :=
            (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
          have hmul := ((integrableOn_Icc_iff_integrableOn_Ioo).2 hI_norm).mul_continuousOn hc
            isCompact_Icc
          simpa [norm_smul, Real.norm_eq_abs, mul_comm] using hmul.mono_set Ioo_subset_Icc_self
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1.le)]
          exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
      _ = ∫ t in Ioo p q, ‖bochnerTimeDeriv 2 a b u t‖ := by
        rw [MeasureTheory.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
  have hw_eq : ∫ _ in Ioo p q, (1 : ℝ) ^ 2 = τ := by
    have hqp : q - p = τ := by linarith
    simpa [Real.volume_Ioo, hqp] using ENNReal.toReal_ofReal hτ.le
  have hw_eq1 : ∫ _ in Ioo p q, (1 : ℝ) = τ := by simpa using hw_eq
  have hcs := sq_setIntegral_mul_le (p := p) (q := q) (w := fun _ ↦ 1)
    (g := fun t ↦ ‖bochnerTimeDeriv 2 a b u t‖) continuousOn_const hI_norm hI_sq
    (by rw [hw_eq]; exact hτ)
  simp only [one_pow, one_mul] at hcs
  rw [hw_eq1] at hcs
  have hrhs : 0 ≤ Real.sqrt τ * bochnerHmNorm 0 p q (bochnerTimeDeriv 2 a b u) :=
    mul_nonneg (Real.sqrt_nonneg _) (bochnerHmNorm_nonneg _ _ _ _)
  have hsq : (∫ t in Ioo p q, ‖bochnerTimeDeriv 2 a b u t‖) ^ 2 ≤
      (Real.sqrt τ * bochnerHmNorm 0 p q (bochnerTimeDeriv 2 a b u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hτ.le, sq_bochnerHmNorm_zero]
    exact hcs
  have hfin : ∫ t in Ioo p q, ‖bochnerTimeDeriv 2 a b u t‖ ≤
      Real.sqrt τ * bochnerHmNorm 0 p q (bochnerTimeDeriv 2 a b u) := by
    rwa [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), ← Real.sqrt_sq hrhs,
      Real.sqrt_le_sqrt_iff (sq_nonneg _)]
  exact hnorm_le.trans hfin

/-- **Backward Euler integral Taylor consistency under essential-supremum `W^{2,∞}` control.** -/
theorem IsBochnerHm.norm_bochnerGridBackwardDiff_sub_bochnerTimeDeriv_le_of_ae {a b B : ℝ}
    {M n : ℕ} {u : ℝ → X} (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm 2 a b u) (hn1 : 1 ≤ n)
    (hnM : n ≤ M) (hB : 0 ≤ B)
    (hae : ∀ᵐ t ∂volume.restrict
      (Ioo (a + ((n - 1 : ℕ) : ℝ) * ((b - a) / M)) (a + (n : ℝ) * ((b - a) / M))),
      ‖bochnerTimeDeriv 2 a b u t‖ ≤ B) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ≤
      τ * B := by
  intro τ u_grid
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  set p : ℝ := a + ((n - 1 : ℕ) : ℝ) * τ
  set q : ℝ := a + (n : ℝ) * τ
  have hpq : q - p = τ := by
    dsimp only [p, q]
    have hn1_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hn1_r]; ring
  have ha_le_p : a ≤ p := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have hq_le_b : q ≤ b := by
    have hn_le : (n : ℝ) * τ ≤ (M : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnM) hτ.le
    have hMτ : (M : ℝ) * τ = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')
    dsimp only [q]; linarith
  have hM_pq : MemLp (bochnerTimeDeriv 2 a b u) 2 (volume.restrict (Ioo p q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo ha_le_p hq_le_b) le_rfl)
  have hI_sq : IntegrableOn (fun t ↦ ‖bochnerTimeDeriv 2 a b u t‖ ^ 2) (Ioo p q) volume :=
    (memLp_two_iff_integrable_sq_norm hM_pq.aestronglyMeasurable).1 hM_pq
  have : Fact (volume (Ioo p q) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hL2 : bochnerHmNorm 0 p q (bochnerTimeDeriv 2 a b u) ≤ Real.sqrt τ * B := by
    have hrhs : 0 ≤ Real.sqrt τ * B := mul_nonneg (Real.sqrt_nonneg _) hB
    rw [← Real.sqrt_sq hrhs, bochnerHmNorm_zero]
    refine Real.sqrt_le_sqrt ?_
    have hint_B : ∫ _ in Ioo p q, B ^ 2 = τ * B ^ 2 := by
      simp [hpq, hτ.le, smul_eq_mul]
    rw [mul_pow, Real.sq_sqrt hτ.le, ← hint_B]
    refine integral_mono_ae hI_sq (integrableOn_const (by simp)) ?_
    filter_upwards [hae] with t ht
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  calc
    ‖bochnerGridBackwardDiff τ 1 u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖
        ≤ Real.sqrt τ * bochnerHmNorm 0 p q (bochnerTimeDeriv 2 a b u) :=
      hu.norm_bochnerGridBackwardDiff_sub_bochnerTimeDeriv_le hab hM hn1 hnM
    _ ≤ Real.sqrt τ * (Real.sqrt τ * B) := mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)
    _ = τ * B := by rw [← mul_assoc, Real.mul_self_sqrt hτ.le]

/-- Second-order backward differentiation (`BDF2`) operator:
`bdf2GridDiff τ f n =`
`(3 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f n -`
`(1 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f (n - 1)`. -/
def bdf2GridDiff (τ : ℝ) (f : ℤ → X) (n : ℤ) : X :=
  (3 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f n -
    (1 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f (n - 1)

/-- Definitional formula for `bdf2GridDiff`. -/
theorem bdf2GridDiff_def (τ : ℝ) (f : ℤ → X) (n : ℤ) :
    bdf2GridDiff τ f n =
      (3 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f n -
        (1 / 2 : ℝ) • bochnerGridBackwardDiff τ 1 f (n - 1) := by
  rfl

/-- Commutation of `bdf2GridDiff` with a continuous linear map `L : X →L[ℝ] Y`. -/
@[simp]
theorem compCLM_bdf2GridDiff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (τ : ℝ) (f : ℤ → X) (n : ℤ) :
    L (bdf2GridDiff τ f n) = bdf2GridDiff τ (fun j ↦ L (f j)) n := by
  simp [bdf2GridDiff]

private lemma taylor_second_order_bochner {a b s₀ q : ℝ} (hab : a < b)
    {u : ℝ → X} (hu : IsBochnerHm 3 a b u) (hs₀ : a ≤ s₀) (hq_le_b : q ≤ b) (hsq : s₀ ≤ q) :
    u s₀ = u q - (q - s₀) • bochnerTimeDeriv 1 a b u q +
      ((1 / 2 : ℝ) * (q - s₀) ^ 2) • bochnerTimeDeriv 2 a b u q -
      (1 / 2 : ℝ) • ∫ t in s₀..q, (t - s₀) ^ 2 • bochnerTimeDeriv 3 a b u t := by
  have haq : q ∈ Icc a b := ⟨hs₀.trans hsq, hq_le_b⟩
  have has : s₀ ∈ Icc a b := ⟨hs₀, hsq.trans hq_le_b⟩
  have hM3 : MemLp (bochnerTimeDeriv 3 a b u) 2 (volume.restrict (Ioo s₀ q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hs₀ hq_le_b) le_rfl)
  have hI3 : IntegrableOn (bochnerTimeDeriv 3 a b u) (Ioo s₀ q) volume := by
    have : Fact (volume (Ioo s₀ q) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hM3.integrable one_le_two
  have hM2 : MemLp (bochnerTimeDeriv 2 a b u) 2 (volume.restrict (Ioo s₀ q)) :=
    (hu.memLp_bochnerTimeDeriv hab (by omega)).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hs₀ hq_le_b) le_rfl)
  have hI2 : IntegrableOn (bochnerTimeDeriv 2 a b u) (Ioo s₀ q) volume := by
    have : Fact (volume (Ioo s₀ q) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact hM2.integrable one_le_two
  have hibp1 := ((hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 1) (by omega)).mono
    (Ω' := ⟨Ioo s₀ q, isOpen_Ioo⟩) (Ioo_subset_Ioo hs₀ hq_le_b)).integral_deriv_smul_eq_sub hI2
    ((hu.continuousOn_bochnerTimeDeriv hab (by omega)).mono (Icc_subset_Icc hs₀ hq_le_b))
    EventuallyEq.rfl hsq (contDiff_id.sub contDiff_const : ContDiff ℝ 1 fun t : ℝ ↦ t - s₀)
  have hdp1 : ∀ t, deriv (fun x : ℝ ↦ x - s₀) t = 1 := fun t ↦
    ((hasDerivAt_id t).sub_const s₀).deriv
  have hibp1_clean : ∫ t in s₀..q, bochnerTimeDeriv 1 a b u t =
      (q - s₀) • bochnerTimeDeriv 1 a b u q -
        ∫ t in s₀..q, (t - s₀) • bochnerTimeDeriv 2 a b u t := by
    simp only [id_eq, sub_self, zero_smul, sub_zero] at hibp1
    simpa [hdp1] using hibp1
  have hibp2 := ((hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 2) (by omega)).mono
    (Ω' := ⟨Ioo s₀ q, isOpen_Ioo⟩) (Ioo_subset_Ioo hs₀ hq_le_b)).integral_deriv_smul_eq_sub hI3
    ((hu.continuousOn_bochnerTimeDeriv hab (by omega)).mono (Icc_subset_Icc hs₀ hq_le_b))
    EventuallyEq.rfl hsq
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2) :
      ContDiff ℝ 1 fun t : ℝ ↦ (1 / 2 : ℝ) * (t - s₀) ^ 2))
  have hdp2 : ∀ t, deriv (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - s₀) ^ 2) t = t - s₀ := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - s₀) ^ 2) (t - s₀) t := by
      have h0 := (((hasDerivAt_id t).sub_const s₀).pow 2).const_mul (1 / 2 : ℝ)
      dsimp only [id] at h0
      convert h0 using 1
      norm_cast
      ring
    exact hd.deriv
  have hibp2_clean : ∫ t in s₀..q, (t - s₀) • bochnerTimeDeriv 2 a b u t =
      ((1 / 2 : ℝ) * (q - s₀) ^ 2) • bochnerTimeDeriv 2 a b u q -
        ∫ t in s₀..q, ((1 / 2 : ℝ) * (t - s₀) ^ 2) • bochnerTimeDeriv 3 a b u t := by
    simpa [hdp2] using hibp2
  have h0 : u q - u s₀ = ∫ t in s₀..q, bochnerTimeDeriv 1 a b u t := by
    simpa [bochnerTimeDeriv_zero] using
      hu.bochnerTimeDeriv_sub_eq_intervalIntegral hab (k := 0) (by omega) has haq
  have hsm : ∫ t in s₀..q, ((1 / 2 : ℝ) * (t - s₀) ^ 2) • bochnerTimeDeriv 3 a b u t =
      (1 / 2 : ℝ) • ∫ t in s₀..q, (t - s₀) ^ 2 • bochnerTimeDeriv 3 a b u t := by
    simp_rw [← smul_smul, intervalIntegral.integral_smul]
  rw [hsm] at hibp2_clean
  have huq_eq : u q - u s₀ = (q - s₀) • bochnerTimeDeriv 1 a b u q -
      (((1 / 2 : ℝ) * (q - s₀) ^ 2) • bochnerTimeDeriv 2 a b u q -
        (1 / 2 : ℝ) • ∫ t in s₀..q, (t - s₀) ^ 2 • bochnerTimeDeriv 3 a b u t) := by
    rw [h0, hibp1_clean, hibp2_clean]
  have hfinal : u s₀ = u q - (u q - u s₀) := by abel
  rw [hfinal, huq_eq]
  abel

private lemma norm_sq_peano_tail_le {p q : ℝ} (hpq : p ≤ q) {g : ℝ → X}
    (hg : MemLp g 2 (volume.restrict (Ioo p q))) :
    ‖∫ t in p..q, (t - p) ^ 2 • g t‖ ^ 2 ≤
      ((q - p) ^ 5 / 5) * ∫ t in Ioo p q, ‖g t‖ ^ 2 := by
  have : Fact (volume (Ioo p q) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hI_norm : IntegrableOn (fun t ↦ ‖g t‖) (Ioo p q) volume :=
    (hg.integrable one_le_two).norm
  have hI_sq : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Ioo p q) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hw_cont : ContinuousOn (fun t : ℝ ↦ (t - p) ^ 2) (Icc p q) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hw_int : ∫ t in Ioo p q, ((t - p) ^ 2) ^ 2 = (q - p) ^ 5 / 5 := by
    have hpow : (fun t : ℝ ↦ ((t - p) ^ 2) ^ 2) = fun t ↦ (t - p) ^ 4 := by
      funext t; ring
    rw [hpow, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
    have hsub := intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ 4) p (a := p) (b := q)
    simp only [sub_self] at hsub
    rw [hsub, integral_pow, zero_pow (by norm_num : 5 ≠ 0), sub_zero]
    norm_num
  rcases eq_or_lt_of_le hpq with rfl | hp_lt_q
  · simp [intervalIntegral.integral_same]
  · have hw_pos : 0 < ∫ t in Ioo p q, ((t - p) ^ 2) ^ 2 := by
      rw [hw_int]; exact div_pos (pow_pos (sub_pos.2 hp_lt_q) 5) (by norm_num)
    have hcs := sq_setIntegral_mul_le (p := p) (q := q) (w := fun t ↦ (t - p) ^ 2)
      (g := fun t ↦ ‖g t‖) hw_cont hI_norm hI_sq hw_pos
    rw [hw_int] at hcs
    have hnorm_le : ‖∫ t in p..q, (t - p) ^ 2 • g t‖ ≤
        ∫ t in Ioo p q, (t - p) ^ 2 * ‖g t‖ := by
      rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq_le : ‖∫ t in p..q, (t - p) ^ 2 • g t‖ ^ 2 ≤
        (∫ t in Ioo p q, (t - p) ^ 2 * ‖g t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    exact hsq_le.trans hcs

/-- **Single-step `BDF2` Peano-kernel consistency bound in `H^3(a, b; X)`.** -/
theorem IsBochnerHm.sq_norm_bdf2GridDiff_sub_bochnerTimeDeriv_le {a b : ℝ} {M n : ℕ}
    {u : ℝ → X} (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm 3 a b u) (hn2 : 2 ≤ n)
    (hnM : n ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ^ 2 ≤
      (6 / 5 : ℝ) * τ ^ 3 *
        ∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ),
          ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
  intro τ u_grid
  have : CompleteSpace X :=
    (hu.hasWeakLineDerivOn_bochnerTimeDeriv hab (k := 0) (by omega)).completeSpace
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  set p₂ : ℝ := a + ((n - 2 : ℕ) : ℝ) * τ
  set p₁ : ℝ := a + ((n - 1 : ℕ) : ℝ) * τ
  set q : ℝ := a + (n : ℝ) * τ
  have hp₂₁ : p₁ - p₂ = τ := by
    dsimp only [p₁, p₂]
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [hsub1, hsub2]; ring
  have hp₁q : q - p₁ = τ := by
    dsimp only [p₁, q]
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub1]; ring
  have hp₂q : q - p₂ = 2 * τ := by linarith
  have ha_le_p₂ : a ≤ p₂ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have ha_le_p₁ : a ≤ p₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have hq_le_b : q ≤ b := by
    have hn_le : (n : ℝ) * τ ≤ (M : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnM) hτ.le
    have hMτ : (M : ℝ) * τ = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')
    dsimp only [q]; linarith
  have htay₁ := taylor_second_order_bochner hab hu ha_le_p₁ hq_le_b (by linarith)
  have htay₂ := taylor_second_order_bochner hab hu ha_le_p₂ hq_le_b (by linarith)
  rw [hp₁q] at htay₁
  rw [hp₂q] at htay₂
  have hbdf : bdf2GridDiff τ u_grid (n : ℤ) =
      (2 * τ)⁻¹ • ((3 : ℝ) • u q - (4 : ℝ) • u p₁ + u p₂) := by
    have hsh1 : a + ((n - 1 : ℤ) : ℝ) * τ = p₁ := by
      dsimp only [p₁]
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; rw [hsub1]
    have hsh2 : a + ((n - 1 - 1 : ℤ) : ℝ) * τ = p₂ := by
      dsimp only [p₂]
      have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn2, Nat.cast_ofNat]
      push_cast; rw [hsub2]; ring
    simp only [bdf2GridDiff, bochnerGridBackwardDiff_succ, bochnerGridBackwardDiff_zero, u_grid]
    rw [Int.cast_natCast, hsh1, hsh2]
    change (3 / 2 : ℝ) • (τ⁻¹ • (u q - u p₁)) - (1 / 2 : ℝ) • (τ⁻¹ • (u p₁ - u p₂)) =
      (2 * τ)⁻¹ • ((3 : ℝ) • u q - (4 : ℝ) • u p₁ + u p₂)
    rw [smul_smul, smul_smul, smul_sub, smul_sub, smul_add, smul_sub, smul_smul, smul_smul]
    have h2t : (2 * τ)⁻¹ = (1 / 2 : ℝ) * τ⁻¹ := by rw [mul_inv, one_div]
    rw [h2t]
    module
  let I₁ : X := ∫ t in p₁..q, (t - p₁) ^ 2 • bochnerTimeDeriv 3 a b u t
  let I₂ : X := ∫ t in p₂..q, (t - p₂) ^ 2 • bochnerTimeDeriv 3 a b u t
  let R₁ : X := τ⁻¹ • I₁
  let R₂ : X := (4 * τ)⁻¹ • I₂
  have hdiff_eq : bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u q = R₁ - R₂ := by
    rw [hbdf, htay₁, htay₂]
    dsimp only [R₁, R₂, I₁, I₂]
    have h_u : (2 * τ)⁻¹ * 3 - (2 * τ)⁻¹ * 4 + (2 * τ)⁻¹ = 0 := by ring
    have h_d1 : (2 * τ)⁻¹ * (4 * τ) - (2 * τ)⁻¹ * (2 * τ) - 1 = 0 := by
      field_simp [hτ.ne']; ring
    have h_d2 : -(2 * τ)⁻¹ * (4 * ((1 / 2 : ℝ) * τ ^ 2)) +
        (2 * τ)⁻¹ * ((1 / 2 : ℝ) * (2 * τ) ^ 2) = 0 := by ring
    have h_i1 : (2 * τ)⁻¹ * (4 * (1 / 2 : ℝ)) = τ⁻¹ := by field_simp [hτ.ne']; ring
    have h_i2 : (2 * τ)⁻¹ * (1 / 2 : ℝ) = (4 * τ)⁻¹ := by field_simp [hτ.ne']; norm_num
    calc
      (2 * τ)⁻¹ • ((3 : ℝ) • u q - (4 : ℝ) • (u q - τ • bochnerTimeDeriv 1 a b u q +
            ((1 / 2 : ℝ) * τ ^ 2) • bochnerTimeDeriv 2 a b u q - (1 / 2 : ℝ) • I₁) +
          (u q - (2 * τ) • bochnerTimeDeriv 1 a b u q +
            ((1 / 2 : ℝ) * (2 * τ) ^ 2) • bochnerTimeDeriv 2 a b u q - (1 / 2 : ℝ) • I₂)) -
          bochnerTimeDeriv 1 a b u q
          = ((2 * τ)⁻¹ * 3 - (2 * τ)⁻¹ * 4 + (2 * τ)⁻¹) • u q +
              ((2 * τ)⁻¹ * (4 * τ) - (2 * τ)⁻¹ * (2 * τ) - 1) • bochnerTimeDeriv 1 a b u q +
              (-(2 * τ)⁻¹ * (4 * ((1 / 2 : ℝ) * τ ^ 2)) +
                (2 * τ)⁻¹ * ((1 / 2 : ℝ) * (2 * τ) ^ 2)) • bochnerTimeDeriv 2 a b u q +
              ((2 * τ)⁻¹ * (4 * (1 / 2 : ℝ))) • I₁ -
              ((2 * τ)⁻¹ * (1 / 2 : ℝ)) • I₂ := by
            module
      _ = τ⁻¹ • I₁ - (4 * τ)⁻¹ • I₂ := by rw [h_u, h_d1, h_d2, h_i1, h_i2]; simp
  have hM₁ : MemLp (bochnerTimeDeriv 3 a b u) 2 (volume.restrict (Ioo p₁ q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo ha_le_p₁ hq_le_b) le_rfl)
  have hM₂ : MemLp (bochnerTimeDeriv 3 a b u) 2 (volume.restrict (Ioo p₂ q)) :=
    (hu.memLp_bochnerTimeDeriv hab le_rfl).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo ha_le_p₂ hq_le_b) le_rfl)
  have hR₁ : ‖R₁‖ ^ 2 ≤ (τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
    have hp₁_le : ‖I₁‖ ^ 2 ≤ (τ ^ 5 / 5) * ∫ t in Ioo p₁ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
      simpa [I₁, hp₁q] using norm_sq_peano_tail_le (p := p₁) (q := q) (by linarith) hM₁
    have hsub_int : ∫ t in Ioo p₁ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 ≤
        ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 :=
      setIntegral_mono_set
        ((memLp_two_iff_integrable_sq_norm hM₂.aestronglyMeasurable).1 hM₂)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ae_of_all _ fun _ ht ↦ Ioo_subset_Ioo_left (by linarith) ht)
    have hR₁_eq : ‖R₁‖ ^ 2 = τ⁻¹ ^ 2 * ‖I₁‖ ^ 2 := by
      simp [R₁, norm_smul, Real.norm_eq_abs, mul_pow]
    calc
      ‖R₁‖ ^ 2 = τ⁻¹ ^ 2 * ‖I₁‖ ^ 2 := hR₁_eq
      _ ≤ τ⁻¹ ^ 2 * ((τ ^ 5 / 5) * ∫ t in Ioo p₁ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp₁_le (sq_nonneg _)
      _ ≤ τ⁻¹ ^ 2 * ((τ ^ 5 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub_int (by positivity)) (sq_nonneg _)
      _ = (τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
        field_simp [hτ.ne']
  have hR₂ : ‖R₂‖ ^ 2 ≤ (2 * τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
    have hp₂_le : ‖I₂‖ ^ 2 ≤
        ((2 * τ) ^ 5 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
      simpa [I₂, hp₂q] using norm_sq_peano_tail_le (p := p₂) (q := q) (by linarith) hM₂
    have hR₂_eq : ‖R₂‖ ^ 2 = (4 * τ)⁻¹ ^ 2 * ‖I₂‖ ^ 2 := by
      simp [R₂, norm_smul, Real.norm_eq_abs, mul_pow]
    calc
      ‖R₂‖ ^ 2 = (4 * τ)⁻¹ ^ 2 * ‖I₂‖ ^ 2 := hR₂_eq
      _ ≤ (4 * τ)⁻¹ ^ 2 * (((2 * τ) ^ 5 / 5) *
          ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp₂_le (sq_nonneg _)
      _ = (2 * τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by
        field_simp [hτ.ne']; ring
  have htri : ‖R₁ - R₂‖ ^ 2 ≤ 2 * ‖R₁‖ ^ 2 + 2 * ‖R₂‖ ^ 2 := by
    have h1 : ‖R₁ - R₂‖ ≤ ‖R₁‖ + ‖R₂‖ := norm_sub_le R₁ R₂
    have h2 : ‖R₁ - R₂‖ ^ 2 ≤ (‖R₁‖ + ‖R₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖R₁‖ - ‖R₂‖)]
  rw [hdiff_eq]
  calc
    ‖R₁ - R₂‖ ^ 2 ≤ 2 * ‖R₁‖ ^ 2 + 2 * ‖R₂‖ ^ 2 := htri
    _ ≤ 2 * ((τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2) +
        2 * ((2 * τ ^ 3 / 5) * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hR₁ (by norm_num))
        (mul_le_mul_of_nonneg_left hR₂ (by norm_num))
    _ = (6 / 5 : ℝ) * τ ^ 3 * ∫ t in Ioo p₂ q, ‖bochnerTimeDeriv 3 a b u t‖ ^ 2 := by ring

/-- **Single-step `BDF2` norm consistency bound in `H^3(a, b; X)`.** -/
theorem IsBochnerHm.norm_bdf2GridDiff_sub_bochnerTimeDeriv_le {a b : ℝ} {M n : ℕ}
    {u : ℝ → X} (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm 3 a b u) (hn2 : 2 ≤ n)
    (hnM : n ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    ‖bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ≤
      Real.sqrt 5 * τ ^ (3 / 2 : ℝ) *
        bochnerHmNorm 0 (a + ((n - 2 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ)
          (bochnerTimeDeriv 3 a b u) := by
  intro τ u_grid
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  have hrhs : 0 ≤ Real.sqrt 5 * τ ^ (3 / 2 : ℝ) *
      bochnerHmNorm 0 (a + ((n - 2 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ)
        (bochnerTimeDeriv 3 a b u) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hτ.le _))
      (bochnerHmNorm_nonneg _ _ _ _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  have hrpow : (τ ^ (3 / 2 : ℝ)) ^ 2 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hrpow, sq_bochnerHmNorm_zero]
  refine (hu.sq_norm_bdf2GridDiff_sub_bochnerTimeDeriv_le hab hM hn2 hnM).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hτ.le 3))
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Full-interval summed `BDF2` consistency bound in `H^3(a, b; X)`.** -/
theorem IsBochnerHm.sqrt_sum_sq_bdf2GridDiff_sub_bochnerTimeDeriv_le {a b : ℝ} {M m : ℕ}
    {u : ℝ → X} (hab : a < b) (hM : 0 < M) (hu : IsBochnerHm 3 a b u) (hmM : m ≤ M) :
    let τ := (b - a) / M
    let u_grid := fun j : ℤ ↦ u (a + j * τ)
    Real.sqrt (τ * ∑ n ∈ Finset.Icc 2 m,
        ‖bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ^ 2) ≤
      Real.sqrt 5 * τ ^ 2 * bochnerHmNorm 0 a b (bochnerTimeDeriv 3 a b u) := by
  intro τ u_grid
  have hτ : 0 < τ := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hM)
  have hMτ : a + (M : ℝ) * τ = b := by
    dsimp only [τ]; rw [mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.2 hM.ne')]; ring
  have hrhs : 0 ≤ Real.sqrt 5 * τ ^ 2 * bochnerHmNorm 0 a b (bochnerTimeDeriv 3 a b u) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (bochnerHmNorm_nonneg _ _ _ _)
  rw [← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_bochnerHmNorm_zero, Finset.mul_sum]
  set g : ℝ → ℝ := fun t ↦ ‖bochnerTimeDeriv 3 a b u t‖ ^ 2
  have hg_ab : IntegrableOn g (Ioo a b) volume :=
    (memLp_two_iff_integrable_sq_norm (hu.memLp_bochnerTimeDeriv hab le_rfl).aestronglyMeasurable).1
      (hu.memLp_bochnerTimeDeriv hab le_rfl)
  have hsplit : ∀ n ∈ Finset.Icc 2 m,
      ∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t =
        (∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t) +
          ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.1 hn).2.trans hmM
    have hsub : Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ) ⊆ Ioo a b := by
      refine Ioo_subset_Ioo (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)) ?_
      rw [← hMτ]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnM) hτ.le) a
    have hg_n := hg_ab.mono_set hsub
    have hle1 : a + ((n - 2 : ℕ) : ℝ) * τ ≤ a + ((n - 1 : ℕ) : ℝ) * τ := by
      have : ((n - 2 : ℕ) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : n - 2 ≤ n - 1)
      nlinarith
    have hle2 : a + ((n - 1 : ℕ) : ℝ) * τ ≤ a + (n : ℝ) * τ := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 ≤ n)
      nlinarith
    have h1 : IntervalIntegrable g volume (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hle1).2
        (hg_n.mono_set (Ioo_subset_Ioo_right hle2))
    have h2 : IntervalIntegrable g volume (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hle2).2
        (hg_n.mono_set (Ioo_subset_Ioo_left hle1))
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hle1.trans hle2),
      ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
    exact (integral_add_adjacent_intervals h1 h2).symm
  have hterm : ∀ n ∈ Finset.Icc 2 m,
      τ * ‖bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ^ 2 ≤
        (6 / 5 : ℝ) * τ ^ 4 *
          ((∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t) +
            ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.1 hn).2.trans hmM
    have h1 := mul_le_mul_of_nonneg_left
      (hu.sq_norm_bdf2GridDiff_sub_bochnerTimeDeriv_le hab hM hn2 hnM) hτ.le
    rw [hsplit n hn] at h1
    linarith [h1]
  have hsum_bd : ∑ n ∈ Finset.Icc 2 m,
      ((∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t) +
        ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t) ≤
      2 * ∫ t in Ioo a b, g t := by
    have hsum1 : ∑ n ∈ Finset.Icc 2 m,
        ∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t ≤
        ∫ t in Ioo a b, g t := by
      have hre : ∑ n ∈ Finset.Icc 2 m,
          ∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t =
          ∑ k ∈ Finset.Icc 1 (m - 1),
            ∫ t in Ioo (a + ((k - 1 : ℕ) : ℝ) * τ) (a + (k : ℝ) * τ), g t := by
        rcases lt_or_ge m 2 with hm2 | hm2
        · have he1 : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc 1 (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
          simp [he1, he2]
        · refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
          · intro n hn
            have hn' := Finset.mem_Icc.1 hn
            exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
          · intro n₁ hn₁ n₂ hn₂ h
            have hn₁' := Finset.mem_Icc.1 hn₁
            have hn₂' := Finset.mem_Icc.1 hn₂
            omega
          · intro k hk
            have hk' := Finset.mem_Icc.1 hk
            exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
            have hsub : n - 1 - 1 = n - 2 := by omega
            rw [hsub]
      rw [hre]
      rcases lt_or_ge m 2 with hm2 | hm2
      · have he : Finset.Icc 1 (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [he, Finset.sum_empty]
        exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      · have hle_m : 1 ≤ m - 1 := by omega
        have hsub : Ioo (a + ((1 - 1 : ℕ) : ℝ) * τ) (a + ((m - 1 : ℕ) : ℝ) * τ) ⊆ Ioo a b := by
          refine Ioo_subset_Ioo (by simp) ?_
          rw [← hMτ]
          exact add_le_add_right (mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 ((Nat.sub_le m 1).trans hmM)) hτ.le) a
        have hint_1 := hg_ab.mono_set hsub
        have heq := sum_Icc_setIntegral_Ioo hτ.le (le_refl 1) hint_1
        simp only [hle_m, ↓reduceIte, Nat.sub_self, CharP.cast_eq_zero, zero_mul, add_zero] at heq
        rw [heq]
        exact setIntegral_mono_set hg_ab (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ ht ↦ hsub (by simpa using ht))
    have hsum2 : ∑ n ∈ Finset.Icc 2 m,
        ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t ≤
        ∫ t in Ioo a b, g t := by
      rcases lt_or_ge m 2 with hm2 | hm2
      · have he : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
        simp only [he, Finset.sum_empty]
        exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      · have hsub : Ioo (a + ((2 - 1 : ℕ) : ℝ) * τ) (a + (m : ℝ) * τ) ⊆ Ioo a b := by
          refine Ioo_subset_Ioo (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)) ?_
          rw [← hMτ]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmM) hτ.le) a
        have hint_2 := hg_ab.mono_set hsub
        have heq := sum_Icc_setIntegral_Ioo hτ.le (k := 2) (by omega) hint_2
        simp only [hm2, ↓reduceIte] at heq
        rw [heq]
        exact setIntegral_mono_set hg_ab (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ ht ↦ hsub ht)
    rw [Finset.sum_add_distrib]
    linarith
  calc
    ∑ n ∈ Finset.Icc 2 m,
        τ * ‖bdf2GridDiff τ u_grid (n : ℤ) - bochnerTimeDeriv 1 a b u (a + (n : ℝ) * τ)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 2 m, (6 / 5 : ℝ) * τ ^ 4 *
            ((∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t) +
              ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t) :=
      Finset.sum_le_sum hterm
    _ = (6 / 5 : ℝ) * τ ^ 4 * ∑ n ∈ Finset.Icc 2 m,
          ((∫ t in Ioo (a + ((n - 2 : ℕ) : ℝ) * τ) (a + ((n - 1 : ℕ) : ℝ) * τ), g t) +
            ∫ t in Ioo (a + ((n - 1 : ℕ) : ℝ) * τ) (a + (n : ℝ) * τ), g t) := by
      rw [← Finset.mul_sum]
    _ ≤ (6 / 5 : ℝ) * τ ^ 4 * (2 * ∫ t in Ioo a b, g t) :=
      mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ 5 * (τ ^ 2) ^ 2 * ∫ t in Ioo a b, g t := by
      have hconst : (12 / 5 : ℝ) * τ ^ 4 ≤ 5 * (τ ^ 2) ^ 2 := by
        have h4 : (τ ^ 2) ^ 2 = τ ^ 4 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hτ.le 4)
      have hge : 0 ≤ ∫ t in Ioo a b, g t := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith

end Consistency

section Witnesses

open scoped lp

/-- Fixed square-summable geometric vector `j ↦ (1 / 2) ^ j` in `ℓ^2(ℕ, ℝ)`. -/
def geomVec : ℓ^2(ℕ, ℝ) :=
  ⟨fun j : ℕ ↦ (1 / 2 : ℝ) ^ j, by
    change Memℓp (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hsum : Summable (fun j : ℕ ↦ ((1 / 2 : ℝ) ^ 2) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr_cofinite (Filter.Eventually.of_forall fun j ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm 2 j,
      pow_mul]
    norm_cast⟩

/-- Smooth `1`-periodic trajectory `(2 + cos(2πt)) v` in the infinite-dimensional Banach space
`ℓ^2(ℕ, ℝ)`. -/
def bochnerWitnessCurve (t : ℝ) : ℓ^2(ℕ, ℝ) :=
  (2 + Real.cos (2 * Real.pi * t)) • geomVec

/-- Definitional formula for `bochnerWitnessCurve`. -/
theorem bochnerWitnessCurve_def (t : ℝ) :
    bochnerWitnessCurve t = (2 + Real.cos (2 * Real.pi * t)) • geomVec := by
  rfl

/-- Smooth `1`-periodic `ℓ^2(ℕ, ℝ)` trajectory belongs to `H^m_per(0, 1; ℓ^2(ℕ, ℝ))` for all `m`. -/
theorem isPeriodicBochnerHm_bochnerWitnessCurve (m : ℕ) :
    IsPeriodicBochnerHm m 1 bochnerWitnessCurve := by
  let ψ : ℝ → ℝ := fun t ↦ 2 + Real.cos (2 * Real.pi * t)
  have hψ_smooth : ContDiff ℝ m ψ :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hψ_per : Function.Periodic ψ 1 := fun t ↦ by
    simp [ψ, mul_add, mul_one, Real.cos_add_two_pi]
  have hψ_hm : IsPeriodicBochnerHm m 1 ψ := by
    rw [isPeriodicBochnerHm_def]
    exact ⟨zero_lt_one, hψ_per, fun a b hab ↦ IsBochnerHm.of_contDiffOn hψ_smooth.contDiffOn hab⟩
  let L : ℝ →L[ℝ] ℓ^2(ℕ, ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) geomVec
  have hL : (fun t ↦ L (ψ t)) = bochnerWitnessCurve := by
    funext t; simp [L, bochnerWitnessCurve, ψ]
  rw [← hL]
  exact hψ_hm.compCLM L

/-- Every `H^m(0, 1; ℓ^2(ℕ, ℝ))` norm of `bochnerWitnessCurve` is strictly positive. -/
theorem bochnerHmNorm_bochnerWitnessCurve_pos (m : ℕ) :
    0 < bochnerHmNorm m 0 1 bochnerWitnessCurve := by
  have hv_ge : 1 ≤ ‖geomVec‖ := by
    have h0 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) geomVec 0
    simpa [geomVec] using h0
  have hpt : ∀ t : ℝ, 1 ≤ ‖bochnerWitnessCurve t‖ := fun t ↦ by
    have hc : 1 ≤ 2 + Real.cos (2 * Real.pi * t) := by
      linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
    rw [bochnerWitnessCurve, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact one_le_mul_of_one_le_of_one_le hc hv_ge
  have h0_ge : 1 ≤ bochnerHmNorm 0 0 1 bochnerWitnessCurve := by
    rw [bochnerHmNorm_zero, ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) volume := integrableOn_const (by simp)
    have hmem_sq : IntegrableOn (fun t ↦ ‖bochnerWitnessCurve t‖ ^ 2) (Ioo 0 1) volume := by
      have hm := ((isPeriodicBochnerHm_bochnerWitnessCurve m).isBochnerHm zero_lt_one).memLp
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have h0_int : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    have h_mono : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) ≤
        ∫ t in Ioo (0 : ℝ) 1, ‖bochnerWitnessCurve t‖ ^ 2 :=
      setIntegral_mono_on hint hmem_sq measurableSet_Ioo fun t _ ↦ by
        have := pow_le_pow_left₀ (by positivity) (hpt t) 2
        simpa using this
    rw [Real.sqrt_one]
    linarith [h0_int, h_mono]
  have hcomp := bochnerHmNorm_zero_bochnerTimeDeriv_le (m := m) (k := 0) (a := 0) (b := 1)
    zero_lt_one (Nat.zero_le m) bochnerWitnessCurve
  simp only [bochnerTimeDeriv_zero, sub_zero, one_pow, one_mul] at hcomp
  exact lt_of_lt_of_le (by linarith) hcomp

/-- `1`-periodic parabolic wave `t ↦ Int.fract t * (1 - Int.fract t)`. -/
def periodicSeamJumpCurve (t : ℝ) : ℝ :=
  Int.fract t * (1 - Int.fract t)

/-- Definitional formula for `periodicSeamJumpCurve`. -/
@[simp]
theorem periodicSeamJumpCurve_def (t : ℝ) :
    periodicSeamJumpCurve t = Int.fract t * (1 - Int.fract t) := by
  rfl

/-- `periodicSeamJumpCurve` is `1`-periodic. -/
theorem periodic_periodicSeamJumpCurve : Function.Periodic periodicSeamJumpCurve 1 := fun t ↦ by
  simp [periodicSeamJumpCurve, Int.fract_add_one]

/-- `periodicSeamJumpCurve` agrees pointwise on `[0, 1]` with `t ↦ t * (1 - t)`. -/
theorem eqOn_periodicSeamJumpCurve_Icc :
    EqOn periodicSeamJumpCurve (fun t : ℝ ↦ t * (1 - t)) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [periodicSeamJumpCurve]
  · simp [periodicSeamJumpCurve, Int.fract_eq_self.2 ⟨ht.1, hlt⟩]

/-- `periodicSeamJumpCurve` belongs to `H^k(0, 1; ℝ)` for all `k`. -/
theorem isBochnerHm_periodicSeamJumpCurve (k : ℕ) :
    IsBochnerHm k 0 1 periodicSeamJumpCurve := by
  have hp : ContDiffOn ℝ k (fun t : ℝ ↦ t * (1 - t)) (Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have h_p := IsBochnerHm.of_contDiffOn hp zero_lt_one
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isBochnerHm_zero_iff] at h_p ⊢
    exact h_p.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (eqOn_periodicSeamJumpCurve_Icc (Ioo_subset_Icc_self ht)).symm)
  · rw [isBochnerHm_def] at h_p ⊢
    obtain ⟨d, _, h1, hweak, hmem⟩ := h_p
    refine ⟨d, fun h ↦ absurd h hk.ne', fun hm ↦ ?_, hweak, hmem⟩
    refine ⟨(h1 hm).1.congr eqOn_periodicSeamJumpCurve_Icc, fun t ht ↦ ?_⟩
    rw [(h1 hm).2 ht, eqOn_periodicSeamJumpCurve_Icc ht]

/-- `periodicSeamJumpCurve` belongs to `H^1_per(0, 1; ℝ)`. -/
theorem isPeriodicBochnerHm_one_periodicSeamJumpCurve :
    IsPeriodicBochnerHm 1 1 periodicSeamJumpCurve := by
  rw [isPeriodicBochnerHm_iff zero_lt_one periodic_periodicSeamJumpCurve]
  refine ⟨isBochnerHm_periodicSeamJumpCurve 1, fun k hk ↦ ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  simp [bochnerTimeDeriv_zero, periodicSeamJumpCurve]

private lemma periodicSeamJumpCurve_deriv1_ae :
    bochnerTimeDeriv 1 0 1 periodicSeamJumpCurve =ᵐ[volume.restrict (Ioo 0 1)]
      fun t : ℝ ↦ 1 - 2 * t := by
  have hu := isBochnerHm_periodicSeamJumpCurve 1
  have h_weak := (hu.hasWeakLineDerivOn_bochnerTimeDeriv zero_lt_one (k := 0) (by omega)).congr_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      simpa [bochnerTimeDeriv_zero] using eqOn_periodicSeamJumpCurve_Icc (Ioo_subset_Icc_self ht))
  have h_lin : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t : ℝ ↦ t * (1 - t)) (fun t : ℝ ↦ 1 - 2 * t) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.locallyIntegrableOn
        measurableSet_Ioo)
      ((continuous_const.sub (continuous_const.mul
        continuous_id)).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      fun x _ ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x) x := by
      have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      have hval : 1 * (1 - x) + x * (0 - 1) = 1 - 2 * x := by ring
      rw [← hval]
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    simpa using hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  exact h_weak.ae_eq h_lin

/-- `periodicSeamJumpCurve` does NOT belong to `H^2_per(0, 1; ℝ)` due to the slope jump `1 ≠ -1`
at the periodic seam `0 ≡ 1 (mod 1)`. -/
theorem not_isPeriodicBochnerHm_two_periodicSeamJumpCurve :
    ¬ IsPeriodicBochnerHm 2 1 periodicSeamJumpCurve := by
  rw [isPeriodicBochnerHm_iff zero_lt_one periodic_periodicSeamJumpCurve]
  rintro ⟨-, hmatch⟩
  have h1 := hmatch 1 (by omega)
  have hu := isBochnerHm_periodicSeamJumpCurve 1
  have hw : ContinuousOn (fun t : ℝ ↦ 1 - 2 * t) (Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have heq := hu.eqOn_bochnerTimeDeriv_of_continuousOn_ae_eq zero_lt_one (k := 1) (le_refl 1) hw
    periodicSeamJumpCurve_deriv1_ae
  rw [heq ⟨le_rfl, zero_le_one⟩, heq ⟨zero_le_one, le_rfl⟩] at h1
  norm_num at h1

/-- The third weak time derivative of `periodicSeamJumpCurve` on `(0, 1)` has `H^0` norm `0`. -/
theorem bochnerHmNorm_deriv_three_periodicSeamJumpCurve_eq_zero :
    bochnerHmNorm 0 0 1 (bochnerTimeDeriv 3 0 1 periodicSeamJumpCurve) = 0 := by
  have hu := isBochnerHm_periodicSeamJumpCurve 3
  have hae : bochnerTimeDeriv 3 0 1 periodicSeamJumpCurve =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    have hae2 : bochnerTimeDeriv 2 0 1 periodicSeamJumpCurve =ᵐ[volume.restrict (Ioo 0 1)]
        fun _ : ℝ ↦ (-2 : ℝ) := by
      have h_weak := (hu.hasWeakLineDerivOn_bochnerTimeDeriv zero_lt_one (k := 1)
        (by omega)).congr_ae periodicSeamJumpCurve_deriv1_ae
      have h_lin : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (fun t : ℝ ↦ 1 - 2 * t) (fun _ : ℝ ↦ (-2 : ℝ)) 1 := by
        refine hasWeakLineDerivOn_of_hasLineDerivAt
          ((continuous_const.sub (continuous_const.mul
            continuous_id)).continuousOn.locallyIntegrableOn measurableSet_Ioo)
          (continuousOn_const.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ ?_
        have hd : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
          have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)
          have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - fun y : ℝ ↦ 2 * id y) = fun t : ℝ ↦ 1 - 2 * t := by
            funext t; simp
          have hval : (0 - 2 * 1 : ℝ) = -2 := by norm_num
          rwa [hfn, hval] at h
        simpa using hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
      exact h_weak.ae_eq h_lin
    have h_weak3 := (hu.hasWeakLineDerivOn_bochnerTimeDeriv zero_lt_one (k := 2)
      (by omega)).congr_ae hae2
    exact h_weak3.ae_eq (hasWeakLineDerivOn_const (-2 : ℝ))
  rw [bochnerHmNorm_zero]
  have h0 : ∫ t in Ioo (0 : ℝ) 1, ‖bochnerTimeDeriv 3 0 1 periodicSeamJumpCurve t‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with t ht
    simp [ht]
  rw [h0, Real.sqrt_zero]

/-- Explicit numerical failure of the periodic grid bound at order `k = 3`, grid `M = 4` for
`periodicSeamJumpCurve`. -/
theorem lt_sqrt_sum_sq_bochnerGridBackwardDiff_periodicSeamJumpCurve :
    let τ : ℝ := 1 / 4
    let f_grid := fun j : ℤ ↦ periodicSeamJumpCurve (j * τ)
    bochnerHmNorm 0 0 1 (bochnerTimeDeriv 3 0 1 periodicSeamJumpCurve) <
      Real.sqrt (τ * ∑ n ∈ Finset.Icc 1 4,
        ‖bochnerGridBackwardDiff τ 3 f_grid (n : ℤ)‖ ^ 2) := by
  intro τ f_grid
  rw [bochnerHmNorm_deriv_three_periodicSeamJumpCurve_eq_zero]
  refine Real.sqrt_pos.2 ?_
  have hτ : 0 < τ := by norm_num [τ]
  refine mul_pos hτ ?_
  have hterm : 0 < ‖bochnerGridBackwardDiff τ 3 f_grid (1 : ℤ)‖ ^ 2 := by
    have h1 : bochnerGridBackwardDiff τ 3 f_grid 1 = 32 := by
      have fm2 : f_grid (-2) = 1 / 4 := by norm_num [f_grid, periodicSeamJumpCurve, τ]
      have fm1 : f_grid (-1) = 3 / 16 := by
        have hfr : Int.fract (-1 / 4 : ℝ) = 3 / 4 := by
          rw [show (-1 / 4 : ℝ) = (3 / 4 : ℝ) + (-1 : ℤ) by norm_num, Int.fract_add_intCast]
          norm_num [Int.fract_eq_self]
        norm_num [f_grid, periodicSeamJumpCurve, τ, hfr]
      have f0 : f_grid 0 = 0 := by norm_num [f_grid, periodicSeamJumpCurve, τ]
      have f1 : f_grid 1 = 3 / 16 := by
        have hfr : Int.fract (1 / 4 : ℝ) = 1 / 4 := Int.fract_eq_self.2 (by norm_num)
        norm_num [f_grid, periodicSeamJumpCurve, τ, hfr]
      simp only [bochnerGridBackwardDiff_succ, bochnerGridBackwardDiff_zero, smul_eq_mul]
      norm_num
      rw [f1, f0, fm1, fm2]
      norm_num [τ]
    rw [h1]
    norm_num
  have hsingle : ‖bochnerGridBackwardDiff τ 3 f_grid (1 : ℤ)‖ ^ 2 ≤
      ∑ n ∈ (Finset.Icc 1 4 : Finset ℤ), ‖bochnerGridBackwardDiff τ 3 f_grid n‖ ^ 2 :=
    Finset.single_le_sum (f := fun n : ℤ ↦ ‖bochnerGridBackwardDiff τ 3 f_grid n‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  linarith

end Witnesses

end BochnerSobolev
