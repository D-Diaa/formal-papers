module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.Campanato

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Dyadic Campanato Telescoping and Poisson / Heat Kernel Tail Integrability

This module proves dyadic ball-average telescoping bounds and global Poisson and heat kernel
integrability for `f ∈ ℒ_{2, n + 2α}(E)` (`α < 1`), together with `[Nontrivial]` witnesses.

## Main declarations

* `MeasureTheory.setAverage_abs_sub_ball_le_of_memSquareCampanato`,
  `MeasureTheory.abs_setAverage_ball_sub_setAverage_ball_two_mul_le`,
  `MeasureTheory.abs_setAverage_ball_sub_setAverage_ball_two_pow_le`,
  `MeasureTheory.integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato`,
  `MeasureTheory.integrable_poissonKernel_mul_of_memSquareCampanato`,
  `MeasureTheory.integrable_heatKernel_mul_of_memSquareCampanato`.
* `MeasureTheory.exists_nontrivial_memSquareCampanato`,
  `MeasureTheory.exists_locallyIntegrable_not_memSquareCampanato`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Dyadic Campanato telescoping and Poisson / heat tail integrability
(`prop:uhc-campanato-dyadic`) -/

section DyadicAndTails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mean oscillation on open balls** from `MemSquareCampanato`. -/
theorem setAverage_abs_sub_ball_le_of_memSquareCampanato [Nontrivial E] {α : ℝ} {f : E → ℝ}
    (hf : MemSquareCampanato α f) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x₀ r, |f y - ⨍ z in ball x₀ r, f z| ≤
      (squareCampanatoSeminorm α f).toReal / Real.sqrt (volume.real (ball (0 : E) 1)) * r ^ α := by
  have hω_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hrest : (volume : Measure E).restrict (ball x₀ r) = volume.restrict (closedBall x₀ r) :=
    Measure.restrict_congr_set (ball_ae_eq_closedBall x₀ r)
  have hω_eq : volume.real (closedBall (0 : E) 1) = volume.real (ball (0 : E) 1) := by
    simp only [measureReal_def, measure_congr (ball_ae_eq_closedBall (0 : E) 1)]
  have hM : TauCeti.MeasureTheory.campanatoSeminormPow (volume : Measure E) Set.univ 2
      ((finrank ℝ E : ℝ) + 2 * α) f ≤ (squareCampanatoSeminorm α f ^ 2).toNNReal := by
    rw [← squareCampanatoSeminorm_sq]
    exact (ENNReal.coe_toNNReal (ENNReal.pow_ne_top hf.2.ne)).ge
  have hstep := TauCeti.MeasureTheory.setAverage_norm_sub_le_of_campanatoSeminormPow_le
    (μ := (volume : Measure E)) (Ω := Set.univ) (p := 2) (c := 1) (f := f)
    (M := (squareCampanatoSeminorm α f ^ 2).toNNReal) one_le_two one_pos hM (mem_univ x₀) hr
    (by simp)
  simp only [Measure.restrict_univ, Real.norm_eq_abs, NNReal.coe_one, one_mul, hω_eq,
    ← hrest] at hstep
  refine hstep.trans_eq ?_
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_pow, Real.div_rpow (sq_nonneg _) hω_pos.le,
    ← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- **One-step dyadic average difference** for `f ∈ ℒ_{2, n + 2α}(E)`. -/
theorem abs_setAverage_ball_sub_setAverage_ball_two_mul_le [Nontrivial E] {α : ℝ} {f : E → ℝ}
    (hf : MemSquareCampanato α f) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    |(⨍ z in ball x₀ (2 * r), f z) - ⨍ z in ball x₀ r, f z| ≤
      2 ^ (finrank ℝ E) * ((squareCampanatoSeminorm α f).toReal /
        Real.sqrt (volume.real (ball (0 : E) 1))) * (2 * r) ^ α := by
  have hfi : IntegrableOn f (ball x₀ (2 * r)) volume :=
    (hf.1.integrableOn_isCompact (isCompact_closedBall x₀ (2 * r))).mono_set ball_subset_closedBall
  have hle := TauCeti.norm_setAverage_sub_le_of_subset (μ := (volume : Measure E))
    (ball_subset_ball (by linarith : r ≤ 2 * r))
    (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne hfi (⨍ z in ball x₀ (2 * r), f z)
  rw [Real.norm_eq_abs, abs_sub_comm] at hle
  have hratio : volume.real (ball x₀ (2 * r)) / volume.real (ball x₀ r) =
      (2 : ℝ) ^ (finrank ℝ E) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x₀ (by positivity),
      Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
    have hω : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    field_simp
  rw [hratio] at hle
  calc |(⨍ z in ball x₀ (2 * r), f z) - ⨍ z in ball x₀ r, f z|
    _ ≤ 2 ^ (finrank ℝ E) * ⨍ y in ball x₀ (2 * r), |f y - ⨍ z in ball x₀ (2 * r), f z| := by
        simpa only [Real.norm_eq_abs] using hle
    _ ≤ 2 ^ (finrank ℝ E) * (((squareCampanatoSeminorm α f).toReal /
          Real.sqrt (volume.real (ball (0 : E) 1))) * (2 * r) ^ α) :=
        mul_le_mul_of_nonneg_left
          (setAverage_abs_sub_ball_le_of_memSquareCampanato hf x₀ (by positivity)) (by positivity)
    _ = 2 ^ (finrank ℝ E) * ((squareCampanatoSeminorm α f).toReal /
          Real.sqrt (volume.real (ball (0 : E) 1))) * (2 * r) ^ α := by ring

/-- **Dyadic telescoping of ball averages** for `f ∈ ℒ_{2, n + 2α}(E)`. -/
theorem abs_setAverage_ball_sub_setAverage_ball_two_pow_le [Nontrivial E] {α : ℝ} {f : E → ℝ}
    (hf : MemSquareCampanato α f) (x₀ : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    |(⨍ z in ball x₀ ((2 : ℝ) ^ k * r), f z) - ⨍ z in ball x₀ r, f z| ≤
      2 ^ (finrank ℝ E) * ((squareCampanatoSeminorm α f).toReal /
        Real.sqrt (volume.real (ball (0 : E) 1))) *
          ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1) * r) ^ α := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_setAverage_ball_sub_setAverage_ball_two_mul_le hf x₀
      (r := (2 : ℝ) ^ k * r) (by positivity)
    rw [show (2 : ℝ) * ((2 : ℝ) ^ k * r) = (2 : ℝ) ^ (k + 1) * r by ring] at hstep
    rw [Finset.sum_range_succ, mul_add]
    linarith [abs_sub_le (⨍ z in ball x₀ ((2 : ℝ) ^ (k + 1) * r), f z)
      (⨍ z in ball x₀ ((2 : ℝ) ^ k * r), f z) (⨍ z in ball x₀ r, f z)]

/-- **Global weighted `L¹` tail integrability for `ℒ_{2, n + 2α}` (`α < 1`)**: every
`f ∈ ℒ_{2, n + 2α}(E)` satisfies `∫_E (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞`. -/
theorem integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato [Nontrivial E] {α : ℝ}
    (hα : α < 1) {f : E → ℝ} (hf : MemSquareCampanato α f) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  set C_f : ℝ := (squareCampanatoSeminorm α f).toReal / Real.sqrt (volume.real (ball (0 : E) 1))
  have hCf : 0 ≤ C_f := by positivity
  set c₀ : ℝ := ⨍ z in ball (0 : E) 1, f z
  have hwt_meas : AEStronglyMeasurable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume :=
    ((continuous_const.add continuous_norm).aestronglyMeasurable.aemeasurable.pow_const
      (-(n + 1))).aestronglyMeasurable
  have hwt_int : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
    have hjp : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(n + 1) / 2)) volume := by
      simpa only [one_pow] using
        TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) one_ne_zero (lt_add_one n)
    refine hjp.mono' hwt_meas (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (1 + ‖y‖) ^ (-(n + 1)) = ((1 + ‖y‖) ^ 2) ^ (-(n + 1) / 2) := by
      rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y]) (by linarith)
  have htail_fin : ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|) < ⊤ := by
    set A : ℕ → Set E := fun k ↦
      if k = 0 then ball (0 : E) 1
      else ball (0 : E) ((2 : ℝ) ^ k) \ ball (0 : E) ((2 : ℝ) ^ (k - 1))
    have hcover : (Set.univ : Set E) ⊆ ⋃ k : ℕ, A k := fun y _ ↦ by
      by_cases hy : ‖y‖ < 1
      · exact mem_iUnion.mpr ⟨0, by simpa [A, mem_ball_zero_iff] using hy⟩
      · obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
        have hex : ∃ k : ℕ, ‖y‖ < (2 : ℝ) ^ k :=
          ⟨m, hm.trans_le (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)⟩
        let k := Nat.find hex
        have hk : ‖y‖ < (2 : ℝ) ^ k := Nat.find_spec hex
        have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk; linarith [not_lt.mp hy]
        have hkmin : (2 : ℝ) ^ (k - 1) ≤ ‖y‖ := le_of_not_gt
          (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos))
        exact mem_iUnion.mpr ⟨k, by
          simp only [A, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), Set.mem_sdiff,
            mem_ball_zero_iff, not_lt]; exact ⟨hk, hkmin⟩⟩
    have hball_int (k : ℕ) :
        ∫⁻ y in ball (0 : E) ((2 : ℝ) ^ k), ENNReal.ofReal |f y - c₀| ≤
          ENNReal.ofReal (volume.real (ball (0 : E) 1) * (2 : ℝ) ^ (k * n) *
            (C_f * ((2 : ℝ) ^ k) ^ α +
              2 ^ (finrank ℝ E) * C_f * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α)) := by
      set R : ℝ := (2 : ℝ) ^ k
      have hR : 0 < R := by positivity
      have hfi : IntegrableOn f (ball (0 : E) R) volume :=
        (hf.1.integrableOn_isCompact (isCompact_closedBall (0 : E) R)).mono_set
          ball_subset_closedBall
      have hfc0 : IntegrableOn (fun y ↦ |f y - c₀|) (ball (0 : E) R) volume :=
        (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
      rw [← ofReal_integral_eq_lintegral_ofReal hfc0 (.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvolR : volume.real (ball (0 : E) R) =
          volume.real (ball (0 : E) 1) * (2 : ℝ) ^ (k * n) := by
        rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 hR, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ← measureReal_def, mul_comm, ← Real.rpow_natCast R]
        dsimp only [R, n]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
      set cR : ℝ := ⨍ z in ball (0 : E) R, f z
      have hvol_pos : 0 < volume.real (ball (0 : E) R) :=
        ENNReal.toReal_pos (measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne
      have hfcR : IntegrableOn (fun y ↦ |f y - cR|) (ball (0 : E) R) volume :=
        (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
      have hint_le : ∫ y in ball (0 : E) R, |f y - c₀| ≤
          (∫ y in ball (0 : E) R, |f y - cR|) + volume.real (ball (0 : E) R) * |cR - c₀| :=
        (integral_mono hfc0 (hfcR.add (integrableOn_const measure_ball_lt_top.ne))
          (fun _ ↦ abs_sub_le _ _ _)).trans_eq <| by
          change (∫ y in ball (0 : E) R, |f y - cR| + |cR - c₀|) = _
          rw [integral_add hfcR (integrableOn_const measure_ball_lt_top.ne),
            setIntegral_const, smul_eq_mul]
      have hosc : ∫ y in ball (0 : E) R, |f y - cR| ≤
          volume.real (ball (0 : E) R) * (C_f * R ^ α) := by
        have h := setAverage_abs_sub_ball_le_of_memSquareCampanato hf (0 : E) hR
        rwa [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos] at h
      have htele : |cR - c₀| ≤
          2 ^ (finrank ℝ E) * C_f * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α := by
        simpa only [mul_one] using
          abs_setAverage_ball_sub_setAverage_ball_two_pow_le hf (0 : E) one_pos k
      have hmul := mul_le_mul_of_nonneg_left htele hvol_pos.le
      rw [hvolR] at hosc hmul hint_le; linarith
    set θ : ℝ := (max α 0 + 1) / 2 with hθ_def
    have hθ_gt_α : α < θ := by linarith [le_max_left α (0 : ℝ), max_lt hα zero_lt_one, hθ_def]
    have hθ_lt_1 : θ < 1 := by linarith [max_lt hα zero_lt_one, hθ_def]
    have hθ_pos : 0 < θ := by linarith [le_max_right α (0 : ℝ), hθ_def]
    set q : ℝ := (2 : ℝ) ^ (-θ)
    have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hden_pos : 0 < 1 - q := sub_pos.mpr hq1
    have hsum_le (k : ℕ) : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α ≤
        ((2 : ℝ) ^ α / (1 - q)) * ((2 : ℝ) ^ θ) ^ k := by
      have hterm_le : ∀ j ∈ Finset.range k,
          ((2 : ℝ) ^ (j + 1)) ^ α ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ θ) ^ k * q ^ (k - j) := fun j hj ↦ by
        have hjk : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
        have h1 : ((2 : ℝ) ^ (j + 1)) ^ α = (2 : ℝ) ^ α * (2 : ℝ) ^ ((j : ℝ) * α) := by
          rw [pow_succ', Real.mul_rpow zero_le_two (by positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two]
        have h3 : (2 : ℝ) ^ ((j : ℝ) * α) ≤ ((2 : ℝ) ^ θ) ^ k * q ^ (k - j) := by
          dsimp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ θ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-θ)) (k - j), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos, Nat.cast_sub hjk]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [show θ * (k : ℝ) + -θ * ((k : ℝ) - j) = (j : ℝ) * θ by ring]
          exact mul_le_mul_of_nonneg_left hθ_gt_α.le (Nat.cast_nonneg j)
        rw [h1, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α
        _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ θ) ^ k * ∑ j ∈ Finset.range k, q ^ (k - j) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
        _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ θ) ^ k * (1 - q)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ j ∈ Finset.range k, q ^ (k - j) = ∑ m ∈ Finset.Icc 1 k, q ^ m :=
              Finset.sum_bij (fun j _ ↦ k - j)
                (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_range.mp hj),
                  Nat.sub_le k j⟩)
                (fun _ hj₁ _ hj₂ _ ↦ by
                  have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
                (fun m hm ↦ ⟨k - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
                  by have := Finset.mem_Icc.mp hm; omega⟩) (fun _ _ ↦ rfl)
            have hgeom :
                ∑ j ∈ Finset.range k, q ^ (k - j) ≤ ∑ m ∈ Finset.range (k + 1), q ^ m := by
              rw [hbij]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
                (by linarith [(Finset.mem_Icc.mp hm).2])) (fun _ _ _ ↦ by positivity)
            refine hgeom.trans ?_
            rw [geom_sum_eq hq1.ne, inv_eq_one_div,
              show (q ^ (k + 1) - 1) / (q - 1) = (1 - q ^ (k + 1)) / (1 - q) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring]
            exact div_le_div_of_nonneg_right
              (by linarith [pow_nonneg (by positivity : 0 ≤ q) (k + 1)]) hden_pos.le
        _ = ((2 : ℝ) ^ α / (1 - q)) * ((2 : ℝ) ^ θ) ^ k := by ring
    set K : ℝ := (2 : ℝ) ^ (n + 1) * volume.real (ball (0 : E) 1) *
      (C_f + 2 ^ (finrank ℝ E) * C_f * ((2 : ℝ) ^ α / (1 - q)))
    have hpiece (k : ℕ) : ∫⁻ y in A k, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|) ≤
        ENNReal.ofReal (K * ((2 : ℝ) ^ (θ - 1)) ^ k) := by
      have hwt_k : ∀ y ∈ A k, (1 + ‖y‖) ^ (-(n + 1)) ≤
          (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1))) := fun y hy ↦ by
        by_cases hk : k = 0
        · subst hk
          simpa using (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
            (by linarith : -(n + 1) ≤ 0)).trans (Real.one_le_rpow one_le_two (by positivity))
        · simp only [A, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Set.mem_sdiff,
            mem_ball_zero_iff, not_lt] at hy
          calc (1 + ‖y‖) ^ (-(n + 1))
            _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (-(n + 1)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hy.2]) (by linarith)
            _ = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1))) := by
                rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_add two_pos, Nat.cast_sub (Nat.pos_of_ne_zero hk), Nat.cast_one]
                congr 1; ring
      have hAsub : A k ⊆ ball (0 : E) ((2 : ℝ) ^ k) := by
        by_cases hk : k = 0 <;> simp [A, hk, sdiff_subset]
      have hAmeas : MeasurableSet (A k) := by
        by_cases hk : k = 0 <;> simp [A, hk, measurableSet_ball, measurableSet_ball.diff]
      calc ∫⁻ y in A k, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1)))) *
              ∫⁻ y in ball (0 : E) ((2 : ℝ) ^ k), ENNReal.ofReal |f y - c₀| := by
            calc ∫⁻ y in A k, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|)
              _ ≤ ∫⁻ y in A k, ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1)))) *
                    ENNReal.ofReal |f y - c₀| := setLIntegral_mono' hAmeas fun y hy ↦ by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  exact ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_right (hwt_k y hy) (abs_nonneg _))
              _ = ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1)))) *
                    ∫⁻ y in A k, ENNReal.ofReal |f y - c₀| :=
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
              _ ≤ _ := mul_le_mul_right (lintegral_mono_set hAsub) _
        _ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ (θ - 1)) ^ k) := by
            refine (mul_le_mul_right (hball_int k) _).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_α : ((2 : ℝ) ^ k) ^ α ≤ ((2 : ℝ) ^ θ) ^ k := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast ((2 : ℝ) ^ θ) k, ← Real.rpow_mul zero_le_two]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two
                (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
            have hbr : C_f * ((2 : ℝ) ^ k) ^ α +
                  2 ^ (finrank ℝ E) * C_f * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α ≤
                (C_f + 2 ^ (finrank ℝ E) * C_f * ((2 : ℝ) ^ α / (1 - q))) * ((2 : ℝ) ^ θ) ^ k := by
              linarith [mul_le_mul_of_nonneg_left hpow_α hCf,
                mul_le_mul_of_nonneg_left (hsum_le k) (by positivity : 0 ≤ 2 ^ (finrank ℝ E) * C_f)]
            have hpow_comb : (2 : ℝ) ^ (-(k * (n + 1))) * (2 : ℝ) ^ (k * n) * ((2 : ℝ) ^ θ) ^ k =
                ((2 : ℝ) ^ (θ - 1)) ^ k := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ θ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
            calc (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1))) *
                  (volume.real (ball (0 : E) 1) * (2 : ℝ) ^ (k * n) *
                    (C_f * ((2 : ℝ) ^ k) ^ α +
                      2 ^ (finrank ℝ E) * C_f * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1)) ^ α))
              _ ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-(k * (n + 1))) *
                    (volume.real (ball (0 : E) 1) * (2 : ℝ) ^ (k * n) *
                      ((C_f + 2 ^ (finrank ℝ E) * C_f * ((2 : ℝ) ^ α / (1 - q))) *
                        ((2 : ℝ) ^ θ) ^ k)) := by gcongr
              _ = K * ((2 : ℝ) ^ (θ - 1)) ^ k := by
                  rw [← hpow_comb]; dsimp only [K]; ring
    have hsumm : Summable (fun k : ℕ ↦ K * ((2 : ℝ) ^ (θ - 1)) ^ k) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left K
    calc ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|)
      _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal ((1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|) := by
          simpa using (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (K * ((2 : ℝ) ^ (θ - 1)) ^ k) := tsum_le_tsum hpiece
      _ = ENNReal.ofReal (∑' k : ℕ, K * ((2 : ℝ) ^ (θ - 1)) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsub_int : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀|) volume :=
    ⟨hwt_meas.mul ((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.congr
      (.of_forall fun _ ↦ Real.norm_eq_abs _)),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).mpr htail_fin⟩
  have hmeas : AEStronglyMeasurable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |f y|) volume :=
    hwt_meas.mul (hf.1.aestronglyMeasurable.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
  refine (hsub_int.add (hwt_int.mul_const |c₀|)).mono' hmeas (.of_forall fun y ↦ ?_)
  change ‖(1 + ‖y‖) ^ (-(n + 1)) * |f y|‖ ≤
    (1 + ‖y‖) ^ (-(n + 1)) * |f y - c₀| + (1 + ‖y‖) ^ (-(n + 1)) * |c₀|
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : |f y| ≤ |f y - c₀| + |c₀| := by
    simpa only [sub_add_cancel] using abs_add_le (f y - c₀) c₀
  nlinarith [Real.rpow_nonneg (show 0 ≤ 1 + ‖y‖ by positivity) (-(n + 1))]

/-- **Global integrability of the Poisson extension** for `f ∈ ℒ_{2, n + 2α}(E)` (`α < 1`). -/
theorem integrable_poissonKernel_mul_of_memSquareCampanato [Nontrivial E] {α : ℝ} (hα : α < 1)
    {f : E → ℝ} (hf : MemSquareCampanato α f) (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hbase := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα hf
  set K_p : ℝ := Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2)) * t
  have hKp : 0 < K_p := by
    have hΓ : 0 < Real.Gamma ((n + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hπ : 0 < Real.pi ^ (-((n + 1) / 2)) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  set M : ℝ := (1 + ‖x‖ + t) / min t 1
  have hM : 0 < M := by positivity
  have hdom : ∀ y : E, ‖poissonKernel t (x - y) * f y‖ ≤
      (K_p * (2 * M ^ 2) ^ ((n + 1) / 2)) * ((1 + ‖y‖) ^ (-(n + 1)) * |f y|) := fun y ↦ by
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos ht _).le, Real.norm_eq_abs,
      poissonKernel_def, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1y : 1 + ‖y‖ ≤ M * (‖x - y‖ + t) := by
      have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_sub_add y x
      have hmin_pos : 0 < min t 1 := lt_min ht one_pos
      have hM_ge_1 : 1 ≤ M := by
        rw [one_le_div hmin_pos]; linarith [min_le_right t 1, norm_nonneg x]
      have hMt : 1 + ‖x‖ ≤ M * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
        nlinarith [min_le_left t 1, norm_nonneg x]
      nlinarith [norm_nonneg (x - y)]
    have hsq : (1 + ‖y‖) ^ 2 ≤ (2 * M ^ 2) * (‖x - y‖ ^ 2 + t ^ 2) := by
      have hcs : (‖x - y‖ + t) ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + t ^ 2) := by
        nlinarith [sq_nonneg (‖x - y‖ - t)]
      calc (1 + ‖y‖) ^ 2 ≤ (M * (‖x - y‖ + t)) ^ 2 := pow_le_pow_left₀ (by positivity) h1y 2
        _ = M ^ 2 * (‖x - y‖ + t) ^ 2 := mul_pow _ _ 2
        _ ≤ M ^ 2 * (2 * (‖x - y‖ ^ 2 + t ^ 2)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ = (2 * M ^ 2) * (‖x - y‖ ^ 2 + t ^ 2) := by ring
    have hrpow : (‖x - y‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2)) ≤
        (2 * M ^ 2) ^ ((n + 1) / 2) * (1 + ‖y‖) ^ (-(n + 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity)
        (show (2 * M ^ 2)⁻¹ * (1 + ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 + t ^ 2 by
          rw [inv_mul_le_iff₀ (by positivity)]; exact hsq)
        (by linarith : -((n + 1) / 2) ≤ 0)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast (1 + ‖y‖) 2,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have hstep := mul_le_mul_of_nonneg_left hrpow hKp.le
    dsimp only [K_p, n] at hstep ⊢
    linarith
  have hmeas : AEStronglyMeasurable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
    have hp_cont : Continuous (fun y : E ↦ poissonKernel t (x - y)) := by
      rw [show (fun y : E ↦ poissonKernel t (x - y)) = fun y ↦
          K_p * (‖x - y‖ ^ 2 + t ^ 2) ^ (-((n + 1) / 2)) from funext fun y ↦ poissonKernel_def t _]
      exact continuous_const.mul (((continuous_const.sub continuous_id).norm.pow 2 |>.add
        continuous_const).rpow_const fun y ↦ Or.inl (by positivity : ‖x - y‖ ^ 2 + t ^ 2 ≠ 0))
    exact hp_cont.aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  exact (hbase.const_mul (K_p * (2 * M ^ 2) ^ ((n + 1) / 2))).mono' hmeas (.of_forall hdom)

/-- **Global integrability of the heat extension** for `f ∈ ℒ_{2, n + 2α}(E)` (`α < 1`). -/
theorem integrable_heatKernel_mul_of_memSquareCampanato [Nontrivial E] {α : ℝ} (hα : α < 1)
    {f : E → ℝ} (hf : MemSquareCampanato α f) (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * f y) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hbase := integrable_poissonKernel_mul_of_memSquareCampanato hα hf x one_pos
  set c_h : ℝ := (4 * Real.pi * t) ^ (-(n / 2))
  set c_p : ℝ := Real.Gamma ((n + 1) / 2) * Real.pi ^ (-((n + 1) / 2))
  have hcp : 0 < c_p := by
    have hΓ : 0 < Real.Gamma ((n + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hπ : 0 < Real.pi ^ (-((n + 1) / 2)) := Real.rpow_pos_of_pos Real.pi_pos _
    positivity
  set m : ℕ := finrank ℝ E + 1
  have hexp_bound (u : ℝ) (hu : 0 ≤ u) :
      (u + 1) ^ ((n + 1) / 2) * Real.exp (-(u / (4 * t))) ≤
        (1 + 4 * t) ^ m * (m.factorial : ℝ) := by
    have hpow_le : (u + 1) ^ ((n + 1) / 2) ≤ (u + 1) ^ m := by
      rw [← Real.rpow_natCast (u + 1) m]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hm : (m : ℝ) = n + 1 := by simp [m, n]
      linarith
    by_cases hu1 : u ≤ 4 * t
    · have h1 : (u + 1) ^ m ≤ (1 + 4 * t) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have h2 : Real.exp (-(u / (4 * t))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
      have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
      calc (u + 1) ^ ((n + 1) / 2) * Real.exp (-(u / (4 * t)))
        _ ≤ (u + 1) ^ m * 1 := mul_le_mul hpow_le h2 (Real.exp_pos _).le (by positivity)
        _ ≤ (1 + 4 * t) ^ m * (m.factorial : ℝ) := by
            nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + 4 * t) m]
    · have hu1' : 4 * t < u := lt_of_not_ge hu1
      have h1 : u + 1 ≤ (1 + 4 * t) * (u / (4 * t)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      have h2 : (u + 1) ^ m ≤ (1 + 4 * t) ^ m * (u / (4 * t)) ^ m :=
        mul_pow (1 + 4 * t) (u / (4 * t)) m ▸ pow_le_pow_left₀ (by positivity) h1 m
      have h3 : (u / (4 * t)) ^ m * Real.exp (-(u / (4 * t))) ≤ (m.factorial : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
          (Real.pow_div_factorial_le_exp (u / (4 * t)) (by positivity) m)]
      calc (u + 1) ^ ((n + 1) / 2) * Real.exp (-(u / (4 * t)))
        _ ≤ (u + 1) ^ m * Real.exp (-(u / (4 * t))) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ ≤ (1 + 4 * t) ^ m * ((u / (4 * t)) ^ m * Real.exp (-(u / (4 * t)))) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ (1 + 4 * t) ^ m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  set C : ℝ := c_h * ((1 + 4 * t) ^ m * (m.factorial : ℝ)) / c_p
  have hdom (y : E) : ‖TauCeti.heatKernel t (x - y) * f y‖ ≤
      C * ‖poissonKernel 1 (x - y) * f y‖ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le,
      Real.norm_of_nonneg (poissonKernel_pos one_pos _).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [TauCeti.heatKernel_apply, poissonKernel_def, mul_one, one_pow]
    have hlhs : (4 * Real.pi * t) ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (4 * t)) = c_h * Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) := by
      dsimp only [c_h, n]; rw [neg_div, neg_div]
    have hrhs : C * (Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) *
        Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) *
        (‖x - y‖ ^ 2 + 1) ^ (-(((finrank ℝ E : ℝ) + 1) / 2))) =
        c_h * ((1 + 4 * t) ^ m * (m.factorial : ℝ)) / (‖x - y‖ ^ 2 + 1) ^ ((n + 1) / 2) := by
      change C * (c_p * (‖x - y‖ ^ 2 + 1) ^ (-((n + 1) / 2))) = _
      rw [Real.rpow_neg (by positivity) ((n + 1) / 2),
        show C = c_h * ((1 + 4 * t) ^ m * (m.factorial : ℝ)) / c_p from rfl]
      field_simp [hcp.ne', (Real.rpow_pos_of_pos (show 0 < ‖x - y‖ ^ 2 + 1 by positivity) _).ne']
    rw [hlhs, hrhs, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    calc c_h * Real.exp (-(‖x - y‖ ^ 2 / (4 * t))) * (‖x - y‖ ^ 2 + 1) ^ ((n + 1) / 2)
      _ = c_h * ((‖x - y‖ ^ 2 + 1) ^ ((n + 1) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (4 * t)))) := by ring
      _ ≤ c_h * ((1 + 4 * t) ^ m * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hexp_bound (‖x - y‖ ^ 2) (sq_nonneg _)) (by positivity)
  have hmeas : AEStronglyMeasurable (fun y : E ↦ TauCeti.heatKernel t (x - y) * f y) volume :=
    ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  exact (hbase.norm.const_mul C).mono' hmeas (.of_forall hdom)

end DyadicAndTails

/-! ### Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- Non-vacuity witness: there exists a function in `ℒ_{2, 2}(ℝ¹)` with strictly positive
finite Campanato seminorm. -/
theorem exists_nontrivial_memSquareCampanato :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      MemSquareCampanato (1 / 2 : ℝ) f ∧ 0 < squareCampanatoSeminorm (1 / 2 : ℝ) f := by
  obtain ⟨f, hmem, hnot⟩ := exists_memSquareCampanato_not_memSquareCampanato
    (E := EuclideanSpace ℝ (Fin 1)) (α := (1 / 2 : ℝ)) (β := 0)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, hmem, pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩
  obtain ⟨c, hc⟩ := ae_eq_const_of_squareCampanatoSeminorm_eq_zero hmem.1 h0
  exact hnot ((memSquareCampanato_const 0 c).congr_ae hc.symm)

/-- Non-tautology witness: there exists a locally integrable function on `ℝ¹` outside `ℒ_{2, 1}`. -/
theorem exists_locallyIntegrable_not_memSquareCampanato :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      LocallyIntegrable f volume ∧ ¬ MemSquareCampanato (0 : ℝ) f := by
  obtain ⟨f, hmem, hnot⟩ := exists_memSquareCampanato_not_memSquareCampanato
    (E := EuclideanSpace ℝ (Fin 1)) (α := (1 / 2 : ℝ)) (β := 0)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f, hmem.1, hnot⟩

end Witnesses

end MeasureTheory
