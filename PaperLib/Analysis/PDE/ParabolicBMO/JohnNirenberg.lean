module

public import PaperLib.Analysis.PDE.ParabolicBMO.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# The Parabolic John–Nirenberg Inequality

This module proves the **Parabolic John–Nirenberg Inequality** and exponential integrability on
backward parabolic cylinders in `(0, ∞) × ℝ^d` and `ℝ × ℝ^d` for functions of bounded symmetric
parabolic mean oscillation, entirely in Lean with standard axioms.

The proof proceeds in three stages:
1. **Dyadic Calderón–Zygmund stopping-time iteration on `ParabolicPoint (Fin d)`**: at height `2M`,
   the maximal parabolic dyadic boxes (`parabolicCZBoxes`) of `1_{Q₀} ‖g - g_{Q₀}‖ₑ` lie inside
   `Q₀`, cover at most half its volume, and have averages within `2 ^ (d + 3) * M` of `g_{Q₀}`
   while bounding `‖g - g_{Q₀}‖ₑ ≤ 2M` almost everywhere off the stopping boxes. Iterating halves
   the superlevel measure at every step of `2 ^ (d + 3) * M`.
2. **Anisotropic parabolic cubes `P(a, c, h)` and forward-time cylinder embedding**: the
   anisotropic affine equivalence `(y, τ) ↦ (a₀ + 4 h₀^2 τ, c₀ - h₀ + 2 h₀ y)` identifies standard
   parabolic dyadic boxes inside `parabolicDyadicBox 0 (0, 0)` with dyadic parabolic subcubes
   `P(a', c', h') ⊆ P(a₀, c₀, h₀)`. Whenever `0 ≤ a'`, the open interior of `P(a', c', h')` embeds
   into `symParabolicCylinder (√(d + 2) * h') (a' + (d + 2) * h' ^ 2, c') ⊆ (0, ∞) × ℝ^d` with
   purely dimensional volume ratio `((d + 2) / 2) * (d + 2) ^ (d / 2)`.
3. **Transfer to backward parabolic cylinders**: for `r ^ 2 ≤ z₀.1`, the backward cylinder
   `backwardParabolicCylinder r z₀` lies inside `P(z₀.1 - r ^ 2, z₀.2, r)` (which has initial time
   `z₀.1 - r ^ 2 ≥ 0` and volume ratio at most `4 * d ^ (d / 2)`), yielding exponential superlevel
   decay and exponential integrability up to the boundary `z₀.1 = r ^ 2`.

## Main declarations

* `PaperLib.ParabolicBMO.parabolicCube`: half-open anisotropic parabolic cube
  `[a, a + 4 h ^ 2) × ∏ᵢ [cᵢ - h, cᵢ + h)`.
* `PaperLib.ParabolicBMO.parabolicJNConst`, `PaperLib.ParabolicBMO.parabolicJNExp`: explicit
  positive dimensional constants in the parabolic John–Nirenberg inequality.
* `PaperLib.ParabolicBMO.measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le`: the Parabolic
  John–Nirenberg Inequality on `(0, ∞) × ℝ^d`.
* `measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le_of_parabolicBMOSeminorm`:
  whole-space Parabolic John–Nirenberg Inequality on `ℝ × ℝ^d`.
* `PaperLib.ParabolicBMO.parabolicJNExpIntConst`,
  `PaperLib.ParabolicBMO.integrableOn_exp_mul_abs_sub_setAverage_backwardParabolicCylinder`,
  `PaperLib.ParabolicBMO.setAverage_exp_mul_abs_sub_setAverage_backwardParabolicCylinder_le`:
  exponential integrability on backward parabolic cylinders for `0 ≤ σ` with
  `σ * M ≤ parabolicJNExp d / 2`.
* `PaperLib.ParabolicBMO.parabolicBMOSeminorm_indicator_le_two`,
  `PaperLib.ParabolicBMO.one_half_le_parabolicBMOSeminorm_indicator_Ioi`,
  `PaperLib.ParabolicBMO.parabolicBMOSeminormOn_indicator_Ioo_inv_eq_top`,
  `PaperLib.ParabolicBMO.integrableOn_symParabolicCylinder_abs_rpow_neg_half`,
  `PaperLib.ParabolicBMO.parabolicBMOSeminormOn_abs_rpow_neg_half_eq_top`: positive and negative
  sharpness benchmarks for symmetric parabolic BMO.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE WithLp
open scoped ENNReal NNReal Topology

/-! ### Stage 1: Dyadic parabolic John–Nirenberg inequality on `ParabolicPoint` -/

section DyadicParabolicJN

variable {ι : Type*} [Fintype ι]

private theorem parabolicDyadicBox_subset_of_mem_parabolicCZBoxes_indicator
    {g : ParabolicPoint ι → ℝ≥0∞} {t : ℝ≥0∞} {q q₀ : ℤ × ((ι → ℤ) × ℤ)}
    (ht : ⨍⁻ z in parabolicDyadicBox q₀.1 q₀.2, g z ∂volume ≤ t)
    (hq : q ∈ parabolicCZBoxes ((parabolicDyadicBox q₀.1 q₀.2).indicator g) t) :
    parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox q₀.1 q₀.2 := by
  set Q₀ := parabolicDyadicBox q₀.1 q₀.2
  set Q := parabolicDyadicBox q.1 q.2
  have hlt : t < ⨍⁻ z in Q, Q₀.indicator g z ∂volume := by
    rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt
      (.inl (volume_parabolicDyadicBox_pos _ _).ne')
      (.inl (volume_parabolicDyadicBox_ne_top _ _))]
    exact mul_volume_lt_setLIntegral_of_mem_parabolicCZBoxes hq
  have hint : ⨍⁻ z in Q, Q₀.indicator g z ∂volume = (∫⁻ z in Q₀ ∩ Q, g z) / volume Q := by
    rw [setLAverage_eq, lintegral_indicator (measurableSet_parabolicDyadicBox q₀.1 q₀.2),
      Measure.restrict_restrict (measurableSet_parabolicDyadicBox q₀.1 q₀.2)]
  have hcases : Q ⊆ Q₀ ∨ Q₀ ⊆ Q ∨ Disjoint Q₀ Q := by
    rcases le_total q.1 q₀.1 with hle | hle
    · exact (parabolicDyadicBox_subset_or_disjoint hle q.2 q₀.2).imp_right fun hd ↦ .inr hd.symm
    · exact .inr (parabolicDyadicBox_subset_or_disjoint hle q₀.2 q.2)
  rcases hcases with hsub | hsub | hdisj
  · exact hsub
  · refine absurd hlt (not_lt.2 (hint ▸ ?_))
    rw [Set.inter_eq_left.2 hsub]
    exact (ENNReal.div_le_div_left (measure_mono hsub) _).trans (setLAverage_eq .. ▸ ht)
  · rw [hint, hdisj.inter_eq, Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.zero_div] at hlt
    exact absurd hlt not_lt_zero

private theorem exists_volume_lt_enorm_sub_setAverage_parabolicDyadicBox_le_tsum
    {g : ParabolicPoint ι → ℝ} {q₀ : ℤ × ((ι → ℤ) × ℤ)} {M : ℝ≥0}
    (hM0 : M ≠ 0) (hg : IntegrableOn g (parabolicDyadicBox q₀.1 q₀.2))
    (hMQ : ⨍⁻ z in parabolicDyadicBox q₀.1 q₀.2,
      ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖ₑ ∂volume ≤ M) (N : ℕ) :
    ∃ C : Set (ℤ × ((ι → ℤ) × ℤ)),
      (∀ q ∈ C, parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox q₀.1 q₀.2) ∧
      ∑' q : C, volume (parabolicDyadicBox q.1.1 q.1.2) ≤
        2⁻¹ * volume (parabolicDyadicBox q₀.1 q₀.2) ∧
      volume {z ∈ parabolicDyadicBox q₀.1 q₀.2 |
          2 ^ (Fintype.card ι + 3) * ↑(N + 1) * (M : ℝ≥0∞) <
            ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖ₑ} ≤
        ∑' q : C, volume {z ∈ parabolicDyadicBox q.1.1 q.1.2 |
          2 ^ (Fintype.card ι + 3) * N * (M : ℝ≥0∞) <
            ‖g z - ⨍ w in parabolicDyadicBox q.1.1 q.1.2, g w ∂volume‖ₑ} := by
  set Q := parabolicDyadicBox q₀.1 q₀.2
  set c := ⨍ w in Q, g w ∂volume
  set d := Fintype.card ι
  have hQ : MeasurableSet Q := measurableSet_parabolicDyadicBox q₀.1 q₀.2
  set u : ParabolicPoint ι → ℝ≥0∞ := Q.indicator fun z ↦ ‖g z - c‖ₑ
  set t : ℝ≥0∞ := 2 * M
  set C := parabolicCZBoxes u t
  have ht0 : t ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hM0)
  have hum : AEMeasurable u :=
    (aemeasurable_indicator_iff hQ).2 (hg.1.sub aestronglyMeasurable_const).eNorm
  have hu : ∫⁻ z, u z ≤ M * volume Q := by
    rw [lintegral_indicator hQ, ← measure_mul_setLAverage _ (volume_parabolicDyadicBox_ne_top _ _),
      mul_comm]
    gcongr
  have hu' : ∫⁻ z, u z ≠ ∞ :=
    (hu.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (volume_parabolicDyadicBox_ne_top _ _).lt_top)).ne
  have hsub : ∀ q ∈ C, parabolicDyadicBox q.1 q.2 ⊆ Q := fun q hq ↦
    parabolicDyadicBox_subset_of_mem_parabolicCZBoxes_indicator
      (hMQ.trans (le_mul_of_one_le_left' one_le_two)) hq
  have hvol : volume (⋃ q ∈ C, parabolicDyadicBox q.1 q.2) ≤ 2⁻¹ * volume Q := by
    set V := volume (⋃ q ∈ C, parabolicDyadicBox q.1 q.2)
    have h := (mul_volume_biUnion_parabolicCZBoxes_le (g := u) (t := t)).trans
      ((setLIntegral_le_lintegral _ _).trans hu)
    rw [show t * V = M * (2 * V) by ring] at h
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hM0) ENNReal.coe_ne_top).1 h
    rwa [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl two_ne_zero)
      (.inl ENNReal.ofNat_ne_top), mul_comm]
  have havg : ∀ q ∈ C, ‖(⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume) - c‖ₑ ≤
      2 ^ (d + 3) * M := by
    intro q hq
    have hgq : IntegrableOn g (parabolicDyadicBox q.1 q.2) := hg.mono_set (hsub q hq)
    rw [← setAverage_const (volume_parabolicDyadicBox_pos q.1 q.2).ne'
      (volume_parabolicDyadicBox_ne_top _ _) c,
      ← setAverage_sub hgq (integrableOn_const (volume_parabolicDyadicBox_ne_top _ _))]
    refine (TauCeti.enorm_setAverage_le_setLAverage _ _ _).trans ?_
    refine le_of_eq_of_le (setLAverage_congr_fun (measurableSet_parabolicDyadicBox _ _) fun z hz ↦
      by simp only [u, Set.indicator_of_mem (hsub q hq hz), Pi.sub_apply])
      ((setLAverage_le_of_mem_parabolicCZBoxes hq).trans_eq ?_)
    simp only [d, t]; ring
  have hae := ae_le_of_forall_notMem_parabolicCZBoxes hum hu' ht0
  refine ⟨C, hsub, ?_, ?_⟩
  · rwa [← measure_biUnion C.to_countable pairwiseDisjoint_parabolicCZBoxes
      fun q _ ↦ measurableSet_parabolicDyadicBox _ _]
  calc volume {z ∈ Q | 2 ^ (d + 3) * ↑(N + 1) * (M : ℝ≥0∞) < ‖g z - c‖ₑ}
      ≤ volume (⋃ q ∈ C, {z ∈ parabolicDyadicBox q.1 q.2 |
          2 ^ (d + 3) * N * (M : ℝ≥0∞) <
            ‖g z - ⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume‖ₑ}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with z hz hzS
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_cases hmem : ∃ q ∈ C, z ∈ parabolicDyadicBox q.1 q.2
        · obtain ⟨q, hq, hzq⟩ := hmem
          refine ⟨q, hq, hzq, lt_of_not_ge fun hle ↦ hzS.2.not_ge ?_⟩
          calc ‖g z - c‖ₑ
              ≤ ‖g z - ⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume‖ₑ +
                  ‖(⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume) - c‖ₑ := by
                simpa only [eDist_eq_eNorm_sub] using edist_triangle (g z) _ c
            _ ≤ 2 ^ (d + 3) * N * M + 2 ^ (d + 3) * M := add_le_add hle (havg q hq)
            _ = 2 ^ (d + 3) * ↑(N + 1) * M := by push_cast; ring
        · push Not at hmem
          have hle := hz hmem
          rw [show u z = ‖g z - c‖ₑ from Set.indicator_of_mem hzS.1 _] at hle
          refine absurd hzS.2 (not_lt.2 (hle.trans ?_))
          calc t = 2 ^ 1 * 1 * M := by ring
            _ ≤ 2 ^ (d + 3) * ↑(N + 1) * M := by
              gcongr
              · exact one_le_two
              · omega
              · exact_mod_cast Nat.succ_pos N
    _ ≤ ∑' q : C, volume {z ∈ parabolicDyadicBox q.1.1 q.1.2 |
          2 ^ (d + 3) * N * (M : ℝ≥0∞) <
            ‖g z - ⨍ w in parabolicDyadicBox q.1.1 q.1.2, g w ∂volume‖ₑ} :=
        measure_biUnion_le _ C.to_countable _

private theorem volume_lt_enorm_sub_setAverage_parabolicDyadicBox_le_inv_two_pow
    {g : ParabolicPoint ι → ℝ} {q₀ : ℤ × ((ι → ℤ) × ℤ)} {M : ℝ≥0}
    (hg : IntegrableOn g (parabolicDyadicBox q₀.1 q₀.2))
    (hM : ∀ q : ℤ × ((ι → ℤ) × ℤ),
      parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox q₀.1 q₀.2 →
      ⨍⁻ z in parabolicDyadicBox q.1 q.2,
        ‖g z - ⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume‖ₑ ∂volume ≤ M) (N : ℕ) :
    volume {z ∈ parabolicDyadicBox q₀.1 q₀.2 |
        2 ^ (Fintype.card ι + 3) * N * (M : ℝ≥0∞) <
          ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖ₑ} ≤
      2⁻¹ ^ N * volume (parabolicDyadicBox q₀.1 q₀.2) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · have hm : AEMeasurable
        (fun z ↦ ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖ₑ)
        (volume.restrict (parabolicDyadicBox q₀.1 q₀.2)) :=
      (hg.1.sub aestronglyMeasurable_const).eNorm
    have h := hM q₀ le_rfl
    rw [ENNReal.coe_zero, nonpos_iff_eq_zero, setLAverage_eq, ENNReal.div_eq_zero_iff,
      or_iff_left (volume_parabolicDyadicBox_ne_top _ _), lintegral_eq_zero_iff' hm,
      Filter.EventuallyEq, ae_restrict_iff' (measurableSet_parabolicDyadicBox q₀.1 q₀.2)] at h
    exact le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2
      (h.mono fun z hz hzS ↦ hzS.2.ne' (by simpa using hz hzS.1)))) zero_le
  induction N generalizing q₀ with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono (Set.sep_subset _ _)
  | succ N ih =>
    obtain ⟨C, hsub, hC, hcover⟩ :=
      exists_volume_lt_enorm_sub_setAverage_parabolicDyadicBox_le_tsum hM0 hg (hM q₀ le_rfl) N
    calc _ ≤ _ := hcover
      _ ≤ ∑' q : C, 2⁻¹ ^ N * volume (parabolicDyadicBox q.1.1 q.1.2) :=
        _root_.tsum_le_tsum fun q ↦
          ih (hg.mono_set (hsub q q.2)) fun q' hq' ↦ hM q' (hq'.trans (hsub q q.2))
      _ = 2⁻¹ ^ N * ∑' q : C, volume (parabolicDyadicBox q.1.1 q.1.2) := ENNReal.tsum_mul_left
      _ ≤ 2⁻¹ ^ N * (2⁻¹ * volume (parabolicDyadicBox q₀.1 q₀.2)) := by gcongr
      _ = 2⁻¹ ^ (N + 1) * volume (parabolicDyadicBox q₀.1 q₀.2) := by rw [pow_succ, mul_assoc]

private theorem two_pow_mul_natCast_mul_coe_eq_ofReal (n N : ℕ) (M : ℝ≥0) :
    2 ^ n * (N : ℝ≥0∞) * M = ENNReal.ofReal (N * (2 ^ n * M)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal]
  ring

private theorem volume_lt_norm_sub_setAverage_parabolicDyadicBox_le
    {g : ParabolicPoint ι → ℝ} {q₀ : ℤ × ((ι → ℤ) × ℤ)} {M : ℝ≥0}
    (hg : IntegrableOn g (parabolicDyadicBox q₀.1 q₀.2))
    (hM : ∀ q : ℤ × ((ι → ℤ) × ℤ),
      parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox q₀.1 q₀.2 →
      ⨍⁻ z in parabolicDyadicBox q.1 q.2,
        ‖g z - ⨍ w in parabolicDyadicBox q.1 q.2, g w ∂volume‖ₑ ∂volume ≤ M) (s : ℝ) :
    volume {z ∈ parabolicDyadicBox q₀.1 q₀.2 |
        s < ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 3) * M)))) *
        volume (parabolicDyadicBox q₀.1 q₀.2) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [NNReal.coe_zero, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_ofNat]
    exact (measure_mono (Set.sep_subset _ _)).trans (le_mul_of_one_le_left' one_le_two)
  set a : ℝ := 2 ^ (Fintype.card ι + 3) * M
  have ha : 0 < a := mul_pos (by positivity) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0))
  set N := ⌊s / a⌋₊
  have hN : volume {z ∈ parabolicDyadicBox q₀.1 q₀.2 |
      s < ‖g z - ⨍ w in parabolicDyadicBox q₀.1 q₀.2, g w ∂volume‖} ≤
        2⁻¹ ^ N * volume (parabolicDyadicBox q₀.1 q₀.2) := by
    rcases lt_or_ge s 0 with hs | hs
    · have hN0 : N = 0 := Nat.floor_eq_zero.2 ((div_neg_of_neg_of_pos hs ha).trans one_pos)
      rw [hN0, pow_zero, one_mul]
      exact measure_mono (Set.sep_subset _ _)
    refine le_trans (measure_mono ?_)
      (volume_lt_enorm_sub_setAverage_parabolicDyadicBox_le_inv_two_pow hg hM N)
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hNa : N * a ≤ s := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hs ha.le))
    rw [two_pow_mul_natCast_mul_coe_eq_ofReal, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff ((hNa.trans_lt hz.2).trans_le' (by positivity))]
    exact hNa.trans_lt hz.2
  refine hN.trans (mul_le_mul_left ?_ _)
  have hlt : s / a < N + 1 := Nat.lt_floor_add_one _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, inv_pow]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_lt_mul_of_pos_left hlt hlog
        rw [mul_div_assoc]; nlinarith
    _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]

end DyadicParabolicJN

/-! ### Stage 2: Anisotropic parabolic cubes and forward-time cylinder embedding -/

section ParabolicCubes

/-- Half-open anisotropic parabolic cube
`P(a, c, h) = [a, a + 4 h ^ 2) × {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ [c i - h, c i + h)}`
in `ℝ × EuclideanSpace ℝ (Fin d)`. -/
def parabolicCube {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ico a (a + 4 * h ^ 2) ×ˢ
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Ico (c.ofLp i - h) (c.ofLp i + h)}

theorem parabolicCube_def {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    parabolicCube a c h =
      Set.Ico a (a + 4 * h ^ 2) ×ˢ
        {x : EuclideanSpace ℝ (Fin d) |
          ∀ i : Fin d, x.ofLp i ∈ Set.Ico (c.ofLp i - h) (c.ofLp i + h)} := by
  rfl

@[simp, grind =]
theorem mem_parabolicCube {d : ℕ} {a : ℝ} {c : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} :
    z ∈ parabolicCube a c h ↔
      (a ≤ z.1 ∧ z.1 < a + 4 * h ^ 2) ∧
        ∀ i : Fin d, c.ofLp i - h ≤ z.2.ofLp i ∧ z.2.ofLp i < c.ofLp i + h := by
  simp [parabolicCube, Set.mem_prod, Set.mem_Ico]

private def parabolicCubeOpen {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo a (a + 4 * h ^ 2) ×ˢ (ofLp ⁻¹' Metric.ball (ofLp c) h)

private theorem measurableSet_parabolicCubeOpen {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (h : ℝ) : MeasurableSet (parabolicCubeOpen a c h) :=
  (isOpen_Ioo.prod (Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 _))).measurableSet

private theorem volume_parabolicCube {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    volume (parabolicCube a c h) =
      ENNReal.ofReal (4 * h ^ 2) * ENNReal.ofReal ((2 * h) ^ d) := by
  have hspace : {x : EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin d, x.ofLp i ∈ Set.Ico (c.ofLp i - h) (c.ofLp i + h)} =
      ofLp ⁻¹' Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (c.ofLp i - h) (c.ofLp i + h)) := by
    ext x; simp
  have hmeas_pi : MeasurableSet
      (Set.pi Set.univ (fun i : Fin d ↦ Set.Ico (c.ofLp i - h) (c.ofLp i + h))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [parabolicCube_def, hspace, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    show a + 4 * h ^ 2 - a = 4 * h ^ 2 by ring,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas_pi.nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, show ∀ i : Fin d, c.ofLp i + h - (c.ofLp i - h) = 2 * h by
    intro i; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * h)]

private theorem volume_parabolicCubeOpen {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d))
    {h : ℝ} (hh : 0 < h) :
    volume (parabolicCubeOpen a c h) =
      ENNReal.ofReal (4 * h ^ 2) * ENNReal.ofReal ((2 * h) ^ d) := by
  rw [parabolicCubeOpen, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    show a + 4 * h ^ 2 - a = 4 * h ^ 2 by ring,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet,
    Real.volume_pi_ball _ hh, Fintype.card_fin]

private theorem parabolicCubeOpen_subset_parabolicCube {d : ℕ} (a : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    parabolicCubeOpen a c h ⊆ parabolicCube a c h := by
  rintro z ⟨ht, hx⟩
  rw [Set.mem_preimage, Metric.mem_ball] at hx
  rw [mem_parabolicCube]
  refine ⟨⟨ht.1.le, ht.2⟩, fun i ↦ ?_⟩
  have hi : |z.2.ofLp i - c.ofLp i| < h := by
    simpa [Real.dist_eq] using (dist_le_pi_dist z.2.ofLp c.ofLp i).trans_lt hx
  rw [abs_sub_lt_iff] at hi
  exact ⟨by linarith, by linarith⟩

private theorem parabolicCubeOpen_ae_eq_parabolicCube {d : ℕ} (a : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    parabolicCubeOpen a c h =ᵐ[volume] parabolicCube a c h := by
  have hsub := parabolicCubeOpen_subset_parabolicCube a c h
  have hvol_eq : volume (parabolicCube a c h) = volume (parabolicCubeOpen a c h) := by
    rw [volume_parabolicCube a c hh, volume_parabolicCubeOpen a c hh]
  have hfin : volume (parabolicCubeOpen a c h) ≠ ⊤ := by
    rw [volume_parabolicCubeOpen a c hh]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hsub]; exact measure_empty, ?_⟩
  rw [measure_sdiff hsub (measurableSet_parabolicCubeOpen a c h).nullMeasurableSet hfin,
    hvol_eq, tsub_self]

private theorem integrableOn_and_setLAverage_parabolicCube_le
    {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ}
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {a : ℝ} (ha : 0 ≤ a) (c : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : 0 < h) :
    IntegrableOn f (parabolicCube a c h) volume ∧
      ⨍⁻ z in parabolicCube a c h, ‖f z - ⨍ w in parabolicCube a c h, f w‖ₑ ≤
        ENNReal.ofReal (((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d) * M) := by
  have hd2_pos : (0 : ℝ) < d + 2 := by positivity
  set ρ : ℝ := Real.sqrt (d + 2) * h
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.2 hd2_pos) hh
  have hρ_sq : ρ ^ 2 = (d + 2 : ℝ) * h ^ 2 := by simp only [ρ, mul_pow, Real.sq_sqrt hd2_pos.le]
  set w₀ : ℝ × EuclideanSpace ℝ (Fin d) := (a + ρ ^ 2, c)
  set Qsym := symParabolicCylinder ρ w₀
  have hQsym_Ioi : Qsym ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    symParabolicCylinder_subset_Ioi_prod_univ (by simpa [w₀] using ha)
  have hint_Qsym : IntegrableOn f Qsym volume := hf w₀ ρ hρ hQsym_Ioi
  have hsub_open : parabolicCubeOpen a c h ⊆ Qsym := by
    rintro z ⟨ht, hx⟩
    rw [Set.mem_preimage, Metric.mem_ball] at hx
    rw [mem_symParabolicCylinder]
    refine ⟨by simp only [w₀, add_sub_cancel_right]; exact ht.1, ?_, ?_⟩
    · simp only [w₀, hρ_sq]
      nlinarith [ht.2, sq_nonneg h, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have hdist : dist z.2 c ≤ Real.sqrt d * dist (ofLp z.2) (ofLp c) := by
        simpa [Fintype.card_fin] using PiLp.dist_le_sqrt_card_mul_dist_ofLp z.2 c
      calc dist z.2 c ≤ Real.sqrt d * dist (ofLp z.2) (ofLp c) := hdist
        _ ≤ Real.sqrt d * h := mul_le_mul_of_nonneg_left hx.le (Real.sqrt_nonneg _)
        _ < Real.sqrt (d + 2) * h :=
          mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (Nat.cast_nonneg d) (by linarith)) hh
  have hae := parabolicCubeOpen_ae_eq_parabolicCube a c hh
  refine ⟨(hint_Qsym.mono_set hsub_open).congr_set_ae hae.symm, ?_⟩
  have hvol_Qsym_le : volume Qsym ≤
      ENNReal.ofReal (((d + 2 : ℝ) / 2) * Real.sqrt (d + 2) ^ d) *
        volume (parabolicCubeOpen a c h) := by
    have hball_sub : Metric.ball c ρ ⊆ ofLp ⁻¹' Metric.closedBall (ofLp c) ρ :=
      Metric.ball_subset_closedBall.trans (PiLp.closedBall_subset_preimage_ofLp_closedBall c ρ)
    have hvol_ball : volume (Metric.ball c ρ) ≤ ENNReal.ofReal ((2 * ρ) ^ d) := by
      refine (measure_mono hball_sub).trans_eq ?_
      rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        measurableSet_closedBall.nullMeasurableSet, Real.volume_pi_closedBall _ hρ.le,
        Fintype.card_fin]
    rw [volume_symParabolicCylinder_eq, volume_parabolicCubeOpen a c hh]
    calc ENNReal.ofReal (2 * ρ ^ 2) * volume (Metric.ball c ρ)
        ≤ ENNReal.ofReal (2 * ρ ^ 2) * ENNReal.ofReal ((2 * ρ) ^ d) := by gcongr
      _ = ENNReal.ofReal (((d + 2 : ℝ) / 2) * Real.sqrt (d + 2) ^ d) *
            (ENNReal.ofReal (4 * h ^ 2) * ENNReal.ofReal ((2 * h) ^ d)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hρ_sq]
          simp only [ρ, mul_left_comm, mul_assoc]
          rw [show (2 * (Real.sqrt (d + 2) * h)) ^ d = Real.sqrt (d + 2) ^ d * (2 * h) ^ d by ring]
          ring
  have hratio : volume Qsym / volume (parabolicCubeOpen a c h) ≤
      ENNReal.ofReal (((d + 2 : ℝ) / 2) * Real.sqrt (d + 2) ^ d) :=
    ENNReal.div_le_of_le_mul hvol_Qsym_le
  have hosc_Qsym : ⨍⁻ z in Qsym, ‖f z - ⨍ w in Qsym, f w‖ₑ ≤ ENNReal.ofReal M :=
    (setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hρ hQsym_Ioi).trans hbmo
  rw [← setAverage_congr hae, ← setLAverage_congr hae]
  calc ⨍⁻ z in parabolicCubeOpen a c h, ‖f z - ⨍ w in parabolicCubeOpen a c h, f w‖ₑ
      ≤ 2 * ⨍⁻ z in parabolicCubeOpen a c h, ‖f z - ⨍ w in Qsym, f w‖ₑ :=
        TauCeti.setLAverage_enorm_sub_setAverage_le (hint_Qsym.mono_set hsub_open) _
    _ ≤ 2 * (volume Qsym / volume (parabolicCubeOpen a c h) *
          ⨍⁻ z in Qsym, ‖f z - ⨍ w in Qsym, f w‖ₑ) := by
        gcongr
        exact TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub_open
          (volume_symParabolicCylinder_ne_top ρ w₀)
    _ ≤ 2 * (ENNReal.ofReal (((d + 2 : ℝ) / 2) * Real.sqrt (d + 2) ^ d) * ENNReal.ofReal M) := by
        gcongr
    _ = ENNReal.ofReal (((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d) * M) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; ring

private def parabolicCubeEquiv {d : ℕ} (a₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin d))
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ParabolicPoint (Fin d) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) :=
  let tEquiv : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.smulOfNeZero (4 * h₀ ^ 2) (by positivity)).trans
      (Homeomorph.addRight a₀)).toMeasurableEquiv
  let xEquiv : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (((Homeomorph.smulOfNeZero (2 * h₀) (by positivity)).trans
      (Homeomorph.addRight (ofLp c₀ - fun _ ↦ h₀))).toMeasurableEquiv).trans
      (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  ((ParabolicPoint.toProdMeasurableEquiv (Fin d)).trans MeasurableEquiv.prodComm).trans
    (tEquiv.prodCongr xEquiv)

private theorem parabolicCubeEquiv_apply {d : ℕ} (a₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin d))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (p : ParabolicPoint (Fin d)) :
    parabolicCubeEquiv a₀ c₀ hh₀ p =
      (4 * h₀ ^ 2 * p.time + a₀,
        toLp 2 ((2 * h₀) • p.space + (ofLp c₀ - fun _ ↦ h₀))) := by
  rfl

private theorem map_parabolicCubeEquiv {d : ℕ} (a₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin d))
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (volume : Measure (ParabolicPoint (Fin d))).map (parabolicCubeEquiv a₀ c₀ hh₀) =
      (ENNReal.ofReal (4 * h₀ ^ 2)⁻¹ * ENNReal.ofReal ((2 * h₀) ^ d)⁻¹) • volume := by
  let tEquiv : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.smulOfNeZero (4 * h₀ ^ 2) (by positivity)).trans
      (Homeomorph.addRight a₀)).toMeasurableEquiv
  let xAff : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    ((Homeomorph.smulOfNeZero (2 * h₀) (by positivity)).trans
      (Homeomorph.addRight (ofLp c₀ - fun _ ↦ h₀))).toMeasurableEquiv
  let xEquiv : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    xAff.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  have ht : (volume : Measure ℝ).map tEquiv = ENNReal.ofReal (4 * h₀ ^ 2)⁻¹ • volume := by
    have hcoe : (tEquiv : ℝ → ℝ) = (· + a₀) ∘ ((4 * h₀ ^ 2) • ·) := funext fun _ ↦ rfl
    rw [hcoe, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
      Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
      Module.finrank_self, pow_one, abs_of_pos (by positivity)]
    exact (measurable_add_const _).aemeasurable
  have hxAff : (volume : Measure (Fin d → ℝ)).map xAff =
      ENNReal.ofReal ((2 * h₀) ^ d)⁻¹ • volume := by
    have hcoe : (xAff : (Fin d → ℝ) → (Fin d → ℝ)) =
        (· + (ofLp c₀ - fun _ ↦ h₀)) ∘ ((2 * h₀) • ·) := funext fun _ ↦ rfl
    rw [hcoe, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
      Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity)]
    exact (measurable_add_const _).aemeasurable
  have hx : (volume : Measure (Fin d → ℝ)).map xEquiv =
      ENNReal.ofReal ((2 * h₀) ^ d)⁻¹ • volume := by
    rw [show (xEquiv : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘ xAff from rfl,
      ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable xAff.measurable,
      hxAff, Measure.map_smul, MeasurableEquiv.coe_toLp,
      (PiLp.volume_preserving_toLp (Fin d)).map_eq]
    exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable
  have h1 : (volume : Measure (ParabolicPoint (Fin d))).map
      ((ParabolicPoint.toProdMeasurableEquiv (Fin d)).trans MeasurableEquiv.prodComm) = volume := by
    have hswap : MeasurePreserving
        (MeasurableEquiv.prodComm : ((Fin d → ℝ) × ℝ) ≃ᵐ (ℝ × (Fin d → ℝ))) volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact (hswap.comp (ParabolicPoint.measurePreserving_toProd (ι := Fin d))).map_eq
  change ((volume : Measure (ParabolicPoint (Fin d))).map
      (((ParabolicPoint.toProdMeasurableEquiv (Fin d)).trans MeasurableEquiv.prodComm).trans
        (tEquiv.prodCongr xEquiv))) = _
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map (tEquiv.prodCongr xEquiv).measurable
    ((ParabolicPoint.toProdMeasurableEquiv (Fin d)).trans MeasurableEquiv.prodComm).measurable,
    h1, Measure.volume_eq_prod,
    show (tEquiv.prodCongr xEquiv : ℝ × (Fin d → ℝ) → ℝ × EuclideanSpace ℝ (Fin d)) =
      Prod.map tEquiv xEquiv from rfl,
    ← Measure.map_prod_map _ _ tEquiv.measurable xEquiv.measurable, ht, hx]
  have hsmul_prod :
      (ENNReal.ofReal (4 * h₀ ^ 2)⁻¹ • (volume : Measure ℝ)).prod
        (ENNReal.ofReal ((2 * h₀) ^ d)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (ENNReal.ofReal (4 * h₀ ^ 2)⁻¹ * ENNReal.ofReal ((2 * h₀) ^ d)⁻¹) •
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    have : SigmaFinite (ENNReal.ofReal ((2 * h₀) ^ d)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← hx]
      exact xEquiv.sigmaFinite_map
    rw [Measure.prod_smul_left]
    ext s hs
    rw [smul_apply, Measure.prod_apply hs, smul_apply, Measure.prod_apply hs]
    simp only [smul_apply, smul_eq_mul,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  rw [hsmul_prod, ← Measure.volume_eq_prod]

private theorem preimage_parabolicCubeEquiv_box {d : ℕ} (a₀ : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d)) {h₀ : ℝ} (hh₀ : 0 < h₀) (k : ℤ) (mn : (Fin d → ℤ) × ℤ) :
    parabolicCubeEquiv a₀ c₀ hh₀ ⁻¹'
      parabolicCube (a₀ + 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k))
        (toLp 2 fun i ↦ (c₀.ofLp i - h₀) + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k))
        (h₀ * (2 : ℝ) ^ k) =
      parabolicDyadicBox k mn := by
  have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
  ext p
  simp only [Set.mem_preimage, mem_parabolicCube, parabolicCubeEquiv_apply, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mem_parabolicDyadicBox, Prod.ext_iff,
    parabolicDyadicIndex_fst, parabolicDyadicIndex_snd, ← mem_dyadicCube, dyadicCube_eq_pi,
    Set.mem_univ_pi, Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ h4k_pos, div_lt_iff₀ h4k_pos]
  have ht_iff :
      (a₀ + 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k) ≤ 4 * h₀ ^ 2 * p.time + a₀ ∧
        4 * h₀ ^ 2 * p.time + a₀ <
          a₀ + 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k) + 4 * (h₀ * (2 : ℝ) ^ k) ^ 2) ↔
      ((mn.2 : ℝ) * (4 : ℝ) ^ k ≤ p.time ∧ p.time < (mn.2 + 1) * (4 : ℝ) ^ k) := by
    have h4h : 0 < 4 * h₀ ^ 2 := by positivity
    rw [show a₀ + 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k) + 4 * (h₀ * (2 : ℝ) ^ k) ^ 2 =
      a₀ + 4 * h₀ ^ 2 * ((mn.2 + 1 : ℝ) * (4 : ℝ) ^ k) by rw [mul_pow, h4k]; ring]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left (by linarith) h4h,
      lt_of_mul_lt_mul_left (by linarith) h4h.le⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hx_iff :
      (∀ i : Fin d,
        c₀.ofLp i - h₀ + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k) - h₀ * (2 : ℝ) ^ k ≤
          2 * h₀ * p.space i + (c₀.ofLp i - h₀) ∧
        2 * h₀ * p.space i + (c₀.ofLp i - h₀) <
          c₀.ofLp i - h₀ + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k) + h₀ * (2 : ℝ) ^ k) ↔
      ∀ i : Fin d, (mn.1 i : ℝ) * (2 : ℝ) ^ k ≤ p.space i ∧
        p.space i < ((mn.1 i : ℝ) + 1) * (2 : ℝ) ^ k := by
    have h2h : 0 < 2 * h₀ := by positivity
    refine forall_congr' fun i ↦ ?_
    rw [show c₀.ofLp i - h₀ + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k) - h₀ * (2 : ℝ) ^ k =
          (c₀.ofLp i - h₀) + 2 * h₀ * ((mn.1 i : ℝ) * (2 : ℝ) ^ k) by ring,
        show c₀.ofLp i - h₀ + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k) + h₀ * (2 : ℝ) ^ k =
          (c₀.ofLp i - h₀) + 2 * h₀ * (((mn.1 i : ℝ) + 1) * (2 : ℝ) ^ k) by ring]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left (by linarith) h2h,
      lt_of_mul_lt_mul_left (by linarith) h2h.le⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  rw [ht_iff, hx_iff, and_comm]

private theorem preimage_parabolicCubeEquiv_self {d : ℕ} (a₀ : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d)) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    parabolicCubeEquiv a₀ c₀ hh₀ ⁻¹' parabolicCube a₀ c₀ h₀ = parabolicDyadicBox 0 (0, 0) := by
  have h := preimage_parabolicCubeEquiv_box a₀ c₀ hh₀ 0 (0, 0)
  have ha : a₀ + 4 * h₀ ^ 2 * (((0 : ℤ) : ℝ) * (4 : ℝ) ^ (0 : ℤ)) = a₀ := by norm_num
  have hh : h₀ * (2 : ℝ) ^ (0 : ℤ) = h₀ := by norm_num
  have hc : (toLp 2 fun i ↦ (c₀.ofLp i - h₀) +
      2 * h₀ * (((((0 : Fin d → ℤ) i : ℤ) : ℝ) + 2⁻¹) * (2 : ℝ) ^ (0 : ℤ))) = c₀ := by
    ext i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, zpow_zero, mul_one]
    ring
  rwa [ha, hh, hc] at h

private theorem volume_lt_norm_sub_setAverage_parabolicCube_le
    {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (c₀ : EuclideanSpace ℝ (Fin d)) {h₀ : ℝ} (hh₀ : 0 < h₀) (s : ℝ) :
    volume {z ∈ parabolicCube a₀ c₀ h₀ | s < |f z - ⨍ w in parabolicCube a₀ c₀ h₀, f w|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(Real.log 2 * s /
          (2 ^ (d + 3) * (((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d) * M))))) *
        volume (parabolicCube a₀ c₀ h₀) := by
  let e := parabolicCubeEquiv a₀ c₀ hh₀
  set P₀ := parabolicCube a₀ c₀ h₀
  set sc : ℝ≥0∞ := ENNReal.ofReal (4 * h₀ ^ 2)⁻¹ * ENNReal.ofReal ((2 * h₀) ^ d)⁻¹
  have hsc0 : sc ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hsctop : sc ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hmap : (volume : Measure (ParabolicPoint (Fin d))).map e = sc • volume :=
    map_parabolicCubeEquiv a₀ c₀ hh₀
  have hpre0 : e ⁻¹' P₀ = parabolicDyadicBox 0 (0, 0) :=
    preimage_parabolicCubeEquiv_self a₀ c₀ hh₀
  have hP₀_int := (integrableOn_and_setLAverage_parabolicCube_le hf hbmo ha₀ c₀ hh₀).1
  have hg_int : IntegrableOn (f ∘ e) (parabolicDyadicBox 0 (0, 0)) volume := by
    have h1 : IntegrableOn f P₀ ((volume : Measure (ParabolicPoint (Fin d))).map e) := by
      rw [hmap, IntegrableOn, Measure.restrict_smul]
      exact hP₀_int.smul_measure hsctop
    rwa [integrableOn_map_equiv, hpre0] at h1
  set M₁_real : ℝ := ((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d) * M
  have hM₁_pos : 0 < M₁_real := by positivity
  set M₁ : ℝ≥0 := M₁_real.toNNReal
  have hM₁_coe : (M₁ : ℝ) = M₁_real := Real.coe_toNNReal _ hM₁_pos.le
  have hM₁_box : ∀ q : ℤ × ((Fin d → ℤ) × ℤ),
      parabolicDyadicBox q.1 q.2 ⊆ parabolicDyadicBox 0 (0, 0) →
      ⨍⁻ p in parabolicDyadicBox q.1 q.2,
        ‖(f ∘ e) p - ⨍ q' in parabolicDyadicBox q.1 q.2, (f ∘ e) q' ∂volume‖ₑ ∂volume ≤ M₁ := by
    intro q hq
    set k := q.1
    set mn := q.2
    set a' := a₀ + 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k)
    set c' : EuclideanSpace ℝ (Fin d) :=
      toLp 2 fun i ↦ (c₀.ofLp i - h₀) + 2 * h₀ * (((mn.1 i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k)
    set h' := h₀ * (2 : ℝ) ^ k
    have hh' : 0 < h' := mul_pos hh₀ (zpow_pos two_pos k)
    have hpre_q : e ⁻¹' parabolicCube a' c' h' = parabolicDyadicBox k mn :=
      preimage_parabolicCubeEquiv_box a₀ c₀ hh₀ k mn
    have ha' : 0 ≤ a' := by
      have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
      let p_corner : ParabolicPoint (Fin d) :=
        ⟨fun i ↦ (mn.1 i : ℝ) * (2 : ℝ) ^ k, (mn.2 : ℝ) * (4 : ℝ) ^ k⟩
      have hp_mem : p_corner ∈ parabolicDyadicBox k mn := by
        rw [mem_parabolicDyadicBox, Prod.ext_iff, parabolicDyadicIndex_fst,
          parabolicDyadicIndex_snd, ← mem_dyadicCube, dyadicCube_eq_pi]
        refine ⟨fun i _ ↦ ⟨le_rfl, ?_⟩, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
        · have : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
          linarith
        · rw [le_div_iff₀ h4k_pos]
        · rw [div_lt_iff₀ h4k_pos]
          change (mn.2 : ℝ) * (4 : ℝ) ^ k < (mn.2 + 1) * (4 : ℝ) ^ k
          linarith
      have hp0 := (Prod.ext_iff.1 (mem_parabolicDyadicBox.1 (hq hp_mem))).2
      rw [parabolicDyadicIndex_snd, zpow_zero, div_one] at hp0
      have ht0 : 0 ≤ (mn.2 : ℝ) * (4 : ℝ) ^ k := by
        simpa [p_corner] using (Int.floor_eq_iff.1 hp0).1
      have : 0 ≤ 4 * h₀ ^ 2 * ((mn.2 : ℝ) * (4 : ℝ) ^ k) := mul_nonneg (by positivity) ht0
      linarith
    have hosc := (integrableOn_and_setLAverage_parabolicCube_le hf hbmo ha' c' hh').2
    rw [← hpre_q]
    simp only [Function.comp_apply]
    rw [TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul hmap hsc0 hsctop]
    exact hosc.trans_eq (by rw [← ENNReal.ofReal_coe_nnreal, hM₁_coe])
  have havg_eq : ⨍ p in parabolicDyadicBox 0 (0, 0), (f ∘ e) p ∂volume = ⨍ w in P₀, f w := by
    rw [← hpre0]
    exact TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap hsc0 hsctop f P₀
  have hJN := volume_lt_norm_sub_setAverage_parabolicDyadicBox_le (q₀ := (0, (0, 0)))
    hg_int hM₁_box s
  rw [Fintype.card_fin, hM₁_coe, havg_eq] at hJN
  have hvol (S : Set (ℝ × EuclideanSpace ℝ (Fin d))) : volume (e ⁻¹' S) = sc * volume S := by
    rw [← e.map_apply, hmap, smul_apply, smul_eq_mul]
  rw [← ENNReal.mul_le_mul_iff_right hsc0 hsctop, ← hvol, mul_left_comm, ← hvol]
  have hpre_sep : e ⁻¹' {z ∈ P₀ | s < |f z - ⨍ w in P₀, f w|} =
      {p ∈ parabolicDyadicBox 0 (0, 0) | s < ‖(f ∘ e) p - ⨍ w in P₀, f w‖} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_sep_iff, Real.norm_eq_abs, Function.comp_apply]
    exact and_congr_left' (Set.ext_iff.1 hpre0 p)
  rwa [hpre_sep, hpre0]

end ParabolicCubes

/-! ### Stage 3: Parabolic John–Nirenberg inequality and exponential integrability -/

section BackwardCylinderJN

/-- Explicit positive dimensional prefactor `C_JN(d)` in the Parabolic John–Nirenberg Inequality. -/
def parabolicJNConst (d : ℕ) : ℝ :=
  8 * Real.sqrt d ^ d * Real.exp (Real.log 2 * (4 * Real.sqrt d ^ d) / 2 ^ (d + 3))

/-- Explicit positive dimensional exponential rate `c_JN(d)` in the Parabolic John–Nirenberg
Inequality. -/
def parabolicJNExp (d : ℕ) : ℝ :=
  Real.log 2 / (2 ^ (d + 3) * ((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d))

theorem parabolicJNConst_def (d : ℕ) :
    parabolicJNConst d =
      8 * Real.sqrt d ^ d * Real.exp (Real.log 2 * (4 * Real.sqrt d ^ d) / 2 ^ (d + 3)) := by
  rfl

theorem parabolicJNExp_def (d : ℕ) :
    parabolicJNExp d =
      Real.log 2 / (2 ^ (d + 3) * ((d + 2 : ℝ) * Real.sqrt (d + 2) ^ d)) := by
  rfl

/-- `parabolicJNConst d` is strictly positive in every dimension `d`. -/
theorem parabolicJNConst_pos (d : ℕ) : 0 < parabolicJNConst d := by
  rw [parabolicJNConst]
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num [Real.exp_pos]
  · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
    positivity

/-- `parabolicJNExp d` is strictly positive in every dimension `d`. -/
theorem parabolicJNExp_pos (d : ℕ) : 0 < parabolicJNExp d := by
  rw [parabolicJNExp]
  exact div_pos (Real.log_pos one_lt_two) (by positivity)

private theorem backwardParabolicCylinder_subset_parabolicCube {d : ℕ} (r : ℝ)
    (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    backwardParabolicCylinder r z₀ ⊆ parabolicCube (z₀.1 - r ^ 2) z₀.2 r := by
  intro z hz
  rw [mem_backwardParabolicCylinder] at hz
  rw [mem_parabolicCube]
  refine ⟨⟨hz.1.le, by nlinarith [hz.2.1, sq_nonneg r]⟩, fun i ↦ ?_⟩
  have hi : |z.2.ofLp i - z₀.2.ofLp i| < r := by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (z.2 - z₀.2) i).trans_lt (dist_eq_norm z.2 z₀.2 ▸ hz.2.2)
  rw [abs_sub_lt_iff] at hi
  exact ⟨by linarith, by linarith⟩

private theorem volume_parabolicCube_le_backwardParabolicCylinder {d : ℕ} [NeZero d]
    {r : ℝ} (hr : 0 < r) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    volume (parabolicCube (z₀.1 - r ^ 2) z₀.2 r) ≤
      ENNReal.ofReal (4 * Real.sqrt d ^ d) * volume (backwardParabolicCylinder r z₀) := by
  have hcube := EuclideanSpace.measure_preimage_ofLp_closedBall_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) z₀.2 r
  have hvol_cube : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ofLp ⁻¹' Metric.closedBall (ofLp z₀.2) r) = ENNReal.ofReal ((2 * r) ^ d) := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, Real.volume_pi_closedBall _ hr.le,
      Fintype.card_fin]
  rw [hvol_cube, Fintype.card_fin] at hcube
  rw [volume_parabolicCube _ _ hr, volume_backwardParabolicCylinder_eq]
  calc ENNReal.ofReal (4 * r ^ 2) * ENNReal.ofReal ((2 * r) ^ d)
      ≤ (4 * ENNReal.ofReal (r ^ 2)) *
          (ENNReal.ofReal (Real.sqrt d ^ d) * volume (Metric.ball z₀.2 r)) := by
        gcongr
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (4 * Real.sqrt d ^ d) *
          (ENNReal.ofReal (r ^ 2) * volume (Metric.ball z₀.2 r)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4) (q := Real.sqrt d ^ d),
          ENNReal.ofReal_ofNat]
        ring

/-- **Parabolic John–Nirenberg Inequality** on `(0, ∞) × ℝ^d`: if `f` is integrable on every
symmetric parabolic cylinder contained in `(0, ∞) × ℝ^d` and
`parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M` with `0 < M`, then on every
backward cylinder `Q = backwardParabolicCylinder r z₀` (`0 < r`, `r ^ 2 ≤ z₀.1`) and for every
`0 ≤ lam`, the normalized superlevel measure of `|f - ⨍_Q f|` decays exponentially as
`parabolicJNConst d * exp (-parabolicJNExp d * lam / M)`. -/
theorem measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le
    {d : ℕ} [NeZero d] {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : r ^ 2 ≤ z₀.1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (volume {z ∈ backwardParabolicCylinder r z₀ |
        lam < |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|}).toReal /
      (volume (backwardParabolicCylinder r z₀)).toReal ≤
      parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M) := by
  set Q := backwardParabolicCylinder r z₀
  set P₀ := parabolicCube (z₀.1 - r ^ 2) z₀.2 r
  have ha₀ : 0 ≤ z₀.1 - r ^ 2 := sub_nonneg.2 hz₀
  have hQP₀ : Q ⊆ P₀ := backwardParabolicCylinder_subset_parabolicCube r z₀
  have hQ0 : volume Q ≠ 0 := (volume_backwardParabolicCylinder_pos hr z₀).ne'
  have hQtop : volume Q ≠ ⊤ := volume_backwardParabolicCylinder_ne_top r z₀
  have hQreal_pos : 0 < (volume Q).toReal := ENNReal.toReal_pos hQ0 hQtop
  have hP₀_top : volume P₀ ≠ ⊤ := by
    rw [volume_parabolicCube _ _ hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨hint_P₀, hosc_P₀⟩ :=
    integrableOn_and_setLAverage_parabolicCube_le hf hbmo ha₀ z₀.2 hr
  set K_d : ℝ := (d + 2 : ℝ) * Real.sqrt (d + 2) ^ d
  set R_d : ℝ := 4 * Real.sqrt d ^ d
  set M₁ : ℝ := K_d * M
  have hK_pos : 0 < K_d := by positivity
  have hM₁_pos : 0 < M₁ := mul_pos hK_pos hM
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hR_pos : 0 < R_d := by positivity
  have hvol_P₀ : volume P₀ ≤ ENNReal.ofReal R_d * volume Q :=
    volume_parabolicCube_le_backwardParabolicCylinder hr z₀
  have havg_diff : |(⨍ w in Q, f w) - ⨍ w in P₀, f w| ≤ R_d * M₁ := by
    have henorm : ‖(⨍ w in Q, f w) - ⨍ w in P₀, f w‖ₑ ≤ ENNReal.ofReal (R_d * M₁) := by
      calc ‖(⨍ w in Q, f w) - ⨍ w in P₀, f w‖ₑ
          ≤ volume P₀ / volume Q * ⨍⁻ z in P₀, ‖f z - ⨍ w in P₀, f w‖ₑ :=
            TauCeti.enorm_setAverage_sub_le_of_subset hQP₀ hQ0 hP₀_top
              (hint_P₀.mono_set hQP₀).aestronglyMeasurable _
        _ ≤ ENNReal.ofReal R_d * ENNReal.ofReal M₁ := by
            gcongr; exact ENNReal.div_le_of_le_mul hvol_P₀
        _ = ENNReal.ofReal (R_d * M₁) := (ENNReal.ofReal_mul hR_pos.le).symm
    rw [← ofReal_norm, Real.norm_eq_abs] at henorm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 henorm
  have hsep_eq : {z ∈ Q | lam < |f z - ⨍ w in Q, f w|} =
      {z ∈ Q | ENNReal.ofReal lam < ‖f z - ⨍ w in Q, f w‖ₑ} := by
    ext z
    simp only [Set.mem_sep_iff, ← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam]
  have hsub_level : {z ∈ Q | ENNReal.ofReal lam < ‖f z - ⨍ w in Q, f w‖ₑ} ⊆
      {z ∈ P₀ | lam - R_d * M₁ < |f z - ⨍ w in P₀, f w|} := by
    intro z ⟨hzQ, hz_lt⟩
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam] at hz_lt
    refine ⟨hQP₀ hzQ, ?_⟩
    have htri : |f z - ⨍ w in Q, f w| ≤
        |f z - ⨍ w in P₀, f w| + |(⨍ w in Q, f w) - ⨍ w in P₀, f w| := by
      calc |f z - ⨍ w in Q, f w|
          = |(f z - ⨍ w in P₀, f w) - ((⨍ w in Q, f w) - ⨍ w in P₀, f w)| := by congr 1; ring
        _ ≤ |f z - ⨍ w in P₀, f w| + |(⨍ w in Q, f w) - ⨍ w in P₀, f w| := abs_sub _ _
    linarith
  have hJN_P₀ := volume_lt_norm_sub_setAverage_parabolicCube_le hf hM hbmo ha₀ z₀.2 hr
    (lam - R_d * M₁)
  have hexp_algebra :
      2 * Real.exp (-(Real.log 2 * (lam - R_d * M₁) / (2 ^ (d + 3) * M₁))) * R_d =
        parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M) := by
    have hexp_arg : -(Real.log 2 * (lam - R_d * M₁) / (2 ^ (d + 3) * M₁)) =
        (Real.log 2 * R_d / 2 ^ (d + 3)) + (-parabolicJNExp d * lam / M) := by
      simp only [parabolicJNExp, M₁, K_d]
      field_simp [hM.ne', hK_pos.ne']
      ring
    rw [hexp_arg, Real.exp_add, parabolicJNConst]
    simp only [R_d]; ring
  have hmeas_bound : volume {z ∈ Q | lam < |f z - ⨍ w in Q, f w|} ≤
      ENNReal.ofReal (parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M)) *
        volume Q := by
    rw [hsep_eq]
    calc volume {z ∈ Q | ENNReal.ofReal lam < ‖f z - ⨍ w in Q, f w‖ₑ}
        ≤ volume {z ∈ P₀ | lam - R_d * M₁ < |f z - ⨍ w in P₀, f w|} := measure_mono hsub_level
      _ ≤ ENNReal.ofReal
            (2 * Real.exp (-(Real.log 2 * (lam - R_d * M₁) / (2 ^ (d + 3) * M₁)))) *
            volume P₀ := hJN_P₀
      _ ≤ ENNReal.ofReal
            (2 * Real.exp (-(Real.log 2 * (lam - R_d * M₁) / (2 ^ (d + 3) * M₁)))) *
            (ENNReal.ofReal R_d * volume Q) := by gcongr
      _ = ENNReal.ofReal (parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M)) *
            volume Q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hexp_algebra]
  have hfin_rhs :
      ENNReal.ofReal (parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M)) * volume Q ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
  have htoReal := ENNReal.toReal_mono hfin_rhs hmeas_bound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg (parabolicJNConst_pos d).le (Real.exp_pos _).le)] at htoReal
  exact (div_le_iff₀ hQreal_pos).2 htoReal

/-- **Whole-space Parabolic John–Nirenberg Inequality**: if `f` is integrable on all symmetric
parabolic cylinders in `ℝ × ℝ^d` and `parabolicBMOSeminorm f ≤ ENNReal.ofReal M` (`0 < M`), then
the exponential distribution bound holds on every backward parabolic cylinder
`backwardParabolicCylinder r z₀` (`0 < r`) without any restriction on `z₀.1`. -/
theorem measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le_of_parabolicBMOSeminorm
    {d : ℕ} [NeZero d] {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminorm f ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) (z₀ : ℝ × EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (volume {z ∈ backwardParabolicCylinder r z₀ |
        lam < |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|}).toReal /
      (volume (backwardParabolicCylinder r z₀)).toReal ≤
      parabolicJNConst d * Real.exp (-parabolicJNExp d * lam / M) := by
  set b : ℝ × EuclideanSpace ℝ (Fin d) := (z₀.1 - r ^ 2, 0)
  set f' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f (z + b)
  set z₀' : ℝ × EuclideanSpace ℝ (Fin d) := z₀ - b
  have hz₀' : r ^ 2 ≤ z₀'.1 := by simp [z₀', b]
  let e : (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.addRight b.1).prodCongr (MeasurableEquiv.addRight b.2)
  have he_coe : (e : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) =
      fun z ↦ z + b := by ext z <;> rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact MeasurePreserving.prod
      ⟨(MeasurableEquiv.addRight b.1).measurable, map_add_right_eq_self volume b.1⟩
      ⟨(MeasurableEquiv.addRight b.2).measurable, map_add_right_eq_self volume b.2⟩
  have hmap : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).map e = (1 : ℝ≥0∞) • volume := by
    rw [hmp.map_eq, one_smul]
  have hf'_int : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f' (symParabolicCylinder ρ w) volume := by
    intro w ρ hρ _
    have h1 : IntegrableOn f (symParabolicCylinder ρ (w + b)) (volume.map e) := by
      rw [hmap, one_smul]; exact hf (w + b) ρ hρ
    rw [integrableOn_map_equiv] at h1
    have hpre : e ⁻¹' symParabolicCylinder ρ (w + b) = symParabolicCylinder ρ w := by
      rw [← Set.preimage_id' (s := e ⁻¹' _), Set.preimage_id', he_coe,
        preimage_add_right_symParabolicCylinder, add_sub_cancel_right]
    rwa [hpre] at h1
  have hbmo' : parabolicBMOSeminormOn f' (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M :=
    (parabolicBMOSeminormOn_le_parabolicBMOSeminorm f' _).trans
      ((parabolicBMOSeminorm_comp_add_right f b).trans_le hbmo)
  have hJN' := measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le
    hf'_int hM hbmo' hr hz₀' hlam
  have hpre_Q : e ⁻¹' backwardParabolicCylinder r z₀ = backwardParabolicCylinder r z₀' := by
    rw [← Set.preimage_id' (s := e ⁻¹' _), Set.preimage_id', he_coe,
      preimage_add_right_backwardParabolicCylinder]
  have havg_eq : ⨍ w in backwardParabolicCylinder r z₀', f' w =
      ⨍ w in backwardParabolicCylinder r z₀, f w := by
    simpa [f', he_coe, hpre_Q] using
      TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
        f (backwardParabolicCylinder r z₀)
  have hvol_Q : volume (backwardParabolicCylinder r z₀') =
      volume (backwardParabolicCylinder r z₀) := by
    rw [← hpre_Q, hmp.measure_preimage_emb e.measurableEmbedding]
  have hvol_sep : volume {z ∈ backwardParabolicCylinder r z₀' |
      lam < |f' z - ⨍ w in backwardParabolicCylinder r z₀', f' w|} =
      volume {z ∈ backwardParabolicCylinder r z₀ |
        lam < |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|} := by
    rw [havg_eq]
    have hpre_sep : e ⁻¹' {z ∈ backwardParabolicCylinder r z₀ |
        lam < |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|} =
        {z ∈ backwardParabolicCylinder r z₀' |
          lam < |f' z - ⨍ w in backwardParabolicCylinder r z₀, f w|} := by
      ext z
      change (e z ∈ backwardParabolicCylinder r z₀ ∧
        lam < |f (e z) - ⨍ w in backwardParabolicCylinder r z₀, f w|) ↔
        (z ∈ backwardParabolicCylinder r z₀' ∧
          lam < |f' z - ⨍ w in backwardParabolicCylinder r z₀, f w|)
      have hez : f (e z) = f' z := by rw [congrFun he_coe z]
      rw [hez]
      exact and_congr_left' (Set.ext_iff.1 hpre_Q z)
    rw [← hpre_sep, hmp.measure_preimage_emb e.measurableEmbedding]
  rwa [hvol_sep, hvol_Q] at hJN'

/-- Explicit positive dimensional constant bounding exponential averages on backward parabolic
cylinders when `σ * M ≤ parabolicJNExp d / 2`. -/
def parabolicJNExpIntConst (d : ℕ) : ℝ :=
  1 + parabolicJNConst d * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2 : ℝ)))

theorem parabolicJNExpIntConst_def (d : ℕ) :
    parabolicJNExpIntConst d =
      1 + parabolicJNConst d * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2 : ℝ))) := by
  rfl

theorem parabolicJNExpIntConst_pos (d : ℕ) : 0 < parabolicJNExpIntConst d := by
  rw [parabolicJNExpIntConst]
  have hsub_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hconst_pos : 0 < parabolicJNConst d := parabolicJNConst_pos d
  positivity

private theorem ofReal_exp_mul_abs_le_one_add_tsum {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (v : ℝ) :
    ENNReal.ofReal (Real.exp (σ * |v|)) ≤ 1 + ∑' N : ℕ,
      if (N : ℝ) * a < |v| then ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1) else 0 := by
  rcases eq_or_lt_of_le (mul_nonneg hσ (abs_nonneg v)) with h0 | hpos
  · rw [← h0, Real.exp_zero, ENNReal.ofReal_one]; exact le_self_add
  have hv : 0 < |v| := abs_pos.2 fun hv0 ↦ by simp [hv0] at hpos
  set N := ⌈|v| / a⌉₊ - 1
  have hN1 : ((N + 1 : ℕ) : ℝ) = ⌈|v| / a⌉₊ := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hv ha)).ne')]
  have hNa : (N : ℝ) * a < |v| := by
    have hlt := Nat.ceil_lt_add_one (div_pos hv ha).le
    rw [← hN1, Nat.cast_add_one] at hlt
    exact (lt_div_iff₀ ha).1 (by linarith)
  refine le_add_left (le_trans ?_ (_root_.le_tsum _ N))
  simp only [hNa, ↓reduceIte]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hceil : |v| ≤ ((N + 1 : ℕ) : ℝ) * a := by
    rw [hN1]; exact (div_le_iff₀ ha).1 (Nat.le_ceil _)
  calc σ * |v| ≤ σ * (((N + 1 : ℕ) : ℝ) * a) := mul_le_mul_of_nonneg_left hceil hσ
    _ = ((N + 1 : ℕ) : ℝ) * (σ * a) := by ring

private theorem setLIntegral_exp_mul_abs_sub_setAverage_backwardParabolicCylinder_le
    {d : ℕ} [NeZero d] {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : r ^ 2 ≤ z₀.1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσM : σ * M ≤ parabolicJNExp d / 2) :
    ∫⁻ z in backwardParabolicCylinder r z₀,
        ENNReal.ofReal (Real.exp (σ * |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|)) ≤
      ENNReal.ofReal (parabolicJNExpIntConst d) *
        volume (backwardParabolicCylinder r z₀) := by
  set Q := backwardParabolicCylinder r z₀
  set c := ⨍ w in Q, f w
  have hQ_meas : MeasurableSet Q := measurableSet_backwardParabolicCylinder r z₀
  have hQ0 : volume Q ≠ 0 := (volume_backwardParabolicCylinder_pos hr z₀).ne'
  have hQtop : volume Q ≠ ⊤ := volume_backwardParabolicCylinder_ne_top r z₀
  have hC_pos : 0 < parabolicJNConst d := parabolicJNConst_pos d
  have hcJN : 0 < parabolicJNExp d := parabolicJNExp_pos d
  set a : ℝ := M / parabolicJNExp d
  have ha : 0 < a := div_pos hM hcJN
  have hσa : σ * a ≤ 1 / 2 := by
    simp only [a]; rw [← mul_div_assoc, div_le_iff₀ hcJN]; linarith
  have hintQ : IntegrableOn f Q volume :=
    (hf z₀ r hr (symParabolicCylinder_subset_Ioi_prod_univ (sub_nonneg.2 hz₀))).mono_set
      (backwardParabolicCylinder_subset_symParabolicCylinder r z₀)
  set T : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) := fun N ↦ {z | (N : ℝ) * a < |f z - c|}
  have hT (N : ℕ) : NullMeasurableSet (T N) (volume.restrict Q) :=
    nullMeasurableSet_lt aemeasurable_const
      (hintQ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable
  have hvT (N : ℕ) : volume.restrict Q (T N) ≤
      ENNReal.ofReal (parabolicJNConst d * Real.exp (-(N : ℝ))) * volume Q := by
    rw [Measure.restrict_apply' hQ_meas]
    have hsep_eq : T N ∩ Q = {z ∈ Q | (N : ℝ) * a < |f z - c|} := by
      ext z; exact and_comm
    rw [hsep_eq]
    have hJN := measure_gt_abs_sub_setAverage_backwardParabolicCylinder_le
      hf hM hbmo hr hz₀ (mul_nonneg (Nat.cast_nonneg N) ha.le)
    rw [show -parabolicJNExp d * ((N : ℝ) * a) / M = -(N : ℝ) by
      simp only [a]; field_simp [hcJN.ne', hM.ne']] at hJN
    have hle_real := (div_le_iff₀ (ENNReal.toReal_pos hQ0 hQtop)).1 hJN
    have hfin_sep : volume {z ∈ Q | (N : ℝ) * a < |f z - c|} ≠ ⊤ :=
      ne_top_of_le_ne_top hQtop (measure_mono (Set.sep_subset _ _))
    rw [← ENNReal.ofReal_toReal hfin_sep, ← ENNReal.ofReal_toReal hQtop,
      ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hle_real
  set ρ₁ : ℝ := Real.exp (1 / 2)
  set q : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hq_lt : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hterm (N : ℕ) : ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1) * volume.restrict Q (T N) ≤
      ENNReal.ofReal (parabolicJNConst d * ρ₁) * ENNReal.ofReal q ^ N * volume Q := by
    have hρ₁_pos : 0 < ρ₁ := Real.exp_pos _
    have hq_pos : 0 < q := Real.exp_pos _
    have hpow : ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1) ≤ ENNReal.ofReal ρ₁ ^ (N + 1) := by
      gcongr; exact Real.exp_le_exp.2 hσa
    calc ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1) * volume.restrict Q (T N)
        ≤ ENNReal.ofReal ρ₁ ^ (N + 1) *
            (ENNReal.ofReal (parabolicJNConst d * Real.exp (-(N : ℝ))) * volume Q) :=
          mul_le_mul' hpow (hvT N)
      _ = (ENNReal.ofReal ρ₁ ^ (N + 1) *
            ENNReal.ofReal (parabolicJNConst d * Real.exp (-(N : ℝ)))) * volume Q := by ring
      _ = ENNReal.ofReal (parabolicJNConst d * ρ₁) * ENNReal.ofReal q ^ N * volume Q := by
          congr 1
          rw [← ENNReal.ofReal_pow hρ₁_pos.le, ← ENNReal.ofReal_pow hq_pos.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [ρ₁, q, ← Real.exp_nat_mul]
          rw [mul_left_comm _ (parabolicJNConst d), ← Real.exp_add,
            mul_assoc (parabolicJNConst d), ← Real.exp_add]
          congr 2; push_cast; ring
  have hgeom : 1 + ENNReal.ofReal (parabolicJNConst d * ρ₁) * (1 - ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (parabolicJNExpIntConst d) := by
    have hsub_pos : 0 < 1 - q := sub_pos.2 hq_lt
    have hρ₁_pos : 0 < ρ₁ := Real.exp_pos _
    rw [parabolicJNExpIntConst, div_eq_mul_inv,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (mul_nonneg hC_pos.le hρ₁_pos.le),
      ENNReal.ofReal_inv_of_pos hsub_pos, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ENNReal.ofReal_one]
  calc ∫⁻ z in Q, ENNReal.ofReal (Real.exp (σ * |f z - c|))
      ≤ ∫⁻ z in Q, (1 + ∑' N : ℕ, (T N).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1)) z) := by
        refine lintegral_mono fun z ↦ ?_
        simp only [Set.indicator_apply, T, Set.mem_ofPred_eq]
        exact ofReal_exp_mul_abs_le_one_add_tsum hσ ha (f z - c)
    _ = volume Q + ∑' N : ℕ,
          ENNReal.ofReal (Real.exp (σ * a)) ^ (N + 1) * volume.restrict Q (T N) := by
        rw [lintegral_add_left measurable_const,
          lintegral_tsum fun N ↦ aemeasurable_const.indicator₀ (hT N), setLIntegral_one]
        congr 1
        exact tsum_congr fun N ↦ lintegral_indicator_const₀ (hT N) _
    _ ≤ volume Q + ∑' N : ℕ,
          ENNReal.ofReal (parabolicJNConst d * ρ₁) * ENNReal.ofReal q ^ N * volume Q :=
        add_le_add le_rfl (_root_.tsum_le_tsum hterm)
    _ = (1 + ENNReal.ofReal (parabolicJNConst d * ρ₁) * (1 - ENNReal.ofReal q)⁻¹) * volume Q := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring
    _ = ENNReal.ofReal (parabolicJNExpIntConst d) * volume Q := by rw [hgeom]

/-- **Exponential integrability (`IntegrableOn`) on backward parabolic cylinders**: for `0 ≤ σ`
with `σ * M ≤ parabolicJNExp d / 2`, `exp (σ * |f - ⨍_Q f|)` is integrable on every backward
parabolic cylinder `Q = backwardParabolicCylinder r z₀` (`0 < r`, `r ^ 2 ≤ z₀.1`). -/
theorem integrableOn_exp_mul_abs_sub_setAverage_backwardParabolicCylinder
    {d : ℕ} [NeZero d] {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : r ^ 2 ≤ z₀.1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσM : σ * M ≤ parabolicJNExp d / 2) :
    IntegrableOn
      (fun z ↦ Real.exp (σ * |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|))
      (backwardParabolicCylinder r z₀) volume := by
  set Q := backwardParabolicCylinder r z₀
  have hintQ : IntegrableOn f Q volume :=
    (hf z₀ r hr (symParabolicCylinder_subset_Ioi_prod_univ (sub_nonneg.2 hz₀))).mono_set
      (backwardParabolicCylinder_subset_symParabolicCylinder r z₀)
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp_aestronglyMeasurable
    (hintQ.aestronglyMeasurable.sub aestronglyMeasurable_const), hasFiniteIntegral_iff_eNorm.2 ?_⟩
  have hle := setLIntegral_exp_mul_abs_sub_setAverage_backwardParabolicCylinder_le
    hf hM hbmo hr hz₀ hσ hσM
  rw [show (∫⁻ z in Q, ‖Real.exp (σ * |f z - ⨍ w in Q, f w|)‖ₑ) =
      ∫⁻ z in Q, ENNReal.ofReal (Real.exp (σ * |f z - ⨍ w in Q, f w|)) from
    lintegral_congr fun z ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]]
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (volume_backwardParabolicCylinder_ne_top r z₀).lt_top)

/-- **Exponential integrability bound on backward parabolic cylinders**: for `0 ≤ σ` with
`σ * M ≤ parabolicJNExp d / 2`, the average of `exp (σ * |f - ⨍_Q f|)` over
`Q = backwardParabolicCylinder r z₀` (`0 < r`, `r ^ 2 ≤ z₀.1`) is bounded by the purely
dimensional constant `parabolicJNExpIntConst d`. -/
theorem setAverage_exp_mul_abs_sub_setAverage_backwardParabolicCylinder_le
    {d : ℕ} [NeZero d] {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ (w : ℝ × EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ →
      symParabolicCylinder ρ w ⊆ Set.Ioi 0 ×ˢ Set.univ →
      IntegrableOn f (symParabolicCylinder ρ w) volume)
    {M : ℝ} (hM : 0 < M)
    (hbmo : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r) {z₀ : ℝ × EuclideanSpace ℝ (Fin d)} (hz₀ : r ^ 2 ≤ z₀.1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσM : σ * M ≤ parabolicJNExp d / 2) :
    ⨍ z in backwardParabolicCylinder r z₀,
      Real.exp (σ * |f z - ⨍ w in backwardParabolicCylinder r z₀, f w|) ≤
      parabolicJNExpIntConst d := by
  set Q := backwardParabolicCylinder r z₀
  have hQ0 : volume Q ≠ 0 := (volume_backwardParabolicCylinder_pos hr z₀).ne'
  have hQtop : volume Q ≠ ⊤ := volume_backwardParabolicCylinder_ne_top r z₀
  have hQreal : 0 < volume.real Q := ENNReal.toReal_pos hQ0 hQtop
  have hint := integrableOn_exp_mul_abs_sub_setAverage_backwardParabolicCylinder
    hf hM hbmo hr hz₀ hσ hσM
  have hle := setLIntegral_exp_mul_abs_sub_setAverage_backwardParabolicCylinder_le
    hf hM hbmo hr hz₀ hσ hσM
  rw [setAverage_eq, smul_eq_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hint.aestronglyMeasurable]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (parabolicJNExpIntConst_pos d).le,
    ← measureReal_def] at htoReal
  calc (volume.real Q)⁻¹ *
        (∫⁻ z in Q, ENNReal.ofReal (Real.exp (σ * |f z - ⨍ w in Q, f w|))).toReal
      ≤ (volume.real Q)⁻¹ * (parabolicJNExpIntConst d * volume.real Q) :=
        mul_le_mul_of_nonneg_left htoReal (inv_nonneg.2 hQreal.le)
    _ = parabolicJNExpIntConst d := by field_simp [hQreal.ne']

end BackwardCylinderJN

/-! ### Stage 4: Positive and negative sharpness benchmarks -/

section Examples

/-- Positive benchmark: the indicator of any measurable subset `E ⊆ ℝ × EuclideanSpace ℝ (Fin d)`
has finite global symmetric parabolic BMO seminorm at most `2`. -/
theorem parabolicBMOSeminorm_indicator_le_two {d : ℕ}
    {E : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    parabolicBMOSeminorm (E.indicator fun _ ↦ (1 : ℝ)) ≤ 2 := by
  have hm : AEStronglyMeasurable (E.indicator fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      volume := aestronglyMeasurable_const.indicator hE
  simpa using parabolicBMOSeminorm_le_two_mul_of_abs_le hm zero_le_one fun z ↦ by
    by_cases hz : z ∈ E <;> simp [hz]

/-- Non-triviality of the bounded step benchmark: the forward half-space indicator
`1_{(0, ∞) × ℝ^d}` has strictly positive symmetric parabolic BMO seminorm (at least `1 / 2`). -/
theorem one_half_le_parabolicBMOSeminorm_indicator_Ioi {d : ℕ} :
    (2⁻¹ : ℝ≥0∞) ≤
      parabolicBMOSeminorm
        ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).indicator
          fun _ ↦ (1 : ℝ)) := by
  set Ωpos : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Ωpos.indicator fun _ ↦ (1 : ℝ)
  set z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (0, 0)
  set Q := symParabolicCylinder 1 z₀
  set Qpos : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 1 ×ˢ Metric.ball 0 1
  set Qneg : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo (-1) 0 ×ˢ Metric.ball 0 1
  have hQpos_sub : Qpos ⊆ Q := fun z ⟨ht, hx⟩ ↦
    mem_symParabolicCylinder.2
      ⟨by simp only [z₀]; linarith [ht.1], by simp only [z₀]; linarith [ht.2], hx⟩
  have hQneg_sub : Qneg ⊆ Q := fun z ⟨ht, hx⟩ ↦
    mem_symParabolicCylinder.2
      ⟨by simp only [z₀]; linarith [ht.1], by simp only [z₀]; linarith [ht.2], hx⟩
  have hdisj : Disjoint Qpos Qneg :=
    Set.disjoint_left.2 fun z hzp hzn ↦ (hzp.1.1.trans hzn.1.2).false
  have hvol_pos : volume Qpos = 2⁻¹ * volume Q := by
    rw [show Q = symParabolicCylinder 1 z₀ from rfl, volume_symParabolicCylinder_eq,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp only [z₀, sub_zero, one_pow, mul_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_ofNat]
    rw [ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]
  have hvol_neg : volume Qneg = 2⁻¹ * volume Q := by
    rw [show Q = symParabolicCylinder 1 z₀ from rfl, volume_symParabolicCylinder_eq,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp only [z₀, sub_neg_eq_add, zero_add, one_pow, mul_one, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_ofNat]
    rw [ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]
  set c := ⨍ w in Q, f w
  refine le_trans ?_ (setLAverage_symParabolicCylinder_le_parabolicBMOSeminorm f z₀ one_pos)
  rw [setLAverage_eq, ENNReal.le_div_iff_mul_le
    (.inl (volume_symParabolicCylinder_pos one_pos z₀).ne')
    (.inl (volume_symParabolicCylinder_ne_top 1 z₀))]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |1 - c| + ENNReal.ofReal |0 - c| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by simpa [abs_sub_comm] using abs_sub_le (1 : ℝ) c 0)
  have hQpos_m : MeasurableSet Qpos := measurableSet_Ioo.prod measurableSet_ball
  have hQneg_m : MeasurableSet Qneg := measurableSet_Ioo.prod measurableSet_ball
  calc (2⁻¹ : ℝ≥0∞) * volume Q = 1 * (2⁻¹ * volume Q) := (one_mul _).symm
    _ ≤ (ENNReal.ofReal |1 - c| + ENNReal.ofReal |0 - c|) * (2⁻¹ * volume Q) :=
        mul_le_mul_left h1 _
    _ = ENNReal.ofReal |1 - c| * volume Qpos + ENNReal.ofReal |0 - c| * volume Qneg := by
        rw [add_mul, hvol_pos, hvol_neg]
    _ = (∫⁻ _ in Qpos, ENNReal.ofReal |1 - c|) + ∫⁻ _ in Qneg, ENNReal.ofReal |0 - c| := by
        rw [setLIntegral_const, setLIntegral_const]
    _ ≤ (∫⁻ z in Qpos, ‖f z - c‖ₑ) + ∫⁻ z in Qneg, ‖f z - c‖ₑ := by
        refine add_le_add ?_ ?_
        · refine setLIntegral_mono' hQpos_m fun z hz ↦ ?_
          have hmem : z ∈ Ωpos := ⟨hz.1.1, Set.mem_univ _⟩
          rw [show f z = 1 from Set.indicator_of_mem hmem _, ← ofReal_norm, Real.norm_eq_abs]
        · refine setLIntegral_mono' hQneg_m fun z hz ↦ ?_
          have hnot : z ∉ Ωpos := fun h ↦ (h.1.trans hz.1.2).false
          rw [show f z = 0 from Set.indicator_of_notMem hnot _, ← ofReal_norm, Real.norm_eq_abs]
    _ = ∫⁻ z in Qpos ∪ Qneg, ‖f z - c‖ₑ := (lintegral_union hQneg_m hdisj).symm
    _ ≤ ∫⁻ z in Q, ‖f z - c‖ₑ := lintegral_mono_set (Set.union_subset hQpos_sub hQneg_sub)

/-- Negative benchmark (non-integrable singularity): `(t, x) ↦ t⁻¹ * 1_{(0, 1)}(t)` has infinite
symmetric parabolic BMO seminorm on `(0, ∞) × ℝ^d`. -/
theorem parabolicBMOSeminormOn_indicator_Ioo_inv_eq_top {d : ℕ} :
    parabolicBMOSeminormOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) z.1)
      (Set.Ioi 0 ×ˢ Set.univ) = ⊤ := by
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) z.1
  set r : ℝ := Real.sqrt (1 / 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr_sq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  set z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (1 / 2, 0)
  set Q := symParabolicCylinder r z₀
  have hQ_eq : Q = Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    rw [show Q = symParabolicCylinder r z₀ from rfl, symParabolicCylinder_def]
    simp only [z₀, hr_sq]; norm_num
  have hQ_sub : Q ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    symParabolicCylinder_subset_Ioi_prod_univ (by simp [z₀, hr_sq])
  have hf_meas : AEStronglyMeasurable f (volume.restrict Q) :=
    ((measurable_inv.indicator measurableSet_Ioo).comp measurable_fst).aestronglyMeasurable
  have hnot_int : ¬ IntegrableOn f Q volume := by
    intro hint
    have hfin : ∫⁻ z in Q, ‖f z‖ₑ < ⊤ := hasFiniteIntegral_iff_eNorm.1 hint.2
    set B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
    have hB0 : volume B ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hr)).ne'
    have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
    set I : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ Set.Ioo ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) ×ˢ B
    have hI_meas (k : ℕ) : MeasurableSet (I k) := measurableSet_Ioo.prod measurableSet_ball
    have hI_sub (k : ℕ) : I k ⊆ Q := by
      rw [hQ_eq]
      exact Set.prod_mono (fun _ ht ↦ ⟨lt_of_le_of_lt (by positivity) ht.1,
        ht.2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩) subset_rfl
    have hI_disj : Pairwise (Function.onFun Disjoint I) := by
      refine (pairwise_disjoint_on _).2 fun j k hjk ↦ Set.disjoint_left.2 fun z hzj hzk ↦ ?_
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
      linarith [hzj.1.1, hzk.1.2]
    have hI_lb (k : ℕ) : 2⁻¹ * volume B ≤ ∫⁻ z in I k, ‖f z‖ₑ := by
      have hvol_Ik : volume (I k) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) * volume B := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
        congr 2; rw [pow_succ]; ring
      have hpt : ∀ z ∈ I k, ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ‖f z‖ₑ := fun z hz ↦ by
        have hzQ : z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ B := hQ_eq ▸ hI_sub k hz
        rw [show f z = z.1⁻¹ from Set.indicator_of_mem hzQ.1 _, ← ofReal_norm,
          Real.norm_of_nonneg (inv_nonneg.2 hzQ.1.1.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_inv_comm₀ (by positivity) hzQ.1.1]
        simpa [inv_pow] using hz.1.2.le
      calc 2⁻¹ * volume B
          = ENNReal.ofReal ((2 : ℝ) ^ k) * volume (I k) := by
            rw [hvol_Ik, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul,
              ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        _ = ∫⁻ _ in I k, ENNReal.ofReal ((2 : ℝ) ^ k) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in I k, ‖f z‖ₑ := setLIntegral_mono' (hI_meas k) hpt
    have hsum_le (N : ℕ) : (N : ℝ≥0∞) * (2⁻¹ * volume B) ≤ ∫⁻ z in Q, ‖f z‖ₑ := by
      calc (N : ℝ≥0∞) * (2⁻¹ * volume B)
          = ∑ _k ∈ Finset.range N, (2⁻¹ * volume B) := by simp
        _ ≤ ∑ k ∈ Finset.range N, ∫⁻ z in I k, ‖f z‖ₑ := Finset.sum_le_sum fun k _ ↦ hI_lb k
        _ = ∫⁻ z in ⋃ k ∈ Finset.range N, I k, ‖f z‖ₑ := by
            rw [lintegral_biUnion_finset (fun j _ k _ hjk ↦ hI_disj hjk) fun k _ ↦ hI_meas k]
        _ ≤ ∫⁻ z in Q, ‖f z‖ₑ := lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ hI_sub k)
    have hpos : 0 < (2⁻¹ * volume B).toReal :=
      ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hB0)
        (ENNReal.mul_ne_top (by simp) hBtop)
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ z in Q, ‖f z‖ₑ).toReal / (2⁻¹ * volume B).toReal)
    have hlt_real := (div_lt_iff₀ hpos).1 hN
    have hle_real := ENNReal.toReal_mono hfin.ne (hsum_le N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real
    linarith
  have htop_Q : ⨍⁻ z in Q, ‖f z - ⨍ w in Q, f w‖ₑ = ⊤ :=
    TauCeti.setLAverage_enorm_sub_const_eq_top hf_meas
      (volume_symParabolicCylinder_ne_top r z₀) hnot_int _
  exact top_unique (htop_Q ▸ setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr hQ_sub)

/-- Global negative benchmark: `(t, x) ↦ t⁻¹ * 1_{(0, 1)}(t)` has `parabolicBMOSeminorm = ⊤`. -/
theorem parabolicBMOSeminorm_indicator_Ioo_inv_eq_top {d : ℕ} :
    parabolicBMOSeminorm
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) z.1) =
      ⊤ :=
  top_unique
    (parabolicBMOSeminormOn_indicator_Ioo_inv_eq_top ▸
      parabolicBMOSeminormOn_le_parabolicBMOSeminorm _ _)

/-- The locally integrable power singularity `(t, x) ↦ |t| ^ (-1 / 2)` is integrable on every
symmetric parabolic cylinder in `ℝ × EuclideanSpace ℝ (Fin d)`. -/
theorem integrableOn_symParabolicCylinder_abs_rpow_neg_half {d : ℕ}
    (r : ℝ) (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ |z.1| ^ (-(1 : ℝ) / 2))
      (symParabolicCylinder r z₀) volume := by
  rcases le_or_gt r 0 with hr | hr
  · simp [symParabolicCylinder_of_nonpos hr]
  set R : ℝ := |z₀.1| + r ^ 2
  have hR : 0 < R := add_pos_of_nonneg_of_pos (abs_nonneg _) (sq_pos_of_pos hr)
  have hpos_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 R) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by norm_num)
  have hpos_abs : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) (Set.Ioo 0 R) volume :=
    hpos_int.congr_fun (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioo
  have hneg_abs : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) (Set.Ioo (-R) 0) volume := by
    have hcomp := hpos_abs.comp_neg
    simpa [Set.neg_Ioo, abs_neg] using hcomp
  have hzero_abs : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) {(0 : ℝ)} volume := by
    simp [IntegrableOn, Measure.restrict_singleton]
  have hIR : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) (Set.Ioo (-R) R) volume := by
    have hu : Set.Ioo (-R) R = (Set.Ioo (-R) 0 ∪ {(0 : ℝ)}) ∪ Set.Ioo 0 R := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact Or.inl (Or.inl ⟨h1, ht⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨ht, h2⟩
      · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hR⟩
        · exact ⟨neg_lt_zero.2 hR, hR⟩
        · exact ⟨(neg_lt_zero.2 hR).trans h1, h2⟩
    rw [hu]
    exact (hneg_abs.union hzero_abs).union hpos_abs
  have ht_sub : Set.Ioo (z₀.1 - r ^ 2) (z₀.1 + r ^ 2) ⊆ Set.Ioo (-R) R := fun t ht ↦ by
    have habs := le_abs_self z₀.1
    have hneg := neg_le_abs z₀.1
    exact ⟨by simp only [R]; linarith [ht.1], by simp only [R]; linarith [ht.2]⟩
  have ht_int : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2))
      (Set.Ioo (z₀.1 - r ^ 2) (z₀.1 + r ^ 2)) volume := hIR.mono_set ht_sub
  have hx_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (Metric.ball z₀.2 r) volume := integrableOn_const measure_ball_lt_top.ne
  have hprod := Integrable.mul_prod (f := fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2))
    (g := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ht_int hx_int
  rw [IntegrableOn, symParabolicCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa [mul_one] using hprod

/-- Negative benchmark (locally integrable power singularity): `(t, x) ↦ |t| ^ (-1 / 2)` has
`parabolicBMOSeminormOn ... (Set.Ioi 0 ×ˢ Set.univ) = ⊤`. -/
theorem parabolicBMOSeminormOn_abs_rpow_neg_half_eq_top {d : ℕ} :
    parabolicBMOSeminormOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ |z.1| ^ (-(1 : ℝ) / 2))
      (Set.Ioi 0 ×ˢ Set.univ) = ⊤ := by
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ |z.1| ^ (-(1 : ℝ) / 2)
  have hlb : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (1 / (16 * r)) ≤ parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) := by
    intro r hr
    set z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (r ^ 2, 0)
    set Q := symParabolicCylinder r z₀
    have hQ_sub : Q ⊆ Set.Ioi 0 ×ˢ Set.univ :=
      symParabolicCylinder_subset_Ioi_prod_univ (by simp [z₀])
    set c := ⨍ w in Q, f w
    set B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r
    set A₁ : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 (r ^ 2 / 16) ×ˢ B
    set A₂ : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo (r ^ 2) (2 * r ^ 2) ×ˢ B
    have hA₁_sub : A₁ ⊆ Q := fun z ⟨ht, hx⟩ ↦ mem_symParabolicCylinder.2
      ⟨by simp only [z₀, sub_self]; exact ht.1,
       by simp only [z₀]; nlinarith [ht.2, sq_pos_of_pos hr], hx⟩
    have hA₂_sub : A₂ ⊆ Q := fun z ⟨ht, hx⟩ ↦ mem_symParabolicCylinder.2
      ⟨by simp only [z₀, sub_self]; nlinarith [ht.1, sq_pos_of_pos hr],
       by simp only [z₀]; linarith [ht.2], hx⟩
    have hvol_A₁ : volume A₁ = ENNReal.ofReal (1 / 32) * volume Q := by
      rw [show Q = symParabolicCylinder r z₀ from rfl, volume_symParabolicCylinder_eq,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      simp only [z₀, sub_zero, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hvol_A₂ : volume A₂ = ENNReal.ofReal (1 / 2) * volume Q := by
      rw [show Q = symParabolicCylinder r z₀ from rfl, volume_symParabolicCylinder_eq,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      simp only [z₀, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    refine le_trans ?_ (setLAverage_symParabolicCylinder_le_parabolicBMOSeminormOn f hr hQ_sub)
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le
      (.inl (volume_symParabolicCylinder_pos hr z₀).ne')
      (.inl (volume_symParabolicCylinder_ne_top r z₀))]
    rcases le_or_gt c (2 / r) with hc | hc
    · have hpt : ∀ z ∈ A₁, ENNReal.ofReal (2 / r) ≤ ‖f z - c‖ₑ := fun z hz ↦ by
        have ht_pos : 0 < z.1 := hz.1.1
        have hsqrt_lt : Real.sqrt z.1 < r / 4 :=
          (Real.sqrt_lt' (by positivity)).2 (by linarith [hz.1.2])
        have hsqrt_pos : 0 < Real.sqrt z.1 := Real.sqrt_pos.2 ht_pos
        have hfz : f z = (Real.sqrt z.1)⁻¹ := by
          simp only [f, abs_of_pos ht_pos, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
            Real.rpow_neg ht_pos.le, Real.sqrt_eq_rpow]
        have hfz_ge : 4 / r ≤ f z := by
          rw [hfz, div_le_iff₀ hr, le_inv_mul_iff₀ hsqrt_pos]; linarith
        have hsplit : (4 : ℝ) / r - 2 / r = 2 / r := by ring
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((by linarith : 2 / r ≤ f z - c).trans (le_abs_self _))
      calc ENNReal.ofReal (1 / (16 * r)) * volume Q
          = ENNReal.ofReal (2 / r) * volume A₁ := by
            rw [hvol_A₁, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; field_simp; ring
        _ = ∫⁻ _ in A₁, ENNReal.ofReal (2 / r) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in A₁, ‖f z - c‖ₑ :=
            setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_ball) hpt
        _ ≤ ∫⁻ z in Q, ‖f z - c‖ₑ := lintegral_mono_set hA₁_sub
    · have hpt : ∀ z ∈ A₂, ENNReal.ofReal (1 / r) ≤ ‖f z - c‖ₑ := fun z hz ↦ by
        have ht_pos : 0 < z.1 := (sq_pos_of_pos hr).trans hz.1.1
        have hsqrt_gt : r < Real.sqrt z.1 := (Real.lt_sqrt hr.le).2 hz.1.1
        have hfz : f z = (Real.sqrt z.1)⁻¹ := by
          simp only [f, abs_of_pos ht_pos, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
            Real.rpow_neg ht_pos.le, Real.sqrt_eq_rpow]
        have hfz_le : f z ≤ 1 / r := by rw [hfz, one_div]; exact inv_anti₀ hr hsqrt_gt.le
        have hsplit : (2 : ℝ) / r - 1 / r = 1 / r := by ring
        rw [← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        exact (by linarith : 1 / r ≤ c - f z).trans
          (neg_sub c (f z) ▸ abs_neg (c - f z) ▸ le_abs_self (c - f z))
      calc ENNReal.ofReal (1 / (16 * r)) * volume Q
          ≤ ENNReal.ofReal (1 / r) * volume A₂ := by
            rw [hvol_A₂, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            gcongr
            have hdiff : (1 : ℝ) / r * (1 / 2) - 1 / (16 * r) = 7 / (16 * r) := by
              field_simp; ring
            linarith [show (0 : ℝ) < 7 / (16 * r) by positivity]
        _ = ∫⁻ _ in A₂, ENNReal.ofReal (1 / r) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in A₂, ‖f z - c‖ₑ :=
            setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_ball) hpt
        _ ≤ ∫⁻ z in Q, ‖f z - c‖ₑ := lintegral_mono_set hA₂_sub
  by_contra hne
  have hb : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) < ⊤ := lt_top_iff_ne_top.2 hne
  obtain ⟨N, hN⟩ := exists_nat_gt (parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ)).toReal
  have hrN : (0 : ℝ) < 1 / (16 * (N + 1 : ℝ)) := by positivity
  have h1 := hlb (1 / (16 * (N + 1 : ℝ))) hrN
  rw [show (1 : ℝ) / (16 * (1 / (16 * (N + 1 : ℝ)))) = N + 1 by field_simp] at h1
  have hlt : parabolicBMOSeminormOn f (Set.Ioi 0 ×ˢ Set.univ) < ENNReal.ofReal (N + 1) := by
    rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  exact (hlt.trans_le h1).false

/-- Global negative benchmark: `(t, x) ↦ |t| ^ (-1 / 2)` has `parabolicBMOSeminorm = ⊤`. -/
theorem parabolicBMOSeminorm_abs_rpow_neg_half_eq_top {d : ℕ} :
    parabolicBMOSeminorm
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ |z.1| ^ (-(1 : ℝ) / 2)) = ⊤ :=
  top_unique
    (parabolicBMOSeminormOn_abs_rpow_neg_half_eq_top ▸
      parabolicBMOSeminormOn_le_parabolicBMOSeminorm _ _)

end Examples

end PaperLib.ParabolicBMO

end
