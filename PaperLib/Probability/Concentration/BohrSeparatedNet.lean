module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.ArakInequality.Progressions

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Probability.ArakInequality.FourierLevelSet

/-!
# Rank-Zero Bohr Covering and Maximal Half-Separated Bohr Nets

Provides the rank-zero base case and maximal `1/2`-separated net extraction for Bohr-set
covering by convex generalized arithmetic progressions (CGAPs), proved unconditionally under
standard Lean axioms:
1. Rank-zero Bohr covering measure bound
   (`PaperLib.ProbabilityTheory.leb_le_of_not_subset_closedNhbd_zero`).
2. Maximal `1/2`-separated net extraction via 1D Fejér packing
   (`PaperLib.ProbabilityTheory.exists_halfSeparated_net_le`).

## Main results

* `PaperLib.ProbabilityTheory.leb_le_of_not_subset_closedNhbd_zero`
* `PaperLib.ProbabilityTheory.exists_halfSeparated_net_le`

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 26 (1981), 219–239.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section BaseAndNet

private lemma one_sub_cos_two_pi_eq_two_sin_sq (r : ℝ) :
    1 - Real.cos (2 * Real.pi * r) = 2 * Real.sin (Real.pi * (r - round r)) ^ 2 := by
  set x : ℝ := r - round r
  rw [show 2 * Real.pi * r = 2 * Real.pi * x + (round r : ℤ) * (2 * Real.pi) by simp [x]; ring,
    Real.cos_add_int_mul_two_pi, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]

private lemma eight_mul_torusDist_sq_le_one_sub_cos (r : ℝ) :
    8 * _root_.ProbabilityTheory.torusDist r ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r) := by
  rw [one_sub_cos_two_pi_eq_two_sin_sq, _root_.ProbabilityTheory.torusDist_def]
  set x : ℝ := r - round r
  have hx_le : |x| ≤ 1 / 2 := abs_sub_round r
  have hsin_ge : 2 * |x| ≤ Real.sin (Real.pi * |x|) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg x))
      (by nlinarith [Real.pi_pos])
    rwa [show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by field_simp [Real.pi_ne_zero]] at h
  have hsin_sq : Real.sin (Real.pi * |x|) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hsq := hsin_sq ▸ pow_le_pow_left₀ (by positivity) hsin_ge 2
  nlinarith [sq_abs x]

private lemma integrableOn_torusDist_sq_of_subset_Icc {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (y : ℝ) :
    IntegrableOn (fun u : ℝ ↦ _root_.ProbabilityTheory.torusDist (u * y) ^ 2) A volume := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    simpa [Measure.restrict_apply_univ] using lt_of_le_of_lt (measure_mono hA_sub)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  have hcont : Continuous (fun u : ℝ ↦ _root_.ProbabilityTheory.torusDist (u * y) ^ 2) :=
    (_root_.ProbabilityTheory.continuous_torusDist.comp (continuous_id.mul continuous_const)).pow 2
  refine (integrable_const ((1 / 2 : ℝ) ^ 2)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (_root_.ProbabilityTheory.torusDist_nonneg _)
    (_root_.ProbabilityTheory.torusDist_le_half _) 2

private lemma avg_torusDist_sq_le_of_avg_one_sub_cos_le {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1) (hA_pos : 0 < volume.real A) {η x : ℝ}
    (hx : (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η) :
    (volume.real A)⁻¹ * ∫ u in A, _root_.ProbabilityTheory.torusDist (u * x) ^ 2 ≤ η / 8 := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    simpa [Measure.restrict_apply_univ] using lt_of_le_of_lt (measure_mono hA_sub)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  have hint_cos : IntegrableOn (fun u : ℝ ↦ 1 - Real.cos (2 * Real.pi * u * x)) A volume := by
    refine (integrable_const (2 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * u * x)])]
    linarith [Real.neg_one_le_cos (2 * Real.pi * u * x)]
  have hmono := setIntegral_mono_on ((integrableOn_torusDist_sq_of_subset_Icc hA_sub x).const_mul 8)
    hint_cos hA_meas fun u _ ↦ by
      simpa [mul_assoc] using eight_mul_torusDist_sq_le_one_sub_cos (u * x)
  rw [integral_const_mul] at hmono
  linarith [mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hA_pos.le)]

private lemma preimage_mul_right_Icc (y c d : ℝ) (hy : y ≠ 0) :
    (fun u : ℝ ↦ u * y) ⁻¹' Set.Icc c d =
      if 0 < y then Set.Icc (c / y) (d / y) else Set.Icc (d / y) (c / y) := by
  ext u; simp only [Set.mem_preimage, Set.mem_Icc]
  split_ifs with hy_pos
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff₀ hy_pos).mpr h1, (le_div_iff₀ hy_pos).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff₀ hy_pos).mp h1, (le_div_iff₀ hy_pos).mp h2⟩⟩
  · have hy_neg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy_pos) hy
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff_of_neg hy_neg).mpr h2, (le_div_iff_of_neg hy_neg).mpr h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(le_div_iff_of_neg hy_neg).mp h2, (div_le_iff_of_neg hy_neg).mp h1⟩⟩

private lemma volume_real_preimage_mul_right_Icc (y c d : ℝ) (hy : y ≠ 0) (hcd : c ≤ d) :
    volume.real ((fun u : ℝ ↦ u * y) ⁻¹' Set.Icc c d) = (d - c) / |y| := by
  rw [preimage_mul_right_Icc y c d hy]
  split_ifs with hy_pos
  · rw [Measure.real, Real.volume_Icc, abs_of_pos hy_pos,
      ENNReal.toReal_ofReal (by rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr hcd) hy_pos.le)]
    ring
  · have hy_neg : y < 0 := lt_of_le_of_ne (le_of_not_gt hy_pos) hy
    rw [Measure.real, Real.volume_Icc, abs_of_neg hy_neg, ENNReal.toReal_ofReal
      (by rw [← sub_div]; exact div_nonneg_of_nonpos (sub_nonpos.mpr hcd) hy_neg.le)]
    ring

/-- **Rank-Zero Bohr Covering Bound**: if `A ⊆ [-1, 1]` is measurable with `0 < volume.real A`,
`0 < η`, and the level set
`{x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η}`
is not contained in `[-1, 1]`, then `volume.real A ≤ 12 * Real.sqrt η`. -/
theorem leb_le_of_not_subset_closedNhbd_zero
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A) {η : ℝ} (hη : 0 < η)
    (hnot : ¬ ({x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η} ⊆
      Set.Icc (-1 : ℝ) 1)) :
    volume.real A ≤ 12 * Real.sqrt η := by
  obtain ⟨y₀, hy₀_mem, hy₀_nmem⟩ := Set.not_subset.mp hnot
  change (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * y₀)) ≤ η at hy₀_mem
  have hy₀_abs : 1 < |y₀| := by by_contra hle; push Not at hle; exact hy₀_nmem (abs_le.mp hle)
  have hy₀_ne : y₀ ≠ 0 := abs_pos.mp (zero_lt_one.trans hy₀_abs)
  have havg_td := avg_torusDist_sq_le_of_avg_one_sub_cos_le hA_meas hA_sub hA_pos hy₀_mem
  set δ : ℝ := Real.sqrt η / 2; have hδ_pos : 0 < δ := by positivity
  by_cases hδ_ge : (1 / 2 : ℝ) ≤ δ
  · have : volume.real A ≤ 2 :=
      (measureReal_mono hA_sub (by rw [Real.volume_Icc]; norm_num)).trans_eq
        (by simp [Measure.real, Real.volume_Icc]; norm_num)
    have : 1 ≤ Real.sqrt η := by dsimp [δ] at hδ_ge; linarith
    linarith
  · push Not at hδ_ge
    let B : Set ℝ := {u ∈ A | _root_.ProbabilityTheory.torusDist (u * y₀) ≤ δ}
    have hB_meas : MeasurableSet B := hA_meas.inter (measurableSet_le
      (_root_.ProbabilityTheory.continuous_torusDist.comp
        (continuous_id.mul continuous_const)).measurable measurable_const)
    have hA_fin : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA_sub)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hAB_fin : volume (A \ B) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr hA_fin)).ne
    have hmarkov : δ ^ 2 * volume.real (A \ B) ≤
        ∫ u in A \ B, _root_.ProbabilityTheory.torusDist (u * y₀) ^ 2 := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const hAB_fin)
        ((integrableOn_torusDist_sq_of_subset_Icc hA_sub y₀).mono_set Set.sdiff_subset)
        (hA_meas.diff hB_meas) fun u hu ↦ pow_le_pow_left₀ hδ_pos.le (by
          by_contra hle; push Not at hle; exact hu.2 ⟨hu.1, hle⟩ :
            δ < _root_.ProbabilityTheory.torusDist (u * y₀)).le 2
    have hint_diff_le := setIntegral_mono_set
      (integrableOn_torusDist_sq_of_subset_Icc hA_sub y₀) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ (hu : _ ∈ A \ B) ↦ hu.1)
    have hint_A_le : ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y₀) ^ 2 ≤
        (η / 8) * volume.real A := by
      have h := mul_le_mul_of_nonneg_left havg_td hA_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul, mul_comm] at h
    have hAB_le : volume.real (A \ B) ≤ (1 / 2 : ℝ) * volume.real A := by
      have h1 : (η / 4) * volume.real (A \ B) ≤ (η / 8) * volume.real A :=
        (show δ ^ 2 = η / 4 by dsimp [δ]; rw [div_pow, Real.sq_sqrt hη.le]; ring) ▸
          hmarkov.trans (hint_diff_le.trans hint_A_le)
      nlinarith [hη]
    have hB_ge : (1 / 2 : ℝ) * volume.real A ≤ volume.real B := by
      have hA_le := (measureReal_mono (fun u hu ↦ by
        by_cases hb : u ∈ B <;> [exact Or.inl hb; exact Or.inr ⟨hu, hb⟩] : A ⊆ B ∪ (A \ B))
        (measure_union_lt_top (lt_of_le_of_lt (measure_mono (Set.sep_subset A _))
          (lt_top_iff_ne_top.mpr hA_fin)) (lt_top_iff_ne_top.mpr hAB_fin)).ne).trans
          (measureReal_union_le B (A \ B))
      linarith
    let N : ℕ := Nat.ceil |y₀|; let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hB_cover : B ⊆ ⋃ k ∈ K,
        ((fun u : ℝ ↦ u * y₀) ⁻¹' Set.Icc ((k : ℝ) - δ) ((k : ℝ) + δ)) := fun u hu ↦ by
      have htd : |u * y₀ - (round (u * y₀) : ℝ)| ≤ δ := by
        simpa only [_root_.ProbabilityTheory.torusDist_def] using hu.2
      have h1 : |(round (u * y₀) : ℝ)| ≤ |u * y₀| + |u * y₀ - (round (u * y₀) : ℝ)| := by
        have h := abs_sub_le (round (u * y₀) : ℝ) (u * y₀) 0
        rw [sub_zero, sub_zero, abs_sub_comm (round (u * y₀) : ℝ)] at h; linarith
      have h2 : |u * y₀| ≤ |y₀| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y₀) (abs_le.mpr (hA_sub hu.1))
      have hk_b := abs_lt.mp (show |(round (u * y₀) : ℝ)| < (N : ℝ) + 1 by
        linarith [Nat.le_ceil |y₀|])
      have hk_mem : round (u * y₀) ∈ K := by
        rw [Finset.mem_Icc]
        have hl : ((-(N : ℤ) - 1 : ℤ) : ℝ) < (round (u * y₀) : ℝ) := by push_cast; linarith
        have hr : (round (u * y₀) : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact ⟨by have := Int.cast_lt.mp hl; omega, by have := Int.cast_lt.mp hr; omega⟩
      exact Set.mem_iUnion₂.mpr ⟨round (u * y₀), hk_mem, by
        simp only [Set.mem_preimage, Set.mem_Icc]
        exact ⟨by linarith [(abs_le.mp htd).1], by linarith [(abs_le.mp htd).2]⟩⟩
    have hfin_U : volume (⋃ k ∈ K,
        ((fun u : ℝ ↦ u * y₀) ⁻¹' Set.Icc ((k : ℝ) - δ) ((k : ℝ) + δ))) ≠ ⊤ := by
      refine ((measure_biUnion_finset_le K _).trans_lt (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)).ne
      rw [preimage_mul_right_Icc y₀ _ _ hy₀_ne]
      split_ifs <;> (rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hK_card : (K.card : ℝ) ≤ 5 * |y₀| := by
      have hcard : K.card = 2 * N + 1 := by dsimp only [K]; rw [Int.card_Icc]; omega
      rw [hcard]; push_cast; linarith [Nat.ceil_lt_add_one (abs_nonneg y₀)]
    have hB_vol : volume.real B ≤ 5 * Real.sqrt η :=
      calc volume.real B ≤ volume.real (⋃ k ∈ K,
              ((fun u : ℝ ↦ u * y₀) ⁻¹' Set.Icc ((k : ℝ) - δ) ((k : ℝ) + δ))) :=
            measureReal_mono hB_cover hfin_U
        _ ≤ ∑ k ∈ K, volume.real
              ((fun u : ℝ ↦ u * y₀) ⁻¹' Set.Icc ((k : ℝ) - δ) ((k : ℝ) + δ)) :=
            measureReal_biUnion_finset_le K _
        _ = (K.card : ℝ) * (2 * δ / |y₀|) := by
            simp_rw [fun k : ℤ ↦ show volume.real ((fun u : ℝ ↦ u * y₀) ⁻¹'
              Set.Icc ((k : ℝ) - δ) ((k : ℝ) + δ)) = 2 * δ / |y₀| by
                rw [volume_real_preimage_mul_right_Icc y₀ _ _ hy₀_ne (by linarith)]; ring_nf]
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * |y₀|) * (2 * δ / |y₀|) := by gcongr
        _ = 5 * Real.sqrt η := by field_simp [hy₀_ne]; dsimp only [δ]; ring
    linarith

private def realToEucOneIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 (fun _ : Fin 1 ↦ u)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext _i; simp
  map_smul' _ _ := by ext _i; simp
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private def halfRealToEucOne : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)
  invFun v := 2 * v 0
  left_inv u := by ring
  right_inv v := by ext i; fin_cases i; simp
  map_add' x y := by ext i; simp [add_div]
  map_smul' c x := by ext i; simp [mul_div_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma realToEucOneIso_measurePreserving :
    MeasurePreserving realToEucOneIso volume volume := by
  have heq : (realToEucOneIso : ℝ → EuclideanSpace ℝ (Fin 1)) =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext u i; rfl
  rw [heq]; exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma half_image_eq_smul (A : Set ℝ) :
    (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) '' A =
      (1 / 2 : ℝ) • (realToEucOneIso '' A) := by
  ext v; simp only [Set.mem_image, Set.mem_smul_set]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨realToEucOneIso u, ⟨u, hu, rfl⟩,
      by ext i; simp [realToEucOneIso, div_eq_inv_mul]⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h ▸ by ext i; simp [realToEucOneIso, div_eq_inv_mul]⟩⟩

private lemma measurableSet_halfReal_image {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet ((fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) '' A) :=
  halfRealToEucOne.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hA

private lemma volume_real_image_half_real {A : Set ℝ} (hA_meas : MeasurableSet A) :
    volume.real ((fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) '' A) =
      (1 / 2 : ℝ) * volume.real A := by
  rw [half_image_eq_smul A, Measure.real,
    Measure.addHaar_smul volume (1 / 2 : ℝ) (realToEucOneIso '' A),
    finrank_euclideanSpace_fin, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← Measure.real]
  have hmeas : MeasurableSet (realToEucOneIso '' A) :=
    realToEucOneIso.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      hA_meas
  have hvol : volume (realToEucOneIso '' A) = volume A := by
    rw [← realToEucOneIso_measurePreserving.measure_preimage hmeas.nullMeasurableSet,
      Set.preimage_image_eq A realToEucOneIso.injective]
  simp [Measure.real, hvol]

private lemma setIntegral_image_half_real {A : Set ℝ} (hA_meas : MeasurableSet A)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ v in (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) '' A, f v =
      (1 / 2 : ℝ) * ∫ u in A, f (WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) := by
  have hS_meas : MeasurableSet (realToEucOneIso '' A) :=
    realToEucOneIso.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      hA_meas
  rw [half_image_eq_smul A,
    ← integral_indicator (half_image_eq_smul A ▸ measurableSet_halfReal_image hA_meas)]
  have hsmul := MeasureTheory.Measure.integral_comp_smul
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (((1 / 2 : ℝ) • (realToEucOneIso '' A)).indicator f) (1 / 2 : ℝ)
  simp only [finrank_euclideanSpace_fin, abs_inv, pow_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), smul_eq_mul] at hsmul
  have hind1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((1 / 2 : ℝ) • (realToEucOneIso '' A)).indicator f ((1 / 2 : ℝ) • x)) =
      (realToEucOneIso '' A).indicator (fun x ↦ f ((1 / 2 : ℝ) • x)) := by
    ext x; by_cases hx : x ∈ realToEucOneIso '' A
    · rw [Set.indicator_of_mem (Set.smul_mem_smul_set hx), Set.indicator_of_mem hx]
    · have h12 : (1 / 2 : ℝ) • x ∉ (1 / 2 : ℝ) • (realToEucOneIso '' A) := fun h ↦ by
        rw [Set.smul_mem_smul_set_iff₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h; exact hx h
      rw [Set.indicator_of_notMem h12, Set.indicator_of_notMem hx]
  rw [hind1, integral_indicator hS_meas] at hsmul
  have hmul := congrArg ((1 / 2 : ℝ) * ·) hsmul
  change (1 / 2 : ℝ) * ∫ x in realToEucOneIso '' A, f ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) *
      ((1 / 2 : ℝ)⁻¹ * ∫ x, ((1 / 2 : ℝ) • (realToEucOneIso '' A)).indicator f x) at hmul
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul] at hmul
  rw [← hmul, realToEucOneIso_measurePreserving.setIntegral_image_emb
    realToEucOneIso.toHomeomorph.measurableEmbedding (fun x ↦ f ((1 / 2 : ℝ) • x)) A]
  congr 1; exact setIntegral_congr_fun hA_meas fun u _ ↦ by
    congr 1; ext i; simp [realToEucOneIso, div_eq_inv_mul]

/-- **Maximal Half-Separated Net Bound**: for measurable `A ⊆ [-1, 1]` with `0 < volume.real A`
and `0 < η ≤ 1 / 200`, the level set
`X_η = {x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η}`
admits a nonempty finite `1/2`-separated net `Y ⊆ X_η` such that `X_η ⊆ [Y]_{1/2}`,
`Y.card ≤ 8 * π^2 / volume.real A`, and every `y ∈ Y` satisfies
`(volume.real A)⁻¹ * ∫ u in A, torusDist (u * y) ^ 2 ≤ η / 8`. -/
theorem exists_halfSeparated_net_le
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1)
    (hA_pos : 0 < volume.real A) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 200) :
    ∃ Y : Finset ℝ, Y.Nonempty ∧
      (Y : Set ℝ) ⊆
        {x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η} ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → (1 / 2 : ℝ) ≤ |y₁ - y₂|) ∧
      {x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η} ⊆
        _root_.ProbabilityTheory.closedNhbd (Y : Set ℝ) (1 / 2) ∧
      (Y.card : ℝ) ≤ 8 * Real.pi ^ 2 / volume.real A ∧
      ∀ y ∈ Y, (volume.real A)⁻¹ *
        ∫ u in A, _root_.ProbabilityTheory.torusDist (u * y) ^ 2 ≤ η / 8 := by
  let X : Set ℝ :=
    {x : ℝ | (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤ η}
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    (fun u : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) '' A
  have hS_meas : MeasurableSet S := measurableSet_halfReal_image hA_meas
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rintro v ⟨u, huA, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hu_abs : |u| ≤ 1 := abs_le.mpr (hA_sub huA)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      Finset.sum_singleton, abs_div, Nat.abs_ofNat, Real.sqrt_sq (by positivity : 0 ≤ |u| / 2)]
    linarith
  have hS_vol : volume.real S = (1 / 2 : ℝ) * volume.real A := volume_real_image_half_real hA_meas
  have hS_pos : 0 < volume.real S := by rw [hS_vol]; positivity
  let IsValid : Finset ℝ → Prop := fun Y' ↦
    (Y' : Set ℝ) ⊆ X ∧ ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', y₁ ≠ y₂ → (1 / 2 : ℝ) ≤ |y₁ - y₂|
  have hcard_bound : ∀ Y' : Finset ℝ, IsValid Y' →
      (Y'.card : ℝ) ≤ 8 * Real.pi ^ 2 / volume.real A := by
    intro Y' ⟨hY'_sub, hY'_sep⟩
    let φ : ℝ ↪ EuclideanSpace ℝ (Fin 1) :=
      ⟨fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * y), fun y₁ y₂ h ↦ mul_left_cancel₀
        (by norm_num : (2 : ℝ) ≠ 0) (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
    let Y_E : Finset (EuclideanSpace ℝ (Fin 1)) := Y'.map φ
    have hYE_sep : ∀ w₁ ∈ Y_E, ∀ w₂ ∈ Y_E, w₁ ≠ w₂ → 1 ≤ ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂ hne
      rcases Finset.mem_map.mp hw₁ with ⟨y₁, hy₁, rfl⟩; rcases Finset.mem_map.mp hw₂ with ⟨y₂, hy₂,
        rfl⟩
      have hsep := hY'_sep y₁ hy₁ y₂ hy₂ (fun h ↦ hne (by rw [h]))
      have hnorm : ‖φ y₁ - φ y₂‖ = 2 * |y₁ - y₂| := by
        rw [EuclideanSpace.norm_eq]
        simp only [φ, PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Real.norm_eq_abs, Finset.sum_singleton, sq_abs, Real.sqrt_sq_eq_abs]
        change |2 * y₁ - 2 * y₂| = 2 * |y₁ - y₂|
        rw [show 2 * y₁ - 2 * y₂ = 2 * (y₁ - y₂) by ring, abs_mul, abs_of_pos zero_lt_two]
      linarith
    have hYE_avg : ∀ w₁ ∈ Y_E, ∀ w₂ ∈ Y_E, (volume.real S)⁻¹ *
        ∫ v in S, _root_.ProbabilityTheory.torusDist (inner ℝ v (w₁ - w₂)) ^ 2 ≤ 1 / 400 := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_map.mp hw₁ with ⟨y₁, hy₁, rfl⟩; rcases Finset.mem_map.mp hw₂ with ⟨y₂, hy₂,
        rfl⟩
      have hy₁_td := avg_torusDist_sq_le_of_avg_one_sub_cos_le hA_meas hA_sub hA_pos (hY'_sub hy₁)
      have hy₂_td := avg_torusDist_sq_le_of_avg_one_sub_cos_le hA_meas hA_sub hA_pos (hY'_sub hy₂)
      have hint_eq : ∫ v in S, _root_.ProbabilityTheory.torusDist (inner ℝ v (φ y₁ - φ y₂)) ^ 2 =
          (1 / 2 : ℝ) * ∫ u in A, _root_.ProbabilityTheory.torusDist (u * (y₁ - y₂)) ^ 2 := by
        rw [setIntegral_image_half_real hA_meas]; congr 1
        refine setIntegral_congr_fun hA_meas fun u _ ↦ ?_
        have hinn : inner ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ u / 2)) (φ y₁ - φ y₂) =
            u * (y₁ - y₂) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [φ, PiLp.sub_apply, star_trivial, dotProduct, Finset.univ_unique,
            Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
          change ((2 * y₁ - 2 * y₂) : ℝ) * (u / 2) = u * (y₁ - y₂); ring
        rw [hinn]
      have hi1 := (integrableOn_torusDist_sq_of_subset_Icc hA_sub y₁).const_mul 2
      have hi2 := (integrableOn_torusDist_sq_of_subset_Icc hA_sub y₂).const_mul 2
      have hi12 : IntegrableOn (fun u ↦ 2 * _root_.ProbabilityTheory.torusDist (u * y₁) ^ 2 +
          2 * _root_.ProbabilityTheory.torusDist (u * y₂) ^ 2) A volume := hi1.add hi2
      have hint_sum : ∫ u in A, _root_.ProbabilityTheory.torusDist (u * (y₁ - y₂)) ^ 2 ≤
          2 * (∫ u in A, _root_.ProbabilityTheory.torusDist (u * y₁) ^ 2) +
            2 * (∫ u in A, _root_.ProbabilityTheory.torusDist (u * y₂) ^ 2) :=
        (setIntegral_mono_on (integrableOn_torusDist_sq_of_subset_Icc hA_sub (y₁ - y₂))
          hi12 hA_meas fun u _ ↦ by
            have htri := mul_sub u y₁ y₂ ▸
              _root_.ProbabilityTheory.torusDist_sub_le (u * y₁) (u * y₂)
            have h1 := pow_le_pow_left₀ (_root_.ProbabilityTheory.torusDist_nonneg _) htri 2
            nlinarith [sq_nonneg (_root_.ProbabilityTheory.torusDist (u * y₁) -
              _root_.ProbabilityTheory.torusDist (u * y₂))]).trans_eq
          (by rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul])
      rw [hS_vol, hint_eq, show ((1 / 2 : ℝ) * volume.real A)⁻¹ * ((1 / 2 : ℝ) *
          ∫ u in A, _root_.ProbabilityTheory.torusDist (u * (y₁ - y₂)) ^ 2) =
        (volume.real A)⁻¹ * ∫ u in A, _root_.ProbabilityTheory.torusDist (u * (y₁ -
          y₂)) ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left hint_sum (inv_nonneg.mpr hA_pos.le)]
    have hfejer := _root_.ProbabilityTheory.card_separated_le_of_avg_torusDist_sq_le
      (d := 1) (R₀ := 1) le_rfl zero_lt_one hS_meas hS_sub hS_pos hYE_sep hYE_avg
    rw [Finset.card_map, hS_vol, show 2 * (Real.pi ^ 2 /
        (4 * min (1 / (2 * Real.sqrt ((1 : ℕ) : ℝ))) (1 / (2 * max 1 1)))) ^ 1 /
        ((1 / 2 : ℝ) * volume.real A) = 2 * Real.pi ^ 2 / volume.real A by norm_num; ring] at hfejer
    have hpi_nn : 0 ≤ Real.pi ^ 2 / volume.real A := by positivity
    exact (by simpa [mul_div_assoc] using hfejer :
      (Y'.card : ℝ) ≤ 2 * (Real.pi ^ 2 / volume.real A)).trans (by
      rw [← mul_div_assoc, mul_div_assoc,
        mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hpi_nn)
  have hzero_valid : IsValid ({0} : Finset ℝ) :=
    ⟨fun x hx ↦ by rw [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx
                   change (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * 0)) ≤ η
                   simp [hη_pos.le],
     fun y₁ hy₁ y₂ hy₂ hne ↦ by
       rw [Finset.mem_singleton] at hy₁ hy₂; exact absurd (hy₁.trans hy₂.symm) hne⟩
  let CardSet : Set ℕ := {k : ℕ | ∃ Y' : Finset ℝ, IsValid Y' ∧ Y'.card = k}
  have hCardSet_bdd : BddAbove CardSet := ⟨Nat.floor (8 * Real.pi ^ 2 / volume.real A),
    by rintro k ⟨Y', hY', rfl⟩; exact Nat.le_floor (hcard_bound Y' hY')⟩
  obtain ⟨Y, hY_valid, hY_card⟩ := Nat.sSup_mem (⟨1, {0}, hzero_valid, rfl⟩ : CardSet.Nonempty)
    hCardSet_bdd
  have hY_ne : Y.Nonempty := by
    rw [← Finset.card_pos, hY_card]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_csSup hCardSet_bdd ⟨{0}, hzero_valid, rfl⟩)
  refine ⟨Y, hY_ne, hY_valid.1, hY_valid.2, ?_, hcard_bound Y hY_valid, fun y hyY ↦
    avg_torusDist_sq_le_of_avg_one_sub_cos_le hA_meas hA_sub hA_pos (hY_valid.1 hyY)⟩
  intro x hxX; by_contra hx_nmem
  rw [_root_.ProbabilityTheory.mem_closedNhbd_iff] at hx_nmem; push Not at hx_nmem
  have hx_nmem_Y : x ∉ Y := fun hxY ↦ by
    have h := hx_nmem x hxY
    rw [sub_self, abs_zero] at h
    linarith
  have hins_valid : IsValid (insert x Y) := by
    refine ⟨fun w hw ↦ ?_, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hwY <;> [exact hxX; exact hY_valid.1 hwY]
    · rcases Finset.mem_insert.mp hy₁ with rfl | hy₁'
      · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
        · exact absurd rfl hne
        · exact (hx_nmem y₂ hy₂').le
      · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
        · rw [abs_sub_comm]; exact (hx_nmem y₁ hy₁').le
        · exact hY_valid.2 y₁ hy₁' y₂ hy₂' hne
  have hins_le := le_csSup hCardSet_bdd ⟨insert x Y, hins_valid, rfl⟩
  rw [Finset.card_insert_of_notMem hx_nmem_Y, hY_card] at hins_le; omega

end BaseAndNet

end PaperLib.ProbabilityTheory
