module

public import PaperLib.Geometry.MeanCurvatureBernstein.CylinderSlicing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# De Giorgi Height Bound and Slab Separation for Perimeter Minimizers

This module derives the De Giorgi height bound for global perimeter minimizers in `ℝ^{n+1}`
(`n ≥ 1`) with small tilt-excess relative to `eLast n`:

1. **Equivariance of `perimeterSupport`**: invariance under translation, positive dilation, and
   central inversion (`mem_perimeterSupport_preimage_addRight`,
   `mem_perimeterSupport_preimage_smul`, `mem_perimeterSupport_preimage_neg`).
2. **Unit-ball height bound (`exists_heightBound_of_tiltExcess`)**: if
   `0 ∈ perimeterSupport ⊤ s` and `e = tiltExcess s 0 2 (eLast n) ≤ e₁(n)`, then every
   `z ∈ perimeterSupport ⊤ s ∩ ball 0 1` satisfies `|z (Fin.last n)| ≤ h` where
   `h := C(n) · e^{1 / (4n + 2)} < 1/8`, and for every `ρ, H > 0`
   with `h < H` and `ρ² + H² ≤ 1`, `s` is a.e. empty on `openSlab ρ h H` and a.e. full on
   `openSlab ρ (-H) (-h)`.
3. **Scaled and translated height bound (`exists_heightBound_of_tiltExcess_ball`)**: the same
   estimate centered at any `x₀ ∈ perimeterSupport ⊤ s` at any scale `r > 0`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section PerimeterSupportEquivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[simp] theorem mem_perimeterSupport_preimage_addRight (h : E) (s : Set E) (x : E) :
    x ∈ perimeterSupport (⊤ : Opens E) ((· + h) ⁻¹' s) ↔
      x + h ∈ perimeterSupport (⊤ : Opens E) s := by
  simp only [mem_perimeterSupport_iff, Opens.coe_top, mem_univ, true_and]
  have hmp : MeasurePreserving (· + h) (volume : Measure E) volume :=
    measurePreserving_add_right volume h
  have h1 (r : ℝ) :
      volume (((· + h) ⁻¹' s) ∩ ball x r) = volume (s ∩ ball (x + h) r) := by
    have hpre : (· + h) ⁻¹' (s ∩ ball (x + h) r) = ((· + h) ⁻¹' s) ∩ ball x r := by
      ext z; simp [mem_ball, dist_eq_norm]
    rw [← hpre, hmp.measure_preimage_emb (Homeomorph.addRight h).measurableEmbedding]
  have h2 (r : ℝ) : volume (ball x r \ ((· + h) ⁻¹' s)) = volume (ball (x + h) r \ s) := by
    have hpre : (· + h) ⁻¹' (ball (x + h) r \ s) = ball x r \ ((· + h) ⁻¹' s) := by
      ext z; simp [mem_ball, dist_eq_norm]
    rw [← hpre, hmp.measure_preimage_emb (Homeomorph.addRight h).measurableEmbedding]
  simp only [h1, h2]

theorem mem_perimeterSupport_preimage_neg (s : Set E) (x : E) :
    x ∈ perimeterSupport (⊤ : Opens E) ((-·) ⁻¹' s) ↔
      -x ∈ perimeterSupport (⊤ : Opens E) s := by
  simp only [mem_perimeterSupport_iff, Opens.coe_top, mem_univ, true_and]
  have hmp : MeasurePreserving (-· : E → E) (volume : Measure E) volume :=
    Measure.measurePreserving_neg volume
  have h1 (r : ℝ) : volume (((-·) ⁻¹' s) ∩ ball x r) = volume (s ∩ ball (-x) r) := by
    have hpre : (-·) ⁻¹' (s ∩ ball (-x) r) = ((-·) ⁻¹' s) ∩ ball x r := by
      ext z; simp
    rw [← hpre, hmp.measure_preimage_emb (Homeomorph.neg E).measurableEmbedding]
  have h2 (r : ℝ) : volume (ball x r \ ((-·) ⁻¹' s)) = volume (ball (-x) r \ s) := by
    have hpre : (-·) ⁻¹' (ball (-x) r \ s) = ball x r \ ((-·) ⁻¹' s) := by
      ext z; simp
    rw [← hpre, hmp.measure_preimage_emb (Homeomorph.neg E).measurableEmbedding]
  simp only [h1, h2]

theorem mem_perimeterSupport_preimage_smul {r : ℝ} (hr : 0 < r) (s : Set E) (x : E) :
    x ∈ perimeterSupport (⊤ : Opens E) ((r • ·) ⁻¹' s) ↔
      r • x ∈ perimeterSupport (⊤ : Opens E) s := by
  simp only [mem_perimeterSupport_iff, Opens.coe_top, mem_univ, true_and]
  have hscale (A : Set E) :
      volume ((r • ·) ⁻¹' A) = ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| * volume A :=
    Measure.addHaar_preimage_smul volume hr.ne' A
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹| :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hpos_iff (A : Set E) : 0 < volume ((r • ·) ⁻¹' A) ↔ 0 < volume A := by
    rw [hscale A, pos_iff_ne_zero, pos_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc_pos.ne', h⟩⟩
  have hball (ρ : ℝ) : (r • ·) ⁻¹' ball (r • x) (r * ρ) = ball x ρ := by
    ext z
    simp only [mem_preimage, mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
  constructor
  · intro h ρ hρ
    have h1 := h (ρ / r) (div_pos hρ hr)
    have hrρ : r * (ρ / r) = ρ := mul_div_cancel₀ ρ hr.ne'
    have hpre1 : ((r • ·) ⁻¹' s) ∩ ball x (ρ / r) =
        (r • ·) ⁻¹' (s ∩ ball (r • x) ρ) := by
      rw [← hball (ρ / r), hrρ]; rfl
    have hpre2 : ball x (ρ / r) \ ((r • ·) ⁻¹' s) =
        (r • ·) ⁻¹' (ball (r • x) ρ \ s) := by
      rw [← hball (ρ / r), hrρ]; rfl
    rw [hpre1, hpre2, hpos_iff, hpos_iff] at h1
    exact h1
  · intro h ρ hρ
    have h1 := h (r * ρ) (mul_pos hr hρ)
    have hpre1 : ((r • ·) ⁻¹' s) ∩ ball x ρ =
        (r • ·) ⁻¹' (s ∩ ball (r • x) (r * ρ)) := by
      rw [← hball ρ]; rfl
    have hpre2 : ball x ρ \ ((r • ·) ⁻¹' s) =
        (r • ·) ⁻¹' (ball (r • x) (r * ρ) \ s) := by
      rw [← hball ρ]; rfl
    rw [hpre1, hpre2, hpos_iff, hpos_iff]
    exact h1

end PerimeterSupportEquivariance

section HeightBound

private lemma mem_openSlab_iff {n : ℕ} {ρ a b : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openSlab (n := n) ρ a b ↔
      ‖projInit n z‖ < ρ ∧ a < z (Fin.last n) ∧ z (Fin.last n) < b := by
  conv_lhs => rw [← graphSplitCLE_projInit_last z]
  rw [graphSplitCLE_mem_openSlab_iff, mem_ball_zero_iff, mem_Ioo]

private noncomputable def heightDensityConst (n : ℕ) : ℝ :=
  let p : ℝ≥0 := (n + 1 : ℝ≥0) / (n : ℝ≥0)
  let K : ℝ := ((2 * (n + 1) * eLpNormLESNormFDerivOneConst
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) p : ℝ≥0) : ℝ) ^ (n + 1)
  (K + 1)⁻¹

private lemma heightDensityConst_pos (n : ℕ) : 0 < heightDensityConst n := by
  unfold heightDensityConst
  positivity

private lemma heightDensityConst_mul_pow_le_inter_ball {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ perimeterSupport (⊤ : Opens _) s)
    {r : ℝ} (hr : 0 < r) :
    heightDensityConst n * r ^ (n + 1) ≤ volume.real (s ∩ ball x r) := by
  let p : ℝ≥0 := (n + 1 : ℝ≥0) / (n : ℝ≥0)
  have h1lt : (1 : ℝ≥0) < (n + 1 : ℝ≥0) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hn_ne : (n + 1 : ℝ≥0) ≠ 0 := (zero_lt_one.trans h1lt).ne'
  have hp : NNReal.HolderConjugate
      (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) p := by
    have hfd : (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0) = (n + 1 : ℝ≥0) := by
      simp
    rw [hfd, NNReal.holderConjugate_iff]
    refine ⟨h1lt, ?_⟩
    dsimp only [p]
    rw [inv_div, inv_eq_one_div, ← add_div, add_comm, div_self hn_ne]
  have hlb := hs.ofReal_pow_le_mul_measure_inter_ball hp hr (subset_univ _)
    (fun ρ hρ ↦ (hx.2 ρ hρ).1)
  have hfd_nat : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  rw [hfd_nat] at hlb
  have hfin : volume (s ∩ ball x r) ≠ (∞ : ℝ≥0∞) :=
    measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne
  set C₀ : ℝ≥0 :=
    (2 * (n + 1) * eLpNormLESNormFDerivOneConst
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) p : ℝ≥0) ^ (n + 1)
  have hfin_rhs : (C₀ : ℝ≥0∞) * volume (s ∩ ball x r) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  have hlb' : ENNReal.ofReal (r ^ (n + 1)) ≤ (C₀ : ℝ≥0∞) * volume (s ∩ ball x r) := by
    simpa only [C₀, ENNReal.coe_pow, ENNReal.ofReal_pow hr.le, Nat.cast_add, Nat.cast_one]
      using hlb
  have hreal := ENNReal.toReal_mono hfin_rhs hlb'
  rw [ENNReal.toReal_ofReal (pow_nonneg hr.le _), ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  have hK_nn : 0 ≤ (C₀ : ℝ) := NNReal.zero_le_coe
  have hK_le : r ^ (n + 1) ≤ ((C₀ : ℝ) + 1) * volume.real (s ∩ ball x r) := by
    rw [measureReal_def]
    nlinarith [ENNReal.toReal_nonneg (a := volume (s ∩ ball x r))]
  have hK1_pos : 0 < (C₀ : ℝ) + 1 := by linarith
  have hc_eq : heightDensityConst n = ((C₀ : ℝ) + 1)⁻¹ := by
    unfold heightDensityConst
    simp only [C₀, p, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add,
      NNReal.coe_one, NNReal.coe_natCast]
  rw [hc_eq, inv_mul_le_iff₀ hK1_pos]
  exact hK_le

private lemma heightDensityConst_mul_pow_le_ball_sdiff {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ perimeterSupport (⊤ : Opens _) s)
    {r : ℝ} (hr : 0 < r) :
    heightDensityConst n * r ^ (n + 1) ≤ volume.real (ball x r \ s) := by
  have heq : ball x r \ s = sᶜ ∩ ball x r := by ext y; simp [and_comm]
  rw [heq]
  exact heightDensityConst_mul_pow_le_inter_ball hn hs.compl
    (by rwa [perimeterSupport_compl]) hr

private noncomputable def heightWeight (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x' ↦ smoothStepDown ((9 / 8 : ℝ) ^ 2) ((5 / 4 : ℝ) ^ 2) (‖x'‖ ^ 2)

private noncomputable def heightWeightInt (n : ℕ) : ℝ := ∫ x', heightWeight n x'

private lemma heightWeight_properties (n : ℕ) :
    (∀ x', 0 ≤ heightWeight n x' ∧ heightWeight n x' ≤ 1) ∧
    (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8), heightWeight n x' = 1) ∧
    (tsupport (heightWeight n) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4)) ∧
    Integrable (heightWeight n) volume ∧
    0 < heightWeightInt n := by
  have hr1 : (0 : ℝ) < 9 / 8 := by norm_num
  have hr12 : (9 / 8 : ℝ) < 5 / 4 := by norm_num
  have h01 : ∀ x' : EuclideanSpace ℝ (Fin n),
      0 ≤ heightWeight n x' ∧ heightWeight n x' ≤ 1 :=
    fun x' ↦ ⟨smoothStepDown_nonneg (by nlinarith) _, smoothStepDown_le_one (by nlinarith) _⟩
  have h1 : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8), heightWeight n x' = 1 :=
    fun x' hx' ↦ by
      rw [mem_ball_zero_iff] at hx'
      exact smoothStepDown_eq_one (by nlinarith) (by nlinarith [norm_nonneg x'])
  have hts : tsupport (heightWeight n) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) :=
    tsupport_smoothStepDown_norm_sq_subset hr1 hr12
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (heightWeight n) :=
    (contDiff_smoothStepDown ((9 / 8 : ℝ) ^ 2) ((5 / 4 : ℝ) ^ 2)).comp (contDiff_norm_sq ℝ)
  have hhc : HasCompactSupport (heightWeight n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5 / 4))
      (subset_tsupport _ |>.trans (hts.trans ball_subset_closedBall))
  have hint : Integrable (heightWeight n) volume :=
    hcd.continuous.integrable_of_hasCompactSupport hhc
  have hpos : 0 < heightWeightInt n := by
    have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8)) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hr1).ne' measure_ball_lt_top.ne
    have hle :
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8)) ≤ heightWeightInt n := by
      calc volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8))
          = ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8), (1 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8), heightWeight n x' :=
            setIntegral_congr_fun measurableSet_ball fun x' hx' ↦ (h1 x' hx').symm
        _ ≤ ∫ x', heightWeight n x' :=
            setIntegral_le_integral hint (Eventually.of_forall fun x' ↦ (h01 x').1)
    exact hvol_pos.trans_le hle
  exact ⟨h01, h1, hts, hint, hpos⟩

private lemma measurable_slice_vol {n : ℕ} {t : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (ht_meas : MeasurableSet t) (ρ : ℝ) :
    Measurable (fun u : ℝ ↦
      volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
        graphSplitCLE n (x', u) ∈ t}) := by
  have hjoint : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) |
      p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧ graphSplitCLE n (p.2, p.1) ∈ t} := by
    rw [ofPred_and]
    exact (measurableSet_ball.preimage measurable_snd).inter
      (ht_meas.preimage ((graphSplitCLE n).continuous.measurable.comp
        (measurable_snd.prodMk measurable_fst)))
  exact measurable_measure_prodMk_left hjoint

private lemma integrableOn_slice_vol_real {n : ℕ} {t : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (ht_meas : MeasurableSet t) (ρ a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦
      volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ | graphSplitCLE n (x', u) ∈ t})
      (Ioo a b) volume := by
  have hmeas : Measurable (fun u : ℝ ↦
      volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
        graphSplitCLE n (x', u) ∈ t}) :=
    (measurable_slice_vol ht_meas ρ).ennreal_toReal
  have hfin : volume (Ioo a b) ≠ (∞ : ℝ≥0∞) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded hfin hmeas.aestronglyMeasurable
    (M := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ))
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono fun _ h ↦ h.1)

private lemma volume_real_openSlab_inter_eq_setIntegral {n : ℕ}
    {t : Set (EuclideanSpace ℝ (Fin (n + 1)))} (ht_meas : MeasurableSet t) (ρ a b : ℝ) :
    volume.real (t ∩ openSlab (n := n) ρ a b) =
      ∫ u in Ioo a b,
        volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
          graphSplitCLE n (x', u) ∈ t} := by
  have hpre : graphSplitCLE n ⁻¹' (t ∩ openSlab (n := n) ρ a b) =
      {p : EuclideanSpace ℝ (Fin n) × ℝ |
        p.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧ p.2 ∈ Ioo a b ∧
          graphSplitCLE n p ∈ t} := by
    ext ⟨x', u⟩
    simp only [mem_preimage, mem_inter_iff, graphSplitCLE_mem_openSlab_iff, mem_ofPred_eq]
    tauto
  have hmeas_pre : MeasurableSet (graphSplitCLE n ⁻¹' (t ∩ openSlab (n := n) ρ a b)) :=
    (ht_meas.inter (isOpen_openSlab ρ a b).measurableSet).preimage
      (graphSplitCLE n).continuous.measurable
  have hmp := measurePreserving_graphSplitCLE n
  have hvol_prod : volume (t ∩ openSlab (n := n) ρ a b) =
      ∫⁻ u in Ioo a b,
        volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
          graphSplitCLE n (x', u) ∈ t} := by
    rw [← hmp.measure_preimage_emb (graphSplitCLE n).toHomeomorph.measurableEmbedding,
      Measure.prod_apply_symm hmeas_pre]
    have hsec : ∀ u : ℝ, (Prod.mk · u) ⁻¹' (graphSplitCLE n ⁻¹'
        (t ∩ openSlab (n := n) ρ a b)) =
        if u ∈ Ioo a b then
          {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ | graphSplitCLE n (x', u) ∈ t}
        else ∅ := fun u ↦ by
      by_cases hu : u ∈ Ioo a b
      · simp only [hu, ↓reduceIte]
        ext x'
        simp only [mem_preimage, hpre, mem_ofPred_eq, hu, true_and]
      · simp only [hu, ↓reduceIte]
        ext x'
        simp only [mem_preimage, hpre, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun _ h ↦ absurd h hu
    have hpt_ind : (fun u : ℝ ↦ volume ((Prod.mk · u) ⁻¹' (graphSplitCLE n ⁻¹'
        (t ∩ openSlab (n := n) ρ a b)))) =
        (Ioo a b).indicator (fun u ↦
          volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
            graphSplitCLE n (x', u) ∈ t}) :=
      funext fun u ↦ by
        rw [hsec u]
        by_cases hu : u ∈ Ioo a b
        · simp only [hu, ↓reduceIte, indicator_of_mem]
        · simp only [hu, ↓reduceIte, indicator_of_notMem, not_false_eq_true, measure_empty]
    rw [hpt_ind, lintegral_indicator measurableSet_Ioo]
  have hfin_v : ∀ u : ℝ, volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ |
      graphSplitCLE n (x', u) ∈ t} ≠ (∞ : ℝ≥0∞) := fun u ↦
    measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
  rw [measureReal_def, hvol_prod, ← integral_toReal (measurable_slice_vol ht_meas ρ).aemeasurable
    (Eventually.of_forall fun u ↦ (hfin_v u).lt_top)]
  rfl

/-- Upper height bound for a measurable global perimeter minimizer with
`0 ∈ perimeterSupport ⊤ s`: every `z₀ ∈ perimeterSupport ⊤ s ∩ ball 0 1` with
`z₀ (Fin.last n) > 0` satisfies `r ^ (2n + 1) ≤ C_pow(n) √E(s, 0, 2, eLast n)` where
`r = min (z₀_n / 3) (1 / 8)`. -/
private lemma upper_height_pow_le_sqrt_tiltExcess {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs_meas : MeasurableSet s) (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s)
    (he_small : tiltExcess s 0 2 (eLast n) < heightWeightInt n / (3 * 2 ^ n))
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₀ : z₀ ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1)
    (ht₀_pos : 0 < z₀ (Fin.last n)) :
    let c_d := heightDensityConst n
    let c₁ := min (heightWeightInt n / 3) (c_d / 4)
    let r := min (z₀ (Fin.last n) / 3) (1 / 8)
    r ^ (2 * n + 1) ≤ (6 * sliceProductConst n (5 / 4) 2 / (c_d * c₁)) *
      Real.sqrt (tiltExcess s 0 2 (eLast n)) := by
  intro c_d c₁ r
  obtain ⟨hη_01, hη_1, hη_tsupp, hη_int, hW_pos⟩ := heightWeight_properties n
  set η := heightWeight n
  set W := heightWeightInt n
  set e := tiltExcess s 0 2 (eLast n)
  set t₀ := z₀ (Fin.last n)
  have hc_d_pos : 0 < c_d := heightDensityConst_pos n
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le8 : r ≤ 1 / 8 := min_le_right _ _
  have hr_le_t : r ≤ t₀ / 3 := min_le_left _ _
  have ht₀_lt1 : t₀ < 1 := by
    have hnorm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.2
    have hsq := norm_sq_eq_projInit_add_last z₀
    have hle : t₀ ^ 2 ≤ ‖z₀‖ ^ 2 := by
      dsimp only [t₀]; nlinarith [sq_nonneg ‖projInit n z₀‖]
    nlinarith [norm_nonneg z₀]
  let w : ℝ → ℝ := fun t ↦ ∫ x' : EuclideanSpace ℝ (Fin n), η x' *
    s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (contDiff_smoothStepDown ((9 / 8 : ℝ) ^ 2) ((5 / 4 : ℝ) ^ 2)).comp (contDiff_norm_sq ℝ)
  have hw_meas : Measurable w := by
    have hjoint : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        η p.2 * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          (graphSplitCLE n (p.2, p.1))) :=
      (hη_cd.continuous.measurable.comp measurable_snd).mul
        ((measurable_const.indicator hs_meas).comp
          ((graphSplitCLE n).continuous.measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hw_slice_int (t : ℝ) : Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      η x' * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (graphSplitCLE n (x', t))) volume := by
    refine hη_int.mono' ?_ (Eventually.of_forall fun x' ↦ ?_)
    · exact (hη_cd.continuous.measurable.mul ((measurable_const.indicator hs_meas).comp
        ((graphSplitCLE n).continuous.measurable.comp
          (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
    · by_cases hm : graphSplitCLE n (x', t) ∈ s
      · simp [hm, abs_of_nonneg (hη_01 x').1]
      · simp [hm, (hη_01 x').1]
  have hw_bd (t : ℝ) : 0 ≤ w t ∧ w t ≤ W := by
    refine ⟨integral_nonneg fun x' ↦ mul_nonneg (hη_01 x').1 ?_,
      integral_mono (hw_slice_int t) hη_int fun x' ↦ ?_⟩
    · by_cases hm : graphSplitCLE n (x', t) ∈ s <;> simp [hm]
    · by_cases hm : graphSplitCLE n (x', t) ∈ s
      · rw [indicator_of_mem hm, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hm, mul_zero]; exact (hη_01 x').1
  have hw_le_vol (t : ℝ) : w t ≤
      volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
        graphSplitCLE n (x', t) ∈ s} := by
    set Et : Set (EuclideanSpace ℝ (Fin n)) :=
      {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) | graphSplitCLE n (x', t) ∈ s}
    have hEt_meas : MeasurableSet Et :=
      measurableSet_ball.inter (hs_meas.preimage ((graphSplitCLE n).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)))
    have hEt_fin : volume Et ≠ (∞ : ℝ≥0∞) :=
      measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
    have hpt : ∀ x' : EuclideanSpace ℝ (Fin n),
        η x' * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (graphSplitCLE n (x', t)) ≤
          Et.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x' := fun x' ↦ by
      by_cases hmem : x' ∈ Et
      · rw [indicator_of_mem hmem, Pi.one_apply, indicator_of_mem hmem.2, Pi.one_apply, mul_one]
        exact (hη_01 x').2
      · rw [indicator_of_notMem hmem]
        by_cases hxs : graphSplitCLE n (x', t) ∈ s
        · have hxB : x' ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) :=
            fun hb ↦ hmem ⟨hb, hxs⟩
          have hη0 : η x' = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hη_tsupp hm)
          simp [hη0]
        · simp [hxs]
    have hEt_int : Integrable (Et.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
      (integrable_indicator_iff hEt_meas).mpr (integrableOn_const hEt_fin)
    calc w t ≤ ∫ x', Et.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x' :=
          integral_mono (hw_slice_int t) hEt_int hpt
      _ = volume.real Et := integral_indicator_one hEt_meas
  have hW_sub_le_vol (t : ℝ) : W - w t ≤
      volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
        graphSplitCLE n (x', t) ∉ s} := by
    set Etc : Set (EuclideanSpace ℝ (Fin n)) :=
      {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) | graphSplitCLE n (x', t) ∉ s}
    have hEtc_meas : MeasurableSet Etc :=
      measurableSet_ball.inter (hs_meas.compl.preimage ((graphSplitCLE n).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)))
    have hEtc_fin : volume Etc ≠ (∞ : ℝ≥0∞) :=
      measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
    have hsub_eq : W - w t = ∫ x', (η x' - η x' *
        s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))) :=
      (integral_sub hη_int (hw_slice_int t)).symm
    have hpt : ∀ x' : EuclideanSpace ℝ (Fin n),
        η x' - η x' * s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (graphSplitCLE n (x', t)) ≤
          Etc.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x' := fun x' ↦ by
      by_cases hmem : x' ∈ Etc
      · rw [indicator_of_mem hmem, Pi.one_apply, indicator_of_notMem hmem.2, mul_zero, sub_zero]
        exact (hη_01 x').2
      · rw [indicator_of_notMem hmem]
        by_cases hxs : graphSplitCLE n (x', t) ∈ s
        · simp [hxs]
        · have hxB : x' ∉ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) :=
            fun hb ↦ hmem ⟨hb, hxs⟩
          have hη0 : η x' = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hη_tsupp hm)
          simp [hη0]
    have hEtc_int : Integrable (Etc.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
      (integrable_indicator_iff hEtc_meas).mpr (integrableOn_const hEtc_fin)
    calc W - w t = ∫ x', (η x' - η x' *
            s.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))) :=
          hsub_eq
      _ ≤ ∫ x', Etc.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x' :=
          integral_mono (hη_int.sub (hw_slice_int t)) hEtc_int hpt
      _ = volume.real Etc := integral_indicator_one hEtc_meas
  -- Fubini lower bounds on `I₁ = (-r, r)` and `I₂ = (t₀ - r, t₀ + r)`.
  set I₁ : Set ℝ := Ioo (-r) r
  set I₂ : Set ℝ := Ioo (t₀ - r) (t₀ + r)
  have hI₁_vol : volume.real I₁ = 2 * r := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hI₂_vol : volume.real I₂ = 2 * r := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hI₁_fin : volume I₁ < (∞ : ℝ≥0∞) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hI₂_fin : volume I₂ < (∞ : ℝ≥0∞) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hint_W : IntegrableOn (fun t ↦ W - w t) I₁ volume := by
    refine Measure.integrableOn_of_bounded hI₁_fin.ne
      (measurable_const.sub hw_meas).aestronglyMeasurable (M := W)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw_bd t).2)]
    linarith [(hw_bd t).1]
  have hint_w : IntegrableOn w I₂ volume := by
    refine Measure.integrableOn_of_bounded hI₂_fin.ne hw_meas.aestronglyMeasurable (M := W)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_bd t).1]
    exact (hw_bd t).2
  have hlb_I₁ : c_d * r ^ (n + 1) ≤ ∫ t in I₁, (W - w t) := by
    have hdens := heightDensityConst_mul_pow_le_ball_sdiff hn hs h0 hr_pos
    have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ openSlab (9 / 8) (-r) r := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have hlast : |z (Fin.last n)| ≤ ‖z‖ := by
        have hsq := norm_sq_eq_projInit_add_last z
        have h1 : (z (Fin.last n)) ^ 2 ≤ ‖z‖ ^ 2 := by
          nlinarith [sq_nonneg ‖projInit n z‖]
        rw [← sq_abs] at h1
        nlinarith [abs_nonneg (z (Fin.last n)), norm_nonneg z]
      exact mem_openSlab_iff.mpr
        ⟨(norm_projInit_le z).trans_lt (hz.trans_le (by linarith)),
          abs_lt.mp (hlast.trans_lt hz)⟩
    have hsdiff_eq : openSlab (n := n) (9 / 8) (-r) r \ s = sᶜ ∩ openSlab (9 / 8) (-r) r := by
      ext z; simp [and_comm]
    have hslab_fin : volume (sᶜ ∩ openSlab (n := n) (9 / 8) (-r) r) ≠ (∞ : ℝ≥0∞) :=
      measure_ne_top_of_subset (inter_subset_right.trans
        (openSlab_subset_ball (R := 2) (by norm_num) (by nlinarith) (by nlinarith)))
        measure_ball_lt_top.ne
    have hvol_le : volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r \ s) ≤
        volume.real (sᶜ ∩ openSlab (n := n) (9 / 8) (-r) r) := by
      rw [← hsdiff_eq]
      exact ENNReal.toReal_mono (hsdiff_eq.symm ▸ hslab_fin)
        (measure_mono (sdiff_subset_sdiff_left hball_sub))
    have hslab_eq := volume_real_openSlab_inter_eq_setIntegral hs_meas.compl (9 / 8) (-r) r
    have hslice_le : ∀ t ∈ I₁,
        volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8) |
          graphSplitCLE n (x', t) ∈ sᶜ} ≤ W - w t := fun t _ ↦ by
      set A : Set (EuclideanSpace ℝ (Fin n)) :=
        {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8) | graphSplitCLE n (x', t) ∈ sᶜ}
      have hA_meas : MeasurableSet A :=
        measurableSet_ball.inter (hs_meas.compl.preimage
          ((graphSplitCLE n).continuous.measurable.comp (measurable_id.prodMk measurable_const)))
      have hA_fin : volume A ≠ (∞ : ℝ≥0∞) :=
        measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
      have hA_int : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
        (integrable_indicator_iff hA_meas).mpr (integrableOn_const hA_fin)
      dsimp only [W, heightWeightInt, w]
      rw [← integral_indicator_one hA_meas, ← integral_sub hη_int (hw_slice_int t)]
      refine integral_mono hA_int (hη_int.sub (hw_slice_int t)) fun x' ↦ ?_
      by_cases hm : x' ∈ A
      · rw [indicator_of_mem hm, Pi.one_apply, indicator_of_notMem hm.2, mul_zero, sub_zero,
          hη_1 x' hm.1]
      · rw [indicator_of_notMem hm]
        by_cases hxs : graphSplitCLE n (x', t) ∈ s
        · simp [hxs]
        · simp [hxs, (hη_01 x').1]
    exact hdens.trans (hvol_le.trans (hslab_eq.le.trans
      (setIntegral_mono_on (integrableOn_slice_vol_real hs_meas.compl (9 / 8) (-r) r)
        hint_W measurableSet_Ioo hslice_le)))
  have hlb_I₂ : c_d * r ^ (n + 1) ≤ ∫ t in I₂, w t := by
    have hdens := heightDensityConst_mul_pow_le_inter_ball hn hs hz₀.1 hr_pos
    have hball_sub : ball z₀ r ⊆ openSlab (9 / 8) (t₀ - r) (t₀ + r) := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have hz0_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.2
      have hnorm_z : ‖z‖ < 9 / 8 := by
        have htr := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at htr
        linarith
      have hlast : |z (Fin.last n) - t₀| ≤ ‖z - z₀‖ := by
        have hsq := norm_sq_eq_projInit_add_last (z - z₀)
        have h1 : ((z - z₀) (Fin.last n)) ^ 2 ≤ ‖z - z₀‖ ^ 2 := by
          nlinarith [sq_nonneg ‖projInit n (z - z₀)‖]
        have hsub : (z - z₀) (Fin.last n) = z (Fin.last n) - t₀ := rfl
        rw [hsub, ← sq_abs] at h1
        nlinarith [abs_nonneg (z (Fin.last n) - t₀), norm_nonneg (z - z₀)]
      have habs := abs_lt.mp (hlast.trans_lt hz)
      exact mem_openSlab_iff.mpr
        ⟨(norm_projInit_le z).trans_lt hnorm_z, by linarith, by linarith⟩
    have hslab_fin :
        volume (s ∩ openSlab (n := n) (9 / 8) (t₀ - r) (t₀ + r)) ≠ (∞ : ℝ≥0∞) :=
      measure_ne_top_of_subset (inter_subset_right.trans
        (openSlab_subset_ball (R := 2) (by norm_num) (by nlinarith) (by nlinarith)))
        measure_ball_lt_top.ne
    have hvol_le : volume.real (s ∩ ball z₀ r) ≤
        volume.real (s ∩ openSlab (n := n) (9 / 8) (t₀ - r) (t₀ + r)) :=
      ENNReal.toReal_mono hslab_fin (measure_mono (inter_subset_inter_right s hball_sub))
    have hslab_eq := volume_real_openSlab_inter_eq_setIntegral hs_meas (9 / 8) (t₀ - r) (t₀ + r)
    have hslice_le : ∀ t ∈ I₂,
        volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8) |
          graphSplitCLE n (x', t) ∈ s} ≤ w t := fun t _ ↦ by
      set A : Set (EuclideanSpace ℝ (Fin n)) :=
        {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 8) | graphSplitCLE n (x', t) ∈ s}
      have hA_meas : MeasurableSet A :=
        measurableSet_ball.inter (hs_meas.preimage ((graphSplitCLE n).continuous.measurable.comp
          (measurable_id.prodMk measurable_const)))
      have hA_fin : volume A ≠ (∞ : ℝ≥0∞) :=
        measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
      have hA_int : Integrable (A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
        (integrable_indicator_iff hA_meas).mpr (integrableOn_const hA_fin)
      rw [← integral_indicator_one hA_meas]
      refine integral_mono hA_int (hw_slice_int t) fun x' ↦ ?_
      by_cases hm : x' ∈ A
      · rw [indicator_of_mem hm, Pi.one_apply, indicator_of_mem hm.2, Pi.one_apply, mul_one,
          hη_1 x' hm.1]
      · rw [indicator_of_notMem hm]
        refine mul_nonneg (hη_01 x').1 ?_
        by_cases hxs : graphSplitCLE n (x', t) ∈ s <;> simp [hxs]
    exact hdens.trans (hvol_le.trans (hslab_eq.le.trans
      (setIntegral_mono_on (integrableOn_slice_vol_real hs_meas (9 / 8) (t₀ - r) (t₀ + r))
        hint_w measurableSet_Ioo hslice_le)))
  -- Split `I₁` and `I₂` at threshold `α = c₁ * r^n`.
  set α : ℝ := c₁ * r ^ n
  have hr_pow_le1 : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le (by linarith)
  have hα_pos : 0 < α := mul_pos hc₁_pos (pow_pos hr_pos n)
  have hα_le_W3 : α ≤ W / 3 := by
    have hc1_W : c₁ ≤ W / 3 := min_le_left _ _
    nlinarith
  have hα_le_cd : α ≤ c_d * r ^ n / 4 := by
    have hc1_cd : c₁ ≤ c_d / 4 := min_le_right _ _
    have hpow : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
    nlinarith
  set G₁ : Set ℝ := {t ∈ I₁ | α ≤ W - w t}
  set B₁ : Set ℝ := {t ∈ G₁ | w t < W / 3}
  set M₁ : Set ℝ := {t ∈ G₁ | W / 3 ≤ w t}
  set G₂ : Set ℝ := {t ∈ I₂ | α ≤ w t}
  set B₂ : Set ℝ := {t ∈ G₂ | 2 * W / 3 < w t}
  set M₂ : Set ℝ := {t ∈ G₂ | w t ≤ 2 * W / 3}
  have hG₁_sub : G₁ ⊆ I₁ := fun _ h ↦ h.1
  have hG₂_sub : G₂ ⊆ I₂ := fun _ h ↦ h.1
  have hB₁_sub_I₁ : B₁ ⊆ I₁ := fun _ h ↦ h.1.1
  have hB₂_sub_I₂ : B₂ ⊆ I₂ := fun _ h ↦ h.1.1
  have hG₁_meas : MeasurableSet G₁ :=
    measurableSet_Ioo.inter ((measurable_const.sub hw_meas) measurableSet_Ici)
  have hB₁_meas : MeasurableSet B₁ := hG₁_meas.inter (hw_meas measurableSet_Iio)
  have hM₁_meas : MeasurableSet M₁ := hG₁_meas.inter (hw_meas measurableSet_Ici)
  have hG₂_meas : MeasurableSet G₂ := measurableSet_Ioo.inter (hw_meas measurableSet_Ici)
  have hB₂_meas : MeasurableSet B₂ := hG₂_meas.inter (hw_meas measurableSet_Ioi)
  have hM₂_meas : MeasurableSet M₂ := hG₂_meas.inter (hw_meas measurableSet_Iic)
  -- Lower bounds on `volume.real G₁` and `volume.real G₂`.
  have hG₁_vol : c_d * r ^ (n + 1) / (2 * W) ≤ volume.real G₁ := by
    have hI₁_eq : I₁ = G₁ ∪ (I₁ \ G₁) := (union_sdiff_cancel hG₁_sub).symm
    have hsplit : ∫ t in I₁, (W - w t) =
        (∫ t in G₁, (W - w t)) + ∫ t in I₁ \ G₁, (W - w t) := by
      conv_lhs => rw [hI₁_eq]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff hG₁_meas)
        (hint_W.mono_set hG₁_sub) (hint_W.mono_set sdiff_subset)
    have h1 : ∫ t in G₁, (W - w t) ≤ W * volume.real G₁ := by
      have hle := setIntegral_mono_on (hint_W.mono_set hG₁_sub)
        (integrableOn_const (C := W) ((measure_mono hG₁_sub).trans_lt hI₁_fin).ne) hG₁_meas
        fun t _ ↦ (by linarith [(hw_bd t).1] : W - w t ≤ W)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle
    have h2 : ∫ t in I₁ \ G₁, (W - w t) ≤ α * (2 * r) := by
      have hle := setIntegral_mono_on (hint_W.mono_set sdiff_subset)
        (integrableOn_const (C := α) ((measure_mono sdiff_subset).trans_lt hI₁_fin).ne)
        (measurableSet_Ioo.diff hG₁_meas) fun t ht ↦ by
          by_contra hnot; push Not at hnot; exact ht.2 ⟨ht.1, hnot.le⟩
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      have hvol_le : volume.real (I₁ \ G₁) ≤ 2 * r := by
        rw [← hI₁_vol]
        exact ENNReal.toReal_mono hI₁_fin.ne (measure_mono sdiff_subset)
      exact hle.trans (mul_le_mul_of_nonneg_left hvol_le hα_pos.le)
    have hα_2r : α * (2 * r) ≤ c_d * r ^ (n + 1) / 2 := by
      rw [pow_succ]; nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hG₂_vol : c_d * r ^ (n + 1) / (2 * W) ≤ volume.real G₂ := by
    have hI₂_eq : I₂ = G₂ ∪ (I₂ \ G₂) := (union_sdiff_cancel hG₂_sub).symm
    have hsplit : ∫ t in I₂, w t = (∫ t in G₂, w t) + ∫ t in I₂ \ G₂, w t := by
      conv_lhs => rw [hI₂_eq]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioo.diff hG₂_meas)
        (hint_w.mono_set hG₂_sub) (hint_w.mono_set sdiff_subset)
    have h1 : ∫ t in G₂, w t ≤ W * volume.real G₂ := by
      have hle := setIntegral_mono_on (hint_w.mono_set hG₂_sub)
        (integrableOn_const (C := W) ((measure_mono hG₂_sub).trans_lt hI₂_fin).ne) hG₂_meas
        fun t _ ↦ (hw_bd t).2
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle
    have h2 : ∫ t in I₂ \ G₂, w t ≤ α * (2 * r) := by
      have hle := setIntegral_mono_on (hint_w.mono_set sdiff_subset)
        (integrableOn_const (C := α) ((measure_mono sdiff_subset).trans_lt hI₂_fin).ne)
        (measurableSet_Ioo.diff hG₂_meas) fun t ht ↦ by
          by_contra hnot; push Not at hnot; exact ht.2 ⟨ht.1, hnot.le⟩
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      have hvol_le : volume.real (I₂ \ G₂) ≤ 2 * r := by
        rw [← hI₂_vol]
        exact ENNReal.toReal_mono hI₂_fin.ne (measure_mono sdiff_subset)
      exact hle.trans (mul_le_mul_of_nonneg_left hvol_le hα_pos.le)
    have hα_2r : α * (2 * r) ≤ c_d * r ^ (n + 1) / 2 := by
      rw [pow_succ]; nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- By `slab_monotonicity`, at least one of `B₁`, `B₂` has measure zero.
  have hB_zero : volume B₁ = 0 ∨ volume B₂ = 0 := by
    by_contra hboth
    push Not at hboth
    have hB₁_pos : 0 < volume B₁ := pos_iff_ne_zero.mpr hboth.1
    have hB₂_pos : 0 < volume B₂ := pos_iff_ne_zero.mpr hboth.2
    have hB₁_sub : B₁ ⊆ Ioo (-(9 / 8 : ℝ)) r := fun t ht ↦
      ⟨by linarith [ht.1.1.1], ht.1.1.2⟩
    have hB₂_sub : B₂ ⊆ Ioo (t₀ - r) (9 / 8) := fun t ht ↦
      ⟨ht.1.1.1, by linarith [ht.1.1.2]⟩
    have hslab :=
      slab_monotonicity hs_meas hs.1 0 (LinearIsometryEquiv.refl ℝ _)
        (r₁ := 9 / 8) (r₂ := 5 / 4) (h := 9 / 8) (R := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (c₁ := r) (c₂ := t₀ - r) (by linarith) (by linarith) (by linarith)
        hB₁_meas hB₂_meas hB₁_sub hB₂_sub hB₁_pos hB₂_pos
    simp only [LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hslab
    have hB₁_fin : volume B₁ < (∞ : ℝ≥0∞) :=
      (measure_mono hB₁_sub_I₁).trans_lt hI₁_fin
    have hB₂_fin : volume B₂ < (∞ : ℝ≥0∞) :=
      (measure_mono hB₂_sub_I₂).trans_lt hI₂_fin
    have hB₁_rpos : 0 < volume.real B₁ := ENNReal.toReal_pos hB₁_pos.ne' hB₁_fin.ne
    have hB₂_rpos : 0 < volume.real B₂ := ENNReal.toReal_pos hB₂_pos.ne' hB₂_fin.ne
    have hint_B₁ : IntegrableOn w B₁ volume :=
      Measure.integrableOn_of_bounded hB₁_fin.ne hw_meas.aestronglyMeasurable (M := W)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_bd t).1]; exact (hw_bd t).2)
    have hint_B₂ : IntegrableOn w B₂ volume :=
      Measure.integrableOn_of_bounded hB₂_fin.ne hw_meas.aestronglyMeasurable (M := W)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_bd t).1]; exact (hw_bd t).2)
    have havg₁ : (⨍ t in B₁, w t) ≤ W / 3 := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hB₁_rpos]
      have hle := setIntegral_mono_on hint_B₁ (integrableOn_const hB₁_fin.ne) hB₁_meas
        fun t ht ↦ ht.2.le
      rwa [setIntegral_const, smul_eq_mul] at hle
    have havg₂ : 2 * W / 3 ≤ ⨍ t in B₂, w t := by
      rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hB₂_rpos]
      have hle := setIntegral_mono_on (integrableOn_const hB₂_fin.ne) hint_B₂ hB₂_meas
        fun t ht ↦ ht.2.le
      rwa [setIntegral_const, smul_eq_mul] at hle
    have hslab' : (⨍ t in B₂, w t) ≤ (⨍ t in B₁, w t) + 2 ^ n * e := hslab
    have hcontra : W / 3 ≤ 2 ^ n * e := by linarith
    have he_lt : 2 ^ n * e < W / 3 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * 2 ^ n)).mp he_small
      linarith
    linarith
  -- Apply `lintegral_slice_mul_compl_le_sqrt_tiltExcess` on whichever `M_i` carries `G_i`.
  have hmarkov : ∀ (M : Set ℝ), MeasurableSet M → M ⊆ Ioo (-(5 / 4 : ℝ)) (5 / 4) →
      (∀ t ∈ M, W / 3 * α ≤
        volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
          graphSplitCLE n (x', t) ∈ s} *
        volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
          graphSplitCLE n (x', t) ∉ s}) →
      W / 3 * α * volume.real M ≤ sliceProductConst n (5 / 4) 2 * Real.sqrt e :=
    fun M hM_meas hM_sub hpt ↦ by
      have hsp :=
        lintegral_slice_mul_compl_le_sqrt_tiltExcess hs_meas hs 0
          (LinearIsometryEquiv.refl ℝ _) (r := 5 / 4) (h := 5 / 4) (R := 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hsp
      have hle_enn : ENNReal.ofReal (W / 3 * α) * volume M ≤
          ENNReal.ofReal (sliceProductConst n (5 / 4) 2 * Real.sqrt e) := by
        calc ENNReal.ofReal (W / 3 * α) * volume M
            = ∫⁻ _ in M, ENNReal.ofReal (W / 3 * α) := by rw [setLIntegral_const]
          _ ≤ ∫⁻ t in M,
                volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∈ s} *
                volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∉ s} := by
              refine setLIntegral_mono' hM_meas fun t ht ↦ ?_
              have hfin1 : volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∈ s} ≠ (∞ : ℝ≥0∞) :=
                measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
              have hfin2 : volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∉ s} ≠ (∞ : ℝ≥0∞) :=
                measure_ne_top_of_subset (fun _ h ↦ h.1) measure_ball_lt_top.ne
              rw [← ofReal_measureReal hfin1, ← ofReal_measureReal hfin2,
                ← ENNReal.ofReal_mul measureReal_nonneg]
              exact ENNReal.ofReal_le_ofReal (hpt t ht)
          _ ≤ ∫⁻ t in Ioo (-(5 / 4 : ℝ)) (5 / 4),
                volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∈ s} *
                volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
                  graphSplitCLE n (x', t) ∉ s} := lintegral_mono_set hM_sub
          _ ≤ ENNReal.ofReal (sliceProductConst n (5 / 4) 2 * Real.sqrt e) := hsp
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal
          (mul_nonneg (sliceProductConst_pos n (by norm_num) two_pos).le (Real.sqrt_nonneg _))]
        at hreal
      exact hreal
  have hfinal_mul :
      (c_d * c₁ / 6) * r ^ (2 * n + 1) ≤ sliceProductConst n (5 / 4) 2 * Real.sqrt e := by
    have hkey : W / 3 * α * (c_d * r ^ (n + 1) / (2 * W)) ≤
        sliceProductConst n (5 / 4) 2 * Real.sqrt e := by
      rcases hB_zero with hB₁0 | hB₂0
      · have hG₁_eq : volume.real G₁ = volume.real M₁ := by
          have hunion : G₁ = B₁ ∪ M₁ := by
            ext t; simp only [B₁, M₁, mem_union, mem_ofPred_eq]
            exact ⟨fun h ↦ (lt_or_ge (w t) (W / 3)).imp
                (fun h' ↦ ⟨h, h'⟩) (fun h' ↦ ⟨h, h'⟩),
              fun h ↦ h.elim And.left And.left⟩
          have hdisj : Disjoint B₁ M₁ := disjoint_left.mpr fun t h1 h2 ↦ h1.2.not_ge h2.2
          rw [measureReal_def, measureReal_def, hunion, measure_union hdisj hM₁_meas, hB₁0,
            zero_add]
        have hM₁_sub : M₁ ⊆ Ioo (-(5 / 4 : ℝ)) (5 / 4) := fun t ht ↦
          ⟨by linarith [ht.1.1.1], by linarith [ht.1.1.2]⟩
        have hM₁_bd := hmarkov M₁ hM₁_meas hM₁_sub fun t ht ↦
          mul_le_mul (ht.2.trans (hw_le_vol t)) (ht.1.2.trans (hW_sub_le_vol t)) hα_pos.le
            measureReal_nonneg
        exact (mul_le_mul_of_nonneg_left (hG₁_vol.trans_eq hG₁_eq) (by positivity)).trans
          hM₁_bd
      · have hG₂_eq : volume.real G₂ = volume.real M₂ := by
          have hunion : G₂ = B₂ ∪ M₂ := by
            ext t; simp only [B₂, M₂, mem_union, mem_ofPred_eq]
            exact ⟨fun h ↦ (lt_or_ge (2 * W / 3) (w t)).imp
                (fun h' ↦ ⟨h, h'⟩) (fun h' ↦ ⟨h, h'⟩),
              fun h ↦ h.elim And.left And.left⟩
          have hdisj : Disjoint B₂ M₂ := disjoint_left.mpr fun t h1 h2 ↦ h1.2.not_ge h2.2
          rw [measureReal_def, measureReal_def, hunion, measure_union hdisj hM₂_meas, hB₂0,
            zero_add]
        have hM₂_sub : M₂ ⊆ Ioo (-(5 / 4 : ℝ)) (5 / 4) := fun t ht ↦
          ⟨by linarith [ht.1.1.1], by linarith [ht.1.1.2]⟩
        have hM₂_bd := hmarkov M₂ hM₂_meas hM₂_sub fun t ht ↦ by
          have h1 : α ≤ volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
              graphSplitCLE n (x', t) ∈ s} := ht.1.2.trans (hw_le_vol t)
          have h2 : W / 3 ≤ volume.real {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (5 / 4) |
              graphSplitCLE n (x', t) ∉ s} :=
            (by linarith [ht.2] : W / 3 ≤ W - w t).trans (hW_sub_le_vol t)
          rw [mul_comm (W / 3)]
          exact mul_le_mul h1 h2 (by positivity) measureReal_nonneg
        exact (mul_le_mul_of_nonneg_left (hG₂_vol.trans_eq hG₂_eq) (by positivity)).trans
          hM₂_bd
    have hpow_eq : r ^ n * r ^ (n + 1) = r ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hsimp : W / 3 * α * (c_d * r ^ (n + 1) / (2 * W)) =
        (c_d * c₁ / 6) * r ^ (2 * n + 1) := by
      dsimp only [α]
      rw [← hpow_eq]
      field_simp [hW_pos.ne']
      ring
    rwa [hsimp] at hkey
  have h1 :
      r ^ (2 * n + 1) ≤ (6 * sliceProductConst n (5 / 4) 2 / (c_d * c₁)) * Real.sqrt e := by
    rw [show 6 * sliceProductConst n (5 / 4) 2 / (c_d * c₁) * Real.sqrt e =
        (c_d * c₁ / 6)⁻¹ * (sliceProductConst n (5 / 4) 2 * Real.sqrt e) by
          field_simp [hc_d_pos.ne', hc₁_pos.ne']]
    rw [le_inv_mul_iff₀ (by positivity)]
    exact hfinal_mul
  exact h1

/-- Fixed-slab orientation: if `0 ∈ perimeterSupport ⊤ s`, `|z_n| ≤ h` on `∂s ∩ B_1`, and
both `h` and `tiltExcess s 0 2 (eLast n)` are small enough, then `s` is a.e. empty on
`openSlab (3/4) h (3/8)` and a.e. full on `openSlab (3/4) (-3/8) (-h)`. -/
private lemma slab_orientation_fixed {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s)
    {h : ℝ} (hh_nn : 0 ≤ h) (hh_lt8 : h < 1 / 8)
    (hh_lt_vol : h < heightDensityConst n * (3 / 8 : ℝ) ^ (n + 1) /
      (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))))
    (he_lt : tiltExcess s 0 2 (eLast n) <
      (∫ x' : EuclideanSpace ℝ (Fin n),
        smoothStepDown ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖x'‖ ^ 2)) / 2 ^ n)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h) :
    volume (s ∩ openSlab (n := n) (3 / 4) h (3 / 8)) = 0 ∧
      volume (openSlab (n := n) (3 / 4) (-(3 / 8)) (-h) \ s) = 0 := by
  let η₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x' ↦ smoothStepDown ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖x'‖ ^ 2)
  set W₂ : ℝ := ∫ x', η₂ x'
  have hη₂_tsupp : tsupport η₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) :=
    tsupport_smoothStepDown_norm_sq_subset (by norm_num) (by norm_num)
  set V38 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
  have hV38_pos : 0 < V38 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hs_nm : NullMeasurableSet s volume := by simpa using hs.1.nullMeasurableSet_inter
  obtain ⟨s₀, hs₀_meas, hs_ae⟩ := hs_nm
  have hs₀ : IsPerimeterMinimizerOn (⊤ : Opens _) s₀ := hs.congr_ae (by simpa using hs_ae)
  have hex_eq : tiltExcess s₀ 0 2 (eLast n) = tiltExcess s 0 2 (eLast n) :=
    (tiltExcess_congr_ae hs_ae 0 2 (eLast n)).symm
  set Upos : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨openSlab (3 / 4) h (3 / 8), isOpen_openSlab _ _ _⟩
  set Uneg : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨openSlab (3 / 4) (-(3 / 8)) (-h), isOpen_openSlab _ _ _⟩
  have hUpos_sub : (Upos : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 1 :=
    show openSlab (n := n) (3 / 4) h (3 / 8) ⊆ ball 0 1 from
      openSlab_subset_ball (by norm_num) (by nlinarith) (by norm_num)
  have hUneg_sub : (Uneg : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 1 :=
    show openSlab (n := n) (3 / 4) (-(3 / 8)) (-h) ⊆ ball 0 1 from
      openSlab_subset_ball (by norm_num) (by norm_num) (by nlinarith)
  have hUpos_disj : Disjoint (Upos : Set _) (perimeterSupport (⊤ : Opens _) s) :=
    disjoint_left.mpr fun z hzU hzs ↦ by
      have hle := (abs_le.mp (hheight z ⟨hzs, hUpos_sub hzU⟩)).2
      linarith [(mem_openSlab_iff.mp hzU).2.1]
  have hUneg_disj : Disjoint (Uneg : Set _) (perimeterSupport (⊤ : Opens _) s) :=
    disjoint_left.mpr fun z hzU hzs ↦ by
      have hle := (abs_le.mp (hheight z ⟨hzs, hUneg_sub hzU⟩)).1
      linarith [(mem_openSlab_iff.mp hzU).2.2]
  have hpos_or := empty_or_full_of_isConnected_disjoint_perimeterSupport
    (isConnected_openSlab (by norm_num) (by linarith)) hUpos_disj
  have hneg_or := empty_or_full_of_isConnected_disjoint_perimeterSupport
    (isConnected_openSlab (by norm_num) (by linarith)) hUneg_disj
  have hvol_strip : volume {z : EuclideanSpace ℝ (Fin (n + 1)) |
      ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} =
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) * ENNReal.ofReal (2 * h) := by
    have hpre : graphSplitCLE n ⁻¹' {z : EuclideanSpace ℝ (Fin (n + 1)) |
        ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} =
        ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8) ×ˢ Icc (-h) h := by
      ext ⟨x', t⟩; simp [abs_le]
    have hmp := measurePreserving_graphSplitCLE n
    rw [← hmp.measure_preimage_emb (graphSplitCLE n).toHomeomorph.measurableEmbedding, hpre,
      Measure.prod_prod, Real.volume_Icc]
    congr 2; ring
  have hUpos_empty : volume (s ∩ (Upos : Set _)) = 0 := by
    rcases hpos_or with hempty | hfull
    · exact hempty
    · exfalso
      rcases hneg_or with hneg_empty | hneg_full
      · -- `s` is full on `Upos` and empty on `Uneg`: contradicts `slab_monotonicity` on `η₂`.
        set B₁ : Set ℝ := Ioo (-(3 / 8 : ℝ)) (-(1 / 8))
        set B₂ : Set ℝ := Ioo (1 / 8 : ℝ) (3 / 8)
        have hB₁_pos : 0 < volume B₁ := by rw [Real.volume_Ioo]; norm_num
        have hB₂_pos : 0 < volume B₂ := by rw [Real.volume_Ioo]; norm_num
        have hslab :=
          slab_monotonicity hs₀_meas hs₀.1 0 (LinearIsometryEquiv.refl ℝ _)
            (r₁ := 1 / 2) (r₂ := 3 / 4) (h := 3 / 8) (R := 2)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (c₁ := -(1 / 8)) (c₂ := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
            measurableSet_Ioo measurableSet_Ioo Subset.rfl Subset.rfl hB₁_pos hB₂_pos
        simp only [LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hslab
        let w₂ : ℝ → ℝ := fun t ↦ ∫ x', η₂ x' *
          s₀.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (graphSplitCLE n (x', t))
        have hUpos_full₀ : volume ((Upos : Set _) \ s₀) = 0 := by
          rw [Set.sdiff_eq] at hfull ⊢
          rw [measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl hs_ae.symm.compl), hfull]
        have hUneg_empty₀ : volume (s₀ ∩ (Uneg : Set _)) = 0 := by
          rw [measure_congr (EventuallyEqSet.inter hs_ae.symm EventuallyEqSet.rfl), hneg_empty]
        have hw₂_B₂ : ∀ᵐ t ∂volume.restrict B₂, w₂ t = W₂ := by
          have hzero :
              (volume.prod volume) (graphSplitCLE n ⁻¹' ((Upos : Set _) \ s₀)) = 0 := by
            rw [(measurePreserving_graphSplitCLE n).measure_preimage_emb
              (graphSplitCLE n).toHomeomorph.measurableEmbedding, hUpos_full₀]
          have hmeas_set : MeasurableSet (graphSplitCLE n ⁻¹' ((Upos : Set _) \ s₀)) :=
            ((isOpen_openSlab (3 / 4) h (3 / 8)).measurableSet.diff hs₀_meas).preimage
              (graphSplitCLE n).continuous.measurable
          rw [Measure.prod_apply_symm hmeas_set, lintegral_eq_zero_iff
            (measurable_measure_prodMk_right hmeas_set)] at hzero
          refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
          filter_upwards [hzero] with t ht_zero htB₂
          have hslice0 : volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) |
              graphSplitCLE n (x', t) ∉ s₀} = 0 := by
            refine measure_mono_null (fun x' hx' ↦ ?_) ht_zero
            exact ⟨graphSplitCLE_mem_openSlab_iff.mpr
              ⟨hx'.1, by linarith [htB₂.1], htB₂.2⟩, hx'.2⟩
          dsimp only [w₂, W₂]
          refine integral_congr_ae ?_
          have hslice_ae : ∀ᵐ x' ∂volume,
              x' ∉ {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) |
                graphSplitCLE n (x', t) ∉ s₀} :=
            compl_mem_ae_iff.mpr (by simpa [compl_compl] using hslice0)
          filter_upwards [hslice_ae] with x' hx'
          by_cases hxB : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)
          · have hxs : graphSplitCLE n (x', t) ∈ s₀ := by
              by_contra hnot; exact hx' ⟨hxB, hnot⟩
            simp [hxs]
          · have hη0 : η₂ x' = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hη₂_tsupp hm)
            simp [hη0]
        have hw₂_B₁ : ∀ᵐ t ∂volume.restrict B₁, w₂ t = 0 := by
          have hzero :
              (volume.prod volume) (graphSplitCLE n ⁻¹' (s₀ ∩ (Uneg : Set _))) = 0 := by
            rw [(measurePreserving_graphSplitCLE n).measure_preimage_emb
              (graphSplitCLE n).toHomeomorph.measurableEmbedding, hUneg_empty₀]
          have hmeas_set : MeasurableSet (graphSplitCLE n ⁻¹' (s₀ ∩ (Uneg : Set _))) :=
            (hs₀_meas.inter (isOpen_openSlab (3 / 4) (-(3 / 8)) (-h)).measurableSet).preimage
              (graphSplitCLE n).continuous.measurable
          rw [Measure.prod_apply_symm hmeas_set, lintegral_eq_zero_iff
            (measurable_measure_prodMk_right hmeas_set)] at hzero
          refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
          filter_upwards [hzero] with t ht_zero htB₁
          have hslice0 : volume {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) |
              graphSplitCLE n (x', t) ∈ s₀} = 0 := by
            refine measure_mono_null (fun x' hx' ↦ ?_) ht_zero
            exact ⟨hx'.2, graphSplitCLE_mem_openSlab_iff.mpr
              ⟨hx'.1, htB₁.1, by linarith [htB₁.2]⟩⟩
          dsimp only [w₂]
          rw [← integral_zero (EuclideanSpace ℝ (Fin n)) ℝ]
          refine integral_congr_ae ?_
          have hslice_ae : ∀ᵐ x' ∂volume,
              x' ∉ {x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) |
                graphSplitCLE n (x', t) ∈ s₀} :=
            compl_mem_ae_iff.mpr (by simpa [compl_compl] using hslice0)
          filter_upwards [hslice_ae] with x' hx'
          by_cases hxB : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)
          · have hxs : graphSplitCLE n (x', t) ∉ s₀ := fun hmem ↦ hx' ⟨hxB, hmem⟩
            simp [hxs]
          · have hη0 : η₂ x' = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hxB (hη₂_tsupp hm)
            simp [hη0]
        have havg₂ : (⨍ t in B₂, w₂ t) = W₂ := by
          rw [average_congr hw₂_B₂, setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul,
            ← mul_assoc]
          have hB₂_rpos : 0 < volume.real B₂ := ENNReal.toReal_pos hB₂_pos.ne'
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
          rw [inv_mul_cancel₀ hB₂_rpos.ne', one_mul]
        have havg₁ : (⨍ t in B₁, w₂ t) = 0 := by
          rw [average_congr hw₂_B₁, setAverage_eq, integral_zero, smul_zero]
        have hslab' : (⨍ t in B₂, w₂ t) ≤ (⨍ t in B₁, w₂ t) +
            2 ^ n * tiltExcess s 0 2 (eLast n) := by
          simpa only [hex_eq] using hslab
        rw [havg₂, havg₁, zero_add] at hslab'
        have hcontra : 2 ^ n * tiltExcess s 0 2 (eLast n) < W₂ := by
          have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
          exact (lt_div_iff₀' h2n_pos).mp he_lt
        linarith
      · -- `s` is full on both `Upos` and `Uneg`: contradicts lower density of `ball 0 (3/8) \ s`.
        have hcov : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8) \ s ⊆
            ((Upos : Set _) \ s) ∪ ((Uneg : Set _) \ s) ∪
              {z | ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} := by
          intro z ⟨hzb, hzns⟩
          rw [mem_ball_zero_iff] at hzb
          have hx' : ‖projInit n z‖ < 3 / 8 := (norm_projInit_le z).trans_lt hzb
          have ht : |z (Fin.last n)| < 3 / 8 := by
            have hsq := norm_sq_eq_projInit_add_last z
            have h1 : (z (Fin.last n)) ^ 2 ≤ ‖z‖ ^ 2 := by
              nlinarith [sq_nonneg ‖projInit n z‖]
            rw [← sq_abs] at h1
            nlinarith [abs_nonneg (z (Fin.last n)), norm_nonneg z]
          rcases le_or_gt |z (Fin.last n)| h with hle | hgt
          · exact Or.inr ⟨hx', hle⟩
          · rw [lt_abs] at hgt
            rcases hgt with hpos | hneg
            · exact Or.inl (Or.inl ⟨mem_openSlab_iff.mpr
                ⟨by linarith, hpos, (abs_lt.mp ht).2⟩, hzns⟩)
            · exact Or.inl (Or.inr ⟨mem_openSlab_iff.mpr
                ⟨by linarith, (abs_lt.mp ht).1, by linarith⟩, hzns⟩)
        have hvol_bd : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8) \ s) ≤
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) * ENNReal.ofReal (2 * h) := by
          calc volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8) \ s)
              ≤ volume (((Upos : Set _) \ s) ∪ ((Uneg : Set _) \ s)) +
                  volume {z : EuclideanSpace ℝ (Fin (n + 1)) |
                    ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} :=
                (measure_mono hcov).trans (measure_union_le _ _)
            _ ≤ (volume ((Upos : Set _) \ s) + volume ((Uneg : Set _) \ s)) +
                  volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) *
                    ENNReal.ofReal (2 * h) :=
                add_le_add (measure_union_le _ _) hvol_strip.le
            _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) *
                  ENNReal.ofReal (2 * h) := by
                rw [hfull, hneg_full, add_zero, zero_add]
        have hreal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top) hvol_bd
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
        have hdens := heightDensityConst_mul_pow_le_ball_sdiff hn hs h0 (r := 3 / 8) (by norm_num)
        have hcontr : heightDensityConst n * (3 / 8 : ℝ) ^ (n + 1) ≤ V38 * (2 * h) :=
          hdens.trans hreal
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * V38)).mp hh_lt_vol
        linarith
  have hUneg_full : volume ((Uneg : Set _) \ s) = 0 := by
    rcases hneg_or with hempty | hfull
    · exfalso
      -- `s` is empty on both `Upos` and `Uneg`: contradicts lower density of `s ∩ ball 0 (3/8)`.
      have hcov : s ∩ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8) ⊆
          (s ∩ (Upos : Set _)) ∪ (s ∩ (Uneg : Set _)) ∪
            {z | ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} := by
        intro z ⟨hzs, hzb⟩
        rw [mem_ball_zero_iff] at hzb
        have hx' : ‖projInit n z‖ < 3 / 8 := (norm_projInit_le z).trans_lt hzb
        have ht : |z (Fin.last n)| < 3 / 8 := by
          have hsq := norm_sq_eq_projInit_add_last z
          have h1 : (z (Fin.last n)) ^ 2 ≤ ‖z‖ ^ 2 := by
            nlinarith [sq_nonneg ‖projInit n z‖]
          rw [← sq_abs] at h1
          nlinarith [abs_nonneg (z (Fin.last n)), norm_nonneg z]
        rcases le_or_gt |z (Fin.last n)| h with hle | hgt
        · exact Or.inr ⟨hx', hle⟩
        · rw [lt_abs] at hgt
          rcases hgt with hpos | hneg
          · exact Or.inl (Or.inl ⟨hzs, mem_openSlab_iff.mpr
              ⟨by linarith, hpos, (abs_lt.mp ht).2⟩⟩)
          · exact Or.inl (Or.inr ⟨hzs, mem_openSlab_iff.mpr
              ⟨by linarith, (abs_lt.mp ht).1, by linarith⟩⟩)
      have hvol_bd : volume (s ∩ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8)) ≤
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) * ENNReal.ofReal (2 * h) := by
        calc volume (s ∩ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 8))
            ≤ volume ((s ∩ (Upos : Set _)) ∪ (s ∩ (Uneg : Set _))) +
                volume {z : EuclideanSpace ℝ (Fin (n + 1)) |
                  ‖projInit n z‖ < 3 / 8 ∧ |z (Fin.last n)| ≤ h} :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ ≤ (volume (s ∩ (Upos : Set _)) + volume (s ∩ (Uneg : Set _))) +
                volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) * ENNReal.ofReal (2 * h) :=
              add_le_add (measure_union_le _ _) hvol_strip.le
          _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8)) * ENNReal.ofReal (2 * h) := by
              rw [hUpos_empty, hempty, add_zero, zero_add]
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top) hvol_bd
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
      have hdens := heightDensityConst_mul_pow_le_inter_ball hn hs h0 (r := 3 / 8) (by norm_num)
      have hcontr : heightDensityConst n * (3 / 8 : ℝ) ^ (n + 1) ≤ V38 * (2 * h) :=
        hdens.trans hreal
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * V38)).mp hh_lt_vol
      linarith
    · exact hfull
  exact ⟨hUpos_empty, hUneg_full⟩

/-- Transfer slab emptiness and fullness from the reference slabs `(3/4, h, 3/8)` and
`(3/4, -3/8, -h)` to any `(ρ, h, H)` with `0 < ρ`, `h < H`, and `ρ² + H² ≤ 1`. -/
private lemma slab_transfer_of_fixed {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))} {h : ℝ} (hh_nn : 0 ≤ h) (hh_lt8 : h < 1 / 8)
    (hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h)
    (hUpos_empty : volume (s ∩ openSlab (n := n) (3 / 4) h (3 / 8)) = 0)
    (hUneg_full : volume (openSlab (n := n) (3 / 4) (-(3 / 8)) (-h) \ s) = 0)
    {ρ H : ℝ} (hρ : 0 < ρ) (hhH : h < H) (hsum : ρ ^ 2 + H ^ 2 ≤ 1) :
    volume (s ∩ openSlab (n := n) ρ h H) = 0 ∧
      volume (openSlab (n := n) ρ (-H) (-h) \ s) = 0 := by
  have hslab_pos_sub : openSlab (n := n) ρ h H ⊆ ball 0 1 :=
    openSlab_subset_ball zero_le_one (by nlinarith) (by nlinarith)
  have hslab_neg_sub : openSlab (n := n) ρ (-H) (-h) ⊆ ball 0 1 :=
    openSlab_subset_ball zero_le_one (by nlinarith) (by nlinarith)
  have hdisj_pos : Disjoint (openSlab (n := n) ρ h H) (perimeterSupport (⊤ : Opens _) s) :=
    disjoint_left.mpr fun z hzU hzs ↦ by
      have hle := (abs_le.mp (hheight z ⟨hzs, hslab_pos_sub hzU⟩)).2
      linarith [(mem_openSlab_iff.mp hzU).2.1]
  have hdisj_neg : Disjoint (openSlab (n := n) ρ (-H) (-h)) (perimeterSupport (⊤ : Opens _) s) :=
    disjoint_left.mpr fun z hzU hzs ↦ by
      have hle := (abs_le.mp (hheight z ⟨hzs, hslab_neg_sub hzU⟩)).1
      linarith [(mem_openSlab_iff.mp hzU).2.2]
  constructor
  · rcases empty_or_full_of_isConnected_disjoint_perimeterSupport
        (U := ⟨openSlab (n := n) ρ h H, isOpen_openSlab _ _ _⟩)
        (isConnected_openSlab hρ hhH) hdisj_pos with
      hempty | hfull
    · exact hempty
    · exfalso
      change volume (openSlab (n := n) ρ h H \ s) = 0 at hfull
      set V := openSlab (n := n) (min ρ (3 / 4)) h (min H (3 / 8))
      have hV_pos : 0 < volume V :=
        (isOpen_openSlab _ _ _).measure_pos volume
          ⟨graphSplitCLE n (0, (h + min H (3 / 8)) / 2),
            graphSplitCLE_mem_openSlab_iff.mpr
              ⟨mem_ball_self (lt_min hρ (by norm_num)),
                by constructor <;> linarith [lt_min hhH (by linarith : h < 3 / 8)]⟩⟩
      have hV_sub1 : V ⊆ openSlab (n := n) ρ h H := fun z hz ↦ by
        have hz' := mem_openSlab_iff.mp hz
        exact mem_openSlab_iff.mpr
          ⟨hz'.1.trans_le (min_le_left _ _), hz'.2.1, hz'.2.2.trans_le (min_le_left _ _)⟩
      have hV_sub2 : V ⊆ openSlab (n := n) (3 / 4) h (3 / 8) := fun z hz ↦ by
        have hz' := mem_openSlab_iff.mp hz
        exact mem_openSlab_iff.mpr
          ⟨hz'.1.trans_le (min_le_right _ _), hz'.2.1, hz'.2.2.trans_le (min_le_right _ _)⟩
      have hle : volume V ≤
          volume (openSlab (n := n) ρ h H \ s) +
            volume (s ∩ openSlab (n := n) (3 / 4) h (3 / 8)) := by
        refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
        by_cases hzs : z ∈ s
        · exact Or.inr ⟨hzs, hV_sub2 hz⟩
        · exact Or.inl ⟨hV_sub1 hz, hzs⟩
      rw [hfull, hUpos_empty, add_zero] at hle
      exact hV_pos.not_ge hle
  · rcases empty_or_full_of_isConnected_disjoint_perimeterSupport
        (U := ⟨openSlab (n := n) ρ (-H) (-h), isOpen_openSlab _ _ _⟩)
        (isConnected_openSlab hρ (by linarith)) hdisj_neg with
      hempty | hfull
    · exfalso
      change volume (s ∩ openSlab (n := n) ρ (-H) (-h)) = 0 at hempty
      set V := openSlab (n := n) (min ρ (3 / 4)) (-min H (3 / 8)) (-h)
      have hV_pos : 0 < volume V :=
        (isOpen_openSlab _ _ _).measure_pos volume
          ⟨graphSplitCLE n (0, (-min H (3 / 8) + (-h)) / 2),
            graphSplitCLE_mem_openSlab_iff.mpr
              ⟨mem_ball_self (lt_min hρ (by norm_num)),
                by constructor <;> linarith [lt_min hhH (by linarith : h < 3 / 8)]⟩⟩
      have hV_sub1 : V ⊆ openSlab (n := n) ρ (-H) (-h) := fun z hz ↦ by
        have hz' := mem_openSlab_iff.mp hz
        exact mem_openSlab_iff.mpr
          ⟨hz'.1.trans_le (min_le_left _ _),
            (neg_le_neg (min_le_left _ _)).trans_lt hz'.2.1, hz'.2.2⟩
      have hV_sub2 : V ⊆ openSlab (n := n) (3 / 4) (-(3 / 8)) (-h) := fun z hz ↦ by
        have hz' := mem_openSlab_iff.mp hz
        exact mem_openSlab_iff.mpr
          ⟨hz'.1.trans_le (min_le_right _ _),
            (neg_le_neg (min_le_right _ _)).trans_lt hz'.2.1, hz'.2.2⟩
      have hle : volume V ≤ volume (s ∩ openSlab (n := n) ρ (-H) (-h)) +
          volume (openSlab (n := n) (3 / 4) (-(3 / 8)) (-h) \ s) := by
        refine (measure_mono fun z hz ↦ ?_).trans (measure_union_le _ _)
        by_cases hzs : z ∈ s
        · exact Or.inl ⟨hzs, hV_sub1 hz⟩
        · exact Or.inr ⟨hV_sub2 hz, hzs⟩
      rw [hempty, hUneg_full, add_zero] at hle
      exact hV_pos.not_ge hle
    · exact hfull

/-- **De Giorgi height bound and slab separation on the unit ball**: for `n ≥ 1`, there exist
universal constants `e₁(n) > 0` and `C(n) > 0` such that if `s ⊆ ℝ^{n+1}` is a global
perimeter minimizer with `0 ∈ perimeterSupport ⊤ s` and
`e = tiltExcess s 0 2 (eLast n) ≤ e₁`, then letting `h := C · e^{1 / (4n + 2)}`:
1. `0 ≤ h` and `h < 1 / 8`;
2. every `z ∈ perimeterSupport ⊤ s ∩ ball 0 1` satisfies `|z (Fin.last n)| ≤ h`;
3. for every `ρ, H > 0` with `h < H` and `ρ² + H² ≤ 1`, `s` is a.e. empty on `openSlab ρ h H`
   and a.e. full on `openSlab ρ (-H) (-h)`. -/
theorem exists_heightBound_of_tiltExcess {n : ℕ} (hn : 1 ≤ n) :
    ∃ e₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s 0 2 (eLast n) ≤ e₁ →
        let h : ℝ := C * tiltExcess s 0 2 (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹)
        (0 ≤ h ∧ h < 1 / 8) ∧
        (∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1, |z (Fin.last n)| ≤ h) ∧
        (∀ {ρ H : ℝ}, 0 < ρ → h < H → ρ ^ 2 + H ^ 2 ≤ 1 →
          volume (s ∩ openSlab (n := n) ρ h H) = 0 ∧
          volume (openSlab (n := n) ρ (-H) (-h) \ s) = 0) := by
  set c_d := heightDensityConst n
  set W := heightWeightInt n
  have hc_d_pos : 0 < c_d := heightDensityConst_pos n
  have hW_pos : 0 < W := (heightWeight_properties n).2.2.2.2
  set c₁ := min (W / 3) (c_d / 4)
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  set C_pow := 6 * sliceProductConst n (5 / 4) 2 / (c_d * c₁)
  have hC_pow_pos : 0 < C_pow :=
    div_pos (mul_pos (by norm_num) (sliceProductConst_pos n (by norm_num) two_pos))
      (mul_pos hc_d_pos hc₁_pos)
  set C : ℝ := 3 * C_pow ^ ((2 * n + 1 : ℝ)⁻¹)
  have hC_pos : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos hC_pow_pos _)
  -- Horizontal weight on `(1/2, 3/4)` used for slab orientation.
  let η₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x' ↦ smoothStepDown ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖x'‖ ^ 2)
  have hη₂_01 (x' : EuclideanSpace ℝ (Fin n)) : 0 ≤ η₂ x' ∧ η₂ x' ≤ 1 :=
    ⟨smoothStepDown_nonneg (by norm_num) _, smoothStepDown_le_one (by norm_num) _⟩
  have hη₂_1 (x' : EuclideanSpace ℝ (Fin n)) (hx' : x' ∈ ball 0 (1 / 2)) : η₂ x' = 1 := by
    rw [mem_ball_zero_iff] at hx'
    exact smoothStepDown_eq_one (by norm_num) (by nlinarith [norm_nonneg x'])
  have hη₂_tsupp : tsupport η₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) :=
    tsupport_smoothStepDown_norm_sq_subset (by norm_num) (by norm_num)
  have hη₂_cd : ContDiff ℝ (⊤ : ℕ∞) η₂ :=
    (contDiff_smoothStepDown ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2)).comp (contDiff_norm_sq ℝ)
  have hη₂_hc : HasCompactSupport η₂ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4))
      (subset_tsupport _ |>.trans (hη₂_tsupp.trans ball_subset_closedBall))
  have hη₂_int : Integrable η₂ volume :=
    hη₂_cd.continuous.integrable_of_hasCompactSupport hη₂_hc
  set W₂ : ℝ := ∫ x', η₂ x'
  have hW₂_pos : 0 < W₂ := by
    have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
    have hle : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ≤ W₂ := by
      calc volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
          = ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), (1 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), η₂ x' :=
            setIntegral_congr_fun measurableSet_ball fun x' hx' ↦ (hη₂_1 x' hx').symm
        _ ≤ W₂ :=
            setIntegral_le_integral hη₂_int (Eventually.of_forall fun x' ↦ (hη₂_01 x').1)
    exact hvol_pos.trans_le hle
  set V38 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 8))
  have hV38_pos : 0 < V38 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  set h_max : ℝ := min (1 / 8) (c_d * (3 / 8 : ℝ) ^ (n + 1) / (2 * V38))
  have hh_max_pos : 0 < h_max := lt_min (by norm_num) (by positivity)
  set e₁ : ℝ := min (min (W / (4 * 2 ^ n)) (W₂ / (2 * 2 ^ n)))
    ((h_max / (2 * C)) ^ (4 * n + 2))
  have he₁_pos : 0 < e₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨e₁, he₁_pos, C, hC_pos, ?_⟩
  intro s hs h0 he_le
  set e := tiltExcess s 0 2 (eLast n)
  have he_nn : 0 ≤ e := tiltExcess_nonneg s 0 (by norm_num) (norm_eLast n)
  set h : ℝ := C * e ^ ((4 * n + 2 : ℝ)⁻¹)
  have hh_nn : 0 ≤ h := mul_nonneg hC_pos.le (Real.rpow_nonneg he_nn _)
  have he_lt_W : e < W / (3 * 2 ^ n) := by
    have h1 : e ≤ W / (4 * 2 ^ n) := he_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : W / (4 * 2 ^ n) < W / (3 * 2 ^ n) :=
      div_lt_div_of_pos_left hW_pos (by positivity) (by linarith)
    exact h1.trans_lt hlt
  have he_lt_W₂ : e < W₂ / (2 ^ n) := by
    have h1 : e ≤ W₂ / (2 * 2 ^ n) := he_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2n_pos : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : W₂ / (2 * 2 ^ n) < W₂ / (2 ^ n) :=
      div_lt_div_of_pos_left hW₂_pos (by positivity) (by linarith)
    exact h1.trans_lt hlt
  have hh_lt_max : h < h_max := by
    have h1 : e ≤ (h_max / (2 * C)) ^ (4 * n + 2) := he_le.trans (min_le_right _ _)
    have hexp_pos : (0 : ℝ) < (4 * n + 2 : ℝ)⁻¹ := by positivity
    have hrpow : e ^ ((4 * n + 2 : ℝ)⁻¹) ≤ h_max / (2 * C) := by
      have h2 := Real.rpow_le_rpow he_nn h1 hexp_pos.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      have hmul : ((4 * n + 2 : ℕ) : ℝ) * (4 * n + 2 : ℝ)⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul, Real.rpow_one] at h2
      exact h2
    have hC_mul : h ≤ C * (h_max / (2 * C)) := mul_le_mul_of_nonneg_left hrpow hC_pos.le
    have hsimp : C * (h_max / (2 * C)) = h_max / 2 := by field_simp [hC_pos.ne']
    linarith
  have hh_lt8 : h < 1 / 8 := hh_lt_max.trans_le (min_le_left _ _)
  have hh_lt_vol : h < c_d * (3 / 8 : ℝ) ^ (n + 1) / (2 * V38) :=
    hh_lt_max.trans_le (min_le_right _ _)
  have hs_nm : NullMeasurableSet s volume := by simpa using hs.1.nullMeasurableSet_inter
  obtain ⟨s₀, hs₀_meas, hs_ae⟩ := hs_nm
  have hs₀ : IsPerimeterMinimizerOn (⊤ : Opens _) s₀ := hs.congr_ae (by simpa using hs_ae)
  have hsupp_eq : perimeterSupport (⊤ : Opens _) s₀ = perimeterSupport (⊤ : Opens _) s :=
    (perimeterSupport_congr_ae (by simpa using hs_ae)).symm
  have hex_eq : tiltExcess s₀ 0 2 (eLast n) = e := (tiltExcess_congr_ae hs_ae 0 2 (eLast n)).symm
  have hupper_aux : ∀ (t : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      MeasurableSet t → IsPerimeterMinimizerOn (⊤ : Opens _) t →
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) t →
      tiltExcess t 0 2 (eLast n) = e →
      ∀ z ∈ perimeterSupport (⊤ : Opens _) t ∩ ball 0 1, 0 < z (Fin.last n) →
        z (Fin.last n) ≤ h := fun t ht_meas ht h0t het z hz htz ↦ by
    have hpow := upper_height_pow_le_sqrt_tiltExcess hn ht_meas ht h0t (het.symm ▸ he_lt_W) hz htz
    rw [het] at hpow
    set r := min (z (Fin.last n) / 3) (1 / 8)
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    have hr_le_h3 : r ≤ h / 3 := by
      have hexp_pos : (0 : ℝ) < (2 * n + 1 : ℝ)⁻¹ := by positivity
      have h1 := Real.rpow_le_rpow (pow_nonneg hr_pos.le _) hpow hexp_pos.le
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le] at h1
      have hmul : ((2 * n + 1 : ℕ) : ℝ) * (2 * n + 1 : ℝ)⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul, Real.rpow_one, Real.mul_rpow hC_pow_pos.le (Real.sqrt_nonneg e),
        Real.sqrt_eq_rpow, ← Real.rpow_mul he_nn] at h1
      have hexp_eq : (1 / 2 : ℝ) * (2 * n + 1 : ℝ)⁻¹ = (4 * n + 2 : ℝ)⁻¹ := by
        rw [one_div, ← mul_inv]; congr 1; ring
      rw [hexp_eq] at h1
      have h3 : 3 * r ≤ h := by
        dsimp only [h, C]
        linarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 by norm_num)]
      linarith
    have hr_lt8 : r < 1 / 8 := hr_le_h3.trans_lt (by linarith)
    have hr_eq : r = z (Fin.last n) / 3 := by
      dsimp only [r]
      rcases min_cases (z (Fin.last n) / 3) (1 / 8) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq
      · exfalso; dsimp only [r] at hr_lt8; linarith
    rw [hr_eq] at hr_le_h3
    linarith
  have hheight : ∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball 0 1,
      |z (Fin.last n)| ≤ h := by
    intro z hz
    rcases lt_trichotomy (z (Fin.last n)) 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg]
      let F : Set (EuclideanSpace ℝ (Fin (n + 1))) := (-·) ⁻¹' s₀ᶜ
      have hF_meas : MeasurableSet F := hs₀_meas.compl.preimage continuous_neg.measurable
      have hF_min : IsPerimeterMinimizerOn (⊤ : Opens _) F := by
        let eNeg : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
            EuclideanSpace ℝ (Fin (n + 1)) :=
          LinearIsometryEquiv.neg ℝ
        have h1 := hs₀.compl.preimage_lie eNeg eNeg.measurePreserving
        have hΩ : (⟨eNeg ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
              eNeg.continuous⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
          ext x; simp
        rwa [hΩ] at h1
      have h0F : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) F := by
        rw [mem_perimeterSupport_preimage_neg, neg_zero, perimeterSupport_compl, hsupp_eq]
        exact h0
      have hzF : -z ∈ perimeterSupport (⊤ : Opens _) F ∩ ball 0 1 := by
        refine ⟨?_, by simpa [mem_ball_zero_iff] using hz.2⟩
        rw [mem_perimeterSupport_preimage_neg, neg_neg, perimeterSupport_compl, hsupp_eq]
        exact hz.1
      have hF_ex : tiltExcess F 0 2 (eLast n) = e := by
        have h1 := tiltExcess_preimage_lie (LinearIsometryEquiv.neg ℝ) s₀ᶜ 0 2 (-eLast n)
        have hsymm : (LinearIsometryEquiv.neg ℝ).symm (-eLast n) = eLast n := by simp
        have hmap0 :
            (LinearIsometryEquiv.neg ℝ) (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by simp
        rw [hsymm, hmap0, tiltExcess_compl, hex_eq] at h1
        exact h1
      have hneg_pos : 0 < (-z) (Fin.last n) := by change 0 < -(z (Fin.last n)); linarith
      exact hupper_aux F hF_meas hF_min h0F hF_ex (-z) hzF hneg_pos
    · rw [hzero, abs_zero]; exact hh_nn
    · rw [abs_of_pos hpos]
      exact hupper_aux s₀ hs₀_meas hs₀ (hsupp_eq.symm ▸ h0) hex_eq z
        ⟨hsupp_eq.symm ▸ hz.1, hz.2⟩ hpos
  obtain ⟨hUpos_empty, hUneg_full⟩ :=
    slab_orientation_fixed hn hs h0 hh_nn hh_lt8 hh_lt_vol he_lt_W₂ hheight
  refine ⟨⟨hh_nn, hh_lt8⟩, hheight, ?_⟩
  intro ρ H hρ hhH hsum
  exact slab_transfer_of_fixed hh_nn hh_lt8 hheight hUpos_empty hUneg_full hρ hhH hsum

/-- **Scaled and translated De Giorgi height bound**: for any `x₀ ∈ perimeterSupport ⊤ s` and
scale `r > 0` with `tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁(n)`, the rescaled set around `x₀`
satisfies the height bound and slab separation on `ball x₀ r`. -/
theorem exists_heightBound_of_tiltExcess_ball {n : ℕ} (hn : 1 ≤ n) :
    ∃ e₁ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ},
        0 < r →
        IsPerimeterMinimizerOn (⊤ : Opens _) s →
        x₀ ∈ perimeterSupport (⊤ : Opens _) s →
        tiltExcess s x₀ (2 * r) (eLast n) ≤ e₁ →
        let h : ℝ := C * tiltExcess s x₀ (2 * r) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹)
        (0 ≤ h ∧ h < 1 / 8) ∧
        (∀ z ∈ perimeterSupport (⊤ : Opens _) s ∩ ball x₀ r,
          |(z - x₀) (Fin.last n)| ≤ h * r) ∧
        (∀ {ρ H : ℝ}, 0 < ρ → h < H → ρ ^ 2 + H ^ 2 ≤ 1 →
          volume (s ∩ (· - x₀) ⁻¹' openSlab (n := n) (ρ * r) (h * r) (H * r)) = 0 ∧
          volume
            ((· - x₀) ⁻¹' openSlab (n := n) (ρ * r) (-(H * r)) (-(h * r)) \ s) = 0) := by
  obtain ⟨e₁, he₁, C, hC, hmain⟩ := exists_heightBound_of_tiltExcess hn
  refine ⟨e₁, he₁, C, hC, ?_⟩
  intro s x₀ r hr hs hx₀ he_le
  set h : ℝ := C * tiltExcess s x₀ (2 * r) (eLast n) ^ ((4 * n + 2 : ℝ)⁻¹)
  set s' : Set (EuclideanSpace ℝ (Fin (n + 1))) := (r • ·) ⁻¹' ((· + x₀) ⁻¹' s)
  have hs'_min : IsPerimeterMinimizerOn (⊤ : Opens _) s' := by
    have h1 := hs.preimage_addRight x₀
    have hΩ1 : (⟨(· + x₀) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_add_const x₀)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rw [hΩ1] at h1
    have h2 := h1.preimage_smul hr
    have hΩ2 : (⟨(r • ·) ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _),
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))).isOpen.preimage
          (continuous_const_smul r)⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
      ext x; simp
    rwa [hΩ2] at h2
  have h0' : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ perimeterSupport (⊤ : Opens _) s' := by
    rw [mem_perimeterSupport_preimage_smul hr, smul_zero, mem_perimeterSupport_preimage_addRight,
      zero_add]
    exact hx₀
  have hex' : tiltExcess s' 0 2 (eLast n) = tiltExcess s x₀ (2 * r) (eLast n) := by
    rw [tiltExcess_preimage_smul _ hr, smul_zero, tiltExcess_preimage_addRight, zero_add,
      mul_comm r 2]
  obtain ⟨hh_bd, hheight', hslab'⟩ := hmain hs'_min h0' (hex'.le.trans he_le)
  rw [hex'] at hh_bd hheight' hslab'
  refine ⟨hh_bd, ?_, ?_⟩
  · intro z ⟨hzs, hzb⟩
    set w : EuclideanSpace ℝ (Fin (n + 1)) := r⁻¹ • (z - x₀)
    have hw_supp : w ∈ perimeterSupport (⊤ : Opens _) s' := by
      rw [mem_perimeterSupport_preimage_smul hr, smul_inv_smul₀ hr.ne',
        mem_perimeterSupport_preimage_addRight, sub_add_cancel]
      exact hzs
    have hw_ball : w ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_lt_iff₀ hr, mul_one]
      simpa [mem_ball, dist_eq_norm] using hzb
    have hle := hheight' w ⟨hw_supp, hw_ball⟩
    have hw_last : w (Fin.last n) = r⁻¹ * (z - x₀) (Fin.last n) := rfl
    rw [hw_last, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_comm r] at hle
    exact hle
  · intro ρ H hρ hhH hsum
    obtain ⟨hempty', hfull'⟩ := hslab' hρ hhH hsum
    have hscale (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
        volume A = 0 ↔ volume ((r • ·) ⁻¹' ((· + x₀) ⁻¹' A)) = 0 := by
      rw [Measure.addHaar_preimage_smul volume hr.ne',
        (measurePreserving_add_right volume x₀).measure_preimage_emb
          (Homeomorph.addRight x₀).measurableEmbedding, mul_eq_zero]
      have hc : ENNReal.ofReal |(r ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))⁻¹| ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [or_iff_right hc]
    have hpre_slab (a b : ℝ) : (r • ·) ⁻¹' ((· + x₀) ⁻¹'
        ((· - x₀) ⁻¹' openSlab (n := n) (ρ * r) (a * r) (b * r))) =
        openSlab (n := n) ρ a b := by
      ext y
      simp only [mem_preimage, add_sub_cancel_right, mem_openSlab_iff, map_smul,
        norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply, smul_eq_mul]
      rw [mul_comm r ‖projInit n y‖, mul_comm r (y (Fin.last n)),
        mul_lt_mul_iff_left₀ hr, mul_lt_mul_iff_left₀ hr, mul_lt_mul_iff_left₀ hr]
    constructor
    · rw [hscale, preimage_inter, preimage_inter, hpre_slab]
      exact hempty'
    · rw [hscale, preimage_sdiff, preimage_sdiff,
        show -(H * r) = (-H) * r by ring, show -(h * r) = (-h) * r by ring, hpre_slab]
      exact hfull'

end HeightBound

end TauCeti
