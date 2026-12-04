module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoBasis

/-!
# Darrozès–Guiraud Dissipation Identity for the Linearized Boltzmann Operator

1. Exact Darrozès–Guiraud four-fold dissipation identity
   `integral_guoLinearL_mul_self_eq_dissipation`:
   $$4 \langle L h, h \rangle_{L^2} = \iiint B'(v - v_*, \omega)\,
   \mathcal{M}(v)\,\mathcal{M}(v_*)\,
   (\phi(v') + \phi(v'_*) - \phi(v) - \phi(v_*))^2\, dv\, dv_*\, d\sigma(\omega)$$
   with $\phi = h / \sqrt{\mathcal{M}}$.
2. Non-negativity `integral_guoLinearL_mul_self_nonneg` and vanishing characterization
   `ae_dissipation_eq_zero_of_integral_guoLinearL_mul_self_eq_zero`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

section DarrozesGuiraudIdentity

private noncomputable def swapTripleMap (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
  fun q ↦ ((q.1.2, q.1.1), q.2)

private lemma measurePreserving_swapTripleMap (d : ℕ) :
    MeasurePreserving (swapTripleMap d)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).prod
    (MeasurePreserving.id (sphereSurfaceMeasure d))

private lemma integral_comp_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : MeasurePreserving f μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    (∫ x, g (f x) ∂μ) = ∫ x, g x ∂μ := by
  have hmp := hf.map_eq
  calc (∫ x, g (f x) ∂μ) = ∫ y, g y ∂Measure.map f μ :=
        (integral_map hf.measurable.aemeasurable (by rw [hmp]; exact hg.aestronglyMeasurable)).symm
    _ = ∫ x, g x ∂μ := by rw [hmp]

private lemma ae_norm_eq_one_triple_diss {d : ℕ} :
    ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))

private lemma integrable_triple_base_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          standardMaxwellian d q.1.2 * (h q.1.1) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  refine (integrable_triple_nu_kernel_base hd hγ₀ hb (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) hh).congr (.of_forall fun q ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (symCutoffProfile_nonneg b _)]

private lemma integrable_triple_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B f g : α → ℝ} (hB_nn : ∀ x, 0 ≤ B x) (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf : Integrable (fun x ↦ B x * (f x) ^ 2) μ)
    (hg : Integrable (fun x ↦ B x * (g x) ^ 2) μ)
    (hB_meas : AEStronglyMeasurable B μ) :
    Integrable (fun x ↦ B x * f x * g x) μ := by
  refine (hf.add hg).mono' ((hB_meas.mul hf_meas).mul hg_meas) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hB_nn x)]
  dsimp only [Pi.add_apply]
  have h1 : |f x| * |g x| ≤ (f x) ^ 2 + (g x) ^ 2 := by
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  calc B x * |f x| * |g x| = B x * (|f x| * |g x|) := by ring
    _ ≤ B x * ((f x) ^ 2 + (g x) ^ 2) := mul_le_mul_of_nonneg_left h1 (hB_nn x)
    _ = B x * (f x) ^ 2 + B x * (g x) ^ 2 := by ring

/-- Exact Darrozès–Guiraud dissipation identity for $L = \nu - K$:
$4 \langle L h, h \rangle_{L^2} = \iiint B'(v - v_*, \omega)\,\mathcal{M}(v)\,\mathcal{M}(v_*)\,
(\phi(v') + \phi(v'_*) - \phi(v) - \phi(v_*))^2\, dv\, dv_*\, d\sigma(\omega)$
with $\phi = h / \sqrt{\mathcal{M}}$. -/
theorem integral_guoLinearL_mul_self_eq_dissipation {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ h v / Real.sqrt (standardMaxwellian d v)
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    4 * (∫ v, guoLinearL d γ b h v * h v) =
      ∫ q, ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  intro φ
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) := (volume.prod volume).prod (sphereSurfaceMeasure d)
  let B' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖q.1.1 - q.1.2‖ ^ γ *
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)
  let A1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ h (elasticPostVel q.1.1 q.1.2 q.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2))
  let A2 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ h (elasticPostVelStar q.1.1 q.1.2 q.2) *
      Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2))
  let A3 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ h q.1.1 * Real.sqrt (standardMaxwellian d q.1.2)
  let A4 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ h q.1.2 * Real.sqrt (standardMaxwellian d q.1.1)
  have hB'_nn : ∀ q, 0 ≤ B' q := fun q ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)
  have hB'_meas : AEStronglyMeasurable B' μ := by
    have hfst1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.1) := continuous_fst.comp continuous_fst
    have hsnd1 : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.2) := continuous_snd.comp continuous_fst
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖ ^ γ) :=
      (continuous_norm.comp (hfst1.sub hsnd1)).measurable.pow_const γ
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
        ((hfst1.sub hsnd1).measurable.prodMk measurable_snd) |>.div
        (continuous_norm.comp (hfst1.sub hsnd1)).measurable)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hA3_aem : AEStronglyMeasurable A3 μ :=
    (hh.1.comp_fst.comp_fst).mul
      (((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable.aestronglyMeasurable)
  have hA4_aem : AEStronglyMeasurable A4 μ :=
    hA3_aem.comp_quasiMeasurePreserving (measurePreserving_swapTripleMap d).quasiMeasurePreserving
  have hA1_aem : AEStronglyMeasurable A1 μ :=
    hA3_aem.comp_quasiMeasurePreserving
      (measurePreserving_elasticTripleMap d).quasiMeasurePreserving
  have hA2_aem : AEStronglyMeasurable A2 μ :=
    hA3_aem.comp_quasiMeasurePreserving
      (measurePreserving_elasticSwapTripleMap d).quasiMeasurePreserving
  have hB'_swap : ∀ q, B' (swapTripleMap d q) = B' q := fun q ↦ by
    dsimp only [B', swapTripleMap]
    rw [norm_sub_rev, show inner ℝ (q.1.2 - q.1.1) q.2 = -inner ℝ (q.1.1 - q.1.2) q.2 by
      rw [← inner_neg_left, neg_sub], neg_div, symCutoffProfile_neg]
  have h33 : Integrable (fun q ↦ B' q * (A3 q) ^ 2) μ := by
    refine (integrable_triple_base_sym hd hγ₀ hb hh).congr (.of_forall fun q ↦ ?_)
    have hM : 0 ≤ standardMaxwellian d q.1.2 :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos q.1.2).le
    dsimp only [B', A3]
    rw [mul_pow, Real.sq_sqrt hM]; ring
  have h44 : Integrable (fun q ↦ B' q * (A4 q) ^ 2) μ := by
    refine ((measurePreserving_swapTripleMap d).integrable_comp_of_integrable h33).congr
      (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← hB'_swap q]; rfl
  have h11 : Integrable (fun q ↦ B' q * (A1 q) ^ 2) μ := by
    refine ((measurePreserving_elasticTripleMap d).integrable_comp_of_integrable h33).congr ?_
    filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
    simp only [Function.comp_apply, B', A1, A3, elasticTripleMap_def,
      norm_elasticPostVel_sub_eq _ _ hq, inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div,
      symCutoffProfile_neg]
  have h22 : Integrable (fun q ↦ B' q * (A2 q) ^ 2) μ := by
    refine ((measurePreserving_elasticSwapTripleMap d).integrable_comp_of_integrable h33).congr ?_
    filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
    simp only [Function.comp_apply, B', A2, A3, elasticSwapTripleMap_def,
      norm_elasticPostVelStar_sub_eq _ _ hq, inner_elasticPostVelStar_sub_eq _ _ hq]
  have h34 := integrable_triple_mul_of_sq hB'_nn hA3_aem hA4_aem h33 h44 hB'_meas
  have h12 := integrable_triple_mul_of_sq hB'_nn hA1_aem hA2_aem h11 h22 hB'_meas
  have h13 := integrable_triple_mul_of_sq hB'_nn hA1_aem hA3_aem h11 h33 hB'_meas
  have h24 := integrable_triple_mul_of_sq hB'_nn hA2_aem hA4_aem h22 h44 hB'_meas
  have h23 := integrable_triple_mul_of_sq hB'_nn hA2_aem hA3_aem h22 h33 hB'_meas
  have h14 := integrable_triple_mul_of_sq hB'_nn hA1_aem hA4_aem h11 h44 hB'_meas
  have hae_integrand :
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B' q * standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2) =ᵐ[μ]
      fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 + B' q * (A2 q) ^ 2 +
        2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q) -
        2 * (B' q * A1 q * A3 q) - 2 * (B' q * A2 q * A4 q) -
        2 * (B' q * A2 q * A3 q) - 2 * (B' q * A1 q * A4 q) := by
    filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
    have hM1 : standardMaxwellian d q.1.1 =
        Real.sqrt (standardMaxwellian d q.1.1) * Real.sqrt (standardMaxwellian d q.1.1) :=
      (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos q.1.1).le).symm
    have hM2 : standardMaxwellian d q.1.2 =
        Real.sqrt (standardMaxwellian d q.1.2) * Real.sqrt (standardMaxwellian d q.1.2) :=
      (Real.mul_self_sqrt (globalMaxwellian_pos (u := 0) one_pos one_pos q.1.2).le).symm
    have hsbal := sqrt_standardMaxwellian_mul_elasticPostVel q.1.1 q.1.2 hq
    have hpos1 : Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) ≠ 0 :=
      (sqrt_standardMaxwellian_pos _).ne'
    have hpos2 : Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) ≠ 0 :=
      (sqrt_standardMaxwellian_pos _).ne'
    have hpos3 : Real.sqrt (standardMaxwellian d q.1.1) ≠ 0 :=
      (sqrt_standardMaxwellian_pos _).ne'
    have hpos4 : Real.sqrt (standardMaxwellian d q.1.2) ≠ 0 :=
      (sqrt_standardMaxwellian_pos _).ne'
    have hlin : Real.sqrt (standardMaxwellian d q.1.1) * Real.sqrt (standardMaxwellian d q.1.2) *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) =
        A1 q + A2 q - A3 q - A4 q := by
      dsimp only [φ, A1, A2, A3, A4]
      calc Real.sqrt (standardMaxwellian d q.1.1) * Real.sqrt (standardMaxwellian d q.1.2) *
            (h (elasticPostVel q.1.1 q.1.2 q.2) /
                Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) +
              h (elasticPostVelStar q.1.1 q.1.2 q.2) /
                Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2)) -
              h q.1.1 / Real.sqrt (standardMaxwellian d q.1.1) -
              h q.1.2 / Real.sqrt (standardMaxwellian d q.1.2))
          = (Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) *
                Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2))) *
              (h (elasticPostVel q.1.1 q.1.2 q.2) /
                  Real.sqrt (standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2)) +
                h (elasticPostVelStar q.1.1 q.1.2 q.2) /
                  Real.sqrt (standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2))) -
            Real.sqrt (standardMaxwellian d q.1.1) * Real.sqrt (standardMaxwellian d q.1.2) *
              (h q.1.1 / Real.sqrt (standardMaxwellian d q.1.1) +
                h q.1.2 / Real.sqrt (standardMaxwellian d q.1.2)) := by
            rw [hsbal]; ring
        _ = _ := by field_simp [hpos1, hpos2, hpos3, hpos4]; ring
    have hsq : standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2 =
        (A1 q + A2 q - A3 q - A4 q) ^ 2 := by
      calc standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
            (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
              φ q.1.1 - φ q.1.2) ^ 2
          = (Real.sqrt (standardMaxwellian d q.1.1) * Real.sqrt (standardMaxwellian d q.1.2) *
              (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
                φ q.1.1 - φ q.1.2)) ^ 2 := by
            conv_lhs => rw [hM1, hM2]
            ring
        _ = (A1 q + A2 q - A3 q - A4 q) ^ 2 := by rw [hlin]
    rw [mul_assoc (B' q), mul_assoc (B' q), hsq]
    ring
  have hsum_int : Integrable (fun q ↦
      B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 + B' q * (A2 q) ^ 2 +
        2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q) -
        2 * (B' q * A1 q * A3 q) - 2 * (B' q * A2 q * A4 q) -
        2 * (B' q * A2 q * A3 q) - 2 * (B' q * A1 q * A4 q)) μ :=
    ((((((((h33.add h44).add h11).add h22).add (h34.const_mul 2)).add
      (h12.const_mul 2)).sub (h13.const_mul 2)).sub (h24.const_mul 2)).sub
      (h23.const_mul 2)).sub (h14.const_mul 2)
  have hint_full : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        B' q * standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2) μ :=
    hsum_int.congr hae_integrand.symm
  refine ⟨hint_full, ?_⟩
  have int_33_eq :
      (∫ q, B' q * (A3 q) ^ 2 ∂μ) = ∫ v, guoCollisionFreq d γ b v * (h v) ^ 2 := by
    have h33_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          B' (MeasurableEquiv.prodAssoc.symm r) * (A3 (MeasurableEquiv.prodAssoc.symm r)) ^ 2)
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (g := fun q ↦ B' q * (A3 q) ^ 2)).mpr h33
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun q ↦ B' q * (A3 q) ^ 2)
    rw [← hassoc, integral_prod _ h33_assoc]
    refine integral_congr_ae (h33_assoc.prod_right_ae.mono fun v hv ↦ ?_)
    dsimp only
    have hv_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B' (MeasurableEquiv.prodAssoc.symm (v, p)) *
            (A3 (MeasurableEquiv.prodAssoc.symm (v, p))) ^ 2) =
        fun p ↦ (h v) ^ 2 * (‖v - p.1‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * standardMaxwellian d p.1) := by
      ext p
      have hM : 0 ≤ standardMaxwellian d p.1 :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      change ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          (h v * Real.sqrt (standardMaxwellian d p.1)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hM]; ring
    by_cases hv0 : h v = 0
    · rw [hv_eq]
      simp only [hv0, sq, mul_zero, zero_mul, integral_zero]
    · have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            standardMaxwellian d p.1) (volume.prod (sphereSurfaceMeasure d)) := by
        refine (hv.const_mul ((h v) ^ 2)⁻¹).congr (.of_forall fun p ↦ ?_)
        dsimp only
        rw [congrFun hv_eq p, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hv0), one_mul]
      rw [hv_eq, integral_const_mul, integral_prod _ hp_int]
      have h_in : (fun vStar ↦ ∫ uω, ‖v - vStar‖ ^ γ *
              symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              standardMaxwellian d vStar ∂sphereSurfaceMeasure d) =ᵐ[volume]
          fun vStar ↦ gradCutoffConst d b * (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
        filter_upwards [ae_ne_volume hd v] with vStar hvStar
        rw [integral_mul_const, integral_const_mul]
        have hsph := (boltzmannAngularIntegral_gradCutoffKernel_sym (γ := γ) hd hb
          (sub_ne_zero.mpr (Ne.symm hvStar))).2
        have hdef : (∫ uω, symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖)
              ∂sphereSurfaceMeasure d) =
            boltzmannAngularIntegral (gradCutoffKernel γ (symCutoffProfile b)) (v - vStar) /
              ‖v - vStar‖ ^ γ := by
          rw [boltzmannAngularIntegral_apply]
          have hnz : ‖v - vStar‖ ^ γ ≠ 0 :=
            (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvStar))) γ).ne'
          rw [div_eq_inv_mul, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun uω ↦ ?_)
          simp only [gradCutoffKernel_apply]
          rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
        rw [hdef, hsph]
        have hnz : ‖v - vStar‖ ^ γ ≠ 0 :=
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvStar))) γ).ne'
        field_simp [hnz]
      rw [integral_congr_ae h_in, integral_const_mul, guoCollisionFreq_def]
      ring
  have int_44_eq :
      (∫ q, B' q * (A4 q) ^ 2 ∂μ) = ∫ v, guoCollisionFreq d γ b v * (h v) ^ 2 := by
    have h44_sw : (fun q ↦ B' q * (A4 q) ^ 2) = fun q ↦ B' (swapTripleMap d q) *
        (A3 (swapTripleMap d q)) ^ 2 := funext fun q ↦ by
      rw [hB'_swap q]; rfl
    rw [h44_sw, integral_comp_measurePreserving (measurePreserving_swapTripleMap d) h33,
      int_33_eq]
  have int_11_eq :
      (∫ q, B' q * (A1 q) ^ 2 ∂μ) = ∫ v, guoCollisionFreq d γ b v * (h v) ^ 2 := by
    have h11_el : (fun q ↦ B' q * (A1 q) ^ 2) =ᵐ[μ] fun q ↦ B' (elasticTripleMap d q) *
        (A3 (elasticTripleMap d q)) ^ 2 := by
      filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
      simp only [B', A1, A3, elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
        inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div, symCutoffProfile_neg]
    rw [integral_congr_ae h11_el,
      integral_comp_measurePreserving (measurePreserving_elasticTripleMap d) h33, int_33_eq]
  have int_22_eq :
      (∫ q, B' q * (A2 q) ^ 2 ∂μ) = ∫ v, guoCollisionFreq d γ b v * (h v) ^ 2 := by
    have h22_el : (fun q ↦ B' q * (A2 q) ^ 2) =ᵐ[μ] fun q ↦ B' (elasticSwapTripleMap d q) *
        (A3 (elasticSwapTripleMap d q)) ^ 2 := by
      filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
      simp only [B', A2, A3, elasticSwapTripleMap_def, norm_elasticPostVelStar_sub_eq _ _ hq,
        inner_elasticPostVelStar_sub_eq _ _ hq]
    rw [integral_congr_ae h22_el,
      integral_comp_measurePreserving (measurePreserving_elasticSwapTripleMap d) h33, int_33_eq]
  have int_34_eq : (∫ q, B' q * A3 q * A4 q ∂μ) = ∫ v, guoLinearK1 d γ b h v * h v := by
    have h34_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          B' (MeasurableEquiv.prodAssoc.symm r) * A3 (MeasurableEquiv.prodAssoc.symm r) *
            A4 (MeasurableEquiv.prodAssoc.symm r))
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (g := fun q ↦ B' q * A3 q * A4 q)).mpr h34
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun q ↦ B' q * A3 q * A4 q)
    rw [← hassoc, integral_prod _ h34_assoc]
    refine integral_congr_ae (h34_assoc.prod_right_ae.mono fun v hv ↦ ?_)
    dsimp only
    rw [integral_prod _ hv]
    have h_in : (fun vStar ↦ ∫ uω, B' ((v, vStar), uω) * A3 ((v, vStar), uω) *
            A4 ((v, vStar), uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) * h v *
          (‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) := by
      filter_upwards [ae_ne_volume hd v] with vStar hvStar
      have hfactor : (fun uω ↦ B' ((v, vStar), uω) * A3 ((v, vStar), uω) *
            A4 ((v, vStar), uω)) =
          fun uω ↦ gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω *
            (Real.sqrt (standardMaxwellian d v) * Real.sqrt (standardMaxwellian d vStar) *
              h v * h vStar) := by
        ext uω; dsimp only [B', A3, A4, gradCutoffKernel_apply]; ring
      rw [hfactor, integral_mul_const,
        show (∫ uω, gradCutoffKernel γ (symCutoffProfile b) (v - vStar) uω
            ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral (gradCutoffKernel γ (symCutoffProfile b)) (v - vStar) from rfl,
        (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hvStar))).2]
      ring
    change (∫ vStar, ∫ uω, B' ((v, vStar), uω) * A3 ((v, vStar), uω) *
        A4 ((v, vStar), uω) ∂sphereSurfaceMeasure d) = _
    rw [integral_congr_ae h_in, integral_const_mul, guoLinearK1_def]
    ring
  have int_12_eq : (∫ q, B' q * A1 q * A2 q ∂μ) = ∫ v, guoLinearK1 d γ b h v * h v := by
    have h12_el : (fun q ↦ B' q * A1 q * A2 q) =ᵐ[μ] fun q ↦ B' (elasticTripleMap d q) *
        A3 (elasticTripleMap d q) * A4 (elasticTripleMap d q) := by
      filter_upwards [ae_norm_eq_one_triple_diss (d := d)] with q hq
      simp only [B', A1, A2, A3, A4, elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
        inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div, symCutoffProfile_neg]
    rw [integral_congr_ae h12_el,
      integral_comp_measurePreserving (measurePreserving_elasticTripleMap d) h34, int_34_eq]
  have int_13_eq : (∫ q, B' q * A1 q * A3 q ∂μ) = ∫ v, guoLinearK2Gain d γ b h v * h v := by
    have h13_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          B' (MeasurableEquiv.prodAssoc.symm r) * A1 (MeasurableEquiv.prodAssoc.symm r) *
            A3 (MeasurableEquiv.prodAssoc.symm r))
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (g := fun q ↦ B' q * A1 q * A3 q)).mpr h13
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun q ↦ B' q * A1 q * A3 q)
    rw [← hassoc, integral_prod _ h13_assoc]
    refine integral_congr_ae (h13_assoc.prod_right_ae.mono fun v hv ↦ ?_)
    dsimp only
    have h_rew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B' (MeasurableEquiv.prodAssoc.symm (v, p)) *
            A1 (MeasurableEquiv.prodAssoc.symm (v, p)) *
            A3 (MeasurableEquiv.prodAssoc.symm (v, p))) =
        fun p ↦ (‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            h (elasticPostVel v p.1 p.2)) * h v := by
      ext p
      change B' ((v, p.1), p.2) * A1 ((v, p.1), p.2) * A3 ((v, p.1), p.2) = _
      dsimp only [B', A1, A3]; ring
    by_cases hv0 : h v = 0
    · rw [h_rew]; simp only [hv0, mul_zero, integral_zero]
    · have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              Real.sqrt (standardMaxwellian d p.1) *
              Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
              h (elasticPostVel v p.1 p.2)) (volume.prod (sphereSurfaceMeasure d)) := by
        refine (hv.const_mul (h v)⁻¹).congr (.of_forall fun p ↦ ?_)
        dsimp only
        rw [congrFun h_rew p]
        field_simp [hv0]
      rw [h_rew, integral_mul_const, integral_prod _ hp_int]
      rfl
  have int_24_eq : (∫ q, B' q * A2 q * A4 q ∂μ) = ∫ v, guoLinearK2Gain d γ b h v * h v := by
    have h24_sw : (fun q ↦ B' q * A2 q * A4 q) = fun q ↦ B' (swapTripleMap d q) *
        A1 (swapTripleMap d q) * A3 (swapTripleMap d q) := funext fun q ↦ by
      rw [hB'_swap q]
      dsimp only [A1, A2, A3, A4, swapTripleMap]
      rw [elasticPostVel_swap, elasticPostVelStar_swap]
    rw [h24_sw, integral_comp_measurePreserving (measurePreserving_swapTripleMap d) h13,
      int_13_eq]
  have int_23_eq : (∫ q, B' q * A2 q * A3 q ∂μ) = ∫ v, guoLinearK2Star d γ b h v * h v := by
    have h23_assoc : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          B' (MeasurableEquiv.prodAssoc.symm r) * A2 (MeasurableEquiv.prodAssoc.symm r) *
            A3 (MeasurableEquiv.prodAssoc.symm r))
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
      ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
        MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (g := fun q ↦ B' q * A2 q * A3 q)).mpr h23
    have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (fun q ↦ B' q * A2 q * A3 q)
    rw [← hassoc, integral_prod _ h23_assoc]
    refine integral_congr_ae (h23_assoc.prod_right_ae.mono fun v hv ↦ ?_)
    dsimp only
    have h_rew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B' (MeasurableEquiv.prodAssoc.symm (v, p)) *
            A2 (MeasurableEquiv.prodAssoc.symm (v, p)) *
            A3 (MeasurableEquiv.prodAssoc.symm (v, p))) =
        fun p ↦ (‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            h (elasticPostVelStar v p.1 p.2)) * h v := by
      ext p
      change B' ((v, p.1), p.2) * A2 ((v, p.1), p.2) * A3 ((v, p.1), p.2) = _
      dsimp only [B', A2, A3]; ring
    by_cases hv0 : h v = 0
    · rw [h_rew]; simp only [hv0, mul_zero, integral_zero]
    · have hp_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              Real.sqrt (standardMaxwellian d p.1) *
              Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
              h (elasticPostVelStar v p.1 p.2)) (volume.prod (sphereSurfaceMeasure d)) := by
        refine (hv.const_mul (h v)⁻¹).congr (.of_forall fun p ↦ ?_)
        dsimp only
        rw [congrFun h_rew p]
        field_simp [hv0]
      rw [h_rew, integral_mul_const, integral_prod _ hp_int]
      rfl
  have int_14_eq : (∫ q, B' q * A1 q * A4 q ∂μ) = ∫ v, guoLinearK2Star d γ b h v * h v := by
    have h14_sw : (fun q ↦ B' q * A1 q * A4 q) = fun q ↦ B' (swapTripleMap d q) *
        A2 (swapTripleMap d q) * A3 (swapTripleMap d q) := funext fun q ↦ by
      rw [hB'_swap q]
      dsimp only [A1, A2, A3, A4, swapTripleMap]
      rw [elasticPostVel_swap q.1.2 q.1.1 q.2, elasticPostVelStar_swap q.1.2 q.1.1 q.2]
    rw [h14_sw, integral_comp_measurePreserving (measurePreserving_swapTripleMap d) h23,
      int_23_eq]
  have hrhs : (∫ q, B' q * standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
        (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
          φ q.1.1 - φ q.1.2) ^ 2 ∂μ) =
      4 * ((∫ v, guoCollisionFreq d γ b v * (h v) ^ 2) + (∫ v, guoLinearK1 d γ b h v * h v) -
        (∫ v, guoLinearK2Gain d γ b h v * h v) - (∫ v, guoLinearK2Star d γ b h v * h v)) := by
    have s1 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2) μ := h33.add h44
    have s2 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2) μ :=
      s1.add h11
    have s3 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2) μ := s2.add h22
    have s4 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2 + 2 * (B' q * A3 q * A4 q)) μ := s3.add (h34.const_mul 2)
    have s5 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2 + 2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q)) μ :=
      s4.add (h12.const_mul 2)
    have s6 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2 + 2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q) -
        2 * (B' q * A1 q * A3 q)) μ := s5.sub (h13.const_mul 2)
    have s7 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2 + 2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q) -
        2 * (B' q * A1 q * A3 q) - 2 * (B' q * A2 q * A4 q)) μ := s6.sub (h24.const_mul 2)
    have s8 : Integrable (fun q ↦ B' q * (A3 q) ^ 2 + B' q * (A4 q) ^ 2 + B' q * (A1 q) ^ 2 +
        B' q * (A2 q) ^ 2 + 2 * (B' q * A3 q * A4 q) + 2 * (B' q * A1 q * A2 q) -
        2 * (B' q * A1 q * A3 q) - 2 * (B' q * A2 q * A4 q) -
        2 * (B' q * A2 q * A3 q)) μ := s7.sub (h23.const_mul 2)
    rw [integral_congr_ae hae_integrand,
      integral_sub s8 (h14.const_mul 2), integral_sub s7 (h23.const_mul 2),
      integral_sub s6 (h24.const_mul 2), integral_sub s5 (h13.const_mul 2),
      integral_add s4 (h12.const_mul 2), integral_add s3 (h34.const_mul 2),
      integral_add s2 h22, integral_add s1 h11, integral_add h33 h44,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      int_33_eq, int_44_eq, int_11_eq, int_22_eq, int_34_eq, int_12_eq, int_13_eq, int_24_eq,
      int_23_eq, int_14_eq]
    ring
  have hL_split : (∫ v, guoLinearL d γ b h v * h v) =
      (∫ v, guoCollisionFreq d γ b v * (h v) ^ 2) + (∫ v, guoLinearK1 d γ b h v * h v) -
        (∫ v, guoLinearK2Gain d γ b h v * h v) - (∫ v, guoLinearK2Star d γ b h v * h v) := by
    have hφ_int := symCutoffProfile_integrableOn (d := d) hb
    obtain ⟨_, _, hK1⟩ := integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb
    obtain ⟨_, hm21, hint21, _⟩ := integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb
      (measurable_symCutoffProfile b) (symCutoffProfile_neg b) hφ_int hh
    obtain ⟨_, hm22, hint22, _⟩ := integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb
      (measurable_symCutoffProfile b) hφ_int hh
    obtain ⟨hm1, hint1, _⟩ := hK1 hh
    have i21 : Integrable (fun v ↦ guoLinearK2Gain d γ b h v * h v) volume :=
      (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm21 hint21 hh).1
    have i22 : Integrable (fun v ↦ guoLinearK2Star d γ b h v * h v) volume :=
      (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm22 hint22 hh).1
    have i1 := (integrable_mul_of_inv_nu_sq_integrable hd hγ₀ hγ₁ hb hm1 hint1 hh).1
    have inu : Integrable (fun v ↦ guoCollisionFreq d γ b v * (h v) ^ 2) volume := hh.2
    have inu1 : Integrable (fun v ↦
        guoCollisionFreq d γ b v * (h v) ^ 2 + guoLinearK1 d γ b h v * h v) volume := inu.add i1
    have inu12 : Integrable (fun v ↦
        guoCollisionFreq d γ b v * (h v) ^ 2 + guoLinearK1 d γ b h v * h v -
          guoLinearK2Gain d γ b h v * h v) volume := inu1.sub i21
    have heq : (fun v ↦ guoLinearL d γ b h v * h v) =
        fun v ↦ guoCollisionFreq d γ b v * (h v) ^ 2 + guoLinearK1 d γ b h v * h v -
          guoLinearK2Gain d γ b h v * h v - guoLinearK2Star d γ b h v * h v := by
      ext v
      simp only [guoLinearL_def, guoLinearK_def, guoLinearK2Gain_def, guoLinearK2Star_def]
      ring
    rw [heq, integral_sub inu12 i22, integral_sub inu1 i21, integral_add inu i1]
  rw [hrhs, hL_split]

/-- Non-negativity $\langle L h, h \rangle_{L^2} \ge 0$ of the linearized Boltzmann operator. -/
lemma integral_guoLinearL_mul_self_nonneg {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    0 ≤ ∫ v, guoLinearL d γ b h v * h v := by
  have hdiss := (integral_guoLinearL_mul_self_eq_dissipation hd hγ₀ hγ₁ hb hh).2
  have hnn : 0 ≤ 4 * ∫ v, guoLinearL d γ b h v * h v := by
    rw [hdiss]
    refine integral_nonneg fun q ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (globalMaxwellian_pos (u := 0) one_pos one_pos _).le)
      (globalMaxwellian_pos (u := 0) one_pos one_pos _).le) (sq_nonneg _)
  linarith

/-- Almost-everywhere vanishing of the Darrozès–Guiraud integrand when
$\langle L h, h \rangle_{L^2} = 0$. -/
lemma ae_dissipation_eq_zero_of_integral_guoLinearL_mul_self_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h)
    (h0 : (∫ v, guoLinearL d γ b h v * h v) = 0) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ h v / Real.sqrt (standardMaxwellian d v)
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
          (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
            φ q.1.1 - φ q.1.2) ^ 2) =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)] 0 := by
  intro φ
  obtain ⟨hint, hdiss⟩ := integral_guoLinearL_mul_self_eq_dissipation hd hγ₀ hγ₁ hb hh
  have hint0 : (∫ q, ‖q.1.1 - q.1.2‖ ^ γ *
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        standardMaxwellian d q.1.1 * standardMaxwellian d q.1.2 *
        (φ (elasticPostVel q.1.1 q.1.2 q.2) + φ (elasticPostVelStar q.1.1 q.1.2 q.2) -
          φ q.1.1 - φ q.1.2) ^ 2
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = 0 := by
    rw [← hdiss, h0, mul_zero]
  exact (integral_eq_zero_iff_of_nonneg (fun q ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (globalMaxwellian_pos (u := 0) one_pos one_pos _).le)
      (globalMaxwellian_pos (u := 0) one_pos one_pos _).le) (sq_nonneg _)) hint).mp hint0

end DarrozesGuiraudIdentity

end MeasureTheory
