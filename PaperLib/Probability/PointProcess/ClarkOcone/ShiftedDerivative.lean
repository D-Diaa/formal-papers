module

public import PaperLib.Probability.PointProcess.ClarkOcone.PointRemoval

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Martingale.Convergence
import PaperLib.Probability.PointProcess.SpecificEntropy
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Conditional Expectation of Shifted Capped Malliavin Derivatives

Proves the Mecke shift invariance of conditional Malliavin derivatives on finite-measure rectangles
(`condExp_shifted_capped_ae_eq_zero`) and deduces atomless-time `L¹` Malliavin uniqueness on any
finite-measure rectangle `Ioc 0 S ×ˢ A` (`ae_eq_zero_of_supported_finite_mark`).

## Main declarations

* `TauCeti.Probability.ClarkOcone.condExp_shifted_capped_ae_eq_zero`:
  vanishing conditional derivative for both the capped shifted and capped unshifted functionals
  `1_{μ((0, p₁) × A) ≤ M} F(μ + δ_p)` and `1_{μ((0, p₁) × A) ≤ M} F(μ)` at future times
  `q ∈ (p₁, S] × A`.
* `TauCeti.Probability.ClarkOcone.ae_eq_zero_of_supported_finite_mark`:
  atomless-time `L¹` Malliavin uniqueness for functionals supported on `Ioc 0 S ×ˢ A` with
  `μ_y A < ∞`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability.ClarkOcone

/-! ### Shifted Capped Conditional Malliavin Derivatives -/

section ShiftedDerivative

lemma condExp_shifted_capped_ae_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_int : Integrable F ((μ_t.prod μ_y).poissonLaw))
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) ((μ_t.prod μ_y).poissonLaw) ∧
      ((μ_t.prod μ_y).poissonLaw)[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0)
    (M : ℕ) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0)
        ((μ_t.prod μ_y).poissonLaw) ∧
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0)
        ((μ_t.prod μ_y).poissonLaw) ∧
      (∀ᵐ q ∂((μ_t.prod μ_y).restrict (Ioc p.1 S ×ˢ A)),
        Integrable (addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0) q)
          ((μ_t.prod μ_y).poissonLaw) ∧
        ((μ_t.prod μ_y).poissonLaw)[addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0) q |
            productLeftHistory Y q.1] =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 ∧
        Integrable (addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) q)
          ((μ_t.prod μ_y).poissonLaw) ∧
        ((μ_t.prod μ_y).poissonLaw)[addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) q |
            productLeftHistory Y q.1] =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) := by
  classical
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hΛB : Λ B < ∞ := by
    dsimp only [Λ, B]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hμ_t hμ_yA
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have h_prod_shift_int : Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
      B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (q.2 + Measure.dirac q.1) else 0))
      (Λ.prod P₀) := by
    let g_shift : (ℝ × Y) × Measure (ℝ × Y) → ℝ := fun q ↦
      B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
        (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F q.2 else 0)
    have hm_g : Measurable g_shift := by
      have hm1 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
          B.indicator (fun _ ↦ (1 : ℝ)) q.1 :=
        (measurable_const.indicator hB).comp measurable_fst
      have hm2 : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
          if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F q.2 else 0 :=
        Measurable.ite (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))
          (hFm.comp measurable_snd) measurable_const
      exact hm1.mul hm2
    have h_abs_lhs : ∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν ∂P₀ ≤
        ENNReal.ofReal (((M : ℝ) + 1) * ∫ ν, |F ν| ∂P₀) := by
      have h_ae : ∀ᵐ ν ∂P₀, ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν ≤
          ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |F ν| := by
        filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with
          ν ⟨hsimp, hint, hfin⟩
        have h_pt (p : ℝ × Y) : ENNReal.ofReal |g_shift (p, ν)| ≤
            B.indicator (fun p ↦ {q : (ℝ × Y) × Measure (ℝ × Y) |
              q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
              ENNReal.ofReal |F ν|) p := by
          by_cases hpB : p ∈ B
          · rw [indicator_of_mem hpB]
            by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)
            · simp [g_shift, hpB, hM]
            · simp [g_shift, hM]
          · simp [g_shift, hpB]
        calc ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν
            ≤ ∫⁻ p in B, {q : (ℝ × Y) × Measure (ℝ × Y) |
                q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
                ENNReal.ofReal |F ν| ∂ν := by
              rw [← lintegral_indicator hB]
              exact lintegral_mono h_pt
          _ = (∫⁻ p in B, {q : (ℝ × Y) × Measure (ℝ × Y) |
                q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν) *
                ENNReal.ofReal |F ν| := by
              refine lintegral_mul_const _ ?_
              exact ((measurable_one.indicator (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))).comp
                (measurable_id.prodMk measurable_const))
          _ ≤ ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |F ν| :=
              mul_le_mul_of_nonneg_right (lintegral_early_atoms_le hS hA M hsimp hint hfin) bot_le
      calc ∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν ∂P₀
          ≤ ∫⁻ ν, ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |F ν| ∂P₀ := lintegral_mono_ae h_ae
        _ = ((M : ℝ≥0∞) + 1) * ∫⁻ ν, ENNReal.ofReal |F ν| ∂P₀ :=
            lintegral_const_mul _ hFm.norm.ennreal_ofReal
        _ = ENNReal.ofReal (((M : ℝ) + 1) * ∫ ν, |F ν| ∂P₀) := by
            have h1 : ((M : ℝ≥0∞) + 1) = ENNReal.ofReal ((M : ℝ) + 1) := by
              rw [ENNReal.ofReal_add (Nat.cast_nonneg M) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
            have h2 := ofReal_integral_eq_lintegral_ofReal hF_int.norm
              (ae_of_all _ fun _ ↦ abs_nonneg _)
            simp only [Real.norm_eq_abs] at h2
            rw [h1, ← h2, ← ENNReal.ofReal_mul (by positivity)]
    have h_mecke := hp.lintegral_mecke hm_g.norm.ennreal_ofReal
    have h_shift_eq (q : (ℝ × Y) × Measure (ℝ × Y)) :
        g_shift (q.1, q.2 + Measure.dirac q.1) = B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
          (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (q.2 + Measure.dirac q.1) else 0) := by
      dsimp only [g_shift]
      have hnot : q.1 ∉ Ioo 0 q.1.1 ×ˢ A := fun h ↦ lt_irrefl q.1.1 h.1.2
      have hIoo : (q.2 + Measure.dirac q.1) (Ioo 0 q.1.1 ×ˢ A) = q.2 (Ioo 0 q.1.1 ×ˢ A) := by
        rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
          indicator_of_notMem hnot, add_zero]
      rw [hIoo]
    have hm_shifted : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
          (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (q.2 + Measure.dirac q.1) else 0) := by
      have hm_eq : (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
            B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
              (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (q.2 + Measure.dirac q.1) else 0)) =
          fun q ↦ g_shift (q.1, q.2 + Measure.dirac q.1) := by
        ext q; exact (h_shift_eq q).symm
      rw [hm_eq]
      exact hm_g.comp (measurable_fst.prodMk (measurable_snd.add
        (Measure.measurable_dirac.comp measurable_fst)))
    have h_mecke_rw' : ∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν ∂P₀ =
        ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |B.indicator (fun _ ↦ (1 : ℝ)) p *
          (if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0)| ∂P₀ ∂Λ := by
      have h1 : (∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_shift (p, ν)| ∂ν ∂P₀) =
          ∫⁻ ν, ∫⁻ p, ENNReal.ofReal ‖g_shift (p, id ν)‖ ∂(id ν) ∂P₀ := by
        simp only [id_eq, Real.norm_eq_abs]
      rw [h1, h_mecke]
      refine lintegral_congr fun p ↦ lintegral_congr fun μ ↦ ?_
      simp only [id_eq, Real.norm_eq_abs, h_shift_eq (p, μ)]
    refine ⟨hm_shifted.aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
    have h_fub : ∫⁻ q : (ℝ × Y) × Measure (ℝ × Y),
        ENNReal.ofReal |B.indicator (fun _ ↦ (1 : ℝ)) q.1 *
          (if q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (q.2 + Measure.dirac q.1) else 0)|
        ∂(Λ.prod P₀) =
        ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |B.indicator (fun _ ↦ (1 : ℝ)) p *
          (if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0)| ∂P₀ ∂Λ :=
      lintegral_prod _ hm_shifted.norm.ennreal_ofReal.aemeasurable
    rw [h_fub, ← h_mecke_rw']
    exact h_abs_lhs.trans_lt ENNReal.ofReal_lt_top
  have hp_shift_int : ∀ᵐ p ∂(Λ.restrict B),
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0)
        P₀ := by
    filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae h_prod_shift_int.prod_right_ae] with
      p hpB hp_int
    exact hp_int.congr (ae_of_all _ fun μ ↦ by simp [hpB])
  have hp_unshift_int : ∀ᵐ p ∂(Λ.restrict B),
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) P₀ := by
    filter_upwards [ae_restrict_mem hB] with p _
    let S_p : Set (Measure (ℝ × Y)) := {μ | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)}
    have hSp : MeasurableSet S_p :=
      measurableSet_le (Measure.measurable_coe (measurableSet_Ioo.prod hA)) measurable_const
    exact (hF_int.indicator hSp).congr (ae_of_all _ fun μ ↦ by
      by_cases h : μ ∈ S_p
      · have h' : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) := h
        simp [h, h']
      · have h' : ¬ μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) := h
        simp [h, h'])
  have hB_fin : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.mpr hΛB.ne
  have h_slice (r : ℚ) (N : ℕ) :
      ∀ᵐ p ∂(Λ.restrict (B ∩ (Iio (r : ℝ) ×ˢ univ))),
        ∀ᵐ q ∂(Λ.restrict (B ∩ (Ici (r : ℝ) ×ˢ univ) ∩
            {q : ℝ × Y | ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞)})),
          Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q (μ + Measure.dirac p) else 0) P₀ ∧
          P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
              addOneDiff F q (μ + Measure.dirac p) else 0 |
              productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 ∧
          Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q μ else 0) P₀ ∧
          P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
              addOneDiff F q μ else 0 |
              productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 := by
    let Bpre : Set (ℝ × Y) := B ∩ (Iio (r : ℝ) ×ˢ univ)
    let Bpost : Set (ℝ × Y) := B ∩ (Ici (r : ℝ) ×ˢ univ) ∩
      {q : ℝ × Y | ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞)}
    have hBpre : MeasurableSet Bpre := hB.inter (measurableSet_Iio.prod MeasurableSet.univ)
    have hm_D : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦ addOneDiff F w.1 w.2 := by
      simp_rw [addOneDiff_apply]
      exact (hFm.comp (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))).sub
        (hFm.comp measurable_snd)
    have hD_norm_m : Measurable fun q : ℝ × Y ↦
        ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ :=
      hm_D.norm.ennreal_ofReal.lintegral_prod_right'
    have hBpost : MeasurableSet Bpost :=
      (hB.inter (measurableSet_Ici.prod MeasurableSet.univ)).inter
        (measurableSet_le hD_norm_m measurable_const)
    have hBpre_sub : Bpre ⊆ B := inter_subset_left
    have hBpost_sub : Bpost ⊆ B := inter_subset_left.trans inter_subset_left
    have hΛ_pre : Λ Bpre < ∞ := (measure_mono hBpre_sub).trans_lt hΛB
    have hΛ_post : Λ Bpost < ∞ := (measure_mono hBpost_sub).trans_lt hΛB
    have : IsFiniteMeasure (Λ.restrict Bpre) := isFiniteMeasure_restrict.mpr hΛ_pre.ne
    have : IsFiniteMeasure (Λ.restrict Bpost) := isFiniteMeasure_restrict.mpr hΛ_post.ne
    let Λ₁ : Measure (ℝ × Y) := Λ.restrict Bpre
    let Λ₂ : Measure (ℝ × Y) := Λ.restrict Bpost
    let P_tri : Measure (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) := (Λ₁.prod Λ₂).prod P₀
    let earlyIio : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → Prop := fun z ↦
      (z.2.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 z.1.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)
    have hm_res_r : Measurable[productLeftHistory Y (r : ℝ)]
        (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio (r : ℝ) ×ˢ univ)) := by
      rw [productLeftHistory_eq_comap_restrict_Iio (r : ℝ)]
      exact comap_measurable _
    have hm_early : MeasurableSet[(inferInstance :
        MeasurableSpace ((ℝ × Y) × (ℝ × Y))).prod (productLeftHistory Y (r : ℝ))]
        {z | earlyIio z} := by
      let m_tri : MeasurableSpace (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) :=
        (inferInstance : MeasurableSpace ((ℝ × Y) × (ℝ × Y))).prod (productLeftHistory Y (r : ℝ))
      let f : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞ :=
        fun w ↦ w.2 (Ioo 0 w.1.1 ×ˢ A)
      have hf_m : Measurable f :=
        measurable_of_Iic fun c ↦ measurableSet_Ioo_measure_le hA c
      have hm_cnt : @Measurable (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) ℝ≥0∞ m_tri inferInstance
          (fun z ↦ (z.2.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 z.1.1.1 ×ˢ A)) := by
        have hcomp : (fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
              (z.2.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 z.1.1.1 ×ˢ A)) =
            f ∘ (fun z ↦ (z.1.1, z.2.restrict (Iio (r : ℝ) ×ˢ univ))) := rfl
        rw [hcomp]
        refine hf_m.comp ?_
        have h1 : @Measurable (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) (ℝ × Y)
            m_tri inferInstance (fun z ↦ z.1.1) :=
          (@measurable_fst (ℝ × Y) (ℝ × Y) inferInstance inferInstance).comp
            (@measurable_fst ((ℝ × Y) × (ℝ × Y)) (Measure (ℝ × Y))
              inferInstance (productLeftHistory Y (r : ℝ)))
        have h2 : @Measurable (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y)) (Measure (ℝ × Y))
            m_tri inferInstance (fun z ↦ z.2.restrict (Iio (r : ℝ) ×ˢ univ)) :=
          hm_res_r.comp (@measurable_snd ((ℝ × Y) × (ℝ × Y)) (Measure (ℝ × Y))
            inferInstance (productLeftHistory Y (r : ℝ)))
        exact Measurable.prodMk (m := m_tri) h1 h2
      exact hm_cnt measurableSet_Iic
    have h_trim_le : (inferInstance : MeasurableSpace ((ℝ × Y) × (ℝ × Y))).prod
        (productLeftHistory Y (r : ℝ)) ≤
        (inferInstance : MeasurableSpace (((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y))) :=
      @MeasurableSpace.prod_mono _ _ inferInstance inferInstance
        (productLeftHistory Y (r : ℝ)) inferInstance le_rfl (productLeftHistory_le (r : ℝ))
    have hm_early_amb : MeasurableSet {z | earlyIio z} := h_trim_le _ hm_early
    have h_early_eq (p q : ℝ × Y) (hp : p.1 < (r : ℝ)) (μ : Measure (ℝ × Y)) :
        earlyIio ((p, q), μ) ↔ μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) := by
      have hsub : Ioo 0 p.1 ×ˢ A ⊆ Iio (r : ℝ) ×ˢ univ :=
        Set.prod_mono (fun _ hx ↦ hx.2.trans hp) (subset_univ A)
      have hres : (μ.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
        rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub]
      simp only [earlyIio, hres]
    let f_sh : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ := fun z ↦
      if earlyIio z then addOneDiff F z.1.2 (z.2 + Measure.dirac z.1.1) else 0
    let f_un : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ := fun z ↦
      if earlyIio z then addOneDiff F z.1.2 z.2 else 0
    have hf_sh_m : Measurable f_sh := by
      have hm_eval : Measurable fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
          addOneDiff F z.1.2 (z.2 + Measure.dirac z.1.1) :=
        hm_D.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.add (Measure.measurable_dirac.comp (measurable_fst.comp measurable_fst))))
      exact Measurable.ite hm_early_amb hm_eval measurable_const
    have hf_un_m : Measurable f_un :=
      Measurable.ite hm_early_amb
        (hm_D.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    have hf_un_int : Integrable f_un P_tri := by
      refine ⟨hf_un_m.aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
      have h_fub1 : ∫⁻ z, ENNReal.ofReal |f_un z| ∂P_tri =
          ∫⁻ pq, ∫⁻ μ, ENNReal.ofReal |f_un (pq, μ)| ∂P₀ ∂(Λ₁.prod Λ₂) :=
        lintegral_prod _ hf_un_m.norm.ennreal_ofReal.aemeasurable
      have h_fub2 : ∫⁻ pq : (ℝ × Y) × (ℝ × Y), ∫⁻ μ, ENNReal.ofReal |f_un (pq, μ)| ∂P₀
            ∂(Λ₁.prod Λ₂) =
          ∫⁻ p, ∫⁻ q, ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀ ∂Λ₂ ∂Λ₁ :=
        lintegral_prod _ hf_un_m.norm.ennreal_ofReal.lintegral_prod_right'.aemeasurable
      rw [h_fub1, h_fub2]
      have h_le : ∀ᵐ p ∂Λ₁, ∫⁻ q, ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀ ∂Λ₂ ≤
          Λ₂ univ * (N : ℝ≥0∞) := by
        refine ae_of_all _ fun p ↦ ?_
        have h_in : ∀ᵐ q ∂Λ₂, ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀ ≤ (N : ℝ≥0∞) := by
          filter_upwards [ae_restrict_mem hBpost] with q hq
          calc ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀
              ≤ ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ :=
                lintegral_mono fun μ ↦ by
                  dsimp only [f_un]; split_ifs <;> simp
            _ ≤ (N : ℝ≥0∞) := hq.2
        calc ∫⁻ q, ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀ ∂Λ₂
            ≤ ∫⁻ _, (N : ℝ≥0∞) ∂Λ₂ := lintegral_mono_ae h_in
          _ = (N : ℝ≥0∞) * Λ₂ univ := lintegral_const _
          _ = Λ₂ univ * (N : ℝ≥0∞) := mul_comm _ _
      calc ∫⁻ p, ∫⁻ q, ∫⁻ μ, ENNReal.ofReal |f_un ((p, q), μ)| ∂P₀ ∂Λ₂ ∂Λ₁
          ≤ ∫⁻ _, Λ₂ univ * (N : ℝ≥0∞) ∂Λ₁ := lintegral_mono_ae h_le
        _ = (Λ₂ univ * (N : ℝ≥0∞)) * Λ₁ univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (measure_lt_top Λ₂ univ) (ENNReal.natCast_lt_top N))
            (measure_lt_top Λ₁ univ)
    have hf_sh_int : Integrable f_sh P_tri := by
      refine ⟨hf_sh_m.aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
      have h_fub1 : ∫⁻ z, ENNReal.ofReal |f_sh z| ∂P_tri =
          ∫⁻ pq, ∫⁻ μ, ENNReal.ofReal |f_sh (pq, μ)| ∂P₀ ∂(Λ₁.prod Λ₂) :=
        lintegral_prod _ hf_sh_m.norm.ennreal_ofReal.aemeasurable
      have h_fub2 : ∫⁻ pq : (ℝ × Y) × (ℝ × Y), ∫⁻ μ, ENNReal.ofReal |f_sh (pq, μ)| ∂P₀
            ∂(Λ₁.prod Λ₂) =
          ∫⁻ q, ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₁ ∂Λ₂ := by
        have h_inner_m : Measurable (fun pq : (ℝ × Y) × (ℝ × Y) ↦
            ∫⁻ μ, ENNReal.ofReal |f_sh (pq, μ)| ∂P₀) :=
          hf_sh_m.norm.ennreal_ofReal.lintegral_prod_right'
        have h1 : ∫⁻ pq : (ℝ × Y) × (ℝ × Y), ∫⁻ μ, ENNReal.ofReal |f_sh (pq, μ)| ∂P₀
              ∂(Λ₁.prod Λ₂) =
            ∫⁻ p, ∫⁻ q, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₂ ∂Λ₁ :=
          lintegral_prod _ h_inner_m.aemeasurable
        rw [h1]
        exact lintegral_lintegral_swap (f := fun p q ↦ ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀)
          h_inner_m.aemeasurable
      rw [h_fub1, h_fub2]
      have h_q_le : ∀ᵐ q ∂Λ₂,
          ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₁ ≤
            ((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞) := by
        filter_upwards [ae_restrict_mem hBpost] with q hq
        let g_q : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞ := fun w ↦
          Bpre.indicator (fun _ ↦ (1 : ℝ≥0∞)) w.1 *
            ({w : (ℝ × Y) × Measure (ℝ × Y) |
                w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator
                  (1 : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞) w *
              ENNReal.ofReal |addOneDiff F q w.2|)
        have hg_q_m : Measurable g_q := by
          have hm1 : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              Bpre.indicator (fun _ ↦ (1 : ℝ≥0∞)) w.1 :=
            (measurable_one.indicator hBpre).comp measurable_fst
          have hm2 : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              {w : (ℝ × Y) × Measure (ℝ × Y) |
                w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator
                  (1 : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞) w :=
            measurable_one.indicator (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))
          have hm3 : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              ENNReal.ofReal |addOneDiff F q w.2| :=
            (hm_D.comp (measurable_const.prodMk measurable_snd)).norm.ennreal_ofReal
          exact hm1.mul (hm2.mul hm3)
        have h_mecke_q := hp.lintegral_mecke hg_q_m
        simp only [id_eq] at h_mecke_q
        have h_shift_q : ∫⁻ p, ∫⁻ μ, g_q (p, μ + Measure.dirac p) ∂P₀ ∂Λ =
            ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₁ := by
          have hev : (fun p : ℝ × Y ↦ ∫⁻ μ, g_q (p, μ + Measure.dirac p) ∂P₀) =
              Bpre.indicator (fun p ↦ ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀) := by
            ext p
            by_cases hp_pre : p ∈ Bpre
            · rw [indicator_of_mem hp_pre]
              refine lintegral_congr fun μ ↦ ?_
              have hnot : p ∉ Ioo 0 p.1 ×ˢ A := fun h ↦ lt_irrefl p.1 h.1.2
              have hIoo : (μ + Measure.dirac p) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
                rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
                  indicator_of_notMem hnot, add_zero]
              have hearly := h_early_eq p q hp_pre.2.1 μ
              dsimp only [g_q, f_sh]
              rw [indicator_of_mem hp_pre, one_mul]
              by_cases hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)
              · have hmem : (p, μ + Measure.dirac p) ∈
                    {w : (ℝ × Y) × Measure (ℝ × Y) | w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)} := by
                  simpa only [mem_ofPred_eq, hIoo] using hM
                have he : earlyIio ((p, q), μ) := hearly.mpr hM
                rw [indicator_of_mem hmem, Pi.one_apply, one_mul,
                  ite_eq_left_of_eq_true _ _ (eq_true he)]
              · have hnotmem : (p, μ + Measure.dirac p) ∉
                    {w : (ℝ × Y) × Measure (ℝ × Y) | w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)} := by
                  simpa only [mem_ofPred_eq, hIoo] using hM
                have he : ¬ earlyIio ((p, q), μ) := fun h ↦ hM (hearly.mp h)
                rw [indicator_of_notMem hnotmem, zero_mul,
                  ite_eq_right_of_eq_false _ _ (eq_false he), abs_zero, ENNReal.ofReal_zero]
            · rw [indicator_of_notMem hp_pre]
              have h0 : ∀ μ, g_q (p, μ + Measure.dirac p) = 0 := fun μ ↦ by simp [g_q, hp_pre]
              simp_rw [h0, lintegral_zero]
          rw [hev, lintegral_indicator hBpre]
        have h_ae_nu : ∀ᵐ ν ∂P₀, ∫⁻ p, g_q (p, ν) ∂ν ≤
            ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| := by
          filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with
            ν ⟨hsimp, hint, hfin⟩
          have h_pt (p : ℝ × Y) : g_q (p, ν) ≤
              B.indicator (fun p ↦ {w : (ℝ × Y) × Measure (ℝ × Y) |
                w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
                ENNReal.ofReal |addOneDiff F q ν|) p := by
            dsimp only [g_q]
            by_cases hpB : p ∈ B
            · rw [indicator_of_mem hpB]
              by_cases hp_pre : p ∈ Bpre
              · simp [hp_pre]
              · simp [hp_pre]
            · have hp_pre : p ∉ Bpre := fun h ↦ hpB (hBpre_sub h)
              simp [hpB, hp_pre]
          calc ∫⁻ p, g_q (p, ν) ∂ν
              ≤ ∫⁻ p in B, {w : (ℝ × Y) × Measure (ℝ × Y) |
                  w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
                  ENNReal.ofReal |addOneDiff F q ν| ∂ν := by
                rw [← lintegral_indicator hB]; exact lintegral_mono h_pt
            _ = (∫⁻ p in B, {w : (ℝ × Y) × Measure (ℝ × Y) |
                  w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν) *
                  ENNReal.ofReal |addOneDiff F q ν| :=
                lintegral_mul_const _ ((measurable_one.indicator
                  (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))).comp
                    (measurable_id.prodMk measurable_const))
            _ ≤ ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| :=
                mul_le_mul_of_nonneg_right
                  (lintegral_early_atoms_le hS hA M hsimp hint hfin) bot_le
        calc ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₁
            = ∫⁻ p, ∫⁻ μ, g_q (p, μ + Measure.dirac p) ∂P₀ ∂Λ := h_shift_q.symm
          _ = ∫⁻ ν, ∫⁻ p, g_q (p, ν) ∂ν ∂P₀ := h_mecke_q.symm
          _ ≤ ∫⁻ ν, ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| ∂P₀ :=
              lintegral_mono_ae h_ae_nu
          _ = ((M : ℝ≥0∞) + 1) * ∫⁻ ν, ENNReal.ofReal |addOneDiff F q ν| ∂P₀ :=
              lintegral_const_mul _
                (hm_D.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
          _ ≤ ((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞) := mul_le_mul_right hq.2 _
      calc ∫⁻ q, ∫⁻ p, ∫⁻ μ, ENNReal.ofReal |f_sh ((p, q), μ)| ∂P₀ ∂Λ₁ ∂Λ₂
          ≤ ∫⁻ _, ((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞) ∂Λ₂ := lintegral_mono_ae h_q_le
        _ = (((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞)) * Λ₂ univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
              ⟨ENNReal.natCast_lt_top M, ENNReal.one_lt_top⟩)
              (ENNReal.natCast_lt_top N))
            (measure_lt_top Λ₂ univ)
    have h_rect_un (U₁ U₂ : Set (ℝ × Y)) (E : Set (Measure (ℝ × Y)))
        (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
        (hE : MeasurableSet[productLeftHistory Y (r : ℝ)] E) :
        ∫ z in (U₁ ×ˢ U₂) ×ˢ E, f_un z ∂P_tri = 0 := by
      have hE_amb : MeasurableSet E := productLeftHistory_le (r : ℝ) E hE
      have hs_amb : MeasurableSet ((U₁ ×ˢ U₂) ×ˢ E) := (hU₁.prod hU₂).prod hE_amb
      rw [← integral_indicator hs_amb]
      have hind_eq : (fun z ↦ ((U₁ ×ˢ U₂) ×ˢ E).indicator f_un z) =
          fun z ↦ (U₁ ×ˢ U₂).indicator (fun pq ↦ E.indicator (fun μ ↦ f_un (pq, μ)) z.2)
            z.1 := by
        ext ⟨pq, μ⟩; by_cases hpq : pq ∈ U₁ ×ˢ U₂ <;> by_cases hμ : μ ∈ E <;> simp [hpq, hμ]
      have h_int_ind : Integrable (fun z ↦ (U₁ ×ˢ U₂).indicator
          (fun pq ↦ E.indicator (fun μ ↦ f_un (pq, μ)) z.2) z.1) P_tri :=
        (hf_un_int.indicator hs_amb).congr (ae_of_all _ fun z ↦ by
          rcases z with ⟨pq, μ⟩; exact congrFun hind_eq (pq, μ))
      rw [hind_eq, integral_prod _ h_int_ind]
      have h_zero : ∀ᵐ pq ∂(Λ₁.prod Λ₂),
          (U₁ ×ˢ U₂).indicator (fun pq ↦ ∫ μ, E.indicator (fun μ ↦ f_un (pq, μ)) μ ∂P₀) pq = 0 := by
        have hDF_post : ∀ᵐ q ∂Λ₂,
            Integrable (addOneDiff F q) P₀ ∧
            P₀[addOneDiff F q | productLeftHistory Y q.1] =ᵐ[P₀] 0 :=
          ae_restrict_of_ae_restrict_of_subset hBpost_sub hDF
        have h_ae_q : ∀ᵐ pq ∂(Λ₁.prod Λ₂),
            pq.1 ∈ Bpre ∧ pq.2 ∈ Bpost ∧
            Integrable (addOneDiff F pq.2) P₀ ∧
            P₀[addOneDiff F pq.2 | productLeftHistory Y pq.2.1] =ᵐ[P₀] 0 := by
          have h1 : ∀ᵐ pq ∂(Λ₁.prod Λ₂), pq.1 ∈ Bpre :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hBpre)
          have h2 : ∀ᵐ pq ∂(Λ₁.prod Λ₂), pq.2 ∈ Bpost ∧
              Integrable (addOneDiff F pq.2) P₀ ∧
              P₀[addOneDiff F pq.2 | productLeftHistory Y pq.2.1] =ᵐ[P₀] 0 :=
            Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem hBpost).and hDF_post)
          exact h1.and h2
        filter_upwards [h_ae_q] with ⟨p, q⟩ ⟨hp_pre, hq_post, hDq_int, hDq_ce⟩
        by_cases hpq : (p, q) ∈ U₁ ×ˢ U₂
        · rw [indicator_of_mem hpq, integral_indicator hE_amb]
          let E' : Set (Measure (ℝ × Y)) := E ∩ {μ | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)}
          have hE'_r : MeasurableSet[productLeftHistory Y (r : ℝ)] E' := by
            refine hE.inter ?_
            rw [productLeftHistory_eq_comap_restrict_Iio (r : ℝ)]
            refine ⟨{μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)},
              measurableSet_le (Measure.measurable_coe (measurableSet_Ioo.prod hA))
                measurable_const, ?_⟩
            ext μ
            have hsub : Ioo 0 p.1 ×ˢ A ⊆ Iio (r : ℝ) ×ˢ univ :=
              Set.prod_mono (fun _ hx ↦ hx.2.trans hp_pre.2.1) (subset_univ A)
            have hres : (μ.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 p.1 ×ˢ A) =
                μ (Ioo 0 p.1 ×ˢ A) := by
              rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub]
            simp only [mem_preimage, mem_ofPred_eq, hres]
          have hrq : (r : ℝ) ≤ q.1 := hq_post.1.2.1
          have hE'_q : MeasurableSet[productLeftHistory Y q.1] E' :=
            productLeftHistory_mono hrq _ hE'_r
          have hE'_amb : MeasurableSet E' := productLeftHistory_le q.1 _ hE'_q
          have h_congr : (∫ μ in E, f_un ((p, q), μ) ∂P₀) = ∫ μ in E', addOneDiff F q μ ∂P₀ := by
            rw [← integral_indicator hE_amb, ← integral_indicator hE'_amb]
            refine integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
            have hearly := h_early_eq p q hp_pre.2.1 μ
            dsimp only [f_un]
            by_cases hμE : μ ∈ E <;> by_cases hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)
            · have he : earlyIio ((p, q), μ) := hearly.mpr hM
              have hmem : μ ∈ E' := ⟨hμE, hM⟩
              simp [hμE, hmem, he]
            · have he : ¬ earlyIio ((p, q), μ) := fun h ↦ hM (hearly.mp h)
              have hnot : μ ∉ E' := fun h ↦ hM h.2
              simp [hμE, hnot, he]
            · have hnot : μ ∉ E' := fun h ↦ hμE h.1
              simp [hμE, hnot]
            · have hnot : μ ∉ E' := fun h ↦ hμE h.1
              simp [hμE, hnot]
          rw [h_congr, ← setIntegral_condExp (productLeftHistory_le q.1) hDq_int hE'_q]
          exact integral_eq_zero_of_ae (ae_restrict_of_ae hDq_ce)
        · rw [indicator_of_notMem hpq]
      refine integral_eq_zero_of_ae (h_zero.mono fun pq hpq ↦ ?_)
      by_cases hmem : pq ∈ U₁ ×ˢ U₂
      · rw [indicator_of_mem hmem] at hpq
        simpa [indicator_of_mem hmem] using hpq
      · simp [indicator_of_notMem hmem]
    have h_rect_sh (U₁ U₂ : Set (ℝ × Y)) (E : Set (Measure (ℝ × Y)))
        (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
        (hE : MeasurableSet[productLeftHistory Y (r : ℝ)] E) :
        ∫ z in (U₁ ×ˢ U₂) ×ˢ E, f_sh z ∂P_tri = 0 := by
      have hE_amb : MeasurableSet E := productLeftHistory_le (r : ℝ) E hE
      have hs_amb : MeasurableSet ((U₁ ×ˢ U₂) ×ˢ E) := (hU₁.prod hU₂).prod hE_amb
      rw [← integral_indicator hs_amb]
      have hind_eq : (fun z ↦ ((U₁ ×ˢ U₂) ×ˢ E).indicator f_sh z) =
          fun z ↦ (U₁ ×ˢ U₂).indicator (fun pq ↦ E.indicator (fun μ ↦ f_sh (pq, μ)) z.2)
            z.1 := by
        ext ⟨pq, μ⟩; by_cases hpq : pq ∈ U₁ ×ˢ U₂ <;> by_cases hμ : μ ∈ E <;> simp [hpq, hμ]
      have h_int_ind : Integrable (fun z ↦ (U₁ ×ˢ U₂).indicator
          (fun pq ↦ E.indicator (fun μ ↦ f_sh (pq, μ)) z.2) z.1) P_tri :=
        (hf_sh_int.indicator hs_amb).congr (ae_of_all _ fun z ↦ by
          rcases z with ⟨pq, μ⟩
          exact congrFun hind_eq (pq, μ))
      rw [hind_eq, integral_prod _ h_int_ind]
      have h_fub : ∫ pq, ∫ μ, (U₁ ×ˢ U₂).indicator
            (fun pq ↦ E.indicator (fun μ ↦ f_sh (pq, μ)) μ) pq ∂P₀ ∂(Λ₁.prod Λ₂) =
          ∫ q, ∫ p, (if q ∈ U₂ ∧ p ∈ U₁ then ∫ μ in E, f_sh ((p, q), μ) ∂P₀ else 0) ∂Λ₁ ∂Λ₂ := by
        have h_int_fn : Integrable (fun pq : (ℝ × Y) × (ℝ × Y) ↦
            ∫ μ, (U₁ ×ˢ U₂).indicator
              (fun pq ↦ E.indicator (fun μ ↦ f_sh (pq, μ)) μ) pq ∂P₀) (Λ₁.prod Λ₂) :=
          h_int_ind.integral_prod_left
        rw [integral_prod_symm _ h_int_fn]
        refine integral_congr_ae (ae_of_all _ fun q ↦ integral_congr_ae (ae_of_all _ fun p ↦ ?_))
        by_cases hqU : q ∈ U₂ <;> by_cases hpU : p ∈ U₁
        · simp [hpU, hqU, integral_indicator hE_amb]
        · simp [hpU, hqU]
        · simp [hpU, hqU]
        · simp [hpU, hqU]
      rw [h_fub]
      have hDF_post : ∀ᵐ q ∂Λ₂,
          q ∈ Bpost ∧
          Integrable (addOneDiff F q) P₀ ∧
          P₀[addOneDiff F q | productLeftHistory Y q.1] =ᵐ[P₀] 0 :=
        (ae_restrict_mem hBpost).and (ae_restrict_of_ae_restrict_of_subset hBpost_sub hDF)
      refine integral_eq_zero_of_ae (hDF_post.mono fun q ⟨hq_post, hDq_int, hDq_ce⟩ ↦ ?_)
      by_cases hqU : q ∈ U₂
      · simp only [hqU, true_and]
        let U₁' : Set (ℝ × Y) := U₁ ∩ Bpre
        have hU₁' : MeasurableSet U₁' := hU₁.inter hBpre
        have hrq : (r : ℝ) ≤ q.1 := hq_post.1.2.1
        let g_UE : (ℝ × Y) × Measure (ℝ × Y) → ℝ := fun w ↦
          U₁'.indicator (fun _ ↦ (1 : ℝ)) w.1 *
            (if w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                removePointOn (r : ℝ) A w.1.1 w.2 ∈ E then addOneDiff F q w.2 else 0)
        have hDq_m : Measurable (addOneDiff F q) :=
          hm_D.comp (measurable_const.prodMk measurable_id)
        have hm_rm_E : MeasurableSet
            {w : (ℝ × Y) × Measure (ℝ × Y) | removePointOn (r : ℝ) A w.1.1 w.2 ∈ E} :=
          hE_amb.preimage ((measurable_removePointOn (r : ℝ) hA).comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        have hm_gUE : Measurable g_UE := by
          have hm1 : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              U₁'.indicator (fun _ ↦ (1 : ℝ)) w.1 :=
            (measurable_const.indicator hU₁').comp measurable_fst
          have hm2 : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              if w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                  removePointOn (r : ℝ) A w.1.1 w.2 ∈ E then addOneDiff F q w.2 else 0 :=
            Measurable.ite ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).inter hm_rm_E)
              (hDq_m.comp measurable_snd) measurable_const
          exact hm1.mul hm2
        have h_abs_UE : ∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_UE (p, ν)| ∂ν ∂P₀ < ∞ := by
          have h_ae_nu : ∀ᵐ ν ∂P₀, ∫⁻ p, ENNReal.ofReal |g_UE (p, ν)| ∂ν ≤
              ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| := by
            filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with
              ν ⟨hsimp, hint, hfin⟩
            have h_pt (p : ℝ × Y) : ENNReal.ofReal |g_UE (p, ν)| ≤
                B.indicator (fun p ↦ {w : (ℝ × Y) × Measure (ℝ × Y) |
                  w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
                  ENNReal.ofReal |addOneDiff F q ν|) p := by
              dsimp only [g_UE]
              by_cases hpB : p ∈ B
              · rw [indicator_of_mem hpB]
                by_cases hpU : p ∈ U₁' <;> by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;>
                  by_cases hEr : removePointOn (r : ℝ) A p.1 ν ∈ E <;> simp [hpU, hM, hEr]
              · have hpU : p ∉ U₁' := fun h ↦ hpB (hBpre_sub h.2)
                simp [hpB, hpU]
            calc ∫⁻ p, ENNReal.ofReal |g_UE (p, ν)| ∂ν
                ≤ ∫⁻ p in B, {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) *
                    ENNReal.ofReal |addOneDiff F q ν| ∂ν := by
                  rw [← lintegral_indicator hB]; exact lintegral_mono h_pt
              _ = (∫⁻ p in B, {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν) *
                    ENNReal.ofReal |addOneDiff F q ν| :=
                  lintegral_mul_const _ ((measurable_one.indicator
                    (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))).comp
                      (measurable_id.prodMk measurable_const))
              _ ≤ ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| :=
                  mul_le_mul_of_nonneg_right
                    (lintegral_early_atoms_le hS hA M hsimp hint hfin) bot_le
          calc ∫⁻ ν, ∫⁻ p, ENNReal.ofReal |g_UE (p, ν)| ∂ν ∂P₀
              ≤ ∫⁻ ν, ((M : ℝ≥0∞) + 1) * ENNReal.ofReal |addOneDiff F q ν| ∂P₀ :=
                lintegral_mono_ae h_ae_nu
            _ = ((M : ℝ≥0∞) + 1) * ∫⁻ ν, ENNReal.ofReal |addOneDiff F q ν| ∂P₀ :=
                lintegral_const_mul _ hDq_m.norm.ennreal_ofReal
            _ ≤ ((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞) := mul_le_mul_right hq_post.2 _
            _ < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
                ⟨ENNReal.natCast_lt_top M, ENNReal.one_lt_top⟩)
                (ENNReal.natCast_lt_top N)
        have h_mecke_raw := hp.lintegral_mecke hm_gUE.norm.ennreal_ofReal
        simp only [id_eq] at h_mecke_raw
        have h_signed_UE : Integrable (fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
            g_UE (w.1, w.2 + Measure.dirac w.1)) (Λ.prod P₀) := by
          refine ⟨(hm_gUE.comp (measurable_fst.prodMk (measurable_snd.add
            (Measure.measurable_dirac.comp measurable_fst)))).aestronglyMeasurable, ?_⟩
          simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
          have hm_fn : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
              ENNReal.ofReal |g_UE (w.1, w.2 + Measure.dirac w.1)| :=
            (hm_gUE.comp (measurable_fst.prodMk (measurable_snd.add
              (Measure.measurable_dirac.comp measurable_fst)))).norm.ennreal_ofReal
          rw [lintegral_prod _ hm_fn.aemeasurable]
          have h_rw : ∫⁻ x, ∫⁻ ω, ENNReal.ofReal |g_UE (x, ω + Measure.dirac x)| ∂P₀ ∂Λ =
              ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ‖g_UE (x, ω + Measure.dirac x)‖ ∂P₀ ∂Λ := by
            simp only [Real.norm_eq_abs]
          rw [h_rw, ← h_mecke_raw]
          simpa only [Real.norm_eq_abs] using h_abs_UE
        obtain ⟨_, _, h_mecke_UE⟩ := hp.integral_mecke hm_gUE h_signed_UE
        simp only [id_eq] at h_mecke_UE
        have h_lhs_eq : (∫ p, (if p ∈ U₁ then ∫ μ in E, f_sh ((p, q), μ) ∂P₀ else 0) ∂Λ₁) =
            ∫ ν, ∫ p, g_UE (p, ν) ∂ν ∂P₀ := by
          have h_inner_UE (p : ℝ × Y) :
              (∫ μ, g_UE (p, μ + Measure.dirac p) ∂P₀) =
                U₁'.indicator (fun p ↦ ∫ μ in E, f_sh ((p, q), μ) ∂P₀) p := by
            by_cases hpU' : p ∈ U₁'
            · rw [indicator_of_mem hpU']
              have hp_pre : p ∈ Bpre := hpU'.2
              have h_null_pt : ∀ᵐ μ ∂P₀, μ ({p.1} ×ˢ A) = 0 := by
                have hm_pt : MeasurableSet ({p.1} ×ˢ A) := (measurableSet_singleton p.1).prod hA
                have hv := hp.voidProb_eq hm_pt
                have hΛ0 : Λ ({p.1} ×ˢ A) = 0 := by
                  rw [Measure.prod_prod, measure_singleton, zero_mul]
                rw [Measure.voidProb_def, hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
                rw [ae_iff]
                exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (Measure.measurable_coe hm_pt)
                  measurable_const)).mpr hv
              have h_ae_rm : ∀ᵐ μ ∂P₀, removePointOn (r : ℝ) A p.1 (μ + Measure.dirac p) = μ := by
                filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA,
                  h_null_pt] with μ ⟨_, hint_B, hfin_B⟩ hpt0
                have hp_Ioo_r : p ∈ Ioo 0 (r : ℝ) ×ˢ A := ⟨⟨hp_pre.1.1.1, hp_pre.2.1⟩, hp_pre.1.2⟩
                have hr_le_S : (r : ℝ) ≤ S := hrq.trans (hBpost_sub hq_post).1.2
                have hsub_r : Ioo 0 (r : ℝ) ×ˢ A ⊆ B := by
                  rintro ⟨t, y⟩ ⟨⟨ht0, htr⟩, hy⟩
                  exact ⟨⟨ht0, htr.le.trans hr_le_S⟩, hy⟩
                have hfin_r : μ (Ioo 0 (r : ℝ) ×ˢ A) < ∞ := (measure_mono hsub_r).trans_lt hfin_B
                have hint_r : ((μ.restrict (Ioo 0 (r : ℝ) ×ˢ A)).map Prod.fst).IsIntegerValued := by
                  rw [Measure.isIntegerValued_def]
                  intro s hs hlt
                  have hev : (μ.restrict (Ioo 0 (r : ℝ) ×ˢ A)).map Prod.fst s =
                      ((μ.restrict B).map Prod.fst) (s ∩ Ioo 0 (r : ℝ)) := by
                    rw [Measure.map_apply measurable_fst hs,
                      Measure.map_apply measurable_fst (hs.inter measurableSet_Ioo),
                      Measure.restrict_apply (measurable_fst hs),
                      Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Ioo))]
                    congr 1; ext ⟨t, y⟩
                    simp only [B, mem_inter_iff, mem_preimage, mem_prod, mem_Ioo, mem_Ioc]
                    exact ⟨fun ⟨hx, ⟨ht0, htr⟩, hy⟩ ↦
                        ⟨⟨hx, ht0, htr⟩, ⟨ht0, htr.le.trans hr_le_S⟩, hy⟩,
                      fun ⟨⟨hx, _, htr⟩, ⟨ht0, _⟩, hy⟩ ↦ ⟨hx, ⟨ht0, htr⟩, hy⟩⟩
                  rw [hev] at hlt ⊢
                  exact hint_B.exists_eq_natCast (hs.inter measurableSet_Ioo) hlt
                exact removePointOn_add_dirac hA hp_Ioo_r hfin_r hint_r hpt0
              rw [← integral_indicator hE_amb]
              refine integral_congr_ae (h_ae_rm.mono fun μ hrm ↦ ?_)
              have hnot : p ∉ Ioo 0 p.1 ×ˢ A := fun h ↦ lt_irrefl p.1 h.1.2
              have hIoo : (μ + Measure.dirac p) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
                rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
                  indicator_of_notMem hnot, add_zero]
              have hearly := h_early_eq p q hp_pre.2.1 μ
              dsimp only [g_UE, f_sh]
              rw [indicator_of_mem hpU', one_mul, hIoo, hrm]
              by_cases hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;> by_cases hμE : μ ∈ E
              · have he : earlyIio ((p, q), μ) := hearly.mpr hM; simp [hM, hμE, he]
              · simp [hM, hμE]
              · have he : ¬ earlyIio ((p, q), μ) := fun h ↦ hM (hearly.mp h); simp [hM, hμE, he]
              · simp [hM, hμE]
            · rw [indicator_of_notMem hpU']; simp [g_UE, hpU']
          calc (∫ p, (if p ∈ U₁ then ∫ μ in E, f_sh ((p, q), μ) ∂P₀ else 0) ∂Λ₁)
              = ∫ p, U₁'.indicator (fun p ↦ ∫ μ in E, f_sh ((p, q), μ) ∂P₀) p ∂Λ := by
                have heq_if : (fun p : ℝ × Y ↦ if p ∈ U₁ then
                      ∫ μ in E, f_sh ((p, q), μ) ∂P₀ else 0) =
                    U₁.indicator (fun p ↦ ∫ μ in E, f_sh ((p, q), μ) ∂P₀) := by
                  ext p; by_cases hpU : p ∈ U₁ <;> simp [hpU]
                rw [heq_if, integral_indicator hU₁]
                dsimp only [Λ₁]
                rw [Measure.restrict_restrict hU₁, ← integral_indicator hU₁']
            _ = ∫ p, ∫ μ, g_UE (p, μ + Measure.dirac p) ∂P₀ ∂Λ := by
                refine integral_congr_ae (ae_of_all _ fun p ↦ (h_inner_UE p).symm)
            _ = ∫ ν, ∫ p, g_UE (p, ν) ∂ν ∂P₀ := h_mecke_UE.symm
        rw [h_lhs_eq]
        let N_UE' : Measure (ℝ × Y) → ℝ := fun ν ↦ min ((M : ℝ) + 1)
          ({ν : Measure (ℝ × Y) | ν U₁' < ∞}.indicator
            (fun ν ↦ ∫⁻ p in U₁',
              {w : (ℝ × Y) × Measure (ℝ × Y) |
                w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1 (p, ν) ∂ν) ν).toReal
        have hNUE_m' : Measurable N_UE' :=
          measurable_const.min (Measure.measurable_indicator_lt_top_setLIntegral hU₁'
            ((measurable_one.indicator ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).inter
              hm_rm_E)))).ennreal_toReal
        have hNUE_hr : Measurable[productLeftHistory Y (r : ℝ)] N_UE' := by
          rw [productLeftHistory_eq_comap_restrict_Iio (r : ℝ)]
          have hcomp_eq : N_UE' =
              N_UE' ∘ fun ν : Measure (ℝ × Y) ↦ ν.restrict (Iio (r : ℝ) ×ˢ univ) := by
            funext ν
            have hU₁'_sub_r : U₁' ⊆ Iio (r : ℝ) ×ˢ univ :=
              inter_subset_right.trans inter_subset_right
            have hres_U₁' : (ν.restrict (Iio (r : ℝ) ×ˢ univ)).restrict U₁' = ν.restrict U₁' :=
              Measure.restrict_restrict_of_subset hU₁'_sub_r
            have hfin_eq : (ν.restrict (Iio (r : ℝ) ×ˢ univ)) U₁' = ν U₁' := by
              rw [← Measure.restrict_apply_univ, hres_U₁', Measure.restrict_apply_univ]
            have hint_eq : (∫⁻ p in U₁', {w : (ℝ × Y) × Measure (ℝ × Y) |
                  w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                  removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1
                  (p, ν.restrict (Iio (r : ℝ) ×ˢ univ)) ∂(ν.restrict (Iio (r : ℝ) ×ˢ univ))) =
                ∫⁻ p in U₁', {w : (ℝ × Y) × Measure (ℝ × Y) |
                  w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                  removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1 (p, ν) ∂ν := by
              rw [hres_U₁']
              refine setLIntegral_congr_fun hU₁' fun p hpU' ↦ ?_
              have hp_pre : p ∈ Bpre := hpU'.2
              have hsub_p : Ioo 0 p.1 ×ˢ A ⊆ Iio (r : ℝ) ×ˢ univ :=
                Set.prod_mono (fun _ hx ↦ hx.2.trans hp_pre.2.1) (subset_univ A)
              have hIoo_p : (ν.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 p.1 ×ˢ A) =
                  ν (Ioo 0 p.1 ×ˢ A) := by
                rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub_p]
              have hE_rm_iff : removePointOn (r : ℝ) A p.1 (ν.restrict (Iio (r : ℝ) ×ˢ univ)) ∈ E ↔
                  removePointOn (r : ℝ) A p.1 ν ∈ E := by
                have hE_ind : Measurable[productLeftHistory Y (r : ℝ)]
                    (E.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hE
                have h_eq_ind : E.indicator (fun _ ↦ (1 : ℝ))
                    (removePointOn (r : ℝ) A p.1 (ν.restrict (Iio (r : ℝ) ×ˢ univ))) =
                    E.indicator (fun _ ↦ (1 : ℝ)) (removePointOn (r : ℝ) A p.1 ν) := by
                  rw [← removePointOn_restrict_Iio hA p.1 ν]
                  exact eq_of_measurable_productLeftHistory hE_ind fun s hs ↦ by
                    have hsub_s : Iic s ×ˢ (univ : Set Y) ⊆ Iio (r : ℝ) ×ˢ univ :=
                      Set.prod_mono (Iic_subset_Iio.mpr hs) Subset.rfl
                    exact Measure.restrict_restrict_of_subset hsub_s
                constructor <;> intro hmem
                · by_contra hnot
                  rw [indicator_of_mem hmem, indicator_of_notMem hnot] at h_eq_ind
                  exact one_ne_zero h_eq_ind
                · by_contra hnot
                  rw [indicator_of_notMem hnot, indicator_of_mem hmem] at h_eq_ind
                  exact zero_ne_one h_eq_ind
              by_cases hcond :
                  ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E
              · have hcond' :
                    (ν.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                    removePointOn (r : ℝ) A p.1 (ν.restrict (Iio (r : ℝ) ×ˢ univ)) ∈ E := by
                  rwa [hIoo_p, hE_rm_iff]
                rw [indicator_of_mem hcond', indicator_of_mem hcond]
                rfl
              · have hcond' : ¬ (
                    (ν.restrict (Iio (r : ℝ) ×ˢ univ)) (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                    removePointOn (r : ℝ) A p.1 (ν.restrict (Iio (r : ℝ) ×ˢ univ)) ∈ E) := by
                  rwa [hIoo_p, hE_rm_iff]
                rw [indicator_of_notMem hcond', indicator_of_notMem hcond]
            dsimp only [N_UE', Function.comp_apply]
            have hind_eq_fin : ({ν : Measure (ℝ × Y) | ν U₁' < ∞}.indicator
                  (fun ν ↦ ∫⁻ p in U₁', {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                    removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1 (p, ν) ∂ν)
                  (ν.restrict (Iio (r : ℝ) ×ˢ univ))) =
                ({ν : Measure (ℝ × Y) | ν U₁' < ∞}.indicator
                  (fun ν ↦ ∫⁻ p in U₁', {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                    removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1 (p, ν) ∂ν) ν) := by
              by_cases hlt : ν U₁' < ∞
              · have hlt' : (ν.restrict (Iio (r : ℝ) ×ˢ univ)) U₁' < ∞ := by rwa [hfin_eq]
                rw [indicator_of_mem hlt', indicator_of_mem hlt, hint_eq]
              · have hlt' : ¬ (ν.restrict (Iio (r : ℝ) ×ˢ univ)) U₁' < ∞ := by rwa [hfin_eq]
                rw [indicator_of_notMem hlt', indicator_of_notMem hlt]
            rw [hind_eq_fin]
          rw [hcomp_eq]
          exact hNUE_m'.comp (comap_measurable _)
        have hNUE_hq : Measurable[productLeftHistory Y q.1] N_UE' :=
          hNUE_hr.mono (productLeftHistory_mono hrq) le_rfl
        have hNUE_bdd (ν : Measure (ℝ × Y)) : |N_UE' ν| ≤ (M : ℝ) + 1 := by
          rw [abs_le]
          have h0 : (0 : ℝ) ≤ N_UE' ν := le_min (by positivity) ENNReal.toReal_nonneg
          exact ⟨(by linarith [Nat.cast_nonneg (α := ℝ) M] : -((M : ℝ) + 1) ≤ 0).trans h0,
            min_le_left _ _⟩
        have hNUE_prod_int : Integrable (fun ν ↦ N_UE' ν * addOneDiff F q ν) P₀ := by
          refine (hDq_int.norm.const_mul ((M : ℝ) + 1)).mono'
            ((hNUE_m'.mul hDq_m).aestronglyMeasurable) (ae_of_all _ fun ν ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hNUE_bdd ν) (abs_nonneg (addOneDiff F q ν))
        have h_inner_UE_ae :
            (fun ν ↦ ∫ p, g_UE (p, ν) ∂ν) =ᵐ[P₀] fun ν ↦ N_UE' ν * addOneDiff F q ν := by
          filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with
            ν ⟨hsimp, hint, hfin⟩
          have hνU₁' : ν U₁' < ∞ :=
            (measure_mono (inter_subset_right.trans hBpre_sub)).trans_lt hfin
          let c_early : ℝ≥0∞ := ∫⁻ p in U₁',
            {w : (ℝ × Y) × Measure (ℝ × Y) |
              w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
              removePointOn (r : ℝ) A w.1.1 w.2 ∈ E}.indicator 1 (p, ν) ∂ν
          have hc_le : c_early ≤ (M : ℝ≥0∞) + 1 := by
            calc c_early ≤ ∫⁻ p in U₁',
                  {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν :=
                  lintegral_mono fun p ↦ by
                    by_cases h1 : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;>
                      by_cases h2 : removePointOn (r : ℝ) A p.1 ν ∈ E <;> simp [h1, h2]
              _ ≤ ∫⁻ p in B,
                  {w : (ℝ × Y) × Measure (ℝ × Y) |
                    w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν :=
                  lintegral_mono_set (inter_subset_right.trans hBpre_sub)
              _ ≤ (M : ℝ≥0∞) + 1 := lintegral_early_atoms_le hS hA M hsimp hint hfin
          have hc_ne_top : c_early ≠ ∞ :=
            (hc_le.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top M,
              ENNReal.one_lt_top⟩)).ne
          have hNUE_eq : N_UE' ν = c_early.toReal := by
            dsimp only [N_UE']
            rw [indicator_of_mem hνU₁']
            refine min_eq_right ?_
            have h_cast : (M : ℝ) + 1 = ((M : ℝ≥0∞) + 1).toReal := by
              rw [ENNReal.toReal_add (ENNReal.natCast_ne_top M) ENNReal.one_ne_top,
                ENNReal.toReal_natCast, ENNReal.toReal_one]
            rw [h_cast]
            exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top M,
              ENNReal.one_lt_top⟩).ne hc_le
          have hm_early_fn : Measurable fun p : ℝ × Y ↦
              U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                  (1 : ℝ) else 0) := by
            have hm1 : Measurable fun p : ℝ × Y ↦ U₁'.indicator (fun _ ↦ (1 : ℝ)) p :=
              measurable_const.indicator hU₁'
            have hm_set : MeasurableSet {p : ℝ × Y |
                ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E} :=
              ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).preimage
                (measurable_id.prodMk measurable_const)).inter
                (hm_rm_E.preimage (measurable_id.prodMk measurable_const))
            have hm2 : Measurable fun p : ℝ × Y ↦
                if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                  (1 : ℝ) else 0 :=
              Measurable.ite hm_set measurable_const measurable_const
            exact hm1.mul hm2
          have h_c_eq_lint : (∫⁻ p, ENNReal.ofReal
                (U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                  (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                    (1 : ℝ) else 0)) ∂ν) = c_early := by
            dsimp only [c_early]
            rw [← lintegral_indicator hU₁']
            refine lintegral_congr fun p ↦ ?_
            by_cases hpU' : p ∈ U₁'
            · rw [indicator_of_mem hpU', indicator_of_mem hpU']
              by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                  removePointOn (r : ℝ) A p.1 ν ∈ E <;> simp [hM]
            · simp [hpU']
          have h_int_early : Integrable (fun p : ℝ × Y ↦
              U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                  (1 : ℝ) else 0)) ν := by
            refine ⟨hm_early_fn.aestronglyMeasurable, ?_⟩
            simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs]
            have h_abs_eq : (∫⁻ p, ENNReal.ofReal |U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                  (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                    (1 : ℝ) else 0)| ∂ν) = c_early := by
              calc (∫⁻ p, ENNReal.ofReal |U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                    (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                      (1 : ℝ) else 0)| ∂ν)
                  = ∫⁻ p, ENNReal.ofReal (U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                      (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                        (1 : ℝ) else 0)) ∂ν := by
                    refine lintegral_congr fun p ↦ ?_
                    rw [abs_of_nonneg (mul_nonneg (by by_cases hpU' : p ∈ U₁' <;> simp [hpU'])
                      (by split_ifs <;> norm_num))]
                _ = c_early := h_c_eq_lint
            rw [h_abs_eq]
            exact hc_ne_top.lt_top
          have h_real_early : (∫ p, U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                  (1 : ℝ) else 0) ∂ν) = c_early.toReal := by
            rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun p ↦ by
              by_cases hpU' : p ∈ U₁' <;>
                by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                  removePointOn (r : ℝ) A p.1 ν ∈ E <;>
                simp [hpU', hM]) ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hc_ne_top,
              ofReal_integral_eq_lintegral_ofReal h_int_early (ae_of_all _ fun p ↦ by
                by_cases hpU' : p ∈ U₁' <;>
                  by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧
                    removePointOn (r : ℝ) A p.1 ν ∈ E <;>
                  simp [hpU', hM]),
              h_c_eq_lint]
          have h_g_eq_mul (p : ℝ × Y) : g_UE (p, ν) =
              (U₁'.indicator (fun _ ↦ (1 : ℝ)) p *
                (if ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E then
                  (1 : ℝ) else 0)) *
                addOneDiff F q ν := by
            by_cases hpU' : p ∈ U₁' <;>
              by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn (r : ℝ) A p.1 ν ∈ E <;>
              simp [g_UE, hpU', hM]
          simp_rw [h_g_eq_mul, integral_mul_const, h_real_early, hNUE_eq]
        rw [integral_congr_ae h_inner_UE_ae]
        have h_ce_mul := condExp_mul_of_stronglyMeasurable_left
          hNUE_hq.stronglyMeasurable hNUE_prod_int hDq_int
        have h_int_ce : ∫ ν, N_UE' ν * addOneDiff F q ν ∂P₀ =
            ∫ ν, P₀[fun x ↦ N_UE' x * addOneDiff F q x | productLeftHistory Y q.1] ν ∂P₀ :=
          (integral_condExp (productLeftHistory_le q.1)).symm
        rw [h_int_ce]
        refine integral_eq_zero_of_ae (h_ce_mul.trans (hDq_ce.mono fun ν hν ↦ by simp [hν]))
      · simp [hqU]
    have h_sh_slice := condSliceZero_productLeftHistory Λ₁ Λ₂ (r : ℝ) hf_sh_m hf_sh_int h_rect_sh
    have h_un_slice := condSliceZero_productLeftHistory Λ₁ Λ₂ (r : ℝ) hf_un_m hf_un_int h_rect_un
    filter_upwards [ae_restrict_mem hBpre, h_sh_slice, h_un_slice] with p hp_pre hp_sh hp_un
    filter_upwards [ae_restrict_mem hBpost, hp_sh, hp_un] with q _ ⟨hq_sh_int, hq_sh_ce⟩
      ⟨hq_un_int, hq_un_ce⟩
    have h_eq_sh : (fun μ ↦ f_sh ((p, q), μ)) =
        fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
          addOneDiff F q (μ + Measure.dirac p) else 0 := by
      ext μ; simp [f_sh, h_early_eq p q hp_pre.2.1 μ]
    have h_eq_un : (fun μ ↦ f_un ((p, q), μ)) =
        fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then addOneDiff F q μ else 0 := by
      ext μ; simp [f_un, h_early_eq p q hp_pre.2.1 μ]
    rw [h_eq_sh] at hq_sh_int hq_sh_ce
    rw [h_eq_un] at hq_un_int hq_un_ce
    exact ⟨hq_sh_int, hq_sh_ce, hq_un_int, hq_un_ce⟩
  have h_all_rN : ∀ᵐ p ∂(Λ.restrict B),
      ∀ (r : ℚ) (N : ℕ), p.1 < (r : ℝ) →
        ∀ᵐ q ∂(Λ.restrict (B ∩ (Ici (r : ℝ) ×ˢ univ) ∩
            {q : ℝ × Y | ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞)})),
          Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q (μ + Measure.dirac p) else 0) P₀ ∧
          P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
              addOneDiff F q (μ + Measure.dirac p) else 0 |
              productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 ∧
          Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q μ else 0) P₀ ∧
          P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
              addOneDiff F q μ else 0 |
              productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro N
    have h_res_eq : (Λ.restrict (B ∩ (Iio (r : ℝ) ×ˢ univ))) =
        (Λ.restrict B).restrict (Iio (r : ℝ) ×ˢ univ) := by
      rw [Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ), inter_comm B _]
    have hs := h_slice r N
    rw [h_res_eq, ae_restrict_iff' (measurableSet_Iio.prod MeasurableSet.univ)] at hs
    exact hs.mono fun p hp hpr ↦ hp ⟨hpr, mem_univ _⟩
  filter_upwards [ae_restrict_mem hB, hp_shift_int, hp_unshift_int, h_all_rN] with
    p hpB hp_sh hp_un hp_rN
  refine ⟨hp_sh, hp_un, ?_⟩
  have hDF_sub : ∀ᵐ q ∂(Λ.restrict (Ioc p.1 S ×ˢ A)),
      Integrable (addOneDiff F q) P₀ := by
    have hsub : Ioc p.1 S ×ˢ A ⊆ B := Set.prod_mono (Ioc_subset_Ioc_left hpB.1.1.le) Subset.rfl
    exact (ae_restrict_of_ae_restrict_of_subset hsub hDF).mono fun q hq ↦ hq.1
  have h_N_cov : ∀ᵐ q ∂(Λ.restrict (Ioc p.1 S ×ˢ A)),
      ∃ N : ℕ, ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞) := by
    filter_upwards [hDF_sub] with q hDq_int
    have hlt : ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ < ∞ := by
      have h2 := hDq_int.2
      simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] at h2
      exact h2
    obtain ⟨N, hN⟩ := exists_nat_gt (∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀).toReal
    refine ⟨N, ?_⟩
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal hN.le |>.trans (by rw [ENNReal.ofReal_natCast])
  have h_q_all_r : ∀ᵐ q ∂(Λ.restrict (Ioc p.1 S ×ˢ A)),
      ∀ (r : ℚ), p.1 < (r : ℝ) → (r : ℝ) ≤ q.1 →
        Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
          addOneDiff F q (μ + Measure.dirac p) else 0) P₀ ∧
        P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q (μ + Measure.dirac p) else 0 |
            productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 ∧
        Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
          addOneDiff F q μ else 0) P₀ ∧
        P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
            addOneDiff F q μ else 0 |
            productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 := by
    rw [ae_all_iff]; intro r
    by_cases hpr : p.1 < (r : ℝ)
    · have h_all_N : ∀ᵐ q ∂(Λ.restrict (Ioc p.1 S ×ˢ A)),
          ∀ N : ℕ, (r : ℝ) ≤ q.1 →
            ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞) →
              Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
                addOneDiff F q (μ + Measure.dirac p) else 0) P₀ ∧
              P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
                  addOneDiff F q (μ + Measure.dirac p) else 0 |
                  productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 ∧
              Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
                addOneDiff F q μ else 0) P₀ ∧
              P₀[fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
                  addOneDiff F q μ else 0 |
                  productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0 := by
        rw [ae_all_iff]; intro N
        let E_rN : Set (ℝ × Y) := B ∩ (Ici (r : ℝ) ×ˢ univ) ∩
          {q : ℝ × Y | ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ ≤ (N : ℝ≥0∞)}
        have hm_D : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦ addOneDiff F w.1 w.2 := by
          simp_rw [addOneDiff_apply]
          exact (hFm.comp (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))).sub
            (hFm.comp measurable_snd)
        have hD_norm_m : Measurable fun q : ℝ × Y ↦
            ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P₀ :=
          hm_D.norm.ennreal_ofReal.lintegral_prod_right'
        have hE_rN : MeasurableSet E_rN :=
          (hB.inter (measurableSet_Ici.prod MeasurableSet.univ)).inter
            (measurableSet_le hD_norm_m measurable_const)
        have h_sub_ErN : E_rN ⊆ Ioc p.1 S ×ˢ A := by
          rintro ⟨t, y⟩ ⟨⟨⟨⟨_, htS⟩, hy⟩, hrt, _⟩, _⟩
          exact ⟨⟨hpr.trans_le hrt, htS⟩, hy⟩
        have hres_ErN : (Λ.restrict (Ioc p.1 S ×ˢ A)).restrict E_rN = Λ.restrict E_rN :=
          Measure.restrict_restrict_of_subset h_sub_ErN
        have hq_rN := hp_rN r N hpr
        rw [← hres_ErN, ae_restrict_iff' hE_rN] at hq_rN
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA), hq_rN] with q hq hq_res hrq hqN
        refine hq_res ⟨⟨⟨⟨hpB.1.1.trans hq.1.1, hq.1.2⟩, hq.2⟩, ⟨hrq, mem_univ _⟩⟩, hqN⟩
      filter_upwards [h_N_cov, h_all_N] with q ⟨N, hN⟩ hq_N _ hrq
      exact hq_N N hrq hN
    · exact ae_of_all _ fun q h_bad ↦ (hpr h_bad).elim
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA), h_q_all_r] with q hq hqr
  obtain ⟨r₀, hpr₀, hr₀q⟩ := exists_rat_btwn hq.1.1
  have h0 := hqr r₀ hpr₀ hr₀q.le
  have hIoo_q (μ : Measure (ℝ × Y)) :
      (μ + Measure.dirac q) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
    have hnot : q ∉ Ioo 0 p.1 ×ˢ A := fun h ↦ hq.1.1.not_gt h.1.2
    rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
      indicator_of_notMem hnot, add_zero]
  have h_sh_eq : addOneDiff (fun μ ↦
        if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0) q =
      fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
        addOneDiff F q (μ + Measure.dirac p) else 0 := by
    ext μ
    rw [addOneDiff_apply, hIoo_q, add_right_comm μ (Measure.dirac q) (Measure.dirac p)]
    split_ifs <;> simp [addOneDiff_apply]
  have h_un_eq : addOneDiff (fun μ ↦
        if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) q =
      fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then addOneDiff F q μ else 0 := by
    ext μ
    rw [addOneDiff_apply, hIoo_q]
    split_ifs <;> simp [addOneDiff_apply]
  rw [h_sh_eq, h_un_eq]
  let liftToLeft {f : Measure (ℝ × Y) → ℝ}
      (hf_r : ∀ r : ℚ, p.1 < (r : ℝ) → (r : ℝ) ≤ q.1 →
        P₀[f | productLeftHistory Y (r : ℝ)] =ᵐ[P₀] 0) :
      P₀[f | productLeftHistory Y q.1] =ᵐ[P₀] 0 := by
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
      { seq := fun n ↦ productHistoryFiltration Y (q.1 - 1 / ((n : ℝ) + 1))
        mono' := fun a b hab ↦ (productHistoryFiltration Y).mono
          (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) q.1)
        le' := fun n ↦ (productHistoryFiltration Y).le _ }
    have hℱ_sup : ⨆ n : ℕ, ℱ n = productLeftHistory Y q.1 := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n ↦ ?_
        exact productHistoryFiltration_le_productLeftHistory (sub_lt_self q.1 (by positivity))
      · rw [productLeftHistory_def]
        refine iSup₂_le fun u (hu : u < q.1) ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q.1 - u))
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : 1 / ((n : ℝ) + 1) < q.1 - u := by
          rw [div_lt_iff₀ hpos]
          have h2 : 1 < (n : ℝ) * (q.1 - u) := (div_lt_iff₀ (sub_pos.mpr hu)).mp hn
          nlinarith
        exact le_iSup_of_le n ((productHistoryFiltration Y).mono (by linarith))
    have htend := MeasureTheory.tendsto_ae_condExp (μ := P₀) (ℱ := ℱ) f
    rw [hℱ_sup] at htend
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (q.1 - p.1))
    have h_p_lt_N0 : p.1 < q.1 - 1 / ((N₀ : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (N₀ : ℝ) + 1 := by positivity
      have h1 : 1 / ((N₀ : ℝ) + 1) < q.1 - p.1 := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 < (N₀ : ℝ) * (q.1 - p.1) := (div_lt_iff₀ (sub_pos.mpr hq.1.1)).mp hN₀
        nlinarith
      linarith
    have h_ev0 (n : ℕ) (hn : N₀ ≤ n) : P₀[f | ℱ n] =ᵐ[P₀] 0 := by
      have h_le_n : q.1 - 1 / ((N₀ : ℝ) + 1) ≤ q.1 - 1 / ((n : ℝ) + 1) :=
        sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) q.1
      have hpn : p.1 < q.1 - 1 / ((n : ℝ) + 1) := h_p_lt_N0.trans_le h_le_n
      have hsub_q : q.1 - 1 / ((n : ℝ) + 1) < q.1 :=
        sub_lt_self q.1 (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
      obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn (max_lt (hpn.trans hsub_q) hsub_q)
      have hpr' : p.1 < (r' : ℝ) := (le_max_left _ _).trans_lt hr'1
      have hr'q : (r' : ℝ) ≤ q.1 := hr'2.le
      have hℱn_le : ℱ n ≤ productLeftHistory Y (r' : ℝ) := by
        have hlt : q.1 - 1 / ((n : ℝ) + 1) < (r' : ℝ) := (le_max_right _ _).trans_lt hr'1
        exact productHistoryFiltration_le_productLeftHistory hlt
      have htower : P₀[P₀[f | productLeftHistory Y (r' : ℝ)] | ℱ n] =ᵐ[P₀] P₀[f | ℱ n] :=
        condExp_condExp_of_le hℱn_le (productLeftHistory_le (r' : ℝ))
      have hce0 : P₀[P₀[f | productLeftHistory Y (r' : ℝ)] | ℱ n] =ᵐ[P₀] 0 :=
        (condExp_congr_ae (hf_r r' hpr' hr'q)).trans condExp_zero.eventuallyEq
      exact htower.symm.trans hce0
    have h_all_ev : ∀ᵐ μ ∂P₀, ∀ n ≥ N₀, P₀[f | ℱ n] μ = 0 := by
      rw [ae_all_iff]; intro n
      by_cases hn : N₀ ≤ n
      · exact (h_ev0 n hn).mono fun μ hμ _ ↦ hμ
      · exact ae_of_all _ fun _ h ↦ (hn h).elim
    filter_upwards [htend, h_all_ev] with μ hμ_tend hμ_0
    have hconst : Tendsto (fun n ↦ P₀[f | ℱ n] μ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hμ_0 n hn).symm⟩)
    exact tendsto_nhds_unique hμ_tend hconst
  refine ⟨h0.1, liftToLeft fun r hpr hrq ↦ (hqr r hpr hrq).2.1,
    h0.2.2.1, liftToLeft fun r hpr hrq ↦ (hqr r hpr hrq).2.2.2⟩

lemma ae_eq_zero_of_supported_finite_mark {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ)
    (hF_int : Integrable F (μ_t.prod μ_y).poissonLaw)
    (hF_mean0 : ∫ μ, F μ ∂(μ_t.prod μ_y).poissonLaw = 0)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    F =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 := by
  classical
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hΛB : Λ B < ∞ := by
    dsimp only [Λ, B]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hμ_t hμ_yA
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hF0 : F 0 = 0 := by
    have hce0 := condExp_restrict_eq_of_supported (r := 0) ⟨le_rfl, hS⟩ hμ_t hA hμ_yA
      hFm hF_supp hF_int hDF
    have hconst : P₀[F | productHistoryFiltration Y 0] =ᵐ[P₀] fun _ ↦ F 0 :=
      hce0.trans (ae_of_all _ fun μ ↦ by simp)
    have hint_eq : ∫ μ, P₀[F | productHistoryFiltration Y 0] μ ∂P₀ = F 0 := by
      rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
    rw [← hint_eq, integral_condExp ((productHistoryFiltration Y).le 0), hF_mean0]
  have h_M (M : ℕ) : ∀ᵐ p ∂(Λ.restrict B),
      ∀ᵐ μ ∂P₀, μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
        F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
          F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := by
    filter_upwards [ae_restrict_mem hB, hDF,
      condExp_shifted_capped_ae_eq_zero hS hμ_t hA hμ_yA hFm hF_int hDF M] with
      p hpB ⟨hDp_int, hDp_ce⟩ ⟨hp_sh_int, hp_un_int, hq_future⟩
    have hp_Icc : p.1 ∈ Icc 0 S := ⟨hpB.1.1.le, hpB.1.2⟩
    let F_sh : Measure (ℝ × Y) → ℝ := fun μ ↦
      if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0
    let F_un : Measure (ℝ × Y) → ℝ := fun μ ↦
      if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0
    have hm_cap : MeasurableSet {μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)} :=
      measurableSet_le (Measure.measurable_coe (measurableSet_Ioo.prod hA)) measurable_const
    have hF_sh_m : Measurable F_sh :=
      Measurable.ite hm_cap (hFm.comp (measurable_id.add measurable_const)) measurable_const
    have hF_un_m : Measurable F_un :=
      Measurable.ite hm_cap hFm measurable_const
    have hF_sh_int : Integrable F_sh P₀ := hp_sh_int
    have hF_un_int : Integrable F_un P₀ := hp_un_int
    have hsub_Ioo : Ioo 0 p.1 ×ˢ A ⊆ B :=
      Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hpB.1.2⟩) Subset.rfl
    have hF_sh_supp (μ : Measure (ℝ × Y)) : F_sh (μ.restrict B) = F_sh μ := by
      dsimp only [F_sh]
      have hres_Ioo : (μ.restrict B) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
        rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub_Ioo]
      have hdir_B : (Measure.dirac p).restrict B = Measure.dirac p := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter hB),
          Measure.dirac_apply' _ hs]
        by_cases hps : p ∈ s
        · have h_in : p ∈ s ∩ B := ⟨hps, hpB⟩
          rw [indicator_of_mem h_in, indicator_of_mem hps]
        · have h_not : p ∉ s ∩ B := fun h ↦ hps h.1
          rw [indicator_of_notMem h_not, indicator_of_notMem hps]
      have hF_eq : F (μ.restrict B + Measure.dirac p) = F (μ + Measure.dirac p) := by
        calc F (μ.restrict B + Measure.dirac p)
            = F (μ.restrict B + (Measure.dirac p).restrict B) := by rw [hdir_B]
          _ = F ((μ + Measure.dirac p).restrict B) := by rw [Measure.restrict_add]
          _ = F (μ + Measure.dirac p) := hF_supp (μ + Measure.dirac p)
      rw [hres_Ioo, hF_eq]
    have hF_un_supp (μ : Measure (ℝ × Y)) : F_un (μ.restrict B) = F_un μ := by
      dsimp only [F_un]
      have hres_Ioo : (μ.restrict B) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
        rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub_Ioo]
      rw [hres_Ioo, hF_supp μ]
    have hce_sh : P₀[F_sh | productHistoryFiltration Y p.1] =ᵐ[P₀]
        fun μ ↦ F_sh (μ.restrict (Ioc 0 p.1 ×ˢ A)) :=
      condExp_restrict_eq_of_supported hp_Icc hμ_t hA hμ_yA hF_sh_m hF_sh_supp
        hF_sh_int (hq_future.mono fun q hq ↦ ⟨hq.1, hq.2.1⟩)
    have hce_un : P₀[F_un | productHistoryFiltration Y p.1] =ᵐ[P₀]
        fun μ ↦ F_un (μ.restrict (Ioc 0 p.1 ×ˢ A)) :=
      condExp_restrict_eq_of_supported hp_Icc hμ_t hA hμ_yA hF_un_m hF_un_supp
        hF_un_int (hq_future.mono fun q hq ↦ ⟨hq.2.2.1, hq.2.2.2⟩)
    have h_sub_Ioc : Ioo 0 p.1 ×ˢ A ⊆ Ioc 0 p.1 ×ˢ A :=
      Set.prod_mono Ioo_subset_Ioc_self Subset.rfl
    have hce_diff : P₀[fun μ ↦ F_sh μ - F_un μ | productHistoryFiltration Y p.1] =ᵐ[P₀]
        fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
          F (μ.restrict (Ioc 0 p.1 ×ˢ A) + Measure.dirac p) -
            F (μ.restrict (Ioc 0 p.1 ×ˢ A)) else 0 := by
      filter_upwards [condExp_sub hF_sh_int hF_un_int (productHistoryFiltration Y p.1),
        hce_sh, hce_un] with μ hsub h1 h2
      change P₀[F_sh - F_un | productHistoryFiltration Y p.1] μ = _
      rw [hsub, Pi.sub_apply, h1, h2]
      dsimp only [F_sh, F_un]
      have hres_Ioo : (μ.restrict (Ioc 0 p.1 ×ˢ A)) (Ioo 0 p.1 ×ˢ A) = μ (Ioo 0 p.1 ×ˢ A) := by
        rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr h_sub_Ioc]
      rw [hres_Ioo]
      split_ifs <;> ring
    have h_null_pt : ∀ᵐ μ ∂P₀, μ ({p.1} ×ˢ A) = 0 := by
      have hm_pt : MeasurableSet ({p.1} ×ˢ A) := (measurableSet_singleton p.1).prod hA
      have hv := hp.voidProb_eq hm_pt
      have hΛ0 : Λ ({p.1} ×ˢ A) = 0 := by
        rw [Measure.prod_prod, measure_singleton, zero_mul]
      rw [Measure.voidProb_def, hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (measurableSet_eq_fun (Measure.measurable_coe hm_pt)
        measurable_const)).mpr hv
    let rhs_Ioo : Measure (ℝ × Y) → ℝ := fun μ ↦
      if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
        F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) -
          F (μ.restrict (Ioo 0 p.1 ×ˢ A)) else 0
    have hrhs_ae : (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
          F (μ.restrict (Ioc 0 p.1 ×ˢ A) + Measure.dirac p) -
            F (μ.restrict (Ioc 0 p.1 ×ˢ A)) else 0) =ᵐ[P₀] rhs_Ioo := by
      filter_upwards [h_null_pt] with μ hμ_pt
      have hun : Ioc 0 p.1 ×ˢ A = Ioo 0 p.1 ×ˢ A ∪ {p.1} ×ˢ A := by
        rw [← union_prod, Ioo_union_right hpB.1.1]
      have hres_pt0 : μ.restrict ({p.1} ×ˢ A) = 0 := Measure.restrict_eq_zero.mpr hμ_pt
      have hres_eq : μ.restrict (Ioc 0 p.1 ×ˢ A) = μ.restrict (Ioo 0 p.1 ×ˢ A) := by
        ext s hs
        have hle1 : μ.restrict (Ioo 0 p.1 ×ˢ A) s ≤ μ.restrict (Ioc 0 p.1 ×ˢ A) s :=
          Measure.restrict_mono h_sub_Ioc le_rfl s
        have hle2 : μ.restrict (Ioc 0 p.1 ×ˢ A) s ≤ μ.restrict (Ioo 0 p.1 ×ˢ A) s := by
          rw [hun]
          calc μ.restrict (Ioo 0 p.1 ×ˢ A ∪ {p.1} ×ˢ A) s
              ≤ (μ.restrict (Ioo 0 p.1 ×ˢ A) + μ.restrict ({p.1} ×ˢ A)) s :=
                Measure.restrict_union_le _ _ s
            _ = μ.restrict (Ioo 0 p.1 ×ˢ A) s := by rw [hres_pt0, add_zero]
        exact le_antisymm hle2 hle1
      dsimp only [rhs_Ioo]
      rw [hres_eq]
    have hm_res_p : Measurable[productLeftHistory Y p.1]
        (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioo 0 p.1 ×ˢ A)) := by
      rw [productLeftHistory_eq_comap_restrict_Iio p.1]
      have hcomp : (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioo 0 p.1 ×ˢ A)) =
          (fun ν : Measure (ℝ × Y) ↦ ν.restrict (Ioo 0 p.1 ×ˢ A)) ∘
            fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio p.1 ×ˢ univ) := by
        funext μ; simp only [Function.comp_apply]
        have hsub_Iio : Ioo (0 : ℝ) p.1 ×ˢ A ⊆ Iio p.1 ×ˢ (univ : Set Y) :=
          fun ⟨_, _⟩ ⟨⟨_, ht⟩, _⟩ ↦ ⟨ht, mem_univ _⟩
        exact (Measure.restrict_restrict_of_subset hsub_Iio).symm
      rw [hcomp]
      exact (Measure.measurable_restrict (measurableSet_Ioo.prod hA)).comp (comap_measurable _)
    have hm_cap_p : MeasurableSet[productLeftHistory Y p.1]
        {μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)} := by
      have heq : {μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)} =
          (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioo 0 p.1 ×ˢ A)) ⁻¹'
            {ν : Measure (ℝ × Y) | ν univ ≤ (M : ℝ≥0∞)} := by
        ext μ; simp
      rw [heq]
      exact (measurableSet_le (Measure.measurable_coe MeasurableSet.univ)
        measurable_const).preimage hm_res_p
    have hrhs_hm : Measurable[productLeftHistory Y p.1] rhs_Ioo :=
      Measurable.ite hm_cap_p
        ((hFm.comp (hm_res_p.add measurable_const)).sub (hFm.comp hm_res_p))
        measurable_const
    have hrhs_int : Integrable rhs_Ioo P₀ :=
      integrable_condExp.congr (hce_diff.trans hrhs_ae)
    have htower : P₀[P₀[fun μ ↦ F_sh μ - F_un μ | productHistoryFiltration Y p.1] |
        productLeftHistory Y p.1] =ᵐ[P₀]
        P₀[fun μ ↦ F_sh μ - F_un μ | productLeftHistory Y p.1] :=
      condExp_condExp_of_le (productLeftHistory_le_productHistoryFiltration p.1)
        ((productHistoryFiltration Y).le p.1)
    have hrhs_ce : P₀[P₀[fun μ ↦ F_sh μ - F_un μ | productHistoryFiltration Y p.1] |
        productLeftHistory Y p.1] =ᵐ[P₀] rhs_Ioo :=
      (condExp_congr_ae (hce_diff.trans hrhs_ae)).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (productLeftHistory_le p.1)
          hrhs_hm.stronglyMeasurable hrhs_int))
    let ind_cap : Measure (ℝ × Y) → ℝ :=
      {μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator (fun _ ↦ (1 : ℝ))
    have hind_cap_hm : Measurable[productLeftHistory Y p.1] ind_cap :=
      measurable_const.indicator hm_cap_p
    have hdiff_eq_mul : (fun μ ↦ F_sh μ - F_un μ) = fun μ ↦ ind_cap μ * addOneDiff F p μ := by
      ext μ
      dsimp only [F_sh, F_un, ind_cap, addOneDiff_apply]
      by_cases hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;> simp [hM]
    have hmul_int : Integrable (fun μ ↦ ind_cap μ * addOneDiff F p μ) P₀ := by
      rw [← hdiff_eq_mul]; exact hF_sh_int.sub hF_un_int
    have hlhs_ce0 : P₀[fun μ ↦ F_sh μ - F_un μ | productLeftHistory Y p.1] =ᵐ[P₀] 0 := by
      rw [hdiff_eq_mul]
      refine (condExp_mul_of_stronglyMeasurable_left hind_cap_hm.stronglyMeasurable
        hmul_int hDp_int).trans (hDp_ce.mono fun μ hμ ↦ ?_)
      change ind_cap μ * P₀[addOneDiff F p | productLeftHistory Y p.1] μ = 0
      change P₀[addOneDiff F p | productLeftHistory Y p.1] μ = 0 at hμ
      rw [hμ, mul_zero]
    have hrhs_zero : rhs_Ioo =ᵐ[P₀] 0 := hrhs_ce.symm.trans (htower.trans hlhs_ce0)
    filter_upwards [hrhs_zero] with μ hμ0 hM
    dsimp only [rhs_Ioo, Pi.zero_apply] at hμ0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hM)] at hμ0
    exact sub_eq_zero.mp hμ0
  have h_all_M : ∀ᵐ p ∂(Λ.restrict B), ∀ᵐ μ ∂P₀,
      F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
        F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := by
    have h1 : ∀ᵐ p ∂(Λ.restrict B), ∀ M : ℕ, ∀ᵐ μ ∂P₀,
        μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
          F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
            F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := ae_all_iff.mpr h_M
    filter_upwards [ae_restrict_mem hB, h1] with p hpB hpM
    have hpM' : ∀ᵐ μ ∂P₀, ∀ M : ℕ, μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
        F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
          F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := ae_all_iff.mpr hpM
    filter_upwards [hp.ae_lt_top hB hΛB, hpM'] with μ hμB hμM
    have hsub_p : Ioo 0 p.1 ×ˢ A ⊆ B :=
      Set.prod_mono (fun _ (hx : _ ∈ Ioo 0 p.1) ↦ ⟨hx.1, hx.2.le.trans hpB.1.2⟩) Subset.rfl
    have hlt : μ (Ioo 0 p.1 ×ˢ A) < ∞ := (measure_mono hsub_p).trans_lt hμB
    obtain ⟨M, hM⟩ := exists_nat_gt (μ (Ioo 0 p.1 ×ˢ A)).toReal
    have hle : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_le_ofReal hM.le).trans (by rw [ENNReal.ofReal_natCast])
    exact hμM M hle
  have hm_res_Ioo := measurable_restrict_Ioo_param hA
  have hm_step : MeasurableSet {q : (ℝ × Y) × Measure (ℝ × Y) |
      F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) =
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A))} :=
    measurableSet_eq_fun
      (hFm.comp (hm_res_Ioo.add (Measure.measurable_dirac.comp measurable_fst)))
      (hFm.comp hm_res_Ioo)
  have hB_fin : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.mpr hΛB.ne
  have hstep_prod : ∀ᵐ q ∂((Λ.restrict B).prod P₀),
      F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) =
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A)) :=
    (Measure.ae_prod_iff_ae_ae hm_step).mpr h_all_M
  exact eq_zero_of_mecke_step_zero hμ_t hA hμ_yA hFm hF_supp hF0 hstep_prod

end ShiftedDerivative

end TauCeti.Probability.ClarkOcone
