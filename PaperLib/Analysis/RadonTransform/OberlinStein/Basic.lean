module

public import PaperLib.Analysis.RadonTransform.RealPlanar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Oberlin–Stein Measure-Theoretic Core Estimates

This module proves the (under standard Lean axioms) Drury–Christ extended-nonnegative Lebesgue
integral inequalities
underlying the planar Oberlin–Stein $L^{3/2} \to L^3$ mapping theorems:
1. `MeasureTheory.lintegral_mul_dualRadon_eq`: Tonelli adjoint duality for nonnegative measurable
   functions on $\mathbb{R}^2$ and $\mathbb{S}^1 \times \mathbb{R}$.
2. `MeasureTheory.lintegral_cube_dualRadon_le`: dual $L^{3/2}(\mathbb{S}^1 \times \mathbb{R}) \to
   L^3(\mathbb{R}^2)$ `lintegral` estimate via trilinear Hölder, pairwise planar linear changes of
   variables, the sine-metric triangle inequality, and 1D Hardy–Littlewood–Sobolev.
3. `MeasureTheory.lintegral_cube_radon_le`: primal $L^{3/2}(\mathbb{R}^2) \to
   L^3(\mathbb{S}^1 \times \mathbb{R})$ `lintegral` estimate via monotone truncation duality.

## Main declarations

- `MeasureTheory.lintegral_mul_dualRadon_eq`
- `MeasureTheory.lintegral_cube_dualRadon_le`
- `MeasureTheory.lintegral_cube_radon_le`
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal

section PlanarOberlinSteinLintegral

private lemma lintegral_mul_mul_le_three {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B C : α → ℝ≥0∞} (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hC : AEMeasurable C μ) :
    (∫⁻ x, A x * B x * C x ∂μ) ≤
      (∫⁻ x, A x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫⁻ x, B x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
        (∫⁻ x, C x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
  have h1 : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hBC : (∫⁻ x, (B x * C x) ^ (3 / 2 : ℝ) ∂μ) ≤
      (∫⁻ x, B x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, C x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have hmul : (fun x ↦ (B x * C x) ^ (3 / 2 : ℝ)) =
        fun x ↦ B x ^ (3 / 2 : ℝ) * C x ^ (3 / 2 : ℝ) := by
      ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hmul]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2
      (hB.pow_const (3 / 2 : ℝ)) (hC.pow_const (3 / 2 : ℝ))).trans_eq ?_
    simp_rw [← ENNReal.rpow_mul]; norm_num
  calc
    (∫⁻ x, A x * B x * C x ∂μ) = ∫⁻ x, A x * (B x * C x) ∂μ :=
      lintegral_congr fun _ ↦ mul_assoc _ _ _
    _ ≤ (∫⁻ x, A x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
          (∫⁻ x, (B x * C x) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ h1 hA (hB.mul hC)
    _ ≤ (∫⁻ x, A x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
          ((∫⁻ x, B x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ x, C x ^ (3 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num]; gcongr
    _ = (∫⁻ x, A x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
          (∫⁻ x, B x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) *
          (∫⁻ x, C x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_assoc]; norm_num

private lemma lintegral_comp_two_directions {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₂ - θ₁) ≠ 0)
    {F₁ F₂ : ℝ → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        F₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ * F₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ) =
      (ENNReal.ofReal |Real.sin (θ₂ - θ₁)|)⁻¹ * (∫⁻ s : ℝ, F₁ s) * (∫⁻ s : ℝ, F₂ s) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ₁, Real.sin θ₁; Real.cos θ₂, Real.sin θ₂]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M
  have hdet : LinearMap.det T = Real.sin (θ₂ - θ₁) := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]; simp [M, Real.sin_sub]; ring
  have hT_apply : ∀ v : Fin 2 → ℝ,
      T v 0 = ⟪WithLp.toLp 2 v, (unitCircleMap θ₁).1⟫_ℝ ∧
      T v 1 = ⟪WithLp.toLp 2 v, (unitCircleMap θ₂).1⟫_ℝ := fun v ↦
    ⟨by simp [T, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply],
     by simp [T, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.inner_apply]⟩
  have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        F₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ * F₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ) =
      ∫⁻ v : Fin 2 → ℝ, F₁ (T v 0) * F₂ (T v 1) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        F₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ * F₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ)]
    exact lintegral_congr fun v ↦ by rw [(hT_apply v).1, (hT_apply v).2]
  have hF_meas : Measurable (fun w : Fin 2 → ℝ ↦ F₁ (w 0) * F₂ (w 1)) :=
    (hF₁.comp (measurable_pi_apply 0)).mul (hF₂.comp (measurable_pi_apply 1))
  have h2 : (∫⁻ v : Fin 2 → ℝ, F₁ (T v 0) * F₂ (T v 1)) =
      ∫⁻ w : Fin 2 → ℝ, F₁ (w 0) * F₂ (w 1) ∂(Measure.map T volume) :=
    (lintegral_map hF_meas T.continuous_of_finiteDimensional.measurable).symm
  have hdet_ne : LinearMap.det T ≠ 0 := by rw [hdet]; exact hsin
  have hmap_T : Measure.map T (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |Real.sin (θ₂ - θ₁)|⁻¹ • (volume : Measure (Fin 2 → ℝ)) := by
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := T) hdet_ne volume, hdet, abs_inv]
  rw [h1, h2, hmap_T, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr hsin)]
  have h3 : (∫⁻ w : Fin 2 → ℝ, F₁ (w 0) * F₂ (w 1)) = (∫⁻ s : ℝ, F₁ s) * (∫⁻ s : ℝ, F₂ s) := by
    rw [← (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.lintegral_comp_emb
      (MeasurableEquiv.finTwoArrow.symm).measurableEmbedding
      (fun w : Fin 2 → ℝ ↦ F₁ (w 0) * F₂ (w 1)), Measure.volume_eq_prod]
    simpa [MeasurableEquiv.finTwoArrow] using
      lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        hF₁.aemeasurable hF₂.aemeasurable
  rw [h3, mul_assoc]

private lemma rpow_one_third_mul_le_sum_half (a b c : ℝ≥0∞) :
    a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) ≤
      (a * b) ^ (1 / 2 : ℝ) + (b * c) ^ (1 / 2 : ℝ) + (c * a) ^ (1 / 2 : ℝ) := by
  let u := (a * b) ^ (1 / 2 : ℝ)
  let v := (b * c) ^ (1 / 2 : ℝ)
  let w := (c * a) ^ (1 / 2 : ℝ)
  have hr : ∀ z : ℝ≥0∞, z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := fun z ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have huvw : u * v * w = a * b * c := by
    simp only [u, v, w, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) *
          (c ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ))
        = (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * (b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) *
            (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) := by ring
      _ = a * b * c := by rw [hr, hr, hr]
  have hle : u * v * w ≤ (u + v + w) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ENNReal.rpow_natCast, pow_succ, pow_two]
    exact mul_le_mul' (mul_le_mul' (le_trans le_self_add le_self_add)
      (le_trans le_add_self le_self_add)) le_add_self
  calc
    a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ)
      = (u * v * w) ^ (1 / 3 : ℝ) := by
          rw [huvw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ ((u + v + w) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
    _ = u + v + w := by rw [← ENNReal.rpow_mul]; norm_num

private lemma inv_sqrt_abs_sin_le_sum_five {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (ENNReal.ofReal |Real.sin (θ - φ)|)⁻¹ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
        ∑ k ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
          ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) := by
  have hu1 : -(2 * Real.pi) < θ - φ := by linarith [hθ.1, hφ.2]
  have hu2 : θ - φ < 2 * Real.pi := by linarith [hθ.2, hφ.1]
  have hex : ∃ k ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      |(θ - (k : ℝ) * Real.pi) - φ| ≤ Real.pi / 2 := by
    by_cases h1 : θ - φ ≤ -(3 * Real.pi / 2)
    · exact ⟨-2, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · by_cases h2 : θ - φ ≤ -(Real.pi / 2)
      · exact ⟨-1, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · by_cases h3 : θ - φ ≤ Real.pi / 2
        · exact ⟨0, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · by_cases h4 : θ - φ ≤ 3 * Real.pi / 2
          · exact ⟨1, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
          · exact ⟨2, by simp, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  obtain ⟨k, hk_mem, hk_le⟩ := hex
  set v : ℝ := (θ - (k : ℝ) * Real.pi) - φ
  have hsin_eq : |Real.sin (θ - φ)| = |Real.sin v| := by
    have hshift : θ - φ = v + (k : ℤ) * Real.pi := by simp only [v]; ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hjordan : 2 / Real.pi * |v| ≤ |Real.sin (θ - φ)| := by
    rw [hsin_eq]
    have hsin_abs : Real.sin |v| = |Real.sin v| := by
      rcases le_or_gt 0 v with hv | hv
      · rw [abs_of_nonneg hv, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv
          (by linarith [abs_of_nonneg hv ▸ hk_le, Real.pi_pos]))]
      · rw [abs_of_neg hv, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hv
          (by linarith [abs_of_neg hv ▸ hk_le, Real.pi_pos]))]
    rw [← hsin_abs]; exact Real.mul_le_sin (abs_nonneg v) hk_le
  have h_enorm : ENNReal.ofReal (2 / Real.pi) * ‖v‖ₑ ≤ ENNReal.ofReal |Real.sin (θ - φ)| := by
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hjordan
  have h_inv : (ENNReal.ofReal |Real.sin (θ - φ)|)⁻¹ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ‖v‖ₑ ^ (-1 / 2 : ℝ) := by
    calc
      (ENNReal.ofReal |Real.sin (θ - φ)|)⁻¹ ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (2 / Real.pi) * ‖v‖ₑ)⁻¹ ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr h_enorm) (by norm_num)
      _ = (ENNReal.ofReal (2 / Real.pi))⁻¹ ^ (1 / 2 : ℝ) * ‖v‖ₑ⁻¹ ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
            (Or.inl ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ‖v‖ₑ ^ (-1 / 2 : ℝ) := by
          congr 1
          · rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div, Real.sqrt_eq_rpow,
              ← ENNReal.ofReal_rpow_of_pos (by positivity)]
          · rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, ENNReal.rpow_neg, ENNReal.inv_rpow]
  have hsum : ‖v‖ₑ ^ (-1 / 2 : ℝ) ≤ ∑ j ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
      ‖(θ - (j : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) :=
    Finset.single_le_sum (f := fun j : ℤ ↦ ‖(θ - (j : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ))
      (fun _ _ ↦ zero_le) hk_mem
  exact h_inv.trans (mul_le_mul_right hsum _)

private lemma ae_sin_sub_ne_zero (θ : ℝ) : ∀ᵐ φ : ℝ ∂volume, Real.sin (φ - θ) ≠ 0 := by
  have hsub : {φ : ℝ | Real.sin (φ - θ) = 0} ⊆ Set.range (fun k : ℤ ↦ θ + (k : ℝ) * Real.pi) :=
    fun φ hφ ↦ ⟨(Real.sin_eq_zero_iff.mp hφ).choose,
      by linarith [(Real.sin_eq_zero_iff.mp hφ).choose_spec]⟩
  exact ae_iff.mpr
    (by simpa using measure_mono_null hsub ((Set.countable_range _).measure_zero volume))

/-- Tonelli adjoint duality for nonnegative measurable functions on $\mathbb{R}^2$ and
$\mathbb{S}^1 \times \mathbb{R}$. -/
theorem lintegral_mul_dualRadon_eq
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F)
    {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        F x * ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) =
      ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, F (p.2 • p.1.1 + t • perpUnit2 p.1.1)) * G p ∂radonMeasure2 := by
  have hmap : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (q.2, ⟪q.1, q.2.1⟫_ℝ)) :=
    measurable_snd.prodMk (Continuous.measurable (by fun_prop))
  have hFG : Measurable
      (fun q : EuclideanSpace ℝ (Fin 2) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        F q.1 * G (q.2, ⟪q.1, q.2.1⟫_ℝ)) :=
    (hF.comp measurable_fst).mul (hG.comp hmap)
  have hstep1 : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        F x * ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) =
      ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x * G (ω, ⟪x, ω.1⟫_ℝ))
          ∂Measure.toSphere volume := by
    rw [← lintegral_lintegral_swap hFG.aemeasurable]
    exact lintegral_congr fun x ↦ (lintegral_const_mul _
      (hG.comp (measurable_id.prodMk (Continuous.measurable (by fun_prop))))).symm
  rw [hstep1, radonMeasure2_def]
  have hTF_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      (∫⁻ t : ℝ, F (p.2 • p.1.1 + t • perpUnit2 p.1.1)) * G p) :=
    ((hF.comp ((measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_fst.fst)).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp
        (measurable_subtype_coe.comp measurable_fst.fst))))).lintegral_prod_right').mul hG
  rw [lintegral_prod _ hTF_meas.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
    (planarFrameEquiv ω).measurableEmbedding (fun x ↦ F x * G (ω, ⟪x, ω.1⟫_ℝ))]
  have h_in : ∀ q : ℝ × ℝ, ⟪planarFrameEquiv ω q, ω.1⟫_ℝ = q.1 := fun q ↦ by
    change ⟪q.1 • ω.1 + q.2 • perpUnit2 ω.1, ω.1⟫_ℝ = q.1
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one,
      inner_perpUnit2_left, mul_zero, add_zero]
  simp_rw [h_in]
  have hpm : Measurable (fun q : ℝ × ℝ ↦ F (planarFrameEquiv ω q) * G (ω, q.1)) :=
    (hF.comp (planarFrameEquiv ω).measurable).mul (hG.comp (measurable_const.prodMk measurable_fst))
  rw [lintegral_prod _ hpm.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  change (∫⁻ t : ℝ, F (s • ω.1 + t • perpUnit2 ω.1) * G (ω, s)) =
    (∫⁻ t : ℝ, F (s • ω.1 + t • perpUnit2 ω.1)) * G (ω, s)
  exact lintegral_mul_const _ (hF.comp (measurable_const.add
    (measurable_id.smul_const (perpUnit2 ω.1))))

private lemma lintegral_triple_add3 (μ : Measure ℝ) [SFinite μ] {A B C : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hA : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ A q.1.1 q.1.2 q.2))
    (hB : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ B q.1.1 q.1.2 q.2)) :
    (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, A θ₁ θ₂ θ₃ + B θ₁ θ₂ θ₃ + C θ₁ θ₂ θ₃ ∂μ ∂μ ∂μ) =
      (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, A θ₁ θ₂ θ₃ ∂μ ∂μ ∂μ) +
      (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ ∂μ ∂μ) +
      (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ ∂μ ∂μ) := by
  have hs_in : ∀ θ₁ θ₂, (∫⁻ θ₃, A θ₁ θ₂ θ₃ + B θ₁ θ₂ θ₃ + C θ₁ θ₂ θ₃ ∂μ) =
      (∫⁻ θ₃, A θ₁ θ₂ θ₃ ∂μ) + (∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ) + (∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ) := fun θ₁ θ₂ ↦ by
    have mA : Measurable (fun θ₃ ↦ A θ₁ θ₂ θ₃) :=
      hA.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    have mB : Measurable (fun θ₃ ↦ B θ₁ θ₂ θ₃) :=
      hB.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    exact (lintegral_add_left (mA.add mB) (fun θ₃ ↦ C θ₁ θ₂ θ₃)).trans
      (congrArg (· + _) (lintegral_add_left mA (fun θ₃ ↦ B θ₁ θ₂ θ₃)))
  have hs_mid : ∀ θ₁,
      (∫⁻ θ₂, (∫⁻ θ₃, A θ₁ θ₂ θ₃ ∂μ) + (∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ) + (∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ) ∂μ) =
      (∫⁻ θ₂, ∫⁻ θ₃, A θ₁ θ₂ θ₃ ∂μ ∂μ) + (∫⁻ θ₂, ∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ ∂μ) +
      (∫⁻ θ₂, ∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ ∂μ) := fun θ₁ ↦ by
    have mA : Measurable (fun θ₂ ↦ ∫⁻ θ₃, A θ₁ θ₂ θ₃ ∂μ) :=
      (hA.lintegral_prod_right' (ν := μ)).comp (measurable_const.prodMk measurable_id)
    have mB : Measurable (fun θ₂ ↦ ∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ) :=
      (hB.lintegral_prod_right' (ν := μ)).comp (measurable_const.prodMk measurable_id)
    exact (lintegral_add_left (mA.add mB) (fun θ₂ ↦ ∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ)).trans
      (congrArg (· + _) (lintegral_add_left mA (fun θ₂ ↦ ∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ)))
  have mA1 := (hA.lintegral_prod_right' (ν := μ)).lintegral_prod_right' (ν := μ)
  have mB1 := (hB.lintegral_prod_right' (ν := μ)).lintegral_prod_right' (ν := μ)
  refine (lintegral_congr fun θ₁ ↦
    (lintegral_congr fun θ₂ ↦ hs_in θ₁ θ₂).trans (hs_mid θ₁)).trans ?_
  exact (lintegral_add_left (mA1.add mB1) (fun θ₁ ↦ ∫⁻ θ₂, ∫⁻ θ₃, C θ₁ θ₂ θ₃ ∂μ ∂μ)).trans
    (congrArg (· + _) (lintegral_add_left mA1 (fun θ₁ ↦ ∫⁻ θ₂, ∫⁻ θ₃, B θ₁ θ₂ θ₃ ∂μ ∂μ)))

/-- Extended-nonnegative dual planar Oberlin–Stein inequality: for all measurable
$G : \mathbb{S}^1 \times \mathbb{R} \to [0, \infty]$,
$\|R^* G\|_{L^3(\mathbb{R}^2)} \le C \|G\|_{L^{3/2}(\mathbb{S}^1 \times \mathbb{R})}$. -/
theorem lintegral_cube_dualRadon_le :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞,
      Measurable G →
      (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        (C : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
  have hpq : ((6 : ℝ≥0) : ℝ)⁻¹ = ((3 / 2 : ℝ≥0) : ℝ)⁻¹ - (1 / 2 : ℝ) / Module.finrank ℝ ℝ := by
    simp; norm_num
  obtain ⟨C_hls, h_hls⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := ℝ) (F := ℝ) (volume : Measure ℝ) (by norm_num) (by norm_num) hpq
  let K : ℝ≥0 := 5 * ⟨Real.sqrt (Real.pi / 2), Real.sqrt_nonneg _⟩ * (C_hls + 1)
  have hK_pos : 0 < K := mul_pos (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (by positivity))) (add_pos_of_nonneg_of_pos C_hls.2 zero_lt_one)
  let C : ℝ≥0 := (3 * K ^ 2) ^ (1 / 3 : ℝ)
  have hC_pos : 0 < C := NNReal.rpow_pos (mul_pos (by norm_num) (pow_pos hK_pos 2))
  refine ⟨C, hC_pos, fun G hG ↦ ?_⟩
  by_cases hGtop : (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) = ⊤
  · rw [hGtop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hC_pos.ne')]; exact le_top
  set I : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  let μI : Measure ℝ := volume.restrict I
  let g : ℝ → ℝ → ℝ≥0∞ := fun θ s ↦ G (unitCircleMap θ, s)
  have hg_meas : Measurable (Function.uncurry g) :=
    hG.comp ((continuous_unitCircleMap.measurable.comp measurable_fst).prodMk measurable_snd)
  let h : ℝ → ℝ≥0∞ := fun θ ↦ (∫⁻ s : ℝ, g θ s ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  have hh_meas : Measurable h :=
    ((hg_meas.pow_const (3 / 2 : ℝ)).lintegral_prod_right').pow_const (2 / 3 : ℝ)
  have h_norm_eq : (∫⁻ θ, h θ ^ (3 / 2 : ℝ) ∂μI) = ∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2 := by
    rw [radonMeasure2_def, lintegral_prod _ (hG.pow_const (3 / 2 : ℝ)).aemeasurable,
      lintegral_toSphere_two_eq_Ioo ((hG.pow_const (3 / 2 : ℝ)).lintegral_prod_right')]
    exact lintegral_congr fun θ ↦ by simp only [h, g, ← ENNReal.rpow_mul]; norm_num
  have h_meas_θ : ∀ x : EuclideanSpace ℝ (Fin 2),
      Measurable (fun θ : ℝ ↦ g θ ⟪x, (unitCircleMap θ).1⟫_ℝ) := fun x ↦
    hg_meas.comp (measurable_id.prodMk (Continuous.measurable
      (continuous_const.inner (continuous_subtype_val.comp continuous_unitCircleMap))))
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ → ℝ≥0∞ := fun x θ₁ θ₂ θ₃ ↦
    g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ * g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
      g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ
  have h_m4 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ × ℝ) ↦
      Q q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hm : ∀ (proj : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ × ℝ) → ℝ), Measurable proj →
        Measurable (fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ × ℝ) ↦
          g (proj q) ⟪q.1, (unitCircleMap (proj q)).1⟫_ℝ) := fun proj hproj ↦
      hg_meas.comp (hproj.prodMk ((continuous_fst.inner (continuous_subtype_val.comp
        (continuous_unitCircleMap.comp continuous_snd))).measurable.comp
        (measurable_fst.prodMk hproj)))
    exact ((hm (fun q ↦ q.2.1) measurable_snd.fst).mul
      (hm (fun q ↦ q.2.2.1) measurable_snd.snd.fst)).mul
      (hm (fun q ↦ q.2.2.2) measurable_snd.snd.snd)
  have h_cube_eq : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) =
      ∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, (∫⁻ x : EuclideanSpace ℝ (Fin 2), Q x θ₁ θ₂ θ₃) ∂μI ∂μI ∂μI := by
    have h_inner : ∀ x : EuclideanSpace ℝ (Fin 2),
        (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ) =
        ∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, Q x θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI := fun x ↦ by
      have hm_ω : Measurable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          G (ω, ⟪x, ω.1⟫_ℝ)) := hG.comp (measurable_id.prodMk (Continuous.measurable (by fun_prop)))
      rw [lintegral_toSphere_two_eq_Ioo hm_ω, show (3 : ℝ) = (3 : ℕ) by norm_num,
        ENNReal.rpow_natCast, pow_succ, pow_two]
      have hgx := h_meas_θ x
      have hm_23 : Measurable (fun θ₂ : ℝ ↦ g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
          ∫⁻ θ₃, g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ∂μI) := hgx.mul measurable_const
      calc
        (∫⁻ θ, g θ ⟪x, (unitCircleMap θ).1⟫_ℝ ∂μI) * (∫⁻ θ, g θ ⟪x, (unitCircleMap θ).1⟫_ℝ ∂μI) *
            (∫⁻ θ, g θ ⟪x, (unitCircleMap θ).1⟫_ℝ ∂μI)
          = (∫⁻ θ₁, g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ ∂μI) *
              ∫⁻ θ₂, g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
                ∫⁻ θ₃, g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ∂μI ∂μI := by
              rw [mul_assoc]; congr 1; exact (lintegral_mul_const _ hgx).symm
        _ = ∫⁻ θ₁, g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ *
              ∫⁻ θ₂, g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
                ∫⁻ θ₃, g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ∂μI ∂μI ∂μI :=
              (lintegral_mul_const _ hgx).symm
        _ = ∫⁻ θ₁, ∫⁻ θ₂, g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ *
              (g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
                ∫⁻ θ₃, g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ∂μI) ∂μI ∂μI :=
              lintegral_congr fun θ₁ ↦ (lintegral_const_mul _ hm_23).symm
        _ = ∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, Q x θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI :=
              lintegral_congr fun θ₁ ↦ lintegral_congr fun θ₂ ↦ by
                rw [← lintegral_const_mul _ hgx, ← lintegral_const_mul _ (hgx.const_mul _)]
                exact lintegral_congr fun θ₃ ↦ by simp only [Q, mul_assoc]
    simp_rw [h_inner]
    have h_m1 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ∫⁻ θ₂, ∫⁻ θ₃, Q q.1 q.2 θ₂ θ₃ ∂μI ∂μI) :=
      (h_m4.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))).lintegral_prod_right'.lintegral_prod_right'
    rw [lintegral_lintegral_swap h_m1.aemeasurable]
    refine lintegral_congr fun θ₁ ↦ ?_
    have h_m2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ∫⁻ θ₃, Q p.1 θ₁ p.2 θ₃ ∂μI) :=
      (h_m4.comp (measurable_fst.fst.prodMk
        (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)))).lintegral_prod_right'
    rw [lintegral_lintegral_swap h_m2.aemeasurable]
    exact lintegral_congr fun θ₂ ↦ lintegral_lintegral_swap (h_m4.comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))).aemeasurable
  let Ksin : ℝ → ℝ → ℝ≥0∞ := fun θ φ ↦ (ENNReal.ofReal |Real.sin (θ - φ)|)⁻¹
  have hKsin_symm : ∀ a b : ℝ, Ksin a b = Ksin b a := fun a b ↦ by
    simp only [Ksin, ← neg_sub a b, Real.sin_neg, abs_neg]
  have hKsin_meas : Measurable (Function.uncurry Ksin) :=
    (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.comp
      (continuous_fst.sub continuous_snd)).abs.measurable)).inv
  have h_pt_bound : ∀ θ₁ θ₂ θ₃ : ℝ,
      Real.sin (θ₂ - θ₁) ≠ 0 → Real.sin (θ₃ - θ₂) ≠ 0 → Real.sin (θ₁ - θ₃) ≠ 0 →
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), Q x θ₁ θ₂ θ₃) ≤
        h θ₁ * h θ₂ * h θ₃ *
          (Ksin θ₂ θ₁ ^ (1 / 3 : ℝ) * Ksin θ₃ θ₂ ^ (1 / 3 : ℝ) * Ksin θ₁ θ₃ ^ (1 / 3 : ℝ)) := by
    intro θ₁ θ₂ θ₃ hs12 hs23 hs31
    have hgm : ∀ θ : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        g θ ⟪x, (unitCircleMap θ).1⟫_ℝ) := fun θ ↦
      (hg_meas.comp (measurable_const.prodMk measurable_id)).comp
        (continuous_id.inner continuous_const).measurable
    have hr : ∀ z : ℝ≥0∞, z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := fun z ↦ by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    have hfact : ∀ x : EuclideanSpace ℝ (Fin 2), Q x θ₁ θ₂ θ₃ =
        (g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ ^ (1 / 2 : ℝ) *
          g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ ^ (1 / 2 : ℝ)) *
        (g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ ^ (1 / 2 : ℝ) *
          g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ^ (1 / 2 : ℝ)) *
        (g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ^ (1 / 2 : ℝ) *
          g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ ^ (1 / 2 : ℝ)) := fun x ↦ by
      simp only [Q]
      calc
        g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ * g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ *
            g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ
          = (g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ ^ (1 / 2 : ℝ) *
              g θ₁ ⟪x, (unitCircleMap θ₁).1⟫_ℝ ^ (1 / 2 : ℝ)) *
            (g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ ^ (1 / 2 : ℝ) *
              g θ₂ ⟪x, (unitCircleMap θ₂).1⟫_ℝ ^ (1 / 2 : ℝ)) *
            (g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ^ (1 / 2 : ℝ) *
              g θ₃ ⟪x, (unitCircleMap θ₃).1⟫_ℝ ^ (1 / 2 : ℝ)) := by rw [hr, hr, hr]
        _ = _ := by ring
    have hpair : ∀ (α β : ℝ), Real.sin (β - α) ≠ 0 →
        (∫⁻ x : EuclideanSpace ℝ (Fin 2),
          (g α ⟪x, (unitCircleMap α).1⟫_ℝ ^ (1 / 2 : ℝ) *
            g β ⟪x, (unitCircleMap β).1⟫_ℝ ^ (1 / 2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
        Ksin β α ^ (1 / 3 : ℝ) * h α ^ (1 / 2 : ℝ) * h β ^ (1 / 2 : ℝ) := fun α β hsab ↦ by
      have hpow : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (g α ⟪x, (unitCircleMap α).1⟫_ℝ ^ (1 / 2 : ℝ) *
            g β ⟪x, (unitCircleMap β).1⟫_ℝ ^ (1 / 2 : ℝ)) ^ (3 : ℝ)) =
          fun x ↦ g α ⟪x, (unitCircleMap α).1⟫_ℝ ^ (3 / 2 : ℝ) *
            g β ⟪x, (unitCircleMap β).1⟫_ℝ ^ (3 / 2 : ℝ) := by
        ext x; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
      have hm_g : ∀ γ : ℝ, Measurable (fun s : ℝ ↦ g γ s ^ (3 / 2 : ℝ)) := fun γ ↦
        (hg_meas.comp (measurable_const.prodMk measurable_id)).pow_const (3 / 2 : ℝ)
      rw [hpow, lintegral_comp_two_directions hsab (hm_g α) (hm_g β),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      simp only [Ksin, h, ← ENNReal.rpow_mul]; norm_num
    rw [lintegral_congr hfact]
    refine (lintegral_mul_mul_le_three volume
      ((hgm θ₁).pow_const (1 / 2 : ℝ) |>.mul ((hgm θ₂).pow_const (1 / 2 : ℝ))).aemeasurable
      ((hgm θ₂).pow_const (1 / 2 : ℝ) |>.mul ((hgm θ₃).pow_const (1 / 2 : ℝ))).aemeasurable
      ((hgm θ₃).pow_const (1 / 2 : ℝ) |>.mul ((hgm θ₁).pow_const (1 / 2 : ℝ))).aemeasurable
      ).trans_eq ?_
    dsimp only [Pi.mul_apply]
    rw [hpair θ₁ θ₂ hs12, hpair θ₂ θ₃ hs23, hpair θ₃ θ₁ hs31]
    calc
      Ksin θ₂ θ₁ ^ (1 / 3 : ℝ) * h θ₁ ^ (1 / 2 : ℝ) * h θ₂ ^ (1 / 2 : ℝ) *
          (Ksin θ₃ θ₂ ^ (1 / 3 : ℝ) * h θ₂ ^ (1 / 2 : ℝ) * h θ₃ ^ (1 / 2 : ℝ)) *
          (Ksin θ₁ θ₃ ^ (1 / 3 : ℝ) * h θ₃ ^ (1 / 2 : ℝ) * h θ₁ ^ (1 / 2 : ℝ))
        = (h θ₁ ^ (1 / 2 : ℝ) * h θ₁ ^ (1 / 2 : ℝ)) *
          (h θ₂ ^ (1 / 2 : ℝ) * h θ₂ ^ (1 / 2 : ℝ)) *
          (h θ₃ ^ (1 / 2 : ℝ) * h θ₃ ^ (1 / 2 : ℝ)) *
          (Ksin θ₂ θ₁ ^ (1 / 3 : ℝ) * Ksin θ₃ θ₂ ^ (1 / 3 : ℝ) * Ksin θ₁ θ₃ ^ (1 / 3 : ℝ)) := by
            ring
      _ = _ := by rw [hr, hr, hr]
  let S : ℝ → ℝ≥0∞ := fun θ ↦ ∫⁻ φ, Ksin θ φ ^ (1 / 2 : ℝ) * h φ ∂μI
  have hS_meas : Measurable S :=
    ((hKsin_meas.pow_const (1 / 2 : ℝ)).mul (hh_meas.comp measurable_snd)).lintegral_prod_right'
  have h_triple_le : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ≤
      3 * ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := by
    rw [h_cube_eq]
    let fA : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ θ₃ ↦
      h θ₁ * h θ₂ * h θ₃ * (Ksin θ₂ θ₁ * Ksin θ₃ θ₂) ^ (1 / 2 : ℝ)
    let fB : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ θ₃ ↦
      h θ₁ * h θ₂ * h θ₃ * (Ksin θ₃ θ₂ * Ksin θ₁ θ₃) ^ (1 / 2 : ℝ)
    let fC : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ₁ θ₂ θ₃ ↦
      h θ₁ * h θ₂ * h θ₃ * (Ksin θ₁ θ₃ * Ksin θ₂ θ₁) ^ (1 / 2 : ℝ)
    have h_step_ae : (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, (∫⁻ x : EuclideanSpace ℝ (Fin 2), Q x θ₁ θ₂ θ₃)
          ∂μI ∂μI ∂μI) ≤
        ∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fA θ₁ θ₂ θ₃ + fB θ₁ θ₂ θ₃ + fC θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI := by
      refine lintegral_mono fun θ₁ ↦
        lintegral_mono_ae ((ae_restrict_of_ae (ae_sin_sub_ne_zero θ₁)).mono fun θ₂ hs12 ↦ ?_)
      have hs3 : ∀ᵐ θ₃ ∂μI, Real.sin (θ₃ - θ₂) ≠ 0 ∧ Real.sin (θ₁ - θ₃) ≠ 0 :=
        (ae_restrict_of_ae (ae_sin_sub_ne_zero θ₂)).and
          ((ae_restrict_of_ae (ae_sin_sub_ne_zero θ₁)).mono fun θ₃ hne h0 ↦
            hne (by rw [← neg_sub, Real.sin_neg, neg_eq_zero]; exact h0))
      exact lintegral_mono_ae (hs3.mono fun θ₃ ⟨hs23, hs31⟩ ↦
        (h_pt_bound θ₁ θ₂ θ₃ hs12 hs23 hs31).trans
          ((mul_le_mul_right (rpow_one_third_mul_le_sum_half _ _ _) _).trans_eq (by
            simp only [fA, fB, fC, mul_add])))
    refine h_step_ae.trans_eq ?_
    have h_eval_mid : (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fA θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI) =
        ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := by
      have hm_123 : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ θ₃, fA q.1 q.2 θ₃ ∂μI) :=
        (((hh_meas.comp measurable_fst.fst).mul (hh_meas.comp measurable_fst.snd)).mul
          (hh_meas.comp measurable_snd) |>.mul
          (((hKsin_meas.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
            (hKsin_meas.comp (measurable_snd.prodMk measurable_fst.snd))).pow_const
            (1 / 2 : ℝ))).lintegral_prod_right'
      rw [lintegral_lintegral_swap hm_123.aemeasurable]
      refine lintegral_congr fun θ₂ ↦ ?_
      have hm1 : Measurable (fun θ₁ : ℝ ↦ Ksin θ₂ θ₁ ^ (1 / 2 : ℝ) * h θ₁) :=
        ((hKsin_meas.comp (measurable_const.prodMk measurable_id)).pow_const
          (1 / 2 : ℝ)).mul hh_meas
      have h_in3 : ∀ θ₁ : ℝ, (∫⁻ θ₃, fA θ₁ θ₂ θ₃ ∂μI) =
          h θ₂ * (Ksin θ₂ θ₁ ^ (1 / 2 : ℝ) * h θ₁) * S θ₂ := fun θ₁ ↦ by
        have hrew : ∀ θ₃ : ℝ, fA θ₁ θ₂ θ₃ =
            (h θ₂ * (Ksin θ₂ θ₁ ^ (1 / 2 : ℝ) * h θ₁)) * (Ksin θ₂ θ₃ ^ (1 / 2 : ℝ) * h θ₃) :=
          fun θ₃ ↦ by
            simp only [fA]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hKsin_symm θ₃ θ₂]; ring
        simp_rw [hrew]; rw [lintegral_const_mul _ hm1]
      simp_rw [h_in3]
      calc
        (∫⁻ θ₁, h θ₂ * (Ksin θ₂ θ₁ ^ (1 / 2 : ℝ) * h θ₁) * S θ₂ ∂μI)
          = (∫⁻ θ₁, h θ₂ * (Ksin θ₂ θ₁ ^ (1 / 2 : ℝ) * h θ₁) ∂μI) * S θ₂ :=
            lintegral_mul_const _ (hm1.const_mul _)
        _ = h θ₂ * S θ₂ ^ (2 : ℝ) := by
            rw [lintegral_const_mul _ hm1, ENNReal.rpow_two, sq, mul_assoc]
    have hm_core : ∀ (κ : (ℝ × ℝ) × ℝ → ℝ≥0∞), Measurable κ →
        Measurable (fun q : (ℝ × ℝ) × ℝ ↦ h q.1.1 * h q.1.2 * h q.2 * κ q) := fun κ hκ ↦
      (((hh_meas.comp measurable_fst.fst).mul (hh_meas.comp measurable_fst.snd)).mul
        (hh_meas.comp measurable_snd)).mul hκ
    have hmA := hm_core _ (((hKsin_meas.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
      (hKsin_meas.comp (measurable_snd.prodMk measurable_fst.snd))).pow_const (1 / 2 : ℝ))
    have hmB := hm_core _ (((hKsin_meas.comp (measurable_snd.prodMk measurable_fst.snd)).mul
      (hKsin_meas.comp (measurable_fst.fst.prodMk measurable_snd))).pow_const (1 / 2 : ℝ))
    have hmC := hm_core _ (((hKsin_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hKsin_meas.comp (measurable_fst.snd.prodMk measurable_fst.fst))).pow_const (1 / 2 : ℝ))
    have h_eval_B : (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fB θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI) =
        ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := by
      calc
        (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fB θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI)
          = ∫⁻ θ₁, ∫⁻ θ₃, ∫⁻ θ₂, fB θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI :=
            lintegral_congr fun θ₁ ↦ lintegral_lintegral_swap
              (hmB.comp
                ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
        _ = ∫⁻ θ₁, ∫⁻ θ₃, ∫⁻ θ₂, fA θ₁ θ₃ θ₂ ∂μI ∂μI ∂μI :=
            lintegral_congr fun θ₁ ↦ lintegral_congr fun θ₃ ↦ lintegral_congr fun θ₂ ↦ by
              simp only [fA, fB]
              rw [hKsin_symm θ₁ θ₃, hKsin_symm θ₃ θ₂, mul_comm (Ksin θ₂ θ₃)]; ring
        _ = ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := h_eval_mid
    have h_eval_C : (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fC θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI) =
        ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := by
      calc
        (∫⁻ θ₁, ∫⁻ θ₂, ∫⁻ θ₃, fC θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI)
          = ∫⁻ θ₂, ∫⁻ θ₁, ∫⁻ θ₃, fC θ₁ θ₂ θ₃ ∂μI ∂μI ∂μI :=
            lintegral_lintegral_swap hmC.lintegral_prod_right'.aemeasurable
        _ = ∫⁻ θ₂, ∫⁻ θ₁, ∫⁻ θ₃, fA θ₂ θ₁ θ₃ ∂μI ∂μI ∂μI :=
            lintegral_congr fun θ₂ ↦ lintegral_congr fun θ₁ ↦ lintegral_congr fun θ₃ ↦ by
              simp only [fA, fC]
              rw [hKsin_symm θ₁ θ₃, hKsin_symm θ₂ θ₁, mul_comm (Ksin θ₃ θ₁)]; ring
        _ = ∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI := h_eval_mid
    rw [lintegral_triple_add3 μI hmA hmB, h_eval_mid, h_eval_B, h_eval_C,
      show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
  let H : ℝ → ℝ≥0∞ := I.indicator h
  have hH_meas : Measurable H := hh_meas.indicator measurableSet_Ioo
  have hH_int : (∫⁻ θ : ℝ, H θ ^ (3 / 2 : ℝ)) = ∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2 := by
    have hpow : (fun θ : ℝ ↦ H θ ^ (3 / 2 : ℝ)) = I.indicator (fun θ ↦ h θ ^ (3 / 2 : ℝ)) := by
      ext θ; by_cases hθ : θ ∈ I <;> simp [H, hθ]
    rw [hpow, lintegral_indicator measurableSet_Ioo, ← h_norm_eq]
  have hH_fin : ∀ᵐ θ : ℝ ∂volume, H θ ≠ ⊤ :=
    (ae_lt_top (hH_meas.pow_const (3 / 2 : ℝ)) (hH_int ▸ hGtop)).mono fun θ hθ htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hθ; exact lt_irrefl ⊤ hθ
  let h_real : ℝ → ℝ := fun θ ↦ (H θ).toReal
  have hh_real_enorm : ∀ᵐ θ : ℝ ∂volume, ‖h_real θ‖ₑ = H θ := hH_fin.mono fun θ hθ ↦ by
    simp [h_real, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hθ]
  have h_riesz_eq : ∀ θ : ℝ,
      TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) H θ =
        TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real θ := fun θ ↦ by
    simp only [TauCeti.rieszPotential_def, eNorm_eq_self]
    exact lintegral_congr_ae (hh_real_enorm.mono fun φ hφ ↦ by dsimp only; rw [hφ])
  let ks : Finset ℤ := {-2, -1, 0, 1, 2}
  let Tsum : ℝ → ℝ≥0∞ := fun θ ↦
    ∑ k ∈ ks, TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real (θ - (k : ℝ) * Real.pi)
  have hS_le_riesz : ∀ θ ∈ I, S θ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * Tsum θ :=
    fun θ hθ ↦ by
      have h1 : S θ ≤ ∫⁻ φ in I, (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
            ∑ k ∈ ks, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ)) * h φ :=
        setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun φ hφ ↦
          mul_le_mul_left (inv_sqrt_abs_sin_le_sum_five hθ hφ) _)
      have h2 : (∫⁻ φ in I, (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
            ∑ k ∈ ks, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ)) * h φ) =
          ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
            ∫⁻ φ in I, ∑ k ∈ ks, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) * h φ := by
        simp_rw [mul_assoc, Finset.sum_mul]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h3 : (∫⁻ φ in I, ∑ k ∈ ks, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) * h φ) =
          ∑ k ∈ ks, ∫⁻ φ in I, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) * h φ := by
        refine lintegral_finsetSum ks fun k _ ↦
          ((Continuous.measurable (by fun_prop)).eNorm.pow_const (-1 / 2 : ℝ)).mul hh_meas
      have h4 : ∀ k : ℤ, (∫⁻ φ in I, ‖(θ - (k : ℝ) * Real.pi) - φ‖ₑ ^ (-1 / 2 : ℝ) * h φ) =
          TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real (θ - (k : ℝ) * Real.pi) :=
        fun k ↦ by
          rw [← h_riesz_eq, TauCeti.rieszPotential_def, Module.finrank_self,
            show (1 / 2 : ℝ) - (1 : ℕ) = -1 / 2 by norm_num]
          simp only [eNorm_eq_self]
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun φ ↦ ?_
          by_cases hφ : φ ∈ I
          · simp only [H, I, Set.indicator_of_mem hφ]
          · simp only [H, I, Set.indicator_of_notMem hφ, mul_zero]
      refine h1.trans_eq ?_; rw [h2, h3]; simp_rw [h4]; rfl
  have hR_ae : AEMeasurable (TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real) volume :=
    TauCeti.aemeasurable_rieszPotential (μ := volume) (α := 1 / 2)
      hH_meas.ennreal_toReal.eNorm.aemeasurable
  have hTsum_lp6 : eLpNorm Tsum 6 volume ≤
      5 * ((C_hls + 1 : ℝ≥0) : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
    have h1 := eLpNorm_sum_le (ι := ℤ) (μ := (volume : Measure ℝ)) (p := 6) (s := ks)
      (f := fun k θ ↦ TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real
        (θ - (k : ℝ) * Real.pi)) (by norm_num)
    have hsum_eq : (∑ k ∈ ks, fun θ : ℝ ↦ TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2)
        h_real (θ - (k : ℝ) * Real.pi)) = Tsum := by ext θ; simp [Tsum]
    rw [hsum_eq] at h1
    refine h1.trans ?_
    have hshift : ∀ k : ℤ,
        eLpNorm (fun θ : ℝ ↦ TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real
          (θ - (k : ℝ) * Real.pi)) 6 volume =
        eLpNorm (TauCeti.rieszPotential (volume : Measure ℝ) (1 / 2) h_real) 6 volume := fun k ↦
      eLpNorm_comp_measurePreserving hR_ae.aestronglyMeasurable
        (measurePreserving_sub_right volume _)
    simp_rw [hshift, Finset.sum_const,
      show ks.card = 5 by decide, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
    gcongr
    refine (h_hls h_real).trans ?_
    have hlp32 : eLpNorm h_real ((3 / 2 : ℝ≥0) : ℝ≥0∞) volume =
        (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.coe_ne_top
        hH_meas.ennreal_toReal.aestronglyMeasurable]
      have hcon : (∫⁻ θ : ℝ, ‖h_real θ‖ₑ ^ (((3 / 2 : ℝ≥0) : ℝ≥0∞).toReal)) =
          ∫⁻ θ : ℝ, H θ ^ (3 / 2 : ℝ) :=
        lintegral_congr_ae (hh_real_enorm.mono fun θ hθ ↦ by dsimp only; rw [hθ]; norm_num)
      rw [hcon, hH_int]; norm_num
    rw [hlp32]
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr le_self_add) _
  have hS_lp6 : (∫⁻ θ, S θ ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ) ≤
      (K : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
    have hS6_le : (∫⁻ θ, S θ ^ (6 : ℝ) ∂μI) ≤
        (ENNReal.ofReal (Real.sqrt (Real.pi / 2))) ^ (6 : ℝ) * ∫⁻ θ : ℝ, Tsum θ ^ (6 : ℝ) := by
      calc
        (∫⁻ θ in I, S θ ^ (6 : ℝ))
          ≤ ∫⁻ θ in I, (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * Tsum θ) ^ (6 : ℝ) :=
            setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun θ hθ ↦
              ENNReal.rpow_le_rpow (hS_le_riesz θ hθ) (by norm_num))
        _ ≤ ∫⁻ θ : ℝ, (ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * Tsum θ) ^ (6 : ℝ) :=
            setLIntegral_le_lintegral I _
        _ = (ENNReal.ofReal (Real.sqrt (Real.pi / 2))) ^ (6 : ℝ) * ∫⁻ θ : ℝ, Tsum θ ^ (6 : ℝ) := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6)]
            exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
              ENNReal.ofReal_ne_top)
    have hTsum_ae : AEStronglyMeasurable Tsum volume :=
      (Finset.aemeasurable_fun_sum ks fun k _ ↦
        hR_ae.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume ((k : ℝ) * Real.pi)).quasiMeasurePreserving
        ).aestronglyMeasurable
    have hTsum_def : (∫⁻ θ : ℝ, Tsum θ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) = eLpNorm Tsum 6 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hTsum_ae]; simp
    calc
      (∫⁻ θ, S θ ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)
        ≤ ((ENNReal.ofReal (Real.sqrt (Real.pi / 2))) ^ (6 : ℝ) *
            ∫⁻ θ : ℝ, Tsum θ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := ENNReal.rpow_le_rpow hS6_le (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * eLpNorm Tsum 6 volume := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, hTsum_def]; norm_num
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
            (5 * ((C_hls + 1 : ℝ≥0) : ℝ≥0∞) *
              (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ)) := by gcongr
      _ = (K : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
          have hK_eq : ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
              (5 * ((C_hls + 1 : ℝ≥0) : ℝ≥0∞)) = (K : ℝ≥0∞) := by
            rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _),
              show (5 : ℝ≥0∞) = ((5 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
            rw [ENNReal.coe_inj, mul_left_comm, ← mul_assoc]; rfl
          rw [← mul_assoc, hK_eq]
  have h_main_le : (∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI) ≤
      (K : ℝ≥0∞) ^ (2 : ℝ) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ) := by
    have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hh_S2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μI hconj
      hh_meas.aemeasurable (hS_meas.pow_const (2 : ℝ)).aemeasurable
    have hS2_pow : (∫⁻ θ, (S θ ^ (2 : ℝ)) ^ (3 : ℝ) ∂μI) ^ (1 / 3 : ℝ) =
        ((∫⁻ θ, S θ ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) := by
      simp_rw [← ENNReal.rpow_mul]; norm_num
    rw [h_norm_eq, hS2_pow, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at hh_S2
    calc
      (∫⁻ θ, h θ * S θ ^ (2 : ℝ) ∂μI)
        ≤ (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) *
            ((∫⁻ θ, S θ ^ (6 : ℝ) ∂μI) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) := hh_S2
      _ ≤ (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) *
            ((K : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ)) ^ (2 : ℝ) := by
          gcongr
      _ = (K : ℝ≥0∞) ^ (2 : ℝ) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, mul_left_comm,
            ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h_cube_final : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ≤
      (C : ℝ≥0∞) ^ (3 : ℝ) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ) := by
    have hC3 : (C : ℝ≥0∞) ^ (3 : ℝ) = 3 * (K : ℝ≥0∞) ^ (2 : ℝ) := by
      rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
      have hC_nn : C ^ (3 : ℝ) = 3 * K ^ 2 := by
        simp only [C, ← NNReal.rpow_mul]
        norm_num
      rw [hC_nn, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.rpow_two]; norm_num
    rw [hC3, mul_assoc]; exact h_triple_le.trans (mul_le_mul_right h_main_le 3)
  calc
    (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        G (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      ≤ ((C : ℝ≥0∞) ^ (3 : ℝ) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 : ℝ)) ^ (1 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow h_cube_final (by norm_num)
    _ = (C : ℝ≥0∞) * (∫⁻ p, G p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- Extended-nonnegative primal planar Oberlin–Stein inequality: for all measurable
$F : \mathbb{R}^2 \to [0, \infty]$,
$\|R F\|_{L^3(\mathbb{S}^1 \times \mathbb{R})} \le C \|F\|_{L^{3/2}(\mathbb{R}^2)}$. -/
theorem lintegral_cube_radon_le :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞,
      Measurable F →
      (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, F (p.2 • p.1.1 + t • perpUnit2 p.1.1)) ^ (3 : ℝ) ∂radonMeasure2) ^ (1 / 3 : ℝ) ≤
        (C : ℝ≥0∞) * (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C, hC_pos, hdual⟩ := lintegral_cube_dualRadon_le
  refine ⟨C, hC_pos, fun F hF ↦ ?_⟩
  let TF : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ :=
    fun p ↦ ∫⁻ t : ℝ, F (p.2 • p.1.1 + t • perpUnit2 p.1.1)
  have hTF_meas : Measurable TF :=
    (hF.comp ((measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_fst.fst)).add
      (measurable_snd.smul (continuous_perpUnit2.measurable.comp
        (measurable_subtype_coe.comp measurable_fst.fst))))).lintegral_prod_right'
  let W : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ :=
    fun n p ↦ min (TF p) (n : ℝ≥0∞) * (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ 1) p.2
  have hW_le_TF : ∀ n p, W n p ≤ TF p := fun n p ↦ by
    calc
      W n p ≤ TF p * 1 :=
        mul_le_mul' (min_le_left _ _) (Set.indicator_le_self' (fun _ _ ↦ zero_le) _)
      _ = TF p := mul_one _
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦
    (hTF_meas.min measurable_const).mul
      ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
  have hW_mono : Monotone (fun n p ↦ W n p ^ (3 : ℝ)) := fun m n hmn p ↦ by
    refine ENNReal.rpow_le_rpow (mul_le_mul' (min_le_min_left _ (Nat.cast_le.mpr hmn)) ?_)
      (by norm_num)
    by_cases hm : p.2 ∈ Set.Icc (-(m : ℝ)) m
    · have hn : p.2 ∈ Set.Icc (-(n : ℝ)) n :=
        ⟨by linarith [hm.1, Nat.cast_le (α := ℝ).mpr hmn],
         by linarith [hm.2, Nat.cast_le (α := ℝ).mpr hmn]⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact zero_le
  have hW_sup : ∀ p, (⨆ n : ℕ, W n p ^ (3 : ℝ)) = TF p ^ (3 : ℝ) := fun p ↦ by
    have hsup_min : TF p = ⨆ n : ℕ, W n p := by
      refine le_antisymm ?_ (iSup_le fun n ↦ hW_le_TF n p)
      by_cases htop : TF p = ⊤
      · rw [htop, top_le_iff, eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt b.toReal
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt |p.2|
        let N := max N₁ N₂
        have hmem : p.2 ∈ Set.Icc (-(N : ℝ)) N :=
          abs_le.mp (hN₂.le.trans (Nat.cast_le.mpr (le_max_right N₁ N₂)))
        have hWN : W N p = (N : ℝ≥0∞) := by simp [W, htop, Set.indicator_of_mem hmem]
        have hbN : b < (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hb.ne, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
            |>.mpr (hN₁.trans_le (Nat.cast_le.mpr (le_max_left N₁ N₂)))
        exact hbN.trans_le (hWN ▸ le_iSup (fun n ↦ W n p) N)
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (TF p).toReal
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt |p.2|
        let N := max N₁ N₂
        have hmem : p.2 ∈ Set.Icc (-(N : ℝ)) N :=
          abs_le.mp (hN₂.le.trans (Nat.cast_le.mpr (le_max_right N₁ N₂)))
        have hleN : TF p ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hN₁.le.trans (Nat.cast_le.mpr (le_max_left N₁ N₂)))
        have hWN : W N p = TF p := by simp [W, min_eq_left hleN, Set.indicator_of_mem hmem]
        exact hWN ▸ le_iSup (fun n ↦ W n p) N
    rw [hsup_min, ENNReal.iSup_rpow_of_pos (by norm_num)]
  have hW_bound : ∀ n : ℕ,
      (∫⁻ p, W n p ^ (3 : ℝ) ∂radonMeasure2) ^ (1 / 3 : ℝ) ≤
        (C : ℝ≥0∞) * (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
    fun n ↦ by
    set In : ℝ≥0∞ := ∫⁻ p, W n p ^ (3 : ℝ) ∂radonMeasure2
    by_cases hIn0 : In = 0
    · simp [hIn0]
    have hIn_lt_top : In < ⊤ := by
      have hle : In ≤ ∫⁻ p, (n : ℝ≥0∞) ^ (3 : ℝ) *
          (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 ∂radonMeasure2 := by
        refine lintegral_mono fun p ↦ ?_
        by_cases hm : p.2 ∈ Set.Icc (-(n : ℝ)) n
        · simp only [W, Set.indicator_of_mem hm, mul_one]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)
        · simp [W, Set.indicator_of_notMem hm]
      refine hle.trans_lt ?_
      have hind_m : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
          (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) :=
        (measurable_const.indicator measurableSet_Icc).comp measurable_snd
      rw [lintegral_const_mul _ hind_m, radonMeasure2_def, lintegral_prod _ hind_m.aemeasurable]
      have h_s_eq : (∫⁻ s : ℝ, (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) =
          ENNReal.ofReal (n - (-n)) := by
        change ∫⁻ s : ℝ, (Set.Icc (-(n : ℝ)) n).indicator 1 s = _
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      change (n : ℝ≥0∞) ^ (3 : ℝ) *
          (∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (∫⁻ s : ℝ, (Set.Icc (-(n : ℝ)) n).indicator (fun _ ↦ (1 : ℝ≥0∞)) s)
            ∂Measure.toSphere volume) < ⊤
      rw [h_s_eq, lintegral_const, toSphere_volume_two_univ]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top n))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    let Gn : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ≥0∞ := fun p ↦ W n p ^ (2 : ℝ)
    have hGn_meas : Measurable Gn := (hW_meas n).pow_const (2 : ℝ)
    have hGn_pow : ∀ p, Gn p ^ (3 / 2 : ℝ) = W n p ^ (3 : ℝ) := fun p ↦ by
      simp only [Gn, ← ENNReal.rpow_mul]; norm_num
    have hIn_le : In ≤ (C : ℝ≥0∞) *
        (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        In ^ (2 / 3 : ℝ) := by
      have hconj : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hinner_c : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ⟪q.1, q.2.1⟫_ℝ) :=
        continuous_fst.inner (continuous_subtype_val.comp continuous_snd)
      have hdual_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            Gn (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) :=
        (hGn_meas.comp (measurable_snd.prodMk hinner_c.measurable)).lintegral_prod_right'
      have h_hold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        hF.aemeasurable hdual_meas.aemeasurable
      change (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x *
          ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            Gn (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ≤
          (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
            (∫⁻ x : EuclideanSpace ℝ (Fin 2),
              (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                Gn (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) at h_hold
      rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h_hold
      calc
        In = ∫⁻ p, W n p * Gn p ∂radonMeasure2 := lintegral_congr fun p ↦ by
            simp only [Gn, ENNReal.rpow_two, sq, show (3 : ℝ) = (3 : ℕ) by norm_num,
              ENNReal.rpow_natCast]; ring
        _ ≤ ∫⁻ p, TF p * Gn p ∂radonMeasure2 :=
            lintegral_mono fun p ↦ mul_le_mul_left (hW_le_TF n p) _
        _ = ∫⁻ x : EuclideanSpace ℝ (Fin 2), F x *
              ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                Gn (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume :=
            (lintegral_mul_dualRadon_eq hF hGn_meas).symm
        _ ≤ (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
              (∫⁻ x : EuclideanSpace ℝ (Fin 2),
                (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                  Gn (ω, ⟪x, ω.1⟫_ℝ) ∂Measure.toSphere volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := h_hold
        _ ≤ (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
              ((C : ℝ≥0∞) * (∫⁻ p, Gn p ^ (3 / 2 : ℝ) ∂radonMeasure2) ^ (2 / 3 : ℝ)) := by
            gcongr; exact hdual Gn hGn_meas
        _ = (C : ℝ≥0∞) * (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
              In ^ (2 / 3 : ℝ) := by simp_rw [hGn_pow]; ring
    have hIn_split : In = In ^ (1 / 3 : ℝ) * In ^ (2 / 3 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    refine (ENNReal.mul_le_mul_iff_left (c := In ^ (2 / 3 : ℝ)) ?_ ?_).mp ?_
    · intro hz
      rw [ENNReal.rpow_eq_zero_iff] at hz
      rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hIn0 h1
      · norm_num at h2
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIn_lt_top.ne
    · calc
        In ^ (1 / 3 : ℝ) * In ^ (2 / 3 : ℝ) = In := hIn_split.symm
        _ ≤ (C : ℝ≥0∞) * (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
              In ^ (2 / 3 : ℝ) := hIn_le
  have h_sup_int : (∫⁻ p, TF p ^ (3 : ℝ) ∂radonMeasure2) =
      ⨆ n : ℕ, ∫⁻ p, W n p ^ (3 : ℝ) ∂radonMeasure2 := by
    rw [← lintegral_iSup (fun n ↦ (hW_meas n).pow_const (3 : ℝ)) hW_mono]
    exact lintegral_congr fun p ↦ (hW_sup p).symm
  rw [h_sup_int, ENNReal.iSup_rpow_of_pos (by norm_num)]
  exact iSup_le hW_bound


end PlanarOberlinSteinLintegral

end MeasureTheory
