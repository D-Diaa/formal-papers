module

public import PaperLib.Analysis.Distribution.Colombeau.Sobolev
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Open-Strip Sobolev Embeddings and Young Convolution Embeddings

This module establishes two families of embeddings for Sobolev-type Colombeau algebras:

1. **Open-strip Sobolev embeddings `H^∞(Ω_T) ↪ W^{∞,∞}(Ω_T) ⊆ C^∞(E × [0, T])`**:
   For `T > 0` and any finite-dimensional real normed space `E` equipped with an additive Haar
   measure `μ` on `E × ℝ`, applying the one-dimensional fundamental theorem of calculus and
   Cauchy–Schwarz in time together with the whole-space Sobolev embedding on spatial slices embeds
   `HInfty μ (openStrip E T) F` continuously into `WInfty μ (openStrip E T) F`, lifting to
   `GTwo ℝ μ (openStrip E T) F →ₗ[ℝ] GInfty ℝ μ (openStrip E T) F` and yielding unique continuous
   Lipschitz boundary extensions on `E × [0, T]`.
2. **Young convolution embeddings `L^p(E) ↪ G_∞(E)` and `L^2(E) ↪ G_2(E)`**:
   Mollifying `f ∈ L^p(E; F)` (`1 ≤ p ≤ ∞`) against a rescaled compactly supported smooth kernel
   `mollifyKernel ρ ε` embeds `Lp F p μ` injectively into `GInfty ℝ μ (⊤ : Opens E) F` via Young's
   convolution inequality, and embeds `Lp F 2 μ` injectively into `GTwo ℝ μ (⊤ : Opens E) F` via
   `L^1 ⋆ L^2 ⊆ L^2`, each weakly associated to the regular distribution `Distribution.ofFun`.

All results are proved under standard Lean axioms.

## Main declarations

* `Colombeau.HInfty.toWInftyOpenStrip`, `Colombeau.HInfty.toWInftyOpenStrip_apply`,
  `Colombeau.HInfty.toSmoothMap_toWInftyOpenStrip`, `Colombeau.HInfty.toWInftyOpenStrip_isBounded`,
  `Colombeau.GTwo.toGInftyOpenStrip`,
  `Colombeau.HInfty.exists_continuousOn_closure_iteratedFDeriv_openStrip`: open-strip Sobolev
  embeddings and unique continuous boundary extension on `E × [0, T]`.
* `Colombeau.embedLpToGInfty`, `Colombeau.embedLpToGInfty_isSmoothWeakAssociated`,
  `Colombeau.embedLpToGInfty_injective`: Young convolution embedding `L^p(E; F) ↪ G_∞(E; F)`.
* `Colombeau.embedL2ToGTwo`, `Colombeau.embedL2ToGTwo_isSmoothWeakAssociated`,
  `Colombeau.embedL2ToGTwo_injective`: Young convolution embedding `L^2(E; F) ↪ G_2(E; F)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal Pointwise Topology

namespace Colombeau

/-! ### Open-Strip Sobolev Embeddings -/

section OpenStripEmbedding

private lemma exists_haar_scalar_factor_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure] :
    ∃ c₀ : ℝ≥0, 0 < (c₀ : ℝ) ∧
      μ = c₀ • ((Measure.addHaar : Measure E).prod (volume : Measure ℝ)) := by
  let ν : Measure (E × ℝ) := (Measure.addHaar : Measure E).prod (volume : Measure ℝ)
  let c₀ : ℝ≥0 := μ.addHaarScalarFactor ν
  have hμ : μ = c₀ • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨c₀, ?_, hμ⟩
  by_contra! hle
  have hc₀0 : c₀ = 0 := NNReal.coe_eq_zero.mp (le_antisymm hle c₀.coe_nonneg)
  have hzero : μ = 0 := by rw [hμ, hc₀0, zero_smul]
  exact (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (by simp [hzero])

private lemma opNorm_le_of_dual_unit_strip {E F : Type*} {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E [×n]→L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (m : Fin n → E) (w : StrongDual ℝ F),
      (∀ i, ‖m i‖ = 1) → ‖w‖ ≤ 1 → |w (T m)| ≤ B) :
    ‖T‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun m ↦ ?_
  by_cases hm0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm0; rw [T.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  push Not at hm0
  let m' : Fin n → E := fun i ↦ ‖m i‖⁻¹ • m i
  have hm' : ∀ i, ‖m' i‖ = 1 := fun i ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
  have hm_eq : m = fun i ↦ ‖m i‖ • m' i := funext fun i ↦ by
    simp [m', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
  have hsc : T m = (∏ i, ‖m i‖) • T m' := by conv_lhs => rw [hm_eq]; exact T.map_smul_univ _ _
  obtain ⟨w, hw, hweq⟩ := exists_dual_vector'' ℝ (T m')
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hweq
  rw [hsc, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    mul_comm, ← abs_of_nonneg (norm_nonneg (T m')), ← hweq]
  exact mul_le_mul_of_nonneg_right (h m' w hm' hw) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma eLpNorm_two_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hsq : Integrable (fun x ↦ g x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hl : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      Real.rpow_two, sq_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (by simp) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, hl]
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (inv_nonneg.mpr zero_le_two),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    Real.sqrt_eq_rpow, one_div]

private lemma integral_sq_norm_iteratedFDeriv_openStrip {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (μ : Measure (E × ℝ))
    {c₀ : ℝ≥0} (hc₀ : 0 < (c₀ : ℝ))
    (hμ : μ = c₀ • ((Measure.addHaar : Measure E).prod (volume : Measure ℝ)))
    (h : HInfty μ (openStrip E T) F) (k : ℕ) :
    Integrable (fun p : E × ℝ ↦ ‖iteratedFDeriv ℝ k h.extend p‖ ^ 2)
      ((Measure.addHaar : Measure E).prod (volume.restrict (Ioo 0 T))) ∧
      ∫ p : E × ℝ, ‖iteratedFDeriv ℝ k h.extend p‖ ^ 2
          ∂((Measure.addHaar : Measure E).prod (volume.restrict (Ioo 0 T))) =
        (c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F k h ^ 2 := by
  let μE : Measure E := Measure.addHaar
  let ν : Measure (E × ℝ) := μE.prod (volume : Measure ℝ)
  have hmem_μ : MemLp (iteratedFDeriv ℝ k h.extend) 2 (μ.restrict (openStrip E T)) := by
    rw [HInfty.extend_def]; exact h.memLp_iteratedFDeriv k
  have hmem_ν : MemLp (iteratedFDeriv ℝ k h.extend) 2 (ν.restrict (openStrip E T)) := by
    have hsm : μ.restrict (openStrip E T) = (c₀ : ℝ≥0∞) • ν.restrict (openStrip E T) := by
      rw [hμ, Measure.restrict_smul]; rfl
    have heq : eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (μ.restrict (openStrip E T)) =
        (c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal •
          eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (ν.restrict (openStrip E T)) := by
      rw [hsm, eLpNorm_smul_measure_of_ne_zero (by exact_mod_cast hc₀.ne')]
    have hpow_ne : (c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hc₀) (by simp)).ne'
    rw [MeasureTheory.MemLp, lt_top_iff_ne_top]
    intro htop
    have : eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (μ.restrict (openStrip E T)) = ⊤ := by
      rw [heq, smul_eq_mul, htop, ENNReal.mul_top hpow_ne]
    exact hmem_μ.eLpNorm_ne_top this
  have hprod_eq : μE.prod (volume.restrict (Ioo 0 T)) = ν.restrict (openStrip E T) := by
    rw [openStrip_coe, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmem_prod : MemLp (fun p : E × ℝ ↦ ‖iteratedFDeriv ℝ k h.extend p‖) 2
      (μE.prod (volume.restrict (Ioo 0 T))) := by
    rw [hprod_eq]; exact hmem_ν.norm
  have hint_prod : Integrable (fun p : E × ℝ ↦ ‖iteratedFDeriv ℝ k h.extend p‖ ^ 2)
      (μE.prod (volume.restrict (Ioo 0 T))) :=
    (memLp_two_iff_integrable_sq hmem_prod.aestronglyMeasurable).mp hmem_prod
  refine ⟨hint_prod, ?_⟩
  have hsem : hInftySeminorm ℝ μ (openStrip E T) F k h ^ 2 =
      (c₀ : ℝ) * ∫ p, ‖iteratedFDeriv ℝ k h.extend p‖ ^ 2 ∂(ν.restrict (openStrip E T)) := by
    have h1 : (eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (μ.restrict (openStrip E T))).toReal =
        (c₀ : ℝ) ^ (2 : ℝ)⁻¹ *
          (eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (ν.restrict (openStrip E T))).toReal := by
      have hsm : μ.restrict (openStrip E T) = (c₀ : ℝ≥0∞) • ν.restrict (openStrip E T) := by
        rw [hμ, Measure.restrict_smul]; rfl
      rw [hsm, eLpNorm_smul_measure_of_ne_zero (by exact_mod_cast hc₀.ne'), smul_eq_mul,
        ENNReal.toReal_mul]
      congr 1
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hc₀,
        ENNReal.toReal_ofReal (by positivity)]
    have h2 : (eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (ν.restrict (openStrip E T))).toReal =
        Real.sqrt (∫ p, ‖iteratedFDeriv ℝ k h.extend p‖ ^ 2 ∂(ν.restrict (openStrip E T))) := by
      have hnorm : eLpNorm (iteratedFDeriv ℝ k h.extend) 2 (ν.restrict (openStrip E T)) =
          eLpNorm (fun p : E × ℝ ↦ ‖iteratedFDeriv ℝ k h.extend p‖) 2
            (ν.restrict (openStrip E T)) :=
        (eLpNorm_norm _ hmem_ν.aestronglyMeasurable).symm
      rw [hnorm]
      exact eLpNorm_two_eq_sqrt_integral_sq (hprod_eq ▸ hmem_prod)
    rw [hInftySeminorm_apply, h1, h2, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
    norm_num
  dsimp only [μE] at hprod_eq
  rw [← hprod_eq] at hsem
  rw [hsem, inv_mul_cancel_left₀ hc₀.ne']

private lemma exists_slice_eLpNorm_le_openStrip {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T)
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : HInfty μ (openStrip E T) F) {t : ℝ}, t ∈ Ioo 0 T →
      eLpNorm (fun y : E ↦ ‖iteratedFDeriv ℝ r h.extend (y, t)‖) 2
        (Measure.addHaar : Measure E) ≤
        ENNReal.ofReal (C * (hInftySeminorm ℝ μ (openStrip E T) F r h +
          hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h)) := by
  let μE : Measure E := Measure.addHaar
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  obtain ⟨c₀, hc₀_pos, hμ_eq⟩ := exists_haar_scalar_factor_prod (E := E) μ
  let C : ℝ := Real.sqrt (2 * (c₀ : ℝ)⁻¹ * max T⁻¹ T)
  refine ⟨C, Real.sqrt_nonneg _, fun h {t} ht ↦ ?_⟩
  let G : E × ℝ → ((E × ℝ) [×r]→L[ℝ] F) := iteratedFDeriv ℝ r h.extend
  let f₀ : E × ℝ → ℝ := fun p ↦ ‖G p‖
  let f₁ : E × ℝ → ℝ := fun p ↦ ‖iteratedFDeriv ℝ (r + 1) h.extend p‖
  obtain ⟨hint0, heq0⟩ :=
    integral_sq_norm_iteratedFDeriv_openStrip μ hc₀_pos hμ_eq h r
  obtain ⟨hint1, heq1⟩ :=
    integral_sq_norm_iteratedFDeriv_openStrip μ hc₀_pos hμ_eq h (r + 1)
  obtain ⟨hae0, hint_y0⟩ := (integrable_prod_iff hint0.aestronglyMeasurable).mp hint0
  obtain ⟨hae1, hint_y1⟩ := (integrable_prod_iff hint1.aestronglyMeasurable).mp hint1
  have hbound_ae : ∀ᵐ y ∂μE, f₀ (y, t) ^ 2 ≤
      2 * T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s) ^ 2) +
        2 * T * (∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2) := by
    filter_upwards [hae0, hae1] with y hy0 hy1
    have hm0 : MemLp (fun s ↦ f₀ (y, s)) 2 μT := by
      refine (memLp_two_iff_integrable_sq ?_).mpr hy0
      exact ((ContinuousOn.continuousOn_iteratedFDeriv (k := r) h.contDiffOn_extend
        (openStrip E T).isOpen (mod_cast le_top)).comp (s := Ioo 0 T)
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs ↦ mem_openStrip_iff.mpr ⟨hs.1, hs.2⟩)).norm.aestronglyMeasurable
        measurableSet_Ioo
    have hm1 : MemLp (fun τ ↦ f₁ (y, τ)) 2 μT := by
      refine (memLp_two_iff_integrable_sq ?_).mpr hy1
      exact ((ContinuousOn.continuousOn_iteratedFDeriv (k := r + 1) h.contDiffOn_extend
        (openStrip E T).isOpen (mod_cast le_top)).comp (s := Ioo 0 T)
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs ↦ mem_openStrip_iff.mpr ⟨hs.1, hs.2⟩)).norm.aestronglyMeasurable
        measurableSet_Ioo
    have hi0 : Integrable (fun s ↦ f₀ (y, s)) μT := hm0.integrable one_le_two
    have hi1 : Integrable (fun τ ↦ f₁ (y, τ)) μT := hm1.integrable one_le_two
    have hftc : ∀ s ∈ Ioo 0 T, f₀ (y, t) ≤ f₀ (y, s) + ∫ τ in Ioo 0 T, f₁ (y, τ) := by
      intro s hs
      obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_dual_vector'' ℝ (G (y, t) - G (y, s))
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_eq
      let γ : ℝ → ℝ := fun τ ↦ φ (G (y, τ))
      let v₀ : E × ℝ := (0, 1)
      have hv₀ : ‖v₀‖ = 1 := by simp [v₀, Prod.norm_def]
      have hsub : uIcc s t ⊆ Ioo 0 T := Set.ordConnected_Ioo.uIcc_subset hs ht
      have hderiv : ∀ τ ∈ uIcc s t, HasDerivAt γ (φ (fderiv ℝ G (y, τ) v₀)) τ := fun τ hτ ↦ by
        have hτ_strip : (y, τ) ∈ openStrip E T :=
          mem_openStrip_iff.mpr ⟨(hsub hτ).1, (hsub hτ).2⟩
        have hG_diff : DifferentiableAt ℝ G (y, τ) :=
          ((h.contDiffAt_extend hτ_strip).iteratedFDeriv_right
            (m := 1) (by simp)).differentiableAt one_ne_zero
        exact φ.hasFDerivAt.comp_hasDerivAt τ
          (hG_diff.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)))
      have hcont_G : ContinuousOn (fderiv ℝ G) (openStrip E T) :=
        ContDiffOn.continuousOn_fderiv_of_isOpen (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))
          (fun q hq ↦ ((h.contDiffAt_extend hq).iteratedFDeriv_right
            (m := 1) (by simp)).contDiffWithinAt) (openStrip E T).isOpen le_rfl
      have hcont_deriv : ContinuousOn (fun τ ↦ φ (fderiv ℝ G (y, τ) v₀)) (uIcc s t) :=
        φ.continuous.comp_continuousOn ((hcont_G.clm_apply continuousOn_const).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hτ ↦ mem_openStrip_iff.mpr ⟨(hsub hτ).1, (hsub hτ).2⟩))
      have hint_st : IntervalIntegrable (fun τ ↦ φ (fderiv ℝ G (y, τ) v₀)) volume s t :=
        hcont_deriv.intervalIntegrable
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_st
      have hnorm_le : ‖G (y, t)‖ ≤ ‖G (y, s)‖ + |∫ τ in s..t, φ (fderiv ℝ G (y, τ) v₀)| := by
        rw [abs_of_nonneg (by rw [heq]; dsimp only [γ]; rw [← map_sub, hφ_eq]; exact norm_nonneg _)]
        calc ‖G (y, t)‖ = ‖G (y, s) + (G (y, t) - G (y, s))‖ := by rw [add_sub_cancel]
          _ ≤ ‖G (y, s)‖ + ‖G (y, t) - G (y, s)‖ := norm_add_le _ _
          _ = ‖G (y, s)‖ + ∫ τ in s..t, φ (fderiv ℝ G (y, τ) v₀) := by
              dsimp only [γ] at heq; rw [← hφ_eq, map_sub, heq]
      have hint_norm : |∫ τ in s..t, φ (fderiv ℝ G (y, τ) v₀)| ≤ ∫ τ in Ioo 0 T, f₁ (y, τ) := by
        have hpt : ∀ τ ∈ uIcc s t, |φ (fderiv ℝ G (y, τ) v₀)| ≤ f₁ (y, τ) := fun τ _ ↦ by
          refine ((φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_le)).trans ?_
          refine ((fderiv ℝ G (y, τ)).le_opNorm v₀).trans ?_
          rw [hv₀, mul_one, norm_fderiv_iteratedFDeriv]
        by_cases hst : s ≤ t
        · have hsub_ioc : Ioc s t ⊆ Ioo 0 T := Set.Ioc_subset_Ioo hs.1.le ht.2
          rw [intervalIntegral.integral_of_le hst, ← Real.norm_eq_abs]
          calc ‖∫ τ in Ioc s t, φ (fderiv ℝ G (y, τ) v₀)‖
              ≤ ∫ τ in Ioc s t, ‖φ (fderiv ℝ G (y, τ) v₀)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ τ in Ioc s t, f₁ (y, τ) := setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hint_st).norm
                (MeasureTheory.IntegrableOn.mono_set hi1 hsub_ioc) measurableSet_Ioc
                (fun τ hτ ↦ hpt τ (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc hτ))
            _ ≤ ∫ τ in Ioo 0 T, f₁ (y, τ) :=
                setIntegral_mono_set hi1 (ae_of_all _ fun _ ↦ norm_nonneg _)
                  hsub_ioc.eventuallySubset
        · have hts : t ≤ s := le_of_not_ge hst
          have hsub_ioc : Ioc t s ⊆ Ioo 0 T := Set.Ioc_subset_Ioo ht.1.le hs.2
          rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hts,
            ← Real.norm_eq_abs]
          calc ‖∫ τ in Ioc t s, φ (fderiv ℝ G (y, τ) v₀)‖
              ≤ ∫ τ in Ioc t s, ‖φ (fderiv ℝ G (y, τ) v₀)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ τ in Ioc t s, f₁ (y, τ) := setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp hint_st.symm).norm
                (MeasureTheory.IntegrableOn.mono_set hi1 hsub_ioc) measurableSet_Ioc
                (fun τ hτ ↦ hpt τ (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' hτ))
            _ ≤ ∫ τ in Ioo 0 T, f₁ (y, τ) :=
                setIntegral_mono_set hi1 (ae_of_all _ fun _ ↦ norm_nonneg _)
                  hsub_ioc.eventuallySubset
      exact hnorm_le.trans (add_le_add le_rfl hint_norm)
    have hint_const : Integrable (fun _ : ℝ ↦ f₀ (y, t)) μT := integrable_const _
    have hint_rhs : Integrable (fun s : ℝ ↦ f₀ (y, s) + ∫ τ in Ioo 0 T, f₁ (y, τ)) μT :=
      hi0.add (integrable_const _)
    have h_avg : T * f₀ (y, t) ≤ (∫ s in Ioo 0 T, f₀ (y, s)) +
        T * (∫ τ in Ioo 0 T, f₁ (y, τ)) := by
      have hmono := setIntegral_mono_on hint_const hint_rhs measurableSet_Ioo hftc
      have hμT_real : volume.real (Ioo 0 T) = T := by
        simp [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
      rw [setIntegral_const, smul_eq_mul, hμT_real,
        integral_add hi0 (integrable_const _), setIntegral_const, smul_eq_mul, hμT_real] at hmono
      exact hmono
    have h_div : f₀ (y, t) ≤ T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s)) +
        ∫ τ in Ioo 0 T, f₁ (y, τ) := by
      have := mul_le_mul_of_nonneg_left h_avg (inv_pos.mpr hT).le
      rwa [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul, mul_add,
        ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at this
    have hcs0 : (∫ s in Ioo 0 T, f₀ (y, s)) ^ 2 ≤
        T * ∫ s in Ioo 0 T, f₀ (y, s) ^ 2 := by
      have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μT := memLp_const 1
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1 hm0
      have hμT_real : μT.real Set.univ = T := by
        simp [μT, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
      simpa [μT, hμT_real] using hcs
    have hcs1 : (∫ τ in Ioo 0 T, f₁ (y, τ)) ^ 2 ≤
        T * ∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2 := by
      have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μT := memLp_const 1
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1 hm1
      have hμT_real : μT.real Set.univ = T := by
        simp [μT, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
      simpa [μT, hμT_real] using hcs
    calc f₀ (y, t) ^ 2
        ≤ (T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s)) + ∫ τ in Ioo 0 T, f₁ (y, τ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h_div 2
      _ ≤ 2 * (T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s))) ^ 2 +
            2 * (∫ τ in Ioo 0 T, f₁ (y, τ)) ^ 2 := by
          nlinarith [sq_nonneg (T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s)) - ∫ τ in Ioo 0 T, f₁ (y, τ))]
      _ ≤ 2 * (T⁻¹ ^ 2 * (T * ∫ s in Ioo 0 T, f₀ (y, s) ^ 2)) +
            2 * (T * ∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2) := by
          rw [mul_pow]; gcongr
      _ = 2 * T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s) ^ 2) +
            2 * T * (∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2) := by
          field_simp [hT.ne']
  let B : E → ℝ := fun y ↦
    2 * T⁻¹ * (∫ s in Ioo 0 T, f₀ (y, s) ^ 2) +
      2 * T * (∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2)
  have h0' : Integrable (fun y ↦ ∫ s in Ioo 0 T, f₀ (y, s) ^ 2) μE := by
    refine hint_y0.congr (ae_of_all _ fun y ↦ ?_)
    simp [f₀, G, Real.norm_of_nonneg (sq_nonneg _)]
  have h1' : Integrable (fun y ↦ ∫ τ in Ioo 0 T, f₁ (y, τ) ^ 2) μE := by
    refine hint_y1.congr (ae_of_all _ fun y ↦ ?_)
    simp [f₁, Real.norm_of_nonneg (sq_nonneg _)]
  have hB_int : Integrable B μE := (h0'.const_mul (2 * T⁻¹)).add (h1'.const_mul (2 * T))
  have hcont_t : Continuous (fun y : E ↦ f₀ (y, t)) := by
    have hcon := ContinuousOn.continuousOn_iteratedFDeriv (k := r) h.contDiffOn_extend
      (openStrip E T).isOpen (mod_cast le_top)
    rw [continuous_iff_continuousAt]
    intro y
    exact (hcon.norm.continuousAt ((openStrip E T).isOpen.mem_nhds
      (mem_openStrip_iff.mpr ⟨ht.1, ht.2⟩))).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hsq_int : Integrable (fun y : E ↦ f₀ (y, t) ^ 2) μE := by
    refine hB_int.mono' (hcont_t.pow 2).aestronglyMeasurable ?_
    filter_upwards [hbound_ae] with y hy
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem_t : MemLp (fun y : E ↦ f₀ (y, t)) 2 μE :=
    (memLp_two_iff_integrable_sq hcont_t.aestronglyMeasurable).mpr hsq_int
  have hint_le : ∫ y, f₀ (y, t) ^ 2 ∂μE ≤ C ^ 2 *
      (hInftySeminorm ℝ μ (openStrip E T) F r h +
        hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h) ^ 2 := by
    have hmono : ∫ y, f₀ (y, t) ^ 2 ∂μE ≤ ∫ y, B y ∂μE :=
      integral_mono_ae hsq_int hB_int hbound_ae
    have hB_eq : ∫ y, B y ∂μE =
        2 * T⁻¹ * ((c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2) +
        2 * T * ((c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2) := by
      have hi0_eq : (∫ a, (∫ s in Ioo 0 T, f₀ (a, s) ^ 2) ∂μE) =
          (c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2 := by
        simpa [μE, f₀, G] using (integral_prod _ hint0).symm.trans heq0
      have hi1_eq : (∫ a, (∫ τ in Ioo 0 T, f₁ (a, τ) ^ 2) ∂μE) =
          (c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2 := by
        simpa [μE, f₁] using (integral_prod _ hint1).symm.trans heq1
      rw [integral_add (h0'.const_mul _) (h1'.const_mul _), integral_const_mul,
        integral_const_mul, hi0_eq, hi1_eq]
    have hC2 : C ^ 2 = 2 * (c₀ : ℝ)⁻¹ * max T⁻¹ T := Real.sq_sqrt (by positivity)
    refine hmono.trans ?_
    rw [hB_eq, hC2]
    have ha : 0 ≤ hInftySeminorm ℝ μ (openStrip E T) F r h := apply_nonneg _ _
    have hb : 0 ≤ hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h := apply_nonneg _ _
    have hT1 : T⁻¹ ≤ max T⁻¹ T := le_max_left _ _
    have hT2 : T ≤ max T⁻¹ T := le_max_right _ _
    have hc0 : 0 ≤ (c₀ : ℝ)⁻¹ := inv_nonneg.mpr hc₀_pos.le
    calc 2 * T⁻¹ * ((c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2) +
          2 * T * ((c₀ : ℝ)⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2)
        = (2 * (c₀ : ℝ)⁻¹) * (T⁻¹ * hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2) +
            (2 * (c₀ : ℝ)⁻¹) * (T * hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2) := by
          ring
      _ ≤ (2 * (c₀ : ℝ)⁻¹) * (max T⁻¹ T * hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2) +
            (2 * (c₀ : ℝ)⁻¹) *
              (max T⁻¹ T * hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2) := by
          gcongr
      _ = 2 * (c₀ : ℝ)⁻¹ * max T⁻¹ T *
            (hInftySeminorm ℝ μ (openStrip E T) F r h ^ 2 +
              hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h ^ 2) := by ring
      _ ≤ 2 * (c₀ : ℝ)⁻¹ * max T⁻¹ T *
            (hInftySeminorm ℝ μ (openStrip E T) F r h +
              hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h) ^ 2 := by
          gcongr; nlinarith
  have hsqrt : (eLpNorm (fun y : E ↦ f₀ (y, t)) 2 μE).toReal ≤
      C * (hInftySeminorm ℝ μ (openStrip E T) F r h +
        hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h) := by
    rw [eLpNorm_two_eq_sqrt_integral_sq hmem_t]
    calc Real.sqrt (∫ y, f₀ (y, t) ^ 2 ∂μE)
        ≤ Real.sqrt (C ^ 2 * (hInftySeminorm ℝ μ (openStrip E T) F r h +
            hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h) ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = C * (hInftySeminorm ℝ μ (openStrip E T) F r h +
            hInftySeminorm ℝ μ (openStrip E T) F (r + 1) h) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _),
            Real.sqrt_sq (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))]
  rw [← ENNReal.ofReal_toReal hmem_t.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hsqrt

private lemma exists_hInftyOpenStrip_bound {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : HInfty μ (openStrip E T) F) (p : E × ℝ),
      p ∈ openStrip E T →
        ‖iteratedFDeriv ℝ n h.extend p‖ ≤
          C * hInftySobolevSeminorm ℝ μ (openStrip E T) F N h := by
  classical
  let μE : Measure E := Measure.addHaar
  obtain ⟨s₀, c₀_top, hbd_top⟩ := HInfty.toWInftyTop_isBounded μE ℝ 0
  let K : ℕ := s₀.sup id
  choose Cslice hCslice_nn hslice_le using fun i : ℕ ↦
    exists_slice_eLpNorm_le_openStrip (E := E) (F := F) hT μ (i + n)
  have hrange_ne : (Finset.range (K + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  let Cmax : ℝ := Finset.sup' (Finset.range (K + 1)) hrange_ne Cslice
  let C : ℝ := (c₀_top : ℝ) * (2 * Cmax)
  have hCmax_nn : 0 ≤ Cmax :=
    (hCslice_nn 0).trans (Finset.le_sup' Cslice (Finset.mem_range.mpr (Nat.zero_lt_succ K)))
  refine ⟨K + n + 1, C, by positivity, fun h ⟨x, t⟩ hp ↦ ?_⟩
  have ht : t ∈ Ioo 0 T := (mem_openStrip_iff.mp hp)
  refine opNorm_le_of_dual_unit_strip _ (by positivity) fun m w hm hw ↦ ?_
  let L : ((E × ℝ) [×n]→L[ℝ] F) →L[ℝ] ℝ :=
    w.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E × ℝ) F m)
  have hL_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T' ↦ by
    simpa [L, hm] using (w.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (by simpa [hm] using T'.le_opNorm m))
  let u : E × ℝ → ℝ := fun q ↦ L (iteratedFDeriv ℝ n h.extend q)
  have hDn : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n h.extend) (openStrip E T) := fun q hq ↦
    ((h.contDiffAt_extend hq).iteratedFDeriv_right (m := ∞) (by simp)).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ ∞ u (openStrip E T) := L.contDiff.comp_contDiffOn hDn
  let ψ : E → ℝ := fun y ↦ u (y, t)
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiffOn_univ.mp
    (hu_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun y _ ↦ mem_openStrip_iff.mpr ⟨ht.1, ht.2⟩)
  have hψ_bd : ∀ (i : ℕ) (y : E),
      ‖iteratedFDeriv ℝ i ψ y‖ ≤ ‖iteratedFDeriv ℝ (i + n) h.extend (y, t)‖ := by
    intro i y
    let s_t : Set (E × ℝ) := (fun q : E × ℝ ↦ q + (0, t)) ⁻¹' (openStrip E T : Set (E × ℝ))
    let f_t : E × ℝ → ℝ := fun q ↦ u (q + (0, t))
    have hs_t : IsOpen s_t := (openStrip E T).isOpen.preimage (continuous_id.add continuous_const)
    have hf_t : ContDiffOn ℝ ∞ f_t s_t :=
      hu_cd.comp (contDiffOn_id.add contDiffOn_const) (mapsTo_preimage _ _)
    let ι : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simp [ι, Prod.norm_def]
    have hι_pre : ι ⁻¹' s_t = Set.univ := by
      ext z; simp [ι, s_t, ht]
    have hψ_comp : ψ = f_t ∘ ι := by ext z; simp [ψ, f_t, ι]
    have hcomp_eq : iteratedFDeriv ℝ i ψ y =
        (iteratedFDeriv ℝ i u (y, t)).compContinuousLinearMap fun _ ↦ ι := by
      rw [hψ_comp, ← iteratedFDerivWithin_univ, ← hι_pre]
      rw [ι.iteratedFDerivWithin_comp_right hf_t hs_t.uniqueDiffOn
        (hι_pre.symm ▸ uniqueDiffOn_univ) (by simp [s_t, ι, ht])
        (mod_cast le_top)]
      congr 1
      have hyt_s : ι y ∈ s_t := by simp [s_t, ι, ht]
      rw [iteratedFDerivWithin_of_isOpen i hs_t hyt_s]
      simp [f_t, ι, iteratedFDeriv_comp_add_right]
    have h1 : ‖iteratedFDeriv ℝ i ψ y‖ ≤ ‖iteratedFDeriv ℝ i u (y, t)‖ := by
      rw [hcomp_eq]
      refine ((iteratedFDeriv ℝ i u (y, t)).norm_compContinuousLinearMap_le _).trans ?_
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (norm_nonneg _) hι_norm) (norm_nonneg _)
    have h2 : ‖iteratedFDeriv ℝ i u (y, t)‖ ≤ ‖iteratedFDeriv ℝ (i + n) h.extend (y, t)‖ := by
      rw [← TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
      exact (L.norm_iteratedFDeriv_comp_left
        ((h.contDiffAt_extend (mem_openStrip_iff.mpr ⟨ht.1, ht.2⟩)).iteratedFDeriv_right
          (m := ∞) (by simp)) (mod_cast le_top)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hL_le)
    exact h1.trans h2
  have hψ_eLp : ∀ i : ℕ, eLpNorm (iteratedFDeriv ℝ i ψ) 2 (μE.restrict (⊤ : Opens E)) ≤
      ENNReal.ofReal (Cslice i * (hInftySeminorm ℝ μ (openStrip E T) F (i + n) h +
        hInftySeminorm ℝ μ (openStrip E T) F (i + n + 1) h)) := by
    intro i
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (eLpNorm_mono_real (hψ_cd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (hψ_bd i)).trans (hslice_le i h ht)
  let ψS : SmoothMap (⊤ : Opens E) ℝ := SmoothMap.ofContDiff ψ hψ_cd
  have hψS_ext : ψS.extend = ψ := by
    ext y; rw [ψS.extend_apply_of_mem (mem_univ y), SmoothMap.ofContDiff_apply]
  let ψH : HInfty μE (⊤ : Opens E) ℝ :=
    ⟨ψS, fun i ↦ by rw [hψS_ext]; exact (hψ_eLp i).trans_lt ENNReal.ofReal_lt_top⟩
  have hψ_top := Seminorm.le_def.mp hbd_top ψH
  rw [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
    wInftySeminormFamily_apply, Seminorm.finset_sup_apply] at hψ_top
  have hpt_le : |w (iteratedFDeriv ℝ n h.extend (x, t) m)| ≤
      wInftySeminorm ℝ μE (⊤ : Opens E) ℝ 0 (HInfty.toWInftyTop μE ℝ ψH) := by
    have hval : w (iteratedFDeriv ℝ n h.extend (x, t) m) =
        (HInfty.toWInftyTop μE ℝ ψH).extend x := by
      rw [WInfty.extend_apply_of_mem _ (mem_univ x), HInfty.toWInftyTop_apply]
      change w (iteratedFDeriv ℝ n h.extend (x, t) m) = ψS ⟨x, mem_univ x⟩
      rw [SmoothMap.ofContDiff_apply]; rfl
    have hnorm := (HInfty.toWInftyTop μE ℝ ψH).norm_iteratedFDeriv_le_seminorm 0 (mem_univ x)
    rw [norm_iteratedFDeriv_zero] at hnorm
    rwa [← Real.norm_eq_abs, hval]
  have hsup_le :
      ((s₀.sup (fun i ↦
        NNReal.mk (hInftySeminormFamily ℝ μE (⊤ : Opens E) ℝ i ψH) (apply_nonneg _ _)) : ℝ≥0) :
        ℝ) ≤ (2 * Cmax) * hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h := by
    rw [← NNReal.coe_mk ((2 * Cmax) * hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h)
      (mul_nonneg (mul_nonneg zero_le_two hCmax_nn) (apply_nonneg _ _)), NNReal.coe_le_coe]
    refine Finset.sup_le fun i hi ↦ NNReal.coe_le_coe.mp ?_
    dsimp only [NNReal.coe_mk]
    have hiK : i ≤ K := Finset.le_sup (f := id) hi
    have hext : ψH.extend = ψ := by
      ext y; rw [HInfty.extend_apply_of_mem _ (mem_univ y)]
      change ψS ⟨y, mem_univ y⟩ = ψ y; rw [SmoothMap.ofContDiff_apply]
    rw [hInftySeminormFamily_apply, hInftySeminorm_apply, hext]
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hCslice_nn i)
      (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (hψ_eLp i)).trans ?_
    have hCi : Cslice i ≤ Cmax :=
      Finset.le_sup' Cslice (Finset.mem_range.mpr (Nat.lt_succ_of_le hiK))
    have hs1 : hInftySeminorm ℝ μ (openStrip E T) F (i + n) h ≤
        hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h :=
      hInftySeminorm_le_hInftySobolevSeminorm ℝ μ (openStrip E T) F (by omega) h
    have hs2 : hInftySeminorm ℝ μ (openStrip E T) F (i + n + 1) h ≤
        hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h :=
      hInftySeminorm_le_hInftySobolevSeminorm ℝ μ (openStrip E T) F (by omega) h
    calc Cslice i * (hInftySeminorm ℝ μ (openStrip E T) F (i + n) h +
            hInftySeminorm ℝ μ (openStrip E T) F (i + n + 1) h)
        ≤ Cmax * (hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h +
            hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h) := by
          gcongr
      _ = (2 * Cmax) * hInftySobolevSeminorm ℝ μ (openStrip E T) F (K + n + 1) h := by ring
  exact hpt_le.trans (hψ_top.trans ((mul_le_mul_of_nonneg_left hsup_le c₀_top.coe_nonneg).trans_eq
    (mul_assoc _ _ _).symm))

/-- Canonical `ℝ`-linear Sobolev embedding `H^∞(Ω_T; F) →ₗ[ℝ] W^{∞,∞}(Ω_T; F)` on open time-space
strips `Ω_T = E × (0, T)` with `T > 0` and any additive Haar measure `μ` on `E × ℝ`. -/
def HInfty.toWInftyOpenStrip {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {T : ℝ} (hT : 0 < T)
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HInfty μ (openStrip E T) F →ₗ[ℝ] WInfty μ (openStrip E T) F where
  toFun h := ⟨h.toSmoothMap, fun n ↦ by
    obtain ⟨N, C, hC0, hbd⟩ := exists_hInftyOpenStrip_bound (E := E) (F := F) hT μ n
    have hcont : ContinuousOn (iteratedFDeriv ℝ n h.toSmoothMap.extend) (openStrip E T) :=
      ContinuousOn.continuousOn_iteratedFDeriv (k := n) h.toSmoothMap.contDiffOn_extend
        (openStrip E T).isOpen (mod_cast le_top)
    refine memLp_top_of_bound (hcont.aestronglyMeasurable (openStrip E T).isOpen.measurableSet)
      (C * hInftySobolevSeminorm ℝ μ (openStrip E T) F N h) ?_
    refine (ae_restrict_iff' (openStrip E T).isOpen.measurableSet).mpr (ae_of_all _ fun p hp ↦ ?_)
    rw [← h.extend_def]; exact hbd h p hp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem HInfty.toWInftyOpenStrip_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {T : ℝ} (hT : 0 < T)
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : HInfty μ (openStrip E T) F) (x : openStrip E T) :
    HInfty.toWInftyOpenStrip hT μ F h x = h x := by
  unfold HInfty.toWInftyOpenStrip; rfl

@[simp]
theorem HInfty.toSmoothMap_toWInftyOpenStrip {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : HInfty μ (openStrip E T) F) :
    (HInfty.toWInftyOpenStrip hT μ F h).toSmoothMap = h.toSmoothMap := by
  unfold HInfty.toWInftyOpenStrip; rfl

/-- `Colombeau.HInfty.toWInftyOpenStrip` is seminorm-bounded from `hInftySeminormFamily` to
`wInftySeminormFamily`. -/
theorem HInfty.toWInftyOpenStrip_isBounded {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {T : ℝ} (hT : 0 < T) (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Seminorm.IsBounded
      (hInftySeminormFamily ℝ μ (openStrip E T) F)
      (wInftySeminormFamily ℝ μ (openStrip E T) F)
      (HInfty.toWInftyOpenStrip hT μ F) := by
  intro n
  obtain ⟨N, C, hC0, hbd⟩ := exists_hInftyOpenStrip_bound (E := E) (F := F) hT μ n
  let c : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨Finset.range (N + 1), c, Seminorm.le_def.mpr fun h ↦ ?_⟩
  rw [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
    wInftySeminormFamily_apply, wInftySeminorm_apply]
  have hext : (HInfty.toWInftyOpenStrip hT μ F h).extend = h.extend := by
    rw [WInfty.extend_def, HInfty.extend_def, HInfty.toSmoothMap_toWInftyOpenStrip]
  rw [hext]
  have hcont : ContinuousOn (iteratedFDeriv ℝ n h.extend) (openStrip E T) :=
    ContinuousOn.continuousOn_iteratedFDeriv (k := n) h.contDiffOn_extend
      (openStrip E T).isOpen (mod_cast le_top)
  have hle := eLpNorm_le_of_ae_bound (μ := μ.restrict (openStrip E T)) (p := ⊤)
    (hcont.aestronglyMeasurable (openStrip E T).isOpen.measurableSet)
    ((ae_restrict_iff' (openStrip E T).isOpen.measurableSet).mpr <|
      ae_of_all _ fun p hp ↦ hbd h p hp)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (apply_nonneg _ _)) hle).trans_eq ?_
  rw [hInftySobolevSeminorm_def, Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
  simp only [hInftySeminormFamily_apply]
  rfl

/-- Canonical `ℝ`-linear Sobolev embedding `G_2(Ω_T; F) →ₗ[ℝ] G_∞(Ω_T; F)` on open time-space
strips `Ω_T = E × (0, T)` with `T > 0`. -/
def GTwo.toGInftyOpenStrip {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {T : ℝ} (hT : 0 < T)
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    GTwo ℝ μ (openStrip E T) F →ₗ[ℝ] GInfty ℝ μ (openStrip E T) F :=
  liftLinear (HInfty.toWInftyOpenStrip hT μ F) (HInfty.toWInftyOpenStrip_isBounded hT μ F)

/-- Every derivative `iteratedFDeriv ℝ n h.extend` of `h : HInfty μ (openStrip E T) F` extends
uniquely to a continuous (and Lipschitz) map on the closed strip `E × [0, T]` agreeing with
`iteratedFDeriv ℝ n h.extend` on `E × (0, T)`. -/
theorem HInfty.exists_continuousOn_closure_iteratedFDeriv_openStrip {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} (hT : 0 < T) {μ : Measure (E × ℝ)} [μ.IsAddHaarMeasure]
    (h : HInfty μ (openStrip E T) F) (n : ℕ) :
    ∃ g : E × ℝ → ((E × ℝ) [×n]→L[ℝ] F),
      ContinuousOn g (Set.univ ×ˢ Set.Icc 0 T) ∧
      LipschitzOnWith
        ⟨wInftySeminorm ℝ μ (openStrip E T) F (n + 1) (HInfty.toWInftyOpenStrip hT μ F h),
          apply_nonneg _ _⟩
        g (Set.univ ×ˢ Set.Icc 0 T) ∧
      EqOn g (iteratedFDeriv ℝ n h.extend) (openStrip E T : Set (E × ℝ)) ∧
      ∀ g' : E × ℝ → ((E × ℝ) [×n]→L[ℝ] F),
        ContinuousOn g' (Set.univ ×ˢ Set.Icc 0 T) →
        EqOn g' (iteratedFDeriv ℝ n h.extend) (openStrip E T : Set (E × ℝ)) →
        EqOn g' g (Set.univ ×ˢ Set.Icc 0 T) := by
  have hext : (HInfty.toWInftyOpenStrip hT μ F h).extend = h.extend := by
    rw [WInfty.extend_def, HInfty.extend_def, HInfty.toSmoothMap_toWInftyOpenStrip]
  simpa only [hext] using
    WInfty.exists_continuousOn_closure_iteratedFDeriv_openStrip hT
      (HInfty.toWInftyOpenStrip hT μ F h) n

end OpenStripEmbedding

/-! ### Young Convolution Embeddings `L^p ↪ G_∞` and `L^2 ↪ G_2` -/

section YoungConvolutionEmbeddings

private def convBilinRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip

private def convBilinRightDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    F →L[ℝ] (E [×n]→L[ℝ] ℝ) →L[ℝ] (E [×n]→L[ℝ] F) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ E) ℝ F).comp
    (convBilinRight (F := F))

private lemma opNorm_convBilinRightDeriv_le_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    ‖convBilinRightDeriv (E := E) (F := F) n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  change ‖M m • v‖ ≤ (1 * ‖v‖ * ‖M‖) * ∏ i, ‖m i‖
  rw [norm_smul, one_mul, mul_assoc, mul_comm ‖v‖ (‖M‖ * ∏ i, ‖m i‖)]
  exact mul_le_mul_of_nonneg_right (M.le_opNorm m) (norm_nonneg v)

private lemma eLpNorm_iteratedFDeriv_mollifyKernel_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ) (q : ℝ≥0∞)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) q μ ≤
      ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) *
        (ENNReal.ofReal (ε ^ Module.finrank ℝ E)) ^ (1 / q).toReal *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by
  let d : ℕ := Module.finrank ℝ E
  let S : E →L[ℝ] E := ε⁻¹ • ContinuousLinearMap.id ℝ E
  have hS_norm : ‖S‖ ≤ ε⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hε).le
    fun x ↦ by simp [S, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
  have hmoll_eq : (mollifyKernel ρ ε : E → ℝ) = (ε⁻¹ ^ d) • ((ρ : E → ℝ) ∘ S) := by
    ext x; simp [mollifyKernel_apply_pos ρ hε, S, d]
  have hpt : ∀ x : E, ‖iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ) x‖ ≤
      ε⁻¹ ^ (d + n) * ‖iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)‖ := fun x ↦ by
    rw [hmoll_eq, iteratedFDeriv_const_smul_apply
      (((ρ.contDiff.comp S.contDiff).of_le (mod_cast le_top)).contDiffAt),
      norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_pos.mpr hε).le _),
      S.iteratedFDeriv_comp_right (ρ.contDiff.of_le (mod_cast le_top)) x le_rfl]
    refine (mul_le_mul_of_nonneg_left
      ((iteratedFDeriv ℝ n (ρ : E → ℝ) (S x)).norm_compContinuousLinearMap_le _)
      (pow_nonneg (inv_pos.mpr hε).le _)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ‖S‖ ^ n ≤ ε⁻¹ ^ n := pow_le_pow_left₀ (norm_nonneg _) hS_norm n
    calc ε⁻¹ ^ d * (‖iteratedFDeriv ℝ n (ρ : E → ℝ) (S x)‖ * ‖S‖ ^ n)
        ≤ ε⁻¹ ^ d * (‖iteratedFDeriv ℝ n (ρ : E → ℝ) (S x)‖ * ε⁻¹ ^ n) := by gcongr
      _ = ε⁻¹ ^ (d + n) * ‖iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)‖ := by
          rw [pow_add]; simp [S]; ring
  have hcont_moll : Continuous (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) :=
    (mollifyKernel ρ ε).contDiff.continuous_iteratedFDeriv (by simp)
  have hcont_ρ : Continuous (iteratedFDeriv ℝ n (ρ : E → ℝ)) :=
    ρ.contDiff.continuous_iteratedFDeriv (by simp)
  have h1 : eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) q μ ≤
      ENNReal.ofReal (ε⁻¹ ^ (d + n)) *
        eLpNorm (fun x : E ↦ iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)) q μ := by
    refine (eLpNorm_mono_real hcont_moll.aestronglyMeasurable hpt).trans_eq ?_
    have hsm : (fun x : E ↦ ε⁻¹ ^ (d + n) * ‖iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)‖) =
        (ε⁻¹ ^ (d + n)) • fun x : E ↦ ‖iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)‖ := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (pow_nonneg (inv_pos.mpr hε).le _),
      eLpNorm_norm (fun x : E ↦ iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x))
        (hcont_ρ.comp (continuous_const.smul continuous_id)).aestronglyMeasurable]
  have hmap : eLpNorm (fun x : E ↦ iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)) q μ =
      eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q (Measure.map (ε⁻¹ • ·) μ) :=
    (eLpNorm_map_measure hcont_ρ.aestronglyMeasurable
      (continuous_const.smul continuous_id).aemeasurable).symm
  have hsmul_meas : Measure.map (ε⁻¹ • ·) μ = ENNReal.ofReal (ε ^ d) • μ := by
    rw [Measure.map_addHaar_smul μ (inv_ne_zero hε.ne'), ← inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg hε.le _)]
  have h2 : eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q (Measure.map (ε⁻¹ • ·) μ) ≤
      (ENNReal.ofReal (ε ^ d)) ^ (1 / q).toReal *
        eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by
    rw [hsmul_meas]
    exact (eLpNorm_smul_measure_le _ _ q μ).trans_eq (by simp [smul_eq_mul])
  calc eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) q μ
      ≤ ENNReal.ofReal (ε⁻¹ ^ (d + n)) *
          eLpNorm (fun x : E ↦ iteratedFDeriv ℝ n (ρ : E → ℝ) (ε⁻¹ • x)) q μ := h1
    _ = ENNReal.ofReal (ε⁻¹ ^ (d + n)) *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q (Measure.map (ε⁻¹ • ·) μ) := by rw [hmap]
    _ ≤ ENNReal.ofReal (ε⁻¹ ^ (d + n)) * ((ENNReal.ofReal (ε ^ d)) ^ (1 / q).toReal *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ) := by gcongr
    _ = ENNReal.ofReal (ε⁻¹ ^ (d + n)) * (ENNReal.ofReal (ε ^ d)) ^ (1 / q).toReal *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by rw [mul_assoc]

private lemma eLpNorm_iteratedFDeriv_mollifyKernel_le_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ) (q : ℝ≥0∞)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) q μ ≤
      ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) *
        eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by
  have h1 := eLpNorm_iteratedFDeriv_mollifyKernel_le μ ρ n q hε.1
  have hpow_le : ε ^ Module.finrank ℝ E ≤ 1 := pow_le_one₀ hε.1.le hε.2
  have hrpow_le : (ENNReal.ofReal (ε ^ Module.finrank ℝ E)) ^ (1 / q).toReal ≤ 1 :=
    ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr hpow_le) ENNReal.toReal_nonneg
  calc eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) q μ
      ≤ ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) *
          (ENNReal.ofReal (ε ^ Module.finrank ℝ E)) ^ (1 / q).toReal *
            eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := h1
    _ ≤ ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) * 1 *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by gcongr
    _ = ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) q μ := by rw [mul_one]

private lemma eLpNorm_one_iteratedFDeriv_mollifyKernel_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) 1 μ ≤
      ENNReal.ofReal (ε⁻¹ ^ n) * eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ := by
  have h1 := eLpNorm_iteratedFDeriv_mollifyKernel_le μ ρ n 1 hε
  simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one] at h1
  refine h1.trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hε).le _), pow_add, mul_right_comm,
    ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]

private def mollifyLpSmoothMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ) (ε : ℝ) :
    SmoothMap (⊤ : Opens E) F :=
  if _hε : ε ∈ Ioc (0 : ℝ) 1 then
    SmoothMap.ofContDiff
      ((mollifyKernel ρ ε : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → F))
      (by
        rw [← convolution_flip]
        exact (mollifyKernel ρ ε).hasCompactSupport.contDiff_convolution_right
          (convBilinRight (F := F)) ((Lp.memLp f).locallyIntegrable hp)
          (mollifyKernel ρ ε).contDiff)
  else 0

private lemma mollifyLpSmoothMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (x : (⊤ : Opens E)) :
    mollifyLpSmoothMap μ F hp ρ f ε x =
      ((mollifyKernel ρ ε : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → F)) x.1 := by
  dsimp only [mollifyLpSmoothMap]
  rw [dite_eq_left hε, SmoothMap.ofContDiff_apply]

private lemma mollifyLpSmoothMap_extend_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (mollifyLpSmoothMap μ F hp ρ f ε).extend =
      (mollifyKernel ρ ε : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → F) := by
  ext x
  rw [(mollifyLpSmoothMap μ F hp ρ f ε).extend_apply_of_mem (mem_univ x),
    mollifyLpSmoothMap_apply μ F hp ρ f hε ⟨x, mem_univ x⟩]

private lemma mollifyLpSmoothMap_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f g : Lp F p μ) (ε : ℝ) :
    mollifyLpSmoothMap μ F hp ρ (f + g) ε =
      mollifyLpSmoothMap μ F hp ρ f ε + mollifyLpSmoothMap μ F hp ρ g ε := by
  by_cases hε : ε ∈ Ioc (0 : ℝ) 1
  · refine SmoothMap.ext fun x ↦ ?_
    rw [← SmoothMap.extend_apply_of_mem (mollifyLpSmoothMap μ F hp ρ f ε +
        mollifyLpSmoothMap μ F hp ρ g ε) x.2, SmoothMap.extend_add, Pi.add_apply,
      SmoothMap.extend_apply_of_mem _ x.2, SmoothMap.extend_apply_of_mem _ x.2]
    change mollifyLpSmoothMap μ F hp ρ (f + g) ε x =
      mollifyLpSmoothMap μ F hp ρ f ε x + mollifyLpSmoothMap μ F hp ρ g ε x
    rw [mollifyLpSmoothMap_apply μ F hp ρ (f + g) hε x,
      mollifyLpSmoothMap_apply μ F hp ρ f hε x, mollifyLpSmoothMap_apply μ F hp ρ g hε x,
      convolution_def, convolution_def, convolution_def]
    have hf_int : Integrable (fun t ↦ (mollifyKernel ρ ε t) • (f : E → F) (x.1 - t)) μ :=
      (mollifyKernel ρ ε).hasCompactSupport.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyKernel ρ ε).continuous
        ((Lp.memLp f).locallyIntegrable hp) x.1
    have hg_int : Integrable (fun t ↦ (mollifyKernel ρ ε t) • (g : E → F) (x.1 - t)) μ :=
      (mollifyKernel ρ ε).hasCompactSupport.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollifyKernel ρ ε).continuous
        ((Lp.memLp g).locallyIntegrable hp) x.1
    have hae : (fun t ↦ (mollifyKernel ρ ε t) • (⇑(f + g)) (x.1 - t)) =ᵐ[μ]
        fun t ↦ (mollifyKernel ρ ε t) • (f : E → F) (x.1 - t) +
          (mollifyKernel ρ ε t) • (g : E → F) (x.1 - t) := by
      filter_upwards [(Measure.measurePreserving_sub_left μ x.1).quasiMeasurePreserving.ae
        (Lp.coeFn_add f g)] with t ht
      rw [ht, Pi.add_apply, smul_add]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [integral_congr_ae hae, integral_add hf_int hg_int]
  · simp [mollifyLpSmoothMap, hε]

private lemma mollifyLpSmoothMap_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (c : ℝ) (f : Lp F p μ) (ε : ℝ) :
    mollifyLpSmoothMap μ F hp ρ (c • f) ε = c • mollifyLpSmoothMap μ F hp ρ f ε := by
  by_cases hε : ε ∈ Ioc (0 : ℝ) 1
  · refine SmoothMap.ext fun x ↦ ?_
    rw [← SmoothMap.extend_apply_of_mem (c • mollifyLpSmoothMap μ F hp ρ f ε) x.2,
      SmoothMap.extend_smul, Pi.smul_apply, SmoothMap.extend_apply_of_mem _ x.2]
    change mollifyLpSmoothMap μ F hp ρ (c • f) ε x = c • mollifyLpSmoothMap μ F hp ρ f ε x
    rw [mollifyLpSmoothMap_apply μ F hp ρ (c • f) hε x,
      mollifyLpSmoothMap_apply μ F hp ρ f hε x, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left μ x.1).quasiMeasurePreserving.ae
      (Lp.coeFn_smul c f)] with t ht
    change (mollifyKernel ρ ε t) • (⇑(c • f)) (x.1 - t) = _
    rw [ht, Pi.smul_apply, smul_comm c]
  · simp [mollifyLpSmoothMap, hε]

private lemma mollifyLp_memLp_top_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ) (ε : ℝ) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F hp ρ f ε).extend) ⊤
        (μ.restrict (⊤ : Opens E)) ∧
      ((hε : ε ∈ Ioc (0 : ℝ) 1) →
        eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F hp ρ f ε).extend) ⊤
            (μ.restrict (⊤ : Opens E)) ≤
          ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n) * ‖f‖) *
            eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ) := by
  by_cases hε : ε ∈ Ioc (0 : ℝ) 1
  · have hq : p.HolderConjugate (ENNReal.conjExponent p) :=
      ENNReal.HolderConjugate.conjExponent hp
    have hq1 : 1 ≤ ENNReal.conjExponent p := hq.symm.one_le
    have hinv : p⁻¹ + (ENNReal.conjExponent p)⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
      simp [hq.inv_add_inv_eq_one]
    have hext : iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F hp ρ f ε).extend =
        (f : E → F) ⋆[convBilinRightDeriv (E := E) (F := F) n, μ]
          iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ) := by
      rw [mollifyLpSmoothMap_extend_eq μ F hp ρ f hε, ← convolution_flip]
      exact (mollifyKernel ρ ε).hasCompactSupport.iteratedFDeriv_convolution_right
        (convBilinRight (F := F)) ((Lp.memLp f).locallyIntegrable hp)
        (mollifyKernel ρ ε).contDiff (mod_cast le_top)
    have hbd : eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F hp ρ f ε).extend) ⊤
        (μ.restrict (⊤ : Opens E)) ≤
        ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n) * ‖f‖) *
          eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ := by
      rw [Opens.coe_top, Measure.restrict_univ, hext]
      have hyoung := eLpNorm_convolution_le_of_inv_add_inv_eq
        (convBilinRightDeriv (E := E) (F := F) n) hp hq1 hinv
        (Lp.memLp f).aestronglyMeasurable
        ((mollifyKernel ρ ε).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      have hL : ‖convBilinRightDeriv (E := E) (F := F) n‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (opNorm_convBilinRightDeriv_le_one n)
      have hf_norm : eLpNorm (f : E → F) p μ = ENNReal.ofReal ‖f‖ := by
        rw [← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top, ← Lp.norm_def]
      have hker := eLpNorm_iteratedFDeriv_mollifyKernel_le_Ioc μ ρ n (ENNReal.conjExponent p) hε
      calc eLpNorm ((f : E → F) ⋆[convBilinRightDeriv (E := E) (F := F) n, μ]
              iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) ⊤ μ
          ≤ 1 * ENNReal.ofReal ‖f‖ *
              (ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n)) *
                eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ) := by
            rw [← hf_norm]; exact hyoung.trans (by gcongr)
        _ = ENNReal.ofReal (ε⁻¹ ^ (Module.finrank ℝ E + n) * ‖f‖) *
              eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ := by
            rw [one_mul, ← mul_assoc, ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hε.1).le _),
              mul_comm (ENNReal.ofReal ‖f‖)]
    have hρ_mem : MemLp (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ :=
      (ρ.contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
        (ρ.hasCompactSupport.iteratedFDeriv n)
    have htop_lt : eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F hp ρ f ε).extend) ⊤
        (μ.restrict (⊤ : Opens E)) < ⊤ :=
      hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ_mem.eLpNorm_lt_top)
    exact ⟨htop_lt, fun _ ↦ hbd⟩
  · have h0 : mollifyLpSmoothMap μ F hp ρ f ε = 0 := by simp [mollifyLpSmoothMap, hε]
    rw [h0, SmoothMap.extend_zero, iteratedFDeriv_zero]
    exact ⟨MemLp.zero, fun h ↦ absurd h hε⟩

private def mollifyLpWInftyNet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ) (ε : ℝ) :
    WInfty μ (⊤ : Opens E) F :=
  ⟨mollifyLpSmoothMap μ F hp ρ f ε,
    fun n ↦ (mollifyLp_memLp_top_iteratedFDeriv μ F hp ρ f ε n).1⟩

private lemma mollifyLpWInftyNet_moderate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F p μ) :
    IsModerate (wInftySeminormFamily ℝ μ (⊤ : Opens E) F) (mollifyLpWInftyNet μ F hp ρ f) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [isModerate_iff]
  intro n
  have hρ_mem : MemLp (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ :=
    (ρ.contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
      (ρ.hasCompactSupport.iteratedFDeriv n)
  let Cρ : ℝ := (eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ).toReal
  have hCρ_nn : 0 ≤ Cρ := ENNReal.toReal_nonneg
  let C : ℝ := ‖f‖ * Cρ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg f) hCρ_nn) zero_lt_one
  refine ⟨Module.finrank ℝ E + n, C, hC, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
  rw [wInftySeminormFamily_apply, wInftySeminorm_apply, WInfty.extend_def]
  have hle := (mollifyLp_memLp_top_iteratedFDeriv μ F hp ρ f ε n).2 hε
  have hρ_eq : eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) (ENNReal.conjExponent p) μ =
      ENNReal.ofReal Cρ := (ENNReal.ofReal_toReal hρ_mem.eLpNorm_ne_top).symm
  rw [hρ_eq, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (inv_pos.mpr hε.1).le _)
    (norm_nonneg f))] at hle
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (pow_nonneg (inv_pos.mpr hε.1).le _) (norm_nonneg f)) hCρ_nn)
    hle).trans ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  have heps : 0 ≤ ε⁻¹ ^ (Module.finrank ℝ E + n) := pow_nonneg (inv_pos.mpr hε.1).le _
  calc (ε⁻¹ ^ (Module.finrank ℝ E + n) * ‖f‖) * Cρ
      = (‖f‖ * Cρ) * ε⁻¹ ^ (Module.finrank ℝ E + n) := by ring
    _ ≤ C * ε⁻¹ ^ (Module.finrank ℝ E + n) := by gcongr; linarith

/-- Canonical `ℝ`-linear Young convolution embedding `Lp F p μ →ₗ[ℝ] G_∞(E; F)` for `1 ≤ p ≤ ∞`
via mollification with `mollifyKernel ρ ε`. -/
def embedLpToGInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    Lp F p μ →ₗ[ℝ] GInfty ℝ μ (⊤ : Opens E) F where
  toFun f := mk (mollifyLpWInftyNet μ F hp ρ f) (mollifyLpWInftyNet_moderate μ F hp ρ f)
  map_add' f g := by
    rw [← mk_add]
    congr 1; ext1 ε
    exact WInfty.toSmoothMap_injective (mollifyLpSmoothMap_add μ F hp ρ f g ε)
  map_smul' c f := by
    rw [RingHom.id_apply, ← mk_smul]
    congr 1; ext1 ε
    exact WInfty.toSmoothMap_injective (mollifyLpSmoothMap_smul μ F hp ρ c f ε)

private lemma mollifyL2_memLp_two_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F 2 μ) (ε : ℝ) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend) 2
        (μ.restrict (⊤ : Opens E)) ∧
      ((hε : ε ∈ Ioc (0 : ℝ) 1) →
        eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend) 2
            (μ.restrict (⊤ : Opens E)) ≤
          ENNReal.ofReal (ε⁻¹ ^ n * ‖f‖) *
            eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ) := by
  by_cases hε : ε ∈ Ioc (0 : ℝ) 1
  · let Lflip := (convBilinRightDeriv (E := E) (F := F) n).flip
    have hext0 : iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend =
        (f : E → F) ⋆[convBilinRightDeriv (E := E) (F := F) n, μ]
          iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ) := by
      rw [mollifyLpSmoothMap_extend_eq μ F one_le_two ρ f hε, ← convolution_flip]
      exact (mollifyKernel ρ ε).hasCompactSupport.iteratedFDeriv_convolution_right
        (convBilinRight (F := F)) ((Lp.memLp f).locallyIntegrable one_le_two)
        (mollifyKernel ρ ε).contDiff (mod_cast le_top)
    have hext : iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend =
        (iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) ⋆[Lflip, μ] (f : E → F) := by
      rw [hext0]; exact (convolution_flip (convBilinRightDeriv (E := E) (F := F) n) (μ := μ)).symm
    have hbd : eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend) 2
        (μ.restrict (⊤ : Opens E)) ≤
        ENNReal.ofReal (ε⁻¹ ^ n * ‖f‖) * eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ := by
      rw [Opens.coe_top, Measure.restrict_univ, hext]
      have hyoung := eLpNorm_convolution_le Lflip
        ((mollifyKernel ρ ε).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (Lp.memLp f).aestronglyMeasurable one_le_two
      have hL : ‖Lflip‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          ((ContinuousLinearMap.opNorm_flip _).le.trans (opNorm_convBilinRightDeriv_le_one n))
      have hf_norm : eLpNorm (f : E → F) 2 μ = ENNReal.ofReal ‖f‖ := by
        rw [← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top, ← Lp.norm_def]
      have hker := eLpNorm_one_iteratedFDeriv_mollifyKernel_le μ ρ n hε.1
      calc eLpNorm ((iteratedFDeriv ℝ n (mollifyKernel ρ ε : E → ℝ)) ⋆[Lflip, μ] (f : E → F)) 2 μ
          ≤ 1 * (ENNReal.ofReal (ε⁻¹ ^ n) * eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ) *
              ENNReal.ofReal ‖f‖ := by
            rw [← hf_norm]; exact hyoung.trans (by gcongr)
        _ = ENNReal.ofReal (ε⁻¹ ^ n * ‖f‖) * eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ := by
            rw [one_mul, ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hε.1).le _)]
            ring
    have hρ_mem : MemLp (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ :=
      (ρ.contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
        (ρ.hasCompactSupport.iteratedFDeriv n)
    have hlt : eLpNorm (iteratedFDeriv ℝ n (mollifyLpSmoothMap μ F one_le_two ρ f ε).extend) 2
        (μ.restrict (⊤ : Opens E)) < ⊤ :=
      hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ_mem.eLpNorm_lt_top)
    exact ⟨hlt, fun _ ↦ hbd⟩
  · have h0 : mollifyLpSmoothMap μ F one_le_two ρ f ε = 0 := by simp [mollifyLpSmoothMap, hε]
    rw [h0, SmoothMap.extend_zero, iteratedFDeriv_zero]
    exact ⟨MemLp.zero, fun h ↦ absurd h hε⟩

private def mollifyL2HInftyNet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F 2 μ) (ε : ℝ) :
    HInfty μ (⊤ : Opens E) F :=
  ⟨mollifyLpSmoothMap μ F one_le_two ρ f ε,
    fun n ↦ (mollifyL2_memLp_two_iteratedFDeriv μ F ρ f ε n).1⟩

private lemma mollifyL2HInftyNet_moderate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) (f : Lp F 2 μ) :
    IsModerate (hInftySeminormFamily ℝ μ (⊤ : Opens E) F) (mollifyL2HInftyNet μ F ρ f) := by
  rw [isModerate_iff]
  intro n
  have hρ_mem : MemLp (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ :=
    (ρ.contDiff.continuous_iteratedFDeriv (by simp)).memLp_of_hasCompactSupport
      (ρ.hasCompactSupport.iteratedFDeriv n)
  let Cρ : ℝ := (eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ).toReal
  have hCρ_nn : 0 ≤ Cρ := ENNReal.toReal_nonneg
  let C : ℝ := ‖f‖ * Cρ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg f) hCρ_nn) zero_lt_one
  refine ⟨n, C, hC, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
  rw [hInftySeminormFamily_apply, hInftySeminorm_apply, HInfty.extend_def]
  have hle := (mollifyL2_memLp_two_iteratedFDeriv μ F ρ f ε n).2 hε
  have hρ_eq : eLpNorm (iteratedFDeriv ℝ n (ρ : E → ℝ)) 1 μ = ENNReal.ofReal Cρ :=
    (ENNReal.ofReal_toReal hρ_mem.eLpNorm_ne_top).symm
  rw [hρ_eq, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (inv_pos.mpr hε.1).le _)
    (norm_nonneg f))] at hle
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (pow_nonneg (inv_pos.mpr hε.1).le _) (norm_nonneg f)) hCρ_nn)
    hle).trans ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  have heps : 0 ≤ ε⁻¹ ^ n := pow_nonneg (inv_pos.mpr hε.1).le _
  calc (ε⁻¹ ^ n * ‖f‖) * Cρ = (‖f‖ * Cρ) * ε⁻¹ ^ n := by ring
    _ ≤ C * ε⁻¹ ^ n := by gcongr; linarith

/-- Canonical `ℝ`-linear Young convolution embedding `Lp F 2 μ →ₗ[ℝ] G_2(E; F)` via mollification
with `mollifyKernel ρ ε`. -/
def embedL2ToGTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : 𝓓((⊤ : Opens E), ℝ)) :
    Lp F 2 μ →ₗ[ℝ] GTwo ℝ μ (⊤ : Opens E) F where
  toFun f := mk (mollifyL2HInftyNet μ F ρ f) (mollifyL2HInftyNet_moderate μ F ρ f)
  map_add' f g := by
    rw [← mk_add]
    congr 1; ext1 ε
    exact HInfty.toSmoothMap_injective (mollifyLpSmoothMap_add μ F one_le_two ρ f g ε)
  map_smul' c f := by
    rw [RingHom.id_apply, ← mk_smul]
    congr 1; ext1 ε
    exact HInfty.toSmoothMap_injective (mollifyLpSmoothMap_smul μ F one_le_two ρ c f ε)

private lemma tendsto_integral_smul_mollifyKernel_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ρ : 𝓓((⊤ : Opens E), ℝ)) (hρ : ∫ z, ρ z ∂μ = 1)
    (f : Lp F p μ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto
      (fun ε ↦ ∫ x, φ x • (mollifyLpSmoothMap μ F hp ρ f ε).extend x ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤ φ)) := by
  by_cases hF : CompleteSpace F
  swap
  · have hzero_lhs : (fun ε ↦ ∫ x, φ x • (mollifyLpSmoothMap μ F hp ρ f ε).extend x ∂μ) =
        fun _ ↦ (0 : F) := by
      ext ε; exact integral_of_not_completeSpace hF
    have hzero_rhs : Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤ φ = 0 := by
      rw [Distribution.ofFun_apply (((Lp.memLp f).locallyIntegrable hp).locallyIntegrableOn _)]
      exact integral_of_not_completeSpace hF
    rw [hzero_lhs, hzero_rhs]
    exact tendsto_const_nhds
  have : CompleteSpace F := hF
  have hf_loc : LocallyIntegrable (f : E → F) μ := (Lp.memLp f).locallyIntegrable hp
  have hofFun : Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤ φ =
      ∫ y, φ y • (f : E → F) y ∂μ :=
    Distribution.ofFun_apply (hf_loc.locallyIntegrableOn _)
  rw [hofFun]
  obtain ⟨R₀, hR₀⟩ := ρ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hρ_sub : tsupport (ρ : E → ℝ) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  let K₀ : Set E := tsupport (φ : E → ℝ) + closedBall (0 : E) R
  have hK₀ : IsCompact K₀ := φ.hasCompactSupport.isCompact.add (isCompact_closedBall (0 : E) R)
  have hf_K₀ : IntegrableOn (fun y ↦ ‖(f : E → F) y‖) K₀ μ :=
    (hf_loc.integrableOn_isCompact hK₀).norm
  let I₀ : ℝ := ∫ y in K₀, ‖(f : E → F) y‖ ∂μ
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg hK₀.measurableSet fun _ _ ↦ norm_nonneg _
  let Cρ : ℝ := ∫ z, |ρ z| ∂μ
  have hCρ_nn : 0 ≤ Cρ := integral_nonneg fun _ ↦ abs_nonneg _
  have hρ_abs_int : Integrable (fun z ↦ |ρ z|) μ :=
    (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).abs
  have hconv_id : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫ x, φ x • (mollifyLpSmoothMap μ F hp ρ f ε).extend x ∂μ =
        ∫ z, ρ z • ∫ y, φ (y + ε • z) • (f : E → F) y ∂μ ∂μ := by
    intro ε hε
    let κ : 𝓓((⊤ : Opens E), ℝ) := mollifyKernel ρ ε
    have hconv_rew : ∫ x, φ x • (mollifyLpSmoothMap μ F hp ρ f ε).extend x ∂μ =
        ∫ x, φ x • ∫ t, κ t • (f : E → F) (x - t) ∂μ ∂μ := by
      rw [mollifyLpSmoothMap_extend_eq μ F hp ρ f hε]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, κ]
    rw [hconv_rew]
    let Fprod : E × E → F := fun q ↦ φ q.1 • (κ q.2 • (f : E → F) (q.1 - q.2))
    have hF_meas : AEStronglyMeasurable Fprod (μ.prod μ) := by
      have h1 : Continuous (fun q : E × E ↦ φ q.1 * κ q.2) :=
        (φ.continuous.comp continuous_fst).mul (κ.continuous.comp continuous_snd)
      have h2 : AEStronglyMeasurable (fun q : E × E ↦ (f : E → F) (q.1 - q.2)) (μ.prod μ) :=
        (Lp.memLp f).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub μ μ)
      refine (h1.aestronglyMeasurable.smul h2).congr (ae_of_all _ fun q ↦ ?_)
      simp [Fprod, mul_smul]
    let Kκ : Set E := tsupport (κ : E → ℝ)
    let Kdiff : Set E := tsupport (φ : E → ℝ) - Kκ
    have hKdiff : IsCompact Kdiff := by
      dsimp only [Kdiff]; rw [sub_eq_add_neg]
      exact φ.hasCompactSupport.isCompact.add κ.hasCompactSupport.isCompact.neg
    have hf_diff : IntegrableOn (fun y ↦ ‖(f : E → F) y‖) Kdiff μ :=
      (hf_loc.integrableOn_isCompact hKdiff).norm
    let Mφ : ℝ := ‖(φ : BoundedContinuousFunction E ℝ)‖
    let Iκ : ℝ := Mφ * ∫ y in Kdiff, ‖(f : E → F) y‖ ∂μ
    have hslice_int : ∀ t : E, Integrable (fun x ↦ Fprod (x, t)) μ := fun t ↦ by
      have hft_loc : LocallyIntegrable (fun x ↦ (f : E → F) (x - t)) μ :=
        ((Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right μ t)).locallyIntegrable
          hp
      have hsm : Integrable (fun x ↦ φ x • (f : E → F) (x - t)) μ :=
        φ.integrable_smul (hft_loc.locallyIntegrableOn _)
      exact (hsm.smul (κ t)).congr (ae_of_all _ fun x ↦ by simp [Fprod, smul_comm (φ x)])
    have hnorm_bound : ∀ t : E, ‖∫ x, ‖Fprod (x, t)‖ ∂μ‖ ≤ |κ t| * Iκ := fun t ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases ht : t ∈ Kκ
      · have hpt_x : ∀ x : E,
            ‖Fprod (x, t)‖ ≤ |κ t| * (Mφ * Kdiff.indicator (fun y ↦ ‖(f : E → F) y‖) (x - t)) :=
          fun x ↦ by
          by_cases hx : x ∈ tsupport (φ : E → ℝ)
          · have hxt : x - t ∈ Kdiff := Set.sub_mem_sub hx ht
            dsimp only [Fprod]
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Set.indicator_of_mem hxt]
            have hφ_le : |φ x| ≤ Mφ := (φ : BoundedContinuousFunction E ℝ).norm_coe_le_norm x
            calc |φ x| * (|κ t| * ‖(f : E → F) (x - t)‖)
                = |κ t| * (|φ x| * ‖(f : E → F) (x - t)‖) := by ring
              _ ≤ |κ t| * (Mφ * ‖(f : E → F) (x - t)‖) := by gcongr
          · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp only [Fprod, hφ0, zero_smul, norm_zero]
            exact mul_nonneg (abs_nonneg _)
              (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
        have hint_rhs : Integrable (fun x : E ↦
            |κ t| * (Mφ * Kdiff.indicator (fun y ↦ ‖(f : E → F) y‖) (x - t))) μ :=
          (((hf_diff.integrable_indicator hKdiff.measurableSet).comp_sub_right t).const_mul
            Mφ).const_mul |κ t|
        calc ∫ x, ‖Fprod (x, t)‖ ∂μ
            ≤ ∫ x, |κ t| * (Mφ * Kdiff.indicator (fun y ↦ ‖(f : E → F) y‖) (x - t)) ∂μ :=
              integral_mono (hslice_int t).norm hint_rhs hpt_x
          _ = |κ t| * (Mφ * ∫ x, Kdiff.indicator (fun y ↦ ‖(f : E → F) y‖) (x - t) ∂μ) := by
              rw [integral_const_mul, integral_const_mul]
          _ = |κ t| * Iκ := by
              rw [integral_sub_right_eq_self (Kdiff.indicator fun y ↦ ‖(f : E → F) y‖) t,
                integral_indicator hKdiff.measurableSet]
      · have hκ0 : κ t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [Fprod, hκ0]
    have hF_int : Integrable Fprod (μ.prod μ) := by
      refine (integrable_prod_iff' hF_meas).mpr ⟨ae_of_all _ hslice_int, ?_⟩
      have hκ_int : Integrable (fun t ↦ |κ t| * Iκ) μ :=
        ((κ.continuous.integrable_of_hasCompactSupport κ.hasCompactSupport).abs).mul_const Iκ
      exact hκ_int.mono' hF_meas.norm.prod_swap.integral_prod_right' (ae_of_all _ hnorm_bound)
    have hswap : ∫ x, φ x • ∫ t, κ t • (f : E → F) (x - t) ∂μ ∂μ =
        ∫ t, κ t • ∫ x, φ x • (f : E → F) (x - t) ∂μ ∂μ := by
      calc ∫ x, φ x • ∫ t, κ t • (f : E → F) (x - t) ∂μ ∂μ
          = ∫ x, ∫ t, Fprod (x, t) ∂μ ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ (integral_smul (φ x) _).symm)
        _ = ∫ t, ∫ x, Fprod (x, t) ∂μ ∂μ := integral_integral_swap hF_int
        _ = ∫ t, κ t • ∫ x, φ x • (f : E → F) (x - t) ∂μ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            dsimp only; rw [← integral_smul]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only [Fprod]; rw [smul_comm (φ x) (κ t)]
    rw [hswap]
    have htr : ∀ t : E, ∫ x, φ x • (f : E → F) (x - t) ∂μ = ∫ y, φ (y + t) • (f : E → F) y ∂μ :=
      fun t ↦
        (integral_congr_ae (ae_of_all μ fun x ↦ by rw [sub_add_cancel])).symm.trans
          (integral_sub_right_eq_self (μ := μ) (fun y ↦ φ (y + t) • (f : E → F) y) t)
    simp_rw [htr]
    let g : E → F := fun t ↦ ∫ y, φ (y + t) • (f : E → F) y ∂μ
    have hκ_pos : ∀ t : E, κ t • g t =
        (ε⁻¹ ^ Module.finrank ℝ E) • (ρ (ε⁻¹ • t) • g (ε • (ε⁻¹ • t))) := fun t ↦ by
      rw [smul_smul, smul_inv_smul₀ hε.1.ne',
        show κ t = ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • t) from mollifyKernel_apply_pos ρ hε.1 t]
    rw [integral_congr_ae (ae_of_all μ hκ_pos)]
    rw [integral_smul,
      Measure.integral_comp_smul_of_nonneg μ (fun z ↦ ρ z • g (ε • z)) ε⁻¹
        (hR := (inv_pos.mpr hε.1).le),
      smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.1.ne')), one_smul]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hφ_uc : UniformContinuous (φ : E → ℝ) :=
    φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
  let denom : ℝ := 2 * (Cρ + 1) * (I₀ + 1)
  have hdenom_pos : 0 < denom := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hφ_uc (η / denom) (by positivity)
  let ε₀ : ℝ := min 1 (δ / (2 * (R + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨ε₀, hε₀_pos, fun {ε} hε_pos hε_lt ↦ ?_⟩
  have hε_lt' : ε < ε₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
  have hε_Ioc : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε_lt'.le.trans (min_le_left _ _)⟩
  rw [dist_eq_norm, hconv_id ε hε_Ioc]
  have hrhs : ∫ y, φ y • (f : E → F) y ∂μ =
      ∫ z, ρ z • ∫ y, φ y • (f : E → F) y ∂μ ∂μ := by
    rw [integral_smul_const, hρ, one_smul]
  have hint1 : Integrable (fun z ↦ ρ z • ∫ y, φ (y + ε • z) • (f : E → F) y ∂μ) μ := by
    have hbd : ∀ z : E, ‖ρ z • ∫ y, φ (y + ε • z) • (f : E → F) y ∂μ‖ ≤
        |ρ z| * (‖(φ : BoundedContinuousFunction E ℝ)‖ * I₀) := fun z ↦ by
      by_cases hz : ρ z = 0
      · simp [hz]
      · have hzR : ‖z‖ ≤ R := by simpa using hρ_sub (subset_tsupport _ hz)
        have hint_y : Integrable (fun y ↦ φ (y + ε • z) • (f : E → F) y) μ := by
          let φz : 𝓓((⊤ : Opens E), ℝ) :=
            ⟨fun y ↦ φ (y + ε • z), φ.contDiff.comp (contDiff_id.add contDiff_const),
              φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (ε • z)), subset_univ _⟩
          exact φz.integrable_smul (hf_loc.locallyIntegrableOn _)
        have hsupp_y : ∀ y ∉ K₀, φ (y + ε • z) • (f : E → F) y = 0 := fun y hy ↦ by
          have hy_not : y + ε • z ∉ tsupport (φ : E → ℝ) := fun hmem ↦ hy <| by
            refine ⟨y + ε • z, hmem, -(ε • z), ?_, by abel_nf⟩
            rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
            exact (mul_le_mul hε_Ioc.2 hzR (norm_nonneg _) zero_le_one).trans_eq (one_mul R)
          simp [image_eq_zero_of_notMem_tsupport hy_not]
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_y.norm.integrableOn (hf_K₀.const_mul _)
          hK₀.measurableSet fun y _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((φ : BoundedContinuousFunction E ℝ).norm_coe_le_norm (y + ε • z)) (norm_nonneg _)
    have hcont_g : Continuous (fun z : E ↦ ∫ y, φ (y + ε • z) • (f : E → F) y ∂μ) := by
      refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
      let Mφ' : ℝ := ‖(φ : BoundedContinuousFunction E ℝ)‖
      let Kbig : Set E := tsupport (φ : E → ℝ) + closedBall 0 (ε * (‖z₀‖ + 1))
      have hKbig : IsCompact Kbig :=
        φ.hasCompactSupport.isCompact.add (isCompact_closedBall 0 _)
      have hbound : ∀ z ∈ ball z₀ 1, ∀ y : E,
          ‖φ (y + ε • z) • (f : E → F) y‖ ≤ Kbig.indicator (fun y ↦ Mφ' * ‖(f : E → F) y‖) y :=
        fun z hz y ↦ by
        by_cases hy : y ∈ Kbig
        · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((φ : BoundedContinuousFunction E ℝ).norm_coe_le_norm _) (norm_nonneg _)
        · have hy_not : y + ε • z ∉ tsupport (φ : E → ℝ) := fun hm ↦ hy <| by
            refine ⟨y + ε • z, hm, -(ε • z), ?_, by abel_nf⟩
            rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
            have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
              have : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
              linarith [norm_add_le (z - z₀) z₀, show ‖z‖ = ‖(z - z₀) + z₀‖ by abel_nf]
            exact mul_le_mul_of_nonneg_left hz_le hε_pos.le
          simp only [image_eq_zero_of_notMem_tsupport hy_not, zero_smul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) y
      refine continuousAt_of_dominated (F := fun z y ↦ φ (y + ε • z) • (f : E → F) y)
        (bound := Kbig.indicator (fun y ↦ Mφ' * ‖(f : E → F) y‖))
        (Eventually.of_forall fun z ↦ ?_) ?_ ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact ((φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.smul
          (Lp.memLp f).aestronglyMeasurable)
      · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
        exact ae_of_all _ fun y ↦ hbound z hz y
      · exact MeasureTheory.IntegrableOn.integrable_indicator
          ((hf_loc.integrableOn_isCompact hKbig).norm.const_mul Mφ') hKbig.measurableSet
      · exact ((φ.continuous.comp (continuous_const.add
          (continuous_const.smul continuous_id))).smul continuous_const).continuousAt
    exact (hρ_abs_int.mul_const _).mono'
      ((ρ.continuous.aestronglyMeasurable.smul hcont_g.aestronglyMeasurable))
      (ae_of_all _ hbd)
  have hint2 : Integrable (fun z ↦ ρ z • ∫ y, φ y • (f : E → F) y ∂μ) μ :=
    (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).smul_const _
  rw [hrhs, ← integral_sub hint1 hint2]
  have hpt_z : ∀ z : E,
      ‖ρ z • (∫ y, φ (y + ε • z) • (f : E → F) y ∂μ) -
          ρ z • (∫ y, φ y • (f : E → F) y ∂μ)‖ ≤
        |ρ z| * ((η / denom) * I₀) := fun z ↦ by
    by_cases hz : ρ z = 0
    · simp [hz]
    · have hzR : ‖z‖ ≤ R := by simpa using hρ_sub (subset_tsupport _ hz)
      have hi_y1 : Integrable (fun y ↦ φ (y + ε • z) • (f : E → F) y) μ := by
        let φz : 𝓓((⊤ : Opens E), ℝ) :=
          ⟨fun y ↦ φ (y + ε • z), φ.contDiff.comp (contDiff_id.add contDiff_const),
            φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (ε • z)), subset_univ _⟩
        exact φz.integrable_smul (hf_loc.locallyIntegrableOn _)
      have hi_y2 : Integrable (fun y ↦ φ y • (f : E → F) y) μ :=
        φ.integrable_smul (hf_loc.locallyIntegrableOn _)
      rw [← smul_sub, ← integral_sub hi_y1 hi_y2, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsupp : ∀ y ∉ K₀,
          φ (y + ε • z) • (f : E → F) y - φ y • (f : E → F) y = 0 := fun y hy ↦ by
        have hy1 : y ∉ tsupport (φ : E → ℝ) := fun hm ↦
          hy ⟨y, hm, 0, mem_closedBall_self hR_nn, add_zero y⟩
        have hy2 : y + ε • z ∉ tsupport (φ : E → ℝ) := fun hm ↦ hy <| by
          refine ⟨y + ε • z, hm, -(ε • z), ?_, by abel_nf⟩
          rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
          exact mul_le_mul hε_Ioc.2 hzR (norm_nonneg _) zero_le_one |>.trans_eq (one_mul R)
        simp [image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hi_y1.sub hi_y2).norm.integrableOn (hf_K₀.const_mul _)
        hK₀.measurableSet fun y _ ↦ ?_
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hdist : dist (y + ε • z) y < δ := by
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        calc ε * ‖z‖ ≤ (δ / (2 * (R + 1))) * R :=
              mul_le_mul (hε_lt'.le.trans (min_le_right _ _)) hzR (norm_nonneg _) (by positivity)
          _ < δ := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith
      exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hδ hdist).le)
        (norm_nonneg _)
  calc ‖∫ z, ρ z • (∫ y, φ (y + ε • z) • (f : E → F) y ∂μ) -
          ρ z • (∫ y, φ y • (f : E → F) y ∂μ) ∂μ‖
      ≤ ∫ z, |ρ z| * ((η / denom) * I₀) ∂μ :=
        norm_integral_le_of_norm_le (hρ_abs_int.mul_const _) (ae_of_all _ hpt_z)
    _ = Cρ * ((η / denom) * I₀) := integral_mul_const _ _
    _ < η := by
        have h1 : Cρ * ((η / denom) * I₀) ≤ (Cρ + 1) * (I₀ + 1) * (η / denom) := by
          have : Cρ * I₀ ≤ (Cρ + 1) * (I₀ + 1) := by nlinarith
          nlinarith [div_nonneg hη.le hdenom_pos.le]
        have h2 : (Cρ + 1) * (I₀ + 1) * (η / denom) = η / 2 := by
          dsimp [denom]; field_simp
        linarith

/-- For any normalized test mollifier `ρ` (`∫ ρ = 1`), `Colombeau.embedLpToGInfty μ F hp ρ f` is
weakly associated (via `Colombeau.GInfty.toSpecialColombeau`) with the regular distribution
`Distribution.ofFun (⊤ : Opens E) f μ ⊤`. -/
theorem embedLpToGInfty_isSmoothWeakAssociated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : 𝓓((⊤ : Opens E), ℝ)} (hρ : ∫ z, ρ z ∂μ = 1)
    (f : Lp F p μ) :
    IsSmoothWeakAssociated μ
      (GInfty.toSpecialColombeau ℝ μ (⊤ : Opens E) F (embedLpToGInfty μ F hp ρ f))
      (Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤) := by
  change IsSmoothWeakAssociated μ
    (GInfty.toSpecialColombeau ℝ μ (⊤ : Opens E) F
      (mk (mollifyLpWInftyNet μ F hp ρ f) (mollifyLpWInftyNet_moderate μ F hp ρ f)))
    (Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤)
  rw [GInfty.toSpecialColombeau_mk, isSmoothWeakAssociated_iff μ]
  intro φ
  exact tendsto_integral_smul_mollifyKernel_convolution μ hp ρ hρ f φ

/-- For any normalized test mollifier `ρ` (`∫ ρ = 1`) and `1 ≤ p ≤ ∞`, the Young convolution
embedding `Colombeau.embedLpToGInfty μ F hp ρ : Lp F p μ →ₗ[ℝ] G_∞(E; F)` is injective when `F` is
complete. -/
theorem embedLpToGInfty_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : 𝓓((⊤ : Opens E), ℝ)} (hρ : ∫ z, ρ z ∂μ = 1) :
    Function.Injective (embedLpToGInfty μ F hp ρ) := by
  intro f₁ f₂ h
  have h1 := embedLpToGInfty_isSmoothWeakAssociated μ F hp hρ f₁
  have h2 := embedLpToGInfty_isSmoothWeakAssociated μ F hp hρ f₂
  rw [h] at h1
  have hdist := h1.unique μ h2
  have hae := Distribution.ofFun_injective
    (((Lp.memLp f₁).locallyIntegrable hp).locallyIntegrableOn _)
    (((Lp.memLp f₂).locallyIntegrable hp).locallyIntegrableOn _) hdist
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  exact Lp.ext hae

/-- For any normalized test mollifier `ρ` (`∫ ρ = 1`), `Colombeau.embedL2ToGTwo μ F ρ f` is weakly
associated (via `Colombeau.GTwo.toSpecialColombeauTop`) with the regular distribution
`Distribution.ofFun (⊤ : Opens E) f μ ⊤`. -/
theorem embedL2ToGTwo_isSmoothWeakAssociated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : 𝓓((⊤ : Opens E), ℝ)} (hρ : ∫ z, ρ z ∂μ = 1) (f : Lp F 2 μ) :
    IsSmoothWeakAssociated μ
      (GTwo.toSpecialColombeauTop μ F (embedL2ToGTwo μ F ρ f))
      (Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤) := by
  change IsSmoothWeakAssociated μ
    (GTwo.toSpecialColombeauTop μ F
      (mk (mollifyL2HInftyNet μ F ρ f) (mollifyL2HInftyNet_moderate μ F ρ f)))
    (Distribution.ofFun (⊤ : Opens E) (f : E → F) μ ⊤)
  rw [GTwo.toSpecialColombeauTop_mk, isSmoothWeakAssociated_iff μ]
  intro φ
  exact tendsto_integral_smul_mollifyKernel_convolution μ one_le_two ρ hρ f φ

/-- For any normalized test mollifier `ρ` (`∫ ρ = 1`), the Young convolution embedding
`Colombeau.embedL2ToGTwo μ F ρ : Lp F 2 μ →ₗ[ℝ] G_2(E; F)` is injective when `F` is complete. -/
theorem embedL2ToGTwo_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : 𝓓((⊤ : Opens E), ℝ)} (hρ : ∫ z, ρ z ∂μ = 1) :
    Function.Injective (embedL2ToGTwo μ F ρ) := by
  intro f₁ f₂ h
  have h1 := embedL2ToGTwo_isSmoothWeakAssociated μ F hρ f₁
  have h2 := embedL2ToGTwo_isSmoothWeakAssociated μ F hρ f₂
  rw [h] at h1
  have hdist := h1.unique μ h2
  have hae := Distribution.ofFun_injective
    (((Lp.memLp f₁).locallyIntegrable one_le_two).locallyIntegrableOn _)
    (((Lp.memLp f₂).locallyIntegrable one_le_two).locallyIntegrableOn _) hdist
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  exact Lp.ext hae

end YoungConvolutionEmbeddings

end Colombeau

end
