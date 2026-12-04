module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# AC Time-Varying Matrix Quadratic Itô Formulas

This module extends the $C^1$-matrix quadratic Itô expectation theory of
`PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment` under standard Lean axioms to
general absolutely continuous (AC / $L^1$-integrable derivative) symmetric matrix curves and linear
test curves:

1. **Rectangular matrix-vector `BrownianIntegrable` closure and time-measure integral bridges**:
   `ProbabilityTheory.brownianIntegrable_mulVec_coord_rect`,
   `ProbabilityTheory.brownianIntegrable_det_vec_coord`,
   `ProbabilityTheory.integrable_timeMeasure_of_integrableOn_Icc`, and
   `ProbabilityTheory.integral_timeMeasure_coe_eq_intervalIntegral`.
2. **AC / $L^1$-derivative time-varying matrix quadratic and linear Itô expectation formulas**:
   product-measure `(timeMeasure T).prod P` integrability via Doob's maximal $L^2$ bound
   (`IsVectorMultiItoProcess.memLp_sSup_norm_Icc`), forward and backward integral AC formulas
   (`IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_add_intervalIntegral`,
   `IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral`,
   `IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_sub_intervalIntegral`,
   `IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_sub_intervalIntegral`),
   a.e.-differentiable AC forms, $C^1$ product-measure form, and the linear test-curve pairing
   identity (`IsVectorMultiItoProcess.integral_dotProduct_sub_eq_prod_of_eq_sub_intervalIntegral`).
3. **Domain-authentic AC witness**:
   a discontinuous-$L^1$-derivative piecewise-affine matrix quadratic Itô witness on
   `MultiWienerSpace (Fin 1)` where $C^1$ differentiability fails at `t = 1`.

## Main declarations

- `ProbabilityTheory.brownianIntegrable_mulVec_coord_rect`,
  `ProbabilityTheory.brownianIntegrable_det_vec_coord`,
  `ProbabilityTheory.integrable_timeMeasure_of_integrableOn_Icc`,
  `ProbabilityTheory.integral_timeMeasure_coe_eq_intervalIntegral`
- `IsVectorMultiItoProcess.integrable_quadForm_integrand_prod`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_add_intervalIntegral`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_sub_intervalIntegral`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_sub_intervalIntegral`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_ae_hasDerivAt`,
  `IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_hasDerivWithinAt_prod`,
  `IsVectorMultiItoProcess.integral_dotProduct_sub_eq_prod_of_eq_sub_intervalIntegral`
- `ProbabilityTheory.exists_ac_quadForm_ito_witness_fin_one`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability ODE
open scoped NNReal ENNReal Topology Matrix

/-! ### 1. Rectangular Matrix-Vector `BrownianIntegrable` and `timeMeasure` Bridges -/

namespace ProbabilityTheory

section MatrixBrownianIntegrableRect

variable {Ω n q : Type*} {mΩ : MeasurableSpace Ω}

private lemma brownianIntegrable_finsetSum_rect {α : Type*} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} (s : Finset α) {f : α → ℝ≥0 → Ω → ℝ}
    (hf : ∀ a ∈ s, BrownianIntegrable ℱ P (f a)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, f a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun t ω ↦ ∑ a ∈ (∅ : Finset α), f a t ω) = 0 := by ext t ω; simp
    rw [h0]
    refine ⟨stronglyMeasurable_zero, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hu0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext ⟨t, ω⟩; rfl
    rw [hu0]
    exact MemLp.zero
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha, Pi.add_apply] using hadd

private lemma brownianIntegrable_det_mul_rect {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ T : ℝ≥0, BddAbove ((fun s ↦ |g s|) '' Set.Icc 0 T))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s * H s ω) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ g s * H s ω) :=
    ((hg_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable).mul hH.isStronglyPredictable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  let B : ℝ := max 0 (sSup ((fun s ↦ |g s|) '' Set.Icc 0 T))
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ g p.1 * H p.1 p.2)
      ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine ((hH.memLp_timeMeasure T).const_mul B).mono hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with ⟨s, ω⟩ hp
  have hle : |g s| ≤ B :=
    (le_csSup (hg_bdd T) ⟨s, ⟨zero_le, hp⟩, rfl⟩).trans (le_max_right _ _)
  have hB_nn : 0 ≤ B := le_max_left 0 _
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB_nn]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Multiplying an `EuclideanSpace ℝ n`-valued process with `BrownianIntegrable` coordinates by a
measurable, compact-horizon bounded rectangular matrix function `A : ℝ≥0 → Matrix q n ℝ` preserves
coordinatewise `BrownianIntegrable`. -/
theorem brownianIntegrable_mulVec_coord_rect [Fintype n]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {A : ℝ≥0 → Matrix q n ℝ} (hA_meas : Measurable A)
    (hA_bdd : ∀ T : ℝ≥0, ∀ i : q, ∀ j : n, BddAbove ((fun s ↦ |A s i j|) '' Set.Icc 0 T))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : ∀ j : n, BrownianIntegrable ℱ P (fun s ω ↦ (X s ω).ofLp j)) (i : q) :
    BrownianIntegrable ℱ P (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i) := by
  have heq : (fun s ω ↦ (A s *ᵥ (X s ω).ofLp) i) =
      fun s ω ↦ ∑ j : n, A s i j * (X s ω).ofLp j := by
    ext s ω; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact brownianIntegrable_finsetSum_rect Finset.univ fun j _ ↦
    brownianIntegrable_det_mul_rect hA_meas.eval_matrix (fun T ↦ hA_bdd T i j) (hX j)

/-- A deterministic measurable, compact-horizon bounded vector signal `v : ℝ≥0 → EuclideanSpace ℝ q`
has `BrownianIntegrable` coordinates for any finite measure `P`. -/
theorem brownianIntegrable_det_vec_coord {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {v : ℝ≥0 → EuclideanSpace ℝ q} (hv_meas : Measurable v)
    (hv_bdd : ∀ T : ℝ≥0, ∀ i : q, BddAbove ((fun s ↦ |(v s).ofLp i|) '' Set.Icc 0 T)) (i : q) :
    BrownianIntegrable ℱ P (fun s _ ↦ (v s).ofLp i) := by
  have h1 : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hvi : Measurable fun s ↦ (v s).ofLp i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (q → ℝ)).comp hv_meas)
  simpa only [mul_one] using brownianIntegrable_det_mul_rect hvi (fun T ↦ hv_bdd T i) h1

end MatrixBrownianIntegrableRect

/-- Transfer of `IntegrableOn f (Set.Icc 0 (T : ℝ))` to `Integrable (fun s : ℝ≥0 ↦ f (s : ℝ))`
against `timeMeasure T`. -/
theorem integrable_timeMeasure_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ≥0} (hf : IntegrableOn f (Set.Icc 0 (T : ℝ))) :
    Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := by
  have hIoc : IntegrableOn f (Set.Ioc 0 (T : ℝ)) := hf.mono_set Set.Ioc_subset_Icc_self
  have hrest : IntegrableOn f (Set.Ioc 0 (T : ℝ)) (volume.restrict (Set.Ici (0 : ℝ))) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
    exact hIoc
  rw [← map_coe_nnvolume] at hrest
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hnn :=
    (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff.mp hrest)
  rw [hpre] at hnn
  rwa [timeMeasure_eq_nnvolume_restrict]

/-- Integration of `s ↦ f (s : ℝ)` against `timeMeasure T` equals the real interval integral
`∫ r in (0 : ℝ)..(T : ℝ), f r`. -/
theorem integral_timeMeasure_coe_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ℝ≥0) (f : ℝ → E) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  rw [timeMeasure_eq_nnvolume_restrict, intervalIntegral.integral_of_le T.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map f (Set.Ioc 0 (T : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

end ProbabilityTheory

/-! ### 2. AC / $L^1$-Derivative Time-Varying Quadratic and Linear Itô Expectation Formulas -/

namespace ProbabilityTheory

section PrivateHelpers

private lemma setIntegral_Ioc_coe_nnvolume' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  rw [← timeMeasure_eq_nnvolume_restrict]
  exact integral_timeMeasure_coe_eq_intervalIntegral t g

private lemma mul_setIntegral_Ioc_nnvolume' {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : Integrable f (timeMeasure T)) (hg : Integrable g (timeMeasure T)) :
    (∫ s in Set.Ioc 0 T, f s ∂nnvolume) * (∫ u in Set.Ioc 0 T, g u ∂nnvolume) =
      ∫ s in Set.Ioc 0 T,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
          (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂nnvolume := by
  let μ := timeMeasure T
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, s⟩ h1 h2 ↦ not_lt.mpr h1 h2
  have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 T,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s) ∂μ =
        (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure T) = ∫ u in Set.Ioc 0 s, f u ∂nnvolume
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hsec2 : ∀ s ∈ Set.Ioc 0 T,
      ∫ u, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u) ∂μ =
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s := fun s hs ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm]
    rw [hind, integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1
    change ∫ u in Set.Iio s, g u ∂(timeMeasure T) = ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    have hIio : Set.Iio s ∩ Set.Ioc 0 T = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume {s} = 0 := by
      rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 T := by
    change ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s ∂μ := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s ∂μ := by
    rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae_mem.mono hsec2)
  have hprod_eq : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) = (∫ u, f u ∂μ) * ∫ s, g s ∂μ := by
    rw [integral_prod _ hprod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have hcomb : (∫ u, f u ∂μ) * ∫ s, g s ∂μ =
      ∫ s, ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂μ := by
    rw [← hprod_eq, hsplit, h1, h2, ← integral_add hint1 hint2]
  simpa only [μ, timeMeasure_eq_nnvolume_restrict] using hcomb

private lemma ibp_affine_setIntegral_Ioc' {F G f g : ℝ≥0 → ℝ} {F₀ G₀ : ℝ} {T : ℝ≥0}
    (hf : Integrable f (timeMeasure T)) (hg : Integrable g (timeMeasure T))
    (hF : ∀ s ≤ T, F s = F₀ + ∫ u in Set.Ioc 0 s, f u ∂nnvolume)
    (hG : ∀ s ≤ T, G s = G₀ + ∫ u in Set.Ioc 0 s, g u ∂nnvolume) :
    F T * G T - F₀ * G₀ =
      ∫ s in Set.Ioc 0 T, (F s * g s + G s * f s) ∂nnvolume ∧
      Integrable (fun s ↦ F s * g s + G s * f s) (timeMeasure T) := by
  let μ := timeMeasure T
  let If (s : ℝ≥0) : ℝ := ∫ u in Set.Ioc 0 s, f u ∂nnvolume
  let Ig (s : ℝ≥0) : ℝ := ∫ u in Set.Ioc 0 s, g u ∂nnvolume
  have hae_le : ∀ᵐ s ∂μ, s ≤ T := by
    change ∀ᵐ s ∂(timeMeasure T), s ≤ T
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  have hIf_int : Integrable (fun s ↦ If s * g s) μ := by
    have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
    refine (hprod.indicator hS₁).integral_prod_right.congr ?_
    change ∀ᵐ s ∂(timeMeasure T), _
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure T) = If s
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hIg_int : Integrable (fun s ↦ Ig s * f s) μ := by
    have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * f p.2) (μ.prod μ) := hg.mul_prod hf
    let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
    refine (hprod.indicator hS₁).integral_prod_right.congr ?_
    change ∀ᵐ s ∂(timeMeasure T), _
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * f p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, g u ∂(timeMeasure T) = Ig s
    have hIic : Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hFg_int : Integrable (fun s ↦ F s * g s) μ :=
    ((hg.const_mul F₀).add hIf_int).congr (hae_le.mono fun s hs ↦ by
      dsimp only [Pi.add_apply, If]; rw [hF s hs]; ring)
  have hGf_int : Integrable (fun s ↦ G s * f s) μ :=
    ((hf.const_mul G₀).add hIg_int).congr (hae_le.mono fun s hs ↦ by
      dsimp only [Pi.add_apply, Ig]; rw [hG s hs]; ring)
  refine ⟨?_, hFg_int.add hGf_int⟩
  have hm := mul_setIntegral_Ioc_nnvolume' hf hg
  have hFT := hF T le_rfl
  have hGT := hG T le_rfl
  have hrew : ∫ s, (F s * g s + G s * f s) ∂μ =
      F₀ * Ig T + G₀ * If T + ∫ s, (If s * g s + Ig s * f s) ∂μ := by
    have hae_eq : (fun s ↦ F s * g s + G s * f s) =ᵐ[μ]
        fun s ↦ (F₀ * g s + G₀ * f s) + (If s * g s + Ig s * f s) :=
      hae_le.mono fun s hs ↦ by dsimp only; rw [hF s hs, hG s hs]; ring
    have h1 : Integrable (fun s ↦ F₀ * g s + G₀ * f s) μ :=
      (hg.const_mul F₀).add (hf.const_mul G₀)
    have h2 : Integrable (fun s ↦ If s * g s + Ig s * f s) μ := hIf_int.add hIg_int
    rw [integral_congr_ae hae_eq, integral_add h1 h2,
      integral_add (hg.const_mul F₀) (hf.const_mul G₀),
      integral_const_mul, integral_const_mul]
    simp only [μ, timeMeasure_eq_nnvolume_restrict, If, Ig]
  rw [← timeMeasure_eq_nnvolume_restrict]
  change F T * G T - F₀ * G₀ = ∫ s, (F s * g s + G s * f s) ∂μ
  rw [hrew, hFT, hGT]
  have hm' : If T * Ig T = ∫ s, (If s * g s + Ig s * f s) ∂μ := by
    simpa only [μ, timeMeasure_eq_nnvolume_restrict, If, Ig] using hm
  dsimp only [If, Ig] at hm' ⊢
  linarith

private lemma sum_quadForm_integrand_eq' {n ι : Type*} [Fintype n] [Fintype ι]
    {Q Q' : Matrix n n ℝ} (hQ : Q.IsSymm) (x a : n → ℝ) (b : ι → n → ℝ) :
    (∑ i : n, ∑ k : n,
      (Q' i k * (x i * x k) +
        Q i k * (x i * a k + x k * a i + ∑ j : ι, b j i * b j k))) =
      x ⬝ᵥ (Q' *ᵥ x) + 2 * (x ⬝ᵥ (Q *ᵥ a)) + ∑ j : ι, b j ⬝ᵥ (Q *ᵥ b j) := by
  have hQ'_quad : (∑ i : n, ∑ k : n, Q' i k * (x i * x k)) = x ⬝ᵥ (Q' *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hQa_quad :
      (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) = 2 * (x ⬝ᵥ (Q *ᵥ a)) := by
    have h1 : (∑ i : n, ∑ k : n, Q i k * (x i * a k)) = x ⬝ᵥ (Q *ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ i : n, ∑ k : n, Q i k * (x k * a i)) = x ⬝ᵥ (Q *ᵥ a) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hQ.apply i k]; ring
    have hsplit : (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) =
        (∑ i : n, ∑ k : n, Q i k * (x i * a k)) + ∑ i : n, ∑ k : n, Q i k * (x k * a i) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]; ring
  have hQb_quad : (∑ i : n, ∑ k : n, Q i k * ∑ j : ι, b j i * b j k) =
      ∑ j : ι, b j ⬝ᵥ (Q *ᵥ b j) := by
    simp_rw [Finset.mul_sum]
    trans ∑ i : n, ∑ j : ι, ∑ k : n, Q i k * (b j i * b j k)
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp : (∑ i : n, ∑ k : n,
      (Q' i k * (x i * x k) + Q i k * (x i * a k + x k * a i + ∑ j : ι, b j i * b j k))) =
      (∑ i : n, ∑ k : n, Q' i k * (x i * x k)) +
        (∑ i : n, ∑ k : n, Q i k * (x i * a k + x k * a i)) +
        ∑ i : n, ∑ k : n, Q i k * ∑ j : ι, b j i * b j k := by
    simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  rw [hexp, hQ'_quad, hQa_quad, hQb_quad]

private lemma eq_add_intervalIntegral_of_eq_sub_intervalIntegral {a b : ℝ}
    {f g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc a b))
    (hsub : ∀ t ∈ Set.Icc a b, f t = f b - ∫ s in t..b, g s) :
    ∀ t ∈ Set.Icc a b, f t = f a + ∫ s in a..t, g s := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hsplit : (∫ s in a..t, g s) + (∫ s in t..b, g s) = ∫ s in a..b, g s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg.mono_set (Set.Icc_subset_Icc_right ht.2)))
      ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hg.mono_set (Set.Icc_subset_Icc_left ht.1)))
  have ha := hsub a ⟨le_rfl, hab⟩
  have ht' := hsub t ht
  linarith

private lemma continuousOn_of_eq_add_intervalIntegral {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hg : IntegrableOn g (Set.Icc a b))
    (heq : ∀ t ∈ Set.Icc a b, f t = f a + ∫ s in a..t, g s) :
    ContinuousOn f (Set.Icc a b) := by
  have hprim : ContinuousOn (fun t ↦ f a + ∫ s in a..t, g s) (Set.Icc a b) := by
    refine continuousOn_const.add ?_
    have h := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (μ := volume)
      (by rwa [Set.uIcc_of_le hab])
    rwa [Set.uIcc_of_le hab] at h
  exact hprim.congr fun t ht ↦ heq t ht

end PrivateHelpers

section ACTimeVaryingItoQuad

variable {Ω n ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

/-- Joint `(timeMeasure T).prod P` integrability of the AC time-varying matrix quadratic Itô
integrand whenever `Q' ∈ L¹([0, T])` and `Q` is continuous on `[0, T]`. -/
theorem IsVectorMultiItoProcess.integrable_quadForm_integrand_prod [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_cont : ∀ i k : n, ContinuousOn (fun u ↦ Q u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ))) :
    Integrable (fun p : ℝ≥0 × Ω ↦
      (X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
        2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
      ((timeMeasure T).prod P) := by
  let μ := (timeMeasure T).prod P
  let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)
  have hS_sq_int : Integrable (fun ω ↦ (S_vec ω) ^ 2) P :=
    (hX.memLp_sSup_norm_Icc hW_cont T).integrable_sq
  have hQ'_tm (i k : n) : Integrable (fun s : ℝ≥0 ↦ Q' (s : ℝ) i k) (timeMeasure T) :=
    integrable_timeMeasure_of_integrableOn_Icc (hQ'_int i k)
  have hs_ae : ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), s ∈ Set.Ioc (0 : ℝ≥0) T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))
  have hp_fst_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ∈ Set.Ioc (0 : ℝ≥0) T :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae
  have hp_snd_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, Continuous (fun s ↦ X s p.2) :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX.ae_continuous
  have hXQ'X (i k : n) : Integrable
      (fun p : ℝ≥0 × Ω ↦ Q' (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (X p.1 p.2).ofLp k)) μ := by
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ Q' (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (X p.1 p.2).ofLp k)) μ :=
      ((hQ'_tm i k).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
          (((hX i).memLp_timeMeasure hW_cont T).aestronglyMeasurable.mul
            ((hX k).memLp_timeMeasure hW_cont T).aestronglyMeasurable)
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ |Q' (p.1 : ℝ) i k| * (S_vec p.2) ^ 2) μ :=
      (hQ'_tm i k).abs.mul_prod hS_sq_int
    refine hdom.mono' haesm ?_
    filter_upwards [hp_fst_ae, hp_snd_ae] with ⟨s, ω⟩ hs hc
    have hbdd : BddAbove ((fun r ↦ ‖X r ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hc.norm).bddAbove
    have hnorm_le : ‖X s ω‖ ≤ S_vec ω := le_csSup hbdd ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
    have hi_le : |(X s ω).ofLp i| ≤ ‖X s ω‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X s ω) i
    have hk_le : |(X s ω).ofLp k| ≤ ‖X s ω‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X s ω) k
    have hprod_le : |(X s ω).ofLp i * (X s ω).ofLp k| ≤ (S_vec ω) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hi_le.trans hnorm_le) (hk_le.trans hnorm_le) (abs_nonneg _)
        (norm_nonneg (X s ω) |>.trans hnorm_le)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  have hQ_tm_bound (i k : n) :
      ∃ M : ℝ, 0 ≤ M ∧
        AEStronglyMeasurable (fun s : ℝ≥0 ↦ Q (s : ℝ) i k) (timeMeasure T) ∧
        ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), |Q (s : ℝ) i k| ≤ M := by
    have hcomp : ContinuousOn (fun s : ℝ≥0 ↦ Q (s : ℝ) i k) (Set.Icc (0 : ℝ≥0) T) :=
      (hQ_cont i k).comp NNReal.continuous_coe.continuousOn
        fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcomp.norm).bddAbove
    have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ Q (s : ℝ) i k) (timeMeasure T) := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact (hcomp.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))
    refine ⟨max 0 M₀, le_max_left _ _, haesm, ?_⟩
    filter_upwards [hs_ae] with s hs
    exact (hM₀ ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_right _ _)
  have hXQa (i k : n) : Integrable
      (fun p : ℝ≥0 × Ω ↦ Q (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k)) μ := by
    obtain ⟨M, _, hQ_m, hQ_le⟩ := hQ_tm_bound i k
    have hXa : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k) μ :=
      ((hX i).memLp_timeMeasure hW_cont T).integrable_mul
        ((hX k).brownianIntegrable_drift.memLp_timeMeasure T)
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ Q (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k)) μ :=
      (hQ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        hXa.aestronglyMeasurable
    refine (hXa.norm.const_mul M).mono' haesm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hQ_le]
      with ⟨s, ω⟩ hle
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hbbQ (j : ι) (i k : n) : Integrable
      (fun p : ℝ≥0 × Ω ↦ Q (p.1 : ℝ) i k * ((b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k)) μ := by
    obtain ⟨M, _, hQ_m, hQ_le⟩ := hQ_tm_bound i k
    have hbb : Integrable (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k) μ :=
      (((hX i).brownianIntegrable_diff j).memLp_timeMeasure T).integrable_mul
        (((hX k).brownianIntegrable_diff j).memLp_timeMeasure T)
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ Q (p.1 : ℝ) i k * ((b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k)) μ :=
      (hQ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        hbb.aestronglyMeasurable
    refine (hbb.norm.const_mul M).mono' haesm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hQ_le]
      with ⟨s, ω⟩ hle
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp))
      μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp)) =
        fun p ↦ ∑ i : n, ∑ k : n,
          Q' (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (X p.1 p.2).ofLp k) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hXQ'X i k
  have h2 : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp))
      μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) =
        fun p ↦ ∑ i : n, ∑ k : n,
          Q (p.1 : ℝ) i k * ((X p.1 p.2).ofLp i * (a p.1 p.2).ofLp k) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hXQa i k
  have h3 (j : ι) : Integrable
      (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp)) μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp)) =
        fun p ↦ ∑ i : n, ∑ k : n,
          Q (p.1 : ℝ) i k * ((b j p.1 p.2).ofLp i * (b j p.1 p.2).ofLp k) := by
      ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hbbQ j i k
  exact (h1.add (h2.const_mul 2)).add (integrable_finsetSum Finset.univ fun j _ ↦ h3 j)

/-- **AC / $L^1$-derivative time-varying matrix quadratic expectation formula (iterated form,
forward integral)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_add_intervalIntegral [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      Q s i k = Q 0 i k + ∫ u in (0 : ℝ)..s, Q' u i k) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, ((X s ω).ofLp ⬝ᵥ (Q' (s : ℝ) *ᵥ (X s ω).ofLp) +
          2 * ((X s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (b j s ω).ofLp)) ∂P) ∂nnvolume := by
  let g (i k : n) (s : ℝ≥0) : ℝ := vecCrossMoment P (X s) (X s) i k
  let g₀ (i k : n) : ℝ := vecCrossMoment P X₀ X₀ i k
  let h (i k : n) (s : ℝ≥0) : ℝ := ∫ ω,
    ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
      ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k) ∂P
  have hg_eq (i k : n) (s : ℝ≥0) (_ : s ≤ T) :
      g i k s = g₀ i k + ∫ u in Set.Ioc 0 s, h i k u ∂nnvolume := by
    have hibp := (hX i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hX k) s
    simp only [g, g₀, h, vecCrossMoment_apply] at hibp ⊢
    linarith
  have hh_int (i k : n) : Integrable (h i k) (timeMeasure T) :=
    ((hX i).integrable_ibp_integrand hW_cont (hX k) T).integral_prod_left
  have hQ'_tm (i k : n) : Integrable (fun s : ℝ≥0 ↦ Q' (s : ℝ) i k) (timeMeasure T) :=
    integrable_timeMeasure_of_integrableOn_Icc (hQ'_int i k)
  have hQ_nn_eq (i k : n) (s : ℝ≥0) (hs : s ≤ T) :
      Q (s : ℝ) i k = Q 0 i k + ∫ u in Set.Ioc 0 s, Q' (u : ℝ) i k ∂nnvolume := by
    rw [setIntegral_Ioc_coe_nnvolume' (fun r ↦ Q' r i k)]
    exact hQ_eq (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ i k
  have hentry (i k : n) :
      g i k T * Q (T : ℝ) i k - g₀ i k * Q 0 i k =
        ∫ s in Set.Ioc 0 T, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s) ∂nnvolume ∧
      Integrable (fun s : ℝ≥0 ↦ g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)
        (timeMeasure T) :=
    ibp_affine_setIntegral_Ioc' (hh_int i k) (hQ'_tm i k) (hg_eq i k) (hQ_nn_eq i k)
  have hlhs_T : ∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P =
      ∑ i : n, ∑ k : n, g i k T * Q (T : ℝ) i k := by
    rw [integral_dotProduct_mulVec_eq_trace_vecCrossMoment (Q (T : ℝ)) (hX.memLp T)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [(isSymm_vecCrossMoment_self P (X T)).apply k i, mul_comm]
  have hlhs_0 : ∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P =
      ∑ i : n, ∑ k : n, g₀ i k * Q 0 i k := by
    rw [integral_dotProduct_mulVec_eq_trace_vecCrossMoment (Q 0) hX.memLp_init]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g₀]
    rw [(isSymm_vecCrossMoment_self P X₀).apply k i, mul_comm]
  rw [hlhs_T, hlhs_0, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hsum_ibp : (∑ i : n, ∑ k : n, (g i k T * Q (T : ℝ) i k - g₀ i k * Q 0 i k)) =
      ∫ s in Set.Ioc 0 T,
        (∑ i : n, ∑ k : n, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)) ∂nnvolume := by
    trans ∑ i : n, ∑ k : n,
        ∫ s, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s) ∂(timeMeasure T)
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simpa only [timeMeasure_eq_nnvolume_restrict] using (hentry i k).1
    · simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ (hentry _ k).2]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hentry i k).2,
        timeMeasure_eq_nnvolume_restrict]
  rw [hsum_ibp]
  have hibp_ae (i k : n) :=
    ((hX i).integrable_ibp_integrand hW_cont (hX k) T).prod_right_ae
  have hX_ae (i k : n) :=
    (((hX i).memLp_timeMeasure hW_cont T).integrable_mul
      ((hX k).memLp_timeMeasure hW_cont T)).prod_right_ae
  have hae_s : ∀ᵐ s ∂(timeMeasure T), s ∈ Set.Ioc 0 T := by
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have hcongr : ∀ᵐ s ∂(timeMeasure T),
      (∑ i : n, ∑ k : n, (g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s)) =
        ∫ ω, ((X s ω).ofLp ⬝ᵥ (Q' (s : ℝ) *ᵥ (X s ω).ofLp) +
          2 * ((X s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (b j s ω).ofLp)) ∂P := by
    filter_upwards [hae_s, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hibp_ae i k,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hX_ae i k] with s hs h_int_ik hX_int_ik
    have hsymm_s : (Q (s : ℝ)).IsSymm := hQ_symm (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    have hX_int (i k : n) : Integrable (fun ω ↦ (X s ω).ofLp i * (X s ω).ofLp k) P := hX_int_ik i k
    have h_int (i k : n) : Integrable (fun ω ↦
        (X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
          ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k) P := h_int_ik i k
    have hta (i k : n) : Integrable
        (fun ω ↦ Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k)) P :=
      (hX_int i k).const_mul (Q' (s : ℝ) i k)
    have htb (i k : n) : Integrable (fun ω ↦
        Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
          ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) P :=
      (h_int i k).const_mul (Q (s : ℝ) i k)
    have hterm_int (i k : n) : Integrable (fun ω ↦
        Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k) +
          Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
            ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) P :=
      (hta i k).add (htb i k)
    have hpull (i k : n) :
        g i k s * Q' (s : ℝ) i k + Q (s : ℝ) i k * h i k s =
          ∫ ω, (Q' (s : ℝ) i k * ((X s ω).ofLp i * (X s ω).ofLp k) +
            Q (s : ℝ) i k * ((X s ω).ofLp i * (a s ω).ofLp k + (X s ω).ofLp k * (a s ω).ofLp i +
              ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp k)) ∂P := by
      rw [integral_add (hta i k) (htb i k), integral_const_mul, integral_const_mul]
      dsimp only [g, h, vecCrossMoment_apply]
      ring
    simp_rw [hpull, ← integral_finsetSum Finset.univ fun k _ ↦ hterm_int _ k]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i k]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact sum_quadForm_integrand_eq' hsymm_s (X s ω).ofLp (a s ω).ofLp fun j ↦ (b j s ω).ofLp
  simpa only [timeMeasure_eq_nnvolume_restrict] using integral_congr_ae hcongr

/-- **AC / $L^1$-derivative time-varying matrix quadratic expectation formula (product-measure
form, forward integral)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral
    [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      Q s i k = Q 0 i k + ∫ u in (0 : ℝ)..s, Q' u i k) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ p, ((X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
        2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
          ∂((timeMeasure T).prod P) := by
  have hQ_cont (i k : n) : ContinuousOn (fun u ↦ Q u i k) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    continuousOn_of_eq_add_intervalIntegral T.coe_nonneg (hQ'_int i k) fun s hs ↦ hQ_eq s hs i k
  have hint := hX.integrable_quadForm_integrand_prod hW_cont hQ_cont hQ'_int
  rw [hX.integral_quadForm_sub_eq_of_eq_add_intervalIntegral hW_cont hW_orth hQ_symm hQ'_int hQ_eq,
    integral_prod _ hint, timeMeasure_eq_nnvolume_restrict]

/-- **AC / $L^1$-derivative time-varying matrix quadratic expectation formula (iterated form,
backward integral)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_eq_sub_intervalIntegral [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      Q s i k = Q (T : ℝ) i k - ∫ u in s..(T : ℝ), Q' u i k) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ s in Set.Ioc 0 T,
        (∫ ω, ((X s ω).ofLp ⬝ᵥ (Q' (s : ℝ) *ᵥ (X s ω).ofLp) +
          2 * ((X s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (a s ω).ofLp)) +
          ∑ j : ι, (b j s ω).ofLp ⬝ᵥ (Q (s : ℝ) *ᵥ (b j s ω).ofLp)) ∂P) ∂nnvolume :=
  hX.integral_quadForm_sub_eq_of_eq_add_intervalIntegral hW_cont hW_orth hQ_symm hQ'_int
    fun s hs i k ↦ eq_add_intervalIntegral_of_eq_sub_intervalIntegral (hQ'_int i k)
      (fun t ht ↦ hQ_eq t ht i k) s hs

/-- **AC / $L^1$-derivative time-varying matrix quadratic expectation formula (product-measure
form, backward integral)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_eq_sub_intervalIntegral
    [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      Q s i k = Q (T : ℝ) i k - ∫ u in s..(T : ℝ), Q' u i k) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ p, ((X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
        2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
          ∂((timeMeasure T).prod P) :=
  hX.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral hW_cont hW_orth hQ_symm hQ'_int
    fun s hs i k ↦ eq_add_intervalIntegral_of_eq_sub_intervalIntegral (hQ'_int i k)
      (fun t ht ↦ hQ_eq t ht i k) s hs

/-- **AC / a.e.-differentiable time-varying matrix quadratic expectation formula (product-measure
form)**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_prod_of_ae_hasDerivAt [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ_ac : ∀ i k : n, AbsolutelyContinuousOnInterval (fun u ↦ Q u i k) 0 (T : ℝ))
    (hQ'_int : ∀ i k : n, IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hQ_deriv : ∀ i k : n, ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)),
      HasDerivAt (fun r ↦ Q r i k) (Q' u i k) u) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ p, ((X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
        2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
          ∂((timeMeasure T).prod P) := by
  refine hX.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral hW_cont hW_orth
    hQ_symm hQ'_int fun s hs i k ↦ ?_
  exact (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg (hQ'_int i k)).mp ⟨hQ_ac i k, hQ_deriv i k⟩ s hs

/-- **Product-measure form of the $C^1$-matrix quadratic expectation identity**. -/
theorem IsVectorMultiItoProcess.integral_quadForm_sub_eq_of_hasDerivWithinAt_prod [Fintype n]
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {Q Q' : ℝ → Matrix n n ℝ}
    (hQ_symm : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), (Q r).IsSymm)
    (hQ_deriv : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i k : n,
      HasDerivWithinAt (fun u ↦ Q u i k) (Q' r i k) (Set.Icc (0 : ℝ) (T : ℝ)) r)
    (hQ'_cont : ∀ i k : n, ContinuousOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ))) :
    (∫ ω, (X T ω).ofLp ⬝ᵥ (Q (T : ℝ) *ᵥ (X T ω).ofLp) ∂P) -
        (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
      ∫ p, ((X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
        2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (a p.1 p.2).ofLp)) +
        ∑ j : ι, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
          ∂((timeMeasure T).prod P) := by
  have hQ_cont (i k : n) : ContinuousOn (fun u ↦ Q u i k) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    fun r hr ↦ (hQ_deriv r hr i k).continuousWithinAt
  have hQ'_int (i k : n) : IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    (hQ'_cont i k).integrableOn_Icc
  have hint := hX.integrable_quadForm_integrand_prod hW_cont hQ_cont hQ'_int
  rw [hX.integral_quadForm_sub_eq_of_hasDerivWithinAt hW_cont hW_orth hQ_symm hQ_deriv hQ'_cont,
    integral_prod _ hint, timeMeasure_eq_nnvolume_restrict]

/-- **AC / $L^1$-derivative linear pairing expectation identity (product-measure form, backward
integral)** for any deterministic AC vector curve `φ : ℝ → EuclideanSpace ℝ n`. -/
theorem IsVectorMultiItoProcess.integral_dotProduct_sub_eq_prod_of_eq_sub_intervalIntegral
    [Fintype n] (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
    {T : ℝ≥0} {φ φ' : ℝ → EuclideanSpace ℝ n}
    (hφ'_int : ∀ i : n, IntegrableOn (fun u ↦ (φ' u).ofLp i) (Set.Icc (0 : ℝ) (T : ℝ)))
    (hφ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ i : n,
      (φ s).ofLp i = (φ (T : ℝ)).ofLp i - ∫ u in s..(T : ℝ), (φ' u).ofLp i) :
    (∫ ω, (φ (T : ℝ)).ofLp ⬝ᵥ (X T ω).ofLp ∂P) -
        (∫ ω, (φ 0).ofLp ⬝ᵥ (X₀ ω).ofLp ∂P) =
      ∫ p, ((φ' (p.1 : ℝ)).ofLp ⬝ᵥ (X p.1 p.2).ofLp +
        (φ (p.1 : ℝ)).ofLp ⬝ᵥ (a p.1 p.2).ofLp) ∂((timeMeasure T).prod P) := by
  let μ := (timeMeasure T).prod P
  let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)
  have hS_int : Integrable S_vec P :=
    (hX.memLp_sSup_norm_Icc hW_cont T).integrable one_le_two
  have hs_ae : ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), s ∈ Set.Ioc (0 : ℝ≥0) T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))
  have hp_fst_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ∈ Set.Ioc (0 : ℝ≥0) T :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae
  have hp_snd_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, Continuous (fun s ↦ X s p.2) :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX.ae_continuous
  have hφ_add (i : n) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
      (φ s).ofLp i = (φ 0).ofLp i + ∫ u in (0 : ℝ)..s, (φ' u).ofLp i :=
    eq_add_intervalIntegral_of_eq_sub_intervalIntegral (hφ'_int i) (fun t ht ↦ hφ_eq t ht i) s hs
  have hφ_cont (i : n) : ContinuousOn (fun u ↦ (φ u).ofLp i) (Set.Icc (0 : ℝ) (T : ℝ)) :=
    continuousOn_of_eq_add_intervalIntegral T.coe_nonneg (hφ'_int i) (fun s hs ↦ hφ_add i s hs)
  have hφ'_tm (i : n) : Integrable (fun s : ℝ≥0 ↦ (φ' (s : ℝ)).ofLp i) (timeMeasure T) :=
    integrable_timeMeasure_of_integrableOn_Icc (hφ'_int i)
  have hφ_tm_bound (i : n) :
      ∃ M : ℝ, 0 ≤ M ∧
        AEStronglyMeasurable (fun s : ℝ≥0 ↦ (φ (s : ℝ)).ofLp i) (timeMeasure T) ∧
        ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), |(φ (s : ℝ)).ofLp i| ≤ M := by
    have hcomp : ContinuousOn (fun s : ℝ≥0 ↦ (φ (s : ℝ)).ofLp i) (Set.Icc (0 : ℝ≥0) T) :=
      (hφ_cont i).comp NNReal.continuous_coe.continuousOn
        fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcomp.norm).bddAbove
    have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ (φ (s : ℝ)).ofLp i) (timeMeasure T) := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact (hcomp.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) T))
    refine ⟨max 0 M₀, le_max_left _ _, haesm, ?_⟩
    filter_upwards [hs_ae] with s hs
    exact (hM₀ ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_right _ _)
  have hφ'X (i : n) : Integrable (fun p : ℝ≥0 × Ω ↦ (φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i)
      μ := by
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ (φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i) μ :=
      ((hφ'_tm i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
          ((hX i).memLp_timeMeasure hW_cont T).aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ |(φ' (p.1 : ℝ)).ofLp i| * S_vec p.2) μ :=
      (hφ'_tm i).abs.mul_prod hS_int
    refine hdom.mono' haesm ?_
    filter_upwards [hp_fst_ae, hp_snd_ae] with ⟨s, ω⟩ hs hc
    have hbdd : BddAbove ((fun r ↦ ‖X r ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hc.norm).bddAbove
    have hi_le : |(X s ω).ofLp i| ≤ S_vec ω := by
      have hi0 : |(X s ω).ofLp i| ≤ ‖X s ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (X s ω) i
      exact hi0.trans (le_csSup hbdd ⟨s, ⟨zero_le, hs.2⟩, rfl⟩)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hi_le (abs_nonneg _)
  have hφa (i : n) : Integrable (fun p : ℝ≥0 × Ω ↦ (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i)
      μ := by
    obtain ⟨M, _, hφ_m, hφ_le⟩ := hφ_tm_bound i
    have ha_int : Integrable (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2).ofLp i) μ :=
      ((hX i).brownianIntegrable_drift.memLp_timeMeasure T).integrable one_le_two
    have haesm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) μ :=
      (hφ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        ha_int.aestronglyMeasurable
    refine (ha_int.norm.const_mul M).mono' haesm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hφ_le]
      with ⟨s, ω⟩ hle
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hcoord (i : n) :
      (∫ ω, (φ (T : ℝ)).ofLp i * (X T ω).ofLp i ∂P) -
          (∫ ω, (φ 0).ofLp i * (X₀ ω).ofLp i ∂P) =
        ∫ p, ((φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i +
          (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) ∂μ := by
    let g (s : ℝ≥0) : ℝ := ∫ ω, (X s ω).ofLp i ∂P
    let g₀ : ℝ := ∫ ω, (X₀ ω).ofLp i ∂P
    let h (s : ℝ≥0) : ℝ := ∫ ω, (a s ω).ofLp i ∂P
    have hg_eq (s : ℝ≥0) (_ : s ≤ T) :
        g s = g₀ + ∫ u in Set.Ioc 0 s, h u ∂nnvolume :=
      (hX i).integral_eq hW_cont s
    have hh_int : Integrable h (timeMeasure T) :=
      (((hX i).brownianIntegrable_drift.memLp_timeMeasure T).integrable
        one_le_two).integral_prod_left
    have hφ_nn_eq (s : ℝ≥0) (hs : s ≤ T) :
        (φ (s : ℝ)).ofLp i = (φ 0).ofLp i + ∫ u in Set.Ioc 0 s, (φ' (u : ℝ)).ofLp i ∂nnvolume := by
      rw [setIntegral_Ioc_coe_nnvolume' (fun r ↦ (φ' r).ofLp i)]
      exact hφ_add i (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    obtain ⟨hibp, _⟩ := ibp_affine_setIntegral_Ioc' hh_int (hφ'_tm i) hg_eq hφ_nn_eq
    have hlhs : (∫ ω, (φ (T : ℝ)).ofLp i * (X T ω).ofLp i ∂P) -
        (∫ ω, (φ 0).ofLp i * (X₀ ω).ofLp i ∂P) =
        g T * (φ (T : ℝ)).ofLp i - g₀ * (φ 0).ofLp i := by
      rw [integral_const_mul, integral_const_mul]; dsimp only [g, g₀]; ring
    have hrhs_fub : ∫ p, ((φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i +
        (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) ∂μ =
        ∫ s in Set.Ioc 0 T, (g s * (φ' (s : ℝ)).ofLp i + (φ (s : ℝ)).ofLp i * h s) ∂nnvolume := by
      have hadd_int : Integrable (fun p : ℝ≥0 × Ω ↦
          (φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i +
            (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) μ :=
        (hφ'X i).add (hφa i)
      rw [integral_prod _ hadd_int, timeMeasure_eq_nnvolume_restrict]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hX_s_ae : ∀ᵐ s ∂nnvolume, s ∈ Set.Ioc 0 T →
          Integrable (fun ω ↦ (X s ω).ofLp i) P := by
        have h1 := (((hX i).memLp_timeMeasure hW_cont T).integrable one_le_two).prod_right_ae
        rw [timeMeasure_eq_nnvolume_restrict] at h1
        exact (ae_restrict_iff' measurableSet_Ioc).mp h1
      have ha_s_ae : ∀ᵐ s ∂nnvolume, s ∈ Set.Ioc 0 T →
          Integrable (fun ω ↦ (a s ω).ofLp i) P := by
        have h1 := (((hX i).brownianIntegrable_drift.memLp_timeMeasure T).integrable
          one_le_two).prod_right_ae
        rw [timeMeasure_eq_nnvolume_restrict] at h1
        exact (ae_restrict_iff' measurableSet_Ioc).mp h1
      filter_upwards [hX_s_ae, ha_s_ae] with s hsX hsa hs
      rw [integral_add ((hsX hs).const_mul _) ((hsa hs).const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [g, h]; ring
    rw [hlhs, hrhs_fub, hibp]
  have hint_XT (i : n) : Integrable (fun ω ↦ (φ (T : ℝ)).ofLp i * (X T ω).ofLp i) P :=
    (((hX i).memLp_X T).integrable one_le_two).const_mul _
  have hint_X0 (i : n) : Integrable (fun ω ↦ (φ 0).ofLp i * (X₀ ω).ofLp i) P :=
    (((hX i).memLp_init).integrable one_le_two).const_mul _
  have hlhs_T : ∫ ω, (φ (T : ℝ)).ofLp ⬝ᵥ (X T ω).ofLp ∂P =
      ∑ i : n, ∫ ω, (φ (T : ℝ)).ofLp i * (X T ω).ofLp i ∂P := by
    simp_rw [dotProduct]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_XT i
  have hlhs_0 : ∫ ω, (φ 0).ofLp ⬝ᵥ (X₀ ω).ofLp ∂P =
      ∑ i : n, ∫ ω, (φ 0).ofLp i * (X₀ ω).ofLp i ∂P := by
    simp_rw [dotProduct]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_X0 i
  have hrhs : ∫ p, ((φ' (p.1 : ℝ)).ofLp ⬝ᵥ (X p.1 p.2).ofLp +
      (φ (p.1 : ℝ)).ofLp ⬝ᵥ (a p.1 p.2).ofLp) ∂μ =
      ∑ i : n, ∫ p, ((φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i +
        (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) ∂μ := by
    have hrew : (fun p : ℝ≥0 × Ω ↦ (φ' (p.1 : ℝ)).ofLp ⬝ᵥ (X p.1 p.2).ofLp +
        (φ (p.1 : ℝ)).ofLp ⬝ᵥ (a p.1 p.2).ofLp) =
        fun p ↦ ∑ i : n, ((φ' (p.1 : ℝ)).ofLp i * (X p.1 p.2).ofLp i +
          (φ (p.1 : ℝ)).ofLp i * (a p.1 p.2).ofLp i) := by
      ext p; simp only [dotProduct, Finset.sum_add_distrib]
    rw [hrew]
    exact integral_finsetSum Finset.univ fun i _ ↦ (hφ'X i).add (hφa i)
  rw [hlhs_T, hlhs_0, ← Finset.sum_sub_distrib, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

end ACTimeVaryingItoQuad

/-! ### 3. Domain-Authentic Positive AC Witness -/

section Witnesses

/-- **Positive AC witness**: on `MultiWienerSpace (Fin 1)` with `X₀ = (1, 0)ᵀ`, `a = 0`, and
diagonal diffusion `b₀ = (1, 0)ᵀ`, the piecewise-affine symmetric matrix curve
`Q(t) = min t 1 • I₂` has a jump-discontinuous $L^1$ derivative `Q'(t) = 1_{(0, 1]}(t) • I₂`
(failing $C^1$ differentiability at `t = 1`), yet satisfies the AC product-measure quadratic Itô
identity on `[0, 2]`:
$$\mathbb{E}[X(2)^\top Q(2) X(2)] - \mathbb{E}[X_0^\top Q(0) X_0] = 3.$$ -/
theorem exists_ac_quadForm_ito_witness_fin_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (X₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (b : Fin 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (Q Q' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      IsVectorMultiItoProcess ℱ W P hW X X₀ 0 b ∧
      (¬ ContinuousOn (fun u ↦ Q' u 0 0) (Set.Icc 0 2)) ∧
      (∫ ω, (X 2 ω).ofLp ⬝ᵥ (Q 2 *ᵥ (X 2 ω).ofLp) ∂P) -
          (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) = 3 ∧
      (∫ ω, (X 2 ω).ofLp ⬝ᵥ (Q 2 *ᵥ (X 2 ω).ofLp) ∂P) -
          (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) =
        ∫ p, ((X p.1 p.2).ofLp ⬝ᵥ (Q' (p.1 : ℝ) *ᵥ (X p.1 p.2).ofLp) +
          2 * ((X p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ
            ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) p.1 p.2).ofLp)) +
          ∑ j : Fin 1, (b j p.1 p.2).ofLp ⬝ᵥ (Q (p.1 : ℝ) *ᵥ (b j p.1 p.2).ofLp))
            ∂((timeMeasure 2).prod P) := by
  let Ω := MultiWienerSpace (Fin 1)
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let B : ℝ≥0 → Ω → ℝ := multiWienerCoord (κ := Fin 1) 0
  let hB : IsFilteredPreBrownianReal ℱ B P := isFilteredPreBrownianReal_multiWienerCoord 0
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ ↦ B
  let hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P := fun _ ↦ hB
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun _ ↦ .of_forall (continuous_multiWienerCoord 0)
  have hW_orth : IsCrossOrthogonalBrownian ℱ W P hW :=
    isCrossOrthogonalBrownian_of_subsingleton
  let x₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀_vec
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 ![1 + B t ω, 0]
  let b : Fin 1 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ x₀_vec
  have hB_pred : IsStronglyPredictable ℱ B :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable)
      (continuous_multiWienerCoord 0)
  have hB_lp (t : ℝ≥0) : MemLp (B t) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t) 2
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hI0 : hB.itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 := hB.itoIntegral_zero_indist (hW_cont 0)
  have hI1 : hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) ≡ᵐ[P] B := hB.itoIntegral_one_indist (hW_cont 0)
  have hX_proc : IsVectorMultiItoProcess ℱ W P hW X X₀ 0 b := by
    intro i
    fin_cases i
    · dsimp only [Fin.zero_eta]
      rw [isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const 1, hB_pred.const_add 1,
        .of_forall fun ω ↦ continuous_const.add (continuous_multiWienerCoord 0 ω),
        fun t ↦ (memLp_const 1).add (hB_lp t),
        hbi_const 0, fun _ ↦ hbi_const 1, fun t ↦ ?_⟩
      filter_upwards [hI1.ae_eq_eval t] with ω hω
      have hω' : (hW 0).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = B t ω := hω
      simp [X, X₀, x₀_vec, b, hω']
    · dsimp only [Fin.mk_one]
      rw [isMultiItoProcess_iff]
      refine ⟨stronglyMeasurable_const, memLp_const 0, stronglyMeasurable_const,
        .of_forall fun _ ↦ continuous_const, fun _ ↦ memLp_const 0,
        hbi_const 0, fun _ ↦ hbi_const 0, fun t ↦ ?_⟩
      filter_upwards [hI0.ae_eq_eval t] with ω hω
      have hω' : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hω
      simp [X, X₀, x₀_vec, b, hω']
  let Q (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := min (max u 0) 1 • 1
  let Q' (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1) u
  have hQ_symm (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 2) : (Q u).IsSymm :=
    Matrix.isSymm_one.smul (min (max u 0) 1)
  have hQ'_eval (u : ℝ) (i k : Fin 2) :
      Q' u i k = (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i k) u := by
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1 <;> simp [Q', hu]
  have hQ'_int (i k : Fin 2) : IntegrableOn (fun u ↦ Q' u i k) (Set.Icc (0 : ℝ) 2) := by
    simp_rw [hQ'_eval]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioc
  have hQ_eq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 2) (i k : Fin 2) :
      Q s i k = Q 0 i k + ∫ u in (0 : ℝ)..s, Q' u i k := by
    have hQ0 : Q 0 i k = 0 := by simp [Q]
    rw [hQ0, zero_add]
    simp_rw [hQ'_eval]
    rw [intervalIntegral.integral_of_le hs.1,
      setIntegral_indicator measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) s ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (min s 1) by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]; tauto,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_min hs.1 zero_le_one),
      sub_zero]
    simp [Q, max_eq_left hs.1]
  have hnot_cont : ¬ ContinuousOn (fun u ↦ Q' u 0 0) (Set.Icc (0 : ℝ) 2) := by
    intro hc
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨zero_le_one, by norm_num⟩
    have hlim : Tendsto (fun u ↦ Q' u 0 0) (𝓝[Set.Icc (0 : ℝ) 2] 1) (𝓝 (Q' 1 0 0)) := hc 1 h1
    have hsub : 𝓝[Set.Ioo (1 : ℝ) 2] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 2] 1 :=
      nhdsWithin_mono 1 (fun x hx ↦ ⟨zero_le_one.trans hx.1.le, hx.2.le⟩)
    have h0_ev : (fun u ↦ Q' u 0 0) =ᶠ[𝓝[Set.Ioo (1 : ℝ) 2] 1] fun _ ↦ (0 : ℝ) := by
      refine eventually_nhdsWithin_of_forall fun u hu ↦ ?_
      simp [Q', show ¬ u ∈ Set.Ioc (0 : ℝ) 1 from fun h ↦ absurd h.2 (not_le_of_gt hu.1)]
    have h0_lim : Tendsto (fun u ↦ Q' u 0 0) (𝓝[Set.Ioo (1 : ℝ) 2] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' h0_ev.symm
    have hne : (𝓝[Set.Ioo (1 : ℝ) 2] (1 : ℝ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]; exact left_mem_Icc.mpr (by norm_num)
    have hEq := tendsto_nhds_unique (hlim.mono_left hsub) h0_lim
    have hval1 : Q' 1 0 0 = 1 := by simp [Q']
    linarith
  have hB2_law : HasLaw (B 2) (gaussianReal 0 2) P := by
    have hsub := hB.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 2)
    have heq : B 2 - B 0 = B 2 := by ext ω; simp [B, multiWienerCoord_zero]
    rwa [heq, tsub_zero] at hsub
  have hB2_lp : MemLp (B 2) 2 P := hB_lp 2
  have hB2_int : Integrable (B 2) P := hB2_lp.integrable one_le_two
  have hB2_sq_int : Integrable (fun ω ↦ (B 2 ω) ^ 2) P := hB2_lp.integrable_sq
  have hB2_mean : ∫ ω, B 2 ω ∂P = 0 := by
    have h := hB2_law.integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa [integral_id_gaussianReal] using h
  have hB2_sq : ∫ ω, (B 2 ω) ^ 2 ∂P = 2 := by
    have h := hB2_law.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_apply] at h; rw [h, integral_sq_gaussianReal]; norm_num
  have hlhs_val : (∫ ω, (X 2 ω).ofLp ⬝ᵥ (Q 2 *ᵥ (X 2 ω).ofLp) ∂P) -
      (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) = 3 := by
    have hQ2 : Q 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Q]
    have hQ0 : Q 0 = 0 := by simp [Q]
    have hint1 : (∫ ω, (X 2 ω).ofLp ⬝ᵥ (Q 2 *ᵥ (X 2 ω).ofLp) ∂P) =
        ∫ ω, ((1 : ℝ) + 2 * B 2 ω + (B 2 ω) ^ 2) ∂P := by
      rw [hQ2]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, X]
      simp; ring
    have hint0 : (∫ ω, (X₀ ω).ofLp ⬝ᵥ (Q 0 *ᵥ (X₀ ω).ofLp) ∂P) = 0 := by
      simp [hQ0]
    rw [hint1, hint0, sub_zero,
      integral_add (f := fun ω ↦ (1 : ℝ) + 2 * B 2 ω) (g := fun ω ↦ (B 2 ω) ^ 2)
        ((integrable_const _).add (hB2_int.const_mul 2)) hB2_sq_int,
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ 2 * B 2 ω)
        (integrable_const _) (hB2_int.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul, hB2_mean, hB2_sq]
    norm_num
  have hform := hX_proc.integral_quadForm_sub_eq_prod_of_eq_add_intervalIntegral
    hW_cont hW_orth (T := 2) hQ_symm hQ'_int hQ_eq
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, X, X₀, b, Q, Q', hnt, hW_cont, hW_orth,
    hX_proc, hnot_cont, hlhs_val, hform⟩

end Witnesses

end ProbabilityTheory

end
end
