module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Upper Semicontinuity and Existence of Continuum Lozenge Variational Maximizers

This module establishes the Cohn--Kenyon--Propp continuum variational existence theorem for planar
lozenge tilings strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Box-averaged finite-difference gradients**: defines the shrunken inner regions
   `innerBoxRegion R ε` and `innerSymBoxRegion R ε` together with the explicit box-averaged
   finite-difference gradient `boxAvgGrad ε H z`. Proves via one-dimensional Lipschitz absolute
   continuity (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) and Fubini's theorem that
   `boxAvgGrad ε H z` equals the Lebesgue average of `gradientPair H` over `z + (0, ε]²`, hence
   lies in `closedSlopeTriangle`, and converges pointwise to `gradientPair H z` at every point of
   differentiability as `ε → 0⁺`.
2. **Jensen, spatial Fubini, uniform stability, and `ε → 0⁺` limit**: combines
   `ConcaveOn.le_map_set_average` with Fubini and translation invariance of Lebesgue measure to
   bound `lozengeEntropy R H - σ(2/3, -1/3) * volume.real (R \ innerSymBoxRegion R ε)` above by
   `∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z)`, proves continuity of the
   box-averaged entropy under uniform convergence on `closure R`, and proves convergence to
   `lozengeEntropy R H` as `ε → 0⁺` via dominated convergence.
3. **Closedness and upper semicontinuity of `lozengeEntropy`**: proves that `IsAdmissibleHeight R`
   and `admissibleExtensions R h` are closed under uniform convergence on `closure R`, and proves
   `lozengeEntropy_upperSemicontinuous` and `lozengeEntropy_le_of_tendsto`.
4. **Unconditional existence, liquid-region gradient uniqueness, and hexagon witness**: combines
   upper semicontinuity with Arzelà--Ascoli compactness
   (`isCompact_admissibleContinuousMapSet_of_isOpen_nonempty`) to prove
   `exists_lozengeEntropy_maximizer`, records almost-everywhere liquid-region gradient uniqueness
   `ae_gradientPair_eq_or_boundary_of_isMaximizer`, and exhibits a concrete strictly positive
   entropy maximizer on `continuumUnitHexagon`
   (`exists_lozengeEntropy_maximizer_continuumUnitHexagon`).

## Main declarations

- `Combinatorics.LozengeTiling.innerBoxRegion`,
  `Combinatorics.LozengeTiling.innerSymBoxRegion`,
  `Combinatorics.LozengeTiling.boxAvgGrad`,
  `Combinatorics.LozengeTiling.boxAvgGrad_eq_setAverage_gradientPair`,
  `Combinatorics.LozengeTiling.boxAvgGrad_mem_closedSlopeTriangle`,
  `Combinatorics.LozengeTiling.tendsto_boxAvgGrad_of_differentiableAt`
- `Combinatorics.LozengeTiling.lozengeEntropy_sub_le_integral_boxAvgGrad`,
  `Combinatorics.LozengeTiling.tendsto_integral_boxAvgGrad_of_tendstoUniformlyOn`,
  `Combinatorics.LozengeTiling.tendsto_integral_boxAvgGrad_lozengeEntropy`
- `Combinatorics.LozengeTiling.isAdmissibleHeight_of_tendstoUniformlyOn`,
  `Combinatorics.LozengeTiling.mem_admissibleExtensions_of_tendstoUniformlyOn`,
  `Combinatorics.LozengeTiling.lozengeEntropy_upperSemicontinuous`,
  `Combinatorics.LozengeTiling.lozengeEntropy_le_of_tendsto`
- `Combinatorics.LozengeTiling.exists_lozengeEntropy_maximizer`,
  `Combinatorics.LozengeTiling.ae_gradientPair_eq_or_boundary_of_isMaximizer`,
  `Combinatorics.LozengeTiling.exists_lozengeEntropy_maximizer_continuumUnitHexagon`
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Filter MeasureTheory Real Set Topology

/-! ### 1. Inner Box Regions and Box-Averaged Gradients -/

/-- Points `z ∈ R` whose translated closed square `z + [0, ε] × [0, ε]` stays inside `R`. -/
def innerBoxRegion (R : Set (ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R | ∀ y ∈ Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε, z + y ∈ R}

@[simp, grind =]
theorem mem_innerBoxRegion {R : Set (ℝ × ℝ)} {ε : ℝ} {z : ℝ × ℝ} :
    z ∈ innerBoxRegion R ε ↔ z ∈ R ∧ ∀ y ∈ Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε, z + y ∈ R :=
  Iff.rfl

/-- `innerBoxRegion R ε` is contained in `R`. -/
theorem innerBoxRegion_subset (R : Set (ℝ × ℝ)) (ε : ℝ) : innerBoxRegion R ε ⊆ R :=
  fun _ hz ↦ hz.1

private lemma isOpen_innerCompactRegion {R K : Set (ℝ × ℝ)} (hR : IsOpen R) (hK : IsCompact K) :
    IsOpen {z ∈ R | ∀ y ∈ K, z + y ∈ R} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hW : IsOpen ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2) ⁻¹' R) := hR.preimage continuous_add
  have hsub : ({z} : Set (ℝ × ℝ)) ×ˢ K ⊆ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2) ⁻¹' R := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    rw [mem_singleton_iff] at hu
    subst hu
    exact hz.2 y hy
  obtain ⟨U, V, hU_open, _, hzU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW hsub
  refine ⟨U ∩ R, ?_, hU_open.inter hR, ⟨hzU rfl, hz.1⟩⟩
  rintro u ⟨huU, huR⟩
  exact ⟨huR, fun y hy ↦ hUV (mk_mem_prod huU (hKV hy))⟩

/-- For an open region `R`, `innerBoxRegion R ε` is open. -/
theorem isOpen_innerBoxRegion {R : Set (ℝ × ℝ)} (hR : IsOpen R) (ε : ℝ) :
    IsOpen (innerBoxRegion R ε) :=
  isOpen_innerCompactRegion hR (isCompact_Icc.prod isCompact_Icc)

/-- Points `z ∈ R` whose translated symmetric closed square `z + [-ε, ε] × [-ε, ε]` stays inside
`R`. -/
def innerSymBoxRegion (R : Set (ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ R | ∀ w ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, z + w ∈ R}

@[simp, grind =]
theorem mem_innerSymBoxRegion {R : Set (ℝ × ℝ)} {ε : ℝ} {z : ℝ × ℝ} :
    z ∈ innerSymBoxRegion R ε ↔ z ∈ R ∧ ∀ w ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, z + w ∈ R :=
  Iff.rfl

/-- `innerSymBoxRegion R ε` is contained in `R`. -/
theorem innerSymBoxRegion_subset (R : Set (ℝ × ℝ)) (ε : ℝ) : innerSymBoxRegion R ε ⊆ R :=
  fun _ hz ↦ hz.1

/-- For an open region `R`, `innerSymBoxRegion R ε` is open. -/
theorem isOpen_innerSymBoxRegion {R : Set (ℝ × ℝ)} (hR : IsOpen R) (ε : ℝ) :
    IsOpen (innerSymBoxRegion R ε) :=
  isOpen_innerCompactRegion hR (isCompact_Icc.prod isCompact_Icc)

private lemma sub_mem_innerBoxRegion_of_mem_innerSymBoxRegion {R : Set (ℝ × ℝ)} {ε : ℝ}
    {w y : ℝ × ℝ} (hw : w ∈ innerSymBoxRegion R ε) (hy : y ∈ Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε) :
    w - y ∈ innerBoxRegion R ε := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · have hneg : -y ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
        linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
    simpa [sub_eq_add_neg] using hw.2 (-y) hneg
  · have hdiff : u - y ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
        linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2, hy.1.1, hy.1.2, hy.2.1, hy.2.2]
    have heq : w - y + u = w + (u - y) := by abel
    rw [heq]
    exact hw.2 (u - y) hdiff

/-- For any bounded open region `R`, the Lebesgue measure of `R \ innerSymBoxRegion R ε` vanishes
as `ε → 0⁺`. -/
theorem tendsto_volume_real_diff_innerSymBoxRegion {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) :
    Tendsto (fun ε : ℝ ↦ volume.real (R \ innerSymBoxRegion R ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F : ℝ → (ℝ × ℝ) → ℝ := fun ε ↦ (R \ innerSymBoxRegion R ε).indicator (fun _ ↦ (1 : ℝ))
  have hmeas : ∀ ε : ℝ, MeasurableSet (R \ innerSymBoxRegion R ε) := fun ε ↦
    hR.measurableSet.diff (isOpen_innerSymBoxRegion hR ε).measurableSet
  have hint_eq : ∀ ε : ℝ, ∫ z in R, F ε z = volume.real (R \ innerSymBoxRegion R ε) := by
    intro ε
    rw [MeasureTheory.setIntegral_indicator (hmeas ε),
      inter_eq_right.mpr sdiff_subset, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ z in R, F ε z) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in R, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε ↦
        (aestronglyMeasurable_const.indicator (hmeas ε))
    · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
        dsimp only [F]
        by_cases hz : z ∈ R \ innerSymBoxRegion R ε
        · simp [indicator_of_mem hz]
        · simp [indicator_of_notMem hz]
    · exact integrableOn_const hbdd.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hR.measurableSet] with z hz
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hR z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
      have hz_sym : z ∈ innerSymBoxRegion R ε := by
        refine ⟨hz, fun w hw ↦ hr_ball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
        have hw1 : |w.1| ≤ ε := abs_le.mpr hw.1
        have hw2 : |w.2| ≤ ε := abs_le.mpr hw.2
        simpa [Real.norm_eq_abs] using (max_le hw1 hw2).trans_lt hε.2
      simp [F, indicator_of_notMem, hz_sym]
  simpa only [hint_eq, integral_zero] using hdom

/-- Explicit box-averaged finite-difference slope vector of `H` over the square `z + [0, ε]²`. -/
noncomputable def boxAvgGrad (ε : ℝ) (H : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (ε⁻¹ ^ 2 * ∫ t in (0 : ℝ)..ε, (H (z.1 + ε, z.2 + t) - H (z.1, z.2 + t)),
   ε⁻¹ ^ 2 * ∫ s in (0 : ℝ)..ε, (H (z.1 + s, z.2 + ε) - H (z.1 + s, z.2)))

theorem boxAvgGrad_def (ε : ℝ) (H : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    boxAvgGrad ε H z =
      (ε⁻¹ ^ 2 * ∫ t in (0 : ℝ)..ε, (H (z.1 + ε, z.2 + t) - H (z.1, z.2 + t)),
       ε⁻¹ ^ 2 * ∫ s in (0 : ℝ)..ε, (H (z.1 + s, z.2 + ε) - H (z.1 + s, z.2))) := by
  rfl

@[simp, grind =]
theorem boxAvgGrad_fst (ε : ℝ) (H : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    (boxAvgGrad ε H z).1 =
      ε⁻¹ ^ 2 * ∫ t in (0 : ℝ)..ε, (H (z.1 + ε, z.2 + t) - H (z.1, z.2 + t)) := by
  rfl

@[simp, grind =]
theorem boxAvgGrad_snd (ε : ℝ) (H : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) :
    (boxAvgGrad ε H z).2 =
      ε⁻¹ ^ 2 * ∫ s in (0 : ℝ)..ε, (H (z.1 + s, z.2 + ε) - H (z.1 + s, z.2)) := by
  rfl

private lemma mem_closure_of_innerBox {R : Set (ℝ × ℝ)} {ε : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ innerBoxRegion R ε) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) ε)
    (hb : b ∈ Icc (0 : ℝ) ε) : (z.1 + a, z.2 + b) ∈ closure R := by
  have h : (z.1 + a, z.2 + b) = z + (a, b) := by ext <;> simp
  rw [h]
  exact subset_closure (hz.2 (a, b) ⟨ha, hb⟩)

private lemma volume_Ioc_prod_Ioc {ε : ℝ} (hε : 0 < ε) :
    volume (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) = ENNReal.ofReal (ε ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul hε.le, sq]

private lemma volume_real_Ioc_prod_Ioc {ε : ℝ} (hε : 0 < ε) :
    volume.real (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) = ε ^ 2 := by
  rw [Measure.real, volume_Ioc_prod_Ioc hε, ENNReal.toReal_ofReal (sq_nonneg ε)]

private lemma ae_translate_on_box {R : Set (ℝ × ℝ)} (hR : IsOpen R) {ε : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ innerBoxRegion R ε) {P : (ℝ × ℝ) → Prop}
    (hP : ∀ᵐ u ∂(volume.restrict R), P u) :
    ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε)), P (z + y) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hsub : {y | ¬ P (z + y)} ∩ (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) ⊆
      (fun y : ℝ × ℝ ↦ z + y) ⁻¹' ({u | ¬ P u} ∩ R) := by
    intro y ⟨hnot, hy⟩
    exact ⟨hnot, hz.2 y ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩⟩
  have hmeas_zero : volume ({u | ¬ P u} ∩ R) = 0 := by
    have h1 : volume.restrict R {u | ¬ P u} = 0 := by rwa [← ae_iff]
    rwa [Measure.restrict_apply' hR.measurableSet] at h1
  have hmp : MeasurePreserving (fun y : ℝ × ℝ ↦ z + y) volume volume :=
    measurePreserving_add_left volume z
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioc.prod measurableSet_Ioc)]
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage_emb (measurableEmbedding_addLeft z)]
  exact hmeas_zero

private lemma norm_le_one_of_mem_closedSlopeTriangle {p : ℝ × ℝ}
    (hp : p ∈ closedSlopeTriangle) : ‖p‖ ≤ 1 := by
  rcases hp with ⟨h1, h2, h3, h4, _⟩
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨h3, by linarith⟩)

private lemma integrableOn_gradientPair_translate_box {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    IntegrableOn (fun y : ℝ × ℝ ↦ gradientPair H (z + y))
      (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Ioc_prod_Ioc hε]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound
    (((measurable_gradientPair H).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    1 ?_
  filter_upwards [ae_translate_on_box (P := fun u ↦ gradientPair H u ∈ closedSlopeTriangle)
    hR hz hH.2] with y hy
  exact norm_le_one_of_mem_closedSlopeTriangle hy

private lemma integral_gradientPair_fst_box {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    ∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, (gradientPair H (z + y)).1 =
      ∫ t in (0 : ℝ)..ε, (H (z.1 + ε, z.2 + t) - H (z.1, z.2 + t)) := by
  have hint_prod : Integrable (fun y : ℝ × ℝ ↦ (gradientPair H (z + y)).1)
      ((volume.restrict (Ioc (0 : ℝ) ε)).prod (volume.restrict (Ioc (0 : ℝ) ε))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp
      (integrableOn_gradientPair_translate_box hR hH hε hz)
  have hdiff_ae : ∀ᵐ y ∂((volume.restrict (Ioc (0 : ℝ) ε)).prod (volume.restrict (Ioc (0 : ℝ) ε))),
      DifferentiableAt ℝ H (z + y) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_translate_on_box (P := fun u ↦ DifferentiableAt ℝ H u) hR hz
      (hH.ae_differentiableAt hR)
  have hdiff_swap : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) ε)),
      ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) ε)), DifferentiableAt ℝ H (z.1 + s, z.2 + t) := by
    have hsw : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) ε)).prod (volume.restrict (Ioc (0 : ℝ) ε))),
        DifferentiableAt ℝ H (z + p.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_ae
    refine (Measure.ae_ae_of_ae_prod hsw).mono fun t ht ↦ ht.mono fun s hs ↦ ?_
    have heq : (z.1 + s, z.2 + t) = z + (t, s).swap := by ext <;> simp
    rwa [heq]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_prod, intervalIntegral.integral_of_le hε.le]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hdiff_swap, ae_restrict_mem measurableSet_Ioc] with t ht_diff ht_mem
  let g : ℝ → ℝ := fun s ↦ H (z.1 + s, z.2 + t)
  have hg_lip : LipschitzOnWith 2 g (uIcc (0 : ℝ) ε) := by
    rw [uIcc_of_le hε.le]
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have hm1 := mem_closure_of_innerBox hz hs₁ (Ioc_subset_Icc_self ht_mem)
    have hm2 := mem_closure_of_innerBox hz hs₂ (Ioc_subset_Icc_self ht_mem)
    have hstep := hH.lipschitzOnWith.dist_le_mul _ hm1 _ hm2
    have hdist : dist (z.1 + s₁, z.2 + t) (z.1 + s₂, z.2 + t) = dist s₁ s₂ := by
      simp [Prod.dist_eq]
    simpa [g, hdist] using hstep
  have hg_ac : AbsolutelyContinuousOnInterval g 0 ε := hg_lip.absolutelyContinuousOnInterval
  have hftc : ∫ s in Ioc (0 : ℝ) ε, deriv g s = H (z.1 + ε, z.2 + t) - H (z.1, z.2 + t) := by
    rw [← intervalIntegral.integral_of_le hε.le, hg_ac.integral_deriv_eq_sub]
    simp [g]
  rw [← hftc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ht_diff] with s hs_diff
  have hline : HasDerivAt (fun r : ℝ ↦ (z.1 + r, z.2 + t)) ((1 : ℝ), (0 : ℝ)) s :=
    ((hasDerivAt_id s).const_add z.1).prodMk (hasDerivAt_const s (z.2 + t))
  have hcomp : HasDerivAt g (fderiv ℝ H (z.1 + s, z.2 + t) (1, 0)) s :=
    hs_diff.hasFDerivAt.comp_hasDerivAt s hline
  have hzadd : z + (s, t) = (z.1 + s, z.2 + t) := by ext <;> simp
  rw [hzadd, hcomp.deriv, gradientPair_fst]

private lemma integral_gradientPair_snd_box {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    ∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, (gradientPair H (z + y)).2 =
      ∫ s in (0 : ℝ)..ε, (H (z.1 + s, z.2 + ε) - H (z.1 + s, z.2)) := by
  have hint_prod : Integrable (fun y : ℝ × ℝ ↦ (gradientPair H (z + y)).2)
      ((volume.restrict (Ioc (0 : ℝ) ε)).prod (volume.restrict (Ioc (0 : ℝ) ε))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp
      (integrableOn_gradientPair_translate_box hR hH hε hz)
  have hdiff_ae : ∀ᵐ y ∂((volume.restrict (Ioc (0 : ℝ) ε)).prod (volume.restrict (Ioc (0 : ℝ) ε))),
      DifferentiableAt ℝ H (z + y) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ae_translate_on_box (P := fun u ↦ DifferentiableAt ℝ H u) hR hz
      (hH.ae_differentiableAt hR)
  have hdiff_iter : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) ε)),
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) ε)), DifferentiableAt ℝ H (z.1 + s, z.2 + t) := by
    refine (Measure.ae_ae_of_ae_prod hdiff_ae).mono fun s hs ↦ hs.mono fun t ht ↦ ?_
    have heq : (z.1 + s, z.2 + t) = z + (s, t) := by ext <;> simp
    rwa [heq]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod _ hint_prod, intervalIntegral.integral_of_le hε.le]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hdiff_iter, ae_restrict_mem measurableSet_Ioc] with s hs_diff hs_mem
  let g : ℝ → ℝ := fun t ↦ H (z.1 + s, z.2 + t)
  have hg_lip : LipschitzOnWith 2 g (uIcc (0 : ℝ) ε) := by
    rw [uIcc_of_le hε.le]
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hm1 := mem_closure_of_innerBox hz (Ioc_subset_Icc_self hs_mem) ht₁
    have hm2 := mem_closure_of_innerBox hz (Ioc_subset_Icc_self hs_mem) ht₂
    have hstep := hH.lipschitzOnWith.dist_le_mul _ hm1 _ hm2
    have hdist : dist (z.1 + s, z.2 + t₁) (z.1 + s, z.2 + t₂) = dist t₁ t₂ := by
      simp [Prod.dist_eq]
    simpa [g, hdist] using hstep
  have hg_ac : AbsolutelyContinuousOnInterval g 0 ε := hg_lip.absolutelyContinuousOnInterval
  have hftc : ∫ t in Ioc (0 : ℝ) ε, deriv g t = H (z.1 + s, z.2 + ε) - H (z.1 + s, z.2) := by
    rw [← intervalIntegral.integral_of_le hε.le, hg_ac.integral_deriv_eq_sub]
    simp [g]
  rw [← hftc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hs_diff] with t ht_diff
  have hline : HasDerivAt (fun r : ℝ ↦ (z.1 + s, z.2 + r)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (z.1 + s)).prodMk ((hasDerivAt_id t).const_add z.2)
  have hcomp : HasDerivAt g (fderiv ℝ H (z.1 + s, z.2 + t) (0, 1)) t :=
    ht_diff.hasFDerivAt.comp_hasDerivAt t hline
  have hzadd : z + (s, t) = (z.1 + s, z.2 + t) := by ext <;> simp
  rw [hzadd, hcomp.deriv, gradientPair_snd]

/-- Exact box-average identity via one-dimensional Lipschitz FTC and Fubini: for every admissible
height function `H` on open `R`, `ε > 0`, and `z ∈ innerBoxRegion R ε`, `boxAvgGrad ε H z` equals
the Lebesgue average of `gradientPair H` over `z + (0, ε] × (0, ε]`. -/
theorem boxAvgGrad_eq_setAverage_gradientPair {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    boxAvgGrad ε H z =
      ⨍ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, gradientPair H (z + y) ∂volume := by
  have hint := integrableOn_gradientPair_translate_box hR hH hε hz
  have hfst : (∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, gradientPair H (z + y)).1 =
      ∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, (gradientPair H (z + y)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint).symm
  have hsnd : (∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, gradientPair H (z + y)).2 =
      ∫ y in Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε, (gradientPair H (z + y)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint).symm
  rw [setAverage_eq, volume_real_Ioc_prod_Ioc hε]
  ext
  · rw [boxAvgGrad_fst, Prod.smul_fst, smul_eq_mul, hfst,
      integral_gradientPair_fst_box hR hH hε hz, inv_pow]
  · rw [boxAvgGrad_snd, Prod.smul_snd, smul_eq_mul, hsnd,
      integral_gradientPair_snd_box hR hH hε hz, inv_pow]

/-- Every box-averaged gradient `boxAvgGrad ε H z` of an admissible height function `H` on open `R`
lies in `closedSlopeTriangle` for `ε > 0` and `z ∈ innerBoxRegion R ε`. -/
theorem boxAvgGrad_mem_closedSlopeTriangle {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    boxAvgGrad ε H z ∈ closedSlopeTriangle := by
  rw [boxAvgGrad_eq_setAverage_gradientPair hR hH hε hz]
  have hvol_ne0 : volume (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) ≠ 0 := by
    rw [volume_Ioc_prod_Ioc hε]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  have hvol_ne_top : volume (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) ≠ ⊤ := by
    rw [volume_Ioc_prod_Ioc hε]
    exact ENNReal.ofReal_ne_top
  have hint_g := integrableOn_gradientPair_translate_box hR hH hε hz
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_ne_top.lt_top⟩
  have hint_σ : IntegrableOn (fun y : ℝ × ℝ ↦ lozengeSurfaceTension (gradientPair H (z + y)))
      (Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε) volume := by
    have hmeas_σ : Measurable (fun y : ℝ × ℝ ↦ lozengeSurfaceTension (gradientPair H (z + y))) :=
      continuous_lozengeSurfaceTension.measurable.comp
        ((measurable_gradientPair H).comp (measurable_const.add measurable_id))
    refine Integrable.of_bound hmeas_σ.aestronglyMeasurable
      (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
    exact lozengeSurfaceTension_le_barycenter _
  exact (concaveOn_lozengeSurfaceTension_closedSlopeTriangle.set_average_mem_hypograph
    continuous_lozengeSurfaceTension.continuousOn isClosed_closedSlopeTriangle
    hvol_ne0 hvol_ne_top
    (ae_translate_on_box (P := fun u ↦ gradientPair H u ∈ closedSlopeTriangle) hR hz hH.2)
    hint_g hint_σ).1

private lemma ball_mem_innerBoxRegion {R : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r ε : ℝ}
    (hz : z ∈ R) (hr_ball : Metric.ball z r ⊆ R) (hε : ε ∈ Ioo (0 : ℝ) r) :
    z ∈ innerBoxRegion R ε := by
  refine ⟨hz, fun y hy ↦ hr_ball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt ((abs_of_nonneg hy.1.1).trans_le hy.1.2 |>.trans_lt hε.2)
    ((abs_of_nonneg hy.2.1).trans_le hy.2.2 |>.trans_lt hε.2)

private lemma boxAvg_diff_bound {ε C : ℝ} (hε : 0 < ε) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ε) (hg : IntervalIntegrable g volume 0 ε)
    (hb : ∀ t ∈ Icc (0 : ℝ) ε, |f t - g t| ≤ C) :
    |(ε⁻¹ ^ 2 * ∫ t in (0 : ℝ)..ε, f t) - (ε⁻¹ ^ 2 * ∫ t in (0 : ℝ)..ε, g t)| ≤ C * ε⁻¹ := by
  rw [← mul_sub, ← intervalIntegral.integral_sub hf hg, abs_mul,
    abs_of_pos (sq_pos_of_pos (inv_pos.mpr hε))]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ f t - g t) (a := (0 : ℝ)) (b := ε) (C := C) fun t ht ↦ by
    rw [uIoc_of_le hε.le] at ht
    simpa only [Real.norm_eq_abs] using hb t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at hle
  calc ε⁻¹ ^ 2 * |∫ t in (0 : ℝ)..ε, (f t - g t)|
      ≤ ε⁻¹ ^ 2 * (C * ε) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C * ε⁻¹ := by field_simp [hε.ne']

private lemma continuousOn_box_diff_fst {R : Set (ℝ × ℝ)} {F : (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (closure R)) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    ContinuousOn (fun t : ℝ ↦ F (z.1 + ε, z.2 + t) - F (z.1, z.2 + t)) (uIcc (0 : ℝ) ε) := by
  rw [uIcc_of_le hε.le]
  refine (hF.comp (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id))
    fun t ht ↦ mem_closure_of_innerBox hz ⟨hε.le, le_rfl⟩ ht).sub
    (hF.comp (continuousOn_const.prodMk (continuousOn_const.add continuousOn_id))
    fun t ht ↦ by simpa using mem_closure_of_innerBox hz ⟨le_rfl, hε.le⟩ ht)

private lemma continuousOn_box_diff_snd {R : Set (ℝ × ℝ)} {F : (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (closure R)) {ε : ℝ} (hε : 0 < ε)
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    ContinuousOn (fun s : ℝ ↦ F (z.1 + s, z.2 + ε) - F (z.1 + s, z.2)) (uIcc (0 : ℝ) ε) := by
  rw [uIcc_of_le hε.le]
  refine (hF.comp ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
    fun s hs ↦ mem_closure_of_innerBox hz hs ⟨hε.le, le_rfl⟩).sub
    (hF.comp ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
    fun s hs ↦ by simpa using mem_closure_of_innerBox hz hs ⟨le_rfl, hε.le⟩)

private lemma boxAvg_linear_error {H : (ℝ × ℝ) → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {z : ℝ × ℝ}
    {rL η ε : ℝ} (hη : 0 < η) (hε_lt : ε < rL)
    (hrL : ∀ x ∈ Metric.ball z rL, ‖H x - H z - L (x - z)‖ ≤ (η / 4) * ‖x - z‖)
    {u v : ℝ × ℝ} (hu : ‖u‖ ≤ ε) (hv : ‖v‖ ≤ ε) :
    |(H (z + u) - H (z + v)) - L (u - v)| ≤ (η / 2) * ε := by
  have hbu : z + u ∈ Metric.ball z rL := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu.trans_lt hε_lt
  have hbv : z + v ∈ Metric.ball z rL := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv.trans_lt hε_lt
  have he1 := hrL (z + u) hbu
  have he2 := hrL (z + v) hbv
  rw [add_sub_cancel_left] at he1 he2
  have hsplit : (H (z + u) - H (z + v)) - L (u - v) =
      (H (z + u) - H z - L u) - (H (z + v) - H z - L v) := by
    rw [map_sub]; ring
  rw [← Real.norm_eq_abs, hsplit]
  calc ‖(H (z + u) - H z - L u) - (H (z + v) - H z - L v)‖
      ≤ ‖H (z + u) - H z - L u‖ + ‖H (z + v) - H z - L v‖ := norm_sub_le _ _
    _ ≤ (η / 4) * ‖u‖ + (η / 4) * ‖v‖ := add_le_add he1 he2
    _ ≤ (η / 4) * ε + (η / 4) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (η / 2) * ε := by ring

/-- Pointwise convergence of the box-averaged gradient: if `H` is continuous on `closure R` and
differentiable at `z ∈ R` (for open `R`), then `boxAvgGrad ε H z → gradientPair H z` as
`ε → 0⁺`. -/
theorem tendsto_boxAvgGrad_of_differentiableAt {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hH_cont : ContinuousOn H (closure R)) {z : ℝ × ℝ}
    (hz : z ∈ R) (hdiff : DifferentiableAt ℝ H z) :
    Tendsto (fun ε : ℝ ↦ boxAvgGrad ε H z) (𝓝[>] (0 : ℝ)) (𝓝 (gradientPair H z)) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ H z
  have hlittle := Asymptotics.isLittleO_iff.mp hdiff.hasFDerivAt.isLittleO
  obtain ⟨rR, hrR_pos, hrR_ball⟩ := Metric.isOpen_iff.mp hR z hz
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨rL, hrL_pos, hrL_ball⟩ :=
    Metric.mem_nhds_iff.mp (hlittle (show 0 < η / 4 by positivity))
  have hrL : ∀ x ∈ Metric.ball z rL, ‖H x - H z - L (x - z)‖ ≤ (η / 4) * ‖x - z‖ :=
    fun x hx ↦ hrL_ball hx
  filter_upwards [Ioo_mem_nhdsGT (lt_min hrR_pos hrL_pos)] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt_R : ε < rR := hε.2.trans_le (min_le_left _ _)
  have hε_lt_L : ε < rL := hε.2.trans_le (min_le_right _ _)
  have hz_in : z ∈ innerBoxRegion R ε := ball_mem_innerBoxRegion hz hrR_ball ⟨hε_pos, hε_lt_R⟩
  have hconst_int : ∀ c : ℝ, ε⁻¹ ^ 2 * ∫ _ in (0 : ℝ)..ε, (ε * c) = c := fun c ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hε_pos.ne']
  have hd1 : dist (boxAvgGrad ε H z).1 (gradientPair H z).1 < η := by
    rw [Real.dist_eq, boxAvgGrad_fst, gradientPair_fst, ← hconst_int (L (1, 0))]
    have hle := boxAvg_diff_bound hε_pos
      (continuousOn_box_diff_fst hH_cont hε_pos hz_in).intervalIntegrable
      intervalIntegrable_const fun t ht ↦ by
        have h1 : ‖((ε, t) : ℝ × ℝ)‖ ≤ ε := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (by rw [abs_of_pos hε_pos]) (by rw [abs_of_nonneg ht.1]; exact ht.2)
        have h2 : ‖((0, t) : ℝ × ℝ)‖ ≤ ε := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]
          exact max_le hε_pos.le (by rw [abs_of_nonneg ht.1]; exact ht.2)
        have herr := boxAvg_linear_error hη hε_lt_L hrL h1 h2
        have hLsub : L (((ε, t) : ℝ × ℝ) - (0, t)) = ε * L (1, 0) := by
          rw [show ((ε, t) : ℝ × ℝ) - (0, t) = ε • ((1, 0) : ℝ × ℝ) by ext <;> simp,
            map_smul, smul_eq_mul]
        have hz1 : z + (ε, t) = (z.1 + ε, z.2 + t) := by ext <;> simp
        have hz2 : z + (0, t) = (z.1, z.2 + t) := by ext <;> simp
        rwa [hz1, hz2, hLsub] at herr
    have hsimp : (η / 2) * ε * ε⁻¹ = η / 2 := by field_simp [hε_pos.ne']
    linarith
  have hd2 : dist (boxAvgGrad ε H z).2 (gradientPair H z).2 < η := by
    rw [Real.dist_eq, boxAvgGrad_snd, gradientPair_snd, ← hconst_int (L (0, 1))]
    have hle := boxAvg_diff_bound hε_pos
      (continuousOn_box_diff_snd hH_cont hε_pos hz_in).intervalIntegrable
      intervalIntegrable_const fun s hs ↦ by
        have h1 : ‖((s, ε) : ℝ × ℝ)‖ ≤ ε := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (by rw [abs_of_nonneg hs.1]; exact hs.2) (by rw [abs_of_pos hε_pos])
        have h2 : ‖((s, 0) : ℝ × ℝ)‖ ≤ ε := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]
          exact max_le (by rw [abs_of_nonneg hs.1]; exact hs.2) hε_pos.le
        have herr := boxAvg_linear_error hη hε_lt_L hrL h1 h2
        have hLsub : L (((s, ε) : ℝ × ℝ) - (s, 0)) = ε * L (0, 1) := by
          rw [show ((s, ε) : ℝ × ℝ) - (s, 0) = ε • ((0, 1) : ℝ × ℝ) by ext <;> simp,
            map_smul, smul_eq_mul]
        have hz1 : z + (s, ε) = (z.1 + s, z.2 + ε) := by ext <;> simp
        have hz2 : z + (s, 0) = (z.1 + s, z.2) := by ext <;> simp
        rwa [hz1, hz2, hLsub] at herr
    have hsimp : (η / 2) * ε * ε⁻¹ = η / 2 := by field_simp [hε_pos.ne']
    linarith
  rw [Prod.dist_eq]
  exact max_lt hd1 hd2

/-! ### 2. Jensen Inequality, Spatial Fubini, Stability, and `ε → 0⁺` Limit -/

private lemma abs_sub_sub_le {a b c d : ℝ} : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]
  exact abs_sub _ _

private lemma continuousOn_boxAvgGrad_of_lipschitzOnWith {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hLip : LipschitzOnWith 2 H (closure R)) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (boxAvgGrad ε H) (innerBoxRegion R ε) := by
  have hdist : ∀ z₁ ∈ innerBoxRegion R ε, ∀ z₂ ∈ innerBoxRegion R ε,
      dist (boxAvgGrad ε H z₁) (boxAvgGrad ε H z₂) ≤ 4 * ε⁻¹ * dist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have hlip_pt : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) ε → b ∈ Icc (0 : ℝ) ε →
        |H (z₁.1 + a, z₁.2 + b) - H (z₂.1 + a, z₂.2 + b)| ≤ 2 * dist z₁ z₂ := by
      intro a b ha hb
      have hA := hLip.dist_le_mul _ (mem_closure_of_innerBox hz₁ ha hb) _
        (mem_closure_of_innerBox hz₂ ha hb)
      have hd : dist (z₁.1 + a, z₁.2 + b) (z₂.1 + a, z₂.2 + b) = dist z₁ z₂ := by
        simp [Prod.dist_eq]
      rw [hd, Real.dist_eq] at hA
      exact_mod_cast hA
    have hd1 : dist (boxAvgGrad ε H z₁).1 (boxAvgGrad ε H z₂).1 ≤ 4 * ε⁻¹ * dist z₁ z₂ := by
      rw [Real.dist_eq, boxAvgGrad_fst, boxAvgGrad_fst]
      have hle := boxAvg_diff_bound (C := 4 * dist z₁ z₂) hε
        (continuousOn_box_diff_fst hLip.continuousOn hε hz₁).intervalIntegrable
        (continuousOn_box_diff_fst hLip.continuousOn hε hz₂).intervalIntegrable fun t ht ↦ by
          have hA := hlip_pt ⟨hε.le, le_rfl⟩ ht
          have hB := by simpa using hlip_pt ⟨le_rfl, hε.le⟩ ht
          linarith [abs_sub_sub_le (a := H (z₁.1 + ε, z₁.2 + t)) (b := H (z₁.1, z₁.2 + t))
            (c := H (z₂.1 + ε, z₂.2 + t)) (d := H (z₂.1, z₂.2 + t))]
      exact hle.trans_eq (by ring)
    have hd2 : dist (boxAvgGrad ε H z₁).2 (boxAvgGrad ε H z₂).2 ≤ 4 * ε⁻¹ * dist z₁ z₂ := by
      rw [Real.dist_eq, boxAvgGrad_snd, boxAvgGrad_snd]
      have hle := boxAvg_diff_bound (C := 4 * dist z₁ z₂) hε
        (continuousOn_box_diff_snd hLip.continuousOn hε hz₁).intervalIntegrable
        (continuousOn_box_diff_snd hLip.continuousOn hε hz₂).intervalIntegrable fun s hs ↦ by
          have hA := hlip_pt hs ⟨hε.le, le_rfl⟩
          have hB := by simpa using hlip_pt hs ⟨le_rfl, hε.le⟩
          linarith [abs_sub_sub_le (a := H (z₁.1 + s, z₁.2 + ε)) (b := H (z₁.1 + s, z₁.2))
            (c := H (z₂.1 + s, z₂.2 + ε)) (d := H (z₂.1 + s, z₂.2))]
      exact hle.trans_eq (by ring)
    rw [Prod.dist_eq]
    exact max_le hd1 hd2
  have hlip : LipschitzOnWith ⟨4 * ε⁻¹, by positivity⟩ (boxAvgGrad ε H) (innerBoxRegion R ε) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by exact_mod_cast hdist z₁ hz₁ z₂ hz₂
  exact hlip.continuousOn

private lemma tendsto_boxAvgGrad_of_tendstoUniformlyOn {R : Set (ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hcont_n : ∀ n, ContinuousOn (H_n n) (closure R)) (hcont_H : ContinuousOn H (closure R))
    (hunif : TendstoUniformlyOn H_n H atTop (closure R))
    {z : ℝ × ℝ} (hz : z ∈ innerBoxRegion R ε) :
    Tendsto (fun n ↦ boxAvgGrad ε (H_n n) z) atTop (𝓝 (boxAvgGrad ε H z)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif (η * ε / 4) (by positivity)
  filter_upwards [hev] with n hn
  have hpt : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) ε → b ∈ Icc (0 : ℝ) ε →
      |H_n n (z.1 + a, z.2 + b) - H (z.1 + a, z.2 + b)| < η * ε / 4 := by
    intro a b ha hb
    have h := hn (z.1 + a, z.2 + b) (mem_closure_of_innerBox hz ha hb)
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hd1 : dist (boxAvgGrad ε (H_n n) z).1 (boxAvgGrad ε H z).1 < η := by
    rw [Real.dist_eq, boxAvgGrad_fst, boxAvgGrad_fst]
    have hle := boxAvg_diff_bound (C := η * ε / 2) hε
      (continuousOn_box_diff_fst (hcont_n n) hε hz).intervalIntegrable
      (continuousOn_box_diff_fst hcont_H hε hz).intervalIntegrable fun t ht ↦ by
        have hA := hpt ⟨hε.le, le_rfl⟩ ht
        have hB := by simpa using hpt ⟨le_rfl, hε.le⟩ ht
        linarith [abs_sub_sub_le (a := H_n n (z.1 + ε, z.2 + t)) (b := H_n n (z.1, z.2 + t))
          (c := H (z.1 + ε, z.2 + t)) (d := H (z.1, z.2 + t))]
    have hsimp : η * ε / 2 * ε⁻¹ = η / 2 := by field_simp [hε.ne']
    linarith
  have hd2 : dist (boxAvgGrad ε (H_n n) z).2 (boxAvgGrad ε H z).2 < η := by
    rw [Real.dist_eq, boxAvgGrad_snd, boxAvgGrad_snd]
    have hle := boxAvg_diff_bound (C := η * ε / 2) hε
      (continuousOn_box_diff_snd (hcont_n n) hε hz).intervalIntegrable
      (continuousOn_box_diff_snd hcont_H hε hz).intervalIntegrable fun s hs ↦ by
        have hA := hpt hs ⟨hε.le, le_rfl⟩
        have hB := by simpa using hpt hs ⟨le_rfl, hε.le⟩
        linarith [abs_sub_sub_le (a := H_n n (z.1 + s, z.2 + ε)) (b := H_n n (z.1 + s, z.2))
          (c := H (z.1 + s, z.2 + ε)) (d := H (z.1 + s, z.2))]
    have hsimp : η * ε / 2 * ε⁻¹ = η / 2 := by field_simp [hε.ne']
    linarith
  rw [Prod.dist_eq]
  exact max_lt hd1 hd2

private lemma aestronglyMeasurable_sigma_boxAvgGrad {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hLip : LipschitzOnWith 2 H (closure R)) {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (fun z ↦ lozengeSurfaceTension (boxAvgGrad ε H z))
      (volume.restrict (innerBoxRegion R ε)) :=
  (continuous_lozengeSurfaceTension.comp_continuousOn
    (continuousOn_boxAvgGrad_of_lipschitzOnWith hLip hε)).aestronglyMeasurable
    (isOpen_innerBoxRegion hR ε).measurableSet

private lemma integrableOn_sigma_boxAvgGrad {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : (ℝ × ℝ) → ℝ}
    (hLip : LipschitzOnWith 2 H (closure R)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun z ↦ lozengeSurfaceTension (boxAvgGrad ε H z))
      (innerBoxRegion R ε) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (innerBoxRegion R ε)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (hbdd.subset (innerBoxRegion_subset R ε)).measure_lt_top⟩
  refine Integrable.of_bound (aestronglyMeasurable_sigma_boxAvgGrad hR hLip hε)
    (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
  exact lozengeSurfaceTension_le_barycenter _

/-- Jensen and spatial Fubini lower bound: for any admissible height function `H` on a bounded
open region `R` and any `ε > 0`, the box-averaged entropy bounds `lozengeEntropy R H` from above
up to the boundary-strip error `lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real (R \ R_sym)`. -/
theorem lozengeEntropy_sub_le_integral_boxAvgGrad {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H)
    {ε : ℝ} (hε : 0 < ε) :
    lozengeEntropy R H -
        lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real (R \ innerSymBoxRegion R ε) ≤
      ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) ε ×ˢ Ioc (0 : ℝ) ε
  let Rε : Set (ℝ × ℝ) := innerBoxRegion R ε
  let Rsym : Set (ℝ × ℝ) := innerSymBoxRegion R ε
  let σH : (ℝ × ℝ) → ℝ := fun u ↦ lozengeSurfaceTension (gradientPair H u)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hRε_meas : MeasurableSet Rε := (isOpen_innerBoxRegion hR ε).measurableSet
  have hRsym_meas : MeasurableSet Rsym := (isOpen_innerSymBoxRegion hR ε).measurableSet
  have hvol_Q_ne0 : volume Q ≠ 0 := by
    rw [volume_Ioc_prod_Ioc hε]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  have hvol_Q_ne_top : volume Q ≠ ⊤ := by
    rw [volume_Ioc_prod_Ioc hε]
    exact ENNReal.ofReal_ne_top
  have hfin_Q : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_Q_ne_top.lt_top⟩
  have hfin_Rε : IsFiniteMeasure (volume.restrict Rε) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (hbdd.subset (innerBoxRegion_subset R ε)).measure_lt_top⟩
  have hσH_meas : Measurable σH :=
    continuous_lozengeSurfaceTension.measurable.comp (measurable_gradientPair H)
  have hjensen : ∀ z ∈ Rε,
      (ε ^ 2)⁻¹ * ∫ y in Q, σH (z + y) ≤ lozengeSurfaceTension (boxAvgGrad ε H z) := by
    intro z hz
    have hint_g := integrableOn_gradientPair_translate_box hR hH hε hz
    have hint_σ : IntegrableOn (fun y : ℝ × ℝ ↦ σH (z + y)) Q volume := by
      refine Integrable.of_bound
        ((hσH_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
        (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
      exact lozengeSurfaceTension_le_barycenter _
    have hj := concaveOn_lozengeSurfaceTension_closedSlopeTriangle.le_map_set_average
      continuous_lozengeSurfaceTension.continuousOn isClosed_closedSlopeTriangle
      hvol_Q_ne0 hvol_Q_ne_top
      (ae_translate_on_box (P := fun u ↦ gradientPair H u ∈ closedSlopeTriangle) hR hz hH.2)
      hint_g hint_σ
    rw [← boxAvgGrad_eq_setAverage_gradientPair hR hH hε hz] at hj
    dsimp only [Q, σH] at hj ⊢
    simpa only [setAverage_eq, volume_real_Ioc_prod_Ioc hε, smul_eq_mul] using hj
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ σH (p.1 + p.2))
      ((volume.restrict Rε).prod (volume.restrict Q)) := by
    refine Integrable.of_bound ((hσH_meas.comp measurable_add).aestronglyMeasurable)
      (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
    exact lozengeSurfaceTension_le_barycenter _
  have hint_inner : Integrable (fun z ↦ (ε ^ 2)⁻¹ * ∫ y in Q, σH (z + y)) (volume.restrict Rε) :=
    hint_prod.integral_prod_left.const_mul (ε ^ 2)⁻¹
  have hint_rhs := integrableOn_sigma_boxAvgGrad hR hbdd hH.lipschitzOnWith hε
  have hstep1 : (ε ^ 2)⁻¹ * ∫ y in Q, ∫ z in Rε, σH (z + y) ≤
      ∫ z in Rε, lozengeSurfaceTension (boxAvgGrad ε H z) := by
    calc (ε ^ 2)⁻¹ * ∫ y in Q, ∫ z in Rε, σH (z + y)
        = (ε ^ 2)⁻¹ * ∫ z in Rε, ∫ y in Q, σH (z + y) := by
            rw [← MeasureTheory.integral_integral_swap hint_prod]
      _ = ∫ z in Rε, (ε ^ 2)⁻¹ * ∫ y in Q, σH (z + y) :=
            (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ z in Rε, lozengeSurfaceTension (boxAvgGrad ε H z) := by
            refine MeasureTheory.integral_mono_ae hint_inner hint_rhs ?_
            filter_upwards [ae_restrict_mem hRε_meas] with z hz
            exact hjensen z hz
  have htrans : ∀ y ∈ Q, ∫ w in Rsym, σH w ≤ ∫ z in Rε, σH (z + y) := by
    intro y hy
    have hy_icc : y ∈ Icc (0 : ℝ) ε ×ˢ Icc (0 : ℝ) ε :=
      ⟨Ioc_subset_Icc_self hy.1, Ioc_subset_Icc_self hy.2⟩
    have hshift : ∫ z in Rε, σH (z + y) = ∫ w, Rε.indicator (fun z ↦ σH (z + y)) (w - y) := by
      rw [← MeasureTheory.integral_indicator hRε_meas]
      exact (MeasureTheory.integral_sub_right_eq_self
        (fun z ↦ Rε.indicator (fun u ↦ σH (u + y)) z) y).symm
    have hint_sym : Integrable (Rsym.indicator σH) volume :=
      (integrableOn_lozengeSurfaceTension_gradientPair
        (hbdd.subset (innerSymBoxRegion_subset R ε)) H).integrable_indicator hRsym_meas
    have hint_Rε_ind : Integrable (fun w ↦ Rε.indicator (fun z ↦ σH (z + y)) (w - y)) volume := by
      have hint_z : Integrable (Rε.indicator (fun z ↦ σH (z + y))) volume := by
        have h1 : IntegrableOn (fun z ↦ σH (z + y)) Rε volume := by
          refine Integrable.of_bound
            ((hσH_meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable)
            (lozengeSurfaceTension (2 / 3, -1 / 3)) (Eventually.of_forall fun _ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
          exact lozengeSurfaceTension_le_barycenter _
        exact h1.integrable_indicator hRε_meas
      exact hint_z.comp_sub_right y
    rw [hshift, ← MeasureTheory.integral_indicator hRsym_meas]
    refine MeasureTheory.integral_mono hint_sym hint_Rε_ind fun w ↦ ?_
    by_cases hw : w ∈ Rsym
    · have hwy : w - y ∈ Rε := sub_mem_innerBoxRegion_of_mem_innerSymBoxRegion hw hy_icc
      rw [indicator_of_mem hw, indicator_of_mem hwy, sub_add_cancel]
    · rw [indicator_of_notMem hw]
      by_cases hwy : w - y ∈ Rε
      · rw [indicator_of_mem hwy]
        exact lozengeSurfaceTension_nonneg _
      · rw [indicator_of_notMem hwy]
  have hstep2 : ∫ w in Rsym, σH w ≤ (ε ^ 2)⁻¹ * ∫ y in Q, ∫ z in Rε, σH (z + y) := by
    have hconst_int : ∫ _ in Q, (∫ w in Rsym, σH w) = ε ^ 2 * ∫ w in Rsym, σH w := by
      rw [MeasureTheory.setIntegral_const, volume_real_Ioc_prod_Ioc hε, smul_eq_mul]
    have hmono : ∫ _ in Q, (∫ w in Rsym, σH w) ≤ ∫ y in Q, ∫ z in Rε, σH (z + y) := by
      refine MeasureTheory.integral_mono_ae (integrableOn_const hvol_Q_ne_top)
        hint_prod.integral_prod_right ?_
      filter_upwards [ae_restrict_mem hQ_meas] with y hy
      exact htrans y hy
    rw [hconst_int] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hε).ne', one_mul] at hmul
  have hdecomp : lozengeEntropy R H =
      (∫ w in Rsym, σH w) + lozengeEntropy (R \ Rsym) H := by
    have hunion : Rsym ∪ (R \ Rsym) = R := union_sdiff_cancel (innerSymBoxRegion_subset R ε)
    have hint_R := integrableOn_lozengeSurfaceTension_gradientPair hbdd H
    have hadd := MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (hR.measurableSet.diff hRsym_meas)
      (hint_R.mono_set (innerSymBoxRegion_subset R ε)) (hint_R.mono_set sdiff_subset)
    rw [hunion] at hadd
    simpa only [lozengeEntropy_def, σH] using hadd
  have hdiff_le : lozengeEntropy (R \ Rsym) H ≤
      lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real (R \ Rsym) :=
    lozengeEntropy_le_barycenter_mul_volume (hbdd.subset sdiff_subset) H
  linarith [hstep2.trans hstep1]

/-- Continuity of the box-averaged entropy functional for fixed `ε > 0` under uniform convergence on
`closure R`. -/
theorem tendsto_integral_boxAvgGrad_of_tendstoUniformlyOn {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {ε : ℝ} (hε : 0 < ε)
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hLip : ∀ n, LipschitzOnWith 2 (H_n n) (closure R))
    (hunif : TendstoUniformlyOn H_n H atTop (closure R)) :
    Tendsto (fun n ↦ ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε (H_n n) z))
      atTop (𝓝 (∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z))) := by
  have hH_lip : LipschitzOnWith 2 H (closure R) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hdist_lim : Tendsto (fun n ↦ dist (H_n n u) (H_n n v)) atTop (𝓝 (dist (H u) (H v))) :=
      (hunif.tendsto_at hu).dist (hunif.tendsto_at hv)
    refine le_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ ?_)
    exact_mod_cast (hLip n).dist_le_mul _ hu _ hv
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : ℝ × ℝ ↦ lozengeSurfaceTension (2 / 3, -1 / 3)) ?_ ?_ ?_ ?_
  · exact fun n ↦ aestronglyMeasurable_sigma_boxAvgGrad hR (hLip n) hε
  · exact integrableOn_const (hbdd.subset (innerBoxRegion_subset R ε)).measure_lt_top.ne
  · exact fun n ↦ Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
      exact lozengeSurfaceTension_le_barycenter _
  · filter_upwards [ae_restrict_mem (isOpen_innerBoxRegion hR ε).measurableSet] with z hz
    exact continuous_lozengeSurfaceTension.continuousAt.tendsto.comp
      (tendsto_boxAvgGrad_of_tendstoUniformlyOn hε (fun n ↦ (hLip n).continuousOn)
        hH_lip.continuousOn hunif hz)

/-- As `ε → 0⁺`, the box-averaged entropy of any admissible height function `H` on a bounded open
region `R` converges to `lozengeEntropy R H`. -/
theorem tendsto_integral_boxAvgGrad_lozengeEntropy {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight R H) :
    Tendsto (fun ε : ℝ ↦ ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z))
      (𝓝[>] (0 : ℝ)) (𝓝 (lozengeEntropy R H)) := by
  let F : ℝ → (ℝ × ℝ) → ℝ := fun ε ↦
    (innerBoxRegion R ε).indicator (fun z ↦ lozengeSurfaceTension (boxAvgGrad ε H z))
  have hint_eq : ∀ ε : ℝ, ∫ z in R, F ε z =
      ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z) := by
    intro ε
    rw [MeasureTheory.setIntegral_indicator (isOpen_innerBoxRegion hR ε).measurableSet,
      inter_eq_right.mpr (innerBoxRegion_subset R ε)]
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ z in R, F ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in R, lozengeSurfaceTension (gradientPair H z))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ × ℝ ↦ lozengeSurfaceTension (2 / 3, -1 / 3)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [aestronglyMeasurable_indicator_iff (isOpen_innerBoxRegion hR ε).measurableSet,
        Measure.restrict_restrict (isOpen_innerBoxRegion hR ε).measurableSet,
        inter_eq_left.mpr (innerBoxRegion_subset R ε)]
      exact aestronglyMeasurable_sigma_boxAvgGrad hR hH.lipschitzOnWith hε
    · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ by
        dsimp only [F]
        by_cases hz : z ∈ innerBoxRegion R ε
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
          exact lozengeSurfaceTension_le_barycenter _
        · rw [indicator_of_notMem hz, norm_zero]
          exact lozengeSurfaceTension_nonneg _
    · exact integrableOn_const hbdd.measure_lt_top.ne
    · filter_upwards [ae_restrict_mem hR.measurableSet, hH.ae_differentiableAt hR]
        with z hz hdiff
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hR z hz
      have hconv := continuous_lozengeSurfaceTension.continuousAt.tendsto.comp
        (tendsto_boxAvgGrad_of_differentiableAt hR hH.continuousOn_closure hz hdiff)
      refine hconv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
      simp [F, indicator_of_mem (ball_mem_innerBoxRegion hz hr_ball hε)]
  simpa only [hint_eq, lozengeEntropy_def] using hdom

/-! ### 3. Closedness and Upper Semicontinuity of `lozengeEntropy` -/

private lemma ae_differentiableAt_of_lipschitzOnWith {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H : (ℝ × ℝ) → ℝ} (hLip : LipschitzOnWith 2 H (closure R)) :
    ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u := by
  obtain ⟨G, hG_lip, hHG⟩ := hLip.extend_real
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hG_ae : ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ G u :=
    ae_restrict_of_ae (hG_lip.ae_differentiableAt_of_real (μ := volume))
  filter_upwards [hG_ae, ae_restrict_mem hR.measurableSet] with u hdiff hu
  have heq : H =ᶠ[𝓝 u] G := by
    filter_upwards [hR.mem_nhds hu] with x hx
    exact hHG (subset_closure hx)
  exact heq.differentiableAt_iff.mpr hdiff

/-- Closedness of `IsAdmissibleHeight R` under uniform convergence on `closure R` for open `R`. -/
theorem isAdmissibleHeight_of_tendstoUniformlyOn {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hAdm : ∀ n, IsAdmissibleHeight R (H_n n))
    (hunif : TendstoUniformlyOn H_n H atTop (closure R)) :
    IsAdmissibleHeight R H := by
  have htri : ∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v) := by
    intro u hu v hv
    have hlim : Tendsto (fun n ↦ |H_n n u - H_n n v|) atTop (𝓝 |H u - H v|) :=
      ((hunif.tendsto_at hu).sub (hunif.tendsto_at hv)).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hAdm n).1 u hu v hv)
  have hH_lip : LipschitzOnWith 2 H (closure R) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact_mod_cast (htri u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))
  refine ⟨htri, ?_⟩
  filter_upwards [ae_restrict_mem hR.measurableSet,
    ae_differentiableAt_of_lipschitzOnWith hR hH_lip] with z hz hdiff
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hR z hz
  have hbox_mem : ∀ ε ∈ Ioo (0 : ℝ) r, boxAvgGrad ε H z ∈ closedSlopeTriangle := by
    intro ε hε
    have hz_in : z ∈ innerBoxRegion R ε := ball_mem_innerBoxRegion hz hr_ball hε
    have hbox_lim := tendsto_boxAvgGrad_of_tendstoUniformlyOn hε.1
      (fun n ↦ (hAdm n).continuousOn_closure) hH_lip.continuousOn hunif hz_in
    exact isClosed_closedSlopeTriangle.mem_of_tendsto hbox_lim
      (Eventually.of_forall fun n ↦ boxAvgGrad_mem_closedSlopeTriangle hR (hAdm n) hε.1 hz_in)
  exact isClosed_closedSlopeTriangle.mem_of_tendsto
    (tendsto_boxAvgGrad_of_differentiableAt hR hH_lip.continuousOn hz hdiff)
    (by filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε; exact hbox_mem ε hε)

/-- Closedness of `admissibleExtensions R h` under uniform convergence on `closure R` for open
`R`. -/
theorem mem_admissibleExtensions_of_tendstoUniformlyOn {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    {h : (ℝ × ℝ) → ℝ} {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hAdm : ∀ n, H_n n ∈ admissibleExtensions R h)
    (hunif : TendstoUniformlyOn H_n H atTop (closure R)) :
    H ∈ admissibleExtensions R h := by
  refine ⟨isAdmissibleHeight_of_tendstoUniformlyOn hR (fun n ↦ (hAdm n).1) hunif, fun w hw ↦ ?_⟩
  have hlim : Tendsto (fun n ↦ H_n n w) atTop (𝓝 (H w)) := hunif.tendsto_at hw.1
  have hconst : Tendsto (fun n ↦ H_n n w) atTop (𝓝 (h w)) := by
    simpa only [(hAdm _).2 w hw] using tendsto_const_nhds (x := h w)
  exact tendsto_nhds_unique hlim hconst

/-- Upper semicontinuity of `lozengeEntropy R` under uniform convergence on `closure R`: if
`H_n ∈ admissibleExtensions R h` converges uniformly to `H` on `closure R`, then
`H ∈ admissibleExtensions R h` and every eventual lower bound `L ≤ lozengeEntropy R (H_n n)`
satisfies `L ≤ lozengeEntropy R H`. -/
theorem lozengeEntropy_upperSemicontinuous {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {h : (ℝ × ℝ) → ℝ}
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hAdm : ∀ n, H_n n ∈ admissibleExtensions R h)
    (hunif : TendstoUniformlyOn H_n H atTop (closure R)) :
    H ∈ admissibleExtensions R h ∧
      ∀ L : ℝ, (∀ᶠ n in atTop, L ≤ lozengeEntropy R (H_n n)) → L ≤ lozengeEntropy R H := by
  have hH_mem : H ∈ admissibleExtensions R h :=
    mem_admissibleExtensions_of_tendstoUniformlyOn hR hAdm hunif
  refine ⟨hH_mem, fun L hL ↦ ?_⟩
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      L - lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real (R \ innerSymBoxRegion R ε) ≤
        ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z) := by
    intro ε hε
    have htend := tendsto_integral_boxAvgGrad_of_tendstoUniformlyOn hR hbdd hε
      (fun n ↦ (hAdm n).1.lipschitzOnWith) hunif
    refine ge_of_tendsto htend ?_
    filter_upwards [hL] with n hn
    have hjen := lozengeEntropy_sub_le_integral_boxAvgGrad hR hbdd (hAdm n).1 hε
    linarith
  have hlhs : Tendsto
      (fun ε : ℝ ↦ L - lozengeSurfaceTension (2 / 3, -1 / 3) *
        volume.real (R \ innerSymBoxRegion R ε))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h0 := (tendsto_volume_real_diff_innerSymBoxRegion hR hbdd).const_mul
      (lozengeSurfaceTension (2 / 3, -1 / 3))
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub h0
  have hrhs := tendsto_integral_boxAvgGrad_lozengeEntropy hR hbdd hH_mem.1
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hε_bound ε hε

/-- Convergence-form corollary of upper semicontinuity: if `H_n ∈ admissibleExtensions R h`
converges uniformly to `H` on `closure R` and `lozengeEntropy R (H_n n) → L`, then
`L ≤ lozengeEntropy R H`. -/
theorem lozengeEntropy_le_of_tendsto {R : Set (ℝ × ℝ)} (hR : IsOpen R)
    (hbdd : Bornology.IsBounded R) {h : (ℝ × ℝ) → ℝ}
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ} {L : ℝ}
    (hAdm : ∀ n, H_n n ∈ admissibleExtensions R h)
    (hunif : TendstoUniformlyOn H_n H atTop (closure R))
    (hL : Tendsto (fun n ↦ lozengeEntropy R (H_n n)) atTop (𝓝 L)) :
    L ≤ lozengeEntropy R H := by
  have husc := (lozengeEntropy_upperSemicontinuous hR hbdd hAdm hunif).2
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev : ∀ᶠ n in atTop, L - δ ≤ lozengeEntropy R (H_n n) := by
    filter_upwards [hL.eventually (Ioi_mem_nhds (show L - δ < L by linarith))] with n hn
    exact hn.le
  linarith [husc (L - δ) hev]

/-! ### 4. Unconditional Existence, Liquid-Region Uniqueness, and Hexagon Witness -/

/-- Unconditional existence of a continuum variational entropy maximizer for planar lozenge tilings
on any nonempty bounded open region `R ⊆ ℝ × ℝ` with a nonempty admissible extension class
`admissibleExtensions R h`. -/
theorem exists_lozengeEntropy_maximizer
    {R : Set (ℝ × ℝ)} {h : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hne_adm : (admissibleExtensions R h).Nonempty) :
    ∃ H_star ∈ admissibleExtensions R h,
      ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star := by
  classical
  let S : Set ℝ := lozengeEntropy R '' admissibleExtensions R h
  have hS_ne : S.Nonempty := hne_adm.image _
  have hS_bdd : BddAbove S := by
    refine ⟨lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real R, ?_⟩
    rintro _ ⟨H, _, rfl⟩
    exact lozengeEntropy_le_barycenter_mul_volume hbdd H
  let M : ℝ := sSup S
  have hseq : ∀ n : ℕ, ∃ H ∈ admissibleExtensions R h,
      M - 1 / ((n : ℝ) + 1) < lozengeEntropy R H := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < sSup S := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨H, hH, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨H, hH, hy⟩
  choose H_seq hH_adm hH_gt using hseq
  let f_seq : ℕ → C(closure R, ℝ) := fun n ↦
    ⟨fun u : closure R ↦ H_seq n u.1, (hH_adm n).1.continuousOn_closure.domRestrict⟩
  have hf_mem : ∀ n, f_seq n ∈ admissibleContinuousMapSet R h := fun n ↦
    continuousMap_restrict_mem_admissibleContinuousMapSet (hH_adm n)
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  have hcomp : IsCompact (admissibleContinuousMapSet R h) :=
    isCompact_admissibleContinuousMapSet_of_isOpen_nonempty hopen hne_R hbdd h
  obtain ⟨f_star, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hf_mem
  let H_star : (ℝ × ℝ) → ℝ := fun u ↦ if hu : u ∈ closure R then f_star ⟨u, hu⟩ else 0
  have hunif : TendstoUniformlyOn (fun n ↦ H_seq (φ n)) H_star atTop (closure R) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq : (H_star ∘ ((↑) : closure R → ℝ × ℝ)) = ⇑f_star :=
      funext fun u ↦ by simp [H_star, u.2]
    rw [heq]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hφ_tend
  have ⟨hstar_mem, husc⟩ := lozengeEntropy_upperSemicontinuous hopen hbdd
    (fun n ↦ hH_adm (φ n)) hunif
  have hM_le : M ≤ lozengeEntropy R H_star := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hev : ∀ᶠ n in atTop, M - δ ≤ lozengeEntropy R (H_seq (φ n)) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hφ_ge : N ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      linarith [hH_gt (φ n)]
    linarith [husc (M - δ) hev]
  refine ⟨H_star, hstar_mem, fun H hH ↦ ?_⟩
  exact (le_csSup hS_bdd ⟨H, hH, rfl⟩).trans hM_le

/-- Almost-everywhere liquid-region gradient uniqueness for continuum variational entropy
maximizers: for any two maximizers `H₁, H₂ ∈ admissibleExtensions R h` on a bounded open region
`R`, the set of points in `R` where `gradientPair H₁ z ≠ gradientPair H₂ z` and the midpoint
gradient lies in `liquidSlopeTriangle` has Lebesgue measure zero. -/
theorem ae_gradientPair_eq_or_boundary_of_isMaximizer
    {R : Set (ℝ × ℝ)} {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R)
    (hH₁ : H₁ ∈ admissibleExtensions R h) (hH₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂) :
    (volume.restrict R)
      {z | gradientPair H₁ z ≠ gradientPair H₂ z ∧
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) ∈
          liquidSlopeTriangle} = 0 := by
  by_contra hne0
  have hpos : 0 < (volume.restrict R)
      {z | gradientPair H₁ z ≠ gradientPair H₂ z ∧
        ((1 / 2 : ℝ) • gradientPair H₁ z + (1 / 2 : ℝ) • gradientPair H₂ z) ∈
          liquidSlopeTriangle} := pos_iff_ne_zero.mpr hne0
  have hlt := lozengeEntropy_strict_lt_of_not_ae_same_edge hopen hbdd hH₁ hH₂ hpos
  have hM_mem : ((1 / 2 : ℝ) • H₁ + (1 / 2 : ℝ) • H₂) ∈ admissibleExtensions R h :=
    convex_admissibleExtensions hopen h hH₁ hH₂ (by norm_num) (by norm_num) (by norm_num)
  have hEeq : lozengeEntropy R H₁ = lozengeEntropy R H₂ :=
    le_antisymm (hmax₂ H₁ hH₁) (hmax₁ H₂ hH₂)
  linarith [hmax₁ _ hM_mem]

/-- Non-degenerate concrete existence witness on `continuumUnitHexagon`: there exists an entropy
maximizer `H_star ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness` achieving
strictly positive macroscopic entropy. -/
theorem exists_lozengeEntropy_maximizer_continuumUnitHexagon :
    ∃ H_star ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness,
      (∀ H ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness,
        lozengeEntropy continuumUnitHexagon H ≤ lozengeEntropy continuumUnitHexagon H_star) ∧
        0 < lozengeEntropy continuumUnitHexagon H_star := by
  have hopen : IsOpen continuumUnitHexagon := by
    have hcont : Continuous triangularRealNorm := by
      have hfun : triangularRealNorm =
          fun u : ℝ × ℝ ↦ max (max |u.1| |u.2|) |u.1 - u.2| := funext triangularRealNorm_def
      rw [hfun]
      exact ((continuous_fst.abs.max continuous_snd.abs).max
        (continuous_fst.sub continuous_snd).abs)
    exact isOpen_Iio.preimage hcont
  have hbdd : Bornology.IsBounded continuumUnitHexagon := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hlt : triangularRealNorm u < 1 := hu
    rw [triangularRealNorm_def] at hlt
    have h1 : |u.1| ≤ 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hlt.le
    have h2 : |u.2| ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le
    simpa [Real.norm_eq_abs] using max_le h1 h2
  have hne_R : continuumUnitHexagon.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change triangularRealNorm (0, 0) < 1
    rw [triangularRealNorm_def]
    norm_num
  have hne_adm : (admissibleExtensions continuumUnitHexagon hexagonLowerWitness).Nonempty :=
    ⟨hexagonLiquidWitness, lozengeEntropy_hexagon_nondegenerate.2.2.1⟩
  obtain ⟨H_star, hstar_mem, hstar_max⟩ :=
    exists_lozengeEntropy_maximizer hopen hbdd hne_R hne_adm
  refine ⟨H_star, hstar_mem, hstar_max, ?_⟩
  exact lozengeEntropy_hexagon_nondegenerate.2.2.2.2.2.trans_le
    (hstar_max hexagonLiquidWitness lozengeEntropy_hexagon_nondegenerate.2.2.1)

end PaperLib.Combinatorics.LozengeTiling
