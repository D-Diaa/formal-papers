module

public import PaperLib.Dynamics.IteratedFunctionSystem.DiagonalSelfAffine
public import PaperLib.Dynamics.IteratedFunctionSystem.ProjectionEntropy
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PlanarSlicing
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.MakerErgodic
import PaperLib.MeasureTheory.Geometric.MeasureSlicing
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Exact Hausdorff Dimension of Conditional Slices of Planar Diagonal Self-Affine Measures

This module establishes the Feng--Hu exact dimensionality theorem for conditional fiber measures
of planar diagonal Bernoulli self-affine measures under standard Lean axioms:

- `Dynamics.condDistrib_diagSelfAffine_eq_map_condDistrib_ae`: identification of the conditional
  slice measure `ProbabilityTheory.condDistrib (fun z ↦ z 0) (fun z ↦ z 1) μ y` of
  `μ = bernoulliDiagSelfAffineMeasure α β tx ty p` with the pushforward
  `(condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p) y).map
  (affineSimCodingMap α tx)` for `bernoulliSelfSimilarMeasure β ty p`-almost every `y`.
- `Dynamics.ae_isExactDimensional_condDistrib_bernoulliDiagSelfAffineMeasure`: under positive
  weights `p` (`∑ i, p i = 1`), contracting similarities `0 < |α i|, |β i| < 1`, and
  `bernoulliSymMeasure p`-almost-everywhere injectivity of `diagAffineCodingMap α β tx ty`, for
  `bernoulliSelfSimilarMeasure β ty p`-almost every `y`, the conditional slice measure `μ_y` is
  exact dimensional (`MeasureTheory.IsExactDimensional μ_y`) with both lower and upper Hausdorff
  dimensions equal to
  `(h_p - bernoulliProjectionEntropy p (affineSimCodingMap β ty)) / (-∑ i, p i * log |α i|)`.
- `Dynamics.hasMeasureHausdorffDim_condDistrib_bernoulliDiagSelfAffineMeasure_ae`: exact
  Hausdorff dimension form `MeasureTheory.HasMeasureHausdorffDim μ_y ...` for a.e. slice `y`.
- `Dynamics.exists_nontrivial_diagonalSliceExactDim_pos`: concrete nontrivial separation witness on
  `Fin 2` attaining strictly positive slice dimension `Real.log 2 / Real.log 3`.

All declarations live in `namespace Dynamics` under standard Lean axioms.
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Dynamics

section CondDistribPushforward

/-- For `bernoulliSelfSimilarMeasure β ty p`-almost every `y : ℝ`, the conditional slice measure
of `bernoulliDiagSelfAffineMeasure α β tx ty p` given the second coordinate equals the pushforward
of the symbolic conditional measure
`condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p) y`
along `affineSimCodingMap α tx`. -/
theorem condDistrib_diagSelfAffine_eq_map_condDistrib_ae {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let m := bernoulliSymMeasure p
    let π_x := affineSimCodingMap α tx
    let π_y := affineSimCodingMap β ty
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) y =
        (ProbabilityTheory.condDistrib id π_y m y).map π_x := by
  intro m π_x π_y _
  have hdiag : Measurable (diagAffineCodingMap α β tx ty) :=
    measurable_diagAffineCodingMap hα0 hα1 hβ0 hβ1
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hmap := ProbabilityTheory.condDistrib_map (ν := m)
    (f := diagAffineCodingMap α β tx ty)
    (X := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
    (Y := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.aemeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.aemeasurable hdiag.aemeasurable
  have hcomp := ProbabilityTheory.condDistrib_comp (μ := m) (X := π_y) (Y := id)
    hπy.aemeasurable measurable_id.aemeasurable hπx
  change ⇑(ProbabilityTheory.condDistrib π_x π_y m) =ᵐ[Measure.map π_y m]
    ⇑((ProbabilityTheory.condDistrib id π_y m).map π_x) at hcomp
  have heq0 : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ∘ diagAffineCodingMap α β tx ty) =
      π_x := funext fun ω ↦ diagAffineCodingMap_zero α β tx ty ω
  have heq1 : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ∘ diagAffineCodingMap α β tx ty) =
      π_y := funext fun ω ↦ diagAffineCodingMap_one α β tx ty ω
  simp only [heq0, heq1] at hmap
  simp only [bernoulliDiagSelfAffineMeasure_def, bernoulliSelfSimilarMeasure_def]
  refine (hmap.trans hcomp).mono fun y hy ↦ ?_
  rw [hy, ProbabilityTheory.Kernel.map_apply _ hπx y]

end CondDistribPushforward

section KernelMeasurabilityAndKSigma

private lemma isProbabilityMeasure_discreteWeights_exact {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]

private lemma ergodic_seqShift_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    Ergodic (seqShift : (ℕ → ι) → ℕ → ι) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_discreteWeights_exact hp0 hp1
  rw [bernoulliSymMeasure_def]
  exact Measure.ergodic_shift_infinitePi_const _

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A G : Set α} (hG : μ Gᶜ = 0) : μ (A ∩ G) = μ A :=
  le_antisymm (measure_mono Set.inter_subset_left) <| by
    calc μ A
        ≤ μ ((A ∩ G) ∪ Gᶜ) := measure_mono fun x hx ↦ by
            by_cases hxG : x ∈ G <;> [exact Or.inl ⟨hx, hxG⟩; exact Or.inr hxG]
      _ ≤ μ (A ∩ G) + μ Gᶜ := measure_union_le _ _
      _ = μ (A ∩ G) := by rw [hG, add_zero]

private lemma compProd_bernoulliSym_condDistrib {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {β ty p : ι → ℝ}
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let π_y := affineSimCodingMap β ty
    let η := ProbabilityTheory.condDistrib id π_y (bernoulliSymMeasure p)
    bernoulliSelfSimilarMeasure β ty p ⊗ₘ η =
      (bernoulliSymMeasure p).map (fun ω ↦ (π_y ω, id ω)) := by
  intro _ π_y η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  rw [bernoulliSelfSimilarMeasure_def]
  exact ProbabilityTheory.compProd_map_condDistrib hπy.aemeasurable measurable_id.aemeasurable

private lemma ae_fib_condDistrib_eq_self {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (β ty p : ι → ℝ)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let π_y := affineSimCodingMap β ty
    let η := ProbabilityTheory.condDistrib id π_y (bernoulliSymMeasure p)
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p), η y (π_y ⁻¹' {y})ᶜ = 0 := by
  intro _ π_y η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have _ : IsProbabilityMeasure (bernoulliSelfSimilarMeasure β ty p) := by
    rw [bernoulliSelfSimilarMeasure_def]
    exact Measure.isProbabilityMeasure_map_iff hπy.aemeasurable |>.mpr inferInstance
  have hcomp_ae : ∀ᵐ q ∂(bernoulliSelfSimilarMeasure β ty p ⊗ₘ η), π_y q.2 = q.1 := by
    rw [ae_iff, compProd_bernoulliSym_condDistrib hβ0 hβ1 hp0 hp1]
    have hmeas_set : MeasurableSet {q : ℝ × (ℕ → ι) | ¬ π_y q.2 = q.1} :=
      (measurableSet_eq_fun (hπy.comp measurable_snd) measurable_fst).compl
    rw [Measure.map_apply (hπy.prodMk measurable_id) hmeas_set]
    have hemp : (fun ω ↦ (π_y ω, id ω)) ⁻¹' {q : ℝ × (ℕ → ι) | ¬ π_y q.2 = q.1} = ∅ := by
      ext ω; simp
    rw [hemp, measure_empty]
  exact (Measure.ae_ae_of_ae_compProd hcomp_ae).mono fun y hy ↦ by
    rw [show (π_y ⁻¹' {y})ᶜ = {a | ¬ π_y (y, a).2 = (y, a).1} by ext a; simp]
    exact ae_iff.mp hy

private lemma measurable_kernel_closedBall {κ : ProbabilityTheory.Kernel ℝ ℝ}
    [ProbabilityTheory.IsSFiniteKernel κ] :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ κ q.1 (Metric.closedBall q.2.1 q.2.2)) := by
  have ht : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | dist p.2 p.1.2.1 ≤ p.1.2.2} :=
    (isClosed_le (continuous_dist.comp (continuous_snd.prodMk continuous_fst.snd.fst))
      continuous_fst.snd.snd).measurableSet
  convert ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap Prod.fst measurable_fst) ht using 1
  ext q; rw [ProbabilityTheory.Kernel.comap_apply]; rfl

private lemma measurable_kernel_ball {κ : ProbabilityTheory.Kernel ℝ ℝ}
    [ProbabilityTheory.IsSFiniteKernel κ] :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ κ q.1 (Metric.ball q.2.1 q.2.2)) := by
  have ht : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | dist p.2 p.1.2.1 < p.1.2.2} :=
    (isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_fst.snd.fst))
      continuous_fst.snd.snd).measurableSet
  convert ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap Prod.fst measurable_fst) ht using 1
  ext q; rw [ProbabilityTheory.Kernel.comap_apply]; rfl

private lemma measurable_pointwiseDimRatio_kernel {κ : ProbabilityTheory.Kernel ℝ ℝ}
    [ProbabilityTheory.IsSFiniteKernel κ] (r : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ MeasureTheory.pointwiseDimRatio (κ q.1) q.2 r) := by
  have hball : Measurable (fun q : ℝ × ℝ ↦ κ q.1 (Metric.ball q.2 r)) :=
    (measurable_kernel_ball (κ := κ)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hratio : Measurable (fun m : ℝ≥0∞ ↦
      if m = 0 then (⊤ : ℝ≥0∞) else if m = ⊤ then 0
      else ENNReal.ofReal (Real.log m.toReal / Real.log r)) := by
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp ENNReal.measurable_toReal).div_const (Real.log r))
  convert hratio.comp hball using 1
  ext q; rw [MeasureTheory.pointwiseDimRatio_def]; rfl

private lemma measurable_lowerPointwiseDim_kernel {κ : ProbabilityTheory.Kernel ℝ ℝ}
    [ProbabilityTheory.IsSFiniteKernel κ] :
    Measurable (fun q : ℝ × ℝ ↦ MeasureTheory.lowerPointwiseDim (κ q.1) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ MeasureTheory.lowerPointwiseDim (κ q.1) q.2) = fun q ↦
      Filter.liminf (fun n : ℕ ↦
        MeasureTheory.pointwiseDimRatio (κ q.1) q.2 ((1 / 2 : ℝ) ^ n)) atTop :=
    funext fun q ↦ MeasureTheory.lowerPointwiseDim_eq_liminf_pow (κ q.1) q.2
      (by norm_num) (by norm_num)
  exact heq ▸ Measurable.liminf fun n ↦
    measurable_pointwiseDimRatio_kernel (κ := κ) ((1 / 2 : ℝ) ^ n)

private lemma measurable_upperPointwiseDim_kernel {κ : ProbabilityTheory.Kernel ℝ ℝ}
    [ProbabilityTheory.IsSFiniteKernel κ] :
    Measurable (fun q : ℝ × ℝ ↦ MeasureTheory.upperPointwiseDim (κ q.1) q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ MeasureTheory.upperPointwiseDim (κ q.1) q.2) = fun q ↦
      Filter.limsup (fun n : ℕ ↦
        MeasureTheory.pointwiseDimRatio (κ q.1) q.2 ((1 / 2 : ℝ) ^ n)) atTop :=
    funext fun q ↦ MeasureTheory.upperPointwiseDim_eq_limsup_pow (κ q.1) q.2
      (by norm_num) (by norm_num)
  exact heq ▸ Measurable.limsup fun n ↦
    measurable_pointwiseDimRatio_kernel (κ := κ) ((1 / 2 : ℝ) ^ n)

private lemma exists_ksigma_fullMeasure_injOn {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S) :
    ∃ (S' : Set (ℕ → ι)), MeasurableSet S' ∧ bernoulliSymMeasure p S'ᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S' ∧
      ∀ (y : ℝ) (i : ι),
        MeasurableSet (affineSimCodingMap α tx '' ({ω | ω 0 = i} ∩ S' ∩
          affineSimCodingMap β ty ⁻¹' {y})) := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have _ : BorelSpace ι := ⟨by
    ext s; exact iff_of_true MeasurableSet.of_discrete
      (MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))⟩
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have _ : (bernoulliSymMeasure p).InnerRegular := inferInstance
  obtain ⟨S, hSc, hSinj⟩ := hinj
  obtain ⟨N, hSN, hNmeas, hN0⟩ := exists_measurable_superset_of_null hSc
  let S₁ : Set (ℕ → ι) := Nᶜ
  have hS₁_compl : bernoulliSymMeasure p S₁ᶜ = 0 := by simpa [S₁] using hN0
  have hex (k : ℕ) : ∃ K : Set (ℕ → ι), K ⊆ S₁ ∧ IsCompact K ∧
      bernoulliSymMeasure p (S₁ \ K) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    hNmeas.compl.exists_isCompact_sdiff_lt (measure_ne_top _ _)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose K hK_sub hK_comp hK_lt using hex
  let S' : Set (ℕ → ι) := ⋃ k : ℕ, K k
  have hdiff_zero : bernoulliSymMeasure p (S₁ \ S') = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    have hsub : S₁ \ S' ⊆ S₁ \ K k := fun ω ⟨h1, h2⟩ ↦
      ⟨h1, fun hkω ↦ h2 (Set.mem_iUnion.mpr ⟨k, hkω⟩)⟩
    exact ((measure_mono hsub).trans (hK_lt k).le).trans
      ((ENNReal.ofReal_le_ofReal hk.le).trans_eq ENNReal.ofReal_coe_nnreal)
  have hsub_compl : S'ᶜ ⊆ S₁ᶜ ∪ (S₁ \ S') := fun ω hω ↦
    if h1 : ω ∈ S₁ then Or.inr ⟨h1, hω⟩ else Or.inl h1
  have hS'_compl : bernoulliSymMeasure p S'ᶜ = 0 :=
    measure_mono_null hsub_compl (measure_union_null hS₁_compl hdiff_zero)
  refine ⟨S', MeasurableSet.iUnion fun k ↦ (hK_comp k).isClosed.measurableSet, hS'_compl,
    hSinj.mono ((Set.iUnion_subset hK_sub).trans (Set.compl_subset_comm.mp hSN)), fun y i ↦ ?_⟩
  have himg_eq : affineSimCodingMap α tx '' ({ω | ω 0 = i} ∩ S' ∩
      affineSimCodingMap β ty ⁻¹' {y}) =
      ⋃ k : ℕ, affineSimCodingMap α tx ''
        ({ω | ω 0 = i} ∩ K k ∩ affineSimCodingMap β ty ⁻¹' {y}) := by
    rw [← Set.image_iUnion]; congr 1; ext ω; simp [S', and_assoc]
  rw [himg_eq]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hcomp_k : IsCompact ({ω : ℕ → ι | ω 0 = i} ∩ K k ∩ affineSimCodingMap β ty ⁻¹' {y}) :=
    ((hK_comp k).inter_left (isClosed_eq (continuous_apply 0) continuous_const)).inter_right
      (isClosed_singleton.preimage (continuous_affineSimCodingMap_abs hβ0 hβ1))
  exact (hcomp_k.image (continuous_affineSimCodingMap_abs hα0 hα1)).isClosed.measurableSet

private lemma ae_bernoulli_of_ae_condDistrib {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {β ty p : ι → ℝ}
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {E : Set (ℕ → ι)} (hE : MeasurableSet E)
    (h : ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      ∀ᵐ ω ∂(@ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
        inferInstance inferInstance inferInstance inferInstance inferInstance id
        (affineSimCodingMap β ty) (bernoulliSymMeasure p)
        (isFiniteMeasure_bernoulliSymMeasure hp0 hp1) y), ω ∈ E) :
    ∀ᵐ ω ∂(bernoulliSymMeasure p), ω ∈ E := by
  let _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let m := bernoulliSymMeasure p; let π_y := affineSimCodingMap β ty
  let ν_y := bernoulliSelfSimilarMeasure β ty p; let η := ProbabilityTheory.condDistrib id π_y m
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have _ : IsProbabilityMeasure ν_y :=
    Measure.isProbabilityMeasure_map_iff hπy.aemeasurable |>.mpr inferInstance
  have hm_null : m Eᶜ = 0 := by
    calc m Eᶜ = (m.map (fun ω ↦ (π_y ω, id ω))) (Set.univ ×ˢ Eᶜ) := by
          rw [Measure.map_apply (hπy.prodMk measurable_id) (MeasurableSet.univ.prod hE.compl)]
          congr 1; ext ω; simp
      _ = (ν_y ⊗ₘ η) (Set.univ ×ˢ Eᶜ) := by rw [compProd_bernoulliSym_condDistrib hβ0 hβ1 hp0 hp1]
      _ = ∫⁻ y, η y Eᶜ ∂ν_y := by
          rw [Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ]
      _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂ν_y := lintegral_congr_ae (h.mono fun y hy ↦ ae_iff.mp hy)
      _ = 0 := lintegral_zero
  rw [ae_iff]; convert hm_null using 2

private lemma condDistrib_good_fiber_ae {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {β ty p : ι → ℝ}
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {S' : Set (ℕ → ι)} (hS'_meas : MeasurableSet S') (hS'_compl : bernoulliSymMeasure p S'ᶜ = 0) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let η := ProbabilityTheory.condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p)
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      η y S'ᶜ = 0 ∧ η y (affineSimCodingMap β ty ⁻¹' {y})ᶜ = 0 ∧
        ∀ i : ι, (η y).restrict {ω : ℕ → ι | ω 0 = i} =
          ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) •
            (η ((y - ty i) / β i)).map (seqPrepend i) := by
  intro _ η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let m := bernoulliSymMeasure p; let π_y := affineSimCodingMap β ty
  let ν_y := bernoulliSelfSimilarMeasure β ty p
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have _ : IsProbabilityMeasure ν_y :=
    Measure.isProbabilityMeasure_map_iff hπy.aemeasurable |>.mpr inferInstance
  have hae_S' : ∀ᵐ y ∂ν_y, η y S'ᶜ = 0 := by
    have hcomp_ae : ∀ᵐ q ∂(ν_y ⊗ₘ η), q.2 ∈ S' := by
      rw [ae_iff, compProd_bernoulliSym_condDistrib hβ0 hβ1 hp0 hp1,
        show {q : ℝ × (ℕ → ι) | ¬ q.2 ∈ S'} = Set.univ ×ˢ S'ᶜ by ext q; simp,
        Measure.map_apply (hπy.prodMk measurable_id) (MeasurableSet.univ.prod hS'_meas.compl)]
      convert hS'_compl using 2; ext ω; simp
    exact (Measure.ae_ae_of_ae_compProd hcomp_ae).mono fun y hy ↦ ae_iff.mp hy
  have hae_rec : ∀ᵐ y ∂ν_y, ∀ i : ι, (η y).restrict {ω : ℕ → ι | ω 0 = i} =
      ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) •
        (η ((y - ty i) / β i)).map (seqPrepend i) :=
    ae_all_iff.mpr fun i ↦ condDistrib_bernoulliSymMeasure_restrict_cylinderOne_ae
      hβ0 hβ1 hp0 hp1 i
  filter_upwards [hae_S', ae_fib_condDistrib_eq_self β ty p hβ0 hβ1 hp0 hp1, hae_rec]
    with y hy1 hy2 hy3
  exact ⟨hy1, hy2, hy3⟩

private lemma preimage_fiberSlice_eq_of_injOn {ι : Type*} {α β tx ty : ι → ℝ}
    {S' : Set (ℕ → ι)} (hSinj : Set.InjOn (diagAffineCodingMap α β tx ty) S')
    (y : ℝ) (i : ι) :
    let π_x := affineSimCodingMap α tx
    let π_y := affineSimCodingMap β ty
    let B := π_x '' ({ω | ω 0 = i} ∩ S' ∩ π_y ⁻¹' {y})
    S' ∩ π_y ⁻¹' {y} ∩ π_x ⁻¹' B = S' ∩ π_y ⁻¹' {y} ∩ {ω | ω 0 = i} := by
  intro π_x π_y B
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_image]
  constructor
  · rintro ⟨⟨hωS, hωy⟩, ω', ⟨⟨hω'0, hω'S⟩, hω'y⟩, hπx⟩
    dsimp only [π_x, π_y] at hπx hω'y hωy
    have hdiag : diagAffineCodingMap α β tx ty ω' = diagAffineCodingMap α β tx ty ω := by
      rw [diagAffineCodingMap_def, diagAffineCodingMap_def, hπx, hω'y, hωy]
    exact ⟨⟨hωS, hωy⟩, (hSinj hω'S hωS hdiag) ▸ hω'0⟩
  · rintro ⟨⟨hωS, hωy⟩, hω0⟩
    exact ⟨⟨hωS, hωy⟩, ω, ⟨⟨hω0, hωS⟩, hωy⟩, rfl⟩

private lemma kernel_inter_fiberSlice_eq {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    {S' : Set (ℕ → ι)} (hSinj : Set.InjOn (diagAffineCodingMap α β tx ty) S')
    (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) (y : ℝ) (i : ι)
    (hy1 : η y S'ᶜ = 0) (hy2 : η y (affineSimCodingMap β ty ⁻¹' {y})ᶜ = 0)
    (hy3 : (η y).restrict {ω : ℕ → ι | ω 0 = i} =
      ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) •
        (η ((y - ty i) / β i)).map (seqPrepend i))
    {E : Set ℝ} (hE : MeasurableSet E) :
    let π_x := affineSimCodingMap α tx
    let π_y := affineSimCodingMap β ty
    let B := π_x '' ({ω | ω 0 = i} ∩ S' ∩ π_y ⁻¹' {y})
    MeasurableSet B →
    ((η y).map π_x) (B ∩ E) =
      ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) *
        ((η ((y - ty i) / β i)).map π_x) (affineSimIFS α tx i ⁻¹' E) := by
  intro π_x π_y B hB
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hgood_compl : η y (S' ∩ π_y ⁻¹' {y})ᶜ = 0 := by
    rw [Set.compl_inter]; exact measure_union_null hy1 hy2
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  have hS_ifs : Measurable (affineSimIFS α tx i) :=
    (isContractingSimilarity_abs_affineSimIFS hα0 hα1 i).continuous.measurable
  have h1 : ((η y).map π_x) (B ∩ E) = η y (S' ∩ π_y ⁻¹' {y} ∩ π_x ⁻¹' B ∩ π_x ⁻¹' E) := by
    rw [Measure.map_apply hπx (hB.inter hE), Set.preimage_inter,
      ← measure_inter_eq_of_compl_null hgood_compl]
    congr 1; ext ω
    exact ⟨fun ⟨⟨hB', hE'⟩, hS, hy'⟩ ↦ ⟨⟨⟨hS, hy'⟩, hB'⟩, hE'⟩,
      fun ⟨⟨⟨hS, hy'⟩, hB'⟩, hE'⟩ ↦ ⟨⟨hB', hE'⟩, hS, hy'⟩⟩
  have h2 : η y (S' ∩ π_y ⁻¹' {y} ∩ π_x ⁻¹' B ∩ π_x ⁻¹' E) =
      ((η y).restrict {ω : ℕ → ι | ω 0 = i}) (π_x ⁻¹' E) := by
    rw [preimage_fiberSlice_eq_of_injOn hSinj y i, Measure.restrict_apply (hπx hE),
      ← measure_inter_eq_of_compl_null (A := π_x ⁻¹' E ∩ {ω : ℕ → ι | ω 0 = i}) hgood_compl]
    congr 1; ext ω
    exact ⟨fun ⟨⟨⟨hS, hy'⟩, h0⟩, hE'⟩ ↦ ⟨⟨hE', h0⟩, hS, hy'⟩,
      fun ⟨⟨hE', h0⟩, hS, hy'⟩ ↦ ⟨⟨⟨hS, hy'⟩, h0⟩, hE'⟩⟩
  rw [h1, h2, hy3, smul_apply, smul_eq_mul, Measure.map_apply hprep (hπx hE),
    Measure.map_apply hπx (hS_ifs hE)]
  congr 2; ext ω
  simp [π_x, affineSimCodingMap_seqPrepend_abs hα0 hα1 i ω, affineSimIFS_apply]

end KernelMeasurabilityAndKSigma

section RadiusAndMakerFunction

private noncomputable def diagSliceRad {ι : Type*} (α tx : ι → ℝ) (ω : ℕ → ι) (n : ℕ) : ℝ :=
  (Metric.diam (Set.range (affineSimCodingMap α tx)) + 1) * |wordProd α (seqRestrict ω n)|

private lemma diagSliceRad_zero {ι : Type*} (α tx : ι → ℝ) (ω : ℕ → ι) :
    diagSliceRad α tx ω 0 = Metric.diam (Set.range (affineSimCodingMap α tx)) + 1 := by
  simp [diagSliceRad]

private lemma wordProd_seqRestrict_exact {ι : Type*} (r : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordProd r (seqRestrict ω n) = ∏ k ∈ Finset.range n, r (ω k) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']; simp [mul_comm]

private lemma abs_wordProd_pos_exact {ι : Type*} {r : ι → ℝ} (hr : ∀ i, 0 < |r i|)
    (w : Word ι) : 0 < |wordProd r w| := by
  induction w with
  | nil => simp
  | cons i u ih => rw [wordProd_cons, abs_mul]; exact mul_pos (hr i) ih

private lemma diagSliceRad_pos {ι : Type*} {α tx : ι → ℝ} (hα0 : ∀ i, 0 < |α i|)
    (ω : ℕ → ι) (n : ℕ) : 0 < diagSliceRad α tx ω n :=
  mul_pos (by linarith [Metric.diam_nonneg (s := Set.range (affineSimCodingMap α tx))])
    (abs_wordProd_pos_exact hα0 _)

private lemma diagSliceRad_le_diam_add_one {ι : Type*} {α tx : ι → ℝ} (hα1 : ∀ i, |α i| < 1)
    (ω : ℕ → ι) (n : ℕ) :
    diagSliceRad α tx ω n ≤ Metric.diam (Set.range (affineSimCodingMap α tx)) + 1 := by
  have hwp : |wordProd α (seqRestrict ω n)| ≤ 1 := by
    rw [wordProd_seqRestrict_exact, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ abs_nonneg _)
      (fun k _ ↦ (hα1 (ω k)).le)).trans_eq (by simp)
  exact mul_le_of_le_one_right
    (by linarith [Metric.diam_nonneg (s := Set.range (affineSimCodingMap α tx))]) hwp

private lemma diagSliceRad_succ {ι : Type*} (α tx : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    diagSliceRad α tx ω (n + 1) = |α (ω 0)| * diagSliceRad α tx (seqShift ω) n := by
  simp only [diagSliceRad, seqRestrict_succ, wordProd_cons, abs_mul]; ring

private lemma diagSliceRad_succ_right {ι : Type*} (α tx : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    diagSliceRad α tx ω (n + 1) = diagSliceRad α tx ω n * |α (ω n)| := by
  simp only [diagSliceRad, seqRestrict_succ_append, wordProd_append, wordProd_singleton, abs_mul]
  ring

private lemma diagSliceRad_ratio_bound {ι : Type*} [Fintype ι] [Nonempty ι] {α tx : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1) (ω : ℕ → ι) :
    let q_min := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |α i|
    0 < q_min ∧
      (∀ n, q_min * diagSliceRad α tx ω n ≤ diagSliceRad α tx ω (n + 1) ∧
        diagSliceRad α tx ω (n + 1) ≤ diagSliceRad α tx ω n) ∧
      Tendsto (diagSliceRad α tx ω) atTop (𝓝 0) := by
  intro q_min
  have hqmin_pos : 0 < q_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα0 i
  let q_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |α i|
  have hqmax_nn : 0 ≤ q_max :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ (Classical.arbitrary ι)))
  have hqmax_lt : q_max < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hα1 i
  refine ⟨hqmin_pos, fun n ↦ ?_, ?_⟩
  · rw [diagSliceRad_succ_right]
    have hpos := (diagSliceRad_pos (tx := tx) hα0 ω n).le
    exact ⟨(mul_le_mul_of_nonneg_right (Finset.inf'_le (fun i ↦ |α i|)
        (Finset.mem_univ _)) hpos).trans_eq (mul_comm _ _),
      mul_le_of_le_one_right hpos (hα1 (ω n)).le⟩
  · have hD : 0 ≤ Metric.diam (Set.range (affineSimCodingMap α tx)) + 1 := by
      linarith [Metric.diam_nonneg (s := Set.range (affineSimCodingMap α tx))]
    have hbound : ∀ n, diagSliceRad α tx ω n ≤
        (Metric.diam (Set.range (affineSimCodingMap α tx)) + 1) * q_max ^ n := fun n ↦ by
      rw [diagSliceRad, wordProd_seqRestrict_exact, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (g := fun _ ↦ q_max)
        (fun _ _ ↦ abs_nonneg _)
        fun k _ ↦ Finset.le_sup' (fun i ↦ |α i|) (Finset.mem_univ (ω k))).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])) hD
    have ht0 : Tendsto (fun n ↦ (Metric.diam (Set.range (affineSimCodingMap α tx)) + 1) *
        q_max ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqmax_nn hqmax_lt).const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun n ↦ (diagSliceRad_pos (tx := tx) hα0 ω n).le) hbound

private lemma diagSliceRad_measurable {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (α tx : ι → ℝ) (n : ℕ) : Measurable (fun ω : ℕ → ι ↦ diagSliceRad α tx ω n) := by
  have heq : (fun ω : ℕ → ι ↦ diagSliceRad α tx ω n) = fun ω ↦
      (Metric.diam (Set.range (affineSimCodingMap α tx)) + 1) *
        |∏ k ∈ Finset.range n, α (ω k)| := by ext ω; rw [diagSliceRad, wordProd_seqRestrict_exact]
  rw [heq]
  exact measurable_const.mul (continuous_abs.measurable.comp
    (Finset.measurable_prod _ fun k _ ↦ Measurable.of_discrete.comp (measurable_pi_apply k)))

private lemma closedBall_diagSliceRad_zero_eq_one {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α tx : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (μ : Measure (ℕ → ι)) [IsProbabilityMeasure μ] (ω : ℕ → ι) :
    (μ.map (affineSimCodingMap α tx))
      (Metric.closedBall (affineSimCodingMap α tx ω) (diagSliceRad α tx ω 0)) = 1 := by
  let π_x := affineSimCodingMap α tx
  have hK : IsCompact (Set.range π_x) := isCompact_range_affineSimCodingMap_abs hα0 hα1
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have _ : IsProbabilityMeasure (μ.map π_x) :=
    Measure.isProbabilityMeasure_map_iff hπx.aemeasurable |>.mpr inferInstance
  have hsub : Set.range π_x ⊆ Metric.closedBall (π_x ω) (diagSliceRad α tx ω 0) := by
    rintro x ⟨ω', rfl⟩
    rw [Metric.mem_closedBall, diagSliceRad_zero]
    exact (Metric.dist_le_diam_of_mem hK.isBounded (Set.mem_range_self ω')
      (Set.mem_range_self ω)).trans (by linarith)
  have h1 : (μ.map π_x) (Set.range π_x) = 1 := by
    rw [Measure.map_apply hπx hK.isClosed.measurableSet, Set.preimage_range, measure_univ]
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (h1 ▸ measure_mono hsub)

private lemma measurable_seqShift {ι : Type*} [MeasurableSpace ι] :
    Measurable (seqShift : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)

private noncomputable def diagSliceMakerFun {ι : Type*} [MeasurableSpace ι]
    (α β tx ty : ι → ℝ) (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) (n : ℕ) (ω : ℕ → ι) : ℝ :=
  let π_x := affineSimCodingMap α tx;
  let π_y := affineSimCodingMap β ty;
  let κ_x := η.map π_x;
  -Real.log
    ((ENNReal.ofReal ((η (π_y ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}) *
        κ_x (π_y (seqShift ω)) (Metric.closedBall (π_x (seqShift ω))
          (diagSliceRad α tx (seqShift ω) n))).toReal /
      (κ_x (π_y ω) (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))).toReal)

private lemma measurable_condDistrib_cyl0 {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {β ty : ι → ℝ} (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) :
    Measurable (fun ω : ℕ → ι ↦
      (η (affineSimCodingMap β ty ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hπy : Measurable (affineSimCodingMap β ty) := measurable_affineSimCodingMap_abs hβ0 hβ1
  have heq : (fun ω : ℕ → ι ↦
      (η (affineSimCodingMap β ty ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}) =
      fun ω ↦ ∑ i : ι, ({ω'' : ℕ → ι | ω'' 0 = i}).indicator
        (fun ω'' ↦ (η (affineSimCodingMap β ty ω'')).real {ω' : ℕ → ι | ω' 0 = i}) ω := by
    ext ω
    rw [Finset.sum_eq_single (ω 0)
      (fun j _ hj ↦ Set.indicator_of_notMem (by simpa using hj.symm) _)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Set.indicator_of_mem]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hAi : MeasurableSet ({ω' : ℕ → ι | ω' 0 = i}) :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  exact (ENNReal.measurable_toReal.comp
    ((ProbabilityTheory.Kernel.measurable_coe η hAi).comp hπy)).indicator hAi

private lemma diagSliceMakerFun_measurable {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) [ProbabilityTheory.IsSFiniteKernel η] (n : ℕ) :
    Measurable (diagSliceMakerFun α β tx ty η n) := by
  let π_x := affineSimCodingMap α tx
  let π_y := affineSimCodingMap β ty
  let κ_x := η.map π_x
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hshift : Measurable (seqShift : (ℕ → ι) → ℕ → ι) := measurable_seqShift
  have hm1 : Measurable (fun ω : ℕ → ι ↦
      ENNReal.ofReal ((η (π_y ω)).real {ω' : ℕ → ι | ω' 0 = ω 0})) :=
    ENNReal.measurable_ofReal.comp (measurable_condDistrib_cyl0 hβ0 hβ1 η)
  have hm2 : Measurable (fun ω : ℕ → ι ↦
      κ_x (π_y (seqShift ω)) (Metric.closedBall (π_x (seqShift ω))
        (diagSliceRad α tx (seqShift ω) n))) :=
    (measurable_kernel_closedBall (κ := κ_x)).comp
      ((hπy.comp hshift).prodMk
        ((hπx.comp hshift).prodMk ((diagSliceRad_measurable α tx n).comp hshift)))
  have hm3 : Measurable (fun ω : ℕ → ι ↦
      κ_x (π_y ω) (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))) :=
    (measurable_kernel_closedBall (κ := κ_x)).comp
      (hπy.prodMk (hπx.prodMk (diagSliceRad_measurable α tx (n + 1))))
  unfold diagSliceMakerFun
  exact ((ENNReal.measurable_toReal.comp (hm1.mul hm2)).div
    (ENNReal.measurable_toReal.comp hm3)).log.neg

private lemma diagSliceMakerFun_num_eq {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    {S' : Set (ℕ → ι)} (hSinj : Set.InjOn (diagAffineCodingMap α β tx ty) S')
    (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) {y : ℝ}
    (hy1 : η y S'ᶜ = 0) (hy2 : η y (affineSimCodingMap β ty ⁻¹' {y})ᶜ = 0)
    (hy3 : ∀ i : ι, (η y).restrict {ω : ℕ → ι | ω 0 = i} =
      ENNReal.ofReal ((η y).real {ω : ℕ → ι | ω 0 = i}) •
        (η ((y - ty i) / β i)).map (seqPrepend i))
    {ω : ℕ → ι} (hωy : affineSimCodingMap β ty ω = y) (n : ℕ) :
    let π_x := affineSimCodingMap α tx
    let π_y := affineSimCodingMap β ty
    let κ_x := η.map π_x
    let B := π_x '' ({ω' | ω' 0 = ω 0} ∩ S' ∩ π_y ⁻¹' {y})
    MeasurableSet B →
    ENNReal.ofReal ((η (π_y ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}) *
        κ_x (π_y (seqShift ω)) (Metric.closedBall (π_x (seqShift ω))
          (diagSliceRad α tx (seqShift ω) n)) =
      κ_x y (B ∩ Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1))) := by
  intro π_x π_y κ_x B hB
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hβ_ne : β (ω 0) ≠ 0 := abs_pos.mp (hβ0 (ω 0))
  have hy_step : (y - ty (ω 0)) / β (ω 0) = π_y (seqShift ω) := by
    have h1 := affineSimCodingMap_seqPrepend_abs hβ0 hβ1 (t := ty) (ω 0) (seqShift ω)
    rw [seqPrepend_zero_seqShift, affineSimIFS_apply] at h1
    change π_y ω = β (ω 0) * π_y (seqShift ω) + ty (ω 0) at h1
    dsimp only [π_y] at h1; rw [hωy] at h1; rw [h1]; field_simp [hβ_ne]; ring
  have hpre_ball : affineSimIFS α tx (ω 0) ⁻¹'
      Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)) =
      Metric.closedBall (π_x (seqShift ω)) (diagSliceRad α tx (seqShift ω) n) := by
    have hx_step : π_x ω = affineSimIFS α tx (ω 0) (π_x (seqShift ω)) := by
      simpa [seqPrepend_zero_seqShift] using
        affineSimCodingMap_seqPrepend_abs hα0 hα1 (t := tx) (ω 0) (seqShift ω)
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall, hx_step, affineSimIFS_apply,
      diagSliceRad_succ, Real.dist_eq]
    rw [show α (ω 0) * z + tx (ω 0) - (α (ω 0) * π_x (seqShift ω) + tx (ω 0)) =
      α (ω 0) * (z - π_x (seqShift ω)) by ring, abs_mul]
    exact mul_le_mul_iff_right₀ (hα0 (ω 0))
  have hker := kernel_inter_fiberSlice_eq hα0 hα1 hSinj η y (ω 0) hy1 hy2 (hy3 (ω 0))
    (E := Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))
    Metric.isClosed_closedBall.measurableSet hB
  have hκ_app : ∀ y', κ_x y' = (η y').map π_x :=
    fun y' ↦ ProbabilityTheory.Kernel.map_apply η hπx y'
  change ENNReal.ofReal ((η (π_y ω)).real {ω' | ω' 0 = ω 0}) *
      (κ_x (π_y (seqShift ω)))
        (Metric.closedBall (π_x (seqShift ω)) (diagSliceRad α tx (seqShift ω) n)) =
    (κ_x y) (B ∩ Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))
  rw [show π_y ω = y from hωy, ← hy_step, hκ_app y, hκ_app ((y - ty (ω 0)) / β (ω 0)),
    ← hpre_ball]
  exact hker.symm

private lemma neg_log_div_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ -Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact neg_nonneg.mpr (Real.log_nonpos (div_pos ha_pos (ha_pos.trans_le hab)).le
      ((div_le_one (ha_pos.trans_le hab)).mpr hab))

private lemma exp_neg_mul_of_lt_neg_log_div {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlt : (k : ℝ) < -Real.log (a / b)) : a ≤ Real.exp (-(k : ℝ)) * b := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hne0 : a ≠ 0 := by rintro rfl; simp only [zero_div, Real.log_zero, neg_zero] at hlt; linarith
  have hbne0 : b ≠ 0 := by
    rintro rfl; simp only [div_zero, Real.log_zero, neg_zero] at hlt; linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbne0)
  have hdiv : a / b < Real.exp (-(k : ℝ)) :=
    (Real.log_lt_iff_lt_exp (div_pos ha_pos hb_pos)).mp (by linarith)
  exact ((div_lt_iff₀ hb_pos).mp hdiv).le

private lemma condDistrib_makerFun_nonneg_and_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {S' : Set (ℕ → ι)} (hS'_meas : MeasurableSet S')
    (hS'_compl : bernoulliSymMeasure p S'ᶜ = 0)
    (hSinj : Set.InjOn (diagAffineCodingMap α β tx ty) S')
    (hB_meas : ∀ (y : ℝ) (i : ι), MeasurableSet (affineSimCodingMap α tx ''
      ({ω | ω 0 = i} ∩ S' ∩ affineSimCodingMap β ty ⁻¹' {y}))) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let η := ProbabilityTheory.condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p)
    ∃ N : ℕ, 0 < N ∧
      (∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
        (∀ᵐ ω ∂(η y), ∀ n : ℕ, 0 ≤ diagSliceMakerFun α β tx ty η n ω) ∧
        (∀ k : ℕ, (η y) {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < diagSliceMakerFun α β tx ty η n ω} ≤
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ)))) ∧
        (∀ᵐ ω ∂(η y), Tendsto (fun n : ℕ ↦ diagSliceMakerFun α β tx ty η n ω) atTop (𝓝 0))) := by
  intro _ η
  classical
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let π_x := affineSimCodingMap α tx; let π_y := affineSimCodingMap β ty; let κ_x := η.map π_x
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hκ_app : ∀ y, κ_x y = (η y).map π_x := fun y ↦ ProbabilityTheory.Kernel.map_apply η hπx y
  have _ (y : ℝ) : IsProbabilityMeasure (κ_x y) :=
    (ProbabilityTheory.Kernel.IsMarkovKernel.map η hπx).isProbabilityMeasure y
  obtain ⟨N, hN_pos, hBes⟩ := MeasureTheory.exists_besicovitch_multiplicity ℝ
  let D_x : ℝ := Metric.diam (Set.range π_x) + 1
  have hD_pos : 0 < D_x := by linarith [Metric.diam_nonneg (s := Set.range π_x)]
  have hgood := condDistrib_good_fiber_ae (ty := ty) hβ0 hβ1 hp0 hp1 hS'_meas hS'_compl
  refine ⟨N, hN_pos, ?_⟩
  filter_upwards [hgood] with y ⟨hy_S', hy_fib, hy_rec⟩
  have hgood_compl : η y (S' ∩ π_y ⁻¹' {y})ᶜ = 0 := by
    rw [Set.compl_inter]; exact measure_union_null hy_S' hy_fib
  have hgood_ae : ∀ᵐ ω ∂(η y), ω ∈ S' ∧ π_y ω = y := by
    rw [ae_iff]; convert hgood_compl using 2; ext ω; by_cases h1 : ω ∈ S' <;> simp [h1]
  have hpart1 : ∀ᵐ ω ∂(η y), ∀ n : ℕ, 0 ≤ diagSliceMakerFun α β tx ty η n ω := by
    filter_upwards [hgood_ae] with ω ⟨_, hωy⟩ n
    have hnum := diagSliceMakerFun_num_eq hα0 hα1 hβ0 hβ1 hSinj η hy_S' hy_fib hy_rec hωy n
      (hB_meas y (ω 0))
    have htoReal_le :=
      ENNReal.toReal_mono (measure_ne_top (κ_x y) _) (measure_mono (Set.inter_subset_right :
      (π_x '' ({ω' | ω' 0 = ω 0} ∩ S' ∩ π_y ⁻¹' {y})) ∩
        Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)) ⊆ _))
    dsimp only [diagSliceMakerFun]; rw [hnum, show affineSimCodingMap β ty ω = y from hωy]
    exact neg_log_div_nonneg_of_le ENNReal.toReal_nonneg htoReal_le
  have hpart2 : ∀ k : ℕ, (η y) {ω : ℕ → ι |
      ∃ n : ℕ, (k : ℝ) < diagSliceMakerFun α β tx ty η n ω} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ))) := by
    intro k
    let B : ι → Set ℝ := fun i ↦ π_x '' ({ω' | ω' 0 = i} ∩ S' ∩ π_y ⁻¹' {y})
    let A : Set (ℕ → ι) := {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < diagSliceMakerFun α β tx ty η n ω}
    let E_bes : ι → Set ℝ := fun i ↦ {x : ℝ | ∃ r ∈ Set.Ioc 0 D_x,
      ((κ_x y).restrict (B i)) (Metric.closedBall x r) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ))) * (κ_x y) (Metric.closedBall x r)}
    have hA_sub : A ∩ (S' ∩ π_y ⁻¹' {y}) ⊆ ⋃ i : ι, π_x ⁻¹' (E_bes i ∩ B i) := by
      rintro ω ⟨⟨n, hn⟩, hωS, hωy⟩
      have hωy' : π_y ω = y := hωy
      have hnum := diagSliceMakerFun_num_eq hα0 hα1 hβ0 hβ1 hSinj η hy_S' hy_fib hy_rec hωy' n
        (hB_meas y (ω 0))
      dsimp only [diagSliceMakerFun] at hn
      rw [hnum, show affineSimCodingMap β ty ω = y from hωy'] at hn
      have hmul := exp_neg_mul_of_lt_neg_log_div ENNReal.toReal_nonneg ENNReal.toReal_nonneg hn
      have hmul_enn : κ_x y (B (ω 0) ∩ Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1))) ≤
          ENNReal.ofReal (Real.exp (-(k : ℝ))) *
            κ_x y (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1))) := by
        calc κ_x y (B (ω 0) ∩ Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))
            = ENNReal.ofReal ((κ_x y (B (ω 0) ∩
                Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))).toReal) :=
              (ENNReal.ofReal_toReal (measure_ne_top (κ_x y) _)).symm
          _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ)) *
                (κ_x y (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))).toReal) :=
              ENNReal.ofReal_le_ofReal hmul
          _ = ENNReal.ofReal (Real.exp (-(k : ℝ))) *
                κ_x y (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1))) := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
                ENNReal.ofReal_toReal (measure_ne_top (κ_x y) _)]
      refine Set.mem_iUnion.mpr ⟨ω 0, ⟨diagSliceRad α tx ω (n + 1),
        ⟨diagSliceRad_pos hα0 ω (n + 1), diagSliceRad_le_diam_add_one hα1 ω (n + 1)⟩, ?_⟩,
        ⟨ω, ⟨⟨rfl, hωS⟩, hωy⟩, rfl⟩⟩
      rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_comm]
      exact hmul_enn
    have hterm (i : ι) : (η y) (π_x ⁻¹' (E_bes i ∩ B i)) ≤
        ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) := by
      have h1 : (η y) (π_x ⁻¹' (E_bes i ∩ B i)) ≤
        ((η y).restrict (π_x ⁻¹' B i)) (π_x ⁻¹' E_bes i) :=
        by rw [Set.preimage_inter]; exact Measure.le_restrict_apply _ _
      have h2 : ((η y).restrict (π_x ⁻¹' B i)) (π_x ⁻¹' E_bes i) ≤
          ((κ_x y).restrict (B i)) (E_bes i) := by
        have hmap := Measure.le_map_apply hπx.aemeasurable (E_bes i) (μ :=
          (η y).restrict (π_x ⁻¹' B i))
        rwa [← Measure.restrict_map hπx (hB_meas y i), ← hκ_app y] at hmap
      have h3 := hBes ((κ_x y).restrict (B i)) (κ_x y) D_x (Real.exp (-(k : ℝ))) hD_pos
        (Real.exp_pos _).le
      rw [measure_univ, mul_one] at h3
      exact h1.trans (h2.trans h3)
    calc (η y) A
        = (η y) (A ∩ (S' ∩ π_y ⁻¹' {y})) := (measure_inter_eq_of_compl_null hgood_compl).symm
      _ ≤ (η y) (⋃ i : ι, π_x ⁻¹' (E_bes i ∩ B i)) := measure_mono hA_sub
      _ ≤ ∑ i : ι, (η y) (π_x ⁻¹' (E_bes i ∩ B i)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : ι, ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  have hpart3 : ∀ᵐ ω ∂(η y),
    Tendsto (fun n : ℕ ↦ diagSliceMakerFun α β tx ty η n ω) atTop (𝓝 0) := by
    have hae_bes : ∀ᵐ ω ∂(η y), ∀ i : ι,
        Tendsto (fun r ↦ (κ_x y) ((π_x '' ({ω' | ω' 0 = i} ∩ S' ∩ π_y ⁻¹' {y})) ∩
            Metric.closedBall (π_x ω) r) / (κ_x y) (Metric.closedBall (π_x ω) r)) (𝓝[>] 0)
          (𝓝 ((π_x '' ({ω' | ω' 0 = i} ∩ S' ∩ π_y ⁻¹' {y})).indicator 1 (π_x ω))) := by
      rw [ae_all_iff]; intro i
      have hb := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (κ_x y) (hB_meas y i)
      rw [hκ_app y] at hb
      simpa only [← hκ_app y] using ae_of_ae_map hπx.aemeasurable hb
    filter_upwards [hgood_ae, hae_bes] with ω ⟨hωS, hωy⟩ hbes
    have hbes0 := hbes (ω 0)
    have hmemB : π_x ω ∈ π_x '' ({ω' | ω' 0 = ω 0} ∩ S' ∩ π_y ⁻¹' {y}) :=
      ⟨ω, ⟨⟨rfl, hωS⟩, hωy⟩, rfl⟩
    rw [Set.indicator_of_mem hmemB, Pi.one_apply] at hbes0
    have hrad_within : Tendsto (fun n : ℕ ↦ diagSliceRad α tx ω (n + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((diagSliceRad_ratio_bound hα0 hα1 ω).2.2.comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall fun n ↦ diagSliceRad_pos hα0 ω (n + 1))
    have hcomp_toReal : Tendsto (fun n : ℕ ↦
        (((κ_x y) ((π_x '' ({ω' | ω' 0 = ω 0} ∩ S' ∩ π_y ⁻¹' {y})) ∩
            Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))).toReal /
          ((κ_x y) (Metric.closedBall (π_x ω) (diagSliceRad α tx ω (n + 1)))).toReal))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp (hbes0.comp hrad_within)
    have hcomp_log := ((Real.continuousAt_log one_ne_zero).tendsto.comp hcomp_toReal).neg
    rw [Real.log_one, neg_zero] at hcomp_log
    refine hcomp_log.congr fun n ↦ ?_
    have hnum := diagSliceMakerFun_num_eq hα0 hα1 hβ0 hβ1 hSinj η hy_S' hy_fib hy_rec hωy n
      (hB_meas y (ω 0))
    dsimp only [diagSliceMakerFun, Function.comp_def]
    rw [hnum, show affineSimCodingMap β ty ω = y from hωy]
  exact ⟨hpart1, hpart2, hpart3⟩

end RadiusAndMakerFunction

section MakerErgodicAndBirkhoff

private lemma makerAverage_diagSliceMakerFun_tendsto_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {S' : Set (ℕ → ι)} (hS'_meas : MeasurableSet S')
    (hS'_compl : bernoulliSymMeasure p S'ᶜ = 0)
    (hSinj : Set.InjOn (diagAffineCodingMap α β tx ty) S')
    (hB_meas : ∀ (y : ℝ) (i : ι), MeasurableSet (affineSimCodingMap α tx ''
      ({ω | ω 0 = i} ∩ S' ∩ affineSimCodingMap β ty ⁻¹' {y}))) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let η := ProbabilityTheory.condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p)
    ∀ᵐ ω ∂(bernoulliSymMeasure p), Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω))
      atTop (𝓝 0) := by
  intro _ η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let m := bernoulliSymMeasure p; let π_y := affineSimCodingMap β ty
  let ν_y := bernoulliSelfSimilarMeasure β ty p
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have _ : IsProbabilityMeasure ν_y :=
    Measure.isProbabilityMeasure_map_iff hπy.aemeasurable |>.mpr inferInstance
  have hf_meas : ∀ n : ℕ, Measurable (diagSliceMakerFun α β tx ty η n) :=
    diagSliceMakerFun_measurable hα0 hα1 hβ0 hβ1 η
  obtain ⟨N, _, hmain⟩ := condDistrib_makerFun_nonneg_and_tail hα0 hα1 hβ0 hβ1 hp0 hp1
    hS'_meas hS'_compl hSinj hB_meas
  have hnn_set : MeasurableSet {ω : ℕ → ι | ∀ n : ℕ, 0 ≤ diagSliceMakerFun α β tx ty η n ω} := by
    rw [show {ω : ℕ → ι | ∀ n : ℕ, 0 ≤ diagSliceMakerFun α β tx ty η n ω} =
      ⋂ n : ℕ, diagSliceMakerFun α β tx ty η n ⁻¹' Set.Ici 0 by ext ω; simp]
    exact MeasurableSet.iInter fun n ↦ (hf_meas n) measurableSet_Ici
  have hnn_m : ∀ᵐ ω ∂m, ∀ n : ℕ, 0 ≤ diagSliceMakerFun α β tx ty η n ω :=
    ae_bernoulli_of_ae_condDistrib (ty := ty) hβ0 hβ1 hp0 hp1 hnn_set (hmain.mono fun _ hy ↦ hy.1)
  have hlim_set : MeasurableSet {ω : ℕ → ι |
      Tendsto (fun n : ℕ ↦ diagSliceMakerFun α β tx ty η n ω) atTop (𝓝 0)} := by
    have heq : {ω : ℕ → ι | Tendsto (fun n : ℕ ↦ diagSliceMakerFun α β tx ty η n ω) atTop (𝓝 0)} =
        ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n : ℕ, ⋂ (_ : M ≤ n),
          {ω : ℕ → ι | |diagSliceMakerFun α β tx ty η n ω| < 1 / ((k : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
        Real.dist_eq, sub_zero]
      exact ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨M, hM⟩ := h k; exact ⟨M, fun n hn ↦ (hM n hn).trans hk⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (continuous_abs.measurable.comp (hf_meas n)) measurableSet_Iio
  have hlim_m : ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ diagSliceMakerFun α β tx ty η n ω) atTop (𝓝 0) :=
    ae_bernoulli_of_ae_condDistrib (ty := ty) hβ0 hβ1 hp0 hp1 hlim_set
      (hmain.mono fun _ hy ↦ hy.2.2)
  have htail_m : ∀ k : ℕ, m {ω : ℕ → ι |
      ∃ n : ℕ, (k : ℝ) < diagSliceMakerFun α β tx ty η n ω} ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * (1 : ℝ) * Real.exp (-(1 : ℝ) * (k : ℝ)))
        := by
    intro k
    let Ak : Set (ℕ → ι) := {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < diagSliceMakerFun α β tx ty η n ω}
    have hAk : MeasurableSet Ak := by
      rw [show Ak = ⋃ n : ℕ,
        diagSliceMakerFun α β tx ty η n ⁻¹' Set.Ioi (k : ℝ) by ext ω; simp [Ak]]
      exact MeasurableSet.iUnion fun n ↦ (hf_meas n) measurableSet_Ioi
    rw [← show ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ))) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * (1 : ℝ) * Real.exp (-(1 : ℝ) * (k : ℝ)))
        by simp only [mul_one, neg_mul, one_mul]]
    calc m Ak
        = (m.map (fun ω ↦ (π_y ω, id ω))) (Set.univ ×ˢ Ak) := by
          rw [Measure.map_apply (hπy.prodMk measurable_id) (MeasurableSet.univ.prod hAk)]
          congr 1; ext ω; simp
      _ = (ν_y ⊗ₘ η) (Set.univ ×ˢ Ak) := by rw [compProd_bernoulliSym_condDistrib hβ0 hβ1 hp0 hp1]
      _ = ∫⁻ y, η y Ak ∂ν_y := by
          rw [Measure.compProd_apply_prod MeasurableSet.univ hAk, setLIntegral_univ]
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ))) ∂ν_y :=
          lintegral_mono_ae (hmain.mono fun y hy ↦ hy.2.1 k)
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (N : ℝ) * Real.exp (-(k : ℝ))) := by
          rw [lintegral_const, measure_univ, mul_one]
  let M : (ℕ → ι) → ℝ :=
    fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (diagSliceMakerFun α β tx ty η n ω)).toReal
  have hM_int : Integrable M m :=
    MeasureTheory.integrable_iSup_of_exp_tail_le hf_meas (by positivity) zero_lt_one htail_m
  have hM_fin : ∀ᵐ ω ∂m, (⨆ n : ℕ, ENNReal.ofReal (diagSliceMakerFun α β tx ty η n ω)) < ⊤ :=
    MeasureTheory.ae_iSup_ofReal_lt_top_of_exp_tail_le hf_meas (by positivity) zero_lt_one htail_m
  have hdom : ∀ n : ℕ, ∀ᵐ ω ∂m, |diagSliceMakerFun α β tx ty η n ω| ≤ M ω := fun n ↦ by
    filter_upwards [hnn_m, hM_fin] with ω hω_nn hω_fin
    rw [abs_of_nonneg (hω_nn n), ← ENNReal.toReal_ofReal (hω_nn n)]
    exact ENNReal.toReal_mono hω_fin.ne
      (le_iSup (fun j ↦ ENNReal.ofReal (diagSliceMakerFun α β tx ty η j ω)) n)
  have hmaker := MeasureTheory.ae_tendsto_makerAverage_integral_of_ergodic
    (fInf := fun _ : ℕ → ι ↦ (0 : ℝ)) (ergodic_seqShift_bernoulliSymMeasure hp0 hp1)
    hf_meas measurable_const hM_int hdom hlim_m
  simpa only [integral_zero] using hmaker

private lemma ae_forall_pos_closedBall_orbit {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0 hp1
    let η := ProbabilityTheory.condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p)
    let κ_x := η.map (affineSimCodingMap α tx)
    ∀ᵐ ω ∂(bernoulliSymMeasure p),
      (∀ k n : ℕ, 0 < κ_x (affineSimCodingMap β ty (seqShift^[k] ω))
        (Metric.closedBall (affineSimCodingMap α tx (seqShift^[k] ω))
          (diagSliceRad α tx (seqShift^[k] ω) n))) ∧
      (∀ k : ℕ, 0 < (η (affineSimCodingMap β ty (seqShift^[k] ω))).real
        {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0}) := by
  intro _ η κ_x
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  let m := bernoulliSymMeasure p; let π_x := affineSimCodingMap α tx; let π_y :=
    affineSimCodingMap β ty
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hκ_app : ∀ y, κ_x y = (η y).map π_x := fun y ↦ ProbabilityTheory.Kernel.map_apply η hπx y
  have hfib_ae := ae_fib_condDistrib_eq_self β ty p hβ0 hβ1 hp0 hp1
  have hball_q : ∀ᵐ ω ∂m, ∀ q : ℕ, 0 < κ_x (π_y ω)
      (Metric.closedBall (π_x ω) (1 / ((q : ℝ) + 1))) := by
    have hset : MeasurableSet {ω : ℕ → ι | ∀ q : ℕ,
        0 < κ_x (π_y ω) (Metric.closedBall (π_x ω) (1 / ((q : ℝ) + 1)))} := by
      rw [show {ω : ℕ → ι | ∀ q : ℕ,
          0 < κ_x (π_y ω) (Metric.closedBall (π_x ω) (1 / ((q : ℝ) + 1)))} =
          ⋂ q : ℕ, (fun ω ↦ κ_x (π_y ω) (Metric.closedBall (π_x ω) (1 / ((q : ℝ) + 1)))) ⁻¹'
            Set.Ioi 0 by ext ω; simp]
      exact MeasurableSet.iInter fun q ↦ ((measurable_kernel_closedBall (κ := κ_x)).comp
        (hπy.prodMk (hπx.prodMk measurable_const))) measurableSet_Ioi
    refine ae_bernoulli_of_ae_condDistrib (ty := ty) hβ0 hβ1 hp0 hp1 hset ?_
    filter_upwards [hfib_ae] with y hy_fib
    have h1 := MeasureTheory.ae_forall_pos_measure_closedBall_pos (κ_x y)
    rw [hκ_app y] at h1
    have h2 : ∀ᵐ ω ∂(η y), ∀ ρ : ℝ, 0 < ρ → 0 < (κ_x y) (Metric.closedBall (π_x ω) ρ) := by
      simpa [← hκ_app y] using ae_of_ae_map hπx.aemeasurable h1
    have h3 : ∀ᵐ ω ∂(η y), π_y ω = y := ae_iff.mpr (by
      convert hy_fib using 2; ext a; simp [π_y])
    filter_upwards [h2, h3] with ω hω_ball hωy q
    rw [hωy]; exact hω_ball (1 / ((q : ℝ) + 1)) (by positivity)
  have hcyl_pos : ∀ᵐ ω ∂m, 0 < (η (π_y ω)).real {ω' : ℕ → ι | ω' 0 = ω 0} := by
    refine ae_bernoulli_of_ae_condDistrib (ty := ty) hβ0 hβ1 hp0 hp1
      ((measurable_condDistrib_cyl0 hβ0 hβ1 η) measurableSet_Ioi) ?_
    filter_upwards [hfib_ae] with y hy_fib
    have hy_cyl : ∀ᵐ ω ∂(η y), 0 < (η y).real {ω' : ℕ → ι | ω' 0 = ω 0} := by
      let Z : Finset ι := Finset.univ.filter fun i ↦ (η y) {ω' : ℕ → ι | ω' 0 = i} = 0
      have hsub : {ω : ℕ → ι | (η y) {ω' : ℕ → ι | ω' 0 = ω 0} = 0} ⊆
          ⋃ i ∈ Z, {ω' : ℕ → ι | ω' 0 = i} := fun ω hω ↦
        Set.mem_iUnion₂.mpr ⟨ω 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩
      have hZ_null : (η y) {ω : ℕ → ι | (η y) {ω' : ℕ → ι | ω' 0 = ω 0} = 0} = 0 :=
        measure_mono_null hsub <| le_antisymm ((measure_biUnion_finset_le Z _).trans_eq
          (Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2)) zero_le
      have hae_pos : ∀ᵐ ω ∂(η y), 0 < (η y) {ω' : ℕ → ι | ω' 0 = ω 0} := by
        rw [ae_iff]; convert hZ_null using 2; ext ω; simp [pos_iff_ne_zero]
      exact hae_pos.mono fun ω hω ↦ ENNReal.toReal_pos hω.ne' (measure_ne_top (η y) _)
    have h3 : ∀ᵐ ω ∂(η y), π_y ω = y := ae_iff.mpr (by
      convert hy_fib using 2; ext a; simp [π_y])
    filter_upwards [hy_cyl, h3] with ω hω_pos hωy
    simpa only [Set.mem_preimage, Set.mem_Ioi, show affineSimCodingMap β ty ω = y from hωy]
      using hω_pos
  have hErg : Ergodic (seqShift : (ℕ → ι) → ℕ → ι) m :=
    ergodic_seqShift_bernoulliSymMeasure hp0 hp1
  have hball_orb : ∀ᵐ ω ∂m, ∀ k q : ℕ, 0 < κ_x (π_y (seqShift^[k] ω))
      (Metric.closedBall (π_x (seqShift^[k] ω)) (1 / ((q : ℝ) + 1))) :=
    ae_all_iff.mpr fun k ↦ (hErg.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae hball_q
  have hcyl_orb : ∀ᵐ ω ∂m, ∀ k : ℕ,
      0 < (η (π_y (seqShift^[k] ω))).real {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0} :=
    ae_all_iff.mpr fun k ↦ (hErg.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae hcyl_pos
  filter_upwards [hball_orb, hcyl_orb] with ω hω_ball hω_cyl
  refine ⟨fun k n ↦ ?_, hω_cyl⟩
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (diagSliceRad_pos (tx := tx) hα0 (seqShift^[k] ω) n)
  exact (hω_ball k q).trans_le (measure_mono (Metric.closedBall_subset_closedBall hq.le))

private lemma diagSlice_telescoping {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {α β tx ty : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (η : ProbabilityTheory.Kernel ℝ (ℕ → ι)) [ProbabilityTheory.IsMarkovKernel η]
    {ω : ℕ → ι}
    (hpos_ball : ∀ k n : ℕ, 0 < (η.map (affineSimCodingMap α tx))
      (affineSimCodingMap β ty (seqShift^[k] ω))
      (Metric.closedBall (affineSimCodingMap α tx (seqShift^[k] ω))
        (diagSliceRad α tx (seqShift^[k] ω) n)))
    (hpos_cyl : ∀ k : ℕ, 0 < (η (affineSimCodingMap β ty (seqShift^[k] ω))).real
      {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0})
    (n : ℕ) :
    let π_x := affineSimCodingMap α tx;
    let π_y := affineSimCodingMap β ty;
    let κ_x := η.map π_x;
    -Real.log ((κ_x (π_y ω)).real (Metric.closedBall (π_x ω) (diagSliceRad α tx ω n))) =
      (∑ k ∈ Finset.range n, -Real.log ((η (π_y (seqShift^[k] ω))).real
        {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0})) -
        ∑ k ∈ Finset.range n, diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω) := by
  intro π_x π_y κ_x
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  let b : ℕ → ℕ → ℝ := fun k j ↦
    (κ_x (π_y (seqShift^[k] ω))).real
      (Metric.closedBall (π_x (seqShift^[k] ω)) (diagSliceRad α tx (seqShift^[k] ω) j))
  have hb_pos : ∀ k j : ℕ, 0 < b k j := fun k j ↦
    ENNReal.toReal_pos (hpos_ball k j).ne' (measure_ne_top _ _)
  have hb_zero : ∀ k : ℕ, b k 0 = 1 := fun k ↦ by
    dsimp only [b]
    rw [ProbabilityTheory.Kernel.map_apply η hπx, Measure.real,
      closedBall_diagSliceRad_zero_eq_one hα0 hα1 (η (π_y (seqShift^[k] ω))) (seqShift^[k] ω),
      ENNReal.toReal_one]
  let g_cond : ℕ → ℝ := fun k ↦
    -Real.log ((η (π_y (seqShift^[k] ω))).real {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0})
  have hstep : ∀ k ∈ Finset.range n,
      -Real.log (b k (n - k)) - (-Real.log (b (k + 1) (n - (k + 1)))) =
        g_cond k - diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hnk : n - k = (n - 1 - k) + 1 := by omega
    have hnk1 : n - (k + 1) = n - 1 - k := by omega
    have hp_pos := hpos_cyl k
    have hmaker : diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω) =
        -Real.log (((η (π_y (seqShift^[k] ω))).real
          {ω' : ℕ → ι | ω' 0 = (seqShift^[k] ω) 0} * b (k + 1) (n - 1 - k)) /
          b k ((n - 1 - k) + 1)) := by
      dsimp only [diagSliceMakerFun, b]
      rw [← Function.iterate_succ_apply' seqShift k ω, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hp_pos.le, Measure.real]; rfl
    rw [hnk, hnk1, hmaker, Real.log_div (mul_pos hp_pos (hb_pos _ _)).ne' (hb_pos _ _).ne',
      Real.log_mul hp_pos.ne' (hb_pos _ _).ne']
    dsimp only [g_cond]; ring
  have htel : ∑ k ∈ Finset.range n,
      (-Real.log (b k (n - k)) - (-Real.log (b (k + 1) (n - (k + 1))))) = -Real.log (b 0 n) := by
    have hs := Finset.sum_range_sub' (fun k ↦ -Real.log (b k (n - k))) n
    simpa only [Nat.sub_zero, Nat.sub_self, hb_zero, Real.log_one, neg_zero, sub_zero] using hs
  calc -Real.log ((κ_x (π_y ω)).real (Metric.closedBall (π_x ω) (diagSliceRad α tx ω n)))
      = -Real.log (b 0 n) := rfl
    _ = ∑ k ∈ Finset.range n,
          (-Real.log (b k (n - k)) - (-Real.log (b (k + 1) (n - (k + 1))))) := htel.symm
    _ = ∑ k ∈ Finset.range n,
          (g_cond k - diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω)) :=
        Finset.sum_congr rfl hstep
    _ = (∑ k ∈ Finset.range n, g_cond k) -
          ∑ k ∈ Finset.range n, diagSliceMakerFun α β tx ty η (n - 1 - k) (seqShift^[k] ω) := by
        rw [Finset.sum_sub_distrib]

private lemma ae_pointwiseDim_condDistrib_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {α β tx ty p : ι → ℝ}
    (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S) :
    let hp0_le := fun i ↦ (hp0 i).le
    let _ := isFiniteMeasure_bernoulliSymMeasure hp0_le hp1
    let η := ProbabilityTheory.condDistrib id (affineSimCodingMap β ty) (bernoulliSymMeasure p)
    let κ_x := η.map (affineSimCodingMap α tx)
    let d_slice :=
      ((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
        (-∑ i, p i * Real.log |α i|)
    ∀ᵐ ω ∂(bernoulliSymMeasure p),
      MeasureTheory.lowerPointwiseDim (κ_x (affineSimCodingMap β ty ω))
          (affineSimCodingMap α tx ω) = ENNReal.ofReal d_slice ∧
        MeasureTheory.upperPointwiseDim (κ_x (affineSimCodingMap β ty ω))
          (affineSimCodingMap α tx ω) = ENNReal.ofReal d_slice := by
  intro hp0_le _ η κ_x d_slice
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_le hp1
  let m := bernoulliSymMeasure p; let π_x := affineSimCodingMap α tx; let π_y :=
    affineSimCodingMap β ty
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have hErg : Ergodic (seqShift : (ℕ → ι) → ℕ → ι) m :=
    ergodic_seqShift_bernoulliSymMeasure hp0_le hp1
  obtain ⟨S', hS'_meas, hS'_compl, hSinj, hB_meas⟩ :=
    exists_ksigma_fullMeasure_injOn hα0 hα1 hβ0 hβ1 hp0_le hp1 hinj
  have hmaker := makerAverage_diagSliceMakerFun_tendsto_zero hα0 hα1 hβ0 hβ1 hp0_le hp1
    hS'_meas hS'_compl hSinj hB_meas
  have horbit := ae_forall_pos_closedBall_orbit (tx := tx) (ty := ty) hα0 hα1 hβ0 hβ1 hp0_le hp1
  let g_cond : (ℕ → ι) → ℝ := fun ω ↦ -Real.log ((η (π_y ω)).real {ω' : ℕ → ι | ω' 0 = ω 0})
  have hinfo_ae := condInfoFun_eq_neg_log_condDistrib_ae hp0_le hp1 hπy
  have hg_cond_int : Integrable g_cond m :=
    (integrable_condInfoFun_comap hp0_le hp1 hπy).congr
      (Filter.EventuallyEq.trans hinfo_ae (EventuallyEq.of_eq rfl))
  have hg_cond_integral : ∫ ω, g_cond ω ∂m =
      (-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p π_y := by
    rw [← integral_congr_ae hinfo_ae, bernoulliProjectionEntropy_def]; ring
  have hbirk_cond : ∀ᵐ ω ∂m, Tendsto (fun n ↦ birkhoffAverage ℝ seqShift g_cond n ω) atTop
      (𝓝 ((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p π_y)) := by
    simpa only [hg_cond_integral] using hErg.ae_tendsto_birkhoffAverage_integral hg_cond_int
  let g_lyap : (ℕ → ι) → ℝ := fun ω ↦ -Real.log |α (ω 0)|
  have hg_lyap_meas : Measurable g_lyap :=
    (Measurable.of_discrete (f := fun i : ι ↦ -Real.log |α i|)).comp (measurable_pi_apply 0)
  have hg_lyap_int : Integrable g_lyap m :=
    Integrable.of_bound hg_lyap_meas.aestronglyMeasurable
      (∑ i : ι, |g_lyap (fun _ ↦ i)|) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g_lyap (fun _ ↦ i)))
          (Finset.mem_univ (ω 0)))
  have hg_lyap_integral : ∫ ω, g_lyap ω ∂m = -∑ i, p i * Real.log |α i| := by
    have _ := isProbabilityMeasure_discreteWeights_exact hp0_le hp1
    have hmap0 : m.map (fun ω : ℕ → ι ↦ ω 0) =
        ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i := by
      rw [show m = bernoulliSymMeasure p from rfl, bernoulliSymMeasure_def,
        Measure.infinitePi_map_eval]
    have hproj_meas : Measurable (fun ω : ℕ → ι ↦ ω 0) := measurable_pi_apply 0
    have hcomp : ∫ ω, g_lyap ω ∂m = ∫ i, -Real.log |α i| ∂(m.map (fun ω : ℕ → ι ↦ ω 0)) :=
      (integral_map hproj_meas.aemeasurable
        (Measurable.of_discrete (f := fun i : ι ↦ -Real.log |α i|)).aestronglyMeasurable).symm
    rw [hcomp, hmap0, integral_finsetSum_measure fun i _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0_le _), smul_eq_mul,
      integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable, mul_neg,
      Finset.sum_neg_distrib]
  have hbirk_lyap : ∀ᵐ ω ∂m, Tendsto (fun n ↦ birkhoffAverage ℝ seqShift g_lyap n ω) atTop
      (𝓝 (-∑ i, p i * Real.log |α i|)) := by
    simpa only [hg_lyap_integral] using hErg.ae_tendsto_birkhoffAverage_integral hg_lyap_int
  have hχ_pos : 0 < -∑ i, p i * Real.log |α i| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by
      have hlog : Real.log |α i| < 0 := Real.log_neg (hα0 i) (hα1 i); nlinarith [hp0 i])
      Finset.univ_nonempty
  let D_x : ℝ := Metric.diam (Set.range π_x) + 1
  have hD_pos : 0 < D_x := by linarith [Metric.diam_nonneg (s := Set.range π_x)]
  filter_upwards [hmaker, horbit, hbirk_cond, hbirk_lyap]
    with ω hω_maker ⟨hω_ball, hω_cyl⟩ hω_cond hω_lyap
  have hrad_props := diagSliceRad_ratio_bound (tx := tx) hα0 hα1 ω
  have hnum_lim : Tendsto (fun n : ℕ ↦
      (-Real.log ((κ_x (π_y ω)).real (Metric.closedBall (π_x ω) (diagSliceRad α tx ω n)))) /
        (n : ℝ)) atTop
      (𝓝 ((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p π_y)) := by
    have hdiff := hω_cond.sub hω_maker; rw [sub_zero] at hdiff
    refine hdiff.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
    dsimp only [κ_x, π_x, π_y]
    rw [diagSlice_telescoping hα0 hα1 η hω_ball hω_cyl n, birkhoffAverage, birkhoffSum,
      smul_eq_mul, one_div]; dsimp only [g_cond]; ring
  have hden_lim : Tendsto (fun n : ℕ ↦ (-Real.log (diagSliceRad α tx ω n)) / (n : ℝ)) atTop
      (𝓝 (-∑ i, p i * Real.log |α i|)) := by
    have hadd := ((tendsto_const_nhds (x := -Real.log D_x)).div_atTop
      tendsto_natCast_atTop_atTop).add hω_lyap
    rw [zero_add] at hadd
    refine hadd.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
    have hrad_eq : diagSliceRad α tx ω n =
        D_x * ∏ k ∈ Finset.range n, |α ((seqShift^[k] ω) 0)| := by
      rw [diagSliceRad, wordProd_seqRestrict_exact, Finset.abs_prod]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp
    dsimp only
    rw [hrad_eq, Real.log_mul hD_pos.ne' (Finset.prod_pos fun k _ ↦ hα0 _).ne',
      Real.log_prod (fun k _ ↦ (hα0 _).ne'), birkhoffAverage, birkhoffSum, smul_eq_mul]
    dsimp only [g_lyap]; simp only [Finset.sum_neg_distrib]; ring
  have hratio_lim : Tendsto (fun n : ℕ ↦
      closedBallDimRatio (κ_x (π_y ω)) (π_x ω) (diagSliceRad α tx ω n))
      atTop (𝓝 (ENNReal.ofReal d_slice)) := by
    refine ((ENNReal.continuous_ofReal.tendsto d_slice).comp
      (hnum_lim.div hden_lim hχ_pos.ne')).congr' ?_
    filter_upwards [eventually_gt_atTop 0, hrad_props.2.2.eventually (gt_mem_nhds zero_lt_one)]
      with n hn_pos _
    have hball0 : 0 < ((η.map (affineSimCodingMap α tx)) (affineSimCodingMap β ty ω))
        (Metric.closedBall (affineSimCodingMap α tx ω) (diagSliceRad α tx ω n)) := by
      simpa only [Function.iterate_zero, id_eq] using hω_ball 0 n
    dsimp only [κ_x, π_x, π_y]
    rw [closedBallDimRatio_of_ne_zero_of_ne_top hball0.ne' (measure_ne_top _ _)]
    dsimp only [Function.comp_def, Pi.div_apply]
    refine congrArg ENNReal.ofReal ?_
    field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']
  rw [MeasureTheory.lowerPointwiseDim_eq_liminf_closedBall_of_ratio_bound (κ_x (π_y ω)) (π_x ω)
      hrad_props.1 (diagSliceRad_pos hα0 ω) hrad_props.2.2 hrad_props.2.1,
    MeasureTheory.upperPointwiseDim_eq_limsup_closedBall_of_ratio_bound (κ_x (π_y ω)) (π_x ω)
      hrad_props.1 (diagSliceRad_pos hα0 ω) hrad_props.2.2 hrad_props.2.1,
    hratio_lim.liminf_eq, hratio_lim.limsup_eq]
  exact ⟨rfl, rfl⟩

/-- **Feng--Hu conditional slice exact Hausdorff dimension formula**: for any contracting diagonal
planar affine IFS with positive weights `p` (`∑ i, p i = 1`) and `bernoulliSymMeasure p`-a.e.
coding injectivity `hinj`, for `bernoulliSelfSimilarMeasure β ty p`-almost every `y : ℝ`, the
conditional slice measure `ProbabilityTheory.condDistrib (fun z ↦ z 0) (fun z ↦ z 1)
(bernoulliDiagSelfAffineMeasure α β tx ty p) y` is exact dimensional of Hausdorff dimension
`((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
(-∑ i, p i * Real.log |α i|)`. -/
theorem ae_isExactDimensional_condDistrib_bernoulliDiagSelfAffineMeasure
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α β tx ty p : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S) :
    let d_slice :=
      ((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
        (-∑ i, p i * Real.log |α i|)
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      let μ_y := ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) y
      MeasureTheory.IsExactDimensional μ_y ∧
        MeasureTheory.upperMeasureHausdorffDim μ_y = ENNReal.ofReal d_slice ∧
        MeasureTheory.lowerMeasureHausdorffDim μ_y = ENNReal.ofReal d_slice := by
  intro d_slice
  have hp0_le : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_le hp1
  let m := bernoulliSymMeasure p; let π_x := affineSimCodingMap α tx
  let π_y := affineSimCodingMap β ty; let ν_y := bernoulliSelfSimilarMeasure β ty p
  let η := ProbabilityTheory.condDistrib id π_y m; let κ_x := η.map π_x
  have hπx : Measurable π_x := measurable_affineSimCodingMap_abs hα0 hα1
  have hπy : Measurable π_y := measurable_affineSimCodingMap_abs hβ0 hβ1
  have _ : IsProbabilityMeasure ν_y :=
    Measure.isProbabilityMeasure_map_iff hπy.aemeasurable |>.mpr inferInstance
  have hae_m := ae_pointwiseDim_condDistrib_eq hα0 hα1 hβ0 hβ1 hp0 hp1 hinj
  let G_dim : Set (ℝ × ℝ) := {q : ℝ × ℝ |
    MeasureTheory.lowerPointwiseDim (κ_x q.1) q.2 = ENNReal.ofReal d_slice ∧
      MeasureTheory.upperPointwiseDim (κ_x q.1) q.2 = ENNReal.ofReal d_slice}
  have hG_meas : MeasurableSet G_dim :=
    (measurableSet_eq_fun (measurable_lowerPointwiseDim_kernel (κ := κ_x)) measurable_const).inter
      (measurableSet_eq_fun (measurable_upperPointwiseDim_kernel (κ := κ_x)) measurable_const)
  have hcomp_eq : ν_y ⊗ₘ κ_x = m.map (fun ω ↦ (π_y ω, π_x ω)) := by
    dsimp only [κ_x]
    rw [Measure.compProd_map hπx, compProd_bernoulliSym_condDistrib hβ0 hβ1 hp0_le hp1,
      Measure.map_map (measurable_id.prodMap hπx) (hπy.prodMk measurable_id)]; rfl
  have hcomp_ae : ∀ᵐ q ∂(ν_y ⊗ₘ κ_x), q ∈ G_dim := by
    change (ν_y ⊗ₘ κ_x) G_dimᶜ = 0
    rw [hcomp_eq, Measure.map_apply (hπy.prodMk hπx) hG_meas.compl]; exact ae_iff.mp hae_m
  have hae_slice : ∀ᵐ y ∂ν_y, ∀ᵐ x ∂(κ_x y),
      MeasureTheory.lowerPointwiseDim (κ_x y) x = ENNReal.ofReal d_slice ∧
        MeasureTheory.upperPointwiseDim (κ_x y) x = ENNReal.ofReal d_slice :=
    Measure.ae_ae_of_ae_compProd hcomp_ae
  have hcd_eq := condDistrib_diagSelfAffine_eq_map_condDistrib_ae (tx := tx) (ty := ty)
    hα0 hα1 hβ0 hβ1 hp0_le hp1
  filter_upwards [hae_slice, hcd_eq] with y hy_dim hy_eq
  have _ : IsProbabilityMeasure (κ_x y) :=
    (ProbabilityTheory.Kernel.IsMarkovKernel.map η hπx).isProbabilityMeasure y
  have htend : ∀ᵐ x ∂(κ_x y), Filter.Tendsto (fun r ↦ MeasureTheory.pointwiseDimRatio (κ_x y) x r)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal d_slice)) :=
    hy_dim.mono fun x ⟨hlo, hup⟩ ↦ tendsto_of_le_liminf_of_limsup_le
      (by rw [← MeasureTheory.lowerPointwiseDim_def, hlo])
      (by rw [← MeasureTheory.upperPointwiseDim_def, hup])
  have hexact := MeasureTheory.isExactDimensional_of_ae_tendsto_pointwiseDimRatio
    (IsProbabilityMeasure.ne_zero (κ_x y)) htend
  rw [hy_eq, ← ProbabilityTheory.Kernel.map_apply η hπx y]; exact hexact

/-- Exact Hausdorff dimension formulation of
`Dynamics.ae_isExactDimensional_condDistrib_bernoulliDiagSelfAffineMeasure`. -/
theorem hasMeasureHausdorffDim_condDistrib_bernoulliDiagSelfAffineMeasure_ae
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {α β tx ty p : ι → ℝ} (hα0 : ∀ i, 0 < |α i|) (hα1 : ∀ i, |α i| < 1)
    (hβ0 : ∀ i, 0 < |β i|) (hβ1 : ∀ i, |β i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hinj : ∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S) :
    ∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
      MeasureTheory.HasMeasureHausdorffDim
        (ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bernoulliDiagSelfAffineMeasure α β tx ty p) y)
        (ENNReal.ofReal
          (((-∑ i, p i * Real.log (p i)) - bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
            (-∑ i, p i * Real.log |α i|))) :=
  (ae_isExactDimensional_condDistrib_bernoulliDiagSelfAffineMeasure
    hα0 hα1 hβ0 hβ1 hp0 hp1 hinj).mono fun _ ⟨_, hup, hlo⟩ ↦
      MeasureTheory.hasMeasureHausdorffDim_iff.mpr ⟨hlo, hup⟩

end MakerErgodicAndBirkhoff

section NonVacuityWitness

private lemma affineSimCodingMap_oneThird_mem_Icc_witness (ω : ℕ → Fin 2) :
    0 ≤ affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ∧
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ≤ 3 / 2 := by
  have hsum := summable_affineSimCoding_term_abs (r := fun _ : Fin 2 ↦ (1 / 3 : ℝ))
    (t := fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ω
  rw [affineSimCodingMap_def]
  refine ⟨tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ by norm_num), ?_⟩
  have hle (n : ℕ) : ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by
    rw [Finset.prod_const, Finset.card_range]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast Nat.le_of_lt_succ (ω n).isLt)
  calc ∑' n : ℕ, ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ)
      ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ n :=
        hsum.tsum_le_tsum hle (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    _ = 3 / 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma injective_affineSimCodingMap_oneThird_witness :
    Function.Injective
      (affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) := by
  let f := affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
  have heq (ω : ℕ → Fin 2) : f ω = (1 / 3 : ℝ) * f (seqShift ω) + ((ω 0 : ℕ) : ℝ) := by
    simpa [f, seqPrepend_zero_seqShift, affineSimIFS_apply] using
      affineSimCodingMap_seqPrepend_abs (r := fun _ : Fin 2 ↦ (1 / 3 : ℝ))
        (t := fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
        (ω 0) (seqShift ω)
  have hshift_eq : ∀ ω₁ ω₂ : ℕ → Fin 2, f ω₁ = f ω₂ →
      ω₁ 0 = ω₂ 0 ∧ f (seqShift ω₁) = f (seqShift ω₂) := fun ω₁ ω₂ _ ↦ by
    have h01 := affineSimCodingMap_oneThird_mem_Icc_witness (seqShift ω₁)
    have h02 := affineSimCodingMap_oneThird_mem_Icc_witness (seqShift ω₂)
    have e1 := heq ω₁; have e2 := heq ω₂
    have hfirst : ω₁ 0 = ω₂ 0 := by
      rcases (by omega : ω₁ 0 = 0 ∨ ω₁ 0 = 1) with h1 | h1 <;>
        rcases (by omega : ω₂ 0 = 0 ∨ ω₂ 0 = 1) with h2 | h2 <;>
        simp [h1, h2] at e1 e2 ⊢ <;> linarith
    refine ⟨hfirst, ?_⟩; rw [hfirst] at e1; linarith
  intro ω₁ ω₂ hπ; funext n
  induction n generalizing ω₁ ω₂ with
  | zero => exact (hshift_eq ω₁ ω₂ hπ).1
  | succ n ih => exact ih (hshift_eq ω₁ ω₂ hπ).2

/-- Concrete non-vacuity separation witness on `Fin 2`: uniform weights `1 / 2`, middle-thirds
contraction `1 / 3` with translations `0, 1` in the `x`-coordinate, and degenerate translations `0`
in the `y`-coordinate yield zero projection entropy and strictly positive slice Hausdorff
dimension `Real.log 2 / Real.log 3`. -/
theorem exists_nontrivial_diagonalSliceExactDim_pos :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : Nontrivial ι)
      (_ : MeasurableSpace ι) (_ : DiscreteMeasurableSpace ι)
      (α β tx ty p : ι → ℝ),
      (∀ i, 0 < |α i|) ∧ (∀ i, |α i| < 1) ∧
      (∀ i, 0 < |β i|) ∧ (∀ i, |β i| < 1) ∧
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∃ S : Set (ℕ → ι), bernoulliSymMeasure p Sᶜ = 0 ∧
        Set.InjOn (diagAffineCodingMap α β tx ty) S) ∧
      bernoulliProjectionEntropy p (affineSimCodingMap β ty) = 0 ∧
      0 < ((-∑ i, p i * Real.log (p i)) -
          bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
          (-∑ i, p i * Real.log |α i|) ∧
      ((-∑ i, p i * Real.log (p i)) -
          bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
          (-∑ i, p i * Real.log |α i|) = Real.log 2 / Real.log 3 ∧
      (∀ᵐ y ∂(bernoulliSelfSimilarMeasure β ty p),
        MeasureTheory.HasMeasureHausdorffDim
          (ProbabilityTheory.condDistrib (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
            (bernoulliDiagSelfAffineMeasure α β tx ty p) y)
          (ENNReal.ofReal (Real.log 2 / Real.log 3))) := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 3; let β : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let tx : Fin 2 → ℝ := fun i ↦ (i : ℝ); let ty : Fin 2 → ℝ := fun _ ↦ 0
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα0 : ∀ i, 0 < |α i| := fun _ ↦ by norm_num [α]
  have hα1 : ∀ i, |α i| < 1 := fun _ ↦ by norm_num [α]
  have hβ0 : ∀ i, 0 < |β i| := fun _ ↦ by norm_num [β]
  have hβ1 : ∀ i, |β i| < 1 := fun _ ↦ by norm_num [β]
  have hp0 : ∀ i, 0 < p i := fun _ ↦ by norm_num [p]
  have hp1 : ∑ i, p i = 1 := by norm_num [p]
  have hinj : ∃ S : Set (ℕ → Fin 2), bernoulliSymMeasure p Sᶜ = 0 ∧
      Set.InjOn (diagAffineCodingMap α β tx ty) S := ⟨Set.univ, by simp, fun ω₁ _ ω₂ _ h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [diagAffineCodingMap_zero] at h0
    exact injective_affineSimCodingMap_oneThird_witness h0⟩
  have hproj0 : bernoulliProjectionEntropy p (affineSimCodingMap β ty) = 0 := by
    rw [show affineSimCodingMap β ty = fun _ : ℕ → Fin 2 ↦ (0 : ℝ) by
      ext ω; simp [affineSimCodingMap_def, ty]]
    exact bernoulliProjectionEntropy_const (fun i ↦ (hp0 i).le) hp1 0
  have hd_eq : ((-∑ i, p i * Real.log (p i)) -
      bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
      (-∑ i, p i * Real.log |α i|) = Real.log 2 / Real.log 3 := by
    rw [hproj0, sub_zero]; simp only [p, α, Fin.sum_univ_two]
    rw [show |(1 / 3 : ℝ)| = (3 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]; ring_nf
  have hd_pos : 0 < ((-∑ i, p i * Real.log (p i)) -
      bernoulliProjectionEntropy p (affineSimCodingMap β ty)) /
      (-∑ i, p i * Real.log |α i|) := by
    rw [hd_eq]; exact div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  have hae := hasMeasureHausdorffDim_condDistrib_bernoulliDiagSelfAffineMeasure_ae
    hα0 hα1 hβ0 hβ1 hp0 hp1 hinj
  rw [hd_eq] at hae
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    α, β, tx, ty, p, hα0, hα1, hβ0, hβ1, hp0, hp1, hinj, hproj0, hd_pos, hd_eq, hae⟩

end NonVacuityWitness

end Dynamics

