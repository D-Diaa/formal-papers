module

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.CATZeroBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import PaperLib.Geometry.Metric.CATKappa.FrechetBarycenter
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Barycentric Simplicial Realization and Geodesic Ray Capture in $\mathrm{CAT}(0)$ Spaces

This module develops two foundational tools for maps into and rays within $\mathrm{CAT}(0)$ metric
spaces, proved under the standard Lean axioms:

1. **Symmetric barycentric realization into complete $\mathrm{CAT}(0)$ spaces**:
   Given an abstract simplicial complex $K$ on $\iota$ and a vertex assignment $v : \iota \to X$
   into a complete $\mathrm{CAT}(0)$ metric space $X$, each barycentric point $x \in |K|$ is
   mapped to the unique quadratic Fréchet barycenter (`Metric.catZeroFrechetBarycenter`) of the
   finitely supported probability measure $\mu_x = \sum_i x_i\, \delta_{v(i)}$
   (`PaperLib.Metric.catZeroBarycentricMap`). Continuity on each standard simplex is proved via an
   explicit transport coupling and $1$-Wasserstein contraction, without properness, separability, or
   ambient measurable-space hypotheses. We establish vertex interpolation, convex-hull, closed-ball,
   and open-ball containment, and variational uniqueness.
2. **Geodesic ray compact-open bases and $\mathrm{CAT}(0)$ asymptotic capture**:
   Monotonicity of pairwise distances along rays sharing a basepoint
   (`PaperLib.Metric.GeodesicRay.dist_le_of_le`), openness of evaluation balls
   (`PaperLib.Metric.GeodesicRay.isOpen_eval_ball`), a single-radius fundamental neighborhood basis
   for the compact-open topology on `Metric.GeodesicRay x₀`
   (`PaperLib.Metric.GeodesicRay.exists_radius_eps_subset_of_mem_nhds`), and asymptotic capture of
   radial geodesic contractions on proper $\mathrm{CAT}(0)$ spaces
   (`PaperLib.Metric.exists_closedBall_compl_catZeroContract_mem`) via compactness of
   `Metric.CATZeroCompactification`.

## Main definitions

- `PaperLib.Metric.catZeroBarycentricMap`: continuous symmetric barycentric realization
  `C(K.Realization, X)` into a complete $\mathrm{CAT}(0)$ space.
- `PaperLib.Metric.CATZeroBoundary.toGeodesicRay`: canonical unit-speed geodesic ray associated
  to an ideal boundary point in `Metric.CATZeroBoundary X o`.

## Main results

- `PaperLib.Metric.catZeroBarycentricMap_dist_faceInclusion_le`,
  `PaperLib.Metric.catZeroBarycentricMap_dist_sq_add_sum_le`,
  `PaperLib.Metric.catZeroBarycentricMap_sum_dist_sq_le`,
  `PaperLib.Metric.catZeroBarycentricMap_eq_iff`: facewise Lipschitz bound, variance inequality,
  and quadratic minimization characterization.
- `PaperLib.Metric.catZeroBarycentricMap_mem_of_isGeodesicallyConvex`,
  `PaperLib.Metric.catZeroBarycentricMap_vertex`,
  `PaperLib.Metric.catZeroBarycentricMap_mem_closedBall`,
  `PaperLib.Metric.catZeroBarycentricMap_mem_ball`: geodesic convex-hull and ball containment.
- `PaperLib.Metric.GeodesicRay.dist_le_of_le`, `PaperLib.Metric.GeodesicRay.isOpen_eval_ball`,
  `PaperLib.Metric.GeodesicRay.exists_radius_eps_subset_of_mem_nhds`: compact-open single-radius
  neighborhood basis on `Metric.GeodesicRay x₀`.
- `PaperLib.Metric.CATZeroBoundary.toGeodesicRay_def`,
  `PaperLib.Metric.CATZeroBoundary.toGeodesicRay_apply`,
  `PaperLib.Metric.exists_closedBall_compl_catZeroContract_mem`: asymptotic capture of radial
  geodesic contractions outside large closed balls.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin (1999), Chapter II.8,
  ISBN 978-3-540-64324-1, doi:10.1007/978-3-662-12494-9.
* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in Heat Kernels
  and Analysis on Manifolds, Graphs, and Metric Spaces (Paris, 2002), Contemp. Math. **338**,
  Amer. Math. Soc., Providence, RI (2003), 357–390, doi:10.1090/conm/338/06080.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Metric

open _root_.Metric

/-! ### 1. Symmetric Barycentric Realization into Complete $\mathrm{CAT}(0)$ Spaces -/

section BarycentricHelpers

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma fst_finsetSum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure (α × β)) :
    (∑ i ∈ s, μ i).fst = ∑ i ∈ s, (μ i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.fst_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Measure.fst_add, ih]

private lemma snd_finsetSum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure (α × β)) :
    (∑ i ∈ s, μ i).snd = ∑ i ∈ s, (μ i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.snd_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, Measure.snd_add, ih]

private lemma fst_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (c : ℝ≥0∞) (a : α) (b : β) :
    (c • Measure.dirac (a, b)).fst = c • Measure.dirac a := by
  rw [Measure.fst, Measure.map_smul, Measure.map_dirac (a, b)]
  exact measurable_fst.aemeasurable

private lemma snd_smul_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (c : ℝ≥0∞) (a : α) (b : β) :
    (c • Measure.dirac (a, b)).snd = c • Measure.dirac b := by
  rw [Measure.snd, Measure.map_smul, Measure.map_dirac (a, b)]
  exact measurable_snd.aemeasurable

private noncomputable def barycentricMeasure {ι X : Type*} [MeasurableSpace X]
    (v : ι → X) (s : Finset ι) (w : ι → ℝ) : Measure X :=
  ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (v i)

private lemma barycentricMeasure_isProbability {ι X : Type*} [MeasurableSpace X]
    (v : ι → X) (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) :
    IsProbabilityMeasure (barycentricMeasure v s w) := by
  refine ⟨?_⟩
  rw [barycentricMeasure, measure_finsetSum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

private lemma barycentricMeasure_eq_of_support_subset {ι X : Type*} [MeasurableSpace X]
    (v : ι → X) {s t : Finset ι} {w : ι → ℝ} (hst : s ⊆ t)
    (hzero : ∀ i ∈ t, i ∉ s → w i = 0) :
    barycentricMeasure v s w = barycentricMeasure v t w := by
  refine Finset.sum_subset hst fun i hit his ↦ ?_
  rw [hzero i hit his, ENNReal.ofReal_zero, zero_smul]

private lemma frechetPower_two_barycentricMeasure {ι X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (v : ι → X) (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (z : X) :
    TauCeti.frechetPower 2 (barycentricMeasure v s w) z =
      ENNReal.ofReal (∑ i ∈ s, w i * dist z (v i) ^ 2) := by
  rw [barycentricMeasure, TauCeti.frechetPower_sum_smul_dirac, ENNReal.toReal_ofNat]
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [smul_eq_mul, edist_dist, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow dist_nonneg,
    ← ENNReal.ofReal_mul (hw0 i hi)]

private lemma exists_frechetRadius_ne_top_barycentricMeasure {ι X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (v : ι → X) (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) :
    ∃ x₀ : X, TauCeti.frechetRadius 2 (barycentricMeasure v s w) x₀ ≠ ⊤ := by
  obtain ⟨i₀, _⟩ := hs
  refine ⟨v i₀, fun htop ↦ ?_⟩
  have hm : AEMeasurable (fun y ↦ edist (v i₀) y) (barycentricMeasure v s w) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero ENNReal.ofNat_ne_top hm
  rw [ENNReal.toReal_ofNat, frechetPower_two_barycentricMeasure v s w hw0 (v i₀), htop] at hpow
  have htop2 : (⊤ : ℝ≥0∞) ^ (2 : ℝ) = ⊤ := by simp
  rw [htop2] at hpow
  exact ENNReal.ofReal_ne_top hpow.symm

private lemma toReal_frechetPower_barycentricMeasure {ι X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (v : ι → X) (s : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (z : X) :
    (TauCeti.frechetPower 2 (barycentricMeasure v s w) z).toReal =
      ∑ i ∈ s, w i * dist z (v i) ^ 2 := by
  rw [frechetPower_two_barycentricMeasure v s w hw0 z,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _))]

private lemma barycentric_dist_le_of_weights {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] [MeasurableSpace X] [BorelSpace X] (v : ι → X)
    (σ : Finset ι) (hσ : σ.Nonempty) {w₁ w₂ : ι → ℝ}
    (hw₁0 : ∀ i ∈ σ, 0 ≤ w₁ i) (hw₁1 : ∑ i ∈ σ, w₁ i = 1)
    (hw₂0 : ∀ i ∈ σ, 0 ≤ w₂ i) (hw₂1 : ∑ i ∈ σ, w₂ i = 1) :
    let μ₁ := barycentricMeasure v σ w₁
    let μ₂ := barycentricMeasure v σ w₂
    let _ := barycentricMeasure_isProbability v σ w₁ hw₁0 hw₁1
    let _ := barycentricMeasure_isProbability v σ w₂ hw₂0 hw₂1
    let hfin₁ := exists_frechetRadius_ne_top_barycentricMeasure v σ hσ w₁ hw₁0
    let hfin₂ := exists_frechetRadius_ne_top_barycentricMeasure v σ hσ w₂ hw₂0
    let D := (σ ×ˢ σ).sup' (hσ.product hσ) fun p ↦ dist (v p.1) (v p.2)
    dist (catZeroFrechetBarycenter μ₁ hfin₁) (catZeroFrechetBarycenter μ₂ hfin₂) ≤
      D * ∑ i ∈ σ, |w₁ i - w₂ i| := by
  classical
  intro μ₁ μ₂ inst₁ inst₂ hfin₁ hfin₂ D
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨i₀, hi₀⟩ := hσ
    have hmem : (i₀, i₀) ∈ σ ×ˢ σ := Finset.mem_product.2 ⟨hi₀, hi₀⟩
    exact le_trans dist_nonneg (Finset.le_sup' (fun p : ι × ι ↦ dist (v p.1) (v p.2)) hmem)
  let m : ι → ℝ := fun i ↦ min (w₁ i) (w₂ i)
  let a : ι → ℝ := fun i ↦ w₁ i - m i
  let b : ι → ℝ := fun i ↦ w₂ i - m i
  let S : ℝ := ∑ i ∈ σ, a i
  have hm0 : ∀ i ∈ σ, 0 ≤ m i := fun i hi ↦ le_min (hw₁0 i hi) (hw₂0 i hi)
  have ha0 : ∀ i ∈ σ, 0 ≤ a i := fun i _ ↦ sub_nonneg.2 (min_le_left _ _)
  have hb0 : ∀ i ∈ σ, 0 ≤ b i := fun i _ ↦ sub_nonneg.2 (min_le_right _ _)
  have hma : ∀ i, m i + a i = w₁ i := fun i ↦ add_sub_cancel _ _
  have hmb : ∀ i, m i + b i = w₂ i := fun i ↦ add_sub_cancel _ _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg ha0
  have hSb : ∑ i ∈ σ, b i = S := by
    have h1 : (∑ i ∈ σ, m i) + ∑ i ∈ σ, a i = 1 := by
      rw [← Finset.sum_add_distrib]
      simpa only [hma] using hw₁1
    have h2 : (∑ i ∈ σ, m i) + ∑ i ∈ σ, b i = 1 := by
      rw [← Finset.sum_add_distrib]
      simpa only [hmb] using hw₂1
    linarith
  have hab_abs : ∀ i, |w₁ i - w₂ i| = a i + b i := fun i ↦ by
    rcases le_total (w₁ i) (w₂ i) with h | h
    · simp only [a, b, m, min_eq_left h, sub_self, zero_add, abs_of_nonpos (sub_nonpos.2 h),
        neg_sub]
    · simp only [a, b, m, min_eq_right h, sub_self, add_zero, abs_of_nonneg (sub_nonneg.2 h)]
  have hsum_abs : ∑ i ∈ σ, |w₁ i - w₂ i| = 2 * S := by
    simp_rw [hab_abs]
    rw [Finset.sum_add_distrib]
    change S + ∑ i ∈ σ, b i = 2 * S
    rw [hSb, two_mul]
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · have ha_zero : ∀ i ∈ σ, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha0).1 hS0.symm
    have hb_zero : ∀ i ∈ σ, b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hb0).1 (hSb.trans hS0.symm)
    have hμ_eq : μ₁ = μ₂ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hw_eq : w₁ i = w₂ i := by linarith [hma i, hmb i, ha_zero i hi, hb_zero i hi]
      rw [hw_eq]
    have hbar_eq : catZeroFrechetBarycenter μ₁ hfin₁ = catZeroFrechetBarycenter μ₂ hfin₂ := by
      set b₁ := catZeroFrechetBarycenter μ₁ hfin₁
      have hb₁ : TauCeti.IsFrechetBarycenter 2 μ₁ b₁ :=
        isFrechetBarycenter_catZeroFrechetBarycenter μ₁ hfin₁
      rw [hμ_eq] at hb₁
      exact eq_catZeroFrechetBarycenter_of_isFrechetBarycenter μ₂ hfin₂ hb₁
    rw [hbar_eq, dist_self]
    exact mul_nonneg hD_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · let π : Measure (X × X) :=
      (∑ i ∈ σ, ENNReal.ofReal (m i) • Measure.dirac (v i, v i)) +
        ∑ i ∈ σ, ∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) • Measure.dirac (v i, v j)
    have hcoup : TauCeti.IsCoupling π μ₁ μ₂ := by
      refine ⟨?_, ?_⟩
      · simp only [π, Measure.fst_add, fst_finsetSum, fst_smul_dirac]
        have hinner (i : ι) (hi : i ∈ σ) :
            (∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) • Measure.dirac (v i)) =
              ENNReal.ofReal (a i) • Measure.dirac (v i) := by
          rw [← Finset.sum_smul]
          congr 1
          rw [← ENNReal.ofReal_sum_of_nonneg fun j hj ↦
            div_nonneg (mul_nonneg (ha0 i hi) (hb0 j hj)) hSpos.le]
          congr 1
          have hfac : ∑ j ∈ σ, a i * b j / S = (a i / S) * ∑ j ∈ σ, b j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hfac, hSb, div_mul_cancel₀ _ hSpos.ne']
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← add_smul, ← ENNReal.ofReal_add (hm0 i hi) (ha0 i hi), hma i]
      · simp only [π, Measure.snd_add, snd_finsetSum, snd_smul_dirac]
        rw [Finset.sum_comm]
        have hinner (j : ι) (hj : j ∈ σ) :
            (∑ i ∈ σ, ENNReal.ofReal (a i * b j / S) • Measure.dirac (v j)) =
              ENNReal.ofReal (b j) • Measure.dirac (v j) := by
          rw [← Finset.sum_smul]
          congr 1
          rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            div_nonneg (mul_nonneg (ha0 i hi) (hb0 j hj)) hSpos.le]
          congr 1
          have hfac : ∑ i ∈ σ, a i * b j / S = (∑ i ∈ σ, a i) * (b j / S) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hfac]
          change S * (b j / S) = b j
          exact mul_div_cancel₀ _ hSpos.ne'
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← add_smul, ← ENNReal.ofReal_add (hm0 j hj) (hb0 j hj), hmb j]
    let Simg : Finset (X × X) := (σ ×ˢ σ).image fun p ↦ (v p.1, v p.2)
    let g : X × X → ℝ≥0∞ :=
      fun z ↦ ∑ p ∈ Simg, ({p} : Set (X × X)).indicator (fun _ ↦ edist p.1 p.2) z
    have hg_strong : StronglyMeasurable g := by
      refine Finset.stronglyMeasurable_fun_sum Simg fun p _ ↦ ?_
      exact stronglyMeasurable_const.indicator (measurableSet_singleton p)
    have hg_mem : ∀ {p : X × X}, p ∈ Simg → g p = edist p.1 p.2 := fun {p} hp ↦ by
      dsimp only [g]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Set.indicator_of_notMem, hqp.symm]
      · intro hp_abs
        exact absurd hp hp_abs
    have hπ_null : π (Simg : Set (X × X))ᶜ = 0 := by
      have hSc : MeasurableSet (Simg : Set (X × X))ᶜ := Simg.finite_toSet.measurableSet.compl
      dsimp only [π]
      rw [add_apply, measure_finsetSum_apply, measure_finsetSum_apply]
      have hdiag : ∑ i ∈ σ, (ENNReal.ofReal (m i) • Measure.dirac (v i, v i))
          (Simg : Set (X × X))ᶜ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hmem : (v i, v i) ∈ Simg :=
          Finset.mem_image.2 ⟨(i, i), Finset.mem_product.2 ⟨hi, hi⟩, rfl⟩
        rw [smul_apply, Measure.dirac_apply' _ hSc,
          Set.indicator_of_notMem (by simp [hmem]), smul_zero]
      have hoff : ∑ i ∈ σ, (∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) • Measure.dirac (v i, v j))
          (Simg : Set (X × X))ᶜ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [measure_finsetSum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hmem : (v i, v j) ∈ Simg :=
          Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩
        rw [smul_apply, Measure.dirac_apply' _ hSc,
          Set.indicator_of_notMem (by simp [hmem]), smul_zero]
      rw [hdiag, hoff, add_zero]
    have hae : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[π] g := by
      filter_upwards [ae_iff.2 hπ_null] with z hz
      exact (hg_mem hz).symm
    have heLp : eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π = ∫⁻ z, g z ∂π := by
      rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hg_strong.aestronglyMeasurable]
      simp only [eNorm_eq_self]
    have hlint : ∫⁻ z, g z ∂π ≤ ENNReal.ofReal (S * D) := by
      have hm_g : Measurable g := hg_strong.measurable
      rw [lintegral_add_measure, lintegral_finsetSum_measure]
      have h1 : ∑ i ∈ σ, ∫⁻ z, g z ∂(ENNReal.ofReal (m i) • Measure.dirac (v i, v i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ hm_g,
          hg_mem (Finset.mem_image.2 ⟨(i, i), Finset.mem_product.2 ⟨hi, hi⟩, rfl⟩),
          edist_self, smul_zero]
      rw [h1, zero_add, lintegral_finsetSum_measure]
      have hbound : ∑ i ∈ σ, ∫⁻ z, g z ∂(∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) •
            Measure.dirac (v i, v j)) ≤
          ∑ i ∈ σ, ∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) * ENNReal.ofReal D := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [lintegral_finsetSum_measure]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ hm_g,
          hg_mem (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩),
          smul_eq_mul, edist_dist]
        gcongr
        have hmem : (i, j) ∈ σ ×ˢ σ := Finset.mem_product.2 ⟨hi, hj⟩
        exact Finset.le_sup' (fun p : ι × ι ↦ dist (v p.1) (v p.2)) hmem
      refine hbound.trans_eq ?_
      simp_rw [← Finset.sum_mul]
      rw [ENNReal.ofReal_mul hS_nonneg]
      congr 1
      have hinner_ofReal : ∀ i ∈ σ,
          ∑ j ∈ σ, ENNReal.ofReal (a i * b j / S) =
            ENNReal.ofReal (∑ j ∈ σ, a i * b j / S) := fun i hi ↦
        (ENNReal.ofReal_sum_of_nonneg fun j hj ↦
          div_nonneg (mul_nonneg (ha0 i hi) (hb0 j hj)) hSpos.le).symm
      rw [Finset.sum_congr rfl hinner_ofReal,
        ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
          Finset.sum_nonneg fun j hj ↦ div_nonneg (mul_nonneg (ha0 i hi) (hb0 j hj)) hSpos.le]
      congr 1
      have hsum_ab : ∑ i ∈ σ, ∑ j ∈ σ, a i * b j / S = S := by
        have h_in (i : ι) : ∑ j ∈ σ, a i * b j / S = (a i / S) * ∑ j ∈ σ, b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        simp_rw [h_in, hSb]
        have h_cancel (i : ι) : a i / S * S = a i := div_mul_cancel₀ _ hSpos.ne'
        simp_rw [h_cancel]
        rfl
      exact hsum_ab
    have hw1 : edist (catZeroFrechetBarycenter μ₁ hfin₁) (catZeroFrechetBarycenter μ₂ hfin₂) ≤
        ENNReal.ofReal (S * D) :=
      (edist_catZeroFrechetBarycenter_le_wassersteinEDist_one μ₁ μ₂ hfin₁ hfin₂).trans
        ((TauCeti.wassersteinEDist_le hcoup 1).trans (heLp ▸ hlint))
    rw [edist_dist] at hw1
    have hdist_le : dist (catZeroFrechetBarycenter μ₁ hfin₁)
        (catZeroFrechetBarycenter μ₂ hfin₂) ≤ S * D :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS_nonneg hD_nonneg)).1 hw1
    have hSD : S * D ≤ D * ∑ i ∈ σ, |w₁ i - w₂ i| := by
      rw [hsum_abs, mul_comm S D]
      exact mul_le_mul_of_nonneg_left (by linarith) hD_nonneg
    exact hdist_le.trans hSD

end BarycentricHelpers

section BarycentricMap

variable {ι : Type*} {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

private noncomputable def catZeroBarycentricFun (K : AbstractSimplicialComplex ι)
    (v : ι → X) (x : K.Realization) : X :=
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ := barycentricMeasure v x.1.support x.1
  let _ := barycentricMeasure_isProbability v x.1.support x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
    (AbstractSimplicialComplex.Realization.sum_eq_one K x)
  let hfin := exists_frechetRadius_ne_top_barycentricMeasure v x.1.support
    (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)) x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
  catZeroFrechetBarycenter μ hfin

private lemma catZeroBarycentricFun_dist_faceInclusion_le (K : AbstractSimplicialComplex ι)
    (v : ι → X) (σ : TauCeti.SetLike.Face K)
    (x y : AbstractSimplicialComplex.StandardSimplex σ.1) :
    let hσ := K.isRelLowerSet_faces.prop_of_mem σ.2
    let D := (σ.1 ×ˢ σ.1).sup' (hσ.product hσ) fun p ↦ dist (v p.1) (v p.2)
    dist (catZeroBarycentricFun K v (K.faceInclusion σ x))
      (catZeroBarycentricFun K v (K.faceInclusion σ y)) ≤
      D * ∑ i ∈ σ.1, |x.1 i - y.1 i| := by
  classical
  intro hσ D
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let x' := K.faceInclusion σ x
  let y' := K.faceInclusion σ y
  have hx_sum : ∑ i ∈ σ.1, x.1 i = 1 := by
    have hs := AbstractSimplicialComplex.StandardSimplex.sum_eq_one x
    rwa [Finsupp.sum, Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset x)
      fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi] at hs
  have hy_sum : ∑ i ∈ σ.1, y.1 i = 1 := by
    have hs := AbstractSimplicialComplex.StandardSimplex.sum_eq_one y
    rwa [Finsupp.sum, Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset y)
      fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi] at hs
  have hx0 : ∀ i ∈ σ.1, 0 ≤ x.1 i :=
    fun i _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg x i
  have hy0 : ∀ i ∈ σ.1, 0 ≤ y.1 i :=
    fun i _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg y i
  have hxμ : barycentricMeasure v x'.1.support x'.1 = barycentricMeasure v σ.1 x.1 := by
    have hval : x'.1 = x.1 := K.faceInclusion_val σ x
    rw [hval]
    exact barycentricMeasure_eq_of_support_subset v
      (AbstractSimplicialComplex.StandardSimplex.support_subset x)
      fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi
  have hyμ : barycentricMeasure v y'.1.support y'.1 = barycentricMeasure v σ.1 y.1 := by
    have hval : y'.1 = y.1 := K.faceInclusion_val σ y
    rw [hval]
    exact barycentricMeasure_eq_of_support_subset v
      (AbstractSimplicialComplex.StandardSimplex.support_subset y)
      fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi
  let _ := barycentricMeasure_isProbability v x'.1.support x'.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x' i)
    (AbstractSimplicialComplex.Realization.sum_eq_one K x')
  let _ := barycentricMeasure_isProbability v y'.1.support y'.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K y' i)
    (AbstractSimplicialComplex.Realization.sum_eq_one K y')
  let _ := barycentricMeasure_isProbability v σ.1 x.1 hx0 hx_sum
  let _ := barycentricMeasure_isProbability v σ.1 y.1 hy0 hy_sum
  have hfx' : ∃ x₀ : X, TauCeti.frechetRadius 2 (barycentricMeasure v x'.1.support x'.1) x₀ ≠ ⊤ :=
    exists_frechetRadius_ne_top_barycentricMeasure v x'.1.support
      (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x')) x'.1
      (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x' i)
  have hfy' : ∃ x₀ : X, TauCeti.frechetRadius 2 (barycentricMeasure v y'.1.support y'.1) x₀ ≠ ⊤ :=
    exists_frechetRadius_ne_top_barycentricMeasure v y'.1.support
      (K.isRelLowerSet_faces.prop_of_mem (K.support_mem y')) y'.1
      (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K y' i)
  have hfx : ∃ x₀ : X, TauCeti.frechetRadius 2 (barycentricMeasure v σ.1 x.1) x₀ ≠ ⊤ :=
    exists_frechetRadius_ne_top_barycentricMeasure v σ.1 hσ x.1 hx0
  have hfy : ∃ x₀ : X, TauCeti.frechetRadius 2 (barycentricMeasure v σ.1 y.1) x₀ ≠ ⊤ :=
    exists_frechetRadius_ne_top_barycentricMeasure v σ.1 hσ y.1 hy0
  have hbx : catZeroBarycentricFun K v x' =
      catZeroFrechetBarycenter (barycentricMeasure v σ.1 x.1) hfx := by
    have hb := isFrechetBarycenter_catZeroFrechetBarycenter
      (barycentricMeasure v x'.1.support x'.1) hfx'
    change TauCeti.IsFrechetBarycenter 2 (barycentricMeasure v x'.1.support x'.1)
      (catZeroBarycentricFun K v x') at hb
    rw [hxμ] at hb
    exact eq_catZeroFrechetBarycenter_of_isFrechetBarycenter
      (barycentricMeasure v σ.1 x.1) hfx hb
  have hby : catZeroBarycentricFun K v y' =
      catZeroFrechetBarycenter (barycentricMeasure v σ.1 y.1) hfy := by
    have hb := isFrechetBarycenter_catZeroFrechetBarycenter
      (barycentricMeasure v y'.1.support y'.1) hfy'
    change TauCeti.IsFrechetBarycenter 2 (barycentricMeasure v y'.1.support y'.1)
      (catZeroBarycentricFun K v y') at hb
    rw [hyμ] at hb
    exact eq_catZeroFrechetBarycenter_of_isFrechetBarycenter
      (barycentricMeasure v σ.1 y.1) hfy hb
  rw [hbx, hby]
  exact barycentric_dist_le_of_weights v σ.1 hσ hx0 hx_sum hy0 hy_sum

private lemma continuous_catZeroBarycentricFun (K : AbstractSimplicialComplex ι) (v : ι → X) :
    Continuous (catZeroBarycentricFun K v) := by
  classical
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  have hσ_ne : σ.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ.2
  let D : ℝ := (σ.1 ×ˢ σ.1).sup' (hσ_ne.product hσ_ne) fun p ↦ dist (v p.1) (v p.2)
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcont_rhs : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      D * ∑ i ∈ σ.1, |x.1 i - y.1 i|) := by
    refine continuous_const.mul (continuous_finsetSum σ.1 fun i _ ↦ ?_)
    have hcoord : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ y.1 i) :=
      (continuous_apply i).comp continuous_induced_dom
    exact (continuous_const.sub hcoord).abs
  have hzero : D * ∑ i ∈ σ.1, |x.1 i - x.1 i| = 0 := by simp
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun y ↦ by rw [dist_comm]; exact catZeroBarycentricFun_dist_faceInclusion_le K v σ x y)
    (hzero ▸ (hcont_rhs.continuousAt (x := x)).tendsto)

/-- **Symmetric barycentric realization of a simplicial complex into a complete $\mathrm{CAT}(0)$
space**: sends each point $x \in |K|$ to the unique quadratic Fréchet barycenter of
$\sum_i x_i\, \delta_{v(i)}$, assembled as a continuous map `C(K.Realization, X)`. -/
noncomputable def catZeroBarycentricMap (K : AbstractSimplicialComplex ι) (v : ι → X) :
    C(K.Realization, X) :=
  ⟨catZeroBarycentricFun K v, continuous_catZeroBarycentricFun K v⟩

/-- Quantitative Lipschitz estimate for `PaperLib.Metric.catZeroBarycentricMap` on each closed face
simplex $\Delta_\sigma$:
$d(F(\iota_\sigma(x)), F(\iota_\sigma(y))) \le
\mathrm{diam}(v(\sigma)) \sum_{i \in \sigma} |x_i - y_i|$. -/
theorem catZeroBarycentricMap_dist_faceInclusion_le (K : AbstractSimplicialComplex ι)
    (v : ι → X) (σ : TauCeti.SetLike.Face K)
    (x y : AbstractSimplicialComplex.StandardSimplex σ.1) :
    dist (catZeroBarycentricMap K v (K.faceInclusion σ x))
      (catZeroBarycentricMap K v (K.faceInclusion σ y)) ≤
      ((σ.1 ×ˢ σ.1).sup'
          ((K.isRelLowerSet_faces.prop_of_mem σ.2).product
            (K.isRelLowerSet_faces.prop_of_mem σ.2))
          fun p ↦ dist (v p.1) (v p.2)) *
        ∑ i ∈ σ.1, |x.1 i - y.1 i| :=
  catZeroBarycentricFun_dist_faceInclusion_le K v σ x y

/-- Variational variance inequality for `PaperLib.Metric.catZeroBarycentricMap`: for every
$x \in |K|$ and $z \in X$,
$d(z, F(x))^2 + \sum_i x_i\, d(F(x), v(i))^2 \le \sum_i x_i\, d(z, v(i))^2$. -/
theorem catZeroBarycentricMap_dist_sq_add_sum_le (K : AbstractSimplicialComplex ι) (v : ι → X)
    (x : K.Realization) (z : X) :
    dist z (catZeroBarycentricMap K v x) ^ 2 +
      ∑ i ∈ x.1.support, x.1 i * dist (catZeroBarycentricMap K v x) (v i) ^ 2 ≤
      ∑ i ∈ x.1.support, x.1 i * dist z (v i) ^ 2 := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ := barycentricMeasure v x.1.support x.1
  let _ := barycentricMeasure_isProbability v x.1.support x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
    (AbstractSimplicialComplex.Realization.sum_eq_one K x)
  let hfin := exists_frechetRadius_ne_top_barycentricMeasure v x.1.support
    (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)) x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
  have hvar := dist_catZeroFrechetBarycenter_sq_add_toReal_frechetPower_two_le μ hfin z
  have h1 := toReal_frechetPower_barycentricMeasure v x.1.support x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
    (catZeroFrechetBarycenter μ hfin)
  have h2 := toReal_frechetPower_barycentricMeasure v x.1.support x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i) z
  change dist z (catZeroFrechetBarycenter μ hfin) ^ 2 +
      ∑ i ∈ x.1.support, x.1 i * dist (catZeroFrechetBarycenter μ hfin) (v i) ^ 2 ≤
    ∑ i ∈ x.1.support, x.1 i * dist z (v i) ^ 2
  rw [← h1, ← h2]
  exact hvar

/-- Global quadratic minimization property of `PaperLib.Metric.catZeroBarycentricMap`. -/
theorem catZeroBarycentricMap_sum_dist_sq_le (K : AbstractSimplicialComplex ι) (v : ι → X)
    (x : K.Realization) (z : X) :
    ∑ i ∈ x.1.support, x.1 i * dist (catZeroBarycentricMap K v x) (v i) ^ 2 ≤
      ∑ i ∈ x.1.support, x.1 i * dist z (v i) ^ 2 := by
  linarith [catZeroBarycentricMap_dist_sq_add_sum_le K v x z,
    sq_nonneg (dist z (catZeroBarycentricMap K v x))]

/-- Uniqueness characterization of `PaperLib.Metric.catZeroBarycentricMap K v x` as the global
minimizer of $z \mapsto \sum_i x_i\, d(z, v(i))^2$. -/
theorem catZeroBarycentricMap_eq_iff (K : AbstractSimplicialComplex ι) (v : ι → X)
    (x : K.Realization) (b : X) :
    catZeroBarycentricMap K v x = b ↔
      ∀ z : X, ∑ i ∈ x.1.support, x.1 i * dist b (v i) ^ 2 ≤
        ∑ i ∈ x.1.support, x.1 i * dist z (v i) ^ 2 := by
  refine ⟨fun h z ↦ h ▸ catZeroBarycentricMap_sum_dist_sq_le K v x z, fun hmin ↦ ?_⟩
  have h1 := catZeroBarycentricMap_dist_sq_add_sum_le K v x b
  have h2 := hmin (catZeroBarycentricMap K v x)
  have h0 : dist b (catZeroBarycentricMap K v x) = 0 := by
    nlinarith [sq_nonneg (dist b (catZeroBarycentricMap K v x)),
      dist_nonneg (x := b) (y := catZeroBarycentricMap K v x)]
  exact (dist_eq_zero.1 h0).symm

/-- Geodesic convexity preservation for `PaperLib.Metric.catZeroBarycentricMap`: if
$C \subseteq X$ is closed and geodesically convex and contains $v(i)$ for all
$i \in \mathrm{supp}(x)$, then `catZeroBarycentricMap K v x ∈ C`. -/
theorem catZeroBarycentricMap_mem_of_isGeodesicallyConvex (K : AbstractSimplicialComplex ι)
    (v : ι → X) {x : K.Realization} {C : Set X} (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (hv : ∀ i ∈ x.1.support, v i ∈ C) :
    catZeroBarycentricMap K v x ∈ C := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ := barycentricMeasure v x.1.support x.1
  let _ := barycentricMeasure_isProbability v x.1.support x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
    (AbstractSimplicialComplex.Realization.sum_eq_one K x)
  let hfin := exists_frechetRadius_ne_top_barycentricMeasure v x.1.support
    (K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)) x.1
    (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg K x i)
  have hμC : μ Cᶜ = 0 := by
    have hCc : MeasurableSet Cᶜ := hC_closed.measurableSet.compl
    dsimp only [μ, barycentricMeasure]
    rw [measure_finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hCc,
      Set.indicator_of_notMem (by simp [hv i hi]), smul_zero]
  exact catZeroFrechetBarycenter_mem_of_isGeodesicallyConvex hfin hC_closed hC_conv hμC

/-- Closed-ball hull containment: if every vertex in the support of $x$ lies in
$\overline{B}(p, r)$, then so does `catZeroBarycentricMap K v x`. -/
theorem catZeroBarycentricMap_mem_closedBall (K : AbstractSimplicialComplex ι) (v : ι → X)
    {x : K.Realization} {p : X} {r : ℝ} (hv : ∀ i ∈ x.1.support, v i ∈ closedBall p r) :
    catZeroBarycentricMap K v x ∈ closedBall p r :=
  catZeroBarycentricMap_mem_of_isGeodesicallyConvex K v isClosed_closedBall
    (isGeodesicallyConvex_closedBall p r) hv

/-- Vertex interpolation: `catZeroBarycentricMap K v` sends `vertex K i` to `v i`. -/
@[simp, grind =]
theorem catZeroBarycentricMap_vertex (K : AbstractSimplicialComplex ι) (v : ι → X) (i : ι) :
    catZeroBarycentricMap K v (AbstractSimplicialComplex.vertex K i) = v i := by
  have hmem : catZeroBarycentricMap K v (AbstractSimplicialComplex.vertex K i) ∈
      closedBall (v i) 0 := by
    refine catZeroBarycentricMap_mem_closedBall K v fun j hj ↦ ?_
    rw [AbstractSimplicialComplex.support_vertex, Finset.mem_singleton] at hj
    subst hj
    exact mem_closedBall_self le_rfl
  exact dist_le_zero.1 (mem_closedBall.1 hmem)

/-- Open-ball hull containment: if $r > 0$ and every vertex in the support of $x$ lies in
$B(p, r)$, then so does `catZeroBarycentricMap K v x`. -/
theorem catZeroBarycentricMap_mem_ball (K : AbstractSimplicialComplex ι) (v : ι → X)
    {x : K.Realization} {p : X} {r : ℝ} (hr : 0 < r)
    (hv : ∀ i ∈ x.1.support, v i ∈ ball p r) :
    catZeroBarycentricMap K v x ∈ ball p r := by
  have hsupp : x.1.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
  let r₀ : ℝ := max 0 (x.1.support.sup' hsupp fun i ↦ dist (v i) p)
  have hr₀_lt : r₀ < r := max_lt hr ((Finset.sup'_lt_iff hsupp).2 fun i hi ↦ mem_ball.1 (hv i hi))
  have hclosed : catZeroBarycentricMap K v x ∈ closedBall p r₀ :=
    catZeroBarycentricMap_mem_closedBall K v fun i hi ↦
      mem_closedBall.2 ((Finset.le_sup' (fun j ↦ dist (v j) p) hi).trans (le_max_right _ _))
  exact closedBall_subset_ball hr₀_lt hclosed

end BarycentricMap

/-! ### 2. Geodesic Ray Compact-Open Bases and $\mathrm{CAT}(0)$ Asymptotic Capture -/

section GeodesicRayBasis

variable {X : Type*} [MetricSpace X]

/-- Evaluation distance balls $\{ \eta \mid d(\eta(r), y) < \varepsilon \}$ are open in the
compact-open topology on `Metric.GeodesicRay x₀` for every $r \ge 0$. -/
theorem GeodesicRay.isOpen_eval_ball {x₀ : X} {r : ℝ} (hr : 0 ≤ r) (y : X) (ε : ℝ) :
    IsOpen {η : GeodesicRay x₀ | dist (η ⟨r, hr⟩) y < ε} :=
  isOpen_lt ((GeodesicRay.continuous_eval_const x₀ ⟨r, hr⟩).dist continuous_const)
    continuous_const

variable [TauCeti.IsCATZeroSpace X]

/-- Convexity monotonicity of pairwise distances along two geodesic rays issuing from $x_0$:
$d(\gamma(s), \eta(s)) \le d(\gamma(r), \eta(r))$ whenever $0 \le s \le r$. -/
theorem GeodesicRay.dist_le_of_le {x₀ : X} (γ η : GeodesicRay x₀) {s r : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ r) :
    dist (γ ⟨s, hs⟩) (η ⟨s, hs⟩) ≤ dist (γ ⟨r, hs.trans hsr⟩) (η ⟨r, hs.trans hsr⟩) := by
  have hr : 0 ≤ r := hs.trans hsr
  rcases hr.eq_or_lt with hr0 | hr_pos
  · have hs0 : s = 0 := le_antisymm (hr0 ▸ hsr) hs
    subst hs0 hr0
    simp
  · let σ₁ : ℝ → X := fun t ↦ γ ⟨max 0 (t * r), le_max_left _ _⟩
    let σ₂ : ℝ → X := fun t ↦ η ⟨max 0 (t * r), le_max_left _ _⟩
    have hσ₁ : TauCeti.IsGeodesicSegment σ₁ x₀ (γ ⟨r, hr⟩) := by
      refine ⟨by simp [σ₁], by simp [σ₁, max_eq_right hr], fun u hu v hv ↦ ?_⟩
      simp only [σ₁, max_eq_right (mul_nonneg hu.1 hr), max_eq_right (mul_nonneg hv.1 hr),
        GeodesicRay.dist_apply, GeodesicRay.dist_base_apply, ← sub_mul, abs_mul, abs_of_pos hr_pos]
    have hσ₂ : TauCeti.IsGeodesicSegment σ₂ x₀ (η ⟨r, hr⟩) := by
      refine ⟨by simp [σ₂], by simp [σ₂, max_eq_right hr], fun u hu v hv ↦ ?_⟩
      simp only [σ₂, max_eq_right (mul_nonneg hu.1 hr), max_eq_right (mul_nonneg hv.1 hr),
        GeodesicRay.dist_apply, GeodesicRay.dist_base_apply, ← sub_mul, abs_mul, abs_of_pos hr_pos]
    have ht : s / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs hr, (div_le_one hr_pos).2 hsr⟩
    have hseg := hσ₁.dist_le_add hσ₂ ht
    have heq : max 0 (s / r * r) = s := by
      rw [div_mul_cancel₀ _ hr_pos.ne', max_eq_right hs]
    have hs1 : σ₁ (s / r) = γ ⟨s, hs⟩ := congrArg γ (Subtype.ext heq)
    have hs2 : σ₂ (s / r) = η ⟨s, hs⟩ := congrArg η (Subtype.ext heq)
    rw [hs1, hs2, dist_self, mul_zero, zero_add] at hseg
    exact hseg.trans
      (mul_le_of_le_one_left dist_nonneg ((div_le_one hr_pos).2 hsr))

private lemma exists_list_subset_of_generateOpen {α : Type*} {g : Set (Set α)} {s : Set α}
    (hs : _root_.TopologicalSpace.GenerateOpen g s) {x : α} (hx : x ∈ s) :
    ∃ L : List (Set α), (∀ u ∈ L, u ∈ g) ∧ (∀ u ∈ L, x ∈ u) ∧ (⋂ u ∈ L, u) ⊆ s := by
  induction hs with
  | basic u hu =>
    refine ⟨[u], fun v hv ↦ ?_, fun v hv ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [List.mem_singleton] at hv; exact hv ▸ hu
    · simp only [List.mem_singleton] at hv; exact hv ▸ hx
    · simp only [Set.mem_iInter, List.mem_singleton] at hy; exact hy u rfl
  | univ => exact ⟨[], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ ↦ trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨L₁, hg₁, hx₁, hsub₁⟩ := ihs hx.1
    obtain ⟨L₂, hg₂, hx₂, hsub₂⟩ := iht hx.2
    refine ⟨L₁ ++ L₂, fun u hu ↦ ?_, fun u hu ↦ ?_, fun y hy ↦ ?_⟩
    · rcases List.mem_append.1 hu with h | h
      · exact hg₁ u h
      · exact hg₂ u h
    · rcases List.mem_append.1 hu with h | h
      · exact hx₁ u h
      · exact hx₂ u h
    · simp only [Set.mem_iInter, List.mem_append] at hy
      exact ⟨hsub₁ (Set.mem_iInter₂.2 fun u hu ↦ hy u (Or.inl hu)),
        hsub₂ (Set.mem_iInter₂.2 fun u hu ↦ hy u (Or.inr hu))⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hxs⟩ := hx
    obtain ⟨L, hg, hxL, hsub⟩ := ih s hsS hxs
    exact ⟨L, hg, hxL, hsub.trans (Set.subset_sUnion_of_mem hsS)⟩

private lemma foldr_min_pos {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 0 < f x) :
    0 < l.foldr (fun x acc ↦ min (f x) acc) 1 := by
  induction l with
  | nil => norm_num
  | cons a t ih =>
    exact lt_min (hf a List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))

private lemma foldr_min_le {α : Type*} (l : List α) (f : α → ℝ) {x : α} (hx : x ∈ l) :
    l.foldr (fun y acc ↦ min (f y) acc) 1 ≤ f x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.1 hx with rfl | hxt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxt)

private lemma foldr_add_nonneg {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldr (fun x acc ↦ f x + acc) 0 := by
  induction l with
  | nil => norm_num
  | cons a t ih =>
    exact add_nonneg (hf a List.mem_cons_self) (ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))

private lemma foldr_le_add {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x)
    {x : α} (hx : x ∈ l) : f x ≤ l.foldr (fun y acc ↦ f y + acc) 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.1 hx with rfl | hxt
    · exact le_add_of_nonneg_right
        (foldr_add_nonneg t f fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))
    · exact le_add_of_nonneg_of_le (hf a List.mem_cons_self)
        (ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) hxt)

/-- Single-radius compact-open neighborhood basis on `Metric.GeodesicRay x₀`: every neighborhood
$W$ of $\gamma$ contains an evaluation ball
$\{ \eta \mid d(\eta(r), \gamma(r)) < \varepsilon \}$ for some $r > 0$ and $\varepsilon > 0$. -/
theorem GeodesicRay.exists_radius_eps_subset_of_mem_nhds {x₀ : X} {γ : GeodesicRay x₀}
    {W : Set (GeodesicRay x₀)} (hW : W ∈ 𝓝 γ) :
    ∃ (r : ℝ) (hr : 0 < r), ∃ ε > 0,
      {η : GeodesicRay x₀ | dist (η ⟨r, hr.le⟩) (γ ⟨r, hr.le⟩) < ε} ⊆ W := by
  rw [(GeodesicRay.isEmbedding_toContinuousMap x₀).isInducing.nhds_eq_comap, Filter.mem_comap]
    at hW
  obtain ⟨W', hW'_nhds, hW'_sub⟩ := hW
  rw [_root_.mem_nhds_iff] at hW'_nhds
  obtain ⟨V, hVW', hV_open, hγV⟩ := hW'_nhds
  rw [ContinuousMap.compactOpen_eq] at hV_open
  obtain ⟨L, hgL, hγL, hL_sub⟩ := exists_list_subset_of_generateOpen hV_open hγV
  have hstep : ∀ u : Set C(Ici (0 : ℝ), X),
      u ∈ Set.image2
        (fun (K : Set (Ici (0 : ℝ))) (U : Set X) ↦ {f : C(Ici (0 : ℝ), X) | MapsTo f K U})
        {K | IsCompact K} {U | IsOpen U} →
      γ.1 ∈ u →
      ∃ R ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ η : GeodesicRay x₀,
          (∀ t ∈ Ici (0 : ℝ), t ≤ R → ∀ ht : 0 ≤ t, dist (η ⟨t, ht⟩) (γ ⟨t, ht⟩) < δ) →
          η.1 ∈ u := by
    rintro u ⟨K, hK, U, hU, rfl⟩ hγu
    have hK_img_cpt : IsCompact (γ.1 '' K) := hK.image γ.1.continuous
    obtain ⟨δ, hδ_pos, hthick⟩ := hK_img_cpt.exists_cthickening_subset_open hU hγu.image_subset
    have hR : ∃ R ≥ (0 : ℝ), ∀ t ∈ K, (t : ℝ) ≤ R := by
      by_cases hKne : K.Nonempty
      · have hbdd : BddAbove (Subtype.val '' K) :=
          (hK.image continuous_subtype_val).bddAbove
        obtain ⟨R₀, hR₀⟩ := hbdd
        refine ⟨max 0 R₀, le_max_left _ _, fun t ht ↦ ?_⟩
        exact (hR₀ (Set.mem_image_of_mem _ ht)).trans (le_max_right _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨0, le_rfl, fun _ ht ↦ (hKne ▸ ht).elim⟩
    obtain ⟨R, hR0, hKR⟩ := hR
    refine ⟨R, hR0, δ, hδ_pos, fun η hη t htK ↦ hthick ?_⟩
    have hdist : dist (η t) (γ t) < δ := hη t.1 t.2 (hKR t htK) t.2
    exact _root_.Metric.mem_cthickening_of_dist_le (η t) (γ t) δ (γ.1 '' K)
      (Set.mem_image_of_mem _ htK) hdist.le
  have hL_data : ∀ u ∈ L, ∃ R ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ η : GeodesicRay x₀,
        (∀ t ∈ Ici (0 : ℝ), t ≤ R → ∀ ht : 0 ≤ t, dist (η ⟨t, ht⟩) (γ ⟨t, ht⟩) < δ) →
        η.1 ∈ u :=
    fun u hu ↦ hstep u (hgL u hu) (hγL u hu)
  choose R hR0 δ hδ_pos hη_u using
    (show ∀ u : {u // u ∈ L}, ∃ R ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ η : GeodesicRay x₀,
        (∀ t ∈ Ici (0 : ℝ), t ≤ R → ∀ ht : 0 ≤ t, dist (η ⟨t, ht⟩) (γ ⟨t, ht⟩) < δ) →
        η.1 ∈ u.1 from fun ⟨u, hu⟩ ↦ hL_data u hu)
  let l := L.attach
  let r : ℝ := 1 + l.foldr (fun u acc ↦ R u + acc) 0
  have hr : 0 < r := by
    have hsum : 0 ≤ l.foldr (fun u acc ↦ R u + acc) 0 :=
      foldr_add_nonneg l R fun u _ ↦ hR0 u
    linarith
  let ε : ℝ := l.foldr (fun u acc ↦ min (δ u) acc) 1
  have hε_pos : 0 < ε := foldr_min_pos l δ fun u _ ↦ hδ_pos u
  have hε_le : ∀ u : {u // u ∈ L}, ε ≤ δ u :=
    fun u ↦ foldr_min_le l δ (List.mem_attach L u)
  have hR_le : ∀ u : {u // u ∈ L}, R u ≤ r := fun u ↦ by
    have hle := foldr_le_add l R (fun v _ ↦ hR0 v) (List.mem_attach L u)
    linarith
  refine ⟨r, hr, ε, hε_pos, fun η hη ↦ hW'_sub (hVW' (hL_sub (Set.mem_iInter₂.2 fun u hu ↦ ?_)))⟩
  refine hη_u ⟨u, hu⟩ η fun t _ htR ht' ↦ ?_
  have hmon := GeodesicRay.dist_le_of_le η γ ht' (htR.trans (hR_le ⟨u, hu⟩))
  exact (hmon.trans_lt hη).trans_le (hε_le ⟨u, hu⟩)

end GeodesicRayBasis

section AsymptoticCapture

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Convert a boundary point $\xi \in \partial_\infty(X, o)$ into a `Metric.GeodesicRay o`. -/
noncomputable def CATZeroBoundary.toGeodesicRay {o : X} (ξ : CATZeroBoundary X o) :
    GeodesicRay o :=
  ⟨⟨fun t : Ici (0 : ℝ) ↦ ξ.toIsometricRay t.1,
      (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
        rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq,
          isIsometricRay_iff.1 ξ.isIsometricRay_toIsometricRay s.2 t.2]).continuous⟩,
    ξ.toIsometricRay_zero,
    fun s t ↦ isIsometricRay_iff.1 ξ.isIsometricRay_toIsometricRay s.2 t.2⟩

/-- Definitional unfolding of `PaperLib.Metric.CATZeroBoundary.toGeodesicRay`. -/
theorem CATZeroBoundary.toGeodesicRay_def {o : X} (ξ : CATZeroBoundary X o) :
    CATZeroBoundary.toGeodesicRay ξ =
      ⟨⟨fun t : Ici (0 : ℝ) ↦ ξ.toIsometricRay t.1,
          (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
            rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq,
              isIsometricRay_iff.1 ξ.isIsometricRay_toIsometricRay s.2 t.2]).continuous⟩,
        ξ.toIsometricRay_zero,
        fun s t ↦ isIsometricRay_iff.1 ξ.isIsometricRay_toIsometricRay s.2 t.2⟩ := by
  rw [CATZeroBoundary.toGeodesicRay]

/-- Pointwise evaluation of `PaperLib.Metric.CATZeroBoundary.toGeodesicRay`. -/
@[simp, grind =]
theorem CATZeroBoundary.toGeodesicRay_apply {o : X} (ξ : CATZeroBoundary X o) (t : Ici (0 : ℝ)) :
    CATZeroBoundary.toGeodesicRay ξ t = ξ.toIsometricRay t.1 := by
  rw [CATZeroBoundary.toGeodesicRay]
  rfl

/-- **$\mathrm{CAT}(0)$ asymptotic capture**: in a proper $\mathrm{CAT}(0)$ metric space $X$, if
$r > 0$ and an open set $O \subseteq X$ contains $\gamma(r)$ for every geodesic ray
$\gamma \in \mathrm{GeodesicRay}(x_0)$, then there exists $R \ge r$ such that the radial geodesic
contraction $c_{x_0, r}(x)$ lands in $O$ for every $x \notin \overline{B}(x_0, R)$. -/
theorem exists_closedBall_compl_catZeroContract_mem [ProperSpace X] {x₀ : X} {r : ℝ} (hr : 0 < r)
    {O : Set X} (hO : IsOpen O) (hray : ∀ γ : GeodesicRay x₀, γ ⟨r, hr.le⟩ ∈ O) :
    ∃ R ≥ r, ∀ x ∉ closedBall x₀ R, catZeroContract x₀ r x ∈ O := by
  by_contra! hnot
  have hchoose (n : ℕ) : ∃ x : X, x ∉ closedBall x₀ (r + n) ∧ catZeroContract x₀ r x ∉ O :=
    hnot (r + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  choose x hx_out hx_notO using hchoose
  let u : ℕ → CATZeroCompactification X x₀ := fun n ↦ catZeroCompactificationIncl x₀ (x n)
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_clusterPt (f := map u atTop)
    (le_principal_iff.2 univ_mem)
  have hdist_eq (s : Ioi (0 : ℝ)) : dist x₀ (z₀ s).1 = s.1 := by
    have hcont : Continuous (fun z : CATZeroCompactification X x₀ ↦ dist x₀ (z s).1) :=
      continuous_const.dist
        (continuous_subtype_val.comp (CATZeroCompactification.continuous_proj s))
    obtain ⟨N, hN⟩ := exists_nat_ge (s.1 - r)
    have hlim : Tendsto (fun n ↦ dist x₀ (u n s).1) atTop (𝓝 s.1) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hsr : s.1 ≤ r + (n : ℝ) := by
        have hN' : s.1 - r ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
        linarith
      have hdx : r + (n : ℝ) < dist x₀ (x n) := by
        have hout := hx_out n
        rwa [mem_closedBall, dist_comm, not_le] at hout
      dsimp only [u]
      rw [catZeroCompactificationIncl_apply, dist_catZeroContract s.2.le,
        min_eq_right (hsr.trans_lt hdx).le]
    have hcl : ClusterPt (dist x₀ (z₀ s).1) (𝓝 s.1) := hz₀.map hcont.continuousAt hlim
    exact eq_of_nhds_neBot hcl.neBot
  obtain ⟨ξ, hξ⟩ := (mem_range_catZeroBoundaryToCompactification_iff (o := x₀)).2 hdist_eq
  let r₀ : Ioi (0 : ℝ) := ⟨r, hr⟩
  have hz₀_mem : (z₀ r₀).1 ∈ O := by
    have heq : (z₀ r₀).1 = CATZeroBoundary.toGeodesicRay ξ ⟨r, hr.le⟩ := by
      rw [← hξ, catZeroBoundaryToCompactification_apply, CATZeroBoundary.toGeodesicRay_apply,
        ξ.toIsometricRay_of_pos hr]
    rw [heq]
    exact hray (CATZeroBoundary.toGeodesicRay ξ)
  have hcont_r : Continuous (fun z : CATZeroCompactification X x₀ ↦ (z r₀).1) :=
    continuous_subtype_val.comp (CATZeroCompactification.continuous_proj r₀)
  have hnhds : ∀ᶠ z in 𝓝 z₀, (z r₀).1 ∈ O := hcont_r.continuousAt (hO.mem_nhds hz₀_mem)
  have hfreq : ∃ᶠ n in atTop, (u n r₀).1 ∈ O := Filter.frequently_map.1 (hz₀.frequently hnhds)
  obtain ⟨n, hn⟩ := hfreq.exists
  exact hx_notO n hn

end AsymptoticCapture

end PaperLib.Metric
