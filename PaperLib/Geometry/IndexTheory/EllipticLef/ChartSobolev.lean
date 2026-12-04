/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticAdjoint
public import PaperLib.Geometry.IndexTheory.EllipticLef.SobolevPullback
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Chart Product Sobolev Spaces, Duality Pairing, and Section Embedding

Builds chart-level Bessel-potential Sobolev infrastructure for smooth vector bundles over
compact manifolds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Chart product Sobolev space `ChartSobolev n r m k`**: `ℓ²` product of `m` chart
   Bessel-potential spaces of integer order `k : ℤ`, with coordinate projections, inclusions,
   dense Schwartz tuples, and the nondegenerate `H^k`–`H^{-k}` sesquilinear pairing
   `chartPairing`.
2. **Atlas-independent smooth Schwartz, section-sum, and complexified pairing utilities**:
   `ofRealBallSchwartz`, `ContMDiffSection.sum_apply`, and `complexWeightedInner`.
3. **Chart weights, cutoffs, and local transition diffeomorphisms**: `chartWeightSchwartz`,
   `chartWeightCutSchwartz`, and `chartTransitionDiffeo`.
4. **Smooth section embedding and reconstruction**: `complexAtlasInner`, `chartPullSchwartz`,
   `chartEmbed`, `chartEmbedSobolev` (isometric at `k = 0`), and left inverse `sectionOfTuple`.

## Main definitions

- `PaperLib.ChartSobolev`, `PaperLib.chartProjCLM`, `PaperLib.chartTupleCLM`,
  `PaperLib.chartSingleCLM`, `PaperLib.chartSchwartzToSobolev`, `PaperLib.chartInclusion`,
  `PaperLib.chartPairing`: product Sobolev spaces, inclusions, and duality pairing.
- `PaperLib.ofRealBallSchwartz`, `PaperLib.complexWeightedInner`: atlas-independent Schwartz
  lifting and sesquilinear complexified pairing.
- `PaperLib.chartWeightSchwartz`, `PaperLib.chartWeightCutSchwartz`,
  `PaperLib.chartTransitionDiffeo`: chart weights, cutoffs, and transition diffeomorphisms.
- `PaperLib.complexAtlasInner`, `PaperLib.chartSectionSchwartzFun`, `PaperLib.chartPullSchwartz`,
  `PaperLib.chartEmbed`, `PaperLib.chartEmbedSobolev`, `PaperLib.sectionOfChartComp`,
  `PaperLib.sectionOfTuple`: smooth section embedding into `ChartSobolev` and reconstruction.

## Main results

- `PaperLib.denseRange_chartSchwartzToSobolev`, `PaperLib.chartSobolev_clm_ext`,
  `PaperLib.chartInclusion_injective`, `PaperLib.norm_chartInclusion_apply_le`: density,
  extensionality, injectivity, and contractivity on `ChartSobolev`.
- `PaperLib.chartPairing_chartSchwartzToSobolev`, `PaperLib.chartPairing_inclusion_right`,
  `PaperLib.eq_zero_of_chartPairing_eq_zero`: Plancherel agreement and nondegeneracy of
  `chartPairing`.
- `PaperLib.ContMDiffSection.sum_apply`, `PaperLib.hasCompactSupport_ofRealBallSchwartz`,
  `PaperLib.tsupport_ofRealBallSchwartz_eq`, `PaperLib.complexWeightedInner_ofReal`:
  atlas-independent section-sum, support, and real-restriction identities.
- `PaperLib.chartWeightCutSchwartz_mul_chartWeight`,
  `PaperLib.tsupport_chartWeightCutSchwartz_subset`: chart cutoff identities.
- `PaperLib.contDiff_and_hasCompactSupport_chartSectionSchwartzFun`,
  `PaperLib.inner_chartEmbedSobolev_zero`, `PaperLib.sectionOfTuple_chartEmbed`,
  `PaperLib.chartEmbed_injective`, `PaperLib.chartEmbedSobolev_injective`: smoothness,
  `H^0` isometry, left inverse, and injectivity of the chart embedding.

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, Berlin, 2003, doi:10.1007/978-3-642-61497-2.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Classics in
  Mathematics, Springer, Berlin, 2007, doi:10.1007/978-3-540-49938-1.
- M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Springer, Berlin, 2001,
  doi:10.1007/978-3-642-56579-3.
- J. M. Lee, *Introduction to Smooth Manifolds*, Graduate Texts in Mathematics 218,
  Springer, New York, 2012, doi:10.1007/978-1-4419-9982-5.

## Tags

Sobolev space, Bessel potential, vector bundle, local chart, Schwartz space, duality pairing
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped BesselPotentialSpace ContDiff FourierTransform InnerProductSpace Manifold Matrix
open scoped SchwartzMap

namespace PaperLib

open TauCeti

open PaperLib.Geometry.IndexTheory

/-! ### 1. Chart Product Sobolev Spaces, Schwartz Tuples, and Duality Pairing -/

section ChartProduct

/-- The `ℓ²` product of `m` chart Bessel-potential spaces of integer order `k : ℤ` on
`CoordinateSpace n` valued in `EuclideanSpace ℂ (Fin r)`. -/
abbrev ChartSobolev (n r m : ℕ) (k : ℤ) :=
  PiLp 2 (fun _ : Fin m ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))

/-- Coordinate projection from `ChartSobolev n r m k` onto chart `i`. -/
@[expose]
def chartProjCLM (n r m : ℕ) (k : ℤ) (i : Fin m) :
    ChartSobolev n r m k →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  PiLp.proj 2 (fun _ : Fin m ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) i

@[simp]
theorem chartProjCLM_apply (n r m : ℕ) (k : ℤ) (i : Fin m) (u : ChartSobolev n r m k) :
    chartProjCLM n r m k i u = u.ofLp i := rfl

/-- Assemble a family of bounded operators into `ChartSobolev n r m k`. -/
@[expose]
def chartTupleCLM {n r m : ℕ} {k : ℤ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (T : Fin m → E' →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    E' →L[ℂ] ChartSobolev n r m k :=
  ((PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin m ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))).symm :
      (Fin m → H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) →L[ℂ]
        ChartSobolev n r m k) ∘L
    ContinuousLinearMap.pi T

@[simp]
theorem chartTupleCLM_apply_ofLp {n r m : ℕ} {k : ℤ} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E']
    (T : Fin m → E' →L[ℂ] H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))
    (x : E') (i : Fin m) :
    (chartTupleCLM T x).ofLp i = T i x := by
  simp [chartTupleCLM]

/-- Coordinate inclusion into the `i`-th slot of `ChartSobolev n r m k`. -/
@[expose]
def chartSingleCLM (n r m : ℕ) (k : ℤ) (i : Fin m) :
    H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ] ChartSobolev n r m k :=
  chartTupleCLM fun j ↦
    if j = i then ContinuousLinearMap.id ℂ _ else 0

@[simp]
theorem chartSingleCLM_apply_ofLp (n r m : ℕ) (k : ℤ) (i j : Fin m)
    (v : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    (chartSingleCLM n r m k i v).ofLp j = if j = i then v else 0 := by
  simp only [chartSingleCLM, chartTupleCLM_apply_ofLp]
  split_ifs <;> rfl

theorem sum_chartSingleCLM_comp_chartProjCLM (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k) :
    ∑ i : Fin m, chartSingleCLM n r m k i (u.ofLp i) = u := by
  refine PiLp.ext fun j ↦ ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply, chartSingleCLM_apply_ofLp,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Inclusion of Schwartz tuples into `ChartSobolev n r m k`. -/
@[expose]
def chartSchwartzToSobolev (n r m : ℕ) (k : ℤ) :
    (Fin m → 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) →ₗ[ℂ] ChartSobolev n r m k where
  toFun u := WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (u i)
  map_add' u v := by
    refine PiLp.ext fun i ↦ ?_
    simp
  map_smul' c u := by
    refine PiLp.ext fun i ↦ ?_
    simp

@[simp]
theorem chartSchwartzToSobolev_apply_ofLp (n r m : ℕ) (k : ℤ)
    (u : Fin m → 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) (i : Fin m) :
    (chartSchwartzToSobolev n r m k u).ofLp i =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (u i) := rfl

/-- Schwartz tuples are dense in `ChartSobolev n r m k`. -/
theorem denseRange_chartSchwartzToSobolev (n r m : ℕ) (k : ℤ) :
    DenseRange (chartSchwartzToSobolev n r m k) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin m ↦ H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))).symm
  have hpi : DenseRange (Pi.map fun (_ : Fin m) ↦
      (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n)
        (F := EuclideanSpace ℂ (Fin r)) (k : ℝ) 2 :
        𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →
          H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))) :=
    DenseRange.piMap fun _ ↦
      SchwartzMap.denseRange_toBesselPotentialSpaceCLM (k : ℝ) (p := 2) ENNReal.ofNat_ne_top
  have hcomp : (fun u ↦ e (Pi.map (fun (_ : Fin m) ↦
      (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 :
        𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →
          H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))) u)) =
      chartSchwartzToSobolev n r m k := by
    funext u
    refine PiLp.ext fun i ↦ ?_
    rfl
  rw [← hcomp]
  exact e.surjective.denseRange.comp hpi e.continuous

/-- Two continuous linear maps on `ChartSobolev n r m k` that agree on Schwartz tuples are
equal. -/
theorem chartSobolev_clm_ext {n r m : ℕ} {k : ℤ} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {S T : ChartSobolev n r m k →L[ℂ] E'}
    (h : ∀ u, S (chartSchwartzToSobolev n r m k u) = T (chartSchwartzToSobolev n r m k u)) :
    S = T :=
  ContinuousLinearMap.ext fun x ↦
    congrFun ((denseRange_chartSchwartzToSobolev n r m k).equalizer
      S.continuous T.continuous (funext h)) x

/-- Componentwise Sobolev inclusion `ChartSobolev n r m k₂ →L[ℂ] ChartSobolev n r m k₁`. -/
@[expose]
def chartInclusion (n r m : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    ChartSobolev n r m k₂ →L[ℂ] ChartSobolev n r m k₁ :=
  chartTupleCLM fun i ↦
    BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) ∘L chartProjCLM n r m k₂ i

@[simp]
theorem chartInclusion_apply_ofLp (n r m : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (u : ChartSobolev n r m k₂) (i : Fin m) :
    (chartInclusion n r m hk u).ofLp i =
      BesselPotentialSpace.inclusion (Int.cast_le.mpr hk) (u.ofLp i) := by
  simp [chartInclusion]

@[simp]
theorem chartInclusion_chartSchwartzToSobolev (n r m : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (u : Fin m → 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    chartInclusion n r m hk (chartSchwartzToSobolev n r m k₂ u) =
      chartSchwartzToSobolev n r m k₁ u := by
  refine PiLp.ext fun i ↦ ?_
  simp

theorem chartInclusion_self (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k) :
    chartInclusion n r m (le_refl k) u = u := by
  refine PiLp.ext fun i ↦ ?_
  simp [BesselPotentialSpace.inclusion_self]

theorem chartInclusion_comp (n r m : ℕ) {k₁ k₂ k₃ : ℤ} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃)
    (u : ChartSobolev n r m k₃) :
    chartInclusion n r m h₁₂ (chartInclusion n r m h₂₃ u) =
      chartInclusion n r m (h₁₂.trans h₂₃) u := by
  refine PiLp.ext fun i ↦ ?_
  simp [BesselPotentialSpace.inclusion_inclusion]

theorem chartInclusion_injective (n r m : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    Function.Injective (chartInclusion n r m hk) := by
  intro u v huv
  refine PiLp.ext fun i ↦ BesselPotentialSpace.ext ?_
  have hi : (chartInclusion n r m hk u).ofLp i = (chartInclusion n r m hk v).ofLp i :=
    congrArg (fun w ↦ w.ofLp i) huv
  have hd := congrArg BesselPotentialSpace.toDistr hi
  simpa only [chartInclusion_apply_ofLp, BesselPotentialSpace.toDistr_inclusion] using hd

theorem norm_chartInclusion_apply_le (n r m : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (u : ChartSobolev n r m k₂) :
    ‖chartInclusion n r m hk u‖ ≤ ‖u‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [chartInclusion_apply_ofLp]
  have hi := BesselPotentialSpace.norm_inclusion_apply_le (Int.cast_le.mpr hk) (u.ofLp i)
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- The `H^0` inner product of two Schwartz tuples is the sum of chart `L²` integrals. -/
theorem inner_chartSchwartzToSobolev_zero (n r m : ℕ)
    (u v : Fin m → 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    inner ℂ (chartSchwartzToSobolev n r m 0 u) (chartSchwartzToSobolev n r m 0 v) =
      ∑ i : Fin m, ∫ y, inner ℂ (u i y) (v i y) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chartSchwartzToSobolev_apply_ofLp]
  rw [← (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r))
      ((0 : ℤ) : ℝ) 2).inner_map_map,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  rw [show ((0 : ℤ) : ℝ) = (0 : ℝ) from Int.cast_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(u i).coeFn_toLp 2 volume, (v i).coeFn_toLp 2 volume] with y hu hv
  rw [hu, hv]

/-- Canonical continuous sesquilinear pairing between `ChartSobolev n r m k` and
`ChartSobolev n r m (-k)`, extending the `H^0` inner product on Schwartz tuples. -/
@[expose]
def chartPairing (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k) (v : ChartSobolev n r m (-k)) :
    ℂ :=
  ∑ i : Fin m, inner ℂ (u.ofLp i).toLp (v.ofLp i).toLp

theorem chartPairing_def (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k)
    (v : ChartSobolev n r m (-k)) :
    chartPairing n r m k u v = ∑ i : Fin m, inner ℂ (u.ofLp i).toLp (v.ofLp i).toLp := rfl

theorem chartPairing_conj_symm (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k)
    (v : ChartSobolev n r m (-k)) :
    starRingEnd ℂ (chartPairing n r m k u v) =
      ∑ i : Fin m, inner ℂ (v.ofLp i).toLp (u.ofLp i).toLp := by
  simp only [chartPairing, map_sum, inner_conj_symm]

theorem continuous_chartPairing_left (n r m : ℕ) (k : ℤ) (v : ChartSobolev n r m (-k)) :
    Continuous fun u : ChartSobolev n r m k ↦ chartPairing n r m k u v := by
  classical
  have hterm : ∀ i : Fin m, Continuous fun u : ChartSobolev n r m k ↦
      inner ℂ (u.ofLp i).toLp (v.ofLp i).toLp := fun i ↦ by
    have hc : Continuous fun u : ChartSobolev n r m k ↦ (u.ofLp i).toLp := by
      simpa [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r)) (k : ℝ)
          2).continuous.comp (chartProjCLM n r m k i).continuous
    exact hc.inner continuous_const
  change Continuous fun u ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), _
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hterm a) ih

theorem continuous_chartPairing_right (n r m : ℕ) (k : ℤ) (u : ChartSobolev n r m k) :
    Continuous fun v : ChartSobolev n r m (-k) ↦ chartPairing n r m k u v := by
  classical
  have hterm : ∀ i : Fin m, Continuous fun v : ChartSobolev n r m (-k) ↦
      inner ℂ (u.ofLp i).toLp (v.ofLp i).toLp := fun i ↦ by
    have hc : Continuous fun v : ChartSobolev n r m (-k) ↦ (v.ofLp i).toLp := by
      simpa [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r)) ((-k : ℤ) : ℝ)
          2).continuous.comp (chartProjCLM n r m (-k) i).continuous
    exact continuous_const.inner hc
  change Continuous fun v ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), _
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hterm a) ih

/-- On Schwartz tuples, `chartPairing` agrees with the `H^0` inner product by Plancherel. -/
theorem chartPairing_chartSchwartzToSobolev (n r m : ℕ) (k : ℤ)
    (u v : Fin m → 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    chartPairing n r m k (chartSchwartzToSobolev n r m k u)
        (chartSchwartzToSobolev n r m (-k) v) =
      inner ℂ (chartSchwartzToSobolev n r m 0 u) (chartSchwartzToSobolev n r m 0 v) := by
  rw [chartPairing, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [chartSchwartzToSobolev_apply_ofLp]
  rw [← (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r))
      ((0 : ℤ) : ℝ) 2).inner_map_map,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply]
  let F := MeasureTheory.Lp.fourierTransformₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r))
  have hL := F.inner_map_map
    (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (u i)).toLp
    (SchwartzMap.toBesselPotentialSpaceCLM ((-k : ℤ) : ℝ) 2 (v i)).toLp
  have hR := F.inner_map_map
    (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 (u i)).toLp
    (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 (v i)).toLp
  rw [← hL, ← hR]
  rw [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    show ((0 : ℤ) : ℝ) = (0 : ℝ) from Int.cast_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  change inner ℂ (𝓕 ((SchwartzMap.fourierMultiplierCLM _ _ (u i)).toLp 2))
      (𝓕 ((SchwartzMap.fourierMultiplierCLM _ _ (v i)).toLp 2)) =
    inner ℂ (𝓕 ((u i).toLp 2)) (𝓕 ((v i).toLp 2))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq,
    L2.inner_def, L2.inner_def]
  have hw1 : Function.HasTemperateGrowth
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) := by fun_prop
  have hw2 : Function.HasTemperateGrowth
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (((-k : ℤ) : ℝ) / 2) : ℝ) : ℂ)) := by fun_prop
  refine integral_congr_ae ?_
  filter_upwards [
    (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r))
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ))
      (𝓕 (u i))).coeFn_toLp 2 volume,
    (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r))
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (((-k : ℤ) : ℝ) / 2) : ℝ) : ℂ))
      (𝓕 (v i))).coeFn_toLp 2 volume,
    (𝓕 (u i)).coeFn_toLp 2 volume, (𝓕 (v i)).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, SchwartzMap.smulLeftCLM_apply_apply hw1,
    SchwartzMap.smulLeftCLM_apply_apply hw2, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  have hexp : (k : ℝ) / 2 + ((-k : ℤ) : ℝ) / 2 = 0 := by push_cast; ring
  rw [hexp, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- For `0 ≤ k`, `chartPairing k u (chartInclusion (-k ≤ 0) w)` equals
`inner ℂ (chartInclusion (0 ≤ k) u) w`. -/
theorem chartPairing_inclusion_right (n r m : ℕ) {k : ℤ} (hk : 0 ≤ k)
    (u : ChartSobolev n r m k) (w : ChartSobolev n r m 0) :
    chartPairing n r m k u (chartInclusion n r m (by omega : -k ≤ 0) w) =
      inner ℂ (chartInclusion n r m hk u) w := by
  have h1 : ∀ u₀, ∀ w : ChartSobolev n r m 0,
      chartPairing n r m k (chartSchwartzToSobolev n r m k u₀)
          (chartInclusion n r m (by omega : -k ≤ 0) w) =
        inner ℂ (chartInclusion n r m hk (chartSchwartzToSobolev n r m k u₀)) w := fun u₀ w ↦ by
    have hcontL : Continuous fun z : ChartSobolev n r m 0 ↦
        chartPairing n r m k (chartSchwartzToSobolev n r m k u₀)
          (chartInclusion n r m (by omega : -k ≤ 0) z) :=
      (continuous_chartPairing_right n r m k _).comp (chartInclusion n r m _).continuous
    have hcontR : Continuous fun z : ChartSobolev n r m 0 ↦
        inner ℂ (chartInclusion n r m hk (chartSchwartzToSobolev n r m k u₀)) z :=
      continuous_const.inner continuous_id
    refine congrFun ((denseRange_chartSchwartzToSobolev n r m 0).equalizer hcontL hcontR
      (funext fun w₀ ↦ ?_)) w
    dsimp only [Function.comp_apply]
    rw [chartInclusion_chartSchwartzToSobolev, chartInclusion_chartSchwartzToSobolev,
      chartPairing_chartSchwartzToSobolev]
  have hcontL : Continuous fun z : ChartSobolev n r m k ↦
      chartPairing n r m k z (chartInclusion n r m (by omega : -k ≤ 0) w) :=
    continuous_chartPairing_left n r m k _
  have hcontR : Continuous fun z : ChartSobolev n r m k ↦
      inner ℂ (chartInclusion n r m hk z) w :=
    (chartInclusion n r m hk).continuous.inner continuous_const
  exact congrFun ((denseRange_chartSchwartzToSobolev n r m k).equalizer hcontL hcontR
    (funext fun u₀ ↦ h1 u₀ w)) u

/-- Nondegeneracy of `chartPairing` in the second argument. -/
theorem eq_zero_of_chartPairing_eq_zero (n r m : ℕ) (k : ℤ) (v : ChartSobolev n r m (-k))
    (hv : ∀ u : ChartSobolev n r m k, chartPairing n r m k u v = 0) : v = 0 := by
  let u : ChartSobolev n r m k := WithLp.toLp 2 fun i ↦
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) (EuclideanSpace ℂ (Fin r)) (k : ℝ) 2).symm
      (v.ofLp i).toLp
  have h0 : (chartPairing n r m k u v).re = 0 := by
    rw [hv u, Complex.zero_re]
  have hsum : ∑ i : Fin m, ‖(v.ofLp i).toLp‖ ^ 2 = 0 := by
    have hre : (chartPairing n r m k u v).re = ∑ i : Fin m, ‖(v.ofLp i).toLp‖ ^ 2 := by
      rw [chartPairing, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hto : (u.ofLp i).toLp = (v.ofLp i).toLp := by
        dsimp only [u]
        rw [WithLp.ofLp_toLp, ← BesselPotentialSpace.toLpₗᵢ_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [hto, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
    linarith
  refine PiLp.ext fun i ↦ ?_
  have hi_sq : ‖(v.ofLp i).toLp‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  have hi_lp : (v.ofLp i).toLp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi_sq)
  exact BesselPotentialSpace.injective_toLp (CoordinateSpace n) (EuclideanSpace ℂ (Fin r))
    ((-k : ℤ) : ℝ) 2 (by simp [hi_lp])

end ChartProduct

/-! ### 2. Atlas-Independent Section, Schwartz, and Complexified Inner Product Utilities -/

section AtlasIndependent

/-- Pointwise evaluation of a finite sum of smooth bundle sections. -/
theorem ContMDiffSection.sum_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : WithTop ℕ∞} {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V]
    {ι : Type*} (S : Finset ι) (g : ι → Cₛ^n⟮I; F, V⟯) (x : M) :
    (∑ j ∈ S, g j) x = ∑ j ∈ S, g j x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply, ih]

/-- Lift a smooth real-valued function supported inside a Euclidean ball to a complex-valued
Schwartz function. -/
def ofRealBallSchwartz {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {R : ℝ} {g : E' → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ ball (0 : E') R) : 𝓢(E', ℂ) :=
  have hcs : HasCompactSupport (fun y ↦ (g y : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦
      ball_subset_closedBall (hsupp (subset_tsupport _ (by
        intro h0
        apply hy
        simp [h0])))
  hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)

@[simp]
theorem ofRealBallSchwartz_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {R : ℝ} {g : E' → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ ball (0 : E') R) (y : E') :
    ofRealBallSchwartz hg hsupp y = (g y : ℂ) := by
  dsimp only [ofRealBallSchwartz]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ y

theorem hasCompactSupport_ofRealBallSchwartz {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {R : ℝ} {g : E' → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ ball (0 : E') R) :
    HasCompactSupport (ofRealBallSchwartz hg hsupp : E' → ℂ) := by
  have heq : (ofRealBallSchwartz hg hsupp : E' → ℂ) = fun y ↦ (g y : ℂ) :=
    funext (ofRealBallSchwartz_apply hg hsupp)
  rw [heq]
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦
    ball_subset_closedBall (hsupp (subset_tsupport _ (by
      intro h0
      apply hy
      simp [h0])))

theorem tsupport_ofRealBallSchwartz_eq {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {R : ℝ} {g : E' → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ ball (0 : E') R) :
    tsupport (ofRealBallSchwartz hg hsupp : E' → ℂ) = tsupport g := by
  have heq : Function.support (ofRealBallSchwartz hg hsupp : E' → ℂ) = Function.support g := by
    ext y
    simp only [Function.mem_support, ofRealBallSchwartz_apply, ne_eq, Complex.ofReal_eq_zero]
  rw [tsupport, tsupport, heq]

/-- Sesquilinear complexified pairing (conjugate-linear in the first argument, linear in the
second) on `ComplexPair (Cₛ^∞⟮I; F, V⟯)` induced by a real functional `Λ : (M → ℝ) → ℝ` and a
fiberwise real pairing `fiberInner`. -/
@[expose]
def complexWeightedInner {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (Λ : (M → ℝ) → ℝ) (fiberInner : ∀ x : M, V x → V x → ℝ)
    (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) : ℂ :=
  ((Λ (fun x ↦
      fiberInner x (s.re x) (t.re x) + fiberInner x (s.im x) (t.im x)) : ℝ) : ℂ) +
    Complex.I * ((Λ (fun x ↦
      fiberInner x (s.re x) (t.im x) - fiberInner x (s.im x) (t.re x)) : ℝ) : ℂ)

theorem complexWeightedInner_def {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (Λ : (M → ℝ) → ℝ) (fiberInner : ∀ x : M, V x → V x → ℝ)
    (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    complexWeightedInner Λ fiberInner s t =
      ((Λ (fun x ↦
          fiberInner x (s.re x) (t.re x) + fiberInner x (s.im x) (t.im x)) : ℝ) : ℂ) +
        Complex.I * ((Λ (fun x ↦
          fiberInner x (s.re x) (t.im x) - fiberInner x (s.im x) (t.re x)) : ℝ) : ℂ) := rfl

theorem complexWeightedInner_ofReal {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (Λ : (M → ℝ) → ℝ) (fiberInner : ∀ x : M, V x → V x → ℝ)
    (hΛ : Λ (fun _ ↦ 0) = 0)
    (hzero_right : ∀ x v, fiberInner x v 0 = 0)
    (hzero_left : ∀ x v, fiberInner x 0 v = 0)
    (s₀ t₀ : Cₛ^∞⟮I; F, V⟯) :
    complexWeightedInner Λ fiberInner (ComplexPair.ofReal s₀) (ComplexPair.ofReal t₀) =
      ((Λ (fun x ↦ fiberInner x (s₀ x) (t₀ x)) : ℝ) : ℂ) := by
  have hre_fun : (fun x ↦ fiberInner x (s₀ x) (t₀ x) +
      fiberInner x ((0 : Cₛ^∞⟮I; F, V⟯) x) ((0 : Cₛ^∞⟮I; F, V⟯) x)) =
      fun x ↦ fiberInner x (s₀ x) (t₀ x) := by
    funext x
    change fiberInner x (s₀ x) (t₀ x) + fiberInner x 0 0 = _
    rw [hzero_left, add_zero]
  have him_fun : (fun x ↦ fiberInner x (s₀ x) ((0 : Cₛ^∞⟮I; F, V⟯) x) -
      fiberInner x ((0 : Cₛ^∞⟮I; F, V⟯) x) (t₀ x)) = fun _ ↦ 0 := by
    funext x
    change fiberInner x (s₀ x) 0 - fiberInner x 0 (t₀ x) = 0
    rw [hzero_right, hzero_left, sub_self]
  simp only [complexWeightedInner, ComplexPair.ofReal_re, ComplexPair.ofReal_im]
  rw [hre_fun, him_fun, hΛ, Complex.ofReal_zero, mul_zero, add_zero]

end AtlasIndependent

/-! ### 3. Chart Weights, Cutoffs, and Local Transition Diffeomorphisms -/

section AtlasSchwartz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M}

/-- Complexified smooth chart weight `y ↦ (A.chartWeight i y : ℂ)` as a Schwartz function. -/
def chartWeightSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    𝓢(CoordinateSpace (Module.finrank ℝ E), ℂ) :=
  ofRealBallSchwartz (A.contDiff_chartWeight i) (A.tsupport_chartWeight_subset i)

omit [T2Space M] in
@[simp]
theorem chartWeightSchwartz_apply (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartWeightSchwartz A i y = (A.chartWeight i y : ℂ) := by
  dsimp only [chartWeightSchwartz]
  exact ofRealBallSchwartz_apply _ _ y

omit [T2Space M] in
theorem hasCompactSupport_chartWeightSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    HasCompactSupport (chartWeightSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) := by
  dsimp only [chartWeightSchwartz]
  exact hasCompactSupport_ofRealBallSchwartz _ _

omit [T2Space M] in
theorem tsupport_chartWeightSchwartz_eq (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartWeightSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) =
      tsupport (A.chartWeight i) := by
  dsimp only [chartWeightSchwartz]
  exact tsupport_ofRealBallSchwartz_eq _ _

/-- A smooth compactly supported scalar cutoff `κ_i ∈ 𝓢` that equals `1` near
`tsupport (A.chartWeight i)` and has support inside `{y ∈ ball 0 (A.radius i) | η_i = 1}`. -/
def chartWeightCutSchwartz (A : FixedPtAtlas I f U) (i : Fin A.m) :
    𝓢(CoordinateSpace (Module.finrank ℝ E), ℂ) :=
  let h := exists_chartWeight_eta_cutoff A i
  ofRealBallSchwartz h.choose_spec.1 (h.choose_spec.2.2.2.trans fun _ hy ↦ hy.1)

omit [T2Space M] [IsManifold I ∞ M] in
theorem chartWeightCutSchwartz_apply (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartWeightCutSchwartz A i y = ((exists_chartWeight_eta_cutoff A i).choose y : ℂ) := by
  dsimp only [chartWeightCutSchwartz]
  exact ofRealBallSchwartz_apply _ _ y

omit [T2Space M] [IsManifold I ∞ M] in
theorem chartWeightCutSchwartz_mul_chartWeight (A : FixedPtAtlas I f U) (i : Fin A.m)
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    chartWeightCutSchwartz A i y * (A.chartWeight i y : ℂ) = (A.chartWeight i y : ℂ) := by
  rw [chartWeightCutSchwartz_apply]
  by_cases hy : A.chartWeight i y = 0
  · simp [hy]
  · have hmem : y ∈ tsupport (A.chartWeight i) := subset_tsupport _ hy
    have h1 : (exists_chartWeight_eta_cutoff A i).choose y = 1 :=
      (eventually_nhdsSet_iff_forall.mp
        (exists_chartWeight_eta_cutoff A i).choose_spec.2.2.1 y hmem).self_of_nhds
    rw [h1, Complex.ofReal_one, one_mul]

omit [T2Space M] [IsManifold I ∞ M] in
theorem tsupport_chartWeightCutSchwartz_subset (A : FixedPtAtlas I f U) (i : Fin A.m) :
    tsupport (chartWeightCutSchwartz A i : CoordinateSpace (Module.finrank ℝ E) → ℂ) ⊆
      ball 0 (A.radius i) := by
  dsimp only [chartWeightCutSchwartz]
  rw [tsupport_ofRealBallSchwartz_eq]
  exact fun y hy ↦ ((exists_chartWeight_eta_cutoff A i).choose_spec.2.2.2 hy).1

omit [CompactSpace M] [T2Space M] in
/-- Transition diffeomorphism `A.transition i j` packaged as a `LocalDiffeo`. -/
@[expose]
def chartTransitionDiffeo (A : FixedPtAtlas I f U) (i j : Fin A.m) :
    LocalDiffeo (Module.finrank ℝ E) where
  source := A.overlap i j
  target := A.overlap j i
  toFun := A.transition i j
  invFun := A.transition j i
  isOpen_source := A.isOpen_overlap i j
  isOpen_target := A.isOpen_overlap j i
  mapsTo_toFun := fun _ hy ↦ A.transition_mem_overlap hy
  mapsTo_invFun := fun _ hz ↦ A.transition_mem_overlap hz
  leftInvOn := fun _ hy ↦ A.transition_transition hy
  rightInvOn := fun _ hz ↦ A.transition_transition hz
  contDiffOn_toFun := fun _ hy ↦ (A.contDiffAt_transition hy).contDiffWithinAt
  contDiffOn_invFun := fun _ hz ↦ (A.contDiffAt_transition hz).contDiffWithinAt

omit [CompactSpace M] [T2Space M] in
@[simp]
theorem chartTransitionDiffeo_symm (A : FixedPtAtlas I f U) (i j : Fin A.m) :
    (chartTransitionDiffeo A i j).symm = chartTransitionDiffeo A j i := rfl

end AtlasSchwartz

/-! ### 4. Smooth Section Embedding and Reconstruction -/

section EmbedAndReconstruct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Complexified `L²` inner product (conjugate-linear in the first argument, linear in the second)
on `ComplexPair (Cₛ^∞⟮I; F, V⟯)` induced by `A.atlasIntegral` and `O.fiberInner`. -/
@[expose]
def complexAtlasInner (O : OrthoFrame A F V) (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) : ℂ :=
  complexWeightedInner A.atlasIntegral O.fiberInner s t

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem complexAtlasInner_def (O : OrthoFrame A F V) (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    complexAtlasInner O s t =
      ((A.atlasIntegral (fun x ↦
          O.fiberInner x (s.re x) (t.re x) + O.fiberInner x (s.im x) (t.im x)) : ℝ) : ℂ) +
        Complex.I * ((A.atlasIntegral (fun x ↦
          O.fiberInner x (s.re x) (t.im x) - O.fiberInner x (s.im x) (t.re x)) : ℝ) : ℂ) := rfl

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem complexAtlasInner_ofReal (O : OrthoFrame A F V) (s₀ t₀ : Cₛ^∞⟮I; F, V⟯) :
    complexAtlasInner O (ComplexPair.ofReal s₀) (ComplexPair.ofReal t₀) =
      ((A.atlasIntegral (fun x ↦ O.fiberInner x (s₀ x) (t₀ x)) : ℝ) : ℂ) := by
  refine complexWeightedInner_ofReal A.atlasIntegral O.fiberInner ?_ O.fiberInner_zero_right
    O.fiberInner_zero_left s₀ t₀
  rw [A.atlasIntegral_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [smul_zero, integral_zero]

/-- Smooth compactly supported coordinate representation of a complexified section weighted by a
manifold cutoff `χ` (`tsupport χ ⊆ A.dom i`) with optional `√(A.density i)` factor. -/
def chartSectionSchwartzFun (O : OrthoFrame A F V) (χ : C^∞⟮I, M; ℝ⟯)
    (useSqrt : Bool) (i : Fin A.m) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (y : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).indicator
    (fun z ↦ WithLp.toLp 2 fun a ↦
      ((χ (A.csymm i z) * (if useSqrt then Real.sqrt (A.density i z) else 1) : ℝ) : ℂ) *
        ((O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z)) : ℂ) +
          Complex.I * (O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z)) : ℂ))) y

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem chartSectionSchwartzFun_apply_ofLp (O : OrthoFrame A F V) (χ : C^∞⟮I, M; ℝ⟯)
    (useSqrt : Bool) (i : Fin A.m) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (y : CoordinateSpace (Module.finrank ℝ E)) (a : Fin (Module.finrank ℝ F)) :
    (chartSectionSchwartzFun O χ useSqrt i s y).ofLp a =
      (ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).indicator (fun z ↦
        ((χ (A.csymm i z) * (if useSqrt then Real.sqrt (A.density i z) else 1) : ℝ) : ℂ) *
          ((O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z)) : ℂ) +
            Complex.I * (O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z)) : ℂ))) y := by
  rw [chartSectionSchwartzFun]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

theorem contDiff_and_hasCompactSupport_chartSectionSchwartzFun (O : OrthoFrame A F V)
    (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯) (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (useSqrt : Bool)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    ContDiff ℝ ∞ (chartSectionSchwartzFun O χ useSqrt i s) ∧
      HasCompactSupport (chartSectionSchwartzFun O χ useSqrt i s) := by
  let K : Set (CoordinateSpace (Module.finrank ℝ E)) := A.cmap i '' tsupport (χ : M → ℝ)
  have hK_comp : IsCompact K :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((A.cmap_eq i ▸ continuousOn_centeredChart I (A.center i)).mono
        (hχ.trans (A.dom_subset_source i)))
  have hK_sub : K ⊆ ball 0 (A.radius i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact A.cmap_mem_ball_of_mem_dom (hχ hx)
  have hsupp_sub : Function.support (chartSectionSchwartzFun O χ useSqrt i s) ⊆ K := by
    intro y hy
    rw [Function.mem_support, chartSectionSchwartzFun] at hy
    by_cases hyb : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hyb] at hy
      have hχne : χ (A.csymm i y) ≠ 0 := by
        intro h0
        apply hy
        refine PiLp.ext fun a ↦ ?_
        simp [h0]
      have hy2 : y ∈ closedBall 0 (2 * A.radius i) := by
        have hr := A.radius_pos i
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hyb)
      exact ⟨A.csymm i y, subset_tsupport _ hχne, A.cmap_csymm hy2⟩
    · rw [Set.indicator_of_notMem hyb] at hy
      exact absurd rfl hy
  have hcs : HasCompactSupport (chartSectionSchwartzFun O χ useSqrt i s) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub
  have hsm : ContDiff ℝ ∞ (chartSectionSchwartzFun O χ useSqrt i s) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball 0 (A.radius i)
    · have hy2 : y ∈ ball 0 (2 * A.radius i) := by
        have hr := A.radius_pos i
        exact ball_subset_ball (by linarith) hy
      have hx_big : A.csymm i y ∈ A.bigDom i := by
        rw [A.bigDom_eq, A.csymm_eq]
        exact ⟨y, hy2, rfl⟩
      have hcs_y : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y :=
        A.csymm_eq i ▸ contMDiffAt_centeredChartSymm I isOpen_ball
          (fun _ hz ↦ A.target_subset_ball i hz) hy2
      have hχ_y : ContDiffAt ℝ ∞ (fun z ↦ χ (A.csymm i z)) y :=
        contMDiffAt_iff_contDiffAt.mp ((χ.contMDiff _).comp y hcs_y)
      have hsq_y : ContDiffAt ℝ ∞
          (fun z ↦ if useSqrt then Real.sqrt (A.density i z) else (1 : ℝ)) y := by
        cases useSqrt
        · exact contDiffAt_const
        · exact (Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hy2))).comp y
            (A.contDiffAt_density hy2)
      have hvec : ContDiffAt ℝ ∞
          (fun z ↦ WithLp.toLp 2 fun a ↦
            ((χ (A.csymm i z) * (if useSqrt then Real.sqrt (A.density i z) else 1) : ℝ) : ℂ) *
              ((O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z)) : ℂ) +
                Complex.I * (O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z)) : ℂ))) y := by
        have hpi : ContDiffAt ℝ ∞
            (fun z (a : Fin (Module.finrank ℝ F)) ↦
              ((χ (A.csymm i z) * (if useSqrt then Real.sqrt (A.density i z) else 1) : ℝ) : ℂ) *
                ((O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z)) : ℂ) +
                  Complex.I * (O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z)) : ℂ))) y := by
          rw [contDiffAt_pi]
          intro a
          have hre_y : ContDiffAt ℝ ∞
              (fun z ↦ O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z))) y :=
            contMDiffAt_iff_contDiffAt.mp
              ((O.contMDiffAt_frameCoord_section s.re hx_big a).comp y hcs_y)
          have him_y : ContDiffAt ℝ ∞
              (fun z ↦ O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z))) y :=
            contMDiffAt_iff_contDiffAt.mp
              ((O.contMDiffAt_frameCoord_section s.im hx_big a).comp y hcs_y)
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hχ_y.mul hsq_y)).mul
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hre_y).add
              (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y him_y)))
        exact (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (Module.finrank ℝ F) ↦ ℂ)).symm.contDiff.contDiffAt.comp y hpi
      have hev : chartSectionSchwartzFun O χ useSqrt i s =ᶠ[𝓝 y]
          fun z ↦ WithLp.toLp 2 fun a ↦
            ((χ (A.csymm i z) * (if useSqrt then Real.sqrt (A.density i z) else 1) : ℝ) : ℂ) *
              ((O.frameCoord i (A.csymm i z) a (s.re (A.csymm i z)) : ℂ) +
                Complex.I * (O.frameCoord i (A.csymm i z) a (s.im (A.csymm i z)) : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        rw [chartSectionSchwartzFun, Set.indicator_of_mem hz]
      exact hvec.congr_of_eventuallyEq hev
    · have hyK : y ∉ K := fun h ↦ hy (hK_sub h)
      have hev : chartSectionSchwartzFun O χ useSqrt i s =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        by_contra hne
        exact hz (hsupp_sub (Function.mem_support.mpr hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ⟨hsm, hcs⟩

/-- Cutoff chart pullback of a complexified smooth section into Schwartz space. -/
def chartPullSchwartz (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) :
    ComplexPair (Cₛ^∞⟮I; F, V⟯) →ₗ[ℂ]
      𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) where
  toFun s :=
    let h := contDiff_and_hasCompactSupport_chartSectionSchwartzFun O i χ hχ false s
    h.2.toSchwartzMap h.1
  map_add' s t := by
    ext y a
    simp only [add_apply, PiLp.add_apply, HasCompactSupport.toSchwartzMap_toFun,
      chartSectionSchwartzFun]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte,
        mul_one, ComplexPair.add_re, ComplexPair.add_im, ContMDiffSection.coe_add, Pi.add_apply,
        map_add, Complex.ofReal_add]
      ring
    · simp [Set.indicator_of_notMem hy]
  map_smul' z s := by
    ext y a
    simp only [RingHom.id_apply, smul_apply, PiLp.smul_apply,
      HasCompactSupport.toSchwartzMap_toFun, chartSectionSchwartzFun]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte,
        mul_one, ComplexPair.csmul_re, ComplexPair.csmul_im, ContMDiffSection.coe_sub,
        ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, map_sub, map_add, map_smul, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp [Set.indicator_of_notMem hy]

theorem chartPullSchwartz_apply_ofLp (O : OrthoFrame A F V) (i : Fin A.m) (χ : C^∞⟮I, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ A.dom i) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (y : CoordinateSpace (Module.finrank ℝ E)) (a : Fin (Module.finrank ℝ F)) :
    (chartPullSchwartz O i χ hχ s y).ofLp a =
      (chartPullSection O i χ hχ a s.re y : ℂ) +
        Complex.I * (chartPullSection O i χ hχ a s.im y : ℂ) := by
  have hval : (chartPullSchwartz O i χ hχ s y).ofLp a =
      (chartSectionSchwartzFun O χ false i s y).ofLp a := by
    dsimp only [chartPullSchwartz, LinearMap.coe_mk, AddHom.coe_mk]
    rw [HasCompactSupport.toSchwartzMap_toFun]
  rw [hval, chartSectionSchwartzFun, chartPullSection_apply, chartPullSection_apply]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · simp only [Set.indicator_of_mem hy, WithLp.ofLp_toLp, Bool.false_eq_true, ↓reduceIte,
      mul_one, Complex.ofReal_mul]
    ring
  · simp [Set.indicator_of_notMem hy]

/-- Smooth-section embedding into Schwartz tuples weighted by `A.chartWeight i`. -/
def chartEmbed (O : OrthoFrame A F V) :
    ComplexPair (Cₛ^∞⟮I; F, V⟯) →ₗ[ℂ]
      (Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) where
  toFun s i :=
    let h := contDiff_and_hasCompactSupport_chartSectionSchwartzFun O i (A.γ i)
      (A.dom_eq i ▸ A.tsupport_γ_subset i) true s
    h.2.toSchwartzMap h.1
  map_add' s t := by
    funext i
    ext y a
    simp only [Pi.add_apply, add_apply, PiLp.add_apply,
      HasCompactSupport.toSchwartzMap_toFun, chartSectionSchwartzFun]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, WithLp.ofLp_toLp, ↓reduceIte,
        ComplexPair.add_re, ComplexPair.add_im, ContMDiffSection.coe_add, Pi.add_apply,
        map_add, Complex.ofReal_add]
      ring
    · simp [Set.indicator_of_notMem hy]
  map_smul' z s := by
    funext i
    ext y a
    simp only [RingHom.id_apply, Pi.smul_apply, smul_apply, PiLp.smul_apply,
      HasCompactSupport.toSchwartzMap_toFun, chartSectionSchwartzFun]
    by_cases hy : y ∈ ball 0 (A.radius i)
    · simp only [Set.indicator_of_mem hy, WithLp.ofLp_toLp, ↓reduceIte,
        ComplexPair.csmul_re, ComplexPair.csmul_im, ContMDiffSection.coe_sub,
        ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, map_sub, map_add, map_smul, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_mul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp [Set.indicator_of_notMem hy]

theorem chartEmbed_apply_ofLp (O : OrthoFrame A F V) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) (a : Fin (Module.finrank ℝ F)) :
    (chartEmbed O s i y).ofLp a =
      (A.chartWeight i y : ℂ) *
        ((O.frameCoord i (A.csymm i y) a (s.re (A.csymm i y)) : ℂ) +
          Complex.I * (O.frameCoord i (A.csymm i y) a (s.im (A.csymm i y)) : ℂ)) := by
  have hval : (chartEmbed O s i y).ofLp a =
      (chartSectionSchwartzFun O (A.γ i) true i s y).ofLp a := by
    dsimp only [chartEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    rw [HasCompactSupport.toSchwartzMap_toFun]
  rw [hval, chartSectionSchwartzFun, A.chartWeight_def]
  by_cases hy : y ∈ ball 0 (A.radius i)
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- Smooth-section embedding into `ChartSobolev` of integer order `k`. -/
@[expose]
def chartEmbedSobolev (O : OrthoFrame A F V) (k : ℤ) :
    ComplexPair (Cₛ^∞⟮I; F, V⟯) →ₗ[ℂ]
      ChartSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k :=
  (chartSchwartzToSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k).comp (chartEmbed O)

theorem chartEmbedSobolev_apply (O : OrthoFrame A F V) (k : ℤ)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartEmbedSobolev O k s =
      chartSchwartzToSobolev (Module.finrank ℝ E) (Module.finrank ℝ F) A.m k
        (chartEmbed O s) := rfl

@[simp]
theorem chartInclusion_chartEmbedSobolev (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    chartInclusion (Module.finrank ℝ E) (Module.finrank ℝ F) A.m hk (chartEmbedSobolev O k₂ s) =
      chartEmbedSobolev O k₁ s :=
  chartInclusion_chartSchwartzToSobolev _ _ _ hk (chartEmbed O s)

/-- `chartEmbedSobolev O 0` is an isometry from `complexAtlasInner O` into `ChartSobolev ... 0`. -/
theorem inner_chartEmbedSobolev_zero (O : OrthoFrame A F V) (s t : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    inner ℂ (chartEmbedSobolev O 0 s) (chartEmbedSobolev O 0 t) = complexAtlasInner O s t := by
  rw [chartEmbedSobolev, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_chartSchwartzToSobolev_zero]
  have hchart (i : Fin A.m) :
      ∫ y, inner ℂ (chartEmbed O s i y) (chartEmbed O t i y) =
        ((∫ y in ball 0 (A.radius i), ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
          (O.fiberInner (A.csymm i y) (s.re (A.csymm i y)) (t.re (A.csymm i y)) +
            O.fiberInner (A.csymm i y) (s.im (A.csymm i y)) (t.im (A.csymm i y))) : ℝ) : ℂ) +
        Complex.I * ((∫ y in ball 0 (A.radius i), ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
          (O.fiberInner (A.csymm i y) (s.re (A.csymm i y)) (t.im (A.csymm i y)) -
            O.fiberInner (A.csymm i y) (s.im (A.csymm i y)) (t.re (A.csymm i y))) : ℝ) : ℂ) := by
    have hpt : ∀ y, inner ℂ (chartEmbed O s i y) (chartEmbed O t i y) =
        (ball 0 (A.radius i)).indicator (fun z ↦
          ((((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
            (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.re (A.csymm i z)) +
              O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.im (A.csymm i z))) : ℝ) : ℂ) +
          Complex.I * ((((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
            (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.im (A.csymm i z)) -
              O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.re (A.csymm i z))) : ℝ) : ℂ))
          y := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases hy : y ∈ ball 0 (A.radius i)
      · rw [Set.indicator_of_mem hy]
        have hx : A.csymm i y ∈ A.bigDom i := by
          have hr := A.radius_pos i
          rw [A.bigDom_eq, A.csymm_eq]
          exact ⟨y, ball_subset_ball (by linarith) hy, rfl⟩
        have hterm (a : Fin (Module.finrank ℝ F)) :
            star ((chartEmbed O s i y).ofLp a) * (chartEmbed O t i y).ofLp a =
              (((A.chartWeight i y) ^ 2 *
                (O.frameCoord i (A.csymm i y) a (s.re (A.csymm i y)) *
                  O.frameCoord i (A.csymm i y) a (t.re (A.csymm i y)) +
                O.frameCoord i (A.csymm i y) a (s.im (A.csymm i y)) *
                  O.frameCoord i (A.csymm i y) a (t.im (A.csymm i y))) : ℝ) : ℂ) +
              Complex.I * (((A.chartWeight i y) ^ 2 *
                (O.frameCoord i (A.csymm i y) a (s.re (A.csymm i y)) *
                  O.frameCoord i (A.csymm i y) a (t.im (A.csymm i y)) -
                O.frameCoord i (A.csymm i y) a (s.im (A.csymm i y)) *
                  O.frameCoord i (A.csymm i y) a (t.re (A.csymm i y))) : ℝ) : ℂ) := by
          rw [chartEmbed_apply_ofLp, chartEmbed_apply_ofLp]
          simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
            Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
          ring_nf
          simp only [Complex.I_sq]
          ring
        have hsum : ∑ a : Fin (Module.finrank ℝ F),
            (chartEmbed O t i y).ofLp a * star ((chartEmbed O s i y).ofLp a) =
            ∑ a : Fin (Module.finrank ℝ F),
              star ((chartEmbed O s i y).ofLp a) * (chartEmbed O t i y).ofLp a :=
          Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        simp only [Pi.star_apply, smul_eq_mul]
        rw [hsum]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
          ← Finset.mul_sum, A.chartWeight_sq i hy]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← O.fiberInner_eq_sum_frameCoord hx]
      · rw [Set.indicator_of_notMem hy]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [chartEmbed_apply_ofLp, A.chartWeight_def, Set.indicator_of_notMem hy]
        simp
    have hint : Integrable (fun y ↦ inner ℂ (chartEmbed O s i y) (chartEmbed O t i y)) := by
      refine (L2.integrable_inner (𝕜 := ℂ) ((chartEmbed O s i).toLp 2)
        ((chartEmbed O t i).toLp 2)).congr ?_
      filter_upwards [(chartEmbed O s i).coeFn_toLp 2 volume,
        (chartEmbed O t i).coeFn_toLp 2 volume] with y hs ht
      rw [hs, ht]
    have hre_int : IntegrableOn (fun z ↦ ((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
        (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.re (A.csymm i z)) +
          O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.im (A.csymm i z))))
        (ball 0 (A.radius i)) := by
      have h1 : Integrable (fun y ↦ (inner ℂ (chartEmbed O s i y) (chartEmbed O t i y)).re) :=
        Complex.reCLM.integrable_comp hint
      refine (h1.integrableOn (s := ball 0 (A.radius i))).congr_fun (fun z hz ↦ ?_)
        measurableSet_ball
      dsimp only
      rw [hpt z, Set.indicator_of_mem hz]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
    have him_int : IntegrableOn (fun z ↦ ((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
        (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.im (A.csymm i z)) -
          O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.re (A.csymm i z))))
        (ball 0 (A.radius i)) := by
      have h1 : Integrable (fun y ↦ (inner ℂ (chartEmbed O s i y) (chartEmbed O t i y)).im) :=
        Complex.imCLM.integrable_comp hint
      refine (h1.integrableOn (s := ball 0 (A.radius i))).congr_fun (fun z hz ↦ ?_)
        measurableSet_ball
      dsimp only
      rw [hpt z, Set.indicator_of_mem hz]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hre_c : IntegrableOn (fun z ↦ ((((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
        (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.re (A.csymm i z)) +
          O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.im (A.csymm i z))) : ℝ) : ℂ))
        (ball 0 (A.radius i)) :=
      Complex.ofRealCLM.integrable_comp hre_int
    have him_c : IntegrableOn (fun z ↦ ((((A.γ i (A.csymm i z)) ^ 2 * A.density i z) •
        (O.fiberInner (A.csymm i z) (s.re (A.csymm i z)) (t.im (A.csymm i z)) -
          O.fiberInner (A.csymm i z) (s.im (A.csymm i z)) (t.re (A.csymm i z))) : ℝ) : ℂ))
        (ball 0 (A.radius i)) :=
      Complex.ofRealCLM.integrable_comp him_int
    rw [integral_congr_ae (.of_forall hpt), integral_indicator measurableSet_ball,
      integral_add hre_c (him_c.const_mul Complex.I), integral_const_mul]
    congr 1
    · simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hre_int
    · congr 1
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm him_int
  simp_rw [hchart, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [complexAtlasInner, complexWeightedInner, A.atlasIntegral_def, A.atlasIntegral_def]

/-- Smooth real-section builder for a single chart `j` from a Schwartz function `u` via `.re` or
`.im`. -/
def sectionOfChartComp (O : OrthoFrame A F V) (j : Fin A.m) (takeIm : Bool)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E), EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    Cₛ^∞⟮I; F, V⟯ :=
  let c : Fin (Module.finrank ℝ F) → M → ℝ := fun a x ↦
    (A.dom j).indicator (fun z ↦
      (A.γ j z / Real.sqrt (A.density j (A.cmap j z))) *
        (if takeIm then ((u (A.cmap j z)).ofLp a).im else ((u (A.cmap j z)).ofLp a).re)) x
  have hsupp : ∀ a, tsupport (c a) ⊆ A.dom j := fun a ↦ by
    refine (closure_mono ?_).trans (A.dom_eq j ▸ A.tsupport_γ_subset j)
    intro x hx
    rw [Function.mem_support] at hx ⊢
    dsimp only [c] at hx
    by_cases hxd : x ∈ A.dom j
    · rw [Set.indicator_of_mem hxd] at hx
      intro h0
      apply hx
      simp [h0]
    · rw [Set.indicator_of_notMem hxd] at hx
      exact absurd rfl hx
  have hsm : ∀ a, ∀ x ∈ A.bigDom j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c a) x := fun a x hx ↦ by
    by_cases hxd : x ∈ A.dom j
    · have hcm : ContMDiffAt I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ (A.cmap j) x :=
        A.cmap_eq j ▸ contMDiffAt_centeredChart I (A.bigDom_subset_source j hx)
      have hy : A.cmap j x ∈ ball 0 (2 * A.radius j) := A.cmap_mem_ball_of_mem_bigDom hx
      have hsq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ Real.sqrt (A.density j (A.cmap j z))) x :=
        (contMDiffAt_iff_contDiffAt.mpr
          ((Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hy))).comp _
            (A.contDiffAt_density hy))).comp x hcm
      have hsq_ne : Real.sqrt (A.density j (A.cmap j x)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (A.density_pos hy))
      have hinv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ (Real.sqrt (A.density j (A.cmap j z)))⁻¹) x :=
        (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_inv ℝ hsq_ne)).comp x hsq
      have hcoord_cd : ContDiff ℝ ∞
          (fun y : CoordinateSpace (Module.finrank ℝ E) ↦
            if takeIm then ((u y).ofLp a).im else ((u y).ofLp a).re) := by
        let projCLM := (EuclideanSpace.proj a :
          EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ] ℂ).restrictScalars ℝ
        have hproj : ContDiff ℝ ∞
            (fun y : CoordinateSpace (Module.finrank ℝ E) ↦ (u y).ofLp a) :=
          projCLM.contDiff.comp (u.smooth ⊤)
        cases takeIm
        · exact Complex.reCLM.contDiff.comp hproj
        · exact Complex.imCLM.contDiff.comp hproj
      have hu_x : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ if takeIm then ((u (A.cmap j z)).ofLp a).im
            else ((u (A.cmap j z)).ofLp a).re) x :=
        (contMDiffAt_iff_contDiffAt.mpr hcoord_cd.contDiffAt).comp x hcm
      have hev : c a =ᶠ[𝓝 x] fun z ↦
          (A.γ j z * (Real.sqrt (A.density j (A.cmap j z)))⁻¹) *
            (if takeIm then ((u (A.cmap j z)).ofLp a).im else ((u (A.cmap j z)).ofLp a).re) := by
        filter_upwards [(A.isOpen_dom j).mem_nhds hxd] with z hz
        dsimp only [c]
        rw [Set.indicator_of_mem hz, div_eq_mul_inv]
      exact ((((A.γ j).contMDiff x).mul hinv).mul hu_x).congr_of_eventuallyEq hev
    · have hnot : x ∉ tsupport (A.γ j : M → ℝ) := fun h ↦
        hxd (A.dom_eq j ▸ A.tsupport_γ_subset j h)
      have hev : c a =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        dsimp only [c]
        by_cases hzd : z ∈ A.dom j
        · rw [Set.indicator_of_mem hzd, show A.γ j z = 0 from hz, zero_div, zero_mul]
        · rw [Set.indicator_of_notMem hzd]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  ⟨fun x ↦ ∑ a : Fin (Module.finrank ℝ F), c a x • O.frame j x a,
    O.contMDiff_section_of_frameCoords hsm hsupp⟩

/-- Reconstruct a global smooth complexified section from a tuple of chart Schwartz functions. -/
def sectionOfTuple (O : OrthoFrame A F V) :
    (Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) →ₗ[ℂ]
      ComplexPair (Cₛ^∞⟮I; F, V⟯) where
  toFun u := ⟨∑ j : Fin A.m, sectionOfChartComp O j false (u j),
    ∑ j : Fin A.m, sectionOfChartComp O j true (u j)⟩
  map_add' u v := by
    refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
    · simp only [ComplexPair.add_re, ContMDiffSection.coe_add, Pi.add_apply,
        ContMDiffSection.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∑ a, _ • O.frame j x a) = (∑ a, _ • O.frame j x a) + (∑ a, _ • O.frame j x a)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← add_smul]
      congr 1
      by_cases hxd : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hxd, Bool.false_eq_true, ↓reduceIte,
          add_apply, PiLp.add_apply, Complex.add_re, mul_add]
      · simp [Set.indicator_of_notMem hxd]
    · simp only [ComplexPair.add_im, ContMDiffSection.coe_add, Pi.add_apply,
        ContMDiffSection.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∑ a, _ • O.frame j x a) = (∑ a, _ • O.frame j x a) + (∑ a, _ • O.frame j x a)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← add_smul]
      congr 1
      by_cases hxd : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hxd, ↓reduceIte,
          add_apply, PiLp.add_apply, Complex.add_im, mul_add]
      · simp [Set.indicator_of_notMem hxd]
  map_smul' z u := by
    refine ComplexPair.ext (ContMDiffSection.ext fun x ↦ ?_) (ContMDiffSection.ext fun x ↦ ?_)
    · simp only [RingHom.id_apply, ComplexPair.csmul_re, ContMDiffSection.coe_sub,
        ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply, ContMDiffSection.sum_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∑ a, _ • O.frame j x a) =
        z.re • (∑ a, _ • O.frame j x a) - z.im • (∑ a, _ • O.frame j x a)
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, smul_smul, ← sub_smul]
      congr 1
      by_cases hxd : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hxd, Bool.false_eq_true, ↓reduceIte,
          smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re]
        ring
      · simp [Set.indicator_of_notMem hxd]
    · simp only [RingHom.id_apply, ComplexPair.csmul_im, ContMDiffSection.coe_add,
        ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply, ContMDiffSection.sum_apply,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (∑ a, _ • O.frame j x a) =
        z.re • (∑ a, _ • O.frame j x a) + z.im • (∑ a, _ • O.frame j x a)
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      by_cases hxd : x ∈ A.dom j
      · simp only [Set.indicator_of_mem hxd, Bool.false_eq_true, ↓reduceIte,
          smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_im]
        ring
      · simp [Set.indicator_of_notMem hxd]

omit [CompactSpace M] [T2Space M] in
theorem sectionOfTuple_re_apply (O : OrthoFrame A F V)
    (u : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) (x : M) :
    (sectionOfTuple O u).re x =
      ∑ j : Fin A.m, ∑ b : Fin (Module.finrank ℝ F),
        (A.dom j).indicator (fun z ↦
          (A.γ j z / Real.sqrt (A.density j (A.cmap j z))) *
            ((u j (A.cmap j z)).ofLp b).re) x • O.frame j x b := by
  dsimp only [sectionOfTuple, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContMDiffSection.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (∑ b, (A.dom j).indicator _ x • O.frame j x b) = _
  simp only [Bool.false_eq_true, ↓reduceIte]

omit [CompactSpace M] [T2Space M] in
theorem sectionOfTuple_im_apply (O : OrthoFrame A F V)
    (u : Fin A.m → 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) (x : M) :
    (sectionOfTuple O u).im x =
      ∑ j : Fin A.m, ∑ b : Fin (Module.finrank ℝ F),
        (A.dom j).indicator (fun z ↦
          (A.γ j z / Real.sqrt (A.density j (A.cmap j z))) *
            ((u j (A.cmap j z)).ofLp b).im) x • O.frame j x b := by
  dsimp only [sectionOfTuple, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContMDiffSection.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (∑ b, (A.dom j).indicator _ x • O.frame j x b) = _
  simp only [↓reduceIte]

/-- `sectionOfTuple O` is a left inverse to `chartEmbed O`. -/
theorem sectionOfTuple_chartEmbed (O : OrthoFrame A F V) (s : ComplexPair (Cₛ^∞⟮I; F, V⟯)) :
    sectionOfTuple O (chartEmbed O s) = s := by
  have hcomp (takeIm : Bool) :
      (∑ j : Fin A.m, sectionOfChartComp O j takeIm (chartEmbed O s j)) =
        if takeIm then s.im else s.re := by
    ext x
    rw [ContMDiffSection.sum_apply]
    have hterm (j : Fin A.m) :
        (sectionOfChartComp O j takeIm (chartEmbed O s j)) x =
          (A.γ j x) ^ 2 • (if takeIm then s.im x else s.re x) := by
      change (∑ a : Fin (Module.finrank ℝ F), _ • O.frame j x a) = _
      by_cases hxd : x ∈ A.dom j
      · have hyb : A.cmap j x ∈ ball 0 (A.radius j) := A.cmap_mem_ball_of_mem_dom hxd
        have hy2 : A.cmap j x ∈ ball 0 (2 * A.radius j) :=
          A.cmap_mem_ball_of_mem_bigDom (A.dom_subset_bigDom j hxd)
        have hcs : A.csymm j (A.cmap j x) = x :=
          A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hxd))
        have hsq_ne : Real.sqrt (A.density j (A.cmap j x)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (A.density_pos hy2))
        have hcoeff (a : Fin (Module.finrank ℝ F)) :
            (A.dom j).indicator (fun z ↦
              (A.γ j z / Real.sqrt (A.density j (A.cmap j z))) *
                (if takeIm then ((chartEmbed O s j (A.cmap j z)).ofLp a).im
                  else ((chartEmbed O s j (A.cmap j z)).ofLp a).re)) x =
              (A.γ j x) ^ 2 * O.frameCoord j x a (if takeIm then s.im x else s.re x) := by
          rw [Set.indicator_of_mem hxd, chartEmbed_apply_ofLp, A.chartWeight_def,
            Set.indicator_of_mem hyb, hcs]
          cases takeIm
          · simp only [Bool.false_eq_true, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
              add_zero, mul_zero]
            field_simp [hsq_ne]
          · simp only [↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero]
            field_simp [hsq_ne]
        simp_rw [hcoeff, mul_smul, ← Finset.smul_sum,
          O.sum_frameCoord_smul_frame (A.dom_subset_bigDom j hxd)]
      · have hγ0 : A.γ j x = 0 := A.γ_eq_zero_of_not_mem_dom hxd
        simp [Set.indicator_of_notMem hxd, hγ0]
    simp_rw [hterm, ← Finset.sum_smul, A.sum_γ_sq, one_smul]
    cases takeIm <;> rfl
  refine ComplexPair.ext ?_ ?_
  · exact hcomp false
  · exact hcomp true

theorem chartEmbed_injective (O : OrthoFrame A F V) : Function.Injective (chartEmbed O) :=
  Function.LeftInverse.injective (sectionOfTuple_chartEmbed O)

theorem chartEmbedSobolev_injective (O : OrthoFrame A F V) (k : ℤ) :
    Function.Injective (chartEmbedSobolev O k) := by
  intro s t hst
  apply chartEmbed_injective O
  funext i
  have hi := congrArg (fun w ↦ (w.ofLp i).toDistr) hst
  simp only [chartEmbedSobolev, LinearMap.comp_apply, chartSchwartzToSobolev_apply_ofLp,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM] at hi
  have hae : ((chartEmbed O s i).toLp 2 :
      CoordinateSpace (Module.finrank ℝ E) → EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) =ᵐ[volume]
      chartEmbed O t i := by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq ((chartEmbed O s i).toLp 2)
      (chartEmbed O t i).continuous.locallyIntegrable fun ψ ↦ ?_
    rw [MeasureTheory.Lp.toTemperedDistribution_toLp_eq, hi,
      ← MeasureTheory.Lp.toTemperedDistribution_toLp_eq (p := 2),
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(chartEmbed O t i).coeFn_toLp 2 volume] with y hy
    rw [hy]
  have hae2 : (chartEmbed O s i : CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) =ᵐ[volume] chartEmbed O t i :=
    ((chartEmbed O s i).coeFn_toLp 2 volume).symm.trans hae
  exact SchwartzMap.ext (congrFun
    (((chartEmbed O s i).continuous.ae_eq_iff_eq volume (chartEmbed O t i).continuous).mp hae2))

end EmbedAndReconstruct

end PaperLib
