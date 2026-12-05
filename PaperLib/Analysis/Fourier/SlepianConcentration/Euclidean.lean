module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.SlepianConcentration.Kernels
public import PaperLib.Analysis.Fourier.SlepianConcentration.ProjectionPair
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt

import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Euclidean Spatio-Spectral Slepian Subspaces, Integral Operators, and Fourier Duality

On a finite-dimensional Borel real inner product space `E` with Lebesgue measure `volume`, this
module realizes the spatial truncation subspace `slepianSpaceSubspace R` and angular-frequency
band-limited subspace `slepianFreqSubspace K` in `Lp ℂ 2 (volume : Measure E)` via
`MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ`, and develops the Hilbert–Schmidt spectral and
integral-operator theory of `slepianEuclideanOp R K`:

1. Closedness, orthogonal projections, indicator action, the restriction linear isometry
   `slepianSpaceEquivRestrict`, and Plancherel conjugation of
   `(slepianFreqSubspace K).starProjection`.
2. For finite-volume measurable `R, K`: Hilbert–Schmidt integral realization of
   `ℱ_B ∘ P_{V_K} ∘ P_{U_R}`, compactness, exact squared Hilbert–Schmidt norms, a.e. integral
   action via `slepianFreqKernel K`, unitary equivalence of `slepianRestrict` with
   `hilbertSchmidtIntegralCLM` on `Lp ℂ 2 (volume.restrict R)`, countable eigenbases, and linear
   and quadratic eigenvalue trace identities.
3. Fourier intertwining `ℱ_B ∘ B_{R, K} = A_{K, -R} ∘ ℱ_B`, `LinearIsometryEquiv` between positive
   `μ`-eigenspaces (`0 < μ`) of the spatial and spectral integral operators, four-way complex
   `finrank` equality, and positive-eigenvalue non-vacuity witnesses.

## Main declarations

* `MeasureTheory.slepianSpaceSubspace`, `MeasureTheory.isClosed_slepianSpaceSubspace`,
  `MeasureTheory.coeFn_starProjection_slepianSpaceSubspace`,
  `MeasureTheory.slepianSpaceEquivRestrict`, `MeasureTheory.slepianFreqSubspace`,
  `MeasureTheory.isClosed_slepianFreqSubspace`, `MeasureTheory.starProjection_slepianFreqSubspace`,
  `MeasureTheory.slepianEuclideanOp`.
* `MeasureTheory.slepianFourierKernel`, `MeasureTheory.memLp_slepianFourierKernel`,
  `MeasureTheory.bochnerPlancherelEquiv_comp_starProjection_eq_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.isCompactOperator_slepianFreq_comp_space`,
  `MeasureTheory.sq_hilbertSchmidtNorm_slepianFreq_comp_space`,
  `MeasureTheory.isCompactOperator_slepianEuclideanOp`,
  `MeasureTheory.coeFn_starProjection_slepianFreq_comp_space`,
  `MeasureTheory.coeFn_slepianEuclideanOp`,
  `MeasureTheory.slepianSpaceEquivRestrict_conj_slepianRestrict`,
  `MeasureTheory.sq_hilbertSchmidtNorm_slepianEuclideanOp`,
  `MeasureTheory.exists_countable_hilbertBasis_slepianEuclideanOp`,
  `MeasureTheory.summable_and_tsum_eq_of_slepianEuclideanOp`,
  `MeasureTheory.summable_sq_and_tsum_sq_eq_of_slepianEuclideanOp`.
* `MeasureTheory.slepianFreqKernel_neg`, `MeasureTheory.memLp_slepianSpaceKernel`,
  `MeasureTheory.bochnerPlancherelEquiv_comp_slepianOp_eq`,
  `MeasureTheory.slepianEuclideanEigenspaceEquiv`,
  `MeasureTheory.finrank_slepianEigenspace_duality`,
  `MeasureTheory.slepianEuclideanOp_ne_zero_and_exists_pos_eigenvalue`,
  `MeasureTheory.slepianEuclideanOp_Icc_ne_zero_and_exists_pos_eigenvalue`.
-/

public section
noncomputable section

open Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise Real symmDiff Topology

namespace MeasureTheory

section AbstractHelpers

private theorem starProjection_eq_of_mem_of_sub_mem_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    {x u : H} (hu : u ∈ U) (horth : x - u ∈ Uᗮ) : U.starProjection x = u := by
  rw [show x = u + (x - u) from (add_sub_cancel u x).symm, map_add,
    Submodule.starProjection_eq_self_iff.2 hu, U.starProjection_apply_eq_zero_iff.2 horth, add_zero]

private theorem comp_starProjection_of_map_mem_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U W : Submodule ℂ H} [U.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (Φ : H ≃ₗᵢ[ℂ] H) (hmem : ∀ x : H, Φ x ∈ W ↔ x ∈ U) :
    Φ.toLinearIsometry.toContinuousLinearMap.comp U.starProjection =
      W.starProjection.comp Φ.toLinearIsometry.toContinuousLinearMap := by
  ext1 x; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]; symm
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal W
    ((hmem _).2 (U.starProjection_apply_mem x)) ((Submodule.mem_orthogonal' _ _).2 fun w hw ↦ ?_)
  have hv : Φ.symm w ∈ U := (hmem (Φ.symm w)).1 (by rwa [Φ.apply_symm_apply])
  rw [show w = Φ (Φ.symm w) from (Φ.apply_symm_apply w).symm, ← map_sub, Φ.inner_map_map]
  exact (Submodule.mem_orthogonal' U _).1 (U.sub_starProjection_mem_orthogonal x) _ hv

private def slepianRestrictTargetEigenspaceEquiv {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {U V : Submodule ℂ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (e : ↥U ≃ₗᵢ[ℂ] Y) {T : Y →L[ℂ] Y} (hconj : ∀ u : U, e (U.slepianRestrict V u) = T (e u))
    (μ : ℝ) : ↥(U.slepianEigenspace V μ) ≃ₗᵢ[ℂ]
      ↥(Module.End.eigenspace (T : Module.End ℂ Y) (μ : ℂ)) where
  toFun u := ⟨e u.1, Module.End.mem_eigenspace_iff.2 <| by
    have hu : U.slepianRestrict V u.1 = (μ : ℂ) • u.1 := Subtype.ext <| by
      change ((U.slepianRestrict V u.1 : U) : H) = (μ : ℂ) • (u.1 : H)
      rw [Submodule.coe_slepianRestrict_apply]; exact (U.mem_slepianEigenspace V).1 u.2
    change T (e u.1) = (μ : ℂ) • e u.1; rw [← hconj u.1, hu, e.map_smul]⟩
  map_add' u₁ u₂ := Subtype.ext (e.map_add u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (e.map_smul c u.1)
  invFun y := ⟨e.symm y.1, (U.mem_slepianEigenspace V).2 <| by
    have hy : T y.1 = (μ : ℂ) • y.1 := Module.End.mem_eigenspace_iff.1 y.2
    have h1 : U.slepianRestrict V (e.symm y.1) = (μ : ℂ) • e.symm y.1 := e.injective <| by
      rw [hconj, e.map_smul, e.apply_symm_apply, hy]
    have h2 := congrArg Subtype.val h1
    rwa [Submodule.coe_slepianRestrict_apply] at h2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  norm_map' u := e.norm_map u.1

private theorem countable_of_orthonormal_of_separable {H ι : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij, map_zero]; ring
  have hnorm : 1 ≤ ‖v i - v j‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by linarith)
  rw [dist_eq_norm]; linarith

end AbstractHelpers

/-! ### Section 1: Spatial Truncation and Frequency Band-Limited Subspaces -/

section Subspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_indicator_two {s : Set E} (hs : MeasurableSet s) {g : E → ℂ}
    (hg : MemLp g 2 (volume : Measure E)) : MemLp (s.indicator g) 2 (volume : Measure E) :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (hg.restrict s)

/-- The **spatial concentration subspace** $U_R \le L^2(E, \mathbb{C})$ consisting of classes in
`Lp ℂ 2 (volume : Measure E)` that vanish almost everywhere outside `R`. -/
def slepianSpaceSubspace (R : Set E) : Submodule ℂ (Lp ℂ 2 (volume : Measure E)) where
  carrier := {f : Lp ℂ 2 (volume : Measure E) | ∀ᵐ x ∂volume, x ∉ R → f x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂volume, x ∉ R → (0 : Lp ℂ 2 volume) x = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx _; rw [hx, Pi.zero_apply]
  add_mem' {f g} hf hg := by
    have hf' : ∀ᵐ x ∂volume, x ∉ R → f x = 0 := hf
    have hg' : ∀ᵐ x ∂volume, x ∉ R → g x = 0 := hg
    change ∀ᵐ x ∂volume, x ∉ R → (f + g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf', hg'] with x hadd hfx hgx hxR
    rw [hadd, Pi.add_apply, hfx hxR, hgx hxR, add_zero]
  smul_mem' c {f} hf := by
    have hf' : ∀ᵐ x ∂volume, x ∉ R → f x = 0 := hf
    change ∀ᵐ x ∂volume, x ∉ R → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf'] with x hsmul hfx hxR
    rw [hsmul, Pi.smul_apply, hfx hxR, smul_zero]

/-- Definitional unfolding of `MeasureTheory.slepianSpaceSubspace`. -/
theorem slepianSpaceSubspace_def (R : Set E) :
    (slepianSpaceSubspace R : Set (Lp ℂ 2 (volume : Measure E))) =
      {f : Lp ℂ 2 (volume : Measure E) | ∀ᵐ x ∂volume, x ∉ R → f x = 0} := by
  unfold slepianSpaceSubspace; rfl

@[simp, grind =]
theorem mem_slepianSpaceSubspace_iff {R : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    f ∈ slepianSpaceSubspace R ↔ ∀ᵐ x ∂volume, x ∉ R → f x = 0 := by
  rw [← SetLike.mem_coe, slepianSpaceSubspace_def, Set.mem_ofPred_eq]

@[simp, grind =]
theorem slepianSpaceSubspace_empty : slepianSpaceSubspace (∅ : Set E) = ⊥ := by
  ext f; rw [mem_slepianSpaceSubspace_iff, Submodule.mem_bot, Lp.ext_iff]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hfx h0
    rw [hfx (Set.notMem_empty x), h0, Pi.zero_apply]
  · filter_upwards [hf, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hfx h0 _
    rw [hfx, h0, Pi.zero_apply]

@[simp, grind =]
theorem slepianSpaceSubspace_univ : slepianSpaceSubspace (Set.univ : Set E) = ⊤ := by ext f; simp

/-- `slepianSpaceSubspace R` is a topologically closed linear subspace of `Lp ℂ 2 volume`. -/
theorem isClosed_slepianSpaceSubspace (R : Set E) :
    IsClosed (slepianSpaceSubspace R : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [← isSeqClosed_iff_isClosed]; intro u f hu h_tendsto
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  rw [SetLike.mem_coe, mem_slepianSpaceSubspace_iff]
  filter_upwards [ae_all_iff.2 fun k ↦ mem_slepianSpaceSubspace_iff.1 (hu (φ k)), hφ]
    with x hx hlim hxR
  rw [show (fun k : ℕ ↦ u (φ k) x) = fun _ ↦ 0 from funext fun k ↦ hx k hxR] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- `↥(slepianSpaceSubspace R)` is a complete Hilbert space. -/
instance instCompleteSpaceSlepianSpaceSubspace (R : Set E) :
    CompleteSpace ↥(slepianSpaceSubspace R) :=
  (isClosed_slepianSpaceSubspace R).isComplete.completeSpace_coe

/-- Every `slepianSpaceSubspace R` admits an orthogonal projection on `Lp ℂ 2 volume`. -/
instance instHasOrthogonalProjectionSlepianSpaceSubspace (R : Set E) :
    (slepianSpaceSubspace R).HasOrthogonalProjection := .ofCompleteSpace _

private theorem indicator_ae_eq_self_of_mem_slepianSpaceSubspace {R : Set E}
    {f : Lp ℂ 2 (volume : Measure E)} (hf : f ∈ slepianSpaceSubspace R) :
    R.indicator (f : E → ℂ) =ᵐ[volume] f := by
  filter_upwards [mem_slepianSpaceSubspace_iff.1 hf] with x hx
  by_cases hxR : x ∈ R <;> simp [hxR, hx]

/-- For measurable `R`, the orthogonal projection onto `slepianSpaceSubspace R` acts almost
everywhere by pointwise multiplication with the indicator of `R`. -/
theorem coeFn_starProjection_slepianSpaceSubspace {R : Set E} (hR : MeasurableSet R)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ((slepianSpaceSubspace R).starProjection f : E → ℂ) =ᵐ[volume] R.indicator f := by
  have hm := memLp_indicator_two hR (Lp.memLp f)
  set p : Lp ℂ 2 (volume : Measure E) := hm.toLp (R.indicator f)
  have hp_mem : p ∈ slepianSpaceSubspace R := by
    rw [mem_slepianSpaceSubspace_iff]
    filter_upwards [hm.coeFn_toLp] with x hx hxR; rw [hx, indicator_of_notMem hxR]
  have hfp_orth : f - p ∈ (slepianSpaceSubspace R)ᗮ :=
    (Submodule.mem_orthogonal' _ _).2 fun u hu ↦ by
      rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [mem_slepianSpaceSubspace_iff.1 hu, Lp.coeFn_sub f p, hm.coeFn_toLp]
        with x hux hsub hp_ae
      rw [Pi.zero_apply, hsub, Pi.sub_apply, hp_ae]
      by_cases hxR : x ∈ R
      · rw [indicator_of_mem hxR, sub_self, inner_zero_left]
      · rw [hux hxR, inner_zero_right]
  rw [starProjection_eq_of_mem_of_sub_mem_orthogonal (slepianSpaceSubspace R) hp_mem hfp_orth]
  exact hm.coeFn_toLp

/-- **Spatial restriction linear isometry equivalence** identifying `↥(slepianSpaceSubspace R)`
with `Lp ℂ 2 (volume.restrict R)` for any measurable set `R : Set E`. -/
def slepianSpaceEquivRestrict {R : Set E} (hR : MeasurableSet R) :
    ↥(slepianSpaceSubspace R) ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure E).restrict R) where
  toFun u := LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 R (u : Lp ℂ 2 (volume : Measure E))
  map_add' u₁ u₂ := map_add _ u₁.1 u₂.1
  map_smul' c u := map_smul _ c u.1
  invFun g :=
    ⟨((memLp_indicator_iff_restrict hR.nullMeasurableSet).2 (Lp.memLp g)).toLp (R.indicator g), by
      rw [mem_slepianSpaceSubspace_iff]
      filter_upwards [((memLp_indicator_iff_restrict hR.nullMeasurableSet).2
        (Lp.memLp g)).coeFn_toLp] with x hx hxR; rw [hx, indicator_of_notMem hxR]⟩
  left_inv u := Subtype.ext <| Lp.ext <|
    ((((memLp_indicator_iff_restrict hR.nullMeasurableSet).2
      (Lp.memLp (LpToLpRestrictCLM E ℂ ℂ volume 2 R u.1))).coeFn_toLp).trans
      ((ae_eq_restrict_iff_indicator_ae_eq hR).1 (LpToLpRestrictCLM_coeFn ℂ R u.1))).trans
      (indicator_ae_eq_self_of_mem_slepianSpaceSubspace u.2)
  right_inv g := Lp.ext <| by
    set h_ind := ((memLp_indicator_iff_restrict hR.nullMeasurableSet).2 (Lp.memLp g)).toLp
      (R.indicator g)
    have h1 : (LpToLpRestrictCLM E ℂ ℂ volume 2 R h_ind : E → ℂ) =ᵐ[volume.restrict R] h_ind :=
      LpToLpRestrictCLM_coeFn ℂ R h_ind
    have h2 : (h_ind : E → ℂ) =ᵐ[volume.restrict R] R.indicator g := ae_restrict_of_ae (s := R)
      (((memLp_indicator_iff_restrict hR.nullMeasurableSet).2 (Lp.memLp g)).coeFn_toLp)
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.trans h1 h2)
      (indicator_ae_eq_restrict hR.nullMeasurableSet)
  norm_map' u := by
    change ‖LpToLpRestrictCLM E ℂ ℂ volume 2 R u.1‖ = ‖u.1‖; rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ R u.1),
      ← eLpNorm_indicator_eq_eLpNorm_restrict hR.nullMeasurableSet,
      eLpNorm_congr_ae (indicator_ae_eq_self_of_mem_slepianSpaceSubspace u.2)]

/-- Definitional unfolding of `MeasureTheory.slepianSpaceEquivRestrict`. -/
theorem slepianSpaceEquivRestrict_def {R : Set E} (hR : MeasurableSet R)
    (u : slepianSpaceSubspace R) : slepianSpaceEquivRestrict hR u =
      LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 R (u : Lp ℂ 2 (volume : Measure E)) := by
  unfold slepianSpaceEquivRestrict; rfl

@[simp, grind =]
theorem slepianSpaceEquivRestrict_apply {R : Set E} (hR : MeasurableSet R)
    (u : slepianSpaceSubspace R) : slepianSpaceEquivRestrict hR u =
      LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 R (u : Lp ℂ 2 (volume : Measure E)) :=
  slepianSpaceEquivRestrict_def hR u

/-- Almost-everywhere evaluation of `slepianSpaceEquivRestrict` on `volume.restrict R`. -/
theorem coeFn_slepianSpaceEquivRestrict {R : Set E} (hR : MeasurableSet R)
    (u : slepianSpaceSubspace R) : (slepianSpaceEquivRestrict hR u : E → ℂ) =ᵐ[volume.restrict R]
      (u : Lp ℂ 2 (volume : Measure E)) := by
  rw [slepianSpaceEquivRestrict_def]; exact LpToLpRestrictCLM_coeFn ℂ R u.1

/-- Almost-everywhere evaluation of `(slepianSpaceEquivRestrict hR).symm` on `volume` as zero
extension `R.indicator g`. -/
theorem coeFn_slepianSpaceEquivRestrict_symm {R : Set E} (hR : MeasurableSet R)
    (g : Lp ℂ 2 ((volume : Measure E).restrict R)) :
    (((slepianSpaceEquivRestrict hR).symm g : slepianSpaceSubspace R) : E → ℂ) =ᵐ[volume]
      R.indicator g := by
  unfold slepianSpaceEquivRestrict
  exact ((memLp_indicator_iff_restrict hR.nullMeasurableSet).2 (Lp.memLp g)).coeFn_toLp

/-- On `volume.restrict R`, `(slepianSpaceEquivRestrict hR).symm g` agrees a.e. with `g`. -/
theorem coeFn_slepianSpaceEquivRestrict_symm_restrict {R : Set E} (hR : MeasurableSet R)
    (g : Lp ℂ 2 ((volume : Measure E).restrict R)) :
    (((slepianSpaceEquivRestrict hR).symm g : slepianSpaceSubspace R) : E → ℂ) =ᵐ[volume.restrict R]
      (g : E → ℂ) :=
  Filter.EventuallyEq.trans (ae_restrict_of_ae (s := R) (coeFn_slepianSpaceEquivRestrict_symm hR g))
    (indicator_ae_eq_restrict hR.nullMeasurableSet)

/-- The **angular-frequency band-limited subspace**
$V_K = \mathcal{F}_B^{-1}(U_K) \le L^2(E, \mathbb{C})$ consisting of classes whose unitary
Bochner–Plancherel transform vanishes almost everywhere outside `K`. -/
def slepianFreqSubspace (K : Set E) : Submodule ℂ (Lp ℂ 2 (volume : Measure E)) :=
  (slepianSpaceSubspace K).comap (Lp.bochnerPlancherelEquiv E ℂ).toLinearMap

/-- Definitional unfolding of `MeasureTheory.slepianFreqSubspace`. -/
theorem slepianFreqSubspace_def (K : Set E) : slepianFreqSubspace K =
    (slepianSpaceSubspace K).comap (Lp.bochnerPlancherelEquiv E ℂ).toLinearMap := by
  unfold slepianFreqSubspace; rfl

@[simp, grind =]
theorem mem_slepianFreqSubspace_iff {K : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    f ∈ slepianFreqSubspace K ↔ ∀ᵐ k ∂volume, k ∉ K → Lp.bochnerPlancherelEquiv E ℂ f k = 0 := by
  rw [slepianFreqSubspace_def, Submodule.mem_comap, mem_slepianSpaceSubspace_iff]; rfl

@[simp, grind =]
theorem slepianFreqSubspace_empty : slepianFreqSubspace (∅ : Set E) = ⊥ := by
  rw [slepianFreqSubspace_def, slepianSpaceSubspace_empty, Submodule.comap_bot,
    LinearMap.ker_eq_bot.2 (Lp.bochnerPlancherelEquiv E ℂ).injective]

@[simp, grind =]
theorem slepianFreqSubspace_univ : slepianFreqSubspace (Set.univ : Set E) = ⊤ := by
  rw [slepianFreqSubspace_def, slepianSpaceSubspace_univ, Submodule.comap_top]

/-- `slepianFreqSubspace K` is a topologically closed linear subspace of `Lp ℂ 2 volume`. -/
theorem isClosed_slepianFreqSubspace (K : Set E) :
    IsClosed (slepianFreqSubspace K : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [slepianFreqSubspace_def]
  exact (isClosed_slepianSpaceSubspace K).preimage (Lp.bochnerPlancherelEquiv E ℂ).continuous

/-- `↥(slepianFreqSubspace K)` is a complete Hilbert space. -/
instance instCompleteSpaceSlepianFreqSubspace (K : Set E) :
    CompleteSpace ↥(slepianFreqSubspace K) :=
  (isClosed_slepianFreqSubspace K).isComplete.completeSpace_coe

/-- Every `slepianFreqSubspace K` admits an orthogonal projection on `Lp ℂ 2 volume`. -/
instance instHasOrthogonalProjectionSlepianFreqSubspace (K : Set E) :
    (slepianFreqSubspace K).HasOrthogonalProjection := .ofCompleteSpace _

/-- Fourier intertwining of frequency projections:
$\mathcal{F}_B \circ P_{V_K} = P_{U_K} \circ \mathcal{F}_B$. -/
theorem bochnerPlancherelEquiv_comp_starProjection_slepianFreqSubspace (K : Set E) :
    (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.comp
        (slepianFreqSubspace K).starProjection =
      (slepianSpaceSubspace K).starProjection.comp
        (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap :=
  comp_starProjection_of_map_mem_iff (Lp.bochnerPlancherelEquiv E ℂ)
    fun _ ↦ by rw [mem_slepianFreqSubspace_iff, mem_slepianSpaceSubspace_iff]

/-- **Plancherel conjugation formula** for the frequency band-limiting projection:
$P_{V_K} = \mathcal{F}_B^{-1} P_{U_K} \mathcal{F}_B$. -/
theorem starProjection_slepianFreqSubspace (K : Set E) :
    (slepianFreqSubspace K).starProjection =
      (Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((slepianSpaceSubspace K).starProjection.comp
          (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap) := by
  ext1 x; apply (Lp.bochnerPlancherelEquiv E ℂ).injective
  have h := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_starProjection_slepianFreqSubspace K) x
  simpa [ContinuousLinearMap.comp_apply] using h

/-- The **Euclidean Slepian concentration sandwich operator**
$A_{R, K} = P_{U_R} P_{V_K} P_{U_R}$ on `Lp ℂ 2 (volume : Measure E)`. -/
def slepianEuclideanOp (R K : Set E) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (slepianSpaceSubspace R).slepianOp (slepianFreqSubspace K)

/-- Definitional unfolding of `MeasureTheory.slepianEuclideanOp`. -/
theorem slepianEuclideanOp_def (R K : Set E) :
    slepianEuclideanOp R K = (slepianSpaceSubspace R).slepianOp (slepianFreqSubspace K) := by
  unfold slepianEuclideanOp; rfl

@[simp, grind =]
theorem slepianEuclideanOp_apply (R K : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    slepianEuclideanOp R K f =
      (slepianSpaceSubspace R).starProjection
        ((slepianFreqSubspace K).starProjection ((slepianSpaceSubspace R).starProjection f)) := by
  rw [slepianEuclideanOp_def, Submodule.slepianOp_apply]

end Subspaces

/-! ### Section 2: Hilbert–Schmidt Realization, Compactness, Kernel Action, and Trace Identity -/

section FourierKernelDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Fourier–space Hilbert–Schmidt kernel**
$(k, x) \mapsto (2\pi)^{-(\dim E)/2} (\mathbf{1}_K(k)\,\mathbf{1}_R(x)\,e^{-i\langle x, k\rangle})$
representing $\mathcal{F}_B P_{V_K} P_{U_R}$ on $L^2(E \times E)$. -/
def slepianFourierKernel (R K : Set E) : E × E → ℂ :=
  fun (k, x) ↦ ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
    (K.indicator (fun _ ↦ (1 : ℂ)) k * R.indicator (fun _ ↦ (1 : ℂ)) x *
      Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)))

/-- Definitional unfolding of `MeasureTheory.slepianFourierKernel`. -/
theorem slepianFourierKernel_def (R K : Set E) :
    slepianFourierKernel R K = fun (k, x) ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (K.indicator (fun _ ↦ (1 : ℂ)) k * R.indicator (fun _ ↦ (1 : ℂ)) x *
          Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ))) := by
  unfold slepianFourierKernel; rfl

@[simp, grind =]
theorem slepianFourierKernel_apply (R K : Set E) (k x : E) :
    slepianFourierKernel R K (k, x) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        (K.indicator (fun _ ↦ (1 : ℂ)) k * R.indicator (fun _ ↦ (1 : ℂ)) x *
          Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ))) := by
  rw [slepianFourierKernel_def]

private theorem slepianFourierKernel_eq_prod_indicator (R K : Set E) :
    slepianFourierKernel R K = (K ×ˢ R).indicator fun p : E × E ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        Complex.exp (-Complex.I * (⟪p.2, p.1⟫_ℝ : ℂ)) := by
  ext ⟨k, x⟩; rw [slepianFourierKernel_apply]
  by_cases hk : k ∈ K <;> by_cases hx : x ∈ R <;> simp [hk, hx]

end FourierKernelDef

section HilbertSchmidtAndTrace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_restrict_of_volume_ne_top {s : Set E} (hs : volume s ≠ ⊤) :
    IsFiniteMeasure (volume.restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩

private lemma norm_cexp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma slepianEuclideanOp_subtype_conj (R K : Set E) (u : slepianSpaceSubspace R) :
    slepianEuclideanOp R K ((slepianSpaceSubspace R).subtypeₗᵢ u) =
      (slepianSpaceSubspace R).subtypeₗᵢ
        (((slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)) u) := by
  rw [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Submodule.coe_slepianRestrict_apply,
    slepianEuclideanOp_def]

private lemma integrable_indicator_of_memLp_two {s : Set E} (hs : MeasurableSet s)
    (hs_vol : volume s ≠ ⊤) {g : E → ℂ} (hg : MemLp g 2 (volume : Measure E)) :
    Integrable (s.indicator g) (volume : Measure E) := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict_of_volume_ne_top hs_vol
  exact (integrable_indicator_iff hs).2 ((hg.restrict s).integrable one_le_two)

/-- Square-integrability of `slepianFourierKernel R K` on `volume.prod volume` when `R` and `K` are
finite-volume measurable sets. -/
theorem memLp_slepianFourierKernel {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    MemLp (slepianFourierKernel R K) 2 ((volume : Measure E).prod volume) := by
  have : IsFiniteMeasure (((volume : Measure E).prod volume).restrict (K ×ˢ R)) :=
    ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
        exact ENNReal.mul_lt_top hK_vol.lt_top hR_vol.lt_top⟩
  rw [slepianFourierKernel_eq_prod_indicator]
  refine (memLp_indicator_iff_restrict (hK.prod hR).nullMeasurableSet).2
    (MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) (Eventually.of_forall fun _ ↦ ?_))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_cexp_neg_I_mul_ofReal, mul_one]

/-- Exact squared $L^2(\mathrm{volume} \otimes \mathrm{volume})$ norm of `slepianFourierKernel R K`:
$\|M\|_{L^2}^2 = (2\pi)^{-\dim E}\,\mathrm{vol}(R)\,\mathrm{vol}(K)$. -/
theorem sq_norm_toLp_slepianFourierKernel {R K : Set E} (hR : MeasurableSet R)
    (hK : MeasurableSet K) (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    ‖(memLp_slepianFourierKernel hR hK hR_vol hK_vol).toLp (slepianFourierKernel R K)‖ ^ 2 =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real R * volume.real K := by
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [sq, ← Real.rpow_add Real.two_pi_pos]; congr 1; ring
  have heLp : eLpNorm (slepianFourierKernel R K) 2 ((volume : Measure E).prod volume) =
      eLpNorm ((K ×ˢ R).indicator fun _ : E × E ↦ c) 2 ((volume : Measure E).prod volume) :=
    eLpNorm_congr_norm_ae
      (memLp_slepianFourierKernel hR hK hR_vol hK_vol).aestronglyMeasurable
      (aestronglyMeasurable_const.indicator (hK.prod hR)) (Eventually.of_forall fun p ↦ by
        rw [slepianFourierKernel_eq_prod_indicator]
        by_cases hp : p ∈ K ×ˢ R
        · rw [indicator_of_mem hp, indicator_of_mem hp, norm_smul, norm_cexp_neg_I_mul_ofReal,
            mul_one]
        · simp [hp])
  rw [Lp.norm_toLp, heLp, eLpNorm_indicator_const (hK.prod hR).nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, Measure.prod_prod, Real.eNorm_eq_ofReal hc_pos, ENNReal.toReal_ofNat,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos, mul_pow, hc_sq, ← ENNReal.toReal_pow,
    ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by
      norm_num, ENNReal.rpow_one, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  ring

private theorem coeFn_bochnerPlancherelEquiv_starProjection_comp
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K) (hR_vol : volume R ≠ ⊤)
    (f : Lp ℂ 2 (volume : Measure E)) :
    (Lp.bochnerPlancherelEquiv E ℂ
      ((slepianFreqSubspace K).starProjection ((slepianSpaceSubspace R).starProjection f)) :
        E → ℂ) =ᵐ[volume] K.indicator (bochnerFourier (R.indicator f)) := by
  have hcomp := DFunLike.congr_fun
    (bochnerPlancherelEquiv_comp_starProjection_slepianFreqSubspace K)
    ((slepianSpaceSubspace R).starProjection f)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at hcomp
  have hg₂ := memLp_indicator_two hR (Lp.memLp f)
  have hg₁ := integrable_indicator_of_memLp_two hR hR_vol (Lp.memLp f)
  have hPR : (slepianSpaceSubspace R).starProjection f = hg₂.toLp (R.indicator f) :=
    Lp.ext ((coeFn_starProjection_slepianSpaceSubspace hR f).trans hg₂.coeFn_toLp.symm)
  rw [hcomp, hPR]
  filter_upwards [coeFn_starProjection_slepianSpaceSubspace hK
      (Lp.bochnerPlancherelEquiv E ℂ (hg₂.toLp (R.indicator f))),
    hg₁.coeFn_bochnerPlancherelEquiv_toLp hg₂] with k hk hfk
  rw [hk]; by_cases hkK : k ∈ K <;> simp [hkK, hfk]

/-- **Fourier–space Hilbert–Schmidt integral operator realization**: for finite-volume measurable
`R, K : Set E`, $\mathcal{F}_B \circ P_{V_K} \circ P_{U_R}$ agrees with `hilbertSchmidtIntegralCLM`
of `slepianFourierKernel R K` on `Lp ℂ 2 volume`. -/
theorem bochnerPlancherelEquiv_comp_starProjection_eq_hilbertSchmidtIntegralCLM
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.comp
        ((slepianFreqSubspace K).starProjection.comp (slepianSpaceSubspace R).starProjection) =
      hilbertSchmidtIntegralCLM
        ((memLp_slepianFourierKernel hR hK hR_vol hK_vol).toLp (slepianFourierKernel R K)) := by
  refine eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral
    (memLp_slepianFourierKernel hR hK hR_vol hK_vol) fun f ↦ ?_
  filter_upwards [coeFn_bochnerPlancherelEquiv_starProjection_comp hR hK hR_vol f] with k hk
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hk]
  by_cases hkK : k ∈ K
  · rw [indicator_of_mem hkK, bochnerFourier_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [slepianFourierKernel_apply, indicator_of_mem hkK, one_mul]
    by_cases hxR : x ∈ R
    · rw [indicator_of_mem hxR, indicator_of_mem hxR, one_mul, Complex.real_smul,
        Complex.real_smul, smul_eq_mul,
        show -(⟪x, k⟫_ℝ : ℂ) * Complex.I = -Complex.I * (⟪x, k⟫_ℝ : ℂ) by ring]; ring
    · simp [hxR]
  · rw [indicator_of_notMem hkK]; symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Pi.zero_apply]
    rw [slepianFourierKernel_apply, indicator_of_notMem hkK, zero_mul, zero_mul, smul_zero,
      zero_mul]

/-- **Exact Hilbert–Schmidt energy** of $P_{V_K} P_{U_R}$ in any Hilbert basis of
`Lp ℂ 2 volume`. -/
theorem hilbertSchmidtEnergy_slepianFreq_comp_space {ι : Type*}
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure E))) :
    ((slepianFreqSubspace K).starProjection.comp
      (slepianSpaceSubspace R).starProjection).hilbertSchmidtEnergy b =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        volume.real R * volume.real K) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  set M := (memLp_slepianFourierKernel hR hK hR_vol hK_vol).toLp (slepianFourierKernel R K)
  have hT : (slepianFreqSubspace K).starProjection.comp (slepianSpaceSubspace R).starProjection =
      (Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
        (hilbertSchmidtIntegralCLM M) := by
    ext1 f
    have h := DFunLike.congr_fun
      (bochnerPlancherelEquiv_comp_starProjection_eq_hilbertSchmidtIntegralCLM hR hK hR_vol hK_vol)
      f
    exact (Lp.bochnerPlancherelEquiv E ℂ).injective
      (by simpa [ContinuousLinearMap.comp_apply] using h)
  rw [hT, ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp _
      (fun x ↦ (Lp.bochnerPlancherelEquiv E ℂ).symm.norm_map x),
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq_of_separable b M,
    sq_norm_toLp_slepianFourierKernel hR hK hR_vol hK_vol]

/-- **Compactness of the cross-projection $P_{V_K} P_{U_R}$** for finite-volume measurable sets
`R, K : Set E`. -/
theorem isCompactOperator_slepianFreq_comp_space
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    IsCompactOperator
      ((slepianFreqSubspace K).starProjection.comp (slepianSpaceSubspace R).starProjection) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [hilbertSchmidtEnergy_slepianFreq_comp_space hR hK hR_vol hK_vol b]
  exact ENNReal.ofReal_ne_top

/-- **Exact squared Hilbert–Schmidt norm** of $P_{V_K} P_{U_R}$:
$\|P_{V_K} P_{U_R}\|_{\mathrm{HS}}^2 = (2\pi)^{-\dim E}\,\mathrm{vol}(R)\,\mathrm{vol}(K)$. -/
theorem sq_hilbertSchmidtNorm_slepianFreq_comp_space
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    ((slepianFreqSubspace K).starProjection.comp
      (slepianSpaceSubspace R).starProjection).hilbertSchmidtNorm ^ 2 =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real R * volume.real K := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b,
    hilbertSchmidtEnergy_slepianFreq_comp_space hR hK hR_vol hK_vol b,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Compactness of the Euclidean Slepian operator** `slepianEuclideanOp R K` for finite-volume
measurable sets `R, K : Set E`. -/
theorem isCompactOperator_slepianEuclideanOp
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    IsCompactOperator (slepianEuclideanOp R K) := by
  rw [slepianEuclideanOp_def, Submodule.slepianOp_def]
  exact (isCompactOperator_slepianFreq_comp_space hR hK hR_vol hK_vol).clm_comp
    (slepianSpaceSubspace R).starProjection

private lemma bochnerFourier_indicator_eq {s : Set E} (hs : MeasurableSet s) (g : E → ℂ) (ξ : E) :
    bochnerFourier (s.indicator g) ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x in s, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * g x := by
  rw [bochnerFourier_def, ← integral_indicator hs]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

private lemma bochnerFourierInv_indicator_bochnerFourier_eq
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) {f : E → ℂ}
    (hf_int : Integrable (R.indicator f) (volume : Measure E)) (y : E) :
    bochnerFourierInv (K.indicator (bochnerFourier (R.indicator f))) y =
      ∫ x' in R, slepianFreqKernel K y x' * f x' := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_of_volume_ne_top hK_vol
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict_of_volume_ne_top hR_vol
  have hf_on : IntegrableOn f R (volume : Measure E) := (integrable_indicator_iff hR).1 hf_int
  set c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_sq : c * c = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) := by
    dsimp only [c]; rw [← Real.rpow_add Real.two_pi_pos]; congr 1; ring
  have hmeas_prod : AEStronglyMeasurable
      (fun p : E × E ↦ Complex.exp (Complex.I * (⟪p.1, y - p.2⟫_ℝ : ℂ)) * f p.2)
      ((volume.restrict K).prod (volume.restrict R)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_on.aestronglyMeasurable.comp_snd
  have hprod_int : Integrable
      (fun p : E × E ↦ Complex.exp (Complex.I * (⟪p.1, y - p.2⟫_ℝ : ℂ)) * f p.2)
      ((volume.restrict K).prod (volume.restrict R)) := by
    refine (integrable_prod_iff hmeas_prod).2 ⟨Eventually.of_forall fun _ ↦
      hf_on.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun _ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]),
      ?_⟩
    rw [show (fun k : E ↦ ∫ x' in R, ‖Complex.exp (Complex.I * (⟪k, y - x'⟫_ℝ : ℂ)) * f x'‖) =
        fun _ ↦ ∫ x' in R, ‖f x'‖ from funext fun _ ↦ integral_congr_ae (Eventually.of_forall
        fun _ ↦ by dsimp only; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          one_mul])]
    exact integrable_const _
  rw [bochnerFourierInv_eq_bochnerFourier_neg, bochnerFourier_indicator_eq hK]
  have hinter : (∫ k in K, Complex.exp (-(⟪k, -y⟫_ℝ : ℂ) * Complex.I) *
        bochnerFourier (R.indicator f) k) =
      (c : ℝ) • ∫ k in K, ∫ x' in R, Complex.exp (Complex.I * (⟪k, y - x'⟫_ℝ : ℂ)) * f x' := by
    simp_rw [bochnerFourier_indicator_eq hR]; rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_); dsimp only
    rw [Complex.real_smul, Complex.real_smul, mul_left_comm, ← integral_const_mul]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_); dsimp only
    rw [← mul_assoc, ← Complex.exp_add]; congr 2
    rw [inner_neg_right, real_inner_comm k x', inner_sub_right]; push_cast; ring
  rw [hinter, smul_smul, hc_sq, integral_integral_swap hprod_int, Complex.real_smul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [integral_mul_const, ← mul_assoc, ← slepianFreqKernel_def]

/-- **Integral-operator kernel representation of $P_{V_K} P_{U_R}$**: for finite-volume measurable
`R, K : Set E` and any `f : Lp ℂ 2 volume`, $(P_{V_K} P_{U_R} f)(x) = \int_R D_K(x, x') f(x')\,dx'$
for Lebesgue-almost every `x : E`. -/
theorem coeFn_starProjection_slepianFreq_comp_space
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ x ∂volume,
      (slepianFreqSubspace K).starProjection ((slepianSpaceSubspace R).starProjection f) x =
        ∫ x' in R, slepianFreqKernel K x x' * f x' := by
  have hg₂ := memLp_indicator_two hR (Lp.memLp f)
  have hg₁ := integrable_indicator_of_memLp_two hR hR_vol (Lp.memLp f)
  set h : E → ℂ := K.indicator (bochnerFourier (R.indicator f))
  have hh₂ := memLp_indicator_two hK (hg₁.memLp_bochnerFourier_two hg₂)
  have hh₁ := integrable_indicator_of_memLp_two hK hK_vol (hg₁.memLp_bochnerFourier_two hg₂)
  have heq : (slepianFreqSubspace K).starProjection ((slepianSpaceSubspace R).starProjection f) =
      (Lp.bochnerPlancherelEquiv E ℂ).symm (hh₂.toLp h) :=
    (LinearIsometryEquiv.eq_symm_apply _).2 <| Lp.ext <|
      (coeFn_bochnerPlancherelEquiv_starProjection_comp hR hK hR_vol f).trans hh₂.coeFn_toLp.symm
  rw [heq]
  filter_upwards [hh₁.coeFn_bochnerPlancherelEquiv_symm_toLp hh₂] with x hx
  rw [hx, bochnerFourierInv_indicator_bochnerFourier_eq hR hK hR_vol hK_vol hg₁ x]

/-- **Integral-operator kernel representation of `slepianEuclideanOp R K`**: for finite-volume
measurable `R, K : Set E` and any `f : Lp ℂ 2 volume`,
`slepianEuclideanOp R K f x = R.indicator (fun y ↦ ∫ x' in R, slepianFreqKernel K y x' * f x') x`
for Lebesgue-almost every `x : E`. -/
theorem coeFn_slepianEuclideanOp
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ x ∂volume, slepianEuclideanOp R K f x =
      R.indicator (fun y ↦ ∫ x' in R, slepianFreqKernel K y x' * f x') x := by
  rw [slepianEuclideanOp_apply]
  filter_upwards [coeFn_starProjection_slepianSpaceSubspace hR
      ((slepianFreqSubspace K).starProjection ((slepianSpaceSubspace R).starProjection f)),
    coeFn_starProjection_slepianFreq_comp_space hR hK hR_vol hK_vol f] with x hx1 hx2
  rw [hx1]; by_cases hxR : x ∈ R <;> simp [hxR, hx2]

/-- **Unitary conjugation to a restricted Hilbert–Schmidt integral operator**: conjugating
`(slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)` by `slepianSpaceEquivRestrict hR`
yields `hilbertSchmidtIntegralCLM` on `Lp ℂ 2 (volume.restrict R)` with kernel
`slepianFreqKernel K`. -/
theorem slepianSpaceEquivRestrict_conj_slepianRestrict
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    (slepianSpaceEquivRestrict hR).toLinearIsometry.toContinuousLinearMap.comp
        (((slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)).comp
          (slepianSpaceEquivRestrict hR).symm.toLinearIsometry.toContinuousLinearMap) =
      hilbertSchmidtIntegralCLM
        ((memLp_slepianFreqKernel hR_vol hK_vol).toLp
          (fun p : E × E ↦ slepianFreqKernel K p.1 p.2)) := by
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict_of_volume_ne_top hR_vol
  refine eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral
    (memLp_slepianFreqKernel hR_vol hK_vol) fun g ↦ ?_
  set u : slepianSpaceSubspace R := (slepianSpaceEquivRestrict hR).symm g
  have hu_res := coeFn_slepianSpaceEquivRestrict_symm_restrict hR g
  filter_upwards [coeFn_slepianSpaceEquivRestrict hR
      (((slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)) u),
    ae_restrict_of_ae (s := R)
      (coeFn_slepianEuclideanOp hR hK hR_vol hK_vol (u : Lp ℂ 2 (volume : Measure E))),
    ae_restrict_mem hR] with x hx1 hx2 hxR
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [hx1, Submodule.coe_slepianRestrict_apply, ← slepianEuclideanOp_def, hx2, indicator_of_mem hxR]
  exact integral_congr_ae (hu_res.mono fun _ hx' ↦ by dsimp only; rw [hx'])

private theorem slepianSpaceEquivRestrict_slepianRestrict_apply
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) (u : slepianSpaceSubspace R) :
    slepianSpaceEquivRestrict hR
        (((slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)) u) =
      hilbertSchmidtIntegralCLM
        ((memLp_slepianFreqKernel hR_vol hK_vol).toLp
          (fun p : E × E ↦ slepianFreqKernel K p.1 p.2))
        (slepianSpaceEquivRestrict hR u) := by
  have h := DFunLike.congr_fun
    (slepianSpaceEquivRestrict_conj_slepianRestrict hR hK hR_vol hK_vol)
    (slepianSpaceEquivRestrict hR u)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply] at h
  exact h

private theorem sq_hilbertSchmidtNorm_slepianRestrict
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    ((slepianSpaceSubspace R).slepianRestrict (slepianFreqSubspace K)).hilbertSchmidtNorm ^ 2 =
      ∫ p in R ×ˢ R, ‖slepianFreqKernel K p.1 p.2‖ ^ 2 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict_of_volume_ne_top hR_vol
  set DK := (memLp_slepianFreqKernel hR_vol hK_vol).toLp
    (fun p : E × E ↦ slepianFreqKernel K p.1 p.2)
  have hSA := ContinuousLinearMap.isSelfAdjoint_of_isometry_conj
    (slepianSpaceSubspace R).subtypeₗᵢ (slepianEuclideanOp_subtype_conj R K)
    (by rw [slepianEuclideanOp_def]; exact Submodule.isSelfAdjoint_slepianOp _ _)
  have hHS := ContinuousLinearMap.hilbertSchmidtNorm_eq_of_isometry_conj
    (slepianSpaceEquivRestrict hR).symm.toLinearIsometry
    (fun g ↦ by
      have h := slepianSpaceEquivRestrict_slepianRestrict_apply hR hK hR_vol hK_vol
        ((slepianSpaceEquivRestrict hR).symm g)
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      exact (LinearIsometryEquiv.eq_symm_apply _).2 h)
    (fun u _ ↦ ⟨slepianSpaceEquivRestrict hR u, (slepianSpaceEquivRestrict hR).symm_apply_apply u⟩)
    hSA
  rw [← hHS, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]
  have hnorm_sq : ‖DK‖ ^ 2 = ∫ p, ‖DK p‖ ^ 2 ∂((volume.restrict R).prod (volume.restrict R)) := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) DK).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner DK DK)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (DK p))
  have hcongr : (∫ p, ‖DK p‖ ^ 2 ∂((volume.restrict R).prod (volume.restrict R))) =
      ∫ p, ‖slepianFreqKernel K p.1 p.2‖ ^ 2 ∂((volume.restrict R).prod (volume.restrict R)) :=
    integral_congr_ae ((memLp_slepianFreqKernel hR_vol hK_vol).coeFn_toLp.mono fun p hp ↦ by
      dsimp only [DK] at hp ⊢; rw [hp])
  rw [hnorm_sq, hcongr, Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- **Exact squared Hilbert–Schmidt norm of `slepianEuclideanOp R K`**:
$\|A_{R, K}\|_{\mathrm{HS}}^2 = \int_{R \times R} \|D_K(x, x')\|^2\,d(x, x')$. -/
theorem sq_hilbertSchmidtNorm_slepianEuclideanOp
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    (slepianEuclideanOp R K).hilbertSchmidtNorm ^ 2 =
      ∫ p in R ×ˢ R, ‖slepianFreqKernel K p.1 p.2‖ ^ 2 := by
  have hHS := ContinuousLinearMap.hilbertSchmidtNorm_eq_of_isometry_conj
    (slepianSpaceSubspace R).subtypeₗᵢ (slepianEuclideanOp_subtype_conj R K)
    (by rintro _ ⟨f, rfl⟩
        exact ⟨⟨slepianEuclideanOp R K f, by
          rw [slepianEuclideanOp_def]; exact Submodule.slepianOp_apply_mem _ _ f⟩, rfl⟩)
    (by rw [slepianEuclideanOp_def]; exact Submodule.isSelfAdjoint_slepianOp _ _)
  rw [← hHS, sq_hilbertSchmidtNorm_slepianRestrict hR hK hR_vol hK_vol]

/-- **Existence of a countable orthonormal Hilbert basis of Slepian eigenfunctions** on
`slepianSpaceSubspace R` for finite-volume measurable `R, K : Set E`. -/
theorem exists_countable_hilbertBasis_slepianEuclideanOp
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) :
    ∃ (ι : Type u) (_ : Countable ι) (φ : HilbertBasis ι ℂ ↥(slepianSpaceSubspace R))
      (lam : ι → ℝ), (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      ∀ i, slepianEuclideanOp R K (φ i : Lp ℂ 2 (volume : Measure E)) =
        (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let U := slepianSpaceSubspace R; let V := slepianFreqSubspace K
  have hcomp_res : IsCompactOperator (U.slepianRestrict V) :=
    ContinuousLinearMap.isCompactOperator_of_isometry_conj U.subtypeₗᵢ
      (slepianEuclideanOp_subtype_conj R K)
      (isCompactOperator_slepianEuclideanOp hR hK hR_vol hK_vol)
  have hsymm_res : (U.slepianRestrict V : U →ₗ[ℂ] U).IsSymmetric := fun u₁ u₂ ↦ by
    change ⟪((U.slepianRestrict V u₁ : U) : Lp ℂ 2 (volume : Measure E)), (u₂ : Lp ℂ 2 _)⟫_ℂ =
      ⟪(u₁ : Lp ℂ 2 _), ((U.slepianRestrict V u₂ : U) : Lp ℂ 2 (volume : Measure E))⟫_ℂ
    rw [Submodule.coe_slepianRestrict_apply, Submodule.coe_slepianRestrict_apply]
    exact U.isSymmetric_slepianOp V u₁.1 u₂.1
  obtain ⟨s, φ, nu, hφ_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp_res hsymm_res
  let lam : s → ℝ := fun i ↦ (nu i).re
  have hφ_eig : ∀ i : s, slepianEuclideanOp R K (φ i : Lp ℂ 2 (volume : Measure E)) =
      (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E)) := fun i ↦ by
    have hnu : nu i = (lam i : ℂ) := (RCLike.conj_eq_iff_re.1 (hsymm_res.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))).symm
    have hi := congrArg Subtype.val (hev i).apply_eq_smul
    rwa [show (i : U) = φ i from (congrFun hφ_coe i).symm, hnu, ContinuousLinearMap.coe_coe,
      Submodule.coe_slepianRestrict_apply, ← slepianEuclideanOp_def] at hi
  refine ⟨s, countable_of_orthonormal_of_separable φ.orthonormal, φ, lam, fun i ↦ ?_, hφ_eig⟩
  refine Submodule.eigenvalue_mem_Icc_of_slepianOp_eq_smul (V := V) (φ i).2
    (fun h0 ↦ φ.orthonormal.ne_zero i (Subtype.ext h0)) ?_
  rw [← slepianEuclideanOp_def]; exact hφ_eig i

/-- **Eigenvalue trace formula for `slepianEuclideanOp R K`**: for any Hilbert basis `φ` of
`slepianSpaceSubspace R` consisting of eigenfunctions of `slepianEuclideanOp R K` with eigenvalues
`lam : ι → ℝ`, `lam` is summable with sum `(2π)^(-dim E) * volume.real R * volume.real K`, matching
the diagonal kernel integral `∫ x in R, slepianFreqKernel K x x`. -/
theorem summable_and_tsum_eq_of_slepianEuclideanOp {ι : Type*}
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤)
    (φ : HilbertBasis ι ℂ ↥(slepianSpaceSubspace R)) {lam : ι → ℝ}
    (hφ : ∀ i, slepianEuclideanOp R K (φ i : Lp ℂ 2 (volume : Measure E)) =
      (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E))) :
    Summable lam ∧
      ∑' i, lam i = (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real R * volume.real K ∧
      (∑' i, lam i : ℂ) = ∫ x in R, slepianFreqKernel K x x := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  have hfin : ((slepianFreqSubspace K).starProjection.comp
      (slepianSpaceSubspace R).starProjection).hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [hilbertSchmidtEnergy_slepianFreq_comp_space hR hK hR_vol hK_vol b]
    exact ENNReal.ofReal_ne_top
  have hφ' : ∀ i, (slepianSpaceSubspace R).slepianOp (slepianFreqSubspace K)
      (φ i : Lp ℂ 2 (volume : Measure E)) = (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E)) :=
    fun i ↦ by rw [← slepianEuclideanOp_def]; exact hφ i
  obtain ⟨hsum, htsum⟩ :=
    (slepianSpaceSubspace R).summable_and_tsum_eq_sq_hilbertSchmidtNorm_of_slepianOp
      (slepianFreqSubspace K) φ hφ' hfin
  rw [sq_hilbertSchmidtNorm_slepianFreq_comp_space hR hK hR_vol hK_vol] at htsum
  exact ⟨hsum, htsum, by
    rw [← Complex.ofReal_tsum, htsum, integral_slepianFreqKernel_self hR_vol hK_vol]⟩

/-- **Quadratic eigenvalue trace formula**: for any Hilbert basis `φ` of `slepianSpaceSubspace R`
consisting of eigenfunctions of `slepianEuclideanOp R K` with eigenvalues `lam : ι → ℝ`, `lam ^ 2`
is summable with `∑' i, (lam i) ^ 2 = ∫ p in R ×ˢ R, ‖slepianFreqKernel K p.1 p.2‖ ^ 2`. -/
theorem summable_sq_and_tsum_sq_eq_of_slepianEuclideanOp {ι : Type*}
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤)
    (φ : HilbertBasis ι ℂ ↥(slepianSpaceSubspace R)) {lam : ι → ℝ}
    (hφ : ∀ i, slepianEuclideanOp R K (φ i : Lp ℂ 2 (volume : Measure E)) =
      (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E))) :
    Summable (fun i ↦ (lam i) ^ 2) ∧
      ∑' i, (lam i) ^ 2 = ∫ p in R ×ˢ R, ‖slepianFreqKernel K p.1 p.2‖ ^ 2 := by
  let U := slepianSpaceSubspace R; let V := slepianFreqSubspace K
  have hφ' : ∀ i, U.slepianOp V (φ i : Lp ℂ 2 (volume : Measure E)) =
      (lam i : ℂ) • (φ i : Lp ℂ 2 (volume : Measure E)) :=
    fun i ↦ by rw [← slepianEuclideanOp_def]; exact hφ i
  have hres_eig : ∀ i, U.slepianRestrict V (φ i) = (lam i : ℂ) • φ i := fun i ↦ Subtype.ext <| by
    rw [Submodule.coe_slepianRestrict_apply]; exact hφ' i
  have hcol_le : ∀ i, ‖(U.slepianRestrict V) (φ i)‖ ^ 2 ≤ lam i := fun i ↦ by
    have hIcc := Submodule.eigenvalue_mem_Icc_of_slepianOp_eq_smul (φ i).2
      (fun h0 ↦ φ.orthonormal.ne_zero i (Subtype.ext h0)) (hφ' i)
    rw [hres_eig i, norm_smul, Complex.norm_real, Real.norm_eq_abs, φ.orthonormal.1 i, mul_one,
      sq_abs]; nlinarith [hIcc.1, hIcc.2]
  have hfin_res : (U.slepianRestrict V).hilbertSchmidtEnergy φ ≠ ⊤ :=
    ((U.slepianRestrict V).hilbertSchmidtEnergy_ne_top_iff_summable φ).2
      (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcol_le
        (summable_and_tsum_eq_of_slepianEuclideanOp hR hK hR_vol hK_vol φ hφ).1)
  obtain ⟨hsq_sum, hsq_eq⟩ :=
    ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_tsum_sq_of_eigenbasis φ hres_eig hfin_res
  rw [sq_hilbertSchmidtNorm_slepianRestrict hR hK hR_vol hK_vol] at hsq_eq
  exact ⟨hsq_sum, hsq_eq.symm⟩

end HilbertSchmidtAndTrace

/-! ### Section 3: Spatial–Spectral Fourier Duality and Non-Vacuity Witnesses -/

section FourierDualityAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_neg_set_eq (R : Set E) : volume (-R) = volume R := by
  change volume ((LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' R) = volume R
  exact (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.measure_preimage_emb
    (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.measurableEmbedding R

/-- **Kernel reflection–duality identity**:
`slepianFreqKernel (-R) k k' = slepianSpaceKernel R k k'`. -/
theorem slepianFreqKernel_neg (R : Set E) (k k' : E) :
    slepianFreqKernel (-R) k k' = slepianSpaceKernel R k k' := by
  change slepianFreqKernel ((LinearIsometryEquiv.neg ℝ (E := E)) ⁻¹' R) k k' = _
  rw [slepianFreqKernel_preimage_linearIsometryEquiv, slepianSpaceKernel_eq_slepianFreqKernel_swap]
  change slepianFreqKernel R (-k) (-k') = slepianFreqKernel R k' k
  rw [slepianFreqKernel_def, slepianFreqKernel_def]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [show -k - -k' = k' - k by abel])

@[simp, grind =]
theorem slepianFreqKernel_neg_eq_swap (R : Set E) (k k' : E) :
    slepianFreqKernel (-R) k k' = slepianFreqKernel R k' k := by
  rw [slepianFreqKernel_neg, slepianSpaceKernel_eq_slepianFreqKernel_swap]

/-- Square-integrability of `slepianSpaceKernel R` on `(volume.restrict K).prod (volume.restrict K)`
when `volume K ≠ ⊤` and `volume R ≠ ⊤`. -/
theorem memLp_slepianSpaceKernel {K R : Set E} (hK_vol : volume K ≠ ⊤) (hR_vol : volume R ≠ ⊤) :
    MemLp (fun p : E × E ↦ slepianSpaceKernel R p.1 p.2) 2
      ((volume.restrict K).prod (volume.restrict K)) := by
  have hnegR : volume (-R) ≠ ⊤ := by rwa [volume_neg_set_eq]
  rw [show (fun p : E × E ↦ slepianSpaceKernel R p.1 p.2) =
    fun p : E × E ↦ slepianFreqKernel (-R) p.1 p.2 from
    funext fun p ↦ (slepianFreqKernel_neg R p.1 p.2).symm]
  exact memLp_slepianFreqKernel hK_vol hnegR

private theorem slepianSpaceEquivRestrict_slepianRestrict_neg_apply
    {K R : Set E} (hK : MeasurableSet K) (hR : MeasurableSet R)
    (hK_vol : volume K ≠ ⊤) (hR_vol : volume R ≠ ⊤) (w : slepianSpaceSubspace K) :
    slepianSpaceEquivRestrict hK
        (((slepianSpaceSubspace K).slepianRestrict (slepianFreqSubspace (-R))) w) =
      hilbertSchmidtIntegralCLM
        ((memLp_slepianSpaceKernel hK_vol hR_vol).toLp
          (fun p : E × E ↦ slepianSpaceKernel R p.1 p.2))
        (slepianSpaceEquivRestrict hK w) := by
  have hnegR_vol : volume (-R) ≠ ⊤ := by rwa [volume_neg_set_eq]
  rw [← show (memLp_slepianFreqKernel hK_vol hnegR_vol).toLp
      (fun p : E × E ↦ slepianFreqKernel (-R) p.1 p.2) =
    (memLp_slepianSpaceKernel hK_vol hR_vol).toLp
      (fun p : E × E ↦ slepianSpaceKernel R p.1 p.2) from
    MemLp.toLp_congr _ _ (Eventually.of_forall fun p ↦ slepianFreqKernel_neg R p.1 p.2)]
  exact slepianSpaceEquivRestrict_slepianRestrict_apply hK hR.neg hK_vol hnegR_vol w

private theorem bochnerPlancherelEquiv_trans_self :
    (Lp.bochnerPlancherelEquiv E ℂ).trans (Lp.bochnerPlancherelEquiv E ℂ) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) := by
  apply LinearIsometryEquiv.ext; intro f
  have hsymm := LinearIsometryEquiv.congr_fun (Lp.bochnerPlancherelEquiv_symm_eq (E := E) (H := ℂ))
    (Lp.bochnerPlancherelEquiv E ℂ f)
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.trans_apply] at hsymm
  have hdil : ∀ g : Lp ℂ 2 (volume : Measure E),
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g) = g := fun g ↦ by
    change ((Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).trans
      (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num))) g = g
    rw [Lp.dilateLinearIsometryEquiv_trans]
    have heq : Lp.dilateLinearIsometryEquiv E ℂ ((-1 : ℝ) * -1)
        (mul_ne_zero (by norm_num) (by norm_num)) =
        Lp.dilateLinearIsometryEquiv E ℂ 1 one_ne_zero := by congr 1; norm_num
    rw [heq, Lp.dilateLinearIsometryEquiv_one]; rfl
  have h := congrArg (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)) hsymm
  rw [LinearIsometryEquiv.trans_apply, ← hdil
    (Lp.bochnerPlancherelEquiv E ℂ (Lp.bochnerPlancherelEquiv E ℂ f))]
  exact h.symm

private theorem bochnerPlancherelEquiv_mem_slepianFreqSubspace_neg_iff
    {R : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    Lp.bochnerPlancherelEquiv E ℂ f ∈ slepianFreqSubspace (-R) ↔ f ∈ slepianSpaceSubspace R := by
  rw [mem_slepianFreqSubspace_iff, mem_slepianSpaceSubspace_iff]
  change (∀ᵐ x ∂volume, x ∉ -R →
      ((Lp.bochnerPlancherelEquiv E ℂ).trans (Lp.bochnerPlancherelEquiv E ℂ)) f x = 0) ↔ _
  rw [bochnerPlancherelEquiv_trans_self]
  have hcoe := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) f
  have hmp := (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ∀ᵐ x ∂volume, x ∉ -R → f (-x) = 0 := by
      filter_upwards [h, hcoe] with x hx hcx hxR
      have h0 := hx hxR; rw [hcx] at h0; simpa [abs_neg, abs_one, neg_one_smul] using h0
    filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually h1] with y hy hyR
    have hy' : -y ∉ -R → f (- -y) = 0 := hy
    simpa using hy' (by simpa [Set.mem_neg] using hyR)
  · filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually h, hcoe] with x hx hcx hxR
    have hx' : -x ∉ R → f (-x) = 0 := hx
    rw [hcx, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul,
      hx' (by simpa [Set.mem_neg] using hxR)]

/-- Fourier intertwining of spatial projections:
$\mathcal{F}_B \circ P_{U_R} = P_{V_{-R}} \circ \mathcal{F}_B$. -/
theorem bochnerPlancherelEquiv_comp_starProjection_slepianSpaceSubspace (R : Set E) :
    (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.comp
        (slepianSpaceSubspace R).starProjection =
      (slepianFreqSubspace (-R)).starProjection.comp
        (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap :=
  comp_starProjection_of_map_mem_iff (Lp.bochnerPlancherelEquiv E ℂ)
    fun _ ↦ bochnerPlancherelEquiv_mem_slepianFreqSubspace_neg_iff

/-- **Spatial–spectral Fourier intertwining of Slepian operators**:
$\mathcal{F}_B \circ B_{R, K} = A_{K, -R} \circ \mathcal{F}_B$ for arbitrary sets `R, K : Set E`. -/
theorem bochnerPlancherelEquiv_comp_slepianOp_eq (R K : Set E) :
    (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.comp
        ((slepianFreqSubspace K).slepianOp (slepianSpaceSubspace R)) =
      (slepianEuclideanOp K (-R)).comp
        (Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap := by
  ext1 f
  have h1 := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_starProjection_slepianFreqSubspace K)
    ((slepianSpaceSubspace R).starProjection ((slepianFreqSubspace K).starProjection f))
  have h2 := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_starProjection_slepianSpaceSubspace R)
    ((slepianFreqSubspace K).starProjection f)
  have h3 := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_starProjection_slepianFreqSubspace K) f
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry] at h1 h2 h3 ⊢
  rw [Submodule.slepianOp_apply, slepianEuclideanOp_apply, h1, h2, h3]

/-- When `-R` equals `R` up to a Lebesgue null set (`volume ((-R) ∆ R) = 0`),
`slepianEuclideanOp K (-R) = slepianEuclideanOp K R`. -/
theorem slepianEuclideanOp_neg_of_symmDiff_null {R : Set E} (K : Set E)
    (hR_symm : volume ((-R : Set E) ∆ R) = 0) :
    slepianEuclideanOp K (-R) = slepianEuclideanOp K R := by
  have hsub : slepianSpaceSubspace (-R) = slepianSpaceSubspace R := by
    ext f; simp only [mem_slepianSpaceSubspace_iff]
    have hnull : ∀ᵐ x ∂volume, x ∉ (-R : Set E) ∆ R := measure_eq_zero_iff_ae_notMem.1 hR_symm
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · filter_upwards [hf, hnull] with x hfx hx hxR; exact hfx fun hxn ↦ hx (Or.inl ⟨hxn, hxR⟩)
    · filter_upwards [hf, hnull] with x hfx hx hxn; exact hfx fun hxR ↦ hx (Or.inr ⟨hxR, hxn⟩)
  have hfreq : slepianFreqSubspace (-R) = slepianFreqSubspace R := by
    rw [slepianFreqSubspace_def, slepianFreqSubspace_def, hsub]
  simp only [slepianEuclideanOp_def, hfreq]

private def bochnerFreqToSpaceEigenspaceEquiv (R K : Set E) (μ : ℝ) :
    ↥((slepianFreqSubspace K).slepianEigenspace (slepianSpaceSubspace R) μ) ≃ₗᵢ[ℂ]
      ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace (-R)) μ) where
  toFun v := ⟨⟨Lp.bochnerPlancherelEquiv E ℂ v.1.1,
      mem_slepianSpaceSubspace_iff.2 (mem_slepianFreqSubspace_iff.1 v.1.2)⟩, by
    rw [Submodule.mem_slepianEigenspace, ← slepianEuclideanOp_def]
    have hv := ((slepianFreqSubspace K).mem_slepianEigenspace (slepianSpaceSubspace R)).1 v.2
    have hint := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_slepianOp_eq R K) v.1.1
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at hint
    rw [← hint, hv, map_smul]⟩
  map_add' v₁ v₂ := Subtype.ext (Subtype.ext (map_add _ v₁.1.1 v₂.1.1))
  map_smul' c v := Subtype.ext (Subtype.ext (map_smul _ c v.1.1))
  invFun w := ⟨⟨(Lp.bochnerPlancherelEquiv E ℂ).symm w.1.1, by
    rw [mem_slepianFreqSubspace_iff, LinearIsometryEquiv.apply_symm_apply]
    exact mem_slepianSpaceSubspace_iff.1 w.1.2⟩, by
    rw [Submodule.mem_slepianEigenspace]; apply (Lp.bochnerPlancherelEquiv E ℂ).injective
    have hw : slepianEuclideanOp K (-R) w.1.1 = (μ : ℂ) • w.1.1 := by
      rw [slepianEuclideanOp_def]
      exact ((slepianSpaceSubspace K).mem_slepianEigenspace (slepianFreqSubspace (-R))).1 w.2
    have hint := DFunLike.congr_fun (bochnerPlancherelEquiv_comp_slepianOp_eq R K)
      ((Lp.bochnerPlancherelEquiv E ℂ).symm w.1.1)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at hint
    rw [hint, hw, map_smul, LinearIsometryEquiv.apply_symm_apply]⟩
  left_inv v := Subtype.ext (Subtype.ext ((Lp.bochnerPlancherelEquiv E ℂ).symm_apply_apply v.1.1))
  right_inv w := Subtype.ext (Subtype.ext ((Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply w.1.1))
  norm_map' v := (Lp.bochnerPlancherelEquiv E ℂ).norm_map v.1.1

/-- **Spatial–spectral integral-operator positive-eigenspace linear isometry** (`0 < μ`):
constructive `LinearIsometryEquiv` between the `μ`-eigenspace of the spatial integral operator
`g ↦ (x ↦ ∫ x' in R, slepianFreqKernel K x x' * g x')` on `Lp ℂ 2 (volume.restrict R)` and the
`μ`-eigenspace of the spectral integral operator
`h ↦ (k ↦ ∫ k' in K, slepianSpaceKernel R k k' * h k')` on `Lp ℂ 2 (volume.restrict K)`. -/
def slepianEuclideanEigenspaceEquiv
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) :
    ↥(Module.End.eigenspace
      (hilbertSchmidtIntegralCLM ((memLp_slepianFreqKernel hR_vol hK_vol).toLp
        (fun p : E × E ↦ slepianFreqKernel K p.1 p.2)) :
        Module.End ℂ (Lp ℂ 2 (volume.restrict R))) (μ : ℂ)) ≃ₗᵢ[ℂ]
    ↥(Module.End.eigenspace
      (hilbertSchmidtIntegralCLM ((memLp_slepianSpaceKernel hK_vol hR_vol).toLp
        (fun p : E × E ↦ slepianSpaceKernel R p.1 p.2)) :
        Module.End ℂ (Lp ℂ 2 (volume.restrict K))) (μ : ℂ)) :=
  (slepianRestrictTargetEigenspaceEquiv (slepianSpaceEquivRestrict hR)
      (slepianSpaceEquivRestrict_slepianRestrict_apply hR hK hR_vol hK_vol) μ).symm
    |>.trans (((slepianSpaceSubspace R).slepianEigenspaceEquiv (slepianFreqSubspace K) hμ).trans
      ((bochnerFreqToSpaceEigenspaceEquiv R K μ).trans
        (slepianRestrictTargetEigenspaceEquiv (slepianSpaceEquivRestrict hK)
          (slepianSpaceEquivRestrict_slepianRestrict_neg_apply hK hR hK_vol hR_vol) μ)))

/-- Evaluation formula for `MeasureTheory.slepianEuclideanEigenspaceEquiv`. -/
theorem slepianEuclideanEigenspaceEquiv_def
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    (g : Module.End.eigenspace
      (hilbertSchmidtIntegralCLM ((memLp_slepianFreqKernel hR_vol hK_vol).toLp
        (fun p : E × E ↦ slepianFreqKernel K p.1 p.2)) :
        Module.End ℂ (Lp ℂ 2 (volume.restrict R))) (μ : ℂ)) :
    (slepianEuclideanEigenspaceEquiv hR hK hR_vol hK_vol hμ g : Lp ℂ 2 (volume.restrict K)) =
      (Real.sqrt μ)⁻¹ • LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 K
        (Lp.bochnerPlancherelEquiv E ℂ ((slepianFreqSubspace K).starProjection
          (((slepianSpaceEquivRestrict hR).symm g.1 : slepianSpaceSubspace R) :
            Lp ℂ 2 (volume : Measure E)))) := by
  unfold slepianEuclideanEigenspaceEquiv
  let u₀ := (slepianRestrictTargetEigenspaceEquiv (slepianSpaceEquivRestrict hR)
    (slepianSpaceEquivRestrict_slepianRestrict_apply hR hK hR_vol hK_vol) μ).symm g
  have hu₀ : u₀.1 = (slepianSpaceEquivRestrict hR).symm g.1 := rfl
  change slepianSpaceEquivRestrict hK
    (bochnerFreqToSpaceEigenspaceEquiv R K μ
      (((slepianSpaceSubspace R).slepianEigenspaceEquiv (slepianFreqSubspace K) hμ) u₀)).1 = _
  rw [slepianSpaceEquivRestrict_apply]
  change LpToLpRestrictCLM E ℂ ℂ volume 2 K (Lp.bochnerPlancherelEquiv E ℂ
    (((slepianSpaceSubspace R).slepianEigenspaceEquiv (slepianFreqSubspace K) hμ u₀ :
      slepianFreqSubspace K) : Lp ℂ 2 (volume : Measure E))) = _
  rw [Submodule.coe_slepianEigenspaceEquiv_apply, hu₀,
    ← Complex.coe_smul, map_smul, ContinuousLinearMap.map_smul, Complex.coe_smul]; rfl

private theorem slepianEuclideanOp_star
    {K R : Set E} (hK : MeasurableSet K) (hR : MeasurableSet R)
    (hK_vol : volume K ≠ ⊤) (hR_vol : volume R ≠ ⊤) (f : Lp ℂ 2 (volume : Measure E)) :
    slepianEuclideanOp K R (star f) = star (slepianEuclideanOp K (-R) f) := by
  have hnegR_vol : volume (-R) ≠ ⊤ := by rwa [volume_neg_set_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_slepianEuclideanOp hK hR hK_vol hR_vol (star f),
    Lp.coeFn_star (slepianEuclideanOp K (-R) f),
    coeFn_slepianEuclideanOp hK hR.neg hK_vol hnegR_vol f] with k hk1 hst hk2
  rw [hk1, hst, Pi.star_apply, RCLike.star_def, hk2]
  by_cases hkK : k ∈ K
  · rw [indicator_of_mem hkK, indicator_of_mem hkK, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (s := K) (Lp.coeFn_star f)] with k' hfk'
    rw [hfk', Pi.star_apply, RCLike.star_def, map_mul, slepianFreqKernel_neg_eq_swap,
      ← slepianFreqKernel_swap]
  · simp [hkK]

private theorem star_mem_slepianEigenspace_neg
    {K R : Set E} (hK : MeasurableSet K) (hR : MeasurableSet R)
    (hK_vol : volume K ≠ ⊤) (hR_vol : volume R ≠ ⊤) {μ : ℝ}
    (w : (slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace (-R)) μ) :
    (⟨star w.1.1, by
      have hf := mem_slepianSpaceSubspace_iff.1 w.1.2; rw [mem_slepianSpaceSubspace_iff]
      filter_upwards [Lp.coeFn_star w.1.1, hf] with k hst hfk hkK
      rw [hst, Pi.star_apply, hfk hkK, star_zero]⟩ : slepianSpaceSubspace K) ∈
      (slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace R) μ := by
  have hw : slepianEuclideanOp K (-R) w.1.1 = (μ : ℂ) • w.1.1 := by
    rw [slepianEuclideanOp_def]; exact ((slepianSpaceSubspace K).mem_slepianEigenspace _).1 w.2
  rw [Submodule.mem_slepianEigenspace, ← slepianEuclideanOp_def]
  change slepianEuclideanOp K R (star w.1.1) = (μ : ℂ) • star w.1.1
  rw [slepianEuclideanOp_star hK hR hK_vol hR_vol w.1.1, hw, star_smul]; simp

/-- **Four-way spatial–spectral complex eigenspace dimension duality** (`0 < μ`): for finite-volume
measurable sets `R, K : Set E`, all four positive `μ`-eigenspaces of $A_{R, K}$, $B_{R, K}$,
$A_{K, -R}$, and $A_{K, R}$ have equal complex `finrank`. -/
theorem finrank_slepianEigenspace_duality
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_vol : volume R ≠ ⊤) (hK_vol : volume K ≠ ⊤) {μ : ℝ} (hμ : 0 < μ) :
    Module.finrank ℂ ↥((slepianSpaceSubspace R).slepianEigenspace (slepianFreqSubspace K) μ) =
        Module.finrank ℂ ↥((slepianFreqSubspace K).slepianEigenspace (slepianSpaceSubspace R) μ) ∧
      Module.finrank ℂ ↥((slepianFreqSubspace K).slepianEigenspace (slepianSpaceSubspace R) μ) =
        Module.finrank ℂ
          ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace (-R)) μ) ∧
      Module.finrank ℂ
          ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace (-R)) μ) =
        Module.finrank ℂ
          ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace R) μ) := by
  refine ⟨((slepianSpaceSubspace R).slepianEigenspaceEquiv
      (slepianFreqSubspace K) hμ).toLinearEquiv.finrank_eq,
    (bochnerFreqToSpaceEigenspaceEquiv R K μ).toLinearEquiv.finrank_eq, ?_⟩
  have hnegR_vol : volume (-R) ≠ ⊤ := by rwa [volume_neg_set_eq]
  let j : ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace (-R)) μ) ≃+
      ↥((slepianSpaceSubspace K).slepianEigenspace (slepianFreqSubspace R) μ) :=
    { toFun := fun w ↦ ⟨_, star_mem_slepianEigenspace_neg hK hR hK_vol hR_vol w⟩
      invFun := fun w ↦ ⟨⟨star w.1.1, by
        have hf := mem_slepianSpaceSubspace_iff.1 w.1.2; rw [mem_slepianSpaceSubspace_iff]
        filter_upwards [Lp.coeFn_star w.1.1, hf] with k hst hfk hkK
        rw [hst, Pi.star_apply, hfk hkK, star_zero]⟩, by
        have h := star_mem_slepianEigenspace_neg hK hR.neg hK_vol hnegR_vol (μ := μ)
          ⟨w.1, by rw [neg_neg]; exact w.2⟩
        simpa [neg_neg] using h⟩
      left_inv := fun w ↦ Subtype.ext (Subtype.ext (star_star w.1.1))
      right_inv := fun w ↦ Subtype.ext (Subtype.ext (star_star w.1.1))
      map_add' := fun w₁ w₂ ↦ Subtype.ext (Subtype.ext (star_add w₁.1.1 w₂.1.1)) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) j star_involutive.bijective
    fun c w ↦ Subtype.ext (Subtype.ext (star_smul c w.1.1)))

/-- **Positive-volume non-vacuity and eigenvalue existence**: whenever `R` and `K` are measurable
sets of strictly positive finite Lebesgue volume (`0 < volume R < ⊤`, `0 < volume K < ⊤`),
`slepianEuclideanOp R K ≠ 0` and admits a unit eigenfunction in `slepianSpaceSubspace R` with
eigenvalue `0 < μ ≤ 1`. -/
theorem slepianEuclideanOp_ne_zero_and_exists_pos_eigenvalue
    {R K : Set E} (hR : MeasurableSet R) (hK : MeasurableSet K)
    (hR_pos : 0 < volume R) (hR_vol : volume R ≠ ⊤)
    (hK_pos : 0 < volume K) (hK_vol : volume K ≠ ⊤) :
    slepianEuclideanOp R K ≠ 0 ∧
      ∃ (μ : ℝ) (u : Lp ℂ 2 (volume : Measure E)),
        0 < μ ∧ μ ≤ 1 ∧ u ∈ slepianSpaceSubspace R ∧ ‖u‖ = 1 ∧
        slepianEuclideanOp R K u = (μ : ℂ) • u := by
  obtain ⟨ι, _, φ, lam, hIcc, hφ⟩ :=
    exists_countable_hilbertBasis_slepianEuclideanOp hR hK hR_vol hK_vol
  obtain ⟨_, htsum, -⟩ := summable_and_tsum_eq_of_slepianEuclideanOp hR hK hR_vol hK_vol φ hφ
  have hR_real : 0 < volume.real R := ENNReal.toReal_pos hR_pos.ne' hR_vol
  have hK_real : 0 < volume.real K := ENNReal.toReal_pos hK_pos.ne' hK_vol
  have htrace_pos : 0 < ∑' i, lam i := by rw [htsum]; positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, lam i ≠ 0 := by by_contra! hall; simp [hall] at htrace_pos
  have hμ_pos : 0 < lam i₀ := lt_of_le_of_ne (hIcc i₀).1 hi₀.symm
  have hu_norm : ‖(φ i₀ : Lp ℂ 2 (volume : Measure E))‖ = 1 := φ.orthonormal.1 i₀
  refine ⟨fun h0 ↦ ?_, lam i₀, (φ i₀ : Lp ℂ 2 (volume : Measure E)), hμ_pos, (hIcc i₀).2,
    (φ i₀).2, hu_norm, hφ i₀⟩
  have heq := hφ i₀; rw [h0, zero_apply] at heq
  have hnorm0 : ‖(lam i₀ : ℂ) • (φ i₀ : Lp ℂ 2 (volume : Measure E))‖ = 0 := by
    rw [← heq, norm_zero]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le, hu_norm, mul_one] at hnorm0
  linarith

/-- **Concrete 1D interval intended-domain witness**: for any `0 < T` and `0 < Ω`, the 1D Slepian
operator `slepianEuclideanOp (Set.Icc (-T) T) (Set.Icc (-Ω) Ω)` on `Lp ℂ 2 (volume : Measure ℝ)` is
nonzero and admits a unit eigenfunction supported on `[-T, T]` with eigenvalue `0 < μ ≤ 1`. -/
theorem slepianEuclideanOp_Icc_ne_zero_and_exists_pos_eigenvalue
    {T Ω : ℝ} (hT : 0 < T) (hΩ : 0 < Ω) :
    slepianEuclideanOp (Set.Icc (-T) T) (Set.Icc (-Ω) Ω) ≠ 0 ∧
      ∃ (μ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)),
        0 < μ ∧ μ ≤ 1 ∧ u ∈ slepianSpaceSubspace (Set.Icc (-T) T) ∧ ‖u‖ = 1 ∧
        slepianEuclideanOp (Set.Icc (-T) T) (Set.Icc (-Ω) Ω) u = (μ : ℂ) • u := by
  have hvol (r : ℝ) (hr : 0 < r) : 0 < volume (Set.Icc (-r) r) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  exact slepianEuclideanOp_ne_zero_and_exists_pos_eigenvalue
    measurableSet_Icc measurableSet_Icc (hvol T hT) measure_Icc_lt_top.ne
    (hvol Ω hΩ) measure_Icc_lt_top.ne

end FourierDualityAndWitnesses

end MeasureTheory
