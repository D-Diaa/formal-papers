/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Oscillation

/-!
# Boundary Riemannian Divergence, Green Identities, Sobolev Inequality, and Dirichlet–Poincaré

Under standard Lean axioms, boundary Riemannian analysis on compact smooth Riemannian `(n +
1)`-manifolds with
boundary modeled on `𝓡∂ (n + 1)`:

1. **Boundary nullity, divergence theorem, and Green identities**: `∂M` has zero Riemannian volume,
   and every `C¹` vector field vanishing on `∂M` has zero divergence integral, yielding Green's
   first identity and the energy identity for `-Δ + h`.
2. **Critical Sobolev inequality with zero boundary values**: odd reflection across `{z 0 = 0}` in
   half-space charts yields the `(p, p')` `eLpNorm` bound and the critical `H¹ → L^{2(n+1)/(n-1)}`
   integral inequality for `n ≥ 2`.
3. **Dirichlet–Poincaré inequality and coercivity**: local convex-half-ball Poincaré–Wirtinger,
   connected chaining, and a 1D FTC estimate on a boundary cylinder give constructive
   Dirichlet–Poincaré and coercivity bounds whenever `∂M` is nonempty.

## Main declarations (in `TauCeti.Manifold`)

* `riemannianVolume_boundary_eq_zero`
* `integral_divergence_eq_zero_of_eq_zero_boundary`
* `integral_mul_laplaceBeltrami_of_eq_zero_boundary`
* `integral_mul_neg_laplaceBeltrami_add_eq`
* `exists_eLpNorm_le_mul_eLpNorm_mgradient_add_of_eq_zero_boundary`
* `exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_of_eq_zero_boundary`
* `exists_poincare_dirichlet_of_boundary_nonempty`
* `exists_coercive_of_nonneg_of_boundary_nonempty`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Module Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

private lemma eLpNorm_le_eLpNorm_of_lintegral_rpow_le₂ {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {G H : Type*} [ENorm G] [TopologicalSpace G]
    [ENorm H] [TopologicalSpace H] {v : α → G} {w : β → H} {c : ℝ} (hc : 0 ≤ c) {p : ℝ≥0∞}
    (hp : p ≠ (∞ : ℝ≥0∞)) (hv : AEStronglyMeasurable v μ)
    (h : ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal (c ^ p.toReal) * ∫⁻ y, ‖w y‖ₑ ^ p.toReal ∂ν) :
    eLpNorm v p μ ≤ ENNReal.ofReal c * eLpNorm w p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hv]; exact zero_le
  have hr0 : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hwle : (∫⁻ y, ‖w y‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) ≤ eLpNorm w p ν := by
    by_cases hw : AEStronglyMeasurable w ν
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hw).ge
    · simp [eLpNorm_of_not_aestronglyMeasurable hw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hv]
  calc (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (c ^ p.toReal) * ∫⁻ y, ‖w y‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal c * (∫⁻ y, ‖w y‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg hc hr0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal c * eLpNorm w p ν := by gcongr

/-! ### 1. Boundary Nullity, Divergence Theorem, and Green Identities -/

section BoundaryChartHelpers

private lemma isOpen_pos_coord (n : ℕ) : IsOpen {z : ESp n | 0 < z 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

private lemma euclideanHalfSpaceBoundary_ne_top (n : ℕ) :
    TauCeti.euclideanHalfSpaceBoundary n ≠ ⊤ := fun htop ↦ by
  have h0 := TauCeti.mem_euclideanHalfSpaceBoundary.mp
    (htop.symm ▸ (Submodule.mem_top : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ ⊤))
  simp at h0

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

private lemma zero_le_coord_of_mem_extChartAt_target (α : M) {z : ESp n}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) : 0 ≤ z 0 := by
  have hm := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) α hz
  rwa [range_modelWithCornersEuclideanHalfSpace] at hm

private lemma mem_boundary_iff_extChartAt_zero (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    x ∈ (𝓡∂ (n + 1)).boundary M ↔ (extChartAt (𝓡∂ (n + 1)) α x) 0 = 0 := by
  simpa [extChartAt_coe, modelWithCornersEuclideanHalfSpace_toFun] using
    TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (e := chartAt _ α)
      (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])

private lemma measurableSet_boundary_inter_chart_source [MeasurableSpace M] [BorelSpace M] (α : M) :
    MeasurableSet ((𝓡∂ (n + 1)).boundary M ∩ (chartAt (EuclideanHalfSpace (n + 1)) α).source) := by
  have heq : (𝓡∂ (n + 1)).boundary M ∩ (chartAt (EuclideanHalfSpace (n + 1)) α).source =
      (extChartAt (𝓡∂ (n + 1)) α).source \ ((extChartAt (𝓡∂ (n + 1)) α).source ∩
        extChartAt (𝓡∂ (n + 1)) α ⁻¹' {y : ESp n | y 0 ≠ 0}) := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff, extChartAt_source]
    refine ⟨fun ⟨hxb, hxs⟩ ↦ ⟨hxs, fun ⟨_, hne⟩ ↦
      hne ((mem_boundary_iff_extChartAt_zero α (by rwa [extChartAt_source])).mp hxb)⟩,
      fun ⟨hxs, hnot⟩ ↦ ⟨(mem_boundary_iff_extChartAt_zero α (by rwa [extChartAt_source])).mpr
        (by_contra fun hne ↦ hnot ⟨hxs, hne⟩), hxs⟩⟩
  rw [heq]
  exact (isOpen_extChartAt_source α).measurableSet.diff (isOpen_extChartAt_preimage' α
    (isOpen_ne_fun (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const)
    ).measurableSet

variable [IsManifold (𝓡∂ (n + 1)) 1 M]

private lemma isOpen_extChartAt_target_inter_pos (α : M) :
    IsOpen ((extChartAt (𝓡∂ (n + 1)) α).target ∩ {z : ESp n | 0 < z 0}) := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨ht, hz0⟩
  set y := (extChartAt (𝓡∂ (n + 1)) α).symm z
  have hy_ext := (extChartAt (𝓡∂ (n + 1)) α).map_target ht
  have hzy : extChartAt (𝓡∂ (n + 1)) α y = z := (extChartAt _ α).right_inv ht
  have hcy : (chartAt (EuclideanHalfSpace (n + 1)) α y).1 = z := by
    simpa [extChartAt_coe, modelWithCornersEuclideanHalfSpace_toFun] using hzy
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint y := by
    rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff (e := chartAt _ α)
      (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))]), hcy]
    exact mem_ofPred.mp hz0
  exact Filter.inter_mem (hzy ▸
    TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (k := 1) one_ne_zero α hy_ext hint) ((isOpen_pos_coord n).mem_nhds hz0)

private lemma mvfderiv_chartLocalFrame_of_pos (α : M) {z : ESp n}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) α).target) (hz0 : 0 < z 0) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f ((extChartAt (𝓡∂ (n + 1)) α).symm z))
    (k : Fin (finrank ℝ (ESp n))) :
    mvfderiv (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) α).symm z)
      (chartLocalFrame (I := 𝓡∂ (n + 1)) α k ((extChartAt (𝓡∂ (n + 1)) α).symm z)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) α).symm) z (finBasis ℝ (ESp n) k) := by
  have hy : (extChartAt (𝓡∂ (n + 1)) α).symm z ∈
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact (extChartAt _ α).map_target hz
  have hr : range (𝓡∂ (n + 1)) ∈ 𝓝 z := Filter.mem_of_superset ((isOpen_pos_coord n).mem_nhds hz0)
    fun _ hw ↦ (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ le_of_lt (mem_ofPred.mp hw)
  have h := mvfderiv_comp_apply_of_eq (g := f) z hf
    ((mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz).mdifferentiableAt hr) rfl
    (finBasis ℝ (ESp n) k)
  rw [mvfderiv_eq_fderiv] at h
  rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy,
    (extChartAt _ α).right_inv hz, mfderivWithin_of_mem_nhds hr]
  exact h.symm

/-- The boundary of a `C¹` Riemannian manifold with boundary modeled on `𝓡∂ (n + 1)` has zero
Riemannian volume. -/
theorem riemannianVolume_boundary_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] :
    TauCeti.riemannianVolume (𝓡∂ (n + 1)) M ((𝓡∂ (n + 1)).boundary M) = 0 := by
  obtain ⟨t, ht, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt (EuclideanHalfSpace (n + 1)) x).source) (chart_source_mem_nhds _)
  refine measure_mono_null (fun x hx ↦ ?_) ((measure_biUnion_null_iff ht).mpr fun α _ ↦
    riemannianVolume_eq_zero_of_image_subset_submodule (I := 𝓡∂ (n + 1)) α
      (s := (𝓡∂ (n + 1)).boundary M ∩ (chartAt (EuclideanHalfSpace (n + 1)) α).source)
      (inter_subset_right.trans (by rw [extChartAt_source]))
      (measurableSet_boundary_inter_chart_source α) (euclideanHalfSpaceBoundary_ne_top n)
      fun _ ⟨x, ⟨hxb, hxs⟩, hy⟩ ↦ by
        rw [← hy, SetLike.mem_coe, TauCeti.mem_euclideanHalfSpaceBoundary]
        exact (mem_boundary_iff_extChartAt_zero α (by rwa [extChartAt_source])).mp hxb)
  rcases mem_iUnion₂.mp (hcov.symm ▸ mem_univ x) with ⟨α, hα, hxα⟩
  exact mem_iUnion₂.mpr ⟨α, hα, hx, hxα⟩

private lemma chart_ball_ae_eq_inter_pos
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] (c : M) (r : ℝ) :
    ((extChartAt (𝓡∂ (n + 1)) c).source ∩ extChartAt (𝓡∂ (n + 1)) c ⁻¹'
        ball (extChartAt (𝓡∂ (n + 1)) c c) r : Set M) =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
      (extChartAt (𝓡∂ (n + 1)) c).source ∩ extChartAt (𝓡∂ (n + 1)) c ⁻¹'
        (ball (extChartAt (𝓡∂ (n + 1)) c c) r ∩ {y : ESp n | 0 < y 0}) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  have hsub : (φ.source ∩ φ ⁻¹' ball (φ c) r) \
      (φ.source ∩ φ ⁻¹' (ball (φ c) r ∩ {y : ESp n | 0 < y 0})) ⊆ (𝓡∂ (n + 1)).boundary M := by
    rintro x ⟨⟨hxs, hxb⟩, hnot⟩
    exact (mem_boundary_iff_extChartAt_zero c hxs).mpr (le_antisymm
      (not_lt.mp fun hlt ↦ hnot ⟨hxs, hxb, hlt⟩)
      (zero_le_coord_of_mem_extChartAt_target c (φ.map_source hxs)))
  exact (show (φ.source ∩ φ ⁻¹' ball (φ c) r) \ ((φ.source ∩ φ ⁻¹' ball (φ c) r) \
      (φ.source ∩ φ ⁻¹' (ball (φ c) r ∩ {y : ESp n | 0 < y 0}))) =
      φ.source ∩ φ ⁻¹' (ball (φ c) r ∩ {y : ESp n | 0 < y 0}) by
        ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage]; tauto) ▸
    (sdiff_ae_eq_self.mpr (measure_mono_null (inter_subset_right.trans hsub)
      (riemannianVolume_boundary_eq_zero (n := n) (M := M)))).symm

end BoundaryChartHelpers

section HalfSpaceDerivativeIntegral

variable {n : ℕ}

private local instance (priority := high) : MeasurableSpace (ESp n) := extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (ESp n) := extChartAtBorelSpaceE

private lemma integral_fderiv_halfSpace_eq_zero {F : ESp n → ℝ} (hFc : Continuous F)
    (hFcs : HasCompactSupport F) (hF0 : ∀ z : ESp n, z 0 ≤ 0 → F z = 0)
    (hFd : ∀ z : ESp n, 0 < z 0 → DifferentiableAt ℝ F z) (v : ESp n)
    (hFint : IntegrableOn (fun z ↦ fderiv ℝ F z v) {z : ESp n | 0 < z 0}
      (finBasis ℝ (ESp n)).addHaar) :
    ∫ z in {z : ESp n | 0 < z 0}, fderiv ℝ F z v ∂(finBasis ℝ (ESp n)).addHaar = 0 := by
  let e : ESp n ≃L[ℝ] (Fin (n + 1) → ℝ) := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  let μE : Measure (ESp n) := (finBasis ℝ (ESp n)).addHaar
  let μX : Measure (Fin (n + 1) → ℝ) := volume
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have _ : (μX.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μX
  obtain ⟨κ, hκeq⟩ : ∃ κ : ℝ≥0, μX.map e.symm = κ • μE :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hκpos : (0 : ℝ) < κ := by
    by_contra h
    have hκ0 : κ = 0 := le_antisymm (NNReal.coe_le_coe.mp (not_lt.mp h)) bot_le
    exact (Measure.IsOpenPosMeasure.open_pos (μ := μX.map e.symm) univ isOpen_univ univ_nonempty)
      (by simp [hκeq, hκ0])
  let g : (Fin (n + 1) → ℝ) → ℝ := F ∘ e.symm; let w := e v
  let H : Set (Fin (n + 1) → ℝ) := {x | 0 < x 0}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_apply 0)
  have hres : (μX.restrict H).map e.symm = κ • (μE.restrict {z : ESp n | 0 < z 0}) := by
    rw [show H = e.symm ⁻¹' {z : ESp n | 0 < z 0} by ext; rfl,
      ← Measure.restrict_map e.symm.continuous.measurable (isOpen_pos_coord n).measurableSet,
      hκeq, Measure.restrict_smul]
  have hgf {x : Fin (n + 1) → ℝ} (hx : 0 < x 0) : fderiv ℝ g x w = fderiv ℝ F (e.symm x) v := by
    rw [((hFd (e.symm x) hx).hasFDerivAt.comp x e.symm.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
  have hpull : ∫ x in H, fderiv ℝ g x w ∂μX =
      (κ : ℝ) * ∫ z in {z : ESp n | 0 < z 0}, fderiv ℝ F z v ∂μE := by
    rw [setIntegral_congr_fun hH_open.measurableSet fun _ hx ↦ hgf hx,
      ← hemb.integral_map (μ := μX.restrict H) (g := fun z ↦ fderiv ℝ F z v), hres,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hg_intH : IntegrableOn (fun x ↦ fderiv ℝ g x w) H μX := by
    have h1 := hFint.smul_measure_nnreal (c := κ); rw [← hres, hemb.integrable_map_iff] at h1
    exact h1.congr ((ae_restrict_mem hH_open.measurableSet).mono fun _ hx ↦ (hgf hx).symm)
  obtain ⟨R, hR, hbd⟩ := (hFcs.comp_homeomorph e.symm.toHomeomorph).isBounded.exists_pos_norm_lt
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 0 else -R
  let b : Fin (n + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have hIcc_ae : (Icc a b : Set (Fin (n + 1) → ℝ)) =ᵐ[μX] Icc a b ∩ H := by
    have h0 : μX {x : Fin (n + 1) → ℝ | x 0 = 0} = 0 := Measure.addHaar_submodule μX
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)) fun h ↦ by
        have : Pi.single (0 : Fin (n + 1)) (1 : ℝ) ∈
            LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) :=
          h.symm ▸ Submodule.mem_top
        simp at this
    exact (show Icc a b \ (Icc a b \ (Icc a b ∩ H)) = Icc a b ∩ H by
        ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto) ▸
      (sdiff_ae_eq_self.mpr (measure_mono_null (inter_subset_right.trans
        fun x (hx : x ∈ Icc a b \ (Icc a b ∩ H)) ↦
          le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩)
            (by simpa [a] using hx.1.1 0)) h0)).symm
  have hsum (x) : (∑ i : Fin (n + 1), w i • fderiv ℝ g x (Pi.single i 1)) = fderiv ℝ g x w := by
    simp_rw [← map_smul]; rw [← map_sum, ← pi_eq_sum_univ' w]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x ↦ w i • g x) (fun i x ↦ w i • fderiv ℝ g x) ∅ countable_empty
    (fun i ↦ ((hFc.comp e.symm.continuous).const_smul (w i)).continuousOn)
    (fun x hx i ↦ ((hFd (e.symm x) (by simpa [a, e] using (hx.1 0 (mem_univ 0)).1)).comp x
      e.symm.differentiableAt).hasFDerivAt.const_smul (w i))
    (by
      simpa only [smul_apply, hsum] using
        (hg_intH.mono_set inter_subset_right).congr_set_ae hIcc_ae)
  have hfp (i : Fin (n + 1)) (y : Fin n → ℝ) : g (i.insertNth (b i) y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := (norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) (b i) y) i).trans_lt (hbd _ hx)
      simp [b, abs_of_pos hR] at this
  have hfn (i : Fin (n + 1)) (y : Fin n → ℝ) : g (i.insertNth (a i) y) = 0 := by
    by_cases hi : i = 0
    · subst hi; exact hF0 _ (by simp [a, e])
    · exact image_eq_zero_of_notMem_tsupport fun hx ↦ by
        have := (norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) (a i) y) i).trans_lt (hbd _ hx)
        simp [a, hi, abs_of_pos hR] at this
  have hH0 : ∫ x in H, fderiv ℝ g x w ∂μX = 0 := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hH_open.measurableSet.nullMeasurableSet
        (inter_subset_right : Icc a b ∩ H ⊆ H)
        (Eventually.of_forall fun x hx ↦ by
          rw [fderiv_of_notMem_tsupport ℝ (f := g) fun hxs ↦ hx.2 ⟨⟨fun i ↦ ?_, fun i ↦
            (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).2.le⟩, hx.1⟩, zero_apply]
          dsimp only [a]; split_ifs with hi
          · exact hi ▸ hx.1.le
          · exact (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).1.le),
      ← setIntegral_congr_set hIcc_ae]
    simpa only [smul_apply, hsum, hfp, hfn, smul_zero, integral_zero, sub_self,
      Finset.sum_const_zero] using hdiv
  rw [hH0] at hpull; exact (mul_eq_zero.mp hpull.symm).resolve_left hκpos.ne'

end HalfSpaceDerivativeIntegral

section BoundaryDivergenceGlobal

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

private local instance (priority := high) : MeasurableSpace (ESp n) := extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (ESp n) := extChartAtBorelSpaceE

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
private lemma continuous_laplaceBeltrami_of_contMDiff {g : M → ℝ}
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 g) : Continuous (laplaceBeltrami (𝓡∂ (n + 1)) g) := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  rw [show laplaceBeltrami (𝓡∂ (n + 1)) g = divergence (𝓡∂ (n + 1)) (mgradient (𝓡∂ (n + 1)) g)
    from funext (laplaceBeltrami_def _ _)]
  exact (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
    (by simpa using contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))).continuous

omit [T2Space M] in
private lemma integral_divergence_eq_zero_of_tsupport_subset_boundary (α : M)
    {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X))
    (hXb : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, X x = 0)
    (hK : IsCompact (tsupport (α := ESp n) X))
    (hKs : tsupport (α := ESp n) X ⊆ (chartAt (EuclideanHalfSpace (n + 1)) α).source) :
    ∫ x, divergence (𝓡∂ (n + 1)) X x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M = 0 := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by norm_num; infer_instance
  set φ := extChartAt (𝓡∂ (n + 1)) α
  have hKs' : tsupport (α := ESp n) X ⊆ φ.source := by rwa [extChartAt_source]
  set K_E := φ '' tsupport (α := ESp n) X
  have hKc : IsCompact K_E := hK.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
  have him : K_E ⊆ φ.target := (φ.mapsTo.mono_left hKs').image_subset
  let g (k : Fin (finrank ℝ (ESp n))) (z : ESp n) : ℝ :=
    TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
      (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff
        (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k (φ.symm z) (X (φ.symm z))
  let F (k : Fin (finrank ℝ (ESp n))) : ESp n → ℝ := φ.target.indicator (g k)
  have hcoeff_md (k) : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (fun y ↦
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α y *
        (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff
          (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k y (X y))
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    have h1 := TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := 1) α
    have h2 := contMDiffOn_baseSet_localFrameCoeff (I := 𝓡∂ (n + 1))
      (e := trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α)
      (finBasis ℝ (ESp n)) (k := 1) hX.contMDiffOn k
    simp only [TangentBundle.trivializationAt_baseSet] at h1 h2; exact h1.mul h2
  have hg_cd (k) : ContDiffOn ℝ 1 (g k) φ.target :=
    contMDiffOn_iff_contDiffOn.1 <| (hcoeff_md k).comp (contMDiffOn_extChartAt_symm (n := 1) α)
      fun _ hz ↦ by rw [mem_preimage, ← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target hz
  have hF_notMem (k) {z} (hz : z ∉ K_E) : F k z = 0 := by
    by_cases ht : z ∈ φ.target
    · have hX0 : X (φ.symm z) = 0 :=
        image_eq_zero_of_notMem_tsupport (α := ESp n) fun h ↦ hz ⟨_, h, φ.right_inv ht⟩
      simp only [F, g, indicator_of_mem ht, hX0, map_zero, mul_zero]
    · exact indicator_of_notMem ht _
  have hF_ev0 (k) {z} (hz : z ∉ K_E) : F k =ᶠ[𝓝 z] 0 :=
    Eventually.mono (hKc.isClosed.isOpen_compl.mem_nhds hz) fun _ h ↦ hF_notMem k h
  have hF_nonpos (k) {z : ESp n} (hz : z 0 ≤ 0) : F k z = 0 := by
    by_cases ht : z ∈ φ.target
    · have hyb : φ.symm z ∈ (𝓡∂ (n + 1)).boundary M :=
        (mem_boundary_iff_extChartAt_zero α (φ.map_target ht)).mpr <| by
          rw [φ.right_inv ht]; exact le_antisymm hz (zero_le_coord_of_mem_extChartAt_target α ht)
      simp only [F, g, indicator_of_mem ht, hXb _ hyb, map_zero, mul_zero]
    · exact indicator_of_notMem ht _
  have hF_cont (k) : Continuous (F k) := by
    rw [← continuousOn_univ, ← show {z : ESp n | 0 ≤ z 0} ∪ {z : ESp n | z 0 ≤ 0} = univ by
      ext z; simp [le_total]]
    refine ContinuousOn.union_of_isClosed (fun z _ ↦ ?_)
      (continuousOn_const.congr fun _ hz ↦ hF_nonpos k hz)
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
      (isClosed_le (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const)
    by_cases ht : z ∈ φ.target
    · have hnhds : φ.target ∈ 𝓝[{w : ESp n | 0 ≤ w 0}] z := by
        rw [← range_modelWithCornersEuclideanHalfSpace]
        exact extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ (n + 1)) ht
      exact (((hg_cd k).continuousOn z ht).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw _) (indicator_of_mem ht _)
    · exact (continuousAt_const.congr (hF_ev0 k fun h ↦ ht (him h)).symm).continuousWithinAt
  have hF_cd_pos (k) : ContDiffOn ℝ 1 (F k) {z : ESp n | 0 < z 0} := fun z hz ↦ by
    by_cases ht : z ∈ φ.target
    · have hnhds := (isOpen_extChartAt_target_inter_pos α).mem_nhds ⟨ht, hz⟩
      exact ((((hg_cd k).mono inter_subset_left).contDiffAt hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw.1 _)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hF_ev0 k fun h ↦ ht (him h))).contDiffWithinAt
  have hF_int (k) (v : ESp n) : IntegrableOn (fun z ↦ fderiv ℝ (F k) z v)
      {z : ESp n | 0 < z 0} (finBasis ℝ (ESp n)).addHaar := by
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
      (((hg_cd k).continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target α) le_rfl).mono him)
    refine Integrable.mono'
      ((integrableOn_const (C := max B 0 * ‖v‖) (hs := hKc.measure_lt_top.ne)).integrable_indicator
        hKc.measurableSet |>.mono_measure Measure.restrict_le_self)
      (((hF_cd_pos k).continuousOn_fderiv_of_isOpen (isOpen_pos_coord n) le_rfl).clm_apply
        continuousOn_const |>.aestronglyMeasurable (isOpen_pos_coord n).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_pos_coord n).measurableSet] with z hz
    by_cases hzK : z ∈ K_E
    · rw [indicator_of_mem hzK]
      have ht := him hzK; have hnhds := (isOpen_extChartAt_target_inter_pos α).mem_nhds ⟨ht, hz⟩
      rw [Filter.EventuallyEq.fderiv_eq (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw.1 _),
        ← fderivWithin_eq_fderiv (uniqueDiffOn_extChartAt_target α z ht)
          (((hg_cd k).mono inter_subset_left).contDiffAt hnhds |>.differentiableAt one_ne_zero)]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hB z hzK).trans (le_max_left B 0)) (norm_nonneg v))
    · rw [indicator_of_notMem hzK, (hF_ev0 k hzK).fderiv_eq]; simp
  set s_int := (chartAt (EuclideanHalfSpace (n + 1)) α).source \ (𝓡∂ (n + 1)).boundary M
  have hs_int_meas : MeasurableSet s_int :=
    (show s_int = (chartAt (EuclideanHalfSpace (n + 1)) α).source \
      ((𝓡∂ (n + 1)).boundary M ∩ (chartAt (EuclideanHalfSpace (n + 1)) α).source) by
        ext x; simp [s_int]) ▸
      (chartAt (EuclideanHalfSpace (n + 1)) α).open_source.measurableSet.diff
        (measurableSet_boundary_inter_chart_source α)
  have him_int : φ '' s_int = φ.target ∩ {z : ESp n | 0 < z 0} := by
    ext z
    refine ⟨?_, fun ⟨ht, hz0⟩ ↦ ⟨φ.symm z, ⟨(by
      rw [← extChartAt_source (I := 𝓡∂ (n + 1))]
      exact φ.map_target ht), fun hxb ↦ by
        have h0 := (mem_boundary_iff_extChartAt_zero α (φ.map_target ht)).mp hxb
        rw [φ.right_inv ht] at h0; linarith [mem_ofPred.mp hz0]⟩, φ.right_inv ht⟩⟩
    rintro ⟨x, ⟨hxs, hxb⟩, rfl⟩; have hx' : x ∈ φ.source := by rwa [extChartAt_source]
    exact ⟨φ.map_source hx', lt_of_le_of_ne (zero_le_coord_of_mem_extChartAt_target α
      (φ.map_source hx')) fun h0 ↦ hxb ((mem_boundary_iff_extChartAt_zero α hx').mpr h0.symm)⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (chartAt (EuclideanHalfSpace (n + 1)) α).source) fun _ hx ↦
        divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1)) fun h ↦ hx (hKs h),
    ← setIntegral_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
      (riemannianVolume_boundary_eq_zero (n := n) (M := M)))),
    TauCeti.setIntegral_riemannianVolume_of_subset sdiff_subset hs_int_meas, him_int]
  simp_rw [smul_eq_mul]
  have hcongr : ∀ z ∈ φ.target ∩ {z : ESp n | 0 < z 0},
      chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) * divergence (𝓡∂ (n + 1)) X (φ.symm z) =
        ∑ k, fderiv ℝ (F k) z (finBasis ℝ (ESp n) k) := fun z hz ↦ by
    have hy : φ.symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
      rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target hz.1
    rw [TauCeti.chartVolumeDensity_mul_divergence α
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)
        ((hX _).mdifferentiableAt one_ne_zero)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mvfderiv_chartLocalFrame_of_pos α hz.1 hz.2 (((hcoeff_md k).contMDiffAt
        ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds hy)).mdifferentiableAt
        one_ne_zero)]
    have hev : (fun w ↦ chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm w) *
        (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff (𝓡∂ (n + 1))
          (finBasis ℝ (ESp n)) k (φ.symm w) (X (φ.symm w))) =ᶠ[𝓝 z] F k :=
      Eventually.mono ((isOpen_extChartAt_target_inter_pos α).mem_nhds hz) fun _ hw ↦
        (indicator_of_mem hw.1 (g k)).symm
    exact congrArg (· (finBasis ℝ (ESp n) k)) (hev.fderiv_eq (𝕜 := ℝ))
  rw [setIntegral_congr_fun (isOpen_extChartAt_target_inter_pos α).measurableSet hcongr,
    ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_pos_coord n).measurableSet.nullMeasurableSet inter_subset_right
      (Eventually.of_forall fun _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [(hF_ev0 k fun hKmem ↦ hz.2 ⟨him hKmem, hz.1⟩).fderiv_eq]; simp),
    integral_finsetSum _ fun k _ ↦ hF_int k (finBasis ℝ (ESp n) k)]
  exact Finset.sum_eq_zero fun k _ ↦
    integral_fderiv_halfSpace_eq_zero (hF_cont k) (HasCompactSupport.intro hKc fun _ ↦ hF_notMem k)
      (fun _ ↦ hF_nonpos k) (fun _ hz ↦ ((hF_cd_pos k).contDiffAt
        ((isOpen_pos_coord n).mem_nhds hz)).differentiableAt one_ne_zero) _ (hF_int k _)

/-- **The divergence theorem on a compact manifold with boundary**: every `C¹` vector field
vanishing on `∂M` has zero divergence integral against the Riemannian volume. -/
theorem integral_divergence_eq_zero_of_eq_zero_boundary
    {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X))
    (hXb : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, X x = 0) :
    ∫ x, divergence (𝓡∂ (n + 1)) X x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M = 0 := by
  classical
  have hc : HasCompactSupport (β := ESp n) X := (isClosed_tsupport (α := ESp n) X).isCompact
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡∂ (n + 1)) M
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  have hY (i : M) : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (fun x ↦ ρ i x • X x)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have hK (i : M) : IsCompact (tsupport (α := ESp n) (fun x ↦ ρ i x • X x)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hdiv (x : M) : divergence (𝓡∂ (n + 1)) X x =
      ∑ i ∈ hfin.toFinset, divergence (𝓡∂ (n + 1)) (fun x ↦ ρ i x • X x) x := by
    rw [← divergence_finsetSum (𝓡∂ (n + 1)) hfin.toFinset _ x fun i _ ↦
      (hY i x).mdifferentiableAt one_ne_zero]
    refine congrArg (divergence (𝓡∂ (n + 1)) · x) (funext fun y ↦ ?_)
    by_cases hy : X y = 0
    · simp [hy]
    · rw [← Finset.sum_smul, ρ.sum_finsupport' y (mem_univ y) fun i hi ↦ hfin.mem_toFinset.mpr
        ⟨y, subset_tsupport (ρ i) (by simpa [SmoothPartitionOfUnity.mem_finsupport] using hi),
          subset_tsupport (α := ESp n) X hy⟩, one_smul]
  rw [integral_congr_ae (Eventually.of_forall hdiv),
    integral_finsetSum _ fun i _ ↦ integrable_divergence (hY i) (hK i)]
  exact Finset.sum_eq_zero fun i _ ↦ integral_divergence_eq_zero_of_tsupport_subset_boundary i
    (hY i) (fun x hx ↦ by rw [hXb x hx, smul_zero]) (hK i)
    ((tsupport_smul_subset_left _ _).trans (hρ i))

/-- **Green's first identity with zero boundary values**: for a `C¹` function `f` vanishing on `∂M`
and a `C²` function `g` on a compact smooth Riemannian manifold with boundary,
`∫ f Δg dV = -∫ ⟪grad f, grad g⟫ dV`. -/
theorem integral_mul_laplaceBeltrami_of_eq_zero_boundary {f g : M → ℝ}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 g)
    (hfb : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, f x = 0) :
    ∫ x, f x * laplaceBeltrami (𝓡∂ (n + 1)) g x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      -∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) f x) (mgradient (𝓡∂ (n + 1)) g x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  have : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let X := mgradient (𝓡∂ (n + 1)) g
  have hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X) :=
    contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
  have hfX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (fun x ↦ f x • X x)) :=
    hf.smul_section hX
  have hpt (x : M) : divergence (𝓡∂ (n + 1)) (fun x ↦ f x • X x) x =
      f x * laplaceBeltrami (𝓡∂ (n + 1)) g x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) f x) (mgradient (𝓡∂ (n + 1)) g x) := by
    change divergence (𝓡∂ (n + 1)) (f • X) x = _
    rw [divergence_smul_function (𝓡∂ (n + 1)) f X x ((hf x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero), laplaceBeltrami_def, inner_mgradient]
  have hint1 : Integrable (fun x ↦ f x * laplaceBeltrami (𝓡∂ (n + 1)) g x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (hf.continuous.mul (continuous_laplaceBeltrami_of_contMDiff hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) f x) (mgradient (𝓡∂ (n + 1)) g x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    ((integrable_divergence hfX (isClosed_tsupport (α := ESp n) _).isCompact).sub hint1).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  have h0 := integral_divergence_eq_zero_of_eq_zero_boundary hfX fun x hx ↦ by
    rw [hfb x hx, zero_smul]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- **Energy identity for `-Δ + h` with homogeneous Dirichlet boundary condition**: for a `C²`
function `u` vanishing on `∂M` and a continuous potential `h`,
`∫ (-Δu + h u) u dV = ∫ (‖∇u‖² + h u²) dV`. -/
theorem integral_mul_neg_laplaceBeltrami_add_eq {u h : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (hh : Continuous h)
    (hub : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) :
    ∫ x, (-laplaceBeltrami (𝓡∂ (n + 1)) u x + h x * u x) * u x
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ x, (‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 + h x * u x ^ 2)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hgreen := integral_mul_laplaceBeltrami_of_eq_zero_boundary hu1 hu hub
  simp only [real_inner_self_eq_norm_sq] at hgreen
  have hint_lap : Integrable (fun x ↦ -(u x * laplaceBeltrami (𝓡∂ (n + 1)) u x)) dV :=
    ((hu1.continuous.mul (continuous_laplaceBeltrami_of_contMDiff hu)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).neg
  have hint_pot : Integrable (fun x ↦ h x * u x ^ 2) dV :=
    (hh.mul (hu1.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_grad : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2) dV :=
    ((continuous_norm_mgradient hu1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun x ↦ (-laplaceBeltrami (𝓡∂ (n + 1)) u x + h x * u x) * u x) =
      fun x ↦ -(u x * laplaceBeltrami (𝓡∂ (n + 1)) u x) + h x * u x ^ 2 by ext x; ring,
    integral_add hint_lap hint_pot, integral_neg, hgreen, neg_neg, integral_add hint_grad hint_pot]

end BoundaryDivergenceGlobal

/-! ### 2. Critical Sobolev Inequality with Zero Boundary Values -/

section OddReflection

variable {n : ℕ}

private def reflectZero (n : ℕ) : ESp n ≃ₗᵢ[ℝ] ESp n where
  toFun y := WithLp.toLp 2 fun i ↦ if i = 0 then -y i else y i
  invFun y := WithLp.toLp 2 fun i ↦ if i = 0 then -y i else y i
  map_add' _ _ := by ext i; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> ring
  left_inv _ := by ext i; dsimp; split_ifs <;> simp
  right_inv _ := by ext i; dsimp; split_ifs <;> simp
  norm_map' y := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp; split_ifs <;> simp

private lemma reflectZero_zero (y : ESp n) : (reflectZero n y) 0 = -y 0 := by simp [reflectZero]

private lemma reflectZero_invol (y : ESp n) : reflectZero n (reflectZero n y) = y :=
  (reflectZero n).left_inv y

private lemma reflectZero_fix {y : ESp n} (hy : y 0 = 0) : reflectZero n y = y := by
  ext i; change (if i = 0 then -y i else y i) = y i; split_ifs with h
  · rw [h, hy, neg_zero]
  · rfl

private local instance (priority := high) : MeasurableSpace (ESp n) := extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (ESp n) := extChartAtBorelSpaceE

private lemma addHaar_map_reflectZero :
    ((finBasis ℝ (ESp n)).addHaar).map (reflectZero n) = (finBasis ℝ (ESp n)).addHaar := by
  let R := reflectZero n; let μ : Measure (ESp n) := (finBasis ℝ (ESp n)).addHaar
  have _ : (μ.map R).IsAddHaarMeasure := R.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0, μ.map R = κ • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hsq : μ = (κ * κ) • μ := by
    have h1 : (μ.map R).map R = μ := by
      rw [Measure.map_map R.continuous.measurable R.continuous.measurable]
      simp [R, Function.comp_def, reflectZero_invol]
    rw [hκ, Measure.map_smul, hκ, smul_smul] at h1
    · exact h1.symm
    · exact R.continuous.measurable.aemeasurable
  have hκ1 : κ = 1 := by
    have heq : (1 : ℝ≥0∞) * μ (ball 0 1) = ((κ * κ : ℝ≥0) : ℝ≥0∞) * μ (ball 0 1) := by
      simpa [smul_apply, ENNReal.smul_def, smul_eq_mul] using
        congrArg (fun m : Measure _ ↦ m (ball 0 1)) hsq
    have hmul : (κ : ℝ) * κ = 1 := by
      exact_mod_cast (ENNReal.coe_inj.mp
        ((ENNReal.mul_left_inj (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne).mp heq)
        ).symm
    exact NNReal.eq (by push_cast; nlinarith [κ.coe_nonneg])
  rw [hκ, hκ1, one_smul]

private lemma contDiff_oddExtend {w : ESp n → ℝ} (hw : ContDiffOn ℝ 1 w {y | 0 ≤ y 0})
    (hw0 : ∀ y, y 0 = 0 → w y = 0) :
    let W : ESp n → ℝ := fun y ↦ if 0 ≤ y 0 then w y else -w (reflectZero n y)
    ContDiff ℝ 1 W ∧ (∀ y, 0 < y 0 → fderiv ℝ W y = fderiv ℝ w y) ∧
      (∀ y, y 0 < 0 → ‖fderiv ℝ W y‖ = ‖fderiv ℝ w (reflectZero n y)‖) := by
  intro W
  let R := reflectZero n; let RL : ESp n →L[ℝ] ESp n := R.toLinearIsometry.toContinuousLinearMap
  have hRL (y) : RL y = R y := rfl
  let Hpos : Set (ESp n) := {y | 0 ≤ y 0}; let Hneg : Set (ESp n) := {y | y 0 ≤ 0}
  have hUpos : UniqueDiffOn ℝ Hpos := by
    change UniqueDiffOn ℝ {y : ESp n | 0 ≤ y 0}
    rw [← range_modelWithCornersEuclideanHalfSpace (n + 1)]; exact (𝓡∂ (n + 1)).uniqueDiffOn
  have hunion : Hpos ∪ Hneg = univ := by ext y; simp [Hpos, Hneg, le_total]
  have hHnhds {y : ESp n} (hy : 0 < y 0) : Hpos ∈ 𝓝 y :=
    Filter.mem_of_superset ((isOpen_pos_coord n).mem_nhds hy) fun _ h ↦
      mem_ofPred.mpr (mem_ofPred.mp h).le
  have hmaps : MapsTo R Hneg Hpos := fun z hz ↦ by
    change 0 ≤ (R z) 0; rw [reflectZero_zero]; exact neg_nonneg.mpr (mem_ofPred.mp hz)
  have hW_neg (y : ESp n) (hy : y ∈ Hneg) : W y = -w (R y) := by
    dsimp only [W]; split_ifs with h
    · have hy0 := le_antisymm (mem_ofPred.mp hy) h; rw [reflectZero_fix hy0, hw0 y hy0, neg_zero]
    · rfl
  let D : ESp n → ESp n →L[ℝ] ℝ := fun y ↦
    if 0 ≤ y 0 then fderivWithin ℝ w Hpos y else -((fderivWithin ℝ w Hpos (R y)).comp RL)
  have hL_symm {y : ESp n} (hy0 : y 0 = 0) :
      -((fderivWithin ℝ w Hpos (R y)).comp RL) = fderivWithin ℝ w Hpos y := by
    rw [reflectZero_fix hy0]
    have hfd := ((hw y (mem_ofPred.mpr (le_of_eq hy0.symm))).differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt
    ext v
    have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (v + R v)) (v + R v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v + R v)).const_add y
    have hline0 (t : ℝ) : (y + t • (v + R v)) 0 = 0 := by simp [hy0, R, reflectZero_zero]
    have hcomp := (show HasFDerivWithinAt w _ Hpos (y + (0 : ℝ) • (v + R v)) by simpa using hfd
      ).comp_hasDerivWithinAt (0 : ℝ) (hγ.hasDerivWithinAt (s := univ))
      fun t _ ↦ show 0 ≤ (y + t • (v + R v)) 0 from (hline0 t).symm.le
    rw [hasDerivWithinAt_univ] at hcomp
    have hker : fderivWithin ℝ w Hpos y (v + R v) = 0 := hcomp.unique
      ((funext fun t ↦ hw0 _ (hline0 t) : (w ∘ fun t : ℝ ↦ y + t • (v + R v)) = 0) ▸
        hasDerivAt_const 0 (0 : ℝ))
    rw [map_add] at hker; simp only [neg_apply, ContinuousLinearMap.comp_apply, hRL]; linarith
  have hW_fd (y : ESp n) : HasFDerivAt W (D y) y := by
    rcases lt_trichotomy (0 : ℝ) (y 0) with hy | hy | hy
    · have hnhds := hHnhds hy
      simpa [D, hy.le] using ((((hw y (mem_ofPred.mpr hy.le)).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt).hasFDerivAt hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hz ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hz).elim)
    · have hy0 : y 0 = 0 := hy.symm
      have hpos : HasFDerivWithinAt W (fderivWithin ℝ w Hpos y) Hpos y :=
        (((hw y (mem_ofPred.mpr (le_of_eq hy0.symm))).differentiableWithinAt
          one_ne_zero).hasFDerivWithinAt).congr
          (fun _ hz ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hz).elim) (by simp [W, hy0])
      have hneg := ((((hw (R y) (mem_ofPred.mpr (by simp [R, reflectZero_zero, hy0]))
        ).differentiableWithinAt one_ne_zero).hasFDerivWithinAt).comp y
        (RL.hasFDerivAt.hasFDerivWithinAt (s := Hneg)) hmaps).neg
      rw [hL_symm hy0] at hneg
      have hu := hpos.union (hneg.congr hW_neg (hW_neg y (mem_ofPred.mpr (le_of_eq hy0))))
      rw [hunion, hasFDerivWithinAt_univ] at hu; simpa [D, hy0] using hu
    · have hRpos : 0 < (R y) 0 := by simp [R, reflectZero_zero, hy]
      have hfd := ((((hw (R y) (mem_ofPred.mpr hRpos.le)).differentiableWithinAt
        one_ne_zero).hasFDerivWithinAt).hasFDerivAt (hHnhds hRpos)).comp y RL.hasFDerivAt |>.neg
      simpa [D, not_le.mpr hy] using hfd.congr_of_eventuallyEq (Eventually.mono
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const).mem_nhds
          hy)
        fun _ hz ↦ ite_eq_right_iff.mpr fun hp ↦ (not_le.mpr hz hp).elim)
  have hD_cont : Continuous D := by
    rw [← continuousOn_univ, ← hunion]
    refine ContinuousOn.union_of_isClosed
      ((hw.continuousOn_fderivWithin hUpos le_rfl).congr fun _ hy ↦ by
        simp [D, Hpos, mem_ofPred.mp hy])
      (((((ContinuousLinearMap.compL ℝ (ESp n) (ESp n) ℝ).flip RL).continuous.comp_continuousOn
        ((hw.continuousOn_fderivWithin hUpos le_rfl).comp R.continuous.continuousOn
          hmaps)).neg).congr
        fun _ hy ↦ by
          dsimp only [D]; split_ifs with h
          · exact (hL_symm (le_antisymm (mem_ofPred.mp hy) h)).symm
          · rfl)
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
      (isClosed_le (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun y ↦ (hW_fd y).differentiableAt,
      hD_cont.congr fun y ↦ (hW_fd y).fderiv.symm⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [(hW_fd y).fderiv]
    simp only [D, hy.le, ↓reduceIte]
    exact fderivWithin_of_mem_nhds (hHnhds hy)
  · have hRpos : 0 < (R y) 0 := by simp [R, reflectZero_zero, hy]
    rw [(hW_fd y).fderiv]; simp only [D, not_le.mpr hy, ↓reduceIte, norm_neg,
      fderivWithin_of_mem_nhds (hHnhds hRpos)]
    refine le_antisymm ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) R.toLinearIsometry.norm_toContinuousLinearMap_le)) ?_
    conv_lhs => rw [show fderiv ℝ w (R y) = ((fderiv ℝ w (R y)).comp RL).comp RL by
      ext v; simp [hRL, R, reflectZero_invol]]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) R.toLinearIsometry.norm_toContinuousLinearMap_le)

end OddReflection

section BoundarySobolevPoincare

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

private local instance (priority := high) : MeasurableSpace (ESp n) := extChartAtMeasurableSpaceE

private local instance (priority := high) : BorelSpace (ESp n) := extChartAtBorelSpaceE

private lemma exists_mem_nhds_eLpNorm_restrict_le_of_eq_zero_boundary [LindelofSpace M]
    {p p' : ℝ≥0} (hp : 1 ≤ p) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (n + 1 : ℝ)⁻¹) (c : M) :
    ∃ V ∈ 𝓝 c, ∃ C : ℝ≥0, ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      eLpNorm u p' ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V) ≤
        C * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p
              (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) +
            eLpNorm u p (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
  classical
  obtain ⟨C₁, hC₁, r, hr, hrt, hball⟩ := exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) c
  set φ := extChartAt (𝓡∂ (n + 1)) c; set μ : Measure (ESp n) := (finBasis ℝ (ESp n)).addHaar
  set ρ := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hρc : 0 < ρ c :=
    TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  let b : ContDiffBump (φ c) := ⟨r / 2, r, by positivity, by linarith⟩
  have hbr : closedBall (φ c) b.rOut ⊆ ball (φ c) (2 * r) :=
    closedBall_subset_ball (by change r < 2 * r; linarith)
  obtain ⟨G, hG⟩ := ((b.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG (φ c))
  set Hpos : Set (ESp n) := {y | 0 ≤ y 0}; set Ω : Set (ESp n) := ball (φ c) (2 * r) ∩ {y | 0 < y 0}
  set Ωin : Set (ESp n) := ball (φ c) b.rIn ∩ {y | 0 < y 0}
  have hΩ_open : IsOpen Ω := isOpen_ball.inter (isOpen_pos_coord n)
  have hΩin_open : IsOpen Ωin := isOpen_ball.inter (isOpen_pos_coord n)
  have hΩ_sub : Ω ⊆ ball (φ c) (2 * r) ∩ range (𝓡∂ (n + 1)) := fun _ hy ↦
    ⟨hy.1, (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ (mem_ofPred.mp hy.2).le⟩
  have hΩin_sub : Ωin ⊆ Ω :=
    inter_subset_inter_left _ (ball_subset_ball (by change r / 2 ≤ 2 * r; linarith))
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le one_pos (by exact_mod_cast hp)
  set K : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ p
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * ρ c) ^ (p' : ℝ)⁻¹
  set D : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * ENNReal.ofReal (C₁ + G) * ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹
  have hA : A ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hD : D ≠ (∞ : ℝ≥0∞) := by
    have : (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
    have : ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    finiteness
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ c) b.rIn, inter_mem (extChartAt_source_mem_nhds c)
    ((continuousAt_extChartAt c).preimage_mem_nhds (ball_mem_nhds _ b.rIn_pos)),
    (A * K * D).toNNReal, fun u hu hub ↦ ?_⟩
  rcases eq_or_ne p' 0 with rfl | hp'0
  · simp [eLpNorm_exponent_zero hu.continuous.aestronglyMeasurable]
  have hp'_pos : (0 : ℝ) < p' := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp'0)
  set w : ESp n → ℝ := φ.target.indicator fun y ↦ b y * u (φ.symm y)
  have hw_cd : ContDiffOn ℝ 1 w Hpos := fun y hy ↦ by
    by_cases hyb : y ∈ ball (φ c) (2 * r)
    · have hsub : ball (φ c) (2 * r) ∩ Hpos ⊆ φ.target := fun _ hz ↦
        hrt ⟨hz.1, (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ hz.2⟩
      have hnhds : ball (φ c) (2 * r) ∩ Hpos ∈ 𝓝[Hpos] y :=
        inter_comm _ _ ▸ inter_mem_nhdsWithin Hpos (isOpen_ball.mem_nhds hyb)
      exact ((b.contDiff (n := 1)).contDiffWithinAt.mul
        (((((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).mono hsub) y
          ⟨hyb, hy⟩).mono_of_mem_nhdsWithin hnhds)).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hz ↦ indicator_of_mem (hsub hz) _)
        (indicator_of_mem (hsub ⟨hyb, hy⟩) _)
    · exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Eventually.mono
        (isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ hyb (hbr hm)) fun z hz ↦ by
          have hb0 := b.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using hz))
          by_cases ht : z ∈ φ.target <;> simp [w, ht, hb0])).contDiffWithinAt
  have hw0 (y : ESp n) (hy0 : y 0 = 0) : w y = 0 := by
    by_cases ht : y ∈ φ.target
    · simp [w, indicator_of_mem ht, hub _ ((mem_boundary_iff_extChartAt_zero c
        (φ.map_target ht)).mpr (by rw [φ.right_inv ht, hy0]))]
    · exact indicator_of_notMem ht _
  set W : ESp n → ℝ := fun y ↦ if 0 ≤ y 0 then w y else -w (reflectZero n y)
  obtain ⟨hW_cd, hW_pos, hW_neg⟩ := contDiff_oddExtend hw_cd hw0
  have hW_cs : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (φ c) b.rOut).union
      ((isCompact_closedBall (φ c) b.rOut).image (reflectZero n).continuous)) fun y hy ↦ by
    by_contra hnot; apply hy
    have h1 : y ∉ closedBall (φ c) b.rOut := fun h ↦ hnot (Or.inl h)
    have h2 : reflectZero n y ∉ closedBall (φ c) b.rOut := fun h ↦
      hnot (Or.inr ⟨reflectZero n y, h, reflectZero_invol y⟩)
    have hb1 := b.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using h1))
    have hb2 := b.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using h2))
    have hw1 : w y = 0 := by by_cases ht : y ∈ φ.target <;> simp [w, ht, hb1]
    have hw2 : w (reflectZero n y) = 0 := by
      by_cases ht : reflectZero n y ∈ φ.target <;> simp [w, ht, hb2]
    dsimp only [W]; split_ifs <;> simp [hw1, hw2]
  have hGNS : eLpNorm W p' μ ≤ K * eLpNorm (fderiv ℝ W) p μ :=
    eLpNorm_le_eLpNorm_fderiv_of_eq μ hW_cd hW_cs hp (by simp)
      (by simpa [finrank_euclideanSpace_fin] using hp')
  have hloc : eLpNorm u p' (dV.restrict (φ.source ∩ φ ⁻¹' ball (φ c) b.rIn)) ≤
      A * eLpNorm W p' μ := by
    rw [Measure.restrict_congr_set (chart_ball_ae_eq_inter_pos c b.rIn),
      show A = ENNReal.ofReal ((2 * ρ c) ^ (p' : ℝ)⁻¹) by
        dsimp only [A]; rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]]
    refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le₂ (w := W)
      (Real.rpow_nonneg (mul_nonneg zero_le_two hρc.le) _) ENNReal.coe_ne_top
      hu.continuous.aestronglyMeasurable ?_
    simp only [ENNReal.coe_toReal]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp'_pos.ne', Real.rpow_one,
      TauCeti.setLIntegral_riemannianVolume_inter_preimage c hΩin_open
        (hΩin_sub.trans (hΩ_sub.trans hrt))]
    calc ∫⁻ y in Ωin, ENNReal.ofReal (ρ (φ.symm y)) * ‖u (φ.symm y)‖ₑ ^ (p' : ℝ) ∂μ
        ≤ ∫⁻ y in Ωin, ENNReal.ofReal (2 * ρ c) * ‖W y‖ₑ ^ (p' : ℝ) ∂μ :=
          setLIntegral_mono' hΩin_open.measurableSet fun y hy ↦ by
            have hy0 : 0 ≤ y 0 := (mem_ofPred.mp hy.2).le
            rw [show W y = u (φ.symm y) by simp [W, w, hy0, hrt (hΩ_sub (hΩin_sub hy)),
              b.one_of_mem_closedBall (ball_subset_closedBall hy.1)]]
            gcongr; exact (hball y (hΩ_sub (hΩin_sub hy))).2.2.le
      _ = ENNReal.ofReal (2 * ρ c) * ∫⁻ y in Ωin, ‖W y‖ₑ ^ (p' : ℝ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * ρ c) * ∫⁻ y, ‖W y‖ₑ ^ (p' : ℝ) ∂μ :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
  have hDW_int : ∫⁻ y, ‖fderiv ℝ W y‖ₑ ^ (p : ℝ) ∂μ =
      2 * ∫⁻ y in {y : ESp n | 0 < y 0}, ‖fderiv ℝ w y‖ₑ ^ (p : ℝ) ∂μ := by
    have hzero0 : μ {y : ESp n | y 0 = 0} = 0 := by
      rw [show {y : ESp n | y 0 = 0} = (TauCeti.euclideanHalfSpaceBoundary n : Set _) by
        ext y; exact TauCeti.mem_euclideanHalfSpaceBoundary.symm]
      exact Measure.addHaar_submodule μ _ (euclideanHalfSpaceBoundary_ne_top n)
    have hsplit : (univ : Set (ESp n)) =ᵐ[μ] {y | 0 < y 0} ∪ {y | y 0 < 0} :=
      (show (univ : Set _) \ ((univ : Set _) \ ({y : ESp n | 0 < y 0} ∪ {y | y 0 < 0})) =
        {y | 0 < y 0} ∪ {y | y 0 < 0} by ext; simp) ▸
        (sdiff_ae_eq_self.mpr (measure_mono_null (inter_subset_right.trans fun _ hy ↦ by
          simp only [Set.mem_sdiff, mem_univ, mem_union, mem_ofPred_eq, not_or, not_lt,
            true_and] at hy; exact le_antisymm hy.1 hy.2) hzero0)).symm
    have hneg_open : IsOpen {y : ESp n | y 0 < 0} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const
    rw [← setLIntegral_univ, Measure.restrict_congr_set hsplit,
      lintegral_union hneg_open.measurableSet
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (mem_ofPred.mp h1).le (mem_ofPred.mp h2)),
      setLIntegral_congr_fun (isOpen_pos_coord n).measurableSet fun y hy ↦ by rw [hW_pos y hy],
      setLIntegral_congr_fun hneg_open.measurableSet fun y hy ↦ by
        rw [← ofReal_norm, hW_neg y hy, ofReal_norm]]
    have hmap : (μ.restrict {y : ESp n | y 0 < 0}).map (reflectZero n) =
        μ.restrict {y | 0 < y 0} := by
      rw [← show (reflectZero n : _ → _) ⁻¹' {z | 0 < z 0} = {y | y 0 < 0} by
          ext y; simp [reflectZero_zero],
        ← Measure.restrict_map (reflectZero n).continuous.measurable
          (isOpen_pos_coord n).measurableSet]
      dsimp only [μ]; rw [addHaar_map_reflectZero]
    have hme : MeasurableEmbedding (reflectZero n : ESp n → ESp n) :=
      (reflectZero n).toHomeomorph.measurableEmbedding
    rw [← hmap, hme.lintegral_map, two_mul]
  have hDw_pt {y : ESp n} (hy : 0 < y 0) : ‖fderiv ℝ w y‖ ≤
      if y ∈ Ω then C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖ + G * ‖u (φ.symm y)‖ else 0 := by
    split_ifs with hyΩ
    · have hnhds := hΩ_open.mem_nhds hyΩ
      have hu_d : DifferentiableAt ℝ (fun x ↦ u (φ.symm x)) y :=
        ((((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.mono
          (hΩ_sub.trans hrt)).contDiffAt hnhds).differentiableAt one_ne_zero)
      rw [Filter.EventuallyEq.fderiv_eq (Eventually.mono hnhds fun _ hz ↦
            indicator_of_mem (hrt (hΩ_sub hz)) _),
        fderiv_fun_mul ((b.contDiff (n := 1)).differentiable one_ne_zero y) hu_d]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      have h1 : b y * ‖fderiv ℝ (fun x ↦ u (φ.symm x)) y‖ ≤
          C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) (b.le_one (x := y))).trans
          ((hball y (hΩ_sub hyΩ)).1 u)
      have h2 := mul_le_mul_of_nonneg_right (hG y) (norm_nonneg (u (φ.symm y)))
      linarith
    · have hev0 : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Eventually.mono
        (isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦ hyΩ ⟨hbr hm, hy⟩) fun z hz ↦ by
          have hb0 := b.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using hz))
          by_cases ht : z ∈ φ.target <;> simp [w, ht, hb0]
      rw [hev0.fderiv_eq]; simp
  have hDW_le : eLpNorm (fderiv ℝ W) p μ ≤
      D * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV + eLpNorm u p dV) := by
    have hfw_asm : AEStronglyMeasurable (fderiv ℝ w) (μ.restrict {y : ESp n | 0 < y 0}) :=
      ((hW_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable.restrict).congr
        ((ae_restrict_mem (isOpen_pos_coord n).measurableSet).mono fun _ hy ↦ hW_pos _ hy)
    have hW_eLp : eLpNorm (fderiv ℝ W) p μ =
        (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * eLpNorm (fderiv ℝ w) p (μ.restrict {y : ESp n | 0 < y 0}) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr (by positivity))
            ENNReal.coe_ne_top (hW_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.coe_ne_zero.mpr (by positivity))
            ENNReal.coe_ne_top hfw_asm]
      simp only [ENNReal.coe_toReal, one_div]
      change (∫⁻ x, ‖fderiv ℝ W x‖ₑ ^ (p : ℝ) ∂μ) ^ (p : ℝ)⁻¹ = _
      rw [hDW_int, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hpull_eLp {f : M → ℝ} (hf : Continuous f) :
        eLpNorm (fun y ↦ f (φ.symm y)) p (μ.restrict Ω) ≤
          ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹ * eLpNorm f p dV := by
      rw [show ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹ = ENNReal.ofReal ((ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹) by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]]
      refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le₂ (w := f)
        (Real.rpow_nonneg (inv_nonneg.mpr (half_pos hρc).le) _) ENNReal.coe_ne_top
        ((hf.comp_continuousOn ((continuousOn_extChartAt_symm c).mono
          (hΩ_sub.trans hrt))).aestronglyMeasurable hΩ_open.measurableSet) ?_
      simp only [ENNReal.coe_toReal]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      exact TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral c hΩ_open (hΩ_sub.trans hrt)
        (by positivity) (fun y hy ↦ (hball y (hΩ_sub hy)).2.1.le) fun x ↦ ‖f x‖ₑ ^ (p : ℝ)
    have hsm1 : eLpNorm (fun y ↦ C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖) p (μ.restrict Ω) =
        ENNReal.ofReal C₁ *
          eLpNorm (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖) p (μ.restrict Ω) := by
      simpa [Pi.smul_def, smul_eq_mul, eNorm_eq_nnNorm, ← Real.eNorm_eq_ofReal hC₁.le] using
        eLpNorm_const_smul C₁ (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖) p (μ.restrict Ω)
    have hsm2 : eLpNorm (fun y ↦ G * ‖u (φ.symm y)‖) p (μ.restrict Ω) =
        ENNReal.ofReal G * eLpNorm (fun y ↦ u (φ.symm y)) p (μ.restrict Ω) := by
      have h := eLpNorm_const_smul G (fun y ↦ ‖u (φ.symm y)‖) p (μ.restrict Ω)
      rw [eLpNorm_norm (fun y ↦ u (φ.symm y)) ((hu.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm c).mono (hΩ_sub.trans hrt))).aestronglyMeasurable
        hΩ_open.measurableSet)] at h
      simpa [Pi.smul_def, smul_eq_mul, eNorm_eq_nnNorm, ← Real.eNorm_eq_ofReal hG0] using h
    have hgrad_le := hpull_eLp (continuous_norm_mgradient hu)
    have hu_le := hpull_eLp hu.continuous
    have hC1_le : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (C₁ + G) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hG_le : ENNReal.ofReal G ≤ ENNReal.ofReal (C₁ + G) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    rw [hW_eLp]
    calc (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * eLpNorm (fderiv ℝ w) p (μ.restrict {y | 0 < y 0})
        ≤ (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * eLpNorm (Ω.indicator fun y ↦
            C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖ + G * ‖u (φ.symm y)‖) p
              (μ.restrict {y | 0 < y 0}) := by
          gcongr; exact eLpNorm_mono_ae_real hfw_asm ((ae_restrict_mem
            (isOpen_pos_coord n).measurableSet).mono fun y hy ↦ by
              have h := hDw_pt hy
              by_cases hyΩ : y ∈ Ω
              · rw [indicator_of_mem hyΩ]; simpa only [hyΩ, ↓reduceIte] using h
              · rw [indicator_of_notMem hyΩ]; simpa only [hyΩ, ↓reduceIte] using h)
      _ = (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * eLpNorm (fun y ↦ C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖ +
            G * ‖u (φ.symm y)‖) p (μ.restrict Ω) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ_open.measurableSet.nullMeasurableSet,
            Measure.restrict_restrict_of_subset inter_subset_right]
      _ ≤ (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * (ENNReal.ofReal C₁ *
            eLpNorm (fun y ↦ ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖) p (μ.restrict Ω) +
          ENNReal.ofReal G * eLpNorm (fun y ↦ u (φ.symm y)) p (μ.restrict Ω)) := by
          gcongr; rw [← hsm1, ← hsm2]; exact eLpNorm_add_le (by exact_mod_cast hp)
      _ ≤ (2 : ℝ≥0∞) ^ (p : ℝ)⁻¹ * (ENNReal.ofReal (C₁ + G) *
            (ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹
            * eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV) +
          ENNReal.ofReal (C₁ + G) *
            (ENNReal.ofReal (ρ c / 2)⁻¹ ^ (p : ℝ)⁻¹ * eLpNorm u p dV)) := by
          gcongr
      _ = D * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV + eLpNorm u p dV) := by
          dsimp only [D]; ring
  calc eLpNorm u p' (dV.restrict (φ.source ∩ φ ⁻¹' ball (φ c) b.rIn))
      ≤ A * (K * (D * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV + eLpNorm u p dV))) :=
        hloc.trans (by gcongr; exact hGNS.trans (by gcongr))
    _ = (A * K * D).toNNReal * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV +
          eLpNorm u p dV) := by rw [ENNReal.coe_toNNReal (by finiteness)]; ring

/-- **Sobolev inequality on a compact Riemannian manifold with boundary (zero boundary values)**:
for `1 ≤ p` and conjugate exponent `(p')⁻¹ = p⁻¹ - (n + 1)⁻¹`, there exists `C : ℝ≥0` such that
every `C¹` function vanishing on `∂M` satisfies `‖u‖_{L^{p'}} ≤ C (‖∇u‖_{Lᵖ} + ‖u‖_{Lᵖ})`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_mgradient_add_of_eq_zero_boundary [CompactSpace M]
    {p p' : ℝ≥0} (hp : 1 ≤ p) (hp' : (p' : ℝ)⁻¹ = p⁻¹ - (n + 1 : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      eLpNorm u p' (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤
        C * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p
              (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) +
            eLpNorm u p (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) := by
  choose V hV C hC using
    exists_mem_nhds_eLpNorm_restrict_le_of_eq_zero_boundary (n := n) (M := M) hp hp'
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun c _ ↦ hV c
  rcases eq_or_ne p' 0 with rfl | hp'0
  · exact ⟨0, fun u hu _ ↦ by simp [eLpNorm_exponent_zero hu.continuous.aestronglyMeasurable]⟩
  have hp'1 : (1 : ℝ≥0∞) ≤ p' := by
    have hp'R : 0 < (p' : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp'0)
    have hp1 : ((p⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hp
    have hnR : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.2 (by positivity)
    exact_mod_cast (show (1 : ℝ) ≤ p' by rw [← inv_le_inv₀ hp'R one_pos, inv_one]; linarith)
  refine ⟨∑ c ∈ t, C c, fun u hu hub ↦ ?_⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  calc eLpNorm u p' dV = eLpNorm u p' (dV.restrict univ) := by rw [Measure.restrict_univ]
    _ ≤ eLpNorm u p' (dV.restrict (⋃ c ∈ t, V c)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono ht le_rfl)
    _ ≤ ∑ c ∈ t, eLpNorm u p' (dV.restrict (V c)) := eLpNorm_restrict_biUnion_finset_le u hp'1 t V
    _ ≤ ∑ c ∈ t, C c * (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) p dV + eLpNorm u p dV) :=
        Finset.sum_le_sum fun c _ ↦ hC c u hu hub
    _ = _ := by push_cast; rw [Finset.sum_mul]

/-- **Critical `H¹` Sobolev inequality in integral form (zero boundary values)**: on a compact
Riemannian `(n + 1)`-manifold with boundary of dimension `n + 1 ≥ 3`, with critical exponent
`N = 2(n + 1)/(n - 1)`, there exists `K > 0` such that every `C¹` function vanishing on `∂M`
satisfies `(∫ |u|^N dV)^(2/N) ≤ K (∫ ‖∇u‖² dV + ∫ u² dV)`. -/
theorem exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add_of_eq_zero_boundary
    [CompactSpace M] (hn : 2 ≤ n) :
    let N : ℝ := 2 * (n + 1 : ℝ) / ((n + 1 : ℝ) - 2)
    ∃ K : ℝ, 0 < K ∧ ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      (∫ x, |u x| ^ N ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ^ (2 / N) ≤
        K * (∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
          ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  intro N
  have hn' : (2 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (show 2 < n + 1 by omega)
  have hN : 0 < N := div_pos (by positivity) (by linarith)
  have hp' : (N.toNNReal : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ := by
    rw [Real.coe_toNNReal _ hN.le, NNReal.coe_ofNat]; dsimp only [N]; field_simp
  obtain ⟨K, hK⟩ := exists_eLpNorm_le_mul_eLpNorm_mgradient_add_of_eq_zero_boundary
    (n := n) (M := M) one_le_two hp'
  refine ⟨2 * ((K : ℝ) + 1) ^ 2, by positivity, fun u hu hub ↦ ?_⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set A := ∫ x, |u x| ^ N ∂dV
  set B := ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂dV; set D := ∫ x, u x ^ 2 ∂dV
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
  have hsob : A ^ N⁻¹ ≤ K * (B ^ (2 : ℝ)⁻¹ + D ^ (2 : ℝ)⁻¹) := by
    have h := hK u hu hub
    rw [show (N.toNNReal : ℝ≥0∞) = ENNReal.ofReal N from rfl, ENNReal.coe_ofNat,
      hu.continuous.eLpNorm_eq_integral_rpow_norm (by simpa using hN) ENNReal.ofReal_ne_top,
      (continuous_norm_mgradient hu).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      hu.continuous.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h
    simp only [ENNReal.toReal_ofReal hN.le, ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_norm,
      Real.rpow_two, sq_abs] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans_eq (by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_add (by positivity) (by positivity)]))
  have hsq (X : ℝ) (hX : 0 ≤ X) (q : ℝ) (hq : q ≠ 0) : (X ^ q⁻¹) ^ 2 = X ^ (2 / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; congr 1; field_simp; norm_num
  have h2 := pow_le_pow_left₀ (by positivity) hsob 2; rw [hsq A hA N hN.ne'] at h2
  have hB2 := hsq B hB 2 two_ne_zero; have hD2 := hsq D hD 2 two_ne_zero
  rw [div_self two_ne_zero, Real.rpow_one] at hB2 hD2
  calc A ^ (2 / N) ≤ (K * (B ^ (2 : ℝ)⁻¹ + D ^ (2 : ℝ)⁻¹)) ^ 2 := h2
    _ ≤ ((K : ℝ) + 1) ^ 2 * (2 * ((B ^ (2 : ℝ)⁻¹) ^ 2 + (D ^ (2 : ℝ)⁻¹) ^ 2)) := by
        rw [mul_pow]; gcongr
        · linarith [K.coe_nonneg]
        · nlinarith [sq_nonneg (B ^ (2 : ℝ)⁻¹ - D ^ (2 : ℝ)⁻¹)]
    _ = 2 * ((K : ℝ) + 1) ^ 2 * (B + D) := by rw [hB2, hD2]; ring

/-! ### 3. Dirichlet–Poincaré Inequality and Coercivity -/

private lemma exists_isOpen_eLpNorm_restrict_sub_le_boundary [LindelofSpace M] (c : M) :
    ∃ V, IsOpen V ∧ c ∈ V ∧ ∃ C : ℝ≥0, ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      ∃ a : ℝ, eLpNorm (fun x ↦ u x - a) 2 ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V) ≤
        C * eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) 2
          (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  obtain ⟨C₁, hC₁, r, hr, hrt, hball⟩ := exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) c
  set φ := extChartAt (𝓡∂ (n + 1)) c; set μ : Measure (ESp n) := (finBasis ℝ (ESp n)).addHaar
  set ρ := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hρc : 0 < ρ c :=
    TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  set Ω : Set (ESp n) := ball (φ c) r ∩ {y | 0 < y 0}
  have hΩ_open : IsOpen Ω := isOpen_ball.inter (isOpen_pos_coord n)
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb hab ↦
    ⟨(convex_ball (φ c) r) hx.1 hy.1 ha hb hab, mem_ofPred.mpr (by
      have hx0 : 0 < x 0 := mem_ofPred.mp hx.2; have hy0 : 0 < y 0 := mem_ofPred.mp hy.2
      change 0 < a * x 0 + b * y 0; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith)⟩
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨φ c + (r / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_one, mul_one]; linarith
    · have hge := zero_le_coord_of_mem_extChartAt_target (n := n) c
        (mem_extChartAt_target (I := 𝓡∂ (n + 1)) c)
      exact mem_ofPred.mpr (by change 0 < (φ c) 0 + (r / 2) * 1; linarith)
  have hΩ_sub : Ω ⊆ ball (φ c) (2 * r) ∩ range (𝓡∂ (n + 1)) := fun _ hy ↦
    ⟨ball_subset_ball (by linarith) hy.1,
      (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ (mem_ofPred.mp hy.2).le⟩
  set K := μ.real (ball 0 1) * diam Ω ^ (finrank ℝ (ESp n) + 1) / μ.real Ω
  have hK : 0 ≤ K := by positivity
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ c) r, isOpen_extChartAt_preimage' c isOpen_ball,
    ⟨mem_extChartAt_source c, mem_ball_self hr⟩, NNReal.mk (4 * K * C₁) (by positivity),
    fun u hu ↦ ⟨⨍ y in Ω, u (φ.symm y) ∂μ, ?_⟩⟩
  set a := ⨍ y in Ω, u (φ.symm y) ∂μ
  have hv : ContDiffOn ℝ 1 (fun y ↦ u (φ.symm y)) Ω :=
    (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.mono (hΩ_sub.trans hrt)
  rw [Measure.restrict_congr_set (chart_ball_ae_eq_inter_pos c r), ← ENNReal.ofReal_eq_coe_nnreal]
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) ENNReal.ofNat_ne_top
    (hu.continuous.sub continuous_const).aestronglyMeasurable ?_
  simp only [ENNReal.toReal_ofNat, eNorm_norm]
  have hscal : ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal (K ^ (2 : ℝ)) *
      (ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal (ρ c / 2)⁻¹)) ≤
      ENNReal.ofReal ((4 * K * C₁) ^ (2 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hC₁.le (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num [Real.rpow_two]; field_simp; nlinarith [sq_nonneg (K * C₁)]
  calc ∫⁻ x in φ.source ∩ φ ⁻¹' Ω, ‖u x - a‖ₑ ^ (2 : ℝ) ∂dV
      = ∫⁻ y in Ω, ENNReal.ofReal (ρ (φ.symm y)) * ‖u (φ.symm y) - a‖ₑ ^ (2 : ℝ) ∂μ :=
        TauCeti.setLIntegral_riemannianVolume_inter_preimage c hΩ_open (hΩ_sub.trans hrt)
          fun x ↦ ‖u x - a‖ₑ ^ (2 : ℝ)
    _ ≤ ENNReal.ofReal (2 * ρ c) * ∫⁻ y in Ω, ‖u (φ.symm y) - a‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' hΩ_open.measurableSet fun y hy ↦
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hball y (hΩ_sub hy)).2.2.le) bot_le
    _ ≤ ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal (K ^ (2 : ℝ)) *
          ∫⁻ y in Ω, ‖fderiv ℝ (fun y ↦ u (φ.symm y)) y‖ₑ ^ (2 : ℝ) ∂μ) := by
        gcongr; exact TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex hΩ_conv
          (isBounded_ball.subset inter_subset_left) hv subset_rfl
          (hΩ_open.measure_pos μ hΩ_ne).ne' one_le_two
    _ ≤ ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal (K ^ (2 : ℝ)) * (ENNReal.ofReal C₁ ^ (2 : ℝ) *
          ∫⁻ y in Ω, ‖mgradient (𝓡∂ (n + 1)) u (φ.symm y)‖ₑ ^ (2 : ℝ) ∂μ)) := by
        rw [← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
        gcongr ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal (K ^ (2 : ℝ)) * ?_)
        refine setLIntegral_mono' hΩ_open.measurableSet fun y hy ↦ ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul hC₁.le]
        gcongr; exact (hball y (hΩ_sub hy)).1 u
    _ ≤ ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal (K ^ (2 : ℝ)) * (ENNReal.ofReal C₁ ^ (2 : ℝ) *
          (ENNReal.ofReal (ρ c / 2)⁻¹ * ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ) ∂dV))) := by
        gcongr; exact TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral c hΩ_open
          (hΩ_sub.trans hrt) (by positivity) (fun y hy ↦ (hball y (hΩ_sub hy)).2.1.le)
          fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ)
    _ ≤ ENNReal.ofReal ((4 * K * C₁) ^ (2 : ℝ)) *
          ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ) ∂dV := by
        simp only [← mul_assoc] at hscal ⊢; gcongr

private lemma exists_isOpen_nonempty_eLpNorm_restrict_le_of_mem_boundary [LindelofSpace M]
    {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃ W₀ : Set M, IsOpen W₀ ∧ W₀.Nonempty ∧ ∃ C₀ : ℝ≥0, ∀ u : M → ℝ,
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u → (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      eLpNorm u 2 ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict W₀) ≤
        C₀ * eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) 2
          (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  obtain ⟨C₁, hC₁, r, hr, hrt, hball⟩ := exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) x₀
  set φ := extChartAt (𝓡∂ (n + 1)) x₀; set ρ := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) x₀
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hρ0 : 0 < ρ x₀ :=
    TauCeti.chartVolumeDensity_pos x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀)
  let e := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
  have _ : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨κ, _, hκ⟩ :=
    exists_haar_factor_setLIntegral_riemannianVolume (I := 𝓡∂ (n + 1)) (M := M) e.symm
  have hx0_coord : (φ x₀) 0 = 0 :=
    (mem_boundary_iff_extChartAt_zero x₀ (mem_extChartAt_source x₀)).mp hx₀
  set y₀ : EuclideanSpace ℝ (Fin n) := (e.symm (φ x₀)).1
  have he_y0 : e (y₀, 0) = φ x₀ := by
    have hsnd : (e.symm (φ x₀)).2 = 0 := by
      have h : (e (y₀, (e.symm (φ x₀)).2)) 0 = 0 := by
        rw [Prod.mk.eta, e.apply_symm_apply, hx0_coord]
      simpa [e] using h
    calc e (y₀, 0) = e (e.symm (φ x₀)) := by congr 1; exact Prod.ext rfl hsnd.symm
      _ = φ x₀ := e.apply_symm_apply _
  set δ : ℝ := r / (‖e.toContinuousLinearMap‖ + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have he_mem {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball y₀ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
      e (y, t) ∈ ball (φ x₀) (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    refine ⟨?_, (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸
      mem_ofPred.mpr (by simpa [e] using ht.1)⟩
    rw [mem_ball, ← he_y0, dist_eq_norm, ← map_sub]
    have hnorm : ‖((y, t) : EuclideanSpace ℝ (Fin n) × ℝ) - (y₀, 0)‖ ≤ δ := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact max_le (mem_ball.mp hy |> fun h ↦ (dist_eq_norm y y₀ ▸ h).le) ht.2
    calc ‖e ((y, t) - (y₀, 0))‖ ≤ ‖e.toContinuousLinearMap‖ * ‖(y, t) - (y₀, 0)‖ :=
          e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * δ := by gcongr
      _ < (‖e.toContinuousLinearMap‖ + 1) * δ := by nlinarith
      _ = r := mul_div_cancel₀ r (by positivity)
      _ < 2 * r := by linarith
  set S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball y₀ δ ×ˢ Ioo (0 : ℝ) δ
  have hS_open : IsOpen S := isOpen_ball.prod isOpen_Ioo
  have heS_sub : e '' S ⊆ φ.target := by
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩; exact hrt (he_mem hy ⟨ht.1.le, ht.2.le⟩)
  set W₀ : Set M := φ.source ∩ (e.symm ∘ φ) ⁻¹' S
  have hW₀_open : IsOpen W₀ := by
    rw [show W₀ = φ.source ∩ φ ⁻¹' (e '' S) by
      ext x; simp only [W₀, mem_inter_iff, mem_preimage, Function.comp_apply, mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, e.symm (φ x), h2, e.apply_symm_apply _⟩,
        fun ⟨h1, p, hp, hpe⟩ ↦ ⟨h1, by rw [← hpe, e.symm_apply_apply]; exact hp⟩⟩]
    exact isOpen_extChartAt_preimage' x₀ (e.toHomeomorph.isOpenMap S hS_open)
  have hW₀_ne : W₀.Nonempty := by
    have hp : (y₀, δ / 2) ∈ S := ⟨mem_ball_self hδ, half_pos hδ, half_lt_self hδ⟩
    have ht : e (y₀, δ / 2) ∈ φ.target := heS_sub ⟨_, hp, rfl⟩
    exact ⟨φ.symm (e (y₀, δ / 2)), φ.map_target ht, by
      simp only [mem_preimage, Function.comp_apply, φ.right_inv ht, e.symm_apply_apply]; exact hp⟩
  set C₀ : ℝ := 2 * δ * ‖e (0, 1)‖ * C₁
  refine ⟨W₀, hW₀_open, hW₀_ne, NNReal.mk C₀ (by positivity), fun u hu hub ↦ ?_⟩
  rw [← ENNReal.ofReal_eq_coe_nnreal]
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) ENNReal.ofNat_ne_top
    hu.continuous.aestronglyMeasurable ?_
  simp only [ENNReal.toReal_ofNat, eNorm_norm]
  set M_grad : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ ‖e (0, 1)‖ * C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e p))‖
  have hcont_M {y} (hy : y ∈ ball y₀ δ) : ContinuousOn (fun t : ℝ ↦ M_grad (y, t)) (Icc 0 δ) :=
    continuousOn_const.mul ((continuous_norm_mgradient hu).comp_continuousOn
      ((continuousOn_extChartAt_symm x₀).comp
        (e.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun _ ht ↦ hrt (he_mem hy ht)))
  have hslice {y} (hy : y ∈ ball y₀ δ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) δ) :
      |u (φ.symm (e (y, s)))| ^ 2 ≤ δ * ∫ t in Ioo (0 : ℝ) δ, M_grad (y, t) ^ 2 := by
    have hcont_u : ContinuousOn (fun t : ℝ ↦ u (φ.symm (e (y, t)))) (Icc 0 s) :=
      hu.continuous.comp_continuousOn ((continuousOn_extChartAt_symm x₀).comp
        (e.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun _ ht ↦ hrt (he_mem hy ⟨ht.1, ht.2.trans hs.2.le⟩))
    have hderiv (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt (fun τ : ℝ ↦ u (φ.symm (e (y, τ))))
        (fderiv ℝ (u ∘ φ.symm) (e (y, t)) (e (0, 1))) t := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearEquiv.coe_coe] using
        ((((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.mono
          inter_subset_left).contDiffAt ((isOpen_extChartAt_target_inter_pos x₀).mem_nhds
            ⟨hrt (he_mem hy ⟨ht.1.le, (ht.2.trans hs.2).le⟩), by simpa [e] using ht.1⟩)
          ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          (e.hasFDerivAt.comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_const t y) (hasDerivAt_id t)))
    have hdl (t : ℝ) (ht : t ∈ Ioo 0 δ) :
        ‖fderiv ℝ (u ∘ φ.symm) (e (y, t)) (e (0, 1))‖ ≤ M_grad (y, t) := by
      calc ‖fderiv ℝ (u ∘ φ.symm) (e (y, t)) (e (0, 1))‖
          ≤ ‖fderiv ℝ (u ∘ φ.symm) (e (y, t))‖ * ‖e (0, 1)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e (y, t)))‖) * ‖e (0, 1)‖ :=
            mul_le_mul_of_nonneg_right ((hball _ (he_mem hy ⟨ht.1.le, ht.2.le⟩)).1 u)
              (norm_nonneg _)
        _ = M_grad (y, t) := by dsimp only [M_grad]; ring
    have hu0 : u (φ.symm (e (y, 0))) = 0 := by
      have ht0 := hrt (he_mem hy ⟨le_rfl, hδ.le⟩)
      exact hub _ ((mem_boundary_iff_extChartAt_zero x₀ (φ.map_target ht0)).mpr (by
        rw [φ.right_inv ht0]; simp [e]))
    have hint_der :
        IntervalIntegrable (fun t ↦ fderiv ℝ (u ∘ φ.symm) (e (y, t)) (e (0, 1))) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le]
      have hmaps_s : MapsTo (fun t : ℝ ↦ e (y, t)) (Ioo 0 s)
          (φ.target ∩ {z : ESp n | 0 < z 0}) := fun _ ht ↦
        ⟨hrt (he_mem hy ⟨ht.1.le, (ht.2.trans hs.2).le⟩), by simpa [e] using ht.1⟩
      have hdc : ContinuousOn (fun t ↦ fderiv ℝ (u ∘ φ.symm) (e (y, t)) (e (0, 1))) (Ioo 0 s) :=
        ((((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.mono
          inter_subset_left).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target_inter_pos x₀)
          le_rfl).comp (e.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          hmaps_s).clm_apply continuousOn_const
      exact ((hcont_M hy |>.mono (Icc_subset_Icc_right hs.2.le)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).mono' (hdc.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hdl t ⟨ht.1, ht.2.trans hs.2⟩)
    have hM_int : IntegrableOn (fun t ↦ M_grad (y, t)) (Ioo 0 δ) volume :=
      (hcont_M hy).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hM2_int : IntegrableOn (fun t ↦ M_grad (y, t) ^ 2) (Ioo 0 δ) volume :=
      ((hcont_M hy).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have habs_le : |u (φ.symm (e (y, s)))| ≤ ∫ t in Ioo (0 : ℝ) δ, M_grad (y, t) := by
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hcont_u hderiv hint_der
      rw [hu0, sub_zero] at hftc
      rw [← hftc, ← Real.norm_eq_abs, intervalIntegral.integral_of_le hs.1.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (hint_der.norm.1.mono_set Ioo_subset_Ioc_self)
          (hM_int.mono_set (Ioo_subset_Ioo_right hs.2.le)) measurableSet_Ioo
          fun t ht ↦ hdl t ⟨ht.1, ht.2.trans hs.2⟩).trans (setIntegral_mono_set hM_int
            (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall (Ioo_subset_Ioo_right hs.2.le))))
    set I₁ := ∫ t in Ioo (0 : ℝ) δ, M_grad (y, t); set a := I₁ / δ
    have hcs : I₁ ^ 2 ≤ δ * ∫ t in Ioo (0 : ℝ) δ, M_grad (y, t) ^ 2 := by
      have h0 : 0 ≤ ∫ t in Ioo (0 : ℝ) δ, (M_grad (y, t) - a) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hsub_int : IntegrableOn (fun t ↦ M_grad (y, t) ^ 2 - (2 * a) * M_grad (y, t))
          (Ioo 0 δ) volume := hM2_int.sub (hM_int.const_mul (2 * a))
      have hc_int : IntegrableOn (fun _ : ℝ ↦ a ^ 2) (Ioo 0 δ) volume :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [show (fun t ↦ (M_grad (y, t) - a) ^ 2) =
            fun t ↦ (M_grad (y, t) ^ 2 - (2 * a) * M_grad (y, t)) + a ^ 2 by ext t; ring,
        integral_add hsub_int hc_int, integral_sub hM2_int (hM_int.const_mul (2 * a)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hδ.le] at h0
      have hmul := mul_nonneg hδ.le h0
      have hsimp : δ * ((∫ t in Ioo 0 δ, M_grad (y, t) ^ 2) - 2 * a * I₁ + δ * a ^ 2) =
          δ * (∫ t in Ioo 0 δ, M_grad (y, t) ^ 2) - I₁ ^ 2 := by dsimp only [a]; field_simp; ring
      linarith
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hcs
  have hS_est : ∫⁻ p in S, ‖u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (δ ^ 2 * (‖e (0, 1)‖ * C₁) ^ 2) *
        ∫⁻ p in S, ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume := by
    have hpm : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict S =
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball y₀ δ)).prod
          ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) δ)) := by
      dsimp only [S]; rw [Measure.prod_restrict]; rfl
    have hu_aem : AEMeasurable (fun q ↦ ‖u (φ.symm (e q))‖ₑ ^ (2 : ℝ)) (volume.restrict S) :=
      (ENNReal.continuous_rpow_const.comp_continuousOn ((hu.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm x₀).comp e.continuous.continuousOn
          fun _ hq ↦ heS_sub ⟨_, hq, rfl⟩)).eNorm)).aemeasurable hS_open.measurableSet
    have hg_aem : AEMeasurable
        (fun q ↦ ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e q))‖ₑ ^ (2 : ℝ)) (volume.restrict S) :=
      (ENNReal.continuous_rpow_const.comp_continuousOn (((continuous_norm_mgradient hu
        ).comp_continuousOn ((continuousOn_extChartAt_symm x₀).comp e.continuous.continuousOn
          fun _ hq ↦ heS_sub ⟨_, hq, rfl⟩)).eNorm.congr
        fun _ _ ↦ by simp only [Function.comp_apply, ← ofReal_norm, norm_norm]; rfl)
      ).aemeasurable hS_open.measurableSet
    rw [hpm, lintegral_prod _ (hpm ▸ hu_aem), lintegral_prod _ (hpm ▸ hg_aem),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
    have hM2_int : IntegrableOn (fun t ↦ M_grad (y, t) ^ 2) (Ioo 0 δ) volume :=
      ((hcont_M hy).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ∫⁻ s in Ioo (0 : ℝ) δ, ‖u (φ.symm (e (y, s)))‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) δ, ENNReal.ofReal (δ * (‖e (0, 1)‖ * C₁) ^ 2) *
            ∫⁻ t in Ioo (0 : ℝ) δ, ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e (y, t)))‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
            Real.rpow_two]
          calc ENNReal.ofReal (|u (φ.symm (e (y, s)))| ^ 2)
              ≤ ENNReal.ofReal (δ * ∫ t in Ioo (0 : ℝ) δ, M_grad (y, t) ^ 2) :=
                ENNReal.ofReal_le_ofReal (hslice hy hs)
            _ = ENNReal.ofReal δ * ∫⁻ t in Ioo (0 : ℝ) δ, ENNReal.ofReal (M_grad (y, t) ^ 2) := by
                rw [ENNReal.ofReal_mul hδ.le, ofReal_integral_eq_lintegral_ofReal hM2_int
                  (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            _ = ENNReal.ofReal (δ * (‖e (0, 1)‖ * C₁) ^ 2) *
                  ∫⁻ t in Ioo (0 : ℝ) δ,
                    ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e (y, t)))‖ₑ ^ (2 : ℝ) := by
                rw [ENNReal.ofReal_mul hδ.le, mul_assoc]; congr 1
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                  ← ENNReal.ofReal_mul (sq_nonneg _)]
                congr 1; dsimp only [M_grad]; rw [Real.rpow_two, mul_pow]
      _ = ENNReal.ofReal (δ ^ 2 * (‖e (0, 1)‖ * C₁) ^ 2) *
            ∫⁻ t in Ioo (0 : ℝ) δ, ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e (y, t)))‖ₑ ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm _ (ENNReal.ofReal δ),
            ← mul_assoc, ← ENNReal.ofReal_mul hδ.le]; congr 2; ring
  have hlow : ∫⁻ p in S, ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (ρ x₀ / 2)⁻¹ * ∫⁻ p in S, ENNReal.ofReal (ρ (φ.symm (e p))) *
        ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS_open.measurableSet fun p hp ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr ?_)
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact (hball _ (he_mem hp.1 ⟨hp.2.1.le, hp.2.2.le⟩)).2.1.le
  have hc_eq : ENNReal.ofReal (2 * ρ x₀) * ENNReal.ofReal (δ ^ 2 * (‖e (0, 1)‖ * C₁) ^ 2) *
      ENNReal.ofReal (ρ x₀ / 2)⁻¹ = ENNReal.ofReal (C₀ ^ (2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num [Real.rpow_two, C₀]; field_simp
  calc ∫⁻ x in W₀, ‖u x‖ₑ ^ (2 : ℝ) ∂dV
      = (κ : ℝ≥0∞)⁻¹ * ∫⁻ p in S, ENNReal.ofReal (ρ (φ.symm (e p))) *
          ‖u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume := hκ x₀ hS_open heS_sub _
    _ ≤ (κ : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * ρ x₀) *
          ∫⁻ p in S, ‖u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hS_open.measurableSet fun p hp ↦
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (hball _ (he_mem hp.1 ⟨hp.2.1.le, hp.2.2.le⟩)).2.2.le) bot_le) bot_le
    _ ≤ (κ : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2 * ρ x₀) *
          (ENNReal.ofReal (δ ^ 2 * (‖e (0, 1)‖ * C₁) ^ 2) *
          (ENNReal.ofReal (ρ x₀ / 2)⁻¹ * ∫⁻ p in S, ENNReal.ofReal (ρ (φ.symm (e p))) *
            ‖mgradient (𝓡∂ (n + 1)) u (φ.symm (e p))‖ₑ ^ (2 : ℝ) ∂volume))) := by
        gcongr; exact hS_est.trans (by gcongr)
    _ = ENNReal.ofReal (C₀ ^ (2 : ℝ)) *
          ∫⁻ x in W₀, ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ) ∂dV := by
        rw [← hc_eq, hκ x₀ hS_open heS_sub fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ)]
        simp only [ContinuousLinearEquiv.symm_symm, ← mul_assoc]
        ac_rfl
    _ ≤ ENNReal.ofReal (C₀ ^ (2 : ℝ)) * ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ₑ ^ (2 : ℝ) ∂dV :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

/-- **Dirichlet–Poincaré inequality on a compact connected Riemannian manifold with nonempty
boundary**: there exists `C_P > 0` such that every `C¹` function vanishing on `∂M` satisfies
`∫ u² dV ≤ C_P ∫ ‖∇u‖² dV`. -/
theorem exists_poincare_dirichlet_of_boundary_nonempty [CompactSpace M] [ConnectedSpace M]
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M ≤
        C_P * ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  obtain ⟨x₀, hx₀⟩ := hbdy
  obtain ⟨W₀, hW₀_open, hW₀_ne, C₀, hC₀⟩ :=
    exists_isOpen_nonempty_eLpNorm_restrict_le_of_mem_boundary (n := n) (M := M) hx₀
  choose V hV hcV C hC using exists_isOpen_eLpNorm_restrict_sub_le_boundary (n := n) (M := M)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun c _ ↦ (hV c).mem_nhds (hcV c)
  obtain ⟨K, hK⟩ := TauCeti.exists_eLpNorm_sub_const_le_of_isOpen_cover (F := ℝ) (μ := dV)
    one_le_two t (fun c _ ↦ hV c) (fun x ↦ by simpa using ht (mem_univ x)) C
  have hW₀_pos : dV W₀ ≠ 0 := (hW₀_open.measure_pos dV hW₀_ne).ne'
  have hW₀_top : dV W₀ ≠ (∞ : ℝ≥0∞) := measure_ne_top dV W₀
  set α : ℝ≥0∞ := (K : ℝ≥0∞) + ((C₀ : ℝ≥0∞) + K) / dV W₀ ^ (1 / (2 : ℝ)) * dV univ ^ (1 / (2 : ℝ))
  have hα_top : α ≠ (∞ : ℝ≥0∞) := by
    have : dV W₀ ^ (1 / (2 : ℝ)) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hW₀_pos) hW₀_top).ne'
    have : dV univ ^ (1 / (2 : ℝ)) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top dV univ)
    finiteness
  set C_eLp : ℝ≥0 := α.toNNReal
  have heLp (u : M → ℝ) (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
      (hub : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) :
      eLpNorm u 2 dV ≤ C_eLp * eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) 2 dV := by
    set G := eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖) 2 dV
    choose a ha using fun c ↦ hC c u hu
    obtain ⟨b, hb⟩ := hK u a G fun c _ ↦ ha c
    have h0W : eLpNorm (fun x ↦ u x - 0) 2 (dV.restrict W₀) ≤ C₀ * G := by simpa using hC₀ u hu hub
    have hbU : eLpNorm (fun x ↦ u x - b) 2 (dV.restrict univ) ≤ K * G := by
      rw [Measure.restrict_univ]; exact hb
    have hdiff : ‖b - (0 : ℝ)‖ₑ ≤ ((C₀ : ℝ≥0∞) * G + K * G) / dV W₀ ^ (1 / (2 : ℝ)) := by
      simpa [inter_univ] using TauCeti.enorm_sub_le_div_of_eLpNorm_restrict_sub_le (p := 2)
        one_le_two (by rwa [inter_univ]) (by rwa [inter_univ]) h0W hbU
    have hmove := TauCeti.eLpNorm_restrict_sub_le_add_enorm_mul (μ := dV) (p := 2) one_le_two
      (U := univ) (f := u) (a := (0 : ℝ)) (b := b)
    simp only [sub_zero, Measure.restrict_univ, ENNReal.toReal_ofNat] at hmove hdiff
    calc eLpNorm u 2 dV ≤ eLpNorm (fun x ↦ u x - b) 2 dV + ‖b‖ₑ * dV univ ^ (1 / (2 : ℝ)) := hmove
      _ ≤ K * G + (((C₀ : ℝ≥0∞) * G + K * G) / dV W₀ ^ (1 / (2 : ℝ))) *
            dV univ ^ (1 / (2 : ℝ)) := by gcongr
      _ = α * G := by dsimp only [α]; simp only [div_eq_mul_inv]; ring
      _ = C_eLp * G := by rw [ENNReal.coe_toNNReal hα_top]
  refine ⟨(C_eLp : ℝ) ^ 2 + 1, by positivity, fun u hu hub ↦ ?_⟩
  have hsq {f : M → ℝ} (hf : Continuous f) : (eLpNorm f 2 dV).toReal ^ 2 = ∫ x, f x ^ 2 ∂dV := by
    rw [(hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
        ).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    simp
  have hg := continuous_norm_mgradient hu
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top)
    (heLp u hu hub)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  have hle : ∫ x, u x ^ 2 ∂dV ≤ (C_eLp : ℝ) ^ 2 * ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂dV := by
    rw [← hsq hu.continuous, ← hsq hg, ← mul_pow]; gcongr
  have hnn : 0 ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂dV := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith

/-- **Coercivity of `-Δ + h` for nonnegative potential `h` on a compact connected Riemannian
manifold with nonempty boundary**: there exists `C₁ > 0` such that every `C¹` function vanishing
on `∂M` satisfies `C₁ ∫ (‖∇u‖² + u²) dV ≤ ∫ (‖∇u‖² + h u²) dV`. -/
theorem exists_coercive_of_nonneg_of_boundary_nonempty [CompactSpace M] [ConnectedSpace M]
    {h : M → ℝ} (hh : Continuous h) (hh0 : ∀ x, 0 ≤ h x)
    (hbdy : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = 0) →
      C₁ * ∫ x, (‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 + u x ^ 2)
          ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M ≤
        ∫ x, (‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 + h x * u x ^ 2)
          ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
  obtain ⟨C_P, hCP, hP⟩ := exists_poincare_dirichlet_of_boundary_nonempty (n := n) (M := M) hbdy
  refine ⟨(1 + C_P)⁻¹, by positivity, fun u hu hub ↦ ?_⟩
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hint_g : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2) dV :=
    ((continuous_norm_mgradient hu).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_u : Integrable (fun x ↦ u x ^ 2) dV :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_hu : Integrable (fun x ↦ h x * u x ^ 2) dV :=
    (hh.mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint_g hint_u, integral_add hint_g hint_hu, inv_mul_le_iff₀ (by linarith)]
  have h1 := hP u hu hub
  have h2 : 0 ≤ ∫ x, h x * u x ^ 2 ∂dV := integral_nonneg fun x ↦ mul_nonneg (hh0 x) (sq_nonneg _)
  nlinarith

end BoundarySobolevPoincare

end TauCeti.Manifold
