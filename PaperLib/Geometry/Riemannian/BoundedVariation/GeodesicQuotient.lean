/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicFlow.LiouvilleMeasure
public import PaperLib.Geometry.Riemannian.BoundedVariation.SphericalDualField
public import PaperLib.Geometry.Riemannian.BoundedVariation.TotalVariation

import PaperLib.Geometry.Riemannian.BoundedVariation.SmoothApprox
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.VectorBundle.Section

/-!
# Geodesic Difference-Quotient Lower Bound for Riemannian Total Variation

This module establishes the null-set theorem for vanishing `C¹` vector fields with nonzero
divergence (`RiemannianBV.riemannianVolume_zero_and_divergence_ne_zero_eq_zero`), passes `ε → 0⁺`
in the divergence of `RiemannianBV.sphericalDualField` via a uniform compact-manifold operator
norm bound on the Levi-Civita derivative `∇X`, and proves the unconditional geodesic
difference-quotient lower bound
`k_d * V[f] ≤ liminf_{r → 0⁺} Q_f(r)` in `ℝ≥0∞`
(`RiemannianBV.totalVariation_le_liminf_geodesicQuotient` and its fiberwise exponential form
`RiemannianBV.totalVariation_le_liminf_expQuotient`).

## Main declarations

* `RiemannianBV.riemannianVolume_zero_and_divergence_ne_zero_eq_zero`: `{x | X x = 0 ∧ div X x ≠ 0}`
  has Riemannian volume zero for any `C¹` vector field `X`.
* `RiemannianBV.ofReal_integral_mul_divergence_le_liminf_geodesicQuotient`:
  `ofReal (k_d * ∫ f div X dV) ≤ liminf_{r → 0⁺} ofReal (Q_f(r))`.
* `RiemannianBV.totalVariation_le_liminf_geodesicQuotient`,
  `RiemannianBV.totalVariation_le_liminf_expQuotient`: unconditional lower bound
  `k_d * V[f] ≤ liminf_{r → 0⁺} Q_f(r)` for all `f ∈ L¹(M)`.
-/

public section
noncomputable section
open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace RiemannianBV

/-! ### Section 1: Null Locus of Vanishing Vector Fields with Nonzero Divergence -/

section ZeroLocus

private lemma addHaar_ball_inter_eq_zero_of_pos_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {y₀ v : E} {δ : ℝ} (hδ : 0 < δ)
    (hg_diff : ∀ y ∈ ball y₀ δ, DifferentiableAt ℝ g y)
    (hg_pos : ∀ y ∈ ball y₀ δ, 0 < fderiv ℝ g y v) :
    ∃ μ : Measure E, μ.IsAddHaarMeasure ∧ μ {y ∈ ball y₀ δ | g y = 0} = 0 := by
  have hv0 : v ≠ 0 := by
    intro h0
    have := hg_pos y₀ (mem_ball_self hδ)
    simp [h0] at this
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ {v})
  let Φₗ : (ℝ × W) →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.1 • v + p.2.1
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, smul_add,
          smul_smul, Submodule.coe_smul_of_tower] }
  have hΦ_inj : Injective Φₗ := by
    intro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ heq
    have hsub : (t₁ - t₂) • v = (w₂.1 - w₁.1) := by
      dsimp only [Φₗ, LinearMap.coe_mk, AddHom.coe_mk] at heq
      rw [sub_smul]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm w₂.1]; exact heq)
    have hmem : (t₁ - t₂) • v ∈ Submodule.span ℝ {v} ⊓ W :=
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v)),
        hsub ▸ W.sub_mem w₂.2 w₁.2⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hmem
    have ht : t₁ = t₂ := sub_eq_zero.mp (hmem.resolve_right hv0)
    have hw : w₁ = w₂ :=
      Subtype.ext (sub_eq_zero.mp (by rw [← hsub, ht, sub_self, zero_smul])).symm
    exact Prod.ext ht hw
  have hΦ_surj : Surjective Φₗ := fun x ↦ by
    have hx : x ∈ Submodule.span ℝ {v} ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, hux⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨(t, ⟨w, hw⟩), hux⟩
  let Φ : (ℝ × W) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective Φₗ ⟨hΦ_inj, hΦ_surj⟩).toContinuousLinearEquiv
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  let μW : Measure W := (Module.finBasis ℝ W).addHaar
  let μprod : Measure (ℝ × W) := (volume : Measure ℝ).prod μW
  have _ : μprod.IsAddHaarMeasure := inferInstance
  let μ : Measure E := μprod.map Φ
  refine ⟨μ, Φ.isAddHaarMeasure_map μprod, ?_⟩
  let A : Set E := {y ∈ ball y₀ δ | g y = 0}
  have hcont_g : ContinuousOn g (ball y₀ δ) :=
    fun y hy ↦ (hg_diff y hy).continuousAt.continuousWithinAt
  have hA_meas : MeasurableSet A := by
    have hcl : IsClosed {y : ball y₀ δ | g y.1 = 0} :=
      isClosed_singleton.preimage hcont_g.domRestrict
    have him : A = Subtype.val '' {y : ball y₀ δ | g y.1 = 0} := by
      ext y
      exact ⟨fun ⟨hy, hg⟩ ↦ ⟨⟨y, hy⟩, hg, rfl⟩, fun ⟨⟨_, hy⟩, hg, rfl⟩ ↦ ⟨hy, hg⟩⟩
    rw [him]
    exact (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).measurableSet_image.mpr
      hcl.measurableSet
  rw [Measure.map_apply Φ.continuous.measurable hA_meas,
    Measure.prod_apply_symm (Φ.continuous.measurable hA_meas)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ?_)
  let I_w : Set ℝ := {t : ℝ | Φ (t, w) ∈ ball y₀ δ}
  have hI_conv : Convex ℝ I_w := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    change Φ (a • t₁ + b • t₂, w) ∈ ball y₀ δ
    have hlin : Φ (a • t₁ + b • t₂, w) = a • Φ (t₁, w) + b • Φ (t₂, w) := by
      change (a * t₁ + b * t₂) • v + w.1 = a • (t₁ • v + w.1) + b • (t₂ • v + w.1)
      calc (a * t₁ + b * t₂) • v + w.1
          = (a * t₁) • v + (b * t₂) • v + (a + b) • w.1 := by rw [hab, one_smul, add_smul]
        _ = a • (t₁ • v + w.1) + b • (t₂ • v + w.1) := by
            simp only [add_smul, smul_add, smul_smul]; abel
    rw [hlin]
    exact (convex_ball y₀ δ) ht₁ ht₂ ha hb hab
  have hΦ_line (t : ℝ) : Φ (t, w) = t • v + w.1 := rfl
  have hderiv :
      ∀ t ∈ I_w, HasDerivAt (fun s : ℝ ↦ g (Φ (s, w))) (fderiv ℝ g (Φ (t, w)) v) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ Φ (s, w)) v t := by
      simpa only [hΦ_line, one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).add_const w.1
    exact (hg_diff _ ht).hasFDerivAt.comp_hasDerivAt t hline
  have hmono : StrictMonoOn (fun s : ℝ ↦ g (Φ (s, w))) I_w :=
    strictMonoOn_of_deriv_pos hI_conv (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        have hI_open : IsOpen I_w :=
          isOpen_ball.preimage (Φ.continuous.comp (continuous_id.prodMk continuous_const))
        rw [interior_eq_iff_isOpen.mpr hI_open] at ht
        rw [(hderiv t ht).deriv]
        exact hg_pos _ ht
  have hsub : {t : ℝ | (t, w) ∈ Φ ⁻¹' A}.Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim ((hmono ht₁.1 ht₂.1 hlt).ne (ht₁.2.trans ht₂.2.symm))
    · rfl
    · exact False.elim ((hmono ht₂.1 ht₁.1 hgt).ne (ht₂.2.trans ht₁.2.symm))
  exact hsub.measure_zero volume

section ZeroLocusThm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVGeodQuotZeroLocusContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)

/-- For any `C¹` vector field `X` on a `C²` boundaryless manifold with `C¹` Riemannian metric, the
set `{x : M | X x = 0 ∧ divergence I X x ≠ 0}` has Riemannian volume zero. -/
theorem riemannianVolume_zero_and_divergence_ne_zero_eq_zero
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    riemannianVolume I M {x : M | X x = 0 ∧ divergence I X x ≠ 0} = 0 := by
  classical
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  let S : Set M := {x : M | X x = 0 ∧ divergence I X x ≠ 0}
  have hloc : ∀ x₀ ∈ S, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ riemannianVolume I M (S ∩ W) = 0 := by
    intro x₀ ⟨hx₀_zero, hx₀_div⟩
    let e := trivializationAt E (TangentSpace I) x₀
    let b := Module.finBasis ℝ E
    have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hdiv := divergence_eq_sum_christoffelSymbol x₀ hx₀_base
      ((hX x₀).mdifferentiableAt one_ne_zero)
    have hsum_eq : divergence I X x₀ = ∑ k,
        mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (X z)) x₀
          (chartLocalFrame (I := I) x₀ k x₀) := by
      rw [hdiv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hx₀_zero]; simp only [map_zero, zero_mul, Finset.sum_const_zero, add_zero]; rfl
    have hex_k : ∃ k : Fin (Module.finrank ℝ E),
        mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (X z)) x₀
          (chartLocalFrame (I := I) x₀ k x₀) ≠ 0 := by
      by_contra! h0
      exact hx₀_div (hsum_eq.trans (Finset.sum_eq_zero fun k _ ↦ h0 k))
    obtain ⟨k, hk⟩ := hex_k
    let φ : M → ℝ := fun z ↦ e.localFrameCoeff I b k z (X z)
    let chart := extChartAt I x₀
    let y₀ : E := chart x₀
    let g : E → ℝ := φ ∘ chart.symm
    have hφ_cd : ContMDiffOn I 𝓘(ℝ) 1 φ e.baseSet :=
      contMDiffOn_baseSet_localFrameCoeff b hX.contMDiffOn k
    have hg_cd : ContDiffOn ℝ 1 g chart.target := by
      have hsrc : MapsTo chart.symm chart.target e.baseSet := fun z hz ↦ by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
        exact chart.map_target hz
      exact contMDiffOn_iff_contDiffOn.mp
        (hφ_cd.comp (contMDiffOn_extChartAt_symm (n := 1) x₀) hsrc)
    have hfderiv_ne : fderiv ℝ g y₀ ≠ 0 := by
      intro hz
      have hmv := mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := φ) (x := x₀)
      change mvfderiv I φ x₀ = fderiv ℝ g y₀ at hmv
      rw [hmv, hz] at hk
      exact hk rfl
    obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hfderiv_ne
    let v : E := if 0 < fderiv ℝ g y₀ v₀ then v₀ else -v₀
    have hv_pos : 0 < fderiv ℝ g y₀ v := by
      dsimp only [v]
      split_ifs with hp
      · exact hp
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hv₀)
    have hy₀_mem : y₀ ∈ chart.target := mem_extChartAt_target x₀
    have hg_fderiv_cont : ContinuousOn (fderiv ℝ g) chart.target :=
      (hg_cd.continuousOn_fderivWithin (isOpen_extChartAt_target x₀).uniqueDiffOn le_rfl).congr
        fun z hz ↦ (fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hz).symm
    have hcont_eval : ContinuousAt (fun y ↦ fderiv ℝ g y v) y₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hg_fderiv_cont).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy₀_mem)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hy₀_mem)
        (hcont_eval.eventually (lt_mem_nhds hv_pos)))
    have hg_diff : ∀ y ∈ ball y₀ δ, DifferentiableAt ℝ g y := fun y hy ↦
      ((hg_cd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hδ_sub hy).1)).differentiableAt
        one_ne_zero)
    obtain ⟨μ, hμ, hμ_null⟩ :=
      addHaar_ball_inter_eq_zero_of_pos_fderiv hδ hg_diff fun y hy ↦ (hδ_sub hy).2
    let W : Set M := chart.source ∩ chart ⁻¹' ball y₀ δ
    have hW_open : IsOpen W := isOpen_extChartAt_preimage' x₀ isOpen_ball
    refine ⟨W, hW_open, ⟨mem_extChartAt_source x₀, mem_ball_self hδ⟩, ?_⟩
    rw [riemannianVolume_eq_zero_iff_image_of_subset (inter_subset_right.trans inter_subset_left) μ]
    refine measure_mono_null (fun y hy ↦ ?_) hμ_null
    obtain ⟨x, ⟨hxS, hxW⟩, rfl⟩ := hy
    refine ⟨hxW.2, ?_⟩
    change φ (chart.symm (chart x)) = 0
    rw [chart.left_inv hxW.1]
    simp [φ, hxS.1]
  obtain ⟨b, hb_cnt, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis M
  let b₀ : Set (Set M) := {B ∈ b | riemannianVolume I M (S ∩ B) = 0}
  have hb₀_cnt : b₀.Countable := hb_cnt.mono fun _ h ↦ h.1
  have hS_sub : S ⊆ ⋃ B ∈ b₀, S ∩ B := by
    intro x hx
    obtain ⟨W, hW_open, hxW, hW_null⟩ := hloc x hx
    obtain ⟨B, hBb, hxB, hBW⟩ := hb_basis.mem_nhds_iff.mp (hW_open.mem_nhds hxW)
    have hB_null : riemannianVolume I M (S ∩ B) = 0 :=
      measure_mono_null (inter_subset_inter_right S hBW) hW_null
    exact mem_iUnion₂.mpr ⟨B, ⟨hBb, hB_null⟩, hx, hxB⟩
  exact measure_mono_null hS_sub ((measure_biUnion_null_iff hb₀_cnt).mpr fun B hB ↦ hB.2)
end ZeroLocusThm
end ZeroLocus

/-! ### Section 2: Levi-Civita Operator Bound and Divergence Convergence -/

section DivergenceLimit

private lemma exists_norm_leviCivita_le_mul_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {X : (y : M) → TangentSpace I y}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M) (w : TangentSpace I y),
      ‖leviCivitaConnection I M X y w‖ ≤ C * ‖w‖ := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rcases isEmpty_or_nonempty M with _ | hne
  · exact ⟨0, le_rfl, fun y ↦ isEmptyElim y⟩
  obtain ⟨y_init⟩ := hne
  set cov := leviCivitaConnection I M
  have hloc (y₀ : M) : ∃ U : Set M, IsOpen U ∧ y₀ ∈ U ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ y ∈ U, ∀ w : TangentSpace I y, ‖cov X y w‖ ≤ C₀ * ‖w‖ := by
    let e := trivializationAt E (TangentSpace I) y₀
    let β := Module.finBasis ℝ E
    have hy₀ : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ y₀
    have hsymm := eventually_norm_symmL_trivializationAt_self_comp_lt E
      (fun x : M ↦ TangentSpace I x) y₀ one_lt_two
    obtain ⟨ρ, -, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) y₀).mem_iff.mp
        (e.open_baseSet.mem_nhds hy₀)
    have hcov_frame_bd (i : Fin (Module.finrank ℝ E)) :
        ∀ᶠ y in 𝓝 y₀, ‖cov X y (e.localFrame β i y)‖ ≤
          ‖cov X y₀ (e.localFrame β i y₀)‖ + 1 := by
      have hFi : CMDiff (∞ : ℕ∞ω) (T% ((ρ : M → ℝ) • e.localFrame β i)) :=
        (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport
          e.open_baseSet hρ (e.contMDiffOn_localFrame_baseSet _ β i)
      have hZ : CMDiff (∞ : ℕ∞ω) (T% (fun y ↦ cov X y (((ρ : M → ℝ) • e.localFrame β i) y))) :=
        cov.contMDiff_apply (n := (∞ : ℕ∞ω)) hFi (by simpa using hX)
      have hZZ : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ ⟪cov X y (((ρ : M → ℝ) • e.localFrame β i) y),
            cov X y (((ρ : M → ℝ) • e.localFrame β i) y)⟫_ℝ) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
          (b := id) hZ hZ
      have hsq : ContinuousAt
          (fun y ↦ ‖cov X y (((ρ : M → ℝ) • e.localFrame β i) y)‖ ^ 2) y₀ := by
        simpa only [real_inner_self_eq_norm_sq] using hZZ.continuous.continuousAt
      have hnorm : ContinuousAt
          (fun y ↦ ‖cov X y (((ρ : M → ℝ) • e.localFrame β i) y)‖) y₀ :=
        ((Real.continuous_sqrt.continuousAt).comp hsq).congr
          (Filter.Eventually.of_forall fun y ↦ Real.sqrt_sq (norm_nonneg _))
      have hlt := hnorm.eventually_lt continuousAt_const (lt_add_one _)
      filter_upwards [hlt, ρ.eventuallyEq_one] with y hy hρy
      have hρ0 : ρ y₀ = 1 := ρ.eventuallyEq_one.self_of_nhds
      have heqy : ((ρ : M → ℝ) • e.localFrame β i) y = e.localFrame β i y := by
        change ρ y • e.localFrame β i y = e.localFrame β i y
        rw [hρy, Pi.one_apply, one_smul]
      have heq0 : ((ρ : M → ℝ) • e.localFrame β i) y₀ = e.localFrame β i y₀ := by
        change ρ y₀ • e.localFrame β i y₀ = e.localFrame β i y₀
        rw [hρ0, one_smul]
      simpa only [heqy, heq0] using hy.le
    have hall : ∀ᶠ y in 𝓝 y₀, y ∈ e.baseSet ∧
        ‖e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y‖ < 2 ∧
        ∀ i : Fin (Module.finrank ℝ E),
          ‖cov X y (e.localFrame β i y)‖ ≤ ‖cov X y₀ (e.localFrame β i y₀)‖ + 1 :=
      Filter.Eventually.and (e.open_baseSet.mem_nhds hy₀)
        (hsymm.and (Filter.eventually_all.mpr hcov_frame_bd))
    obtain ⟨U, hUsub, hUopen, hy₀U⟩ := mem_nhds_iff.mp hall
    let Mcoord (i : Fin (Module.finrank ℝ E)) : ℝ :=
      ‖(LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀‖
    let C₀ : ℝ := ∑ i : Fin (Module.finrank ℝ E),
      (2 * Mcoord i) * (‖cov X y₀ (e.localFrame β i y₀)‖ + 1)
    refine ⟨U, hUopen, hy₀U, C₀, Finset.sum_nonneg fun i _ ↦ by positivity, fun y hy w ↦ ?_⟩
    obtain ⟨hy_base, hsymm_y, hcov_y⟩ := hUsub hy
    have hw : w = ∑ i, β.repr (e.continuousLinearMapAt ℝ y w) i • e.localFrame β i y :=
      β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_base w
    calc ‖cov X y w‖
        = ‖∑ i, β.repr (e.continuousLinearMapAt ℝ y w) i • cov X y (e.localFrame β i y)‖ := by
          conv_lhs => rw [hw]
          rw [map_sum]
          refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _)
      _ ≤ ∑ i, ‖β.repr (e.continuousLinearMapAt ℝ y w) i • cov X y (e.localFrame β i y)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, ((2 * Mcoord i) * (‖cov X y₀ (e.localFrame β i y₀)‖ + 1)) * ‖w‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hfac : e.continuousLinearMapAt ℝ y w =
              e.continuousLinearMapAt ℝ y₀
                ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w) := by
            simp only [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hy₀]
          have hc_le : |β.repr (e.continuousLinearMapAt ℝ y w) i| ≤ 2 * Mcoord i * ‖w‖ := by
            have hval : β.repr (e.continuousLinearMapAt ℝ y w) i =
                ((LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀)
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w) := by
              change β.coord i (e.continuousLinearMapAt ℝ y w) =
                β.coord i (e.continuousLinearMapAt ℝ y₀
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w))
              rw [← hfac]
            rw [hval, ← Real.norm_eq_abs]
            calc ‖((LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀)
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w)‖
                ≤ Mcoord i * ‖(e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mcoord i * (‖e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y‖ * ‖w‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ Mcoord i * (2 * ‖w‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsymm_y.le (norm_nonneg _)) (norm_nonneg _)
              _ = 2 * Mcoord i * ‖w‖ := by ring
          have h1 := mul_le_mul hc_le (hcov_y i) (norm_nonneg _) (by positivity)
          linarith
      _ = C₀ * ‖w‖ := (Finset.sum_mul _ _ _).symm
  choose U hUopen hmemU C_loc hC_loc0 hC_loc using hloc
  obtain ⟨s, hs⟩ := (isCompact_univ (X := M)).elim_finite_subcover U hUopen
    (fun y _ ↦ mem_iUnion.mpr ⟨y, hmemU y⟩)
  obtain ⟨z₀, hz₀, -⟩ := mem_iUnion₂.mp (hs (mem_univ y_init))
  have hsne : s.Nonempty := ⟨z₀, hz₀⟩
  refine ⟨s.sup' hsne C_loc, le_trans (hC_loc0 z₀) (Finset.le_sup' C_loc hz₀), fun y w ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact (hC_loc z y hyz w).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' C_loc hz) (norm_nonneg _))

section DivLimAndQuot
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instRiemBVGeodQuotContinuousBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private lemma divergence_sphericalDualField_eq
    (hd : 1 ≤ Module.finrank ℝ E)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    divergence I (sphericalDualField X ε) x =
      sphereDualProfile (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) * divergence I X x +
        2 * sphereDualProfileDeriv (Module.finrank ℝ E) (‖X x‖ ^ 2 / ε ^ 2) *
          (ε ^ 2)⁻¹ * ⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let d := Module.finrank ℝ E
  let s : M → ℝ := fun y ↦ ‖X y‖ ^ 2 / ε ^ 2
  let φ : M → ℝ := fun y ↦ sphereDualProfile d (s y)
  have hs_sm : ContMDiff I 𝓘(ℝ) ∞ s := by
    have hin : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪X y, X y⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := I) (F := E)
        (E := fun x : M ↦ TangentSpace I x) (b := id) hX hX
    have hnorm : s = fun y ↦ ⟪X y, X y⟫_ℝ / ε ^ 2 := by
      ext y; dsimp only [s]; rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    exact hin.div_const (ε ^ 2)
  have hs_md : MDiffAt s x := (hs_sm x).mdifferentiableAt (by simp)
  have hprof : ContMDiff I 𝓘(ℝ) 1 φ :=
    (contDiffOn_sphereDualProfile hd).contMDiffOn.comp_contMDiff (hs_sm.of_le (by simp)) fun y ↦ by
      change (-1 : ℝ) < s y
      have h0 : 0 ≤ s y := by dsimp [s]; positivity
      linarith
  have hφ_md : MDiffAt φ x := (hprof x).mdifferentiableAt one_ne_zero
  have hdiv_smul := divergence_smul_function I φ X x hφ_md ((hX x).mdifferentiableAt (by simp))
  have hs_gt : (-1 : ℝ) < s x := by
    have h0 : 0 ≤ s x := by dsimp [s]; positivity
    linarith
  have hsd := sphereDualProfile_hasDerivAt hd hs_gt
  have hφ_comp := mvfderiv_scalar_comp hs_md hsd.differentiableAt
  have hs_deriv : mvfderiv I s x (X x) =
      (ε ^ 2)⁻¹ * (2 * ⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ) := by
    have hs_eq : s = (ε ^ 2)⁻¹ • fun y ↦ ⟪X y, X y⟫_ℝ := by
      ext y; dsimp only [s]
      rw [Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq, div_eq_inv_mul]
    rw [hs_eq, mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    have hinner := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
      ((hX x).mdifferentiableAt (by simp)) ((hX x).mdifferentiableAt (by simp))
    beta_reduce at hinner
    rw [hinner, real_inner_comm (X x) (leviCivitaConnection I M X x (X x)), two_mul]
  have hZ_eq : sphericalDualField X ε = φ • X :=
    funext fun y ↦ sphericalDualField_def X ε y
  rw [hZ_eq, hdiv_smul]
  change φ x * divergence I X x + mvfderiv I (sphereDualProfile d ∘ s) x (X x) = _
  rw [hφ_comp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsd.deriv, hs_deriv]
  dsimp only [φ, s, d]
  ring

variable (I M) in
/-- **Single-field geodesic difference-quotient lower bound:**
`ofReal (k_d * ∫ f div X dV) ≤ liminf_{r → 0⁺} ofReal (Q_f(r))` for any `2 ≤ finrank ℝ E`,
`C^∞` unit-bounded vector field `X`, and `f ∈ L¹(M)`. -/
theorem ofReal_integral_mul_divergence_le_liminf_geodesicQuotient
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 2 ≤ Module.finrank ℝ E)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hX1 : ∀ x, ‖X x‖ ≤ 1) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    ENNReal.ofReal (sphereVolumeRatio (Module.finrank ℝ E) *
        ∫ x : M, f x * divergence I X x ∂riemannianVolume I M) ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (
        (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|
            ∂unitTangentLiouvilleMeasure I M)) (𝓝[>] 0) := by
  let _ : CompactSpace (UnitTangentBundle I M) := compactSpace_unitTangentBundle I M
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let d := Module.finrank ℝ E
  have hd1 : 1 ≤ d := by omega
  let vol := riemannianVolume I M
  obtain ⟨C_cov, hC_cov0, hC_cov⟩ := exists_norm_leviCivita_le_mul_norm hX
  have hdiv_cont : Continuous (divergence I X) := by
    have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (by simpa using hX.of_le (by simp))).continuous
  obtain ⟨C₀, hC₀⟩ := ((isCompact_univ (X := M)).image hdiv_cont.norm).bddAbove
  let C_div : ℝ := max C₀ 0
  have hC_div0 : 0 ≤ C_div := le_max_right C₀ 0
  have hC_div : ∀ x : M, |divergence I X x| ≤ C_div := fun x ↦
    (hC₀ ⟨x, mem_univ x, rfl⟩).trans (le_max_left C₀ 0)
  let M_bd : ℝ := sphereVolumeRatio d * C_div + C_cov
  have hdiv_eps_bound : ∀ {ε : ℝ}, 0 < ε → ∀ x : M,
      |divergence I (sphericalDualField X ε) x| ≤ M_bd := by
    intro ε hε x
    rw [divergence_sphericalDualField_eq hd1 hX hε x]
    have hp_nn : 0 ≤ sphereDualProfile d (‖X x‖ ^ 2 / ε ^ 2) := sphereDualProfile_nonneg _ _
    have hp_le : sphereDualProfile d (‖X x‖ ^ 2 / ε ^ 2) ≤ sphereVolumeRatio d :=
      sphereDualProfile_le_sphereVolumeRatio hd (by positivity)
    have hterm1 : |sphereDualProfile d (‖X x‖ ^ 2 / ε ^ 2) * divergence I X x| ≤
        sphereVolumeRatio d * C_div := by
      rw [abs_mul, abs_of_nonneg hp_nn]
      exact mul_le_mul hp_le (hC_div x) (abs_nonneg _)
        (sphereVolumeRatio_pos (by omega)).le
    have hterm2 : |2 * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2) * (ε ^ 2)⁻¹ *
        ⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ| ≤ C_cov := by
      rcases eq_or_ne (X x) 0 with hx0 | hx0
      · simp [hx0, hC_cov0]
      · have hnorm_pos : 0 < ‖X x‖ := norm_pos_iff.mpr hx0
        have hq_nn : 0 ≤ ‖X x‖ ^ 2 / ε ^ 2 := by positivity
        have hq_bd := sphereDualProfileDeriv_bounds hd1 hq_nn
        have hrew : 2 * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2) * (ε ^ 2)⁻¹ *
            ⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ =
            (2 * (‖X x‖ ^ 2 / ε ^ 2) * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2)) *
              (⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ / ‖X x‖ ^ 2) := by
          field_simp [hnorm_pos.ne', hε.ne']
        rw [hrew, abs_mul, abs_of_nonneg hq_bd.1]
        have hin_le : |⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ / ‖X x‖ ^ 2| ≤ C_cov := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hnorm_pos), div_le_iff₀ (sq_pos_of_pos hnorm_pos)]
          calc |⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ|
              ≤ ‖leviCivitaConnection I M X x (X x)‖ * ‖X x‖ := abs_real_inner_le_norm _ _
            _ ≤ (C_cov * ‖X x‖) * ‖X x‖ :=
                mul_le_mul_of_nonneg_right (hC_cov x (X x)) hnorm_pos.le
            _ = C_cov * ‖X x‖ ^ 2 := by ring
        calc (2 * (‖X x‖ ^ 2 / ε ^ 2) * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2)) *
              |⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ / ‖X x‖ ^ 2|
            ≤ 1 * C_cov := mul_le_mul hq_bd.2 hin_le (abs_nonneg _) zero_le_one
          _ = C_cov := one_mul _
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hnull : vol {x : M | X x = 0 ∧ divergence I X x ≠ 0} = 0 := by
    have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact riemannianVolume_zero_and_divergence_ne_zero_eq_zero (hX.of_le (by simp))
  have hae_div : ∀ᵐ x ∂vol,
      Tendsto (fun ε : ℝ ↦ divergence I (sphericalDualField X ε) x) (𝓝[>] 0)
        (𝓝 (sphereVolumeRatio d * divergence I X x)) := by
    have hnot : ∀ᵐ x ∂vol, x ∉ {x : M | X x = 0 ∧ divergence I X x ≠ 0} := by
      dsimp only [vol]
      exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
    filter_upwards [hnot] with x hx
    rcases eq_or_ne (X x) 0 with hx0 | hx0
    · have hdiv0 : divergence I X x = 0 := by
        by_contra hne
        exact hx ⟨hx0, hne⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [divergence_sphericalDualField_eq hd1 hX hε x, hx0, hdiv0]
      simp
    · have hnorm_pos : 0 < ‖X x‖ := norm_pos_iff.mpr hx0
      have hsq_pos : 0 < ‖X x‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hsq_lim : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
            ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ sq_pos_of_pos hε)
      have hq_lim : Tendsto (fun ε : ℝ ↦ ‖X x‖ ^ 2 / ε ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
        simpa only [div_eq_mul_inv] using
          show Tendsto (fun ε : ℝ ↦ ‖X x‖ ^ 2 * (ε ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop from
            Tendsto.const_mul_atTop hsq_pos (tendsto_inv_nhdsGT_zero.comp hsq_lim)
      have hlim1 : Tendsto (fun ε : ℝ ↦
          sphereDualProfile d (‖X x‖ ^ 2 / ε ^ 2) * divergence I X x)
          (𝓝[>] 0) (𝓝 (sphereVolumeRatio d * divergence I X x)) :=
        ((tendsto_sphereDualProfile_atTop hd).comp hq_lim).mul_const _
      have hlim2 : Tendsto (fun ε : ℝ ↦
          2 * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2) * (ε ^ 2)⁻¹ *
            ⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
        have hz : Tendsto (fun ε : ℝ ↦
            (2 * (‖X x‖ ^ 2 / ε ^ 2) * sphereDualProfileDeriv d (‖X x‖ ^ 2 / ε ^ 2)) *
              (⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ / ‖X x‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
          have h := ((tendsto_mul_sphereDualProfileDeriv_atTop hd1).comp hq_lim).mul_const
            (⟪leviCivitaConnection I M X x (X x), X x⟫_ℝ / ‖X x‖ ^ 2)
          rw [zero_mul] at h
          exact h
        refine hz.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        field_simp [hnorm_pos.ne', hε.ne']
      simpa only [add_zero] using (hlim1.add hlim2).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (divergence_sphericalDualField_eq hd1 hX hε x).symm)
  have hint_lim : Tendsto (fun ε : ℝ ↦ ∫ x : M, f x * divergence I (sphericalDualField X ε) x ∂vol)
      (𝓝[>] 0) (𝓝 (sphereVolumeRatio d * ∫ x : M, f x * divergence I X x ∂vol)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M_bd * |f x|) ?_ ?_
      (hf.norm.const_mul M_bd) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hZ_cont : Continuous (divergence I (sphericalDualField X ε)) := by
        have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
        have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        have hZ_sm : ContMDiff I I.tangent (0 + 1)
            (fun y ↦ (⟨y, sphericalDualField X ε y⟩ : TangentBundle I M)) := by
          simpa using contMDiff_sphericalDualField hd1 (hX.of_le (by simp)) ε
        exact (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) hZ_sm).continuous
      exact (hf.bdd_mul hZ_cont.aestronglyMeasurable (ae_of_all _ fun x ↦
        (Real.norm_eq_abs _).symm ▸ hdiv_eps_bound hε x)).aestronglyMeasurable.congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm |f x|]
      exact mul_le_mul_of_nonneg_right (hdiv_eps_bound hε x) (abs_nonneg _)
    · exact hae_div.mono fun x hx ↦ by
        simpa only [mul_left_comm] using hx.const_mul (f x)
  have h_enn_lim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal
      (∫ x : M, f x * divergence I (sphericalDualField X ε) x ∂vol)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (sphereVolumeRatio d * ∫ x : M, f x * divergence I X x ∂vol))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hint_lim
  exact le_of_tendsto h_enn_lim (eventually_nhdsWithin_of_forall fun ε hε ↦
    ofReal_integral_mul_divergence_sphericalDualField_le I M hd1 hX hX1 hε hf)

private lemma integrable_comp_proj_unitTangentLiouvilleMeasure'
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) (unitTangentLiouvilleMeasure I M) := by
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  let μ_SM := unitTangentLiouvilleMeasure I M
  let g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hf.aestronglyMeasurable.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hfg
  let πp : UnitTangentBundle I M → M := fun θ ↦ θ.1.proj
  have hπ_meas : Measurable πp :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val).measurable
  have hae_N : ∀ᵐ x ∂riemannianVolume I M, x ∉ N :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN_zero)
  have hpre_zero : μ_SM (πp ⁻¹' N) = 0 := by
    refine unitTangentLiouvilleMeasure_apply_eq_zero (hN_meas.preimage hπ_meas) ?_
    filter_upwards [hae_N] with x hx
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    exact ae_of_all _ fun w hw ↦ hx hw
  have hae_pre : ∀ᵐ θ ∂μ_SM, θ ∉ πp ⁻¹' N := by
    dsimp only [μ_SM]
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hpre_zero)
  have hae_SM : (fun θ : UnitTangentBundle I M ↦ f θ.1.proj) =ᵐ[μ_SM] fun θ ↦ g θ.1.proj :=
    hae_pre.mono fun θ hθ ↦ not_not.mp fun hne ↦ hθ (hN_sub hne)
  refine ⟨(hg_meas.comp hπ_meas).aestronglyMeasurable.congr hae_SM.symm, ?_⟩
  have hfin_g : ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM < ⊤ := by
    change ∫⁻ θ : UnitTangentBundle I M, ((fun x ↦ ‖g x‖ₑ) ∘ πp) θ
      ∂unitTangentLiouvilleMeasure I M < ⊤
    rw [lintegral_unitTangentLiouvilleMeasure (hg_meas.eNorm.comp hπ_meas)]
    have hfib : ∀ x : M,
        (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
         have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
         ∫⁻ w : sphere (0 : TangentSpace I x) 1,
           ((fun y ↦ ‖g y‖ₑ) ∘ πp)
             ⟨⟨x, w.1⟩, (mem_unitTangentSet_iff I M).mpr (mem_sphere_zero_iff_norm.mp w.2)⟩
           ∂Measure.toSphere (volume : Measure (TangentSpace I x))) =
        ENNReal.ofReal (roundSphereVolume (Module.finrank ℝ E - 1)) * ‖g x‖ₑ := fun x ↦ by
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      dsimp only [Function.comp_apply, πp]
      rw [lintegral_const, toSphere_volume_apply_univ, TauCeti.finrank_tangentSpace (I := I) x,
        roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (Module.finrank ℝ E - 1),
        show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
          exact_mod_cast Nat.sub_add_cancel hd, mul_comm]
    rw [lintegral_congr hfib, lintegral_const_mul _ hg_meas.eNorm]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h_en : ∫⁻ x, ‖g x‖ₑ ∂riemannianVolume I M = ∫⁻ x, ‖f x‖ₑ ∂riemannianVolume I M :=
      lintegral_congr_ae (hfg.symm.mono fun x hx ↦ by dsimp only [g]; rw [hx])
    rw [h_en]
    exact hf.2
  change ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM < ⊤
  have h_eq : ∫⁻ θ : UnitTangentBundle I M, ‖f θ.1.proj‖ₑ ∂μ_SM =
      ∫⁻ θ : UnitTangentBundle I M, ‖g θ.1.proj‖ₑ ∂μ_SM :=
    lintegral_congr_ae (hae_SM.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  rwa [h_eq]

variable (I M) in
/-- **Geodesic difference-quotient lower bound for total variation (Liouville form):**
on any compact boundaryless Hausdorff smooth Riemannian manifold of dimension `d ≥ 2`,
`k_d * V[f] ≤ liminf_{r → 0⁺} Q_f(r)` in `ℝ≥0∞` for every `f ∈ L¹(M)`. -/
theorem totalVariation_le_liminf_geodesicQuotient
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    (hd : 2 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    ENNReal.ofReal (sphereVolumeRatio (Module.finrank ℝ E)) * totalVariation I M f ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (
        (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|
            ∂unitTangentLiouvilleMeasure I M)) (𝓝[>] 0) := by
  rw [totalVariation_eq_iSup_of_compactSpace, ENNReal.mul_iSup]
  refine iSup_le fun X ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hX ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hX1 ↦ ?_
  have hk_nn : 0 ≤ sphereVolumeRatio (Module.finrank ℝ E) := (sphereVolumeRatio_pos hd).le
  rw [← ENNReal.ofReal_mul hk_nn]
  exact ofReal_integral_mul_divergence_le_liminf_geodesicQuotient I M hd hX hX1 hf

/-- **Geodesic difference-quotient lower bound for total variation (exponential-map fiber form):**
on any compact boundaryless Hausdorff smooth Riemannian manifold of dimension `d ≥ 2`,
`k_d * V[f] ≤ liminf_{r → 0⁺} r⁻¹ ∫_M ⨍_{S_x M} |f(exp_x(rw)) - f(x)| dw dV(x)` in `ℝ≥0∞` for
every `f ∈ L¹(M)`. -/
theorem totalVariation_le_liminf_expQuotient
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hd : 2 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : Integrable f (riemannianVolume I M)) :
    ENNReal.ofReal (sphereVolumeRatio (Module.finrank ℝ E)) * totalVariation I M f ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (
        r⁻¹ * ∫ x : M, (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
          (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
           have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫ w : sphere (0 : TangentSpace I x) 1,
             |f (riemannianExp I M x (r • w.1)) - f x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M)) (𝓝[>] 0) := by
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  let _ : BorelSpace (UnitTangentBundle I M) :=
    Subtype.borelSpace (fun z : TangentBundle I M ↦ z ∈ unitTangentSet I M)
  have hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p := isGeodesicallyCompleteAt_of_compactSpace
  have hf_proj : Integrable (fun θ : UnitTangentBundle I M ↦ f θ.1.proj)
      (unitTangentLiouvilleMeasure I M) :=
    integrable_comp_proj_unitTangentLiouvilleMeasure' (by omega) hf
  have h_eq : ∀ r : ℝ,
      (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * r⁻¹ *
          ∫ θ : UnitTangentBundle I M,
            |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|
            ∂unitTangentLiouvilleMeasure I M =
        r⁻¹ * ∫ x : M, (roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ *
          (let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
           have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
           ∫ w : sphere (0 : TangentSpace I x) 1,
             |f (riemannianExp I M x (r • w.1)) - f x|
             ∂Measure.toSphere (volume : Measure (TangentSpace I x)))
          ∂riemannianVolume I M := fun r ↦ by
    have hme : MeasurableEmbedding (unitGeodesicFlow I M r) := by
      have he : unitGeodesicFlow I M r = ⇑((unitTangentGeodesicFlow I M hcomp).toHomeomorph r) :=
        funext fun θ ↦ (unitTangentGeodesicFlow_apply hcomp r θ).symm
      rw [he]
      exact ((unitTangentGeodesicFlow I M hcomp).toHomeomorph r).measurableEmbedding
    have hf_r : Integrable (fun θ : UnitTangentBundle I M ↦
        f (unitGeodesicFlow I M r θ).1.proj) (unitTangentLiouvilleMeasure I M) :=
      (measurePreserving_unitGeodesicFlow (by omega) hcomp r).integrable_comp_emb hme |>.mpr hf_proj
    have h_int_abs : Integrable (fun θ : UnitTangentBundle I M ↦
        |f (unitGeodesicFlow I M r θ).1.proj - f θ.1.proj|) (unitTangentLiouvilleMeasure I M) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf_r.sub hf_proj).norm
    rw [integral_unitTangentLiouvilleMeasure h_int_abs,
      mul_assoc, mul_left_comm, ← integral_const_mul]
    refine congrArg (r⁻¹ * ·) (integral_congr_ae (.of_forall fun x ↦ ?_))
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    refine congrArg ((roundSphereVolume (Module.finrank ℝ E - 1))⁻¹ * ·)
      (integral_congr_ae (.of_forall fun w ↦ ?_))
    dsimp only
    rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, riemannianExp_smul]
  simpa only [h_eq] using totalVariation_le_liminf_geodesicQuotient I M hd hf

end DivLimAndQuot
end DivergenceLimit

end RiemannianBV
