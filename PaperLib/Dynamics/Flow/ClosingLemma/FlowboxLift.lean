/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxBump
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flowbox lift and $C^1$ flow stability for the closing lemma

Building on `PaperLib.Dynamics.Flow.ClosingLemma.FlowboxBump`, this module provides:

1. **Straightening flowbox charts and lifts**: linear splitting `E ≃L[ℝ] ℝ × E'`, straightening
   charts around regular points (`exists_straightening_flowbox_chart`), single-box lifts
   (`exists_flowbox_perturbation_lift`), and disjoint multi-box superposition
   (`exists_disjoint_multi_flowbox_perturbation_lift`).
2. **$C^1$ continuous dependence of flows and differentials**: uniform closeness of trajectories and
   differentials in chart coordinates via Gronwall's inequality
   (`exists_c1_perturbation_flow_mfderiv_close`).
3. **Nontrivial witnesses**: positive and negative witnesses for `IsC1CloseOnChart`, `IsC1Close`,
   `perturbedField`, `chartVecField`, an explicit flowbox lift on `ℝ × ℝ`, and a $C^1$ blow-up
   witness when `‖w‖ / ρ → ∞`.
-/

public section

noncomputable section

open Bundle Filter Function Metric Set Topology VectorField
open scoped ContDiff Manifold

namespace Dynamics.ClosingLemma

/-! ### 1. Straightening flowbox charts and single/multi-box lifts -/

section FlowboxLifts

/-- Given a nonzero vector `u` in a real normed space `E`, there exist a hyperplane
`E' : Submodule ℝ E` and a continuous linear equivalence `L : E ≃L[ℝ] ℝ × E'` sending `u` to
`(1, 0)`. -/
theorem exists_linearEquiv_prod_apply_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) :
    ∃ (E' : Submodule ℝ E) (L : E ≃L[ℝ] ℝ × E'), L u = (1, 0) := by
  obtain ⟨φ, -, hφu⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.2 hu)
  let ψ : StrongDual ℝ E := ‖u‖⁻¹ • φ
  have hψu : ψ u = 1 := by
    simp [ψ, hφu, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  let E' : Submodule ℝ E := LinearMap.ker (ψ : E →ₗ[ℝ] ℝ)
  let eₗ : E ≃ₗ[ℝ] ℝ × E' :=
    { toFun := fun v ↦
        (ψ v, ⟨v - ψ v • u, by simp [E', LinearMap.mem_ker, map_sub, map_smul, hψu]⟩)
      invFun := fun p ↦ p.1 • u + p.2.1
      map_add' := fun v₁ v₂ ↦ by
        ext <;> simp [map_add, add_smul]
        abel
      map_smul' := fun c v ↦ by
        ext <;> simp [map_smul, smul_smul, smul_sub]
      left_inv := fun v ↦ by simp
      right_inv := fun p ↦ by
        have hp2 : ψ p.2.1 = 0 := p.2.2
        ext
        · simp [map_add, map_smul, hψu, hp2]
        · simp [map_add, map_smul, hψu, hp2] }
  refine ⟨E',
    { toLinearEquiv := eₗ
      continuous_toFun :=
        ψ.continuous.prodMk
          ((continuous_id.sub (ψ.continuous.smul continuous_const)).subtype_mk _)
      continuous_invFun :=
        (continuous_fst.smul continuous_const).add
          (continuous_subtype_val.comp continuous_snd) }, ?_⟩
  ext <;> simp [eₗ, hψu]

section ChartDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Straightened flowbox chart obtained by composing `e : OpenPartialHomeomorph M H` with `I`,
translating `p₀` to `0`, and applying a linear splitting `L : E ≃L[ℝ] ℝ × E'`. -/
def flowboxChart (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E') (p₀ : E) :
    OpenPartialHomeomorph M (ℝ × E') :=
  e.transHomeomorph (I.toHomeomorph.trans ((Homeomorph.addRight (-p₀)).trans L.toHomeomorph))

/-- Unfolding lemma for `flowboxChart`. -/
theorem flowboxChart_def (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E') (p₀ : E) :
    flowboxChart I e L p₀ =
      e.transHomeomorph
        (I.toHomeomorph.trans ((Homeomorph.addRight (-p₀)).trans L.toHomeomorph)) := by
  unfold flowboxChart; rfl

/-- Source of `flowboxChart`. -/
@[simp]
theorem flowboxChart_source (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E') (p₀ : E) :
    (flowboxChart I e L p₀).source = e.source := by
  simp [flowboxChart_def]

/-- Forward evaluation of `flowboxChart`. -/
@[simp]
theorem flowboxChart_apply (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E') (p₀ : E)
    (y : M) :
    flowboxChart I e L p₀ y = L (e.extend I y - p₀) := by
  simp [flowboxChart_def, sub_eq_add_neg, ModelWithCorners.toHomeomorph_apply]

/-- Inverse evaluation of `flowboxChart`. -/
@[simp]
theorem flowboxChart_symm_apply (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E') (p₀ : E)
    (q : ℝ × E') :
    (flowboxChart I e L p₀).symm q = (e.extend I).symm (L.symm q + p₀) := by
  simp [flowboxChart_def, ModelWithCorners.toHomeomorph_symm_apply, Homeomorph.addRight]

end ChartDefs

section Straightening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Near any regular point `x` (`f x ≠ 0`) of a smooth vector field `f` on `M`, there exist a
codimension-`1` subspace `E'`, a smooth chart `e`, a splitting `L : E ≃L[ℝ] ℝ × E'`, and `a, r > 0`
such that `Icc 0 a ×ˢ closedBall 0 r ⊆ (flowboxChart I e L (e.extend I x)).target` and `L` sends
`mfderiv I 𝓘(ℝ, E) (e.extend I) y (f y)` to `(1, 0)` on `e.source`. -/
theorem exists_straightening_flowbox_chart [IsManifold I ∞ M]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    {x : M} (hx : f x ≠ 0) :
    ∃ (E' : Submodule ℝ E) (e : OpenPartialHomeomorph M H) (L : E ≃L[ℝ] ℝ × E')
      (a r : ℝ),
      e ∈ IsManifold.maximalAtlas I ∞ M ∧
      x ∈ e.source ∧
      0 < a ∧ 0 < r ∧
      Icc 0 a ×ˢ closedBall (0 : E') r ⊆ (flowboxChart I e L (e.extend I x)).target ∧
      (∀ y ∈ e.source, L (mfderiv I 𝓘(ℝ, E) (e.extend I) y (f y)) = (1, 0)) := by
  have hm1 : (1 : ℕ∞) ≤ ⊤ := le_top
  have hmn : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by simp
  obtain ⟨e, u, he, hx_src, hu, hstraight⟩ :=
    TauCeti.exists_chart_mfderiv_eq_const hm1 hmn BoundarylessManifold.isInteriorPoint
      ((hf.of_le (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)).contMDiffOn) Filter.univ_mem hx
  obtain ⟨E', L, hLu⟩ := exists_linearEquiv_prod_apply_eq hu
  let Φ := flowboxChart I e L (e.extend I x)
  have h0_tgt : (0 : ℝ × E') ∈ Φ.target := by
    have hx_Φ : x ∈ Φ.source := by simpa [Φ] using hx_src
    simpa [Φ] using Φ.map_source hx_Φ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 Φ.open_target 0 h0_tgt
  let a : ℝ := δ / 2
  let r : ℝ := δ / 2
  refine ⟨E', e, L, a, r, he, hx_src, half_pos hδ_pos, half_pos hδ_pos, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    refine hball ?_
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, show a = δ / 2 from rfl]
    · rw [mem_closedBall_zero_iff] at hy
      linarith [show r = δ / 2 from rfl]
  · intro y hy
    change L (mfderiv I 𝓘(ℝ, E) (I ∘ e) y (f y)) = (1, 0)
    rw [hstraight y hy, hLu]

end Straightening

section Helpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [T2Space M] in
private lemma isOpen_extend_target' (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) :
    IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]
  exact e.open_target.preimage I.continuous_symm

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [T2Space M] in
private lemma extend_target_eq_image' (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) :
    (e.extend I).target = I '' e.target := by
  rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]

omit [FiniteDimensional ℝ E] in
private lemma chartVecField_openChartField_eq_zero_of_notMem
    {e Ψ : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 2 M) (hΨ : Ψ ∈ IsManifold.maximalAtlas I 2 M)
    {w : E → E} (hw : ContDiffOn ℝ 1 w (e.extend I).target)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (e.extend I).target)
    (hwK : ∀ p ∉ K, w p = 0) {y : M} (hyΨ : y ∈ Ψ.source)
    (hy_zero : y ∈ e.source → w (e.extend I y) = 0 ∧ fderiv ℝ w (e.extend I y) = 0) :
    chartVecField Ψ (openChartField I e w) (Ψ.extend I y) = 0 ∧
      fderiv ℝ (chartVecField Ψ (openChartField I e w)) (Ψ.extend I y) = 0 := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have he1 := IsManifold.maximalAtlas_subset_of_le h12 he
  have hΨ1 := IsManifold.maximalAtlas_subset_of_le h12 hΨ
  have hopen_tgt : ∀ c : OpenPartialHomeomorph M H, IsOpen (c.extend I).target :=
    isOpen_extend_target' I
  have hcont_symm : ∀ {c : OpenPartialHomeomorph M H}, c ∈ IsManifold.maximalAtlas I 1 M →
      ContinuousOn (c.extend I).symm (c.extend I).target := fun hc ↦ by
    rw [extend_target_eq_image' I]
    exact (contMDiffOn_extend_symm hc).continuousOn
  by_cases hye : y ∈ e.source
  · obtain ⟨hw0, hdw0⟩ := hy_zero hye
    set τ := I.extendCoordChange Ψ e
    set σ := I.extendCoordChange e Ψ
    have hz_τ : Ψ.extend I y ∈ τ.source := by
      change Ψ.extend I y ∈ (I.extendCoordChange Ψ e).source
      simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
        PartialEquiv.symm_source, e.extend_source, Ψ.extend_target]
      have hy_src : y ∈ (Ψ.extend I).source := by rwa [Ψ.extend_source]
      refine ⟨?_, ?_⟩
      · simpa [Ψ.extend_target] using (Ψ.extend I).map_source hy_src
      · change (Ψ.extend I).symm (Ψ.extend I y) ∈ e.source
        rwa [(Ψ.extend I).left_inv hy_src]
    have hτy : τ (Ψ.extend I y) = e.extend I y := by
      simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
      rw [(Ψ.extend I).left_inv (by rwa [Ψ.extend_source])]
    have hσ_c2 : ContDiffOn ℝ 2 σ σ.source := I.contDiffOn_extendCoordChange he hΨ
    have hτ_c2 : ContDiffOn ℝ 2 τ τ.source := I.contDiffOn_extendCoordChange hΨ he
    let L : E → E →L[ℝ] E := fun u ↦ fderiv ℝ σ (τ u)
    have hL_diff : DifferentiableAt ℝ L (Ψ.extend I y) := by
      have hσ_fd : ContDiffOn ℝ 1 (fderiv ℝ σ) σ.source :=
        hσ_c2.fderiv_of_isOpen I.isOpen_extendCoordChange_source (by norm_cast)
      have hL_c1 : ContDiffOn ℝ 1 L τ.source :=
        hσ_fd.comp (hτ_c2.of_le h12) fun z hz ↦ by
          dsimp only [τ, σ]
          rw [← ModelWithCorners.extendCoordChange_symm (I := I), PartialEquiv.symm_source]
          exact τ.map_source hz
      exact ((hL_c1 _ hz_τ).differentiableWithinAt one_ne_zero).differentiableAt
        (I.isOpen_extendCoordChange_source.mem_nhds hz_τ)
    have hτ_diff : DifferentiableAt ℝ τ (Ψ.extend I y) :=
      (((hτ_c2.of_le h12) _ hz_τ).differentiableWithinAt one_ne_zero).differentiableAt
        (I.isOpen_extendCoordChange_source.mem_nhds hz_τ)
    have hwe_tgt : e.extend I y ∈ (e.extend I).target :=
      (e.extend I).map_source (by rwa [e.extend_source])
    have hw_diff : DifferentiableAt ℝ w (τ (Ψ.extend I y)) := by
      rw [hτy]
      exact ((hw _ hwe_tgt).differentiableWithinAt one_ne_zero).differentiableAt
        ((hopen_tgt e).mem_nhds hwe_tgt)
    have hev : chartVecField Ψ (openChartField I e w) =ᶠ[𝓝 (Ψ.extend I y)]
        fun u ↦ L u (w (τ u)) := by
      filter_upwards [I.isOpen_extendCoordChange_source.mem_nhds hz_τ] with u hu
      have hτu_tgt : τ u ∈ (e.extend I).target := by
        dsimp only [τ] at hu ⊢
        simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
          PartialEquiv.symm_source, e.extend_source] at hu
        have hu' : (Ψ.extend I).symm u ∈ (e.extend I).source := by
          rw [e.extend_source]; exact hu.2
        exact (e.extend I).map_source hu'
      have heq_chart : chartVecField Ψ (openChartField I e w) u =
          fderiv ℝ σ (τ u) (chartVecField e (openChartField I e w) (τ u)) :=
        chartVecField_coordChange_eq he hΨ (openChartField I e w) hu
      rw [heq_chart, chartVecField_openChartField (I := I) he1 w hτu_tgt]
    have hcomp_diff : HasFDerivAt (fun u ↦ w (τ u))
        ((fderiv ℝ w (τ (Ψ.extend I y))).comp (fderiv ℝ τ (Ψ.extend I y))) (Ψ.extend I y) :=
      hw_diff.hasFDerivAt.comp (Ψ.extend I y) hτ_diff.hasFDerivAt
    have hclm := (hL_diff.hasFDerivAt.clm_apply hcomp_diff).congr_of_eventuallyEq hev
    have hz_val : chartVecField Ψ (openChartField I e w) (Ψ.extend I y) = 0 := by
      rw [hev.eq_of_nhds, hτy, hw0, map_zero]
    have hz_fd : fderiv ℝ (chartVecField Ψ (openChartField I e w)) (Ψ.extend I y) = 0 := by
      rw [hclm.fderiv, hτy, hw0, hdw0]
      ext v
      simp
    exact ⟨hz_val, hz_fd⟩
  · have hK₀ : IsCompact ((e.extend I).symm '' K) :=
      hK.image_of_continuousOn ((hcont_symm he1).mono (extend_target_eq_image' I e ▸ hKt))
    have hy_notK₀ : y ∉ (e.extend I).symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hye ((e.extend_source (I := I)).symm ▸ (e.extend I).map_target (hKt hp))
    have hmem_open : Ψ.extend I '' (Ψ.source \ (e.extend I).symm '' K) ∈ 𝓝 (Ψ.extend I y) := by
      have hsub : Ψ.extend I '' (Ψ.source \ (e.extend I).symm '' K) =
          (Ψ.extend I).target ∩ (Ψ.extend I).symm ⁻¹' (Ψ.source \ (e.extend I).symm '' K) := by
        ext z; constructor
        · rintro ⟨p, hp, rfl⟩
          have hp_src : p ∈ (Ψ.extend I).source := by rw [Ψ.extend_source]; exact hp.1
          refine ⟨(Ψ.extend I).map_source hp_src, ?_⟩
          rwa [mem_preimage, (Ψ.extend I).left_inv hp_src]
        · rintro ⟨hz_tgt, hz_mem⟩
          exact ⟨(Ψ.extend I).symm z, hz_mem, (Ψ.extend I).right_inv hz_tgt⟩
      rw [hsub]
      have hopen2 : IsOpen ((Ψ.extend I).target ∩
          (Ψ.extend I).symm ⁻¹' (Ψ.source \ (e.extend I).symm '' K)) :=
        (hcont_symm hΨ1).isOpen_inter_preimage (hopen_tgt Ψ)
          (Ψ.open_source.sdiff hK₀.isClosed)
      refine hopen2.mem_nhds ⟨?_, ?_⟩
      · exact (Ψ.extend I).map_source (by rwa [Ψ.extend_source])
      · rw [mem_preimage, (Ψ.extend I).left_inv (by rwa [Ψ.extend_source])]
        exact ⟨hyΨ, hy_notK₀⟩
    have hev : chartVecField Ψ (openChartField I e w) =ᶠ[𝓝 (Ψ.extend I y)] fun _ ↦ 0 := by
      filter_upwards [hmem_open] with z hz
      obtain ⟨p, hp, rfl⟩ := hz
      have hpsrc : p ∈ (Ψ.extend I).source := by rw [Ψ.extend_source]; exact hp.1
      have hptgt : Ψ.extend I p ∈ (Ψ.extend I).target := (Ψ.extend I).map_source hpsrc
      rw [chartVecField_eq_mfderiv (I := I) hΨ1 _ hptgt, (Ψ.extend I).left_inv hpsrc,
        openChartField_eq_zero hwK hp.2, map_zero]
      rfl
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq, fderiv_const_apply]⟩

omit [FiniteDimensional ℝ E] in
private lemma isMIntegralCurveOn_Icc_eqOn_maximalIntegralCurve
    [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I 1 M]
    {g : (x : M) → TangentSpace I x}
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    {γ : ℝ → M} {a : ℝ} (ha : 0 ≤ a) (hγ : IsMIntegralCurveOn γ g (Icc 0 a)) :
    Icc 0 a ⊆ maximalIntegralCurveInterval g (γ 0) ∧
      EqOn (maximalIntegralCurve g (γ 0)) γ (Icc 0 a) := by
  set J := maximalIntegralCurveInterval g (γ 0)
  set η := maximalIntegralCurve g (γ 0)
  let S : Set ℝ := {t ∈ Icc 0 a | Icc 0 t ⊆ J ∧ EqOn η γ (Icc 0 t)}
  have h0_mem : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hg (γ 0))
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ha⟩, ?_, ?_⟩
    · intro s hs
      rw [show s = 0 by linarith [hs.1, hs.2]]
      exact h0_mem
    · intro s hs
      rw [show s = 0 by linarith [hs.1, hs.2]]
      exact maximalIntegralCurve_zero
  set T := sSup S
  have hS_bdd : BddAbove S := ⟨a, fun _ ht ↦ ht.1.2⟩
  have hT_lub : IsLUB S T := isLUB_csSup ⟨0, h0S⟩ hS_bdd
  have hT_mem_Icc : T ∈ Icc 0 a := ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2⟩
  have hIco_sub : Ico 0 T ⊆ J ∧ EqOn η γ (Ico 0 T) := by
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).1 hs.2
      exact htS.2.1 ⟨hs.1, hst.le⟩
    · obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).1 hs.2
      exact htS.2.2 ⟨hs.1, hst.le⟩
  have hT_mem_J : T ∈ J := by
    rcases eq_or_lt_of_le hT_mem_Icc.1 with hT0 | hT0
    · rwa [← hT0]
    · by_contra hTJ
      have hJ_ub : T ∈ upperBounds J := fun s hs ↦ by
        by_contra hTs
        exact hTJ (ordConnected_maximalIntegralCurveInterval.out h0_mem hs
          ⟨hT0.le, le_of_not_ge hTs⟩)
      have hJ_lub : IsLUB J T := ⟨hJ_ub, fun b hb ↦ by
        by_contra hTb
        obtain ⟨t, htS, hbt⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).1 (lt_of_not_ge hTb)
        have htJ : t ∈ J := htS.2.1 ⟨htS.1.1, le_rfl⟩
        exact absurd (hb htJ) (not_le.2 hbt)⟩
      have hlim : Tendsto η (𝓝[<] T) (𝓝 (γ T)) := by
        have h1 : Tendsto γ (𝓝[<] T) (𝓝 (γ T)) :=
          (hγ.continuousOn.continuousWithinAt hT_mem_Icc).tendsto.mono_left
            (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT0)
              fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hT_mem_Icc.2⟩))
        refine h1.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with s hs
        exact (hIco_sub.2 ⟨hs.1.le, hs.2⟩).symm
      exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hg hJ_lub (γ T) hlim.mapClusterPt
  have hT_eq : η T = γ T := by
    rcases eq_or_lt_of_le hT_mem_Icc.1 with hT0 | hT0
    · rw [← hT0]; exact maximalIntegralCurve_zero
    · have hη_cont : ContinuousAt η T :=
        (isMIntegralCurveOn_maximalIntegralCurve hg).continuousOn.continuousAt
          (isOpen_maximalIntegralCurveInterval.mem_nhds hT_mem_J)
      have h1 : Tendsto η (𝓝[<] T) (𝓝 (η T)) := hη_cont.continuousWithinAt
      have h2 : Tendsto η (𝓝[<] T) (𝓝 (γ T)) := by
        have hγ_tend : Tendsto γ (𝓝[<] T) (𝓝 (γ T)) :=
          (hγ.continuousOn.continuousWithinAt hT_mem_Icc).tendsto.mono_left
            (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT0)
              fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hT_mem_Icc.2⟩))
        refine hγ_tend.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hT0] with s hs
        exact (hIco_sub.2 ⟨hs.1.le, hs.2⟩).symm
      exact tendsto_nhds_unique h1 h2
  have hT_mem_S : T ∈ S := by
    refine ⟨hT_mem_Icc, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact hT_mem_J
      · exact hIco_sub.1 ⟨hs.1, hst⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact hT_eq
      · exact hIco_sub.2 ⟨hs.1, hst⟩
  have hTa : T = a := by
    by_contra hne
    have hT_lt : T < a := lt_of_le_of_ne hT_mem_Icc.2 hne
    let e₀ := extChartAt I (γ T)
    let v' : E → E := fun z ↦
      tangentCoordChange I (e₀.symm z) (γ T) (e₀.symm z) (g (e₀.symm z))
    have hv'_c1 : ContDiffAt ℝ 1 v' (e₀ (γ T)) := by
      have hmd := (contMDiffAt_iff.1 (hg (γ T))).2
      rw [I.range_eq_univ, contDiffWithinAt_univ] at hmd
      exact hmd.snd
    obtain ⟨K_lip, s_lip, hs_lip, hlip⟩ := hv'_c1.exists_lipschitzOnWith
    have hη_ev : ∀ᶠ t in 𝓝 T, t ∈ J ∧ η t ∈ e₀.source ∧ e₀ (η t) ∈ s_lip := by
      have hη_cont : ContinuousAt η T :=
        (isMIntegralCurveOn_maximalIntegralCurve hg).continuousOn.continuousAt
          (isOpen_maximalIntegralCurveInterval.mem_nhds hT_mem_J)
      refine Filter.Eventually.and (isOpen_maximalIntegralCurveInterval.mem_nhds hT_mem_J) ?_
      refine Filter.Eventually.and (hη_cont.preimage_mem_nhds
        (by rw [hT_eq]; exact extChartAt_source_mem_nhds (I := I) _)) ?_
      have hcomp_cont : ContinuousAt (e₀ ∘ η) T :=
        ContinuousAt.comp (by rw [hT_eq]; exact continuousAt_extChartAt (γ T)) hη_cont
      exact hcomp_cont.preimage_mem_nhds (by rw [Function.comp_apply, hT_eq]; exact hs_lip)
    have hγ_ev : ∀ᶠ t in 𝓝[Icc 0 a] T, γ t ∈ e₀.source ∧ e₀ (γ t) ∈ s_lip := by
      have hγ_cont := hγ.continuousOn.continuousWithinAt hT_mem_Icc
      refine Filter.Eventually.and
        (hγ_cont.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds _)) ?_
      exact ((continuousAt_extChartAt (γ T)).continuousWithinAt.comp hγ_cont
        (mapsTo_image _ _)).preimage_mem_nhdsWithin hs_lip
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 hη_ev
    obtain ⟨U₀, hU₀_open, hTU₀, hU₀_sub⟩ := mem_nhdsWithin.1 hγ_ev
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.1 hU₀_open T hTU₀
    let δ : ℝ := min (a - T) (min (δ₁ / 2) (δ₂ / 2))
    have hδ_pos : 0 < δ := lt_min (sub_pos.2 hT_lt) (lt_min (half_pos hδ₁) (half_pos hδ₂))
    have hδ_le_a : T + δ ≤ a := by linarith [min_le_left (a - T) (min (δ₁ / 2) (δ₂ / 2))]
    have hδ_lt_1 : δ < δ₁ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    have hδ_lt_2 : δ < δ₂ :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
    have hIcc_η : ∀ t ∈ Icc T (T + δ), t ∈ J ∧ η t ∈ e₀.source ∧ e₀ (η t) ∈ s_lip := fun t ht ↦
      hδ₁_sub (by
        rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2])
    have hIcc_γ : ∀ t ∈ Icc T (T + δ), t ∈ Icc 0 a ∧ γ t ∈ e₀.source ∧ e₀ (γ t) ∈ s_lip :=
      fun t ht ↦ by
        have ht_Icc : t ∈ Icc 0 a := ⟨hT_mem_Icc.1.trans ht.1, ht.2.trans hδ_le_a⟩
        have ht_U₀ : t ∈ U₀ := hδ₂_sub (by
          rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)]
          linarith [ht.2])
        exact ⟨ht_Icc, hU₀_sub ⟨ht_U₀, ht_Icc⟩⟩
    have hη_cont : ContinuousOn (e₀ ∘ η) (Icc T (T + δ)) := fun t ht ↦
      (continuousOn_extChartAt (γ T) _ (hIcc_η t ht).2.1).comp
        (((isMIntegralCurveOn_maximalIntegralCurve hg).continuousOn.continuousWithinAt
          (hIcc_η t ht).1).mono fun s hs ↦ (hIcc_η s hs).1)
        (fun s hs ↦ (hIcc_η s hs).2.1)
    have hγ_cont : ContinuousOn (e₀ ∘ γ) (Icc T (T + δ)) := fun t ht ↦
      (continuousOn_extChartAt (γ T) _ (hIcc_γ t ht).2.1).comp
        ((hγ.continuousOn.continuousWithinAt (hIcc_γ t ht).1).mono fun s hs ↦ (hIcc_γ s hs).1)
        (fun s hs ↦ (hIcc_γ s hs).2.1)
    have hη_deriv : ∀ t ∈ Ico T (T + δ),
        HasDerivWithinAt (e₀ ∘ η) (v' ((e₀ ∘ η) t)) (Ici t) t := fun t ht ↦ by
      have ht' := hIcc_η t ⟨ht.1, ht.2.le⟩
      have hsrc : maximalIntegralCurve g (γ 0) t ∈
          (extChartAt I (maximalIntegralCurve g (γ 0) T)).source := by
        change η t ∈ (extChartAt I (η T)).source
        rw [hT_eq]
        exact ht'.2.1
      have hdr : HasDerivWithinAt
          (extChartAt I (maximalIntegralCurve g (γ 0) T) ∘ maximalIntegralCurve g (γ 0))
          (tangentCoordChange I (maximalIntegralCurve g (γ 0) t)
            (maximalIntegralCurve g (γ 0) T) (maximalIntegralCurve g (γ 0) t)
            (g (maximalIntegralCurve g (γ 0) t))) univ t :=
        ((isMIntegralCurveOn_maximalIntegralCurve hg).hasDerivWithinAt
          (t₀ := T) ht'.1 hsrc).mono_of_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_maximalIntegralCurveInterval.mem_nhds ht'.1))
      have heq : v' ((e₀ ∘ η) t) = tangentCoordChange I (η t) (γ T) (η t) (g (η t)) := by
        dsimp [v', Function.comp_apply]
        have hinv : e₀.symm (e₀ (η t)) = η t := e₀.left_inv ht'.2.1
        revert hinv; generalize e₀.symm (e₀ (η t)) = q; rintro rfl; rfl
      have hdr' : HasDerivWithinAt (e₀ ∘ η) (v' ((e₀ ∘ η) t)) univ t := by
        rw [heq]
        change HasDerivWithinAt (extChartAt I (γ T) ∘ η)
          (tangentCoordChange I (η t) (γ T) (η t) (g (η t))) univ t
        rw [← hT_eq]
        exact hdr
      exact hdr'.mono (subset_univ _)
    have hγ_deriv : ∀ t ∈ Ico T (T + δ),
        HasDerivWithinAt (e₀ ∘ γ) (v' ((e₀ ∘ γ) t)) (Ici t) t := fun t ht ↦ by
      have ht' := hIcc_γ t ⟨ht.1, ht.2.le⟩
      have hdr := hγ.hasDerivWithinAt (t₀ := T) ht'.1 (by simpa [e₀] using ht'.2.1)
      have heq : v' ((e₀ ∘ γ) t) = tangentCoordChange I (γ t) (γ T) (γ t) (g (γ t)) := by
        dsimp [v', Function.comp_apply]
        have hinv : e₀.symm (e₀ (γ t)) = γ t := e₀.left_inv ht'.2.1
        revert hinv; generalize e₀.symm (e₀ (γ t)) = q; rintro rfl; rfl
      refine (heq ▸ hdr).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (T + δ), Iio_mem_nhds ht.2, fun u hu ↦
        ⟨hT_mem_Icc.1.trans (ht.1.trans hu.2), hu.1.le.trans hδ_le_a⟩⟩
    have hdist := dist_le_of_trajectories_ODE_of_mem (K := K_lip) (δ := 0) (v := fun _ ↦ v')
      (s := fun _ ↦ s_lip) (fun _ _ ↦ hlip) hη_cont hη_deriv
      (fun t ht ↦ (hIcc_η t ⟨ht.1, ht.2.le⟩).2.2)
      hγ_cont hγ_deriv (fun t ht ↦ (hIcc_γ t ⟨ht.1, ht.2.le⟩).2.2)
      (by simp [hT_eq])
    have hmem_S : T + δ ∈ S := by
      refine ⟨⟨hT_mem_Icc.1.trans (by linarith), hδ_le_a⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · rcases le_or_gt s T with hsT | hsT
        · exact hT_mem_S.2.1 ⟨hs.1, hsT⟩
        · exact (hIcc_η s ⟨hsT.le, hs.2⟩).1
      · rcases le_or_gt s T with hsT | hsT
        · exact hT_mem_S.2.2 ⟨hs.1, hsT⟩
        · have hd0 : dist ((e₀ ∘ η) s) ((e₀ ∘ γ) s) ≤ 0 := by
            simpa using hdist s ⟨hsT.le, hs.2⟩
          have heq_chart : e₀ (η s) = e₀ (γ s) := dist_le_zero.1 hd0
          have h1 := e₀.left_inv (hIcc_η s ⟨hsT.le, hs.2⟩).2.1
          have h2 := e₀.left_inv (hIcc_γ s ⟨hsT.le, hs.2⟩).2.1
          rw [← h1, heq_chart, h2]
    exact absurd (hT_lub.1 hmem_S) (by linarith)
  exact ⟨fun s hs ↦ hT_mem_S.2.1 (hTa ▸ hs), fun s hs ↦ hT_mem_S.2.2 (hTa ▸ hs)⟩

end Helpers


section FlowboxLiftTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] in
private lemma flowbox_closedBall_subset_target
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {e : OpenPartialHomeomorph M H} {L : E ≃L[ℝ] ℝ × E'} {p₀ : E} {a r : ℝ}
    (hΦ : Icc 0 a ×ˢ closedBall (0 : E') r ⊆ (flowboxChart I e L p₀).target)
    {c : E'} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball c ρ ⊆ ball (0 : E') r) :
    Icc 0 a ×ˢ closedBall c ρ ⊆ (flowboxChart I e L p₀).target := by
  have hcb : closedBall c ρ ⊆ closedBall (0 : E') r := by
    rw [← closure_ball c hρ.ne']
    exact closure_minimal (hball.trans ball_subset_closedBall) isClosed_closedBall
  exact (Set.prod_mono Subset.rfl hcb).trans hΦ

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private lemma isMIntegralCurveOn_Icc_perturbed_flowbox
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : (x : M) → TangentSpace I x}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (L : E ≃L[ℝ] ℝ × E') (p₀ : E) {a r : ℝ} (ha : 0 < a)
    (hΦ : Icc 0 a ×ˢ closedBall (0 : E') r ⊆ (flowboxChart I e L p₀).target)
    (hstraight : ∀ y ∈ e.source, L (mfderiv I 𝓘(ℝ, E) (e.extend I) y (f y)) = (1, 0))
    {c : E'} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball c ρ ⊆ ball (0 : E') r)
    {u v : E'} (hu : u ∈ closedBall c (ρ / 2)) (hv : v ∈ closedBall c (ρ / 2))
    {R : (x : M) → TangentSpace I x}
    (hR : ∀ y ∈ (flowboxChart I e L p₀).symm ''
      closure (Ioo 0 a ×ˢ ball c ρ), R y = 0) :
    let Φ := flowboxChart I e L p₀
    let wCoord : E → E := fun z ↦
      L.symm (perturbedField a c ρ (v - u) (L (z - p₀)) - (1, 0))
    let g : (x : M) → TangentSpace I x := fun y ↦ f y + openChartField I e wCoord y + R y
    let γ : ℝ → M := fun t ↦ Φ.symm (t, u + (∫ s in (0 : ℝ)..t, temporalBump a s) • (v - u))
    γ 0 = Φ.symm (0, u) ∧ γ a = Φ.symm (a, v) ∧ IsMIntegralCurveOn γ g (Icc 0 a) := by
  intro Φ wCoord g γ
  have h1infty : (1 : ℕ∞ω) ≤ ∞ := by simp
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1infty he
  have hsub_tgt : Icc 0 a ×ˢ closedBall c ρ ⊆ Φ.target :=
    flowbox_closedBall_subset_target hΦ hρ hball
  have h0 : γ 0 = Φ.symm (0, u) := by simp [γ]
  have ha_val : γ a = Φ.symm (a, v) := by simp [γ, integral_temporalBump ha]
  refine ⟨h0, ha_val, fun t ht ↦ ?_⟩
  let γ₀ : ℝ → ℝ × E' := fun s ↦ (s, u + (∫ r in (0 : ℝ)..s, temporalBump a r) • (v - u))
  have hint_mem : ∀ s ∈ Icc 0 a, ∫ r in (0 : ℝ)..s, temporalBump a r ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    refine ⟨intervalIntegral.integral_nonneg hs.1 fun r _ ↦ temporalBump_nonneg ha.le r, ?_⟩
    rw [← integral_temporalBump ha]
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun r ↦ temporalBump_nonneg ha.le r)
      ((contDiff_temporalBump (n := 0) a).continuous.intervalIntegrable 0 a)
  have hγ₀_mem_half : ∀ s ∈ Icc 0 a, γ₀ s ∈ Icc 0 a ×ˢ closedBall c (ρ / 2) := fun s hs ↦ by
    refine ⟨hs, ?_⟩
    have hconv : Convex ℝ (closedBall c (ρ / 2)) := convex_closedBall c (ρ / 2)
    simpa [γ₀] using hconv.add_smul_sub_mem hu hv (hint_mem s hs)
  have hγ₀_tgt : ∀ s ∈ Icc 0 a, γ₀ s ∈ Φ.target := fun s hs ↦
    hsub_tgt ⟨(hγ₀_mem_half s hs).1,
      (closedBall_subset_closedBall (half_le_self hρ.le)) (hγ₀_mem_half s hs).2⟩
  have hγ_src : ∀ s ∈ Icc 0 a, γ s ∈ e.source := fun s hs ↦ by
    rw [← flowboxChart_source I e L p₀]
    exact Φ.map_target (hγ₀_tgt s hs)
  have hγ_clos : γ t ∈ Φ.symm '' closure (Ioo 0 a ×ˢ ball c ρ) := by
    refine ⟨γ₀ t, ?_, rfl⟩
    rw [closure_prod_eq, closure_Ioo ha.ne, closure_ball c (hρ.ne')]
    have hmem := hγ₀_mem_half t ht
    exact ⟨hmem.1, closedBall_subset_closedBall (half_le_self hρ.le) hmem.2⟩
  have hRt : R (γ t) = 0 := hR (γ t) hγ_clos
  have hderiv_γ₀ := (hasDerivAt_perturbedField_integral ha hρ hu
    (w := v - u) (by simpa [add_sub_cancel] using hv)).2.2 t
  have hext_eq : ∀ s ∈ Icc 0 a, e.extend I (γ s) = L.symm (γ₀ s) + p₀ := fun s hs ↦ by
    have hΦ_eq : Φ (γ s) = γ₀ s := Φ.right_inv (hγ₀_tgt s hs)
    have hL := congrArg L.symm hΦ_eq
    simp only [Φ, flowboxChart_apply, ContinuousLinearEquiv.symm_apply_apply] at hL
    exact eq_add_of_sub_eq hL
  have hcurve_E : HasDerivWithinAt (fun s ↦ L.symm (γ₀ s) + p₀)
      (L.symm (perturbedField a c ρ (v - u) (γ₀ t))) (Icc 0 a) t :=
    ((L.symm.hasFDerivAt.comp_hasDerivAt t hderiv_γ₀).add_const p₀).hasDerivWithinAt
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm (L.symm (γ₀ t) + p₀) := by
    have hzt : L.symm (γ₀ t) + p₀ ∈ (e.extend I).target := by
      rw [← hext_eq t ht]
      exact (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hγ_src t ht)
    have hzt' : L.symm (γ₀ t) + p₀ ∈ I '' e.target := by
      rwa [← extend_target_eq_image' I e]
    have hmd := (contMDiffOn_extend_symm he1).mdifferentiableOn one_ne_zero _ hzt'
    rw [← extend_target_eq_image' I e] at hmd
    exact hmd.mdifferentiableAt ((isOpen_extend_target' I e).mem_nhds hzt)
  have hcomp_mf := hsymm_md.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hcurve_E.hasFDerivWithinAt.hasMFDerivWithinAt
  have hcongr_γ : γ =ᶠ[𝓝[Icc 0 a] t] (e.extend I).symm ∘ fun s ↦ L.symm (γ₀ s) + p₀ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, ← hext_eq s hs]
    exact ((e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hγ_src s hs)).symm
  have hpt_eq : ((e.extend I).symm ∘ fun s ↦ L.symm (γ₀ s) + p₀) t = γ t := by
    simp only [Function.comp_apply, ← hext_eq t ht]
    exact (e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hγ_src t ht)
  have hmf := hcomp_mf.congr_of_eventuallyEq hcongr_γ hpt_eq.symm
  refine hmf.congr_mfderiv ?_
  set vE : TangentSpace 𝓘(ℝ, E) (L.symm (γ₀ t) + p₀) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (L.symm (γ₀ t) + p₀)).symm
      (L.symm (perturbedField a c ρ (v - u) (γ₀ t)))
  have hvec : g (γ t) = mfderiv 𝓘(ℝ, E) I (e.extend I).symm (L.symm (γ₀ t) + p₀) vE := by
    have hγt_tgt : e.extend I (γ t) ∈ (e.extend I).target :=
      (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hγ_src t ht)
    have h_f : mvfderiv I (e.extend I) (γ t) (f (γ t)) = L.symm (1, 0) :=
      (L.symm_apply_eq.2 (hstraight (γ t) (hγ_src t ht)).symm).symm
    have h_Δ : mvfderiv I (e.extend I) (γ t) (openChartField I e wCoord (γ t)) =
        wCoord (e.extend I (γ t)) := by
      have heq1 := chartVecField_eq_mfderiv (I := I) he1 (openChartField I e wCoord) hγt_tgt
      have heq2 := chartVecField_openChartField (I := I) he1 wCoord hγt_tgt
      rw [(e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hγ_src t ht)] at heq1
      exact (mvfderiv_apply_eq_mfderiv_apply (e.extend I) (γ t) _).trans (heq1.symm.trans heq2)
    have h_sum_E : mvfderiv I (e.extend I) (γ t) (g (γ t)) =
        L.symm (perturbedField a c ρ (v - u) (γ₀ t)) := by
      have hg_t : g (γ t) = f (γ t) + openChartField I e wCoord (γ t) := by
        simp [g, hRt]
      rw [hg_t, ContinuousLinearMap.map_add, h_f, h_Δ]
      simp only [wCoord, hext_eq t ht, add_sub_cancel_right,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [← L.symm.map_add, add_sub_cancel]
    have h_sum_T : mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (g (γ t)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e.extend I (γ t))).symm
          (L.symm (perturbedField a c ρ (v - u) (γ₀ t))) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e.extend I (γ t))).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact h_sum_E
    have hid : id =ᶠ[𝓝 (γ t)] (e.extend I).symm ∘ e.extend I := by
      filter_upwards [e.open_source.mem_nhds (hγ_src t ht)] with z hz
      exact ((e.extend I).left_inv ((e.extend_source (I := I)).symm ▸ hz)).symm
    have he_md : MDifferentiableAt I 𝓘(ℝ, E) (e.extend I) (γ t) :=
      ((e.contMDiffOn_extend (I := I) he1).mdifferentiableOn one_ne_zero _
        (hγ_src t ht)).mdifferentiableAt (e.open_source.mem_nhds (hγ_src t ht))
    have hsymm_md' : MDifferentiableAt 𝓘(ℝ, E) I (e.extend I).symm (e.extend I (γ t)) := by
      rwa [hext_eq t ht]
    have hcomp_id := ((hsymm_md'.hasMFDerivAt.comp (γ t) he_md.hasMFDerivAt).congr_of_eventuallyEq
      hid).mfderiv.symm.trans (mfderiv_id (I := I))
    have hid_apply : mfderiv 𝓘(ℝ, E) I (e.extend I).symm (e.extend I (γ t))
        (mfderiv I 𝓘(ℝ, E) (e.extend I) (γ t) (g (γ t))) = g (γ t) :=
      DFunLike.congr_fun hcomp_id (g (γ t))
    rw [h_sum_T] at hid_apply
    rw [← hid_apply]
    have hext_t := hext_eq t ht
    dsimp only [vE]
    revert hid_apply hcomp_id hsymm_md' h_sum_T h_sum_E h_Δ hγt_tgt
    generalize e.extend I (γ t) = z₀ at hext_t
    subst hext_t
    intros
    rfl
  refine ContinuousLinearMap.ext fun s ↦ ?_
  let s₀ : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t s
  have hcast : (tangentSpaceCast I ((e.extend I).symm (L.symm (γ₀ t) + p₀)) (γ t))
      (mfderiv 𝓘(ℝ, E) I (e.extend I).symm (L.symm (γ₀ t) + p₀) (s₀ • vE)) =
      s₀ • (tangentSpaceCast I ((e.extend I).symm (L.symm (γ₀ t) + p₀)) (γ t))
        (mfderiv 𝓘(ℝ, E) I (e.extend I).symm (L.symm (γ₀ t) + p₀) vE) := by
    rw [map_smul, map_smul]
  change (tangentSpaceCast I ((e.extend I).symm (L.symm (γ₀ t) + p₀)) (γ t))
    (mfderiv 𝓘(ℝ, E) I (e.extend I).symm (L.symm (γ₀ t) + p₀) (s₀ • vE)) = s₀ • g (γ t)
  rw [hcast]
  congr 1
  rw [← hvec]
  rfl

/-- **Flowbox perturbation lift on manifolds**: in a straightening flowbox chart `Φ` around a
regular point of `f`, for any `ε > 0` there exists `η > 0` such that any displacement `v - u` of
norm `≤ η * ρ` inside a sub-ball `ball c ρ ⊆ ball 0 r` (`0 < ρ ≤ 1`) can be realized by a smooth
perturbation `g` that is `ε`-close to `f` in $C^1$ on chart `e`, agrees with `f` outside the
flowbox `Φ.symm '' (Ioo 0 a ×ˢ ball c ρ)`, carries `Φ.symm (0, u)` to `Φ.symm (a, v)` at time `a`,
and preserves completeness. -/
theorem exists_flowbox_perturbation_lift
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I ∞ M)
    (L : E ≃L[ℝ] ℝ × E') (p₀ : E) {a r : ℝ} (ha : 0 < a)
    (hΦ : Icc 0 a ×ˢ closedBall (0 : E') r ⊆ (flowboxChart I e L p₀).target)
    (hstraight : ∀ y ∈ e.source, L (mfderiv I 𝓘(ℝ, E) (e.extend I) y (f y)) = (1, 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (c : E') {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      ball c ρ ⊆ ball (0 : E') r →
      ∀ {u v : E'}, u ∈ closedBall c (ρ / 2) → v ∈ closedBall c (ρ / 2) →
        ‖v - u‖ ≤ η * ρ →
        ∃ g : (x : M) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) ∧
          (∀ y ∉ (flowboxChart I e L p₀).symm '' (Ioo 0 a ×ˢ ball c ρ), g y = f y) ∧
          IsC1CloseOnChart I e e.source ε f g ∧
          maximalIntegralCurve g ((flowboxChart I e L p₀).symm (0, u)) a =
            (flowboxChart I e L p₀).symm (a, v) ∧
          Icc 0 a ⊆ maximalIntegralCurveInterval g ((flowboxChart I e L p₀).symm (0, u)) ∧
          (TauCeti.IsCompleteVectorField f → TauCeti.IsCompleteVectorField g) := by
  obtain ⟨C_bump, hCb, hnorm⟩ := exists_norm_perturbedField_le (E' := E') ha
  let C_scale : ℝ := (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) * C_bump *
    (‖(L : E →L[ℝ] ℝ × E')‖ + 1) * 2
  have hCs : 0 < C_scale := by positivity
  refine ⟨ε / C_scale, div_pos hε hCs, fun c {ρ} hρ hρ1 hball {u v} hu hv hvu ↦ ?_⟩
  let Φ := flowboxChart I e L p₀
  let w : E' := v - u
  let wCoord : E → E := fun z ↦ L.symm (perturbedField a c ρ w (L (z - p₀)) - (1, 0))
  let Δ := openChartField I e wCoord
  let g : (x : M) → TangentSpace I x := f + Δ
  have hsub_tgt : Icc 0 a ×ˢ closedBall c ρ ⊆ Φ.target :=
    flowbox_closedBall_subset_target hΦ hρ hball
  let K_E : Set E := (fun q ↦ L.symm q + p₀) '' (Icc 0 a ×ˢ closedBall c ρ)
  have hK_E_comp : IsCompact K_E :=
    (isCompact_Icc.prod (isCompact_closedBall c ρ)).image
      (L.symm.continuous.add continuous_const)
  have hK_E_sub : K_E ⊆ (e.extend I).target := by
    rintro _ ⟨q, hq, rfl⟩
    have hy : Φ.symm q ∈ e.source := by
      rw [← flowboxChart_source I e L p₀]; exact Φ.map_target (hsub_tgt hq)
    have hq_eq : e.extend I (Φ.symm q) = L.symm q + p₀ := by
      have hΦq : flowboxChart I e L p₀ (Φ.symm q) = q := Φ.right_inv (hsub_tgt hq)
      rw [flowboxChart_apply] at hΦq
      exact eq_add_of_sub_eq (by simpa using congrArg L.symm hΦq)
    change L.symm q + p₀ ∈ (e.extend I).target
    rw [← hq_eq]
    exact (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hy)
  have hwCoord_c : ContDiff ℝ (⊤ : ℕ∞) wCoord :=
    L.symm.contDiff.comp (((contDiff_perturbedField a c ρ w).comp
      (L.contDiff.comp (contDiff_id.sub contDiff_const))).sub contDiff_const)
  have hwCoord_zero : ∀ z ∉ K_E, wCoord z = 0 := fun z hz ↦ by
    have hnot : L (z - p₀) ∉ Ioo 0 a ×ˢ ball c ρ := fun hmem ↦
      hz ⟨L (z - p₀), ⟨Ioo_subset_Icc_self hmem.1, ball_subset_closedBall hmem.2⟩, by simp⟩
    have hp := perturbedField_eq_of_notMem ha hρ w (not_and_or.1 hnot)
    dsimp only [wCoord]
    rw [hp]
    simp
  have hΔ_md : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, Δ y⟩ : TangentBundle I M)) := by
    have h := contMDiff_openChartField (I := I) (m := ⊤) (n := ∞) le_top (by simp) he
      hwCoord_c.contDiffOn hK_E_comp hK_E_sub hwCoord_zero
    exact h.of_le (by simp)
  have hg_md : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) :=
    fun y ↦ (hf y).add_section (hΔ_md y)
  have hsupp : ∀ y ∉ Φ.symm '' (Ioo 0 a ×ˢ ball c ρ), g y = f y := fun y hy ↦ by
    have hΔ0 : Δ y = 0 := by
      by_cases hys : y ∈ e.source
      · have hnot : Φ y ∉ Ioo 0 a ×ˢ ball c ρ := fun hmem ↦ by
          have hyΦ : y ∈ Φ.source := by simpa [Φ] using hys
          exact hy ⟨Φ y, hmem, Φ.left_inv hyΦ⟩
        dsimp only [Δ]
        rw [openChartField_of_mem hys]
        have hw0 : wCoord (e.extend I y) = 0 := by
          have hp := perturbedField_eq_of_notMem ha hρ w (not_and_or.1 hnot)
          dsimp only [wCoord]
          rw [← flowboxChart_apply I e L p₀ y]
          change L.symm (perturbedField a c ρ w (Φ y) - (1, 0)) = 0
          rw [hp]
          simp
        change (mfderiv I 𝓘(ℝ, E) (e.extend I) y).inverse
          (wCoord (e.extend I y) : TangentSpace 𝓘(ℝ, E) (e.extend I y)) = 0
        rw [hw0]; exact map_zero _
      · exact openChartField_of_notMem hys
    simp [g, hΔ0]
  have h1infty : (1 : ℕ∞ω) ≤ ∞ := by simp
  have he1 : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le h1infty he
  have hclose : IsC1CloseOnChart I e e.source ε f g := by
    rw [isC1CloseOnChart_def]
    refine ⟨hε.le, fun z hz ↦ ?_⟩
    obtain ⟨y, hys, rfl⟩ := hz
    have hzt : e.extend I y ∈ (e.extend I).target :=
      (e.extend I).map_source ((e.extend_source (I := I)).symm ▸ hys)
    have hdiff_eq : ∀ u ∈ (e.extend I).target,
        chartVecField e g u - chartVecField e f u = wCoord u := fun u hu ↦ by
      dsimp only [g]
      rw [chartVecField_add, add_sub_cancel_left,
        chartVecField_openChartField (I := I) he1 wCoord hu]
    have hev : (fun u ↦ chartVecField e g u - chartVecField e f u) =ᶠ[𝓝 (e.extend I y)] wCoord := by
      have hopen : IsOpen (e.extend I).target := by
        rw [e.extend_target, I.range_eq_univ, inter_univ]
        exact e.open_target.preimage I.continuous_symm
      filter_upwards [hopen.mem_nhds hzt] with u hu
      exact hdiff_eq u hu
    have hw_le_η : ‖w‖ ≤ ε / C_scale :=
      hvu.trans (mul_le_of_le_one_right (div_nonneg hε.le hCs.le) hρ1)
    have hw_div_le_η : ‖w‖ / ρ ≤ ε / C_scale := (div_le_iff₀ hρ).2 hvu
    obtain ⟨hb0, hb1⟩ := hnorm c hρ w (L (e.extend I y - p₀)).1 (L (e.extend I y - p₀)).2
    refine ⟨?_, ?_⟩
    · rw [hdiff_eq _ hzt]
      have h1_le : 1 ≤ (‖(L : E →L[ℝ] ℝ × E')‖ + 1) * 2 := by
        linarith [norm_nonneg (L : E →L[ℝ] ℝ × E')]
      calc ‖wCoord (e.extend I y)‖
          ≤ ‖(L.symm : ℝ × E' →L[ℝ] E)‖ *
              ‖perturbedField a c ρ w (L (e.extend I y - p₀)) - (1, 0)‖ :=
            L.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) * (C_bump * ‖w‖) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hb0 (norm_nonneg _) (by positivity)
        _ ≤ (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) * (C_bump * (ε / C_scale)) := by gcongr
        _ = (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) * C_bump * 1 * (ε / C_scale) := by ring
        _ ≤ (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) * C_bump *
              ((‖(L : E →L[ℝ] ℝ × E')‖ + 1) * 2) * (ε / C_scale) := by gcongr
        _ = C_scale * (ε / C_scale) := by dsimp only [C_scale]; ring
        _ = ε := mul_div_cancel₀ ε hCs.ne'
    · rw [hev.fderiv_eq]
      let φ : E → ℝ × E' := fun z ↦ L (z - p₀)
      let ψ : ℝ × E' → ℝ × E' := fun q ↦ perturbedField a c ρ w q - (1, 0)
      have hφ_fd : HasFDerivAt φ (L : E →L[ℝ] ℝ × E') (e.extend I y) :=
        L.hasFDerivAt.comp (e.extend I y) ((hasFDerivAt_id _).sub_const p₀)
      have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (φ (e.extend I y))) (φ (e.extend I y)) :=
        (((contDiff_perturbedField (n := 1) a c ρ w).sub contDiff_const).differentiable
          one_ne_zero _).hasFDerivAt
      have hcomp_fd := L.symm.hasFDerivAt.comp (e.extend I y) (hψ_fd.comp (e.extend I y) hφ_fd)
      change HasFDerivAt wCoord _ _ at hcomp_fd
      rw [hcomp_fd.fderiv]
      calc ‖(L.symm : ℝ × E' →L[ℝ] E).comp
              ((fderiv ℝ ψ (φ (e.extend I y))).comp (L : E →L[ℝ] ℝ × E'))‖
          ≤ ‖(L.symm : ℝ × E' →L[ℝ] E)‖ *
              (‖fderiv ℝ ψ (φ (e.extend I y))‖ * ‖(L : E →L[ℝ] ℝ × E')‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) *
              ((C_bump * (‖w‖ + ‖w‖ / ρ)) * (‖(L : E →L[ℝ] ℝ × E')‖ + 1)) := by
            gcongr
            · exact le_add_of_nonneg_right zero_le_one
            · exact le_add_of_nonneg_right zero_le_one
        _ ≤ C_scale * (ε / C_scale) := by
            have hsum : ‖w‖ + ‖w‖ / ρ ≤ 2 * (ε / C_scale) := by linarith
            have h1 : (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) *
                  ((C_bump * (‖w‖ + ‖w‖ / ρ)) * (‖(L : E →L[ℝ] ℝ × E')‖ + 1)) ≤
                (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) *
                  ((C_bump * (2 * (ε / C_scale))) * (‖(L : E →L[ℝ] ℝ × E')‖ + 1)) := by
              gcongr
            linarith [show (‖(L.symm : ℝ × E' →L[ℝ] E)‖ + 1) *
                  ((C_bump * (2 * (ε / C_scale))) * (‖(L : E →L[ℝ] ℝ × E')‖ + 1)) =
                C_scale * (ε / C_scale) by dsimp only [C_scale]; ring]
        _ = ε := mul_div_cancel₀ ε hCs.ne'
  obtain ⟨hγ0, hγa, hγ_int⟩ := isMIntegralCurveOn_Icc_perturbed_flowbox he L p₀ ha hΦ hstraight
    hρ hball hu hv (R := 0) (fun _ _ ↦ rfl)
  have h1m : IsManifold I 1 M := IsManifold.of_le (I := I) (m := 1) (n := ∞) (by simp)
  have hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) :=
    hf.of_le (by simp)
  have hg1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) :=
    hg_md.of_le (by simp)
  have hg_eq : (fun y ↦ f y + openChartField I e wCoord y + (0 : (x : M) → TangentSpace I x) y) =
      g := by
    ext y; simp [g, Δ]
  have hcurve_eq := isMIntegralCurveOn_Icc_eqOn_maximalIntegralCurve hg1 ha.le (hg_eq ▸ hγ_int)
  refine ⟨g, hg_md, hsupp, hclose, ?_, ?_, fun hfc ↦ ?_⟩
  · rw [← hγ0, hcurve_eq.2 ⟨ha.le, le_rfl⟩, hγa]
  · simpa [hγ0] using hcurve_eq.1
  · have hK₀_comp : IsCompact (Φ.symm '' (Icc 0 a ×ˢ closedBall c ρ)) := by
      have hcont : ContinuousOn Φ.symm Φ.target := Φ.continuousOn_symm
      exact (isCompact_Icc.prod (isCompact_closedBall c ρ)).image_of_continuousOn
        (hcont.mono hsub_tgt)
    exact isCompleteVectorField_of_eqOn_of_isCompact hf1 hg1 hfc hK₀_comp fun y hy ↦
      hsupp y fun hy' ↦ hy <| by
        obtain ⟨q, hq, rfl⟩ := hy'
        exact ⟨q, ⟨Ioo_subset_Icc_self hq.1, ball_subset_closedBall hq.2⟩, rfl⟩

/-- **Disjoint multi-box superposition**: given finitely many straightening charts `e k` and
any finite `C²` chart family `(Ψ i, K_Ψ i)`, for any `ε > 0` there exists `η > 0` such that
simultaneously lifting in pairwise disjoint flowboxes `U k` yields a single smooth vector field `g`
that is `ε`-close to `f` in `IsC1Close I Ψ K_Ψ ε f g`, agrees with `f` outside `⋃ k, U k`,
performs all lifts simultaneously, and preserves completeness. -/
theorem exists_disjoint_multi_flowbox_perturbation_lift
    {κ : Type*} [Finite κ]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (E' : κ → Submodule ℝ E) (e : κ → OpenPartialHomeomorph M H)
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas I ∞ M)
    (L : ∀ k, E ≃L[ℝ] ℝ × E' k) (p₀ : κ → E) (a r : κ → ℝ)
    (ha : ∀ k, 0 < a k)
    (hΦ : ∀ k, Icc 0 (a k) ×ˢ closedBall (0 : E' k) (r k) ⊆
      (flowboxChart I (e k) (L k) (p₀ k)).target)
    (hstraight : ∀ k, ∀ y ∈ (e k).source,
      L k (mfderiv I 𝓘(ℝ, E) ((e k).extend I) y (f y)) = (1, 0))
    {ι : Type*} [Finite ι]
    (Ψ : ι → OpenPartialHomeomorph M H) (hΨ : ∀ i, Ψ i ∈ IsManifold.maximalAtlas I 2 M)
    (K_Ψ : ι → Set M) (hK_comp : ∀ i, IsCompact (K_Ψ i)) (hK_sub : ∀ i, K_Ψ i ⊆ (Ψ i).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (c : ∀ k, E' k) (ρ : κ → ℝ) (u v : ∀ k, E' k),
      (∀ k, 0 < ρ k) → (∀ k, ρ k ≤ 1) →
      (∀ k, ball (c k) (ρ k) ⊆ ball (0 : E' k) (r k)) →
      (∀ k, u k ∈ closedBall (c k) (ρ k / 2)) →
      (∀ k, v k ∈ closedBall (c k) (ρ k / 2)) →
      (∀ k, ‖v k - u k‖ ≤ η * ρ k) →
      Pairwise (Disjoint on fun k ↦
        (flowboxChart I (e k) (L k) (p₀ k)).symm '' (Ioo 0 (a k) ×ˢ ball (c k) (ρ k))) →
      ∃ g : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) ∧
        (∀ y ∉ ⋃ k, (flowboxChart I (e k) (L k) (p₀ k)).symm ''
          (Ioo 0 (a k) ×ˢ ball (c k) (ρ k)), g y = f y) ∧
        IsC1Close I Ψ K_Ψ ε f g ∧
        (∀ k, maximalIntegralCurve g ((flowboxChart I (e k) (L k) (p₀ k)).symm (0, u k)) (a k) =
          (flowboxChart I (e k) (L k) (p₀ k)).symm (a k, v k) ∧
          Icc 0 (a k) ⊆
            maximalIntegralCurveInterval g ((flowboxChart I (e k) (L k) (p₀ k)).symm (0, u k))) ∧
        (TauCeti.IsCompleteVectorField f → TauCeti.IsCompleteVectorField g) := by
  classical
  cases nonempty_fintype κ
  cases nonempty_fintype ι
  have h1infty : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h2infty : (2 : ℕ∞ω) ≤ ∞ := by simp
  have he2 : ∀ k, e k ∈ IsManifold.maximalAtlas I 2 M := fun k ↦
    IsManifold.maximalAtlas_subset_of_le h2infty (he k)
  have he1 : ∀ k, e k ∈ IsManifold.maximalAtlas I 1 M := fun k ↦
    IsManifold.maximalAtlas_subset_of_le h1infty (he k)
  let K_max : κ → Set M := fun k ↦
    (flowboxChart I (e k) (L k) (p₀ k)).symm '' (Icc 0 (a k) ×ˢ closedBall (0 : E' k) (r k))
  have hK_max_comp : ∀ k, IsCompact (K_max k) := fun k ↦ by
    have hcont : ContinuousOn (flowboxChart I (e k) (L k) (p₀ k)).symm
        (flowboxChart I (e k) (L k) (p₀ k)).target :=
      (flowboxChart I (e k) (L k) (p₀ k)).continuousOn_symm
    exact (isCompact_Icc.prod (isCompact_closedBall 0 (r k))).image_of_continuousOn
      (hcont.mono (hΦ k))
  have hK_max_sub : ∀ k, K_max k ⊆ (e k).source := by
    rintro k _ ⟨q, hq, rfl⟩
    rw [← flowboxChart_source I (e k) (L k) (p₀ k)]
    exact (flowboxChart I (e k) (L k) (p₀ k)).map_target (hΦ k hq)
  have hC_chart : ∀ k, ∃ Ck > (0 : ℝ), ∀ (f₀ g₀ : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f₀ y⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g₀ y⟩ : TangentBundle I M)) →
      (∀ y ∉ K_max k, g₀ y = f₀ y) →
      ∀ {ε₁ : ℝ}, IsC1CloseOnChart I (e k) (K_max k) ε₁ f₀ g₀ →
        IsC1Close I Ψ K_Ψ (Ck * ε₁) f₀ g₀ := fun k ↦
    exists_c1Close_of_isC1CloseOnChart (he2 k) (hK_max_comp k) (hK_max_sub k) Ψ hΨ K_Ψ
      hK_comp hK_sub
  choose C_chart hCc_pos hCc using hC_chart
  have hC_bump : ∀ k, ∃ Cbk > (0 : ℝ), ∀ (c : E' k) {ρ : ℝ}, 0 < ρ →
      ∀ (w : E' k) (t : ℝ) (y : E' k),
        ‖perturbedField (a k) c ρ w (t, y) - (1, 0)‖ ≤ Cbk * ‖w‖ ∧
        ‖fderiv ℝ (fun z ↦ perturbedField (a k) c ρ w z - (1, 0)) (t, y)‖ ≤
          Cbk * (‖w‖ + ‖w‖ / ρ) := fun k ↦
    exists_norm_perturbedField_le (E' := E' k) (ha k)
  choose C_bump hCb_pos hCb using hC_bump
  let C_scale : κ → ℝ := fun k ↦
    (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) * C_bump k * (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1) * 2
  let C_tot : ℝ := ∑ k : κ, C_chart k * C_scale k + 1
  have hC_tot : 0 < C_tot :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCc_pos k).le
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCb_pos k).le) (by positivity))
          (by norm_num)))
      zero_lt_one
  refine ⟨ε / C_tot, div_pos hε hC_tot, fun c ρ u v hρ hρ1 hball hu hv hvu hdisj ↦ ?_⟩
  let Φ : ∀ k, OpenPartialHomeomorph M (ℝ × E' k) := fun k ↦ flowboxChart I (e k) (L k) (p₀ k)
  let U : κ → Set M := fun k ↦ (Φ k).symm '' (Ioo 0 (a k) ×ˢ ball (c k) (ρ k))
  let wCoord : κ → E → E := fun k z ↦
    (L k).symm (perturbedField (a k) (c k) (ρ k) (v k - u k) ((L k) (z - p₀ k)) - (1, 0))
  let Δ : κ → (x : M) → TangentSpace I x := fun k ↦ openChartField I (e k) (wCoord k)
  let g : (x : M) → TangentSpace I x := f + ∑ k, Δ k
  have hsub_tgt : ∀ k, Icc 0 (a k) ×ˢ closedBall (c k) (ρ k) ⊆ (Φ k).target := fun k ↦
    flowbox_closedBall_subset_target (hΦ k) (hρ k) (hball k)
  let K_E : κ → Set E := fun k ↦
    (fun q ↦ (L k).symm q + p₀ k) '' (Icc 0 (a k) ×ˢ closedBall (c k) (ρ k))
  have hK_E_comp : ∀ k, IsCompact (K_E k) := fun k ↦
    (isCompact_Icc.prod (isCompact_closedBall (c k) (ρ k))).image
      ((L k).symm.continuous.add continuous_const)
  have hK_E_sub : ∀ k, K_E k ⊆ ((e k).extend I).target := by
    rintro k _ ⟨q, hq, rfl⟩
    have hy : (Φ k).symm q ∈ (e k).source := by
      rw [← flowboxChart_source I (e k) (L k) (p₀ k)]; exact (Φ k).map_target (hsub_tgt k hq)
    have hq_eq : (e k).extend I ((Φ k).symm q) = (L k).symm q + p₀ k := by
      have hΦq : flowboxChart I (e k) (L k) (p₀ k) ((Φ k).symm q) = q :=
        (Φ k).right_inv (hsub_tgt k hq)
      rw [flowboxChart_apply] at hΦq
      exact eq_add_of_sub_eq (by simpa using congrArg (L k).symm hΦq)
    change (L k).symm q + p₀ k ∈ ((e k).extend I).target
    rw [← hq_eq]
    exact ((e k).extend I).map_source (((e k).extend_source (I := I)).symm ▸ hy)
  have hwCoord_c : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (wCoord k) := fun k ↦
    (L k).symm.contDiff.comp (((contDiff_perturbedField (a k) (c k) (ρ k) (v k - u k)).comp
      ((L k).contDiff.comp (contDiff_id.sub contDiff_const))).sub contDiff_const)
  have hwCoord_zero : ∀ k, ∀ z ∉ K_E k, wCoord k z = 0 := fun k z hz ↦ by
    have hnot : L k (z - p₀ k) ∉ Ioo 0 (a k) ×ˢ ball (c k) (ρ k) := fun hmem ↦
      hz ⟨L k (z - p₀ k), ⟨Ioo_subset_Icc_self hmem.1, ball_subset_closedBall hmem.2⟩, by simp⟩
    have hp := perturbedField_eq_of_notMem (ha k) (hρ k) (v k - u k) (not_and_or.1 hnot)
    dsimp only [wCoord]
    rw [hp]
    simp
  have hΔ_md : ∀ k, ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, Δ k y⟩ : TangentBundle I M)) :=
    fun k ↦ by
      have h := contMDiff_openChartField (I := I) (m := ⊤) (n := ∞) le_top (by simp) (he k)
        (hwCoord_c k).contDiffOn (hK_E_comp k) (hK_E_sub k) (hwCoord_zero k)
      exact h.of_le (by simp)
  have hsum_md : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, (∑ k, Δ k) y⟩ : TangentBundle I M)) := by
    have h := ContMDiff.sum_section (s := Finset.univ) fun k _ ↦ hΔ_md k
    simpa [Finset.sum_apply] using h
  have hg_md : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) :=
    fun y ↦ (hf y).add_section (hsum_md y)
  have hΔ_supp : ∀ k, ∀ y ∉ U k, Δ k y = 0 := fun k y hy ↦ by
    by_cases hys : y ∈ (e k).source
    · have hnot : Φ k y ∉ Ioo 0 (a k) ×ˢ ball (c k) (ρ k) := fun hmem ↦ by
        have hyΦ : y ∈ (Φ k).source := by simpa [Φ] using hys
        exact hy ⟨Φ k y, hmem, (Φ k).left_inv hyΦ⟩
      dsimp only [Δ]
      rw [openChartField_of_mem hys]
      have hw0 : wCoord k ((e k).extend I y) = 0 := by
        have hp := perturbedField_eq_of_notMem (ha k) (hρ k) (v k - u k) (not_and_or.1 hnot)
        dsimp only [wCoord]
        rw [← flowboxChart_apply I (e k) (L k) (p₀ k) y]
        change (L k).symm (perturbedField (a k) (c k) (ρ k) (v k - u k)
          (Φ k y) - (1, 0)) = 0
        rw [hp]
        simp
      change (mfderiv I 𝓘(ℝ, E) ((e k).extend I) y).inverse
        (wCoord k ((e k).extend I y) : TangentSpace 𝓘(ℝ, E) ((e k).extend I y)) = 0
      rw [hw0]; exact map_zero _
    · exact openChartField_of_notMem hys
  have hsupp : ∀ y ∉ ⋃ k, U k, g y = f y := fun y hy ↦ by
    have h0 : ∑ k, Δ k y = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hΔ_supp k y fun h ↦ hy (mem_iUnion.2 ⟨k, h⟩)
    simp [g, Finset.sum_apply, h0]
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ by
    have hsub_eq : U k = (Φ k).source ∩ (Φ k) ⁻¹' (Ioo 0 (a k) ×ˢ ball (c k) (ρ k)) := by
      ext y; constructor
      · rintro ⟨q, hq, rfl⟩
        have hq_tgt : q ∈ (Φ k).target :=
          hsub_tgt k ⟨Ioo_subset_Icc_self hq.1, ball_subset_closedBall hq.2⟩
        refine ⟨(Φ k).map_target hq_tgt, ?_⟩
        rwa [mem_preimage, (Φ k).right_inv hq_tgt]
      · rintro ⟨hys, hy_pre⟩
        exact ⟨Φ k y, hy_pre, (Φ k).left_inv hys⟩
    rw [hsub_eq]
    exact (Φ k).continuousOn_toFun.isOpen_inter_preimage (Φ k).open_source
      (isOpen_Ioo.prod isOpen_ball)
  have h1m : IsManifold I 1 M := IsManifold.of_le (I := I) (m := 1) (n := ∞) (by simp)
  have h2m : IsManifold I 2 M := IsManifold.of_le (I := I) (m := 2) (n := ∞) (by simp)
  have hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) :=
    hf.of_le (by simp)
  have hg1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)) :=
    hg_md.of_le (by simp)
  have hC_scale_nonneg : ∀ j, 0 ≤ C_scale j := fun j ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCb_pos j).le) (by positivity))
      (by norm_num)
  have hΔ_close : ∀ k, IsC1Close I Ψ K_Ψ ε f (f + Δ k) := fun k ↦ by
    have hclose_k : IsC1CloseOnChart I (e k) (K_max k) (C_scale k * (ε / C_tot))
        f (f + Δ k) := by
      rw [isC1CloseOnChart_def]
      refine ⟨mul_nonneg (hC_scale_nonneg k) (div_nonneg hε.le hC_tot.le), fun z hz ↦ ?_⟩
      obtain ⟨y, hyK, rfl⟩ := hz
      have hys := hK_max_sub k hyK
      have hzt : (e k).extend I y ∈ ((e k).extend I).target :=
        ((e k).extend I).map_source (((e k).extend_source (I := I)).symm ▸ hys)
      have hdiff_eq : ∀ z' ∈ ((e k).extend I).target,
          chartVecField (e k) (f + Δ k) z' - chartVecField (e k) f z' = wCoord k z' :=
        fun z' hz' ↦ by
          rw [chartVecField_add, add_sub_cancel_left,
            chartVecField_openChartField (I := I) (he1 k) (wCoord k) hz']
      have hev : (fun z' ↦ chartVecField (e k) (f + Δ k) z' - chartVecField (e k) f z') =ᶠ[
          𝓝 ((e k).extend I y)] wCoord k := by
        have hopen : IsOpen ((e k).extend I).target := by
          rw [(e k).extend_target, I.range_eq_univ, inter_univ]
          exact (e k).open_target.preimage I.continuous_symm
        filter_upwards [hopen.mem_nhds hzt] with z' hz'
        exact hdiff_eq z' hz'
      have hw_le : ‖v k - u k‖ ≤ ε / C_tot :=
        (hvu k).trans (mul_le_of_le_one_right (div_nonneg hε.le hC_tot.le) (hρ1 k))
      have hw_div : ‖v k - u k‖ / ρ k ≤ ε / C_tot := (div_le_iff₀ (hρ k)).2 (hvu k)
      obtain ⟨hb0, hb1⟩ := hCb k (c k) (hρ k) (v k - u k)
        ((L k) ((e k).extend I y - p₀ k)).1 ((L k) ((e k).extend I y - p₀ k)).2
      refine ⟨?_, ?_⟩
      · rw [hdiff_eq _ hzt]
        have h1_le : 1 ≤ (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1) * 2 := by
          linarith [norm_nonneg (L k : E →L[ℝ] ℝ × E' k)]
        have hpos_cb : 0 ≤ C_bump k := (hCb_pos k).le
        calc ‖wCoord k ((e k).extend I y)‖
            ≤ ‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ *
                ‖perturbedField (a k) (c k) (ρ k) (v k - u k)
                  ((L k) ((e k).extend I y - p₀ k)) - (1, 0)‖ :=
              (L k).symm.toContinuousLinearMap.le_opNorm _
          _ ≤ (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) * (C_bump k * ‖v k - u k‖) :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one) hb0 (norm_nonneg _) (by positivity)
          _ ≤ (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) * (C_bump k * (ε / C_tot)) := by gcongr
          _ = (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) * C_bump k * 1 * (ε / C_tot) := by ring
          _ ≤ (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) * C_bump k *
                ((‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1) * 2) * (ε / C_tot) := by gcongr
          _ = C_scale k * (ε / C_tot) := by dsimp only [C_scale]; ring
      · rw [hev.fderiv_eq]
        let φ : E → ℝ × E' k := fun z' ↦ (L k) (z' - p₀ k)
        let ψ : ℝ × E' k → ℝ × E' k :=
          fun q ↦ perturbedField (a k) (c k) (ρ k) (v k - u k) q - (1, 0)
        have hφ_fd : HasFDerivAt φ (L k : E →L[ℝ] ℝ × E' k) ((e k).extend I y) :=
          (L k).hasFDerivAt.comp ((e k).extend I y) ((hasFDerivAt_id _).sub_const _)
        have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (φ ((e k).extend I y))) (φ ((e k).extend I y)) :=
          (((contDiff_perturbedField (n := 1) (a k) (c k) (ρ k) (v k - u k)).sub
            contDiff_const).differentiable one_ne_zero _).hasFDerivAt
        have hcomp_fd := (L k).symm.hasFDerivAt.comp ((e k).extend I y)
          (hψ_fd.comp ((e k).extend I y) hφ_fd)
        change HasFDerivAt (wCoord k) _ _ at hcomp_fd
        rw [hcomp_fd.fderiv]
        have hpos_cb : 0 ≤ C_bump k := (hCb_pos k).le
        calc ‖((L k).symm : ℝ × E' k →L[ℝ] E).comp
                ((fderiv ℝ ψ (φ ((e k).extend I y))).comp (L k : E →L[ℝ] ℝ × E' k))‖
            ≤ ‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ *
                (‖fderiv ℝ ψ (φ ((e k).extend I y))‖ * ‖(L k : E →L[ℝ] ℝ × E' k)‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _))
          _ ≤ (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) *
                ((C_bump k * (‖v k - u k‖ + ‖v k - u k‖ / ρ k)) *
                  (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1)) := by
              refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
              exact mul_le_mul hb1 (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
                (mul_nonneg hpos_cb (add_nonneg (norm_nonneg _)
                  (div_nonneg (norm_nonneg _) (hρ k).le)))
          _ ≤ C_scale k * (ε / C_tot) := by
              have hsum : ‖v k - u k‖ + ‖v k - u k‖ / ρ k ≤ 2 * (ε / C_tot) := by linarith
              have h1 : (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) *
                    ((C_bump k * (‖v k - u k‖ + ‖v k - u k‖ / ρ k)) *
                      (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1)) ≤
                  (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) *
                    ((C_bump k * (2 * (ε / C_tot))) * (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1)) := by
                gcongr
              have hring : (‖((L k).symm : ℝ × E' k →L[ℝ] E)‖ + 1) *
                    ((C_bump k * (2 * (ε / C_tot))) * (‖(L k : E →L[ℝ] ℝ × E' k)‖ + 1)) =
                  C_scale k * (ε / C_tot) := by dsimp only [C_scale]; ring
              linarith
    have hfk := (hCc k f (f + Δ k) hf1 (hf1.add_section ((hΔ_md k).of_le (by simp)))
      (fun y hy ↦ by
        have hyU : y ∉ U k := fun hmem ↦ hy <| by
          obtain ⟨q, hq, rfl⟩ := hmem
          exact ⟨q, ⟨Ioo_subset_Icc_self hq.1, ball_subset_closedBall ((hball k) hq.2)⟩, rfl⟩
        simp [hΔ_supp k y hyU]) hclose_k)
    refine hfk.mono ?_
    have hle : C_chart k * (C_scale k * (ε / C_tot)) ≤ ε := by
      have hterm : C_chart k * C_scale k ≤ C_tot :=
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hCc_pos j).le (hC_scale_nonneg j))
          (Finset.mem_univ k)).trans (le_add_of_nonneg_right zero_le_one)
      calc C_chart k * (C_scale k * (ε / C_tot))
          = (C_chart k * C_scale k) * (ε / C_tot) := by ring
        _ ≤ C_tot * (ε / C_tot) := mul_le_mul_of_nonneg_right hterm (div_nonneg hε.le hC_tot.le)
        _ = ε := mul_div_cancel₀ ε hC_tot.ne'
    exact hle
  have hclose : IsC1Close I Ψ K_Ψ ε f g := by
    rw [isC1Close_def]
    refine ⟨hε.le, fun i ↦ ?_⟩
    rw [isC1CloseOnChart_def]
    refine ⟨hε.le, fun z hz ↦ ?_⟩
    obtain ⟨y, hyK, rfl⟩ := hz
    have hyΨ : y ∈ (Ψ i).source := hK_sub i hyK
    have hΨ1 := IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 2) (hΨ i)
    have hzt : (Ψ i).extend I y ∈ ((Ψ i).extend I).target :=
      ((Ψ i).extend I).map_source (((Ψ i).extend_source (I := I)).symm ▸ hyΨ)
    have hopenΨ : IsOpen ((Ψ i).extend I).target := by
      rw [(Ψ i).extend_target, I.range_eq_univ, inter_univ]
      exact (Ψ i).open_target.preimage I.continuous_symm
    have hev_sum : (fun z' ↦ chartVecField (Ψ i) g z' - chartVecField (Ψ i) f z') =ᶠ[
        𝓝 ((Ψ i).extend I y)] fun z' ↦ ∑ k, chartVecField (Ψ i) (Δ k) z' := by
      filter_upwards [hopenΨ.mem_nhds hzt] with z' _
      dsimp only [g]
      rw [chartVecField_add, add_sub_cancel_left, chartVecField_sum]
    by_cases hyU : ∃ k, y ∈ U k
    · obtain ⟨k, hyUk⟩ := hyU
      have hpre_open : ((Ψ i).extend I).target ∩ ((Ψ i).extend I).symm ⁻¹' U k ∈
          𝓝 ((Ψ i).extend I y) := by
        have hcont : ContinuousOn ((Ψ i).extend I).symm ((Ψ i).extend I).target := by
          rw [extend_target_eq_image' I (Ψ i)]
          exact (contMDiffOn_extend_symm hΨ1).continuousOn
        refine (hcont.isOpen_inter_preimage hopenΨ (hU_open k)).mem_nhds ⟨hzt, ?_⟩
        rw [mem_preimage, ((Ψ i).extend I).left_inv (((Ψ i).extend_source (I := I)).symm ▸ hyΨ)]
        exact hyUk
      have hev_k : (fun z' ↦ chartVecField (Ψ i) g z' - chartVecField (Ψ i) f z') =ᶠ[
          𝓝 ((Ψ i).extend I y)]
            fun z' ↦ chartVecField (Ψ i) (f + Δ k) z' - chartVecField (Ψ i) f z' := by
        filter_upwards [hev_sum, hpre_open] with z' hz'_sum hz'_pre
        have hz'_tgt : z' ∈ ((Ψ i).extend I).target := hz'_pre.1
        have hz'_Uk : ((Ψ i).extend I).symm z' ∈ U k := hz'_pre.2
        have hsum_k : ∑ j, chartVecField (Ψ i) (Δ j) z' = chartVecField (Ψ i) (Δ k) z' := by
          refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
          have hd_kj : Disjoint (U k) (U j) := hdisj hjk.symm
          have hnotUj : ((Ψ i).extend I).symm z' ∉ U j :=
            Disjoint.notMem_of_mem_left hd_kj hz'_Uk
          rw [chartVecField_eq_mfderiv (I := I) hΨ1 _ hz'_tgt, hΔ_supp j _ hnotUj, map_zero]
          rfl
        rw [hz'_sum, hsum_k, chartVecField_add, add_sub_cancel_left]
      have hclose_ki := ((isC1Close_def _ _ _ _ _).1 (hΔ_close k)).2 i
      obtain ⟨h0, h1⟩ := ((isC1CloseOnChart_def _ _ _ _ _).1 hclose_ki).2 _ ⟨y, hyK, rfl⟩
      exact ⟨hev_k.eq_of_nhds ▸ h0, by rwa [hev_k.fderiv_eq]⟩
    · push Not at hyU
      have hzero_each : ∀ k, chartVecField (Ψ i) (Δ k) ((Ψ i).extend I y) = 0 ∧
          fderiv ℝ (chartVecField (Ψ i) (Δ k)) ((Ψ i).extend I y) = 0 := fun k ↦ by
        refine chartVecField_openChartField_eq_zero_of_notMem (he2 k) (hΨ i)
          ((hwCoord_c k).contDiffOn.of_le (by norm_cast)) (hK_E_comp k) (hK_E_sub k)
          (hwCoord_zero k) hyΨ fun hye ↦ ?_
        have hnot_ball : (L k) ((e k).extend I y - p₀ k) ∉ Ioo 0 (a k) ×ˢ ball (c k) (ρ k) := by
          intro hmem
          apply hyU k
          have hyΦ : y ∈ (Φ k).source := by simpa [Φ] using hye
          refine ⟨Φ k y, ?_, (Φ k).left_inv hyΦ⟩
          simpa [Φ] using hmem
        let φ : E → ℝ × E' k := fun z' ↦ (L k) (z' - p₀ k)
        let ψ : ℝ × E' k → ℝ × E' k :=
          fun q ↦ perturbedField (a k) (c k) (ρ k) (v k - u k) q - (1, 0)
        have hφ_fd : HasFDerivAt φ (L k : E →L[ℝ] ℝ × E' k) ((e k).extend I y) :=
          (L k).hasFDerivAt.comp ((e k).extend I y) ((hasFDerivAt_id _).sub_const _)
        have hψ_fd : HasFDerivAt ψ (fderiv ℝ ψ (φ ((e k).extend I y))) (φ ((e k).extend I y)) :=
          (((contDiff_perturbedField (n := 1) (a k) (c k) (ρ k) (v k - u k)).sub
            contDiff_const).differentiable one_ne_zero _).hasFDerivAt
        have hcomp_fd := (L k).symm.hasFDerivAt.comp ((e k).extend I y)
          (hψ_fd.comp ((e k).extend I y) hφ_fd)
        change HasFDerivAt (wCoord k) _ _ at hcomp_fd
        have hfd_ψ0 : fderiv ℝ ψ (φ ((e k).extend I y)) = 0 :=
          fderiv_perturbedField_sub_eq_zero_of_notMem (ha k) (hρ k) _ (not_and_or.1 hnot_ball)
        refine ⟨?_, ?_⟩
        · have hp := perturbedField_eq_of_notMem (ha k) (hρ k) (v k - u k) (not_and_or.1 hnot_ball)
          dsimp only [wCoord]
          rw [hp]
          simp
        · rw [hcomp_fd.fderiv, hfd_ψ0, ContinuousLinearMap.zero_comp,
            ContinuousLinearMap.comp_zero]
      have h0 : chartVecField (Ψ i) g ((Ψ i).extend I y) -
          chartVecField (Ψ i) f ((Ψ i).extend I y) = 0 := by
        rw [hev_sum.eq_of_nhds, Finset.sum_eq_zero fun k _ ↦ (hzero_each k).1]
      have h1 : fderiv ℝ (fun z' ↦ chartVecField (Ψ i) g z' - chartVecField (Ψ i) f z')
          ((Ψ i).extend I y) = 0 := by
        rw [hev_sum.fderiv_eq]
        have hdiff_k : ∀ k ∈ (Finset.univ : Finset κ),
            DifferentiableAt ℝ (chartVecField (Ψ i) (Δ k)) ((Ψ i).extend I y) := fun k _ ↦ by
          have hcf := contDiffOn_chartVecField (I := I) le_rfl
            (by norm_cast : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ 2) (hΨ i) ((hΔ_md k).of_le (by simp))
          exact ((hcf _ hzt).differentiableWithinAt one_ne_zero).differentiableAt
            (hopenΨ.mem_nhds hzt)
        rw [fderiv_fun_sum hdiff_k, Finset.sum_eq_zero fun k _ ↦ (hzero_each k).2]
      rw [h0, h1, norm_zero, norm_zero]
      exact ⟨hε.le, hε.le⟩
  refine ⟨g, hg_md, hsupp, hclose, fun k ↦ ?_, fun hfc ↦ ?_⟩
  · have hR_zero : ∀ y ∈ (Φ k).symm '' closure (Ioo 0 (a k) ×ˢ ball (c k) (ρ k)),
        (∑ j ∈ Finset.univ.erase k, Δ j y) = 0 := fun y hy ↦ by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      refine hΔ_supp j y fun hyUj ↦ ?_
      obtain ⟨q, hq, rfl⟩ := hy
      have hd_jk : Disjoint (U j) (U k) := hdisj hjk
      have hsub_compl : closure (U k) ⊆ (U j)ᶜ :=
        closure_minimal (Disjoint.subset_compl_left hd_jk) (hU_open j).isClosed_compl
      have hcont : ContinuousOn (Φ k).symm (Φ k).target := (Φ k).continuousOn_symm
      have hsub_c : closure (Ioo 0 (a k) ×ˢ ball (c k) (ρ k)) ⊆ (Φ k).target := by
        rw [closure_prod_eq, closure_Ioo (ha k).ne, closure_ball (c k) (hρ k).ne']
        exact hsub_tgt k
      exact hsub_compl ((hcont.mono hsub_c).image_closure ⟨q, hq, rfl⟩) hyUj
    have hg_eq_k : g = fun y ↦ f y + Δ k y + ∑ j ∈ Finset.univ.erase k, Δ j y := by
      ext y
      simp only [g, Pi.add_apply, Finset.sum_apply, add_assoc]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Δ j y) (Finset.mem_univ k)]
    obtain ⟨hγ0, hγa, hγ_int⟩ := isMIntegralCurveOn_Icc_perturbed_flowbox (he k) (L k) (p₀ k)
      (ha k) (hΦ k) (hstraight k) (hρ k) (hball k) (hu k) (hv k) hR_zero
    have hcurve_eq := isMIntegralCurveOn_Icc_eqOn_maximalIntegralCurve hg1 (ha k).le
      (hg_eq_k ▸ hγ_int)
    exact ⟨by rw [← hγ0, hcurve_eq.2 ⟨(ha k).le, le_rfl⟩, hγa], by simpa [hγ0] using hcurve_eq.1⟩
  · let K_all : Set M := ⋃ k, K_max k
    have hK_all_comp : IsCompact K_all := isCompact_iUnion hK_max_comp
    exact isCompleteVectorField_of_eqOn_of_isCompact hf1 hg1 hfc hK_all_comp fun y hy ↦
      hsupp y fun hyU ↦ hy <| by
        obtain ⟨k, hyk⟩ := mem_iUnion.1 hyU
        obtain ⟨q, hq, rfl⟩ := hyk
        exact mem_iUnion.2 ⟨k, q,
          ⟨Ioo_subset_Icc_self hq.1, ball_subset_closedBall ((hball k) hq.2)⟩, rfl⟩

end FlowboxLiftTheorems

end FlowboxLifts

end Dynamics.ClosingLemma
