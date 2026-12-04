/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Curve Velocity, Differentiability, and Calculus on Riemannian Manifolds

Chart-Lipschitz estimates, almost-everywhere differentiability, Borel/strong measurability of
velocity lifts, $L^1$ speed bounds via total variation and Lipschitz constants, and the
Fundamental Theorem of Calculus along absolutely continuous and piecewise absolutely continuous
curves on smooth Riemannian manifolds.

## Main declarations

- `Dynamics.exists_lipschitzOnWith_extChartAt`, `Dynamics.exists_lipschitzOnWith_extChartAt_symm`:
  local Lipschitz bridges for extended charts and their inverses.
- `AbsolutelyContinuousOnInterval.ae_mdifferentiableAt`,
  `AbsolutelyContinuousOnInterval.aestronglyMeasurable_curveVelocityLift`: almost-everywhere
  manifold differentiability and measurability of the velocity lift to the tangent bundle.
- `AbsolutelyContinuousOnInterval.intervalIntegrable_norm_curveVelocity`,
  `AbsolutelyContinuousOnInterval.integral_norm_curveVelocity_le_eVariationOn`,
  `LipschitzOnWith.ae_norm_curveVelocity_le`: interval integrability of Riemannian speed,
  comparison with total variation, and essential speed bounds for Lipschitz curves.
- `ContMDiff.lipschitz_of_compact`,
  `AbsolutelyContinuousOnInterval.intervalIntegrable_mfderiv_curveVelocity`,
  `AbsolutelyContinuousOnInterval.integral_mfderiv_curveVelocity_eq_sub`: global Lipschitzness of
  $C^1$ functions on compact Riemannian manifolds and the Fundamental Theorem of Calculus along
  absolutely continuous curves.
- `Dynamics.absolutelyContinuousOnInterval_piecewise`: concatenation of adjacent absolutely
  continuous curves matching at the junction.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

section ChartLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

/-- On a Riemannian manifold, every point `x₀` admits a positive radius `r` and Lipschitz constant
`C` such that the closed ball `closedBall x₀ r` lies inside `(chartAt H_mod x₀).source` and
`extChartAt I x₀` is `C`-Lipschitz on `closedBall x₀ r`. -/
theorem exists_lipschitzOnWith_extChartAt (x₀ : M) :
    ∃ r > 0, ∃ C : ℝ≥0, closedBall x₀ r ⊆ (chartAt H_mod x₀).source ∧
      LipschitzOnWith C (extChartAt I x₀) (closedBall x₀ r) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C₀, hC₀pos, hC₀⟩ := eventually_norm_mfderiv_extChartAt_lt I x₀
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hC₀.and (chart_source_mem_nhds H_mod x₀))
  let C : ℝ≥0 := ⟨C₀, hC₀pos.le⟩
  refine ⟨R / 4, by positivity, C, ?_, ?_⟩
  · exact (closedBall_subset_ball (by linarith)).trans fun y hy ↦ (hball y hy).2
  · intro y hy z hz
    have hdist_yz : dist y z ≤ R / 2 := by
      calc dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
        _ ≤ R / 4 + R / 4 := add_le_add (mem_closedBall.1 hy) (dist_comm z x₀ ▸ mem_closedBall.1 hz)
        _ = R / 2 := by ring
    have hδ_lt : edist y z < ENNReal.ofReal (3 * R / 4) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    rw [IsRiemannianManifold.out (I := I) y z] at hδ_lt ⊢
    have hne : (𝓝[>] (riemannianEDist I y z)).NeBot :=
      nhdsGT_neBot_of_exists_gt ⟨ENNReal.ofReal (3 * R / 4), hδ_lt⟩
    have hlim : Tendsto (fun δ : ℝ≥0∞ ↦ (C : ℝ≥0∞) * δ)
        (𝓝[>] (riemannianEDist I y z))
        (𝓝 ((C : ℝ≥0∞) * riemannianEDist I y z)) :=
      (ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.coe_ne_top)).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_lt] with δ hδ
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hδ.1
    have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x₀ R := fun t ht ↦ by
      have hyt : edist (γ 0) (γ t) < ENNReal.ofReal (3 * R / 4) := by
        calc edist (γ 0) (γ t) ≤ pathELength I γ 0 t :=
              TauCeti.IsRiemannianManifold.edist_le_pathELength
                (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
          _ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl ht.2
          _ < δ := hlen
          _ < ENNReal.ofReal (3 * R / 4) := hδ.2
      rw [hγ0, edist_dist] at hyt
      have hdy : dist y (γ t) < 3 * R / 4 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hyt
      rw [mem_ball, dist_comm]
      calc dist x₀ (γ t) ≤ dist x₀ y + dist y (γ t) := dist_triangle x₀ y (γ t)
        _ < R / 4 + 3 * R / 4 := add_lt_add_of_le_of_lt (dist_comm y x₀ ▸ mem_closedBall.1 hy) hdy
        _ = R := by ring
    have hdisp := TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength x₀ zero_le_one hγ
      (fun t ht ↦ (hball _ (hγball t ht)).2) fun t ht ↦ by
        set v := mfderiv[Icc 0 1] γ t 1
        have hop : ‖mfderiv% (extChartAt I x₀) (γ t) v‖ ≤ C * ‖v‖ :=
          (mfderiv% (extChartAt I x₀) (γ t)).le_of_opNorm_le
            (hball _ (hγball t ht)).1.le v
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul C.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal hop
    rw [hγ0, hγ1, ← eDist_eq_eNorm_sub, edist_comm] at hdisp
    exact hdisp.trans (by gcongr)

/-- On a boundaryless Riemannian manifold, every point `x₀` admits a positive radius `r` and
Lipschitz constant `C` such that `closedBall (extChartAt I x₀ x₀) r` lies inside
`(extChartAt I x₀).target` and `(extChartAt I x₀).symm` is `C`-Lipschitz on that closed ball. -/
theorem exists_lipschitzOnWith_extChartAt_symm [I.Boundaryless] (x₀ : M) :
    ∃ r > 0, ∃ C : ℝ≥0, closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      LipschitzOnWith C (extChartAt I x₀).symm (closedBall (extChartAt I x₀ x₀) r) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I x₀).symm (extChartAt I x₀ x₀) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x₀).contMDiffAt
      (extChartAt_target_mem_nhds x₀)
  obtain ⟨r₁, hr₁, C, hLip⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hsymm
  obtain ⟨r₂, hr₂, htgt⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  let r := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  refine ⟨r, hr, C, ?_, ?_⟩
  · exact (closedBall_subset_ball (by grind)).trans htgt
  · exact hLip.mono (closedBall_subset_ball (by grind))

end ChartLipschitz

section CurveRegularity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {γ : ℝ → M} {a b : ℝ}

/-- An absolutely continuous curve on a smooth Riemannian manifold is manifold-differentiable at
almost every parameter in `(a, b]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.ae_mdifferentiableAt
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  have hcont : ContinuousOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hγ.continuousOn'
  let S : Set (ℚ × ℚ) := {pq | a < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (pq.2 : ℝ) ∧
    (pq.2 : ℝ) < b ∧ ∃ x₀ : M, ∃ C : ℝ≥0,
      (∀ s ∈ Icc (pq.1 : ℝ) (pq.2 : ℝ), γ s ∈ (chartAt H_mod x₀).source) ∧
      LipschitzOnWith C (extChartAt I x₀) (γ '' Icc (pq.1 : ℝ) (pq.2 : ℝ))}
  have hpiece : ∀ pq ∈ S,
      ∀ᵐ t ∂(volume.restrict (Ioo (pq.1 : ℝ) (pq.2 : ℝ))), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    rintro ⟨p, q⟩ ⟨hap, hpq, hqb, x₀, C, hsrc, hLip⟩
    have hsub : uIcc (p : ℝ) q ⊆ uIcc a b := by
      rw [uIcc_of_le hpq.le, uIcc_of_le hab.le]
      exact Icc_subset_Icc hap.le hqb.le
    have hACpq : AbsolutelyContinuousOnInterval γ (p : ℝ) q := hγ.mono hsub
    have hchartAC : AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) (p : ℝ) q := by
      apply hLip.comp_absolutelyContinuousOnInterval _ hACpq
      intro s hs
      rw [uIcc_of_le hpq.le] at hs
      exact mem_image_of_mem γ hs
    have hdiff : ∀ᵐ t ∂volume, t ∈ uIcc (p : ℝ) q →
        DifferentiableAt ℝ (extChartAt I x₀ ∘ γ) t :=
      hchartAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdiff] with t ht htIoo
    have htIcc : t ∈ Icc (p : ℝ) q := Ioo_subset_Icc_self htIoo
    have ht_diff : DifferentiableAt ℝ (extChartAt I x₀ ∘ γ) t :=
      ht (uIcc_of_le hpq.le ▸ htIcc)
    have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm
        (extChartAt I x₀ (γ t)) :=
      (contMDiffWithinAt_extChartAt_symm_target (I := I) x₀
        ((extChartAt I x₀).map_source (extChartAt_source I x₀ ▸ hsrc t htIcc))).contMDiffAt
          (extChartAt_target_mem_nhds' (I := I)
            ((extChartAt I x₀).map_source (extChartAt_source I x₀ ▸ hsrc t htIcc)))
          |>.mdifferentiableAt one_ne_zero
    have hcomp_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I ((extChartAt I x₀).symm ∘
        (extChartAt I x₀ ∘ γ)) t :=
      hsymm_diff.comp t ht_diff.mdifferentiableAt
    have hcont_t : ContinuousAt γ t :=
      hcont.continuousAt (Icc_mem_nhds (hap.trans htIoo.1) (htIoo.2.trans hqb))
    have hsrc_nhds : (extChartAt I x₀).source ∈ 𝓝 (γ t) := by
      rw [extChartAt_source]
      exact (chartAt H_mod x₀).open_source.mem_nhds (hsrc t htIcc)
    have hev : (extChartAt I x₀).symm ∘ (extChartAt I x₀ ∘ γ) =ᶠ[𝓝 t] γ := by
      filter_upwards [hcont_t.preimage_mem_nhds hsrc_nhds] with s hs
      exact (extChartAt I x₀).left_inv hs
    exact hcomp_diff.congr_of_eventuallyEq hev.symm
  have hcover : Ioo a b ⊆ ⋃ pq ∈ S, Ioo (pq.1 : ℝ) (pq.2 : ℝ) := by
    intro t ht
    obtain ⟨r, hr, C, hsrc, hLip⟩ := exists_lipschitzOnWith_extChartAt (I := I) (γ t)
    have hnhds : γ ⁻¹' closedBall (γ t) r ∩ Ioo a b ∈ 𝓝 t := by
      refine inter_mem ?_ (isOpen_Ioo.mem_nhds ht)
      exact (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds
        (closedBall_mem_nhds _ hr)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hnhds
    obtain ⟨p, _, hp_lt⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q, hq_lt, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    have hpq : (p : ℝ) < q := hp_lt.trans hq_lt
    have hIcc_sub : Icc (p : ℝ) q ⊆ ball t ε := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hIcc_Ioo : Icc (p : ℝ) q ⊆ Ioo a b := fun s hs ↦ (hεsub (hIcc_sub hs)).2
    have hIcc_ball : γ '' Icc (p : ℝ) q ⊆ closedBall (γ t) r := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hεsub (hIcc_sub hs)).1
    refine mem_iUnion₂.2 ⟨(p, q), ⟨(hIcc_Ioo (left_mem_Icc.2 hpq.le)).1, hpq,
      (hIcc_Ioo (right_mem_Icc.2 hpq.le)).2, γ t, C,
      fun s hs ↦ hsrc (hIcc_ball (mem_image_of_mem γ hs)), hLip.mono hIcc_ball⟩,
      ⟨hp_lt, hq_lt⟩⟩
  have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hall : ∀ᵐ t ∂volume, ∀ pq ∈ S, t ∈ Ioo (pq.1 : ℝ) (pq.2 : ℝ) →
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
      rw [ae_ball_iff (Set.to_countable S)]
      intro pq hpq
      exact (ae_restrict_iff' measurableSet_Ioo).1 (hpiece pq hpq)
    filter_upwards [hall] with t ht htIoo
    obtain ⟨pq, hpqS, htpq⟩ := mem_iUnion₂.1 (hcover htIoo)
    exact ht pq hpqS htpq
  have hIoo_ae : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b := Ioo_ae_eq_Ioc
  rwa [← Measure.restrict_congr_set hIoo_ae]

/-- The velocity lift `t ↦ (γ t, curveVelocity I γ t)` of an absolutely continuous curve on a
compact smooth Riemannian manifold is a.e. strongly measurable into `TangentBundle I M`. -/
theorem _root_.AbsolutelyContinuousOnInterval.aestronglyMeasurable_curveVelocityLift
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AEStronglyMeasurable (curveVelocityLift I γ) (volume.restrict (Ioc a b)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  have hcont : ContinuousOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hγ.continuousOn'
  have hne : Nonempty M := ⟨γ a⟩
  have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have := I.tangent.locallyCompactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H_mod M
  have : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have : SecondCountableTopology (TangentBundle I M) :=
    TauCeti.FiberBundle.secondCountableTopology_totalSpace
  have : LocallyCompactSpace (TangentBundle I M) :=
    ChartedSpace.locallyCompactSpace (ModelProd H_mod E) (TangentBundle I M)
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (TangentBundle I M)
  let _ : MeasurableSpace (TangentBundle I M) := borel (TangentBundle I M)
  have : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [aestronglyMeasurable_iff_aemeasurable]
  obtain ⟨p, hcover⟩ :=
    TauCeti.FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ E (TangentSpace I (M := M))
  have hpiece : ∀ n : ℕ, AEMeasurable (curveVelocityLift I γ)
      (volume.restrict (Ioc a b ∩ γ ⁻¹' (chartAt H_mod (p n)).source)) := by
    intro n
    let x₀ := p n
    let e := trivializationAt E (TangentSpace I) x₀
    let U := Ioc a b ∩ γ ⁻¹' (chartAt H_mod x₀).source
    have hU : MeasurableSet U := by
      have hopen_res : IsOpen ((Icc a b).domRestrict γ ⁻¹' (chartAt H_mod x₀).source) :=
        (chartAt H_mod x₀).open_source.preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
      obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 hopen_res
      have hUV : U = Ioc a b ∩ V := by
        ext t
        refine ⟨fun ⟨htIoc, ht⟩ ↦ ⟨htIoc, ?_⟩, fun ⟨htIoc, ht⟩ ↦ ⟨htIoc, ?_⟩⟩
        · have htIcc : (⟨t, Ioc_subset_Icc_self htIoc⟩ : Icc a b) ∈ Subtype.val ⁻¹' V :=
            hVeq.symm ▸ ht
          exact htIcc
        · change (⟨t, Ioc_subset_Icc_self htIoc⟩ : Icc a b) ∈
            (Icc a b).domRestrict γ ⁻¹' (chartAt H_mod x₀).source
          rw [← hVeq]
          exact ht
      rw [hUV]
      exact measurableSet_Ioc.inter hVopen.measurableSet
    let g : ℝ → TangentBundle I M := fun t ↦
      e.toOpenPartialHomeomorph.symm (γ t, deriv (extChartAt I x₀ ∘ γ) t)
    have hγ_meas : AEMeasurable γ (volume.restrict U) :=
      (hcont.mono (inter_subset_left.trans Ioc_subset_Icc_self)).aemeasurable hU
    have hd_meas : Measurable (deriv (extChartAt I x₀ ∘ γ)) := measurable_deriv _
    have hpair : AEMeasurable (fun t ↦ (γ t, deriv (extChartAt I x₀ ∘ γ) t))
        (volume.restrict U) :=
      hγ_meas.prodMk hd_meas.aemeasurable
    have hg_meas : AEMeasurable g (volume.restrict U) := by
      classical
      have hsymm : Measurable (e.target.piecewise e.toOpenPartialHomeomorph.symm
          (fun _ ↦ TotalSpace.mk' E x₀ 0)) :=
        e.toOpenPartialHomeomorph.continuousOn_symm.measurable_piecewise
          continuousOn_const e.open_target.measurableSet
      refine (hsymm.comp_aemeasurable hpair).congr ?_
      filter_upwards [ae_restrict_mem hU] with t ht
      have hmem : (γ t, deriv (extChartAt I x₀ ∘ γ) t) ∈ e.target := by
        rw [e.target_eq]
        exact ⟨by simpa [e, TangentBundle.trivializationAt_baseSet] using ht.2, mem_univ _⟩
      exact Set.piecewise_eq_of_mem _ _ _ hmem
    refine hg_meas.congr ?_
    have hae_diff : ∀ᵐ t ∂(volume.restrict U), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hγ.ae_mdifferentiableAt
    filter_upwards [ae_restrict_mem hU, hae_diff] with t ht hγt
    have hbase : γ t ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using ht.2
    have hderiv : deriv (extChartAt I x₀ ∘ γ) t =
        (e (curveVelocityLift I γ t)).2 := by
      rw [curveVelocityLift_apply,
        ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hbase,
        TangentBundle.continuousLinearMapAt_trivializationAt ht.2]
      have hcd := TauCeti.Manifold.hasDerivAt_comp_curve
        (mdifferentiableAt_extChartAt (I := I) ht.2)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt)
      exact hcd.deriv
    have hproj_base : (curveVelocityLift I γ t).proj ∈ e.baseSet := by
      rwa [curveVelocityLift_proj]
    have hsrc : curveVelocityLift I γ t ∈ e.source := e.mem_source.2 hproj_base
    have hfst : (e (curveVelocityLift I γ t)).1 = γ t := by
      rw [← curveVelocityLift_proj (I := I) γ t]
      exact e.coe_fst' hproj_base
    change e.toOpenPartialHomeomorph.symm (γ t, deriv (extChartAt I x₀ ∘ γ) t) =
      curveVelocityLift I γ t
    rw [hderiv, ← hfst, Prod.mk.eta]
    exact e.toOpenPartialHomeomorph.left_inv hsrc
  have hU_union : ⋃ n : ℕ, (Ioc a b ∩ γ ⁻¹' (chartAt H_mod (p n)).source) = Ioc a b := by
    ext t
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨_, ht, _⟩
      exact ht
    · intro ht
      have huniv : γ t ∈ ⋃ n, (trivializationAt E (TangentSpace I) (p n)).baseSet :=
        hcover ▸ mem_univ (γ t)
      obtain ⟨n, hn⟩ := mem_iUnion.1 huniv
      exact ⟨n, ht, by simpa [TangentBundle.trivializationAt_baseSet] using hn⟩
  rw [← hU_union]
  exact aemeasurable_iUnion_iff.2 hpiece

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- At any time `t` where `γ` is manifold-differentiable, its Riemannian speed is at most its
metric derivative. -/
private theorem enorm_curveVelocity_le_metricDerivative {t : ℝ}
    (hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    ‖curveVelocity I γ t‖ₑ ≤ TauCeti.metricDerivative γ t := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases eq_or_ne (TauCeti.metricDerivative γ t) ⊤ with htop | htop
  · simp [htop]
  set m := (TauCeti.metricDerivative γ t).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hofReal : ENNReal.ofReal m = TauCeti.metricDerivative γ t := ENNReal.ofReal_toReal htop
  rw [← hofReal, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hm0]
  refine NormedSpace.norm_le_dual_bound ℝ (curveVelocity I γ t) hm0 fun ℓ ↦ ?_
  have hbound : ∀ r : ℝ, 1 < r → ‖ℓ (curveVelocity I γ t)‖ ≤ r * ‖ℓ‖ * m := by
    intro r hr
    let ℓE : E →L[ℝ] ℝ := ℓ
    have hcurve : HasDerivAt (extChartAt I (γ t) ∘ γ) (curveVelocity I γ t) t :=
      TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt)
    have hcomp : HasDerivAt (ℓE ∘ extChartAt I (γ t) ∘ γ) (ℓ (curveVelocity I γ t)) t :=
      ℓE.hasFDerivAt.comp_hasDerivAt t hcurve
    have hlim := hcomp.tendsto_edist_div
    have hev : ∀ᶠ s in 𝓝[≠] t,
        edist ((ℓE ∘ extChartAt I (γ t) ∘ γ) s) ((ℓE ∘ extChartAt I (γ t) ∘ γ) t) / edist s t ≤
          ENNReal.ofReal r * ‖ℓ‖ₑ * (edist (γ s) (γ t) / edist s t) := by
      have hγ_tendsto : Tendsto γ (𝓝[≠] t) (𝓝 (γ t)) :=
        hγt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [hγ_tendsto.eventually
        (TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (F := ℝ) (γ t) hr)]
        with s hs
      have hs' := hs ℓ
      rw [edist_comm (γ t) (γ s)] at hs'
      have hsub : edist ((ℓE ∘ extChartAt I (γ t) ∘ γ) s)
          ((ℓE ∘ extChartAt I (γ t) ∘ γ) t) ≤
          ENNReal.ofReal r * ‖ℓ‖ₑ * edist (γ s) (γ t) := by
        rw [eDist_eq_eNorm_sub, Function.comp_apply, Function.comp_apply, Function.comp_apply,
          ← map_sub ℓE]
        exact hs'
      rw [← mul_div_assoc]
      exact ENNReal.div_le_div_right hsub _
    have hlimsup : ‖ℓ (curveVelocity I γ t)‖ₑ ≤
        ENNReal.ofReal r * ‖ℓ‖ₑ * TauCeti.metricDerivative γ t := by
      calc ‖ℓ (curveVelocity I γ t)‖ₑ
          = limsup (fun s ↦ edist ((ℓE ∘ extChartAt I (γ t) ∘ γ) s)
              ((ℓE ∘ extChartAt I (γ t) ∘ γ) t) / edist s t) (𝓝[≠] t) :=
            hlim.limsup_eq.symm
        _ ≤ limsup (fun s ↦ ENNReal.ofReal r * ‖ℓ‖ₑ *
              (edist (γ s) (γ t) / edist s t)) (𝓝[≠] t) :=
            limsup_le_limsup hev
        _ = ENNReal.ofReal r * ‖ℓ‖ₑ * TauCeti.metricDerivative γ t := by
            rw [ENNReal.limsup_const_mul_of_ne_top (by finiteness), TauCeti.metricDerivative_def]
    rw [← ofReal_norm, ← ofReal_norm, ← hofReal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hlimsup
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlimsup
  have hc : Continuous fun r : ℝ ↦ r * ‖ℓ‖ * m := by fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ r * ‖ℓ‖ * m) (𝓝[>] 1) (𝓝 (1 * ‖ℓ‖ * m)) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul, mul_comm ‖ℓ‖ m] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr ↦ hbound r hr)

/-- The Riemannian speed `t ↦ ‖curveVelocity I γ t‖` of an absolutely continuous curve on a
compact smooth Riemannian manifold is interval-integrable on `[a, b]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_norm_curveVelocity
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IntervalIntegrable (fun t ↦ ‖curveVelocity I γ t‖) volume a b := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hint : ∀ {u v : ℝ}, AbsolutelyContinuousOnInterval γ u v →
      IntegrableOn (fun t ↦ ‖curveVelocity I γ t‖) (Ioc u v) volume := by
    intro u v huv
    have hasm :
        AEStronglyMeasurable (fun t ↦ ‖curveVelocity I γ t‖) (volume.restrict (Ioc u v)) := by
      have h := (TauCeti.continuous_norm_bundle E
        (fun x : M ↦ TangentSpace I x)).comp_aestronglyMeasurable
        huv.aestronglyMeasurable_curveVelocityLift
      have heq : (fun x ↦ ‖(curveVelocityLift I γ x).2‖) = fun t ↦ ‖curveVelocity I γ t‖ := by
        funext t
        rw [curveVelocityLift_apply]
      rwa [← heq]
    refine ⟨hasm, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ t in Ioc u v, ‖‖curveVelocity I γ t‖‖ₑ
        = ∫⁻ t in Ioc u v, ‖curveVelocity I γ t‖ₑ := by
          simp only [eNorm_norm]
      _ ≤ ∫⁻ t in Ioc u v, TauCeti.metricDerivative γ t := by
          refine lintegral_mono_ae ?_
          filter_upwards [huv.ae_mdifferentiableAt (I := I)] with t ht
          exact enorm_curveVelocity_le_metricDerivative ht
      _ < ⊤ := by
          rcases le_or_gt v u with hvu | huv_lt
          · simp [Ioc_eq_empty_of_le hvu]
          · simpa only [uIoc_of_le huv_lt.le] using huv.lintegral_metricDerivative_lt_top
  exact ⟨hint hγ, hint hγ.symm⟩

/-- The interval integral of the Riemannian speed of an absolutely continuous curve on `[a, b]`
is bounded above by its total variation `(eVariationOn γ (Icc a b)).toReal`. -/
theorem _root_.AbsolutelyContinuousOnInterval.integral_norm_curveVelocity_le_eVariationOn
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∫ t in a..b, ‖curveVelocity I γ t‖ ≤ (eVariationOn γ (Icc a b)).toReal := by
  rcases le_or_gt b a with hba | hab
  · rw [intervalIntegral.integral_of_ge hba]
    have hnonneg : 0 ≤ ∫ t in Ioc b a, ‖curveVelocity I γ t‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith [ENNReal.toReal_nonneg (a := eVariationOn γ (Icc a b))]
  have hI : IntegrableOn (fun t ↦ ‖curveVelocity I γ t‖) (Ioc a b) volume :=
    hγ.intervalIntegrable_norm_curveVelocity.1
  calc ∫ t in a..b, ‖curveVelocity I γ t‖
      = ∫ t in Ioc a b, ‖curveVelocity I γ t‖ := intervalIntegral.integral_of_le hab.le
    _ = (∫⁻ t in Ioc a b, ‖curveVelocity I γ t‖ₑ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hI.aestronglyMeasurable]
        congr 1
        simp only [ofReal_norm]
    _ ≤ (∫⁻ t in Ioc a b, TauCeti.metricDerivative γ t).toReal := by
        refine ENNReal.toReal_mono ?_ (lintegral_mono_ae ?_)
        · simpa only [uIoc_of_le hab.le] using hγ.lintegral_metricDerivative_lt_top.ne
        · filter_upwards [hγ.ae_mdifferentiableAt (I := I)] with t ht
          exact enorm_curveVelocity_le_metricDerivative ht
    _ = (eVariationOn γ (Icc a b)).toReal := by
        have hv := hγ.eVariationOn_eq_lintegral_metricDerivative
        rw [uIcc_of_le hab.le, uIoc_of_le hab.le] at hv
        rw [hv]

/-- A curve that is `K`-Lipschitz on `[a, b]` has Riemannian speed bounded by `K` almost
everywhere on `(a, b]`. -/
theorem _root_.LipschitzOnWith.ae_norm_curveVelocity_le {K : ℝ≥0}
    (hLip : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖curveVelocity I γ t‖ ≤ (K : ℝ) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  have hAC : AbsolutelyContinuousOnInterval γ a b :=
    (hLip.mono (uIcc_of_le hab.le).subset).absolutelyContinuousOnInterval
  have hIoo : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne b] with t htb ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  filter_upwards [hAC.ae_mdifferentiableAt (I := I), hIoo] with t hdiff ht
  have hmd : TauCeti.metricDerivative γ t ≤ K :=
    hLip.metricDerivative_le (Icc_mem_nhds ht.1 ht.2)
  have he : ENNReal.ofReal ‖curveVelocity I γ t‖ ≤ ENNReal.ofReal (K : ℝ) := by
    rw [ofReal_norm, ENNReal.ofReal_coe_nnreal]
    exact (enorm_curveVelocity_le_metricDerivative (I := I) hdiff).trans hmd
  exact (ENNReal.ofReal_le_ofReal_iff K.coe_nonneg).1 he

end CurveRegularity

section ChainRuleFTC

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every `C¹` function `φ : M → ℝ` on a compact smooth Riemannian manifold is globally
Lipschitz. -/
theorem _root_.ContMDiff.lipschitz_of_compact [CompactSpace M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) : ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hloc : LocallyLipschitzOn univ φ := by
    intro x₀ _
    obtain ⟨r, hr, C₁, hsrc, hLipChart⟩ := exists_lipschitzOnWith_extChartAt (I := I) x₀
    have hcoord : ContDiffAt ℝ 1 (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) := by
      have hsymm : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I x₀).symm (extChartAt I x₀ x₀) :=
        (contMDiffWithinAt_extChartAt_symm_target_self x₀).contMDiffAt
          (extChartAt_target_mem_nhds x₀)
      have hφ_symm : ContMDiffAt I 𝓘(ℝ) 1 φ ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) := by
        rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
        exact hφ x₀
      exact (hφ_symm.comp (extChartAt I x₀ x₀) (by simpa using hsymm)).contDiffAt
    obtain ⟨C₂, u, hu, hLipCoord⟩ := hcoord.exists_lipschitzOnWith
    let V := closedBall x₀ r ∩ extChartAt I x₀ ⁻¹' u
    have hV : V ∈ 𝓝[univ] x₀ := by
      rw [nhdsWithin_univ]
      refine inter_mem (closedBall_mem_nhds x₀ hr) ?_
      exact (continuousAt_extChartAt x₀).preimage_mem_nhds hu
    refine ⟨C₂ * C₁, V, hV, fun y hy z hz ↦ ?_⟩
    have hy_eq : φ y = (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y) := by
      rw [Function.comp_apply, (extChartAt I x₀).left_inv (extChartAt_source I x₀ ▸ hsrc hy.1)]
    have hz_eq : φ z = (φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z) := by
      rw [Function.comp_apply, (extChartAt I x₀).left_inv (extChartAt_source I x₀ ▸ hsrc hz.1)]
    rw [hy_eq, hz_eq]
    calc edist ((φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y))
          ((φ ∘ (extChartAt I x₀).symm) (extChartAt I x₀ z))
        ≤ C₂ * edist (extChartAt I x₀ y) (extChartAt I x₀ z) := hLipCoord hy.2 hz.2
      _ ≤ C₂ * (C₁ * edist y z) := by gcongr; exact hLipChart hy.1 hz.1
      _ = ↑(C₂ * C₁) * edist y z := by rw [ENNReal.coe_mul, mul_assoc]
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, lipschitzOnWith_univ.1 hK⟩

end ChainRuleFTC

section ChainRuleFTCFiniteDim

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {γ : ℝ → M} {a b : ℝ} {φ : M → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem _root_.AbsolutelyContinuousOnInterval.comp_contMDiff
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    AbsolutelyContinuousOnInterval (φ ∘ γ) a b := by
  obtain ⟨K, hK⟩ := hφ.lipschitz_of_compact
  exact hK.comp_absolutelyContinuousOnInterval hγ

private theorem ae_deriv_comp_eq_mfderiv_curveVelocity
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∀ᵐ t ∂(volume.restrict (uIoc a b)),
      deriv (φ ∘ γ) t = mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t) := by
  have hae : ∀ᵐ t ∂(volume.restrict (uIoc a b)), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    rcases le_total a b with hab | hba
    · simpa only [uIoc_of_le hab] using hγ.ae_mdifferentiableAt
    · simpa only [uIoc_of_ge hba] using hγ.symm.ae_mdifferentiableAt
  filter_upwards [hae] with t hγt
  have hcd := TauCeti.Manifold.hasDerivAt_comp_curve
    ((hφ (γ t)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt)
  exact hcd.deriv

/-- Along an absolutely continuous curve `γ` on a compact smooth Riemannian manifold, the
directional derivative `t ↦ mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t)` of any `C¹` function
`φ : M → ℝ` is interval-integrable on `[a, b]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.intervalIntegrable_mfderiv_curveVelocity
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    IntervalIntegrable (fun t ↦ mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t)) volume a b := by
  have hcomp := (hγ.comp_contMDiff hφ).intervalIntegrable_deriv
  exact hcomp.congr_ae (ae_deriv_comp_eq_mfderiv_curveVelocity hγ hφ)

/-- **Fundamental Theorem of Calculus along an absolutely continuous curve.** For a `C¹` function
`φ : M → ℝ` on a compact smooth Riemannian manifold and an absolutely continuous curve `γ` on
`[a, b]`, `∫ t in a..b, mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t) = φ (γ b) - φ (γ a)`. -/
theorem _root_.AbsolutelyContinuousOnInterval.integral_mfderiv_curveVelocity_eq_sub
    [CompactSpace M] (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∫ t in a..b, mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t) = φ (γ b) - φ (γ a) := by
  have hae := ae_deriv_comp_eq_mfderiv_curveVelocity hγ hφ
  rw [← intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.1 hae)]
  exact (hγ.comp_contMDiff hφ).integral_deriv_eq_sub

end ChainRuleFTCFiniteDim

section Piecewise

/-- **Concatenation of absolutely continuous curves.** If `γ₁` is absolutely continuous on `[a, b]`
and `γ₂` is absolutely continuous on `[b, c]` with `a ≤ b ≤ c` and `γ₁ b = γ₂ b`, then their
piecewise concatenation `fun t ↦ if t ≤ b then γ₁ t else γ₂ t` is absolutely continuous on
`[a, c]`. -/
theorem absolutelyContinuousOnInterval_piecewise {X : Type*} [PseudoMetricSpace X]
    {γ₁ γ₂ : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : AbsolutelyContinuousOnInterval γ₁ a b) (h₂ : AbsolutelyContinuousOnInterval γ₂ b c)
    (hjoin : γ₁ b = γ₂ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ if t ≤ b then γ₁ t else γ₂ t) a c := by
  let γ : ℝ → X := fun t ↦ if t ≤ b then γ₁ t else γ₂ t
  have hγ₁ : AbsolutelyContinuousOnInterval γ a b := by
    refine h₁.congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    simp [γ, ht.2]
  have hγ₂ : AbsolutelyContinuousOnInterval γ b c := by
    refine h₂.congr fun t ht ↦ ?_
    rw [uIcc_of_le hbc] at ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [γ, hjoin]
    · simp [γ, hlt.not_ge]
  exact hγ₁.trans hγ₂

end Piecewise

section Witnesses

/-- Positive witness for `exists_lipschitzOnWith_extChartAt` and
`AbsolutelyContinuousOnInterval.ae_mdifferentiableAt` on the real line. -/
theorem witness_real_curveVelocity :
    (∃ r > 0, ∃ C : ℝ≥0, closedBall (0 : ℝ) r ⊆ (chartAt ℝ (0 : ℝ)).source ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)) (closedBall (0 : ℝ) r)) ∧
    (∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, C, hsrc, hLip⟩ := exists_lipschitzOnWith_extChartAt (I := 𝓘(ℝ, ℝ)) (0 : ℝ)
    exact ⟨r, hr, C, hsrc, hLip⟩
  · exact (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).ae_mdifferentiableAt

/-- Positive witness for `ContMDiff.lipschitz_of_compact` and
`AbsolutelyContinuousOnInterval.integral_mfderiv_curveVelocity_eq_sub` on the unit circle. -/
theorem witness_circle_compact_ftc :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (_ : Nonempty M),
      ∃ φ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) 1 φ ∧
        (∃ K : ℝ≥0, LipschitzWith K φ) ∧
        (∀ γ : ℝ → M, ∀ a b : ℝ, AbsolutelyContinuousOnInterval γ a b →
          ∫ t in a..b, mfderiv (𝓡 1) 𝓘(ℝ) φ (γ t) (curveVelocity (𝓡 1) γ t) =
            φ (γ b) - φ (γ a)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (IsConnected.isPreconnected (isConnected_sphere hrank (0 : ℂ) zero_le_one))
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  let φ : Metric.sphere (0 : ℂ) 1 → ℝ := fun z ↦ (z : ℂ).re
  have hφ : ContMDiff (𝓡 1) 𝓘(ℝ) 1 φ := by
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) :=
      contMDiff_coe_sphere
    exact (Complex.reCLM.contDiff.contMDiff.comp hcoe).of_le (by simp)
  exact ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp),
    inferInstance, inferInstance, ⟨⟨1, by simp⟩⟩, φ, hφ, hφ.lipschitz_of_compact,
    fun γ a b hγ ↦ hγ.integral_mfderiv_curveVelocity_eq_sub hφ⟩

/-- Negative witness showing `[CompactSpace M]` is essential for `ContMDiff.lipschitz_of_compact`:
`x ↦ x ^ 2` on `ℝ` is smooth (`C¹`) yet not globally Lipschitz. -/
theorem witness_noncompact_not_lipschitz :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 (fun x : ℝ ↦ x ^ 2) ∧
      ¬ ∃ K : ℝ≥0, LipschitzWith K (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨(contDiff_id.pow 2).contMDiff.of_le le_top, ?_⟩
  rintro ⟨K, hK⟩
  have h := hK.dist_le_mul ((K : ℝ) + 1) 0
  simp only [Real.dist_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  nlinarith

/-- Positive and negative witnesses for `absolutelyContinuousOnInterval_piecewise`: joining two
affine pieces continuously at `1` preserves absolute continuity on `[0, 2]`, while a jump at `1`
destroys it. -/
theorem witness_piecewise_ac :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ if t ≤ 1 then t else 2 - t) 0 2 ∧
      ¬ AbsolutelyContinuousOnInterval (fun t : ℝ ↦ if t ≤ 1 then (0 : ℝ) else 1) 0 2 := by
  refine ⟨?_, ?_⟩
  · refine absolutelyContinuousOnInterval_piecewise (zero_le_one) one_le_two ?_ ?_ (by norm_num)
    · exact LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    · exact ((LipschitzWith.const (2 : ℝ)).sub LipschitzWith.id).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
  · intro hAC
    have hcont := hAC.continuousOn'
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hcont
    have ht : Tendsto (fun t : ℝ ↦ if t ≤ 1 then (0 : ℝ) else 1) (𝓝[Ioo 1 2] 1) (𝓝 0) := by
      have hsub : Ioo (1 : ℝ) 2 ⊆ Icc 0 2 :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc zero_le_one le_rfl)
      have h1 := (hcont 1 (by norm_num)).mono_left (nhdsWithin_mono 1 hsub)
      simpa using h1
    have ht1 : Tendsto (fun t : ℝ ↦ if t ≤ 1 then (0 : ℝ) else 1) (𝓝[Ioo 1 2] 1) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [ht.1.not_ge])
    have hne : (𝓝[Ioo (1 : ℝ) 2] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht ht1
    norm_num at h01

end Witnesses

end Dynamics
