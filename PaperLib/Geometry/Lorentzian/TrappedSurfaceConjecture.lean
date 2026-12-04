/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import PaperLib.Geometry.Lorentzian.ProductSpacetime
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Trapped Surface Conjecture and Apparent Horizons in Three-Dimensional Initial Data

This module formalizes the intrinsic Riemannian radius, Einstein constraint energy and momentum
densities, codimension-one apparent horizons (marginally outer trapped surfaces), the untrapped
boundary condition `H_{∂M} > |tr_{∂M} k|`, and the canonical open **Trapped Surface Conjecture**
(Seifert 1979; Schoen--Yau 1983; Malec--\'O Murchadha 1994; Khuri 2009) for compact
three-dimensional Riemannian initial data sets `(M, g, k)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All public declarations live in `namespace Lorentzian`:

* `Lorentzian.riemannianDiameter`, `Lorentzian.riemannianRadius`,
  `Lorentzian.riemannianEDist_withMetric_rescale_const_sq`,
  `Lorentzian.riemannianDiameter_withMetric_rescale_const_sq`,
  `Lorentzian.riemannianRadius_withMetric_rescale_const_sq`: intrinsic Riemannian diameter, half-
  diameter radius, and exact constant-conformal rescaling laws.
* `Lorentzian.metricBilinCLM`, `Lorentzian.bilinFormNormSq`,
  `Lorentzian.conjugateMomentumTensor`, `Lorentzian.einsteinConstraintEnergy`,
  `Lorentzian.einsteinConstraintMomentum`, `Lorentzian.einsteinDominantIntegral`,
  `Lorentzian.bilinFormPullbackTrace`: coordinate-free trace, Hilbert--Schmidt norm, Hamiltonian
  constraint density, momentum constraint covector, integrated energy-minus-momentum, and surface
  trace of extrinsic curvature, together with `C^∞` bilinear-section helpers
  `Lorentzian.contMDiff_bilin_zero`, `Lorentzian.contMDiff_bilin_const_smul_metric`, and
  `Lorentzian.mdifferentiableAt_bilin_apply_of_contMDiff`.
* `Lorentzian.HasApparentHorizon`, `Lorentzian.HasUntrappedBoundary`,
  `Lorentzian.TrappedSurfaceConjecture`, `Lorentzian.trappedSurfaceConjecture_def`,
  `Lorentzian.trappedSurfaceConjecture_iff`: canonical apparent-horizon predicate (with `C^∞` global
  unit normal field `ν`), Schoen--Yau untrapped-boundary predicate, and universe-polymorphic open
  conjecture `Prop` (requiring the Dominant Energy Condition and either `[I.Boundaryless]` or
  `HasUntrappedBoundary`).
* `Lorentzian.not_hasApparentHorizon_flatClosedBall_zero`,
  `Lorentzian.not_hasApparentHorizon_flatClosedBall_half_metric`,
  `Lorentzian.hasApparentHorizon_flatClosedBall_neg_metric`,
  `Lorentzian.trappedSurfaceConjecture_flatClosedBall_zero_ineq`: positive and negative witnesses on
  `FlatClosedBall 2` under standard Lean axioms.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace Lorentzian

universe u v w

/-! ### 1. Intrinsic Riemannian Diameter and Radius -/

section RiemannianRadius

private lemma continuous_riemannianEDist_toReal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    Continuous (fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have heq : (fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) =
      fun pq : M × M ↦ dist pq.1 pq.2 := by
    ext ⟨p, q⟩
    exact (TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I p q).symm
  rw [heq]
  exact continuous_dist

/-- The **Riemannian diameter** `diam_g(M) = sup_{p, q ∈ M} d_g(p, q)` of a compact manifold. -/
def riemannianDiameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : ℝ :=
  ⨆ (p : M) (q : M), (Manifold.riemannianEDist I p q).toReal

/-- Definitional unfolding of `riemannianDiameter`. -/
theorem riemannianDiameter_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    riemannianDiameter I M = ⨆ (p : M) (q : M), (Manifold.riemannianEDist I p q).toReal := rfl

/-- The **Riemannian radius** `Rad_g(M) = diam_g(M) / 2` of a compact manifold. -/
def riemannianRadius
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : ℝ :=
  riemannianDiameter I M / 2

/-- Definitional unfolding of `riemannianRadius`. -/
theorem riemannianRadius_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    riemannianRadius I M = riemannianDiameter I M / 2 := rfl

/-- If every pair of points in `M` has Riemannian distance at most `D`, then
`riemannianDiameter I M ≤ D`. -/
theorem riemannianDiameter_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [Nonempty M] {D : ℝ}
    (hD : ∀ p q : M, (Manifold.riemannianEDist I p q).toReal ≤ D) :
    riemannianDiameter I M ≤ D :=
  ciSup_le fun p ↦ ciSup_le fun q ↦ hD p q

section DiameterProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma bddAbove_riemannianEDist_toReal_pair :
    BddAbove (Set.range fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) := by
  have hsub :
      Set.range (fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) ⊆
        (fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) '' Set.univ :=
    Set.range_subset_iff.mpr fun pq ↦ ⟨pq, Set.mem_univ _, rfl⟩
  exact (isCompact_univ.image (continuous_riemannianEDist_toReal I)).bddAbove.mono hsub

private lemma bddAbove_riemannianEDist_toReal_row (p : M) :
    BddAbove (Set.range fun q : M ↦ (Manifold.riemannianEDist I p q).toReal) := by
  have hsub :
      Set.range (fun q : M ↦ (Manifold.riemannianEDist I p q).toReal) ⊆
        Set.range (fun pq : M × M ↦ (Manifold.riemannianEDist I pq.1 pq.2).toReal) :=
    Set.range_subset_iff.mpr fun q ↦ ⟨(p, q), rfl⟩
  exact (bddAbove_riemannianEDist_toReal_pair I).mono hsub

private lemma bddAbove_riemannianEDist_toReal_sup :
    BddAbove (Set.range fun p : M ↦
      ⨆ q : M, (Manifold.riemannianEDist I p q).toReal) := by
  by_cases hM : Nonempty M
  · obtain ⟨B, hB⟩ := bddAbove_riemannianEDist_toReal_pair I (M := M)
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact ciSup_le fun q ↦ hB ⟨(p, q), rfl⟩
  · have _ : IsEmpty M := not_nonempty_iff.mp hM
    exact (Set.finite_range _).bddAbove

/-- Any pointwise distance `(riemannianEDist I p q).toReal` is bounded above by
`riemannianDiameter I M`. -/
theorem riemannianEDist_toReal_le_riemannianDiameter (p q : M) :
    (Manifold.riemannianEDist I p q).toReal ≤ riemannianDiameter I M := by
  have _ : Nonempty M := ⟨p⟩
  exact le_ciSup_of_le (bddAbove_riemannianEDist_toReal_sup I) p
    (le_ciSup (bddAbove_riemannianEDist_toReal_row I p) q)

/-- `riemannianDiameter I M` is always nonnegative. -/
theorem riemannianDiameter_nonneg : 0 ≤ riemannianDiameter I M := by
  by_cases hM : Nonempty M
  · obtain ⟨p⟩ := hM
    exact ENNReal.toReal_nonneg.trans (riemannianEDist_toReal_le_riemannianDiameter I p p)
  · have _ : IsEmpty M := not_nonempty_iff.mp hM
    simp [riemannianDiameter]

/-- `riemannianRadius I M` is always nonnegative. -/
theorem riemannianRadius_nonneg : 0 ≤ riemannianRadius I M :=
  div_nonneg (riemannianDiameter_nonneg I) zero_le_two

/-- Every nontrivial compact preconnected Riemannian manifold has strictly positive diameter. -/
theorem riemannianDiameter_pos_of_nontrivial [Nontrivial M] :
    0 < riemannianDiameter I M := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne M
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have hpos : 0 < (Manifold.riemannianEDist I p q).toReal := by
    rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I p q]
    exact dist_pos.mpr hpq
  exact hpos.trans_le (riemannianEDist_toReal_le_riemannianDiameter I p q)

/-- Every nontrivial compact preconnected Riemannian manifold has strictly positive radius. -/
theorem riemannianRadius_pos_of_nontrivial [Nontrivial M] :
    0 < riemannianRadius I M :=
  div_pos (riemannianDiameter_pos_of_nontrivial I) zero_lt_two

end DiameterProperties

section RescaleDistance

private lemma norm_mfderiv_toWithMetric_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (m : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    ‖mfderiv 𝓘(ℝ) I (WithMetric.toWithMetric m ∘ γ) t (1 : TangentSpace 𝓘(ℝ) t)‖ =
      Real.sqrt (m.inner (γ t)
        (mfderiv 𝓘(ℝ) I γ t (1 : TangentSpace 𝓘(ℝ) t))
        (mfderiv 𝓘(ℝ) I γ t (1 : TangentSpace 𝓘(ℝ) t))) := by
  have hm_of : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric m → M)
      ((WithMetric.toWithMetric m ∘ γ) t) :=
    (WithMetric.contMDiff_ofWithMetric (g := m) (k := 1)).mdifferentiableAt one_ne_zero
  have hm_comp : MDifferentiableAt 𝓘(ℝ) I (WithMetric.toWithMetric m ∘ γ) t :=
    ((WithMetric.contMDiff_toWithMetric (g := m) (k := 1)).mdifferentiableAt one_ne_zero).comp t hγ
  have hvec : mfderiv I I (WithMetric.ofWithMetric : WithMetric m → M)
      ((WithMetric.toWithMetric m ∘ γ) t)
      (mfderiv 𝓘(ℝ) I (WithMetric.toWithMetric m ∘ γ) t (1 : TangentSpace 𝓘(ℝ) t)) =
      mfderiv 𝓘(ℝ) I γ t (1 : TangentSpace 𝓘(ℝ) t) := by
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp t hm_of hm_comp]
    rfl
  rw [norm_eq_sqrt_real_inner, WithMetric.inner_def, hvec]
  rfl

private lemma pathELength_rescale_const_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {hf : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ c ^ 2)}
    {hf_pos : ∀ _ : M, 0 < c ^ 2} {γ : ℝ → M} {a b : ℝ} :
    Manifold.pathELength I (WithMetric.toWithMetric (g.rescale (fun _ : M ↦ c ^ 2) hf hf_pos) ∘ γ)
      a b = ENNReal.ofReal c * Manifold.pathELength I (WithMetric.toWithMetric g ∘ γ) a b := by
  let g' := g.rescale (fun _ : M ↦ c ^ 2) hf hf_pos
  change Manifold.pathELength I (WithMetric.toWithMetric g' ∘ γ) a b =
    ENNReal.ofReal c * Manifold.pathELength I (WithMetric.toWithMetric g ∘ γ) a b
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    ← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hnorm :
      ‖mfderiv 𝓘(ℝ) I (WithMetric.toWithMetric g' ∘ γ) t (1 : TangentSpace 𝓘(ℝ) t)‖ =
        c * ‖mfderiv 𝓘(ℝ) I (WithMetric.toWithMetric g ∘ γ) t (1 : TangentSpace 𝓘(ℝ) t)‖ := by
    by_cases hγ : MDifferentiableAt 𝓘(ℝ) I γ t
    · rw [norm_mfderiv_toWithMetric_comp g' hγ, norm_mfderiv_toWithMetric_comp g hγ]
      simp only [g', ContMDiffRiemannianMetric.rescale_inner]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    · have h1 : ¬ MDifferentiableAt 𝓘(ℝ) I (WithMetric.toWithMetric g' ∘ γ) t := fun h ↦ by
        apply hγ
        have h' := ((WithMetric.contMDiff_ofWithMetric (g := g') (k := 1)).mdifferentiableAt
          one_ne_zero).comp t h
        simpa [Function.comp_def] using h'
      have h2 : ¬ MDifferentiableAt 𝓘(ℝ) I (WithMetric.toWithMetric g ∘ γ) t := fun h ↦ by
        apply hγ
        have h' := ((WithMetric.contMDiff_ofWithMetric (g := g) (k := 1)).mdifferentiableAt
          one_ne_zero).comp t h
        simpa [Function.comp_def] using h'
      rw [mfderiv_zero_of_not_mdifferentiableAt h1, mfderiv_zero_of_not_mdifferentiableAt h2]
      simp
  rw [← ofReal_norm, ← ofReal_norm, hnorm, ENNReal.ofReal_mul hc.le]

/-- Constant conformal rescaling `g ↦ c² g` (`c > 0`) scales intrinsic Riemannian extended
distances by `ENNReal.ofReal c`. -/
theorem riemannianEDist_withMetric_rescale_const_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {hf : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ c ^ 2)}
    {hf_pos : ∀ _ : M, 0 < c ^ 2} (p q : M) :
    let g' := g.rescale (fun _ : M ↦ c ^ 2) hf hf_pos
    Manifold.riemannianEDist I (WithMetric.toWithMetric g' p) (WithMetric.toWithMetric g' q) =
      ENNReal.ofReal c *
        Manifold.riemannianEDist I (WithMetric.toWithMetric g p) (WithMetric.toWithMetric g q) := by
  intro g'
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := hc_pos.ne'
  have hc_netop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · have hinv : (ENNReal.ofReal c)⁻¹ * Manifold.riemannianEDist I
        (WithMetric.toWithMetric g' p) (WithMetric.toWithMetric g' q) ≤
        Manifold.riemannianEDist I (WithMetric.toWithMetric g p) (WithMetric.toWithMetric g q) := by
      refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hcmd ↦ ?_
      let γ' : ℝ → WithMetric g' := WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric ∘ γ
      have hγ'_cmd : ContMDiffOn 𝓘(ℝ) I 1 γ' (Icc 0 1) :=
        ((WithMetric.contMDiff_toWithMetric (g := g') (k := 1)).comp
          (WithMetric.contMDiff_ofWithMetric (g := g) (k := 1))).comp_contMDiffOn hcmd
      have hγ'0 : γ' 0 = WithMetric.toWithMetric g' p := by simp [γ', h0]
      have hγ'1 : γ' 1 = WithMetric.toWithMetric g' q := by simp [γ', h1]
      have hlen : Manifold.pathELength I γ' 0 1 =
          ENNReal.ofReal c * Manifold.pathELength I γ 0 1 :=
        pathELength_rescale_const_sq g hc (hf := hf) (hf_pos := hf_pos)
          (γ := WithMetric.ofWithMetric ∘ γ) (a := 0) (b := 1)
      have hle : Manifold.riemannianEDist I (WithMetric.toWithMetric g' p)
          (WithMetric.toWithMetric g' q) ≤ ENNReal.ofReal c * Manifold.pathELength I γ 0 1 := by
        rw [← hlen]
        exact Manifold.riemannianEDist_le_pathELength hγ'_cmd hγ'0 hγ'1 zero_le_one
      calc (ENNReal.ofReal c)⁻¹ * Manifold.riemannianEDist I
            (WithMetric.toWithMetric g' p) (WithMetric.toWithMetric g' q)
          ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * Manifold.pathELength I γ 0 1) :=
            mul_le_mul_right hle _
        _ = Manifold.pathELength I γ 0 1 := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
    calc Manifold.riemannianEDist I (WithMetric.toWithMetric g' p) (WithMetric.toWithMetric g' q)
        = ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * Manifold.riemannianEDist I
            (WithMetric.toWithMetric g' p) (WithMetric.toWithMetric g' q)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_netop, one_mul]
      _ ≤ ENNReal.ofReal c * Manifold.riemannianEDist I
            (WithMetric.toWithMetric g p) (WithMetric.toWithMetric g q) :=
          mul_le_mul_right hinv _
  · refine le_riemannianEDist_of_forall_le_pathELength fun γ' h0 h1 hcmd' ↦ ?_
    let γ : ℝ → WithMetric g := WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric ∘ γ'
    have hγ_cmd : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) :=
      ((WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp
        (WithMetric.contMDiff_ofWithMetric (g := g') (k := 1))).comp_contMDiffOn hcmd'
    have hγ0 : γ 0 = WithMetric.toWithMetric g p := by simp [γ, h0]
    have hγ1 : γ 1 = WithMetric.toWithMetric g q := by simp [γ, h1]
    have hlen : Manifold.pathELength I γ' 0 1 =
        ENNReal.ofReal c * Manifold.pathELength I γ 0 1 :=
      pathELength_rescale_const_sq g hc (hf := hf) (hf_pos := hf_pos)
        (γ := WithMetric.ofWithMetric ∘ γ') (a := 0) (b := 1)
    rw [hlen]
    exact mul_le_mul_right (Manifold.riemannianEDist_le_pathELength hγ_cmd hγ0 hγ1 zero_le_one) _

/-- Constant conformal rescaling `g ↦ c² g` (`c > 0`) scales `riemannianDiameter` by `c`. -/
theorem riemannianDiameter_withMetric_rescale_const_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {hf : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ c ^ 2)}
    {hf_pos : ∀ _ : M, 0 < c ^ 2} :
    let g' := g.rescale (fun _ : M ↦ c ^ 2) hf hf_pos
    riemannianDiameter I (WithMetric g') = c * riemannianDiameter I (WithMetric g) := by
  intro g'
  by_cases hM : Nonempty M
  · have _ : Nonempty (WithMetric g') := ⟨WithMetric.toWithMetric g' hM.some⟩
    have _ : Nonempty (WithMetric g) := ⟨WithMetric.toWithMetric g hM.some⟩
    refine le_antisymm ?_ ?_
    · refine riemannianDiameter_le I fun p' q' ↦ ?_
      have hdist := riemannianEDist_withMetric_rescale_const_sq g hc (hf := hf) (hf_pos := hf_pos)
        p'.ofWithMetric q'.ofWithMetric
      simp only [WithMetric.toWithMetric_ofWithMetric] at hdist
      rw [hdist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
      exact mul_le_mul_of_nonneg_left
        (riemannianEDist_toReal_le_riemannianDiameter I _ _) hc.le
    · have hinv :
          riemannianDiameter I (WithMetric g) ≤ c⁻¹ * riemannianDiameter I (WithMetric g') := by
        refine riemannianDiameter_le I fun p q ↦ ?_
        have hdist := riemannianEDist_withMetric_rescale_const_sq g hc (hf := hf) (hf_pos := hf_pos)
          p.ofWithMetric q.ofWithMetric
        simp only [WithMetric.toWithMetric_ofWithMetric] at hdist
        have hmul :
            (Manifold.riemannianEDist I (WithMetric.toWithMetric g' p.ofWithMetric)
              (WithMetric.toWithMetric g' q.ofWithMetric)).toReal =
              c * (Manifold.riemannianEDist I p q).toReal := by
          rw [hdist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
        have hle := riemannianEDist_toReal_le_riemannianDiameter I
          (WithMetric.toWithMetric g' p.ofWithMetric)
          (WithMetric.toWithMetric g' q.ofWithMetric)
        rw [hmul] at hle
        calc (Manifold.riemannianEDist I p q).toReal
            = c⁻¹ * (c * (Manifold.riemannianEDist I p q).toReal) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
          _ ≤ c⁻¹ * riemannianDiameter I (WithMetric g') :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
      calc c * riemannianDiameter I (WithMetric g)
          ≤ c * (c⁻¹ * riemannianDiameter I (WithMetric g')) :=
            mul_le_mul_of_nonneg_left hinv hc.le
        _ = riemannianDiameter I (WithMetric g') := by
            rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · have _ : IsEmpty (WithMetric g') := ⟨fun x ↦ hM ⟨x.ofWithMetric⟩⟩
    have _ : IsEmpty (WithMetric g) := ⟨fun x ↦ hM ⟨x.ofWithMetric⟩⟩
    simp [riemannianDiameter]

/-- Constant conformal rescaling `g ↦ c² g` (`c > 0`) scales `riemannianRadius` by `c`. -/
theorem riemannianRadius_withMetric_rescale_const_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {hf : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ c ^ 2)}
    {hf_pos : ∀ _ : M, 0 < c ^ 2} :
    let g' := g.rescale (fun _ : M ↦ c ^ 2) hf hf_pos
    riemannianRadius I (WithMetric g') = c * riemannianRadius I (WithMetric g) := by
  intro g'
  rw [riemannianRadius_def, riemannianRadius_def,
    riemannianDiameter_withMetric_rescale_const_sq g hc, mul_div_assoc]

end RescaleDistance

end RiemannianRadius

/-! ### 2. Tensor Norms and Einstein Initial-Data Constraints -/

section EinsteinConstraints

/-- The Riemannian inner product viewed as a continuous `ℝ`-bilinear form `W →L[ℝ] W →L[ℝ] ℝ`. -/
def metricBilinCLM (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    W →L[ℝ] W →L[ℝ] ℝ where
  toFun u := (innerSL ℝ u : W →L[ℝ] ℝ)
  map_add' u v := by ext w; simp
  map_smul' c u := by ext w; simp
  cont := (innerSL ℝ).continuous

@[simp, grind =]
theorem metricBilinCLM_apply (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) : metricBilinCLM W u v = ⟪u, v⟫_ℝ := rfl

private lemma sum_sum_sq_bilin_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι₁ ℝ W) (c : OrthonormalBasis ι₂ ℝ W)
    (B : LinearMap.BilinForm ℝ W) :
    ∑ i, ∑ j, (B (b i) (b j)) ^ 2 = ∑ k, ∑ l, (B (c k) (c l)) ^ 2 := by
  have sum_sq_lm : ∀ (L : W →ₗ[ℝ] ℝ), ∑ i, (L (b i)) ^ 2 = ∑ k, (L (c k)) ^ 2 := fun L ↦ by
    have hrep (i : ι₁) : L (b i) = ∑ k, inner ℝ (c k) (b i) * L (c k) := by
      conv_lhs => rw [← c.sum_repr' (b i)]
      simp only [map_sum, map_smul, smul_eq_mul]
    calc ∑ i, (L (b i)) ^ 2
        = ∑ i, ∑ k, ∑ l, (inner ℝ (c k) (b i) * inner ℝ (c l) (b i)) *
            (L (c k) * L (c l)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sq, hrep i, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ k, ∑ l, (∑ i, inner ℝ (b i) (c k) * inner ℝ (c l) (b i)) *
            (L (c k) * L (c l)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_comm (c k) (b i)]
      _ = ∑ k, ∑ l, inner ℝ (c l) (c k) * (L (c k) * L (c l)) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            congr 1
            simpa only [mul_comm (inner ℝ (c l) (b _))] using b.sum_inner_mul_inner (c l) (c k)
      _ = ∑ k, (L (c k)) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · rw [real_inner_self_eq_norm_sq, c.orthonormal.1 k, one_pow, one_mul, sq]
            · intro l _ hlk; rw [c.orthonormal.2 hlk, zero_mul]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
  calc ∑ i, ∑ j, (B (b i) (b j)) ^ 2
      = ∑ i, ∑ l, (B (b i) (c l)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ sum_sq_lm (B (b i))
    _ = ∑ l, ∑ i, (B (b i) (c l)) ^ 2 := Finset.sum_comm
    _ = ∑ l, ∑ k, (B (c k) (c l)) ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ sum_sq_lm (B.flip (c l))
    _ = ∑ k, ∑ l, (B (c k) (c l)) ^ 2 := Finset.sum_comm

/-- The **squared Hilbert--Schmidt norm** `|B|² = ∑_{i,j} B(eᵢ, eⱼ)²` of a bilinear form `B` on
a finite-dimensional inner product space `W`. On symmetric bilinear forms this agrees with
`TauCeti.Manifold.bilinNormSq (innerₗ W) ... B = trace((op B)²)` (while avoiding any symmetry
assumption or 4D null-pair imports). -/
def bilinFormNormSq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) : ℝ :=
  let b := stdOrthonormalBasis ℝ W
  ∑ i, ∑ j, (B (b i) (b j)) ^ 2

theorem bilinFormNormSq_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) :
    bilinFormNormSq B =
      ∑ i, ∑ j, (B (stdOrthonormalBasis ℝ W i) (stdOrthonormalBasis ℝ W j)) ^ 2 := rfl

/-- Basis independence of `bilinFormNormSq` over any orthonormal basis `c`. -/
theorem bilinFormNormSq_eq_sum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ W)
    (B : LinearMap.BilinForm ℝ W) :
    bilinFormNormSq B = ∑ i, ∑ j, (B (c i) (c j)) ^ 2 :=
  sum_sum_sq_bilin_eq (stdOrthonormalBasis ℝ W) c B

/-- `bilinFormNormSq B` is always nonnegative. -/
theorem bilinFormNormSq_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ W) : 0 ≤ bilinFormNormSq B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `bilinFormNormSq` of the zero bilinear form is `0`. -/
@[simp] theorem bilinFormNormSq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : bilinFormNormSq (0 : LinearMap.BilinForm ℝ W) = 0 := by
  simp [bilinFormNormSq]

/-- Scalar homogeneity of `bilinFormNormSq`. -/
@[simp] theorem bilinFormNormSq_smul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (c : ℝ) (B : LinearMap.BilinForm ℝ W) :
    bilinFormNormSq (c • B) = c ^ 2 * bilinFormNormSq B := by
  simp only [bilinFormNormSq, LinearMap.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- The squared Hilbert--Schmidt norm of the inner product `innerₗ W` equals `dim W`. -/
@[simp] theorem bilinFormNormSq_inner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] :
    bilinFormNormSq (innerₗ W) = (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  rw [bilinFormNormSq_def]
  have hrow (i : Fin (Module.finrank ℝ W)) :
      ∑ j, (innerₗ W (b i) (b j)) ^ 2 = (1 : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    · intro j _ hji; simp [innerₗ_apply_apply, b.orthonormal.2 hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  simp

/-- The conjugate momentum tensor `π_x = k_x - (tr_g k_x) g_x` on `T_x M`. -/
def conjugateMomentumTensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  k x - TauCeti.bilinFormTrace (k x).toBilinForm • metricBilinCLM (TangentSpace I x)

/-- Pointwise evaluation of `conjugateMomentumTensor`. -/
@[simp, grind =]
theorem conjugateMomentumTensor_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    conjugateMomentumTensor k x u v =
      k x u v - TauCeti.bilinFormTrace (k x).toBilinForm * inner ℝ u v := by
  simp [conjugateMomentumTensor]

/-- For `k = 0`, `conjugateMomentumTensor` vanishes identically. -/
@[simp] theorem conjugateMomentumTensor_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) :
    conjugateMomentumTensor (I := I) (M := M) (fun _ ↦ 0) x = 0 := by
  have h0 : (0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).toBilinForm = 0 := by
    ext a b; simp
  ext u v; simp [h0]

/-- The **Einstein Hamiltonian constraint energy** `(1/2)(R(g) + (tr_g k)² - |k|_g²)` (`= κ μ`). -/
def einsteinConstraintEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
    (TauCeti.bilinFormTrace (k x).toBilinForm) ^ 2 - bilinFormNormSq (k x).toBilinForm)

theorem einsteinConstraintEnergy_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    einsteinConstraintEnergy I M k x =
      (1 / 2 : ℝ) * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
        (TauCeti.bilinFormTrace (k x).toBilinForm) ^ 2 - bilinFormNormSq (k x).toBilinForm) := rfl

@[simp] theorem einsteinConstraintEnergy_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    einsteinConstraintEnergy I M (fun _ ↦ 0) x =
      (1 / 2 : ℝ) * (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x := by
  have h0 : (0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).toBilinForm = 0 := by
    ext a b; simp
  simp [einsteinConstraintEnergy_def, h0]

/-- The **Einstein momentum constraint covector** `div_g(k - (tr_g k) g)` (`= κ J_♭`) at `x`. -/
def einsteinConstraintMomentum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  let P := conjugateMomentumTensor k
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, (cov.derivBilinearTensor P x (b i)).flip (b i)

theorem einsteinConstraintMomentum_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (z : TangentSpace I x) :
    einsteinConstraintMomentum I M k x z =
      ∑ i, (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (conjugateMomentumTensor k) x (stdOrthonormalBasis ℝ (TangentSpace I x) i) z
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by
  simp [einsteinConstraintMomentum]

/-- For `k = 0`, `einsteinConstraintMomentum` vanishes identically. -/
@[simp] theorem einsteinConstraintMomentum_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    einsteinConstraintMomentum I M (fun _ ↦ 0) x = 0 := by
  ext z
  rw [einsteinConstraintMomentum_apply]
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcompat := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hderiv := hcompat.derivBilinearTensor_eq_zero_of_eq_mul_inner
    (b := conjugateMomentumTensor (I := I) (M := M) (fun _ ↦ 0)) 0
    (fun y u v ↦ by simp) x
  simp [hderiv]

/-- For constant-multiple extrinsic curvature `k = c • g`, `einsteinConstraintMomentum` vanishes
identically by metric compatibility of the Levi-Civita connection. -/
theorem einsteinConstraintMomentum_const_smul_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) (x : M) :
    einsteinConstraintMomentum I M
      (fun y ↦ c • metricBilinCLM (TangentSpace I y)) x = 0 := by
  ext z
  rw [einsteinConstraintMomentum_apply]
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hcompat := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  have hderiv := hcompat.derivBilinearTensor_eq_zero_of_eq_mul_inner
    (b := conjugateMomentumTensor (fun y ↦ c • metricBilinCLM (TangentSpace I y)))
    ((1 - (Module.finrank ℝ E : ℝ)) * c)
    (fun y u v ↦ by
      rw [conjugateMomentumTensor_apply, smul_apply, smul_apply, smul_eq_mul, metricBilinCLM_apply]
      have htr : TauCeti.bilinFormTrace
          ((c • metricBilinCLM (TangentSpace I y)).toBilinForm) =
          c * (Module.finrank ℝ E : ℝ) := by
        have hEq : (c • metricBilinCLM (TangentSpace I y)).toBilinForm =
            c • innerₗ (TangentSpace I y) := by
          ext a b; simp [innerₗ_apply_apply]
        have hrank : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E := rfl
        rw [hEq, map_smul, TauCeti.bilinFormTrace_inner, hrank, smul_eq_mul]
      rw [htr]; ring)
    x
  simp [hderiv]

/-- Every `C^∞` section of the tangent bilinear-form bundle induces pointwise differentiable
pairings along sections differentiable at `x`. -/
theorem mdifferentiableAt_bilin_apply_of_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hk : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (k x)))
    (x : M) ⦃σ τ : Π y : M, TangentSpace I y⦄
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ k y (σ y) (τ y)) x := by
  have h := ((hk.mdifferentiable (by simp)).mdifferentiableAt).clm_bundle_apply₂ hσ hτ
  simpa [mdifferentiableAt_section] using h

/-- The zero bilinear-form field is `C^∞`-smooth as a section of `TM →L[ℝ] TM →L[ℝ] ℝ`. -/
theorem contMDiff_bilin_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  (0 : ContMDiffSection I (E →L[ℝ] E →L[ℝ] ℝ) ∞
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)).contMDiff

/-- Any constant scalar multiple `c • g` of the Riemannian metric is `C^∞`-smooth as a section of
`TM →L[ℝ] TM →L[ℝ] ℝ`. -/
theorem contMDiff_bilin_const_smul_metric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (c : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (c • metricBilinCLM (TangentSpace I x))) := by
  let gSec : ContMDiffSection I (E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).toContMDiffSection
  have heq : (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (c • metricBilinCLM (TangentSpace I x))) =
      fun x : M ↦ TotalSpace.mk'
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) x (c • (gSec x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) := by
    funext x
    congr 1
    ext u v
    simp [gSec, ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
  rw [heq]
  exact fun x ↦ contMDiffAt_const.smul_section (gSec.contMDiff x)

/-- The integrated energy-minus-momentum quantity
`∫_M (einsteinConstraintEnergy - ‖einsteinConstraintMomentum‖) dvol_g` on a compact smooth
Riemannian manifold. -/
def einsteinDominantIntegral
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  ∫ x : M, (einsteinConstraintEnergy I M k x - ‖einsteinConstraintMomentum I M k x‖)
    ∂TauCeti.riemannianVolume I M

/-- Trace of the pullback of `k` along an immersion `ι : S → M` at `s : S`. -/
def bilinFormPullbackTrace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
    [RiemannianBundle (fun s : S ↦ TangentSpace J s)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ι : S → M) (s : S) : ℝ :=
  TauCeti.bilinFormTrace
    ((k (ι s)).toBilinForm.comp (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap)

@[simp] theorem bilinFormPullbackTrace_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
    [RiemannianBundle (fun s : S ↦ TangentSpace J s)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (ι : S → M) (s : S) :
    bilinFormPullbackTrace J I (fun _ ↦ 0) ι s = 0 := by
  have hzero : ((0 : TangentSpace I (ι s) →L[ℝ] TangentSpace I (ι s) →L[ℝ] ℝ).toBilinForm).comp
      (mfderiv J I ι s).toLinearMap (mfderiv J I ι s).toLinearMap = 0 := by
    ext u v; simp
  rw [bilinFormPullbackTrace, hzero, map_zero]

/-- Orthonormal basis sum formula for `bilinFormPullbackTrace`. -/
theorem bilinFormPullbackTrace_eq_sum
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
    [RiemannianBundle (fun s : S ↦ TangentSpace J s)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ι : S → M) (s : S) :
    bilinFormPullbackTrace J I k ι s =
      let b := stdOrthonormalBasis ℝ (TangentSpace J s)
      ∑ i, k (ι s) (mfderiv J I ι s (b i)) (mfderiv J I ι s (b i)) := by
  dsimp only [bilinFormPullbackTrace]
  exact TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace J s))

end EinsteinConstraints

/-! ### 3. Apparent Horizons, Untrapped Boundary, and the Open Trapped Surface Conjecture -/

section Conjecture

/-- A three-dimensional Riemannian initial data set `(M, g, k)` contains an **apparent horizon**
(marginally outer trapped closed `2`-surface) if there exists a compact nonempty boundaryless smooth
isometrically embedded `2`-surface `ι : S → M` equipped with a global smooth unit normal vector
field `ν` along `ι` satisfying either `H_ν + tr_S k = 0` or `H_ν - tr_S k = 0` everywhere on `S`.
Because every `2`-dimensional real normed space is linearly isometric to `ℝ² : Type`, fixing the
existential surface model space `(F, G)` in `Type` entails no loss of generality while keeping `S`
in the ambient manifold universe `Type w`. -/
def HasApparentHorizon
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (G : Type) (_ : TopologicalSpace G) (J : ModelWithCorners ℝ F G)
    (S : Type w) (_ : TopologicalSpace S) (_ : ChartedSpace G S)
    (_ : IsManifold J ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : Nonempty S)
    (_ : J.Boundaryless)
    (_ : RiemannianBundle (fun s : S ↦ TangentSpace J s))
    (_ : IsContMDiffRiemannianBundle J ∞ F (fun s : S ↦ TangentSpace J s))
    (ι : S → M) (ν : (s : S) → TangentSpace I (ι s)),
    Module.finrank ℝ F = 2 ∧
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding J I ∞ ι ∧
    ContMDiff J I.tangent ∞ (fun s : S ↦ (⟨ι s, ν s⟩ : TangentBundle I M)) ∧
    (∀ s : S, ‖ν s‖ = 1) ∧
    (∀ (s : S) (v : TangentSpace J s), inner ℝ (ν s) (mfderiv J I ι s v) = 0) ∧
    (let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
     let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
     let _ : IsContMDiffRiemannianBundle J 1 F (fun s : S ↦ TangentSpace J s) :=
       IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
     (∀ s : S, TauCeti.Manifold.scalarMeanCurvature J I ι s (ν s) +
         bilinFormPullbackTrace J I k ι s = 0) ∨
       (∀ s : S, TauCeti.Manifold.scalarMeanCurvature J I ι s (ν s) -
         bilinFormPullbackTrace J I k ι s = 0))

/-- A compact smooth Riemannian three-manifold `(M, g)` with boundary modeled on `𝓡∂ 3` has
**untrapped boundary** (Schoen--Yau 1983) for extrinsic curvature `k` if
`|tr_{∂M} k(y)| < H_{∂M}(y)` at every boundary point `y ∈ ∂M` (equivalently, both null expansions
`H_{∂M} + tr_{∂M} k` and `H_{∂M} - tr_{∂M} k` are strictly positive along `∂M`). -/
def HasUntrappedBoundary
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ) : Prop :=
  let _ : IsManifold (𝓡∂ 3) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡∂ 3) 1 (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡∂ 3) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∀ y : ↥((𝓡∂ 3).boundary M),
    |bilinFormPullbackTrace (𝓡 2) (𝓡∂ 3) k (TauCeti.Manifold.boundaryInclusion (n := 2)) y| <
      TauCeti.Manifold.boundaryMeanCurvature y.2

theorem hasUntrappedBoundary_def
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ) :
    HasUntrappedBoundary M k =
      (let _ : IsManifold (𝓡∂ 3) 2 M := IsManifold.of_le (n := ∞) (by simp)
       let _ : IsContMDiffRiemannianBundle (𝓡∂ 3) 1 (EuclideanSpace ℝ (Fin 3))
           (fun x : M ↦ TangentSpace (𝓡∂ 3) x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       ∀ y : ↥((𝓡∂ 3).boundary M),
         |bilinFormPullbackTrace (𝓡 2) (𝓡∂ 3) k (TauCeti.Manifold.boundaryInclusion (n := 2)) y| <
           TauCeti.Manifold.boundaryMeanCurvature y.2) :=
  rfl

@[simp, grind =]
theorem hasUntrappedBoundary_iff
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
    (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ) :
    HasUntrappedBoundary M k ↔
      (let _ : IsManifold (𝓡∂ 3) 2 M := IsManifold.of_le (n := ∞) (by simp)
       let _ : IsContMDiffRiemannianBundle (𝓡∂ 3) 1 (EuclideanSpace ℝ (Fin 3))
           (fun x : M ↦ TangentSpace (𝓡∂ 3) x) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       ∀ y : ↥((𝓡∂ 3).boundary M),
         |bilinFormPullbackTrace (𝓡 2) (𝓡∂ 3) k (TauCeti.Manifold.boundaryInclusion (n := 2)) y| <
           TauCeti.Manifold.boundaryMeanCurvature y.2) :=
  Iff.rfl

/-- **The Trapped Surface Conjecture** (Seifert 1979; Schoen--Yau 1983; Malec--\'O Murchadha 1994;
Khuri 2009) in three spatial dimensions: there exists a universal positive constant `C > 0` such
that any compact preconnected Hausdorff nonempty smooth Riemannian three-manifold `(M, g)` (either
closed `[I.Boundaryless]`, or modeled on `𝓡∂ 3` with untrapped boundary `HasUntrappedBoundary M k`),
equipped with a `C^∞` symmetric extrinsic curvature `k` satisfying the Dominant Energy Condition
`‖P(g, k)‖_g ≤ H(g, k)` everywhere on `M` and devoid of apparent horizons, satisfies
`C * einsteinDominantIntegral I M k ≤ riemannianRadius I M`. -/
def TrappedSurfaceConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
      [MeasurableSpace M] [BorelSpace M]
      [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
      (_ : Module.finrank ℝ E = 3)
      (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (∀ x u v, k x u v = k x v u) →
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (k x)) →
      (∀ x : M, ‖einsteinConstraintMomentum I M k x‖ ≤ einsteinConstraintEnergy I M k x) →
      ¬ HasApparentHorizon I M k →
        C * einsteinDominantIntegral I M k ≤ riemannianRadius I M) ∧
    (∀ {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M]
      [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
      [MeasurableSpace M] [BorelSpace M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
      [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
      (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ),
      (∀ x u v, k x u v = k x v u) →
      ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (k x)) →
      (∀ x : M, ‖einsteinConstraintMomentum (𝓡∂ 3) M k x‖ ≤
          einsteinConstraintEnergy (𝓡∂ 3) M k x) →
      HasUntrappedBoundary M k →
      ¬ HasApparentHorizon (𝓡∂ 3) M k →
        C * einsteinDominantIntegral (𝓡∂ 3) M k ≤ riemannianRadius (𝓡∂ 3) M)

/-- Definitional unfolding of `TrappedSurfaceConjecture`. -/
theorem trappedSurfaceConjecture_def :
    TrappedSurfaceConjecture.{u, v, w} =
      (∃ C : ℝ, 0 < C ∧
        (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
          {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
          [MeasurableSpace M] [BorelSpace M]
          [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
          [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
          (_ : Module.finrank ℝ E = 3)
          (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
          (∀ x u v, k x u v = k x v u) →
          ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
            (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (k x)) →
          (∀ x : M, ‖einsteinConstraintMomentum I M k x‖ ≤ einsteinConstraintEnergy I M k x) →
          ¬ HasApparentHorizon I M k →
            C * einsteinDominantIntegral I M k ≤ riemannianRadius I M) ∧
        (∀ {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
          [IsManifold (𝓡∂ 3) ∞ M]
          [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
          [MeasurableSpace M] [BorelSpace M]
          [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
          [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
          (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ),
          (∀ x u v, k x u v = k x v u) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ]
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
            (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ]
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (k x)) →
          (∀ x : M, ‖einsteinConstraintMomentum (𝓡∂ 3) M k x‖ ≤
              einsteinConstraintEnergy (𝓡∂ 3) M k x) →
          HasUntrappedBoundary M k →
          ¬ HasApparentHorizon (𝓡∂ 3) M k →
            C * einsteinDominantIntegral (𝓡∂ 3) M k ≤ riemannianRadius (𝓡∂ 3) M)) :=
  rfl

/-- Characterization of `TrappedSurfaceConjecture`. -/
@[simp, grind =]
theorem trappedSurfaceConjecture_iff :
    TrappedSurfaceConjecture.{u, v, w} ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
          {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
          [MeasurableSpace M] [BorelSpace M]
          [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
          [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
          (_ : Module.finrank ℝ E = 3)
          (k : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
          (∀ x u v, k x u v = k x v u) →
          ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
            (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (k x)) →
          (∀ x : M, ‖einsteinConstraintMomentum I M k x‖ ≤ einsteinConstraintEnergy I M k x) →
          ¬ HasApparentHorizon I M k →
            C * einsteinDominantIntegral I M k ≤ riemannianRadius I M) ∧
        (∀ {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
          [IsManifold (𝓡∂ 3) ∞ M]
          [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
          [MeasurableSpace M] [BorelSpace M]
          [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
          [IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M ↦ TangentSpace (𝓡∂ 3) x)]
          (k : (x : M) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ),
          (∀ x u v, k x u v = k x v u) →
          ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ]
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
            (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ]
              EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (k x)) →
          (∀ x : M, ‖einsteinConstraintMomentum (𝓡∂ 3) M k x‖ ≤
              einsteinConstraintEnergy (𝓡∂ 3) M k x) →
          HasUntrappedBoundary M k →
          ¬ HasApparentHorizon (𝓡∂ 3) M k →
            C * einsteinDominantIntegral (𝓡∂ 3) M k ≤ riemannianRadius (𝓡∂ 3) M) :=
  Iff.rfl

end Conjecture

/-! ### 4. Concrete Witnesses on `FlatClosedBall 2` Under Standard Lean Axioms -/

section FlatBallWitnesses

private lemma hessian_flatClosedBallHalfNormSq_eq_inner
    (x : FlatClosedBall 2) (v w : TangentSpace (𝓡∂ 3) x) :
    hessian (𝓡∂ 3) (flatClosedBallHalfNormSq 2) x v w = inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin 3)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let U : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hU_cd : ContDiff ℝ 2 U := (contDiff_norm_sq ℝ).div_const 2
  have hfd1 (z : E) : HasFDerivAt U (innerSL ℝ z) z := by
    have h0 := ((hasFDerivAt_id z).norm_sq).const_smul ((2 : ℝ)⁻¹)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [U, div_eq_inv_mul, smul_eq_mul]) |>.congr_fderiv ?_
    ext q; simp [smul_eq_mul]
  have hgradU : gradient U = id := by
    ext z : 1; exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, innerSL_apply_apply]; rfl
  have hiso : TauCeti.IsLocalRiemannianIsometry (𝓡∂ 3) 𝓘(ℝ, E) (flatClosedBallVal 2) :=
    isLocalRiemannianIsometry_flatClosedBallVal 2
  have heq : flatClosedBallHalfNormSq 2 = U ∘ flatClosedBallVal 2 := by
    rw [flatClosedBallHalfNormSq_def]; rfl
  rw [heq, hiso.hessian_comp hU_cd.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by rw [hgradU]; exact differentiableAt_id),
    iteratedFDeriv_two_apply, show fderiv ℝ U = fun z ↦ innerSL ℝ z from funext fun z ↦
      (hfd1 z).fderiv, (innerSL ℝ).hasFDerivAt.fderiv]
  change inner ℝ (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal 2) x v))
    (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal 2) x w)) = _
  rw [← TauCeti.Manifold.inner_tangentSpace_vectorSpace, hiso.inner_mfderiv]

private lemma norm_mgradient_flatClosedBallHalfNormSq_le (x : FlatClosedBall 2) :
    let _ : IsManifold (𝓡∂ 3) 1 (FlatClosedBall 2) := IsManifold.of_le (n := ∞) (by simp)
    ‖TauCeti.Manifold.mgradient (𝓡∂ 3) (flatClosedBallHalfNormSq 2) x‖ ≤ 1 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let hiso := isLocalRiemannianIsometry_flatClosedBallVal 2
  set g0 := TauCeti.Manifold.mgradient (𝓡∂ 3) (flatClosedBallHalfNormSq 2) x
  have hsmul : flatClosedBallHalfNormSq 2 = ((2 : ℝ)⁻¹ : ℝ) •
      ((fun z : E3 ↦ ‖z‖ ^ 2) ∘ flatClosedBallVal 2) := by
    ext z; simp [flatClosedBallHalfNormSq_apply, div_eq_inv_mul]
  have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal 2 x)
      (mgradient 𝓘(ℝ, E3) (fun z : E3 ↦ ‖z‖ ^ 2) (flatClosedBallVal 2 x)) =
      (2 : ℝ) • flatClosedBallVal 2 x := by
    simp only [mgradient_norm_sq_model_space, NormedSpace.fromTangentSpace_apply, two_smul]
    exact two_nsmul (flatClosedBallVal 2 x)
  have hfrom : NormedSpace.fromTangentSpace (flatClosedBallVal 2 x)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (flatClosedBallVal 2) x g0) = flatClosedBallVal 2 x := by
    dsimp only [g0]
    rw [hsmul, mgradient_smul, Pi.smul_apply, map_smul,
      hiso.mfderiv_mgradient_comp
        (((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable one_ne_zero) _),
      map_smul, hmg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hsq : ‖g0‖ ^ 2 = ‖flatClosedBallVal 2 x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hiso.inner_mfderiv x g0 g0,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace, hfrom, real_inner_self_eq_norm_sq]
  have hnorm : ‖g0‖ = ‖flatClosedBallVal 2 x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  change ‖g0‖ ≤ 1
  rw [hnorm]
  exact norm_flatClosedBallVal_le 2 x

private lemma bilinFormPullbackTrace_const_smul_metric
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
    [RiemannianBundle (fun s : S ↦ TangentSpace J s)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) {ι : S → M} {s : S}
    (hinner : ∀ v w : TangentSpace J s,
      inner ℝ (mfderiv J I ι s v) (mfderiv J I ι s w) = inner ℝ v w) :
    bilinFormPullbackTrace J I (fun x ↦ c • metricBilinCLM (TangentSpace I x)) ι s =
      c * (Module.finrank ℝ F : ℝ) := by
  rw [bilinFormPullbackTrace_eq_sum]
  let b := stdOrthonormalBasis ℝ (TangentSpace J s)
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace J s))) :
      (c • metricBilinCLM (TangentSpace I (ι s)))
        (mfderiv J I ι s (b i)) (mfderiv J I ι s (b i)) = c := by
    rw [smul_apply, smul_apply, smul_eq_mul, metricBilinCLM_apply, hinner (b i) (b i),
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  change ∑ i, _ = c * (Module.finrank ℝ F : ℝ)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have hrank : Module.finrank ℝ (TangentSpace J s) = Module.finrank ℝ F := rfl
  rw [hrank, nsmul_eq_mul, mul_comm]

/-- **Negative apparent-horizon witness on `FlatClosedBall 2` with `k = 0`**: flat time-symmetric
initial data on the Euclidean closed unit ball contains no closed apparent horizon. -/
theorem not_hasApparentHorizon_flatClosedBall_zero :
    ¬ HasApparentHorizon (𝓡∂ 3) (FlatClosedBall 2) (fun _ ↦ 0) := by
  rintro ⟨F, _, _, _, G, _, J, S, _, _, _, _, _, _, _, _, _, ι, ν, hdimF, hι_emb, -,
    hν_norm, hν_ortho, hhor⟩
  let _ : IsContMDiffRiemannianBundle J 1 F (fun s : S ↦ TangentSpace J s) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle F (fun s : S ↦ TangentSpace J s) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  have hH_zero : ∀ s : S, scalarMeanCurvature J (𝓡∂ 3) ι s (ν s) = 0 := by
    rcases hhor with hplus | hminus <;> intro s
    · simpa only [bilinFormPullbackTrace_zero, add_zero] using hplus s
    · simpa only [bilinFormPullbackTrace_zero, sub_zero] using hminus s
  let f : FlatClosedBall 2 → ℝ := flatClosedBallHalfNormSq 2
  have hf_lap : ∀ s : S, laplaceBeltrami J (f ∘ ι) s = 2 := fun s ↦ by
    have hν_mem : ν s ∈ (LinearMap.range (mfderiv J (𝓡∂ 3) ι s).toLinearMap)ᗮ := by
      rintro _ ⟨v, rfl⟩
      exact real_inner_comm (ν s) (mfderiv J (𝓡∂ 3) ι s v) ▸ hν_ortho s v
    have hdec := laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
      (I_M := J) (I_N := 𝓡∂ 3) (hι_emb.isIsometricImmersion.of_le (by simp))
      ((contMDiff_flatClosedBallHalfNormSq 2).of_le (by simp) (ι s))
      (by rw [finrank_euclideanSpace_fin, hdimF]) hν_mem (hν_norm s)
    rw [laplaceBeltrami_flatClosedBallHalfNormSq 2 (ι s),
      hessian_flatClosedBallHalfNormSq_eq_inner (ι s) (ν s) (ν s),
      real_inner_self_eq_norm_sq, hν_norm s, one_pow, hH_zero s, zero_mul, add_zero] at hdec
    norm_num at hdec ⊢
    linarith
  have hcomp_cd : ContMDiff J 𝓘(ℝ) 2 (f ∘ ι) :=
    ((contMDiff_flatClosedBallHalfNormSq 2).of_le (by simp)).comp
      (hι_emb.contMDiff.of_le (by simp))
  have hint_zero : ∫ s : S, laplaceBeltrami J (f ∘ ι) s ∂TauCeti.riemannianVolume J S = 0 :=
    TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hcomp_cd (HasCompactSupport.of_compactSpace _)
  have hint_pos :
      0 < ∫ s : S, laplaceBeltrami J (f ∘ ι) s ∂TauCeti.riemannianVolume J S := by
    simp_rw [hf_lap]
    rw [integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def]
    exact mul_pos (TauCeti.riemannianTotalVolume_pos (I := J) (M := S)) zero_lt_two
  linarith

/-- **Subcritical positive-energy horizon-free witness on `FlatClosedBall 2`**: for extrinsic
curvature `k = (1 / 2) • g`, `(FlatClosedBall 2, g, k)` has `tr_{∂B} k = 1 < 2 = H_{∂B}`
(`HasUntrappedBoundary`), strict Dominant Energy (`H = 3/4 > 0 = ‖P‖`), positive
`einsteinDominantIntegral`, and no closed apparent horizon (`¬ HasApparentHorizon`). -/
theorem not_hasApparentHorizon_flatClosedBall_half_metric :
    ¬ HasApparentHorizon (𝓡∂ 3) (FlatClosedBall 2)
      (fun x ↦ (1 / 2 : ℝ) • metricBilinCLM (TangentSpace (𝓡∂ 3) x)) := by
  rintro ⟨F, _, _, _, G, _, J, S, _, _, _, _, _, _, _, _, _, ι, ν, hdimF, hι_emb, -,
    hν_norm, hν_ortho, hhor⟩
  let _ : IsManifold (𝓡∂ 3) 1 (FlatClosedBall 2) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun s : S ↦ TangentSpace J s) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle F (fun s : S ↦ TangentSpace J s) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  have htr (s : S) :
      bilinFormPullbackTrace J (𝓡∂ 3)
        (fun x ↦ (1 / 2 : ℝ) • metricBilinCLM (TangentSpace (𝓡∂ 3) x)) ι s = 1 := by
    rw [bilinFormPullbackTrace_const_smul_metric J (𝓡∂ 3) (1 / 2)
      (fun v w ↦ hι_emb.inner_mfderiv s v w), hdimF]
    norm_num
  have hH_abs (s : S) : |scalarMeanCurvature J (𝓡∂ 3) ι s (ν s)| = 1 := by
    rcases hhor with hplus | hminus
    · have hs := hplus s
      rw [htr s] at hs
      have hval : scalarMeanCurvature J (𝓡∂ 3) ι s (ν s) = -1 := by linarith
      rw [hval, abs_neg, abs_one]
    · have hs := hminus s
      rw [htr s] at hs
      have hval : scalarMeanCurvature J (𝓡∂ 3) ι s (ν s) = 1 := by linarith
      rw [hval, abs_one]
  let f : FlatClosedBall 2 → ℝ := flatClosedBallHalfNormSq 2
  have hf_lap : ∀ s : S, 1 ≤ laplaceBeltrami J (f ∘ ι) s := fun s ↦ by
    have hν_mem : ν s ∈ (LinearMap.range (mfderiv J (𝓡∂ 3) ι s).toLinearMap)ᗮ := by
      rintro _ ⟨v, rfl⟩
      exact real_inner_comm (ν s) (mfderiv J (𝓡∂ 3) ι s v) ▸ hν_ortho s v
    have hdec := laplaceBeltrami_ambient_eq_tangential_add_hessian_add_meanCurvature
      (I_M := J) (I_N := 𝓡∂ 3) (hι_emb.isIsometricImmersion.of_le (by simp))
      ((contMDiff_flatClosedBallHalfNormSq 2).of_le (by simp) (ι s))
      (by rw [finrank_euclideanSpace_fin, hdimF]) hν_mem (hν_norm s)
    rw [laplaceBeltrami_flatClosedBallHalfNormSq 2 (ι s),
      hessian_flatClosedBallHalfNormSq_eq_inner (ι s) (ν s) (ν s),
      real_inner_self_eq_norm_sq, hν_norm s, one_pow] at hdec
    have hcs :
        |scalarMeanCurvature J (𝓡∂ 3) ι s (ν s) *
          inner ℝ (mgradient (𝓡∂ 3) f (ι s)) (ν s)| ≤ 1 := by
      rw [abs_mul, hH_abs s, one_mul]
      calc |inner ℝ (mgradient (𝓡∂ 3) f (ι s)) (ν s)|
          ≤ ‖mgradient (𝓡∂ 3) f (ι s)‖ * ‖ν s‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_mgradient_flatClosedBallHalfNormSq_le (ι s))
            (hν_norm s).le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hle : scalarMeanCurvature J (𝓡∂ 3) ι s (ν s) *
        inner ℝ (mgradient (𝓡∂ 3) f (ι s)) (ν s) ≤ 1 := (abs_le.mp hcs).2
    dsimp only [f] at hle ⊢
    simp only [TauCeti.Manifold.inner_mgradient, mvfderiv_apply_eq_mfderiv_apply] at hdec hle
    rw [show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num] at hdec
    linarith [hdec, hle]
  have hcomp_cd : ContMDiff J 𝓘(ℝ) 2 (f ∘ ι) :=
    ((contMDiff_flatClosedBallHalfNormSq 2).of_le (by simp)).comp
      (hι_emb.contMDiff.of_le (by simp))
  have hint_zero : ∫ s : S, laplaceBeltrami J (f ∘ ι) s ∂TauCeti.riemannianVolume J S = 0 :=
    TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hcomp_cd (HasCompactSupport.of_compactSpace _)
  have hvol_fin : IsFiniteMeasure (TauCeti.riemannianVolume J S) :=
    ⟨by rw [← TauCeti.ofReal_riemannianTotalVolume]; exact ENNReal.ofReal_lt_top⟩
  have hlap_cont : Continuous (laplaceBeltrami J (f ∘ ι)) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hcomp_cd
  have hint_pos :
      0 < ∫ s : S, laplaceBeltrami J (f ∘ ι) s ∂TauCeti.riemannianVolume J S := by
    have h1 : (∫ _ : S, (1 : ℝ) ∂TauCeti.riemannianVolume J S) ≤
        ∫ s : S, laplaceBeltrami J (f ∘ ι) s ∂TauCeti.riemannianVolume J S :=
      MeasureTheory.integral_mono (integrable_const _)
        (hlap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf_lap
    rw [integral_const, smul_eq_mul, mul_one, ← TauCeti.riemannianTotalVolume_def] at h1
    exact (TauCeti.riemannianTotalVolume_pos (I := J) (M := S)).trans_le h1
  linarith

/-- `FlatClosedBall 2` with `k = 0` has strictly untrapped boundary (`|0| < 2`). -/
theorem hasUntrappedBoundary_flatClosedBall_zero :
    HasUntrappedBoundary (FlatClosedBall 2) (fun _ ↦ 0) := by
  intro y
  rw [bilinFormPullbackTrace_zero, abs_zero, boundaryMeanCurvature_flatClosedBall y.2]
  norm_num

/-- `FlatClosedBall 2` with `k = (1 / 2) • g` has strictly untrapped boundary (`|1| < 2`),
strict pointwise Dominant Energy (`0 < 3 / 4`), and strictly positive `einsteinDominantIntegral`. -/
theorem flatClosedBall_half_metric_witness :
    let k : (x : FlatClosedBall 2) → TangentSpace (𝓡∂ 3) x →L[ℝ] TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ :=
      fun x ↦ (1 / 2 : ℝ) • metricBilinCLM (TangentSpace (𝓡∂ 3) x)
    HasUntrappedBoundary (FlatClosedBall 2) k ∧
      (∀ x : FlatClosedBall 2,
        ‖einsteinConstraintMomentum (𝓡∂ 3) (FlatClosedBall 2) k x‖ <
          einsteinConstraintEnergy (𝓡∂ 3) (FlatClosedBall 2) k x) ∧
      0 < einsteinDominantIntegral (𝓡∂ 3) (FlatClosedBall 2) k := by
  intro k
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : FlatClosedBall 2 ↦ TangentSpace (𝓡∂ 3) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ 3) (n := ∞)
  let _ : IsManifold (𝓡∂ 3) 1 (FlatClosedBall 2) := IsManifold.of_le (n := ∞) (by simp)
  have hι_imm := isIsometricImmersion_boundaryInclusion (n := 2) (M := FlatClosedBall 2)
    (r := ∞) (by simp) le_rfl
  have hub : HasUntrappedBoundary (FlatClosedBall 2) k := fun y ↦ by
    rw [bilinFormPullbackTrace_const_smul_metric (𝓡 2) (𝓡∂ 3) (1 / 2)
        (fun v w ↦ hι_imm.inner_mfderiv y v w),
      finrank_euclideanSpace_fin, boundaryMeanCurvature_flatClosedBall y.2]
    norm_num
  have hmom (x : FlatClosedBall 2) :
      einsteinConstraintMomentum (𝓡∂ 3) (FlatClosedBall 2) k x = 0 :=
    einsteinConstraintMomentum_const_smul_inner (𝓡∂ 3) (FlatClosedBall 2) (1 / 2) x
  have hener (x : FlatClosedBall 2) :
      einsteinConstraintEnergy (𝓡∂ 3) (FlatClosedBall 2) k x = 3 / 4 := by
    have hEq : (k x).toBilinForm = (1 / 2 : ℝ) • innerₗ (TangentSpace (𝓡∂ 3) x) := by
      ext a b; simp [k, innerₗ_apply_apply]
    have hrank : Module.finrank ℝ (TangentSpace (𝓡∂ 3) x) = 3 := finrank_euclideanSpace_fin
    have htr : TauCeti.bilinFormTrace (k x).toBilinForm = 3 / 2 := by
      rw [hEq, map_smul, TauCeti.bilinFormTrace_inner, hrank, smul_eq_mul]; norm_num
    have hnsq : bilinFormNormSq (k x).toBilinForm = 3 / 4 := by
      rw [hEq, bilinFormNormSq_smul, bilinFormNormSq_inner, hrank]; norm_num
    rw [einsteinConstraintEnergy_def, scalarCurvature_flatClosedBall_eq_zero 2 x, htr, hnsq]
    norm_num
  have hdom : ∀ x, einsteinConstraintEnergy (𝓡∂ 3) (FlatClosedBall 2) k x -
      ‖einsteinConstraintMomentum (𝓡∂ 3) (FlatClosedBall 2) k x‖ = 3 / 4 := fun x ↦ by
    rw [hener x, hmom x, norm_zero, sub_zero]
  refine ⟨hub, fun x ↦ by rw [hmom x, hener x, norm_zero]; norm_num, ?_⟩
  rw [einsteinDominantIntegral]
  simp_rw [hdom]
  rw [integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def]
  exact mul_pos (TauCeti.riemannianTotalVolume_pos (I := 𝓡∂ 3) (M := FlatClosedBall 2))
    (by norm_num)

/-- **Positive apparent-horizon witness on `FlatClosedBall 2`**: for extrinsic curvature
`k = -g`, the closed boundary `∂(FlatClosedBall 2)` with its smooth `unitOutwardNormal` field
satisfies `H_ν + tr_S k = 2 - 2 = 0`. -/
theorem hasApparentHorizon_flatClosedBall_neg_metric :
    HasApparentHorizon (𝓡∂ 3) (FlatClosedBall 2)
      (fun x ↦ -metricBilinCLM (TangentSpace (𝓡∂ 3) x)) := by
  obtain ⟨x₀, hx₀⟩ := boundary_flatClosedBall_nonempty 2
  have _ : Nonempty ↥((𝓡∂ 3).boundary (FlatClosedBall 2)) := ⟨⟨x₀, hx₀⟩⟩
  have hι_imm := isIsometricImmersion_boundaryInclusion (n := 2) (M := FlatClosedBall 2)
    (r := ∞) (by simp) le_rfl
  have hι_emb : PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 2) (𝓡∂ 3) ∞
      (boundaryInclusion (n := 2) (M := FlatClosedBall 2)) := by
    rw [PaperLib.Geometry.Riemannian.isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding]
    exact ⟨hι_imm, IsEmbedding.subtypeVal⟩
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    EuclideanSpace ℝ (Fin 2), inferInstance, 𝓡 2,
    ↥((𝓡∂ 3).boundary (FlatClosedBall 2)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    boundaryInclusion (n := 2) (M := FlatClosedBall 2),
    fun y ↦ unitOutwardNormal y.2,
    finrank_euclideanSpace_fin, hι_emb, TauCeti.Manifold.contMDiff_unitOutwardNormal,
    fun y ↦ norm_unitOutwardNormal y.2,
    fun y v ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (unitOutwardNormal_mem_orthogonal_range_mfderiv y)
        _ ⟨v, rfl⟩,
    Or.inl fun y ↦ ?_⟩
  rw [scalarMeanCurvature_boundaryInclusion y, boundaryMeanCurvature_flatClosedBall y.2,
    show (fun x : FlatClosedBall 2 ↦ -metricBilinCLM (TangentSpace (𝓡∂ 3) x)) =
      fun x ↦ (-1 : ℝ) • metricBilinCLM (TangentSpace (𝓡∂ 3) x) from
      funext fun x ↦ (neg_one_smul ℝ _).symm,
    bilinFormPullbackTrace_const_smul_metric (𝓡 2) (𝓡∂ 3) (-1)
      (hinner := fun v w ↦ hι_imm.inner_mfderiv y v w),
    finrank_euclideanSpace_fin]
  norm_num

/-- **Exact Trapped-Surface inequality check on `FlatClosedBall 2` with `k = 0`**: both the energy
and momentum constraint densities vanish (`0 ≤ 1`), so the conjecture inequality holds for every
universal constant `C : ℝ`. -/
theorem trappedSurfaceConjecture_flatClosedBall_zero_ineq (C : ℝ) :
    C * einsteinDominantIntegral (𝓡∂ 3) (FlatClosedBall 2) (fun _ ↦ 0) ≤
      riemannianRadius (𝓡∂ 3) (FlatClosedBall 2) := by
  have hint : einsteinDominantIntegral (𝓡∂ 3) (FlatClosedBall 2) (fun _ ↦ 0) = 0 := by
    have hfun : (fun x : FlatClosedBall 2 ↦
        einsteinConstraintEnergy (𝓡∂ 3) (FlatClosedBall 2) (fun _ ↦ 0) x -
          ‖einsteinConstraintMomentum (𝓡∂ 3) (FlatClosedBall 2) (fun _ ↦ 0) x‖) =
        fun _ ↦ 0 := by
      ext x
      simp only [einsteinConstraintEnergy_zero, einsteinConstraintMomentum_zero,
        scalarCurvature_flatClosedBall_eq_zero, mul_zero, norm_zero, sub_zero]
    rw [einsteinDominantIntegral, hfun, integral_zero]
  rw [hint, mul_zero]
  exact riemannianRadius_nonneg (𝓡∂ 3)

end FlatBallWitnesses

end Lorentzian

end
