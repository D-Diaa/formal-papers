/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import PaperLib.Geometry.IndexTheory.ModelReduction
import PaperLib.Geometry.Riemannian.EuclideanSplitting
import PaperLib.Geometry.Riemannian.FlatRigidity
import PaperLib.Geometry.Riemannian.HodgeDecomposition
import PaperLib.Geometry.Riemannian.PositiveSpaceForm
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Flat Conformal Uniformization of Surfaces of Euler Characteristic Zero

This module proves that every closed connected oriented smooth Riemannian surface `(S, g)` of
Euler characteristic `0` (`TauCeti.deRhamEulerChar (𝓡 2) S = 0`) admits a smooth conformal factor
`φ : S → ℝ` solving `Δ_g φ = (1 / 2) Scal_g`, so that the conformally rescaled metric
`ĝ = e^(2φ) g` has vanishing scalar and Riemann curvature and lifts to a universal Riemannian
covering `pr : EuclideanSpace ℝ (Fin 2) → TauCeti.WithMetric ĝ`.

## Main results

* `PaperLib.Riemannian`
  `.exists_smooth_laplaceBeltrami_eq_half_scalarCurvature_of_deRhamEulerChar_eq_zero`:
  solvability of `Δ_g φ = (1 / 2) Scal_g` on a closed connected oriented surface of Euler
  characteristic `0`.
* `PaperLib.Riemannian.exists_euclidean_universalCover_of_deRhamEulerChar_eq_zero`: existence of a
  flat conformal metric `ĝ = e^(2φ) g` on `S` and a surjective covering local Riemannian isometry
  `pr : EuclideanSpace ℝ (Fin 2) → TauCeti.WithMetric ĝ` with `pr 0 = x₀`.

## References

* M. Berger, *A Panoramic View of Riemannian Geometry*, Springer-Verlag, Berlin, 2003.
* M. G. Katz, *Systolic Geometry and Topology*, Math. Surveys Monogr. 137, AMS, 2007.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, New York, 2012.
-/

public section

open CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti Topology

namespace PaperLib.Riemannian

universe u

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

/-- **Conformal flattening PDE on surfaces of Euler characteristic zero**: for every closed
connected oriented smooth Riemannian surface `(S, g)` with `TauCeti.deRhamEulerChar (𝓡 2) S = 0`,
there exists a smooth function `φ : S → ℝ` solving
`Manifold.laplaceBeltrami (𝓡 2) φ x = (1 / 2) * (leviCivitaConnection (𝓡 2) S).scalarCurvature x`.
-/
theorem exists_smooth_laplaceBeltrami_eq_half_scalarCurvature_of_deRhamEulerChar_eq_zero
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    [MeasurableSpace S] [BorelSpace S]
    [Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (hχ : TauCeti.deRhamEulerChar (𝓡 2) S = 0) :
    ∃ φ : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ ∧
      ∀ x : S, Manifold.laplaceBeltrami (𝓡 2) φ x =
        (1 / 2 : ℝ) * (leviCivitaConnection (𝓡 2) S).scalarCurvature x := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace S).toNonempty
  have hint_scal :
      ∫ x, (leviCivitaConnection (𝓡 2) S).scalarCurvature x ∂riemannianVolume (𝓡 2) S = 0 := by
    have hcgb := (TauCeti.atiyahSinger_hodge_gaussBonnet_chern_reduce
      (fun m _ M₀ _ _ _ _ _ _ _ _ _ _ o₀ k l hkl ↦
        ⟨TauCeti.finite_harmonicForms o₀ hkl,
          TauCeti.harmonicForms.toDeRhamCohomology_bijective o₀ hkl⟩)
      (fun r hr M₀ _ _ _ _ _ _ _ _ _ _ o₀ hdim ↦
        TauCeti.chernGaussBonnet_euclidean hr o₀ hdim) o).2 1 (by simp)
    rw [hχ, Int.cast_zero] at hcgb
    simp_rw [TauCeti.chernGaussBonnetDensity_one (I := 𝓡 2) (M := S) (by simp),
      div_eq_mul_inv, integral_mul_const] at hcgb
    have h4pi : (4 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact (mul_eq_zero.mp hcgb).resolve_right h4pi
  let η_fun : S → ℝ :=
    fun x ↦ -((1 / 2 : ℝ) * (leviCivitaConnection (𝓡 2) S).scalarCurvature x)
  have hη_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ η_fun :=
    (contMDiff_const.mul (leviCivitaConnection (𝓡 2) S).contMDiff_scalarCurvature).neg
  let η : SmoothForm (𝓡 2) S ℝ 0 :=
    ⟨RoughForm.ofFunction (𝓡 2) η_fun,
      (isSmoothForm_ofFunction_iff.mpr hη_smooth).mem_smoothBundleForms⟩
  have hsol : ∃ α : SmoothForm (𝓡 2) S ℝ 0,
      SmoothForm.hodgeLaplacian o (by decide : 0 + 2 = 2) α = η := by
    rw [TauCeti.exists_hodgeLaplacian_eq_iff_forall_integralTopForm_inner_eq_zero o
      (by decide : 0 + 2 = 2) η]
    intro h hh
    have hh_cl : h ∈ closedForms (𝓡 2) S 0 :=
      harmonicForms_le_closedForms o (by decide : 0 + 2 = 2) hh
    have hh_lc : IsLocallyConstant fun x : S ↦ h.1 x 0 :=
      (mem_closedForms_zero_iff (𝓡 2) h).mp hh_cl
    let c : ℝ := h.1 x₀ 0
    have hh_const : ∀ x : S, h.1 x 0 = c := fun x ↦
      hh_lc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)
    have hinner_pt : ∀ x : S,
        alternatingFormInner (TangentSpace (𝓡 2) x) 0 (η.1 x) (h.1 x) =
          (-(1 / 2 * c)) * (leviCivitaConnection (𝓡 2) S).scalarCurvature x := by
      intro x
      let ob := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)
      rw [TauCeti.alternatingFormInner_eq_sum ob]
      let s₀ : powersetCard (Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x))) 0 :=
        ⟨∅, by simp [powersetCard]⟩
      have _ : Subsingleton (powersetCard (Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x))) 0) :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha := a.2
          have hb := b.2
          simp only [powersetCard] at ha hb
          exact (Finset.card_eq_zero.mp ha).trans (Finset.card_eq_zero.mp hb).symm)⟩
      rw [Fintype.sum_subsingleton _ s₀]
      have hv0 : (ob ∘ powersetCard.ofFinEmbEquiv.symm s₀) = 0 := Subsingleton.elim _ 0
      rw [hv0]
      have hη0 : η.1 x 0 = η_fun x := by simp [η, RoughForm.ofFunction_apply]
      rw [hη0, hh_const x]
      dsimp only [η_fun]
      ring
    simp_rw [hinner_pt]
    rw [TauCeti.BandoMabuchi.integralTopForm_smul_riemannianVolumeForm,
      integral_const_mul, hint_scal, mul_zero]
    exact (contMDiff_const.mul (leviCivitaConnection (𝓡 2) S).contMDiff_scalarCurvature).continuous
  obtain ⟨α, hα⟩ := hsol
  let φ : S → ℝ := fun x ↦ α.1 x 0
  have hα_eq : α.1 = RoughForm.ofFunction (𝓡 2) φ := RoughForm.eq_ofFunction α.1
  have hφ_smooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ :=
    isSmoothForm_ofFunction_iff.mp (hα_eq ▸ α.isSmoothForm)
  refine ⟨φ, hφ_smooth, fun x ↦ ?_⟩
  have hlap := SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o
    (by decide : 0 + 2 = 2) α
  have h1 : (SmoothForm.hodgeLaplacian o (by decide : 0 + 2 = 2) α).1 x 0 = η.1 x 0 := by
    rw [hα]
  rw [hlap, RoughForm.ofFunction_apply, Pi.neg_apply] at h1
  have hη0 : η.1 x 0 = -((1 / 2 : ℝ) * (leviCivitaConnection (𝓡 2) S).scalarCurvature x) := by
    simp [η, η_fun, RoughForm.ofFunction_apply]
  dsimp only [φ]
  linarith

private lemma exists_riemannianIsometry_euclideanSpace_two_of_simplyConnected_flat
    {M' : Type*} [MetricSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']
    [ConnectedSpace M'] [SimplyConnectedSpace M'] [IsManifold (𝓡 2) ∞ M']
    [Bundle.RiemannianBundle (fun x' : M' ↦ TangentSpace (𝓡 2) x')]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x' : M' ↦ TangentSpace (𝓡 2) x')]
    [IsRiemannianManifold (𝓡 2) M'] [CompleteSpace M']
    (hflat : ∀ x' : M', (leviCivitaConnection (𝓡 2) M').curvatureTensor x' = 0) :
    Nonempty (RiemannianIsometry (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) M') := by
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 0 + 2 := by simp
  have htop : IsParallelSubbundle (𝓡 2)
      (fun x' : M' ↦ (⊤ : Submodule ℝ (TangentSpace (𝓡 2) x'))) 2 := by
    intro x
    obtain ⟨U₀, hU₀_open, hxU₀, u, hfr, horth⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
        (V := TangentSpace (𝓡 2)) (n := ∞) x
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x).mem_iff.mp
      (hU₀_open.mem_nhds hxU₀)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp ρ.eventuallyEq_one
    let e2 : Fin 2 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      finCongr (by simp)
    refine ⟨U, fun i y ↦ ((ρ : M' → ℝ) • u (e2 i)) y, hU_open, hxU, fun i ↦ ?_, fun y hy ↦ ?_⟩
    · intro z
      by_cases hz : z ∈ U₀
      · exact (ρ.contMDiff z).smul_section
          ((hfr.contMDiffOn (e2 i)).contMDiffAt (hU₀_open.mem_nhds hz))
      · have hnot : z ∉ tsupport (ρ : M' → ℝ) := fun hmem ↦ hz (hρ hmem)
        have hzero_nhds :
            (fun y ↦ Bundle.TotalSpace.mk' Euc2 y (((ρ : M' → ℝ) • u (e2 i)) y)) =ᶠ[𝓝 z]
              fun y ↦ Bundle.TotalSpace.mk' Euc2 y
                ((0 : Cₛ^∞⟮𝓡 2; Euc2, TangentSpace (𝓡 2)⟯) y) := by
          filter_upwards [(isClosed_tsupport (f := (ρ : M' → ℝ))).isOpen_compl.mem_nhds hnot]
            with y hy
          have hρy : (ρ : M' → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hρy]
        have h0_cont :
            ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Euc2)) ∞
              (fun y ↦ Bundle.TotalSpace.mk' Euc2 y
                ((0 : Cₛ^∞⟮𝓡 2; Euc2, TangentSpace (𝓡 2)⟯) y)) z :=
          (0 : Cₛ^∞⟮𝓡 2; Euc2, TangentSpace (𝓡 2)⟯).contMDiff.contMDiffAt
        exact h0_cont.congr_of_eventuallyEq hzero_nhds
    · have hρy : ρ y = 1 := hU_sub hy
      have hyU₀ : y ∈ U₀ := hρ (subset_closure (by simp [hρy]))
      have hvec : ∀ i : Fin 2, ((ρ : M' → ℝ) • u (e2 i)) y = u (e2 i) y := fun i ↦ by
        simp [hρy]
      have hframe_eq : (fun i : Fin 2 ↦ ((ρ : M' → ℝ) • u (e2 i)) y) = fun i ↦ u (e2 i) y :=
        funext hvec
      refine ⟨by
          rw [hframe_eq]
          exact ⟨fun i ↦ (horth y hyU₀).1 (e2 i),
            fun i j hij ↦ (horth y hyU₀).2 (e2.injective.ne hij)⟩,
        le_antisymm le_top ?_, fun _ _ ↦ Submodule.mem_top⟩
      have hrange : Set.range (fun i : Fin 2 ↦ ((ρ : M' → ℝ) • u (e2 i)) y) =
          Set.range (fun j ↦ u j y) := by
        ext v; simp only [hvec, mem_range]; exact e2.exists_congr_left
      rw [hrange]
      exact hfr.generating hyU₀
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, -⟩ :=
    exists_euclidean_prod_isometry_of_isParallelSubbundle_flat (I := 𝓡 2) (M := M')
      (n := 0) (m := 2) hdim' htop (fun x' u w v _ ↦ by simp [hflat x'])
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hN_open_sing : ∀ y : N, IsOpen ({y} : Set N) := fun y ↦ by
    have hsrc_eq : (chartAt (EuclideanSpace ℝ (Fin 0)) y).source = {y} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [mem_singleton_iff.mp hz]; exact mem_chart_source _ y⟩
      rw [mem_singleton_iff]
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).injOn hz (mem_chart_source _ y)
        (Subsingleton.elim _ _)
    rw [← hsrc_eq]; exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).open_source
  have hy₀_univ : ({y₀} : Set N) = univ :=
    (isClopen_iff.mp ⟨isClosed_singleton, hN_open_sing y₀⟩).resolve_left
      (singleton_nonempty y₀).ne_empty
  have hN_eq : ∀ y : N, y = y₀ := fun y ↦ mem_singleton_iff.mp (hy₀_univ.symm ▸ mem_univ y)
  let Ψ₀ : RiemannianIsometry (𝓡 2) ((𝓡 2).prod (𝓡 0))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2) × N) :=
    { toEquiv :=
        { toFun := fun z ↦ (z, y₀), invFun := Prod.fst
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (hN_eq y).symm }
      contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
      contMDiff_invFun := contMDiff_fst
      inner_mfderiv' := fun z v w ↦ by
        change inner ℝ (mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 0)) (fun x : Euc2 ↦ (x, y₀)) z v)
          (mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 0)) (fun x : Euc2 ↦ (x, y₀)) z w) = inner ℝ v w
        have hid : HasMFDerivAt (𝓡 2) (𝓡 2) (fun x : Euc2 ↦ x) z
            (ContinuousLinearMap.id ℝ Euc2) := hasMFDerivAt_id z
        have hc : HasMFDerivAt (𝓡 2) (𝓡 0) (fun _ : Euc2 ↦ y₀) z
            (0 : TangentSpace (𝓡 2) z →L[ℝ] TangentSpace (𝓡 0) y₀) :=
          hasMFDerivAt_const y₀ z
        rw [(hid.prodMk hc).mfderiv, inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓡 0) (z, y₀),
          tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
        change inner ℝ v w +
          inner ℝ (0 : TangentSpace (𝓡 0) y₀) (0 : TangentSpace (𝓡 0) y₀) = inner ℝ v w
        simp }
  exact ⟨Ψ₀.trans Φ⟩

private lemma riemannianBundle_ofIsContMDiff_eq
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    (b : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x))
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)] :
    (⟨(Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
      (V := fun x : S ↦ TangentSpace (𝓡 2) x)).toRiemannianMetric⟩ :
      Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)) = b := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : S ↦ TangentSpace (𝓡 2) x)
  have h_inn : ∀ (x : S) (v w : TangentSpace (𝓡 2) x),
      g.toRiemannianMetric.inner x v w = b.g.inner x v w := fun x v w ↦
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
      (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2)) x v w
  cases h_m : g.toRiemannianMetric with
  | mk inn₁ symm₁ pos₁ cont₁ bdd₁ =>
    cases b with
    | mk g₀ =>
      cases g₀ with
      | mk inn₂ symm₂ pos₂ cont₂ bdd₂ =>
        congr 1
        have h_eq : inn₁ = inn₂ := by
          funext x
          ext v w
          have h := h_inn x v w
          rw [h_m] at h
          exact h
        subst h_eq
        rfl

private lemma laplaceBeltrami_congr_bundle
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    {b₁ b₂ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)}
    (hb : b₁ = b₂) (φ : S → ℝ) (x : S) {hc₁ hc₂} :
    (@Manifold.laplaceBeltrami _ _ _ _ _ _ (𝓡 2) S _ _ _ b₁ hc₁ φ x) =
      (@Manifold.laplaceBeltrami _ _ _ _ _ _ (𝓡 2) S _ _ _ b₂ hc₂ φ x) := by
  subst hb
  congr 1

private lemma scalarCurvature_congr_bundle
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [T2Space S] [IsManifold (𝓡 2) ∞ S]
    {b₁ b₂ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)}
    (hb : b₁ = b₂) (x : S) {hc₁ hc₂ hd₁ hd₂} :
    (@scalarCurvature _ _ _ _ _ _ (𝓡 2) S _ _ _ _ b₁
      (@leviCivitaConnection _ _ _ _ _ (𝓡 2) S _ _ _ b₁ hc₁ _) hd₁ x) =
    (@scalarCurvature _ _ _ _ _ _ (𝓡 2) S _ _ _ _ b₂
      (@leviCivitaConnection _ _ _ _ _ (𝓡 2) S _ _ _ b₂ hc₂ _) hd₂ x) := by
  subst hb
  congr 1

private lemma curvatureTensor_rescale_exp_base_eq_zero
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [T2Space S] [IsManifold (𝓡 2) ∞ S]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    {φ : S → ℝ} (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ)
    (hlap : ∀ x : S,
      let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun y : S ↦ TangentSpace (𝓡 2) y) := Bundle.instIsContMDiffRiemannianBundle g
      Manifold.laplaceBeltrami (𝓡 2) φ x = (1 / 2 : ℝ) * g.scalarCurvature x)
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    (hĝ : ĝ = g.rescale (fun x ↦ Real.exp (2 * φ x))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)) fun _ ↦ Real.exp_pos _)
    (x : S) :
    let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 2) y) := ⟨ĝ.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : S ↦ TangentSpace (𝓡 2) y) := Bundle.instIsContMDiffRiemannianBundle ĝ
    (leviCivitaConnection (𝓡 2) S).curvatureTensor x = 0 := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  let f : S → ℝ := fun y ↦ Real.exp (2 * φ y)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)
  have hf_pos : ∀ y : S, 0 < f y := fun _ ↦ Real.exp_pos _
  have hscal_ĝ : ∀ y : S, ĝ.scalarCurvature y = 0 := by
    intro y
    rw [hĝ, Bundle.ContMDiffRiemannianMetric.scalarCurvature_rescale_eq_iff_of_finrank_eq_two
      g (by simp) hf hf_pos (fun _ ↦ rfl) 0 y, zero_div, zero_mul, hlap y]
    ring
  let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 2) y) := ⟨ĝ.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun y : S ↦ TangentSpace (𝓡 2) y) := Bundle.instIsContMDiffRiemannianBundle ĝ
  have hK_zero : (leviCivitaConnection (𝓡 2) S).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) 0 :=
    TauCeti.Manifold.hasConstantSectionalCurvature_of_finrank_eq_two_of_scalarCurvature_eq
      (by simp) fun y ↦ by
        have hs : (leviCivitaConnection (𝓡 2) S).scalarCurvature y = ĝ.scalarCurvature y :=
          (Bundle.ContMDiffRiemannianMetric.scalarCurvature_def ĝ y).symm
        rw [hs, hscal_ĝ y, mul_zero]
  ext w u v
  simpa using (hK_zero.hasSectionalCurvatureAt x).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero (𝓡 2)) (w := w) (u := u) (v := v)

private lemma curvatureTensor_withMetric_eq_zero
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [T2Space S] [IsManifold (𝓡 2) ∞ S]
    (ĝ : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x))
    [T2Space (TauCeti.WithMetric ĝ)]
    (hflat_ĝ : ∀ y : S,
      let _ : Bundle.RiemannianBundle (fun z : S ↦ TangentSpace (𝓡 2) z) := ⟨ĝ.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun z : S ↦ TangentSpace (𝓡 2) z) := Bundle.instIsContMDiffRiemannianBundle ĝ
      (leviCivitaConnection (𝓡 2) S).curvatureTensor y = 0)
    (x : TauCeti.WithMetric ĝ) :
    (leviCivitaConnection (𝓡 2) (TauCeti.WithMetric ĝ)).curvatureTensor x = 0 := by
  let _ : Bundle.RiemannianBundle (fun y : S ↦ TangentSpace (𝓡 2) y) := ⟨ĝ.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun y : S ↦ TangentSpace (𝓡 2) y) := Bundle.instIsContMDiffRiemannianBundle ĝ
  have hloc_of : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2)
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric ĝ → S) :=
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun y ↦
        ⟨ContinuousLinearEquiv.refl ℝ _, by rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; rfl⟩
      inner_mfderiv := fun y v w ↦ by
        rw [TauCeti.WithMetric.inner_def]
        rfl }
  ext u w v
  have hcurv := hloc_of.mfderiv_curvatureTensor x u w v
  rw [hflat_ĝ x.ofWithMetric] at hcurv
  simp only [LinearMap.zero_apply] at hcurv
  apply hloc_of.mfderiv_injective x
  rw [hcurv]
  simp only [LinearMap.zero_apply, map_zero]

private lemma exists_euclidean_universalCover_of_flat_compact
    {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
    [CompactSpace S₀] [T2Space S₀] [ConnectedSpace S₀] [IsManifold (𝓡 2) ∞ S₀]
    [Bundle.RiemannianBundle (fun x : S₀ ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S₀ ↦ TangentSpace (𝓡 2) x)]
    (hflat_S₀ : ∀ x : S₀, (leviCivitaConnection (𝓡 2) S₀).curvatureTensor x = 0) :
    ∃ (x₀ : S₀) (pr : EuclideanSpace ℝ (Fin 2) → S₀),
      IsCoveringMap pr ∧ Surjective pr ∧ IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr ∧
        pr 0 = x₀ := by
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace S₀).toNonempty
  obtain ⟨S', _, _, _, _, _, _, _, _, _, p, hp_cov, hp_surj, hp_loc, hp_comp⟩ :=
    TauCeti.Manifold.exists_universalCover_localRiemannianIsometry_of_topological
      (I := 𝓡 2) (M := S₀)
  have _ : CompleteSpace S' :=
    hp_comp fun x ↦ Manifold.isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) x
  have hflat_S' : ∀ x' : S', (leviCivitaConnection (𝓡 2) S').curvatureTensor x' = 0 := fun x' ↦ by
    ext u w v
    have hcurv := hp_loc.mfderiv_curvatureTensor x' u w v
    rw [hflat_S₀ (p x')] at hcurv
    simp only [LinearMap.zero_apply] at hcurv
    apply hp_loc.mfderiv_injective x'
    rw [hcurv]
    simp only [LinearMap.zero_apply, map_zero]
  obtain ⟨Ψ⟩ := exists_riemannianIsometry_euclideanSpace_two_of_simplyConnected_flat hflat_S'
  let pr₁ : Euc2 → S₀ := p ∘ Ψ
  have hpr₁_cov : IsCoveringMap pr₁ := hp_cov.comp_homeomorph Ψ.toDiffeomorph.toHomeomorph
  have hpr₁_surj : Surjective pr₁ := hp_surj.comp (EquivLike.surjective Ψ)
  have hpr₁_loc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr₁ :=
    hp_loc.comp Ψ.isLocalRiemannianIsometry
  obtain ⟨z₀, hz₀⟩ := hpr₁_surj x₀
  let τ₀ : RiemannianIsometry (𝓡 2) (𝓡 2) Euc2 Euc2 :=
    { toEquiv := Equiv.addLeft z₀
      contMDiff_toFun := contMDiff_const.add contMDiff_id
      contMDiff_invFun := contMDiff_const.add contMDiff_id
      inner_mfderiv' := fun z v w ↦ by
        have hmd : mfderiv (𝓡 2) (𝓡 2) (fun x : Euc2 ↦ z₀ + x) z =
            ContinuousLinearMap.id ℝ Euc2 :=
          HasFDerivAt.hasMFDerivAt ((hasFDerivAt_id z).const_add z₀ :
            HasFDerivAt (fun x : Euc2 ↦ z₀ + x) (ContinuousLinearMap.id ℝ Euc2) z) |>.mfderiv
        change inner ℝ (mfderiv (𝓡 2) (𝓡 2) (fun x : Euc2 ↦ z₀ + x) z v)
          (mfderiv (𝓡 2) (𝓡 2) (fun x : Euc2 ↦ z₀ + x) z w) = inner ℝ v w
        rw [hmd]
        rfl }
  refine ⟨x₀, pr₁ ∘ τ₀, hpr₁_cov.comp_homeomorph τ₀.toDiffeomorph.toHomeomorph,
    hpr₁_surj.comp (EquivLike.surjective τ₀), hpr₁_loc.comp τ₀.isLocalRiemannianIsometry, ?_⟩
  change pr₁ (z₀ + 0) = x₀
  rw [add_zero, hz₀]

/-- **Flat conformal uniformization**: every closed connected oriented smooth Riemannian surface
`(S, g)` with `TauCeti.deRhamEulerChar (𝓡 2) S = 0` admits a smooth function `φ : S → ℝ` such that
for `ĝ = e^(2φ) g` there exist a basepoint `x₀ : TauCeti.WithMetric ĝ` and a surjective covering
local Riemannian isometry `pr : EuclideanSpace ℝ (Fin 2) → TauCeti.WithMetric ĝ` with `pr 0 = x₀`.
-/
theorem exists_euclidean_universalCover_of_deRhamEulerChar_eq_zero
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡 2) ∞ S]
    [MeasurableSpace S] [BorelSpace S]
    [b₀ : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [hc₀ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    (hχ : TauCeti.deRhamEulerChar (𝓡 2) S = 0) :
    ∃ (φ : S → ℝ) (hφ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ),
      let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
        (V := fun x : S ↦ TangentSpace (𝓡 2) x)
      let ĝ := g.rescale (fun x ↦ Real.exp (2 * φ x))
        (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)) fun _ ↦ Real.exp_pos _
      ∃ (x₀ : TauCeti.WithMetric ĝ) (pr : EuclideanSpace ℝ (Fin 2) → TauCeti.WithMetric ĝ),
        IsCoveringMap pr ∧ Surjective pr ∧ IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) pr ∧
          pr 0 = x₀ := by
  have _ : BoundarylessManifold (𝓡 2) S := inferInstance
  obtain ⟨φ, hφ, hlap⟩ :=
    exists_smooth_laplaceBeltrami_eq_half_scalarCurvature_of_deRhamEulerChar_eq_zero o hχ
  refine ⟨φ, hφ, ?_⟩
  dsimp only
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓡 2) (n := ∞) (F := EuclideanSpace ℝ (Fin 2))
    (V := fun x : S ↦ TangentSpace (𝓡 2) x)
  let ĝ := g.rescale (fun x ↦ Real.exp (2 * φ x))
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hφ)) fun _ ↦ Real.exp_pos _
  let S₀ := TauCeti.WithMetric ĝ
  have _ : ConnectedSpace S₀ :=
    (TauCeti.WithMetric.homeomorph ĝ).symm.surjective.connectedSpace
      (TauCeti.WithMetric.homeomorph ĝ).symm.continuous
  have _ : T2Space S₀ := (TauCeti.WithMetric.homeomorph ĝ).isEmbedding.t2Space
  have hg_bundle : (⟨g.toRiemannianMetric⟩ :
      Bundle.RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)) = b₀ :=
    riemannianBundle_ofIsContMDiff_eq b₀
  have hlap_g : ∀ y : S,
      let _ : Bundle.RiemannianBundle (fun z : S ↦ TangentSpace (𝓡 2) z) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun z : S ↦ TangentSpace (𝓡 2) z) := Bundle.instIsContMDiffRiemannianBundle g
      Manifold.laplaceBeltrami (𝓡 2) φ y = (1 / 2 : ℝ) * g.scalarCurvature y := by
    intro y
    dsimp only
    rw [Bundle.ContMDiffRiemannianMetric.scalarCurvature_def g y,
      laplaceBeltrami_congr_bundle hg_bundle φ y,
      scalarCurvature_congr_bundle hg_bundle y]
    exact hlap y
  have hflat_S₀ : ∀ x : S₀, (leviCivitaConnection (𝓡 2) S₀).curvatureTensor x = 0 :=
    curvatureTensor_withMetric_eq_zero ĝ
      (curvatureTensor_rescale_exp_base_eq_zero g hφ hlap_g ĝ rfl)
  exact exists_euclidean_universalCover_of_flat_compact hflat_S₀

end PaperLib.Riemannian
