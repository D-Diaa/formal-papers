/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.AffineConnection.Jacobi
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.SignatureSplitting
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import TauCeti.Geometry.Manifold.MFDeriv.Variation

import PaperLib.Geometry.PseudoRiemannian.Curvature
import PaperLib.Geometry.Riemannian.IndexForm
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.PrescribedValue
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Pseudo-Riemannian Energy, First and Second Variation, and Geodesic Index Form

Energy functional, first variation formula, geodesic index form, integration by parts against the
Jacobi operator, and second variation of energy for smooth pseudo-Riemannian metrics
`TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

* `PaperLib.PseudoRiemannian.pseudoEnergy`,
  `PaperLib.PseudoRiemannian.hasDerivAt_pseudoEnergy`,
  `PaperLib.PseudoRiemannian.hasDerivAt_pseudoEnergy_of_isFixedEndpointVariation`.
* `PaperLib.PseudoRiemannian.pseudoGeodesicIndexForm`,
  `PaperLib.PseudoRiemannian.pseudoGeodesicIndexForm_eq_sub_integral_jacobi`,
  `PaperLib.PseudoRiemannian.pseudoGeodesicIndexForm_jacobi_eq_zero_of_eq_zero`,
  `PaperLib.PseudoRiemannian.hasDerivAt_deriv_pseudoEnergy`,
  `PaperLib.PseudoRiemannian.hasDerivAt_deriv_pseudoEnergy_of_isPseudoGeodesicCurveOn`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace PaperLib.LorentzianSpacetime

section PseudoIndexHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiffOn_metric_sectionAlong
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {n : ℕ∞} {γ : ℝ → M} {V₁ V₂ : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (h₁ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) s)
    (h₂ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (fun t ↦ g (γ t) (V₁ t) (V₂ t)) s := fun t ht ↦
  let hg := (g.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt
    |>.comp_contMDiffWithinAt t (contMDiffWithinAt_totalSpace_iff.mp (h₁ t ht)).1
  (contMDiffWithinAt_totalSpace_iff.mp
    (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      hg (h₁ t ht) (h₂ t ht))).2

private theorem continuousOn_metric_sectionAlong
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {V₁ V₂ : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (h₁ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) s)
    (h₂ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) s) :
    ContinuousOn (fun t ↦ g (γ t) (V₁ t) (V₂ t)) s :=
  contMDiffOn_zero_iff.mp (contMDiffOn_metric_sectionAlong g (n := 0)
    (contMDiffOn_zero_iff.mpr h₁) (contMDiffOn_zero_iff.mpr h₂))

private def mfderivPair (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (F : ℝ → ℝ → M) (u v z : ℝ × ℝ) : ℝ :=
  g (F z.1 z.2)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ F p.1 p.2) z u)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ F p.1 p.2) z v)

private theorem contDiffOn_mfderivPair (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F : ℝ → ℝ → M} {U : Set (ℝ × ℝ)} {m : ℕ∞} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) U)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hU : IsOpen U) (u v : ℝ × ℝ) :
    ContDiffOn ℝ m (mfderivPair g F u v) U := by
  rw [← contMDiffOn_iff_contDiffOn]; intro z hz
  have hf₁ := hf.contMDiffOn_totalSpaceMk_mfderiv_apply hmn hU u z hz
  have hf₂ := hf.contMDiffOn_totalSpaceMk_mfderiv_apply hmn hU v z hz
  have hg := (g.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt
    |>.comp_contMDiffWithinAt z (contMDiffWithinAt_totalSpace_iff.mp hf₁).1
  exact (contMDiffWithinAt_totalSpace_iff.mp
    (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hg hf₁ hf₂)).2

private theorem apply_eq_of_totalSpace_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x y : M} {u₁ u₂ : TangentSpace I x} {v₁ v₂ : TangentSpace I y}
    (h₁ : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y v₁)
    (h₂ : TotalSpace.mk' E x u₂ = TotalSpace.mk' E y v₂) :
    g x u₁ u₂ = g y v₁ v₂ := by
  cases congrArg TotalSpace.proj h₁; rw [TotalSpace.mk_inj.mp h₁, TotalSpace.mk_inj.mp h₂]

private theorem contMDiffAt_curveVelocity_fst {F : ℝ → ℝ → M} {s t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (curveVelocity I (fun q ↦ F q z.2) z.1))
      (s, t) :=
  let sw (m : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  ((hf.comp (t, s) (sw 3).contMDiffAt).contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a)
    (m := 2) (by norm_num)).comp (s, t) (sw 2).contMDiffAt

private theorem contMDiffOn_variationField {F : ℝ → ℝ → M} {W : Set ℝ}
    (hF : ∀ r ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (variationField I F r)) W := fun r hr ↦
  ((contMDiffAt_curveVelocity_fst (hF r hr)).comp r
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) (0 : ℝ))).contMDiffAt
    |>.contMDiffWithinAt (s := W)).congr_of_eventuallyEq
    (.of_forall fun q ↦ by simp [variationField_apply]) (by simp [variationField_apply])

private theorem not_uniqueDiffWithinAt_singleton (a : ℝ) :
    ¬ UniqueDiffWithinAt ℝ ({a} : Set ℝ) a := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]; simp

section FiniteDimHelpers

variable [FiniteDimensional ℝ E]

private theorem apply_curvatureTensor_eq_of_totalSpace_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x y : M} {u₁ v₁ w₁ z₁ : TangentSpace I x} {u₂ v₂ w₂ z₂ : TangentSpace I y}
    (hu : TotalSpace.mk' E x u₁ = TotalSpace.mk' E y u₂)
    (hv : TotalSpace.mk' E x v₁ = TotalSpace.mk' E y v₂)
    (hw : TotalSpace.mk' E x w₁ = TotalSpace.mk' E y w₂)
    (hz : TotalSpace.mk' E x z₁ = TotalSpace.mk' E y z₂) :
    g x (g.leviCivitaConnection.curvatureTensor x u₁ v₁ w₁) z₁ =
      g y (g.leviCivitaConnection.curvatureTensor y u₂ v₂ w₂) z₂ := by
  cases congrArg TotalSpace.proj hu
  rw [TotalSpace.mk_inj.mp hu, TotalSpace.mk_inj.mp hv,
    TotalSpace.mk_inj.mp hw, TotalSpace.mk_inj.mp hz]

private theorem contMDiffOn_alongCurveWithin_lc [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {n : ℕ∞}
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ((n : ℕ∞ω) + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurveWithin g.leviCivitaConnection γ V s r)) s := by
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (n + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivative g.leviCivitaConnection n :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
      (WithTop.coe_le_coe.mpr le_top)
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := n) g.leviCivitaConnection γ V
    (fun x ↦ CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := n)
      g.leviCivitaConnection (trivializationAt E (TangentSpace I) x).open_baseSet) hs hV

private theorem contMDiffOn_curvatureTensor_lc [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {n : ℕ∞}
    {γ : ℝ → M} {U V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (U t)) s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t)
        (g.leviCivitaConnection.curvatureTensor (γ t) (U t) (V t) (W t))) s := fun t ht ↦ by
  let cov := g.leviCivitaConnection
  have : ContMDiffCovariantDerivative cov ∞ :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E (TangentSpace I) (γ t)
  let b := finBasis ℝ E
  have hbase : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  obtain ⟨X, hX, hX_eq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hbase
  have hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) I n γ s t := (contMDiffWithinAt_totalSpace_iff.mp (hU t ht)).1
  have hcoord : ∀ {Z : ∀ r, TangentSpace I (γ r)},
      ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent n (fun r ↦ TotalSpace.mk' E (γ r) (Z r)) s t →
      ∀ i, ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n
        (fun r ↦ b.coord i (sectionCoord ℝ (F := E) γ Z (γ t) r)) s t := fun {Z} hZ i ↦
    contMDiffWithinAt_iff_contDiffWithinAt.mpr <|
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contDiffAt.comp_contDiffWithinAt t
        ((contDiffWithinAt_sectionCoord_iff (n := n) γ Z hγ hbase).mpr hZ)
  let cU i r := b.coord i (sectionCoord ℝ (F := E) γ U (γ t) r)
  let cV j r := b.coord j (sectionCoord ℝ (F := E) γ V (γ t) r)
  let cW k r := b.coord k (sectionCoord ℝ (F := E) γ W (γ t) r)
  let idx := Fin (Module.finrank ℝ E)
  let S : idx × idx × idx → ∀ r, TangentSpace I (γ r) := fun p r ↦
    (cU p.1 r * cV p.2.1 r * cW p.2.2 r) •
      cov.curvatureOperator (X p.1) (X p.2.1) (X p.2.2) (γ r)
  have hS : ContMDiffWithinAt 𝓘(ℝ, ℝ) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r) (∑ p : idx × idx × idx, S p r)) s t :=
    ContMDiffWithinAt.sum_sectionAlong Finset.univ S hγ fun p _ ↦
      (((hcoord (hU t ht) p.1).mul (hcoord (hV t ht) p.2.1)).mul
        (hcoord (hW t ht) p.2.2)).smul_totalSpace
        (((cov.contMDiff_curvatureOperator (hX p.1) (hX p.2.1) (hX p.2.2)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp_contMDiffWithinAt t hγ)
  have hev : (fun r ↦ TotalSpace.mk' E (γ r) (cov.curvatureTensor (γ r) (U r) (V r) (W r)))
      =ᶠ[𝓝[s] t] fun r ↦ TotalSpace.mk' E (γ r) (∑ p : idx × idx × idx, S p r) := by
    filter_upwards [hγ.continuousWithinAt.eventually
      (Filter.inter_mem (e.open_baseSet.mem_nhds hbase) (eventually_all.mpr hX_eq))] with
      r ⟨hr_base, hr_X⟩
    congr 1
    have hrep : ∀ Z : ∀ q, TangentSpace I (γ q),
        Z r = ∑ i, b.coord i (sectionCoord ℝ (F := E) γ Z (γ t) r) • X i (γ r) := fun Z ↦ by
      simpa only [sectionCoord_apply, hr_X, Basis.coord_apply] using
        b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hr_base (Z r)
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [hrep U]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrep V]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrep W]; simp only [map_sum, map_smul, Finset.smul_sum,
      cov.curvatureTensor_apply (γ r) (hX _) (hX _) (hX _), S, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  exact hS.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)

private theorem contMDiffOn_zero_pseudoJacobiOp [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t)
        (alongCurveWithin g.leviCivitaConnection γ
            (alongCurveWithin g.leviCivitaConnection γ V s) s t +
          g.leviCivitaConnection.curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t))) s :=
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)) s :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num) hs.uniqueMDiffOn).congr
      fun t _ ↦ (curveVelocityLiftWithin_apply γ s t).symm
  (contMDiffOn_alongCurveWithin_lc g (n := 0) hs
    (contMDiffOn_alongCurveWithin_lc g (n := 1) hs hV)).add_sectionAlong
    ((contMDiffOn_curvatureTensor_lc g (hV.of_le (by norm_num)) hvel hvel).of_le (by norm_num))

private theorem intervalIntegrable_pseudoIndexForm_integrand [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≠ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc a b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (uIcc a b)) :
    IntervalIntegrable (fun t ↦
      g (γ t) (alongCurveWithin g.leviCivitaConnection γ V (uIcc a b) t)
          (alongCurveWithin g.leviCivitaConnection γ W (uIcc a b) t) -
        g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t))
      volume a b :=
  have hu := uniqueDiffOn_Icc (inf_lt_sup.mpr hab)
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (uIcc a b) t)) (uIcc a b) :=
    (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by norm_num) hu.uniqueMDiffOn).congr
      fun t _ ↦ (curveVelocityLiftWithin_apply γ (uIcc a b) t).symm
  ((continuousOn_metric_sectionAlong g
    (contMDiffOn_alongCurveWithin_lc g (n := 0) hu hV).continuousOn
    (contMDiffOn_alongCurveWithin_lc g (n := 0) hu hW).continuousOn).sub
    (continuousOn_metric_sectionAlong g
      (contMDiffOn_curvatureTensor_lc g (hV.of_le (by norm_num)) hvel hvel).continuousOn
      hW.continuousOn)).intervalIntegrable

private theorem hasDerivAt_apply_curveVelocity_fst_at
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {s₀ t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s₀, t)) :
    HasDerivAt (fun s ↦ g (F s t) (curveVelocity I (F s) t) (curveVelocity I (F s) t))
      (2 * g (F s₀ t)
        (alongCurve g.leviCivitaConnection (F s₀)
          (fun r ↦ curveVelocity I (fun q ↦ F q r) s₀) t)
        (curveVelocity I (F s₀) t)) s₀ := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hPcoord := hf.differentiableAt_sectionCoord_curveVelocity_snd
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F s₀ t))
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ F q t) s₀ :=
    (hf.comp s₀ (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt)
      |>.mdifferentiableAt two_ne_zero
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivAt_apply_alongCurve hcurve hPcoord hPcoord
  have htor : g.leviCivitaConnection.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hswap := alongCurve_curveVelocity_comm g.leviCivitaConnection htor (f := F) (u := s₀)
    (v := t) (hf.of_le (by simp))
  rw [← hswap, g.apply_comm (F s₀ t) (curveVelocity I (F s₀) t), ← two_mul] at hprod; exact hprod

private theorem hasDerivAt_apply_variationField_curveVelocity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun r ↦ g (F 0 r) (variationField I F r) (curveVelocity I (F 0) r))
      (g (F 0 t) (alongCurve g.leviCivitaConnection (F 0) (variationField I F) t)
          (curveVelocity I (F 0) t) +
        g (F 0 t) (variationField I F t) (acceleration g.leviCivitaConnection (F 0) t)) t := by
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (F 0) t :=
    hf.comp t (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) (0 : ℝ))).contMDiffAt
  obtain ⟨u, hu, hγu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hγt
  have hγcoord := differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := F 0)
    (hγu.mono interior_subset) isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  rw [variationField_def, acceleration_def]
  exact g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.hasDerivAt_apply_alongCurve
    (hγt.mdifferentiableAt two_ne_zero) (hf.differentiableAt_sectionCoord_curveVelocity_fst
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))) hγcoord

private theorem fderiv_apply_mfderivPair_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    fderiv ℝ (mfderivPair g F (0, 1) (0, 1)) (0, t) (1, 0) / 2 =
      deriv (fun r ↦ mfderivPair g F (1, 0) (0, 1) (0, r)) t -
        g (F 0 t) (variationField I F t) (acceleration g.leviCivitaConnection (F 0) t) := by
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hfW : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2)
      {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    fun _ hz ↦ hz.contMDiffWithinAt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hWo.mem_nhds hf)
  have hGz := (((contDiffOn_mfderivPair g hfW (by norm_num) hWo (0, 1) (0, 1)).differentiableOn
    one_ne_zero _ hf).differentiableAt (hWo.mem_nhds hf)).hasFDerivAt
  have hKz := (((contDiffOn_mfderivPair g hfW (by norm_num) hWo (1, 0) (0, 1)).differentiableOn
    one_ne_zero _ hf).differentiableAt (hWo.mem_nhds hf)).hasFDerivAt
  have hpath0 : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 t)
  have hpatht : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), r)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)
  have hGs := hGz.comp_hasDerivAt (0 : ℝ) hpath0
  have hKt := hKz.comp_hasDerivAt t hpatht
  have h1 := hGs.unique ((hasDerivAt_apply_curveVelocity_fst_at g hf).congr_of_eventuallyEq
    (.mono hU fun s hs ↦ by
      simp [mfderivPair, curveVelocity_eq_mfderiv_snd
        ((hUV (Set.mk_mem_prod hs (mem_of_mem_nhds hV))).mdifferentiableAt two_ne_zero)]))
  have h2 := hKt.unique ((hasDerivAt_apply_variationField_curveVelocity g hf).congr_of_eventuallyEq
    (.mono hV fun r hr ↦ by
      have hm := (hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hr)).mdifferentiableAt two_ne_zero
      simp [mfderivPair, variationField_eq_mfderiv hm, curveVelocity_eq_mfderiv_snd hm]))
  rw [show (fun r ↦ curveVelocity I (fun q ↦ F q r) 0) = variationField I F from
    funext fun r ↦ (variationField_apply F r).symm] at h1
  rw [show (fun r ↦ mfderivPair g F (1, 0) (0, 1) (0, r)) =
    mfderivPair g F (1, 0) (0, 1) ∘ Prod.mk 0 from rfl, h1, hKt.deriv, h2]; ring

private theorem continuousAt_apply_variationField_acceleration
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    ContinuousAt (fun r ↦ g (F 0 r) (variationField I F r)
      (acceleration g.leviCivitaConnection (F 0) r)) t := by
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, V, hUo, hVo, h0U, htV, hUV⟩ := isOpen_prod_iff.mp hWo 0 t hf
  have hUVo : IsOpen (U ×ˢ V) := hUo.prod hVo
  have hfUV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (U ×ˢ V) :=
    fun _ hz ↦ (hUV hz).contMDiffWithinAt
  have hG := contDiffOn_mfderivPair g hfUV (m := 1) (by norm_num) hUVo (0, 1) (0, 1)
  have hK0 : ContDiffOn ℝ 1 (fun r ↦ mfderivPair g F (1, 0) (0, 1) (0, r)) V :=
    (contDiffOn_mfderivPair g hfUV (m := 1) (by norm_num) hUVo _ _).comp
      (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun r hr ↦ ⟨h0U, hr⟩
  have hGc : ContinuousAt (fun r ↦ fderiv ℝ (mfderivPair g F (0, 1) (0, 1)) (0, r) (1, 0)) t :=
    (((hG.continuousOn_fderiv_of_isOpen hUVo le_rfl).continuousAt
      (hUVo.mem_nhds ⟨h0U, htV⟩)).comp (Continuous.prodMk_right (0 : ℝ)).continuousAt).clm_apply
      continuousAt_const
  refine (((hK0.continuousOn_deriv_of_isOpen hVo le_rfl).continuousAt (hVo.mem_nhds htV)).sub
    (hGc.div_const 2)).congr ?_
  filter_upwards [hVo.mem_nhds htV] with r hr
  have hpt := fderiv_apply_mfderivPair_eq g (hUV ⟨h0U, hr⟩)
  simp only [Pi.sub_apply] at hpt ⊢; linarith

private theorem contMDiffAt_acceleration_fst_lc [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r)
        (acceleration g.leviCivitaConnection (fun s ↦ F s r) 0)) t := by
  let cov := g.leviCivitaConnection
  let e := trivializationAt E (TangentSpace I) (F 0 t)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap (finBasis ℝ E) hcov
  have : ContMDiffCovariantDerivative cov (⊤ : ℕ∞) :=
    g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((⊤ : ℕ∞) + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ((⊤ : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hbase : F 0 t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hF0 : ContMDiffAt 𝓘(ℝ, ℝ) I 3 (F 0) t :=
    hf.comp t (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 3) (0 : ℝ))).contMDiffAt
  rw [← contMDiffWithinAt_univ]
  refine (contDiffWithinAt_sectionCoord_iff (F 0) _
    (hF0.of_le (by norm_num)).contMDiffWithinAt hbase).mp ?_
  rw [contDiffWithinAt_univ]
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F 0 t) (F z.1 z.2)
  have hφ3 : ContDiffAt ℝ 3 φ (0, t) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F 0 t))).comp (0, t) hf)
  have hφ_s : ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ φ (s, r)) 0) t :=
    TauCeti.contDiffAt_deriv_slice_left (n := 1) (hφ3.of_le (by norm_num))
  have hφ_ss : ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ fderiv ℝ φ (s, r) (1, 0)) 0) t :=
    TauCeti.contDiffAt_deriv_slice_left (n := 1)
      ((hφ3.fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ)))))
  have hΓ_r : ContDiffAt ℝ 1 (fun r ↦ Γ (F 0 r)) t := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_christoffelMap (n := (⊤ : ℕ∞)) (finBasis ℝ E) hcov).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).of_le (by simp) |>.comp t (hF0.of_le (by norm_num)))
  refine (hφ_ss.add ((hΓ_r.clm_apply hφ_s).clm_apply hφ_s)).congr_of_eventuallyEq ?_
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨w, hw, hφw⟩ := hφ3.contDiffOn (m := 1) (by norm_num) (by simp)
  obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem
    (hWo.mem_nhds hf) ((hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw))
  obtain ⟨Uo, hUo_sub, hUo_open, h0Uo⟩ := _root_.mem_nhds_iff.mp hU_nhds
  obtain ⟨Vo, hVo_sub, hVo_open, htVo⟩ := _root_.mem_nhds_iff.mp hV_nhds
  filter_upwards [hVo_open.mem_nhds htVo,
    hF0.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with r hr hr_base
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun s ↦ F s r) Uo := fun s hs ↦
    (((hUV ⟨hUo_sub hs, hVo_sub hr⟩).1.of_le (by norm_num)).comp s
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) r)).contMDiffAt).contMDiffWithinAt
  rw [sectionCoord_apply, ← accelerationWithin_of_mem_nhds cov (fun s ↦ F s r)
      (hUo_open.mem_nhds h0Uo),
    accelerationWithin_eq_symmL cov (fun s ↦ F s r) hUo_open.uniqueDiffOn hcurve h0Uo hr_base,
    e.continuousLinearMapAt_symmL (R := ℝ) hr_base]
  have hd1 : derivWithin (extChartAt I (F 0 t) ∘ fun q ↦ F q r) Uo =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ φ (s, r) (1, 0) := by
    filter_upwards [hUo_open.mem_nhds h0Uo] with s hs
    rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds hs), Function.comp_def]
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun q p ↦ φ (q, p))
      (hUV ⟨hUo_sub hs, hVo_sub hr⟩).2).deriv
  have hd0 : derivWithin (extChartAt I (F 0 t) ∘ fun q ↦ F q r) Uo 0 =
      deriv (fun s ↦ φ (s, r)) 0 := by
    rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds h0Uo), Function.comp_def]
  rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds h0Uo), hd1.deriv_eq, hd0]

private theorem hasDerivAt_deriv_half_apply_curveVelocity [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (deriv (fun s ↦ g (F s t) (curveVelocity I (F s) t) (curveVelocity I (F s) t) / 2))
      (g (F 0 t) (alongCurve g.leviCivitaConnection (F 0) (variationField I F) t)
          (alongCurve g.leviCivitaConnection (F 0) (variationField I F) t) -
        g (F 0 t) (g.leviCivitaConnection.curvatureTensor (F 0 t) (variationField I F t)
          (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) (variationField I F t) +
        deriv (fun r ↦ g (F 0 r) (acceleration g.leviCivitaConnection (fun s ↦ F s r) 0)
          (curveVelocity I (F 0) r)) t -
        g (F 0 t) (acceleration g.leviCivitaConnection (fun s ↦ F s t) 0)
          (acceleration g.leviCivitaConnection (F 0) t)) 0 := by
  let cov := g.leviCivitaConnection
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, V, hUo, hVo, h0U, htV, hUV⟩ := isOpen_prod_iff.mp hWo 0 t hf
  let Ws s r : TangentSpace I (F s r) := curveVelocity I (fun q ↦ F q r) s
  let T s r : TangentSpace I (F s r) := curveVelocity I (F s) r
  have hswap_s : ∀ s ∈ U,
      alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t) s = alongCurve cov (F s) (Ws s) t :=
    fun s hs ↦ (alongCurve_curveVelocity_comm cov htor (f := F) (u := s) (v := t)
      ((hUV ⟨hs, htV⟩).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))).symm
  have hbase0 := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t)
  have hT_slice : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun s ↦ TotalSpace.mk' E (F s t) (T s t)) U :=
    fun s hs ↦ (ContMDiffAt.comp
      (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (T z.1 z.2))
      (f := fun q : ℝ ↦ (q, t)) s
      ((hUV ⟨hs, htV⟩).contMDiffAt_curveVelocity_snd (m := 2) (by norm_num))
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt).contMDiffWithinAt
  have hDsT_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun s ↦ F s t)
      (alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t)) (F 0 t)) 0 := by
    have hw := differentiableWithinAt_sectionCoord (fun s ↦ F s t)
      (alongCurveWithin cov (fun q ↦ F q t) (fun q ↦ T q t) U)
      (((contMDiffOn_alongCurveWithin_lc g (n := 1) hUo.uniqueDiffOn hT_slice)
        0 h0U).mdifferentiableWithinAt one_ne_zero) hbase0
    refine (hw.differentiableAt (hUo.mem_nhds h0U)).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds h0U] with s hs
    rw [sectionCoord_apply, sectionCoord_apply,
      alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds hs)]
  have hcurve0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    ((hf.of_le (by norm_num)).comp 0 (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_left (n := 2) t)).contMDiffAt).mdifferentiableAt two_ne_zero
  have hprod2 := hm.hasDerivAt_apply_alongCurve hcurve0 hDsT_coord
    ((hf.of_le (by norm_num)).differentiableAt_sectionCoord_curveVelocity_snd hbase0)
  have hDsT_eq := alongCurve_congr cov (fun s ↦ F s t) _ (.mono (hUo.mem_nhds h0U) hswap_s)
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := Ws)
    (u := 0) (v := t) (contMDiffAt_curveVelocity_fst hf)
  rw [show (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ Ws q r) 0) =
    fun r ↦ acceleration cov (fun s ↦ F s r) 0 from
    funext fun r ↦ (acceleration_def cov (fun s ↦ F s r) 0).symm] at hcomm
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (F 0) V := fun r hr ↦
    (((hUV ⟨h0U, hr⟩).of_le (by norm_num)).comp r (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 2) (0 : ℝ))).contMDiffAt).contMDiffWithinAt
  have hA_prod := hm.hasDerivAt_apply_alongCurve
    (((hF0_on t htV).contMDiffAt (hVo.mem_nhds htV)).mdifferentiableAt two_ne_zero)
    (differentiableAt_sectionCoord (F 0) _
      ((contMDiffAt_acceleration_fst_lc g hf).mdifferentiableAt one_ne_zero) hbase0)
    (differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := F 0) hF0_on hVo htV)
  have hWs0 : Ws 0 = variationField I F := funext fun r ↦ (variationField_apply F r).symm
  have hcurv : g (F 0 t) (cov.curvatureTensor (F 0 t) (curveVelocity I (fun q ↦ F q t) 0)
      (curveVelocity I (F 0) t) (Ws 0 t)) (T 0 t) =
      -g (F 0 t) (cov.curvatureTensor (F 0 t) (variationField I F t)
        (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) (variationField I F t) := by
    dsimp only [T]; rw [← variationField_apply F t, congrFun hWs0 t]
    have hneg := hm.apply_curvatureTensor_eq_neg (F 0 t) (variationField I F t)
      (curveVelocity I (F 0) t) (curveVelocity I (F 0) t) (variationField I F t)
    rw [g.apply_comm (F 0 t) (curveVelocity I (F 0) t)] at hneg; linarith
  have hev : (fun s ↦ g (F s t) (alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t) s) (T s t)) =ᶠ[𝓝 0]
      deriv (fun s ↦ g (F s t) (curveVelocity I (F s) t) (curveVelocity I (F s) t) / 2) := by
    filter_upwards [hUo.mem_nhds h0U] with s hs
    have hd := ((hasDerivAt_apply_curveVelocity_fst_at g
      ((hUV ⟨hs, htV⟩).of_le (by norm_num))).div_const 2).deriv
    dsimp only [Ws, T] at hswap_s ⊢; rw [hd, ← hswap_s s hs, mul_div_cancel_left₀ _ two_ne_zero]
  refine (hprod2.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [hDsT_eq, sub_eq_iff_eq_add.mp hcomm, map_add, add_apply, hcurv, hswap_s 0 h0U, hWs0,
    hA_prod.deriv, ← acceleration_def cov (F 0) t]; ring

private theorem acceleration_lc_eq_zero_of_eventually_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {γ : ℝ → M} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, γ s = γ t) :
    acceleration g.leviCivitaConnection γ t = 0 := by
  have hvel : ∀ᶠ s in 𝓝 t, TotalSpace.mk' E (γ s) (curveVelocity I γ s) =
      TotalSpace.mk' E (γ t) (0 : TangentSpace I (γ t)) := by
    filter_upwards [interior_mem_nhds.mpr h] with s hs
    have hs_ev : γ =ᶠ[𝓝 s] fun _ ↦ γ t := mem_interior_iff_mem_nhds.mp hs
    have hs_ev' : γ =ᶠ[𝓝[univ] s] fun _ ↦ γ t := by rwa [nhdsWithin_univ]
    have hl := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I) hs_ev'
      (mem_of_mem_nhds hs_ev)
    simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ, curveVelocity_const]
      using hl
  obtain ⟨U, hU_sub, hUo, htU⟩ := _root_.mem_nhds_iff.mp hvel
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have htot := TauCeti.Manifold.totalSpace_alongCurveWithin_eq_of_eqOn g.leviCivitaConnection
    (V₁ := curveVelocity I γ) (V₂ := fun _ : ℝ ↦ (0 : TangentSpace I (γ t)))
    (γ₂ := fun _ ↦ γ t) (s := U) (fun s hs ↦ hU_sub hs) htU
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    alongCurve_zero, ← acceleration_def] at htot
  exact TotalSpace.mk_inj.mp htot

end FiniteDimHelpers

end PseudoIndexHelpers

end PaperLib.LorentzianSpacetime

/-! ### 3. Pseudo-Riemannian Energy, First and Second Variation, and Index Form -/

namespace PaperLib.PseudoRiemannian

section PseudoEnergy

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **pseudo-Riemannian energy** of a curve `γ : ℝ → M` between `a` and `b`, defined by
`E_g(γ; a, b) = (1 / 2) ∫ t in a..b, g(γ'(t), γ'(t))`. -/
def pseudoEnergy (γ : ℝ → M) (a b : ℝ) : ℝ :=
  (∫ t in a..b, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) / 2

/-- Unfolding formula for `pseudoEnergy`. -/
theorem pseudoEnergy_def (γ : ℝ → M) (a b : ℝ) :
    pseudoEnergy g γ a b =
      (∫ t in a..b, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) / 2 := (rfl)

/-- The pseudo-Riemannian energy of a constant curve vanishes. -/
@[simp] theorem pseudoEnergy_const (x : M) (a b : ℝ) :
    pseudoEnergy g (fun _ : ℝ ↦ x) a b = 0 := by
  simp [pseudoEnergy_def, curveVelocity_const]

/-- The pseudo-Riemannian energy on a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =] theorem pseudoEnergy_self (γ : ℝ → M) (a : ℝ) :
    pseudoEnergy g γ a a = 0 := by
  simp [pseudoEnergy_def]

/-- Reversing integration endpoints negates `pseudoEnergy`. -/
theorem pseudoEnergy_symm (γ : ℝ → M) (a b : ℝ) :
    pseudoEnergy g γ b a = -pseudoEnergy g γ a b := by
  rw [pseudoEnergy_def, pseudoEnergy_def, intervalIntegral.integral_symm, neg_div]

/-- The pseudo-Riemannian energy agrees for curves matching on `uIoo a b`. -/
theorem pseudoEnergy_congr {γ δ : ℝ → M} {a b : ℝ} (h : EqOn γ δ (uIoo a b)) :
    pseudoEnergy g γ a b = pseudoEnergy g δ a b := by
  rw [pseudoEnergy_def, pseudoEnergy_def]; congr 1
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have hev : γ =ᶠ[𝓝 t] δ := mem_of_superset (isOpen_Ioo.mem_nhds ht) h
  have hlift := Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
    (by rwa [nhdsWithin_univ]) (h ht)
  simp only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] at hlift
  exact PaperLib.LorentzianSpacetime.apply_eq_of_totalSpace_eq g hlift hlift

/-- Adjacent-interval additivity of `pseudoEnergy`. -/
theorem pseudoEnergy_add_adjacent (γ : ℝ → M) {a b c : ℝ}
    (hab : IntervalIntegrable
      (fun t ↦ g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) volume a b)
    (hbc : IntervalIntegrable
      (fun t ↦ g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) volume b c) :
    pseudoEnergy g γ a b + pseudoEnergy g γ b c = pseudoEnergy g γ a c := by
  rw [pseudoEnergy_def, pseudoEnergy_def, pseudoEnergy_def, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals hab hbc]

/-- Writing `pseudoEnergy` via `curveVelocityWithin I γ s` on any set `s ⊇ uIcc a b`. -/
theorem pseudoEnergy_eq_integral_curveVelocityWithin (γ : ℝ → M) {s : Set ℝ} {a b : ℝ}
    (hs : uIcc a b ⊆ s) :
    pseudoEnergy g γ a b =
      (∫ t in a..b, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) / 2 := by
  rcases eq_or_ne a b with rfl | _hab
  · simp
  · rw [pseudoEnergy_def]; congr 1
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
    rw [curveVelocityWithin_of_mem_nhds
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) (uIoo_subset_uIcc_self.trans hs))]

end PseudoEnergy

section PseudoEnergyFirstVariation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **First variation formula for pseudo-Riemannian energy.** For a `C²` variation `F` along
`{0} × uIcc a b`,
`d/ds|_{s=0} E_g(F_s; a, b) = g(V(b), γ'(b)) - g(V(a), γ'(a)) - ∫_a^b g(V, D_t γ')`. -/
theorem hasDerivAt_pseudoEnergy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun s ↦ pseudoEnergy g (F s) a b)
      (g (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        g (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ t in a..b, g (F 0 t) (variationField I F t)
          (acceleration g.leviCivitaConnection (F 0) t)) 0 := by
  obtain ⟨U, V, hUo, hVo, h0U, hV, hfUV⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF
  have hUVo : IsOpen (U ×ˢ V) := hUo.prod hVo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ V →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUV.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  have hG := PaperLib.LorentzianSpacetime.contDiffOn_mfderivPair g hfUV (m := 1) (by norm_num)
    hUVo (0, 1) (0, 1)
  have hK0 : ContDiffOn ℝ 1
      (fun r ↦ PaperLib.LorentzianSpacetime.mfderivPair g F (1, 0) (0, 1) (0, r)) V :=
    (PaperLib.LorentzianSpacetime.contDiffOn_mfderivPair g hfUV (m := 1) (by norm_num) hUVo
      (1, 0) (0, 1)).comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun r hr ↦ ⟨h0U, hr⟩
  have henergy : (fun s ↦ pseudoEnergy g (F s) a b) =ᶠ[𝓝 0]
      fun s ↦
        (∫ t in a..b, PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1) (s, t)) / 2 := by
    filter_upwards [hUo.mem_nhds h0U] with s hs
    rw [pseudoEnergy_def]; congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ by
      simp [PaperLib.LorentzianSpacetime.mfderivPair,
        curveVelocity_eq_mfderiv_snd ((hsurf hs (hV ht)).mdifferentiableAt two_ne_zero)]
  obtain ⟨_, hGderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hG
    (prod_mono (singleton_subset_iff.mpr h0U) hV)
  have hK'int : IntervalIntegrable
      (deriv fun r ↦ PaperLib.LorentzianSpacetime.mfderivPair g F (1, 0) (0, 1) (0, r))
      volume a b :=
    ((hK0.continuousOn_deriv_of_isOpen hVo le_rfl).mono hV).intervalIntegrable
  have hVAint : IntervalIntegrable (fun t ↦ g (F 0 t) (variationField I F t)
      (acceleration g.leviCivitaConnection (F 0) t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      (PaperLib.LorentzianSpacetime.continuousAt_apply_variationField_acceleration g
        (hF t ht)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ ((hK0.differentiableOn one_ne_zero t (hV ht)).differentiableAt
      (hVo.mem_nhds (hV ht))).hasDerivAt) hK'int
  refine (hGderiv.div_const 2).congr_of_eventuallyEq henergy |>.congr_deriv ?_
  calc (∫ t in a..b,
        fderiv ℝ (PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1)) (0, t) (1, 0)) / 2
      = ∫ t in a..b,
          fderiv ℝ (PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1)) (0, t) (1, 0) / 2 :=
        (intervalIntegral.integral_div 2 _).symm
    _ = ∫ t in a..b,
          (deriv (fun r ↦ PaperLib.LorentzianSpacetime.mfderivPair g F (1, 0) (0, 1) (0, r)) t -
            g (F 0 t) (variationField I F t) (acceleration g.leviCivitaConnection (F 0) t)) :=
        intervalIntegral.integral_congr fun t ht ↦
          PaperLib.LorentzianSpacetime.fderiv_apply_mfderivPair_eq g (hsurf h0U (hV ht))
    _ = _ := by
        have hmb := (hsurf h0U (hV right_mem_uIcc)).mdifferentiableAt two_ne_zero
        have hma := (hsurf h0U (hV left_mem_uIcc)).mdifferentiableAt two_ne_zero
        rw [intervalIntegral.integral_sub hK'int hVAint, hFTC]
        simp [PaperLib.LorentzianSpacetime.mfderivPair, variationField_eq_mfderiv,
          curveVelocity_eq_mfderiv_snd, hmb, hma]

/-- **First variation formula for fixed-endpoint variations.** -/
theorem hasDerivAt_pseudoEnergy_of_isFixedEndpointVariation {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b) :
    HasDerivAt (fun s ↦ pseudoEnergy g (F s) a b)
      (-∫ t in a..b, g (F 0 t) (variationField I F t)
        (acceleration g.leviCivitaConnection (F 0) t)) 0 := by
  refine (hasDerivAt_pseudoEnergy g hF.contMDiffAt).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero, map_zero, zero_apply,
    map_zero, zero_apply]; ring

end PseudoEnergyFirstVariation

section PseudoIndexForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **pseudo-Riemannian geodesic index form** along `γ : ℝ → M`:
`I_{a, b}^γ(V, W) = ∫_a^b (g(D_t V, D_t W) - g(R(V, γ')γ', W)) dt`. -/
def pseudoGeodesicIndexForm (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (g (γ t) (alongCurveWithin g.leviCivitaConnection γ V (uIcc a b) t)
        (alongCurveWithin g.leviCivitaConnection γ W (uIcc a b) t) -
      g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t))

/-- Unfolding formula for `pseudoGeodesicIndexForm`. -/
theorem pseudoGeodesicIndexForm_def (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ V W a b =
      ∫ t in a..b,
        (g (γ t) (alongCurveWithin g.leviCivitaConnection γ V (uIcc a b) t)
            (alongCurveWithin g.leviCivitaConnection γ W (uIcc a b) t) -
          g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t))
            (W t)) := (rfl)

/-- The pseudo-Riemannian geodesic index form over `[a, a]` vanishes. -/
@[simp, grind =] theorem pseudoGeodesicIndexForm_same
    (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a : ℝ) :
    pseudoGeodesicIndexForm g γ V W a a = 0 := by
  simp [pseudoGeodesicIndexForm_def]

/-- Reversing `[a, b]` negates `pseudoGeodesicIndexForm`. -/
theorem pseudoGeodesicIndexForm_symm (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ V W b a = -pseudoGeodesicIndexForm g γ V W a b := by
  rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def, uIcc_comm b a,
    intervalIntegral.integral_symm]

/-- `pseudoGeodesicIndexForm` vanishes when the left variation field is zero. -/
@[simp, grind =] theorem pseudoGeodesicIndexForm_zero_left
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ (fun t ↦ (0 : TangentSpace I (γ t))) W a b = 0 := by
  simp [pseudoGeodesicIndexForm_def]

/-- `pseudoGeodesicIndexForm` vanishes when the right variation field is zero. -/
@[simp, grind =] theorem pseudoGeodesicIndexForm_zero_right
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ V (fun t ↦ (0 : TangentSpace I (γ t))) a b = 0 := by
  simp [pseudoGeodesicIndexForm_def]

/-- `pseudoGeodesicIndexForm` depends only on section values along `uIcc a b`. -/
theorem pseudoGeodesicIndexForm_congr {γ : ℝ → M} {V₁ V₂ W₁ W₂ : ∀ t, TangentSpace I (γ t)}
    {a b : ℝ} (hV : EqOn V₁ V₂ (uIcc a b)) (hW : EqOn W₁ W₂ (uIcc a b)) :
    pseudoGeodesicIndexForm g γ V₁ W₁ a b = pseudoGeodesicIndexForm g γ V₂ W₂ a b := by
  rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [alongCurveWithin_congr _ γ V₁ (mem_of_superset self_mem_nhdsWithin hV) (hV ht),
    alongCurveWithin_congr _ γ W₁ (mem_of_superset self_mem_nhdsWithin hW) (hW ht), hV ht, hW ht]

/-- Bundle-level congruence for `pseudoGeodesicIndexForm`. -/
theorem pseudoGeodesicIndexForm_congr_totalSpace
    {γ₁ γ₂ : ℝ → M} {V₁ W₁ : ∀ t, TangentSpace I (γ₁ t)} {V₂ W₂ : ∀ t, TangentSpace I (γ₂ t)}
    {a b : ℝ}
    (hV : EqOn (fun t ↦ TotalSpace.mk' E (γ₁ t) (V₁ t))
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (V₂ t)) (uIcc a b))
    (hW : EqOn (fun t ↦ TotalSpace.mk' E (γ₁ t) (W₁ t))
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (W₂ t)) (uIcc a b)) :
    pseudoGeodesicIndexForm g γ₁ V₁ W₁ a b = pseudoGeodesicIndexForm g γ₂ V₂ W₂ a b := by
  rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hγ : EqOn γ₁ γ₂ (uIcc a b) := fun r hr ↦ congrArg TotalSpace.proj (hV hr)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hvel : TotalSpace.mk' E (γ₁ t) (curveVelocityWithin I γ₁ (uIcc a b) t) =
      TotalSpace.mk' E (γ₂ t) (curveVelocityWithin I γ₂ (uIcc a b) t) := by
    simpa only [curveVelocityLiftWithin_apply] using
      Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
        (mem_of_superset self_mem_nhdsWithin hγ) (hγ ht)
  rw [PaperLib.LorentzianSpacetime.apply_eq_of_totalSpace_eq g
      (TauCeti.Manifold.totalSpace_alongCurveWithin_eq_of_eqOn g.leviCivitaConnection hV ht)
      (TauCeti.Manifold.totalSpace_alongCurveWithin_eq_of_eqOn g.leviCivitaConnection hW ht),
    PaperLib.LorentzianSpacetime.apply_curvatureTensor_eq_of_totalSpace_eq g (hV ht) hvel hvel
      (hW ht)]

/-- Unrestricted-derivative expression for `pseudoGeodesicIndexForm` on an open neighborhood. -/
theorem pseudoGeodesicIndexForm_eq_integral_alongCurve
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a b : ℝ}
    (hs : IsOpen s) (hsub : uIcc a b ⊆ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    pseudoGeodesicIndexForm g γ V W a b =
      ∫ t in a..b,
        (g (γ t) (alongCurve g.leviCivitaConnection γ V t)
            (alongCurve g.leviCivitaConnection γ W t) -
          g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (V t)
            (curveVelocity I γ t) (curveVelocity I γ t)) (W t)) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [pseudoGeodesicIndexForm_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hu : UniqueDiffWithinAt ℝ (uIcc a b) t := uniqueDiffOn_Icc (inf_lt_sup.mpr hab) t ht
    have hV_c := (hV t (hsub ht)).contMDiffAt (hs.mem_nhds (hsub ht))
    have hW_c := (hW t (hsub ht)).contMDiffAt (hs.mem_nhds (hsub ht))
    have hγ_at := (contMDiffAt_totalSpace_iff.mp hV_c).1.mdifferentiableAt one_ne_zero
    have hγ_ch := ((mdifferentiableAt_extChartAt (mem_chart_source H (γ t))).comp t
      hγ_at).differentiableAt
    rw [alongCurveWithin_subset _ γ V (subset_univ _) hu
        (differentiableAt_sectionCoord γ V (hV_c.mdifferentiableAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
        hγ_ch.differentiableWithinAt, alongCurveWithin_univ,
      alongCurveWithin_subset _ γ W (subset_univ _) hu
        (differentiableAt_sectionCoord γ W (hW_c.mdifferentiableAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
        hγ_ch.differentiableWithinAt, alongCurveWithin_univ,
      curveVelocityWithin_subset (subset_univ _) hu hγ_at.mdifferentiableWithinAt,
      curveVelocityWithin_univ]

/-- **Symmetry of `pseudoGeodesicIndexForm`.** -/
theorem pseudoGeodesicIndexForm_comm
    (γ : ℝ → M) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ V W a b = pseudoGeodesicIndexForm g γ W V a b := by
  rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hcurv : g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (V t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (W t) =
      g (γ t) (g.leviCivitaConnection.curvatureTensor (γ t) (W t)
        (curveVelocityWithin I γ (uIcc a b) t) (curveVelocityWithin I γ (uIcc a b) t)) (V t) := by
    rw [hlc.apply_curvatureTensor_swap_pairs, curvatureTensor_antisymm, LinearMap.neg_apply,
      map_neg, neg_apply, hlc.apply_curvatureTensor_eq_neg, neg_neg, g.apply_comm]
  rw [g.apply_comm (γ t) (alongCurveWithin g.leviCivitaConnection γ V (uIcc a b) t), hcurv]

/-- Left additivity of `pseudoGeodesicIndexForm` on `C¹` vector fields. -/
theorem pseudoGeodesicIndexForm_add_left
    {γ : ℝ → M} {V₁ V₂ W : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV₁ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) (uIcc a b))
    (hV₂ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) (uIcc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (uIcc a b)) :
    pseudoGeodesicIndexForm g γ (fun t ↦ V₁ t + V₂ t) W a b =
      pseudoGeodesicIndexForm g γ V₁ W a b + pseudoGeodesicIndexForm g γ V₂ W a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc a b) :=
      (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV₁
    have hint₁ := PaperLib.LorentzianSpacetime.intervalIntegrable_pseudoIndexForm_integrand g
      hab hγ hV₁ hW
    have hint₂ := PaperLib.LorentzianSpacetime.intervalIntegrable_pseudoIndexForm_integrand g
      hab hγ hV₂ hW
    rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def,
      ← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hc₁ := differentiableWithinAt_sectionCoord γ V₁
      ((hV₁ t ht).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hc₂ := differentiableWithinAt_sectionCoord γ V₂
      ((hV₂ t ht).mdifferentiableWithinAt one_ne_zero)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    rw [alongCurveWithin_add _ γ V₁ V₂ (uIcc a b) hc₁ hc₂]
    simp only [map_add, add_apply, LinearMap.add_apply]; ring

/-- Right additivity of `pseudoGeodesicIndexForm` on `C¹` vector fields. -/
theorem pseudoGeodesicIndexForm_add_right
    {γ : ℝ → M} {V W₁ W₂ : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b))
    (hW₁ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t)) (uIcc a b))
    (hW₂ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W₂ t)) (uIcc a b)) :
    pseudoGeodesicIndexForm g γ V (fun t ↦ W₁ t + W₂ t) a b =
      pseudoGeodesicIndexForm g γ V W₁ a b + pseudoGeodesicIndexForm g γ V W₂ a b := by
  rw [pseudoGeodesicIndexForm_comm g, pseudoGeodesicIndexForm_add_left g hW₁ hW₂ hV,
    pseudoGeodesicIndexForm_comm g γ W₁ V, pseudoGeodesicIndexForm_comm g γ W₂ V]

/-- Left scalar homogeneity of `pseudoGeodesicIndexForm`. -/
theorem pseudoGeodesicIndexForm_smul_left
    (γ : ℝ → M) (c : ℝ) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ (fun t ↦ c • V t) W a b =
      c * pseudoGeodesicIndexForm g γ V W a b := by
  rw [pseudoGeodesicIndexForm_def, pseudoGeodesicIndexForm_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [alongCurveWithin_const_smul, map_smul, smul_apply, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul]; ring

/-- Right scalar homogeneity of `pseudoGeodesicIndexForm`. -/
theorem pseudoGeodesicIndexForm_smul_right
    (γ : ℝ → M) (c : ℝ) (V W : ∀ t, TangentSpace I (γ t)) (a b : ℝ) :
    pseudoGeodesicIndexForm g γ V (fun t ↦ c • W t) a b =
      c * pseudoGeodesicIndexForm g γ V W a b := by
  rw [pseudoGeodesicIndexForm_comm g, pseudoGeodesicIndexForm_smul_left g,
    pseudoGeodesicIndexForm_comm g]

/-- **Integration by parts for `pseudoGeodesicIndexForm` against the Jacobi operator.** -/
theorem pseudoGeodesicIndexForm_eq_sub_integral_jacobi
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b)) :
    pseudoGeodesicIndexForm g γ V W a b =
      g (γ b) (alongCurveWithin g.leviCivitaConnection γ V (Icc a b) b) (W b) -
        g (γ a) (alongCurveWithin g.leviCivitaConnection γ V (Icc a b) a) (W a) -
        ∫ t in a..b, g (γ t)
          (alongCurveWithin g.leviCivitaConnection γ
              (alongCurveWithin g.leviCivitaConnection γ V (Icc a b)) (Icc a b) t +
            g.leviCivitaConnection.curvatureTensor (γ t) (V t)
              (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
          (W t) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [pseudoGeodesicIndexForm_same g, intervalIntegral.integral_same, Icc_self,
      alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _
        (PaperLib.LorentzianSpacetime.not_uniqueDiffWithinAt_singleton a),
      map_zero, zero_apply, sub_self, sub_zero]
  · have hu := uniqueDiffOn_Icc hab_lt
    let cov := g.leviCivitaConnection
    have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc a b) :=
      (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hV
    have hDV := PaperLib.LorentzianSpacetime.contMDiffOn_alongCurveWithin_lc g (n := 1) hu hV
    have hD2V := PaperLib.LorentzianSpacetime.contMDiffOn_alongCurveWithin_lc g (n := 0) hu hDV
    have hDW := PaperLib.LorentzianSpacetime.contMDiffOn_alongCurveWithin_lc g (n := 0) hu hW
    let h' : ℝ → ℝ := fun t ↦
      g (γ t) (alongCurveWithin cov γ (alongCurveWithin cov γ V (Icc a b)) (Icc a b) t) (W t) +
        g (γ t) (alongCurveWithin cov γ V (Icc a b) t) (alongCurveWithin cov γ W (Icc a b) t)
    have hh'_cont : ContinuousOn h' (Icc a b) :=
      (PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hD2V.continuousOn
        hW.continuousOn).add
        (PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hDV.continuousOn
          hDW.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hDV.continuousOn
        hW.continuousOn)
      (fun t ht ↦ (hm.hasDerivWithinAt_apply_alongCurveWithin
        (hγ.mdifferentiableOn two_ne_zero t (Ioo_subset_Icc_self ht))
        (differentiableWithinAt_sectionCoord γ (alongCurveWithin cov γ V (Icc a b))
          ((hDV t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
        (differentiableWithinAt_sectionCoord γ W
          ((hW t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt one_ne_zero)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      (hh'_cont.intervalIntegrable_of_Icc hab)
    have hJ_cont := PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g
      (PaperLib.LorentzianSpacetime.contMDiffOn_zero_pseudoJacobiOp g hu hV).continuousOn
      hW.continuousOn
    rw [pseudoGeodesicIndexForm_def, uIcc_of_le hab,
      intervalIntegral.integral_congr (g := fun t ↦ h' t - g (γ t)
        (alongCurveWithin cov γ (alongCurveWithin cov γ V (Icc a b)) (Icc a b) t +
          cov.curvatureTensor (γ t) (V t) (curveVelocityWithin I γ (Icc a b) t)
            (curveVelocityWithin I γ (Icc a b) t)) (W t))
        (fun t _ ↦ by dsimp only [h']; rw [map_add, add_apply]; ring),
      intervalIntegral.integral_sub (hh'_cont.intervalIntegrable_of_Icc hab)
        (hJ_cont.intervalIntegrable_of_Icc hab), hftc]

/-- Pairing a Jacobi field `V` on `[a, b]` against `W` reduces `pseudoGeodesicIndexForm` to
the endpoint boundary terms `g(D_t V(b), W(b)) - g(D_t V(a), W(a))`. -/
theorem pseudoGeodesicIndexForm_jacobi_eq_sub
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : PaperLib.Manifold.IsAffineJacobiFieldOn g.leviCivitaConnection γ V (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b)) :
    pseudoGeodesicIndexForm g γ V W a b =
      g (γ b) (alongCurveWithin g.leviCivitaConnection γ V (Icc a b) b) (W b) -
        g (γ a) (alongCurveWithin g.leviCivitaConnection γ V (Icc a b) a) (W a) := by
  rw [pseudoGeodesicIndexForm_eq_sub_integral_jacobi g hab hV.contMDiffOn hW]
  have hzero : (∫ t in a..b, g (γ t)
      (alongCurveWithin g.leviCivitaConnection γ
          (alongCurveWithin g.leviCivitaConnection γ V (Icc a b)) (Icc a b) t +
        g.leviCivitaConnection.curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ (Icc a b) t) (curveVelocityWithin I γ (Icc a b) t))
      (W t)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at ht
    have hjac := hV.equation t ht
    rw [g.isLeviCivitaConnection_leviCivitaConnection.torsion] at hjac
    simp only [Pi.zero_apply, zero_apply, alongCurveWithin_zero, add_zero] at hjac
    rw [hjac, curvatureTensor_antisymm, LinearMap.neg_apply, neg_add_cancel, map_zero, zero_apply]
  rw [hzero, sub_zero]

/-- A Jacobi field on `[a, b]` is index-form-orthogonal to every `C¹` variation vanishing at the
endpoints. -/
theorem pseudoGeodesicIndexForm_jacobi_eq_zero_of_eq_zero
    {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : PaperLib.Manifold.IsAffineJacobiFieldOn g.leviCivitaConnection γ V (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b))
    (hWa : W a = 0) (hWb : W b = 0) :
    pseudoGeodesicIndexForm g γ V W a b = 0 := by
  rw [pseudoGeodesicIndexForm_jacobi_eq_sub g hab hV hW, hWa, hWb, map_zero, map_zero, sub_self]

/-- A Jacobi field on `[a, b]` vanishing at `a` and `b` has zero self-index form. -/
theorem pseudoGeodesicIndexForm_jacobi_self_eq_zero
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hV : PaperLib.Manifold.IsAffineJacobiFieldOn g.leviCivitaConnection γ V (Icc a b))
    (hVa : V a = 0) (hVb : V b = 0) :
    pseudoGeodesicIndexForm g γ V V a b = 0 :=
  pseudoGeodesicIndexForm_jacobi_eq_zero_of_eq_zero g hab hV (hV.contMDiffOn.of_le (by norm_num))
    hVa hVb

/-- **Synge's second variation formula for pseudo-Riemannian energy.** -/
theorem hasDerivAt_deriv_pseudoEnergy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (deriv (fun s ↦ pseudoEnergy g (F s) a b))
      (pseudoGeodesicIndexForm g (F 0) (variationField I F) (variationField I F) a b +
        g (F 0 b) (acceleration g.leviCivitaConnection (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        g (F 0 a) (acceleration g.leviCivitaConnection (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a) -
        ∫ t in a..b, g (F 0 t) (acceleration g.leviCivitaConnection (fun s ↦ F s t) 0)
          (acceleration g.leviCivitaConnection (F 0) t)) 0 := by
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (3 : ℕ∞ω)) (by simp) hF
  have hUVo : IsOpen (U ×ˢ W) := hUo.prod hWo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUW.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  set G₁ : ℝ × ℝ → ℝ :=
    fun z ↦ fderiv ℝ (PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1)) z (1, 0) / 2
  have hG := PaperLib.LorentzianSpacetime.contDiffOn_mfderivPair g hfUW (m := 2) (by norm_num)
    hUVo (0, 1) (0, 1)
  have hG₁ : ContDiffOn ℝ 1 G₁ (U ×ˢ W) :=
    ((hG.fderiv_of_isOpen hUVo (by norm_num)).clm_apply contDiffOn_const).div_const 2
  have hderiv_energy : ∀ᶠ s in 𝓝 0,
      deriv (fun s ↦ pseudoEnergy g (F s) a b) s = ∫ t in a..b, G₁ (s, t) := by
    filter_upwards [hUo.mem_nhds h0U] with s₀ hs₀
    have henergy_ev : (fun s ↦ pseudoEnergy g (F s) a b) =ᶠ[𝓝 s₀]
        fun s ↦
          (∫ t in a..b, PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1) (s, t)) / 2 := by
      filter_upwards [hUo.mem_nhds hs₀] with s hs
      rw [pseudoEnergy_def]; congr 1
      exact intervalIntegral.integral_congr fun t ht ↦ by
        simp [PaperLib.LorentzianSpacetime.mfderivPair,
          curveVelocity_eq_mfderiv_snd ((hsurf hs (hW_sub ht)).mdifferentiableAt (by norm_num))]
    obtain ⟨_, hGd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo
      (hG.of_le (by norm_num)) (prod_mono (singleton_subset_iff.mpr hs₀) hW_sub)
    have hd := ((hGd.div_const 2).congr_of_eventuallyEq henergy_ev).deriv
    rwa [← intervalIntegral.integral_div] at hd
  obtain ⟨_, hG₁d⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hG₁
    (prod_mono (singleton_subset_iff.mpr h0U) hW_sub)
  let cov := g.leviCivitaConnection
  let V := variationField I F
  let A : ∀ r, TangentSpace I (F 0 r) := fun r ↦ acceleration cov (fun s ↦ F s r) 0
  have hG₁_pt : ∀ t ∈ W, fderiv ℝ G₁ (0, t) (1, 0) =
      (g (F 0 t) (alongCurve cov (F 0) V t) (alongCurve cov (F 0) V t) -
        g (F 0 t) (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t)) (V t)) +
        deriv (fun r ↦ g (F 0 r) (A r) (curveVelocity I (F 0) r)) t -
        g (F 0 t) (A t) (acceleration cov (F 0) t) := fun t ht ↦ by
    have hpath0 : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
    have hG₁_deriv := (((hG₁.differentiableOn one_ne_zero (0, t) ⟨h0U, ht⟩).differentiableAt
      (hUVo.mem_nhds ⟨h0U, ht⟩)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hpath0
    have hG₁_ev : (fun s ↦ G₁ (s, t)) =ᶠ[𝓝 0]
        deriv (fun s ↦ g (F s t) (curveVelocity I (F s) t) (curveVelocity I (F s) t) / 2) := by
      filter_upwards [hUo.mem_nhds h0U] with s₀ hs₀
      have hpaths₀ : HasDerivAt (fun q : ℝ ↦ (q, t)) ((1 : ℝ), (0 : ℝ)) s₀ :=
        (hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ t)
      have hGs := ((((hG.differentiableOn (by norm_num) (s₀, t) ⟨hs₀, ht⟩).differentiableAt
        (hUVo.mem_nhds ⟨hs₀, ht⟩)).hasFDerivAt).comp_hasDerivAt s₀ hpaths₀).div_const 2
      have hGeq_s :
          (fun q ↦ PaperLib.LorentzianSpacetime.mfderivPair g F (0, 1) (0, 1) (q, t) / 2)
            =ᶠ[𝓝 s₀]
          fun q ↦ g (F q t) (curveVelocity I (F q) t) (curveVelocity I (F q) t) / 2 :=
        .mono (hUo.mem_nhds hs₀) fun q hq ↦ by
          simp [PaperLib.LorentzianSpacetime.mfderivPair,
            curveVelocity_eq_mfderiv_snd ((hsurf hq ht).mdifferentiableAt (by norm_num))]
      exact (hGs.congr_of_eventuallyEq hGeq_s.symm).deriv.symm
    exact (hG₁_deriv.congr_of_eventuallyEq hG₁_ev.symm).unique
      (PaperLib.LorentzianSpacetime.hasDerivAt_deriv_half_apply_curveVelocity g (hsurf h0U ht))
  have hV_on := PaperLib.LorentzianSpacetime.contMDiffOn_variationField (fun r hr ↦ hsurf h0U hr)
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 3 (F 0) W := fun r hr ↦
    ((hsurf h0U hr).comp r (contMDiff_iff_contDiff.mpr
      (contDiff_prodMk_right (n := 3) (0 : ℝ))).contMDiffAt).contMDiffWithinAt
  have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (curveVelocity I (F 0) r)) W :=
    (hF0_on.contMDiffOn_curveVelocityLiftWithin (m := 2) (by norm_num) hWo.uniqueMDiffOn).congr
      fun r hr ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds (hWo.mem_nhds hr)]
  have hA_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun r ↦ TotalSpace.mk' E (F 0 r) (A r)) W :=
    fun r hr ↦
      (PaperLib.LorentzianSpacetime.contMDiffAt_acceleration_fst_lc g
        (hsurf h0U hr)).contMDiffWithinAt
  have hDV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) V r)) W :=
    (PaperLib.LorentzianSpacetime.contMDiffOn_alongCurveWithin_lc g (n := 1) hWo.uniqueDiffOn
      hV_on).congr fun r hr ↦ by rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hacc0_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (acceleration cov (F 0) r)) W :=
    (PaperLib.LorentzianSpacetime.contMDiffOn_alongCurveWithin_lc g (n := 1) hWo.uniqueDiffOn
      hvel_on).congr fun r hr ↦ by
        rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr), ← acceleration_def]
  have hR_on := PaperLib.LorentzianSpacetime.contMDiffOn_curvatureTensor_lc g (n := 1)
    (hV_on.of_le (by norm_num)) (hvel_on.of_le (by norm_num)) (hvel_on.of_le (by norm_num))
  have hint_idx : IntervalIntegrable
      (fun t ↦ g (F 0 t) (alongCurve cov (F 0) V t) (alongCurve cov (F 0) V t) -
        g (F 0 t) (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t)) (V t)) volume a b :=
    (((PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hDV_on.continuousOn
      hDV_on.continuousOn).sub
      (PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hR_on.continuousOn
        hV_on.continuousOn)).mono hW_sub).intervalIntegrable
  have hK_c1 : ContDiffOn ℝ 1 (fun r ↦ g (F 0 r) (A r) (curveVelocity I (F 0) r)) W :=
    contMDiffOn_iff_contDiffOn.mp (PaperLib.LorentzianSpacetime.contMDiffOn_metric_sectionAlong g
      (n := 1) hA_on (hvel_on.of_le (by norm_num)))
  have hint_K' : IntervalIntegrable (deriv fun r ↦ g (F 0 r) (A r) (curveVelocity I (F 0) r))
      volume a b := ((hK_c1.continuousOn_deriv_of_isOpen hWo le_rfl).mono hW_sub).intervalIntegrable
  have hint_acc : IntervalIntegrable (fun t ↦ g (F 0 t) (A t) (acceleration cov (F 0) t))
      volume a b :=
    ((PaperLib.LorentzianSpacetime.continuousOn_metric_sectionAlong g hA_on.continuousOn
      hacc0_on.continuousOn).mono hW_sub).intervalIntegrable
  have hftc_K := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ ((hK_c1.differentiableOn one_ne_zero t (hW_sub ht)).differentiableAt
      (hWo.mem_nhds (hW_sub ht))).hasDerivAt) hint_K'
  have hidx_eq := pseudoGeodesicIndexForm_eq_integral_alongCurve g hWo hW_sub
    (hV_on.of_le (by norm_num)) (hV_on.of_le (by norm_num))
  refine (hG₁d.congr_of_eventuallyEq hderiv_energy).congr_deriv ?_
  rw [intervalIntegral.integral_congr fun t ht ↦ hG₁_pt t (hW_sub ht),
    intervalIntegral.integral_sub (hint_idx.add hint_K') hint_acc,
    intervalIntegral.integral_add hint_idx hint_K', ← hidx_eq, hftc_K]; ring

/-- Second variation of `pseudoEnergy` when `F 0` has vanishing acceleration on `uIoo a b`. -/
theorem hasDerivAt_deriv_pseudoEnergy_of_acceleration_eq_zero
    {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hacc : ∀ t ∈ uIoo a b, acceleration g.leviCivitaConnection (F 0) t = 0) :
    HasDerivAt (deriv (fun s ↦ pseudoEnergy g (F s) a b))
      (pseudoGeodesicIndexForm g (F 0) (variationField I F) (variationField I F) a b +
        g (F 0 b) (acceleration g.leviCivitaConnection (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        g (F 0 a) (acceleration g.leviCivitaConnection (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a)) 0 := by
  refine (hasDerivAt_deriv_pseudoEnergy g hF).congr_deriv ?_
  have hzero : (∫ t in a..b, g (F 0 t) (acceleration g.leviCivitaConnection (fun s ↦ F s t) 0)
      (acceleration g.leviCivitaConnection (F 0) t)) = 0 :=
    (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [hacc t ht, map_zero]).trans intervalIntegral.integral_zero
  rw [hzero, sub_zero]

/-- **Second variation of pseudo-Riemannian energy along a geodesic.** -/
theorem hasDerivAt_deriv_pseudoEnergy_of_isPseudoGeodesicCurveOn
    {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : g.IsPseudoGeodesicCurveOn (F 0) (uIoo a b)) :
    HasDerivAt (deriv (fun s ↦ pseudoEnergy g (F s) a b))
      (pseudoGeodesicIndexForm g (F 0) (variationField I F) (variationField I F) a b +
        g (F 0 b) (acceleration g.leviCivitaConnection (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        g (F 0 a) (acceleration g.leviCivitaConnection (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a)) 0 :=
  hasDerivAt_deriv_pseudoEnergy_of_acceleration_eq_zero g hF
    ((ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hγ).2

/-- **Second variation of pseudo-Riemannian energy for fixed-endpoint variations.** -/
theorem hasDerivAt_deriv_pseudoEnergy_of_isFixedEndpointVariation
    {F : ℝ → ℝ → M} {a b : ℝ} (hF : IsFixedEndpointVariation I 3 F a b)
    (hγ : g.IsPseudoGeodesicCurveOn (F 0) (uIoo a b)) :
    HasDerivAt (deriv (fun s ↦ pseudoEnergy g (F s) a b))
      (pseudoGeodesicIndexForm g (F 0) (variationField I F) (variationField I F) a b) 0 := by
  refine (hasDerivAt_deriv_pseudoEnergy_of_isPseudoGeodesicCurveOn g
    hF.contMDiffAt hγ).congr_deriv ?_
  rw [PaperLib.LorentzianSpacetime.acceleration_lc_eq_zero_of_eventually_eq g
      hF.eventually_apply_left,
    PaperLib.LorentzianSpacetime.acceleration_lc_eq_zero_of_eventually_eq g
      hF.eventually_apply_right,
    map_zero, zero_apply, map_zero, zero_apply, add_zero, sub_zero]

end PseudoIndexForm

end PaperLib.PseudoRiemannian

end

end
