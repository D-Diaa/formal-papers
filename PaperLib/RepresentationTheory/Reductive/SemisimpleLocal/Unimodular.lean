/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsAlgClosed.Complex
public import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import PaperLib.Analysis.Complex.MultivariableRouche
import PaperLib.Geometry.Lie.UnimodularGroup
import PaperLib.MeasureTheory.Group.AutomorphismModulus
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.AdjointChart
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.SemisimpleCharacter
import PaperLib.Topology.LocallyCompactGroupLie.Unimodularity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Unimodularity of Connected Semisimple Groups over Local Fields

This module proves unconditionally under standard Lean axioms that the locally compact topological
group `G(F) = RationalPoints F G` of rational points of any connected semisimple finite-type affine
algebraic group `G` over a local field `F` is unimodular, and that every Borel Haar measure `μ` on
`G(F)` is both right-invariant and inversion-invariant.

## Main results

* `PaperLib.RepresentationTheory.SemisimpleLocal.isAddHaarMeasure_map_of_det_eq_one`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.measure_image_linearEquiv_eq_of_det_eq_one`:
  every $F$-linear automorphism of `Fin d → F` of determinant `1` preserves any Borel additive Haar
  measure on `Fin d → F` (for any local field `F`).
* `PaperLib.RepresentationTheory.SemisimpleLocal.isUnimodularGroup_rationalPoints_of_isArchimedean`:
  unimodularity of `G(F)` when `F` is archimedean, via Ostrowski's classification, real Lie group
  structure, and `LieGroup.modularCharacter_eq_abs_det_tangentAd`.
* `isUnimodularGroup_rationalPoints_of_not_isArchimedean` (in
  `PaperLib.RepresentationTheory.SemisimpleLocal`): unimodularity of `G(F)` when `F` is
  nonarchimedean (arbitrary characteristic), via ultrametric Banach contraction on small balls
  in the local analytic chart at `1`.
* `PaperLib.RepresentationTheory.SemisimpleLocal.isUnimodularGroup_rationalPoints_of_semisimple`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.unimodular_of_semisimple_local_proved`:
  unconditional unimodularity of `G(F)` and right/inversion invariance of every Borel Haar measure
  on `G(F)` over any local field `F`.
-/

public section

open CategoryTheory Filter MeasureTheory Set TauCeti Topology WithConv
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.RepresentationTheory.SemisimpleLocal

universe u

/-! ## Section 1: Volume Preservation by $\mathrm{SL}_d(F)$ -/

section SLHaar

private noncomputable def linearEquivToContinuousAddEquiv {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] {d : ℕ} (A : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    (Fin d → F) ≃ₜ+ (Fin d → F) :=
  { A.toAddEquiv with
    continuous_toFun := (A : (Fin d → F) →ₗ[F] (Fin d → F)).continuous_of_finiteDimensional
    continuous_invFun := (A.symm : (Fin d → F) →ₗ[F] (Fin d → F)).continuous_of_finiteDimensional }

private lemma addEquivAddHaarChar_linearEquiv_eq_one
    {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (A : (Fin d → F) ≃ₗ[F] (Fin d → F))
    (hdet : LinearMap.det (A : (Fin d → F) →ₗ[F] (Fin d → F)) = 1) :
    MeasureTheory.addEquivAddHaarChar (linearEquivToContinuousAddEquiv A) = 1 := by
  let φ : (Fin d → F) ≃ₜ+ (Fin d → F) := linearEquivToContinuousAddEquiv A
  let M : Matrix (Fin d) (Fin d) F := (A : (Fin d → F) →ₗ[F] (Fin d → F)).toMatrix'
  have hM_det : M.det = 1 := by simpa [M] using hdet
  let MGL : Matrix.GeneralLinearGroup (Fin d) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM_det]; exact one_ne_zero)
  have hφ_eq : φ = MeasureTheory.glMulVecContinuousAddEquiv MGL := by
    ext x i
    change (A : (Fin d → F) →ₗ[F] (Fin d → F)) x i = M.mulVec x i
    rw [← LinearMap.toMatrix'_mulVec]
  rw [show MeasureTheory.addEquivAddHaarChar (linearEquivToContinuousAddEquiv A) =
      MeasureTheory.addEquivAddHaarChar (MeasureTheory.glMulVecContinuousAddEquiv MGL) from
    congrArg MeasureTheory.addEquivAddHaarChar hφ_eq]
  rw [MeasureTheory.addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det]
  have hdet1 : Matrix.GeneralLinearGroup.det MGL = 1 := by
    ext
    simpa [MGL] using hM_det
  rw [hdet1, map_one]

/-- Every $F$-linear automorphism of `Fin d → F` with determinant `1` over a local field `F`
preserves any Borel additive Haar measure `μ₀` under pushforward (`μ₀.map A = μ₀`). -/
theorem isAddHaarMeasure_map_of_det_eq_one
    {F : Type u} [NontriviallyNormedField F] [IsLocalField F] {d : ℕ}
    [m : MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ₀ : Measure (Fin d → F)) [μ₀.IsAddHaarMeasure]
    (A : (Fin d → F) ≃ₗ[F] (Fin d → F))
    (hdet : LinearMap.det (A : (Fin d → F) →ₗ[F] (Fin d → F)) = 1) :
    μ₀.map A = μ₀ := by
  have _ : CompleteSpace F := IsLocalField.completeSpace F
  have _ : LocallyCompactSpace F := IsLocalField.locallyCompactSpace F
  have _ : SecondCountableTopology F := IsLocalField.secondCountableTopology F
  have _ : μ₀.Regular := inferInstance
  let mF : MeasurableSpace F := borel F
  have hBF : @BorelSpace F _ mF := ⟨rfl⟩
  let φ : (Fin d → F) ≃ₜ+ (Fin d → F) := linearEquivToContinuousAddEquiv A
  have hchar_pi : @MeasureTheory.addEquivAddHaarChar (Fin d → F) _ _
      (@MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF)) _ _ _ φ = 1 :=
    @addEquivAddHaarChar_linearEquiv_eq_one F _ _ _ _ mF hBF d A hdet
  have hBpi : @BorelSpace (Fin d → F) _ (@MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF)) :=
    @Pi.borelSpace (Fin d) (fun _ ↦ F) _ _ (fun _ ↦ mF) _ _
  have hm_eq : m = @MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF) :=
    (@BorelSpace.measurable_eq (Fin d → F) _ m inferInstance).trans hBpi.measurable_eq.symm
  subst hm_eq
  have hmap := MeasureTheory.addEquivAddHaarChar_smul_map μ₀ φ
  rw [hchar_pi, one_smul] at hmap
  exact hmap

/-- Every $F$-linear automorphism `A` of `Fin d → F` with determinant `1` over a local field `F`
preserves the `μ₀`-measure of every set `S ⊆ Fin d → F`: `μ₀ (A '' S) = μ₀ S`. -/
theorem measure_image_linearEquiv_eq_of_det_eq_one
    {F : Type u} [NontriviallyNormedField F] [IsLocalField F] {d : ℕ}
    [m : MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ₀ : Measure (Fin d → F)) [μ₀.IsAddHaarMeasure]
    (A : (Fin d → F) ≃ₗ[F] (Fin d → F))
    (hdet : LinearMap.det (A : (Fin d → F) →ₗ[F] (Fin d → F)) = 1)
    (S : Set (Fin d → F)) :
    μ₀ (A '' S) = μ₀ S := by
  have _ : CompleteSpace F := IsLocalField.completeSpace F
  have _ : LocallyCompactSpace F := IsLocalField.locallyCompactSpace F
  have _ : SecondCountableTopology F := IsLocalField.secondCountableTopology F
  have _ : μ₀.Regular := inferInstance
  let mF : MeasurableSpace F := borel F
  have hBF : @BorelSpace F _ mF := ⟨rfl⟩
  let φ : (Fin d → F) ≃ₜ+ (Fin d → F) := linearEquivToContinuousAddEquiv A
  have hchar_pi : @MeasureTheory.addEquivAddHaarChar (Fin d → F) _ _
      (@MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF)) _ _ _ φ = 1 :=
    @addEquivAddHaarChar_linearEquiv_eq_one F _ _ _ _ mF hBF d A hdet
  have hBpi : @BorelSpace (Fin d → F) _ (@MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF)) :=
    @Pi.borelSpace (Fin d) (fun _ ↦ F) _ _ (fun _ ↦ mF) _ _
  have hm_eq : m = @MeasurableSpace.pi (Fin d) (fun _ ↦ F) (fun _ ↦ mF) :=
    (@BorelSpace.measurable_eq (Fin d → F) _ m inferInstance).trans hBpi.measurable_eq.symm
  subst hm_eq
  have himg := MeasureTheory.measure_image_addEquiv μ₀ φ S
  rw [hchar_pi, one_smul] at himg
  exact himg

end SLHaar

/-! ## Section 2: Archimedean Unimodularity via Real Lie Structure -/

section ArchimedeanUnimodular

open scoped Manifold ContDiff

private lemma isUnimodularGroup_of_rclike_chart {K₀ : Type} [NontriviallyNormedField K₀]
    [CompleteSpace K₀] [NormedAlgebra ℝ K₀] [FiniteDimensional ℝ K₀]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {d : ℕ} (κ : OpenPartialHomeomorph G (Fin d → K₀))
    (h1 : (1 : G) ∈ κ.source) (hκ_1 : κ 1 = 0)
    (hmul_an : ∀ (g h : G) (x y : Fin d → K₀),
      x ∈ κ.target → y ∈ κ.target → g * κ.symm x * h * κ.symm y ∈ κ.source →
      AnalyticAt K₀
        (fun p : (Fin d → K₀) × (Fin d → K₀) ↦ κ (g * κ.symm p.1 * h * κ.symm p.2)) (x, y))
    (hinv_an : ∀ (g h : G) (x : Fin d → K₀),
      x ∈ κ.target → g * (κ.symm x)⁻¹ * h ∈ κ.source →
      AnalyticAt K₀ (fun z ↦ κ (g * (κ.symm z)⁻¹ * h)) x)
    (hlr_an : ∀ (g h : G) (x : Fin d → K₀),
      x ∈ κ.target → g * κ.symm x * h ∈ κ.source →
      AnalyticAt K₀ (fun z ↦ κ (g * κ.symm z * h)) x)
    (hconj_det : ∀ g : G,
      LinearMap.det (fderiv K₀ (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0 :
        (Fin d → K₀) →ₗ[K₀] (Fin d → K₀)) = 1)
    (hdet_abs : ∀ L : (Fin d → K₀) →L[K₀] (Fin d → K₀),
      LinearMap.det (L : (Fin d → K₀) →ₗ[K₀] (Fin d → K₀)) = 1 →
      |LinearMap.det ((L.restrictScalars ℝ) : (Fin d → K₀) →ₗ[ℝ] (Fin d → K₀))| = 1) :
    MeasureTheory.IsUnimodularGroup G := by
  let localChartAt : G → OpenPartialHomeomorph G (Fin d → K₀) :=
    fun g ↦ (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans κ
  have hlocal_src : ∀ g x : G, x ∈ (localChartAt g).source ↔ g⁻¹ * x ∈ κ.source :=
    fun g x ↦ by simp [localChartAt]
  have hlocal_tgt : ∀ g : G, (localChartAt g).target = κ.target := fun g ↦ by
    ext y; simp [localChartAt]
  have hlocal_apply : ∀ g x : G, (localChartAt g) x = κ (g⁻¹ * x) := fun _ _ ↦ rfl
  have hlocal_symm_apply : ∀ (g : G) (y : Fin d → K₀), (localChartAt g).symm y = g * κ.symm y :=
    fun g y ↦ by
      change (Homeomorph.mulLeft g⁻¹).symm (κ.symm y) = g * κ.symm y
      rw [Homeomorph.mulLeft_symm, Homeomorph.coe_mulLeft, inv_inv]
  let chartedG : ChartedSpace (Fin d → K₀) G :=
    { atlas := Set.range localChartAt
      chartAt := localChartAt
      mem_chart_source := fun g ↦ by simpa [hlocal_src] using h1
      chart_mem_atlas := fun g ↦ ⟨g, rfl⟩ }
  let I : ModelWithCorners ℝ (Fin d → K₀) (Fin d → K₀) := 𝓘(ℝ, Fin d → K₀)
  have htrans_contDiff : ∀ a b : G,
      ContDiffOn ℝ ∞ ((localChartAt a).symm.trans (localChartAt b))
        ((localChartAt a).symm.trans (localChartAt b)).source := fun a b x hx ↦ by
    have hx_tgt : x ∈ κ.target := by simpa [hlocal_tgt] using hx.1
    have hx_src : b⁻¹ * a * κ.symm x * 1 ∈ κ.source := by
      have hmem : (localChartAt a).symm x ∈ (localChartAt b).source := hx.2
      rw [hlocal_src, hlocal_symm_apply] at hmem; simpa [mul_assoc] using hmem
    have heq : ((localChartAt a).symm.trans (localChartAt b) :
        (Fin d → K₀) → (Fin d → K₀)) = fun z ↦ κ (b⁻¹ * a * κ.symm z * 1) := by
      ext z
      simp only [OpenPartialHomeomorph.trans_apply, hlocal_apply, hlocal_symm_apply, mul_assoc,
        mul_one]
    rw [heq]
    exact (((hlr_an (b⁻¹ * a) 1 x hx_tgt hx_src).contDiffAt
      (n := ∞)).restrict_scalars ℝ).contDiffWithinAt
  have hasGroupoidG : HasGroupoid G (contDiffGroupoid ∞ I) := by
    refine HasGroupoid.mk fun {e e'} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_; subst ha; subst hb
    change (localChartAt a).symm.trans (localChartAt b) ∈ (contDiffPregroupoid ∞ I).groupoid
    rw [mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid, I, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm] using htrans_contDiff a b,
      by simpa [contDiffPregroupoid, I, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm] using htrans_contDiff b a⟩
  have isManifoldG : IsManifold I ∞ G := IsManifold.mk
  have hext_tgt : ∀ p : G, (extChartAt I p).target = κ.target := fun p ↦ by
    rw [extChartAt_target, modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe,
      Set.range_id, Set.inter_univ, Set.preimage_id]; exact hlocal_tgt p
  have hext_src : ∀ (p x : G), x ∈ (extChartAt I p).source ↔ p⁻¹ * x ∈ κ.source := fun p x ↦ by
    rw [extChartAt_source]; exact hlocal_src p x
  have hext_apply : ∀ (p x : G), extChartAt I p x = κ (p⁻¹ * x) := fun _ _ ↦ rfl
  have hext_symm : ∀ (p : G) (y : Fin d → K₀), (extChartAt I p).symm y = p * κ.symm y :=
    fun p y ↦ hlocal_symm_apply p y
  have contMDiffMulG : ContMDiffMul I ∞ G := by
    refine ContMDiffMul.mk (contMDiff_iff.mpr ⟨continuous_mul, fun p₀ q₀ x hx ↦ ?_⟩)
    have hxt : x.1 ∈ κ.target ∧ x.2 ∈ κ.target := by
      have h := hx.1
      simpa only [extChartAt_prod, PartialEquiv.prod_target, Set.mem_prod, hext_tgt] using h
    have hmem : (q₀⁻¹ * p₀.1) * κ.symm x.1 * p₀.2 * κ.symm x.2 ∈ κ.source := by
      have hp := hx.2
      simp only [Set.mem_preimage, extChartAt_prod, PartialEquiv.prod_symm,
        PartialEquiv.prod_coe, hext_src, hext_symm] at hp
      simpa [mul_assoc] using hp
    have heq : (extChartAt I q₀ ∘ (fun p : G × G ↦ p.1 * p.2) ∘
        (extChartAt (I.prod I) p₀).symm) =
        fun p : (Fin d → K₀) × (Fin d → K₀) ↦
          κ ((q₀⁻¹ * p₀.1) * κ.symm p.1 * p₀.2 * κ.symm p.2) := by
      ext p
      simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm,
        PartialEquiv.prod_coe, hext_apply, hext_symm, mul_assoc]
    rw [heq]
    exact (((hmul_an (q₀⁻¹ * p₀.1) p₀.2 x.1 x.2 hxt.1 hxt.2 hmem).contDiffAt
      (n := ∞)).restrict_scalars ℝ).contDiffWithinAt
  have lieGroupG : LieGroup I ∞ G := by
    refine LieGroup.mk (contMDiff_iff.mpr ⟨continuous_inv, fun p₀ q₀ x hx ↦ ?_⟩)
    have hx_tgt : x ∈ κ.target := by have h := hx.1; rwa [hext_tgt] at h
    have hmem : q₀⁻¹ * (κ.symm x)⁻¹ * p₀⁻¹ ∈ κ.source := by
      have hp := hx.2
      rw [Set.mem_preimage, Set.mem_preimage, hext_src, hext_symm, mul_inv_rev] at hp
      simpa [mul_assoc] using hp
    have heq : (extChartAt I q₀ ∘ (fun a : G ↦ a⁻¹) ∘ (extChartAt I p₀).symm) =
        fun z ↦ κ (q₀⁻¹ * (κ.symm z)⁻¹ * p₀⁻¹) := by
      ext z; simp only [Function.comp_apply, hext_apply, hext_symm, mul_inv_rev, mul_assoc]
    rw [heq]
    exact (((hinv_an q₀⁻¹ p₀⁻¹ x hx_tgt hmem).contDiffAt
      (n := ∞)).restrict_scalars ℝ).contDiffWithinAt
  have lieGroup3 : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have lieGroup1 : LieGroup I 1 G := LieGroup.of_le (n := ∞) (by simp)
  intro g
  have hmod := LieGroup.modularCharacter_eq_abs_det_tangentAd (I := I) g
  have htop_eq : topologicalGroup_of_lieGroup I ∞ = ‹IsTopologicalGroup G› := Subsingleton.elim _ _
  rw [htop_eq] at hmod
  let ψ : (Fin d → K₀) → (Fin d → K₀) := fun x ↦ κ (g * κ.symm x * g⁻¹)
  let φ : G → G := TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) g
  have hφ_eq : ∀ x : G, φ x = g * x * g⁻¹ := fun x ↦ TauCeti.Lie.conjDiffeomorph_apply g x
  let c : PartialEquiv G (Fin d → K₀) := extChartAt I (1 : G)
  have hc_apply : ∀ x : G, c x = κ x := fun x ↦ by
    change extChartAt I (1 : G) x = κ x; rw [hext_apply, inv_one, one_mul]
  have hc_symm_apply : ∀ y : Fin d → K₀, c.symm y = κ.symm y := fun y ↦ by
    change (extChartAt I (1 : G)).symm y = κ.symm y; rw [hext_symm, one_mul]
  have hc_1 : c 1 = 0 := by rw [hc_apply, hκ_1]
  have hc_symm_0 : c.symm 0 = 1 := by rw [hc_symm_apply, ← hκ_1]; exact κ.left_inv h1
  have hc_1_src : (1 : G) ∈ c.source := by
    change (1 : G) ∈ (extChartAt I (1 : G)).source; rwa [hext_src, inv_one, one_mul]
  have h0_tgt : (0 : Fin d → K₀) ∈ κ.target := hκ_1 ▸ κ.map_source h1
  have hc_0_tgt : (0 : Fin d → K₀) ∈ c.target := by
    change (0 : Fin d → K₀) ∈ (extChartAt I (1 : G)).target; rwa [hext_tgt]
  have hc_open_tgt : IsOpen c.target := by
    change IsOpen (extChartAt I (1 : G)).target; rw [hext_tgt]; exact κ.open_target
  have hc_open_src : IsOpen c.source := by
    change IsOpen (extChartAt I (1 : G)).source; rw [extChartAt_source]
    exact (localChartAt 1).open_source
  have hc_mdiff : MDifferentiableAt I I c (1 : G) :=
    (contMDiffAt_extChartAt (I := I) (n := ∞) (x := (1 : G))).mdifferentiableAt (by simp)
  have hc_symm_mdiff : MDifferentiableAt I I c.symm (0 : Fin d → K₀) := by
    have hcont : ContMDiffWithinAt I I ∞ c.symm c.target 0 :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (1 : G)) 0 hc_0_tgt
    exact (hcont.contMDiffAt (hc_open_tgt.mem_nhds hc_0_tgt)).mdifferentiableAt (by simp)
  have hφ_mdiff : MDifferentiableAt I I φ (1 : G) :=
    ((TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) g).mdifferentiable (by simp) (1 : G))
  have hT_comp_inv :
      (mfderiv I I c (1 : G)).comp (mfderiv I I c.symm (0 : Fin d → K₀)) =
        ContinuousLinearMap.id ℝ (Fin d → K₀) := by
    have hev : (c ∘ c.symm) =ᶠ[𝓝 (0 : Fin d → K₀)] id :=
      Filter.eventually_of_mem (hc_open_tgt.mem_nhds hc_0_tgt) fun y hy ↦ c.right_inv hy
    have h1' : mfderiv I I (c ∘ c.symm) (0 : Fin d → K₀) =
        (mfderiv I I c (c.symm 0)).comp (mfderiv I I c.symm (0 : Fin d → K₀)) :=
      mfderiv_comp (0 : Fin d → K₀) (by rwa [hc_symm_0]) hc_symm_mdiff
    have h2' : mfderiv I I (c ∘ c.symm) (0 : Fin d → K₀) =
        ContinuousLinearMap.id ℝ (Fin d → K₀) := by
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    ext v
    have hv := congrArg (fun T : _ →L[ℝ] _ ↦ T v) (h1'.symm.trans h2')
    change (mfderiv I I c (1 : G)) ((mfderiv I I c.symm (0 : Fin d → K₀)) v) = v
    rw [← hc_symm_0]
    exact hv
  have hT_inv_comp :
      (mfderiv I I c.symm (0 : Fin d → K₀)).comp (mfderiv I I c (1 : G)) =
        ContinuousLinearMap.id ℝ (Fin d → K₀) := by
    have hev : (c.symm ∘ c) =ᶠ[𝓝 (1 : G)] id :=
      Filter.eventually_of_mem (hc_open_src.mem_nhds hc_1_src) fun x hx ↦ c.left_inv hx
    have h1' : mfderiv I I (c.symm ∘ c) (1 : G) =
        (mfderiv I I c.symm (c 1)).comp (mfderiv I I c (1 : G)) :=
      mfderiv_comp (1 : G) (by rwa [hc_1]) hc_mdiff
    have h2' : mfderiv I I (c.symm ∘ c) (1 : G) = ContinuousLinearMap.id ℝ (Fin d → K₀) := by
      rw [hev.mfderiv_eq, mfderiv_id]; rfl
    ext v
    have hv := congrArg (fun T : _ →L[ℝ] _ ↦ T v) (h1'.symm.trans h2')
    change (mfderiv I I c.symm (0 : Fin d → K₀)) ((mfderiv I I c (1 : G)) v) = v
    rw [← hc_1]
    exact hv
  let T_equiv : (Fin d → K₀) ≃L[ℝ] (Fin d → K₀) :=
    { toFun := mfderiv I I c (1 : G)
      invFun := mfderiv I I c.symm (0 : Fin d → K₀)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v ↦ ContinuousLinearMap.ext_iff.mp hT_inv_comp v
      right_inv := fun v ↦ ContinuousLinearMap.ext_iff.mp hT_comp_inv v
      continuous_toFun := (mfderiv I I c (1 : G)).continuous
      continuous_invFun := (mfderiv I I c.symm (0 : Fin d → K₀)).continuous }
  have hconj_ev : (c ∘ φ ∘ c.symm) =ᶠ[𝓝 (0 : Fin d → K₀)] ψ :=
    Filter.Eventually.of_forall fun y ↦ by simp only [Function.comp_apply, hc_apply, hφ_eq,
      hc_symm_apply, ψ]
  have hcomp_mf : mfderiv I I (c ∘ φ ∘ c.symm) 0 =
      (mfderiv I I c (1 : G)).comp ((mfderiv I I φ (1 : G)).comp
        (mfderiv I I c.symm (0 : Fin d → K₀))) := by
    have hφ1 : φ (1 : G) = 1 := by rw [hφ_eq]; simp
    have hφ_mdiff' : MDifferentiableAt I I φ (c.symm 0) := by rwa [hc_symm_0]
    have hm1 := hφ_mdiff'.comp (0 : Fin d → K₀) hc_symm_mdiff
    have h_cm : MDifferentiableAt I I c ((φ ∘ c.symm) 0) := by
      change MDifferentiableAt I I c (φ (c.symm 0))
      rwa [hc_symm_0, hφ1]
    have hm2 := mfderiv_comp (0 : Fin d → K₀) h_cm hm1
    have hm3 := mfderiv_comp (0 : Fin d → K₀) hφ_mdiff' hc_symm_mdiff
    rw [hc_symm_0] at hm3
    have h_eq1 : (φ ∘ c.symm) 0 = 1 := by change φ (c.symm 0) = 1; rw [hc_symm_0, hφ1]
    rw [h_eq1] at hm2
    exact hm2.trans (by rw [hm3])
  let A_clm : (Fin d → K₀) →L[K₀] (Fin d → K₀) := fderiv K₀ ψ 0
  have hψ_an : AnalyticAt K₀ ψ 0 := hlr_an g g⁻¹ 0 h0_tgt (by
    have hκ_symm_0 : κ.symm 0 = 1 := by rw [← hκ_1]; exact κ.left_inv h1
    simpa [hκ_symm_0] using h1)
  have hψ_mf : mfderiv I I ψ 0 = A_clm.restrictScalars ℝ :=
    (hψ_an.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.mfderiv
  have hconj_mf : (mfderiv I I c (1 : G)).comp ((mfderiv I I φ (1 : G)).comp
      (mfderiv I I c.symm (0 : Fin d → K₀))) = A_clm.restrictScalars ℝ := by
    rw [← hcomp_mf, ← hψ_mf]
    exact hconj_ev.mfderiv_eq
  have had_conj : (TauCeti.Lie.tangentAd (I := I) g).toLinearMap =
      T_equiv.symm.toLinearEquiv.toLinearMap.comp
        (((A_clm.restrictScalars ℝ) : (Fin d → K₀) →ₗ[ℝ] (Fin d → K₀)).comp
          T_equiv.toLinearEquiv.toLinearMap) := by
    refine LinearMap.ext fun v ↦ ?_
    have had_eq : (TauCeti.Lie.tangentAd (I := I) g) v = mfderiv I I φ (1 : G) v := by
      rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
    change (TauCeti.Lie.tangentAd (I := I) g) v = _
    rw [had_eq]
    have hv1 := congrArg (fun S : (Fin d → K₀) →L[ℝ] (Fin d → K₀) ↦ S (T_equiv v)) hconj_mf
    have hv2 := congrArg T_equiv.symm hv1
    have hv_in : (mfderiv I I c.symm (0 : Fin d → K₀)) (T_equiv v) = v :=
      ContinuousLinearMap.ext_iff.mp hT_inv_comp v
    have hv_out : T_equiv.symm ((mfderiv I I c (1 : G)) ((mfderiv I I φ (1 : G)) v)) =
        mfderiv I I φ (1 : G) v :=
      ContinuousLinearMap.ext_iff.mp hT_inv_comp (mfderiv I I φ (1 : G) v)
    change mfderiv I I φ (1 : G) v = T_equiv.symm ((A_clm.restrictScalars ℝ) (T_equiv v))
    rw [← hv_out]
    conv_lhs => rw [← hv_in]
    exact hv2
  have hdet_eq : LinearMap.det (TauCeti.Lie.tangentAd (I := I) g).toLinearMap =
      LinearMap.det ((A_clm.restrictScalars ℝ) : (Fin d → K₀) →ₗ[ℝ] (Fin d → K₀)) := by
    rw [had_conj]
    exact LinearMap.det_conj _ T_equiv.symm.toLinearEquiv
  have hdet_abs_1 : |LinearMap.det (TauCeti.Lie.tangentAd (I := I) g).toLinearMap| = 1 := by
    rw [hdet_eq]
    exact hdet_abs A_clm (hconj_det g)
  rw [hdet_abs_1] at hmod
  exact NNReal.coe_injective hmod

section BaseChangeTransport

open scoped TensorProduct

private lemma continuous_symm_of_isHomeomorph {F K₀ : Type*} [Field F] [Field K₀]
    [TopologicalSpace F] [TopologicalSpace K₀] (e : F ≃+* K₀) (he : IsHomeomorph e) :
    Continuous e.symm := by
  let h : F ≃ₜ K₀ := he.homeomorph e
  have hfun : (e.symm : K₀ → F) = h.symm := by
    ext y
    exact e.injective ((e.apply_symm_apply y).trans (h.apply_symm_apply y).symm)
  rw [hfun]
  exact h.continuous_symm

private lemma groupLike_baseChange_eq_one {F : Type u} [Field F] {K₀ : Type} [Field K₀]
    (e : F ≃+* K₀) (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hgl : ∀ x : GroupLike F G.obj, x = 1)
    [Algebra F K₀] (hAlg : ∀ r : F, algebraMap F K₀ r = e r)
    (z : GroupLike K₀ (G.baseChange (K := K₀)).obj) : z = 1 := by
  let eF_K0 : F ≃ₐ[F] K₀ := { e with commutes' := fun r ↦ (hAlg r).symm }
  let eH : G.obj ≃ₐ[F] (G.baseChange (K := K₀)).obj :=
    (Algebra.TensorProduct.lid F G.obj).symm.trans (Algebra.TensorProduct.congr eF_K0 AlgEquiv.refl)
  have heH_apply : ∀ h : G.obj, eH h = (1 : K₀) ⊗ₜ[F] h := fun h ↦ by
    simp [eH, Algebra.TensorProduct.lid_symm_apply]
  let x : G.obj := eH.symm z.1
  have hz_eq : z.1 = (1 : K₀) ⊗ₜ[F] x := by
    rw [← heH_apply x]
    exact (eH.apply_symm_apply z.1).symm
  have hcounit : CoalgebraStruct.counit (R := F) x = 1 := by
    have h1 : CoalgebraStruct.counit (R := K₀) z.1 = 1 := z.2.counit_eq_one
    rw [hz_eq] at h1
    have h2 : CoalgebraStruct.counit (R := K₀) ((1 : K₀) ⊗ₜ[F] x) =
        e (CoalgebraStruct.counit (R := F) x) := by
      simp [Algebra.smul_def, hAlg]
    rw [h2] at h1
    exact e.injective (h1.trans (map_one e).symm)
  let Φ1 : TensorProduct F G.obj G.obj ≃ₗ[F] TensorProduct F K₀ (TensorProduct F G.obj G.obj) :=
    (TensorProduct.lid F (TensorProduct F G.obj G.obj)).symm.trans
      (TensorProduct.congr eF_K0.toLinearEquiv (LinearEquiv.refl F _))
  let Φ2 : TensorProduct F K₀ (TensorProduct F G.obj G.obj) ≃ₗ[F]
      TensorProduct K₀ (G.baseChange (K := K₀)).obj (G.baseChange (K := K₀)).obj :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange F K₀ G.obj G.obj).restrictScalars F
  let Φ := Φ1.trans Φ2
  have hΦ_tmul : ∀ a b : G.obj,
      Φ (a ⊗ₜ[F] b) = ((1 : K₀) ⊗ₜ[F] a) ⊗ₜ[K₀] ((1 : K₀) ⊗ₜ[F] b) := by
    intro a b
    simp [Φ, Φ1, Φ2]
  have hcomul : CoalgebraStruct.comul (R := F) x = x ⊗ₜ[F] x := by
    apply Φ.injective
    have hL : Φ (CoalgebraStruct.comul (R := F) x) =
        CoalgebraStruct.comul (R := K₀) ((1 : K₀) ⊗ₜ[F] x) := by
      rw [Coalgebra.baseChange_comul_tmul K₀ (1 : K₀) x]
      simp [Φ, Φ1, Φ2]
    rw [hL, ← hz_eq, z.2.comul_eq_tmul_self, hz_eq, hΦ_tmul x x]
  have hx1 : x = 1 := congrArg GroupLike.val (hgl (GroupLike.mk x ⟨hcounit, hcomul⟩))
  ext
  rw [hz_eq, hx1]
  rfl

@[instance_reducible]
private noncomputable def hopfAlgebraOfAlgEquiv {K : Type} [Field K] {H₀ : Type} [CommRing H₀]
    [Algebra K H₀] {H : Type*} [CommRing H] [HopfAlgebra K H] (e : H₀ ≃ₐ[K] H) :
    HopfAlgebra K H₀ :=
  let mSS := TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
  let _ : CoalgebraStruct K H₀ :=
    { comul := mSS ∘ₗ CoalgebraStruct.comul.comp e.toLinearMap
      counit := CoalgebraStruct.counit.comp e.toLinearMap }
  let _ : Coalgebra K H₀ :=
    { coassoc := by
        ext x
        have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := K) (A := H)) (e x)
        simp only [LinearMap.comp_apply] at hco ⊢
        let map1 := TensorProduct.map mSS e.symm.toLinearMap
        let map2 := TensorProduct.map e.symm.toLinearMap mSS
        have hassoc : ∀ z, (TensorProduct.assoc K H₀ H₀ H₀) (map1 z) =
            map2 ((TensorProduct.assoc K H H H) z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul u c =>
              induction u using TensorProduct.inductionOn with
              | tmul a b => rfl
              | add u₁ u₂ hu₁ hu₂ =>
                  rw [TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂, map_add, map_add]
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        have hL1 : (LinearMap.rTensor H₀ CoalgebraStruct.comul) (CoalgebraStruct.comul x) =
            map1 ((LinearMap.rTensor H CoalgebraStruct.comul) (CoalgebraStruct.comul (e x))) := by
          change (LinearMap.rTensor H₀ CoalgebraStruct.comul)
            (mSS (CoalgebraStruct.comul (e x))) = _
          induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
          | tmul a₁ b₁ =>
              change CoalgebraStruct.comul (e.symm a₁) ⊗ₜ[K] e.symm b₁ =
                map1 (CoalgebraStruct.comul a₁ ⊗ₜ[K] b₁)
              have hcs : CoalgebraStruct.comul (R := K) (e.symm a₁) =
                  mSS (CoalgebraStruct.comul a₁) := by
                change mSS (CoalgebraStruct.comul (e (e.symm a₁))) = _; simp
              rw [hcs]
              induction (CoalgebraStruct.comul (R := K) a₁) using TensorProduct.inductionOn with
              | tmul c₁ d₁ => simp [map1, mSS]
              | add u v hu hv =>
                  rw [map_add, TensorProduct.add_tmul]
                  simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
                  exact congrArg₂ (· + ·) hu hv
          | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
        have hR : (LinearMap.lTensor H₀ CoalgebraStruct.comul) (CoalgebraStruct.comul x) =
            map2 ((LinearMap.lTensor H CoalgebraStruct.comul) (CoalgebraStruct.comul (e x))) := by
          change (LinearMap.lTensor H₀ CoalgebraStruct.comul)
            (mSS (CoalgebraStruct.comul (e x))) = _
          induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
          | tmul a₁ b₁ =>
              change e.symm a₁ ⊗ₜ[K] CoalgebraStruct.comul (e.symm b₁) =
                map2 (a₁ ⊗ₜ[K] CoalgebraStruct.comul b₁)
              have hcs : CoalgebraStruct.comul (R := K) (e.symm b₁) =
                  mSS (CoalgebraStruct.comul b₁) := by
                change mSS (CoalgebraStruct.comul (e (e.symm b₁))) = _; simp
              rw [hcs]
              induction (CoalgebraStruct.comul (R := K) b₁) using TensorProduct.inductionOn with
              | tmul c₁ d₁ => simp [map2, mSS]
              | add u v hu hv =>
                  rw [map_add, TensorProduct.tmul_add]
                  simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
                  exact congrArg₂ (· + ·) hu hv
          | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
        change (TensorProduct.assoc K H₀ H₀ H₀)
            ((LinearMap.rTensor H₀ CoalgebraStruct.comul) (CoalgebraStruct.comul x)) =
          (LinearMap.lTensor H₀ CoalgebraStruct.comul) (CoalgebraStruct.comul x)
        rw [hL1, hassoc]
        exact (congrArg map2 hco).trans hR.symm
      rTensor_counit_comp_comul := by
        ext x
        have hco :=
          LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := K) (A := H)) (e x)
        simp only [LinearMap.comp_apply] at hco ⊢
        have h1 : (LinearMap.rTensor H₀ CoalgebraStruct.counit)
              (mSS (CoalgebraStruct.comul (e x))) =
            TensorProduct.map LinearMap.id e.symm.toLinearMap
              ((LinearMap.rTensor H CoalgebraStruct.counit) (CoalgebraStruct.comul (e x))) := by
          change (TensorProduct.map CoalgebraStruct.counit LinearMap.id)
              (mSS (CoalgebraStruct.comul (e x))) = _
          induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
          | tmul a₁ b₁ =>
              change CoalgebraStruct.counit (R := K) (e (e.symm a₁)) ⊗ₜ[K] e.symm b₁ = _
              simp
          | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
        change (LinearMap.rTensor H₀ CoalgebraStruct.counit) (mSS (CoalgebraStruct.comul (e x))) =
            ((TensorProduct.mk K K H₀) 1) x
        rw [h1, hco]; simp
      lTensor_counit_comp_comul := by
        ext x
        have hco :=
          LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := K) (A := H)) (e x)
        simp only [LinearMap.comp_apply] at hco ⊢
        have h1 : (LinearMap.lTensor H₀ CoalgebraStruct.counit)
              (mSS (CoalgebraStruct.comul (e x))) =
            TensorProduct.map e.symm.toLinearMap LinearMap.id
              ((LinearMap.lTensor H CoalgebraStruct.counit) (CoalgebraStruct.comul (e x))) := by
          change (TensorProduct.map LinearMap.id CoalgebraStruct.counit)
              (mSS (CoalgebraStruct.comul (e x))) = _
          induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
          | tmul a₁ b₁ =>
              change e.symm a₁ ⊗ₜ[K] CoalgebraStruct.counit (R := K) (e (e.symm b₁)) = _
              simp
          | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
        change (LinearMap.lTensor H₀ CoalgebraStruct.counit) (mSS (CoalgebraStruct.comul (e x))) =
            ((TensorProduct.mk K H₀ K).flip 1) x
        rw [h1, hco]; simp }
  let _ : Bialgebra K H₀ :=
    { counit_one := by change CoalgebraStruct.counit (R := K) (e 1) = 1; simp
      mul_compr₂_counit := by
        ext x y
        change CoalgebraStruct.counit (R := K) (e (x * y)) =
          CoalgebraStruct.counit (R := K) (e x) * CoalgebraStruct.counit (R := K) (e y); simp
      comul_one := by
        change mSS (CoalgebraStruct.comul (R := K) (e 1)) = 1
        simp [mSS, Algebra.TensorProduct.one_def]
      mul_compr₂_comul := by
        ext x y
        change mSS (CoalgebraStruct.comul (R := K) (e (x * y))) =
          mSS (CoalgebraStruct.comul (R := K) (e x)) * mSS (CoalgebraStruct.comul (R := K) (e y))
        rw [map_mul, Bialgebra.comul_mul]
        exact (map_mul (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) _ _) }
  let _ : HopfAlgebraStruct K H₀ :=
    { antipode := e.symm.toLinearMap ∘ₗ (HopfAlgebraStruct.antipode K).comp e.toLinearMap }
  have hmul_eq : ∀ z : TensorProduct K H H,
      (LinearMap.mul' K H₀) (mSS z) = e.symm ((LinearMap.mul' K H) z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [mSS]
    | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
  have hcounit_eq : ∀ x : H₀, (Algebra.linearMap K H₀) (CoalgebraStruct.counit x) =
      e.symm ((Algebra.linearMap K H) (CoalgebraStruct.counit (e x))) := fun x ↦ by
    change (algebraMap K H₀) (CoalgebraStruct.counit (R := K) (e x)) =
      e.symm ((algebraMap K H) (CoalgebraStruct.counit (R := K) (e x))); simp
  { mul_antipode_rTensor_comul := by
      ext x
      have hco := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_rTensor_comul (R := K) (A := H)) (e x)
      simp only [LinearMap.comp_apply] at hco ⊢
      have hm' : (LinearMap.rTensor H₀ (HopfAlgebraStruct.antipode K))
          (mSS (CoalgebraStruct.comul (e x))) =
          mSS ((LinearMap.rTensor H (HopfAlgebraStruct.antipode K))
            (CoalgebraStruct.comul (e x))) := by
        change (TensorProduct.map (HopfAlgebraStruct.antipode K) LinearMap.id)
          (mSS (CoalgebraStruct.comul (e x))) = _
        induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
        | tmul a₁ b₁ =>
            change e.symm ((HopfAlgebraStruct.antipode K) (e (e.symm a₁))) ⊗ₜ[K] e.symm b₁ = _
            simp [mSS]
        | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
      have h1 : (LinearMap.mul' K H₀) ((LinearMap.rTensor H₀ (HopfAlgebraStruct.antipode K))
          (CoalgebraStruct.comul x)) =
          e.symm ((LinearMap.mul' K H) ((LinearMap.rTensor H (HopfAlgebraStruct.antipode K))
            (CoalgebraStruct.comul (e x)))) := by
        change (LinearMap.mul' K H₀) ((LinearMap.rTensor H₀ (HopfAlgebraStruct.antipode K))
          (mSS (CoalgebraStruct.comul (e x)))) = _
        rw [hm', hmul_eq]
      exact (h1.trans (congrArg e.symm hco)).trans (hcounit_eq x).symm
    mul_antipode_lTensor_comul := by
      ext x
      have hco := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_lTensor_comul (R := K) (A := H)) (e x)
      simp only [LinearMap.comp_apply] at hco ⊢
      have hm' : (LinearMap.lTensor H₀ (HopfAlgebraStruct.antipode K))
          (mSS (CoalgebraStruct.comul (e x))) =
          mSS ((LinearMap.lTensor H (HopfAlgebraStruct.antipode K))
            (CoalgebraStruct.comul (e x))) := by
        change (TensorProduct.map LinearMap.id (HopfAlgebraStruct.antipode K))
          (mSS (CoalgebraStruct.comul (e x))) = _
        induction (CoalgebraStruct.comul (R := K) (e x)) using TensorProduct.inductionOn with
        | tmul a₁ b₁ =>
            change e.symm a₁ ⊗ₜ[K] e.symm ((HopfAlgebraStruct.antipode K) (e (e.symm b₁))) = _
            simp [mSS]
        | add u v hu hv => simp only [map_add] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
      have h1 : (LinearMap.mul' K H₀) ((LinearMap.lTensor H₀ (HopfAlgebraStruct.antipode K))
          (CoalgebraStruct.comul x)) =
          e.symm ((LinearMap.mul' K H) ((LinearMap.lTensor H (HopfAlgebraStruct.antipode K))
            (CoalgebraStruct.comul (e x)))) := by
        change (LinearMap.mul' K H₀) ((LinearMap.lTensor H₀ (HopfAlgebraStruct.antipode K))
          (mSS (CoalgebraStruct.comul (e x)))) = _
        rw [hm', hmul_eq]
      exact (h1.trans (congrArg e.symm hco)).trans (hcounit_eq x).symm }

private noncomputable def rationalPointsDescentEquiv
    {F : Type u} [NontriviallyNormedField F] {K₀ : Type} [NontriviallyNormedField K₀]
    (e : F ≃+* K₀) (he_cont : Continuous e) (he_symm_cont : Continuous e.symm)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    [Algebra F K₀] (hAlg : ∀ r : F, algebraMap F K₀ r = e r)
    (G₀ : FiniteTypeCommHopfAlgCat.{0, 0} K₀)
    (e₀ : G₀.obj ≃ₐ[K₀] (G.baseChange (K := K₀)).obj)
    (he₀_comul : ∀ z, CoalgebraStruct.comul (R := K₀) (e₀ z) =
      TensorProduct.map e₀.toLinearMap e₀.toLinearMap (CoalgebraStruct.comul (R := K₀) z)) :
    RationalPoints F G ≃ₜ* RationalPoints K₀ G₀ := by
  let _ := TauCeti.PointTopology.topology (k := F) (A := G.obj) (R := F)
  let _ := TauCeti.PointTopology.topology (k := K₀) (A := G₀.obj) (R := K₀)
  let eF_K0 : F ≃ₐ[F] K₀ := { e with commutes' := fun r ↦ (hAlg r).symm }
  let e_alg : K₀ ≃ₐ[F] F := eF_K0.symm
  let liftG (g : RationalPoints F G) : (G.baseChange (K := K₀)).obj →ₐ[K₀] K₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId K₀ K₀) (eF_K0.toAlgHom.comp g.ofConv)
      (fun _ _ ↦ Commute.all _ _)
  let toFun : RationalPoints F G → RationalPoints K₀ G₀ := fun g ↦
    toConv ((liftG g).comp e₀.toAlgHom)
  let invFun : RationalPoints K₀ G₀ → RationalPoints F G := fun g₀ ↦
    toConv ((e_alg.toAlgHom.comp ((g₀.ofConv.comp e₀.symm.toAlgHom).restrictScalars F)).comp
      Algebra.TensorProduct.includeRight)
  have hleft : ∀ g : RationalPoints F G, invFun (toFun g) = g := fun g ↦ by
    apply WithConv.ofConv_injective; ext h; simp [invFun, toFun, liftG, e_alg, eF_K0]
  have hright : ∀ g₀ : RationalPoints K₀ G₀, toFun (invFun g₀) = g₀ := fun g₀ ↦ by
    apply WithConv.ofConv_injective; ext z
    have hlift : liftG (invFun g₀) (e₀ z) = g₀.ofConv (e₀.symm (e₀ z)) := by
      induction (e₀ z) using TensorProduct.inductionOn with
      | tmul a h =>
          have hsmul : a • ((1 : K₀) ⊗ₜ[F] h) = a ⊗ₜ[F] h := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hinv : (invFun g₀).ofConv h = e_alg (g₀.ofConv (e₀.symm (1 ⊗ₜ[F] h))) := by
            simp [invFun]
          calc liftG (invFun g₀) (a ⊗ₜ[F] h)
              = a * eF_K0 ((invFun g₀).ofConv h) := by simp [liftG]
            _ = a * g₀.ofConv (e₀.symm (1 ⊗ₜ[F] h)) := by rw [hinv]; simp [e_alg, eF_K0]
            _ = a • g₀.ofConv (e₀.symm (1 ⊗ₜ[F] h)) := (smul_eq_mul a _).symm
            _ = g₀.ofConv (e₀.symm (a • ((1 : K₀) ⊗ₜ[F] h))) := by rw [← map_smul, ← map_smul]
            _ = g₀.ofConv (e₀.symm (a ⊗ₜ[F] h)) := by rw [hsmul]
      | add p q hp hq => simp only [map_add, hp, hq]
    simpa [toFun] using hlift
  have hmul : ∀ x y : RationalPoints F G, toFun (x * y) = toFun x * toFun y := fun x y ↦ by
    apply WithConv.ofConv_injective; ext z
    let R₁ := Coalgebra.Repr.arbitrary K₀ z
    have hconv1 : (toConv (toFun x * toFun y).ofConv.toLinearMap).ofConv z =
        (toConv (toFun x).ofConv.toLinearMap * toConv (toFun y).ofConv.toLinearMap).ofConv z := by
      rw [← AlgHom.toLinearMap_convMul]
    have hR : (toFun x * toFun y).ofConv z =
        ∑ i ∈ R₁.index, liftG x (e₀ (R₁.left i)) * liftG y (e₀ (R₁.right i)) := by
      change (toConv (toFun x * toFun y).ofConv.toLinearMap).ofConv z = _
      rw [hconv1, Coalgebra.Repr.convMul_apply R₁]; rfl
    have hxy_mul : ∀ w : (G.baseChange (K := K₀)).obj,
        liftG (x * y) w =
          (toConv (liftG x).toLinearMap * toConv (liftG y).toLinearMap).ofConv w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul a h =>
          let Rh := Coalgebra.Repr.arbitrary F h
          have hxy : (x * y).ofConv h =
              ∑ i ∈ Rh.index, x.ofConv (Rh.left i) * y.ofConv (Rh.right i) := by
            have hconv : (toConv (x * y).ofConv.toLinearMap).ofConv h =
                (toConv x.ofConv.toLinearMap * toConv y.ofConv.toLinearMap).ofConv h := by
              rw [← AlgHom.toLinearMap_convMul]
            change (toConv (x * y).ofConv.toLinearMap).ofConv h = _
            rw [hconv, Coalgebra.Repr.convMul_apply Rh]; rfl
          have hR_comul : ∑ i ∈ Rh.index,
              (a ⊗ₜ[F] Rh.left i) ⊗ₜ[K₀] ((1 : K₀) ⊗ₜ[F] Rh.right i) =
              CoalgebraStruct.comul (R := K₀) (a ⊗ₜ[F] h) := by
            rw [Coalgebra.baseChange_comul_tmul K₀ a h, ← Rh.eq, TensorProduct.tmul_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
          let R₂ : Coalgebra.Repr K₀ (a ⊗ₜ[F] h) (↑G.obj × ↑G.obj) :=
            { index := Rh.index
              left := fun i ↦ a ⊗ₜ[F] Rh.left i
              right := fun i ↦ (1 : K₀) ⊗ₜ[F] Rh.right i
              eq := hR_comul }
          rw [Coalgebra.Repr.convMul_apply R₂]
          simp only [liftG, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
            Function.comp_apply, Algebra.ofId_apply,
            Algebra.algebraMap_self, RingHom.id_apply, hxy, map_sum, Finset.mul_sum, R₂]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change a * eF_K0 (x.ofConv (Rh.left i) * y.ofConv (Rh.right i)) =
            (a * eF_K0 (x.ofConv (Rh.left i))) * (1 * eF_K0 (y.ofConv (Rh.right i)))
          rw [map_mul, one_mul, mul_assoc]
      | add p q hp hq => simp only [map_add, hp, hq]
    have hL : (toFun (x * y)).ofConv z =
        ∑ i ∈ R₁.index, liftG x (e₀ (R₁.left i)) * liftG y (e₀ (R₁.right i)) := by
      change liftG (x * y) (e₀ z) = _
      rw [hxy_mul (e₀ z)]
      let R₃ : Coalgebra.Repr K₀ (e₀ z) (G₀.obj × G₀.obj) :=
        { index := R₁.index
          left := fun i ↦ e₀ (R₁.left i)
          right := fun i ↦ e₀ (R₁.right i)
          eq := by rw [he₀_comul z, ← R₁.eq, map_sum]; simp [TensorProduct.map_tmul] }
      rw [Coalgebra.Repr.convMul_apply R₃]; rfl
    exact hL.trans hR.symm
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := hmul
      continuous_toFun := by
        refine continuous_induced_rng.mpr ?_
        rw [TauCeti.PointTopology.continuous_iff]
        intro z
        change Continuous fun y : RationalPoints F G ↦ liftG y (e₀ z)
        induction (e₀ z) using TensorProduct.inductionOn with
        | tmul a h =>
            have hfun : (fun y : RationalPoints F G ↦ liftG y (a ⊗ₜ[F] h)) =
                fun y ↦ a * e (y.ofConv h) := by
              ext y; simp [liftG, eF_K0]
            rw [hfun]
            exact continuous_const.mul
              (he_cont.comp ((TauCeti.PointTopology.continuous_eval h).comp continuous_induced_dom))
        | add p q hp hq =>
            have hfun : (fun y : RationalPoints F G ↦ liftG y (p + q)) =
                fun y ↦ liftG y p + liftG y q := by
              ext y; simp
            rw [hfun]
            exact hp.add hq
      continuous_invFun := by
        refine continuous_induced_rng.mpr ?_
        rw [TauCeti.PointTopology.continuous_iff]
        intro h
        have hfun : (fun y : RationalPoints K₀ G₀ ↦ ((WithConv.ofConv ∘ invFun) y) h) =
            fun y ↦ e.symm (y.ofConv (e₀.symm ((1 : K₀) ⊗ₜ[F] h))) := by
          ext y; simp [invFun, e_alg, eF_K0]
        rw [hfun]
        exact he_symm_cont.comp
          ((TauCeti.PointTopology.continuous_eval (e₀.symm ((1 : K₀) ⊗ₜ[F] h))).comp
            continuous_induced_dom) }

end BaseChangeTransport

end ArchimedeanUnimodular

/-! ## Section 3: Non-Archimedean Unimodularity via Ultrametric Small-Ball Invariance -/

section NonarchimedeanUnimodular

private lemma pi_norm_add_le_max {F : Type u} [NontriviallyNormedField F]
    (hNA : ¬ NormedField.IsArchimedean F) (d : ℕ) (x y : Fin d → F) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have hnonarch : IsNonarchimedean (norm : F → ℝ) :=
    (NormedField.not_isArchimedean_iff_isNonarchimedean F).mp hNA
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))).mpr fun i ↦ ?_
  exact (hnonarch (x i) (y i)).trans
    (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))

private lemma discreteTopology_of_chart_finZero {F : Type u} [NontriviallyNormedField F]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (κ : OpenPartialHomeomorph G (Fin 0 → F)) (h1 : (1 : G) ∈ κ.source) :
    DiscreteTopology G := by
  have hsrc : κ.source = ({1} : Set G) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
    have hκ : κ x = κ 1 := Subsingleton.elim _ _
    exact κ.injOn hx h1 hκ
  have h1_open : IsOpen ({1} : Set G) := hsrc ▸ κ.open_source
  refine discreteTopology_iff_isOpen_singleton.mpr fun g ↦ ?_
  have himg : ((fun x : G ↦ g * x) '' ({1} : Set G)) = {g} := by simp
  rw [← himg]
  exact (Homeomorph.mulLeft g).isOpenMap _ h1_open

private lemma fderiv_mul_at_zero_eq_add {F : Type u} [NontriviallyNormedField F]
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (κ : OpenPartialHomeomorph G (Fin d → F))
    (hm00 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0))
    (hdx : fderiv F (fun x ↦ κ (κ.symm x * κ.symm 0)) 0 = ContinuousLinearMap.id F (Fin d → F))
    (hdy : fderiv F (fun y ↦ κ (κ.symm 0 * κ.symm y)) 0 = ContinuousLinearMap.id F (Fin d → F)) :
    fderiv F (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0) =
      ContinuousLinearMap.fst F (Fin d → F) (Fin d → F) +
        ContinuousLinearMap.snd F (Fin d → F) (Fin d → F) := by
  let m : (Fin d → F) × (Fin d → F) → Fin d → F := fun p ↦ κ (κ.symm p.1 * κ.symm p.2)
  have hm_diff : DifferentiableAt F m (0, 0) := hm00.differentiableAt
  have h_inl : (fderiv F m (0, 0)).comp (ContinuousLinearMap.inl F (Fin d → F) (Fin d → F)) =
      ContinuousLinearMap.id F (Fin d → F) := by
    let g_inl : (Fin d → F) → (Fin d → F) × (Fin d → F) := fun x ↦ (x, 0)
    have hf : fderiv F g_inl 0 = ContinuousLinearMap.inl F (Fin d → F) (Fin d → F) :=
      ((hasFDerivAt_id (0 : Fin d → F)).prodMk (hasFDerivAt_const (0 : Fin d → F) 0)).fderiv
    have hcomp : fderiv F (m ∘ g_inl) 0 =
        (fderiv F m (0, 0)).comp (ContinuousLinearMap.inl F (Fin d → F) (Fin d → F)) := by
      rw [← hf]
      exact fderiv_comp 0 hm_diff (differentiableAt_id.prodMk (differentiableAt_const _))
    exact hcomp.symm.trans hdx
  have h_inr : (fderiv F m (0, 0)).comp (ContinuousLinearMap.inr F (Fin d → F) (Fin d → F)) =
      ContinuousLinearMap.id F (Fin d → F) := by
    let g_inr : (Fin d → F) → (Fin d → F) × (Fin d → F) := fun y ↦ (0, y)
    have hf : fderiv F g_inr 0 = ContinuousLinearMap.inr F (Fin d → F) (Fin d → F) :=
      ((hasFDerivAt_const (0 : Fin d → F) 0).prodMk (hasFDerivAt_id (0 : Fin d → F))).fderiv
    have hcomp : fderiv F (m ∘ g_inr) 0 =
        (fderiv F m (0, 0)).comp (ContinuousLinearMap.inr F (Fin d → F) (Fin d → F)) := by
      rw [← hf]
      exact fderiv_comp 0 hm_diff ((differentiableAt_const _).prodMk differentiableAt_id)
    exact hcomp.symm.trans hdy
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have h1' := congrArg (fun T : (Fin d → F) →L[F] (Fin d → F) ↦ T p.1) h_inl
  have h2' := congrArg (fun T : (Fin d → F) →L[F] (Fin d → F) ↦ T p.2) h_inr
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] at h1' h2'
  have hsplit : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  conv_lhs => rw [hsplit, map_add, h1', h2']
  simp

private lemma nonarchimedean_chart_smallBall_translate {F : Type u} [NontriviallyNormedField F]
    [CompleteSpace F] (hNA : ¬ NormedField.IsArchimedean F)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (κ : OpenPartialHomeomorph G (Fin d → F))
    (h1 : (1 : G) ∈ κ.source) (hκ_1 : κ 1 = 0)
    (hm00 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0))
    (hdx : fderiv F (fun x ↦ κ (κ.symm x * κ.symm 0)) 0 = ContinuousLinearMap.id F (Fin d → F))
    (hdy : fderiv F (fun y ↦ κ (κ.symm 0 * κ.symm y)) 0 = ContinuousLinearMap.id F (Fin d → F)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.closedBall (0 : Fin d → F) r₁ ⊆ κ.target ∧
      ∀ x ∈ Metric.closedBall (0 : Fin d → F) r₁, ∀ ε ∈ Set.Ioc (0 : ℝ) r₁,
        κ.symm '' Metric.closedBall x ε =
          (fun z ↦ κ.symm x * z) '' (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) := by
  let m : (Fin d → F) × (Fin d → F) → Fin d → F := fun p ↦ κ (κ.symm p.1 * κ.symm p.2)
  let D : ((Fin d → F) × (Fin d → F)) →L[F] (Fin d → F) :=
    ContinuousLinearMap.fst F (Fin d → F) (Fin d → F) +
      ContinuousLinearMap.snd F (Fin d → F) (Fin d → F)
  have hm_strict : HasStrictFDerivAt m D (0, 0) := by
    have h := hm00.hasStrictFDerivAt
    rwa [fderiv_mul_at_zero_eq_add κ hm00 hdx hdy] at h
  obtain ⟨s, hs_nhds, hs_approx⟩ :=
    hm_strict.approximates_deriv_on_nhds (c := (1 / 2 : ℝ≥0)) (Or.inr (by norm_num))
  have h0_tgt : (0 : Fin d → F) ∈ κ.target := hκ_1 ▸ κ.map_source h1
  have hκ_symm_0 : κ.symm 0 = 1 := by rw [← hκ_1]; exact κ.left_inv h1
  have hmul_cont : ContinuousAt
      (fun p : (Fin d → F) × (Fin d → F) ↦ κ.symm p.1 * κ.symm p.2) (0, 0) := by
    have hinv := κ.continuousOn_invFun.continuousAt (κ.open_target.mem_nhds h0_tgt)
    exact (hinv.comp (f := Prod.fst) continuousAt_fst).mul
      (hinv.comp (f := Prod.snd) continuousAt_snd)
  have hmul_nhds : (fun p : (Fin d → F) × (Fin d → F) ↦ κ.symm p.1 * κ.symm p.2) ⁻¹' κ.source ∈
      𝓝 ((0 : Fin d → F), (0 : Fin d → F)) :=
    hmul_cont.preimage_mem_nhds (by simpa [hκ_symm_0] using κ.open_source.mem_nhds h1)
  have h_prod_nhds : κ.target ×ˢ κ.target ∈ 𝓝 ((0 : Fin d → F), (0 : Fin d → F)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (κ.open_target.mem_nhds h0_tgt) (κ.open_target.mem_nhds h0_tgt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem h_prod_nhds hs_nhds) hmul_nhds)
  let r₁ : ℝ := δ / 2
  have hr₁_pos : 0 < r₁ := half_pos hδ_pos
  have hr₁_sub_ball : Metric.closedBall (0 : Fin d → F) r₁ ×ˢ Metric.closedBall (0 : Fin d → F) r₁ ⊆
      Metric.ball ((0 : Fin d → F), (0 : Fin d → F)) δ := fun p hp ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    have h1' : ‖p.1‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
    have h2' : ‖p.2‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
    exact (max_le h1' h2').trans_lt (half_lt_self hδ_pos)
  have hr₁_tgt : Metric.closedBall (0 : Fin d → F) r₁ ⊆ κ.target := fun x hx ↦
    (hδ_sub (hr₁_sub_ball (Set.mk_mem_prod hx (Metric.mem_closedBall_self hr₁_pos.le)))).1.1.1
  have hr₁_s : Metric.closedBall (0 : Fin d → F) r₁ ×ˢ Metric.closedBall (0 : Fin d → F) r₁ ⊆ s :=
    fun p hp ↦ (hδ_sub (hr₁_sub_ball hp)).1.2
  have hr₁_src : ∀ x y : Fin d → F, x ∈ Metric.closedBall 0 r₁ → y ∈ Metric.closedBall 0 r₁ →
      κ.symm x * κ.symm y ∈ κ.source := fun x y hx hy ↦
    (hδ_sub (hr₁_sub_ball (Set.mk_mem_prod hx hy))).2
  refine ⟨r₁, hr₁_pos, hr₁_tgt, fun x hx ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hBε_sub : Metric.closedBall (0 : Fin d → F) ε ⊆ Metric.closedBall (0 : Fin d → F) r₁ :=
    Metric.closedBall_subset_closedBall hε.2
  have hm_x0 : m (x, 0) = x := by
    dsimp only [m]; rw [hκ_symm_0, mul_one]; exact κ.right_inv (hr₁_tgt hx)
  have hm_err : ∀ y ∈ Metric.closedBall (0 : Fin d → F) ε,
      ‖m (x, y) - x - y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
    intro y hy
    have happrox := hs_approx (x, y) (hr₁_s ⟨hx, hBε_sub hy⟩) (x, 0)
      (hr₁_s ⟨hx, Metric.mem_closedBall_self hr₁_pos.le⟩)
    have hxy_norm : ‖(x, y) - (x, (0 : Fin d → F))‖ = ‖y‖ := by
      have hsub : (x, y) - (x, (0 : Fin d → F)) = (0, y) := by ext <;> simp
      rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg y)]
    rw [hm_x0, show D ((x, y) - (x, 0)) = y by simp [D], hxy_norm] at happrox
    simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using happrox
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    let Bε : Set (Fin d → F) := Metric.closedBall (0 : Fin d → F) ε
    let _ : CompleteSpace Bε :=
      (Metric.isClosed_closedBall (x := (0 : Fin d → F)) (ε := ε)).completeSpace_coe
    let φ : Bε → Bε := fun y ↦ ⟨y.1 + z - m (x, y.1), by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1' : ‖z - x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have h2' : ‖m (x, y.1) - x - y.1‖ ≤ ε := by
        have hy_norm : ‖y.1‖ ≤ ε := by
          simpa only [dist_zero_right] using Metric.mem_closedBall.mp y.2
        exact (hm_err y.1 y.2).trans (by linarith)
      rw [show y.1 + z - m (x, y.1) = (z - x) + (-(m (x, y.1) - x - y.1)) by abel]
      exact (pi_norm_add_le_max hNA d _ _).trans (by rw [norm_neg]; exact max_le h1' h2')⟩
    have hφ_contract : ContractingWith (1 / 2 : ℝ≥0) φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have heq : (φ y₁).1 - (φ y₂).1 =
          -((m (x, y₁.1) - m (x, y₂.1)) - D ((x, y₁.1) - (x, y₂.1))) := by
        rw [show D ((x, y₁.1) - (x, y₂.1)) = y₁.1 - y₂.1 by simp [D]]; dsimp only [φ]; abel
      rw [heq, norm_neg]
      have happrox := hs_approx (x, y₁.1) (hr₁_s ⟨hx, hBε_sub y₁.2⟩)
        (x, y₂.1) (hr₁_s ⟨hx, hBε_sub y₂.2⟩)
      have hnorm : ‖(x, y₁.1) - (x, y₂.1)‖ = ‖y₁.1 - y₂.1‖ := by
        have hsub : (x, y₁.1) - (x, y₂.1) = (0, y₁.1 - y₂.1) := by ext <;> simp
        rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [hnorm] at happrox
      simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using happrox
    let y₀ : Bε := ⟨0, Metric.mem_closedBall_self hε_pos.le⟩
    obtain ⟨y, hy_fix, _, _⟩ := hφ_contract.exists_fixedPoint y₀ (edist_ne_top y₀ (φ y₀))
    have hm_eq : m (x, y.1) = z := by
      have hy' : (φ y).1 = y.1 := congrArg Subtype.val hy_fix
      dsimp only [φ] at hy'
      exact (sub_eq_zero.mp (by rw [show z - m (x, y.1) = y.1 + z - m (x, y.1) - y.1 by abel,
        sub_eq_zero.mpr hy'])).symm
    refine ⟨κ.symm y.1, ⟨y.1, y.2, rfl⟩, ?_⟩
    dsimp only; rw [← κ.left_inv (hr₁_src x y.1 hx (hBε_sub y.2))]
    change κ.symm (m (x, y.1)) = κ.symm z; rw [hm_eq]
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨m (x, y), ?_, κ.left_inv (hr₁_src x y hx (hBε_sub hy))⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hy_norm : ‖y‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have h1' : ‖m (x, y) - x - y‖ ≤ ε := (hm_err y hy).trans (by linarith)
    rw [show m (x, y) - x = y + (m (x, y) - x - y) by abel]
    exact (pi_norm_add_le_max hNA d _ _).trans (max_le hy_norm h1')

private lemma nonarchimedean_chart_conj_closedBall {F : Type u} [NontriviallyNormedField F]
    [CompleteSpace F] (hNA : ¬ NormedField.IsArchimedean F)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (hd : d ≠ 0) (κ : OpenPartialHomeomorph G (Fin d → F))
    (h1 : (1 : G) ∈ κ.source) (hκ_1 : κ 1 = 0)
    (g : G) (hconj_an : AnalyticAt F (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0)
    (hconj_det : LinearMap.det (fderiv F (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0 :
      (Fin d → F) →ₗ[F] (Fin d → F)) = 1)
    {r₁ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_tgt : Metric.closedBall (0 : Fin d → F) r₁ ⊆ κ.target) :
    let A_eq : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
      LinearMap.equivOfIsUnitDet (by rw [hconj_det]; exact isUnit_one)
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧
      Metric.closedBall (0 : Fin d → F) r₂ ⊆ κ.target ∧
      (∀ x ∈ Metric.closedBall (0 : Fin d → F) r₂, g * κ.symm x * g⁻¹ ∈ κ.source) ∧
      (A_eq '' Metric.closedBall (0 : Fin d → F) r₂ ⊆ Metric.closedBall (0 : Fin d → F) r₁) ∧
      (fun x ↦ κ (g * κ.symm x * g⁻¹)) '' Metric.closedBall (0 : Fin d → F) r₂ =
        A_eq '' Metric.closedBall (0 : Fin d → F) r₂ := by
  intro A_eq
  let ψ : (Fin d → F) → (Fin d → F) := fun x ↦ κ (g * κ.symm x * g⁻¹)
  let A_clm : (Fin d → F) ≃L[F] (Fin d → F) := A_eq.toContinuousLinearEquiv
  have hA_coe : (A_clm : (Fin d → F) →L[F] (Fin d → F)) = fderiv F ψ 0 :=
    ContinuousLinearMap.ext fun v ↦
      LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet (by rw [hconj_det]; exact isUnit_one)) v
  have hκ_symm_0 : κ.symm 0 = 1 := by rw [← hκ_1]; exact κ.left_inv h1
  have hψ_0 : ψ 0 = 0 := by simp [ψ, hκ_symm_0, hκ_1]
  have hψ_strict : HasStrictFDerivAt ψ (A_clm : (Fin d → F) →L[F] (Fin d → F)) 0 := by
    rw [hA_coe]; exact hconj_an.hasStrictFDerivAt
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hC_pos : 0 < ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ := by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    obtain ⟨v, w, hvw⟩ := (inferInstance : Nontrivial (Fin d → F)).exists_pair_ne
    have h0 := congrArg (fun T : (Fin d → F) →L[F] (Fin d → F) ↦ T (A_clm v)) hzero
    have h1' := congrArg (fun T : (Fin d → F) →L[F] (Fin d → F) ↦ T (A_clm w)) hzero
    simp at h0 h1'; exact hvw (h0.trans h1'.symm)
  let c_real : ℝ := 1 / (2 * ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖)
  have hc_pos : 0 < c_real := div_pos zero_lt_one (by positivity)
  let c : ℝ≥0 := ⟨c_real, hc_pos.le⟩
  obtain ⟨s', hs'_nhds, hs'_approx⟩ :=
    hψ_strict.approximates_deriv_on_nhds (c := c) (Or.inr hc_pos)
  have hconj_cont : ContinuousAt (fun x ↦ g * κ.symm x * g⁻¹) 0 :=
    (continuousAt_const.mul (κ.continuousOn_invFun.continuousAt
      (κ.open_target.mem_nhds (hκ_1 ▸ κ.map_source h1)))).mul continuousAt_const
  have hconj_nhds : (fun x ↦ g * κ.symm x * g⁻¹) ⁻¹' κ.source ∈ 𝓝 (0 : Fin d → F) :=
    hconj_cont.preimage_mem_nhds (by simpa [hκ_symm_0] using κ.open_source.mem_nhds h1)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs'_nhds hconj_nhds)
  let r₂ : ℝ := min (min r₁ (δ / 2))
    (r₁ / (‖(A_clm : (Fin d → F) →L[F] (Fin d → F))‖ + 1))
  have hr₂_pos : 0 < r₂ :=
    lt_min (lt_min hr₁_pos (half_pos hδ_pos)) (div_pos hr₁_pos (by positivity))
  have hr₂_le_r₁ : r₂ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂_ball : Metric.closedBall (0 : Fin d → F) r₂ ⊆ Metric.ball (0 : Fin d → F) δ :=
    fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact hx'.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos))
  have hr₂_s' : Metric.closedBall (0 : Fin d → F) r₂ ⊆ s' := fun x hx ↦ (hδ_sub (hr₂_ball hx)).1
  have hr₂_A_sub : A_eq '' Metric.closedBall (0 : Fin d → F) r₂ ⊆
      Metric.closedBall (0 : Fin d → F) r₁ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hAx := ContinuousLinearMap.le_opNorm (A_clm : (Fin d → F) →L[F] (Fin d → F)) x
    have hr₂_A : r₂ ≤ r₁ / (‖(A_clm : (Fin d → F) →L[F] (Fin d → F))‖ + 1) := min_le_right _ _
    change ‖(A_clm : (Fin d → F) →L[F] (Fin d → F)) x‖ ≤ r₁
    calc ‖(A_clm : (Fin d → F) →L[F] (Fin d → F)) x‖
        ≤ ‖(A_clm : (Fin d → F) →L[F] (Fin d → F))‖ * r₂ :=
          hAx.trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
      _ ≤ (‖(A_clm : (Fin d → F) →L[F] (Fin d → F))‖ + 1) *
            (r₁ / (‖(A_clm : (Fin d → F) →L[F] (Fin d → F))‖ + 1)) := by gcongr; linarith
      _ = r₁ := mul_div_cancel₀ r₁ (by positivity)
  have hCc : ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ * (c : ℝ) = 1 / 2 := by
    change ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ *
      (1 / (2 * ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖)) = 1 / 2
    field_simp [hC_pos.ne']
  have h_err : ∀ x ∈ Metric.closedBall (0 : Fin d → F) r₂,
      ‖A_clm.symm (ψ x) - x‖ ≤ (1 / 2 : ℝ) * r₂ := fun x hx ↦ by
    have happrox : ‖ψ x - (A_clm : (Fin d → F) →L[F] (Fin d → F)) x‖ ≤ (c : ℝ) * ‖x‖ := by
      simpa [hψ_0] using hs'_approx x (hr₂_s' hx) 0
        (hr₂_s' (Metric.mem_closedBall_self hr₂_pos.le))
    have hx' : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    change ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) (ψ x) - x‖ ≤ (1 / 2 : ℝ) * r₂
    rw [show (A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) (ψ x) - x =
      (A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) (ψ x - A_clm x) by simp [map_sub]]
    calc ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) (ψ x - A_clm x)‖
        ≤ ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ * ((c : ℝ) * r₂) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
            (happrox.trans (mul_le_mul_of_nonneg_left hx' c.coe_nonneg)) (norm_nonneg _))
      _ = (1 / 2 : ℝ) * r₂ := by rw [← mul_assoc, hCc]
  refine ⟨r₂, hr₂_pos, hr₂_le_r₁, (Metric.closedBall_subset_closedBall hr₂_le_r₁).trans hr₁_tgt,
    fun x hx ↦ (hδ_sub (hr₂_ball hx)).2, hr₂_A_sub, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨A_clm.symm (ψ x), ?_, by simp [ψ, A_clm]⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [show A_clm.symm (ψ x) = x + (A_clm.symm (ψ x) - x) by abel]
    exact (pi_norm_add_le_max hNA d _ _).trans (max_le hx' ((h_err x hx).trans (by linarith)))
  · rintro ⟨w, hw, rfl⟩
    let B₂ : Set (Fin d → F) := Metric.closedBall (0 : Fin d → F) r₂
    let _ : CompleteSpace B₂ :=
      (Metric.isClosed_closedBall (x := (0 : Fin d → F)) (ε := r₂)).completeSpace_coe
    let Φ : B₂ → B₂ := fun x ↦ ⟨x.1 + w - A_clm.symm (ψ x.1), by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw' : ‖w‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      rw [show x.1 + w - A_clm.symm (ψ x.1) = w + (-(A_clm.symm (ψ x.1) - x.1)) by abel]
      exact (pi_norm_add_le_max hNA d _ _).trans
        (by rw [norm_neg]; exact max_le hw' ((h_err x.1 x.2).trans (by linarith)))⟩
    have hΦ_contract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have heq : (Φ x₁).1 - (Φ x₂).1 =
          (A_clm.symm : (Fin d → F) →L[F] (Fin d → F))
            ((A_clm : (Fin d → F) →L[F] (Fin d → F)) (x₁.1 - x₂.1) - (ψ x₁.1 - ψ x₂.1)) := by
        dsimp only [Φ]
        have h1' : (A_clm.symm : (Fin d → F) →L[F] (Fin d → F))
            ((A_clm : (Fin d → F) →L[F] (Fin d → F)) (x₁.1 - x₂.1)) = x₁.1 - x₂.1 :=
          A_clm.symm_apply_apply (x₁.1 - x₂.1)
        rw [map_sub, h1', map_sub]
        change x₁.1 + w - A_clm.symm (ψ x₁.1) - (x₂.1 + w - A_clm.symm (ψ x₂.1)) =
          x₁.1 - x₂.1 - (A_clm.symm (ψ x₁.1) - A_clm.symm (ψ x₂.1))
        abel
      rw [heq]
      have happrox := hs'_approx x₁.1 (hr₂_s' x₁.2) x₂.1 (hr₂_s' x₂.2)
      calc ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))
              ((A_clm : (Fin d → F) →L[F] (Fin d → F)) (x₁.1 - x₂.1) - (ψ x₁.1 - ψ x₂.1))‖
          ≤ ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ * ((c : ℝ) * ‖x₁.1 - x₂.1‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (by rw [norm_sub_rev]; exact happrox) (norm_nonneg _))
        _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖x₁.1 - x₂.1‖ := by rw [← mul_assoc, hCc]; norm_num
    let x₀ : B₂ := ⟨0, Metric.mem_closedBall_self hr₂_pos.le⟩
    obtain ⟨x, hx_fix, _, _⟩ := hΦ_contract.exists_fixedPoint x₀ (edist_ne_top x₀ (Φ x₀))
    refine ⟨x.1, x.2, ?_⟩
    have hx' : (Φ x).1 = x.1 := congrArg Subtype.val hx_fix
    dsimp only [Φ] at hx'
    have hw_eq : A_clm.symm (ψ x.1) = w := (sub_eq_zero.mp (by
      rw [show w - A_clm.symm (ψ x.1) = (x.1 + w - A_clm.symm (ψ x.1)) - x.1 by abel,
        sub_eq_zero.mpr hx'])).symm
    simpa [ψ, A_clm] using congrArg A_clm hw_eq

private lemma nonarchimedean_ultrametric_ball_cover_card {F : Type u} [NontriviallyNormedField F]
    (hNA : ¬ NormedField.IsArchimedean F)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {d : ℕ} (κ : OpenPartialHomeomorph G (Fin d → F))
    [MeasurableSpace (Fin d → F)] [BorelSpace (Fin d → F)]
    (μ₀ : Measure (Fin d → F)) [μ₀.IsAddHaarMeasure]
    {r₁ : ℝ} (hr₁_tgt : Metric.closedBall (0 : Fin d → F) r₁ ⊆ κ.target)
    (htrans : ∀ x ∈ Metric.closedBall (0 : Fin d → F) r₁, ∀ ε ∈ Set.Ioc (0 : ℝ) r₁,
      κ.symm '' Metric.closedBall x ε =
        (fun z ↦ κ.symm x * z) '' (κ.symm '' Metric.closedBall (0 : Fin d → F) ε))
    {S : Set (Fin d → F)} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ Metric.closedBall (0 : Fin d → F) r₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ r₁)
    (hS_ball : ∀ y ∈ S, Metric.closedBall y ε ⊆ S) :
    ∃ N : ℕ, μ₀ S = (N : ℝ≥0∞) * μ₀ (Metric.closedBall (0 : Fin d → F) ε) ∧
      μ (κ.symm '' S) = (N : ℝ≥0∞) * μ (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) := by
  classical
  have hUltra : IsUltrametricDist (Fin d → F) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (pi_norm_add_le_max hNA d)
  have hS_cov : S ⊆ ⋃ y ∈ S, Metric.closedBall y ε := fun y hy ↦
    Set.mem_biUnion hy (Metric.mem_closedBall_self hε_pos.le)
  obtain ⟨t, ht_sub, _, ht_cov⟩ := hS_comp.elim_finite_subcover_image
    (c := fun y : Fin d → F ↦ Metric.closedBall y ε)
    (fun y _ ↦ IsUltrametricDist.isOpen_closedBall y hε_pos.ne') hS_cov
  let 𝒯 : Finset (Set (Fin d → F)) := ‹t.Finite›.toFinset.image fun y ↦ Metric.closedBall y ε
  have h𝒯_rep : ∀ B ∈ 𝒯, ∃ y ∈ S, B = Metric.closedBall y ε := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    exact ⟨y, ht_sub (‹t.Finite›.mem_toFinset.mp hy), rfl⟩
  have h𝒯_eq : (⋃ B ∈ 𝒯, B) = S := by
    ext z; constructor
    · intro hz; rcases Set.mem_iUnion₂.mp hz with ⟨B, hB, hzB⟩
      obtain ⟨y, hyS, rfl⟩ := h𝒯_rep B hB; exact hS_ball y hyS hzB
    · intro hz; obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
      exact Set.mem_iUnion₂.mpr ⟨Metric.closedBall y ε,
        Finset.mem_image_of_mem _ (‹t.Finite›.mem_toFinset.mpr hyt), hzy⟩
  have h𝒯_disj : (𝒯 : Set (Set (Fin d → F))).PairwiseDisjoint id := fun B₁ hB₁ B₂ hB₂ hne ↦ by
    obtain ⟨y₁, _, rfl⟩ := h𝒯_rep B₁ hB₁; obtain ⟨y₂, _, rfl⟩ := h𝒯_rep B₂ hB₂
    exact (IsUltrametricDist.closedBall_eq_or_disjoint y₁ y₂ ε).resolve_left hne
  have hB_open : ∀ B ∈ 𝒯, IsOpen B := fun B hB ↦ by
    obtain ⟨y, _, rfl⟩ := h𝒯_rep B hB; exact IsUltrametricDist.isOpen_closedBall y hε_pos.ne'
  have hμ₀_const : ∀ B ∈ 𝒯, μ₀ B = μ₀ (Metric.closedBall (0 : Fin d → F) ε) := fun B hB ↦ by
    obtain ⟨y, _, rfl⟩ := h𝒯_rep B hB
    have hpre : (fun v : Fin d → F ↦ (-y) + v) ⁻¹' Metric.closedBall (0 : Fin d → F) ε =
        Metric.closedBall y ε := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm, neg_add_eq_sub]
    rw [← hpre, MeasureTheory.measure_preimage_add μ₀ (-y)]
  have hμ₀_S : μ₀ S = (𝒯.card : ℝ≥0∞) * μ₀ (Metric.closedBall (0 : Fin d → F) ε) := by
    have hsum : μ₀ S = ∑ B ∈ 𝒯, μ₀ B := by
      rw [← h𝒯_eq]
      exact MeasureTheory.measure_biUnion_finset h𝒯_disj fun B hB ↦ (hB_open B hB).measurableSet
    rw [hsum]; simp only [Finset.sum_congr rfl hμ₀_const, Finset.sum_const, nsmul_eq_mul]
  have hκ_open_img : ∀ B : Set (Fin d → F), B ⊆ κ.target → IsOpen B → IsOpen (κ.symm '' B) := by
    intro B hB_sub hB_open
    have himg : κ.symm '' B = κ.source ∩ κ ⁻¹' B := by
      ext x; refine ⟨?_, fun ⟨hx_src, hx_B⟩ ↦ ⟨κ x, hx_B, κ.left_inv hx_src⟩⟩
      rintro ⟨v, hv, rfl⟩
      exact ⟨κ.map_target (hB_sub hv), by simp [κ.right_inv (hB_sub hv), hv]⟩
    rw [himg]; exact κ.continuousOn.isOpen_inter_preimage κ.open_source hB_open
  have hκ_disj : (𝒯 : Set (Set (Fin d → F))).PairwiseDisjoint (fun B ↦ κ.symm '' B) := by
    intro B₁ hB₁ B₂ hB₂ hne; change Disjoint (κ.symm '' B₁) (κ.symm '' B₂)
    rw [Set.disjoint_iff]; rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq⟩⟩
    have hy₁_tgt : y₁ ∈ κ.target := hr₁_tgt (hS_sub (h𝒯_eq ▸ Set.mem_iUnion₂.mpr ⟨B₁, hB₁, hy₁⟩))
    have hy₂_tgt : y₂ ∈ κ.target := hr₁_tgt (hS_sub (h𝒯_eq ▸ Set.mem_iUnion₂.mpr ⟨B₂, hB₂, hy₂⟩))
    exact Set.disjoint_left.mp (h𝒯_disj hB₁ hB₂ hne) hy₁
      ((κ.symm.injOn hy₁_tgt hy₂_tgt heq.symm) ▸ hy₂)
  have hκ_meas : ∀ B ∈ 𝒯, MeasurableSet (κ.symm '' B) := fun B hB ↦
    (hκ_open_img B (fun z hz ↦ hr₁_tgt (hS_sub (h𝒯_eq ▸ Set.mem_iUnion₂.mpr ⟨B, hB, hz⟩)))
      (hB_open B hB)).measurableSet
  have hμ_const : ∀ B ∈ 𝒯, μ (κ.symm '' B) = μ (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) := by
    intro B hB; obtain ⟨y, hyS, rfl⟩ := h𝒯_rep B hB
    rw [htrans y (hS_sub hyS) ε ⟨hε_pos, hε_le⟩]
    have himg : (fun z ↦ κ.symm y * z) '' (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) =
        (fun z ↦ (κ.symm y)⁻¹ * z) ⁻¹' (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) := by
      ext z; refine ⟨?_, fun hz ↦ ⟨(κ.symm y)⁻¹ * z, hz, by simp⟩⟩
      rintro ⟨w, hw, rfl⟩; simpa using hw
    rw [himg, MeasureTheory.measure_preimage_mul μ (κ.symm y)⁻¹]
  have hμ_S : μ (κ.symm '' S) =
      (𝒯.card : ℝ≥0∞) * μ (κ.symm '' Metric.closedBall (0 : Fin d → F) ε) := by
    rw [← h𝒯_eq, Set.image_iUnion₂, MeasureTheory.measure_biUnion_finset hκ_disj hκ_meas]
    simp only [Finset.sum_congr rfl hμ_const, Finset.sum_const, nsmul_eq_mul]
  exact ⟨𝒯.card, hμ₀_S, hμ_S⟩

private lemma isUnimodularGroup_of_not_isArchimedean_of_chart {F : Type u}
    [NontriviallyNormedField F] [IsLocalField F] (hNA : ¬ NormedField.IsArchimedean F)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    {d : ℕ} (κ : OpenPartialHomeomorph G (Fin d → F))
    (h1 : (1 : G) ∈ κ.source) (hκ_1 : κ 1 = 0)
    (hm00 : AnalyticAt F (fun p : (Fin d → F) × (Fin d → F) ↦ κ (κ.symm p.1 * κ.symm p.2)) (0, 0))
    (hdx : fderiv F (fun x ↦ κ (κ.symm x * κ.symm 0)) 0 = ContinuousLinearMap.id F (Fin d → F))
    (hdy : fderiv F (fun y ↦ κ (κ.symm 0 * κ.symm y)) 0 = ContinuousLinearMap.id F (Fin d → F))
    (hconj_an : ∀ g : G, AnalyticAt F (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0)
    (hconj_det : ∀ g : G, LinearMap.det (fderiv F (fun x ↦ κ (g * κ.symm x * g⁻¹)) 0 :
      (Fin d → F) →ₗ[F] (Fin d → F)) = 1) :
    MeasureTheory.IsUnimodularGroup G := by
  have _ : CompleteSpace F := IsLocalField.completeSpace F
  have _ : LocallyCompactSpace F := IsLocalField.locallyCompactSpace F
  have _ : SecondCountableTopology F := IsLocalField.secondCountableTopology F
  by_cases hd0 : d = 0
  · subst hd0
    have : DiscreteTopology G := discreteTopology_of_chart_finZero κ h1
    exact MeasureTheory.isUnimodularGroup_of_discreteTopology G
  · intro g
    borelize G
    let _ : MeasurableSpace (Fin d → F) := borel (Fin d → F)
    have _ : BorelSpace (Fin d → F) := ⟨rfl⟩
    let μ : Measure G := Measure.haar
    let μ₀ : Measure (Fin d → F) := Measure.addHaar
    obtain ⟨r₁, hr₁_pos, hr₁_tgt, htrans⟩ :=
      nonarchimedean_chart_smallBall_translate hNA κ h1 hκ_1 hm00 hdx hdy
    let A_eq : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
      LinearMap.equivOfIsUnitDet (by rw [hconj_det g]; exact isUnit_one)
    obtain ⟨r₂, hr₂_pos, hr₂_le_r₁, hr₂_tgt, hr₂_src, hr₂_A_sub, hψ_img⟩ :=
      nonarchimedean_chart_conj_closedBall hNA hd0 κ h1 hκ_1 g (hconj_an g) (hconj_det g)
        hr₁_pos hr₁_tgt
    let A_clm : (Fin d → F) ≃L[F] (Fin d → F) := A_eq.toContinuousLinearEquiv
    let ε : ℝ := min r₁ (min r₂ (r₂ / (‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ + 1)))
    have hε_pos : 0 < ε := lt_min hr₁_pos (lt_min hr₂_pos (div_pos hr₂_pos (by positivity)))
    have hε_le_r₁ : ε ≤ r₁ := min_le_left _ _
    have hε_le_r₂ : ε ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    let B₂ : Set (Fin d → F) := Metric.closedBall (0 : Fin d → F) r₂
    let K_A : Set (Fin d → F) := A_eq '' B₂
    have hProper : ProperSpace (Fin d → F) := FiniteDimensional.proper F (Fin d → F)
    have hB₂_comp : IsCompact B₂ := ProperSpace.isCompact_closedBall 0 r₂
    have hKA_comp : IsCompact K_A := hB₂_comp.image A_clm.continuous
    have hB₂_sub : B₂ ⊆ Metric.closedBall (0 : Fin d → F) r₁ :=
      Metric.closedBall_subset_closedBall hr₂_le_r₁
    have hUltra : IsUltrametricDist (Fin d → F) :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (pi_norm_add_le_max hNA d)
    have hB₂_ball : ∀ y ∈ B₂, Metric.closedBall y ε ⊆ B₂ := fun y hy z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy' : ‖y‖ ≤ r₂ := by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hy
      have hz' : ‖z - y‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [show z = y + (z - y) by abel]
      exact (pi_norm_add_le_max hNA d _ _).trans (max_le hy' (hz'.trans hε_le_r₂))
    have hKA_ball : ∀ y ∈ K_A, Metric.closedBall y ε ⊆ K_A := by
      rintro _ ⟨x, hx, rfl⟩ z hz
      refine ⟨A_clm.symm z, ?_, by simp [A_clm]⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx' : ‖x‖ ≤ r₂ := by simpa [B₂, Metric.mem_closedBall, dist_zero_right] using hx
      have hz' : ‖z - (A_clm : (Fin d → F) →L[F] (Fin d → F)) x‖ ≤ ε := by
        simpa [A_clm, Metric.mem_closedBall, dist_eq_norm] using hz
      have hdiff : ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) z - x‖ ≤ r₂ := by
        rw [show (A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) z - x =
          (A_clm.symm : (Fin d → F) →L[F] (Fin d → F))
            (z - (A_clm : (Fin d → F) →L[F] (Fin d → F)) x) by simp [map_sub, A_clm]]
        calc ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))
                (z - (A_clm : (Fin d → F) →L[F] (Fin d → F)) x)‖
            ≤ ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ *
                ‖z - (A_clm : (Fin d → F) →L[F] (Fin d → F)) x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ + 1) *
                (r₂ / (‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F))‖ + 1)) := by
              gcongr
              · linarith
              · exact hz'.trans ((min_le_right _ _).trans (min_le_right _ _))
          _ = r₂ := mul_div_cancel₀ r₂ (by positivity)
      change ‖(A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) z‖ ≤ r₂
      rw [show (A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) z =
        x + ((A_clm.symm : (Fin d → F) →L[F] (Fin d → F)) z - x) by abel]
      exact (pi_norm_add_le_max hNA d _ _).trans (max_le hx' hdiff)
    obtain ⟨N₁, hN₁_μ₀, hN₁_μ⟩ := nonarchimedean_ultrametric_ball_cover_card hNA μ κ hr₁_tgt htrans
      hB₂_comp hB₂_sub hε_pos hε_le_r₁ hB₂_ball (μ₀ := μ₀)
    obtain ⟨N₂, hN₂_μ₀, hN₂_μ⟩ := nonarchimedean_ultrametric_ball_cover_card hNA μ κ hr₁_tgt htrans
      hKA_comp hr₂_A_sub hε_pos hε_le_r₁ hKA_ball (μ₀ := μ₀)
    have hμ₀_Bε_pos : μ₀ (Metric.closedBall (0 : Fin d → F) ε) ≠ 0 :=
      (IsOpen.measure_pos μ₀ (IsUltrametricDist.isOpen_closedBall 0 hε_pos.ne')
        ⟨0, Metric.mem_closedBall_self hε_pos.le⟩).ne'
    have hμ₀_Bε_top : μ₀ (Metric.closedBall (0 : Fin d → F) ε) ≠ ⊤ :=
      (ProperSpace.isCompact_closedBall (0 : Fin d → F) ε).measure_lt_top.ne
    have hμ₀_eq : μ₀ K_A = μ₀ B₂ :=
      measure_image_linearEquiv_eq_of_det_eq_one μ₀ A_eq
        (by rw [LinearMap.coe_equivOfIsUnitDet]; exact hconj_det g) B₂
    have hN_eq : (N₂ : ℝ≥0∞) = (N₁ : ℝ≥0∞) :=
      (ENNReal.mul_left_inj hμ₀_Bε_pos hμ₀_Bε_top).mp (by rw [← hN₂_μ₀, ← hN₁_μ₀, hμ₀_eq])
    have hμ_img_eq : μ (κ.symm '' K_A) = μ (κ.symm '' B₂) := by rw [hN₂_μ, hN₁_μ, hN_eq]
    have hconj_img : κ.symm '' K_A = (fun x : G ↦ g * x * g⁻¹) '' (κ.symm '' B₂) := by
      change κ.symm '' (A_eq '' B₂) = _; rw [← hψ_img]; ext z; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨κ.symm x, ⟨x, hx, rfl⟩, (κ.left_inv (hr₂_src x hx)).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨κ (g * κ.symm x * g⁻¹), ⟨x, hx, rfl⟩, κ.left_inv (hr₂_src x hx)⟩
    let U₀ : Set G := κ.symm '' B₂
    have hU₀_open : IsOpen U₀ := by
      have himg : U₀ = κ.source ∩ κ ⁻¹' B₂ := by
        ext x; refine ⟨?_, fun ⟨hx_src, hx_B⟩ ↦ ⟨κ x, hx_B, κ.left_inv hx_src⟩⟩
        rintro ⟨v, hv, rfl⟩
        exact ⟨κ.map_target (hr₂_tgt hv), by simp [κ.right_inv (hr₂_tgt hv), hv]⟩
      rw [himg]
      exact κ.continuousOn.isOpen_inter_preimage κ.open_source
        (IsUltrametricDist.isOpen_closedBall (0 : Fin d → F) hr₂_pos.ne')
    have hμ_U₀_pos : μ U₀ ≠ 0 :=
      (hU₀_open.measure_pos μ ⟨κ.symm 0, 0, Metric.mem_closedBall_self hr₂_pos.le, rfl⟩).ne'
    have hμ_U₀_top : μ U₀ ≠ ⊤ :=
      (hB₂_comp.image_of_continuousOn (κ.continuousOn_invFun.mono hr₂_tgt)).measure_lt_top.ne
    let μg : Measure G := Measure.map (fun x : G ↦ x * g) μ
    have hμg_haar : μg.IsHaarMeasure := Measure.isHaarMeasure_map_mul_right μ g
    have hsmul : μg = μg.haarScalarFactor μ • μ := Measure.isMulLeftInvariant_eq_smul μg μ
    have hmod_eq : Measure.modularCharacter g = μg.haarScalarFactor μ :=
      TauCeti.modularCharacter_apply g ▸ Measure.modularCharacterFun_eq_haarScalarFactor μ g
    have hμg_U₀ : μg U₀ = μ U₀ := by
      rw [Measure.map_apply (continuous_mul_const g).measurable hU₀_open.measurableSet]
      have hpre : (fun x : G ↦ x * g) ⁻¹' U₀ =
          (fun x : G ↦ g * x) ⁻¹' ((fun x : G ↦ g * x * g⁻¹) '' U₀) := by
        ext x; refine ⟨fun hx ↦ ⟨x * g, hx, by group⟩, ?_⟩
        rintro ⟨y, hy, hy_eq⟩
        have hy' : y = x * g := by
          simpa [mul_assoc] using congrArg (fun z : G ↦ g⁻¹ * z * g) hy_eq
        change x * g ∈ U₀; rwa [← hy']
      rw [hpre, MeasureTheory.measure_preimage_mul μ g]; exact hconj_img ▸ hμ_img_eq
    have hmul_eq : (Measure.modularCharacter g : ℝ≥0∞) * μ U₀ = 1 * μ U₀ := by
      have h1' : (μg.haarScalarFactor μ • μ) U₀ = (μg.haarScalarFactor μ : ℝ≥0∞) * μ U₀ := by simp
      rw [hmod_eq, ← h1', ← hsmul, hμg_U₀, one_mul]
    exact ENNReal.coe_injective ((ENNReal.mul_left_inj hμ_U₀_pos hμ_U₀_top).mp hmul_eq)

end NonarchimedeanUnimodular

/-! ## Section 4: Unimodularity of Connected Semisimple Groups over Local Fields -/

section MainTheorems

open scoped TensorProduct

private lemma isUnimodularGroup_rationalPoints_of_ringEquiv
    {F : Type u} [NontriviallyNormedField F] [IsLocalField F]
    {K₀ : Type} [NontriviallyNormedField K₀] [CompleteSpace K₀]
    [NormedAlgebra ℝ K₀] [FiniteDimensional ℝ K₀]
    (e : F ≃+* K₀) (he_hom : IsHomeomorph e)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (hG : semisimpleCommHopfAlgProperty F G)
    (hdet_abs : ∀ (d : ℕ) (L : (Fin d → K₀) →L[K₀] (Fin d → K₀)),
      LinearMap.det (L : (Fin d → K₀) →ₗ[K₀] (Fin d → K₀)) = 1 →
      |LinearMap.det ((L.restrictScalars ℝ) : (Fin d → K₀) →ₗ[ℝ] (Fin d → K₀))| = 1) :
    MeasureTheory.IsUnimodularGroup (RationalPoints F G) := by
  let _ : Algebra F K₀ := RingHom.toAlgebra e.toRingHom
  have hAlg : ∀ r : F, algebraMap F K₀ r = e r := fun _ ↦ rfl
  let H := (G.baseChange (K := K₀)).obj
  obtain ⟨s, hs⟩ := (TauCeti.FiniteTypeCommHopfAlgCat.finiteType (G.baseChange (K := K₀))).out
  let a : Fin s.card → H := fun i ↦ (s.equivFin.symm i).1
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := K₀) a) := by
    have hr : Set.range a = (s : Set H) := by
      ext x; refine ⟨?_, fun hx ↦ ⟨s.equivFin ⟨x, hx⟩, by simp [a]⟩⟩
      rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    rw [← AlgHom.range_eq_top, ← top_le_iff, ← hs, ← hr, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X a i⟩
  let H₀ := MvPolynomial (Fin s.card) K₀ ⧸ RingHom.ker (MvPolynomial.aeval (R := K₀) a)
  let e₀ : H₀ ≃ₐ[K₀] H := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let _ : HopfAlgebra K₀ H₀ := hopfAlgebraOfAlgEquiv e₀
  have _ : Algebra.FiniteType K₀ H₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K₀ _) (Ideal.Quotient.mkₐ_surjective K₀ _)
  let G₀ : FiniteTypeCommHopfAlgCat.{0, 0} K₀ := FiniteTypeCommHopfAlgCat.of K₀ H₀
  have _ : Algebra.Smooth F G.obj := ((TauCeti.semisimpleCommHopfAlgProperty_iff F G).mp hG).1
  have _ : Algebra.Smooth K₀ H := Algebra.Smooth.baseChange F G.obj K₀
  have hG₀_sm : smoothCommHopfAlgProperty K₀ G₀.obj :=
    (TauCeti.smoothCommHopfAlgProperty_iff (R := K₀) (H := G₀.obj)).mpr
      (Algebra.Smooth.of_equiv e₀.symm)
  have he₀_comul : ∀ z : G₀.obj, CoalgebraStruct.comul (R := K₀) (e₀ z) =
      TensorProduct.map e₀.toLinearMap e₀.toLinearMap (CoalgebraStruct.comul (R := K₀) z) := by
    intro z
    change CoalgebraStruct.comul (R := K₀) (e₀ z) =
      TensorProduct.map e₀.toLinearMap e₀.toLinearMap
        (TensorProduct.map e₀.symm.toLinearMap e₀.symm.toLinearMap
          (CoalgebraStruct.comul (R := K₀) (e₀ z)))
    induction (CoalgebraStruct.comul (R := K₀) (e₀ z)) using TensorProduct.inductionOn with
    | tmul p q => simp
    | add u v hu hv => simp only [map_add]; exact congrArg₂ (· + ·) hu hv
  have hgl₀ : ∀ z : GroupLike K₀ G₀.obj, z = 1 := fun z ↦ by
    have hc : CoalgebraStruct.counit (R := K₀) (e₀ z.1) = 1 := z.2.counit_eq_one
    have hd : CoalgebraStruct.comul (R := K₀) (e₀ z.1) = e₀ z.1 ⊗ₜ[K₀] e₀ z.1 := by
      rw [he₀_comul z.1, z.2.comul_eq_tmul_self]; rfl
    have h1 := congrArg GroupLike.val (groupLike_baseChange_eq_one e G
      (semisimple_groupLike_eq_one F G hG) hAlg (GroupLike.mk (e₀ z.1) ⟨hc, hd⟩))
    ext; exact e₀.injective (h1.trans (map_one e₀).symm)
  have _ : ProperSpace K₀ := FiniteDimensional.proper ℝ K₀
  have _ : IsLocalField K₀ := ⟨inferInstance, inferInstance⟩
  obtain ⟨κ, h1, hκ1, _, _, _, hmul_an, hinv_an, hlr_an, hconj⟩ :=
    exists_localAnalyticChart_at_one G₀ hG₀_sm
  have huni₀ : MeasureTheory.IsUnimodularGroup (RationalPoints K₀ G₀) :=
    isUnimodularGroup_of_rclike_chart κ h1 hκ1 hmul_an hinv_an hlr_an
      (fun g ↦ (hconj g).trans (det_basePointsAdjointLieEquiv_eq_one_of_forall_groupLike G₀ hgl₀ g))
      (hdet_abs _)
  exact (MeasureTheory.isUnimodularGroup_congr (rationalPointsDescentEquiv e he_hom.continuous
    (continuous_symm_of_isHomeomorph e he_hom) G hAlg G₀ e₀ he₀_comul)).mpr huni₀

/-- For any Archimedean local field `F` and connected semisimple finite-type affine algebraic group
`G` over `F`, the topological group `RationalPoints F G` is unimodular. -/
theorem isUnimodularGroup_rationalPoints_of_isArchimedean
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hArch : NormedField.IsArchimedean F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G) :
    MeasureTheory.IsUnimodularGroup (RationalPoints F G) := by
  have _ : CompleteSpace F := IsLocalField.completeSpace F
  have _ : NormedField.IsArchimedean F := hArch
  rcases NormedField.ostrowski_archimedean F with ⟨_, _, e, he_hom, _⟩ | ⟨_, _, e, he_hom, _⟩
  · exact isUnimodularGroup_rationalPoints_of_ringEquiv e he_hom G hG fun d L hL ↦ by
      change |LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1; rw [hL]; norm_num
  · exact isUnimodularGroup_rationalPoints_of_ringEquiv e he_hom G hG fun d L hL ↦ by
      change |(L.restrictScalars ℝ).det| = 1
      rw [ContinuousLinearMap.det_restrictScalars_eq_norm_sq, show L.det = 1 from hL]; norm_num

/-- For any non-Archimedean local field `F` (of arbitrary characteristic) and connected semisimple
finite-type affine algebraic group `G` over `F`, `RationalPoints F G` is unimodular. -/
theorem isUnimodularGroup_rationalPoints_of_not_isArchimedean
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G) :
    MeasureTheory.IsUnimodularGroup (RationalPoints F G) := by
  have _ : CompleteSpace F := IsLocalField.completeSpace F
  have hsm : smoothCommHopfAlgProperty F G.obj :=
    (TauCeti.smoothCommHopfAlgProperty_iff (R := F) (H := G.obj)).mpr
      ((TauCeti.semisimpleCommHopfAlgProperty_iff F G).mp hG).1
  obtain ⟨κ, h1, hκ1, hm00, hdx, hdy, _, _, hlr_an, hconj⟩ :=
    exists_localAnalyticChart_at_one G hsm
  refine isUnimodularGroup_of_not_isArchimedean_of_chart hNA κ h1 hκ1 hm00 hdx hdy
    (fun g ↦ hlr_an g g⁻¹ 0 (hκ1 ▸ κ.map_source h1) ?_)
    (fun g ↦ (hconj g).trans (det_basePointsAdjointLieEquiv_eq_one G hG g))
  rw [show κ.symm 0 = 1 by rw [← hκ1]; exact κ.left_inv h1]; simpa using h1

/-- For any local field `F` and connected semisimple finite-type affine algebraic group `G` over
`F`, the locally compact topological group `RationalPoints F G` is unimodular. -/
theorem isUnimodularGroup_rationalPoints_of_semisimple
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G) :
    MeasureTheory.IsUnimodularGroup (RationalPoints F G) := by
  by_cases hArch : NormedField.IsArchimedean F
  · exact isUnimodularGroup_rationalPoints_of_isArchimedean F hArch G hG
  · exact isUnimodularGroup_rationalPoints_of_not_isArchimedean F hArch G hG

/-- Every Borel Haar measure `μ` on the group `RationalPoints F G` of `F`-rational points of a
connected semisimple finite-type affine algebraic group `G` over a local field `F` is both
right-invariant and inversion-invariant. -/
theorem unimodular_of_semisimple_local_proved
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  have huni := isUnimodularGroup_rationalPoints_of_semisimple F G hG
  have hR : μ.IsMulRightInvariant := Measure.IsMulRightInvariant.mk fun g ↦ by
    have _ : (Measure.map (fun x ↦ x * g) μ).IsHaarMeasure :=
      Measure.isHaarMeasure_map_mul_right μ g
    have hsm := Measure.isMulLeftInvariant_eq_smul (Measure.map (fun x ↦ x * g) μ) μ
    have hfac : (Measure.map (fun x ↦ x * g) μ).haarScalarFactor μ = 1 := by
      rw [← Measure.modularCharacterFun_eq_haarScalarFactor μ g, ← TauCeti.modularCharacter_apply g]
      exact huni g
    rw [hfac, one_smul] at hsm; exact hsm
  have _ : μ.IsMulRightInvariant := hR
  have _ : μ.inv.IsMulLeftInvariant := Measure.IsMulLeftInvariant.mk fun g ↦ by
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul g).measurable
      continuous_inv.measurable]
    have hfun : ((fun x : RationalPoints F G ↦ g * x) ∘ Inv.inv) =
        Inv.inv ∘ (fun x ↦ x * g⁻¹) := by ext x; simp [Function.comp_apply, mul_inv_rev]
    rw [hfun, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      hR.map_mul_right_eq_self g⁻¹]
  have _ : IsFiniteMeasureOnCompacts μ.inv := IsFiniteMeasureOnCompacts.mk fun K hK ↦ by
    rw [Measure.inv_apply]; exact hK.inv.measure_lt_top
  have hinv_smul : μ.inv = μ.inv.haarScalarFactor μ • μ :=
    Measure.isMulLeftInvariant_eq_smul μ.inv μ
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : RationalPoints F G)
  let W : Set (RationalPoints F G) := interior K ∩ Inv.inv ⁻¹' interior K
  have hW_open : IsOpen W := isOpen_interior.inter (isOpen_interior.preimage continuous_inv)
  have h1W : (1 : RationalPoints F G) ∈ W :=
    ⟨mem_interior_iff_mem_nhds.mpr hK_nhds, by simpa using mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hW_pos : μ W ≠ 0 := (hW_open.measure_pos μ ⟨1, h1W⟩).ne'
  have hW_top : μ W ≠ ⊤ := ne_top_of_le_ne_top hK_comp.measure_lt_top.ne
    (measure_mono (Set.inter_subset_left.trans interior_subset))
  have hW_inv : W⁻¹ = W := by ext x; simp [W, Set.mem_inv, inv_inv, and_comm]
  have hfac1 : μ.inv.haarScalarFactor μ = 1 := ENNReal.coe_injective <|
    (ENNReal.mul_left_inj hW_pos hW_top).mp <| by
      have h1' : (μ.inv.haarScalarFactor μ • μ) W = (μ.inv.haarScalarFactor μ : ℝ≥0∞) * μ W := by
        simp
      rw [← h1', ← hinv_smul, Measure.inv_apply, hW_inv, ENNReal.coe_one, one_mul]
  exact ⟨hR, Measure.IsInvInvariant.mk (by rw [hinv_smul, hfac1, one_smul])⟩

/-- Non-vacuity witness: `SL₂(ℝ)` satisfies `isUnimodularGroup_rationalPoints_of_semisimple`. -/
private example :
    MeasureTheory.IsUnimodularGroup
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))) :=
  isUnimodularGroup_rationalPoints_of_semisimple ℝ _ (semisimpleCommHopfAlgProperty_sl2 ℝ)

end MainTheorems

end PaperLib.RepresentationTheory.SemisimpleLocal
