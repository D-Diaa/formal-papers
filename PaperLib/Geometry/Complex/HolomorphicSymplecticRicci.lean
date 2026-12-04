/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCoords
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicciFormula
import PaperLib.Geometry.Manifold.HolomorphicForms.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Vanishing of the Ricci Class for Holomorphic Symplectic Manifolds

Proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that on any
compact complex manifold admitting a Kähler form `κ` and a pointwise nondegenerate global
holomorphic `(2, 0)`-form `σ` (a holomorphic symplectic form), the Ricci cohomology class
`hκ.ricciClass` vanishes in $H^2_{\mathrm{dR}}(M, \mathbb{R})$ (and hence $c_1(M) = 0$).

In local holomorphic coordinates, the Pfaffian/determinant $\det(\sigma(z))$ is a nowhere-vanishing
holomorphic function transforming by $\det(J)^2$, while $\det(H_\kappa(z))$ transforms by
$|\det(J)|^2$. Consequently the global smooth function
$$u(x) = \frac{1}{2} \log \frac{|\det \sigma(z)|^2}{(\det H_\kappa(z))^2}$$
satisfies $\rho_\kappa = i\partial\bar{\partial} u$ globally, because
$\partial_\gamma \bar{\partial}_\delta \log |\det \sigma|^2 = 0$ for the nowhere-vanishing
holomorphic function $\det \sigma$.

## Main declarations
* `PaperLib.Geometry.Complex.`
  `ricciClass_eq_zero_of_nondegenerate_holomorphic_twoForm`
-/

public section

noncomputable section

open Bundle Complex Module TauCeti SmoothAlmostComplexStructure
open scoped ComplexOrder ContDiff Manifold Matrix RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex

private def sympMat {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (b : Basis ι ℂ E) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 2) (x₀ : M) (z : E) : Matrix ι ι ℂ :=
  Matrix.of fun α β ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x₀ z ![b α, b β]

private lemma sympMat_contDiffOn {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (b : Basis ι ℂ E) (φ : SmoothForm 𝓘(ℝ, E) M ℂ 2) (x₀ : M) (α β : ι) :
    ContDiffOn ℝ ∞ (fun z ↦ sympMat b φ x₀ z α β) (extChartAt 𝓘(ℝ, E) x₀).target := by
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hsm := φ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  rw [(isOpen_extChartAt_target x₀).interior_eq] at hsm
  let ev : (E [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun η ↦ η ![b α, b β]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (‖b α‖ * ‖b β‖)
      fun η ↦ (η.le_opNorm ![b α, b β]).trans_eq (by simp [Fin.prod_univ_two]; ring)
  exact ev.contDiff.comp_contDiffOn hsm

private lemma sympMat_differentiableOn {E M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (b : Basis ι ℂ E) {φ : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hφ : φ.IsHolomorphic) (x₀ : M) (α β : ι) :
    DifferentiableOn ℂ (fun z ↦ sympMat b φ x₀ z α β) (extChartAt 𝓘(ℝ, E) x₀).target := by
  have hholo := (SmoothForm.isHolomorphic_iff_forall_inChart φ).mp hφ
  have hchart := hholo.2 (chartAt E x₀) (IsManifold.chart_mem_maximalAtlas x₀)
  rw [RoughForm.inChart_chartAt] at hchart
  have htgt : (extChartAt 𝓘(ℝ, E) x₀).target = (chartAt E x₀).target := by
    simp [extChartAt]
  rw [htgt]
  let ev : (E [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun η ↦ η ![b α, b β]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (‖b α‖ * ‖b β‖)
      fun η ↦ (η.le_opNorm ![b α, b β]).trans_eq (by simp [Fin.prod_univ_two]; ring)
  exact ev.differentiable.comp_differentiableOn hchart

private lemma inChartAt_isOfType_two_zero {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ 2} (hφ : φ.IsOfType (ofComplexManifold E M) 2 0)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x₀ z).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) 2 0 := by
  have h : (φ.1 ((extChartAt 𝓘(ℝ, E) x₀).symm z)).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) 2 0 := by
    have h0 := hφ.apply ((extChartAt 𝓘(ℝ, E) x₀).symm z)
    rwa [toEndomorphism_ofComplexManifold] at h0
  have heq : RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x₀ z =
      (φ.1 ((extChartAt 𝓘(ℝ, E) x₀).symm z)).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (Set.range 𝓘(ℝ, E)) z) := by
    ext v; rw [RoughForm.inChartAt_apply]
    exact (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).symm
  rw [heq]
  exact h.compContinuousLinearMap fun w ↦
    (mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) hz Complex.I w).symm

private def bilinOfComplexTwoZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (α : E [⋀^Fin 2]→L[ℝ] ℂ)
    (hα : α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 2 0) :
    LinearMap.BilinForm ℂ E :=
  let β := ContinuousAlternatingMap.toComplexOfIsOfType α hα
  have u0 : ∀ x y : E, ![x, y] = Function.update ![0, y] 0 x := fun x y ↦ by
    funext i; cases i using Fin.cases <;> rfl
  have u1 : ∀ x y : E, ![x, y] = Function.update ![x, 0] 1 y := fun x y ↦ by
    funext i; refine Fin.cases rfl (fun j ↦ ?_) i; cases j using Fin.cases <;> rfl
  LinearMap.mk₂ ℂ (fun u v ↦ β ![u, v])
    (fun x₁ x₂ y ↦ by
      rw [u0 (x₁ + x₂), u0 x₁, u0 x₂]; exact β.toAlternatingMap.map_update_add _ 0 x₁ x₂)
    (fun c x y ↦ by rw [u0 (c • x), u0 x]; exact β.toAlternatingMap.map_update_smul _ 0 c x)
    (fun x y₁ y₂ ↦ by
      rw [u1 x (y₁ + y₂), u1 x y₁, u1 x y₂]; exact β.toAlternatingMap.map_update_add _ 1 y₁ y₂)
    (fun c x y ↦ by rw [u1 x (c • y), u1 x y]; exact β.toAlternatingMap.map_update_smul _ 1 c y)

private lemma sympMat_det_ne_zero {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (b : Basis ι ℂ E) {σ : Dolbeault.closedForms E M ℂ 2 0}
    (hσ : ∀ (x : M) (u : E), u ≠ 0 → ∃ v : E, (σ.1.1.1 x) ![u, v] ≠ 0)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (sympMat b σ.1.1 x₀ z).det ≠ 0 := by
  have hφ : σ.1.1.IsOfType (ofComplexManifold E M) 2 0 :=
    ((SmoothAlmostComplexStructure.mem_typeForms (ofComplexManifold E M) 2 0 σ.1.1).mp σ.1.2)
  intro hdet
  have hdetT : (sympMat b σ.1.1 x₀ z).transpose.det = 0 := by
    rw [Matrix.det_transpose]; exact hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hc_sum : ∀ β : ι, ∑ α : ι, c α * sympMat b σ.1.1 x₀ z α β = 0 := fun β ↦ by
    have h := congrFun hc_mul β
    rw [Matrix.mulVec, dotProduct] at h
    simpa [Matrix.transpose_apply, mul_comm] using h
  let u : E := ∑ α : ι, c α • b α
  have hu_ne : u ≠ 0 := fun hu0 ↦ hc_ne (funext fun α ↦
    Fintype.linearIndependent_iff.mp b.linearIndependent c hu0 α)
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hS_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (1 : ℕ∞)) x₀ z hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hx_chart : x ∈ (chartAt E x₀).source := by simpa [extChartAt] using hx_src
  have hx_chart_nhds : (chartAt E x₀).source ∈ 𝓝 x := by
    simpa [extChartAt] using extChartAt_source_mem_nhds' hx_src
  have hE_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := (1 : ℕ∞)) (x := x₀)).mdifferentiableOn
      one_ne_zero x hx_chart).mdifferentiableAt hx_chart_nhds
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z
  let Linv : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x
  have hcomp_id : Linv.comp L = ContinuousLinearMap.id ℝ E := by
    have h1 := hE_md.hasMFDerivAt.comp z hS_md.hasMFDerivAt
    have h2 := (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with w hw
      exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hw
    exact h1.mfderiv.symm.trans h2.mfderiv
  have hxz : extChartAt 𝓘(ℝ, E) x₀ x = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  have hcomp_id' : L.comp Linv = ContinuousLinearMap.id ℝ E := by
    have hS_md' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (extChartAt 𝓘(ℝ, E) x₀ x) := hxz.symm ▸ hS_md
    have h1 := hS_md'.hasMFDerivAt.comp x hE_md.hasMFDerivAt
    have h2 := (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x).congr_of_eventuallyEq <| by
      filter_upwards [extChartAt_source_mem_nhds' hx_src] with w hw
      exact (extChartAt 𝓘(ℝ, E) x₀).left_inv hw
    ext y
    have h0 := congrArg (fun T : TangentSpace 𝓘(ℝ, E) x →L[ℝ] _ ↦ T y)
      (h1.mfderiv.symm.trans h2.mfderiv)
    change L (Linv y) = y
    dsimp only [L, Linv]
    rw [← hxz]
    exact h0
  have hLu_ne : L u ≠ 0 := fun h0 ↦ hu_ne (by
    simpa [ContinuousLinearMap.comp_apply] using
      (congrArg (fun f : E →L[ℝ] E ↦ f u) hcomp_id).symm.trans (congrArg Linv h0))
  obtain ⟨w, hw⟩ := hσ x (L u) hLu_ne
  let v : E := Linv w
  have hLv : L v = w := by
    change (L.comp Linv) w = w
    rw [hcomp_id', ContinuousLinearMap.id_apply]
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (Set.range 𝓘(ℝ, E)) z = L := by
    dsimp only [L]; rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  have harg : (fun i ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (Set.range 𝓘(ℝ, E)) z (![u, v] i)) = ![L u, w] := by
    ext i; fin_cases i
    · exact (congrArg (fun f : TangentSpace 𝓘(ℝ, E) z →L[ℝ] _ ↦ f u) hmf : _)
    · exact (congrArg (fun f : TangentSpace 𝓘(ℝ, E) z →L[ℝ] _ ↦ f v) hmf).trans hLv
  have hne : RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1.1.1 x₀ z ![u, v] ≠ 0 := by
    rw [RoughForm.inChartAt_apply, harg]; exact hw
  let B := bilinOfComplexTwoZero _ (inChartAt_isOfType_two_zero hφ x₀ hz)
  have hB_eq : ∀ a b', B a b' = RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1.1.1 x₀ z ![a, b'] :=
    fun _ _ ↦ ContinuousAlternatingMap.toComplexOfIsOfType_apply _ _ _
  have hzero : RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1.1.1 x₀ z ![u, v] = 0 := by
    rw [← hB_eq u v, show u = ∑ α : ι, c α • b α from rfl, (b.sum_repr v).symm]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    simp_rw [Finset.mul_sum]
    calc ∑ α : ι, b.repr v β * (c α * B (b α) (b β))
        = b.repr v β * ∑ α : ι, c α * sympMat b σ.1.1 x₀ z α β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hB_eq]; rfl
      _ = 0 := by rw [hc_sum β, mul_zero]
  exact hne hzero

private lemma sympMat_coordChange {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (b : Basis ι ℂ E) {φ : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hφ : φ.IsOfType (ofComplexManifold E M) 2 0) {x₀ x₁ : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    let J := fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z
    let P := LinearMap.toMatrix b b J.toLinearMap
    sympMat b φ x₀ z =
      P.transpose * sympMat b φ x₁ (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) * P ∧
      IsUnit P := by
  let T : E → E := extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let S : E → E := extChartAt 𝓘(ℂ, E) x₀ ∘ (extChartAt 𝓘(ℂ, E) x₁).symm
  let w : E := extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (extChartAt 𝓘(ℝ, E) x₁).map_source hx₁
  have hT_diff : DifferentiableAt ℂ T z := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) (n := ∞) x₁ x₀
      (by rw [PartialEquiv.trans_source, PartialEquiv.symm_source]; exact ⟨hz, hx₁⟩)
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
    exact h.differentiableAt (by simp)
  have hS_diff : DifferentiableAt ℂ S w := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) (n := ∞) x₀ x₁ (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨hw, ?_⟩
      change (extChartAt 𝓘(ℝ, E) x₁).symm w ∈ (extChartAt 𝓘(ℝ, E) x₀).source
      rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hx₁]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hz)
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h
    exact h.differentiableAt (by simp)
  have hcomp_id : (fderiv ℂ S w).comp (fderiv ℂ T z) = ContinuousLinearMap.id ℂ E := by
    have hpre : (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₁).source ∈ 𝓝 z :=
      (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds' hx₁)
    have hST : S ∘ T =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz, hpre] with ζ hζ hζ₁
      change extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₁).symm
        (extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm ζ))) = ζ
      rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv hζ₁, (extChartAt 𝓘(ℝ, E) x₀).right_inv hζ]
    exact (hS_diff.hasFDerivAt.comp z hT_diff.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq hST)
  have hunit : IsUnit (LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : LinearMap.toMatrix b b (fderiv ℂ S w).toLinearMap *
        LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b b b]
      have hlm : (fderiv ℂ S w).toLinearMap.comp (fderiv ℂ T z).toLinearMap = LinearMap.id := by
        ext v; exact congrArg (fun L : E →L[ℂ] E ↦ L v) hcomp_id
      rw [hlm, LinearMap.toMatrix_id]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  refine ⟨?_, hunit⟩
  let B := bilinOfComplexTwoZero _ (inChartAt_isOfType_two_zero hφ x₁ hw)
  have hB_eq : ∀ a b', B a b' = RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x₁ w ![a, b'] :=
    fun _ _ ↦ ContinuousAlternatingMap.toComplexOfIsOfType_apply _ _ _
  let P := LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap
  have hfd_eq : fderivWithin ℝ T (Set.range 𝓘(ℝ, E)) z = (fderiv ℂ T z).restrictScalars ℝ := by
    rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    exact (hT_diff.hasFDerivAt.restrictScalars ℝ).fderiv
  have hJb : ∀ ι₀ : ι, (fderiv ℂ T z) (b ι₀) = ∑ γ : ι, P γ ι₀ • b γ := fun ι₀ ↦ by
    simp [P, LinearMap.toMatrix_apply]
  apply Matrix.ext; intro α β
  rw [sympMat, Matrix.of_apply, RoughForm.inChartAt_eq_compContinuousLinearMap (I := 𝓘(ℝ, E))
    φ.1 hz hx₁]
  have harg : (fun i ↦ fderivWithin ℝ T (Set.range 𝓘(ℝ, E)) z (![b α, b β] i)) =
      ![(fderiv ℂ T z) (b α), (fderiv ℂ T z) (b β)] := by
    ext i; fin_cases i
    · change fderivWithin ℝ T (Set.range 𝓘(ℝ, E)) z (b α) = (fderiv ℂ T z) (b α)
      rw [hfd_eq]; rfl
    · change fderivWithin ℝ T (Set.range 𝓘(ℝ, E)) z (b β) = (fderiv ℂ T z) (b β)
      rw [hfd_eq]; rfl
  change (RoughForm.inChartAt (I := 𝓘(ℝ, E)) φ.1 x₁ w)
      (fun i ↦ fderivWithin ℝ T (Set.range 𝓘(ℝ, E)) z (![b α, b β] i)) =
    (P.transpose * sympMat b φ x₁ w * P) α β
  rw [harg, ← hB_eq, hJb α, hJb β]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [hB_eq]
  change P δ β * (P γ α * sympMat b φ x₁ w γ δ) = P γ α * sympMat b φ x₁ w γ δ * P δ β
  ring

private lemma sympRatio_coordChange {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (b : Basis ι ℂ E) {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.IsKahler E)
    {σ : Dolbeault.closedForms E M ℂ 2 0} (hφ : σ.1.1.IsOfType (ofComplexManifold E M) 2 0)
    {x₀ x₁ : M} {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hx₁ : (extChartAt 𝓘(ℝ, E) x₀).symm z ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    let w := extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
    Complex.normSq ((sympMat b σ.1.1 x₀ z).det) / ((chartHerm b κ x₀ z).det.re) ^ 2 =
      Complex.normSq ((sympMat b σ.1.1 x₁ w).det) / ((chartHerm b κ x₁ w).det.re) ^ 2 := by
  let w := extChartAt 𝓘(ℝ, E) x₁ ((extChartAt 𝓘(ℝ, E) x₀).symm z)
  have hw : w ∈ (extChartAt 𝓘(ℝ, E) x₁).target := (extChartAt 𝓘(ℝ, E) x₁).map_source hx₁
  obtain ⟨hS_cc, hP⟩ := sympMat_coordChange b hφ hz hx₁
  obtain ⟨hH_cc, _⟩ := chartHerm_coordChange b hκ.invariant hz hx₁
  let P := LinearMap.toMatrix b b
    (fderiv ℂ (extChartAt 𝓘(ℂ, E) x₁ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z).toLinearMap
  have hPdet : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).mp hP |>.ne_zero
  have hnsP_pos : 0 < Complex.normSq P.det := Complex.normSq_pos.mpr hPdet
  have hSns : Complex.normSq ((sympMat b σ.1.1 x₀ z).det) =
      (Complex.normSq P.det) ^ 2 * Complex.normSq ((sympMat b σ.1.1 x₁ w).det) := by
    rw [hS_cc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Complex.normSq_mul,
      Complex.normSq_mul]
    change (Complex.normSq P.det * Complex.normSq (sympMat b σ.1.1 x₁ w).det) *
        Complex.normSq P.det = _
    ring
  have hPstar : (P.map star).det = star P.det := by
    simp [Matrix.det_apply, Units.smul_def]
  have hH_im : (chartHerm b κ x₁ w).det.im = 0 :=
    (Complex.pos_iff.mp (chartHerm_posDef b hκ x₁ hw).det_pos).2.symm
  have hH_eq : (chartHerm b κ x₁ w).det = ((chartHerm b κ x₁ w).det.re : ℂ) :=
    Complex.ext rfl (by simp [hH_im])
  have hHre : (chartHerm b κ x₀ z).det.re = Complex.normSq P.det * (chartHerm b κ x₁ w).det.re := by
    have hdet : (chartHerm b κ x₀ z).det =
        ((Complex.normSq P.det * (chartHerm b κ x₁ w).det.re : ℝ) : ℂ) := by
      rw [hH_cc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPstar]
      change P.det * (chartHerm b κ x₁ w).det * star P.det = _
      rw [hH_eq, mul_assoc, mul_comm ((chartHerm b κ x₁ w).det.re : ℂ) (star P.det), ← mul_assoc,
        Complex.star_def, Complex.mul_conj]
      push_cast; simp
    rw [hdet, Complex.ofReal_re]
  have hHpos : (chartHerm b κ x₁ w).det.re ≠ 0 :=
    (Complex.pos_iff.mp (chartHerm_posDef b hκ x₁ hw).det_pos).1.ne'
  dsimp only [w]
  rw [hSns, hHre]
  change (Complex.normSq P.det) ^ 2 * Complex.normSq (sympMat b σ.1.1 x₁ w).det /
      (Complex.normSq P.det * (chartHerm b κ x₁ w).det.re) ^ 2 =
    Complex.normSq (sympMat b σ.1.1 x₁ w).det / (chartHerm b κ x₁ w).det.re ^ 2
  field_simp [hnsP_pos.ne', hHpos]

private lemma contDiffOn_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {U : Set E} {A : E → Matrix ι ι ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) U) :
    ContDiffOn ℝ ∞ (fun y ↦ (A y).det) U := by
  have hprod : ∀ (s : Finset ι) (g : ι → E → ℂ), (∀ i ∈ s, ContDiffOn ℝ ∞ (g i) U) →
      ContDiffOn ℝ ∞ (fun y ↦ ∏ i ∈ s, g i y) U := fun s g hg ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hrew : (fun y ↦ (A y).det) = fun y ↦ ∑ p : Equiv.Perm ι,
      (Equiv.Perm.sign p : ℂ) * ∏ i, A y (p i) i := by
    funext y; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  exact ContDiffOn.sum fun p _ ↦ contDiffOn_const.mul (hprod _ _ fun i _ ↦ hA (p i) i)

private def sympLogPotential {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.IsKahler E)
    {σ : Dolbeault.closedForms E M ℂ 2 0}
    (hσ : ∀ (x : M) (u : E), u ≠ 0 → ∃ v : E, (σ.1.1.1 x) ![u, v] ≠ 0) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  let b := Module.finBasis ℂ E
  let hφ : σ.1.1.IsOfType (ofComplexManifold E M) 2 0 :=
    ((SmoothAlmostComplexStructure.mem_typeForms (ofComplexManifold E M) 2 0 σ.1.1).mp σ.1.2)
  let ratio : M → ℝ := fun x ↦
    Complex.normSq ((sympMat b σ.1.1 x (extChartAt 𝓘(ℝ, E) x x)).det) /
      ((chartHerm b κ x (extChartAt 𝓘(ℝ, E) x x)).det.re) ^ 2
  have hratio_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ratio := fun x₀ ↦ by
    let g : E → ℝ := fun z ↦
      Complex.normSq ((sympMat b σ.1.1 x₀ z).det) / ((chartHerm b κ x₀ z).det.re) ^ 2
    have hg_cd : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀).target := fun z hz ↦ by
      have hS_cd := contDiffOn_matrix_det (sympMat_contDiffOn b σ.1.1 x₀)
      have hH_cd := contDiffOn_matrix_det (contDiffOn_chartHerm_entry b κ x₀)
      have hns_cd : ContDiffWithinAt ℝ ∞
          (fun y ↦ Complex.normSq ((sympMat b σ.1.1 x₀ y).det))
          (extChartAt 𝓘(ℝ, E) x₀).target z := by
        have heq : (fun y ↦ Complex.normSq ((sympMat b σ.1.1 x₀ y).det)) =
            fun y ↦ ((sympMat b σ.1.1 x₀ y).det).re ^ 2 +
              ((sympMat b σ.1.1 x₀ y).det).im ^ 2 := by
          funext y; simp [Complex.normSq_apply, sq]
        rw [heq]
        exact ((Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt z (hS_cd z hz)).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt z (hS_cd z hz)).pow 2)
      have hHre_cd :=
        ((Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt z (hH_cd z hz)).pow 2)
      have hH_ne : ((chartHerm b κ x₀ z).det.re) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Complex.pos_iff.mp (chartHerm_posDef b hκ x₀ hz).det_pos).1.ne'
      exact hns_cd.div hHre_cd hH_ne
    have hg_at : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
      (hg_cd _ (mem_extChartAt_target x₀)).contDiffAt (extChartAt_target_mem_nhds x₀)
    refine ((contMDiffAt_iff_contDiffAt.mpr hg_at).comp x₀
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
    have heq := sympRatio_coordChange b hκ hφ
      ((extChartAt 𝓘(ℝ, E) x₀).map_source hx) (by
        rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx]; exact mem_extChartAt_source x)
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx] at heq
    exact heq.symm
  ⟨fun x ↦ (2 : ℝ)⁻¹ * Real.log (ratio x), fun x₀ ↦ by
    have hpos : ratio x₀ ≠ 0 :=
      (div_pos (Complex.normSq_pos.mpr (sympMat_det_ne_zero b hσ x₀ (mem_extChartAt_target x₀)))
        (sq_pos_of_pos (Complex.pos_iff.mp
          (chartHerm_posDef b hκ x₀ (mem_extChartAt_target x₀)).det_pos).1)).ne'
    exact ((Real.contDiffAt_log.mpr hpos).contMDiffAt.comp x₀
      (hratio_smooth x₀)).const_smul (2 : ℝ)⁻¹⟩

private lemma sympLogPotential_inChart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.IsKahler E)
    {σ : Dolbeault.closedForms E M ℂ 2 0}
    (hσ : ∀ (x : M) (u : E), u ≠ 0 → ∃ v : E, (σ.1.1.1 x) ![u, v] ≠ 0)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    let b := Module.finBasis ℂ E
    sympLogPotential hκ hσ ((extChartAt 𝓘(ℝ, E) x₀).symm z) =
      (2 : ℝ)⁻¹ * Real.log (Complex.normSq ((sympMat b σ.1.1 x₀ z).det)) -
        Real.log ((chartHerm b κ x₀ z).det.re) := by
  let b := Module.finBasis ℂ E
  have hφ : σ.1.1.IsOfType (ofComplexManifold E M) 2 0 :=
    ((SmoothAlmostComplexStructure.mem_typeForms (ofComplexManifold E M) 2 0 σ.1.1).mp σ.1.2)
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hratio_cc := sympRatio_coordChange b hκ hφ hz (mem_extChartAt_source x)
  have hS_pos : 0 < Complex.normSq ((sympMat b σ.1.1 x₀ z).det) :=
    Complex.normSq_pos.mpr (sympMat_det_ne_zero b hσ x₀ hz)
  have hH_pos : 0 < (chartHerm b κ x₀ z).det.re :=
    (Complex.pos_iff.mp (chartHerm_posDef b hκ x₀ hz).det_pos).1
  change (2 : ℝ)⁻¹ * Real.log (Complex.normSq
      ((sympMat b σ.1.1 x (extChartAt 𝓘(ℝ, E) x x)).det) /
      ((chartHerm b κ x (extChartAt 𝓘(ℝ, E) x x)).det.re) ^ 2) = _
  rw [← hratio_cc, Real.log_div hS_pos.ne' (pow_pos hH_pos 2).ne', Real.log_pow]
  push_cast; ring

private lemma wirtingerDel_wirtingerDelBar_log_normSq_eq_zero {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (b : Basis ι ℂ E) (γ δ : ι) {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    {f : E → ℂ} (hf : DifferentiableOn ℂ f U) (hf_ne : ∀ w ∈ U, f w ≠ 0) :
    wirtingerDel b γ
      (wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ))) z = 0 := by
  have hf_cd : ContDiffOn ℂ ∞ f U := hf.contDiffOn_of_finiteDimensional hU
  have hbar_eq : ∀ w ∈ U,
      wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) w =
        star (fderiv ℂ f w (b δ) / f w) := fun w hw ↦ by
    have hfw_at : DifferentiableAt ℂ f w := (hf w hw).differentiableAt (hU.mem_nhds hw)
    let L := fderiv ℂ f w
    have hL_at : HasFDerivAt f (L.restrictScalars ℝ) w := hfw_at.hasFDerivAt.restrictScalars ℝ
    let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have hprod_at : HasFDerivAt (fun y ↦ f y * star (f y))
        (f w • (conjCLM.comp (L.restrictScalars ℝ)) +
          star (f w) • (L.restrictScalars ℝ)) w :=
      hL_at.mul (conjCLM.hasFDerivAt.comp w hL_at)
    have hns_fun : (fun y ↦ Complex.normSq (f y)) = fun y ↦ (f y * star (f y)).re := by
      funext y; simp [Complex.normSq_apply]
    have hns_at : HasFDerivAt (fun y ↦ Complex.normSq (f y))
        (Complex.reCLM.comp (f w • (conjCLM.comp (L.restrictScalars ℝ)) +
          star (f w) • (L.restrictScalars ℝ))) w := by
      rw [hns_fun]; exact Complex.reCLM.hasFDerivAt.comp w hprod_at
    have hns_pos : 0 < Complex.normSq (f w) := Complex.normSq_pos.mpr (hf_ne w hw)
    have hclog_at := Complex.ofRealCLM.hasFDerivAt.comp w (hns_at.log hns_pos.ne')
    have hfd_val : ∀ v : E,
        fderiv ℝ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) w v =
          L v / f w + star (L v / f w) := fun v ↦ by
      rw [show (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) =
          Complex.ofRealCLM ∘ (fun x ↦ Real.log (Complex.normSq (f x))) from rfl,
        hclog_at.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
        ContinuousLinearMap.coe_restrictScalars', Complex.ofRealCLM_apply,
        Complex.reCLM_apply, smul_eq_mul, conjCLM, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply]
      have hre2 : ((f w * (starRingEnd ℂ) (L v) + star (f w) * L v).re : ℂ) =
          f w * (starRingEnd ℂ) (L v) + star (f w) * L v := by
        have him : (f w * (starRingEnd ℂ) (L v) + star (f w) * L v).im = 0 := by
          simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im]; ring
        exact Complex.ext rfl him.symm
      have hns_c : (Complex.normSq (f w) : ℂ) = f w * star (f w) := (Complex.mul_conj (f w)).symm
      push_cast
      rw [hre2, hns_c]
      have hfw_ne : f w ≠ 0 := hf_ne w hw
      have hfw_s : (starRingEnd ℂ) (f w) ≠ 0 := star_ne_zero.mpr hfw_ne
      rw [Complex.star_def, map_div₀]
      field_simp [hfw_ne, hfw_s]
      ring
    rw [wirtingerDelBar_def, hfd_val (b δ), hfd_val (Complex.I • b δ), map_smul, smul_eq_mul]
    have hstar : star (Complex.I * L (b δ) / f w) = -Complex.I * star (L (b δ) / f w) := by
      rw [mul_div_assoc, star_mul, Complex.star_def, Complex.conj_I]; ring
    rw [hstar]
    calc (2 : ℂ)⁻¹ * (L (b δ) / f w + star (L (b δ) / f w) +
          Complex.I * (Complex.I * L (b δ) / f w + -Complex.I * star (L (b δ) / f w)))
        = (2 : ℂ)⁻¹ * (L (b δ) / f w + Complex.I ^ 2 * (L (b δ) / f w) +
            star (L (b δ) / f w) - Complex.I ^ 2 * star (L (b δ) / f w)) := by ring
      _ = star (L (b δ) / f w) := by rw [Complex.I_sq]; ring
  let g : E → ℂ := fun w ↦ fderiv ℂ f w (b δ) / f w
  have hfd_diff : DifferentiableOn ℂ (fun w ↦ fderiv ℂ f w) U :=
    (hf_cd.fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn (by simp)
  have hg_diff : DifferentiableAt ℂ g z := by
    have h1 : DifferentiableAt ℂ (fun w ↦ fderiv ℂ f w (b δ)) z :=
      (ContinuousLinearMap.apply ℂ ℂ (b δ)).differentiableAt.comp z
        ((hfd_diff z hz).differentiableAt (hU.mem_nhds hz))
    have h2 : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hU.mem_nhds hz)
    simpa only [g, div_eq_mul_inv] using h1.fun_mul (h2.fun_inv (hf_ne z hz))
  have hg_delBar : wirtingerDelBar b γ g z = 0 := by
    have hR := hg_diff.hasFDerivAt.restrictScalars ℝ
    rw [wirtingerDelBar_def, hR.fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
    linear_combination (2 : ℂ)⁻¹ * (fderiv ℂ g z) (b γ) * Complex.I_sq
  have hstar_del : wirtingerDel b γ (fun y ↦ star (g y)) z = 0 := by
    rw [← star_wirtingerDelBar b γ (hg_diff.restrictScalars ℝ), hg_delBar, star_zero]
  have hev : wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) =ᶠ[𝓝 z]
      fun y ↦ star (g y) := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact hbar_eq w hw
  rw [wirtingerDel_def, hev.fderiv_eq, ← wirtingerDel_def]
  exact hstar_del

/-- **Vanishing of the Ricci class on a holomorphic symplectic Kähler manifold**: if `(M, κ)` is a
Kähler manifold admitting a global holomorphic closed `(2, 0)`-form `σ` that is pointwise
nondegenerate (`σ(x) (u, ·) ≠ 0` for all `u ≠ 0`), then `hκ.ricciClass = 0` in
$H^2_{\mathrm{dR}}(M, \mathbb{R})$. -/
theorem ricciClass_eq_zero_of_nondegenerate_holomorphic_twoForm
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] {κ : SmoothTwoForm 𝓘(ℝ, E) M} (hκ : κ.IsKahler E)
    (σ : Dolbeault.closedForms E M ℂ 2 0)
    (hσ : ∀ (x : M) (u : E), u ≠ 0 → ∃ v : E, (σ.1.1.1 x) ![u, v] ≠ 0) :
    hκ.ricciClass = 0 := by
  let u := sympLogPotential hκ hσ
  have hric_eq : hκ.ricciForm = realIDelDelBar E u := by
    let b := Module.finBasis ℂ E
    refine SmoothBundleForm.ext fun x₀ v ↦ ?_
    refine congrFun (congrArg DFunLike.coe (eq_of_hermMatrixOfForm_eq b
      (SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant hκ.invariant_ricciForm x₀)
      (SmoothTwoForm.IsKahler.eval_I_smul_eq_of_invariant (invariant_realIDelDelBar u) x₀)
      ?_)) v
    ext γ δ
    let z := extChartAt 𝓘(ℝ, E) x₀ x₀
    have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
    have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
      (isOpen_extChartAt_target x₀).mem_nhds hz
    have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
        hermMatrixOfForm b (η.1 x₀) γ δ = chartHerm b η x₀ z γ δ := by rw [chartHerm_self]
    rw [hch hκ.ricciForm, hch (realIDelDelBar E u),
      SmoothTwoForm.IsKahler.chartHerm_ricciForm b hκ x₀ hz,
      chartHerm_realIDelDelBar b u x₀ hz]
    let f : E → ℂ := fun w ↦ (sympMat b σ.1.1 x₀ w).det
    have hf_holo : DifferentiableOn ℂ f (extChartAt 𝓘(ℝ, E) x₀).target := by
      have hφ : σ.1.1.IsHolomorphic := (TauCeti.SmoothForm.isHolomorphic_iff σ.1.1).mpr
        ⟨((ofComplexManifold E M).mem_typeForms 2 0 σ.1.1).1 σ.1.2,
          (Dolbeault.mem_closedForms 2 0 _).1 σ.2⟩
      have hrew : f = fun w ↦ ∑ p : Equiv.Perm (Fin (finrank ℂ E)),
          (Equiv.Perm.sign p : ℂ) * ∏ i, sympMat b σ.1.1 x₀ w (p i) i := by
        funext w
        change (sympMat b σ.1.1 x₀ w).det = _
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      have hprod : ∀ (p : Equiv.Perm (Fin (finrank ℂ E)))
          (s : Finset (Fin (finrank ℂ E))),
          DifferentiableOn ℂ (fun w ↦ ∏ i ∈ s, sympMat b σ.1.1 x₀ w (p i) i)
            (extChartAt 𝓘(ℝ, E) x₀).target := by
        intro p s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          simpa only [Finset.prod_cons] using
            (sympMat_differentiableOn b hφ x₀ (p a) a).fun_mul ih
      have hsum := DifferentiableOn.sum fun p (_ : p ∈ Finset.univ) ↦
        (hprod p Finset.univ).const_mul (Equiv.Perm.sign p : ℂ)
      rw [show (fun w ↦ ∑ p : Equiv.Perm (Fin (finrank ℂ E)),
          (Equiv.Perm.sign p : ℂ) * ∏ i, sympMat b σ.1.1 x₀ w (p i) i) =
          ∑ p : Equiv.Perm (Fin (finrank ℂ E)), fun w ↦
            (Equiv.Perm.sign p : ℂ) * ∏ i, sympMat b σ.1.1 x₀ w (p i) i from
        funext fun w ↦ (Finset.sum_apply w Finset.univ fun p w ↦
          (Equiv.Perm.sign p : ℂ) * ∏ i, sympMat b σ.1.1 x₀ w (p i) i).symm]
      exact hsum
    have hf_ne : ∀ w ∈ (extChartAt 𝓘(ℝ, E) x₀).target, f w ≠ 0 := fun w hw ↦
      sympMat_det_ne_zero b hσ x₀ hw
    have hu_eq : (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ ((2 : ℝ)⁻¹ : ℂ) * (Real.log (Complex.normSq (f w)) : ℂ) -
          (Real.log ((chartHerm b κ x₀ w).det.re) : ℂ) := by
      filter_upwards [hz_nhds] with w hw
      rw [sympLogPotential_inChart hκ hσ x₀ hw]; push_cast; rfl
    have hlogf_c2 : ContDiffAt ℝ 2 (fun w ↦ (Real.log (Complex.normSq (f w)) : ℂ)) z := by
      have hS_cd : ContDiffAt ℝ 2 f z :=
        (((hf_holo.contDiffOn_of_finiteDimensional (isOpen_extChartAt_target x₀)).restrict_scalars
          ℝ) z hz).contDiffAt hz_nhds |>.of_le le_top
      have hns_cd : ContDiffAt ℝ 2 (fun w ↦ Complex.normSq (f w)) z := by
        have heq : (fun w ↦ Complex.normSq (f w)) = fun w ↦ (f w).re ^ 2 + (f w).im ^ 2 := by
          funext w; simp [Complex.normSq_apply, sq]
        rw [heq]
        exact ((Complex.reCLM.contDiff.contDiffAt.comp z hS_cd).pow 2).add
          ((Complex.imCLM.contDiff.contDiffAt.comp z hS_cd).pow 2)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (hns_cd.log (Complex.normSq_pos.mpr (hf_ne z hz)).ne')
    have hlogH_c2 := SmoothTwoForm.IsKahler.contDiffAt_log_det_chartHerm b hκ x₀ hz
    have hbar_eq : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ ((2 : ℝ)⁻¹ : ℂ) *
            wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) w -
          wirtingerDelBar b δ (fun y ↦ (Real.log ((chartHerm b κ x₀ y).det.re) : ℂ)) w := by
      have hf_nhds : ∀ᶠ w in 𝓝 z,
          DifferentiableAt ℝ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) w :=
        (hlogf_c2.eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
          hw.differentiableAt (by simp)
      have hH_nhds : ∀ᶠ w in 𝓝 z,
          DifferentiableAt ℝ (fun y ↦ (Real.log ((chartHerm b κ x₀ y).det.re) : ℂ)) w :=
        (hlogH_c2.eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
          hw.differentiableAt (by simp)
      filter_upwards [hu_eq.eventuallyEq_nhds, hf_nhds, hH_nhds] with w hw hfd hHd
      have hsub : (fun y ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm y) : ℂ)) =ᶠ[𝓝 w]
          fun y ↦ ((2 : ℝ)⁻¹ : ℂ) * (Real.log (Complex.normSq (f y)) : ℂ) +
            (-1 : ℂ) * (Real.log ((chartHerm b κ x₀ y).det.re) : ℂ) := by
        filter_upwards [hw] with y hy; rw [hy]; ring
      rw [wirtingerDelBar_def, hsub.fderiv_eq, ← wirtingerDelBar_def,
        wirtingerDelBar_add b δ (hfd.const_mul _) (hHd.const_mul _),
        wirtingerDelBar_const_mul b δ _ hfd, wirtingerDelBar_const_mul b δ (-1 : ℂ) hHd]
      ring
    have hdel_diff : ∀ {g : E → ℂ}, ContDiffAt ℝ 2 g z →
        DifferentiableAt ℝ (wirtingerDelBar b δ g) z := fun {g} hg ↦ by
      have hf1 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      let ev1 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (b δ)
      let ev2 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • b δ)
      have hfn : wirtingerDelBar b δ g =
          fun w ↦ (2 : ℂ)⁻¹ * (ev1 (fderiv ℝ g w) + Complex.I * ev2 (fderiv ℝ g w)) :=
        funext fun w ↦ wirtingerDelBar_def b δ g w
      rw [hfn]
      exact ((ev1.differentiableAt.comp z hf1).add
        ((ev2.differentiableAt.comp z hf1).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
    have hsub : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ ((2 : ℝ)⁻¹ : ℂ) *
            wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ)) w +
          (-1 : ℂ) *
            wirtingerDelBar b δ (fun y ↦ (Real.log ((chartHerm b κ x₀ y).det.re) : ℂ)) w := by
      filter_upwards [hbar_eq] with w hw; rw [hw]; ring
    have hdel_eq : wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ))) z =
        ((2 : ℝ)⁻¹ : ℂ) * wirtingerDel b γ
            (wirtingerDelBar b δ (fun y ↦ (Real.log (Complex.normSq (f y)) : ℂ))) z -
          wirtingerDel b γ
            (wirtingerDelBar b δ (fun y ↦ (Real.log ((chartHerm b κ x₀ y).det.re) : ℂ))) z := by
      rw [wirtingerDel_def, hsub.fderiv_eq, ← wirtingerDel_def,
        wirtingerDel_add b γ ((hdel_diff hlogf_c2).const_mul _) ((hdel_diff hlogH_c2).const_mul _),
        wirtingerDel_const_mul b γ _ (hdel_diff hlogf_c2),
        wirtingerDel_const_mul b γ (-1 : ℂ) (hdel_diff hlogH_c2)]
      ring
    rw [hdel_eq, wirtingerDel_wirtingerDelBar_log_normSq_eq_zero b γ δ
      (isOpen_extChartAt_target x₀) hz hf_holo hf_ne, mul_zero, zero_sub]
    ring
  rw [hκ.ricciClass_def]
  refine (deRhamCohomology.mk_eq_zero_iff (I := 𝓘(ℝ, E)) (k := 2) _).mpr ?_
  change hκ.ricciForm ∈ exactForms 𝓘(ℝ, E) M 2
  rw [hric_eq]
  exact realIDelDelBar_mem_exactForms u

end PaperLib.Geometry.Complex
