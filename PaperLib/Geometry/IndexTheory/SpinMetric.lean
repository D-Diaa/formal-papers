/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Clifford-Unitary Smooth Hermitian Metrics on Chiral Spinor Bundles

Establishes global `C^∞` smoothness of first-order tangent principal symbols, packages the odd
chiral Clifford action `c(x, v)` on `Spos ×ᵇ Sneg`, and constructs a smooth `ℂ`-Hermitian
metric `(hPos, hNeg)` on `(Spos, Sneg)` satisfying
`⟪σ⁺(v) ψ, φ⟫_{hNeg} = -⟪ψ, σ⁻(v) φ⟫_{hPos}`.

## Main declarations

- `TauCeti.tangentPrincipalSymbolCLM`, `TauCeti.contMDiff_tangentPrincipalSymbolCLM`,
  `TauCeti.tangentPrincipalSymbol_smul_complex`: smooth bundle-hom regularity and `ℂ`-linearity
  of first-order principal symbols.
- `TauCeti.chiralClifford`, `TauCeti.chiralClifford_comp_self`,
  `TauCeti.chiralClifford_anticomm`, `TauCeti.contMDiff_chiralClifford`: the odd chiral Clifford
  representation on `Spos ×ᵇ Sneg`.
- `TauCeti.SpinHermitianPair`, `TauCeti.exists_spinHermitianPair`: smooth Clifford-skew Hermitian
  metrics `(hPos, hNeg)` and the exact symbol adjointness identity.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

/-! ### 1. Smoothness and `ℂ`-linearity of first-order tangent principal symbols -/

section SymbolSmoothness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, T2Space (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, T2Space (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

private def tangentSymbolLinear
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) : TangentSpace I x →ₗ[ℝ] (V x →L[ℝ] W x) where
  toFun v :=
    let _ := VectorBundle.finiteDimensional ℝ F V x
    (tangentPrincipalSymbol I F V G W D x
      BoundarylessManifold.isInteriorPoint v).toContinuousLinearMap
  map_add' u v := ContinuousLinearMap.ext fun s ↦ by
    change (tangentPrincipalSymbol I F V G W D x _ (u + v)) s =
      (tangentPrincipalSymbol I F V G W D x _ u) s +
        (tangentPrincipalSymbol I F V G W D x _ v) s
    rw [map_add, LinearMap.add_apply]
  map_smul' c v := ContinuousLinearMap.ext fun s ↦ by
    change (tangentPrincipalSymbol I F V G W D x _ (c • v)) s =
      c • (tangentPrincipalSymbol I F V G W D x _ v) s
    rw [map_smul, LinearMap.smul_apply]

/-- Continuous-linear-map packaging of the first-order tangent principal symbol. -/
def tangentPrincipalSymbolCLM
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1) (x : M) :
    TangentSpace I x →L[ℝ] (V x →L[ℝ] W x) :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  (tangentSymbolLinear D x).toContinuousLinearMap

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [∀ x, T2Space (W x)] in
@[simp]
theorem tangentPrincipalSymbolCLM_apply
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (v : TangentSpace I x) (s : V x) :
    tangentPrincipalSymbolCLM D x v s =
      tangentPrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint v s := by
  simp [tangentPrincipalSymbolCLM, tangentSymbolLinear]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, T2Space (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [∀ x, T2Space (W x)] in
private theorem bundlePrincipalSymbol_one_mfderiv_const_sub
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    (y : M) (g : C^∞⟮I, M; ℝ⟯) (σ : Cₛ^∞⟮I; F, V⟯) :
    bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
        (mfderiv I 𝓘(ℝ, ℝ) g y) (σ y) =
      D.1 (g • σ) y - g y • D.1 σ y := by
  let g₀ : C^∞⟮I, M; ℝ⟯ := g - ContMDiffMap.const (g y)
  have hg₀y : g₀ y = 0 := sub_self (g y)
  have hmf : mfderiv I 𝓘(ℝ, ℝ) g₀ y = mfderiv I 𝓘(ℝ, ℝ) g y := by
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (g := fun r : ℝ ↦ r - g y) (f := g) y
      (differentiableAt_id.sub (differentiableAt_const _)).mdifferentiableAt
      (g.contMDiff.mdifferentiable (by decide) y)
    have hcoe : (g₀ : M → ℝ) = (fun r : ℝ ↦ r - g y) ∘ g := by ext z; rfl
    rw [hcoe, hcomp]
    ext w
    simp [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
    rfl
  have hs : g₀ • σ = g • σ - g y • σ := by
    ext z
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
    change (g z - g y) • σ z = g z • σ z - g y • σ z
    exact sub_smul _ _ _
  rw [← hmf, bundlePrincipalSymbol_one_mfderiv I F V G W D y
    BoundarylessManifold.isInteriorPoint g₀ hg₀y σ, hs, map_sub,
    LinearMap.map_smul D.1 (g y) σ, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply, Pi.sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, hg₀y, zero_smul, sub_zero]

omit [∀ x, T2Space (W x)] in
private theorem contMDiffAt_tangentPrincipalSymbol_apply_local
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    (x₀ : M) {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}
    (hv : CMDiffAt ∞ (T% v) x₀) (hs : CMDiffAt ∞ (T% s) x₀) :
    CMDiffAt ∞ (T% fun y ↦ tangentPrincipalSymbolCLM D y (v y) (s y)) x₀ := by
  classical
  let eT := trivializationAt E (TangentSpace I) x₀
  let eV := trivializationAt F V x₀
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  have hx₀T : x₀ ∈ eT.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hx₀V : x₀ ∈ eV.baseSet := mem_baseSet_trivializationAt F V x₀
  have hx₀C : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  let U := (chartAt H x₀).source ∩ eT.baseSet ∩ eV.baseSet
  have hU_open : IsOpen U :=
    ((chartAt H x₀).open_source.inter eT.open_baseSet).inter eV.open_baseSet
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀C, hx₀T⟩, hx₀V⟩
  obtain ⟨ρ, hρsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU_open.mem_nhds hx₀U)).mem_iff.mp
      (hU_open.mem_nhds hx₀U)
  let g : Fin (finrank ℝ E) → C^∞⟮I, M; ℝ⟯ := fun i ↦
    ⟨fun y ↦ if y ∈ U then ρ y * bE.coord i (extChartAt I x₀ y) else 0, by
      intro y
      by_cases hy : y ∈ tsupport (ρ : M → ℝ)
      · have hyU : y ∈ U := hρsupp hy
        have hcd : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞
            (fun z ↦ ρ z * bE.coord i (extChartAt I x₀ z)) U y := by
          refine (ρ.contMDiff.contMDiffAt.contMDiffWithinAt).mul ?_
          have hcoord : ContDiff ℝ ∞ (bE.coord i : E → ℝ) :=
            (bE.coord i).toContinuousLinearMap.contDiff
          exact hcoord.contDiffAt.comp_contMDiffWithinAt
            ((contMDiffOn_extChartAt (I := I) (x := x₀) y hyU.1.1).mono
              fun _ hz ↦ hz.1.1)
        exact (hcd.contMDiffAt (hU_open.mem_nhds hyU)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ by simp [hz])
      · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hy) fun z hz ↦ by
            have hρz : ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
            by_cases hzU : z ∈ U <;> simp [hzU, hρz]⟩
  let σ : Fin (finrank ℝ F) → Cₛ^∞⟮I; F, V⟯ := fun p ↦
    ⟨fun y ↦ ρ y • eV.localFrame bF p y,
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport eV.open_baseSet
        (hρsupp.trans Set.inter_subset_right) (eV.contMDiffOn_localFrame_baseSet ∞ bF p)⟩
  have hnear : ∀ᶠ y in 𝓝 x₀, ρ y = 1 ∧ y ∈ U :=
    ρ.eventuallyEq_one.and (hU_open.mem_nhds hx₀U)
  have hformula : ∀ᶠ y in 𝓝 x₀,
      tangentPrincipalSymbolCLM D y (v y) (s y) =
        ∑ i : Fin (finrank ℝ E), ∑ p : Fin (finrank ℝ F),
          ⟪v y, eT.localFrame bE i y⟫_ℝ •
            (eV.localFrameCoeff I bF p y (s y) •
              (D.1 (g i • σ p) y - g i y • D.1 (σ p) y)) := by
    obtain ⟨U', hU'sub, hU'_open, hx₀U'⟩ := mem_nhds_iff.mp hnear
    filter_upwards [hU'_open.mem_nhds hx₀U'] with y hyU'
    have hρy : ρ y = 1 := (hU'sub hyU').1
    have hyU : y ∈ U := (hU'sub hyU').2
    have hgi_eq (i : Fin (finrank ℝ E)) :
        (g i : M → ℝ) =ᶠ[𝓝 y] fun z ↦ bE.coord i (extChartAt I x₀ z) := by
      filter_upwards [hU'_open.mem_nhds hyU'] with z hzU'
      have hzU : z ∈ U := (hU'sub hzU').2
      change (if z ∈ U then ρ z * bE.coord i (extChartAt I x₀ z) else 0) = _
      simp [hzU, (hU'sub hzU').1]
    let dg : Fin (finrank ℝ E) → (TangentSpace I y →L[ℝ] ℝ) :=
      fun i ↦ mfderiv I 𝓘(ℝ, ℝ) (g i) y
    have hgi_deriv (i : Fin (finrank ℝ E)) (j : Fin (finrank ℝ E)) :
        dg i (eT.localFrame bE j y) = if i = j then 1 else 0 := by
      change (mfderiv I 𝓘(ℝ, ℝ) (g i) y) (eT.localFrame bE j y) = _
      rw [(hgi_eq i).mfderiv_eq]
      have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ))
        (g := ((bE.coord i).toContinuousLinearMap : E → ℝ)) (f := extChartAt I x₀) y
        (bE.coord i).toContinuousLinearMap.differentiableAt.mdifferentiableAt
        (mdifferentiableAt_extChartAt hyU.1.1)
      have hf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          ((bE.coord i).toContinuousLinearMap : E → ℝ) (extChartAt I x₀ y) =
          (bE.coord i).toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv]
        exact (bE.coord i).toContinuousLinearMap.fderiv
      have hy_ext : y ∈ (extChartAt I x₀).source := by simpa [extChartAt_source] using hyU.1.1
      change ((mfderiv I 𝓘(ℝ, ℝ)
        (((bE.coord i).toContinuousLinearMap : E → ℝ) ∘ extChartAt I x₀) y)
        (eT.localFrame bE j y) : ℝ) = if i = j then (1 : ℝ) else 0
      rw [hcomp, ContinuousLinearMap.comp_apply, hf,
        TauCeti.Manifold.mfderiv_extChartAt_localFrame_trivializationAt bE x₀ hy_ext j]
      change (bE.coord i) (bE j) = if i = j then (1 : ℝ) else 0
      simp only [bE.coord_apply, bE.repr_self, Finsupp.single_apply, eq_comm]
    have hdual :
        InnerProductSpace.toDual ℝ (TangentSpace I y) (v y) =
          ∑ i : Fin (finrank ℝ E), ⟪v y, eT.localFrame bE i y⟫_ℝ • dg i := by
      let byT := eT.basisAt bE hyU.1.2
      have hbj (j : Fin (finrank ℝ E)) : byT j = eT.localFrame bE j y := by
        change eT.basisAt bE hyU.1.2 j = _
        rw [TauCeti.Manifold.basisAt_apply bE hyU.1.2 j,
          TauCeti.Manifold.symmL_basis_eq_localFrame bE hyU.1.2]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [← byT.sum_repr w]
      simp only [map_sum, map_smul, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        hbj]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      simp [hgi_deriv]
    have hs_exp :
        s y = ∑ p : Fin (finrank ℝ F), eV.localFrameCoeff I bF p y (s y) • σ p y := by
      have hV := eV.eq_sum_localFrameCoeff_smul (I := I) (b := bF) (s := s) hyU.2
      conv_lhs => rw [hV]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change _ = eV.localFrameCoeff I bF p y (s y) • (ρ y • eV.localFrame bF p y)
      rw [hρy, one_smul]
    rw [tangentPrincipalSymbolCLM_apply, tangentPrincipalSymbol_def, hdual]
    conv_lhs => rw [hs_exp]
    have hlin :
        bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
          (∑ i : Fin (finrank ℝ E), ⟪v y, eT.localFrame bE i y⟫_ℝ • dg i)
          (∑ p : Fin (finrank ℝ F), eV.localFrameCoeff I bF p y (s y) • σ p y) =
          ∑ i : Fin (finrank ℝ E), ∑ p : Fin (finrank ℝ F),
            ⟪v y, eT.localFrame bE i y⟫_ℝ • (eV.localFrameCoeff I bF p y (s y) •
              bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
                (dg i) (σ p y)) := by
      have hadd : ∀ (ξ₁ ξ₂ : TangentSpace I y →L[ℝ] ℝ) (w : V y),
          bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
            (ξ₁ + ξ₂) w =
            bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint ξ₁ w +
              bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint ξ₂ w := by
        intro ξ₁ ξ₂ w
        rw [← (InnerProductSpace.toDual ℝ (TangentSpace I y)).apply_symm_apply (ξ₁ + ξ₂)]
        rw [map_add, ← tangentPrincipalSymbol_def, map_add, LinearMap.add_apply,
          tangentPrincipalSymbol_def, tangentPrincipalSymbol_def,
          (InnerProductSpace.toDual ℝ (TangentSpace I y)).apply_symm_apply,
          (InnerProductSpace.toDual ℝ (TangentSpace I y)).apply_symm_apply]
      have hsum_ξ : ∀ (sι : Finset (Fin (finrank ℝ E)))
          (c : Fin (finrank ℝ E) → TangentSpace I y →L[ℝ] ℝ) (w : V y),
          bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
            (∑ i ∈ sι, c i) w =
            ∑ i ∈ sι, bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
              (c i) w := by
        intro sι c w
        induction sι using Finset.induction with
        | empty =>
          have hz : bundlePrincipalSymbol I F V G W D y BoundarylessManifold.isInteriorPoint
              0 w = 0 := by
            have := map_zero (tangentPrincipalSymbol I F V G W D y
              BoundarylessManifold.isInteriorPoint)
            simpa [tangentPrincipalSymbol_def] using LinearMap.congr_fun this w
          simp [hz]
        | @insert a sι ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
      rw [hsum_ξ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bundlePrincipalSymbol_smul, pow_one, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [LinearMap.map_smul]
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [dg]
    congr 2
    exact bundlePrincipalSymbol_one_mfderiv_const_sub D y (g i) (σ p)
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (hformula.mono fun y hy ↦ congrArg _ hy)
  refine ContMDiffAt.sum_section fun i _ ↦ ContMDiffAt.sum_section fun p _ ↦ ?_
  have hinner : CMDiffAt ∞ (fun y ↦ ⟪v y, eT.localFrame bE i y⟫_ℝ) x₀ :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hv
      ((eT.contMDiffOn_localFrame_baseSet ∞ bE i x₀ hx₀T).contMDiffAt
        (eT.open_baseSet.mem_nhds hx₀T))
  have hcoeff : CMDiffAt ∞ (fun y ↦ eV.localFrameCoeff I bF p y (s y)) x₀ :=
    contMDiffAt_localFrameCoeff bF hx₀V hs p
  have hsec : CMDiffAt ∞ (T% fun y ↦ D.1 (g i • σ p) y - g i y • D.1 (σ p) y) x₀ := by
    have h1 := (D.1 (g i • σ p)).contMDiff x₀
    have h2 := ((g i).contMDiff x₀).smul_section ((D.1 (σ p)).contMDiff x₀)
    exact h1.sub_section h2
  exact hinner.smul_section (hcoeff.smul_section hsec)

omit [∀ x, T2Space (W x)] in
/-- The continuous-linear-map tangent principal symbol of a first-order differential operator is a
globally smooth section of the bundle `Hom(TM, Hom(V, W))`. -/
theorem contMDiff_tangentPrincipalSymbolCLM
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (F →L[ℝ] G))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] (F →L[ℝ] G))
        (E := fun y ↦ TangentSpace I y →L[ℝ] (V y →L[ℝ] W y)) x
        (tangentPrincipalSymbolCLM D x)) := by
  intro x₀
  let eT := trivializationAt E (TangentSpace I) x₀
  let eV := trivializationAt F V x₀
  let eW := trivializationAt G W x₀
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let U := eT.baseSet ∩ eV.baseSet ∩ eW.baseSet
  have hU_open : IsOpen U :=
    (eT.open_baseSet.inter eV.open_baseSet).inter eW.open_baseSet
  have hx₀U : x₀ ∈ U := ⟨⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
    mem_baseSet_trivializationAt F V x₀⟩, mem_baseSet_trivializationAt G W x₀⟩
  let _ : ∀ x, ContinuousAdd (V x →L[ℝ] W x) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ (V x →L[ℝ] W x) := fun _ ↦ inferInstance
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] (F →L[ℝ] G))) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] (F →L[ℝ] G))
        (E := fun z ↦ TangentSpace I z →L[ℝ] (V z →L[ℝ] W z)) y
        (tangentPrincipalSymbolCLM D y)) U := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := eT)
      (e' := eV.continuousLinearMap (RingHom.id ℝ) eW) (b := bE) (f := id) (u := U)
      contMDiffOn_id (fun y hy ↦ ⟨hy.1.1, ⟨hy.1.2, hy.2⟩⟩) fun j ↦ ?_
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := eV)
      (e' := eW) (b := bF) (f := id) (u := U) contMDiffOn_id (fun z hz ↦ ⟨hz.1.2, hz.2⟩)
      fun p z hz ↦ (contMDiffAt_tangentPrincipalSymbol_apply_local D z
        ((eT.contMDiffOn_localFrame_baseSet ∞ bE j z hz.1.1).contMDiffAt
          (eT.open_baseSet.mem_nhds hz.1.1))
        ((eV.contMDiffOn_localFrame_baseSet ∞ bF p z hz.1.2).contMDiffAt
          (eV.open_baseSet.mem_nhds hz.1.2))).contMDiffWithinAt
  exact hhom.contMDiffAt (hU_open.mem_nhds hx₀U)

omit [∀ x, T2Space (W x)] in
/-- Evaluation of `tangentPrincipalSymbolCLM D` on smooth vector fields and smooth sections is
smooth. -/
theorem contMDiffAt_tangentPrincipalSymbolCLM_apply
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    {x : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}
    (hv : CMDiffAt ∞ (T% v) x) (hs : CMDiffAt ∞ (T% s) x) :
    CMDiffAt ∞ (T% fun y ↦ tangentPrincipalSymbolCLM D y (v y) (s y)) x :=
  (((contMDiff_tangentPrincipalSymbolCLM D x).clm_bundle_apply hv).clm_bundle_apply hs)

end SymbolSmoothness

section ComplexSymbolLinearity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W I]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℂ F V] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℂ G W] in
private theorem bundlePrincipalSymbol_one_mfderiv_sub_const
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1)
    (x : M) (g : C^∞⟮I, M; ℝ⟯) (σ : Cₛ^∞⟮I; F, V⟯) :
    bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint
        (mfderiv I 𝓘(ℝ, ℝ) g x) (σ x) =
      D.1 (g • σ) x - g x • D.1 σ x := by
  let g₀ : C^∞⟮I, M; ℝ⟯ := g - ContMDiffMap.const (g x)
  have hg₀x : g₀ x = 0 := sub_self (g x)
  have hmf : mfderiv I 𝓘(ℝ, ℝ) g₀ x = mfderiv I 𝓘(ℝ, ℝ) g x := by
    have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (g := fun r : ℝ ↦ r - g x) (f := g) x
      (differentiableAt_id.sub (differentiableAt_const _)).mdifferentiableAt
      (g.contMDiff.mdifferentiable (by decide) x)
    have hcoe : (g₀ : M → ℝ) = (fun r : ℝ ↦ r - g x) ∘ g := by ext z; rfl
    rw [hcoe, hcomp]
    ext w
    simp [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
    rfl
  have hs : g₀ • σ = g • σ - g x • σ := by
    ext z
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      ContMDiffSection.smul_apply, ContMDiffSection.smul_apply]
    change (g z - g x) • σ z = g z • σ z - g x • σ z
    exact sub_smul _ _ _
  rw [← hmf, bundlePrincipalSymbol_one_mfderiv I F V G W D x
    BoundarylessManifold.isInteriorPoint g₀ hg₀x σ, hs, map_sub,
    LinearMap.map_smul D.1 (g x) σ, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply, Pi.sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, hg₀x, zero_smul, sub_zero]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] in
/-- If a first-order differential operator between complex smooth vector bundles is `ℂ`-linear
on global smooth sections, then its tangent principal symbol is `ℂ`-linear on every fibre. -/
theorem tangentPrincipalSymbol_smul_complex
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
      Cₛ^∞⟮I; G, W⟯ 1}
    (hC : ∀ (c : ℂ) (ψ : Cₛ^∞⟮I; F, V⟯), D.1 (c • ψ) = c • D.1 ψ)
    (x : M) (v : TangentSpace I x) (c : ℂ) (u : V x) :
    tangentPrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint v (c • u) =
      c • tangentPrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint v u := by
  let ξ := InnerProductSpace.toDual ℝ (TangentSpace I x) v
  obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
    ((smoothCotangentEquiv (BoundarylessManifold.isInteriorPoint (I := I) (x := x))).symm ξ)
  have h1 := smoothCotangentEquiv_toCotangent
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) f₀
  rw [hf₀, LinearEquiv.apply_symm_apply] at h1
  have hmf : (mfderiv I 𝓘(ℝ, ℝ) f₀.1 x : TangentSpace I x →L[ℝ] ℝ) = ξ :=
    ContinuousLinearMap.ext fun w ↦
      (mvfderiv_apply_eq_mfderiv_apply (I := I) f₀.1 x w).symm.trans
        (DFunLike.congr_fun h1.symm w)
  let eV := trivializationAt F V x
  have hxV : x ∈ eV.baseSet := mem_baseSet_trivializationAt F V x
  obtain ⟨ρ, hρsupp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (eV.open_baseSet.mem_nhds hxV)).mem_iff.mp
      (eV.open_baseSet.mem_nhds hxV)
  have hu_cd : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := V) y (eV.symm y (eV.continuousLinearMapAt ℝ x u)))
      eV.baseSet :=
    TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := eV)
      (eV.continuousLinearMapAt ℝ x u)
  let s : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y ↦ ρ y • eV.symm y (eV.continuousLinearMapAt ℝ x u),
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport eV.open_baseSet hρsupp hu_cd⟩
  have hsx : s x = u := by
    have hρ1 : ρ x = 1 := ρ.eventuallyEq_one.self_of_nhds
    change ρ x • eV.symm x (eV.continuousLinearMapAt ℝ x u) = u
    rw [hρ1, one_smul, ← eV.symmL_apply (R := ℝ) hxV]
    exact eV.symmL_continuousLinearMapAt (R := ℝ) hxV u
  have hreal_smul :
      (f₀.1 : C^∞⟮I, M; ℝ⟯) • (c • s) =
        c • ((f₀.1 : C^∞⟮I, M; ℝ⟯) • s) := by
    ext y
    rw [ContMDiffSection.smul_apply,
      congrFun (ContMDiffSection.coe_smul_of_normedAlgebra c s) y, Pi.smul_apply,
      congrFun (ContMDiffSection.coe_smul_of_normedAlgebra c _) y, Pi.smul_apply,
      ContMDiffSection.smul_apply,
      ← algebraMap_smul ℂ (f₀.1 y) (c • s y), ← algebraMap_smul ℂ (f₀.1 y) (s y),
      smul_smul, mul_comm, ← smul_smul]
  rw [tangentPrincipalSymbol_def]
  change (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ) (c • u) =
    c • (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ) u
  have hf0x : (f₀.1 : C^∞⟮I, M; ℝ⟯) x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
  rw [← hmf, ← hsx]
  change bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint
      (mfderiv I 𝓘(ℝ, ℝ) f₀.1 x) ((c • s) x) = _
  rw [bundlePrincipalSymbol_one_mfderiv I F V G W D x BoundarylessManifold.isInteriorPoint
      f₀.1 hf0x (c • s),
    bundlePrincipalSymbol_one_mfderiv I F V G W D x BoundarylessManifold.isInteriorPoint
      f₀.1 hf0x s,
    hreal_smul, hC c, hC c,
    ContMDiffSection.coe_sub, Pi.sub_apply,
    congrFun (ContMDiffSection.coe_smul_of_normedAlgebra c _) x, Pi.smul_apply,
    ContMDiffSection.smul_apply, hf0x, zero_smul, sub_zero,
    ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, hf0x, zero_smul,
    sub_zero]

end ComplexSymbolLinearity

/-! ### 2. Odd chiral Clifford representation on `Spos ×ᵇ Sneg` -/

section ChiralClifford

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ 1}

/-- The positive chiral principal symbol packaged as a `ℂ`-linear continuous linear map. -/
def sigmaPosCLM (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) (v : TangentSpace I x) :
    Spos x →L[ℂ] Sneg x :=
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
  let σlin : Spos x →ₗ[ℂ] Sneg x :=
    { toFun := tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
        BoundarylessManifold.isInteriorPoint v
      map_add' := fun u₁ u₂ ↦ map_add _ u₁ u₂
      map_smul' := fun c u ↦ tangentPrincipalSymbol_smul_complex hD'.1 x v c u }
  σlin.toContinuousLinearMap

/-- The negative chiral principal symbol packaged as a `ℂ`-linear continuous linear map. -/
def sigmaNegCLM (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) (v : TangentSpace I x) :
    Sneg x →L[ℂ] Spos x :=
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
  let σlin : Sneg x →ₗ[ℂ] Spos x :=
    { toFun := tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
        BoundarylessManifold.isInteriorPoint v
      map_add' := fun u₁ u₂ ↦ map_add _ u₁ u₂
      map_smul' := fun c u ↦ tangentPrincipalSymbol_smul_complex hD'.2.1 x v c u }
  σlin.toContinuousLinearMap

@[simp]
theorem sigmaPosCLM_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) (ψ : Spos x) :
    sigmaPosCLM hD x v ψ =
      tangentPrincipalSymbol I Fpos Spos Fneg Sneg Dpos x
        BoundarylessManifold.isInteriorPoint v ψ := by
  rfl

@[simp]
theorem sigmaNegCLM_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) (φ : Sneg x) :
    sigmaNegCLM hD x v φ =
      tangentPrincipalSymbol I Fneg Sneg Fpos Spos Dneg x
        BoundarylessManifold.isInteriorPoint v φ := by
  rfl

/-- The odd chiral Clifford representation `c(x, v) (ψ, φ) = (σ⁻(x, v) φ, σ⁺(x, v) ψ)` on
`Spos ×ᵇ Sneg`. -/
def chiralClifford (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    TangentSpace I x →L[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let f : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    { toFun := fun v ↦
        ((ContinuousLinearMap.inl ℂ (Spos x) (Sneg x)).comp (sigmaNegCLM hD x v)).comp
            (ContinuousLinearMap.snd ℂ (Spos x) (Sneg x)) +
          ((ContinuousLinearMap.inr ℂ (Spos x) (Sneg x)).comp (sigmaPosCLM hD x v)).comp
            (ContinuousLinearMap.fst ℂ (Spos x) (Sneg x))
      map_add' := fun u v ↦ ContinuousLinearMap.ext fun p ↦ by
        rcases p with ⟨ψ, φ⟩
        simp [map_add]
      map_smul' := fun r v ↦ ContinuousLinearMap.ext fun p ↦ by
        rcases p with ⟨ψ, φ⟩
        simp [map_smul] }
  f.toContinuousLinearMap

@[simp]
theorem chiralClifford_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) (ψ : Spos x) (φ : Sneg x) :
    chiralClifford hD x v (ψ, φ) = (sigmaNegCLM hD x v φ, sigmaPosCLM hD x v ψ) := by
  simp [chiralClifford]

theorem chiralClifford_comp_self (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (v : TangentSpace I x) :
    (chiralClifford hD x v).comp (chiralClifford hD x v) =
      (-(‖v‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  have hD' := (isChiralSpinDiracPair_def o Dpos Dneg).mp hD
  refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ Prod.ext ?_ ?_
  · have h2 := LinearMap.congr_fun ((hD'.2.2.1 x).comp_self_left v) ψ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at h2
    simp only [ContinuousLinearMap.comp_apply, chiralClifford_apply, sigmaNegCLM_apply,
      sigmaPosCLM_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_fst]
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp h2
  · have h1 := LinearMap.congr_fun ((hD'.2.2.1 x).comp_self_right v) φ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_neg] at h1
    simp only [ContinuousLinearMap.comp_apply, chiralClifford_apply, sigmaNegCLM_apply,
      sigmaPosCLM_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_snd]
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp h1

theorem chiralClifford_anticomm (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (u v : TangentSpace I x) :
    (chiralClifford hD x u).comp (chiralClifford hD x v) +
        (chiralClifford hD x v).comp (chiralClifford hD x u) =
      (-(2 * ⟪u, v⟫_ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  have hsum := chiralClifford_comp_self hD x (u + v)
  rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, chiralClifford_comp_self hD x u,
    chiralClifford_comp_self hD x v, norm_add_sq_real] at hsum
  have hsub := congrArg (fun T ↦ T -
    ((-(‖u‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) +
      (-(‖v‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x))) hsum
  calc
    (chiralClifford hD x u).comp (chiralClifford hD x v) +
        (chiralClifford hD x v).comp (chiralClifford hD x u)
      = ((-(‖u‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) +
          (chiralClifford hD x u).comp (chiralClifford hD x v) +
          ((chiralClifford hD x v).comp (chiralClifford hD x u) +
            (-(‖v‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x))) -
          ((-(‖u‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) +
            (-(‖v‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) := by abel
    _ = (-(‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2)) •
            ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) -
          ((-(‖u‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) +
            (-(‖v‖ ^ 2 : ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) := by
          exact hsub
    _ = (-(2 * ⟪u, v⟫_ℝ)) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
          refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ ?_
          simp only [sub_apply, add_apply, neg_add, add_smul, neg_smul]
          abel

theorem chiralClifford_anticomm_of_ortho (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {u v : TangentSpace I x} (huv : ⟪u, v⟫_ℝ = 0) :
    (chiralClifford hD x u).comp (chiralClifford hD x v) =
      -((chiralClifford hD x v).comp (chiralClifford hD x u)) := by
  have h := chiralClifford_anticomm hD x u v
  rw [huv, mul_zero, neg_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem chiralClifford_comp_self_of_norm_one (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    (chiralClifford hD x v).comp (chiralClifford hD x v) =
      -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  rw [chiralClifford_comp_self, hv, one_pow, neg_smul, one_smul]

/-- Clifford mask product `∏_{a} c(e_a)^{f a}` on `(Spos ×ᵇ Sneg) x`. -/
def chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) (f : Fin m → Bool) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  (List.ofFn fun a : Fin m ↦
    if f a then chiralClifford hD x (e a)
    else ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)).prod

theorem chiralCliffordMask_zero (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : Fin 0 → TangentSpace I x) (f : Fin 0 → Bool) :
    chiralCliffordMask hD x e f = ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
  simp [chiralCliffordMask]
  rfl

theorem chiralCliffordMask_cons (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin (m + 1) → TangentSpace I x) (f : Fin (m + 1) → Bool) :
    chiralCliffordMask hD x e f =
      (if f 0 then chiralClifford hD x (e 0)
       else ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)) *
        chiralCliffordMask hD x (fun i : Fin m ↦ e i.succ) (fun i : Fin m ↦ f i.succ) := by
  simp [chiralCliffordMask, List.ofFn_succ]

private theorem card_filter_bool_succ {m : ℕ} (f : Fin (m + 1) → Bool) :
    (Finset.univ.filter fun a ↦ f a = true).card =
      (if f 0 = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

theorem chiralCliffordMask_comm_of_ortho (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) (v : TangentSpace I x)
    (hperp : ∀ a, ⟪e a, v⟫_ℝ = 0) (f : Fin m → Bool) :
    chiralCliffordMask hD x e f * chiralClifford hD x v =
      ((-1 : ℝ) ^ (Finset.univ.filter fun a ↦ f a = true).card) •
        (chiralClifford hD x v * chiralCliffordMask hD x e f) := by
  induction m with
  | zero =>
    have hc : (Finset.univ.filter fun a : Fin 0 ↦ f a = true).card = 0 := by simp
    rw [hc, pow_zero, one_smul]
    simp [chiralCliffordMask]
  | succ m ih =>
    rw [chiralCliffordMask_cons]
    have hsplit := card_filter_bool_succ f
    have ih' := ih (fun i ↦ e i.succ) (fun i ↦ hperp i.succ) (fun i ↦ f i.succ)
    rw [mul_assoc, ih', mul_smul_comm]
    by_cases hf0 : f 0 = true
    · simp only [hf0, ↓reduceIte, hsplit, pow_add, pow_one, mul_comm (-1 : ℝ), mul_smul]
      have h0 : chiralClifford hD x (e 0) * chiralClifford hD x v =
          -(chiralClifford hD x v * chiralClifford hD x (e 0)) :=
        chiralClifford_anticomm_of_ortho hD x (hperp 0)
      rw [← mul_assoc, h0, neg_mul, mul_assoc]
      simp only [neg_one_smul, smul_neg]
    · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
      simp only [hf0', Bool.false_eq_true, ↓reduceIte, hsplit, zero_add]
      congr 1

theorem chiralCliffordMask_comp_chiralClifford (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} {e : Fin m → TangentSpace I x} (he : Orthonormal ℝ e)
    (f : Fin m → Bool) (a₀ : Fin m) :
    chiralCliffordMask hD x e f * chiralClifford hD x (e a₀) =
      ((if f a₀ then (-1 : ℝ) else 1) *
        (-1 : ℝ) ^ ((Finset.univ.filter fun a ↦ a₀ < a ∧ f a = true).card)) •
        chiralCliffordMask hD x e (flipBit a₀ f) := by
  induction m with
  | zero => exact a₀.elim0
  | succ m ih =>
    cases a₀ using Fin.cases with
    | zero =>
      rw [chiralCliffordMask_cons, chiralCliffordMask_cons]
      have hfsucc : (fun i : Fin m ↦ flipBit 0 f i.succ) = fun i ↦ f i.succ :=
        funext fun i ↦ flipBit_of_ne f (Fin.succ_ne_zero i)
      have hcard :
          (Finset.univ.filter fun a : Fin (m + 1) ↦ (0 : Fin (m + 1)) < a ∧ f a = true).card =
            (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card := by
        have him :
            (Finset.univ.filter fun a : Fin (m + 1) ↦ (0 : Fin (m + 1)) < a ∧ f a = true) =
              (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).image Fin.succ := by
          ext a
          cases a using Fin.cases with
          | zero => simp
          | succ i => simp [Fin.succ_pos]
        rw [him, Finset.card_image_of_injective _ (Fin.succ_injective m)]
      have hcomm := chiralCliffordMask_comm_of_ortho hD x (fun i : Fin m ↦ e i.succ) (e 0)
        (fun i ↦ he.2 (Fin.succ_ne_zero i)) (fun i ↦ f i.succ)
      rw [mul_assoc, hcomm, mul_smul_comm, hfsucc, hcard]
      by_cases hf0 : f 0 = true
      · have hflip0 : flipBit 0 f 0 = false := by simp [hf0]
        simp only [hf0, ↓reduceIte, hflip0, Bool.false_eq_true, ← mul_assoc]
        have hsq : chiralClifford hD x (e 0) * chiralClifford hD x (e 0) =
            (-1 : ℝ) • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) := by
          change (chiralClifford hD x (e 0)).comp (chiralClifford hD x (e 0)) = _
          rw [chiralClifford_comp_self_of_norm_one hD x (he.1 0), neg_one_smul]
        rw [hsq, smul_mul_assoc, smul_smul, mul_comm (-1 : ℝ)]
      · have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
        have hflip0 : flipBit 0 f 0 = true := by simp [hf0']
        simp only [hf0', Bool.false_eq_true, ↓reduceIte, hflip0]
        change ((-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m ↦ f i.succ = true).card) •
          ((ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)).comp
            (chiralClifford hD x (e 0) *
              chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ))) = _
        rw [ContinuousLinearMap.id_comp, one_mul]
    | succ a₀ =>
      rw [chiralCliffordMask_cons, chiralCliffordMask_cons]
      have hf0 : flipBit a₀.succ f 0 = f 0 := flipBit_of_ne f (Fin.succ_ne_zero a₀).symm
      have hfsucc : (fun i : Fin m ↦ flipBit a₀.succ f i.succ) =
          flipBit a₀ (fun i : Fin m ↦ f i.succ) := by
        ext i
        by_cases hia : i = a₀
        · subst hia; simp
        · have : i.succ ≠ a₀.succ := fun h ↦ hia (Fin.succ_injective _ h)
          simp [flipBit_of_ne, hia, this]
      have hcard :
          (Finset.univ.filter fun a : Fin (m + 1) ↦ a₀.succ < a ∧ f a = true).card =
            (Finset.univ.filter fun i : Fin m ↦ a₀ < i ∧ f i.succ = true).card := by
        have him :
            (Finset.univ.filter fun a : Fin (m + 1) ↦ a₀.succ < a ∧ f a = true) =
              (Finset.univ.filter fun i : Fin m ↦ a₀ < i ∧ f i.succ = true).image
                Fin.succ := by
          ext a
          cases a using Fin.cases with
          | zero => simp
          | succ i => simp [Fin.succ_lt_succ_iff]
        rw [him, Finset.card_image_of_injective _ (Fin.succ_injective m)]
      have he' : Orthonormal ℝ (fun i : Fin m ↦ e i.succ) :=
        ⟨fun i ↦ he.1 i.succ, fun {i j} hij ↦ he.2 ((Fin.succ_injective m).ne hij)⟩
      rw [mul_assoc, ih he' (fun i ↦ f i.succ) a₀, mul_smul_comm, hf0, hfsucc, hcard]

theorem chiralCliffordMask_parity (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) (f : Fin m → Bool) :
    (Even (Finset.univ.filter fun a ↦ f a = true).card →
      (∀ ψ : Spos x, (chiralCliffordMask hD x e f (ψ, 0)).2 = 0) ∧
      (∀ φ : Sneg x, (chiralCliffordMask hD x e f (0, φ)).1 = 0)) ∧
    (¬ Even (Finset.univ.filter fun a ↦ f a = true).card →
      (∀ ψ : Spos x, (chiralCliffordMask hD x e f (ψ, 0)).1 = 0) ∧
      (∀ φ : Sneg x, (chiralCliffordMask hD x e f (0, φ)).2 = 0)) := by
  induction m with
  | zero =>
    simp [chiralCliffordMask]
  | succ m ih =>
    have hsplit := card_filter_bool_succ f
    have ih' := ih (fun i ↦ e i.succ) (fun i ↦ f i.succ)
    by_cases hf0 : f 0 = true
    · rw [hsplit]
      simp only [hf0, ↓reduceIte]
      rw [add_comm, Nat.even_add_one]
      constructor <;> intro hp
      · constructor
        · intro ψ
          rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (ψ, 0))).2 = 0
          simp only [hf0, ↓reduceIte]
          have h1 := (ih'.2 hp).1 ψ
          rcases hpair :
              chiralCliffordMask hD x (fun i ↦ e i.succ)
                (fun i ↦ f i.succ) (ψ, 0) with ⟨a, b⟩
          simp only [hpair] at h1
          subst h1
          simp
        · intro φ
          rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (0, φ))).1 = 0
          simp only [hf0, ↓reduceIte]
          have h2 := (ih'.2 hp).2 φ
          rcases hpair :
              chiralCliffordMask hD x (fun i ↦ e i.succ)
                (fun i ↦ f i.succ) (0, φ) with ⟨a, b⟩
          simp only [hpair] at h2
          subst h2
          simp
      · constructor
        · intro ψ
          rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (ψ, 0))).1 = 0
          simp only [hf0, ↓reduceIte]
          have h2 := (ih'.1 (not_not.mp hp)).1 ψ
          rcases hpair :
              chiralCliffordMask hD x (fun i ↦ e i.succ)
                (fun i ↦ f i.succ) (ψ, 0) with ⟨a, b⟩
          simp only [hpair] at h2
          subst h2
          simp
        · intro φ
          rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (0, φ))).2 = 0
          simp only [hf0, ↓reduceIte]
          have h1 := (ih'.1 (not_not.mp hp)).2 φ
          rcases hpair :
              chiralCliffordMask hD x (fun i ↦ e i.succ)
                (fun i ↦ f i.succ) (0, φ) with ⟨a, b⟩
          simp only [hpair] at h1
          subst h1
          simp
    · rw [hsplit]
      have hf0' : f 0 = false := Bool.eq_false_iff.2 hf0
      simp only [hf0', Bool.false_eq_true, ↓reduceIte, zero_add]
      constructor <;> intro hp
      · constructor <;> intro u
        · rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (u, 0))).2 = 0
          simp only [hf0', Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
          exact (ih'.1 hp).1 u
        · rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (0, u))).1 = 0
          simp only [hf0', Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
          exact (ih'.1 hp).2 u
      · constructor <;> intro u
        · rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (u, 0))).1 = 0
          simp only [hf0', Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
          exact (ih'.2 hp).1 u
        · rw [chiralCliffordMask_cons]
          change ((if f 0 then chiralClifford hD x (e 0) else _)
            (chiralCliffordMask hD x (fun i ↦ e i.succ) (fun i ↦ f i.succ) (0, u))).2 = 0
          simp only [hf0', Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
          exact (ih'.2 hp).2 u

theorem contMDiffAt_chiralClifford_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {x : M} {v : Π y : M, TangentSpace I y} {s : Π y : M, (Spos ×ᵇ Sneg) y}
    (hv : CMDiffAt ∞ (T% v) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (s y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralClifford hD y (v y) (s y))) x := by
  have hsp := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (s y))).1 hs
  refine (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (chiralClifford hD y (v y) (s y)))).2 ⟨?_, ?_⟩
  · exact (contMDiffAt_tangentPrincipalSymbolCLM_apply Dneg hv hsp.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fpos (E := Spos) y) (by
        conv_lhs => rw [← Prod.mk.eta (p := s y)]
        rw [chiralClifford_apply, sigmaNegCLM_apply, tangentPrincipalSymbolCLM_apply]))
  · exact (contMDiffAt_tangentPrincipalSymbolCLM_apply Dpos hv hsp.1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' Fneg (E := Sneg) y) (by
        conv_lhs => rw [← Prod.mk.eta (p := s y)]
        rw [chiralClifford_apply, sigmaPosCLM_apply, tangentPrincipalSymbolCLM_apply]))

theorem contMDiffOn_chiralCliffordMask_apply (hD : IsChiralSpinDiracPair o Dpos Dneg)
    {U : Set M} (hU : IsOpen U) {m : ℕ}
    {e : Fin m → Π y : M, TangentSpace I y}
    (he : ∀ a, CMDiff[U] ∞ (T% (e a)))
    {s : Π y : M, (Spos ×ᵇ Sneg) y}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (s y)) U)
    (f : Fin m → Bool) :
    ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y
        (chiralCliffordMask hD y (fun a ↦ e a y) f (s y))) U := by
  induction m with
  | zero =>
    simpa [chiralCliffordMask] using hs
  | succ m ih =>
    have hs_tail := ih (fun i ↦ he i.succ) (fun i ↦ f i.succ)
    intro y hy
    by_cases hf0 : f 0 = true
    · refine ((contMDiffAt_chiralClifford_apply hD
        ((he 0 y hy).contMDiffAt (hU.mem_nhds hy))
        ((hs_tail y hy).contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt).congr
        (fun z _ ↦ ?_) ?_
      · simp [chiralCliffordMask_cons, hf0]
      · simp [chiralCliffordMask_cons, hf0]
    · refine (hs_tail y hy).congr (fun z _ ↦ ?_) ?_
      · simp [chiralCliffordMask_cons, hf0]
      · simp [chiralCliffordMask_cons, hf0]

end ChiralClifford

/-! ### 3. Clifford-skew smooth Hermitian metrics on `(Spos, Sneg)` -/

section SpinHermitian

/-- Smooth `ℂ`-Hermitian Riemannian metrics `(metricPos, metricNeg)` on the chiral spinor bundles
`(Spos, Sneg)` for which the Clifford symbols `(σ⁺, σ⁻)` are mutually negative-adjoint. -/
structure SpinHermitianPair
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
    {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [FiniteDimensional ℂ Fpos]
    {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
    [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
    [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
    [ContMDiffVectorBundle ∞ Fpos Spos I]
    {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg]
    [FiniteDimensional ℂ Fneg]
    {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
    [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
    [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
    [ContMDiffVectorBundle ∞ Fneg Sneg I]
    {Dpos :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
        Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
    {Dneg :
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
        Cₛ^∞⟮I; Fpos, Spos⟯ 1}
    (hD : IsChiralSpinDiracPair o Dpos Dneg) where
  /-- Smooth real inner product on `Spos` compatible with complex multiplication. -/
  metricPos : Bundle.ContMDiffRiemannianMetric I ∞ Fpos Spos
  /-- Smooth real inner product on `Sneg` compatible with complex multiplication. -/
  metricNeg : Bundle.ContMDiffRiemannianMetric I ∞ Fneg Sneg
  inner_smul_I_pos : ∀ x (ψ₁ ψ₂ : Spos x),
    metricPos.inner x (Complex.I • ψ₁) (Complex.I • ψ₂) = metricPos.inner x ψ₁ ψ₂
  inner_smul_I_neg : ∀ x (φ₁ φ₂ : Sneg x),
    metricNeg.inner x (Complex.I • φ₁) (Complex.I • φ₂) = metricNeg.inner x φ₁ φ₂
  inner_sigmaPos_eq_neg : ∀ x (v : TangentSpace I x) (ψ : Spos x) (φ : Sneg x),
    metricNeg.inner x (sigmaPosCLM hD x v ψ) φ = -metricPos.inner x ψ (sigmaNegCLM hD x v φ)

namespace SpinHermitianPair

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- The complex Hermitian pairing on `Spos x` induced by `P.metricPos`. -/
def hermPos (P : SpinHermitianPair hD) (x : M) (ψ₁ ψ₂ : Spos x) : ℂ :=
  (P.metricPos.inner x ψ₁ ψ₂ : ℂ) +
    Complex.I * (P.metricPos.inner x (Complex.I • ψ₁) ψ₂ : ℂ)

/-- The complex Hermitian pairing on `Sneg x` induced by `P.metricNeg`. -/
def hermNeg (P : SpinHermitianPair hD) (x : M) (φ₁ φ₂ : Sneg x) : ℂ :=
  (P.metricNeg.inner x φ₁ φ₂ : ℂ) +
    Complex.I * (P.metricNeg.inner x (Complex.I • φ₁) φ₂ : ℂ)

theorem hermPos_re (P : SpinHermitianPair hD) (x : M) (ψ₁ ψ₂ : Spos x) :
    (P.hermPos x ψ₁ ψ₂).re = P.metricPos.inner x ψ₁ ψ₂ := by
  simp [hermPos]

theorem hermNeg_re (P : SpinHermitianPair hD) (x : M) (φ₁ φ₂ : Sneg x) :
    (P.hermNeg x φ₁ φ₂).re = P.metricNeg.inner x φ₁ φ₂ := by
  simp [hermNeg]

theorem hermNeg_sigmaPos_eq_neg (P : SpinHermitianPair hD)
    (x : M) (v : TangentSpace I x) (ψ : Spos x) (φ : Sneg x) :
    P.hermNeg x (sigmaPosCLM hD x v ψ) φ = -P.hermPos x ψ (sigmaNegCLM hD x v φ) := by
  simp only [hermNeg, hermPos, ← map_smul (sigmaPosCLM hD x v), P.inner_sigmaPos_eq_neg]
  push_cast
  ring

end SpinHermitianPair

section Existence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ 1}

private noncomputable def directSumBilinForm
    (g₁ : Bundle.ContMDiffRiemannianMetric I ∞ Fpos Spos)
    (g₂ : Bundle.ContMDiffRiemannianMetric I ∞ Fneg Sneg) (y : M) :
    (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ :=
  ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ (Spos y) (Sneg y))).comp
      ((g₁.inner y).comp (ContinuousLinearMap.fst ℝ (Spos y) (Sneg y)))) +
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ (Spos y) (Sneg y))).comp
      ((g₂.inner y).comp (ContinuousLinearMap.snd ℝ (Spos y) (Sneg y))))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℂ Fpos] [VectorBundle ℂ Fpos Spos] [ContMDiffVectorBundle ∞ Fpos Spos I]
  [FiniteDimensional ℂ Fneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I] in
@[simp]
private theorem directSumBilinForm_apply
    (g₁ : Bundle.ContMDiffRiemannianMetric I ∞ Fpos Spos)
    (g₂ : Bundle.ContMDiffRiemannianMetric I ∞ Fneg Sneg) (y : M)
    (u w : (Spos ×ᵇ Sneg) y) :
    directSumBilinForm g₁ g₂ y u w = g₁.inner y u.1 w.1 + g₂.inner y u.2 w.2 := by
  rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [VectorBundle ℂ Fpos Spos] [VectorBundle ℂ Fneg Sneg] in
private theorem contMDiff_directSumBilinForm
    (g₁ : Bundle.ContMDiffRiemannianMetric I ∞ Fpos Spos)
    (g₂ : Bundle.ContMDiffRiemannianMetric I ∞ Fneg Sneg) :
    ContMDiff I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
        y (directSumBilinForm g₁ g₂ y)) := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg)
    (W := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
    (directSumBilinForm g₁ g₂)).2 fun u hu ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos ×ᵇ Sneg)
    (W := Bundle.Trivial M ℝ)
    (fun y ↦ (directSumBilinForm g₁ g₂ y (u y) :
      (Spos ×ᵇ Sneg) y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun w hw ↦ ?_
  intro x
  have hu' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (u y))).1 (hu x)
  have hw' := (Bundle.contMDiffAt_totalSpace_prod_iff (f := fun y ↦ TotalSpace.mk' (Fpos × Fneg)
    (E := Spos ×ᵇ Sneg) y (w y))).1 (hw x)
  have h1 := ((g₁.contMDiff x).clm_bundle_apply hu'.1).clm_bundle_apply hw'.1
  have h2 := ((g₂.contMDiff x).clm_bundle_apply hu'.2).clm_bundle_apply hw'.2
  exact h1.add_section h2

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [VectorBundle ℂ Fpos Spos] [VectorBundle ℂ Fneg Sneg] in
private theorem contMDiffOn_bilinForm_apply
    {U : Set M} (hU : IsOpen U)
    {B : Π y : M, (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ}
    (hB : ∀ {V : Set M}, IsOpen V → V ⊆ U → ∀ {u w : Π y : M, (Spos ×ᵇ Sneg) y},
      ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (u y)) V →
      ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (w y)) V →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ B y (u y) (w y)) V) :
    ContMDiffOn I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
        (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
        y (B y)) U := by
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  intro x₀ hx₀
  let e := trivializationAt (Fpos × Fneg) (Spos ×ᵇ Sneg) x₀
  let b := Module.finBasis ℝ (Fpos × Fneg)
  have hV_open : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have hx₀V : x₀ ∈ U ∩ e.baseSet := ⟨hx₀, mem_baseSet_trivializationAt _ _ x₀⟩
  have heLoc : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (e.localFrame b i y))
      (U ∩ e.baseSet) := fun i y hy ↦
    (e.contMDiffOn_localFrame_baseSet ∞ b i y hy.2).mono Set.inter_subset_right
  have hsub :
      ContMDiffOn I (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
          (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ) y (B y))
        (U ∩ e.baseSet) := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := e)
      (e' := e.continuousLinearMap (RingHom.id ℝ)
        (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀))
      (u := U ∩ e.baseSet) (b := b) (f := id) contMDiffOn_id
      (fun y hy ↦ ⟨hy.2, ⟨hy.2, by simp⟩⟩) fun i ↦ ?_
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := e)
      (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀)
      (u := U ∩ e.baseSet) (b := b) (f := id) contMDiffOn_id
      (fun z hz ↦ ⟨hz.2, by simp⟩) fun j z hz ↦ ?_
    exact (contMDiffWithinAt_section_iff (IB := I) (F := ℝ) (E := Bundle.Trivial M ℝ)
      (s := fun y ↦ B y (e.localFrame b i y) (e.localFrame b j y))
      (a := U ∩ e.baseSet)).2
      (hB hV_open Set.inter_subset_left (heLoc i) (heLoc j) z hz)
  exact ((hsub.contMDiffAt (hV_open.mem_nhds hx₀V)).contMDiffWithinAt)

/-- Every closed oriented smooth Riemannian manifold of dimension `4 * (k + 1)` with an untwisted
chiral Spin Dirac operator pair `(Dpos, Dneg)` admits a smooth Clifford-skew Hermitian metric
pair `(metricPos, metricNeg)`. -/
theorem exists_spinHermitianPair (hD : IsChiralSpinDiracPair o Dpos Dneg) :
    Nonempty (SpinHermitianPair hD) := by
  let _ : FiniteDimensional ℝ Fpos := Module.Finite.trans ℂ Fpos
  let _ : FiniteDimensional ℝ Fneg := Module.Finite.trans ℂ Fneg
  let _ : FiniteDimensional ℝ (Fpos × Fneg) := Module.Finite.trans ℂ (Fpos × Fneg)
  let _ : ∀ x, ContinuousAdd ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let _ : ∀ x, ContinuousSMul ℝ ((Spos ×ᵇ Sneg) x →L[ℝ] ℝ) := fun _ ↦ inferInstance
  obtain ⟨gPos₀, hgPos₀⟩ :=
    exists_contMDiffRiemannianMetric_inner_smul_I (IB := I) (n := ⊤) (F := Fpos) (V := Spos)
  obtain ⟨gNeg₀, hgNeg₀⟩ :=
    exists_contMDiffRiemannianMetric_inner_smul_I (IB := I) (n := ⊤) (F := Fneg) (V := Sneg)
  let b₀ := directSumBilinForm gPos₀ gNeg₀
  have hb₀_symm : ∀ y u w, b₀ y u w = b₀ y w u := fun y u w ↦ by
    simp only [b₀, directSumBilinForm_apply]
    rw [gPos₀.symm y u.1 w.1, gNeg₀.symm y u.2 w.2]
  have hb₀_pos : ∀ y (u : (Spos ×ᵇ Sneg) y), u ≠ 0 → 0 < b₀ y u u :=
    fun y ⟨u₁, u₂⟩ hu ↦ by
    simp only [b₀, directSumBilinForm_apply]
    rcases ne_or_eq u₁ 0 with h1 | h1
    · have hp : 0 < gPos₀.inner y u₁ u₁ := gPos₀.pos y u₁ h1
      have hq : 0 ≤ gNeg₀.inner y u₂ u₂ := by
        rcases eq_or_ne u₂ 0 with rfl | h2
        · simp
        · exact (gNeg₀.pos y u₂ h2).le
      linarith
    · subst h1
      have h2 : u₂ ≠ 0 := fun h ↦ hu (by ext <;> simp [h])
      have hp : gPos₀.inner y 0 0 = 0 := by simp
      have hq : 0 < gNeg₀.inner y u₂ u₂ := gNeg₀.pos y u₂ h2
      linarith
  have hb₀_I : ∀ y u w, b₀ y (Complex.I • u) (Complex.I • w) = b₀ y u w :=
    fun y u w ↦ by
    simp only [b₀, directSumBilinForm_apply, Prod.smul_fst, Prod.smul_snd]
    rw [hgPos₀ y u.1 w.1, hgNeg₀ y u.2 w.2]
  have hb₀_ortho : ∀ y (ψ : Spos y) (φ : Sneg y), b₀ y (ψ, 0) (0, φ) = 0 :=
    fun y ψ φ ↦ by
    simp [b₀]
  let C : Π y : M, Set ((Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ) :=
    fun y ↦
    {b | ((∀ u w, b u w = b w u) ∧ (∀ u, u ≠ 0 → 0 < b u u) ∧
          Bornology.IsVonNBounded ℝ {u | b u u < 1}) ∧
        (∀ u w, b (Complex.I • u) (Complex.I • w) = b u w) ∧
        (∀ (ψ : Spos y) (φ : Sneg y), b (ψ, 0) (0, φ) = 0) ∧
        (∀ (v : TangentSpace I y) (u w : (Spos ×ᵇ Sneg) y),
          b (chiralClifford hD y v u) (chiralClifford hD y v w) = ‖v‖ ^ 2 * b u w)}
  have hC_conv : ∀ y, Convex ℝ (C y) := fun y b₁ hb₁ b₂ hb₂ r s hr hs hrs ↦ by
    refine ⟨convex_setOfPred_symm_pos_isVonNBounded hb₁.1 hb₂.1 hr hs hrs, ?_, ?_, ?_⟩
    · intro u w
      simp [hb₁.2.1 u w, hb₂.2.1 u w]
    · intro ψ φ
      simp [hb₁.2.2.1 ψ φ, hb₂.2.2.1 ψ φ]
    · intro v u w
      simp only [add_apply, smul_apply, smul_eq_mul, hb₁.2.2.2 v u w, hb₂.2.2.2 v u w]
      ring
  obtain ⟨G, hG⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) I
    (fun y ↦ (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ)
    C hC_conv fun x₀ ↦ by
      obtain ⟨U, hU, hx₀U, e, heFr, heOn⟩ :=
        TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞) (F := E)
          (V := fun y : M ↦ TangentSpace I y) x₀
      let gLoc : Π y : M, (Spos ×ᵇ Sneg) y →L[ℝ] (Spos ×ᵇ Sneg) y →L[ℝ] ℝ :=
        fun y ↦
        ∑ f : Fin (Module.finrank ℝ E) → Bool,
          ((ContinuousLinearMap.precomp ℝ
              ((chiralCliffordMask hD y (e · y) f).restrictScalars ℝ))
            |>.comp ((b₀ y).comp ((chiralCliffordMask hD y (e · y) f).restrictScalars ℝ)))
      have hgLoc_apply (y : M) (u w : (Spos ×ᵇ Sneg) y) :
          gLoc y u w = ∑ f : Fin (Module.finrank ℝ E) → Bool,
            b₀ y (chiralCliffordMask hD y (e · y) f u)
              (chiralCliffordMask hD y (e · y) f w) := by
        simp [gLoc, sum_apply]
      have hgLoc_cd :
          ContMDiffOn I
            (I.prod 𝓘(ℝ, (Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)) ∞
            (fun y ↦ TotalSpace.mk' ((Fpos × Fneg) →L[ℝ] (Fpos × Fneg) →L[ℝ] ℝ)
              (E := fun z ↦ (Spos ×ᵇ Sneg) z →L[ℝ] (Spos ×ᵇ Sneg) z →L[ℝ] ℝ)
              y (gLoc y)) U := by
        refine contMDiffOn_bilinForm_apply hU fun {V} hV hVU {u w} hu hw ↦ ?_
        have hsum : (fun y ↦ gLoc y (u y) (w y)) =
            ∑ f : Fin (Module.finrank ℝ E) → Bool, fun y ↦
              b₀ y (chiralCliffordMask hD y (fun a ↦ e a y) f (u y))
                (chiralCliffordMask hD y (fun a ↦ e a y) f (w y)) := by
          ext y
          rw [Finset.sum_apply]
          exact hgLoc_apply y (u y) (w y)
        rw [hsum]
        refine Finset.sum_induction
          (p := fun g : M → ℝ ↦ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g V)
          _ (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) (contMDiffOn_const (c := (0 : ℝ)))
          fun f _ y hy ↦ ?_
        have hu_m := contMDiffOn_chiralCliffordMask_apply hD hV
          (fun a ↦ (heFr.contMDiffOn a).mono hVU) hu f y hy
        have hw_m := contMDiffOn_chiralCliffordMask_apply hD hV
          (fun a ↦ (heFr.contMDiffOn a).mono hVU) hw f y hy
        have hb₀_cd :=
          ((contMDiff_directSumBilinForm gPos₀ gNeg₀ y).contMDiffWithinAt).clm_bundle_apply
            hu_m |>.clm_bundle_apply hw_m
        exact (contMDiffWithinAt_section_iff (IB := I) (F := ℝ) (E := Bundle.Trivial M ℝ)
          (s := fun y ↦ b₀ y (chiralCliffordMask hD y (fun a ↦ e a y) f (u y))
            (chiralCliffordMask hD y (fun a ↦ e a y) f (w y))) (a := V)).1 hb₀_cd
      refine ⟨U, hU.mem_nhds hx₀U, gLoc, hgLoc_cd, fun y hy ↦ ?_⟩
      have hsymm : ∀ u w, gLoc y u w = gLoc y w u := fun u w ↦ by
        rw [hgLoc_apply, hgLoc_apply]
        exact Finset.sum_congr rfl fun f _ ↦ hb₀_symm y _ _
      have hpos : ∀ u : (Spos ×ᵇ Sneg) y, u ≠ 0 → 0 < gLoc y u u := fun u hu ↦ by
        rw [hgLoc_apply]
        let f₀ : Fin (Module.finrank ℝ E) → Bool := fun _ ↦ false
        have hmask0 : chiralCliffordMask hD y (e · y) f₀ = ContinuousLinearMap.id ℂ _ := by
          simp only [chiralCliffordMask, f₀, Bool.false_eq_true, ↓reduceIte]
          induction (Module.finrank ℝ E) with
          | zero => rfl
          | succ m ihm =>
            rw [List.ofFn_succ, List.prod_cons, ihm]
            rfl
        refine Finset.sum_pos' (fun f _ ↦ ?_) ⟨f₀, Finset.mem_univ f₀, ?_⟩
        · by_cases hm : chiralCliffordMask hD y (e · y) f u = 0
          · simp [hm]
          · exact (hb₀_pos y _ hm).le
        · rw [hmask0, ContinuousLinearMap.id_apply]
          exact hb₀_pos y u hu
      have hbdd : Bornology.IsVonNBounded ℝ {u : (Spos ×ᵇ Sneg) y | gLoc y u u < 1} := by
        let _ : FiniteDimensional ℝ ((Spos ×ᵇ Sneg) y) :=
          VectorBundle.finiteDimensional ℝ (Fpos × Fneg) (Spos ×ᵇ Sneg) y
        let nrm : NormedAddCommGroup ((Spos ×ᵇ Sneg) y) := Prod.normedAddCommGroup
        let nsp : NormedSpace ℝ ((Spos ×ᵇ Sneg) y) := Prod.normedSpace
        exact (gLoc y).isVonNBounded_setOf_lt_one_of_pos hpos
      have hI : ∀ u w, gLoc y (Complex.I • u) (Complex.I • w) = gLoc y u w := fun u w ↦ by
        rw [hgLoc_apply, hgLoc_apply]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [(chiralCliffordMask hD y (e · y) f).map_smul,
          (chiralCliffordMask hD y (e · y) f).map_smul, hb₀_I]
      have horth : ∀ (ψ : Spos y) (φ : Sneg y), gLoc y (ψ, 0) (0, φ) = 0 := fun ψ φ ↦ by
        rw [hgLoc_apply]
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        have hp := chiralCliffordMask_parity hD y (e · y) f
        by_cases hev : Even (Finset.univ.filter fun a ↦ f a = true).card
        · obtain ⟨h1, h2⟩ := hp.1 hev
          have e1 := h1 ψ
          have e2 := h2 φ
          rcases p1 : chiralCliffordMask hD y (e · y) f (ψ, 0) with ⟨a₁, b₁⟩
          rcases p2 : chiralCliffordMask hD y (e · y) f (0, φ) with ⟨a₂, b₂⟩
          simp only [p1] at e1
          simp only [p2] at e2
          subst e1; subst e2
          exact hb₀_ortho y a₁ b₂
        · obtain ⟨h1, h2⟩ := hp.2 hev
          have e1 := h1 ψ
          have e2 := h2 φ
          rcases p1 : chiralCliffordMask hD y (e · y) f (ψ, 0) with ⟨a₁, b₁⟩
          rcases p2 : chiralCliffordMask hD y (e · y) f (0, φ) with ⟨a₂, b₂⟩
          simp only [p1] at e1
          simp only [p2] at e2
          subst e1; subst e2
          rw [hb₀_symm]
          exact hb₀_ortho y a₂ b₁
      have hca (a : Fin (Module.finrank ℝ E)) (u w : (Spos ×ᵇ Sneg) y) :
          gLoc y (chiralClifford hD y (e a y) u) (chiralClifford hD y (e a y) w) = gLoc y u w := by
        rw [hgLoc_apply, hgLoc_apply]
        refine Finset.sum_bij (fun f _ ↦ flipBit a f) (fun f _ ↦ Finset.mem_univ _)
          (fun f₁ _ f₂ _ h ↦ by
            have := congrArg (flipBit a) h
            simpa only [flipBit_flipBit] using this)
          (fun g _ ↦ ⟨flipBit a g, Finset.mem_univ _, flipBit_flipBit a g⟩)
          fun f _ ↦ ?_
        have hcomp := chiralCliffordMask_comp_chiralClifford hD y (heOn y hy) f a
        have h1 : chiralCliffordMask hD y (e · y) f (chiralClifford hD y (e a y) u) =
            ((if f a then (-1 : ℝ) else 1) *
              (-1 : ℝ) ^ ((Finset.univ.filter fun b ↦ a < b ∧ f b = true).card)) •
              chiralCliffordMask hD y (e · y) (flipBit a f) u := by
          have := DFunLike.congr_fun hcomp u
          simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            smul_apply] using this
        have h2 : chiralCliffordMask hD y (e · y) f (chiralClifford hD y (e a y) w) =
            ((if f a then (-1 : ℝ) else 1) *
              (-1 : ℝ) ^ ((Finset.univ.filter fun b ↦ a < b ∧ f b = true).card)) •
              chiralCliffordMask hD y (e · y) (flipBit a f) w := by
          have := DFunLike.congr_fun hcomp w
          simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            smul_apply] using this
        rw [h1, h2, (b₀ y).map_smul, smul_apply, (b₀ y _).map_smul, smul_eq_mul, smul_eq_mul]
        set c : ℝ := (if f a then (-1 : ℝ) else 1) *
          (-1 : ℝ) ^ ((Finset.univ.filter fun b ↦ a < b ∧ f b = true).card)
        have hc2 : c * c = 1 := by
          simp only [c]
          by_cases hfa : f a = true <;> simp [hfa, ← mul_pow]
        calc
          c * (c * b₀ y (chiralCliffordMask hD y (e · y) (flipBit a f) u)
              (chiralCliffordMask hD y (e · y) (flipBit a f) w))
            = (c * c) * b₀ y (chiralCliffordMask hD y (e · y) (flipBit a f) u)
                (chiralCliffordMask hD y (e · y) (flipBit a f) w) := by ring
          _ = b₀ y (chiralCliffordMask hD y (e · y) (flipBit a f) u)
                (chiralCliffordMask hD y (e · y) (flipBit a f) w) := by rw [hc2, one_mul]
      have hskew_a (a : Fin (Module.finrank ℝ E)) (u w : (Spos ×ᵇ Sneg) y) :
          gLoc y (chiralClifford hD y (e a y) u) w = -gLoc y u (chiralClifford hD y (e a y) w) := by
        have h1 := hca a u (chiralClifford hD y (e a y) w)
        have hsq : chiralClifford hD y (e a y) (chiralClifford hD y (e a y) w) = -w := by
          have := DFunLike.congr_fun
            (chiralClifford_comp_self_of_norm_one hD y ((heOn y hy).1 a)) w
          simpa using this
        rw [hsq, map_neg] at h1
        exact neg_eq_iff_eq_neg.mp h1
      have hskew (v : TangentSpace I y) (u w : (Spos ×ᵇ Sneg) y) :
          gLoc y (chiralClifford hD y v u) w = -gLoc y u (chiralClifford hD y v w) := by
        rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdimPos
        · have hsub : Subsingleton (TangentSpace I y) :=
            Module.finrank_zero_iff.mp ((TauCeti.finrank_tangentSpace (I := I) y).trans hdim0)
          have hv0 : v = 0 := Subsingleton.elim v 0
          subst hv0
          simp
        · let _ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hdimPos⟩⟩
          have hv_mem : v ∈ Submodule.span ℝ (Set.range (e · y)) := by
            have hspan : Submodule.span ℝ (Set.range (e · y)) = ⊤ :=
              (heFr.linearIndependent hy).span_eq_top_of_card_eq_finrank
                (by simp [TauCeti.finrank_tangentSpace])
            rw [hspan]
            exact Submodule.mem_top
          induction hv_mem using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨a, rfl⟩
            exact hskew_a a u w
          | zero => simp
          | add x₁ x₂ _ _ ih₁ ih₂ =>
            simp only [map_add, add_apply, ih₁, ih₂, neg_add]
          | smul r x₁ _ ih₁ =>
            simp only [map_smul, smul_apply, smul_eq_mul, ih₁]
            ring
      have hisom (v : TangentSpace I y) (u w : (Spos ×ᵇ Sneg) y) :
          gLoc y (chiralClifford hD y v u) (chiralClifford hD y v w) =
            ‖v‖ ^ 2 * gLoc y u w := by
        rw [hskew v u (chiralClifford hD y v w)]
        have hsq :
            chiralClifford hD y v (chiralClifford hD y v w) = (-(‖v‖ ^ 2 : ℝ)) • w := by
          have := DFunLike.congr_fun (chiralClifford_comp_self hD y v) w
          simpa using this
        rw [hsq, map_smul, smul_eq_mul]
        ring
      exact ⟨⟨hsymm, hpos, hbdd⟩, hI, horth, hisom⟩
  let gPosInner : Π x : M, Spos x →L[ℝ] Spos x →L[ℝ] ℝ := fun x ↦
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ (Spos x) (Sneg x))).comp
      ((G x).comp (ContinuousLinearMap.inl ℝ (Spos x) (Sneg x))))
  let gNegInner : Π x : M, Sneg x →L[ℝ] Sneg x →L[ℝ] ℝ := fun x ↦
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ (Spos x) (Sneg x))).comp
      ((G x).comp (ContinuousLinearMap.inr ℝ (Spos x) (Sneg x))))
  have hgPos_cd :
      ContMDiff I (I.prod 𝓘(ℝ, Fpos →L[ℝ] Fpos →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos →L[ℝ] Fpos →L[ℝ] ℝ)
          (E := fun z ↦ Spos z →L[ℝ] Spos z →L[ℝ] ℝ) y (gPosInner y)) := by
    let _ : ∀ x, ContinuousAdd (Spos x →L[ℝ] ℝ) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ (Spos x →L[ℝ] ℝ) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos)
      (W := fun z ↦ Spos z →L[ℝ] ℝ) gPosInner).2 fun ψ₁ hψ₁ ↦ ?_
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Spos)
      (W := Bundle.Trivial M ℝ)
      (fun y ↦ (gPosInner y (ψ₁ y) :
        Spos y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun ψ₂ hψ₂ ↦ ?_
    intro x
    let mk := fun (ψ : ∀ y, Spos y) y ↦
      TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y (ψ y, (0 : Sneg y))
    have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞ (mk ψ₁) x :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (f := mk ψ₁)).2
        ⟨hψ₁ x, contMDiffAt_zeroSection _ _⟩
    have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞ (mk ψ₂) x :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (f := mk ψ₂)).2
        ⟨hψ₂ x, contMDiffAt_zeroSection _ _⟩
    exact ((G.contMDiff x).clm_bundle_apply h1).clm_bundle_apply h2
  have hgNeg_cd :
      ContMDiff I (I.prod 𝓘(ℝ, Fneg →L[ℝ] Fneg →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (Fneg →L[ℝ] Fneg →L[ℝ] ℝ)
          (E := fun z ↦ Sneg z →L[ℝ] Sneg z →L[ℝ] ℝ) y (gNegInner y)) := by
    let _ : ∀ x, ContinuousAdd (Sneg x →L[ℝ] ℝ) := fun _ ↦ inferInstance
    let _ : ∀ x, ContinuousSMul ℝ (Sneg x →L[ℝ] ℝ) := fun _ ↦ inferInstance
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Sneg)
      (W := fun z ↦ Sneg z →L[ℝ] ℝ) gNegInner).2 fun φ₁ hφ₁ ↦ ?_
    refine (TauCeti.Manifold.contMDiff_hom_iff (V := Sneg) (W := Bundle.Trivial M ℝ)
      (fun y ↦ (gNegInner y (φ₁ y) :
        Sneg y →L[ℝ] Bundle.Trivial M ℝ y))).2 fun φ₂ hφ₂ x ↦ ?_
    let mk := fun (φ : ∀ y, Sneg y) y ↦
      TotalSpace.mk' (Fpos × Fneg) (E := Spos ×ᵇ Sneg) y ((0 : Spos y), φ y)
    have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞ (mk φ₁) x :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (f := mk φ₁)).2
        ⟨contMDiffAt_zeroSection _ _, hφ₁ x⟩
    have h2 : ContMDiffAt I (I.prod 𝓘(ℝ, Fpos × Fneg)) ∞ (mk φ₂) x :=
      (Bundle.contMDiffAt_totalSpace_prod_iff (f := mk φ₂)).2
        ⟨contMDiffAt_zeroSection _ _, hφ₂ x⟩
    exact ((G.contMDiff x).clm_bundle_apply h1).clm_bundle_apply h2
  let mPos : Bundle.ContMDiffRiemannianMetric I ∞ Fpos Spos :=
    { inner := gPosInner
      symm := fun x ψ₁ ψ₂ ↦ (hG x).1.1 (ψ₁, 0) (ψ₂, 0)
      pos := fun x ψ hψ ↦ (hG x).1.2.1 (ψ, 0) (by simp [hψ])
      isVonNBounded := fun x ↦ by
        refine ((hG x).1.2.2.image (ContinuousLinearMap.fst ℝ (Spos x) (Sneg x))).subset ?_
        exact fun ψ hψ ↦ ⟨(ψ, 0), hψ, rfl⟩
      contMDiff := hgPos_cd }
  let mNeg : Bundle.ContMDiffRiemannianMetric I ∞ Fneg Sneg :=
    { inner := gNegInner
      symm := fun x φ₁ φ₂ ↦ (hG x).1.1 (0, φ₁) (0, φ₂)
      pos := fun x φ hφ ↦ (hG x).1.2.1 (0, φ) (by simp [hφ])
      isVonNBounded := fun x ↦ by
        refine ((hG x).1.2.2.image (ContinuousLinearMap.snd ℝ (Spos x) (Sneg x))).subset ?_
        exact fun φ hφ ↦ ⟨(0, φ), hφ, rfl⟩
      contMDiff := hgNeg_cd }
  refine ⟨{
    metricPos := mPos
    metricNeg := mNeg
    inner_smul_I_pos := fun x ψ₁ ψ₂ ↦ by
      simpa [mPos, gPosInner, Prod.smul_mk] using (hG x).2.1 (ψ₁, 0) (ψ₂, 0)
    inner_smul_I_neg := fun x φ₁ φ₂ ↦ by
      simpa [mNeg, gNegInner, Prod.smul_mk] using (hG x).2.1 (0, φ₁) (0, φ₂)
    inner_sigmaPos_eq_neg := fun x v ψ φ ↦ ?_ }⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [sigmaPosCLM_apply, sigmaNegCLM_apply, map_zero, LinearMap.zero_apply,
      zero_apply, neg_zero]
  have hv2 : (‖v‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have h1 := (hG x).2.2.2 v (ψ, 0) (chiralClifford hD x v (0, φ))
  have hsq : chiralClifford hD x v (chiralClifford hD x v (0, φ)) =
      (-(‖v‖ ^ 2 : ℝ)) • ((0 : Spos x), φ) := by
    have := DFunLike.congr_fun (chiralClifford_comp_self hD x v) (0, φ)
    simpa using this
  rw [hsq, map_smul, smul_eq_mul] at h1
  have hL : G x (chiralClifford hD x v (ψ, 0)) ((0 : Spos x), φ) =
      mNeg.inner x (sigmaPosCLM hD x v ψ) φ := by rw [chiralClifford_apply, map_zero]; rfl
  have hR : G x (ψ, (0 : Sneg x)) (chiralClifford hD x v (0, φ)) =
      mPos.inner x ψ (sigmaNegCLM hD x v φ) := by rw [chiralClifford_apply, map_zero]; rfl
  rw [hL, hR] at h1
  have h2 : ‖v‖ ^ 2 * (-mNeg.inner x (sigmaPosCLM hD x v ψ) φ) =
      ‖v‖ ^ 2 * mPos.inner x ψ (sigmaNegCLM hD x v φ) := by linarith
  exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hv2 h2)

end Existence
end SpinHermitian
end IndexTheory
