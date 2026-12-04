/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticOperator
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Pow

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Edge Cases, Complexification, and Locality for Elliptic Differential Operators

Handles the degenerate cases (`IsEmpty M`, zero manifold dimension, zero fibre rank, and order
`d = 0`) for smooth vector-bundle sections and elliptic differential operators, constructs the
complexification of arbitrary `ℝ`-linear maps together with algebraic Fredholm and index descent
lemmas atop `TauCeti.Complexification`, and establishes locality and vanishing-ideal commutator
identities for Grothendieck differential operators.

## Main declarations

- `PaperLib.subsingleton_sections_of_forall_subsingleton`,
  `PaperLib.subsingleton_sections_of_isEmpty`
- `PaperLib.discreteTopology_of_finrank_zero`, `PaperLib.finite_of_compact_finrank_zero`,
  `PaperLib.finiteDimensional_sections_of_finrank_zero`
- `PaperLib.subsingleton_sections_of_finrank_fiber_zero`,
  `PaperLib.subsingleton_codomain_sections_of_isElliptic_fiber_zero`
- `PaperLib.bijective_of_isElliptic_order_zero`, `PaperLib.index_eq_zero_of_isElliptic_order_zero`
- `PaperLib.complexificationProdEquiv`, `PaperLib.complexifyLinearMap`,
  `PaperLib.finiteDimensional_ker_of_complexify`,
  `PaperLib.finiteDimensional_coker_of_complexify`, `PaperLib.index_eq_index_complexify`,
  `PaperLib.ComplexSection`
- `PaperLib.diffOp_apply_eq_zero_of_eventuallyEq_zero`,
  `PaperLib.smulCommutator_pow_apply_of_eval_zero`,
  `PaperLib.bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow`
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace PaperLib

/-! ### Degenerate and order-zero cases for smooth bundle operators -/

section EdgeCases

/-- If every fibre `V x` is a subsingleton, then the space of smooth sections `Cₛ^∞⟮I; F, V⟯` is
a subsingleton. -/
theorem subsingleton_sections_of_forall_subsingleton
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (hV : ∀ x : M, Subsingleton (V x)) : Subsingleton Cₛ^∞⟮I; F, V⟯ :=
  ⟨fun _ _ ↦ ContMDiffSection.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- On an empty manifold, the space of smooth sections `Cₛ^∞⟮I; F, V⟯` is a subsingleton. -/
theorem subsingleton_sections_of_isEmpty
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsEmpty M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] :
    Subsingleton Cₛ^∞⟮I; F, V⟯ :=
  subsingleton_sections_of_forall_subsingleton fun x ↦ isEmptyElim x

/-- A manifold modeled on a `0`-dimensional real normed space has the discrete topology. -/
theorem discreteTopology_of_finrank_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (hdim : Module.finrank ℝ E = 0) : DiscreteTopology M := by
  have hsubE : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).1 hdim
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hEq : (extChartAt I x).source = {x} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [mem_singleton_iff.1 hy]; exact mem_extChartAt_source x⟩
    rw [mem_singleton_iff]
    have hinj := (extChartAt I x).injOn hy (mem_extChartAt_source x)
    exact hinj (Subsingleton.elim _ _)
  rw [← hEq]
  exact isOpen_extChartAt_source x

/-- A compact manifold modeled on a `0`-dimensional real normed space is finite. -/
theorem finite_of_compact_finrank_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    (hdim : Module.finrank ℝ E = 0) : Finite M := by
  have _ : DiscreteTopology M := discreteTopology_of_finrank_zero (I := I) hdim
  have _ : Finite (univ : Set M) := isCompact_univ.finite_of_discrete.to_subtype
  exact Finite.of_equiv (univ : Set M) (Equiv.Set.univ M)

/-- On a `0`-dimensional compact manifold, the space of smooth sections of a finite-rank real
vector bundle is finite-dimensional. -/
theorem finiteDimensional_sections_of_finrank_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (hdim : Module.finrank ℝ E = 0) :
    FiniteDimensional ℝ Cₛ^∞⟮I; F, V⟯ := by
  have _ : Finite M := finite_of_compact_finrank_zero (I := I) hdim
  have _ : Fintype M := Fintype.ofFinite M
  have _ : ∀ x : M, FiniteDimensional ℝ (V x) := fun x ↦
    ((trivializationAt F V x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt F V x)).symm.finiteDimensional
  let embV : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] (∀ x : M, V x) :=
    { toFun := fun s x ↦ s x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective embV (fun _ _ h ↦ ContMDiffSection.ext (congrFun h))

/-- When the model fibre `F` has rank `0`, smooth sections of `V` form a subsingleton. -/
theorem subsingleton_sections_of_finrank_fiber_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (hF : Module.finrank ℝ F = 0) :
    Subsingleton Cₛ^∞⟮I; F, V⟯ := by
  have _ : Subsingleton F := (Module.finrank_zero_iff (R := ℝ)).1 hF
  exact subsingleton_sections_of_forall_subsingleton fun x ↦
    ((trivializationAt F V x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt F V x)).toEquiv.subsingleton

section EllipticBundles

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- When the domain fibre has rank `0` on a positive-dimensional boundaryless manifold, ellipticity
forces every codomain fibre `W x` (and hence `Cₛ^∞⟮I; G, W⟯`) to be a subsingleton. -/
theorem subsingleton_codomain_sections_of_isElliptic_fiber_zero
    (hdim : 0 < Module.finrank ℝ E) (hF : Module.finrank ℝ F = 0) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    Subsingleton Cₛ^∞⟮I; G, W⟯ := by
  have _ : Subsingleton F := (Module.finrank_zero_iff (R := ℝ)).1 hF
  have hV : ∀ x : M, Subsingleton (V x) := fun x ↦
    ((trivializationAt F V x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt F V x)).toEquiv.subsingleton
  refine subsingleton_sections_of_forall_subsingleton fun x ↦ ?_
  have _ : FiniteDimensional ℝ (W x) :=
    ((trivializationAt G W x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt G W x)).symm.finiteDimensional
  have hrank : Module.finrank ℝ (V x) = Module.finrank ℝ (W x) :=
    hD.finrank_fiber_eq hdim BoundarylessManifold.isInteriorPoint
  have hVx0 : Module.finrank ℝ (V x) = 0 :=
    let _ := hV x; Module.finrank_zero_of_subsingleton
  exact (Module.finrank_zero_iff (R := ℝ)).1 (hrank.symm.trans hVx0)

/-- Every order-`0` elliptic differential operator on a positive-dimensional boundaryless manifold
is bijective (its fibrewise inverse is smooth). -/
theorem bijective_of_isElliptic_order_zero
    (hdim : 0 < Module.finrank ℝ E)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 0}
    (hD : IsEllipticDifferentialOperator D) :
    Function.Bijective D.1 := by
  -- Pick a nonzero covector on `E` (independent of `x`, since `TangentSpace I x = E`).
  let bE := Module.finBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  let ξ₀ : E →L[ℝ] ℝ := (bE.coord i₀).toContinuousLinearMap
  have hξ₀ : ξ₀ ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (bE i₀)
    simp [ξ₀] at h1
  -- Fibrewise bijections `Φ x : V x ≃ₗ[ℝ] W x` such that `D.1 s x = Φ x (s x)`.
  let Φ (x : M) : V x ≃ₗ[ℝ] W x :=
    LinearEquiv.ofBijective
      (bundlePrincipalSymbol I F V G W D x BoundarylessManifold.isInteriorPoint ξ₀)
      ((isEllipticDifferentialOperator_def D ▸ hD) x BoundarylessManifold.isInteriorPoint ξ₀ hξ₀)
  have hΦ_apply (s : Cₛ^∞⟮I; F, V⟯) (x : M) : Φ x (s x) = D.1 s x :=
    bundlePrincipalSymbol_zero I F V G W D x BoundarylessManifold.isInteriorPoint ξ₀ s
  refine ⟨fun s₁ s₂ h ↦ ContMDiffSection.ext fun x ↦ (Φ x).injective ?_, fun t ↦ ?_⟩
  · rw [hΦ_apply, hΦ_apply, h]
  -- Construct the inverse section `s x = (Φ x).symm (t x)` and verify smoothness locally.
  let sFun : ∀ x : M, V x := fun x ↦ (Φ x).symm (t x)
  have hs_smooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% sFun) := by
    intro x₀
    -- Build a smooth local frame of `V` near `x₀` using a cutoff bump function.
    let tV := trivializationAt F V x₀
    let tW := trivializationAt G W x₀
    let bF := Module.finBasis ℝ F
    have hU : tV.baseSet ∩ tW.baseSet ∈ 𝓝 x₀ :=
      Filter.inter_mem (tV.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))
        (tW.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G W x₀))
    obtain ⟨ρ, hρ_supp⟩ :
        ∃ ρ : SmoothBumpFunction I x₀, _root_.tsupport ρ ⊆ tV.baseSet ∩ tW.baseSet := by
      obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hU
      exact ⟨ρ, hρ⟩
    let frame (k : Fin (Module.finrank ℝ F)) : Cₛ^∞⟮I; F, V⟯ :=
      { toFun := (ρ : M → ℝ) • fun x ↦ tV.symm x (bF k)
        contMDiff_toFun := by
          let loc : ∀ x : M, V x := fun x ↦ tV.symm x (bF k)
          have hloc : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% loc) tV.baseSet := by
            intro x hx
            rw [contMDiffWithinAt_section_iff]
            have hEq : (fun y ↦ (trivializationAt F V x ⟨y, loc y⟩).2) =ᶠ[𝓝 x]
                fun y ↦ tV.coordChangeL ℝ (trivializationAt F V x) y (bF k) := by
              filter_upwards [tV.open_baseSet.mem_nhds hx,
                (trivializationAt F V x).open_baseSet.mem_nhds
                  (mem_baseSet_trivializationAt F V x)] with y hyV hyx
              simp [loc, Trivialization.coordChangeL_apply tV _ ⟨hyV, hyx⟩]
            have hcc : ContMDiffAt I 𝓘(ℝ, F) ∞
                (fun y ↦ tV.coordChangeL ℝ (trivializationAt F V x) y (bF k)) x :=
              (contMDiffOn_coordChangeL (IB := I) (n := ∞) tV (trivializationAt F V x)
                x ⟨hx, mem_baseSet_trivializationAt F V x⟩).contMDiffAt
                ((tV.open_baseSet.inter (trivializationAt F V x).open_baseSet).mem_nhds
                  ⟨hx, mem_baseSet_trivializationAt F V x⟩) |>.clm_apply contMDiffAt_const
            exact (hcc.congr_of_eventuallyEq hEq).contMDiffWithinAt
          exact (ρ.contMDiff.contMDiffOn).smul_section_of_tsupport
            tV.open_baseSet (hρ_supp.trans inter_subset_left) hloc }
    -- Local matrix `A : M → (F →L[ℝ] G)` of `Φ` on a neighborhood of `x₀`.
    let A (x : M) : F →L[ℝ] G :=
      ∑ k : Fin (Module.finrank ℝ F),
        (bF.coord k).toContinuousLinearMap.smulRight (tW ⟨x, D.1 (frame k) x⟩).2
    have hA_smooth : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ A x₀ := by
      refine ContMDiffAt.sum fun k _ ↦ ?_
      have hDk : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun x ↦ (tW ⟨x, D.1 (frame k) x⟩).2) x₀ := by
        simpa [tW] using (contMDiffAt_section_iff x₀).1 ((D.1 (frame k)).contMDiff x₀)
      exact (ContinuousLinearMap.smulRightL ℝ F G
        (bF.coord k).toContinuousLinearMap).contDiff.contMDiff.contMDiffAt.comp x₀ hDk
    have hA_eq : ∀ᶠ x in 𝓝 x₀, ∀ v : F,
        A x v = (tW ⟨x, Φ x (tV.symm x v)⟩).2 := by
      filter_upwards [ρ.eventuallyEq_one, tV.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V x₀),
        tW.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G W x₀)] with x hρx hxV hxW v
      have hfk (k : Fin (Module.finrank ℝ F)) : frame k x = tV.symm x (bF k) := by
        change ρ x • tV.symm x (bF k) = tV.symm x (bF k)
        rw [show ρ x = 1 from hρx, one_smul]
      let eV := tV.linearEquivAt ℝ x hxV
      let eW := tW.linearEquivAt ℝ x hxW
      have hsymm (w : F) : tV.symm x w = eV.symm w := rfl
      have hsum : ∑ k : Fin (Module.finrank ℝ F), (bF.repr v k) • bF k = v := bF.sum_repr v
      simp only [A, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
        Basis.coord_apply]
      calc ∑ k, (bF.repr v k) • (tW ⟨x, D.1 (frame k) x⟩).2
          = ∑ k, (bF.repr v k) • eW (Φ x (eV.symm (bF k))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← hΦ_apply, hfk k, hsymm]
              rfl
        _ = eW (Φ x (eV.symm (∑ k, (bF.repr v k) • bF k))) := by
              simp only [map_sum, map_smul]
        _ = (tW ⟨x, Φ x (tV.symm x v)⟩).2 := by rw [hsum, ← hsymm]; rfl
    have hA0_inv : (A x₀).IsInvertible := by
      rw [ContinuousLinearMap.isInvertible_iff_bijective]
      let eFG : F ≃ₗ[ℝ] G :=
        ((tV.linearEquivAt ℝ x₀ (mem_baseSet_trivializationAt F V x₀)).symm.trans (Φ x₀)).trans
          (tW.linearEquivAt ℝ x₀ (mem_baseSet_trivializationAt G W x₀))
      have hEq0 : ⇑(A x₀) = ⇑eFG := funext fun v ↦ hA_eq.self_of_nhds v
      rw [hEq0]
      exact eFG.bijective
    have hAinv_smooth : ContMDiffAt I 𝓘(ℝ, G →L[ℝ] F) ∞ (fun x ↦ (A x).inverse) x₀ :=
      (contDiffAt_id.clm_inverse hA0_inv).contMDiffAt.comp x₀ hA_smooth
    have ht_smooth : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun x ↦ (tW ⟨x, t x⟩).2) x₀ := by
      simpa [tW] using (contMDiffAt_section_iff x₀).1 (t.contMDiff x₀)
    obtain ⟨eA0, heA0⟩ := hA0_inv
    have hA_ev_inv : ∀ᶠ x in 𝓝 x₀, (A x).IsInvertible := by
      by_cases hsub : Subsingleton G
      · have _ : Subsingleton F := eA0.toEquiv.subsingleton
        exact Eventually.of_forall fun x ↦
          ContinuousLinearMap.isInvertible_iff_bijective.2
            ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
      · have hpos : 0 < ‖(eA0.symm : G →L[ℝ] F)‖₊⁻¹ := by
          have hne : (eA0.symm : G →L[ℝ] F) ≠ 0 := fun h0 ↦ by
            obtain ⟨g₁, g₂, hne⟩ := nontrivial_iff.1 (not_subsingleton_iff_nontrivial.1 hsub)
            exact hne (eA0.symm.injective (by
              have h1 := DFunLike.congr_fun h0 g₁
              have h2 := DFunLike.congr_fun h0 g₂
              exact h1.trans h2.symm))
          exact inv_pos.2 (nnNorm_pos.2 hne)
        filter_upwards [(Metric.tendsto_nhds.1 hA_smooth.continuousAt)
          (‖(eA0.symm : G →L[ℝ] F)‖₊⁻¹ : ℝ) (NNReal.coe_pos.2 hpos)] with x hx
        rw [dist_eq_norm, ← heA0] at hx
        exact ContinuousLinearMap.isInvertible_of_norm_sub_lt eA0 (NNReal.coe_lt_coe.1 hx)
    rw [contMDiffAt_section_iff]
    refine (hAinv_smooth.clm_apply ht_smooth).congr_of_eventuallyEq ?_
    filter_upwards [hA_eq, tV.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀),
      tW.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G W x₀), hA_ev_inv]
      with x hAx hxV hxW hAxinv
    have h1 : A x (tV ⟨x, sFun x⟩).2 = (tW ⟨x, t x⟩).2 := by
      rw [hAx, tV.symm_apply_apply_mk hxV]
      simp [sFun]
    have h2 := congrArg (fun g ↦ (A x).inverse g) h1
    have hinv : (A x).inverse (A x (tV ⟨x, sFun x⟩).2) = (tV ⟨x, sFun x⟩).2 := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun hAxinv.inverse_comp_self (tV ⟨x, sFun x⟩).2
    rw [hinv] at h2
    exact h2
  exact ⟨⟨sFun, hs_smooth⟩, ContMDiffSection.ext fun x ↦ by rw [← hΦ_apply]; simp [sFun]⟩

/-- Every order-`0` elliptic differential operator on a positive-dimensional boundaryless manifold
has analytical index `0`. -/
theorem index_eq_zero_of_isElliptic_order_zero
    (hdim : 0 < Module.finrank ℝ E)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ 0}
    (hD : IsEllipticDifferentialOperator D) :
    LinearMap.index D.1 = 0 :=
  LinearMap.index_of_bijective (bijective_of_isElliptic_order_zero hdim hD)

end EllipticBundles

end EdgeCases

/-! ### Complexification of real linear maps and index descent -/

section Complexification

/-- The canonical `ℝ`-linear equivalence `TauCeti.Complexification X ≃ₗ[ℝ] X × X` for any real
vector space `X`. -/
def complexificationProdEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] :
    TauCeti.Complexification X ≃ₗ[ℝ] X × X where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by simp [TauCeti.Complexification.real_smul_re,
    TauCeti.Complexification.real_smul_im]

@[simp]
theorem complexificationProdEquiv_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (z : TauCeti.Complexification X) :
    complexificationProdEquiv X z = (z.re, z.im) := by rfl

@[simp]
theorem complexificationProdEquiv_symm_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : X × X) :
    (complexificationProdEquiv X).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Complexification of an `ℝ`-linear map `L : X →ₗ[ℝ] Y` between real vector spaces as a
`ℂ`-linear map `TauCeti.Complexification X →ₗ[ℂ] TauCeti.Complexification Y`. -/
def complexifyLinearMap {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y) :
    TauCeti.Complexification X →ₗ[ℂ] TauCeti.Complexification Y where
  toFun z := ⟨L z.re, L z.im⟩
  map_add' z w := TauCeti.Complexification.ext (map_add L _ _) (map_add L _ _)
  map_smul' c z := TauCeti.Complexification.ext (by simp) (by simp)

@[simp]
theorem complexifyLinearMap_re {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y) (z : TauCeti.Complexification X) :
    (complexifyLinearMap L z).re = L z.re := by rfl

@[simp]
theorem complexifyLinearMap_im {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y) (z : TauCeti.Complexification X) :
    (complexifyLinearMap L z).im = L z.im := by rfl

@[simp]
theorem complexifyLinearMap_id {X : Type*} [AddCommGroup X] [Module ℝ X] :
    complexifyLinearMap (LinearMap.id : X →ₗ[ℝ] X) = LinearMap.id := by
  ext z <;> rfl

@[simp]
theorem complexifyLinearMap_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (L₂ : Y →ₗ[ℝ] Z) (L₁ : X →ₗ[ℝ] Y) :
    complexifyLinearMap (L₂.comp L₁) =
      (complexifyLinearMap L₂).comp (complexifyLinearMap L₁) := by
  ext z <;> rfl

/-- Complexification of `ℝ`-linear maps is additive. -/
theorem complexifyLinearMap_add {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L₁ L₂ : X →ₗ[ℝ] Y) :
    complexifyLinearMap (L₁ + L₂) = complexifyLinearMap L₁ + complexifyLinearMap L₂ := by
  ext z <;> simp

/-- Complexification of `ℝ`-linear maps commutes with real scalar multiplication. -/
theorem complexifyLinearMap_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (c : ℝ) (L : X →ₗ[ℝ] Y) :
    complexifyLinearMap (c • L) = (c : ℂ) • complexifyLinearMap L := by
  refine LinearMap.ext fun z ↦ TauCeti.Complexification.ext ?_ ?_ <;> simp

/-- Finite-dimensionality of `ker L` descends from finite-dimensionality of
`ker (complexifyLinearMap L)`. -/
theorem finiteDimensional_ker_of_complexify {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (hker : FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap L))) :
    FiniteDimensional ℝ (LinearMap.ker L) := by
  let _ := hker
  have _ : FiniteDimensional ℝ (LinearMap.ker (complexifyLinearMap L)) :=
    FiniteDimensional.trans ℝ ℂ (LinearMap.ker (complexifyLinearMap L))
  let embKer : LinearMap.ker L →ₗ[ℝ] LinearMap.ker (complexifyLinearMap L) :=
    { toFun := fun x ↦
        ⟨⟨x.1, 0⟩, LinearMap.mem_ker.2 (TauCeti.Complexification.ext (by simp) (by simp))⟩
      map_add' := fun _ _ ↦ Subtype.ext (TauCeti.Complexification.ext rfl (by simp))
      map_smul' := fun _ _ ↦ Subtype.ext (TauCeti.Complexification.ext (by simp) (by simp)) }
  exact FiniteDimensional.of_injective embKer fun x₁ x₂ h ↦
    Subtype.ext (congrArg (fun u ↦ u.1.re) h)

/-- Finite-dimensionality of `Y ⧸ range L` descends from finite-dimensionality of
`TauCeti.Complexification Y ⧸ range (complexifyLinearMap L)`. -/
theorem finiteDimensional_coker_of_complexify {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (hcoker : FiniteDimensional ℂ
      (TauCeti.Complexification Y ⧸ LinearMap.range (complexifyLinearMap L))) :
    FiniteDimensional ℝ (Y ⧸ LinearMap.range L) := by
  let _ := hcoker
  have _ : FiniteDimensional ℝ
      (TauCeti.Complexification Y ⧸ LinearMap.range (complexifyLinearMap L)) :=
    FiniteDimensional.trans ℝ ℂ
      (TauCeti.Complexification Y ⧸ LinearMap.range (complexifyLinearMap L))
  let reMap : TauCeti.Complexification Y →ₗ[ℝ] Y :=
    { toFun := fun z ↦ z.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp }
  let projCoker :
      (TauCeti.Complexification Y ⧸ LinearMap.range (complexifyLinearMap L)) →ₗ[ℝ]
        (Y ⧸ LinearMap.range L) :=
    Submodule.liftQ ((LinearMap.range (complexifyLinearMap L)).restrictScalars ℝ)
      ((Submodule.mkQ (LinearMap.range L)).comp reMap)
      (by
        rintro _ ⟨x, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.re, rfl⟩)
  have hprojSurj : Function.Surjective projCoker := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk ⟨y, 0⟩, rfl⟩
  exact Module.Finite.of_surjective projCoker hprojSurj

/-- Analytical index descent: for any `ℝ`-linear map `L : X →ₗ[ℝ] Y` whose complexification has
finite-dimensional kernel and cokernel,
`LinearMap.index L = LinearMap.index (complexifyLinearMap L)`. -/
theorem index_eq_index_complexify {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (hker : FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap L)))
    (hcoker : FiniteDimensional ℂ
      (TauCeti.Complexification Y ⧸ LinearMap.range (complexifyLinearMap L))) :
    LinearMap.index L = LinearMap.index (complexifyLinearMap L) := by
  let _ := hker
  let _ := hcoker
  have _ : FiniteDimensional ℝ (LinearMap.ker L) :=
    finiteDimensional_ker_of_complexify L hker
  have _ : FiniteDimensional ℝ (Y ⧸ LinearMap.range L) :=
    finiteDimensional_coker_of_complexify L hcoker
  let eX := complexificationProdEquiv X
  let eY := complexificationProdEquiv Y
  have hprod : (eY : _ →ₗ[ℝ] _).comp ((complexifyLinearMap L).restrictScalars ℝ) =
      (L.prodMap L).comp (eX : _ →ₗ[ℝ] _) := by
    ext x <;> simp [eX, eY]
  have hidx_eq : ((complexifyLinearMap L).restrictScalars ℝ).index = (L.prodMap L).index := by
    rw [← LinearMap.index_equiv_comp ((complexifyLinearMap L).restrictScalars ℝ) eY,
      hprod, LinearMap.index_comp_equiv (L.prodMap L) eX]
  have h2 : (2 : ℤ) * (complexifyLinearMap L).index = (2 : ℤ) * L.index := by
    calc (2 : ℤ) * (complexifyLinearMap L).index
        = ((Module.finrank ℝ ℂ : ℕ) : ℤ) * (complexifyLinearMap L).index := by
          rw [Complex.finrank_real_complex, Nat.cast_ofNat]
      _ = ((complexifyLinearMap L).restrictScalars ℝ).index :=
          (LinearMap.index_restrictScalars ℝ (complexifyLinearMap L)).symm
      _ = (L.prodMap L).index := hidx_eq
      _ = L.index + L.index := LinearMap.index_prodMap L L
      _ = (2 : ℤ) * L.index := by ring
  omega

/-- The complexification `Γ(V) ⊗_ℝ ℂ ≅ TauCeti.Complexification Cₛ^∞⟮I; F, V⟯` of the space of
smooth sections of a real vector bundle `V`. -/
abbrev ComplexSection {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] : Type _ :=
  TauCeti.Complexification Cₛ^∞⟮I; F, V⟯

end Complexification

/-! ### Locality and vanishing-ideal commutator identities -/

section Locality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- **Locality of Grothendieck differential operators**: if a smooth section `s` vanishes in a
neighborhood of `x`, then `(D s) x = 0`. -/
theorem diffOp_apply_eq_zero_of_eventuallyEq_zero {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {x : M} {s : Cₛ^∞⟮I; F, V⟯} (hs : ∀ᶠ y in 𝓝 x, s y = 0) :
    D.1 s x = 0 := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hs).mem_iff.1 hs
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hχ : ⇑χ = ρ := ContMDiffMap.coeFn_mk _ _
  let g : C^∞⟮I, M; ℝ⟯ := 1 - χ
  have hg : g ∈ smoothVanishingIdeal I x := by
    rw [mem_smoothVanishingIdeal_iff]
    simp [g, hχ]
  have hgs : g • s = s := by
    ext y
    by_cases hy : ρ y = 0
    · simp [g, hχ, hy]
    · simp [g, hχ, show s y = 0 from hρ hy]
  have hpow : g ^ (d + 1) • s = s := by
    induction d + 1 with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hgs]
  have hmem : s ∈ smoothVanishingIdeal I x ^ (d + 1) •
      (⊤ : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) := by
    rw [← hpow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hg (d + 1)) Submodule.mem_top
  exact apply_eq_zero_of_mem_smoothVanishingIdeal_smul_top
    (apply_mem_smul_top_of_mem_pow_smul_top D.2 (smoothVanishingIdeal I x) hmem)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- At a point `x` where `g x = 0`, the `k`-fold commutator with `g` applied to `L` evaluates on
`s` at `x` to `L (g ^ k • s) x`. -/
theorem smulCommutator_pow_apply_of_eval_zero
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) {x : M} {g : C^∞⟮I, M; ℝ⟯} (hg : g x = 0)
    (k : ℕ) (s : Cₛ^∞⟮I; F, V⟯) :
    (((smulCommutator (R := ℝ) (M := Cₛ^∞⟮I; F, V⟯) (N := Cₛ^∞⟮I; G, W⟯) g) ^ k) L) s x =
      L (g ^ k • s) x := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, smulCommutator_apply_apply]
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, hg,
      zero_smul, sub_zero]
    rw [ih (g • s), ← mul_smul, ← pow_succ]

/-- Evaluating `bundlePrincipalSymbol` on `dg_x` for a function `g` vanishing at `x` equals
`(d!)⁻¹ • D (g ^ d • s) x`. -/
theorem bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
    [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I] {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    {x : M} (hx : I.IsInteriorPoint x) {g : C^∞⟮I, M; ℝ⟯} (hg : g x = 0) (s : Cₛ^∞⟮I; F, V⟯) :
    bundlePrincipalSymbol I F V G W D x hx (mvfderiv I g x) (s x) =
      ((d.factorial : ℝ)⁻¹) • D.1 (g ^ d • s) x := by
  let g₀ : smoothVanishingIdeal I x := ⟨g, mem_smoothVanishingIdeal_iff.2 hg⟩
  rw [bundlePrincipalSymbol_def, LinearMap.smul_apply,
    show (fun _ : Fin d ↦ mvfderiv I g x) =
      fun _ : Fin d ↦ mvfderiv I ((g₀ : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) x from rfl,
    bundleCommutatorSymbol_mvfderiv I F V G W D x hx (fun _ ↦ g₀) s,
    commutatorSymbol_apply_apply]
  have hprod :
      (List.ofFn fun _ : Fin d ↦
        smulCommutator (R := ℝ) (M := Cₛ^∞⟮I; F, V⟯) (N := Cₛ^∞⟮I; G, W⟯)
          (g₀ : C^∞⟮I, M; ℝ⟯)).prod =
        (smulCommutator (R := ℝ) (M := Cₛ^∞⟮I; F, V⟯) (N := Cₛ^∞⟮I; G, W⟯) g) ^ d := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hprod, smulCommutator_pow_apply_of_eval_zero D.1 hg d s]

end Locality

end PaperLib
