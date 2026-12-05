/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Conforming Discrete Subcomplexes, Discrete Hodge Decomposition, and Cochain Projections

Foundational discrete Hilbert complex theory for conforming closed subcomplexes `V₀ ≤ D(d₀)`,
`V₁ ≤ D(d₁)`, `V₂ ≤ W₂` of a real Hilbert complex `W₀ →ₗ.[ℝ] W₁ →ₗ.[ℝ] W₂`: orthogonal
projections and best approximation on closed subspaces, bounded discrete differentials and
codifferentials, discrete Hodge decomposition, bounded cochain projections, Céa quasi-optimality,
dense-domain extension, and discrete Poincaré inequalities and lifts.

All theorems compile `sorry`-free under standard Lean axioms.

## Main declarations
* `PaperLib.FiniteElement.HilbertComplex.projSubspaceL`, `bestApproxError`,
  `bestApproxError_eq_norm_sub_projSubspaceL`.
* `PaperLib.FiniteElement.HilbertComplex.IsDiscreteSubcomplexStep`, `IsDiscreteSubcomplex`,
  `discreteDiffL`, `discreteDiff`, `discreteCodiffL`, `discreteGraphL2Equiv`,
  `isCochainPair_discreteDiff`.
* `PaperLib.FiniteElement.HilbertComplex.discreteCocycleSubmodule`, `discreteExactSubmodule`,
  `discreteCoexactSubmodule`, `discreteHarmonicSubmodule`, `projDiscreteCocycleL`,
  `projDiscreteExactL`, `projDiscreteCoexactL`, `projDiscreteHarmonicL`,
  `discrete_hodge_decomposition`.
* `PaperLib.FiniteElement.HilbertComplex.IsBoundedCochainProjStep`, `IsBoundedCochainProj`,
  `cea_quasi_optimality`, `one_le_opNorm_of_fix_nontrivial`, `extendCochainProjL`,
  `extendCochainProjL_spec`.
* `PaperLib.FiniteElement.HilbertComplex.discrete_poincare_norm_le`,
  `discreteDiff_hasPoincareBound`, `isClosed_discreteExactSubmodule`, `discretePoincareLiftL`.
-/

public section
noncomputable section
open scoped InnerProductSpace LinearPMap

namespace PaperLib.FiniteElement.HilbertComplex

/-! ### 1. Orthogonal Projections and Best Approximation on Closed Subspaces -/
section SubspaceProjection
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The orthogonal projection `W →L[ℝ] W` onto a closed submodule `V` of a Hilbert space. -/
@[expose] def projSubspaceL [CompleteSpace W] (V : Submodule ℝ W) (hV : IsClosed (V : Set W)) :
    W →L[ℝ] W :=
  have : CompleteSpace V := hV.completeSpace_coe; V.starProjection

/-- Every value of `projSubspaceL V hV` lies in `V`. -/
theorem projSubspaceL_mem [CompleteSpace W] (V : Submodule ℝ W) (hV : IsClosed (V : Set W))
    (u : W) : projSubspaceL V hV u ∈ V :=
  have : CompleteSpace V := hV.completeSpace_coe; V.starProjection_apply_mem u

/-- `projSubspaceL V hV` fixes every element of `V`. -/
@[simp] theorem projSubspaceL_of_mem [CompleteSpace W] (V : Submodule ℝ W)
    (hV : IsClosed (V : Set W)) {v : W} (hv : v ∈ V) : projSubspaceL V hV v = v :=
  have : CompleteSpace V := hV.completeSpace_coe; Submodule.starProjection_eq_self_iff.mpr hv

/-- The residual `u - projSubspaceL V hV u` is orthogonal to `V`. -/
theorem sub_projSubspaceL_mem_orthogonal [CompleteSpace W] (V : Submodule ℝ W)
    (hV : IsClosed (V : Set W)) (u : W) : u - projSubspaceL V hV u ∈ Vᗮ :=
  have : CompleteSpace V := hV.completeSpace_coe; V.sub_starProjection_mem_orthogonal u

/-- If `u` is orthogonal to `V`, then `projSubspaceL V hV u = 0`. -/
theorem projSubspaceL_eq_zero_of_mem_orthogonal [CompleteSpace W] {V : Submodule ℝ W}
    (hV : IsClosed (V : Set W)) {u : W} (hu : u ∈ Vᗮ) : projSubspaceL V hV u = 0 := by
  have : CompleteSpace V := hV.completeSpace_coe
  exact Submodule.eq_starProjection_of_mem_orthogonal V.zero_mem (by rwa [sub_zero])

/-- Orthogonal projection `projSubspaceL V hV` is nonexpansive: `‖P_V u‖ ≤ ‖u‖`. -/
theorem norm_projSubspaceL_le [CompleteSpace W] (V : Submodule ℝ W) (hV : IsClosed (V : Set W))
    (u : W) : ‖projSubspaceL V hV u‖ ≤ ‖u‖ :=
  have : CompleteSpace V := hV.completeSpace_coe; V.norm_starProjection_apply_le u

/-- Best-approximation property of `projSubspaceL V hV` in `W`. -/
theorem norm_sub_projSubspaceL_le [CompleteSpace W] (V : Submodule ℝ W)
    (hV : IsClosed (V : Set W)) (u : W) {v : W} (hv : v ∈ V) :
    ‖u - projSubspaceL V hV u‖ ≤ ‖u - v‖ := by
  have horth : ⟪u - projSubspaceL V hV u, projSubspaceL V hV u - v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (V.sub_mem (projSubspaceL_mem V hV u) hv)
      (sub_projSubspaceL_mem_orthogonal V hV u)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show u - v = (u - projSubspaceL V hV u) + (projSubspaceL V hV u - v) by abel,
    norm_add_sq_real, horth]
  linarith [sq_nonneg ‖projSubspaceL V hV u - v‖]

/-- The best-approximation error `inf_{v ∈ V} ‖u - v‖` of `u` from a submodule `V`. -/
@[expose] def bestApproxError (V : Submodule ℝ W) (u : W) : ℝ := Metric.infDist u (V : Set W)

/-- Definitional unfolding of `bestApproxError`. -/
theorem bestApproxError_def (V : Submodule ℝ W) (u : W) :
    bestApproxError V u = Metric.infDist u (V : Set W) := rfl

/-- `bestApproxError V u` is nonnegative. -/
theorem bestApproxError_nonneg (V : Submodule ℝ W) (u : W) : 0 ≤ bestApproxError V u :=
  Metric.infDist_nonneg

/-- `bestApproxError V u` is bounded above by `‖u - v‖` for any `v ∈ V`. -/
theorem bestApproxError_le (V : Submodule ℝ W) (u : W) {v : W} (hv : v ∈ V) :
    bestApproxError V u ≤ ‖u - v‖ := by
  rw [bestApproxError_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hv

/-- Characterization of `bestApproxError V u` as an infimum over `V`. -/
theorem bestApproxError_eq_sInf (V : Submodule ℝ W) (u : W) :
    bestApproxError V u = sInf ((fun v : V ↦ ‖u - (v : W)‖) '' Set.univ) := by
  have hne : ((fun v : V ↦ ‖u - (v : W)‖) '' Set.univ).Nonempty := ⟨‖u - 0‖, ⟨0, trivial, rfl⟩⟩
  have hbdd : BddBelow ((fun v : V ↦ ‖u - (v : W)‖) '' Set.univ) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm (le_csInf hne fun _ ⟨v, _, hv⟩ ↦ hv ▸ bestApproxError_le V u v.2) ?_
  rw [bestApproxError_def, Metric.infDist_eq_iInf]
  exact le_ciInf fun v ↦ (dist_eq_norm u v.1).symm ▸ csInf_le hbdd ⟨v, trivial, rfl⟩

/-- On a Hilbert space, `bestApproxError V u` is attained by `projSubspaceL V hV u`. -/
theorem bestApproxError_eq_norm_sub_projSubspaceL [CompleteSpace W] (V : Submodule ℝ W)
    (hV : IsClosed (V : Set W)) (u : W) : bestApproxError V u = ‖u - projSubspaceL V hV u‖ := by
  refine le_antisymm (bestApproxError_le V u (projSubspaceL_mem V hV u)) ?_
  rw [bestApproxError_eq_sInf]
  exact le_csInf ⟨‖u - 0‖, ⟨0, trivial, rfl⟩⟩ fun _ ⟨v, _, hv⟩ ↦
    hv ▸ norm_sub_projSubspaceL_le V hV u v.2
end SubspaceProjection

/-! ### 2. Conforming Discrete Subcomplexes, Discrete Differential & Codifferential -/
section DiscreteSubcomplexDef
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- A conforming discrete subcomplex step `(V₀, V₁)` for `d : W₀ →ₗ.[ℝ] W₁`: both subspaces
are closed, `V₀ ≤ D(d)`, and `d(V₀) ⊆ V₁`. -/
structure IsDiscreteSubcomplexStep (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (V₁ : Submodule ℝ W₁) : Prop where
  /-- `V₀` is closed in `W₀`. -/
  isClosed_dom : IsClosed (V₀ : Set W₀)
  /-- `V₁` is closed in `W₁`. -/
  isClosed_cod : IsClosed (V₁ : Set W₁)
  /-- `V₀` is contained in the domain of `d`. -/
  le_domain : V₀ ≤ d.domain
  /-- `d` maps `V₀` into `V₁`. -/
  apply_mem : ∀ {x : W₀}, x ∈ V₀ → ∀ hdom : x ∈ d.domain, d ⟨x, hdom⟩ ∈ V₁

@[grind =] theorem isDiscreteSubcomplexStep_iff {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} :
    IsDiscreteSubcomplexStep d V₀ V₁ ↔ IsClosed (V₀ : Set W₀) ∧ IsClosed (V₁ : Set W₁) ∧
      V₀ ≤ d.domain ∧ ∀ {x : W₀}, x ∈ V₀ → ∀ hdom : x ∈ d.domain, d ⟨x, hdom⟩ ∈ V₁ :=
  ⟨fun h ↦ ⟨h.isClosed_dom, h.isClosed_cod, h.le_domain, h.apply_mem⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Finite-dimensional conforming subspaces automatically form a closed discrete subcomplex step. -/
theorem IsDiscreteSubcomplexStep.of_finiteDimensional {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} [FiniteDimensional ℝ V₀] [FiniteDimensional ℝ V₁]
    (hdom : V₀ ≤ d.domain)
    (happ : ∀ {x : W₀}, x ∈ V₀ → ∀ hd : x ∈ d.domain, d ⟨x, hd⟩ ∈ V₁) :
    IsDiscreteSubcomplexStep d V₀ V₁ :=
  ⟨V₀.isClosed_of_finiteDimensional, V₁.isClosed_of_finiteDimensional, hdom, happ⟩

/-- A conforming discrete subcomplex `(V₀, V₁, V₂)` for a cochain pair `(d₀, d₁)`. -/
structure IsDiscreteSubcomplex (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (V₀ : Submodule ℝ W₀)
    (V₁ : Submodule ℝ W₁) (V₂ : Submodule ℝ W₂) : Prop where
  /-- First discrete subcomplex step `(V₀, V₁)` for `d₀`. -/
  fst : IsDiscreteSubcomplexStep d₀ V₀ V₁
  /-- Second discrete subcomplex step `(V₁, V₂)` for `d₁`. -/
  snd : IsDiscreteSubcomplexStep d₁ V₁ V₂

@[simp, grind =] theorem isDiscreteSubcomplex_iff {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂} :
    IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂ ↔
      IsDiscreteSubcomplexStep d₀ V₀ V₁ ∧ IsDiscreteSubcomplexStep d₁ V₁ V₂ :=
  ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
end DiscreteSubcomplexDef

section DiscreteDiff
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}

/-- Bounded discrete differential `d_h : V₀ →L[ℝ] V₁` constructed via the closed graph theorem. -/
@[expose] def discreteDiffL (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    V₀ →L[ℝ] V₁ :=
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  let g : V₀ →ₗ[ℝ] V₁ :=
    { toFun := fun x ↦ ⟨d ⟨x.1, hstep.le_domain x.2⟩, hstep.apply_mem x.2 _⟩
      map_add' := fun x y ↦ Subtype.ext (d.map_add ⟨x.1, hstep.le_domain x.2⟩
        ⟨y.1, hstep.le_domain y.2⟩)
      map_smul' := fun c x ↦ Subtype.ext (d.map_smul c ⟨x.1, hstep.le_domain x.2⟩) }
  ContinuousLinearMap.ofIsClosedGraph (g := g) <| by
    have hpre : (g.graph : Set (V₀ × V₁)) =
        (fun p : V₀ × V₁ ↦ ((p.1 : W₀), (p.2 : W₁))) ⁻¹' (d.graph : Set (W₀ × W₁)) := by
      ext ⟨x, y⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage,
        LinearPMap.mem_graph_iff]
      refine ⟨fun h ↦ ⟨⟨x.1, hstep.le_domain x.2⟩, rfl, (congrArg Subtype.val h).symm⟩, ?_⟩
      rintro ⟨z, hz1, hz2⟩
      exact Subtype.ext <| hz2.symm.trans (congrArg (fun w ↦ d w) (Subtype.ext hz1))
    rw [hpre]; exact hcl.preimage (continuous_subtype_val.prodMap continuous_subtype_val)

/-- Pointwise evaluation of `discreteDiffL hcl hstep` agrees with `d`. -/
@[simp] theorem discreteDiffL_coe_apply (hcl : d.IsClosed)
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) (x : V₀) :
    (discreteDiffL hcl hstep x : W₁) = d ⟨x.1, hstep.le_domain x.2⟩ := rfl

/-- Discrete differential as an everywhere-defined closed partial linear map `V₀ →ₗ.[ℝ] V₁`. -/
@[expose] def discreteDiff (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    V₀ →ₗ.[ℝ] V₁ :=
  toClosedLinearPMap (discreteDiffL hcl hstep)

/-- Definitional unfolding of `discreteDiff`. -/
theorem discreteDiff_def (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    discreteDiff hcl hstep = toClosedLinearPMap (discreteDiffL hcl hstep) := rfl

/-- `discreteDiff hcl hstep` is a closed partial linear operator. -/
theorem isClosed_discreteDiff (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    (discreteDiff hcl hstep).IsClosed := isClosed_toClosedLinearPMap _

/-- `discreteDiff hcl hstep` has dense domain `⊤` in `V₀`. -/
theorem dense_discreteDiff_domain (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    Dense ((discreteDiff hcl hstep).domain : Set V₀) :=
  dense_toClosedLinearPMap_domain _

/-- Bounded discrete codifferential `(discreteDiffL hcl hstep)* : V₁ →L[ℝ] V₀`. -/
@[expose] def discreteCodiffL (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    V₁ →L[ℝ] V₀ :=
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  ContinuousLinearMap.adjoint (discreteDiffL hcl hstep)

/-- Adjoint characterization `⟪d_h* y, u⟫ = ⟪y, d u⟫` of `discreteCodiffL`. -/
theorem inner_discreteCodiffL (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (y : V₁) (u : V₀) :
    ⟪(discreteCodiffL hcl hstep y : W₀), (u : W₀)⟫_ℝ =
      ⟪(y : W₁), d ⟨u.1, hstep.le_domain u.2⟩⟫_ℝ := by
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  change ⟪ContinuousLinearMap.adjoint (discreteDiffL hcl hstep) y, u⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Isometric equivalence between `graphL2 d ∩ graphFstL⁻¹(V₀)` and `graphL2 (discreteDiff _ _)`. -/
@[expose] def discreteGraphL2Equiv (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    (V₀.comap (graphFstL d).toLinearMap) ≃ₗᵢ[ℝ] graphL2 (discreteDiff hcl hstep) :=
  have hdom : ∀ x : V₀, x ∈ (discreteDiff hcl hstep).domain := fun _ ↦ trivial
  have ext_fn : ∀ u : V₀.comap (graphFstL d).toLinearMap,
      (discreteDiff hcl hstep ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩ : W₁) = graphApplyL d u.1 :=
    fun u ↦ by
      have h1 : (discreteDiff hcl hstep ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩ : W₁) =
          d ⟨graphFstL d u.1, hstep.le_domain u.2⟩ := rfl
      rw [h1, graphApplyL_eq_apply]
  { toFun := fun u ↦ mkGraphL2 (discreteDiff hcl hstep) ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩
    map_add' := fun u v ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
      (Subtype.ext (map_add (graphFstL d) u.1 v.1))
      (Subtype.ext (by
        change ((discreteDiff hcl hstep ⟨⟨graphFstL d (u + v).1, (u + v).2⟩, hdom _⟩) : W₁) =
          ((discreteDiff hcl hstep ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩) : W₁) +
            ((discreteDiff hcl hstep ⟨⟨graphFstL d v.1, v.2⟩, hdom _⟩) : W₁)
        rw [ext_fn (u + v), ext_fn u, ext_fn v]; exact map_add (graphApplyL d) u.1 v.1))
    map_smul' := fun c u ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext
      (Subtype.ext (map_smul (graphFstL d) c u.1))
      (Subtype.ext (by
        change ((discreteDiff hcl hstep ⟨⟨graphFstL d (c • u).1, (c • u).2⟩, hdom _⟩) : W₁) =
          c • ((discreteDiff hcl hstep ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩) : W₁)
        rw [ext_fn (c • u), ext_fn u]; exact map_smul (graphApplyL d) c u.1))
    invFun := fun v ↦
      ⟨mkGraphL2 d ⟨(graphFstL (discreteDiff hcl hstep) v : W₀),
        hstep.le_domain (graphFstL (discreteDiff hcl hstep) v).2⟩,
        by rw [Submodule.mem_comap]; exact (graphFstL (discreteDiff hcl hstep) v).2⟩
    left_inv := fun u ↦ Subtype.ext <| Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
      change d ⟨graphFstL d u.1, hstep.le_domain u.2⟩ = graphApplyL d u.1
      rw [graphApplyL_eq_apply]
    right_inv := fun v ↦ Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext rfl <| Subtype.ext <| by
      change (discreteDiff hcl hstep ⟨graphFstL (discreteDiff hcl hstep) v, hdom _⟩ : W₁) =
        (graphApplyL (discreteDiff hcl hstep) v : W₁)
      exact congrArg Subtype.val (graphApplyL_eq_apply v)
    norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      let w := mkGraphL2 (discreteDiff hcl hstep) ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩
      change ‖w‖ ^ 2 = ‖u‖ ^ 2
      rw [graphL2_norm_sq, graphFstL_mkGraphL2,
        graphApplyL_mkGraphL2]
      have h1 : ‖(⟨graphFstL d u.1, u.2⟩ : V₀)‖ = ‖graphFstL d u.1‖ := rfl
      have h2 : ‖discreteDiff hcl hstep ⟨⟨graphFstL d u.1, u.2⟩, hdom _⟩‖ =
          ‖graphApplyL d u.1‖ := congrArg norm (ext_fn u)
      rw [h1, h2, ← graphL2_norm_sq]; rfl }

/-- The continuous and discrete graph-`L²` norms agree on `V₀`. -/
theorem norm_mkGraphL2_eq_discreteDiff (hcl : d.IsClosed)
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) (x : V₀) :
    ‖mkGraphL2 d ⟨x.1, hstep.le_domain x.2⟩‖ =
      ‖mkGraphL2 (discreteDiff hcl hstep) ⟨x, trivial⟩‖ :=
  ((discreteGraphL2Equiv hcl hstep).norm_map
    ⟨mkGraphL2 d ⟨x.1, hstep.le_domain x.2⟩, x.2⟩).symm

/-- Discrete differentials `(d_{0,h}, d_{1,h})` of a conforming subcomplex form a cochain pair. -/
theorem isCochainPair_discreteDiff {d₀ : W₀ →ₗ.[ℝ] W₁} {W₂ : Type*} [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] [CompleteSpace W₂] {d₁ : W₁ →ₗ.[ℝ] W₂} {V₂ : Submodule ℝ W₂}
    (hpair : IsCochainPair d₀ d₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂) :
    IsCochainPair (discreteDiff hpair.isClosed_fst hsub.fst)
      (discreteDiff hpair.isClosed_snd hsub.snd) := by
  refine ⟨isClosed_discreteDiff _ _, dense_discreteDiff_domain _ _,
    isClosed_discreteDiff _ _, dense_discreteDiff_domain _ _, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
  refine LinearPMap.mem_ker_iff.mpr ⟨⟨discreteDiff hpair.isClosed_fst hsub.fst x, trivial⟩, rfl, ?_⟩
  apply Subtype.ext
  change d₁ ⟨(discreteDiff hpair.isClosed_fst hsub.fst x : W₁), _⟩ = 0
  exact LinearPMap.coe_mem_ker_iff.mp (hpair.range_le_ker
    (PaperLib.LinearPMap.mem_range.mpr ⟨⟨x.1.1, hsub.fst.le_domain x.1.2⟩, rfl⟩))
end DiscreteDiff

/-! ### 3. Discrete Hodge Submodules and Discrete Hodge Decomposition -/
section DiscreteHodgeSubmodules
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- Discrete cocycles `𝔷_h = ker(d) ∩ V₀` viewed as a submodule of `W₀`. -/
@[expose] def discreteCocycleSubmodule (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) : Submodule ℝ W₀ :=
  d.ker ⊓ V₀

theorem discreteCocycleSubmodule_def (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) :
    discreteCocycleSubmodule d V₀ = d.ker ⊓ V₀ := rfl

/-- Discrete exact forms `𝔅_h = d₀(V₀)` viewed as a submodule of `W₁`. -/
@[expose] def discreteExactSubmodule (d₀ : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) : Submodule ℝ W₁ :=
  (V₀.comap d₀.domain.subtype).map d₀.toFun

theorem discreteExactSubmodule_def (d₀ : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) :
    discreteExactSubmodule d₀ V₀ = (V₀.comap d₀.domain.subtype).map d₀.toFun := rfl

@[simp, grind =] theorem mem_discreteExactSubmodule {d₀ : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {y : W₁} : y ∈ discreteExactSubmodule d₀ V₀ ↔ ∃ x : d₀.domain, (x : W₀) ∈ V₀ ∧ d₀ x = y := by
  rw [discreteExactSubmodule_def, Submodule.mem_map]; rfl

/-- Discrete exact forms are contained in continuous exact forms `d₀.range`. -/
theorem discreteExactSubmodule_le_range (d₀ : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) :
    discreteExactSubmodule d₀ V₀ ≤ PaperLib.LinearPMap.range d₀ := fun _ hy ↦
  let ⟨x, _, hxy⟩ := mem_discreteExactSubmodule.mp hy
  PaperLib.LinearPMap.mem_range.mpr ⟨x, hxy⟩

/-- For a conforming subcomplex step `(V₀, V₁)`, `discreteExactSubmodule d₀ V₀ ≤ V₁`. -/
theorem discreteExactSubmodule_le_cod {d₀ : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} (hstep : IsDiscreteSubcomplexStep d₀ V₀ V₁) :
    discreteExactSubmodule d₀ V₀ ≤ V₁ := fun _ hy ↦
  let ⟨x, hx, hxy⟩ := mem_discreteExactSubmodule.mp hy; hxy ▸ hstep.apply_mem hx x.2

/-- Discrete coexact forms `𝔅_h* = (𝔷_h)ᗮ ∩ V₀` viewed as a submodule of `W₀`. -/
@[expose] def discreteCoexactSubmodule (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) : Submodule ℝ W₀ :=
  (discreteCocycleSubmodule d V₀)ᗮ ⊓ V₀

theorem discreteCoexactSubmodule_def (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) :
    discreteCoexactSubmodule d V₀ = (discreteCocycleSubmodule d V₀)ᗮ ⊓ V₀ := rfl

/-- Discrete harmonic forms `ℌ_h = 𝔷_h¹ ∩ (𝔅_h¹)ᗮ` viewed as a submodule of `W₁`. -/
@[expose] def discreteHarmonicSubmodule (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) : Submodule ℝ W₁ :=
  discreteCocycleSubmodule d₁ V₁ ⊓ (discreteExactSubmodule d₀ V₀)ᗮ

theorem discreteHarmonicSubmodule_def (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) :
    discreteHarmonicSubmodule d₀ d₁ V₀ V₁ =
      discreteCocycleSubmodule d₁ V₁ ⊓ (discreteExactSubmodule d₀ V₀)ᗮ := rfl

/-- `discreteCocycleSubmodule d V₀` is closed whenever `d` and `V₀` are closed. -/
theorem isClosed_discreteCocycleSubmodule {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    (hd : d.IsClosed) (hV₀ : IsClosed (V₀ : Set W₀)) :
    IsClosed (discreteCocycleSubmodule d V₀ : Set W₀) := (LinearPMap.isClosed_ker hd).inter hV₀

/-- `discreteCoexactSubmodule d V₀` is closed whenever `V₀` is closed. -/
theorem isClosed_discreteCoexactSubmodule (d : W₀ →ₗ.[ℝ] W₁) {V₀ : Submodule ℝ W₀}
    (hV₀ : IsClosed (V₀ : Set W₀)) : IsClosed (discreteCoexactSubmodule d V₀ : Set W₀) :=
  (Submodule.isClosed_orthogonal _).inter hV₀

/-- `discreteHarmonicSubmodule d₀ d₁ V₀ V₁` is closed when `d₁` and `V₁` are closed. -/
theorem isClosed_discreteHarmonicSubmodule {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} (hd₁ : d₁.IsClosed)
    (hV₁ : IsClosed (V₁ : Set W₁)) : IsClosed (discreteHarmonicSubmodule d₀ d₁ V₀ V₁ : Set W₁) :=
  (isClosed_discreteCocycleSubmodule hd₁ hV₁).inter (Submodule.isClosed_orthogonal _)
end DiscreteHodgeSubmodules

section DiscreteHodgeMaps
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}

/-- `discreteCocycleSubmodule d V₀` is the image of `(discreteDiff hcl hstep).ker` in `W₀`. -/
theorem discreteCocycleSubmodule_eq_map (hcl : d.IsClosed)
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    discreteCocycleSubmodule d V₀ = (discreteDiff hcl hstep).ker.map V₀.subtype := by
  ext x; rw [discreteCocycleSubmodule_def, Submodule.mem_inf, Submodule.mem_map]
  refine ⟨fun ⟨hxk, hxV⟩ ↦ ⟨⟨x, hxV⟩, LinearPMap.mem_ker_iff.mpr ⟨⟨⟨x, hxV⟩, trivial⟩, rfl,
      Subtype.ext (LinearPMap.coe_mem_ker_iff (x := ⟨x, hstep.le_domain hxV⟩) |>.mp hxk)⟩, rfl⟩,
    fun ⟨v, hvk, hvx⟩ ↦ hvx ▸ ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨v.1, hstep.le_domain v.2⟩, rfl,
      congrArg Subtype.val (LinearPMap.coe_mem_ker_iff (x := ⟨v, trivial⟩) |>.mp hvk)⟩, v.2⟩⟩

/-- `discreteExactSubmodule d₀ V₀` is the image of `(discreteDiff hcl hstep).range` in `W₁`. -/
theorem discreteExactSubmodule_eq_map {d₀ : W₀ →ₗ.[ℝ] W₁} (hcl : d₀.IsClosed)
    (hstep : IsDiscreteSubcomplexStep d₀ V₀ V₁) :
    discreteExactSubmodule d₀ V₀ =
      (PaperLib.LinearPMap.range (discreteDiff hcl hstep)).map V₁.subtype := by
  ext y; rw [mem_discreteExactSubmodule, Submodule.mem_map]
  exact ⟨fun ⟨x, hxV, hxy⟩ ↦ hxy ▸ ⟨⟨d₀ x, hstep.apply_mem hxV x.2⟩,
      PaperLib.LinearPMap.mem_range.mpr ⟨⟨⟨x.1, hxV⟩, trivial⟩, Subtype.ext rfl⟩, rfl⟩,
    fun ⟨w, hw, hwy⟩ ↦ let ⟨v, hv⟩ := PaperLib.LinearPMap.mem_range.mp hw
      hwy ▸ ⟨⟨v.1.1, hstep.le_domain v.1.2⟩, v.1.2, congrArg Subtype.val hv⟩⟩

/-- `discreteCoexactSubmodule d V₀` is the image of `(discreteDiff hcl hstep).kerᗮ` in `W₀`. -/
theorem discreteCoexactSubmodule_eq_map (hcl : d.IsClosed)
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    discreteCoexactSubmodule d V₀ = (discreteDiff hcl hstep).kerᗮ.map V₀.subtype := by
  ext x; rw [discreteCoexactSubmodule_def, Submodule.mem_inf, Submodule.mem_map,
    discreteCocycleSubmodule_eq_map hcl hstep]
  exact ⟨fun ⟨hx_orth, hxV⟩ ↦ ⟨⟨x, hxV⟩, (Submodule.mem_orthogonal _ _).mpr fun z hz ↦
      (Submodule.mem_orthogonal _ x).mp hx_orth z.1 ⟨z, hz, rfl⟩, rfl⟩,
    fun ⟨v, hv_orth, hvx⟩ ↦ hvx ▸ ⟨(Submodule.mem_orthogonal _ v.1).mpr fun _ ⟨z, hz, hzx⟩ ↦
      hzx ▸ (Submodule.mem_orthogonal _ v).mp hv_orth z hz, v.2⟩⟩

/-- `discreteHarmonicSubmodule` is the image of the discrete complex's `harmonicSubmodule`. -/
theorem discreteHarmonicSubmodule_eq_map {d₀ : W₀ →ₗ.[ℝ] W₁} {W₂ : Type*} [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] [CompleteSpace W₂] {d₁ : W₁ →ₗ.[ℝ] W₂} {V₂ : Submodule ℝ W₂}
    (hd₀ : d₀.IsClosed) (hd₁ : d₁.IsClosed) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂) :
    discreteHarmonicSubmodule d₀ d₁ V₀ V₁ =
      (harmonicSubmodule (discreteDiff hd₀ hsub.fst)
        (discreteDiff hd₁ hsub.snd)).map V₁.subtype := by
  ext y; rw [discreteHarmonicSubmodule_def, Submodule.mem_inf, Submodule.mem_map,
    discreteCocycleSubmodule_eq_map hd₁ hsub.snd, discreteExactSubmodule_eq_map hd₀ hsub.fst]
  constructor
  · rintro ⟨⟨v, hv_ker, rfl⟩, hv_orth⟩
    exact ⟨v, ⟨hv_ker, (Submodule.mem_orthogonal _ v).mpr fun b hb ↦
      (Submodule.mem_orthogonal _ v.1).mp hv_orth b.1 ⟨b, hb, rfl⟩⟩, rfl⟩
  · rintro ⟨v, ⟨hv_ker, hv_orth⟩, rfl⟩
    exact ⟨⟨v, hv_ker, rfl⟩, (Submodule.mem_orthogonal _ v.1).mpr fun _ ⟨b, hb, hby⟩ ↦
      hby ▸ (Submodule.mem_orthogonal _ v).mp hv_orth b hb⟩

/-- The kernel of `discreteCodiffL hcl hstep` maps onto `(discreteExactSubmodule d V₀)ᗮ ⊓ V₁`. -/
theorem ker_discreteCodiffL_map (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁) :
    (discreteCodiffL hcl hstep).ker.map V₁.subtype = (discreteExactSubmodule d V₀)ᗮ ⊓ V₁ := by
  ext y; rw [Submodule.mem_map, Submodule.mem_inf]; constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(Submodule.mem_orthogonal _ v.1).mpr fun b hb ↦ ?_, v.2⟩
    obtain ⟨x, hxV, rfl⟩ := mem_discreteExactSubmodule.mp hb
    have hv0 : discreteCodiffL hcl hstep v = 0 := hv
    rw [real_inner_comm, ← inner_discreteCodiffL hcl hstep v ⟨x.1, hxV⟩, hv0,
      ZeroMemClass.coe_zero, inner_zero_left]
  · rintro ⟨hy_orth, hyV⟩
    refine ⟨⟨y, hyV⟩, LinearMap.mem_ker.mpr (ext_inner_right ℝ fun u ↦ ?_), rfl⟩
    change ⟪(discreteCodiffL hcl hstep ⟨y, hyV⟩ : W₀), (u : W₀)⟫_ℝ = ⟪(0 : V₀), u⟫_ℝ
    rw [inner_zero_left, inner_discreteCodiffL hcl hstep ⟨y, hyV⟩ u, real_inner_comm]
    exact (Submodule.mem_orthogonal _ y).mp hy_orth _
      (mem_discreteExactSubmodule.mpr ⟨⟨u.1, hstep.le_domain u.2⟩, u.2, rfl⟩)

/-- When `discreteExactSubmodule d V₀` is closed, `range(discreteCodiffL)` maps onto
`discreteCoexactSubmodule d V₀`. -/
theorem range_discreteCodiffL_map (hcl : d.IsClosed) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hB_cl : IsClosed (discreteExactSubmodule d V₀ : Set W₁)) :
    (discreteCodiffL hcl hstep).range.map V₀.subtype = discreteCoexactSubmodule d V₀ := by
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  have hr_cl : IsClosed (PaperLib.LinearPMap.range (discreteDiff hcl hstep) : Set V₁) := by
    have hpre : (PaperLib.LinearPMap.range (discreteDiff hcl hstep) : Set V₁) =
        Subtype.val ⁻¹' (discreteExactSubmodule d V₀ : Set W₁) := by
      ext y; rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
        discreteExactSubmodule_eq_map hcl hstep, Submodule.mem_map]
      exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz⟩
    rw [hpre]; exact hB_cl.preimage continuous_subtype_val
  obtain ⟨_, _, hp⟩ := exists_hasPoincareBound_of_isClosed_range
    (isClosed_discreteDiff hcl hstep) hr_cl
  rw [discreteCoexactSubmodule_eq_map hcl hstep,
    ← hp.range_adjoint_eq_orthogonal_ker (isClosed_discreteDiff hcl hstep)
      (dense_discreteDiff_domain hcl hstep),
    discreteDiff_def, toClosedLinearPMap_adjoint,
    toClosedLinearPMap_range]; rfl
end DiscreteHodgeMaps

section DiscreteHodgeProjections
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- Orthogonal projector onto `discreteCocycleSubmodule d V₀` in `W₀`. -/
@[expose] def projDiscreteCocycleL [CompleteSpace W₀] (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hd : d.IsClosed) (hV₀ : IsClosed (V₀ : Set W₀)) : W₀ →L[ℝ] W₀ :=
  projSubspaceL (discreteCocycleSubmodule d V₀) (isClosed_discreteCocycleSubmodule hd hV₀)

/-- Range membership for `projDiscreteCocycleL`. -/
theorem projDiscreteCocycleL_mem [CompleteSpace W₀] (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hd : d.IsClosed) (hV₀ : IsClosed (V₀ : Set W₀)) (u : W₀) :
    projDiscreteCocycleL d V₀ hd hV₀ u ∈ discreteCocycleSubmodule d V₀ := projSubspaceL_mem _ _ u

/-- Orthogonal projector onto `discreteExactSubmodule d₀ V₀` in `W₁`. -/
@[expose] def projDiscreteExactL [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hB : IsClosed (discreteExactSubmodule d₀ V₀ : Set W₁)) : W₁ →L[ℝ] W₁ :=
  projSubspaceL (discreteExactSubmodule d₀ V₀) hB

/-- Range membership for `projDiscreteExactL`. -/
theorem projDiscreteExactL_mem [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hB : IsClosed (discreteExactSubmodule d₀ V₀ : Set W₁)) (u : W₁) :
    projDiscreteExactL d₀ V₀ hB u ∈ discreteExactSubmodule d₀ V₀ := projSubspaceL_mem _ _ u

/-- Orthogonal projector onto `discreteCoexactSubmodule d V₀` in `W₀`. -/
@[expose] def projDiscreteCoexactL [CompleteSpace W₀] (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hV₀ : IsClosed (V₀ : Set W₀)) : W₀ →L[ℝ] W₀ :=
  projSubspaceL (discreteCoexactSubmodule d V₀) (isClosed_discreteCoexactSubmodule d hV₀)

/-- Range membership for `projDiscreteCoexactL`. -/
theorem projDiscreteCoexactL_mem [CompleteSpace W₀] (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀)
    (hV₀ : IsClosed (V₀ : Set W₀)) (u : W₀) :
    projDiscreteCoexactL d V₀ hV₀ u ∈ discreteCoexactSubmodule d V₀ := projSubspaceL_mem _ _ u

/-- Orthogonal projector onto `discreteHarmonicSubmodule d₀ d₁ V₀ V₁` in `W₁`. -/
@[expose] def projDiscreteHarmonicL [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed)
    (hV₁ : IsClosed (V₁ : Set W₁)) : W₁ →L[ℝ] W₁ :=
  projSubspaceL (discreteHarmonicSubmodule d₀ d₁ V₀ V₁)
    (isClosed_discreteHarmonicSubmodule hd₁ hV₁)

/-- Range membership for `projDiscreteHarmonicL`. -/
theorem projDiscreteHarmonicL_mem [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed)
    (hV₁ : IsClosed (V₁ : Set W₁)) (u : W₁) :
    projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ u ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁ :=
  projSubspaceL_mem _ _ u

/-- Orthogonal splitting `u = P_{𝔷_h} u + P_{𝔅_h*} u` for `u ∈ V₀`. -/
theorem eq_projDiscreteCocycleL_add_projDiscreteCoexactL [CompleteSpace W₀] {d : W₀ →ₗ.[ℝ] W₁}
    {V₀ : Submodule ℝ W₀} (hd : d.IsClosed) (hV₀ : IsClosed (V₀ : Set W₀)) {u : W₀}
    (hu : u ∈ V₀) :
    u = projDiscreteCocycleL d V₀ hd hV₀ u + projDiscreteCoexactL d V₀ hV₀ u := by
  have : CompleteSpace (discreteCoexactSubmodule d V₀) :=
    (isClosed_discreteCoexactSubmodule d hV₀).completeSpace_coe
  have hcoex : projDiscreteCoexactL d V₀ hV₀ u = u - projDiscreteCocycleL d V₀ hd hV₀ u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      ⟨sub_projSubspaceL_mem_orthogonal _ _ u,
        V₀.sub_mem hu (projDiscreteCocycleL_mem d V₀ hd hV₀ u).2⟩ ?_
    rw [sub_sub_cancel]
    exact Submodule.orthogonal_le inf_le_left
      (Submodule.le_orthogonal_orthogonal _ (projDiscreteCocycleL_mem d V₀ hd hV₀ u))
  rw [hcoex]; abel

/-- Orthogonal splitting `P_{𝔷_h¹} u = P_{𝔅_h¹} u + P_{ℌ_h¹} u` whenever `𝔅_h¹ ≤ 𝔷_h¹` is closed. -/
theorem projDiscreteCocycleL_eq_projDiscreteExactL_add_projDiscreteHarmonicL [CompleteSpace W₁]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    (hd₁ : d₁.IsClosed) (hV₁ : IsClosed (V₁ : Set W₁))
    (hB_cl : IsClosed (discreteExactSubmodule d₀ V₀ : Set W₁))
    (hB_le : discreteExactSubmodule d₀ V₀ ≤ discreteCocycleSubmodule d₁ V₁) (u : W₁) :
    projDiscreteCocycleL d₁ V₁ hd₁ hV₁ u =
      projDiscreteExactL d₀ V₀ hB_cl u + projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ u := by
  have : CompleteSpace (discreteCocycleSubmodule d₁ V₁) :=
    (isClosed_discreteCocycleSubmodule hd₁ hV₁).completeSpace_coe
  let p₁ := projDiscreteExactL d₀ V₀ hB_cl u; let p₂ := projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ u
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((discreteCocycleSubmodule d₁ V₁).add_mem (hB_le (projDiscreteExactL_mem d₀ V₀ hB_cl u))
      (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hd₁ hV₁ u).1)
    ((Submodule.mem_orthogonal' _ _).mpr fun z hz ↦ ?_)
  let z₁ := projDiscreteExactL d₀ V₀ hB_cl z; have hz₁ := projDiscreteExactL_mem d₀ V₀ hB_cl z
  have hz₂ : z - z₁ ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁ :=
    ⟨(discreteCocycleSubmodule d₁ V₁).sub_mem hz (hB_le hz₁),
      sub_projSubspaceL_mem_orthogonal _ _ z⟩
  have h1 : ⟪u - p₁, z₁⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hz₁ (sub_projSubspaceL_mem_orthogonal _ _ u)
  have h2 : ⟪p₂, z₁⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hz₁ (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hd₁ hV₁ u).2
  have h3 : ⟪u - p₂, z - z₁⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hz₂ (sub_projSubspaceL_mem_orthogonal _ _ u)
  have h4 : ⟪p₁, z - z₁⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (projDiscreteExactL_mem d₀ V₀ hB_cl u) hz₂.2
  rw [show z = z₁ + (z - z₁) by abel, inner_add_right,
    show ⟪u - (p₁ + p₂), z₁⟫_ℝ + ⟪u - (p₁ + p₂), z - z₁⟫_ℝ =
      (⟪u - p₁, z₁⟫_ℝ - ⟪p₂, z₁⟫_ℝ) + (⟪u - p₂, z - z₁⟫_ℝ - ⟪p₁, z - z₁⟫_ℝ) by
      rw [show u - (p₁ + p₂) = u - p₁ - p₂ by abel, show u - p₁ - p₂ = u - p₂ - p₁ by abel]
      simp only [inner_sub_left]; ring,
    h1, h2, h3, h4, sub_zero, add_zero]

/-- **Discrete Hodge decomposition** and Pythagorean norm identity on `V₁`. -/
theorem discrete_hodge_decomposition [CompleteSpace W₁] {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂}
    (hpair : IsCochainPair d₀ d₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hB_cl : IsClosed (discreteExactSubmodule d₀ V₀ : Set W₁)) {u : W₁} (hu : u ∈ V₁) :
    u = projDiscreteExactL d₀ V₀ hB_cl u +
        projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u +
        projDiscreteCoexactL d₁ V₁ hsub.snd.isClosed_dom u ∧
      ‖u‖ ^ 2 = ‖projDiscreteExactL d₀ V₀ hB_cl u‖ ^ 2 +
        ‖projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u‖ ^ 2 +
        ‖projDiscreteCoexactL d₁ V₁ hsub.snd.isClosed_dom u‖ ^ 2 := by
  have hB_le : discreteExactSubmodule d₀ V₀ ≤ discreteCocycleSubmodule d₁ V₁ := fun y hy ↦
    ⟨hpair.range_le_ker (discreteExactSubmodule_le_range d₀ V₀ hy),
      discreteExactSubmodule_le_cod hsub.fst hy⟩
  have hdecomp : u = projDiscreteExactL d₀ V₀ hB_cl u +
      projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u +
      projDiscreteCoexactL d₁ V₁ hsub.snd.isClosed_dom u := by
    rw [← projDiscreteCocycleL_eq_projDiscreteExactL_add_projDiscreteHarmonicL
      hpair.isClosed_snd hsub.snd.isClosed_dom hB_cl hB_le u]
    exact eq_projDiscreteCocycleL_add_projDiscreteCoexactL hpair.isClosed_snd
      hsub.snd.isClosed_dom hu
  refine ⟨hdecomp, ?_⟩
  have h12 : ⟪projDiscreteExactL d₀ V₀ hB_cl u,
      projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (projDiscreteExactL_mem d₀ V₀ hB_cl u)
      (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u).2
  have h13 : ⟪projDiscreteExactL d₀ V₀ hB_cl u,
      projDiscreteCoexactL d₁ V₁ hsub.snd.isClosed_dom u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (hB_le (projDiscreteExactL_mem d₀ V₀ hB_cl u))
      (projDiscreteCoexactL_mem d₁ V₁ hsub.snd.isClosed_dom u).1
  have h23 : ⟪projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u,
      projDiscreteCoexactL d₁ V₁ hsub.snd.isClosed_dom u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u).1
      (projDiscreteCoexactL_mem d₁ V₁ hsub.snd.isClosed_dom u).1
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, norm_add_sq_real, h12, inner_add_left, h13, h23]; ring

/-- The `d₁`-graph norm of `projDiscreteHarmonicL u` equals its `W₁`-norm. -/
theorem norm_mkGraphL2_projDiscreteHarmonicL [CompleteSpace W₁] {d₀ : W₀ →ₗ.[ℝ] W₁}
    {d₁ : W₁ →ₗ.[ℝ] W₂} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} (hd₁ : d₁.IsClosed)
    (hV₁ : IsClosed (V₁ : Set W₁)) (u : W₁) :
    ‖mkGraphL2 d₁ ⟨projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ u,
      LinearPMap.ker_le_domain (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hd₁ hV₁ u).1.1⟩‖ =
      ‖projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [graphL2_norm_sq, graphFstL_mkGraphL2, graphApplyL_mkGraphL2,
    LinearPMap.coe_mem_ker_iff.mp (projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hd₁ hV₁ u).1.1,
    norm_zero, zero_pow two_ne_zero, add_zero]
end DiscreteHodgeProjections

/-! ### 4. Bounded Cochain Projections, Céa Quasi-Optimality, and Dense Extension -/
section BoundedCochainProj
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- A bounded cochain projection step `(π₀, π₁)` onto `(V₀, V₁)` commuting with `d`. -/
structure IsBoundedCochainProjStep (d : W₀ →ₗ.[ℝ] W₁) (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁)
    (π₀ : W₀ →L[ℝ] W₀) (π₁ : W₁ →L[ℝ] W₁) : Prop where
  /-- `π₀` maps into `V₀`. -/
  range_dom_le : π₀.range ≤ V₀
  /-- `π₀` acts as the identity on `V₀`. -/
  fix_dom : ∀ {v : W₀}, v ∈ V₀ → π₀ v = v
  /-- `π₁` maps into `V₁`. -/
  range_cod_le : π₁.range ≤ V₁
  /-- `π₁` acts as the identity on `V₁`. -/
  fix_cod : ∀ {v : W₁}, v ∈ V₁ → π₁ v = v
  /-- Cochain commutation `d (π₀ u) = π₁ (d u)` on `D(d)`. -/
  commute : ∀ (u : d.domain) (hπu : π₀ u.1 ∈ d.domain), d ⟨π₀ u.1, hπu⟩ = π₁ (d u)

@[grind =] theorem isBoundedCochainProjStep_iff {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀}
    {V₁ : Submodule ℝ W₁} {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} :
    IsBoundedCochainProjStep d V₀ V₁ π₀ π₁ ↔ π₀.range ≤ V₀ ∧ (∀ {v : W₀}, v ∈ V₀ → π₀ v = v) ∧
      π₁.range ≤ V₁ ∧ (∀ {v : W₁}, v ∈ V₁ → π₁ v = v) ∧
      ∀ (u : d.domain) (hπu : π₀ u.1 ∈ d.domain), d ⟨π₀ u.1, hπu⟩ = π₁ (d u) :=
  ⟨fun h ↦ ⟨h.range_dom_le, h.fix_dom, h.range_cod_le, h.fix_cod, h.commute⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
section StepProps
variable {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁}
/-- `π₀` maps `W₀` into `V₀`. -/
theorem IsBoundedCochainProjStep.mem_dom (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (x : W₀) :
    π₀ x ∈ V₀ := hπ.range_dom_le ⟨x, rfl⟩

/-- `π₁` maps `W₁` into `V₁`. -/
theorem IsBoundedCochainProjStep.mem_cod (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (y : W₁) :
    π₁ y ∈ V₁ := hπ.range_cod_le ⟨y, rfl⟩

/-- `π₀` maps continuous cocycles `ker(d)` into discrete cocycles `𝔷_h`. -/
theorem IsBoundedCochainProjStep.map_ker_mem (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) {u : W₀} (hu : u ∈ d.ker) :
    π₀ u ∈ discreteCocycleSubmodule d V₀ := by
  have hπu : π₀ u ∈ d.domain := hstep.le_domain (hπ.mem_dom u)
  refine ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨π₀ u, hπu⟩, rfl, ?_⟩, hπ.mem_dom u⟩
  rw [hπ.commute ⟨u, LinearPMap.ker_le_domain hu⟩ hπu, LinearPMap.coe_mem_ker_iff.mp hu, map_zero]

/-- `π₁` maps continuous exact forms `range(d)` into discrete exact forms `𝔅_h`. -/
theorem IsBoundedCochainProjStep.map_range_mem (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) {y : W₁} (hy : y ∈ PaperLib.LinearPMap.range d) :
    π₁ y ∈ discreteExactSubmodule d V₀ := by
  obtain ⟨u, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
  exact mem_discreteExactSubmodule.mpr
    ⟨⟨π₀ u.1, hstep.le_domain (hπ.mem_dom u.1)⟩, hπ.mem_dom u.1, hπ.commute u _⟩
end StepProps
/-- A bounded cochain projection triple `(π₀, π₁, π₂)` for `(d₀, d₁)` onto `(V₀, V₁, V₂)`. -/
structure IsBoundedCochainProj (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (V₀ : Submodule ℝ W₀)
    (V₁ : Submodule ℝ W₁) (V₂ : Submodule ℝ W₂) (π₀ : W₀ →L[ℝ] W₀) (π₁ : W₁ →L[ℝ] W₁)
    (π₂ : W₂ →L[ℝ] W₂) : Prop where
  /-- First bounded cochain projection step `(π₀, π₁)` for `d₀`. -/
  fst : IsBoundedCochainProjStep d₀ V₀ V₁ π₀ π₁
  /-- Second bounded cochain projection step `(π₁, π₂)` for `d₁`. -/
  snd : IsBoundedCochainProjStep d₁ V₁ V₂ π₁ π₂

@[simp, grind =] theorem isBoundedCochainProj_iff {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂}
    {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {π₂ : W₂ →L[ℝ] W₂} :
    IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂ ↔
      IsBoundedCochainProjStep d₀ V₀ V₁ π₀ π₁ ∧ IsBoundedCochainProjStep d₁ V₁ V₂ π₁ π₂ :=
  ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Céa / Lebesgue quasi-optimality** for any bounded projection fixing `V₀`. -/
theorem cea_quasi_optimality {V₀ : Submodule ℝ W₀} {π₀ : W₀ →L[ℝ] W₀}
    (hfix : ∀ {v : W₀}, v ∈ V₀ → π₀ v = v) (u : W₀) :
    ‖u - π₀ u‖ ≤ (1 + ‖π₀‖) * bestApproxError V₀ u := by
  have hpos : 0 < 1 + ‖π₀‖ := by positivity
  rw [← div_le_iff₀' hpos, bestApproxError_eq_sInf]
  refine le_csInf ⟨‖u - 0‖, ⟨0, trivial, rfl⟩⟩ fun _ ⟨v, _, hv⟩ ↦ hv ▸ (div_le_iff₀' hpos).mpr ?_
  calc ‖u - π₀ u‖ = ‖(u - v.1) - π₀ (u - v.1)‖ := by rw [map_sub, hfix v.2]; congr 1; abel
    _ ≤ ‖u - v.1‖ + ‖π₀ (u - v.1)‖ := norm_sub_le _ _
    _ ≤ ‖u - v.1‖ + ‖π₀‖ * ‖u - v.1‖ := by gcongr; exact π₀.le_opNorm _
    _ = (1 + ‖π₀‖) * ‖u - v.1‖ := by ring

/-- Any bounded linear operator fixing a nontrivial subspace `V₀` has operator norm at least `1`. -/
theorem one_le_opNorm_of_fix_nontrivial {V₀ : Submodule ℝ W₀} {π₀ : W₀ →L[ℝ] W₀}
    [Nontrivial V₀] (hfix : ∀ {v : W₀}, v ∈ V₀ → π₀ v = v) : 1 ≤ ‖π₀‖ := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : V₀)
  have hnv : 0 < ‖(v : W₀)‖ := norm_pos_iff.mpr fun h ↦ hv0 (Subtype.ext h)
  exact le_of_mul_le_mul_right (by simpa only [one_mul, hfix v.2] using π₀.le_opNorm (v : W₀)) hnv

/-- Continuous extension of a `W₀`-bounded linear map `d.domain →ₗ[ℝ] V₀` to `W₀ →L[ℝ] W₀`. -/
@[expose] def extendCochainProjL {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} [CompleteSpace W₀]
    (hV₀_cl : IsClosed (V₀ : Set W₀)) (π_raw : d.domain →ₗ[ℝ] V₀) : W₀ →L[ℝ] W₀ :=
  have : CompleteSpace V₀ := hV₀_cl.completeSpace_coe
  V₀.subtypeL.comp (π_raw.extendOfNorm d.domain.subtype)

/-- The range of `extendCochainProjL hV₀_cl π_raw` is contained in `V₀`. -/
theorem extendCochainProjL_range_le {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} [CompleteSpace W₀]
    (hV₀_cl : IsClosed (V₀ : Set W₀)) (π_raw : d.domain →ₗ[ℝ] V₀) :
    (extendCochainProjL hV₀_cl π_raw).range ≤ V₀ := by
  rintro _ ⟨x, rfl⟩; have : CompleteSpace V₀ := hV₀_cl.completeSpace_coe
  exact (π_raw.extendOfNorm d.domain.subtype x).2

/-- Specification of `extendCochainProjL`: agreement on `D(d)`, fixing `V₀`, operator-norm bound,
sharp unit-ball supremum formula, and uniqueness among continuous extensions. -/
theorem extendCochainProjL_spec {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} [CompleteSpace W₀]
    (hdense : Dense (d.domain : Set W₀)) (hV₀_cl : IsClosed (V₀ : Set W₀))
    (hV₀_dom : V₀ ≤ d.domain) (π_raw : d.domain →ₗ[ℝ] V₀)
    (hfix : ∀ v : V₀, π_raw ⟨v.1, hV₀_dom v.2⟩ = v) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u : d.domain, ‖(π_raw u : W₀)‖ ≤ C * ‖(u : W₀)‖) :
    (∀ u : d.domain, extendCochainProjL hV₀_cl π_raw u.1 = (π_raw u : W₀)) ∧
    (∀ v : W₀, v ∈ V₀ → extendCochainProjL hV₀_cl π_raw v = v) ∧
    ‖extendCochainProjL hV₀_cl π_raw‖ ≤ C ∧
    ‖extendCochainProjL hV₀_cl π_raw‖ =
      sSup ((fun u : d.domain ↦ ‖(π_raw u : W₀)‖) '' {u : d.domain | ‖(u : W₀)‖ ≤ 1}) ∧
    ∀ π' : W₀ →L[ℝ] W₀, (∀ u : d.domain, π' u.1 = (π_raw u : W₀)) →
      π' = extendCochainProjL hV₀_cl π_raw := by
  have : CompleteSpace V₀ := hV₀_cl.completeSpace_coe
  have hdr : DenseRange d.domain.subtype := by
    simpa [DenseRange, Submodule.coe_subtype, Subtype.range_coe] using hdense
  have hagree : ∀ u : d.domain, extendCochainProjL hV₀_cl π_raw u.1 = (π_raw u : W₀) := fun u ↦
    congrArg Subtype.val (LinearMap.extendOfNorm_eq hdr ⟨C, hbdd⟩ u)
  have hop_le : ∀ {M : ℝ}, 0 ≤ M → (∀ u : d.domain, ‖(π_raw u : W₀)‖ ≤ M * ‖(u : W₀)‖) →
      ‖extendCochainProjL hV₀_cl π_raw‖ ≤ M := fun {M} hM hMb ↦
    ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ by
      change ‖π_raw.extendOfNorm d.domain.subtype x‖ ≤ M * ‖x‖
      exact LinearMap.norm_extendOfNorm_apply_le hdr M hMb x
  let S : Set ℝ := (fun u : d.domain ↦ ‖(π_raw u : W₀)‖) '' {u : d.domain | ‖(u : W₀)‖ ≤ 1}
  have hS_le : ∀ s ∈ S, s ≤ ‖extendCochainProjL hV₀_cl π_raw‖ := by
    rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [← hagree u]
    exact ((extendCochainProjL hV₀_cl π_raw).le_opNorm u.1).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hS_bdd : BddAbove S := ⟨‖extendCochainProjL hV₀_cl π_raw‖, hS_le⟩
  have hS_eq : ‖extendCochainProjL hV₀_cl π_raw‖ = sSup S := by
    refine le_antisymm (hop_le (le_csSup_of_le hS_bdd ⟨0, by simp, rfl⟩ (norm_nonneg _)) fun u ↦ ?_)
      (csSup_le ⟨‖(π_raw 0 : W₀)‖, ⟨0, by simp, rfl⟩⟩ hS_le)
    by_cases hu0 : ‖(u : W₀)‖ = 0
    · have hu' : u = 0 := Subtype.ext (norm_eq_zero.mp hu0); simp [hu']
    · have hpos : 0 < ‖(u : W₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      let u' : d.domain := ‖(u : W₀)‖⁻¹ • u
      have hu'_le : ‖(u' : W₀)‖ ≤ 1 := by
        change ‖‖(u : W₀)‖⁻¹ • (u : W₀)‖ ≤ 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hmem : ‖(π_raw u' : W₀)‖ ≤ sSup S := le_csSup hS_bdd ⟨u', hu'_le, rfl⟩
      have hscale : ‖(π_raw u' : W₀)‖ = ‖(u : W₀)‖⁻¹ * ‖(π_raw u : W₀)‖ := by
        change ‖(π_raw (‖(u : W₀)‖⁻¹ • u) : W₀)‖ = _
        rw [map_smul, SetLike.val_smul, norm_smul, norm_inv, norm_norm]
      rw [hscale, inv_mul_le_iff₀ hpos] at hmem; simpa only [mul_comm] using hmem
  refine ⟨hagree, fun v hv ↦ by rw [hagree ⟨v, hV₀_dom hv⟩, hfix ⟨v, hv⟩], hop_le hC hbdd, hS_eq,
    fun π' hπ' ↦ ContinuousLinearMap.ext fun x ↦ hdr.induction
      (fun y ⟨u, hu⟩ ↦ hu ▸ by
        change π' ↑u = (extendCochainProjL hV₀_cl π_raw) ↑u; rw [hπ' u, hagree u])
      (isClosed_eq π'.continuous (extendCochainProjL hV₀_cl π_raw).continuous) x⟩
end BoundedCochainProj

/-! ### 5. Discrete Poincaré Inequality and Discrete Poincaré Lift -/
section DiscretePoincare
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {c_P : ℝ}

/-- **Discrete Poincaré inequality** in `W₀`-norm: `‖z_h‖ ≤ c_P ‖π₀‖ ‖d z_h‖` for `z_h ∈ 𝔅_h*`. -/
theorem discrete_poincare_norm_le [CompleteSpace W₀] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) {z_h : W₀}
    (hz : z_h ∈ discreteCoexactSubmodule d V₀) :
    ‖z_h‖ ≤ c_P * ‖π₀‖ * ‖d ⟨z_h, hstep.le_domain hz.2⟩‖ := by
  by_cases hz0 : ‖z_h‖ = 0
  · rw [hz0]; exact mul_nonneg (mul_nonneg hp.pos.le (norm_nonneg _)) (norm_nonneg _)
  have hz_pos : 0 < ‖z_h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
  have hzV : z_h ∈ V₀ := hz.2; have hz_orth_Z : z_h ∈ (discreteCocycleSubmodule d V₀)ᗮ := hz.1
  have : CompleteSpace d.ker := (LinearPMap.isClosed_ker hcl).completeSpace_coe
  let p_ker := projCocycleL d hcl z_h
  have hp_ker : p_ker ∈ d.ker := projCocycleL_mem d hcl z_h
  have hz_dom : z_h - p_ker ∈ d.domain :=
    d.domain.sub_mem (hstep.le_domain hzV) (LinearPMap.ker_le_domain hp_ker)
  have hdz : d ⟨z_h - p_ker, hz_dom⟩ = d ⟨z_h, hstep.le_domain hzV⟩ := by
    have heq : (⟨z_h - p_ker, hz_dom⟩ : d.domain) =
        ⟨z_h, hstep.le_domain hzV⟩ - ⟨p_ker, LinearPMap.ker_le_domain hp_ker⟩ := rfl
    rw [heq, d.map_sub ⟨z_h, hstep.le_domain hzV⟩ ⟨p_ker, LinearPMap.ker_le_domain hp_ker⟩,
      LinearPMap.coe_mem_ker_iff (x := ⟨p_ker, LinearPMap.ker_le_domain hp_ker⟩) |>.mp hp_ker,
      sub_zero]
  have hz_bound : ‖z_h - p_ker‖ ≤ c_P * ‖d ⟨z_h, hstep.le_domain hzV⟩‖ :=
    (hp.norm_le ⟨z_h - p_ker, hz_dom⟩ (d.ker.sub_starProjection_mem_orthogonal z_h)).trans_eq
      (by rw [hdz])
  have horth : ⟪z_h, π₀ p_ker⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hπ.map_ker_mem hstep hp_ker) hz_orth_Z
  have hsq : ‖z_h‖ ^ 2 = ⟪z_h, π₀ (z_h - p_ker)⟫_ℝ := by
    rw [map_sub, hπ.fix_dom hzV, inner_sub_right, horth, sub_zero, real_inner_self_eq_norm_sq]
  refine le_of_mul_le_mul_left ?_ hz_pos
  calc ‖z_h‖ * ‖z_h‖ = ⟪z_h, π₀ (z_h - p_ker)⟫_ℝ := by rw [← sq, hsq]
    _ ≤ ‖z_h‖ * ‖π₀ (z_h - p_ker)‖ := real_inner_le_norm _ _
    _ ≤ ‖z_h‖ * (‖π₀‖ * ‖z_h - p_ker‖) := mul_le_mul_of_nonneg_left (π₀.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖z_h‖ * (‖π₀‖ * (c_P * ‖d ⟨z_h, hstep.le_domain hzV⟩‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_bound (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖z_h‖ * (c_P * ‖π₀‖ * ‖d ⟨z_h, hstep.le_domain hzV⟩‖) := by ring

/-- **Discrete Poincaré inequality** in `graphL2 d` norm for `z_h ∈ 𝔅_h*`. -/
theorem discrete_poincare_graph_norm_le [CompleteSpace W₀] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) {z_h : W₀}
    (hz : z_h ∈ discreteCoexactSubmodule d V₀) :
    ‖mkGraphL2 d ⟨z_h, hstep.le_domain hz.2⟩‖ ≤
      Real.sqrt (1 + c_P ^ 2 * ‖π₀‖ ^ 2) * ‖d ⟨z_h, hstep.le_domain hz.2⟩‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [graphL2_norm_sq, graphFstL_mkGraphL2, graphApplyL_mkGraphL2,
    mul_pow, Real.sq_sqrt (by positivity)]
  have hsq := (sq_le_sq₀ (norm_nonneg z_h)
    (mul_nonneg (mul_nonneg hp.pos.le (norm_nonneg π₀)) (norm_nonneg _))).mpr
    (discrete_poincare_norm_le hcl hp hstep hπ hz)
  nlinarith

/-- The discrete differential `discreteDiff hcl hstep` has Poincaré bound `c_P * max ‖π₀‖ 1`. -/
theorem discreteDiff_hasPoincareBound [CompleteSpace W₀] [CompleteSpace W₁] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) :
    HasPoincareBound (discreteDiff hcl hstep) (c_P * max ‖π₀‖ 1) := by
  refine ⟨mul_pos hp.pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun x hx ↦ ?_⟩
  have hcoex : (x.1 : W₀) ∈ discreteCoexactSubmodule d V₀ := by
    rw [discreteCoexactSubmodule_eq_map hcl hstep]; exact ⟨x.1, hx, rfl⟩
  have hd_eq : ‖discreteDiff hcl hstep x‖ = ‖d ⟨x.1.1, hstep.le_domain x.1.2⟩‖ := rfl
  rw [hd_eq]
  exact (discrete_poincare_norm_le hcl hp hstep hπ hcoex).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.pos.le) (norm_nonneg _))

/-- When `V₀` is nontrivial, `discreteDiff hcl hstep` satisfies Poincaré bound `c_P * ‖π₀‖`. -/
theorem discreteDiff_hasPoincareBound_of_nontrivial [CompleteSpace W₀] [CompleteSpace W₁]
    (hcl : d.IsClosed) (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) [Nontrivial V₀] :
    HasPoincareBound (discreteDiff hcl hstep) (c_P * ‖π₀‖) := by
  simpa only [max_eq_left (one_le_opNorm_of_fix_nontrivial hπ.fix_dom)] using
    discreteDiff_hasPoincareBound hcl hp hstep hπ

/-- A bounded cochain projection step implies closedness of `discreteExactSubmodule d V₀`. -/
theorem isClosed_discreteExactSubmodule [CompleteSpace W₀] [CompleteSpace W₁] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) :
    IsClosed (discreteExactSubmodule d V₀ : Set W₁) := by
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have hr_cl : IsClosed (PaperLib.LinearPMap.range (discreteDiff hcl hstep) : Set V₁) :=
    (discreteDiff_hasPoincareBound hcl hp hstep hπ).isClosed_range (isClosed_discreteDiff hcl hstep)
  rw [discreteExactSubmodule_eq_map hcl hstep]
  exact hstep.isClosed_cod.isClosedEmbedding_subtypeVal.isClosedMap _ hr_cl

/-- Bounded discrete Poincaré lift `R_{k, h} : 𝔅_h →L[ℝ] graphL2 d` landing in `𝔅_h*`. -/
@[expose] def discretePoincareLiftL [CompleteSpace W₀] [CompleteSpace W₁] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) :
    discreteExactSubmodule d V₀ →L[ℝ] graphL2 d :=
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  let toRng :
      discreteExactSubmodule d V₀ →L[ℝ] PaperLib.LinearPMap.range (discreteDiff hcl hstep) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟨⟨y.1, discreteExactSubmodule_le_cod hstep y.2⟩, by
          have hy' :
              y.1 ∈ (PaperLib.LinearPMap.range (discreteDiff hcl hstep)).map V₁.subtype :=
            (discreteExactSubmodule_eq_map hcl hstep) ▸ y.2
          obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy'
          exact (Subtype.ext (show z.1 = y.1 from hzy) : z = ⟨y.1, _⟩) ▸ hz⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun _ ↦ by rw [one_mul]; exact le_rfl)
  (V₀.comap (graphFstL d).toLinearMap).subtypeL.comp <|
    (discreteGraphL2Equiv hcl hstep).symm.toLinearIsometry.toContinuousLinearMap.comp <|
      (poincareLiftL (isClosed_discreteDiff hcl hstep)
        (discreteDiff_hasPoincareBound hcl hp hstep hπ)).comp toRng

/-- `discretePoincareLiftL` is a right inverse to `graphApplyL d`. -/
theorem graphApplyL_discretePoincareLiftL [CompleteSpace W₀] [CompleteSpace W₁] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (y : discreteExactSubmodule d V₀) :
    graphApplyL d (discretePoincareLiftL hcl hp hstep hπ y) = y.1 := by
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  have hy_rng : (⟨y.1, discreteExactSubmodule_le_cod hstep y.2⟩ : V₁) ∈
      PaperLib.LinearPMap.range (discreteDiff hcl hstep) := by
    have hy' : y.1 ∈ (PaperLib.LinearPMap.range (discreteDiff hcl hstep)).map V₁.subtype :=
      (discreteExactSubmodule_eq_map hcl hstep) ▸ y.2
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy'
    exact (Subtype.ext (show z.1 = y.1 from hzy) : z = ⟨y.1, _⟩) ▸ hz
  let w := poincareLiftL (isClosed_discreteDiff hcl hstep)
    (discreteDiff_hasPoincareBound hcl hp hstep hπ) ⟨⟨y.1, discreteExactSubmodule_le_cod hstep y.2⟩,
      hy_rng⟩
  have h1 : graphApplyL d (discretePoincareLiftL hcl hp hstep hπ y) =
      d ⟨(graphFstL (discreteDiff hcl hstep) w : W₀),
        hstep.le_domain (graphFstL (discreteDiff hcl hstep) w).2⟩ := rfl
  have h2 : d ⟨(graphFstL (discreteDiff hcl hstep) w : W₀),
        hstep.le_domain (graphFstL (discreteDiff hcl hstep) w).2⟩ =
      (graphApplyL (discreteDiff hcl hstep) w : W₁) :=
    (congrArg Subtype.val (graphApplyL_eq_apply w).symm).symm
  rw [h1, h2, congrArg Subtype.val (graphApplyL_poincareLiftL _ _ _)]

/-- Domain component of `discretePoincareLiftL ... y` lies in `discreteCoexactSubmodule d V₀`. -/
theorem graphFstL_discretePoincareLiftL_mem [CompleteSpace W₀] [CompleteSpace W₁]
    (hcl : d.IsClosed) (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (y : discreteExactSubmodule d V₀) :
    graphFstL d (discretePoincareLiftL hcl hp hstep hπ y) ∈ discreteCoexactSubmodule d V₀ := by
  have : CompleteSpace V₀ := hstep.isClosed_dom.completeSpace_coe
  have : CompleteSpace V₁ := hstep.isClosed_cod.completeSpace_coe
  have hy_rng : (⟨y.1, discreteExactSubmodule_le_cod hstep y.2⟩ : V₁) ∈
      PaperLib.LinearPMap.range (discreteDiff hcl hstep) := by
    have hy' : y.1 ∈ (PaperLib.LinearPMap.range (discreteDiff hcl hstep)).map V₁.subtype :=
      (discreteExactSubmodule_eq_map hcl hstep) ▸ y.2
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy'
    exact (Subtype.ext (show z.1 = y.1 from hzy) : z = ⟨y.1, _⟩) ▸ hz
  rw [discreteCoexactSubmodule_eq_map hcl hstep]
  exact ⟨_, graphFstL_poincareLiftL_mem_orthogonal_ker
    (isClosed_discreteDiff hcl hstep) (discreteDiff_hasPoincareBound hcl hp hstep hπ)
    ⟨⟨y.1, discreteExactSubmodule_le_cod hstep y.2⟩, hy_rng⟩, rfl⟩

/-- Sharp `W₀`-norm stability bound `‖graphFstL d (R_{k,h} y)‖ ≤ c_P ‖π₀‖ ‖y‖`. -/
theorem norm_graphFstL_discretePoincareLiftL_le [CompleteSpace W₀] [CompleteSpace W₁]
    (hcl : d.IsClosed) (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (y : discreteExactSubmodule d V₀) :
    ‖graphFstL d (discretePoincareLiftL hcl hp hstep hπ y)‖ ≤ c_P * ‖π₀‖ * ‖y.1‖ := by
  have hle := discrete_poincare_norm_le hcl hp hstep hπ
    (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ y)
  rwa [graphApplyL_eq_apply, graphApplyL_discretePoincareLiftL] at hle

/-- Sharp graph-`L²` stability bound `‖R_{k,h} y‖ ≤ √(1 + c_P² ‖π₀‖²) ‖y‖`. -/
theorem norm_discretePoincareLiftL_le [CompleteSpace W₀] [CompleteSpace W₁] (hcl : d.IsClosed)
    (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) (y : discreteExactSubmodule d V₀) :
    ‖discretePoincareLiftL hcl hp hstep hπ y‖ ≤ Real.sqrt (1 + c_P ^ 2 * ‖π₀‖ ^ 2) * ‖y.1‖ := by
  have hle := discrete_poincare_graph_norm_le hcl hp hstep hπ
    (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ y)
  rwa [mkGraphL2_graphFstL, graphApplyL_eq_apply,
    graphApplyL_discretePoincareLiftL] at hle

/-- Uniqueness of the discrete coexact lift `discretePoincareLiftL`. -/
theorem eq_discretePoincareLiftL_of_mem_discreteCoexact [CompleteSpace W₀] [CompleteSpace W₁]
    (hcl : d.IsClosed) (hp : HasPoincareBound d c_P) (hstep : IsDiscreteSubcomplexStep d V₀ V₁)
    (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁) {y : discreteExactSubmodule d V₀}
    {u : graphL2 d} (hu_mem : graphFstL d u ∈ discreteCoexactSubmodule d V₀)
    (hu_app : graphApplyL d u = y.1) : u = discretePoincareLiftL hcl hp hstep hπ y := by
  have hdiff_mem : graphFstL d (u - discretePoincareLiftL hcl hp hstep hπ y) ∈
      discreteCoexactSubmodule d V₀ := by
    rw [map_sub]; exact (discreteCoexactSubmodule d V₀).sub_mem hu_mem
      (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ y)
  have hdiff_app : graphApplyL d (u - discretePoincareLiftL hcl hp hstep hπ y) = 0 := by
    rw [map_sub, hu_app, graphApplyL_discretePoincareLiftL, sub_self]
  have hnorm0 : ‖graphFstL d (u - discretePoincareLiftL hcl hp hstep hπ y)‖ ≤ 0 := by
    have hle := discrete_poincare_norm_le hcl hp hstep hπ hdiff_mem
    rwa [graphApplyL_eq_apply, hdiff_app, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))) hdiff_app)))
end DiscretePoincare

end PaperLib.FiniteElement.HilbertComplex
