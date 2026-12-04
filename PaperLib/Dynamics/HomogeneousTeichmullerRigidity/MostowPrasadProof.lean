/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FiniteIndexHolonomy
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FurstenbergBoundary
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.FiniteVolume

/-!
# Proof Assembly for Mostow–Prasad Strong Rigidity

This module assembles the four pillars of the Besson–Courtois–Gallot / Furstenberg / Margulis
proof of Mostow–Prasad strong rigidity into a complete proof under standard Lean axioms of
`TauCeti.mostowPrasad_strongRigidity_proof`:

1. **Killing–Hopf uniformization & finite-index orientation-preserving reduction**
   (`HyperbolicCovering`, `HyperbolicUniformization`, `FiniteIndexHolonomy`): lifts
   `φ : π₁(M₁, x₁) ≃* π₁(M₂, x₂)` to a holonomy isomorphism `ψ : Γ₁ ≃* Γ₂` in `O⁺(n, 1)`
   (`n ≥ 3`), and passes to normal index-`≤ 4` orientation-preserving lattices `Λ₁, Λ₂ ≤ SO⁺(n, 1)`
   intertwined by `ψ₀ : Λ₁ ≃* Λ₂`.
2. **Furstenberg equivariant boundary maps & trivial lattice centralizer** (`FurstenbergBoundary`):
   produces measurable, atomless, a.e. `ψ₀`- and `ψ₀⁻¹`-equivariant boundary maps
   `f, g : Sⁿ⁻¹ → Sⁿ⁻¹`.
3. **Margulis thick–thin decomposition & properness** (`CuspProperness`, `FiniteIndexHolonomy`):
   establishes properness of the descended BCG maps `F̄, Ḡ` and geodesic homotopies `id ≃ F̄ ∘ Ḡ`,
   `id ≃ Ḡ ∘ F̄`, giving surjectivity of both `F̄` and `Ḡ` via homological degree
   (`VolumeRigidity`).
4. **BCG Jacobian rigidity, normality extension, & uniqueness** (`VolumeRigidity`,
   `FurstenbergBoundary`, `HyperbolicUniformization`): forces `bcgMapUpperHalfSpace f` to be a
   global Lorentz isometry `h ∈ O⁺(n, 1)` intertwining `Λ₁` and `Λ₂`; extends conjugation to all of
   `Γ₁` via `Λ₁ ◁ Γ₁` and `trivial_centralizer_of_lattice`; descends `h` to a smooth hyperbolic
   isometry `Φ : HyperbolicMetric.IsometryBetween g₁ g₂` inducing `φ`; and proves uniqueness of `Φ`
   via `exists_lorentzLift_of_inducesFundamentalGroupIso` and `trivial_centralizer_of_lattice`.
-/

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

universe uE₁ uH₁ uM₁ uE₂ uH₂ uM₂

namespace TauCeti

/-- Complete proof under standard Lean axioms of **Mostow–Prasad Strong Rigidity** for complete
finite-volume
connected boundaryless hyperbolic manifolds of equal real dimension `≥ 3`. -/
theorem mostowPrasad_strongRigidity_proof
    {E₁ : Type uE₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁]
    {H₁ : Type uH₁} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type uM₁} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
    [LindelofSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂]
    {H₂ : Type uH₂} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type uM₂} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂]
    [LindelofSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    (hdim : 3 ≤ Module.finrank ℝ E₁) (heq : Module.finrank ℝ E₂ = Module.finrank ℝ E₁)
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁))
    (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (hfin₁ : g₁.HasFiniteVolume) (hfin₂ : g₂.HasFiniteVolume)
    (x₁ : M₁) (x₂ : M₂) (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂) :
    ∃! Φ : HyperbolicMetric.IsometryBetween g₁ g₂,
      HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  set d : ℕ := Module.finrank ℝ E₁ - 1
  have hd : 2 ≤ d := by omega
  let Euc := EuclideanSpace ℝ (Fin d)
  let ModV := WithLp 2 (Euc × ℝ)
  have hdim₁ : Module.finrank ℝ ModV = Module.finrank ℝ E₁ := by
    rw [finrank_withLp_euc d]; omega
  have hdim₂ : Module.finrank ℝ ModV = Module.finrank ℝ E₂ := by
    rw [heq]; exact hdim₁
  have hdimEuc : 1 ≤ Module.finrank ℝ Euc := by
    rw [finrank_euclideanSpace_fin]; omega
  let _ : MeasurableSpace (UpperHalfSpace Euc) := borel (UpperHalfSpace Euc)
  have _ : BorelSpace (UpperHalfSpace Euc) := ⟨rfl⟩
  let _ : MeasurableSpace (SpecialOrthochronousLorentz ModV) :=
    borel (SpecialOrthochronousLorentz ModV)
  have _ : BorelSpace (SpecialOrthochronousLorentz ModV) := ⟨rfl⟩
  let Γ₁ := holonomySubgroup (E' := Euc) g₁ x₁ hdim₁
  let Γ₂ := holonomySubgroup (E' := Euc) g₂ x₂ hdim₂
  let ρ₁ : FundamentalGroup M₁ x₁ ≃* Γ₁ := holonomyEquiv (E' := Euc) g₁ x₁ hdim₁
  let ρ₂ : FundamentalGroup M₂ x₂ ≃* Γ₂ := holonomyEquiv (E' := Euc) g₂ x₂ hdim₂
  let ψ : Γ₁ ≃* Γ₂ := (ρ₁.symm.trans φ).trans ρ₂
  let Λ₁ : Subgroup (SpecialOrthochronousLorentz ModV) := commonSpecialLeft ψ
  let Λ₂ : Subgroup (SpecialOrthochronousLorentz ModV) := commonSpecialRight ψ
  let ψ₀ : Λ₁ ≃* Λ₂ := commonSpecialEquiv ψ
  have hΛ₁_le : subgroupSOToO Λ₁ ≤ Γ₁ := subgroupSOToO_commonSpecialLeft_le ψ
  have hΛ₂_le : subgroupSOToO Λ₂ ≤ Γ₂ := subgroupSOToO_commonSpecialLeft_le ψ.symm
  have hidx₁ : Finite (Γ₁ ⧸ (subgroupSOToO Λ₁).subgroupOf Γ₁) :=
    finite_quotient_commonSpecialLeft ψ
  have hidx₂ : Finite (Γ₂ ⧸ (subgroupSOToO Λ₂).subgroupOf Γ₂) :=
    finite_quotient_commonSpecialRight ψ
  have _ : DiscreteTopology Λ₁ := discreteTopology_of_le_holonomy g₁ x₁ hdim₁ hΛ₁_le
  have _ : DiscreteTopology Λ₂ := discreteTopology_of_le_holonomy g₂ x₂ hdim₂ hΛ₂_le
  have _ : IsCancelSMul Λ₁ (UpperHalfSpace Euc) := isCancelSMul_of_le_holonomy g₁ x₁ hdim₁ hΛ₁_le
  have _ : IsCancelSMul Λ₂ (UpperHalfSpace Euc) := isCancelSMul_of_le_holonomy g₂ x₂ hdim₂ hΛ₂_le
  let _ : MeasurableSpace (HyperbolicQuotient Λ₁) := borel (HyperbolicQuotient Λ₁)
  have _ : BorelSpace (HyperbolicQuotient Λ₁) := ⟨rfl⟩
  let _ : MeasurableSpace (HyperbolicQuotient Λ₂) := borel (HyperbolicQuotient Λ₂)
  have _ : BorelSpace (HyperbolicQuotient Λ₂) := ⟨rfl⟩
  have _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Λ₁)) :=
    isFiniteMeasure_hyperbolicQuotient_of_finiteIndex g₁ hfin₁ x₁ hdim₁ hΛ₁_le hidx₁
  have hΛ₁_tf : IsTorsionFree (subgroupSOToO Λ₁) :=
    isTorsionFree_of_le_holonomy g₁ x₁ hdim₁ hΛ₁_le
  have hΛ₂_tf : IsTorsionFree (subgroupSOToO Λ₂) :=
    isTorsionFree_of_le_holonomy g₂ x₂ hdim₂ hΛ₂_le
  have hΛ₁_vol : HasFiniteCovolume (subgroupSOToO Λ₁) :=
    hasFiniteCovolume_of_finiteIndex g₁ hfin₁ x₁ hdim₁ hΛ₁_le hidx₁
  have hΛ₂_vol : HasFiniteCovolume (subgroupSOToO Λ₂) :=
    hasFiniteCovolume_of_finiteIndex g₂ hfin₂ x₂ hdim₂ hΛ₂_le hidx₂
  have hlat₁ : Λ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := Euc)) :=
    isMeasureLattice_of_finiteIndex g₁ hfin₁ x₁ hdim₁ hΛ₁_le hidx₁
  have hlat₂ : Λ₂.IsMeasureLattice (specialLorentzHaarMeasure (E' := Euc)) :=
    isMeasureLattice_of_finiteIndex g₂ hfin₂ x₂ hdim₂ hΛ₂_le hidx₂
  have hfree₁ : ∀ γ : Λ₁, γ ≠ 1 → ∀ x : hyperboloid ModV, γ.1.1 • x ≠ x := fun γ hne x hfix ↦ by
    have hfixU : lorentzToUpperHalfSpaceIsom γ.1.1 (hyperboloidToUpperHalfSpace x) =
        hyperboloidToUpperHalfSpace x := by
      rw [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, hfix]
    exact hne (Subtype.ext (Subtype.ext
      (holonomySubgroup_free_action g₁ x₁ hdim₁ (hΛ₁_le ⟨γ.1, γ.2, rfl⟩) hfixU)))
  have hfree₂ : ∀ γ : Λ₂, γ ≠ 1 → ∀ x : hyperboloid ModV, γ.1.1 • x ≠ x := fun γ hne x hfix ↦ by
    have hfixU : lorentzToUpperHalfSpaceIsom γ.1.1 (hyperboloidToUpperHalfSpace x) =
        hyperboloidToUpperHalfSpace x := by
      rw [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, hfix]
    exact hne (Subtype.ext (Subtype.ext
      (holonomySubgroup_free_action g₂ x₂ hdim₂ (hΛ₂_le ⟨γ.1, γ.2, rfl⟩) hfixU)))
  -- Step 1: Equivariant atomless Furstenberg boundary maps in both directions.
  obtain ⟨f, hf, hf_equiv, hf_atomless⟩ :=
    exists_equivariant_boundary_map hdimEuc Λ₁ Λ₂ hfree₂ hlat₁ hlat₂ ψ₀
  obtain ⟨g, hg, hg_equiv, hg_atomless⟩ :=
    exists_equivariant_boundary_map hdimEuc Λ₂ Λ₁ hfree₁ hlat₂ hlat₁ ψ₀.symm
  -- Step 2: Proper homotopy + BCG rigidity produces `h ∈ O⁺(ModV)` intertwining `Λ₁` and `Λ₂`.
  obtain ⟨h, hh_Λ⟩ := exists_lorentzConj_of_boundaryMaps hd hΛ₁_tf hΛ₂_tf hΛ₁_vol hΛ₂_vol ψ₀
    hf hg hf_atomless hg_atomless hf_equiv hg_equiv
  -- Step 3: Extend conjugation from the normal finite-index subgroup `Λ₁` to all of `Γ₁`.
  have hh_Γ : ∀ α : Γ₁, h * α.1 * h⁻¹ = (ψ α).1 := fun α ↦ by
    let c : OrthochronousLorentz ModV := (ψ α).1⁻¹ * (h * α.1 * h⁻¹)
    have hc_comm : ∀ μ : Λ₂, c * μ.1.1 = μ.1.1 * c := fun μ ↦ by
      let γ : Λ₁ := ψ₀.symm μ
      have hγ_conj : h * γ.1.1 * h⁻¹ = μ.1.1 := by
        rw [hh_Λ γ]; exact congrArg (fun x : Λ₂ ↦ x.1.1) (ψ₀.apply_symm_apply μ)
      obtain ⟨γ', hγ'₁, hγ'₂⟩ := commonSpecialLeft_conj_equiv ψ α γ
      have hψγ : (ψ₀ γ).1.1 = μ.1.1 :=
        congrArg (fun x : Λ₂ ↦ x.1.1) (ψ₀.apply_symm_apply μ)
      have hconj_eq : (h * α.1 * h⁻¹) * μ.1.1 * (h * α.1 * h⁻¹)⁻¹ =
          (ψ α).1 * μ.1.1 * (ψ α).1⁻¹ := by
        calc (h * α.1 * h⁻¹) * μ.1.1 * (h * α.1 * h⁻¹)⁻¹
            = (h * α.1 * h⁻¹) * (h * γ.1.1 * h⁻¹) * (h * α.1 * h⁻¹)⁻¹ := by rw [hγ_conj]
          _ = h * (α.1 * γ.1.1 * α.1⁻¹) * h⁻¹ := by group
          _ = h * γ'.1.1 * h⁻¹ := by rw [hγ'₁]
          _ = (ψ₀ γ').1.1 := hh_Λ γ'
          _ = (ψ α).1 * (ψ₀ γ).1.1 * (ψ α).1⁻¹ := hγ'₂
          _ = (ψ α).1 * μ.1.1 * (ψ α).1⁻¹ := by rw [hψγ]
      have h1 : (ψ α).1⁻¹ * ((h * α.1 * h⁻¹) * μ.1.1 * (h * α.1 * h⁻¹)⁻¹) * (ψ α).1 = μ.1.1 := by
        rw [hconj_eq]; group
      have h2 : c * μ.1.1 * c⁻¹ = μ.1.1 := by
        have heq : c * μ.1.1 * c⁻¹ =
            (ψ α).1⁻¹ * ((h * α.1 * h⁻¹) * μ.1.1 * (h * α.1 * h⁻¹)⁻¹) * (ψ α).1 := by
          dsimp only [c]; group
        rw [heq, h1]
      calc c * μ.1.1 = (c * μ.1.1 * c⁻¹) * c := by group
        _ = μ.1.1 * c := by rw [h2]
    have hc1 : c = 1 := trivial_centralizer_of_lattice hdimEuc Λ₂ hfree₂ hlat₂ c hc_comm
    have hinv : (ψ α).1⁻¹ * (h * α.1 * h⁻¹) = 1 := hc1
    calc h * α.1 * h⁻¹ = (ψ α).1 * ((ψ α).1⁻¹ * (h * α.1 * h⁻¹)) := by group
      _ = (ψ α).1 := by rw [hinv, mul_one]
  have hconj : ∀ β : FundamentalGroup M₁ x₁,
      h * (holonomyEquiv (E' := Euc) g₁ x₁ hdim₁ β).1 * h⁻¹ =
        (holonomyEquiv (E' := Euc) g₂ x₂ hdim₂ (φ β)).1 := fun β ↦ by
    simpa [ψ, ρ₁, ρ₂] using hh_Γ (ρ₁ β)
  -- Step 4: Existence via equivariant descent, and uniqueness via lifting + trivial centralizer.
  refine ⟨descendIsometryOfLorentzConj g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj,
    inducesFundamentalGroupIso_descendIsometryOfLorentzConj g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj,
    fun Ψ hΨ ↦ ?_⟩
  obtain ⟨h', hh'_lift, hh'_conj⟩ :=
    exists_lorentzLift_of_inducesFundamentalGroupIso g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ Ψ hΨ
  let c : OrthochronousLorentz ModV := h⁻¹ * h'
  have hc_comm : ∀ γ : Λ₁, c * γ.1.1 = γ.1.1 * c := fun γ ↦ by
    let β : FundamentalGroup M₁ x₁ := ρ₁.symm ⟨γ.1.1, hΛ₁_le ⟨γ.1, γ.2, rfl⟩⟩
    have hβ : (ρ₁ β).1 = γ.1.1 :=
      congrArg Subtype.val (ρ₁.apply_symm_apply ⟨γ.1.1, hΛ₁_le ⟨γ.1, γ.2, rfl⟩⟩)
    have h1 : h * γ.1.1 * h⁻¹ = (ρ₂ (φ β)).1 := by rw [← hβ]; exact hconj β
    have h2 : h' * γ.1.1 * h'⁻¹ = (ρ₂ (φ β)).1 := by rw [← hβ]; exact hh'_conj β
    have h3 : h⁻¹ * (h' * γ.1.1 * h'⁻¹) * h = γ.1.1 := by rw [h2.trans h1.symm]; group
    have h4 : c * γ.1.1 * c⁻¹ = γ.1.1 := by
      have heq : c * γ.1.1 * c⁻¹ = h⁻¹ * (h' * γ.1.1 * h'⁻¹) * h := by dsimp only [c]; group
      rw [heq, h3]
    calc c * γ.1.1 = (c * γ.1.1 * c⁻¹) * c := by group
      _ = γ.1.1 * c := by rw [h4]
  have hc1 : c = 1 := trivial_centralizer_of_lattice hdimEuc Λ₁ hfree₁ hlat₁ c hc_comm
  have hh'_eq : h' = h := by
    calc h' = h * (h⁻¹ * h') := by group
      _ = h := by rw [show h⁻¹ * h' = 1 from hc1, mul_one]
  apply RiemannianIsometry.ext
  intro x
  obtain ⟨q, rfl⟩ := surjective_hyperbolicUniversalCover (E' := Euc) g₁ x₁ hdim₁ x
  rw [hh'_lift q, hh'_eq, descendIsometryOfLorentzConj_comp]

end TauCeti
end
