/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Topology.Coarse.HigsonFunction
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.CStarAlgebra.Quotient

import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Mapping-Sum Coarse Structures, Roe and Structure $C^*$-Algebras, and Spectral Chopping

Reusable operator-algebraic coarse geometry infrastructure in `CoarseSpace`, proved unconditionally
under standard Lean axioms:
1. **Pullback bornotopy invariance & mapping-sum coarse structures**
   (`PaperLib.CoarseSpace.IsCoarselyClose.comap_eq`, `PaperLib.CoarseSpace.disjointUnionCoarse`,
   `PaperLib.CoarseSpace.disjointUnionCoarse_eq_of_isCoarselyClose`,
   `PaperLib.CoarseSpace.isCoarseEquiv_inr_disjointUnionCoarse`,
   `PaperLib.CoarseSpace.isBornologous_inl_disjointUnionCoarse`).
2. **Equivariant coarse $(X, \Gamma)$-modules and operator predicates**
   (`PaperLib.CoarseSpace.EquivariantCoarseModule`, `.IsNondegenerate`, `.IsAmple`,
   `PaperLib.CoarseSpace.operatorSupport`, `PaperLib.CoarseSpace.HasControlledSupport`,
   `PaperLib.CoarseSpace.IsPseudoLocalOp`, `PaperLib.CoarseSpace.IsLocallyCompactModOp`,
   `PaperLib.CoarseSpace.IsEquivariantOp`).
3. **Structure $C^*$-algebra $D^*(M)$, Roe ideal $C^*(M)$, quotient $Q^*(M)$, and short exactness**
   (`PaperLib.CoarseSpace.structureStarSubalgebra`, `PaperLib.CoarseSpace.StructureAlgebra`,
   `PaperLib.CoarseSpace.roeIdeal`, `PaperLib.CoarseSpace.RoeModAlgebra`,
   `PaperLib.CoarseSpace.StructureQuotient`, `PaperLib.CoarseSpace.roeInclusion`,
   `PaperLib.CoarseSpace.structureQuotientMk`, `PaperLib.CoarseSpace.roe_structure_shortExact`).
4. **Chopping functions and unbounded spectral chopping**
   (`PaperLib.CoarseSpace.IsChoppingFunction`,
   `PaperLib.CoarseSpace.isChoppingFunction_realSignedRatio`,
   `PaperLib.CoarseSpace.choppedOperator`, `PaperLib.CoarseSpace.isSelfAdjoint_choppedOperator`,
   `PaperLib.CoarseSpace.IsAnalyticallyControlled`,
   `PaperLib.CoarseSpace.IsAnalyticallyControlled.quotient_sq_eq_one`,
   `PaperLib.CoarseSpace.nontrivial_structureAlgebra`).

## Main definitions

- `PaperLib.CoarseSpace.disjointUnionCoarse`, `PaperLib.CoarseSpace.smulBCF`,
  `PaperLib.CoarseSpace.EquivariantCoarseModule`, `.IsNondegenerate`, `.IsAmple`
- `PaperLib.CoarseSpace.operatorSupport`, `PaperLib.CoarseSpace.HasControlledSupport`,
  `PaperLib.CoarseSpace.IsPseudoLocalOp`, `PaperLib.CoarseSpace.IsLocallyCompactModOp`,
  `PaperLib.CoarseSpace.IsEquivariantOp`
- `PaperLib.CoarseSpace.structureStarSubalgebra`, `PaperLib.CoarseSpace.StructureAlgebra`,
  `PaperLib.CoarseSpace.roeIdeal`, `PaperLib.CoarseSpace.RoeModAlgebra`,
  `PaperLib.CoarseSpace.StructureQuotient`, `PaperLib.CoarseSpace.roeInclusion`,
  `PaperLib.CoarseSpace.structureQuotientMk`, `PaperLib.CoarseSpace.structureQuotientUnitalMk`
- `PaperLib.CoarseSpace.IsChoppingFunction`,
  `PaperLib.CoarseSpace.IsChoppingFunction.toBoundedBorelFunction`,
  `PaperLib.CoarseSpace.choppedOperator`, `PaperLib.CoarseSpace.IsAnalyticallyControlled`

## Main results

- `PaperLib.CoarseSpace.IsCoarselyClose.comap_eq`,
  `PaperLib.CoarseSpace.disjointUnionCoarse_eq_of_isCoarselyClose`,
  `PaperLib.CoarseSpace.isCoarseEquiv_inr_disjointUnionCoarse`,
  `PaperLib.CoarseSpace.isBornologous_inl_disjointUnionCoarse`
- `PaperLib.CoarseSpace.hasControlledSupport_one`, `PaperLib.CoarseSpace.IsPseudoLocalOp.mul`,
  `PaperLib.CoarseSpace.IsPseudoLocalOp.of_star`,
  `PaperLib.CoarseSpace.isClosed_setOf_isPseudoLocalOp`,
  `PaperLib.CoarseSpace.IsLocallyCompactModOp.mul_left_of_isPseudoLocalOp`,
  `PaperLib.CoarseSpace.IsLocallyCompactModOp.mul_right_of_isPseudoLocalOp`
- `PaperLib.CoarseSpace.StructureAlgebra.isPseudoLocalOp`,
  `PaperLib.CoarseSpace.StructureAlgebra.isEquivariantOp`,
  `PaperLib.CoarseSpace.RoeModAlgebra.isLocallyCompactModOp`,
  `PaperLib.CoarseSpace.RoeModAlgebra.isEquivariantOp`,
  `PaperLib.CoarseSpace.roe_structure_shortExact`,
  `PaperLib.CoarseSpace.nontrivial_structureAlgebra`
- `PaperLib.CoarseSpace.IsChoppingFunction.tendsto_atBot`,
  `PaperLib.CoarseSpace.isChoppingFunction_realSignedRatio`,
  `PaperLib.CoarseSpace.isSelfAdjoint_choppedOperator`,
  `PaperLib.CoarseSpace.IsAnalyticallyControlled.quotient_sq_eq_one`

## References

- N. Higson and J. Roe, *Analytic K-homology*, Oxford University Press, 2000.
- J. Roe, *Coarse cohomology and index theory on complete Riemannian manifolds*,
  Mem. Amer. Math. Soc. 104 (1993), no. 497, doi:10.1090/memo/0497.
- J. Roe, *Lectures on Coarse Geometry*, University Lecture Series 31,
  American Mathematical Society, Providence, RI, 2003, doi:10.1090/ulect/031.
- G. Yu, *The Novikov conjecture for groups with finite asymptotic dimension*,
  Ann. of Math. (2) 147 (1998), no. 2, 325–355, doi:10.2307/121011.
-/

public section

noncomputable section

open BoundedContinuousFunction CoarseSpace Filter Function Set TauCeti Topology
open scoped BoundedContinuousFunction CStarAlgebra InnerProductSpace NNReal SetRel

namespace PaperLib.CoarseSpace

/-! ### 1. Bornotopy invariance of `comap` and mapping-sum coarse structures `X ⊕ Y` -/

section MappingSumCoarse

/-- Coarsely close maps `f₀, f₁ : S → Y` induce identical pullback coarse structures on `S`. -/
theorem IsCoarselyClose.comap_eq {S Y : Type*} [cY : CoarseSpace Y] {f₀ f₁ : S → Y}
    (h : IsCoarselyClose f₀ f₁) :
    comap f₀ cY = comap f₁ cY := by
  have aux : ∀ {g₀ g₁ : S → Y}, IsCoarselyClose g₀ g₁ →
      ∀ E : SetRel S S, @IsControlled S (comap g₀ cY) E → @IsControlled S (comap g₁ cY) E := by
    intro g₀ g₁ hg E hE
    rw [isControlled_comap_iff] at hE ⊢
    refine ((hg.inv.comp hE).comp hg).mono ?_
    rintro _ ⟨⟨s₁, s₂⟩, hs, rfl⟩
    exact ⟨g₀ s₂, ⟨g₀ s₁, ⟨s₁, rfl⟩, ⟨(s₁, s₂), hs, rfl⟩⟩, ⟨s₂, rfl⟩⟩
  exact CoarseSpace.ext fun E ↦ ⟨aux h E, aux h.symm E⟩

/-- The **mapping-sum coarse structure** $\mathcal{E}_{X \sqcup_f Y}$ on `X ⊕ Y` attached to a map
`f : X → Y` into a coarse space `(Y, cY)`, defined as `comap (Sum.elim f id) cY`. -/
@[instance_reducible]
def disjointUnionCoarse {X Y : Type*} (f : X → Y) (cY : CoarseSpace Y) : CoarseSpace (X ⊕ Y) :=
  comap (Sum.elim f _root_.id) cY

/-- Definitional unfolding of `disjointUnionCoarse`. -/
theorem disjointUnionCoarse_def {X Y : Type*} (f : X → Y) (cY : CoarseSpace Y) :
    disjointUnionCoarse f cY = comap (Sum.elim f _root_.id) cY := by rfl

/-- Characterization of controlled entourages in `disjointUnionCoarse f cY`. -/
theorem isControlled_disjointUnionCoarse_iff {X Y : Type*} {f : X → Y} {cY : CoarseSpace Y}
    {E : SetRel (X ⊕ Y) (X ⊕ Y)} :
    @IsControlled (X ⊕ Y) (disjointUnionCoarse f cY) E ↔
      @IsControlled Y cY (Prod.map (Sum.elim f _root_.id) (Sum.elim f _root_.id) '' E) := by
  rfl

/-- **Coarse-closeness invariance of `disjointUnionCoarse`**: coarsely close maps `f₀, f₁ : X → Y`
define identical mapping-sum coarse structures on `X ⊕ Y`. -/
theorem disjointUnionCoarse_eq_of_isCoarselyClose {X Y : Type*} [cY : CoarseSpace Y]
    {f₀ f₁ : X → Y} (h : IsCoarselyClose f₀ f₁) :
    disjointUnionCoarse f₀ cY = disjointUnionCoarse f₁ cY := by
  have hsum : IsCoarselyClose (Sum.elim f₀ (_root_.id : Y → Y))
      (Sum.elim f₁ (_root_.id : Y → Y)) := by
    refine (h.union isControlled_id).mono ?_
    rintro _ ⟨x | y, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr rfl
  exact IsCoarselyClose.comap_eq hsum

/-- For every map `f : X → Y`, the right summand inclusion `Sum.inr : Y → X ⊕ Y` is a coarse
equivalence from `(Y, cY)` onto `(X ⊕ Y, disjointUnionCoarse f cY)`. -/
theorem isCoarseEquiv_inr_disjointUnionCoarse {X Y : Type*} [cY : CoarseSpace Y] (f : X → Y) :
    @IsCoarseEquiv Y (X ⊕ Y) cY (disjointUnionCoarse f cY) Sum.inr := by
  refine ⟨?_, Sum.elim f _root_.id, ?_, ?_, ?_⟩
  · intro E hE
    rw [isControlled_disjointUnionCoarse_iff, ← image_comp]
    have hcomp : (Prod.map (Sum.elim f _root_.id) (Sum.elim f _root_.id) ∘
        Prod.map (Sum.inr : Y → X ⊕ Y) Sum.inr) '' E = E := by
      ext ⟨y₁, y₂⟩; simp
    rwa [hcomp]
  · intro E hE
    exact isControlled_disjointUnionCoarse_iff.mp hE
  · exact IsCoarselyClose.refl _root_.id
  · rw [@isCoarselyClose_def (X ⊕ Y) (X ⊕ Y) (disjointUnionCoarse f cY),
      isControlled_disjointUnionCoarse_iff]
    refine isControlled_id.mono ?_
    rintro _ ⟨_, ⟨x | y, rfl⟩, rfl⟩ <;> rfl

/-- If `f : X → Y` is bornologous, then `Sum.inl : X → X ⊕ Y` is bornologous into
`disjointUnionCoarse f cY`. -/
theorem isBornologous_inl_disjointUnionCoarse {X Y : Type*} [cX : CoarseSpace X]
    [cY : CoarseSpace Y] {f : X → Y} (hf : IsBornologous f) :
    @IsBornologous X (X ⊕ Y) cX (disjointUnionCoarse f cY) Sum.inl := by
  intro E hE
  rw [isControlled_disjointUnionCoarse_iff, ← image_comp]
  have hcomp : Prod.map (Sum.elim f _root_.id) (Sum.elim f _root_.id) ∘
      Prod.map (Sum.inl : X → X ⊕ Y) Sum.inl = Prod.map f f := by
    funext ⟨x₁, x₂⟩; rfl
  rw [hcomp]
  exact hf hE

end MappingSumCoarse

/-! ### 2. Equivariant coarse `(X, Γ)`-modules and operator support / locality predicates -/

section CoarseModules

/-- Translate `φ : X →ᵇ ℂ` by `γ : Γ` via `(γ • φ)(x) = φ(γ⁻¹ • x)` under a continuous group
action. -/
def smulBCF {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (γ : Γ) (φ : X →ᵇ ℂ) : X →ᵇ ℂ :=
  φ.compContinuous ⟨fun x ↦ γ⁻¹ • x, continuous_const_smul γ⁻¹⟩

@[simp]
theorem smulBCF_apply {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousConstSMul Γ X] (γ : Γ) (φ : X →ᵇ ℂ) (x : X) :
    smulBCF γ φ x = φ (γ⁻¹ • x) := by rfl

/-- An **equivariant coarse `(X, Γ)`-module** consists of a complex Hilbert space `H`, an isometric
group action `U : Γ → H ≃ₗᵢ[ℂ] H`, and a unital $*$-representation
`rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)` satisfying `rep (smulBCF γ φ) = U_γ ∘ rep φ ∘ U_γ⁻¹`. -/
structure EquivariantCoarseModule (Γ X : Type*) [Group Γ] [TopologicalSpace X] [CoarseSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] where
  /-- Underlying complex Hilbert space. -/
  H : Type*
  /-- Normed additive group structure on `H`. -/
  [normedAddCommGroup : NormedAddCommGroup H]
  /-- Complex inner product structure on `H`. -/
  [innerProductSpace : InnerProductSpace ℂ H]
  /-- Completeness of `H`. -/
  [completeSpace : CompleteSpace H]
  /-- Unitary group action of `Γ` on `H`. -/
  U : Γ → H ≃ₗᵢ[ℂ] H
  /-- Identity law `U 1 = refl`. -/
  U_one : U 1 = LinearIsometryEquiv.refl ℂ H
  /-- Homomorphism law `U (g₁ * g₂) v = U g₁ (U g₂ v)`. -/
  U_mul : ∀ (g₁ g₂ : Γ) (v : H), U (g₁ * g₂) v = U g₁ (U g₂ v)
  /-- Unital $*$-representation of bounded continuous functions `X →ᵇ ℂ` on `H`. -/
  rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)
  /-- Covariance of `(rep, U)` under the `Γ`-action on `X`. -/
  covariant : ∀ (γ : Γ) (φ : X →ᵇ ℂ),
    rep (smulBCF γ φ) =
      (U γ).toLinearIsometry.toContinuousLinearMap * rep φ *
        (U γ).symm.toLinearIsometry.toContinuousLinearMap

attribute [instance] EquivariantCoarseModule.normedAddCommGroup
attribute [instance] EquivariantCoarseModule.innerProductSpace
attribute [instance] EquivariantCoarseModule.completeSpace

namespace EquivariantCoarseModule

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [CoarseSpace X]
  [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- Nondegeneracy on compactly supported bounded continuous functions: the span of `rep φ v` for
compactly supported `φ : X →ᵇ ℂ` is dense in `M.H`. -/
def IsNondegenerate (M : EquivariantCoarseModule Γ X) : Prop :=
  Dense ((Submodule.span ℂ
    {w : M.H | ∃ (φ : X →ᵇ ℂ) (v : M.H), HasCompactSupport φ ∧ M.rep φ v = w} :
      Submodule ℂ M.H) : Set M.H)

/-- Ampleness: `M` is nondegenerate and no nonzero compactly supported `φ : X →ᵇ ℂ` acts as a
compact operator on `M.H`. -/
def IsAmple (M : EquivariantCoarseModule Γ X) : Prop :=
  M.IsNondegenerate ∧
    ∀ φ : X →ᵇ ℂ, HasCompactSupport φ → IsCompactOperator (M.rep φ) → φ = 0

end EquivariantCoarseModule

/-- **Operator support** $\mathrm{Supp}(T) \subseteq X \times X$ of `T : H →L[ℂ] H` relative to
`rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)`. -/
def operatorSupport {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : SetRel X X :=
  {pq : X × X | ∀ U ∈ 𝓝 pq.1, ∀ V ∈ 𝓝 pq.2,
    ∃ (φ ψ : X →ᵇ ℂ), tsupport φ ⊆ U ∧ tsupport ψ ⊆ V ∧
      (rep φ).comp (T.comp (rep ψ)) ≠ 0}

/-- Membership criterion for `operatorSupport`. -/
theorem mem_operatorSupport_iff {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {T : H →L[ℂ] H} {p q : X} :
    (p, q) ∈ operatorSupport rep T ↔
      ∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q, ∃ (φ ψ : X →ᵇ ℂ),
        tsupport φ ⊆ U ∧ tsupport ψ ⊆ V ∧ (rep φ).comp (T.comp (rep ψ)) ≠ 0 := by rfl

@[simp]
theorem operatorSupport_zero {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    operatorSupport rep (0 : H →L[ℂ] H) = ∅ := by
  ext ⟨p, q⟩
  simp only [mem_operatorSupport_iff, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ne_eq, not_true_eq_false, and_false, exists_false, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, id⟩

/-- `T : H →L[ℂ] H` has **controlled support** (finite propagation in metric coarse spaces) if
`operatorSupport rep T` is a controlled relation in `CoarseSpace X`. -/
def HasControlledSupport {X H : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  IsControlled (operatorSupport rep T)

/-- Definitional unfolding of `HasControlledSupport`. -/
theorem hasControlledSupport_def {X H : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    HasControlledSupport rep T ↔ IsControlled (operatorSupport rep T) := by rfl

@[simp]
theorem hasControlledSupport_zero {X H : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasControlledSupport rep (0 : H →L[ℂ] H) := by
  rw [hasControlledSupport_def, operatorSupport_zero]
  exact isControlled_empty

/-- On a Hausdorff space `X`, the identity operator `1 : H →L[ℂ] H` has support contained in the
diagonal `SetRel.id`, hence has controlled support. -/
theorem hasControlledSupport_one {X H : Type*} [TopologicalSpace X] [T2Space X] [CoarseSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasControlledSupport rep (1 : H →L[ℂ] H) := by
  refine isControlled_id.mono ?_
  rintro ⟨p, q⟩ hpq
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := t2_separation hne
  rcases hpq U (hUo.mem_nhds hpU) V (hVo.mem_nhds hqV) with ⟨φ, ψ, hφU, hψV, hnonzero⟩
  apply hnonzero
  have hmul : φ * ψ = 0 := by
    ext x
    by_cases hxU : x ∈ U
    · have hxV : x ∉ Function.support ψ :=
        fun hx ↦ Set.disjoint_left.mp hdisj hxU (hψV (subset_closure hx))
      simp [Function.notMem_support.mp hxV]
    · have hxU' : x ∉ Function.support φ := fun hx ↦ hxU (hφU (subset_closure hx))
      simp [Function.notMem_support.mp hxU']
  have heq : (rep φ).comp ((1 : H →L[ℂ] H).comp (rep ψ)) = rep (φ * ψ) := by
    rw [map_mul]; rfl
  rw [heq, hmul, map_zero]

/-- `T : H →L[ℂ] H` is **pseudolocal** relative to `rep` if `[rep φ, T]` is compact for every
compactly supported `φ : X →ᵇ ℂ`. -/
def IsPseudoLocalOp {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ φ : X →ᵇ ℂ, HasCompactSupport φ → IsCompactOperator ((rep φ) * T - T * (rep φ))

/-- `T : H →L[ℂ] H` is **locally compact** relative to `rep` if both `(rep φ) * T` and
`T * (rep φ)` are compact operators for every compactly supported `φ : X →ᵇ ℂ`. -/
def IsLocallyCompactModOp {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ φ : X →ᵇ ℂ, HasCompactSupport φ →
    IsCompactOperator ((rep φ) * T) ∧ IsCompactOperator (T * (rep φ))

/-- `T : H →L[ℂ] H` is **`Γ`-equivariant** relative to `U : Γ → H ≃ₗᵢ[ℂ] H` if `U_γ ∘ T = T ∘ U_γ`
for all `γ : Γ`. -/
def IsEquivariantOp {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Γ → H ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  ∀ γ : Γ,
    (U γ).toLinearIsometry.toContinuousLinearMap * T =
      T * (U γ).toLinearIsometry.toContinuousLinearMap

end CoarseModules

/-! ### 3. Algebraic & norm-closure permanence, Structure $C^*$-algebra, and Roe ideal -/

section RoeAndStructureAlgebras

section PseudoLocalPermanence

variable {X H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- The zero operator is pseudolocal. -/
theorem IsPseudoLocalOp.zero : IsPseudoLocalOp rep (0 : H →L[ℂ] H) := fun _ _ ↦ by
  simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H))

/-- The identity operator is pseudolocal. -/
theorem IsPseudoLocalOp.one : IsPseudoLocalOp rep (1 : H →L[ℂ] H) := fun _ _ ↦ by
  simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H))

/-- Scalar multiples of the identity are pseudolocal. -/
theorem IsPseudoLocalOp.of_algebraMap (c : ℂ) :
    IsPseudoLocalOp rep (algebraMap ℂ (H →L[ℂ] H) c) := fun φ _ ↦ by
  have hcomm : rep φ * algebraMap ℂ (H →L[ℂ] H) c -
      algebraMap ℂ (H →L[ℂ] H) c * rep φ = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
  rw [hcomm]
  exact isCompactOperator_zero

/-- Sums of pseudolocal operators are pseudolocal. -/
theorem IsPseudoLocalOp.add {A B : H →L[ℂ] H} (hA : IsPseudoLocalOp rep A)
    (hB : IsPseudoLocalOp rep B) : IsPseudoLocalOp rep (A + B) := fun φ hφ ↦ by
  have heq : rep φ * (A + B) - (A + B) * rep φ =
      (rep φ * A - A * rep φ) + (rep φ * B - B * rep φ) := by noncomm_ring
  rw [heq]
  exact (hA φ hφ).add (hB φ hφ)

/-- Scalar multiples of pseudolocal operators are pseudolocal. -/
theorem IsPseudoLocalOp.smul (c : ℂ) {A : H →L[ℂ] H} (hA : IsPseudoLocalOp rep A) :
    IsPseudoLocalOp rep (c • A) := fun φ hφ ↦ by
  have heq : rep φ * (c • A) - (c • A) * rep φ = c • (rep φ * A - A * rep φ) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [heq]
  exact (hA φ hφ).smul c

/-- Product of pseudolocal operators is pseudolocal via `[φ, A B] = [φ, A] B + A [φ, B]`. -/
theorem IsPseudoLocalOp.mul {A B : H →L[ℂ] H} (hA : IsPseudoLocalOp rep A)
    (hB : IsPseudoLocalOp rep B) : IsPseudoLocalOp rep (A * B) := fun φ hφ ↦ by
  have heq : rep φ * (A * B) - (A * B) * rep φ =
      (rep φ * A - A * rep φ) * B + A * (rep φ * B - B * rep φ) := by noncomm_ring
  rw [heq]
  exact ((hA φ hφ).comp_clm B).add ((hB φ hφ).clm_comp A)

/-- Adjoints of pseudolocal operators are pseudolocal. -/
theorem IsPseudoLocalOp.of_star {A : H →L[ℂ] H} (hA : IsPseudoLocalOp rep A) :
    IsPseudoLocalOp rep (star A) := fun φ hφ ↦ by
  have hφstar : HasCompactSupport (star φ : X →ᵇ ℂ) := by
    have hsupp : Function.support ((star φ : X →ᵇ ℂ) : X → ℂ) = Function.support φ := by
      ext x; simp
    change IsCompact (closure (Function.support ((star φ : X →ᵇ ℂ) : X → ℂ)))
    rw [hsupp]
    exact hφ
  have hadj : star (rep (star φ) * A - A * rep (star φ)) = -(rep φ * star A - star A * rep φ) := by
    rw [star_sub, star_mul, star_mul, ← map_star, star_star]
    abel
  have hc : IsCompactOperator
      ((star (rep (star φ) * A - A * rep (star φ)) : H →L[ℂ] H)) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (hA (star φ) hφstar).adjoint
  have hneg : rep φ * star A - star A * rep φ =
      -star (rep (star φ) * A - A * rep (star φ)) := by
    rw [hadj, neg_neg]
  rw [hneg]
  exact hc.neg

/-- Pseudolocal operators form a norm-closed subset of `H →L[ℂ] H`. -/
theorem isClosed_setOf_isPseudoLocalOp (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed {T : H →L[ℂ] H | IsPseudoLocalOp rep T} := by
  have hset : {T : H →L[ℂ] H | IsPseudoLocalOp rep T} =
      ⋂ (φ : X →ᵇ ℂ) (_ : HasCompactSupport φ),
        (fun T : H →L[ℂ] H ↦ rep φ * T - T * rep φ) ⁻¹'
          {K : H →L[ℂ] H | IsCompactOperator K} := by
    ext T; simp [IsPseudoLocalOp]
  rw [hset]
  refine isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦
    isClosed_setOfPred_isCompactOperator.preimage ?_
  exact (continuous_const_mul (rep φ)).sub (continuous_mul_const (rep φ))

/-- Every locally compact operator is pseudolocal. -/
theorem IsLocallyCompactModOp.isPseudoLocalOp {K : H →L[ℂ] H}
    (hK : IsLocallyCompactModOp rep K) : IsPseudoLocalOp rep K := fun φ hφ ↦
  (hK φ hφ).1.sub (hK φ hφ).2

/-- The zero operator is locally compact relative to `rep`. -/
theorem IsLocallyCompactModOp.zero : IsLocallyCompactModOp rep (0 : H →L[ℂ] H) := fun _ _ ↦
  ⟨by simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H)),
   by simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H))⟩

/-- Sums of locally compact operators are locally compact. -/
theorem IsLocallyCompactModOp.add {K₁ K₂ : H →L[ℂ] H}
    (h₁ : IsLocallyCompactModOp rep K₁) (h₂ : IsLocallyCompactModOp rep K₂) :
    IsLocallyCompactModOp rep (K₁ + K₂) := fun φ hφ ↦ by
  rw [mul_add, add_mul]
  exact ⟨(h₁ φ hφ).1.add (h₂ φ hφ).1, (h₁ φ hφ).2.add (h₂ φ hφ).2⟩

/-- Negations of locally compact operators are locally compact. -/
theorem IsLocallyCompactModOp.neg {K : H →L[ℂ] H} (hK : IsLocallyCompactModOp rep K) :
    IsLocallyCompactModOp rep (-K) := fun φ hφ ↦ by
  rw [mul_neg, neg_mul]
  exact ⟨(hK φ hφ).1.neg, (hK φ hφ).2.neg⟩

/-- Left ideal absorption of locally compact operators by pseudolocal operators. -/
theorem IsLocallyCompactModOp.mul_left_of_isPseudoLocalOp {A K : H →L[ℂ] H}
    (hA : IsPseudoLocalOp rep A) (hK : IsLocallyCompactModOp rep K) :
    IsLocallyCompactModOp rep (A * K) := fun φ hφ ↦ by
  refine ⟨?_, ?_⟩
  · have heq : rep φ * (A * K) = (rep φ * A - A * rep φ) * K + A * (rep φ * K) := by noncomm_ring
    rw [heq]
    exact ((hA φ hφ).comp_clm K).add ((hK φ hφ).1.clm_comp A)
  · rw [mul_assoc]
    exact (hK φ hφ).2.clm_comp A

/-- Right ideal absorption of locally compact operators by pseudolocal operators. -/
theorem IsLocallyCompactModOp.mul_right_of_isPseudoLocalOp {K A : H →L[ℂ] H}
    (hK : IsLocallyCompactModOp rep K) (hA : IsPseudoLocalOp rep A) :
    IsLocallyCompactModOp rep (K * A) := fun φ hφ ↦ by
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc]
    exact (hK φ hφ).1.comp_clm A
  · have heq : (K * A) * rep φ = K * (A * rep φ - rep φ * A) + (K * rep φ) * A := by noncomm_ring
    rw [heq]
    have hcomm : IsCompactOperator (A * rep φ - rep φ * A) := by
      have : A * rep φ - rep φ * A = -(rep φ * A - A * rep φ) := by abel
      rw [this]; exact (hA φ hφ).neg
    exact (hcomm.clm_comp K).add ((hK φ hφ).2.comp_clm A)

/-- Locally compact operators form a norm-closed subset of `H →L[ℂ] H`. -/
theorem isClosed_setOf_isLocallyCompactModOp (rep : (X →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed {K : H →L[ℂ] H | IsLocallyCompactModOp rep K} := by
  have hset : {K : H →L[ℂ] H | IsLocallyCompactModOp rep K} =
      ⋂ (φ : X →ᵇ ℂ) (_ : HasCompactSupport φ),
        ((fun K : H →L[ℂ] H ↦ rep φ * K) ⁻¹' {C : H →L[ℂ] H | IsCompactOperator C}) ∩
          ((fun K : H →L[ℂ] H ↦ K * rep φ) ⁻¹' {C : H →L[ℂ] H | IsCompactOperator C}) := by
    ext K; simp [IsLocallyCompactModOp]
  rw [hset]
  refine isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦
    (isClosed_setOfPred_isCompactOperator.preimage (continuous_const_mul (rep φ))).inter
      (isClosed_setOfPred_isCompactOperator.preimage (continuous_mul_const (rep φ)))

end PseudoLocalPermanence

section EquivariantPermanence

variable {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Γ → H ≃ₗᵢ[ℂ] H}

/-- Scalar multiples of the identity are `Γ`-equivariant. -/
theorem IsEquivariantOp.of_algebraMap (c : ℂ) :
    IsEquivariantOp U (algebraMap ℂ (H →L[ℂ] H) c) := fun γ ↦ by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Sums of `Γ`-equivariant operators are `Γ`-equivariant. -/
theorem IsEquivariantOp.add {A B : H →L[ℂ] H} (hA : IsEquivariantOp U A)
    (hB : IsEquivariantOp U B) : IsEquivariantOp U (A + B) := fun γ ↦ by
  rw [mul_add, add_mul, hA γ, hB γ]

/-- Negations of `Γ`-equivariant operators are `Γ`-equivariant. -/
theorem IsEquivariantOp.neg {A : H →L[ℂ] H} (hA : IsEquivariantOp U A) :
    IsEquivariantOp U (-A) := fun γ ↦ by
  rw [mul_neg, neg_mul, hA γ]

/-- Products of `Γ`-equivariant operators are `Γ`-equivariant. -/
theorem IsEquivariantOp.mul {A B : H →L[ℂ] H} (hA : IsEquivariantOp U A)
    (hB : IsEquivariantOp U B) : IsEquivariantOp U (A * B) := fun γ ↦ by
  rw [← mul_assoc, hA γ, mul_assoc, hB γ, ← mul_assoc]

/-- Adjoints of `Γ`-equivariant operators on a Hilbert space are `Γ`-equivariant. -/
theorem IsEquivariantOp.of_star [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsEquivariantOp U A) :
    IsEquivariantOp U (star A) := fun γ ↦ by
  let u := (U γ).toLinearIsometry.toContinuousLinearMap
  let uInv := (U γ).symm.toLinearIsometry.toContinuousLinearMap
  have hUstar : star u = uInv := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.ext fun v ↦ by
      apply ext_inner_left ℂ; intro w
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪(U γ) w, v⟫_ℂ = ⟪w, (U γ).symm v⟫_ℂ
      rw [← (U γ).inner_map_map w ((U γ).symm v), (U γ).apply_symm_apply]
  have hUInvStar : star uInv = u := by rw [← hUstar, star_star]
  have hmul1 : uInv * u = 1 := ContinuousLinearMap.ext fun v ↦ (U γ).symm_apply_apply v
  have hmul2 : u * uInv = 1 := ContinuousLinearMap.ext fun v ↦ (U γ).apply_symm_apply v
  have hsymm : uInv * A = A * uInv := by
    have hcomm : u * A = A * u := hA γ
    calc uInv * A
        = uInv * (A * (u * uInv)) := by rw [hmul2, mul_one]
      _ = (uInv * (u * A)) * uInv := by rw [← mul_assoc A, ← hcomm]; noncomm_ring
      _ = A * uInv := by rw [← mul_assoc, hmul1, one_mul]
  have hst := (congr_arg Star.star hsymm).symm
  rwa [star_mul, star_mul, hUInvStar] at hst

/-- `Γ`-equivariant operators form a norm-closed subset of `H →L[ℂ] H`. -/
theorem isClosed_setOf_isEquivariantOp [CompleteSpace H] (U : Γ → H ≃ₗᵢ[ℂ] H) :
    IsClosed {T : H →L[ℂ] H | IsEquivariantOp U T} := by
  have hset : {T : H →L[ℂ] H | IsEquivariantOp U T} =
      ⋂ γ : Γ, {T : H →L[ℂ] H |
        (U γ).toLinearIsometry.toContinuousLinearMap * T =
          T * (U γ).toLinearIsometry.toContinuousLinearMap} := by
    ext T; simp [IsEquivariantOp]
  rw [hset]
  exact isClosed_iInter fun γ ↦ isClosed_eq
    (continuous_const_mul _) (continuous_mul_const _)

end EquivariantPermanence

section Algebras

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [CoarseSpace X]
  [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- Generating set of `D^*(M)`: controlled-support, pseudolocal, `Γ`-equivariant operators. -/
def structureGeneratorSet (M : EquivariantCoarseModule Γ X) : Set (M.H →L[ℂ] M.H) :=
  {T | HasControlledSupport M.rep T ∧ IsPseudoLocalOp M.rep T ∧ IsEquivariantOp M.U T}

/-- The unital $*$-subalgebra $D^*(M) \subseteq \mathcal{B}(H)$ defined as the norm closure of the
$*$-algebra generated by `structureGeneratorSet M`. -/
def structureStarSubalgebra (M : EquivariantCoarseModule Γ X) :
    StarSubalgebra ℂ (M.H →L[ℂ] M.H) :=
  (StarAlgebra.adjoin ℂ (structureGeneratorSet M)).topologicalClosure

/-- Norm-closedness of `structureStarSubalgebra M`. -/
instance instIsClosedStructureStarSubalgebra (M : EquivariantCoarseModule Γ X) :
    IsClosed (structureStarSubalgebra M : Set (M.H →L[ℂ] M.H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Carrier of the unital **structure $C^*$-algebra** $D^*(M)$ (automatically a `CStarAlgebra` via
`StarSubalgebra.cstarAlgebra`). -/
abbrev StructureAlgebra (M : EquivariantCoarseModule Γ X) : Type _ :=
  ↥(structureStarSubalgebra M)

/-- Every operator in `StructureAlgebra M` is pseudolocal. -/
theorem StructureAlgebra.isPseudoLocalOp {M : EquivariantCoarseModule Γ X}
    (T : StructureAlgebra M) : IsPseudoLocalOp M.rep T.1 := by
  let P : StarSubalgebra ℂ (M.H →L[ℂ] M.H) :=
    { carrier := {A | IsPseudoLocalOp M.rep A}
      mul_mem' := fun hA hB ↦ hA.mul hB
      one_mem' := IsPseudoLocalOp.one
      add_mem' := fun hA hB ↦ hA.add hB
      zero_mem' := IsPseudoLocalOp.zero
      algebraMap_mem' := IsPseudoLocalOp.of_algebraMap
      star_mem' := fun hA ↦ hA.of_star }
  have hle : structureStarSubalgebra M ≤ P :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le fun _ hA ↦ hA.2.1)
      (isClosed_setOf_isPseudoLocalOp M.rep)
  exact hle T.2

/-- Every operator in `StructureAlgebra M` is `Γ`-equivariant. -/
theorem StructureAlgebra.isEquivariantOp {M : EquivariantCoarseModule Γ X}
    (T : StructureAlgebra M) : IsEquivariantOp M.U T.1 := by
  let P : StarSubalgebra ℂ (M.H →L[ℂ] M.H) :=
    { carrier := {A | IsEquivariantOp M.U A}
      mul_mem' := fun hA hB ↦ hA.mul hB
      one_mem' := by simpa using IsEquivariantOp.of_algebraMap (U := M.U) 1
      add_mem' := fun hA hB ↦ hA.add hB
      zero_mem' := by simpa using IsEquivariantOp.of_algebraMap (U := M.U) 0
      algebraMap_mem' := IsEquivariantOp.of_algebraMap
      star_mem' := fun hA ↦ hA.of_star }
  have hle : structureStarSubalgebra M ≤ P :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le fun _ hA ↦ hA.2.2)
      (isClosed_setOf_isEquivariantOp M.U)
  exact hle T.2

/-- Controlled-support locally compact operators inside `StructureAlgebra M` generating the Roe
ideal. -/
def roeGeneratorSet (M : EquivariantCoarseModule Γ X) : Set (StructureAlgebra M) :=
  {K : StructureAlgebra M | HasControlledSupport M.rep K.1 ∧ IsLocallyCompactModOp M.rep K.1}

/-- Every controlled-support locally compact `Γ`-equivariant operator belongs to
`StructureAlgebra M`. -/
theorem mem_structureStarSubalgebra_of_locallyCompact {M : EquivariantCoarseModule Γ X}
    {K : M.H →L[ℂ] M.H} (hsupp : HasControlledSupport M.rep K)
    (hloc : IsLocallyCompactModOp M.rep K) (heq : IsEquivariantOp M.U K) :
    K ∈ structureStarSubalgebra M :=
  (StarAlgebra.adjoin ℂ (structureGeneratorSet M)).le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ _ ⟨hsupp, hloc.isPseudoLocalOp, heq⟩)

/-- The **Roe ideal** $C^*(M) \trianglelefteq D^*(M)$: the norm-closed two-sided ideal of
`StructureAlgebra M` generated by `roeGeneratorSet M`. -/
def roeIdeal (M : EquivariantCoarseModule Γ X) : TwoSidedIdeal (StructureAlgebra M) :=
  (TwoSidedIdeal.span (roeGeneratorSet M)).topologicalClosure

/-- Norm-closedness of `roeIdeal M`. -/
instance instIsClosedRoeIdeal (M : EquivariantCoarseModule Γ X) :
    IsClosed (roeIdeal M : Set (StructureAlgebra M)) :=
  TwoSidedIdeal.isClosed_topologicalClosure _

/-- Non-unital $*$-subalgebra $C^*(M) \subseteq \mathcal{B}(H)$ obtained as the operator-norm image
of `roeIdeal M` inside `M.H →L[ℂ] M.H`. -/
def roeStarSubalgebra (M : EquivariantCoarseModule Γ X) :
    NonUnitalStarSubalgebra ℂ (M.H →L[ℂ] M.H) where
  carrier := Subtype.val '' (roeIdeal M : Set (StructureAlgebra M))
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, (roeIdeal M).add_mem ha hb, rfl⟩
  zero_mem' := ⟨0, (roeIdeal M).zero_mem, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, _, rfl⟩
    exact ⟨a * b, (roeIdeal M).mul_mem_right a b ha, rfl⟩
  smul_mem' c := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨c • a, (roeIdeal M).smul_mem_of_isClosed c ha, rfl⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, (roeIdeal M).star_mem_of_isClosed ha, rfl⟩

/-- Norm-closedness of `roeStarSubalgebra M` in `M.H →L[ℂ] M.H`. -/
instance instIsClosedRoeStarSubalgebra (M : EquivariantCoarseModule Γ X) :
    IsClosed (roeStarSubalgebra M : Set (M.H →L[ℂ] M.H)) := by
  obtain ⟨F, hF, hFC⟩ := isClosed_induced_iff.mp (instIsClosedRoeIdeal M)
  have heq : (roeStarSubalgebra M : Set (M.H →L[ℂ] M.H)) =
      F ∩ (structureStarSubalgebra M : Set (M.H →L[ℂ] M.H)) := by
    ext T
    change T ∈ Subtype.val '' (roeIdeal M : Set (StructureAlgebra M)) ↔
      T ∈ F ∧ T ∈ structureStarSubalgebra M
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← hFC] at ha
      exact ⟨ha, a.2⟩
    · rintro ⟨hTF, hTS⟩
      exact ⟨⟨T, hTS⟩, hFC ▸ hTF, rfl⟩
  rw [heq]
  exact hF.inter (instIsClosedStructureStarSubalgebra M)

/-- Carrier of the **equivariant Roe $C^*$-algebra** $C^*(M)$ (automatically a
`NonUnitalCStarAlgebra` via `NonUnitalStarSubalgebra.nonUnitalCStarAlgebra`). -/
abbrev RoeModAlgebra (M : EquivariantCoarseModule Γ X) : Type _ :=
  ↥(roeStarSubalgebra M)

/-- Carrier of the **quotient $C^*$-algebra** $Q^*(M) := D^*(M) \mathbin{/\!/} C^*(M)$
(automatically a unital `CStarAlgebra` via `TwoSidedIdeal.Quotient.cstarAlgebra`). -/
abbrev StructureQuotient (M : EquivariantCoarseModule Γ X) : Type _ :=
  StructureAlgebra M ⧸ roeIdeal M

private lemma roeStarSubalgebra_le_structure (M : EquivariantCoarseModule Γ X)
    {T : M.H →L[ℂ] M.H} (hT : T ∈ roeStarSubalgebra M) :
    T ∈ structureStarSubalgebra M := by
  rcases hT with ⟨a, _, rfl⟩
  exact a.2

/-- Canonical injective non-unital $*$-homomorphism $j : C^*(M) \to_{\star na} D^*(M)$. -/
def roeInclusion (M : EquivariantCoarseModule Γ X) :
    RoeModAlgebra M →⋆ₙₐ[ℂ] StructureAlgebra M where
  toFun x := ⟨x.1, roeStarSubalgebra_le_structure M x.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem coe_roeInclusion_apply {M : EquivariantCoarseModule Γ X} (K : RoeModAlgebra M) :
    ((roeInclusion M K : StructureAlgebra M) : M.H →L[ℂ] M.H) = K.1 := by rfl

/-- Every element of `RoeModAlgebra M` is locally compact on `M.H`. -/
theorem RoeModAlgebra.isLocallyCompactModOp {M : EquivariantCoarseModule Γ X}
    (K : RoeModAlgebra M) : IsLocallyCompactModOp M.rep K.1 := by
  let J : TwoSidedIdeal (StructureAlgebra M) :=
    TwoSidedIdeal.mk'
      {T : StructureAlgebra M | IsLocallyCompactModOp M.rep T.1}
      IsLocallyCompactModOp.zero
      (fun {T₁ T₂} h₁ h₂ ↦ h₁.add h₂)
      (fun {T₁} h₁ ↦ h₁.neg)
      (fun {A T} hT ↦ IsLocallyCompactModOp.mul_left_of_isPseudoLocalOp
        (StructureAlgebra.isPseudoLocalOp A) hT)
      (fun {T A} hT ↦ IsLocallyCompactModOp.mul_right_of_isPseudoLocalOp
        hT (StructureAlgebra.isPseudoLocalOp A))
  have hmemJ : ∀ T : StructureAlgebra M, T ∈ J ↔ IsLocallyCompactModOp M.rep T.1 :=
    fun T ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T
  have hJ_closed : IsClosed (J : Set (StructureAlgebra M)) := by
    have hcoe : (J : Set (StructureAlgebra M)) =
        Subtype.val ⁻¹' {T : M.H →L[ℂ] M.H | IsLocallyCompactModOp M.rep T} := by
      ext T; exact hmemJ T
    rw [hcoe]
    exact (isClosed_setOf_isLocallyCompactModOp M.rep).preimage continuous_subtype_val
  have hle : roeIdeal M ≤ J := by
    rw [roeIdeal, TwoSidedIdeal.topologicalClosure_le_iff _ _ hJ_closed, TwoSidedIdeal.span_le]
    intro T hT
    exact (hmemJ T).mpr hT.2
  rcases K.2 with ⟨a, ha, hTa⟩
  rw [← hTa]
  exact (hmemJ a).mp (hle ha)

/-- Every element of `RoeModAlgebra M` is `Γ`-equivariant. -/
theorem RoeModAlgebra.isEquivariantOp {M : EquivariantCoarseModule Γ X}
    (K : RoeModAlgebra M) : IsEquivariantOp M.U K.1 :=
  StructureAlgebra.isEquivariantOp (roeInclusion M K)

/-- Canonical surjective $*$-homomorphism $q : D^*(M) \to_{\star na} Q^*(M)$. -/
def structureQuotientMk (M : EquivariantCoarseModule Γ X) :
    StructureAlgebra M →⋆ₙₐ[ℂ] StructureQuotient M :=
  TwoSidedIdeal.Quotient.mkStarAlgHom (roeIdeal M)

/-- Canonical surjective unital $*$-homomorphism $q : D^*(M) \to_{\star a} Q^*(M)$. -/
def structureQuotientUnitalMk (M : EquivariantCoarseModule Γ X) :
    StructureAlgebra M →⋆ₐ[ℂ] StructureQuotient M :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (roeIdeal M)

@[simp]
theorem structureQuotientMk_one (M : EquivariantCoarseModule Γ X) :
    structureQuotientMk M 1 = 1 := by
  unfold structureQuotientMk
  rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  exact TwoSidedIdeal.Quotient.mk_one (roeIdeal M)

/-- **Short exact sequence $0 \to C^*(M) \to D^*(M) \to Q^*(M) \to 0$**: `roeInclusion M` is
injective, `structureQuotientMk M` is surjective, and `ker(structureQuotientMk M) =
range(roeInclusion M)`, directly matching `CStarAlgebra.NonUnitalK1.indexMap` and
`CStarAlgebra.NonUnitalK0.expMap`. -/
theorem roe_structure_shortExact (M : EquivariantCoarseModule Γ X) :
    Function.Injective (roeInclusion M) ∧
      Function.Surjective (structureQuotientMk M) ∧
      ∀ x : StructureAlgebra M,
        structureQuotientMk M x = 0 ↔ x ∈ Set.range (roeInclusion M) := by
  refine ⟨fun x₁ x₂ h ↦ Subtype.ext (congr_arg (fun a : StructureAlgebra M ↦ a.1) h),
    TwoSidedIdeal.Quotient.mkStarAlgHom_surjective (roeIdeal M), fun x ↦ ?_⟩
  unfold structureQuotientMk
  rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    exact ⟨⟨x.1, ⟨x, hx, rfl⟩⟩, Subtype.ext rfl⟩
  · rintro ⟨K, hKx⟩
    rcases K.2 with ⟨a, ha, hKa⟩
    have hxa : x = a := Subtype.ext (by
      have hv : K.1 = x.1 := congr_arg (fun b : StructureAlgebra M ↦ b.1) hKx
      exact hv.symm.trans hKa.symm)
    exact hxa ▸ ha

/-- Whenever the Hilbert space `M.H` is nontrivial, `StructureAlgebra M` is nontrivial. -/
theorem nontrivial_structureAlgebra {M : EquivariantCoarseModule Γ X} [Nontrivial M.H] :
    Nontrivial (StructureAlgebra M) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M.H)
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h1 : ((1 : StructureAlgebra M) : M.H →L[ℂ] M.H) v =
      ((0 : StructureAlgebra M) : M.H →L[ℂ] M.H) v :=
    congr_arg (fun T : StructureAlgebra M ↦ (T : M.H →L[ℂ] M.H) v) h
  exact hv (h1 : v = 0)

end Algebras

end RoeAndStructureAlgebras

/-! ### 4. Chopping functions and unbounded spectral chopping -/

section ChoppingAndControl

/-- A real function `χ : ℝ → ℝ` is a **chopping function** if it is continuous, odd, bounded, and
tends to `1` at `+∞`. -/
structure IsChoppingFunction (χ : ℝ → ℝ) : Prop where
  /-- Continuity of `χ`. -/
  continuous_fun : Continuous χ
  /-- Oddness `χ (-t) = -χ t`. -/
  odd_fun : ∀ t : ℝ, χ (-t) = -χ t
  /-- Uniform boundedness on `ℝ`. -/
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |χ t| ≤ C
  /-- Limit `1` at `+∞`. -/
  tendsto_atTop : Tendsto χ atTop (𝓝 1)

namespace IsChoppingFunction

/-- Every chopping function tends to `-1` at `-∞`. -/
theorem tendsto_atBot {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ) :
    Tendsto χ atBot (𝓝 (-1)) := by
  have heq : χ = fun t ↦ -χ (-t) := funext fun t ↦ by rw [hχ.odd_fun, neg_neg]
  rw [heq]
  simpa using (hχ.tendsto_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Lift a chopping function `χ : ℝ → ℝ` to a real-valued element of `BoundedBorelFunction ℝ`. -/
def toBoundedBorelFunction {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun t : ℝ ↦ (χ t : ℂ))
    (Complex.continuous_ofReal.comp hχ.continuous_fun).measurable
    (let ⟨C, hC0, hC⟩ := hχ.bounded
     ⟨C, hC0, fun t ↦ by simpa [Complex.norm_real] using hC t⟩)

@[simp]
theorem star_toBoundedBorelFunction {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ) :
    star hχ.toBoundedBorelFunction = hχ.toBoundedBorelFunction := by
  ext t
  simp [toBoundedBorelFunction]

end IsChoppingFunction

/-- The canonical signed ratio `t ↦ t / (1 + |t|)` (`CoarseSpace.realSignedRatio`) is a chopping
function. -/
theorem isChoppingFunction_realSignedRatio :
    IsChoppingFunction (realSignedRatio : ℝ → ℝ) :=
  { continuous_fun := realSignedRatio.continuous
    odd_fun := realSignedRatio_neg
    bounded := ⟨‖realSignedRatio‖, norm_nonneg _, fun t ↦ by
      rw [← Real.norm_eq_abs]
      exact realSignedRatio.norm_coe_le_norm t⟩
    tendsto_atTop := tendsto_realSignedRatio_atTop }

/-- **Spectrally chopped operator** $\chi(D) \in \mathcal{B}(H)$ of an unbounded self-adjoint
operator `D : H →ₗ.[ℂ] H` via the projection-valued spectral measure `D.realSpectralPVM hD`. -/
def choppedOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (hD : _root_.IsSelfAdjoint D) {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ) :
    H →L[ℂ] H :=
  (D.realSpectralPVM hD).integral hχ.toBoundedBorelFunction

/-- Because `χ` is real-valued, `choppedOperator D hD hχ` is self-adjoint in `H →L[ℂ] H`. -/
theorem isSelfAdjoint_choppedOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : H →ₗ.[ℂ] H) (hD : _root_.IsSelfAdjoint D) {χ : ℝ → ℝ}
    (hχ : IsChoppingFunction χ) :
    _root_.IsSelfAdjoint (choppedOperator D hD hχ) := by
  unfold choppedOperator
  change star ((D.realSpectralPVM hD).integral hχ.toBoundedBorelFunction) = _
  rw [← map_star, hχ.star_toBoundedBorelFunction]

/-- An unbounded self-adjoint operator `D : M.H →ₗ.[ℂ] M.H` is **analytically controlled** over an
equivariant coarse module `M` if for every chopping function `χ`, we have `χ(D) ∈ D^*(M)` and
`χ(D)^2 - 1 ∈ C^*(M)`. -/
structure IsAnalyticallyControlled {Γ X : Type*} [Group Γ] [TopologicalSpace X] [CoarseSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] (M : EquivariantCoarseModule Γ X)
    (D : M.H →ₗ.[ℂ] M.H) (hD : _root_.IsSelfAdjoint D) : Prop where
  /-- Membership of `χ(D)` in `structureStarSubalgebra M`. -/
  mem_structure : ∀ {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ),
    choppedOperator D hD hχ ∈ structureStarSubalgebra M
  /-- Membership of `χ(D)^2 - 1` in `roeIdeal M`. -/
  sq_sub_one_mem_roe : ∀ {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ),
    (⟨choppedOperator D hD hχ, mem_structure hχ⟩ : StructureAlgebra M) ^ 2 - 1 ∈ roeIdeal M

/-- Under `IsAnalyticallyControlled`, `structureQuotientMk M ⟨χ(D), ...⟩` is an involution
(`q(χ(D))^2 = 1`) in the quotient $C^*$-algebra `StructureQuotient M`. -/
theorem IsAnalyticallyControlled.quotient_sq_eq_one {Γ X : Type*} [Group Γ] [TopologicalSpace X]
    [CoarseSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    {M : EquivariantCoarseModule Γ X} {D : M.H →ₗ.[ℂ] M.H} {hD : _root_.IsSelfAdjoint D}
    (hctrl : IsAnalyticallyControlled M D hD) {χ : ℝ → ℝ} (hχ : IsChoppingFunction χ) :
    (structureQuotientMk M ⟨choppedOperator D hD hχ, hctrl.mem_structure hχ⟩) ^ 2 = 1 := by
  have hmem := hctrl.sq_sub_one_mem_roe hχ
  have hzero : structureQuotientMk M
      ((⟨choppedOperator D hD hχ, hctrl.mem_structure hχ⟩ : StructureAlgebra M) ^ 2 - 1) = 0 := by
    unfold structureQuotientMk
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
    exact (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, sq, map_mul, ← sq, structureQuotientMk_one, sub_eq_zero] at hzero
  exact hzero

end ChoppingAndControl

end PaperLib.CoarseSpace
