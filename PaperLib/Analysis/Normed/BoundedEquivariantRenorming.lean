module

public import PaperLib.Analysis.NormedSpace.SuperReflexive
public import Mathlib.RepresentationTheory.Continuous.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Bounded Equivariant Renorming of Super-Reflexive Spaces

This module extends the equivariant uniformly convex renorming theory of
`PaperLib.Analysis.NormedSpace.SuperReflexive` from isometric group actions to uniformly
bounded continuous representations. It provides scalar-restriction and isometric-action
constructors together with uniform boundedness API on `ContRepresentation`, constructs the
`G`-invariant orbit-supremum renorming for any uniformly bounded continuous real group
representation on a super-reflexive space, and includes positive non-isometric and negative
unbounded witnesses.

## Main declarations

* `ContRepresentation.restrictScalars`, `ContRepresentation.restrictScalars_def`,
  `ContRepresentation.restrictScalars_apply`, `ContRepresentation.restrictScalars_apply_apply`:
  restriction of scalars for continuous representations.
* `ContRepresentation.ofLinearIsometryEquivHom`,
  `ContRepresentation.ofLinearIsometryEquivHom_def`,
  `ContRepresentation.ofLinearIsometryEquivHom_apply`,
  `ContRepresentation.ofLinearIsometryEquivHom_apply_apply`: continuous representations induced by
  homomorphisms into `E ≃ₗᵢ[𝕜] E`.
* `ContRepresentation.IsUniformlyBounded`, `ContRepresentation.isUniformlyBounded_def`,
  `ContRepresentation.isUniformlyBounded_iff`, `ContRepresentation.isUniformlyBounded_iff_pos`,
  `ContRepresentation.isUniformlyBounded_iff_forall_norm_le`,
  `ContRepresentation.IsUniformlyBounded.exists_opNorm_le_pos`,
  `ContRepresentation.IsUniformlyBounded.restrict`, `ContRepresentation.IsUniformlyBounded.congr`,
  `ContRepresentation.isUniformlyBounded_congr`,
  `ContRepresentation.IsUniformlyBounded.restrictScalars`,
  `ContRepresentation.isUniformlyBounded_trivial`,
  `ContRepresentation.isUniformlyBounded_ofLinearIsometryEquivHom`: uniform boundedness predicate
  and closure properties.
* `NormedSpace.IsSuperReflexive.exists_invariant_uniformConvex_equiv_of_bounded`,
  `NormedSpace.IsSuperReflexive.exists_invariant_complete_uniformConvex_equiv_of_bounded`:
  equivariant uniformly convex (and complete) renorming for uniformly bounded continuous
  representations of groups on super-reflexive real normed spaces.
* `ContRepresentation.exists_isUniformlyBounded_not_isometric`,
  `ContRepresentation.dyadicScaling`, `ContRepresentation.not_isUniformlyBounded_dyadicScaling`,
  `ContRepresentation.exists_not_isUniformlyBounded`: positive non-isometric and negative
  unbounded witnesses.
-/

public section

namespace ContRepresentation

section Constructors

/-- Restriction of scalars for a continuous representation along compatible scalar
multiplications. -/
def restrictScalars (𝕜 : Type*) {𝕜' G E : Type*} [Ring 𝕜] [Ring 𝕜'] [Monoid G]
    [AddCommGroup E] [Module 𝕜 E] [Module 𝕜' E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LinearMap.CompatibleSMul E E 𝕜 𝕜'] (π : ContRepresentation 𝕜' G E) :
    ContRepresentation 𝕜 G E :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (π g).restrictScalars 𝕜
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp }

/-- Definitional unfolding of `ContRepresentation.restrictScalars`. -/
theorem restrictScalars_def (𝕜 : Type*) {𝕜' G E : Type*} [Ring 𝕜] [Ring 𝕜'] [Monoid G]
    [AddCommGroup E] [Module 𝕜 E] [Module 𝕜' E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LinearMap.CompatibleSMul E E 𝕜 𝕜'] (π : ContRepresentation 𝕜' G E) :
    π.restrictScalars 𝕜 =
      ContRepresentation.ofMonoidHom
        { toFun := fun g ↦ (π g).restrictScalars 𝕜
          map_one' := by ext x; simp
          map_mul' := fun g h ↦ by ext x; simp } := by
  rfl

/-- Evaluation of `ContRepresentation.restrictScalars` at a group element. -/
theorem restrictScalars_apply (𝕜 : Type*) {𝕜' G E : Type*} [Ring 𝕜] [Ring 𝕜'] [Monoid G]
    [AddCommGroup E] [Module 𝕜 E] [Module 𝕜' E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LinearMap.CompatibleSMul E E 𝕜 𝕜'] (π : ContRepresentation 𝕜' G E) (g : G) :
    π.restrictScalars 𝕜 g = (π g).restrictScalars 𝕜 := by
  rfl

/-- Pointwise evaluation of `ContRepresentation.restrictScalars`. -/
@[simp]
theorem restrictScalars_apply_apply (𝕜 : Type*) {𝕜' G E : Type*} [Ring 𝕜] [Ring 𝕜'] [Monoid G]
    [AddCommGroup E] [Module 𝕜 E] [Module 𝕜' E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LinearMap.CompatibleSMul E E 𝕜 𝕜'] (π : ContRepresentation 𝕜' G E) (g : G) (x : E) :
    π.restrictScalars 𝕜 g x = π g x := by
  rfl

/-- Continuous representation induced by a monoid homomorphism into `E ≃ₗᵢ[𝕜] E`. -/
def ofLinearIsometryEquivHom {𝕜 G E : Type*} [Ring 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) :
    ContRepresentation 𝕜 G E :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (ρ g).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp }

/-- Definitional unfolding of `ContRepresentation.ofLinearIsometryEquivHom`. -/
theorem ofLinearIsometryEquivHom_def {𝕜 G E : Type*} [Ring 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) :
    ofLinearIsometryEquivHom ρ =
      ContRepresentation.ofMonoidHom
        { toFun := fun g ↦ (ρ g).toContinuousLinearEquiv.toContinuousLinearMap
          map_one' := by ext x; simp
          map_mul' := fun g h ↦ by ext x; simp } := by
  rfl

/-- Evaluation of `ContRepresentation.ofLinearIsometryEquivHom` at a monoid element. -/
theorem ofLinearIsometryEquivHom_apply {𝕜 G E : Type*} [Ring 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) (g : G) :
    ofLinearIsometryEquivHom ρ g = (ρ g).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation of `ContRepresentation.ofLinearIsometryEquivHom`. -/
@[simp]
theorem ofLinearIsometryEquivHom_apply_apply {𝕜 G E : Type*} [Ring 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) (g : G) (x : E) :
    ofLinearIsometryEquivHom ρ g x = ρ g x := by
  rfl

end Constructors

section UniformlyBounded

/-- A continuous representation `π : ContRepresentation 𝕜 G E` is *uniformly bounded* if the
operator norms `‖π g‖` admit a common finite upper bound over all `g : G`. -/
def IsUniformlyBounded {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) : Prop :=
  ∃ C : ℝ, ∀ g : G, ‖π g‖ ≤ C

/-- Definitional unfolding of `ContRepresentation.IsUniformlyBounded`. -/
theorem isUniformlyBounded_def {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) :
    π.IsUniformlyBounded = (∃ C : ℝ, ∀ g : G, ‖π g‖ ≤ C) := by
  rfl

/-- Characterization of `ContRepresentation.IsUniformlyBounded` via an operator-norm bound. -/
@[simp, grind =]
theorem isUniformlyBounded_iff {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) :
    π.IsUniformlyBounded ↔ ∃ C : ℝ, ∀ g : G, ‖π g‖ ≤ C := by
  rfl

/-- Uniform boundedness of a continuous representation is equivalent to existence of a strictly
positive operator-norm bound. -/
theorem isUniformlyBounded_iff_pos {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) :
    π.IsUniformlyBounded ↔ ∃ C : ℝ, 0 < C ∧ ∀ g : G, ‖π g‖ ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun g ↦ (hC g).trans (le_max_left _ _)⟩
  · rintro ⟨C, -, hC⟩
    exact ⟨C, hC⟩

/-- Uniform boundedness of a continuous representation is equivalent to a uniform Lipschitz bound
`‖π g x‖ ≤ C * ‖x‖` with `0 ≤ C`. -/
theorem isUniformlyBounded_iff_forall_norm_le {𝕜 G E : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) :
    π.IsUniformlyBounded ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G) (x : E), ‖π g x‖ ≤ C * ‖x‖ := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right _ _,
      fun g x ↦ (π g).le_of_opNorm_le ((hC g).trans (le_max_left _ _)) x⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, fun g ↦ ContinuousLinearMap.opNorm_le_bound _ hC (h g)⟩

/-- Extract a strictly positive operator-norm bound from
`ContRepresentation.IsUniformlyBounded`. -/
theorem IsUniformlyBounded.exists_opNorm_le_pos {𝕜 G E : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsUniformlyBounded) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G, ‖π g‖ ≤ C :=
  (isUniformlyBounded_iff_pos π).mp hπ

/-- Restricting a uniformly bounded continuous representation along a monoid homomorphism
preserves uniform boundedness. -/
theorem IsUniformlyBounded.restrict {𝕜 G H E : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [Monoid H] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {π : ContRepresentation 𝕜 G E} (hπ : π.IsUniformlyBounded) (φ : H →* G) :
    (π.restrict φ).IsUniformlyBounded := by
  obtain ⟨C, hC⟩ := hπ
  exact ⟨C, fun h ↦ hC (φ h)⟩

/-- Uniform boundedness transfers across any intertwining continuous linear equivalence
`e : E ≃L[𝕜] F`. -/
theorem IsUniformlyBounded.congr {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π₁ : ContRepresentation 𝕜 G E} {π₂ : ContRepresentation 𝕜 G F}
    (hπ₁ : π₁.IsUniformlyBounded) (e : E ≃L[𝕜] F)
    (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₂.IsUniformlyBounded := by
  obtain ⟨C, hCpos, hC⟩ := hπ₁.exists_opNorm_le_pos
  refine ⟨‖(e : E →L[𝕜] F)‖ * C * ‖(e.symm : F →L[𝕜] E)‖, fun g ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hy : π₂ g y = e (π₁ g (e.symm y)) := by
    calc π₂ g y = π₂ g (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e (π₁ g (e.symm y)) := (he g (e.symm y)).symm
  rw [hy]
  calc ‖e (π₁ g (e.symm y))‖
      ≤ ‖(e : E →L[𝕜] F)‖ * ‖π₁ g (e.symm y)‖ := e.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(e : E →L[𝕜] F)‖ * (‖π₁ g‖ * ‖e.symm y‖) := by
      gcongr
      exact (π₁ g).le_opNorm _
    _ ≤ ‖(e : E →L[𝕜] F)‖ * (C * (‖(e.symm : F →L[𝕜] E)‖ * ‖y‖)) := by
      gcongr
      · exact hC g
      · exact e.symm.toContinuousLinearMap.le_opNorm y
    _ = ‖(e : E →L[𝕜] F)‖ * C * ‖(e.symm : F →L[𝕜] E)‖ * ‖y‖ := by ring

/-- Intertwining continuous linear equivalences preserve uniform boundedness. -/
theorem isUniformlyBounded_congr {𝕜 G E F : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {π₁ : ContRepresentation 𝕜 G E} {π₂ : ContRepresentation 𝕜 G F}
    (e : E ≃L[𝕜] F) (he : ∀ (g : G) (x : E), e (π₁ g x) = π₂ g (e x)) :
    π₁.IsUniformlyBounded ↔ π₂.IsUniformlyBounded := by
  refine ⟨fun h ↦ h.congr e he, fun h ↦ h.congr e.symm fun g y ↦ ?_⟩
  calc e.symm (π₂ g y) = e.symm (π₂ g (e (e.symm y))) := by rw [e.apply_symm_apply]
    _ = e.symm (e (π₁ g (e.symm y))) := by rw [he g (e.symm y)]
    _ = π₁ g (e.symm y) := e.symm_apply_apply _

/-- Restricting scalars preserves uniform boundedness of a continuous representation. -/
theorem IsUniformlyBounded.restrictScalars (𝕜 : Type*) {𝕜' G E : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
    [LinearMap.CompatibleSMul E E 𝕜 𝕜']
    {π : ContRepresentation 𝕜' G E} (hπ : π.IsUniformlyBounded) :
    (π.restrictScalars 𝕜).IsUniformlyBounded := by
  obtain ⟨C, hCpos, hC⟩ := hπ.exists_opNorm_le_pos
  refine ⟨C, fun g ↦ ContinuousLinearMap.opNorm_le_bound _ hCpos.le fun x ↦ ?_⟩
  change ‖π g x‖ ≤ C * ‖x‖
  exact (π g).le_of_opNorm_le (hC g) x

/-- The trivial continuous representation is uniformly bounded. -/
theorem isUniformlyBounded_trivial (𝕜 G E : Type*) [NontriviallyNormedField 𝕜] [Monoid G]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (ContRepresentation.trivial 𝕜 G E).IsUniformlyBounded :=
  ⟨1, fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp⟩

/-- Any continuous representation induced by a homomorphism into `E ≃ₗᵢ[𝕜] E` is uniformly
bounded. -/
theorem isUniformlyBounded_ofLinearIsometryEquivHom {𝕜 G E : Type*} [NontriviallyNormedField 𝕜]
    [Monoid G] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) :
    (ofLinearIsometryEquivHom ρ).IsUniformlyBounded :=
  ⟨1, fun g ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖ρ g x‖ ≤ 1 * ‖x‖
    rw [(ρ g).norm_map, one_mul]⟩

end UniformlyBounded

end ContRepresentation

namespace NormedSpace

universe u v w

/-! ### Private Orbit-Supremum Renorming Construction for Bounded Representations -/

section InvariantRenormBoundedAux

private structure InvariantRenormBounded (E : Type u) (G : Type w) (N₁ : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
    (e₁ : E ≃L[ℝ] N₁) (π : ContRepresentation ℝ G E) (C : ℝ) : Type u where
  val : E

private lemma completeSpace_of_continuousLinearEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] (e : E ≃L[ℝ] F) : CompleteSpace F :=
  (UniformEquiv.mk e.toEquiv e.toContinuousLinearMap.uniformContinuous
    e.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp ‹_›

section InvariantRenormBoundedDefs

variable {E : Type u} {G : Type w} {N₁ : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  {e₁ : E ≃L[ℝ] N₁} {π : ContRepresentation ℝ G E} {C : ℝ}

private abbrev InvariantCarrier (e₁ : E ≃L[ℝ] N₁) (π : ContRepresentation ℝ G E)
    (C : ℝ) : Type u :=
  InvariantRenormBounded E G N₁ e₁ π C

private def invariantEquivBase : InvariantCarrier e₁ π C ≃ E where
  toFun := InvariantRenormBounded.val
  invFun := InvariantRenormBounded.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instInvariantAddCommGroup :
    AddCommGroup (InvariantCarrier e₁ π C) :=
  invariantEquivBase.addCommGroup

private instance instInvariantModule :
    Module ℝ (InvariantCarrier e₁ π C) where
  smul r x := ⟨r • x.val⟩
  one_smul x := by cases x; exact congrArg InvariantRenormBounded.mk (one_smul ℝ _)
  mul_smul r s x := by cases x; exact congrArg InvariantRenormBounded.mk (mul_smul r s _)
  smul_zero r := congrArg InvariantRenormBounded.mk (smul_zero r)
  smul_add r x y := by
    cases x; cases y; exact congrArg InvariantRenormBounded.mk (smul_add r _ _)
  add_smul r s x := by cases x; exact congrArg InvariantRenormBounded.mk (add_smul r s _)
  zero_smul x := by cases x; exact congrArg InvariantRenormBounded.mk (zero_smul ℝ _)

private noncomputable instance instInvariantNorm :
    Norm (InvariantCarrier e₁ π C) where
  norm x := sSup (Set.range fun g : G ↦ ‖e₁ (π g x.val)‖)

private lemma invariant_norm_apply_le (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (g : G) (x : E) :
    ‖e₁ (π g x)‖ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C * ‖x‖ := by
  calc ‖e₁ (π g x)‖
      ≤ ‖(e₁ : E →L[ℝ] N₁)‖ * ‖π g x‖ := e₁.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(e₁ : E →L[ℝ] N₁)‖ * (‖π g‖ * ‖x‖) := by
      gcongr
      exact (π g).le_opNorm x
    _ ≤ ‖(e₁ : E →L[ℝ] N₁)‖ * (C * ‖x‖) := by
      gcongr
      exact hC g
    _ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C * ‖x‖ := by
      have h0 : 0 ≤ C * ‖x‖ := mul_nonneg hCpos.le (norm_nonneg x)
      nlinarith

private lemma invariant_norm_le_mul_apply (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (g : G) (x : E) :
    ‖x‖ ≤ C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖e₁ (π g x)‖ := by
  have hinv : π g⁻¹ (π g x) = x := by
    change (π g⁻¹ * π g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  calc ‖x‖ = ‖π g⁻¹ (π g x)‖ := by rw [hinv]
    _ ≤ ‖π g⁻¹‖ * ‖π g x‖ := (π g⁻¹).le_opNorm _
    _ ≤ C * ‖π g x‖ := by
      gcongr
      exact hC g⁻¹
    _ = C * ‖e₁.symm (e₁ (π g x))‖ := by rw [e₁.symm_apply_apply]
    _ ≤ C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ * ‖e₁ (π g x)‖) := by
      gcongr
      exact e₁.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖e₁ (π g x)‖ := by
      have h0 : 0 ≤ C * ‖e₁ (π g x)‖ := mul_nonneg hCpos.le (norm_nonneg _)
      nlinarith

private lemma invariant_bddAbove_orbit (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (x : E) :
    BddAbove (Set.range fun g : G ↦ ‖e₁ (π g x)‖) :=
  ⟨(‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C * ‖x‖,
    by rintro _ ⟨g, rfl⟩; exact invariant_norm_apply_le hCpos hC g x⟩

private lemma invariant_orbit_nonempty (e₁ : E ≃L[ℝ] N₁) (π : ContRepresentation ℝ G E)
    (x : E) :
    (Set.range fun g : G ↦ ‖e₁ (π g x)‖).Nonempty :=
  ⟨‖e₁ (π 1 x)‖, 1, rfl⟩

private lemma invariant_le_norm (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (g : G) (x : InvariantCarrier e₁ π C) :
    ‖e₁ (π g x.val)‖ ≤ ‖x‖ :=
  le_csSup (invariant_bddAbove_orbit hCpos hC x.val) ⟨g, rfl⟩

private lemma invariant_norm_le_upper (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (x : InvariantCarrier e₁ π C) :
    ‖x‖ ≤ (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C * ‖x.val‖ :=
  csSup_le (invariant_orbit_nonempty e₁ π x.val)
    (by rintro _ ⟨g, rfl⟩; exact invariant_norm_apply_le hCpos hC g x.val)

private lemma invariant_val_norm_le_lower (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (x : InvariantCarrier e₁ π C) :
    ‖x.val‖ ≤ C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) * ‖x‖ := by
  have h1 := invariant_norm_le_mul_apply (e₁ := e₁) (π := π) hCpos hC 1 x.val
  have h2 : ‖e₁ (π 1 x.val)‖ ≤ ‖x‖ := invariant_le_norm hCpos hC 1 x
  have hM : 0 ≤ C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1) :=
    mul_nonneg hCpos.le (by linarith [norm_nonneg (e₁.symm : N₁ →L[ℝ] E)])
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

private lemma invariant_norm_smul_eq (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C)
    (r : ℝ) (x : InvariantCarrier e₁ π C) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := by
  have h1 : ‖r • x‖ ≤ ‖r‖ * ‖x‖ := by
    refine csSup_le (invariant_orbit_nonempty e₁ π _) ?_
    rintro _ ⟨g, rfl⟩
    change ‖e₁ (π g (r • x.val))‖ ≤ ‖r‖ * ‖x‖
    rw [map_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (invariant_le_norm hCpos hC g x) (norm_nonneg r)
  rcases eq_or_ne r 0 with rfl | hr
  · refine le_antisymm (by simpa using h1) ?_
    simpa only [zero_smul, norm_zero, zero_mul] using
      (norm_nonneg (e₁ (π 1 (0 : E)))).trans
        (invariant_le_norm (e₁ := e₁) (π := π) hCpos hC 1 0)
  · have hrp : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have h2 : ‖x‖ ≤ ‖r‖⁻¹ * ‖r • x‖ := by
      refine csSup_le (invariant_orbit_nonempty e₁ π _) ?_
      rintro _ ⟨g, rfl⟩
      have hg : ‖e₁ (π g (r • x.val))‖ ≤ ‖r • x‖ :=
        invariant_le_norm hCpos hC g (r • x)
      rw [map_smul, map_smul, norm_smul] at hg
      rwa [le_inv_mul_iff₀ hrp]
    rw [le_inv_mul_iff₀ hrp] at h2
    exact le_antisymm h1 h2

private lemma invariant_core (hCpos : 0 < C) (hC : ∀ g : G, ‖π g‖ ≤ C) :
    NormedSpace.Core ℝ (InvariantCarrier e₁ π C) where
  norm_nonneg x :=
    (norm_nonneg (e₁ (π 1 x.val))).trans (invariant_le_norm hCpos hC 1 x)
  norm_smul := invariant_norm_smul_eq hCpos hC
  norm_triangle x y := by
    refine csSup_le (invariant_orbit_nonempty e₁ π _) ?_
    rintro _ ⟨g, rfl⟩
    change ‖e₁ (π g (x.val + y.val))‖ ≤ ‖x‖ + ‖y‖
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans
      (add_le_add (invariant_le_norm hCpos hC g x) (invariant_le_norm hCpos hC g y))
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      have h0 : ‖x.val‖ ≤ 0 := by
        have := invariant_val_norm_le_lower hCpos hC x
        rw [hx, mul_zero] at this
        exact this
      cases x with | mk v => exact congrArg InvariantRenormBounded.mk (norm_le_zero_iff.mp h0)
    · rintro rfl
      refine le_antisymm (csSup_le (invariant_orbit_nonempty e₁ π _) ?_)
        ((norm_nonneg (e₁ (π 1 (0 : E)))).trans
          (invariant_le_norm hCpos hC 1 (0 : InvariantCarrier e₁ π C)))
      rintro _ ⟨g, rfl⟩
      change ‖e₁ (π g 0)‖ ≤ 0
      simp

private noncomputable instance instInvariantNormedAddCommGroup
    [Fact (0 < C)] [Fact (∀ g : G, ‖π g‖ ≤ C)] :
    NormedAddCommGroup (InvariantCarrier e₁ π C) :=
  NormedAddCommGroup.ofCore (invariant_core Fact.out Fact.out)

private noncomputable instance instInvariantNormedSpace
    [Fact (0 < C)] [Fact (∀ g : G, ‖π g‖ ≤ C)] :
    NormedSpace ℝ (InvariantCarrier e₁ π C) :=
  NormedSpace.ofCore (invariant_core Fact.out Fact.out)

private lemma invariant_norm_invariant (h : G) (x : E) :
    ‖(⟨π h x⟩ : InvariantCarrier e₁ π C)‖ = ‖(⟨x⟩ : InvariantCarrier e₁ π C)‖ := by
  have hset :
      (Set.range fun g : G ↦ ‖e₁ (π g (π h x))‖) =
        (Set.range fun g : G ↦ ‖e₁ (π g x)‖) := by
    ext r
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * h, ?_⟩
      dsimp only
      have hmul : π (g * h) x = π g (π h x) := by
        rw [map_mul]
        rfl
      rw [hmul]
    · rintro ⟨g, rfl⟩
      refine ⟨g * h⁻¹, ?_⟩
      dsimp only
      have hmul : π (g * h⁻¹) (π h x) = π g x := by
        change (π (g * h⁻¹) * π h) x = π g x
        rw [← map_mul, inv_mul_cancel_right]
      rw [hmul]
  change sSup (Set.range fun g : G ↦ ‖e₁ (π g (π h x))‖) =
    sSup (Set.range fun g : G ↦ ‖e₁ (π g x)‖)
  rw [hset]

private noncomputable def invariantEquiv
    [Fact (0 < C)] [Fact (∀ g : G, ‖π g‖ ≤ C)] :
    E ≃L[ℝ] InvariantCarrier e₁ π C :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := InvariantRenormBounded.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ((‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C)
      (fun x ↦ invariant_norm_le_upper (e₁ := e₁) (π := π) Fact.out Fact.out ⟨x⟩))
    (LinearMap.mkContinuous
      { toFun := InvariantRenormBounded.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1))
      (fun x ↦ invariant_val_norm_le_lower (e₁ := e₁) (π := π) Fact.out Fact.out x))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma invariant_uniformConvexSpace [UniformConvexSpace N₁]
    [Fact (0 < C)] [Fact (∀ g : G, ‖π g‖ ≤ C)] :
    UniformConvexSpace (InvariantCarrier e₁ π C) := by
  have hCpos : 0 < C := Fact.out
  have hC : ∀ g : G, ‖π g‖ ≤ C := Fact.out
  refine ⟨fun ε hε ↦ ?_⟩
  set U := (‖(e₁ : E →L[ℝ] N₁)‖ + 1) * C
  set L := C * (‖(e₁.symm : N₁ →L[ℝ] E)‖ + 1)
  have hU : 0 < U := mul_pos (by linarith [norm_nonneg (e₁ : E →L[ℝ] N₁)]) hCpos
  have hL : 0 < L := mul_pos hCpos (by linarith [norm_nonneg (e₁.symm : N₁ →L[ℝ] E)])
  obtain ⟨δ, hδ, hUC⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub N₁ (div_pos hε (mul_pos hU hL))
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ csSup_le (invariant_orbit_nonempty e₁ π _) ?_⟩
  rintro _ ⟨g, rfl⟩
  change ‖e₁ (π g (x.val + y.val))‖ ≤ 2 - δ
  rw [map_add, map_add]
  have hsep : ε / (U * L) ≤ ‖e₁ (π g x.val) - e₁ (π g y.val)‖ := by
    rw [← map_sub, ← map_sub, div_le_iff₀ (mul_pos hU hL)]
    have h1 : ε ≤ U * ‖x.val - y.val‖ := hxy.trans (invariant_norm_le_upper hCpos hC (x - y))
    have h2 : ‖x.val - y.val‖ ≤ L * ‖e₁ (π g (x.val - y.val))‖ :=
      invariant_norm_le_mul_apply hCpos hC g (x.val - y.val)
    nlinarith
  exact hUC ((invariant_le_norm hCpos hC g x).trans hx.le)
    ((invariant_le_norm hCpos hC g y).trans hy.le) hsep

private noncomputable def invariantIsometryEquiv
    [Fact (0 < C)] [Fact (∀ g : G, ‖π g‖ ≤ C)] :
    G →* (InvariantCarrier e₁ π C ≃ₗᵢ[ℝ] InvariantCarrier e₁ π C) where
  toFun g :=
    { toFun := fun x ↦ ⟨π g x.val⟩
      invFun := fun x ↦ ⟨π g⁻¹ x.val⟩
      left_inv := fun x ↦ by
        cases x with | mk v =>
        refine congrArg InvariantRenormBounded.mk ?_
        change (π g⁻¹ * π g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun x ↦ by
        cases x with | mk v =>
        refine congrArg InvariantRenormBounded.mk ?_
        change (π g * π g⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      map_add' := fun x y ↦ congrArg InvariantRenormBounded.mk (map_add (π g) x.val y.val)
      map_smul' := fun r x ↦ congrArg InvariantRenormBounded.mk (map_smul (π g) r x.val)
      norm_map' := fun x ↦ invariant_norm_invariant g x.val }
  map_one' := by
    ext x
    exact congrArg InvariantRenormBounded.mk (by simp)
  map_mul' g h := by
    ext x
    exact congrArg InvariantRenormBounded.mk (by
      change π (g * h) x.val = π g (π h x.val)
      rw [map_mul]
      rfl)

end InvariantRenormBoundedDefs

end InvariantRenormBoundedAux

/-! ### Equivariant Uniformly Convex Renorming for Bounded Representations -/

section BoundedEquivariantRenorming

/-- **Equivariant uniformly convex renorming for uniformly bounded actions.** If a group `G` acts
by a uniformly bounded continuous real representation `π` on a super-reflexive real normed space
`E`, then `E` is continuously linearly equivalent to a uniformly convex real normed space `N` in
the same universe on which `G` acts by linear isometries intertwining `π`. -/
theorem IsSuperReflexive.exists_invariant_uniformConvex_equiv_of_bounded {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : IsSuperReflexive E)
    {G : Type w} [Group G] (π : ContRepresentation ℝ G E) (hπ : π.IsUniformlyBounded) :
    ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
      (_ : UniformConvexSpace N) (ρ : G →* (N ≃ₗᵢ[ℝ] N)) (e : E ≃L[ℝ] N),
      ∀ (g : G) (x : E), e (π g x) = ρ g (e x) := by
  obtain ⟨N₁, _, _, _, ⟨e₁⟩⟩ := (isSuperReflexive_iff E).mp hE
  obtain ⟨C, hCpos, hC⟩ := hπ.exists_opNorm_le_pos
  have : Fact (0 < C) := ⟨hCpos⟩
  have : Fact (∀ g : G, ‖π g‖ ≤ C) := ⟨hC⟩
  refine ⟨InvariantCarrier e₁ π C, instInvariantNormedAddCommGroup, instInvariantNormedSpace,
    invariant_uniformConvexSpace, invariantIsometryEquiv, invariantEquiv, fun g x ↦ rfl⟩

/-- **Complete equivariant uniformly convex renorming for uniformly bounded actions.** When `E` is
a complete super-reflexive real Banach space, the equivariant uniformly convex renorming `N` is
likewise complete. -/
theorem IsSuperReflexive.exists_invariant_complete_uniformConvex_equiv_of_bounded {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hE : IsSuperReflexive E)
    {G : Type w} [Group G] (π : ContRepresentation ℝ G E) (hπ : π.IsUniformlyBounded) :
    ∃ (N : Type u) (_ : NormedAddCommGroup N) (_ : NormedSpace ℝ N)
      (_ : CompleteSpace N) (_ : UniformConvexSpace N) (ρ : G →* (N ≃ₗᵢ[ℝ] N))
      (e : E ≃L[ℝ] N), ∀ (g : G) (x : E), e (π g x) = ρ g (e x) := by
  obtain ⟨N, _, _, _, ρ, e, he⟩ := hE.exists_invariant_uniformConvex_equiv_of_bounded π hπ
  exact ⟨N, ‹_›, ‹_›, completeSpace_of_continuousLinearEquiv e, ‹_›, ρ, e, he⟩

end BoundedEquivariantRenorming

end NormedSpace

namespace ContRepresentation

/-! ### Positive Non-Isometric and Negative Unbounded Witnesses -/

section Witnesses

private noncomputable def shearReflectionMap :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let T₀ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![v 0 + v 1, -v 1]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i
          · simp
            ring
          · simp [add_comm]
        map_smul' := fun r v ↦ by
          ext i
          fin_cases i
          · simp [mul_add]
          · simp }
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (T₀.comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private lemma shearReflectionMap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.equiv (Fin 2) ℝ (shearReflectionMap v) =
      ![EuclideanSpace.equiv (Fin 2) ℝ v 0 + EuclideanSpace.equiv (Fin 2) ℝ v 1,
        -(EuclideanSpace.equiv (Fin 2) ℝ v 1)] := by
  change (EuclideanSpace.equiv (Fin 2) ℝ)
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![EuclideanSpace.equiv (Fin 2) ℝ v 0 + EuclideanSpace.equiv (Fin 2) ℝ v 1,
        -(EuclideanSpace.equiv (Fin 2) ℝ v 1)]) = _
  rw [(EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply]

private lemma shearReflectionMap_comp_self :
    shearReflectionMap.comp shearReflectionMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i
  have h1 := shearReflectionMap_apply (shearReflectionMap v)
  have h0 := shearReflectionMap_apply v
  fin_cases i
  · change (EuclideanSpace.equiv (Fin 2) ℝ (shearReflectionMap (shearReflectionMap v))) 0 =
      (EuclideanSpace.equiv (Fin 2) ℝ v) 0
    rw [h1, h0]
    simp
  · change (EuclideanSpace.equiv (Fin 2) ℝ (shearReflectionMap (shearReflectionMap v))) 1 =
      (EuclideanSpace.equiv (Fin 2) ℝ v) 1
    rw [h1, h0]
    simp

private noncomputable def shearReflectionRep :
    ContRepresentation ℝ (Multiplicative (ZMod 2)) (EuclideanSpace ℝ (Fin 2)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        if g = 1 then (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        else shearReflectionMap
      map_one' := by simp
      map_mul' := fun g h ↦ by
        have hmem (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
          obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = x := ⟨x.toAdd, rfl⟩
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
          decide
        have h11 :
            Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          decide
        rcases hmem g with rfl | rfl <;> rcases hmem h with rfl | rfl
        · simp
        · simp [h1]
        · simp [h1]
        · simp only [h11, ↓reduceIte, h1, ContinuousLinearMap.mul_def]
          exact shearReflectionMap_comp_self.symm }

private lemma shearReflectionRep_isUniformlyBounded :
    shearReflectionRep.IsUniformlyBounded := by
  refine ⟨max ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
    ‖shearReflectionMap‖, fun g ↦ ?_⟩
  change ‖if g = 1 then (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    else shearReflectionMap‖ ≤ _
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma shearReflectionRep_not_isometric :
    ∃ (g : Multiplicative (ZMod 2)) (x : EuclideanSpace ℝ (Fin 2)),
      ‖shearReflectionRep g x‖ ≠ ‖x‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  have hTx : shearReflectionRep (Multiplicative.ofAdd 1) x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, -1] := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    change EuclideanSpace.equiv (Fin 2) ℝ
      ((if Multiplicative.ofAdd (1 : ZMod 2) = 1
        then (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        else shearReflectionMap) x) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), shearReflectionMap_apply]
    ext i
    fin_cases i
    · simp [x]
      norm_num
    · simp [x]
  have hTx_norm_sq : ‖shearReflectionRep (Multiplicative.ofAdd 1) x‖ ^ 2 = 5 := by
    rw [hTx, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨Multiplicative.ofAdd 1, x, fun heq ↦ ?_⟩
  have hsq : ‖shearReflectionRep (Multiplicative.ofAdd 1) x‖ ^ 2 = ‖x‖ ^ 2 := by rw [heq]
  linarith

/-- Positive non-isometric witness: there exists a uniformly bounded continuous real group
representation of a finite group on a complete super-reflexive Banach space that fails to act
by isometries, realized by the shear reflection `(v₀, v₁) ↦ (v₀ + v₁, -v₁)` of
`Multiplicative (ZMod 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isUniformlyBounded_not_isometric :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      NormedSpace.IsSuperReflexive E ∧
        ∃ π : ContRepresentation ℝ G E, π.IsUniformlyBounded ∧ ∃ (g : G) (x : E), ‖π g x‖ ≠ ‖x‖ :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    NormedSpace.isSuperReflexive_pi_fin_two.of_continuousLinearEquiv
      (EuclideanSpace.equiv (Fin 2) ℝ).symm,
    shearReflectionRep, shearReflectionRep_isUniformlyBounded, shearReflectionRep_not_isometric⟩

/-- Negative witness construction: the dyadic scaling continuous representation of
`Multiplicative ℤ` on `ℝ`, sending `ofAdd n` to multiplication by `2 ^ n`. -/
noncomputable def dyadicScaling : ContRepresentation ℝ (Multiplicative ℤ) ℝ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ ((2 : ℝ) ^ g.toAdd) • (1 : ℝ →L[ℝ] ℝ)
      map_one' := by simp
      map_mul' := fun g h ↦ by
        ext
        simp [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] }

/-- Evaluation of `ContRepresentation.dyadicScaling` at a group element. -/
theorem dyadicScaling_apply (g : Multiplicative ℤ) :
    dyadicScaling g = ((2 : ℝ) ^ g.toAdd) • ContinuousLinearMap.id ℝ ℝ := by
  rfl

/-- Pointwise evaluation of `ContRepresentation.dyadicScaling`. -/
@[simp]
theorem dyadicScaling_apply_apply (g : Multiplicative ℤ) (x : ℝ) :
    dyadicScaling g x = (2 : ℝ) ^ g.toAdd * x := by
  change (((2 : ℝ) ^ g.toAdd) • (1 : ℝ →L[ℝ] ℝ)) x = _
  simp [smul_eq_mul]

/-- The dyadic scaling representation `ContRepresentation.dyadicScaling` of `Multiplicative ℤ`
on `ℝ` is not uniformly bounded. -/
theorem not_isUniformlyBounded_dyadicScaling : ¬ dyadicScaling.IsUniformlyBounded := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : ‖dyadicScaling (Multiplicative.ofAdd (n : ℤ)) 1‖ ≤ C := by
    have hop := (dyadicScaling (Multiplicative.ofAdd (n : ℤ))).le_of_opNorm_le
      (hC (Multiplicative.ofAdd (n : ℤ))) 1
    simpa only [norm_one, mul_one] using hop
  have hval : ‖dyadicScaling (Multiplicative.ofAdd (n : ℤ)) 1‖ = (2 : ℝ) ^ n := by
    simp
  have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  linarith

/-- Existence of a continuous real group representation on `ℝ` that is not uniformly bounded. -/
theorem exists_not_isUniformlyBounded :
    ∃ π : ContRepresentation ℝ (Multiplicative ℤ) ℝ, ¬ π.IsUniformlyBounded :=
  ⟨dyadicScaling, not_isUniformlyBounded_dyadicScaling⟩

end Witnesses

end ContRepresentation
