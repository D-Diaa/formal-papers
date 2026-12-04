module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Flat Bilinear Maps and Moore's Nullity and Diagonalization Theorems

This module develops the linear-algebraic theory of **flat** `ℝ`-bilinear maps
`β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W` into real inner product spaces `W`, introduced by J. D. Moore (1977)
in the study of isometric immersions of Riemannian manifolds of constant sectional curvature via
the Gauss equation.

## Main declarations

- `LinearMap.bilinSpan`, `LinearMap.apply_mem_bilinSpan`, `LinearMap.bilinSpan_le_iff`,
  `LinearMap.bilinSpan_flip`, `LinearMap.bilinCodRestrict`, `LinearMap.bilinSpanRestrict`: the
  image span `𝒮(β) ≤ W` of a bilinear map `β` and its codomain restrictions.
- `LinearMap.IsFlatBilin`, `LinearMap.isFlatBilin_def`, `LinearMap.IsFlatBilin.flip`,
  `LinearMap.IsFlatBilin.domRestrict₁₂`, `LinearMap.IsFlatBilin.codRestrict`,
  `LinearMap.IsFlatBilin.codRestrict₂`: flat `ℝ`-bilinear maps into real inner product spaces and
  permanence under flipping and domain/codomain restrictions.
- `LinearMap.maxRightRank`, `LinearMap.le_maxRightRank`,
  `LinearMap.exists_finrank_range_flip_eq_maxRightRank`, `LinearMap.maxRightRank_le_finrank_left`,
  `LinearMap.maxRightRank_le_finrank_bilinSpan`: maximum right-evaluation rank `r(β)` and its
  attainment and dimension bounds.
- `LinearMap.regularRightSet`, `LinearMap.regularRightSet_nonempty`,
  `LinearMap.isOpen_regularRightSet`, `LinearMap.dense_regularRightSet`: the set `Re(β)` of right
  regular elements, its algebraic nonemptiness, and openness and density on finite-dimensional
  Hausdorff topological real vector spaces.
- `LinearMap.IsFlatBilin.apply_mem_orthogonal_range_flip_of_mem_ker_flip`,
  `LinearMap.IsFlatBilin.ker_flip_eq_ker_of_mem_regularRightSet`,
  `LinearMap.IsFlatBilin.maxRightRank_add_finrank_ker_eq_finrank`: equality `ker β^{z₀} = ker β` at
  regular elements `z₀ ∈ Re(β)` and the rank-nullity identity `r(β) + dim ker β = dim V₁`.
- `LinearMap.IsFlatBilin.sub_finrank_bilinSpan_le_finrank_ker`,
  `LinearMap.IsFlatBilin.sub_finrank_le_finrank_ker`,
  `LinearMap.IsFlatBilin.finrank_le_finrank_ker_add_finrank_bilinSpan`,
  `LinearMap.IsFlatBilin.sub_finrank_bilinSpan_le_finrank_ker_flip`,
  `LinearMap.IsFlatBilin.sub_finrank_le_finrank_ker_flip`,
  `LinearMap.IsFlatBilin.finrank_le_finrank_ker_flip_add_finrank_bilinSpan`: **Moore's Nullity
  Inequality** for left and right kernels of flat bilinear maps.
- `LinearMap.IsFlatBilin.finrank_bilinSpan_eq_finrank`,
  `LinearMap.IsFlatBilin.regularRightEquiv`, `LinearMap.IsFlatBilin.regularEnd`,
  `LinearMap.IsFlatBilin.isSymmetric_regularEnd`, `LinearMap.IsFlatBilin.commute_regularEnd`,
  `LinearMap.IsFlatBilin.exists_orthonormal_diag_basis`: **Moore's Diagonalization Theorem** for
  symmetric flat bilinear maps with trivial kernel and `dim 𝒮(γ) ≤ dim V`.
- `LinearMap.diagFlatBilin`, `LinearMap.nonFlatCounterexampleBilin`: positive diagonal witness on
  `EuclideanSpace ℝ (Fin 2)` and non-flat `ℝ³ × ℝ² → ℝ²` sharpness counterexample to Moore's
  nullity inequality.
-/

public section

namespace LinearMap

/-! ### Image span and codomain restriction of bilinear maps -/

section BilinSpan

variable {R V₁ V₂ W : Type*} [CommSemiring R]
  [AddCommMonoid V₁] [AddCommMonoid V₂] [AddCommMonoid W]
  [Module R V₁] [Module R V₂] [Module R W]

/-- The image span `𝒮(β) ≤ W` of an `R`-bilinear map `β : V₁ →ₗ[R] V₂ →ₗ[R] W`, defined as the
supremum of `LinearMap.range (β x₁)` over all `x₁ : V₁` (equivalently the `R`-submodule spanned by
all values `β x₁ x₂`). -/
def bilinSpan (β : V₁ →ₗ[R] V₂ →ₗ[R] W) : Submodule R W :=
  ⨆ x₁ : V₁, LinearMap.range (β x₁)

theorem bilinSpan_def (β : V₁ →ₗ[R] V₂ →ₗ[R] W) :
    β.bilinSpan = ⨆ x₁ : V₁, LinearMap.range (β x₁) := by
  rfl

@[simp]
theorem apply_mem_bilinSpan (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (x₁ : V₁) (x₂ : V₂) :
    β x₁ x₂ ∈ β.bilinSpan :=
  Submodule.mem_iSup_of_mem x₁ ⟨x₂, rfl⟩

/-- `LinearMap.bilinSpan` is contained in a submodule `p` if and only if every value `β x₁ x₂` lies
in `p`. -/
theorem bilinSpan_le_iff {β : V₁ →ₗ[R] V₂ →ₗ[R] W} {p : Submodule R W} :
    β.bilinSpan ≤ p ↔ ∀ x₁ x₂, β x₁ x₂ ∈ p := by
  refine ⟨fun h x₁ x₂ ↦ h (β.apply_mem_bilinSpan x₁ x₂), fun h ↦ ?_⟩
  rw [bilinSpan_def, iSup_le_iff]
  rintro x₁ _ ⟨x₂, rfl⟩
  exact h x₁ x₂

/-- `LinearMap.bilinSpan` equals the `R`-span of `{β x₁ x₂ | (x₁ : V₁) (x₂ : V₂)}`. -/
theorem bilinSpan_eq_span (β : V₁ →ₗ[R] V₂ →ₗ[R] W) :
    β.bilinSpan = Submodule.span R {w : W | ∃ x₁ x₂, β x₁ x₂ = w} := by
  refine le_antisymm ?_ ?_
  · rw [bilinSpan_le_iff]
    exact fun x₁ x₂ ↦ Submodule.subset_span ⟨x₁, x₂, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x₁, x₂, rfl⟩
    exact β.apply_mem_bilinSpan x₁ x₂

/-- The range of `β x₁` is contained in `β.bilinSpan`. -/
theorem range_le_bilinSpan (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (x₁ : V₁) :
    LinearMap.range (β x₁) ≤ β.bilinSpan :=
  le_iSup (fun x ↦ LinearMap.range (β x)) x₁

/-- Flipping the arguments of a bilinear map preserves `LinearMap.bilinSpan`. -/
@[simp]
theorem bilinSpan_flip (β : V₁ →ₗ[R] V₂ →ₗ[R] W) :
    β.flip.bilinSpan = β.bilinSpan := by
  refine le_antisymm ?_ ?_
  · rw [bilinSpan_le_iff]
    exact fun x₂ x₁ ↦ β.apply_mem_bilinSpan x₁ x₂
  · rw [bilinSpan_le_iff]
    exact fun x₁ x₂ ↦ β.flip.apply_mem_bilinSpan x₂ x₁

/-- The range of the right evaluation map `β.flip z` is contained in `β.bilinSpan`. -/
theorem range_flip_le_bilinSpan (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (z : V₂) :
    LinearMap.range (β.flip z) ≤ β.bilinSpan := by
  rw [← β.bilinSpan_flip]
  exact β.flip.range_le_bilinSpan z

@[simp]
theorem bilinSpan_zero : (0 : V₁ →ₗ[R] V₂ →ₗ[R] W).bilinSpan = ⊥ := by
  rw [eq_bot_iff, bilinSpan_le_iff]
  intro x₁ x₂
  simp

/-- If `V₁` and `V₂` are finitely generated `R`-modules, then `β.bilinSpan` is a finitely generated
`R`-module (even if `W` is infinite-dimensional). -/
instance instModuleFinite_bilinSpan [Module.Finite R V₁] [Module.Finite R V₂]
    (β : V₁ →ₗ[R] V₂ →ₗ[R] W) : Module.Finite R β.bilinSpan := by
  classical
  obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := R) (M := V₁)
  obtain ⟨s₂, hs₂⟩ := Module.Finite.fg_top (R := R) (M := V₂)
  rw [Module.Finite.iff_fg]
  refine ⟨(s₁ ×ˢ s₂).image fun p : V₁ × V₂ ↦ β p.1 p.2, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ hp
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Prod.exists] at hp
    rcases hp with ⟨x₁, x₂, _, rfl⟩
    exact β.apply_mem_bilinSpan x₁ x₂
  · rw [bilinSpan_le_iff]
    intro x₁ x₂
    have hx₁ : x₁ ∈ Submodule.span R (s₁ : Set V₁) := by rw [hs₁]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
    · intro v₁ hv₁
      have hx₂ : x₂ ∈ Submodule.span R (s₂ : Set V₂) := by rw [hs₂]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₂
      · intro v₂ hv₂
        refine Submodule.subset_span ?_
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Prod.exists]
        exact ⟨v₁, v₂, ⟨hv₁, hv₂⟩, rfl⟩
      · simp
      · intro y₁ y₂ _ _ hy₁ hy₂
        rw [map_add]
        exact add_mem hy₁ hy₂
      · intro c y _ hy
        rw [map_smul]
        exact Submodule.smul_mem _ c hy
    · simp
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_add₂]
      exact add_mem hy₁ hy₂
    · intro c y _ hy
      rw [map_smul₂]
      exact Submodule.smul_mem _ c hy

/-- Computable restriction of the codomain of an `R`-bilinear map `β : V₁ →ₗ[R] V₂ →ₗ[R] W` to a
submodule `p : Submodule R W` containing all values of `β`. -/
def bilinCodRestrict (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (p : Submodule R W)
    (h : ∀ x₁ x₂, β x₁ x₂ ∈ p) : V₁ →ₗ[R] V₂ →ₗ[R] p where
  toFun x₁ := (β x₁).codRestrict p (h x₁)
  map_add' x₁ y₁ := by
    ext x₂
    simp
  map_smul' c x₁ := by
    ext x₂
    simp

@[simp]
theorem coe_bilinCodRestrict_apply (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (p : Submodule R W)
    (h : ∀ x₁ x₂, β x₁ x₂ ∈ p) (x₁ : V₁) (x₂ : V₂) :
    (β.bilinCodRestrict p h x₁ x₂ : W) = β x₁ x₂ := by
  rfl

/-- Canonical restriction of a bilinear map `β : V₁ →ₗ[R] V₂ →ₗ[R] W` onto its image span
`β.bilinSpan`. -/
def bilinSpanRestrict (β : V₁ →ₗ[R] V₂ →ₗ[R] W) : V₁ →ₗ[R] V₂ →ₗ[R] β.bilinSpan :=
  β.bilinCodRestrict β.bilinSpan β.apply_mem_bilinSpan

@[simp]
theorem coe_bilinSpanRestrict_apply (β : V₁ →ₗ[R] V₂ →ₗ[R] W) (x₁ : V₁) (x₂ : V₂) :
    (β.bilinSpanRestrict x₁ x₂ : W) = β x₁ x₂ := by
  rfl

end BilinSpan

/-! ### Flat bilinear maps into real inner product spaces -/

section IsFlatBilinSeminormed

variable {V₁ V₂ W : Type*} [AddCommMonoid V₁] [AddCommMonoid V₂]
  [Module ℝ V₁] [Module ℝ V₂] [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An `ℝ`-bilinear map `β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W` into a real inner product space `W` is **flat**
if `⟪β x₁ x₂, β y₁ y₂⟫_ℝ = ⟪β x₁ y₂, β y₁ x₂⟫_ℝ` for all `x₁, y₁ ∈ V₁` and `x₂, y₂ ∈ V₂`. -/
def IsFlatBilin (β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W) : Prop :=
  ∀ x₁ y₁ x₂ y₂, inner ℝ (β x₁ x₂) (β y₁ y₂) = inner ℝ (β x₁ y₂) (β y₁ x₂)

theorem isFlatBilin_def {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} :
    β.IsFlatBilin ↔
      ∀ x₁ y₁ x₂ y₂, inner ℝ (β x₁ x₂) (β y₁ y₂) = inner ℝ (β x₁ y₂) (β y₁ x₂) :=
  Iff.rfl

@[simp]
theorem isFlatBilin_zero : (0 : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W).IsFlatBilin :=
  fun _ _ _ _ ↦ by simp

namespace IsFlatBilin

theorem eq {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin)
    (x₁ y₁ : V₁) (x₂ y₂ : V₂) :
    inner ℝ (β x₁ x₂) (β y₁ y₂) = inner ℝ (β x₁ y₂) (β y₁ x₂) :=
  hβ x₁ y₁ x₂ y₂

/-- Scalar multiples of flat bilinear maps are flat. -/
theorem smul {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin) (c : ℝ) :
    (c • β).IsFlatBilin := by
  intro x₁ y₁ x₂ y₂
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    hβ.eq x₁ y₁ x₂ y₂]

/-- Flipping the arguments of a flat `ℝ`-bilinear map preserves flatness. -/
theorem flip {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin) :
    β.flip.IsFlatBilin := by
  intro x₂ y₂ x₁ y₁
  simp only [flip_apply]
  rw [hβ.eq x₁ y₁ x₂ y₂, real_inner_comm]

/-- Restricting a flat bilinear map to submodules of both domain factors preserves flatness. -/
theorem domRestrict₁₂ {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin)
    (p : Submodule ℝ V₁) (q : Submodule ℝ V₂) :
    (β.domRestrict₁₂ p q).IsFlatBilin :=
  fun x₁ y₁ x₂ y₂ ↦ hβ.eq x₁.1 y₁.1 x₂.1 y₂.1

/-- Postcomposing a flat bilinear map with an `ℝ`-linear isometry preserves flatness. -/
theorem compr₂_linearIsometry {W' : Type*} [SeminormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin) (f : W →ₗᵢ[ℝ] W') :
    (β.compr₂ f.toLinearMap).IsFlatBilin := by
  intro x₁ y₁ x₂ y₂
  simp only [compr₂_apply, LinearIsometry.coe_toLinearMap, f.inner_map_map]
  exact hβ.eq x₁ y₁ x₂ y₂

end IsFlatBilin

@[simp]
theorem isFlatBilin_flip_iff {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} :
    β.flip.IsFlatBilin ↔ β.IsFlatBilin :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

end IsFlatBilinSeminormed

section IsFlatBilinCodRestrict

variable {V₁ V₂ W : Type*} [AddCommMonoid V₁] [AddCommMonoid V₂]
  [Module ℝ V₁] [Module ℝ V₂] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace IsFlatBilin

/-- Restricting the codomain of a flat bilinear map via `LinearMap.bilinCodRestrict` to a submodule
`p : Submodule ℝ W` preserves flatness. -/
theorem codRestrict {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin)
    (p : Submodule ℝ W) (h : ∀ x₁ x₂, β x₁ x₂ ∈ p) :
    (β.bilinCodRestrict p h).IsFlatBilin :=
  fun x₁ y₁ x₂ y₂ ↦ hβ.eq x₁ y₁ x₂ y₂

/-- Restricting a flat bilinear map onto its image span `β.bilinSpan` preserves flatness. -/
theorem bilinSpanRestrict {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W} (hβ : β.IsFlatBilin) :
    β.bilinSpanRestrict.IsFlatBilin :=
  hβ.codRestrict β.bilinSpan β.apply_mem_bilinSpan

/-- Restricting the codomain of a flat bilinear map via Mathlib's `LinearMap.codRestrict₂` along a
linear isometry `i : W' →ₗᵢ[ℝ] W` preserves flatness. -/
theorem codRestrict₂ {V₁' V₂' W' : Type*} [AddCommGroup V₁'] [AddCommGroup V₂']
    [Module ℝ V₁'] [Module ℝ V₂'] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {β : V₁' →ₗ[ℝ] V₂' →ₗ[ℝ] W} (hβ : β.IsFlatBilin) (i : W' →ₗᵢ[ℝ] W)
    (hf : ∀ x₁ x₂, β x₁ x₂ ∈ LinearMap.range i.toLinearMap) :
    (β.codRestrict₂ i.toLinearMap i.injective hf).IsFlatBilin := by
  intro x₁ y₁ x₂ y₂
  rw [← i.inner_map_map, ← i.inner_map_map]
  simp only [← LinearIsometry.coe_toLinearMap, codRestrict₂_apply]
  exact hβ.eq x₁ y₁ x₂ y₂

end IsFlatBilin

end IsFlatBilinCodRestrict

/-! ### Maximum right rank and regular elements -/

section RegularRightSetAlgebraic

variable {K V₁ V₂ W : Type*} [Field K]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup W]
  [Module K V₁] [Module K V₂] [Module K W]

/-- The maximum right rank `r(β) = max_{z ∈ V₂} dim_K β(V₁, z)` of a `K`-bilinear map
`β : V₁ →ₗ[K] V₂ →ₗ[K] W`. -/
noncomputable def maxRightRank (β : V₁ →ₗ[K] V₂ →ₗ[K] W) : ℕ :=
  sSup (Set.range fun z : V₂ ↦ Module.finrank K (LinearMap.range (β.flip z)))

theorem maxRightRank_def (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    β.maxRightRank =
      sSup (Set.range fun z : V₂ ↦ Module.finrank K (LinearMap.range (β.flip z))) := by
  rfl

/-- The set `Re(β) = {z ∈ V₂ | dim_K β(V₁, z) = r(β)}` of right regular elements of `β`. -/
def regularRightSet (β : V₁ →ₗ[K] V₂ →ₗ[K] W) : Set V₂ :=
  {z : V₂ | Module.finrank K (LinearMap.range (β.flip z)) = β.maxRightRank}

theorem regularRightSet_def (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    β.regularRightSet =
      {z : V₂ | Module.finrank K (LinearMap.range (β.flip z)) = β.maxRightRank} := by
  rfl

@[simp, grind =]
theorem mem_regularRightSet_iff {β : V₁ →ₗ[K] V₂ →ₗ[K] W} {z : V₂} :
    z ∈ β.regularRightSet ↔
      Module.finrank K (LinearMap.range (β.flip z)) = β.maxRightRank :=
  Iff.rfl

section FiniteLeft

variable [FiniteDimensional K V₁]

private lemma bddAbove_range_finrank_range_flip (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    BddAbove (Set.range fun z : V₂ ↦ Module.finrank K (LinearMap.range (β.flip z))) := by
  refine ⟨Module.finrank K V₁, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact LinearMap.finrank_range_le (β.flip z)

/-- Every right evaluation map `β.flip z` has rank at most `β.maxRightRank`. -/
theorem le_maxRightRank (β : V₁ →ₗ[K] V₂ →ₗ[K] W) (z : V₂) :
    Module.finrank K (LinearMap.range (β.flip z)) ≤ β.maxRightRank :=
  le_csSup (bddAbove_range_finrank_range_flip β) ⟨z, rfl⟩

/-- When `V₁` is finite-dimensional over `K`, there exists `z : V₂` attaining `β.maxRightRank`. -/
theorem exists_finrank_range_flip_eq_maxRightRank (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    ∃ z : V₂, Module.finrank K (LinearMap.range (β.flip z)) = β.maxRightRank :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_finrank_range_flip β)

/-- When `V₁` is finite-dimensional over `K`, the regular set `β.regularRightSet` is nonempty
(requiring no norm, topology, or finite-dimensionality on `V₂` or `W`). -/
theorem regularRightSet_nonempty (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    β.regularRightSet.Nonempty :=
  β.exists_finrank_range_flip_eq_maxRightRank

/-- The maximum right rank `β.maxRightRank` is bounded above by `Module.finrank K V₁`. -/
theorem maxRightRank_le_finrank_left (β : V₁ →ₗ[K] V₂ →ₗ[K] W) :
    β.maxRightRank ≤ Module.finrank K V₁ := by
  obtain ⟨z, hz⟩ := β.exists_finrank_range_flip_eq_maxRightRank
  rw [← hz]
  exact LinearMap.finrank_range_le (β.flip z)

/-- When `β.bilinSpan` is finite-dimensional over `K`, `β.maxRightRank` is bounded above by
`Module.finrank K β.bilinSpan`. -/
theorem maxRightRank_le_finrank_bilinSpan (β : V₁ →ₗ[K] V₂ →ₗ[K] W)
    [FiniteDimensional K β.bilinSpan] :
    β.maxRightRank ≤ Module.finrank K β.bilinSpan := by
  obtain ⟨z, hz⟩ := β.exists_finrank_range_flip_eq_maxRightRank
  rw [← hz]
  exact Submodule.finrank_mono (β.range_flip_le_bilinSpan z)

end FiniteLeft

end RegularRightSetAlgebraic

/-! ### Openness and density of `regularRightSet` via matrix minors -/

section RegularRightSetTopological

private lemma exists_fin_subfamily_linearIndependent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {n r : ℕ} (v : Fin n → M) (hr : r ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ κ : Fin r → Fin n, LinearIndependent K (fun a : Fin r ↦ v (κ a)) := by
  let U : Submodule K M := Submodule.span K (Set.range v)
  let vU : Fin n → U := fun j ↦ ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hspan : Submodule.span K (Set.range vU) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, hu⟩ -
    have hmap : u ∈ Submodule.map U.subtype (Submodule.span K (Set.range vU)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hu
    rcases hmap with ⟨u', hu', hu'_eq⟩
    have hsub : u' = ⟨u, hu⟩ := Subtype.ext hu'_eq
    exact hsub ▸ hu'
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range vU)
  rw [hspan] at hs_span
  let bU : Module.Basis s K U :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact hs_span.ge)
  have hfin_s : s.Finite := Set.Finite.subset (Set.finite_range vU) hs_sub
  let instFintypeS : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = Module.finrank K U := (Module.finrank_eq_card_basis bU).symm
  have hr_le : r ≤ Fintype.card s := hr.trans_eq hcard_s.symm
  let emb : Fin r ↪ s :=
    (Fin.castLEEmb hr_le).trans (Fintype.equivFin s).symm.toEmbedding
  have hmem : ∀ a : Fin r, (emb a : U) ∈ Set.range vU := fun a ↦ hs_sub (emb a).2
  choose κ hκ using hmem
  refine ⟨κ, ?_⟩
  have hli_U : LinearIndependent K (fun a : Fin r ↦ vU (κ a)) := by
    have hli_bU : LinearIndependent K (fun a : Fin r ↦ bU (emb a)) :=
      bU.linearIndependent.comp emb emb.injective
    have hfun : (fun a : Fin r ↦ vU (κ a)) = (fun a : Fin r ↦ bU (emb a)) := by
      ext a : 1
      simp only [bU, Module.Basis.mk_apply]
      exact hκ a
    exact hfun ▸ hli_bU
  rw [linearIndependent_iff'] at hli_U ⊢
  intro t g hg a ha
  exact hli_U t g (Subtype.ext (by simpa [vU] using hg)) a ha

private lemma finrank_range_ge_iff_exists_submatrix_det_ne_zero
    {K V₁ W : Type*} [Field K] [AddCommGroup V₁] [AddCommGroup W] [Module K V₁] [Module K W]
    {m p : ℕ} (b₁ : Module.Basis (Fin m) K V₁) (bW : Module.Basis (Fin p) K W)
    (T : V₁ →ₗ[K] W) (r : ℕ) :
    r ≤ Module.finrank K (LinearMap.range T) ↔
      ∃ (ι : Fin r → Fin p) (κ : Fin r → Fin m),
        Matrix.det ((LinearMap.toMatrix b₁ bW T).submatrix ι κ) ≠ 0 := by
  have : FiniteDimensional K V₁ := Module.Basis.finiteDimensional_of_finite b₁
  have : FiniteDimensional K W := Module.Basis.finiteDimensional_of_finite bW
  constructor
  · intro hr
    have hrange_eq : LinearMap.range T = Submodule.span K (Set.range fun j : Fin m ↦ T (b₁ j)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [← b₁.sum_repr x, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact ⟨b₁ j, rfl⟩
    rw [hrange_eq] at hr
    obtain ⟨κ, hli_W⟩ := exists_fin_subfamily_linearIndependent (fun j ↦ T (b₁ j)) hr
    let V_sub : Submodule K W := Submodule.span K (Set.range fun b : Fin r ↦ T (b₁ (κ b)))
    let bV : Module.Basis (Fin r) K V_sub := Module.Basis.span hli_W
    have hfin_V : Module.finrank K V_sub = r := by
      rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
    let coordFunctional : Fin p → Module.Dual K V_sub := fun i ↦
      (Finsupp.lapply i).comp (bW.repr.toLinearMap.comp V_sub.subtype)
    have hspan_dual : Submodule.span K (Set.range coordFunctional) = ⊤ := by
      refine Submodule.span_eq_top_of_ne_zero fun v hv ↦ ?_
      by_contra! hall
      refine hv (Subtype.ext ?_)
      change (v : W) = 0
      apply bW.repr.injective
      rw [map_zero]
      ext i
      simpa [coordFunctional] using hall (coordFunctional i) ⟨i, rfl⟩
    have hr_dual : r ≤ Module.finrank K (Submodule.span K (Set.range coordFunctional)) := by
      rw [hspan_dual, finrank_top, Subspace.dual_finrank_eq, hfin_V]
    obtain ⟨ι, hli_ι⟩ := exists_fin_subfamily_linearIndependent coordFunctional hr_dual
    let bDual : Module.Basis (Fin r) K (Module.Dual K V_sub) :=
      basisOfLinearIndependentOfCardEqFinrank' (fun a ↦ coordFunctional (ι a)) hli_ι
        (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, hfin_V])
    refine ⟨ι, κ, ?_⟩
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.coe_mulVecLin] at hc
    let v : V_sub := ∑ b : Fin r, c b • bV b
    have hbDual_v : ∀ a : Fin r, bDual a v = 0 := by
      intro a
      have hrow := congr_fun hc a
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        Pi.zero_apply] at hrow
      have hval : bDual a v = ∑ b : Fin r, bW.repr (T (b₁ (κ b))) (ι a) * c b := by
        simp only [bDual, coe_basisOfLinearIndependentOfCardEqFinrank', v, map_sum, map_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hbV_coe : (bV b : W) = T (b₁ (κ b)) :=
          congr_arg Subtype.val (Module.Basis.span_apply hli_W b)
        simp [coordFunctional, hbV_coe, mul_comm]
      exact hval.trans hrow
    ext b₀
    change c b₀ = 0
    have hcb₀ : bV.coord b₀ v = c b₀ := by
      simp [v, Finsupp.single_apply]
    have hsum_dual : (∑ a : Fin r, bDual.repr (bV.coord b₀) a • bDual a) v =
        bV.coord b₀ v := by
      rw [bDual.sum_repr]
    rw [← hcb₀, ← hsum_dual, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, hbDual_v, mul_zero, Finset.sum_const_zero]
  · rintro ⟨ι, κ, hdet⟩
    let σ : (Fin r → K) →ₗ[K] LinearMap.range T :=
      { toFun := fun c ↦ ⟨∑ b : Fin r, c b • T (b₁ (κ b)),
          Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ⟨b₁ (κ b), rfl⟩⟩
        map_add' := fun c₁ c₂ ↦ by
          ext
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun d c ↦ by
          ext
          simp [mul_smul, Finset.smul_sum] }
    let π : W →ₗ[K] (Fin r → K) :=
      LinearMap.pi fun a ↦ (Finsupp.lapply (ι a)).comp bW.repr.toLinearMap
    have hπσ : ∀ c : Fin r → K, π ((LinearMap.range T).subtype (σ c)) =
        ((LinearMap.toMatrix b₁ bW T).submatrix ι κ).mulVec c := by
      intro c
      ext a
      simp [σ, π, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, mul_comm]
    have hinj_mulVec : Function.Injective ((LinearMap.toMatrix b₁ bW T).submatrix ι κ).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))
    have hinj_σ : Function.Injective σ := by
      intro c₁ c₂ hc
      apply hinj_mulVec
      rw [← hπσ, ← hπσ, hc]
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj_σ

variable {V₁ V₂ W : Type*}
  [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂]
  [ContinuousSMul ℝ V₂]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- On finite-dimensional real vector spaces `V₁, V₂, W` with `V₂` a Hausdorff topological vector
space over `ℝ` (in particular, any normed real space), `β.regularRightSet` is open in `V₂`. -/
theorem isOpen_regularRightSet [T2Space V₂] [FiniteDimensional ℝ V₂]
    (β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W) :
    IsOpen β.regularRightSet := by
  let b₁ := Module.finBasis ℝ V₁
  let bW := Module.finBasis ℝ W
  let r := β.maxRightRank
  let entryLinear : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ V₁) → (V₂ →ₗ[ℝ] ℝ) :=
    fun i j ↦ (Finsupp.lapply i).comp (bW.repr.toLinearMap.comp (β (b₁ j)))
  have hcont_entry : ∀ i j, Continuous (entryLinear i j) :=
    fun i j ↦ LinearMap.continuous_of_finiteDimensional (entryLinear i j)
  have hsub_eq : ∀ (z : V₂) (ι : Fin r → Fin (Module.finrank ℝ W))
      (κ : Fin r → Fin (Module.finrank ℝ V₁)),
      ((LinearMap.toMatrix b₁ bW (β.flip z)).submatrix ι κ) =
        Matrix.of fun a b ↦ entryLinear (ι a) (κ b) z := by
    intro z ι κ
    ext a b
    simp [entryLinear, LinearMap.toMatrix_apply]
  have heq : β.regularRightSet =
      ⋃ (ι : Fin r → Fin (Module.finrank ℝ W)) (κ : Fin r → Fin (Module.finrank ℝ V₁)),
        {z : V₂ | Matrix.det (Matrix.of fun a b : Fin r ↦ entryLinear (ι a) (κ b) z) ≠ 0} := by
    ext z
    simp only [mem_regularRightSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [le_antisymm_iff]
    simp only [β.le_maxRightRank z, true_and]
    rw [finrank_range_ge_iff_exists_submatrix_det_ne_zero b₁ bW (β.flip z) r]
    simp only [hsub_eq z]
  rw [heq]
  refine isOpen_iUnion fun ι ↦ isOpen_iUnion fun κ ↦ ?_
  have hcont_det : Continuous (fun z : V₂ ↦
      Matrix.det (Matrix.of fun a b : Fin r ↦ entryLinear (ι a) (κ b) z)) :=
    Continuous.matrix_det <| continuous_matrix fun a b ↦ hcont_entry (ι a) (κ b)
  exact isOpen_compl_singleton.preimage hcont_det

/-- For finite-dimensional real vector spaces `V₁, W` and any topological real vector space `V₂`
(in particular, any normed real space), `β.regularRightSet` is dense in `V₂`. -/
theorem dense_regularRightSet (β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W) :
    Dense β.regularRightSet := by
  let b₁ := Module.finBasis ℝ V₁
  let bW := Module.finBasis ℝ W
  let r := β.maxRightRank
  let entryLinear : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ V₁) → (V₂ →ₗ[ℝ] ℝ) :=
    fun i j ↦ (Finsupp.lapply i).comp (bW.repr.toLinearMap.comp (β (b₁ j)))
  obtain ⟨z₀, hz₀⟩ := β.regularRightSet_nonempty
  have hz₀_ge : r ≤ Module.finrank ℝ (LinearMap.range (β.flip z₀)) := by
    rw [mem_regularRightSet_iff.mp hz₀]
  obtain ⟨ι, κ, hdet₀⟩ :=
    (finrank_range_ge_iff_exists_submatrix_det_ne_zero b₁ bW (β.flip z₀) r).mp hz₀_ge
  intro z
  rw [mem_closure_iff_nhds]
  intro U hU
  let polyMat : Matrix (Fin r) (Fin r) (Polynomial ℝ) :=
    Matrix.of fun a b ↦
      Polynomial.C (entryLinear (ι a) (κ b) z) * (1 - Polynomial.X) +
        Polynomial.C (entryLinear (ι a) (κ b) z₀) * Polynomial.X
  let P : Polynomial ℝ := Matrix.det polyMat
  have hP_eval : ∀ t : ℝ, Polynomial.eval t P =
      Matrix.det ((LinearMap.toMatrix b₁ bW
        (β.flip ((1 - t) • z + t • z₀))).submatrix ι κ) := by
    intro t
    change (Polynomial.evalRingHom t) (Matrix.det polyMat) = _
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [polyMat, entryLinear, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Matrix.submatrix_apply,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lapply_apply,
      map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, LinearMap.toMatrix_apply,
      flip_apply, smul_eq_mul]
    ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hdet₀
    have h1 := hP_eval 1
    simp [hP0] at h1
    exact h1.symm
  let γ : ℝ → V₂ := fun t ↦ (1 - t) • z + t • z₀
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = z := by simp [γ]
  have hnhds : γ ⁻¹' U ∈ nhds (0 : ℝ) := hγ_cont.continuousAt (hγ0.symm ▸ hU)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hinf : (Set.Ioo (0 : ℝ) δ).Infinite := Set.Ioo_infinite hδ_pos
  have hfin : {t : ℝ | Polynomial.IsRoot P t}.Finite := Polynomial.finite_setOfPred_isRoot hP_ne
  obtain ⟨t, ht_Ioo, ht_nroot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨γ t, ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2
  · rw [mem_regularRightSet_iff]
    refine le_antisymm (β.le_maxRightRank (γ t)) ?_
    rw [finrank_range_ge_iff_exists_submatrix_det_ne_zero b₁ bW (β.flip (γ t)) r]
    refine ⟨ι, κ, ?_⟩
    rw [← hP_eval t]
    exact ht_nroot

end RegularRightSetTopological

/-! ### Right-evaluation kernels and Moore's nullity inequality -/

section MooreNullity

variable {V₁ V₂ W : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
  [Module ℝ V₁] [Module ℝ V₂] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace IsFlatBilin

/-- If `β` is flat and `x₀ ∈ ker (β.flip z₀)`, then `β x₀ y` is orthogonal to `range (β.flip z₀)`
for every `y : V₂`. -/
theorem apply_mem_orthogonal_range_flip_of_mem_ker_flip {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    (hβ : β.IsFlatBilin) {z₀ : V₂} {x₀ : V₁} (hx₀ : x₀ ∈ LinearMap.ker (β.flip z₀))
    (y : V₂) :
    β x₀ y ∈ (LinearMap.range (β.flip z₀))ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, rfl⟩
  rw [flip_apply, real_inner_comm, hβ.eq x₀ x y z₀]
  have hx₀' : β x₀ z₀ = 0 := hx₀
  simp [hx₀']

section FiniteLeft

variable [FiniteDimensional ℝ V₁]

/-- **Moore's Regular-Kernel Theorem** (Moore 1977, proof of Lemma 2): for a flat `ℝ`-bilinear map
`β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W` with `V₁` finite-dimensional and any regular element
`z₀ ∈ β.regularRightSet`, the right-evaluation kernel `ker (β.flip z₀)` equals the left kernel
`ker β` (requiring no topology or finite-dimensionality on `V₂` or `W`). -/
theorem ker_flip_eq_ker_of_mem_regularRightSet {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    (hβ : β.IsFlatBilin) {z₀ : V₂} (hz₀ : z₀ ∈ β.regularRightSet) :
    LinearMap.ker (β.flip z₀) = LinearMap.ker β := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · intro x₀ hx₀
    rw [LinearMap.mem_ker]
    ext y
    change β x₀ y = 0
    by_contra hne
    let U : Submodule ℝ W := LinearMap.range (β.flip z₀)
    let r : ℕ := Module.finrank ℝ U
    have hr_eq : r = β.maxRightRank := mem_regularRightSet_iff.mp hz₀
    let bU : OrthonormalBasis (Fin r) ℝ U := stdOrthonormalBasis ℝ U
    have hbU_mem : ∀ i : Fin r, (bU i : W) ∈ LinearMap.range (β.flip z₀) := fun i ↦ (bU i).2
    choose e he using hbU_mem
    have hnorm_pos : 0 < ‖β x₀ y‖ := norm_pos_iff.mpr hne
    let vLast : W := ‖β x₀ y‖⁻¹ • β x₀ y
    have hvLast_norm : ‖vLast‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have horth_xy : β x₀ y ∈ Uᗮ :=
      hβ.apply_mem_orthogonal_range_flip_of_mem_ker_flip hx₀ y
    let v : Fin (r + 1) → W := Fin.snoc (fun i : Fin r ↦ (bU i : W)) vLast
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [v, hvLast_norm]
      · have hmem : (bU j' : W) ∈ U := (bU j').2
        have h0 : inner ℝ (bU j' : W) (β x₀ y) = 0 :=
          (U.mem_orthogonal (β x₀ y)).mp horth_xy _ hmem
        simp only [v, vLast, Fin.snoc_last, Fin.snoc_castSucc]
        rw [ite_eq_right (Fin.castSucc_ne_last j').symm, real_inner_smul_left, real_inner_comm, h0,
          mul_zero]
      · have hmem : (bU i' : W) ∈ U := (bU i').2
        have h0 : inner ℝ (bU i' : W) (β x₀ y) = 0 :=
          (U.mem_orthogonal (β x₀ y)).mp horth_xy _ hmem
        simp only [v, vLast, Fin.snoc_last, Fin.snoc_castSucc]
        rw [ite_eq_right (Fin.castSucc_ne_last i'), real_inner_smul_right, h0, mul_zero]
      · simp only [v, Fin.snoc_castSucc, Fin.castSucc_inj]
        rw [← U.coe_inner]
        exact orthonormal_iff_ite.mp bU.orthonormal i' j'
    let C : ℝ := ∑ i : Fin r, ‖β (e i) y‖
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    let t : ℝ := (1 + C)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    let z : V₂ := z₀ + t • y
    let uVec : Fin (r + 1) → V₁ := Fin.snoc e (t⁻¹ • ‖β x₀ y‖⁻¹ • x₀)
    have hu_eval : ∀ i : Fin r, β (uVec i.castSucc) z = v i.castSucc + t • β (e i) y := by
      intro i
      simp only [uVec, z, Fin.snoc_castSucc, map_add, map_smul, v]
      have hei : β (e i) z₀ = (bU i : W) := he i
      rw [hei]
    have hu_last : β (uVec (Fin.last r)) z = v (Fin.last r) := by
      have hx₀_z₀ : β x₀ z₀ = 0 := hx₀
      simp only [uVec, z, v, vLast, Fin.snoc_last, map_add, map_smul, LinearMap.smul_apply,
        hx₀_z₀, smul_zero, zero_add, smul_smul]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
    have hli : LinearIndependent ℝ
        (fun j : Fin (r + 1) ↦ (⟨β (uVec j) z, ⟨uVec j, rfl⟩⟩ : LinearMap.range (β.flip z))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcW : ∑ j : Fin (r + 1), c j • β (uVec j) z = 0 := by
        simpa using congr_arg Subtype.val hc
      have hsum_v : ∑ j : Fin (r + 1), c j • v j =
          -(t • ∑ i : Fin r, c i.castSucc • β (e i) y) := by
        rw [Fin.sum_univ_castSucc] at hcW ⊢
        simp only [hu_eval, hu_last, smul_add, Finset.sum_add_distrib, smul_comm _ t] at hcW
        rw [add_right_comm, ← Finset.smul_sum] at hcW
        exact eq_neg_of_add_eq_zero_left hcW
      intro j₀
      by_contra hj₀
      obtain ⟨k, -, hk_max⟩ :=
        Finset.exists_max_image Finset.univ (fun j : Fin (r + 1) ↦ |c j|) ⟨j₀, Finset.mem_univ j₀⟩
      have hk_pos : 0 < |c k| := lt_of_lt_of_le (abs_pos.mpr hj₀) (hk_max j₀ (Finset.mem_univ j₀))
      have hinner_k : inner ℝ (v k) (∑ j : Fin (r + 1), c j • v j) = c k := by
        rw [inner_sum]
        have hite := orthonormal_iff_ite.mp hv_orth k
        simp [real_inner_smul_right, hite]
      have hcs : |c k| ≤ ‖∑ j : Fin (r + 1), c j • v j‖ := by
        calc
          |c k| = |inner ℝ (v k) (∑ j : Fin (r + 1), c j • v j)| := by rw [hinner_k]
          _ ≤ ‖v k‖ * ‖∑ j : Fin (r + 1), c j • v j‖ := abs_real_inner_le_norm _ _
          _ = ‖∑ j : Fin (r + 1), c j • v j‖ := by rw [hv_orth.norm_eq_one k, one_mul]
      have hbound : ‖∑ j : Fin (r + 1), c j • v j‖ ≤ t * (|c k| * C) := by
        rw [hsum_v, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
        calc
          ‖∑ i : Fin r, c i.castSucc • β (e i) y‖
            ≤ ∑ i : Fin r, ‖c i.castSucc • β (e i) y‖ := norm_sum_le _ _
          _ = ∑ i : Fin r, |c i.castSucc| * ‖β (e i) y‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i : Fin r, |c k| * ‖β (e i) y‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (hk_max i.castSucc (Finset.mem_univ _))
                (norm_nonneg _)
          _ = |c k| * C := by rw [← Finset.mul_sum]
      have hlt : t * (|c k| * C) < |c k| := by
        have htC : t * C < 1 := by
          dsimp [t]
          rw [inv_mul_lt_iff₀ (by linarith)]
          linarith
        calc
          t * (|c k| * C) = |c k| * (t * C) := by ring
          _ < |c k| * 1 := mul_lt_mul_of_pos_left htC hk_pos
          _ = |c k| := mul_one _
      linarith
    have hrank_le : r + 1 ≤ Module.finrank ℝ (LinearMap.range (β.flip z)) := by
      simpa using hli.fintype_card_le_finrank
    have hmax := β.le_maxRightRank z
    omega
  · rw [LinearMap.mem_ker] at hx ⊢
    simp [hx]

/-- For a flat `ℝ`-bilinear map `β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W` with `V₁` finite-dimensional,
`β.maxRightRank + Module.finrank ℝ (LinearMap.ker β) = Module.finrank ℝ V₁`. -/
theorem maxRightRank_add_finrank_ker_eq_finrank {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    (hβ : β.IsFlatBilin) :
    β.maxRightRank + Module.finrank ℝ (LinearMap.ker β) = Module.finrank ℝ V₁ := by
  obtain ⟨z₀, hz₀⟩ := β.regularRightSet_nonempty
  have hker := hβ.ker_flip_eq_ker_of_mem_regularRightSet hz₀
  rw [← mem_regularRightSet_iff.mp hz₀, ← hker]
  exact LinearMap.finrank_range_add_finrank_ker (β.flip z₀)

/-- **Moore's Nullity Inequality** (`ℕ` addition form): for a flat `ℝ`-bilinear map `β` with `V₁`
and `β.bilinSpan` finite-dimensional, `dim V₁ ≤ dim ker β + dim 𝒮(β)`. -/
theorem finrank_le_finrank_ker_add_finrank_bilinSpan {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) :
    Module.finrank ℝ V₁ ≤
      Module.finrank ℝ (LinearMap.ker β) + Module.finrank ℝ β.bilinSpan := by
  have h := hβ.maxRightRank_add_finrank_ker_eq_finrank
  have hle := β.maxRightRank_le_finrank_bilinSpan
  omega

/-- **Moore's Nullity Inequality** (`ℤ` subtraction form, Moore 1977, Lemma 2): for a flat
`ℝ`-bilinear map `β` with `V₁` and `β.bilinSpan` finite-dimensional,
`dim V₁ - dim 𝒮(β) ≤ dim ker β` in `ℤ`. -/
theorem sub_finrank_bilinSpan_le_finrank_ker {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) :
    (Module.finrank ℝ V₁ : ℤ) - Module.finrank ℝ β.bilinSpan ≤
      Module.finrank ℝ (LinearMap.ker β) := by
  have h := hβ.finrank_le_finrank_ker_add_finrank_bilinSpan
  omega

/-- **Moore's Nullity Inequality** (`ℕ` ambient codomain form): when `V₁` and `W` are
finite-dimensional, `dim V₁ ≤ dim ker β + dim W`. -/
theorem finrank_le_finrank_ker_add_finrank {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ W] (hβ : β.IsFlatBilin) :
    Module.finrank ℝ V₁ ≤ Module.finrank ℝ (LinearMap.ker β) + Module.finrank ℝ W :=
  hβ.finrank_le_finrank_ker_add_finrank_bilinSpan.trans
    (Nat.add_le_add_left β.bilinSpan.finrank_le _)

/-- **Moore's Nullity Inequality** (`ℤ` ambient codomain form, Moore 1977, Lemma 2): when `V₁` and
`W` are finite-dimensional, `dim V₁ - dim W ≤ dim ker β` in `ℤ`. -/
theorem sub_finrank_le_finrank_ker {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ W] (hβ : β.IsFlatBilin) :
    (Module.finrank ℝ V₁ : ℤ) - Module.finrank ℝ W ≤
      Module.finrank ℝ (LinearMap.ker β) := by
  have h := hβ.finrank_le_finrank_ker_add_finrank
  omega

end FiniteLeft

section FiniteRight

variable [FiniteDimensional ℝ V₂]

/-- Right-kernel form of **Moore's Nullity Inequality** (`ℕ` addition form): when `V₂` and
`β.bilinSpan` are finite-dimensional, `dim V₂ ≤ dim ker β.flip + dim 𝒮(β)`. -/
theorem finrank_le_finrank_ker_flip_add_finrank_bilinSpan {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) :
    Module.finrank ℝ V₂ ≤
      Module.finrank ℝ (LinearMap.ker β.flip) + Module.finrank ℝ β.bilinSpan := by
  have : FiniteDimensional ℝ β.flip.bilinSpan := by
    rw [β.bilinSpan_flip]
    infer_instance
  have h := hβ.flip.finrank_le_finrank_ker_add_finrank_bilinSpan
  rwa [β.bilinSpan_flip] at h

/-- Right-kernel form of **Moore's Nullity Inequality** (`ℤ` subtraction form): when `V₂` and
`β.bilinSpan` are finite-dimensional, `dim V₂ - dim 𝒮(β) ≤ dim ker β.flip` in `ℤ`. -/
theorem sub_finrank_bilinSpan_le_finrank_ker_flip {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) :
    (Module.finrank ℝ V₂ : ℤ) - Module.finrank ℝ β.bilinSpan ≤
      Module.finrank ℝ (LinearMap.ker β.flip) := by
  have h := hβ.finrank_le_finrank_ker_flip_add_finrank_bilinSpan
  omega

/-- Right-kernel ambient codomain form (`ℕ`): when `V₂` and `W` are finite-dimensional,
`dim V₂ ≤ dim ker β.flip + dim W`. -/
theorem finrank_le_finrank_ker_flip_add_finrank {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ W] (hβ : β.IsFlatBilin) :
    Module.finrank ℝ V₂ ≤
      Module.finrank ℝ (LinearMap.ker β.flip) + Module.finrank ℝ W :=
  hβ.flip.finrank_le_finrank_ker_add_finrank

/-- Right-kernel ambient codomain form (`ℤ`): when `V₂` and `W` are finite-dimensional,
`dim V₂ - dim W ≤ dim ker β.flip` in `ℤ`. -/
theorem sub_finrank_le_finrank_ker_flip {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ W] (hβ : β.IsFlatBilin) :
    (Module.finrank ℝ V₂ : ℤ) - Module.finrank ℝ W ≤
      Module.finrank ℝ (LinearMap.ker β.flip) :=
  hβ.flip.sub_finrank_le_finrank_ker

end FiniteRight

end IsFlatBilin

end MooreNullity

/-! ### Moore's diagonalization theorem for symmetric flat bilinear maps -/

section MooreDiagonalization

namespace IsFlatBilin

section AsymmetricSpanEq

variable {V₁ V₂ W : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
  [Module ℝ V₁] [Module ℝ V₂] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- If `β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W` is flat with `ker β = ⊥` and
`Module.finrank ℝ β.bilinSpan ≤ Module.finrank ℝ V₁`, then
`Module.finrank ℝ β.bilinSpan = Module.finrank ℝ V₁`. -/
theorem finrank_bilinSpan_eq_finrank {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) (hker : LinearMap.ker β = ⊥)
    (hle : Module.finrank ℝ β.bilinSpan ≤ Module.finrank ℝ V₁) :
    Module.finrank ℝ β.bilinSpan = Module.finrank ℝ V₁ := by
  refine le_antisymm hle ?_
  have h := hβ.finrank_le_finrank_ker_add_finrank_bilinSpan
  rw [hker, finrank_bot, zero_add] at h
  exact h

/-- Under the hypotheses of `LinearMap.IsFlatBilin.finrank_bilinSpan_eq_finrank`, for every
`z₀ ∈ β.regularRightSet` the right evaluation image `LinearMap.range (β.flip z₀)` equals
`β.bilinSpan`. -/
theorem range_flip_eq_bilinSpan_of_mem_regularRightSet {β : V₁ →ₗ[ℝ] V₂ →ₗ[ℝ] W}
    [FiniteDimensional ℝ β.bilinSpan] (hβ : β.IsFlatBilin) (hker : LinearMap.ker β = ⊥)
    (hle : Module.finrank ℝ β.bilinSpan ≤ Module.finrank ℝ V₁)
    {z₀ : V₂} (hz₀ : z₀ ∈ β.regularRightSet) :
    LinearMap.range (β.flip z₀) = β.bilinSpan := by
  refine Submodule.eq_of_le_of_finrank_eq (β.range_flip_le_bilinSpan z₀) ?_
  rw [hβ.finrank_bilinSpan_eq_finrank hker hle, mem_regularRightSet_iff.mp hz₀]
  have h := hβ.maxRightRank_add_finrank_ker_eq_finrank
  rw [hker, finrank_bot, add_zero] at h
  exact h

end AsymmetricSpanEq

section SymmetricDiagonalization

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- For a flat bilinear map `γ : V →ₗ[ℝ] V →ₗ[ℝ] W` with `ker γ = ⊥`,
`Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V`, and `z₀ ∈ γ.regularRightSet`, the right
evaluation map `y ↦ γ y z₀` restricts to an `ℝ`-linear isomorphism `V ≃ₗ[ℝ] γ.bilinSpan`. -/
noncomputable def regularRightEquiv {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) :
    V ≃ₗ[ℝ] γ.bilinSpan :=
  LinearEquiv.ofBijective (γ.bilinSpanRestrict.flip z₀) ⟨by
    rw [← LinearMap.ker_eq_bot]
    have hker_eq : LinearMap.ker (γ.bilinSpanRestrict.flip z₀) = LinearMap.ker (γ.flip z₀) := by
      ext y
      simp [Subtype.ext_iff]
    rw [hker_eq, hγ.ker_flip_eq_ker_of_mem_regularRightSet hz₀, hker], by
    rintro ⟨w, hw⟩
    rw [← hγ.range_flip_eq_bilinSpan_of_mem_regularRightSet hker hle hz₀] at hw
    rcases hw with ⟨y, rfl⟩
    exact ⟨y, Subtype.ext rfl⟩⟩

@[simp]
theorem coe_regularRightEquiv_apply {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) (y : V) :
    ((hγ.regularRightEquiv hker hle hz₀ y : γ.bilinSpan) : W) = γ y z₀ := by
  rfl

/-- The `ℝ`-linear operator family `L_x = γ(x, ·) ∘ (γ^{z₀})⁻¹` on `γ.bilinSpan` associated to a
regular element `z₀ ∈ γ.regularRightSet` in Moore's diagonalization theorem. -/
noncomputable def regularEnd {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) :
    V →ₗ[ℝ] Module.End ℝ γ.bilinSpan where
  toFun x := (γ.bilinSpanRestrict x).comp (hγ.regularRightEquiv hker hle hz₀).symm.toLinearMap
  map_add' x₁ x₂ := by
    ext w
    simp
  map_smul' c x := by
    ext w
    simp

@[simp]
theorem regularEnd_apply_regularRightEquiv {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) (x y : V) :
    hγ.regularEnd hker hle hz₀ x (hγ.regularRightEquiv hker hle hz₀ y) =
      γ.bilinSpanRestrict x y := by
  simp [regularEnd]

/-- When `γ` is symmetric (`γ.flip = γ`) and flat, every operator `L_x` on `γ.bilinSpan` is
self-adjoint (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_regularEnd {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hsymm : γ.flip = γ) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) (x : V) :
    (hγ.regularEnd hker hle hz₀ x).IsSymmetric := by
  let Φ := hγ.regularRightEquiv hker hle hz₀
  intro w₁ w₂
  obtain ⟨y₁, rfl⟩ := Φ.surjective w₁
  obtain ⟨y₂, rfl⟩ := Φ.surjective w₂
  have hsymm_eq : ∀ a b : V, γ a b = γ b a := fun a b ↦ congr($hsymm b a)
  rw [hγ.regularEnd_apply_regularRightEquiv, hγ.regularEnd_apply_regularRightEquiv,
    γ.bilinSpan.coe_inner, γ.bilinSpan.coe_inner]
  simp only [Φ, coe_bilinSpanRestrict_apply, coe_regularRightEquiv_apply]
  rw [hsymm_eq y₂ z₀, hγ.eq x z₀ y₁ y₂, hsymm_eq z₀ y₁, real_inner_comm]

/-- When `γ` is symmetric (`γ.flip = γ`) and flat, the operators `L_{x₁}` and `L_{x₂}` on
`γ.bilinSpan` commute for all `x₁, x₂ : V`. -/
theorem commute_regularEnd {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hsymm : γ.flip = γ) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V)
    {z₀ : V} (hz₀ : z₀ ∈ γ.regularRightSet) (x₁ x₂ : V) :
    Commute (hγ.regularEnd hker hle hz₀ x₁) (hγ.regularEnd hker hle hz₀ x₂) := by
  let Φ := hγ.regularRightEquiv hker hle hz₀
  let L := hγ.regularEnd hker hle hz₀
  have hL_symm : ∀ x, (L x).IsSymmetric :=
    hγ.isSymmetric_regularEnd hsymm hker hle hz₀
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  ext w₁ : 1
  refine ext_inner_right ℝ fun w₂ ↦ ?_
  obtain ⟨y₁, rfl⟩ := Φ.surjective w₁
  obtain ⟨y₂, rfl⟩ := Φ.surjective w₂
  simp only [LinearMap.comp_apply]
  rw [hL_symm x₁ (L x₂ (Φ y₁)) (Φ y₂), hL_symm x₂ (L x₁ (Φ y₁)) (Φ y₂)]
  simp only [L, Φ, regularEnd_apply_regularRightEquiv, Submodule.coe_inner,
    coe_bilinSpanRestrict_apply]
  rw [hγ.eq x₂ x₁ y₁ y₂, real_inner_comm]

private lemma exists_joint_eigenbasis {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hsymm : γ.flip = γ) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V) :
    ∃ (v : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (η : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ γ.bilinSpan)
      (lam : Fin (Module.finrank ℝ V) → (V →ₗ[ℝ] ℝ)),
      (∀ (x : V) (i : Fin (Module.finrank ℝ V)), γ x (v i) = lam i x • (η i : W)) ∧
      (∀ i j, i ≠ j → γ (v i) (v j) = 0) ∧
      (∀ i, lam i (v i) ≠ 0) := by
  classical
  have hsymm_eq : ∀ a b : V, γ a b = γ b a := fun a b ↦ congr($hsymm b a)
  let m := Module.finrank ℝ V
  have hdim : Module.finrank ℝ γ.bilinSpan = m :=
    hγ.finrank_bilinSpan_eq_finrank hker hle
  obtain ⟨zInit, hzInit⟩ := γ.regularRightSet_nonempty
  let Φ := hγ.regularRightEquiv hker hle hzInit
  let L := hγ.regularEnd hker hle hzInit
  let bV : Module.Basis (Fin m) ℝ V := Module.finBasis ℝ V
  let T : Fin m → Module.End ℝ γ.bilinSpan := fun k ↦ L (bV k)
  have hT_symm : ∀ k, (T k).IsSymmetric :=
    fun k ↦ hγ.isSymmetric_regularEnd hsymm hker hle hzInit (bV k)
  have hT_comm : Pairwise (Function.onFun Commute T) :=
    fun k₁ k₂ _ ↦ hγ.commute_regularEnd hsymm hker hle hzInit (bV k₁) (bV k₂)
  let Idx := ∀ k : Fin m, Module.End.Eigenvalues (T k)
  let jointSpace : Idx → Submodule ℝ γ.bilinSpan :=
    fun χ ↦ ⨅ k : Fin m, Module.End.eigenspace (T k) (χ k : ℝ)
  have hOrth : OrthogonalFamily ℝ (fun χ ↦ jointSpace χ) fun χ ↦ (jointSpace χ).subtypeₗᵢ := by
    intro χ₁ χ₂ hne
    have hval_ne : (fun k ↦ (χ₁ k : ℝ)) ≠ (fun k ↦ (χ₂ k : ℝ)) := by
      intro heq
      apply hne
      ext k
      exact Subtype.ext (congr_fun heq k)
    exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT_symm hval_ne
  have hiSup : ⨆ χ : Idx, jointSpace χ = ⊤ := by
    rw [eq_top_iff, ← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT_symm hT_comm,
      iSup_le_iff]
    intro α
    by_cases hbot : (⨅ k : Fin m, Module.End.eigenspace (T k) (α k)) = ⊥
    · rw [hbot]
      exact bot_le
    · have hα : ∀ k : Fin m, Module.End.HasEigenvalue (T k) (α k) := by
        intro k
        rw [Module.End.hasEigenvalue_iff]
        intro hk
        apply hbot
        rw [eq_bot_iff]
        exact (iInf_le (fun j ↦ Module.End.eigenspace (T j) (α j)) k).trans_eq hk
      exact le_iSup jointSpace (fun k ↦ ⟨α k, hα k⟩)
  have hInt : DirectSum.IsInternal jointSpace := by
    rw [hOrth.isInternal_iff, hiSup, Submodule.top_orthogonal_eq_bot]
  let η : OrthonormalBasis (Fin m) ℝ γ.bilinSpan :=
    hInt.subordinateOrthonormalBasis hdim hOrth
  let eigCoord : Fin m → Fin m → ℝ :=
    fun i k ↦ (hInt.subordinateOrthonormalBasisIndex hdim i hOrth k : ℝ)
  have hη_mem : ∀ (i k : Fin m), T k (η i) = eigCoord i k • η i := by
    intro i k
    have hmem := hInt.subordinateOrthonormalBasis_subordinate hdim i hOrth
    rw [Submodule.mem_iInf] at hmem
    exact Module.End.mem_eigenspace_iff.mp (hmem k)
  let lam : Fin m → (V →ₗ[ℝ] ℝ) :=
    fun i ↦ (Finsupp.linearCombination ℝ (eigCoord i)).comp bV.repr.toLinearMap
  have hL_η : ∀ (i : Fin m) (x : V), L x (η i) = lam i x • η i := by
    intro i x
    conv_lhs => rw [← bV.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    have hsum : ∑ k : Fin m, bV.repr x k • L (bV k) (η i) =
        (∑ k : Fin m, bV.repr x k * eigCoord i k) • η i := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change bV.repr x k • T k (η i) = (bV.repr x k * eigCoord i k) • η i
      rw [hη_mem i k, smul_smul]
    rw [hsum]
    congr 1
    simp [lam, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  let v : Module.Basis (Fin m) ℝ V := η.toBasis.map Φ.symm
  have hγ_v : ∀ (x : V) (i : Fin m), γ x (v i) = lam i x • (η i : W) := by
    intro x i
    have hsub : γ.bilinSpanRestrict x (v i) = lam i x • η i := by
      rw [← hγ.regularEnd_apply_regularRightEquiv hker hle hzInit x (v i)]
      simp only [v, Φ, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
        OrthonormalBasis.coe_toBasis]
      exact hL_η i x
    exact congr_arg Subtype.val hsub
  have hlam_off : ∀ i j : Fin m, i ≠ j → lam i (v j) = 0 := by
    intro i j hij
    have heq : lam i (v j) • (η i : W) = lam j (v i) • (η j : W) := by
      rw [← hγ_v (v j) i, hsymm_eq (v j) (v i), hγ_v (v i) j]
    have hinner := congr_arg (inner ℝ (η i : W)) heq
    have horth_ij : inner ℝ (η i : W) (η j : W) = 0 := by
      rw [← γ.bilinSpan.coe_inner]
      exact η.orthonormal.inner_eq_zero hij
    have hnorm_i : inner ℝ (η i : W) (η i : W) = 1 := by
      rw [← γ.bilinSpan.coe_inner, real_inner_self_eq_norm_sq,
        η.orthonormal.norm_eq_one i, one_pow]
    rw [real_inner_smul_right, real_inner_smul_right, hnorm_i, horth_ij, mul_one,
      mul_zero] at hinner
    exact hinner
  have hγ_v_off : ∀ i j : Fin m, i ≠ j → γ (v i) (v j) = 0 := by
    intro i j hij
    rw [hγ_v (v i) j, hlam_off j i hij.symm, zero_smul]
  have hlam_diag_ne : ∀ i : Fin m, lam i (v i) ≠ 0 := by
    intro i h0
    have hv_ker : v i ∈ LinearMap.ker γ := by
      rw [LinearMap.mem_ker]
      ext y
      change γ (v i) y = 0
      rw [← v.sum_repr y, map_sum, Finset.sum_eq_zero]
      intro j _
      rw [map_smul]
      by_cases hij : i = j
      · subst hij
        rw [hγ_v (v i) i, h0, zero_smul, smul_zero]
      · rw [hγ_v_off i j hij, smul_zero]
    rw [hker, Submodule.mem_bot] at hv_ker
    exact v.ne_zero i hv_ker
  exact ⟨v, η, lam, hγ_v, hγ_v_off, hlam_diag_ne⟩

/-- **Moore's Diagonalization Theorem** (Moore 1977, Theorem 2): if `V` is a finite-dimensional
real vector space, `W` is a real inner product space, and `γ : V →ₗ[ℝ] V →ₗ[ℝ] W` is a symmetric
flat `ℝ`-bilinear map with `ker γ = ⊥` and `Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V`,
then there exists a basis `u` of `V` indexed by `Fin (Module.finrank ℝ V)` such that:
1. `γ (u i) (u j) = 0` for all `i ≠ j`;
2. `ρ i := γ (u i) (u i)` are orthonormal in `W` (hence nonzero) and span `γ.bilinSpan`;
3. `z₀ = ∑ i, u i` belongs to `γ.regularRightSet`, with `γ (u i) z₀ = ρ i` and
   `γ (∑ j, (j + 1) • u j) (u i) = (i + 1) • ρ i` for every `i`. -/
theorem exists_orthonormal_diag_basis {γ : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hγ : γ.IsFlatBilin) (hsymm : γ.flip = γ) (hker : LinearMap.ker γ = ⊥)
    (hle : Module.finrank ℝ γ.bilinSpan ≤ Module.finrank ℝ V) :
    ∃ u : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      (∀ i j, i ≠ j → γ (u i) (u j) = 0) ∧
      Orthonormal ℝ (fun i ↦ γ (u i) (u i)) ∧
      Submodule.span ℝ (Set.range fun i ↦ γ (u i) (u i)) = γ.bilinSpan ∧
      (∑ i, u i) ∈ γ.regularRightSet ∧
      (∀ i, γ (u i) (∑ j, u j) = γ (u i) (u i)) ∧
      (∀ i : Fin (Module.finrank ℝ V),
        γ (∑ j : Fin (Module.finrank ℝ V), ((j : ℕ) + 1 : ℝ) • u j) (u i) =
          ((i : ℕ) + 1 : ℝ) • γ (u i) (u i)) := by
  classical
  let m := Module.finrank ℝ V
  have hdim : Module.finrank ℝ γ.bilinSpan = m :=
    hγ.finrank_bilinSpan_eq_finrank hker hle
  obtain ⟨v, η, lam, hγ_v, hγ_v_off, hlam_diag_ne⟩ :=
    exists_joint_eigenbasis hγ hsymm hker hle
  let scaleUnit : Fin m → ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt |lam i (v i)|)⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hlam_diag_ne i))))
  let u : Module.Basis (Fin m) ℝ V := v.unitsSMul scaleUnit
  have hu_apply : ∀ i : Fin m, u i = (Real.sqrt |lam i (v i)|)⁻¹ • v i := by
    intro i
    dsimp only [u, scaleUnit]
    rw [v.unitsSMul_apply i, Units.smul_def, Units.val_mk0]
  have hdiag : ∀ i j : Fin m, i ≠ j → γ (u i) (u j) = 0 := by
    intro i j hij
    rw [hu_apply i, hu_apply j, map_smul₂, map_smul, hγ_v_off i j hij, smul_zero, smul_zero]
  let ε : Fin m → ℝ := fun i ↦ |lam i (v i)|⁻¹ * lam i (v i)
  have hε_abs : ∀ i : Fin m, |ε i| = 1 := by
    intro i
    have hpos : 0 < |lam i (v i)| := abs_pos.mpr (hlam_diag_ne i)
    dsimp [ε]
    rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ hpos.ne']
  have hρ_eq : ∀ i : Fin m, γ (u i) (u i) = ε i • (η i : W) := by
    intro i
    have hpos : 0 ≤ |lam i (v i)| := abs_nonneg _
    rw [hu_apply i, map_smul₂, map_smul, hγ_v (v i) i, smul_smul, smul_smul]
    congr 1
    dsimp only [ε]
    rw [← mul_inv, Real.mul_self_sqrt hpos]
  have horth : Orthonormal ℝ (fun i : Fin m ↦ γ (u i) (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hρ_eq i, hρ_eq j, real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      have hnorm_i : inner ℝ (η i : W) (η i : W) = 1 := by
        rw [← γ.bilinSpan.coe_inner, real_inner_self_eq_norm_sq,
          η.orthonormal.norm_eq_one i, one_pow]
      have hε_sq : ε i * ε i = 1 := by
        have h := congr_arg (· ^ 2) (hε_abs i)
        simpa [sq_abs, sq] using h
      rw [ite_eq_left rfl, hnorm_i, mul_one]
      exact hε_sq
    · have horth_ij : inner ℝ (η i : W) (η j : W) = 0 := by
        rw [← γ.bilinSpan.coe_inner]
        exact η.orthonormal.inner_eq_zero hij
      rw [ite_eq_right hij, horth_ij, mul_zero, mul_zero]
  have hspan : Submodule.span ℝ (Set.range fun i : Fin m ↦ γ (u i) (u i)) = γ.bilinSpan := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact γ.apply_mem_bilinSpan (u i) (u i)
    · have hη_span : Submodule.span ℝ (Set.range fun i : Fin m ↦ (η i : W)) = γ.bilinSpan := by
        have htop : Submodule.span ℝ (Set.range η) = (⊤ : Submodule ℝ γ.bilinSpan) :=
          η.toBasis.span_eq
        have hmap := congr_arg (Submodule.map γ.bilinSpan.subtype) htop
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
          at hmap
        exact hmap
      rw [← hη_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hε_ne : ε i ≠ 0 := by
        intro h0
        have := hε_abs i
        simp [h0] at this
      have hmem : ε i • (η i : W) ∈
          Submodule.span ℝ (Set.range fun j : Fin m ↦ γ (u j) (u j)) := by
        rw [← hρ_eq i]
        exact Submodule.subset_span ⟨i, rfl⟩
      simpa [smul_smul, inv_mul_cancel₀ hε_ne] using Submodule.smul_mem _ (ε i)⁻¹ hmem
  have hz₀_eval : ∀ i : Fin m, γ (u i) (∑ j : Fin m, u j) = γ (u i) (u i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i]
    · intro j _ hij
      exact hdiag i j hij.symm
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hz₀_reg : (∑ j : Fin m, u j) ∈ γ.regularRightSet := by
    rw [mem_regularRightSet_iff]
    have hrange : LinearMap.range (γ.flip (∑ j : Fin m, u j)) = γ.bilinSpan := by
      refine le_antisymm (γ.range_flip_le_bilinSpan _) ?_
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨u i, hz₀_eval i⟩
    have hmax : γ.maxRightRank = m := by
      have h := hγ.maxRightRank_add_finrank_ker_eq_finrank
      rw [hker, finrank_bot, add_zero] at h
      exact h
    rw [hrange, hdim, hmax]
  have hx₀_eval : ∀ i : Fin m,
      γ (∑ j : Fin m, ((j : ℕ) + 1 : ℝ) • u j) (u i) =
        ((i : ℕ) + 1 : ℝ) • γ (u i) (u i) := by
    intro i
    rw [map_sum₂, Finset.sum_eq_single i]
    · exact map_smul₂ γ _ (u i) (u i)
    · intro j _ hij
      rw [map_smul₂, hdiag j i hij, smul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  exact ⟨u, hdiag, horth, hspan, hz₀_reg, hz₀_eval, hx₀_eval⟩

end SymmetricDiagonalization

end IsFlatBilin

end MooreDiagonalization

/-! ### Concrete positive diagonal witness and non-flat sharpness counterexample -/

section Witnesses

/-- Coordinatewise diagonal product on `EuclideanSpace ℝ (Fin 2)`, serving as a concrete
non-degenerate symmetric flat bilinear map witness for Moore's theorems. -/
noncomputable def diagFlatBilin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x.ofLp i * y.ofLp i)
    (fun x₁ x₂ y ↦ by
      ext i
      simp [add_mul])
    (fun c x y ↦ by
      ext i
      simp [mul_assoc])
    (fun x y₁ y₂ ↦ by
      ext i
      simp [mul_add])
    (fun c x y ↦ by
      ext i
      simp [mul_left_comm])

@[simp]
theorem diagFlatBilin_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (diagFlatBilin x y).ofLp i = x.ofLp i * y.ofLp i := by
  rfl

/-- `LinearMap.diagFlatBilin` is a flat `ℝ`-bilinear map. -/
theorem isFlatBilin_diagFlatBilin : diagFlatBilin.IsFlatBilin := by
  intro x₁ y₁ x₂ y₂
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagFlatBilin_apply]
  ring

/-- `LinearMap.diagFlatBilin` is symmetric. -/
@[simp]
theorem flip_diagFlatBilin : diagFlatBilin.flip = diagFlatBilin := by
  ext x y i
  simp [mul_comm]

/-- `LinearMap.diagFlatBilin` has trivial kernel. -/
@[simp]
theorem ker_diagFlatBilin : LinearMap.ker diagFlatBilin = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  ext i
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i)
    (congr_fun (congr_arg DFunLike.coe hx) (WithLp.toLp 2 fun _ ↦ (1 : ℝ)))
  simpa using h1

/-- `LinearMap.diagFlatBilin` has full image span `⊤`. -/
@[simp]
theorem bilinSpan_diagFlatBilin : diagFlatBilin.bilinSpan = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = diagFlatBilin w (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
    ext i
    simp
  rw [hw]
  exact diagFlatBilin.apply_mem_bilinSpan _ _

/-- `LinearMap.diagFlatBilin.bilinSpan` has real dimension `2`. -/
theorem finrank_bilinSpan_diagFlatBilin :
    Module.finrank ℝ diagFlatBilin.bilinSpan = 2 := by
  rw [bilinSpan_diagFlatBilin, finrank_top, finrank_euclideanSpace_fin]

/-- Sharpness counterexample `β : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`
given by `β (x₀, x₁, x₂) (y₀, y₁) = (x₀ y₀ + x₁ y₁, x₁ y₀ + x₂ y₁)`. -/
noncomputable def nonFlatCounterexampleBilin :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ WithLp.toLp 2 ![x 0 * y 0 + x 1 * y 1, x 1 * y 0 + x 2 * y 1])
    (fun x₁ x₂ y ↦ by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by
      ext i
      fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by
      ext i
      fin_cases i <;> simp <;> ring)

@[simp]
theorem nonFlatCounterexampleBilin_apply_zero (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    (nonFlatCounterexampleBilin x y).ofLp 0 = x 0 * y 0 + x 1 * y 1 := by
  rfl

@[simp]
theorem nonFlatCounterexampleBilin_apply_one (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    (nonFlatCounterexampleBilin x y).ofLp 1 = x 1 * y 0 + x 2 * y 1 := by
  rfl

/-- `LinearMap.nonFlatCounterexampleBilin` is not flat. -/
theorem not_isFlatBilin_nonFlatCounterexampleBilin :
    ¬ nonFlatCounterexampleBilin.IsFlatBilin := by
  intro hflat
  have h := hflat ![1, 0, 0] ![0, 1, 0] ![1, 0] ![0, 1]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
  norm_num [RCLike.inner_apply] at h

/-- `LinearMap.nonFlatCounterexampleBilin` has trivial left kernel. -/
@[simp]
theorem ker_nonFlatCounterexampleBilin :
    LinearMap.ker nonFlatCounterexampleBilin = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hf₁ := congr_fun (congr_arg DFunLike.coe hx) ![1, 0]
  have hf₂ := congr_fun (congr_arg DFunLike.coe hx) ![0, 1]
  have hx₀ : x 0 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hf₁
  have hx₁ : x 1 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hf₁
  have hx₂ : x 2 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hf₂
  ext i
  fin_cases i
  · exact hx₀
  · exact hx₁
  · exact hx₂

/-- `LinearMap.nonFlatCounterexampleBilin` has full image span `⊤`. -/
@[simp]
theorem bilinSpan_nonFlatCounterexampleBilin :
    nonFlatCounterexampleBilin.bilinSpan = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : w = nonFlatCounterexampleBilin ![w.ofLp 0, w.ofLp 1, 0] ![1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hw]
  exact nonFlatCounterexampleBilin.apply_mem_bilinSpan _ _

/-- Sharpness of flatness in Moore's nullity inequality: `LinearMap.nonFlatCounterexampleBilin`
satisfies `dim ker β = 0 < 1 = 3 - 2 = dim ℝ³ - dim 𝒮(β)`. -/
theorem finrank_ker_lt_sub_finrank_bilinSpan_nonFlatCounterexampleBilin :
    (Module.finrank ℝ (LinearMap.ker nonFlatCounterexampleBilin) : ℤ) <
      (Module.finrank ℝ (Fin 3 → ℝ) : ℤ) -
        Module.finrank ℝ nonFlatCounterexampleBilin.bilinSpan := by
  rw [ker_nonFlatCounterexampleBilin, finrank_bot,
    bilinSpan_nonFlatCounterexampleBilin, finrank_top, finrank_euclideanSpace_fin,
    Module.finrank_fin_fun]
  norm_num

end Witnesses

end LinearMap
