module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

/-!
# Range-Restricted Moore–Penrose Pseudoinverse on Hilbert Spaces

For a continuous linear operator $A : H_1 \to H_2$ between Hilbert spaces whose range need not be
closed (such as compact or trace-class covariance operators in infinite dimensions), the algebraic
Moore–Penrose pseudoinverse $A^{\dagger}$ is defined on
$\mathrm{Ran}(A) \oplus \mathrm{Ran}(A)^{\perp}$
by mapping each $y \in \mathrm{Ran}(A)$ to the unique vector $x \in \ker(A)^{\perp}$ satisfying
$A x = y$. This module develops the range-restricted Moore–Penrose pseudoinverse
`ContinuousLinearMap.rangePseudoInverse` without requiring `IsClosed (A.range : Set H₂)`.

## Main declarations

* `ContinuousLinearMap.existsUnique_mem_ker_orthogonal_of_mem_range`: existence and uniqueness of
  the preimage of $y \in \mathrm{Ran}(A)$ inside $\ker(A)^{\perp}$.
* `ContinuousLinearMap.rangePseudoInverse`: the canonical preimage
  $A^{\dagger} y \in \ker(A)^{\perp}$ for `hy : y ∈ A.range`.
* `ContinuousLinearMap.apply_rangePseudoInverse`: right-inverse identity $A (A^{\dagger} y) = y$.
* `ContinuousLinearMap.rangePseudoInverse_apply_self`: left-projection identity
  $A^{\dagger} (A x) = \Pi_{\ker(A)^{\perp}} x$.
* `ContinuousLinearMap.norm_rangePseudoInverse_le_of_eq`: minimal-norm property among all preimages.
* `ContinuousLinearMap.inner_rangePseudoInverse_eq_of_isSelfAdjoint`: symmetry of $A^{\dagger}$ on
  $\mathrm{Ran}(A)$ when $A$ is self-adjoint.
* `ContinuousLinearMap.rangePseudoInverse_eq_moorePenrose`: agreement with the bounded
  Moore–Penrose pseudoinverse `ContinuousLinearMap.moorePenrose` whenever $\mathrm{Ran}(A)$ is
  closed.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

private lemma ker_isClosed {𝕜 : Type*} {H₁ : Type*} {H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] (A : H₁ →L[𝕜] H₂) :
    IsClosed (A.ker : Set H₁) :=
  isClosed_singleton.preimage A.continuous

section RangePseudoInverse

variable {𝕜 : Type*} {H₁ : Type*} {H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Every element `y ∈ A.range` of a continuous linear operator `A : H₁ →L[𝕜] H₂` on a complete
inner product space has a unique preimage `x ∈ A.kerᗮ` with `A x = y`. -/
theorem existsUnique_mem_ker_orthogonal_of_mem_range (A : H₁ →L[𝕜] H₂) {y : H₂}
    (hy : y ∈ A.range) : ∃! x : H₁, x ∈ A.kerᗮ ∧ A x = y := by
  have hker : IsClosed (A.ker : Set H₁) := ker_isClosed A
  have : CompleteSpace A.ker := hker.completeSpace_coe
  rcases hy with ⟨x₀, rfl⟩
  have hker_mem : x₀ - A.kerᗮ.starProjection x₀ ∈ A.ker := by
    have hval : (A.kerᗮ.starProjection x₀ : H₁) = x₀ - A.ker.starProjection x₀ :=
      Submodule.starProjection_orthogonal_val x₀
    have heq : x₀ - (A.kerᗮ.starProjection x₀ : H₁) = A.ker.starProjection x₀ := by
      rw [hval, sub_sub_cancel]
    rw [heq]
    exact A.ker.starProjection_apply_mem x₀
  have hmap_proj : A (A.kerᗮ.starProjection x₀) = A x₀ := by
    have h0 : A (x₀ - A.kerᗮ.starProjection x₀) = 0 := hker_mem
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨A.kerᗮ.starProjection x₀, ⟨A.kerᗮ.starProjection_apply_mem x₀, hmap_proj⟩, ?_⟩
  rintro x ⟨hx_orth, hx_eq⟩
  have hdiff_ker : x - A.kerᗮ.starProjection x₀ ∈ A.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hx_eq, hmap_proj]
    exact sub_self _
  have hdiff_orth : x - A.kerᗮ.starProjection x₀ ∈ A.kerᗮ :=
    A.kerᗮ.sub_mem hx_orth (A.kerᗮ.starProjection_apply_mem x₀)
  have hzero : x - A.kerᗮ.starProjection x₀ = 0 :=
    Submodule.disjoint_def.mp A.ker.orthogonal_disjoint _ hdiff_ker hdiff_orth
  exact sub_eq_zero.mp hzero

/-- The range-restricted Moore–Penrose pseudoinverse `A† y ∈ A.kerᗮ` of `y ∈ A.range`, defined
without requiring `A.range` to be closed. -/
noncomputable def rangePseudoInverse (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range) : H₁ :=
  (A.existsUnique_mem_ker_orthogonal_of_mem_range hy).choose

/-- `A.rangePseudoInverse hy` lies in `A.kerᗮ`. -/
@[simp]
theorem rangePseudoInverse_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range) :
    A.rangePseudoInverse hy ∈ A.kerᗮ :=
  (A.existsUnique_mem_ker_orthogonal_of_mem_range hy).choose_spec.1.1

/-- `A (A.rangePseudoInverse hy) = y` for every `hy : y ∈ A.range`. -/
@[simp]
theorem apply_rangePseudoInverse (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range) :
    A (A.rangePseudoInverse hy) = y :=
  (A.existsUnique_mem_ker_orthogonal_of_mem_range hy).choose_spec.1.2

/-- Uniqueness characterization of `A.rangePseudoInverse hy` in `A.kerᗮ`. -/
theorem eq_rangePseudoInverse_of_mem_ker_orthogonal (A : H₁ →L[𝕜] H₂) {y : H₂}
    (hy : y ∈ A.range) {x : H₁} (hx_orth : x ∈ A.kerᗮ) (hx_eq : A x = y) :
    x = A.rangePseudoInverse hy :=
  (A.existsUnique_mem_ker_orthogonal_of_mem_range hy).choose_spec.2 x ⟨hx_orth, hx_eq⟩

/-- `A.rangePseudoInverse` maps `0` to `0`. -/
@[simp]
theorem rangePseudoInverse_zero (A : H₁ →L[𝕜] H₂) :
    A.rangePseudoInverse (A.range.zero_mem) = 0 :=
  (A.eq_rangePseudoInverse_of_mem_ker_orthogonal A.range.zero_mem A.kerᗮ.zero_mem
    (map_zero A)).symm

/-- Additivity of `A.rangePseudoInverse` on `A.range`. -/
theorem rangePseudoInverse_add (A : H₁ →L[𝕜] H₂) {y₁ y₂ : H₂}
    (hy₁ : y₁ ∈ A.range) (hy₂ : y₂ ∈ A.range) :
    A.rangePseudoInverse (A.range.add_mem hy₁ hy₂) =
      A.rangePseudoInverse hy₁ + A.rangePseudoInverse hy₂ := by
  refine (A.eq_rangePseudoInverse_of_mem_ker_orthogonal (A.range.add_mem hy₁ hy₂) ?_ ?_).symm
  · exact A.kerᗮ.add_mem (A.rangePseudoInverse_mem_ker_orthogonal hy₁)
      (A.rangePseudoInverse_mem_ker_orthogonal hy₂)
  · rw [map_add, A.apply_rangePseudoInverse hy₁, A.apply_rangePseudoInverse hy₂]

/-- Scalar homogeneity of `A.rangePseudoInverse` on `A.range`. -/
theorem rangePseudoInverse_smul (A : H₁ →L[𝕜] H₂) (c : 𝕜) {y : H₂} (hy : y ∈ A.range) :
    A.rangePseudoInverse (A.range.smul_mem c hy) = c • A.rangePseudoInverse hy := by
  refine (A.eq_rangePseudoInverse_of_mem_ker_orthogonal (A.range.smul_mem c hy) ?_ ?_).symm
  · exact A.kerᗮ.smul_mem c (A.rangePseudoInverse_mem_ker_orthogonal hy)
  · rw [map_smul, A.apply_rangePseudoInverse hy]

/-- Left-projection identity: `A† (A x)` is the orthogonal projection of `x` onto `A.kerᗮ`. -/
@[simp]
theorem rangePseudoInverse_apply_self (A : H₁ →L[𝕜] H₂) (x : H₁) :
    A.rangePseudoInverse (LinearMap.mem_range_self (A : H₁ →ₗ[𝕜] H₂) x) =
      A.kerᗮ.starProjection x := by
  have hker : IsClosed (A.ker : Set H₁) := ker_isClosed A
  have : CompleteSpace A.ker := hker.completeSpace_coe
  refine (A.eq_rangePseudoInverse_of_mem_ker_orthogonal
    (LinearMap.mem_range_self (A : H₁ →ₗ[𝕜] H₂) x)
    (A.kerᗮ.starProjection_apply_mem x) ?_).symm
  have hval : (A.kerᗮ.starProjection x : H₁) = x - A.ker.starProjection x :=
    Submodule.starProjection_orthogonal_val x
  have hsub : x - (A.kerᗮ.starProjection x : H₁) ∈ A.ker := by
    rw [hval, sub_sub_cancel]
    exact A.ker.starProjection_apply_mem x
  have h0 : A (x - A.kerᗮ.starProjection x) = 0 := hsub
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Minimal-norm property: `A† y` has minimal norm among all `x ∈ H₁` solving `A x = y`. -/
theorem norm_rangePseudoInverse_le_of_eq (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range)
    {x : H₁} (hx : A x = y) : ‖A.rangePseudoInverse hy‖ ≤ ‖x‖ := by
  have hker : IsClosed (A.ker : Set H₁) := ker_isClosed A
  have : CompleteSpace A.ker := hker.completeSpace_coe
  have hproj : A.rangePseudoInverse hy = A.kerᗮ.starProjection x := by
    subst hx
    exact A.rangePseudoInverse_apply_self x
  rw [hproj]
  exact A.kerᗮ.norm_starProjection_apply_le x

/-- Unique minimal-norm characterization of `A.rangePseudoInverse hy`. -/
theorem eq_rangePseudoInverse_of_eq_of_norm_le (A : H₁ →L[𝕜] H₂) {y : H₂} (hy : y ∈ A.range)
    {x : H₁} (hx : A x = y) (hnorm : ‖x‖ ≤ ‖A.rangePseudoInverse hy‖) :
    x = A.rangePseudoInverse hy := by
  have hker : IsClosed (A.ker : Set H₁) := ker_isClosed A
  have : CompleteSpace A.ker := hker.completeSpace_coe
  have hproj : A.rangePseudoInverse hy = A.kerᗮ.starProjection x := by
    subst hx
    exact A.rangePseudoInverse_apply_self x
  rw [hproj] at hnorm ⊢
  have hpyth : ‖x‖ ^ 2 = ‖A.kerᗮ.starProjection x‖ ^ 2 + ‖A.ker.starProjection x‖ ^ 2 := by
    have hsum : A.kerᗮ.starProjection x + A.ker.starProjection x = x := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    have horth : ⟪A.kerᗮ.starProjection x, A.ker.starProjection x⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal
        (A.ker.starProjection_apply_mem x) (A.kerᗮ.starProjection_apply_mem x)
    calc
      ‖x‖ ^ 2 = ‖A.kerᗮ.starProjection x + A.ker.starProjection x‖ ^ 2 := by rw [hsum]
      _ = ‖A.kerᗮ.starProjection x‖ ^ 2 + ‖A.ker.starProjection x‖ ^ 2 := by
          simp only [sq]
          exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsq_le : ‖x‖ ^ 2 ≤ ‖A.kerᗮ.starProjection x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hker0 : ‖A.ker.starProjection x‖ = 0 := by
    have h0 : ‖A.ker.starProjection x‖ ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  have hker_eq : A.ker.starProjection x = 0 := norm_eq_zero.mp hker0
  rw [Submodule.starProjection_orthogonal_val, hker_eq, sub_zero]

/-- For a self-adjoint operator `A : H₁ →L[𝕜] H₁`, `A.rangePseudoInverse` is symmetric on
`A.range`: `⟪A† y₁, y₂⟫ = ⟪y₁, A† y₂⟫`. -/
theorem inner_rangePseudoInverse_eq_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {y₁ y₂ : H} (hy₁ : y₁ ∈ A.range) (hy₂ : y₂ ∈ A.range) :
    ⟪A.rangePseudoInverse hy₁, y₂⟫_𝕜 = ⟪y₁, A.rangePseudoInverse hy₂⟫_𝕜 := by
  calc
    ⟪A.rangePseudoInverse hy₁, y₂⟫_𝕜
        = ⟪A.rangePseudoInverse hy₁, A (A.rangePseudoInverse hy₂)⟫_𝕜 := by
            rw [A.apply_rangePseudoInverse hy₂]
    _ = ⟪A.adjoint (A.rangePseudoInverse hy₁), A.rangePseudoInverse hy₂⟫_𝕜 :=
          (A.adjoint_inner_left _ _).symm
    _ = ⟪A (A.rangePseudoInverse hy₁), A.rangePseudoInverse hy₂⟫_𝕜 := by
          rw [isSelfAdjoint_iff'.mp hA]
    _ = ⟪y₁, A.rangePseudoInverse hy₂⟫_𝕜 := by
          rw [A.apply_rangePseudoInverse hy₁]

/-- When `A.range` is closed, `A.rangePseudoInverse hy` coincides with the bounded Moore–Penrose
pseudoinverse `A.moorePenrose hA y`. -/
theorem rangePseudoInverse_eq_moorePenrose [CompleteSpace H₂] (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.range) :
    A.rangePseudoInverse hy = A.moorePenrose hA y := by
  refine (A.eq_rangePseudoInverse_of_mem_ker_orthogonal hy
    (A.moorePenrose_apply_mem_ker_orthogonal hA y) ?_).symm
  exact A.apply_moorePenrose_of_mem_range hA hy

end RangePseudoInverse

end ContinuousLinearMap
