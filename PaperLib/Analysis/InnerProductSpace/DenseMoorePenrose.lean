module

public import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries

/-!
# Dense-Domain Moore–Penrose Pseudoinverses and Normal-Equation Least Squares

General dense-domain (unbounded) Moore–Penrose pseudoinverse theory and normal-equation
least-squares solvability for arbitrary bounded linear operators `A : E →L[𝕜] F` between complete
Hilbert spaces over `𝕜` (`[RCLike 𝕜]`), without assuming that `LinearMap.range A` is closed
(following Engl, Hanke, and Neubauer, *Regularization of Inverse Problems*, 1996).

For any bounded linear operator `A : E →L[𝕜] F`, the orthogonal sum
`A.moorePenroseDom := range A ⊔ (range A)ᗮ` is a dense submodule of `F`, characterized in a
complete Hilbert space by `(range A).topologicalClosure.starProjection y ∈ range A`, and equals
`⊤` if and only if `range A` is closed. Restricting `A` to `(ker A)ᗮ` yields a linear equivalence
`A.kerOrthogonalLinearEquivRange : (ker A)ᗮ ≃ₗ[𝕜] range A`, and composing its inverse with the
orthogonal projection onto `(range A).topologicalClosure` defines the linear dense-domain
Moore–Penrose pseudoinverse `A.moorePenroseUnbounded : A.moorePenroseDom →ₗ[𝕜] E`.

For a bounded linear operator `I : G →L[𝕜] Y` and datum `y : Y`, existence of a least-squares
minimizer of `v ↦ ‖I v - y‖ ^ 2`, solvability of the normal equation `(I^* I) u = I^* y`,
membership `I^* y ∈ (I^* I).moorePenroseDom`, and membership
`(range I).topologicalClosure.starProjection y ∈ range I` are all equivalent. When these equivalent
conditions hold, `I.normalLeastSquaresSol hy := (I^* I).moorePenroseUnbounded ⟨I^* y, hy⟩` is the
unique least-squares solution in `(ker I)ᗮ` (equivalently, the unique minimum-norm least-squares
solution) and coincides with the strong zero-damping limit of the Tikhonov regularizers
`I.tikhonovOp hlam y` as `lam → 0⁺`. Finally, the harmonic diagonal multiplier `harmonicDiagCLM`
on `ℓ²(ℕ, ℝ)` provides an explicit injective bounded operator with dense, non-closed range and
proper dense Moore–Penrose domain `harmonicDiagCLM.moorePenroseDom ≠ ⊤`.

## Main declarations

- Dense Moore–Penrose domain and restriction equivalence (`ContinuousLinearMap`):
  `moorePenroseDom`, `moorePenroseDom_def`, `mem_moorePenroseDom_iff`,
  `range_le_moorePenroseDom`, `orthogonal_range_le_moorePenroseDom`,
  `mem_moorePenroseDom_of_mem_range`, `mem_moorePenroseDom_of_mem_orthogonal_range`,
  `disjoint_range_orthogonal_range`, `orthogonal_moorePenroseDom`,
  `topologicalClosure_moorePenroseDom`, `dense_moorePenroseDom`,
  `mem_moorePenroseDom_iff_starProjection_mem_range`,
  `moorePenroseDom_eq_top_iff_isClosed_range`, `kerOrthogonalLinearEquivRange`,
  `kerOrthogonalLinearEquivRange_apply`, `coe_kerOrthogonalLinearEquivRange_apply`,
  `apply_kerOrthogonalLinearEquivRange_symm`, `moorePenroseUnbounded`,
  `moorePenroseUnbounded_def`, `moorePenroseUnbounded_apply`.
- Fundamental properties of `moorePenroseUnbounded` (`ContinuousLinearMap`):
  `moorePenroseUnbounded_mem_ker_orthogonal`, `apply_moorePenroseUnbounded`,
  `apply_moorePenroseUnbounded_of_mem_range`, `moorePenroseUnbounded_apply_eq_starProjection`,
  `moorePenroseUnbounded_apply_of_injective`, `moorePenroseUnbounded_of_mem_orthogonal_range`,
  `range_moorePenroseUnbounded`, `mem_ker_moorePenroseUnbounded_iff`.
- Normal-equation least squares and zero-damping Tikhonov limit (`ContinuousLinearMap`):
  `ker_adjoint_comp_self_eq`, `adjoint_apply_mem_moorePenroseDom_iff`,
  `isMinOn_norm_sub_sq_iff_normal_eq`, `normal_eq_iff_apply_eq_starProjection`,
  `isMinOn_norm_sub_sq_iff_apply_eq_starProjection`, `leastSquares_normal_eq_tfae`,
  `exists_isMinOn_norm_sub_sq_iff_exists_normal_eq`,
  `exists_isMinOn_norm_sub_sq_iff_mem_moorePenroseDom`,
  `exists_isMinOn_norm_sub_sq_iff_starProjection_mem_range`,
  `exists_normal_eq_iff_mem_moorePenroseDom`,
  `exists_normal_eq_iff_starProjection_mem_range`,
  `adjoint_mem_moorePenroseDom_iff_starProjection_mem_range`,
  `adjoint_apply_mem_moorePenroseDom_iff_mem_moorePenroseDom`,
  `adjoint_starProjection_topologicalClosure_range`,
  `normalLeastSquaresSol`, `normalLeastSquaresSol_def`,
  `adjoint_comp_self_normalLeastSquaresSol`, `apply_normalLeastSquaresSol`,
  `isMinOn_normalLeastSquaresSol`, `normalLeastSquaresSol_mem_ker_orthogonal`,
  `normalLeastSquaresSol_eq_moorePenroseUnbounded`,
  `norm_sq_eq_norm_normalLeastSquaresSol_sq_add`, `norm_normalLeastSquaresSol_le_of_isMinOn`,
  `eq_normalLeastSquaresSol_of_isMinOn_of_norm_le`,
  `isMinOn_and_mem_ker_orthogonal_iff_eq_normalLeastSquaresSol`,
  `isMinOn_iff_eq_normalLeastSquaresSol_of_injective`,
  `tikhonovOp_eq_tikhonovOp_apply_normalLeastSquaresSol`,
  `tendsto_tikhonovOp_normalLeastSquaresSol`,
  `exists_tendsto_tikhonovOp_iff_mem_moorePenroseDom`.
- Non-closed-range harmonic diagonal witness on `ℓ²(ℕ, ℝ)` (`ContinuousLinearMap`):
  `harmonicDiagCLM`, `harmonicDiagCLM_def`, `harmonicDiagCLM_apply`,
  `injective_harmonicDiagCLM`, `dense_range_harmonicDiagCLM`,
  `not_isClosed_range_harmonicDiagCLM`, `moorePenroseDom_harmonicDiagCLM_ne_top`,
  `exists_not_exists_isMinOn_harmonicDiagCLM`.
-/

public noncomputable section

open Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Dense Moore–Penrose domain and direct-sum decomposition -/

section Domain

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The dense domain `range A ⊔ (range A)ᗮ` of the unbounded Moore–Penrose pseudoinverse of a
continuous linear operator `A : E →L[𝕜] F`. -/
def moorePenroseDom (A : E →L[𝕜] F) : Submodule 𝕜 F :=
  LinearMap.range (A : E →ₗ[𝕜] F) ⊔ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ

/-- Definitional equation for `ContinuousLinearMap.moorePenroseDom`. -/
theorem moorePenroseDom_def (A : E →L[𝕜] F) :
    A.moorePenroseDom =
      LinearMap.range (A : E →ₗ[𝕜] F) ⊔ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ := by rfl

/-- Membership in `A.moorePenroseDom` decomposes as `y = y₁ + y₂` with `y₁ ∈ range A` and
`y₂ ∈ (range A)ᗮ`. -/
theorem mem_moorePenroseDom_iff (A : E →L[𝕜] F) (y : F) :
    y ∈ A.moorePenroseDom ↔
      ∃ y₁ ∈ LinearMap.range (A : E →ₗ[𝕜] F),
        ∃ y₂ ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ, y₁ + y₂ = y := by
  rw [moorePenroseDom_def, Submodule.mem_sup]

/-- `range A` is contained in `A.moorePenroseDom`. -/
theorem range_le_moorePenroseDom (A : E →L[𝕜] F) :
    LinearMap.range (A : E →ₗ[𝕜] F) ≤ A.moorePenroseDom :=
  le_sup_left

/-- `(range A)ᗮ` is contained in `A.moorePenroseDom`. -/
theorem orthogonal_range_le_moorePenroseDom (A : E →L[𝕜] F) :
    (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ ≤ A.moorePenroseDom :=
  le_sup_right

/-- Every element of `range A` belongs to `A.moorePenroseDom`. -/
theorem mem_moorePenroseDom_of_mem_range (A : E →L[𝕜] F) {y : F}
    (hy : y ∈ LinearMap.range (A : E →ₗ[𝕜] F)) : y ∈ A.moorePenroseDom :=
  Submodule.mem_sup_left hy

/-- Every element of `(range A)ᗮ` belongs to `A.moorePenroseDom`. -/
theorem mem_moorePenroseDom_of_mem_orthogonal_range (A : E →L[𝕜] F) {y : F}
    (hy : y ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ) : y ∈ A.moorePenroseDom :=
  Submodule.mem_sup_right hy

/-- `range A` and `(range A)ᗮ` intersect trivially, so `A.moorePenroseDom` is an internal direct
sum. -/
theorem disjoint_range_orthogonal_range (A : E →L[𝕜] F) :
    Disjoint (LinearMap.range (A : E →ₗ[𝕜] F)) (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ := by
  rw [Submodule.disjoint_def]
  intro y hy₁ hy₂
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hy₂ y hy₁)

/-- The orthogonal complement of `A.moorePenroseDom` is trivial. -/
@[simp, grind =]
theorem orthogonal_moorePenroseDom (A : E →L[𝕜] F) :
    A.moorePenroseDomᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have hy₁ : y ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ :=
    Submodule.orthogonal_le A.range_le_moorePenroseDom hy
  have hy₂ : y ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮᗮ :=
    Submodule.orthogonal_le A.orthogonal_range_le_moorePenroseDom hy
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hy₂ y hy₁)

private lemma starProjection_eq_zero_iff (K : Submodule 𝕜 F) [K.HasOrthogonalProjection] (y : F) :
    K.starProjection y = 0 ↔ y ∈ Kᗮ := by
  constructor
  · intro h
    simpa only [h, sub_zero] using K.sub_starProjection_mem_orthogonal y
  · intro hy
    exact Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem
      (by simpa only [sub_zero] using hy)

end Domain

section CompleteCodomain

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma orthogonal_topologicalClosure_range (A : E →L[𝕜] F) :
    (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosureᗮ =
      (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.triorthogonal_eq_orthogonal]

/-- The topological closure of `A.moorePenroseDom` in a complete Hilbert space `F` is `⊤`. -/
@[simp, grind =]
theorem topologicalClosure_moorePenroseDom (A : E →L[𝕜] F) :
    A.moorePenroseDom.topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr A.orthogonal_moorePenroseDom

/-- The Moore–Penrose domain `A.moorePenroseDom` is dense in a complete Hilbert space `F`. -/
theorem dense_moorePenroseDom (A : E →L[𝕜] F) :
    Dense (A.moorePenroseDom : Set F) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    topologicalClosure_moorePenroseDom, Submodule.top_coe]

/-- In a complete Hilbert space `F`, `y ∈ A.moorePenroseDom` if and only if the orthogonal
projection of `y` onto `closure (range A)` lies in `range A`. -/
theorem mem_moorePenroseDom_iff_starProjection_mem_range (A : E →L[𝕜] F) (y : F) :
    y ∈ A.moorePenroseDom ↔
      (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection y ∈
        LinearMap.range (A : E →ₗ[𝕜] F) := by
  set R := LinearMap.range (A : E →ₗ[𝕜] F)
  set M := R.topologicalClosure
  constructor
  · intro hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := (A.mem_moorePenroseDom_iff y).mp hy
    have hy₁M : y₁ ∈ M := Submodule.le_topologicalClosure R hy₁
    have hy₂M : y₂ ∈ Mᗮ := by rwa [orthogonal_topologicalClosure_range]
    have hp₁ : M.starProjection y₁ = y₁ := Submodule.starProjection_eq_self_iff.mpr hy₁M
    have hp₂ : M.starProjection y₂ = 0 := (starProjection_eq_zero_iff M y₂).mpr hy₂M
    rw [map_add, hp₁, hp₂, add_zero]
    exact hy₁
  · intro hp
    have hsub : y - M.starProjection y ∈ Rᗮ := by
      rw [← orthogonal_topologicalClosure_range]
      exact M.sub_starProjection_mem_orthogonal y
    exact (A.mem_moorePenroseDom_iff y).mpr
      ⟨M.starProjection y, hp, y - M.starProjection y, hsub, add_sub_cancel _ _⟩

/-- The Moore–Penrose domain `A.moorePenroseDom` equals `⊤` if and only if `range A` is closed. -/
theorem moorePenroseDom_eq_top_iff_isClosed_range (A : E →L[𝕜] F) :
    A.moorePenroseDom = ⊤ ↔ IsClosed (LinearMap.range (A : E →ₗ[𝕜] F) : Set F) := by
  set R := LinearMap.range (A : E →ₗ[𝕜] F)
  constructor
  · intro htop
    have hle : R.topologicalClosure ≤ R := fun y hy ↦ by
      have hdom : y ∈ A.moorePenroseDom := by rw [htop]; trivial
      have hp := (A.mem_moorePenroseDom_iff_starProjection_mem_range y).mp hdom
      rwa [Submodule.starProjection_eq_self_iff.mpr hy] at hp
    have heq : R = R.topologicalClosure := le_antisymm (Submodule.le_topologicalClosure R) hle
    rw [heq]
    exact Submodule.isClosed_topologicalClosure R
  · intro hclosed
    have : CompleteSpace R := hclosed.completeSpace_coe
    rw [moorePenroseDom_def]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

end CompleteCodomain

section CompleteDomain

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Algebraic linear equivalence `(ker A)ᗮ ≃ₗ[𝕜] range A` induced by restricting a continuous
linear operator `A : E →L[𝕜] F` to the orthogonal complement of its kernel, without assuming
`range A` is closed. -/
def kerOrthogonalLinearEquivRange (A : E →L[𝕜] F) :
    (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ ≃ₗ[𝕜] LinearMap.range (A : E →ₗ[𝕜] F) := by
  let K := LinearMap.ker (A : E →ₗ[𝕜] F)
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  exact LinearMap.kerComplementEquivRange (A : E →ₗ[𝕜] F) K.isCompl_orthogonal.symm

/-- Explicit subtype evaluation of `ContinuousLinearMap.kerOrthogonalLinearEquivRange`. -/
theorem kerOrthogonalLinearEquivRange_apply (A : E →L[𝕜] F)
    (x : (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ) :
    A.kerOrthogonalLinearEquivRange x = ⟨A x, ⟨x, rfl⟩⟩ := by
  apply Subtype.ext
  let K := LinearMap.ker (A : E →ₗ[𝕜] F)
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  exact LinearMap.kerComplementEquivRange_apply_coe (A : E →ₗ[𝕜] F) K.isCompl_orthogonal.symm x

@[simp, grind =]
theorem coe_kerOrthogonalLinearEquivRange_apply (A : E →L[𝕜] F)
    (x : (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ) :
    (A.kerOrthogonalLinearEquivRange x : F) = A x :=
  congrArg Subtype.val (A.kerOrthogonalLinearEquivRange_apply x)

@[simp, grind =]
theorem apply_kerOrthogonalLinearEquivRange_symm (A : E →L[𝕜] F)
    (y : LinearMap.range (A : E →ₗ[𝕜] F)) :
    A (A.kerOrthogonalLinearEquivRange.symm y : E) = (y : F) := by
  rw [← coe_kerOrthogonalLinearEquivRange_apply, LinearEquiv.apply_symm_apply]

end CompleteDomain

/-! ### Unbounded Moore–Penrose pseudoinverse and fundamental properties -/

section UnboundedPseudoinverse

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The dense-domain (in general unbounded) Moore–Penrose pseudoinverse
`A.moorePenroseUnbounded : A.moorePenroseDom →ₗ[𝕜] E` of a bounded linear operator `A : E →L[𝕜] F`
between complete Hilbert spaces. It projects `y ∈ A.moorePenroseDom` orthogonally onto
`closure (range A)` (landing in `range A`) and applies `A.kerOrthogonalLinearEquivRange.symm`. -/
def moorePenroseUnbounded (A : E →L[𝕜] F) : A.moorePenroseDom →ₗ[𝕜] E :=
  (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ.subtype.comp
    (A.kerOrthogonalLinearEquivRange.symm.toLinearMap.comp
      ((((LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection : F →ₗ[𝕜] F).comp
          A.moorePenroseDom.subtype).codRestrict
        (LinearMap.range (A : E →ₗ[𝕜] F)) fun y ↦
          (A.mem_moorePenroseDom_iff_starProjection_mem_range (y : F)).mp y.2))

/-- Definitional composition formula for `ContinuousLinearMap.moorePenroseUnbounded`. -/
theorem moorePenroseUnbounded_def (A : E →L[𝕜] F) :
    A.moorePenroseUnbounded =
      (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ.subtype.comp
        (A.kerOrthogonalLinearEquivRange.symm.toLinearMap.comp
          ((((LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection : F →ₗ[𝕜] F).comp
              A.moorePenroseDom.subtype).codRestrict
            (LinearMap.range (A : E →ₗ[𝕜] F)) fun y ↦
              (A.mem_moorePenroseDom_iff_starProjection_mem_range (y : F)).mp y.2)) := by rfl

/-- Pointwise formula for `ContinuousLinearMap.moorePenroseUnbounded`. -/
theorem moorePenroseUnbounded_apply (A : E →L[𝕜] F) (y : A.moorePenroseDom) :
    A.moorePenroseUnbounded y =
      (A.kerOrthogonalLinearEquivRange.symm
        ⟨(LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection (y : F),
          (A.mem_moorePenroseDom_iff_starProjection_mem_range (y : F)).mp y.2⟩ : E) := by rfl

/-- `A.moorePenroseUnbounded` takes values in `(ker A)ᗮ`. -/
@[simp]
theorem moorePenroseUnbounded_mem_ker_orthogonal (A : E →L[𝕜] F) (y : A.moorePenroseDom) :
    A.moorePenroseUnbounded y ∈ (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ := by
  rw [moorePenroseUnbounded_apply]
  exact Subtype.coe_prop _

/-- For every `y ∈ A.moorePenroseDom`, `A (A.moorePenroseUnbounded y)` equals the orthogonal
projection of `y` onto `closure (range A)`. -/
@[simp, grind =]
theorem apply_moorePenroseUnbounded (A : E →L[𝕜] F) (y : A.moorePenroseDom) :
    A (A.moorePenroseUnbounded y) =
      (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection (y : F) := by
  rw [moorePenroseUnbounded_apply, apply_kerOrthogonalLinearEquivRange_symm]

/-- On `range A`, `A.moorePenroseUnbounded` is a right inverse of `A`. -/
theorem apply_moorePenroseUnbounded_of_mem_range (A : E →L[𝕜] F) {y : F}
    (hy : y ∈ LinearMap.range (A : E →ₗ[𝕜] F)) :
    A (A.moorePenroseUnbounded ⟨y, A.mem_moorePenroseDom_of_mem_range hy⟩) = y := by
  rw [apply_moorePenroseUnbounded]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hy)

/-- For every `x : E`, `A.moorePenroseUnbounded ⟨A x, ...⟩` equals the orthogonal projection of `x`
onto `(ker A)ᗮ`. -/
@[simp, grind =]
theorem moorePenroseUnbounded_apply_eq_starProjection (A : E →L[𝕜] F) (x : E) :
    A.moorePenroseUnbounded ⟨A x, A.mem_moorePenroseDom_of_mem_range ⟨x, rfl⟩⟩ =
      (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ.starProjection x := by
  set K := LinearMap.ker (A : E →ₗ[𝕜] F)
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker A).completeSpace_coe
  set u := A.moorePenroseUnbounded ⟨A x, A.mem_moorePenroseDom_of_mem_range ⟨x, rfl⟩⟩
  set p := Kᗮ.starProjection x
  have hu_orth : u ∈ Kᗮ := A.moorePenroseUnbounded_mem_ker_orthogonal _
  have hp_orth : p ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ x
  have hsub_orth : u - p ∈ Kᗮ := Submodule.sub_mem Kᗮ hu_orth hp_orth
  have hxp_ker : x - p ∈ K := by
    have hmem : x - p ∈ Kᗮᗮ := Kᗮ.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hAp : A p = A x := by
    have h0 : A (x - p) = 0 := LinearMap.mem_ker.mp hxp_ker
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hAu : A u = A x :=
    A.apply_moorePenroseUnbounded_of_mem_range ⟨x, rfl⟩
  have hsub_ker : u - p ∈ K := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hAu, hAp, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' K _).mp hsub_orth (u - p) hsub_ker))

/-- If `A` is injective, `A.moorePenroseUnbounded` is a left inverse of `A` on all of `E`. -/
theorem moorePenroseUnbounded_apply_of_injective (A : E →L[𝕜] F) (hA : Function.Injective A)
    (x : E) :
    A.moorePenroseUnbounded ⟨A x, A.mem_moorePenroseDom_of_mem_range ⟨x, rfl⟩⟩ = x := by
  rw [moorePenroseUnbounded_apply_eq_starProjection, Submodule.starProjection_eq_self_iff,
    LinearMap.ker_eq_bot.mpr hA, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- `A.moorePenroseUnbounded` vanishes on `(range A)ᗮ`. -/
theorem moorePenroseUnbounded_of_mem_orthogonal_range (A : E →L[𝕜] F) {w : F}
    (hw : w ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ) :
    A.moorePenroseUnbounded ⟨w, A.mem_moorePenroseDom_of_mem_orthogonal_range hw⟩ = 0 := by
  rw [moorePenroseUnbounded_apply]
  have hw_cl : w ∈ (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosureᗮ := by
    rwa [orthogonal_topologicalClosure_range]
  have hp : (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection w = 0 :=
    (starProjection_eq_zero_iff _ w).mpr hw_cl
  have hzero :
      (⟨(LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection w,
        (A.mem_moorePenroseDom_iff_starProjection_mem_range w).mp
          (A.mem_moorePenroseDom_of_mem_orthogonal_range hw)⟩ :
        LinearMap.range (A : E →ₗ[𝕜] F)) = 0 :=
    Subtype.ext hp
  rw [hzero, map_zero, Submodule.coe_zero]

/-- The range of `A.moorePenroseUnbounded` is `(ker A)ᗮ`. -/
@[simp, grind =]
theorem range_moorePenroseUnbounded (A : E →L[𝕜] F) :
    LinearMap.range A.moorePenroseUnbounded = (LinearMap.ker (A : E →ₗ[𝕜] F))ᗮ := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact A.moorePenroseUnbounded_mem_ker_orthogonal y
  · refine ⟨⟨A x, A.mem_moorePenroseDom_of_mem_range ⟨x, rfl⟩⟩, ?_⟩
    rw [moorePenroseUnbounded_apply_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hx

/-- An element `y : A.moorePenroseDom` lies in `ker A.moorePenroseUnbounded` if and only if
`(y : F) ∈ (range A)ᗮ`. -/
theorem mem_ker_moorePenroseUnbounded_iff (A : E →L[𝕜] F) (y : A.moorePenroseDom) :
    y ∈ LinearMap.ker A.moorePenroseUnbounded ↔
      (y : F) ∈ (LinearMap.range (A : E →ₗ[𝕜] F))ᗮ := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hy0
    have hp : (LinearMap.range (A : E →ₗ[𝕜] F)).topologicalClosure.starProjection (y : F) = 0 := by
      rw [← A.apply_moorePenroseUnbounded y, hy0, map_zero]
    rw [← orthogonal_topologicalClosure_range]
    exact (starProjection_eq_zero_iff _ (y : F)).mp hp
  · intro hy
    have heq : y = ⟨(y : F), A.mem_moorePenroseDom_of_mem_orthogonal_range hy⟩ := Subtype.ext rfl
    rw [heq]
    exact A.moorePenroseUnbounded_of_mem_orthogonal_range hy

end UnboundedPseudoinverse

/-! ### Normal-equation least squares and zero-damping Tikhonov limit -/

section NormalLeastSquares

variable {𝕜 G Y : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [CompleteSpace G] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- The kernel of the Gram operator `I^* ∘ I` coincides with the kernel of `I`. -/
theorem ker_adjoint_comp_self_eq (I : G →L[𝕜] Y) :
    LinearMap.ker (I.adjoint.comp I : G →ₗ[𝕜] G) = LinearMap.ker (I : G →ₗ[𝕜] Y) :=
  I.ker_adjoint_comp_self

private lemma adjoint_apply_mem_ker_orthogonal (I : G →L[𝕜] Y) (y : Y) :
    I.adjoint y ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z hz
  have hz0 : I z = 0 := hz
  rw [I.adjoint_inner_left, hz0, inner_zero_right]

/-- For every `y : Y`, `I^* y` belongs to the Moore–Penrose domain of `I^* ∘ I` if and only if
`I^* y` lies in the range of `I^* ∘ I`. -/
theorem adjoint_apply_mem_moorePenroseDom_iff (I : G →L[𝕜] Y) (y : Y) :
    I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom ↔
      I.adjoint y ∈ LinearMap.range (I.adjoint.comp I : G →ₗ[𝕜] G) := by
  set N : G →L[𝕜] G := I.adjoint.comp I
  constructor
  · intro hy
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := (N.mem_moorePenroseDom_iff (I.adjoint y)).mp hy
    have hNadj : N.adjoint = N := by
      simp [N]
    have hw₂_ker : w₂ ∈ LinearMap.ker (I : G →ₗ[𝕜] Y) := by
      rw [← I.ker_adjoint_comp_self_eq]
      change w₂ ∈ LinearMap.ker (N : G →ₗ[𝕜] G)
      rwa [← hNadj, ← N.orthogonal_range]
    have hw₁_orth : w₁ ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ := by
      obtain ⟨u, rfl⟩ := hw₁
      exact I.adjoint_apply_mem_ker_orthogonal (I u)
    have hw₂_orth : w₂ ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ := by
      have hsub : w₂ = I.adjoint y - w₁ := eq_sub_of_add_eq' hw_eq
      rw [hsub]
      exact Submodule.sub_mem _ (I.adjoint_apply_mem_ker_orthogonal y) hw₁_orth
    have hw₂_zero : w₂ = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hw₂_orth w₂ hw₂_ker)
    rw [← hw_eq, hw₂_zero, add_zero]
    exact hw₁
  · exact N.mem_moorePenroseDom_of_mem_range

/-- A vector `u : G` minimizes the squared residual `v ↦ ‖I v - y‖ ^ 2` on `Set.univ` if and only
if `u` satisfies the normal equation `(I^* ∘ I) u = I^* y`. -/
theorem isMinOn_norm_sub_sq_iff_normal_eq (I : G →L[𝕜] Y) (y : Y) (u : G) :
    IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u ↔ (I.adjoint.comp I) u = I.adjoint y := by
  have hmin : IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u ↔ ∀ v : G, ‖y - I u‖ ≤ ‖y - I v‖ := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun v ↦ ?_
    rw [norm_sub_rev (I u) y, norm_sub_rev (I v) y]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  rw [hmin, I.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero y u, map_sub, sub_eq_zero,
    eq_comm]
  rfl

/-- A vector `u : G` satisfies the normal equation `(I^* ∘ I) u = I^* y` if and only if `I u`
equals the orthogonal projection of `y` onto `closure (range I)`. -/
theorem normal_eq_iff_apply_eq_starProjection (I : G →L[𝕜] Y) (y : Y) (u : G) :
    (I.adjoint.comp I) u = I.adjoint y ↔
      I u = (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y := by
  set R := LinearMap.range (I : G →ₗ[𝕜] Y)
  set M := R.topologicalClosure
  have hrel : (I.adjoint.comp I) u = I.adjoint y ↔ y - I u ∈ Mᗮ := by
    rw [orthogonal_topologicalClosure_range, I.orthogonal_range, LinearMap.mem_ker, coe_coe,
      map_sub, sub_eq_zero, eq_comm]
    rfl
  rw [hrel]
  constructor
  · intro horth
    exact (Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.le_topologicalClosure R ⟨u, rfl⟩) horth).symm
  · intro heq
    rw [heq]
    exact M.sub_starProjection_mem_orthogonal y

/-- A vector `u : G` minimizes `v ↦ ‖I v - y‖ ^ 2` on `Set.univ` if and only if `I u` equals the
orthogonal projection of `y` onto `closure (range I)`. -/
theorem isMinOn_norm_sub_sq_iff_apply_eq_starProjection (I : G →L[𝕜] Y) (y : Y) (u : G) :
    IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u ↔
      I u = (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y :=
  (I.isMinOn_norm_sub_sq_iff_normal_eq y u).trans (I.normal_eq_iff_apply_eq_starProjection y u)

/-- Existence of a least-squares minimizer of `v ↦ ‖I v - y‖ ^ 2` is equivalent to solvability of
the normal equation `(I^* ∘ I) u = I^* y`. -/
theorem exists_isMinOn_norm_sub_sq_iff_exists_normal_eq (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u) ↔
      ∃ u : G, (I.adjoint.comp I) u = I.adjoint y :=
  exists_congr fun u ↦ I.isMinOn_norm_sub_sq_iff_normal_eq y u

/-- Solvability of the normal equation `(I^* ∘ I) u = I^* y` is equivalent to membership
`I^* y ∈ (I^* ∘ I).moorePenroseDom`. -/
theorem exists_normal_eq_iff_mem_moorePenroseDom (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, (I.adjoint.comp I) u = I.adjoint y) ↔
      I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom :=
  (I.adjoint_apply_mem_moorePenroseDom_iff y).symm

/-- Solvability of the normal equation `(I^* ∘ I) u = I^* y` is equivalent to the orthogonal
projection of `y` onto `closure (range I)` belonging to `range I`. -/
theorem exists_normal_eq_iff_starProjection_mem_range (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, (I.adjoint.comp I) u = I.adjoint y) ↔
      (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y ∈
        LinearMap.range (I : G →ₗ[𝕜] Y) :=
  exists_congr fun u ↦ I.normal_eq_iff_apply_eq_starProjection y u

/-- Existence of a least-squares minimizer of `v ↦ ‖I v - y‖ ^ 2` is equivalent to membership
`I^* y ∈ (I^* ∘ I).moorePenroseDom`. -/
theorem exists_isMinOn_norm_sub_sq_iff_mem_moorePenroseDom (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u) ↔
      I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom :=
  (I.exists_isMinOn_norm_sub_sq_iff_exists_normal_eq y).trans
    (I.exists_normal_eq_iff_mem_moorePenroseDom y)

/-- Existence of a least-squares minimizer of `v ↦ ‖I v - y‖ ^ 2` is equivalent to the orthogonal
projection of `y` onto `closure (range I)` belonging to `range I`. -/
theorem exists_isMinOn_norm_sub_sq_iff_starProjection_mem_range (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u) ↔
      (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y ∈
        LinearMap.range (I : G →ₗ[𝕜] Y) :=
  (I.exists_isMinOn_norm_sub_sq_iff_exists_normal_eq y).trans
    (I.exists_normal_eq_iff_starProjection_mem_range y)

/-- Membership `I^* y ∈ (I^* ∘ I).moorePenroseDom` is equivalent to the orthogonal projection of
`y` onto `closure (range I)` belonging to `range I`. -/
theorem adjoint_mem_moorePenroseDom_iff_starProjection_mem_range (I : G →L[𝕜] Y) (y : Y) :
    I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom ↔
      (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y ∈
        LinearMap.range (I : G →ₗ[𝕜] Y) :=
  (I.exists_normal_eq_iff_mem_moorePenroseDom y).symm.trans
    (I.exists_normal_eq_iff_starProjection_mem_range y)

/-- Membership `I^* y ∈ (I^* ∘ I).moorePenroseDom` is equivalent to `y ∈ I.moorePenroseDom`. -/
theorem adjoint_apply_mem_moorePenroseDom_iff_mem_moorePenroseDom (I : G →L[𝕜] Y) (y : Y) :
    I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom ↔ y ∈ I.moorePenroseDom :=
  (I.adjoint_mem_moorePenroseDom_iff_starProjection_mem_range y).trans
    (I.mem_moorePenroseDom_iff_starProjection_mem_range y).symm

/-- Four-way equivalence characterizing least-squares solvability of `I u ≈ y` for a bounded
linear operator `I : G →L[𝕜] Y` between complete Hilbert spaces:
1. existence of a global minimizer of `v ↦ ‖I v - y‖ ^ 2`,
2. solvability of the normal equation `(I^* ∘ I) u = I^* y`,
3. membership `I^* y ∈ (I^* ∘ I).moorePenroseDom`,
4. membership `(range I).topologicalClosure.starProjection y ∈ range I`. -/
theorem leastSquares_normal_eq_tfae (I : G →L[𝕜] Y) (y : Y) :
    List.TFAE
      [∃ u : G, IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u,
       ∃ u : G, (I.adjoint.comp I) u = I.adjoint y,
       I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom,
       (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y ∈
         LinearMap.range (I : G →ₗ[𝕜] Y)] := by
  tfae_have 1 ↔ 2 := I.exists_isMinOn_norm_sub_sq_iff_exists_normal_eq y
  tfae_have 2 ↔ 3 := I.exists_normal_eq_iff_mem_moorePenroseDom y
  tfae_have 2 ↔ 4 := I.exists_normal_eq_iff_starProjection_mem_range y
  tfae_finish

/-- The minimum-norm least-squares (normal) solution `(I^* ∘ I)^† (I^* y)` associated with
`y : Y` satisfying `hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom`. -/
def normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) : G :=
  (I.adjoint.comp I).moorePenroseUnbounded ⟨I.adjoint y, hy⟩

/-- Definitional equation for `ContinuousLinearMap.normalLeastSquaresSol`. -/
theorem normalLeastSquaresSol_def (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    I.normalLeastSquaresSol hy =
      (I.adjoint.comp I).moorePenroseUnbounded ⟨I.adjoint y, hy⟩ := by rfl

/-- `I.adjoint` is invariant under orthogonal projection onto `closure (range I)`. -/
theorem adjoint_starProjection_topologicalClosure_range (I : G →L[𝕜] Y) (y : Y) :
    I.adjoint ((LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y) =
      I.adjoint y := by
  have hmem : y - (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y ∈
      LinearMap.ker (I.adjoint : Y →ₗ[𝕜] G) := by
    rw [← I.orthogonal_range, ← orthogonal_topologicalClosure_range]
    exact (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.sub_starProjection_mem_orthogonal y
  have hzero : I.adjoint (y -
      (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y) = 0 := hmem
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- `I.normalLeastSquaresSol hy` satisfies the normal equation `(I^* ∘ I) u = I^* y`. -/
@[grind =]
theorem adjoint_comp_self_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    (I.adjoint.comp I) (I.normalLeastSquaresSol hy) = I.adjoint y := by
  have hy_range : I.adjoint y ∈ LinearMap.range (I.adjoint.comp I : G →ₗ[𝕜] G) :=
    (I.adjoint_apply_mem_moorePenroseDom_iff y).mp hy
  have hsub : (⟨I.adjoint y, hy⟩ : (I.adjoint.comp I).moorePenroseDom) =
      ⟨I.adjoint y, (I.adjoint.comp I).mem_moorePenroseDom_of_mem_range hy_range⟩ :=
    Subtype.ext rfl
  rw [normalLeastSquaresSol_def, hsub]
  exact (I.adjoint.comp I).apply_moorePenroseUnbounded_of_mem_range hy_range

/-- Applying `I` to `I.normalLeastSquaresSol hy` produces the orthogonal projection of `y` onto
`closure (range I)`. -/
@[simp, grind =]
theorem apply_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    I (I.normalLeastSquaresSol hy) =
      (LinearMap.range (I : G →ₗ[𝕜] Y)).topologicalClosure.starProjection y :=
  (I.normal_eq_iff_apply_eq_starProjection y _).mp (I.adjoint_comp_self_normalLeastSquaresSol hy)

/-- `I.normalLeastSquaresSol hy` is a global minimizer of `v ↦ ‖I v - y‖ ^ 2` on `Set.univ`. -/
theorem isMinOn_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ (I.normalLeastSquaresSol hy) :=
  (I.isMinOn_norm_sub_sq_iff_normal_eq y _).mpr (I.adjoint_comp_self_normalLeastSquaresSol hy)

/-- `I.normalLeastSquaresSol hy` lies in `(ker I)ᗮ`. -/
@[simp]
theorem normalLeastSquaresSol_mem_ker_orthogonal (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    I.normalLeastSquaresSol hy ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ := by
  rw [← I.ker_adjoint_comp_self_eq, normalLeastSquaresSol_def]
  exact (I.adjoint.comp I).moorePenroseUnbounded_mem_ker_orthogonal _

/-- Normal-equation representation `(I^* ∘ I)^† (I^* y) = I^† y` relating `normalLeastSquaresSol`
to `I.moorePenroseUnbounded`. -/
theorem normalLeastSquaresSol_eq_moorePenroseUnbounded (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    I.normalLeastSquaresSol hy =
      I.moorePenroseUnbounded
        ⟨y, (I.adjoint_apply_mem_moorePenroseDom_iff_mem_moorePenroseDom y).mp hy⟩ := by
  set u := I.normalLeastSquaresSol hy
  set v := I.moorePenroseUnbounded
    ⟨y, (I.adjoint_apply_mem_moorePenroseDom_iff_mem_moorePenroseDom y).mp hy⟩
  have hsub_orth : u - v ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ :=
    Submodule.sub_mem _ (I.normalLeastSquaresSol_mem_ker_orthogonal hy)
      (I.moorePenroseUnbounded_mem_ker_orthogonal _)
  have hsub_ker : u - v ∈ LinearMap.ker (I : G →ₗ[𝕜] Y) := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, I.apply_normalLeastSquaresSol hy,
      I.apply_moorePenroseUnbounded, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' _ _).mp hsub_orth (u - v) hsub_ker))

/-- Pythagorean norm decomposition for any least-squares minimizer `u` of `v ↦ ‖I v - y‖ ^ 2`
relative to `I.normalLeastSquaresSol hy`. -/
theorem norm_sq_eq_norm_normalLeastSquaresSol_sq_add (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) {u : G}
    (hu : IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u) :
    ‖u‖ ^ 2 = ‖I.normalLeastSquaresSol hy‖ ^ 2 + ‖u - I.normalLeastSquaresSol hy‖ ^ 2 := by
  set u₀ := I.normalLeastSquaresSol hy
  have hker : u - u₀ ∈ LinearMap.ker (I : G →ₗ[𝕜] Y) := by
    rw [← I.ker_adjoint_comp_self_eq, LinearMap.mem_ker, coe_coe, map_sub,
      (I.isMinOn_norm_sub_sq_iff_normal_eq y u).mp hu,
      I.adjoint_comp_self_normalLeastSquaresSol hy, sub_self]
  have hortho : ⟪u₀, u - u₀⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (I.normalLeastSquaresSol_mem_ker_orthogonal hy) _ hker
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u₀ (u - u₀) hortho
  rw [add_sub_cancel] at hadd
  simpa only [sq] using hadd

/-- Every least-squares minimizer `u` of `v ↦ ‖I v - y‖ ^ 2` satisfies
`‖I.normalLeastSquaresSol hy‖ ≤ ‖u‖`. -/
theorem norm_normalLeastSquaresSol_le_of_isMinOn (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) {u : G}
    (hu : IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u) :
    ‖I.normalLeastSquaresSol hy‖ ≤ ‖u‖ := by
  have hpyth := I.norm_sq_eq_norm_normalLeastSquaresSol_sq_add hy hu
  have hsq : ‖I.normalLeastSquaresSol hy‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖u - I.normalLeastSquaresSol hy‖]
  nlinarith [norm_nonneg (I.normalLeastSquaresSol hy), norm_nonneg u]

/-- Any least-squares minimizer of `v ↦ ‖I v - y‖ ^ 2` with norm at most
`‖I.normalLeastSquaresSol hy‖` equals `I.normalLeastSquaresSol hy`. -/
theorem eq_normalLeastSquaresSol_of_isMinOn_of_norm_le (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) {u : G}
    (hu : IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u)
    (hnorm : ‖u‖ ≤ ‖I.normalLeastSquaresSol hy‖) :
    u = I.normalLeastSquaresSol hy := by
  have hpyth := I.norm_sq_eq_norm_normalLeastSquaresSol_sq_add hy hu
  have hle : ‖u‖ ^ 2 ≤ ‖I.normalLeastSquaresSol hy‖ ^ 2 := by
    nlinarith [norm_nonneg u, norm_nonneg (I.normalLeastSquaresSol hy)]
  have hsub : ‖u - I.normalLeastSquaresSol hy‖ = 0 := by
    nlinarith [norm_nonneg (u - I.normalLeastSquaresSol hy)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub)

/-- `I.normalLeastSquaresSol hy` is characterized uniquely as the least-squares minimizer lying in
`(ker I)ᗮ`. -/
theorem isMinOn_and_mem_ker_orthogonal_iff_eq_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) (u : G) :
    (IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u ∧
      u ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ) ↔ u = I.normalLeastSquaresSol hy := by
  constructor
  · rintro ⟨hu_min, hu_orth⟩
    set u₀ := I.normalLeastSquaresSol hy
    have hsub_orth : u - u₀ ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ :=
      Submodule.sub_mem _ hu_orth (I.normalLeastSquaresSol_mem_ker_orthogonal hy)
    have hsub_ker : u - u₀ ∈ LinearMap.ker (I : G →ₗ[𝕜] Y) := by
      rw [← I.ker_adjoint_comp_self_eq, LinearMap.mem_ker, coe_coe, map_sub,
        (I.isMinOn_norm_sub_sq_iff_normal_eq y u).mp hu_min,
        I.adjoint_comp_self_normalLeastSquaresSol hy, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal' _ _).mp hsub_orth (u - u₀) hsub_ker))
  · rintro rfl
    exact ⟨I.isMinOn_normalLeastSquaresSol hy, I.normalLeastSquaresSol_mem_ker_orthogonal hy⟩

/-- When `I` is injective, `I.normalLeastSquaresSol hy` is the unique global minimizer of
`v ↦ ‖I v - y‖ ^ 2`. -/
theorem isMinOn_iff_eq_normalLeastSquaresSol_of_injective (I : G →L[𝕜] Y)
    (hI : Function.Injective I) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) (u : G) :
    IsMinOn (fun v : G ↦ ‖I v - y‖ ^ 2) Set.univ u ↔ u = I.normalLeastSquaresSol hy := by
  have hu_orth : u ∈ (LinearMap.ker (I : G →ₗ[𝕜] Y))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hI, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  simpa only [hu_orth, and_true] using
    I.isMinOn_and_mem_ker_orthogonal_iff_eq_normalLeastSquaresSol hy u

/-- For `y : Y` with `hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom`, the Tikhonov
regularizer at `y` coincides with the Tikhonov regularizer at `I (I.normalLeastSquaresSol hy)`. -/
theorem tikhonovOp_eq_tikhonovOp_apply_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) {lam : ℝ} (hlam : 0 < lam) :
    I.tikhonovOp hlam y = I.tikhonovOp hlam (I (I.normalLeastSquaresSol hy)) := by
  have hadj : I.adjoint y = I.adjoint (I (I.normalLeastSquaresSol hy)) := by
    simpa only [comp_apply] using (I.adjoint_comp_self_normalLeastSquaresSol hy).symm
  rw [tikhonovOp_apply, tikhonovOp_apply, hadj]

/-- Zero-damping Tikhonov convergence: when `hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom`,
the Tikhonov regularizers `I.tikhonovOp hlam y` converge strongly to `I.normalLeastSquaresSol hy`
as `lam → 0⁺`. -/
theorem tendsto_tikhonovOp_normalLeastSquaresSol (I : G →L[𝕜] Y) {y : Y}
    (hy : I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom) :
    Filter.Tendsto
      (fun lam : ℝ ↦ if hlam : 0 < lam then I.tikhonovOp hlam y else I.normalLeastSquaresSol hy)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (I.normalLeastSquaresSol hy)) := by
  have hconv := I.tendsto_tikhonovOp_apply_of_mem_ker_orthogonal
    (I.normalLeastSquaresSol_mem_ker_orthogonal hy)
  refine hconv.congr fun lam ↦ ?_
  by_cases hlam : 0 < lam
  · simp only [dite_eq_left hlam]
    exact (I.tikhonovOp_eq_tikhonovOp_apply_normalLeastSquaresSol hy hlam).symm
  · simp only [dite_eq_right hlam]

/-- Necessary and sufficient condition for strong convergence of `I.tikhonovOp hlam y` as
`lam → 0⁺`: a limit exists in `G` if and only if `I^* y ∈ (I^* ∘ I).moorePenroseDom`. -/
theorem exists_tendsto_tikhonovOp_iff_mem_moorePenroseDom (I : G →L[𝕜] Y) (y : Y) :
    (∃ u : G, Filter.Tendsto
      (fun lam : ℝ ↦ if hlam : 0 < lam then I.tikhonovOp hlam y else u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds u)) ↔
      I.adjoint y ∈ (I.adjoint.comp I).moorePenroseDom := by
  constructor
  · rintro ⟨u, hu⟩
    set f : ℝ → G := fun lam ↦ if hlam : 0 < lam then I.tikhonovOp hlam y else u
    have hGram : Filter.Tendsto (fun lam : ℝ ↦ (I.adjoint.comp I) (f lam)) (𝓝[>] 0)
        (𝓝 ((I.adjoint.comp I) u)) :=
      ((I.adjoint.comp I).continuous.tendsto u).comp hu
    have hlam0 : Filter.Tendsto (fun lam : ℝ ↦ (lam : 𝕜)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [RCLike.ofReal_zero] using
        (RCLike.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsmul : Filter.Tendsto (fun lam : ℝ ↦ (lam : 𝕜) • f lam) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using hlam0.smul hu
    have hsum : Filter.Tendsto
        (fun lam : ℝ ↦ (I.adjoint.comp I) (f lam) + (lam : 𝕜) • f lam) (𝓝[>] 0)
        (𝓝 ((I.adjoint.comp I) u)) := by
      simpa only [add_zero] using hGram.add hsmul
    have hconst : Filter.Tendsto
        (fun lam : ℝ ↦ (I.adjoint.comp I) (f lam) + (lam : 𝕜) • f lam) (𝓝[>] 0)
        (𝓝 (I.adjoint y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hpos : 0 < lam := hlam
      simp only [f, dite_eq_left hpos, comp_apply, ← tikhonovNormalOp_apply,
        I.tikhonovNormalOp_tikhonovOp hpos y]
    have hnorm_eq : (I.adjoint.comp I) u = I.adjoint y := tendsto_nhds_unique hsum hconst
    exact (I.exists_normal_eq_iff_mem_moorePenroseDom y).mp ⟨u, hnorm_eq⟩
  · intro hy
    exact ⟨I.normalLeastSquaresSol hy, I.tendsto_tikhonovOp_normalLeastSquaresSol hy⟩

end NormalLeastSquares

end ContinuousLinearMap

end

/-! ### Non-closed-range harmonic diagonal witness on `ℓ²(ℕ, ℝ)` -/

public noncomputable section

open Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

section Witnesses

private lemma norm_harmonic_mul_le (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ‖(n + 1 : ℝ)⁻¹ * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, Real.norm_eq_abs ((n + 1 : ℝ)⁻¹), abs_of_pos (by positivity)]
  have hle : (n + 1 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg (x n))).trans_eq (one_mul ‖x n‖)

private lemma memℓp_harmonic_mul (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * x n) 2 :=
  x.prop.mono' (norm_harmonic_mul_le x)

/-- Bounded harmonic diagonal operator `x ↦ (n ↦ (n + 1 : ℝ)⁻¹ * x n)` on `ℓ²(ℕ, ℝ)`, providing a
canonical injective Hilbert-space operator with dense, non-closed range. -/
def harmonicDiagCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (n + 1 : ℝ)⁻¹ * x n, memℓp_harmonic_mul x⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ (x n) (y n)
      map_smul' := fun c x ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) (norm_harmonic_mul_le x)

/-- Pointwise coordinate characterization of `ContinuousLinearMap.harmonicDiagCLM`. -/
theorem harmonicDiagCLM_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (harmonicDiagCLM x : ℕ → ℝ) = fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * x n := by rfl

@[simp, grind =]
theorem harmonicDiagCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicDiagCLM x n = (n + 1 : ℝ)⁻¹ * x n := by rfl

/-- `harmonicDiagCLM` is injective on `ℓ²(ℕ, ℝ)`. -/
theorem injective_harmonicDiagCLM : Function.Injective harmonicDiagCLM := by
  intro x y hxy
  ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hxy
  simp only [harmonicDiagCLM_apply] at hn
  have hne : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hne hn

private lemma orthogonal_range_harmonicDiagCLM :
    (LinearMap.range (harmonicDiagCLM :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  ext n
  have hmem : harmonicDiagCLM (lp.single 2 n (1 : ℝ)) ∈
      LinearMap.range (harmonicDiagCLM :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨lp.single 2 n (1 : ℝ), rfl⟩
  have hsingle : harmonicDiagCLM (lp.single 2 n (1 : ℝ)) = lp.single 2 n (n + 1 : ℝ)⁻¹ := by
    ext k
    rw [harmonicDiagCLM_apply, lp.single_apply, lp.single_apply]
    by_cases hkn : k = n
    · subst hkn
      simp
    · simp [hkn]
  have horth : ⟪y, lp.single 2 n (n + 1 : ℝ)⁻¹⟫_ℝ = 0 := by
    rw [← hsingle]
    exact (Submodule.mem_orthogonal' _ _).mp hy _ hmem
  rw [lp.inner_single_right] at horth
  change (n + 1 : ℝ)⁻¹ * y n = 0 at horth
  simpa only [lp.coeFn_zero, Pi.zero_apply] using
    (mul_eq_zero.mp horth).resolve_left (inv_ne_zero (by positivity))

/-- The range of `harmonicDiagCLM` is dense in `ℓ²(ℕ, ℝ)`. -/
theorem dense_range_harmonicDiagCLM :
    Dense (LinearMap.range (harmonicDiagCLM :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_range_harmonicDiagCLM, Submodule.top_coe]

private lemma memℓp_harmonicSeq : Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsum : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_pow, Nat.cast_add, Nat.cast_one]

private def harmonicSeqLp : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (n + 1 : ℝ)⁻¹, memℓp_harmonicSeq⟩

private lemma harmonicSeqLp_notMem_range :
    harmonicSeqLp ∉ LinearMap.range (harmonicDiagCLM :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨x, hx⟩
  have hx1 : ∀ n : ℕ, x n = 1 := fun n ↦ by
    have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hx
    change (n + 1 : ℝ)⁻¹ * x n = (n + 1 : ℝ)⁻¹ at hn
    have hne : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne (hn.trans (mul_one _).symm)
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) :=
    x.prop.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hconst1 : (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    funext n
    rw [hx1 n, norm_one, Real.one_rpow]
  rw [hconst1] at htend0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend0)

private lemma harmonicSeqLp_notMem_moorePenroseDom :
    harmonicSeqLp ∉ harmonicDiagCLM.moorePenroseDom := by
  rw [moorePenroseDom_def, orthogonal_range_harmonicDiagCLM, sup_bot_eq]
  exact harmonicSeqLp_notMem_range

/-- The dense-domain Moore–Penrose domain `harmonicDiagCLM.moorePenroseDom` is a proper subspace
of `ℓ²(ℕ, ℝ)`. -/
theorem moorePenroseDom_harmonicDiagCLM_ne_top :
    harmonicDiagCLM.moorePenroseDom ≠ ⊤ := by
  intro htop
  apply harmonicSeqLp_notMem_moorePenroseDom
  rw [htop]
  exact Submodule.mem_top

/-- The range of `harmonicDiagCLM` is not closed in `ℓ²(ℕ, ℝ)`. -/
theorem not_isClosed_range_harmonicDiagCLM :
    ¬ IsClosed (LinearMap.range (harmonicDiagCLM :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [← harmonicDiagCLM.moorePenroseDom_eq_top_iff_isClosed_range]
  exact moorePenroseDom_harmonicDiagCLM_ne_top

/-- Non-attainment witness for least squares on `ℓ²(ℕ, ℝ)`: there exists `y ∈ ℓ²(ℕ, ℝ)` outside
`harmonicDiagCLM.moorePenroseDom` such that `v ↦ ‖harmonicDiagCLM v - y‖ ^ 2` has no global
minimizer. -/
theorem exists_not_exists_isMinOn_harmonicDiagCLM :
    ∃ y : lp (fun _ : ℕ ↦ ℝ) 2,
      y ∉ harmonicDiagCLM.moorePenroseDom ∧
      ¬ ∃ u : lp (fun _ : ℕ ↦ ℝ) 2,
          IsMinOn (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖harmonicDiagCLM v - y‖ ^ 2) Set.univ u := by
  refine ⟨harmonicSeqLp, harmonicSeqLp_notMem_moorePenroseDom, ?_⟩
  rw [harmonicDiagCLM.exists_isMinOn_norm_sub_sq_iff_mem_moorePenroseDom,
    harmonicDiagCLM.adjoint_apply_mem_moorePenroseDom_iff_mem_moorePenroseDom]
  exact harmonicSeqLp_notMem_moorePenroseDom

end Witnesses

end ContinuousLinearMap

end
