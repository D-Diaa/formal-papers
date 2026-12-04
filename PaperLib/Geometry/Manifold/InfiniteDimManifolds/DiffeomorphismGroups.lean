/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Diffeomorphism.Disc
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import PaperLib.Analysis.LocallyConvex.FrechetMetric
import PaperLib.Geometry.Manifold.InfiniteDimManifolds.FrechetPrincipalConnections
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Smooth Vector Field Lie Algebras and Diffeomorphism Adjoint Actions

The infinite-dimensional real Lie algebra `PaperLib.FrechetLie.SmoothVectorFieldLie I M` of smooth
vector fields on a smooth manifold `M` modeled on a Banach space `E`, the adjoint representation
`PaperLib.FrechetLie.diffeoAdjointEquiv` / `PaperLib.FrechetLie.diffeoAdjointHom` of the smooth
diffeomorphism group `TauCeti.Diff I M ∞` by Lie algebra automorphisms, the subset-vanishing and
boundary-vanishing Lie subalgebras `PaperLib.FrechetLie.vanishingVectorFieldLieSubalgebra` and
`PaperLib.FrechetLie.boundaryVanishingLieSubalgebra` (with restricted adjoint actions of
`Diffeomorph.fixingSubgroup S` and `TauCeti.DiscDiff (d + 1)`), their closed Fréchet-subspace
structure under `ContMDiffSection.frameUniformSpace`, and unconditional non-abelian and
boundary-vanishing examples, proved under standard Lean axioms.

## Main definitions

* `PaperLib.FrechetLie.SmoothVectorFieldLie`,
  `PaperLib.FrechetLie.SmoothVectorFieldLie.toSectionLinearEquiv`: real vector space and Lie
  algebra of smooth vector fields on `M`, canonically linearly equivalent to
  `Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯`.
* `PaperLib.FrechetLie.vanishingVectorFieldLieSubalgebra`,
  `PaperLib.FrechetLie.boundaryVanishingLieSubalgebra`,
  `PaperLib.FrechetLie.vanishingVectorFieldSubmodule`: subset-vanishing and boundary-vanishing
  smooth vector field Lie subalgebras and submodules.
* `PaperLib.FrechetLie.diffeoPullbackLieEquiv`, `PaperLib.FrechetLie.diffeoAdjointEquiv`,
  `PaperLib.FrechetLie.diffeoAdjointHom`: pullback Lie algebra automorphisms and the adjoint
  representation of `TauCeti.Diff I M ∞`.
* `PaperLib.FrechetLie.fixingSubgroupAdjointEquiv`,
  `PaperLib.FrechetLie.fixingSubgroupAdjointHom`,
  `PaperLib.FrechetLie.discDiffAdjointEquiv`, `PaperLib.FrechetLie.discDiffAdjointHom`: restricted
  adjoint representations of `Diffeomorph.fixingSubgroup S` and `TauCeti.DiscDiff (d + 1)`.

## Main results

* `PaperLib.FrechetLie.SmoothVectorFieldLie.ext`,
  `PaperLib.FrechetLie.SmoothVectorFieldLie.bracket_apply`,
  `PaperLib.FrechetLie.SmoothVectorFieldLie.lie_swap`: extensionality, pointwise bracket
  formula, and antisymmetry for `SmoothVectorFieldLie`.
* `PaperLib.FrechetLie.isClosed_vanishingVectorFields_frameTopology`,
  `PaperLib.FrechetLie.isFrechetSpace_vanishingVectorFields`,
  `PaperLib.FrechetLie.exists_finite_frameCover_isFrechetSpace_boundaryVanishingVectorFields`:
  closedness and real Fréchet space structure on subset-vanishing and boundary-vanishing smooth
  vector fields.
* `PaperLib.FrechetLie.diffeoAdjointEquiv_one`, `PaperLib.FrechetLie.diffeoAdjointEquiv_mul`,
  `PaperLib.FrechetLie.diffeoAdjointEquiv_mem_vanishing_of_mem_fixingSubgroup`: functoriality of
  the adjoint action and invariance of vanishing Lie subalgebras under pointwise-fixing
  diffeomorphisms.

## References

* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Springer New York, Chapters 8--9,
  doi:10.1007/978-1-4419-9982-5.
* [A. Schmeding, *An introduction to infinite-dimensional differential geometry*][schmeding2023]
  (2023), Cambridge Studies in Advanced Mathematics 202, Chapters 2--4, ISBN 978-1-316-51488-7,
  MR4505843.

## Tags

vector fields, Lie algebra, diffeomorphism group, adjoint representation, Frechet space
-/

public section

namespace PaperLib.FrechetLie

open Bundle Filter Set Topology VectorField
open scoped ContDiff Manifold

/-! ### Section 1: The Real Lie Algebra of Smooth Vector Fields -/

section SmoothVectorFieldLieAlgebra

/-- The real vector space and Lie algebra of smooth vector fields
$\mathfrak{X}(M) = C^\infty(M, TM)$ on a smooth manifold `M`, wrapping Mathlib's
`Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` to provide canonical `LieRing` and `LieAlgebra ℝ`
instances without orphan instances on `ContMDiffSection`. -/
structure SmoothVectorFieldLie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent bundle `TangentSpace I`. -/
  toSection : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

namespace SmoothVectorFieldLie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise evaluation of a smooth vector field in `SmoothVectorFieldLie I M`. -/
instance instFunLike : DFunLike (SmoothVectorFieldLie I M) M (fun x ↦ TangentSpace I x) where
  coe X x := X.toSection x
  coe_injective X Y h := by
    cases X; cases Y; congr 1
    exact ContMDiffSection.ext (congrFun h)

/-- Pointwise extensionality for `SmoothVectorFieldLie I M`. -/
@[ext]
theorem ext {X Y : SmoothVectorFieldLie I M} (h : ∀ x : M, X x = Y x) : X = Y :=
  DFunLike.ext X Y h

/-- Coercion of `X : SmoothVectorFieldLie I M` evaluates its underlying `ContMDiffSection`. -/
theorem coe_apply (X : SmoothVectorFieldLie I M) (x : M) : X x = X.toSection x := rfl

/-- Additive commutative group structure on `SmoothVectorFieldLie I M` induced by pointwise
addition of smooth tangent sections. -/
noncomputable instance instAddCommGroup : AddCommGroup (SmoothVectorFieldLie I M) where
  add X Y := ⟨X.toSection + Y.toSection⟩
  zero := ⟨0⟩
  neg X := ⟨-X.toSection⟩
  sub X Y := ⟨X.toSection - Y.toSection⟩
  nsmul n X := ⟨n • X.toSection⟩
  zsmul n X := ⟨n • X.toSection⟩
  add_assoc X Y Z := congrArg mk (add_assoc X.toSection Y.toSection Z.toSection)
  zero_add X := congrArg mk (zero_add X.toSection)
  add_zero X := congrArg mk (add_zero X.toSection)
  nsmul_zero X := congrArg mk (zero_smul ℕ X.toSection)
  nsmul_succ n X := congrArg mk (succ_nsmul X.toSection n)
  zsmul_zero' X := congrArg mk (zero_smul ℤ X.toSection)
  zsmul_succ' n X := congrArg mk (SubNegMonoid.zsmul_succ' n X.toSection)
  zsmul_neg' n X := congrArg mk (SubNegMonoid.zsmul_neg' n X.toSection)
  neg_add_cancel X := congrArg mk (neg_add_cancel X.toSection)
  add_comm X Y := congrArg mk (add_comm X.toSection Y.toSection)
  sub_eq_add_neg X Y := congrArg mk (sub_eq_add_neg X.toSection Y.toSection)

/-- Canonical inhabited instance on `SmoothVectorFieldLie I M`, given by the zero vector field. -/
noncomputable instance instInhabited : Inhabited (SmoothVectorFieldLie I M) := ⟨0⟩

/-- Pointwise evaluation of `0` in `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem zero_apply (x : M) : (0 : SmoothVectorFieldLie I M) x = 0 := rfl

/-- Pointwise evaluation of `X + Y` in `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem add_apply (X Y : SmoothVectorFieldLie I M) (x : M) : (X + Y) x = X x + Y x := rfl

/-- Pointwise evaluation of `-X` in `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem neg_apply (X : SmoothVectorFieldLie I M) (x : M) : (-X) x = -(X x) := rfl

/-- Pointwise evaluation of `X - Y` in `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem sub_apply (X Y : SmoothVectorFieldLie I M) (x : M) : (X - Y) x = X x - Y x := rfl

/-- Real vector space structure on `SmoothVectorFieldLie I M` induced by pointwise scaling. -/
noncomputable instance instModule : Module ℝ (SmoothVectorFieldLie I M) where
  smul c X := ⟨c • X.toSection⟩
  one_smul X := congrArg mk (one_smul ℝ X.toSection)
  mul_smul a b X := congrArg mk (mul_smul a b X.toSection)
  smul_zero a := congrArg mk (smul_zero a)
  smul_add a X Y := congrArg mk (smul_add a X.toSection Y.toSection)
  add_smul a b X := congrArg mk (add_smul a b X.toSection)
  zero_smul X := congrArg mk (zero_smul ℝ X.toSection)

/-- Pointwise evaluation of scalar multiplication `c • X` in `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (X : SmoothVectorFieldLie I M) (x : M) : (c • X) x = c • X x := rfl

/-- The canonical `ℝ`-linear equivalence between `SmoothVectorFieldLie I M` and Mathlib's
smooth tangent section space `Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯`. -/
noncomputable def toSectionLinearEquiv :
    SmoothVectorFieldLie I M ≃ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun := SmoothVectorFieldLie.toSection
  invFun := SmoothVectorFieldLie.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `toSectionLinearEquiv`. -/
@[simp, grind =]
theorem toSectionLinearEquiv_apply (X : SmoothVectorFieldLie I M) :
    toSectionLinearEquiv X = X.toSection := by
  rfl

/-- Inverse evaluation of `toSectionLinearEquiv`. -/
@[simp, grind =]
theorem toSectionLinearEquiv_symm_apply (s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    toSectionLinearEquiv.symm s = ⟨s⟩ := by
  rfl

private theorem mdifferentiable_section (X : SmoothVectorFieldLie I M) :
    MDifferentiable I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
  X.toSection.contMDiff.mdifferentiable (by simp)

section BracketAndLie

variable [CompleteSpace E]

/-- The Lie bracket `⁅X, Y⁆` of smooth vector fields given by `VectorField.mlieBracket I`. -/
noncomputable instance instBracket :
    Bracket (SmoothVectorFieldLie I M) (SmoothVectorFieldLie I M) where
  bracket X Y :=
    ⟨{ toFun := VectorField.mlieBracket I (fun x ↦ X x) (fun x ↦ Y x)
       contMDiff_toFun := VectorField.contMDiff_mlieBracket X.toSection.contMDiff
         Y.toSection.contMDiff }⟩

/-- Pointwise formula for the Lie bracket on `SmoothVectorFieldLie I M`. -/
@[simp, grind =]
theorem bracket_apply (X Y : SmoothVectorFieldLie I M) (x : M) :
    ⁅X, Y⁆ x = VectorField.mlieBracket I (fun y ↦ X y) (fun y ↦ Y y) x := by
  rfl

/-- Antisymmetry of the Lie bracket of smooth vector fields: `⁅X, Y⁆ = -⁅Y, X⁆`. -/
theorem lie_swap (X Y : SmoothVectorFieldLie I M) : ⁅X, Y⁆ = -⁅Y, X⁆ := by
  ext x
  rw [bracket_apply, neg_apply, bracket_apply]
  exact VectorField.mlieBracket_swap_apply

/-- `LieRing` structure on `SmoothVectorFieldLie I M` induced by `VectorField.mlieBracket I`. -/
noncomputable instance instLieRing : LieRing (SmoothVectorFieldLie I M) where
  add_lie X Y Z := by
    have instIM : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    ext x
    rw [bracket_apply, add_apply, bracket_apply, bracket_apply]
    exact VectorField.mlieBracket_add_left (mdifferentiable_section X x)
      (mdifferentiable_section Y x)
  lie_add X Y Z := by
    have instIM : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    ext x
    rw [bracket_apply, add_apply, bracket_apply, bracket_apply]
    exact VectorField.mlieBracket_add_right (mdifferentiable_section Y x)
      (mdifferentiable_section Z x)
  lie_self X := by
    ext x
    rw [bracket_apply, zero_apply]
    exact congrFun (VectorField.mlieBracket_self (I := I) (V := fun y ↦ X y)) x
  leibniz_lie X Y Z := by
    have instIM : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
    ext x
    have hX := X.toSection.contMDiff.of_le (show (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ by simp)
    have hY := Y.toSection.contMDiff.of_le (show (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ by simp)
    have hZ := Z.toSection.contMDiff.of_le (show (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ by simp)
    rw [bracket_apply, add_apply, bracket_apply, bracket_apply]
    exact congrFun (VectorField.leibniz_identity_mlieBracket hX hY hZ) x

/-- `LieAlgebra ℝ` structure on `SmoothVectorFieldLie I M`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℝ (SmoothVectorFieldLie I M) where
  lie_smul c X Y := by
    have instIM : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    ext x
    rw [bracket_apply, smul_apply, bracket_apply]
    exact VectorField.mlieBracket_const_smul_right (mdifferentiable_section Y x)

end BracketAndLie

end SmoothVectorFieldLie

end SmoothVectorFieldLieAlgebra

/-! ### Section 2: Subset-Vanishing and Boundary-Vanishing Fréchet Lie Subalgebras -/

section VanishingSubalgebra

section LieSubalgebraPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **subset-vanishing Lie subalgebra** $\mathfrak{X}_S(M) \le \mathfrak{X}(M)$ of smooth
vector fields vanishing pointwise on `S : Set M`. -/
noncomputable def vanishingVectorFieldLieSubalgebra (S : Set M) :
    LieSubalgebra ℝ (SmoothVectorFieldLie I M) where
  carrier := {X | ∀ x ∈ S, X x = 0}
  add_mem' {X Y} hX hY x hx := by
    change (X + Y) x = 0
    rw [SmoothVectorFieldLie.add_apply, hX x hx, hY x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {X} hX x hx := by
    change (c • X) x = 0
    rw [SmoothVectorFieldLie.smul_apply, hX x hx, smul_zero]
  lie_mem' {X Y} hX hY x hx := by
    change ⁅X, Y⁆ x = 0
    rw [SmoothVectorFieldLie.bracket_apply]
    exact VectorField.mlieBracket_eq_zero_of_eq_zero (hX x hx) (hY x hx)

/-- Membership in `vanishingVectorFieldLieSubalgebra I M S` is pointwise vanishing on `S`. -/
theorem mem_vanishingVectorFieldLieSubalgebra_iff (S : Set M) {X : SmoothVectorFieldLie I M} :
    X ∈ vanishingVectorFieldLieSubalgebra I M S ↔ ∀ x ∈ S, X x = 0 := by
  rfl

/-- Evaluation of a member of `vanishingVectorFieldLieSubalgebra I M S` vanishes on `S`. -/
theorem apply_eq_zero_of_mem_vanishingVectorFieldLieSubalgebra {S : Set M}
    {X : SmoothVectorFieldLie I M} (hX : X ∈ vanishingVectorFieldLieSubalgebra I M S)
    {x : M} (hx : x ∈ S) : X x = 0 := by
  exact hX x hx

/-- Introduction rule for membership in `vanishingVectorFieldLieSubalgebra I M S`. -/
theorem mem_vanishingVectorFieldLieSubalgebra_of_forall {S : Set M}
    {X : SmoothVectorFieldLie I M} (hX : ∀ x ∈ S, X x = 0) :
    X ∈ vanishingVectorFieldLieSubalgebra I M S := by
  exact hX

/-- Vanishing on the empty set imposes no constraint on `SmoothVectorFieldLie I M`. -/
@[simp]
theorem vanishingVectorFieldLieSubalgebra_empty :
    vanishingVectorFieldLieSubalgebra I M (∅ : Set M) = ⊤ := by
  ext X
  simp only [mem_vanishingVectorFieldLieSubalgebra_iff, mem_empty_iff_false, false_implies,
    implies_true, LieSubalgebra.mem_top]

/-- Larger vanishing loci determine smaller Lie subalgebras. -/
@[gcongr]
theorem vanishingVectorFieldLieSubalgebra_antitone {S T : Set M} (hST : S ⊆ T) :
    vanishingVectorFieldLieSubalgebra I M T ≤ vanishingVectorFieldLieSubalgebra I M S := by
  intro _ hX x hx
  exact hX x (hST hx)

end LieSubalgebraPart

/-- The **boundary-vanishing Lie subalgebra** $\mathfrak{X}_\partial(M) \le \mathfrak{X}(M)$ of
smooth vector fields vanishing pointwise on $\partial M$ for a smooth manifold with boundary `M`
modeled on $\mathcal{R}\partial(d + 1)$. -/
noncomputable abbrev boundaryVanishingLieSubalgebra (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M] :
    LieSubalgebra ℝ (SmoothVectorFieldLie (𝓡∂ (d + 1)) M) :=
  vanishingVectorFieldLieSubalgebra (𝓡∂ (d + 1)) M ((𝓡∂ (d + 1)).boundary M)

/-- Membership in `boundaryVanishingLieSubalgebra d M` is pointwise vanishing on $\partial M$. -/
theorem mem_boundaryVanishingLieSubalgebra_iff (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    {X : SmoothVectorFieldLie (𝓡∂ (d + 1)) M} :
    X ∈ boundaryVanishingLieSubalgebra d M ↔ ∀ x ∈ (𝓡∂ (d + 1)).boundary M, X x = 0 := by
  rfl

/-- Any vector field in `boundaryVanishingLieSubalgebra d M` vanishes at boundary points. -/
theorem apply_eq_zero_of_mem_boundaryVanishingLieSubalgebra (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    {X : SmoothVectorFieldLie (𝓡∂ (d + 1)) M} (hX : X ∈ boundaryVanishingLieSubalgebra d M)
    {x : M} (hx : x ∈ (𝓡∂ (d + 1)).boundary M) : X x = 0 := by
  exact hX x hx

section SubmodulePart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The linear subspace of `Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯` consisting of smooth vector
fields vanishing pointwise on `S : Set M`. -/
def vanishingVectorFieldSubmodule (S : Set M) :
    Submodule ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  carrier := {X | ∀ x ∈ S, X x = 0}
  add_mem' hX hY x hx := by simp [hX x hx, hY x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hX x hx := by simp [hX x hx]

/-- Membership in `vanishingVectorFieldSubmodule I M S` is pointwise vanishing on `S`. -/
theorem mem_vanishingVectorFieldSubmodule_iff (S : Set M)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    X ∈ vanishingVectorFieldSubmodule I M S ↔ ∀ x ∈ S, X x = 0 := by
  rfl

/-- Evaluation of a member of `vanishingVectorFieldSubmodule I M S` vanishes on `S`. -/
theorem apply_eq_zero_of_mem_vanishingVectorFieldSubmodule {S : Set M}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ vanishingVectorFieldSubmodule I M S) {x : M} (hx : x ∈ S) : X x = 0 := by
  exact hX x hx

/-- Introduction rule for membership in `vanishingVectorFieldSubmodule I M S`. -/
theorem mem_vanishingVectorFieldSubmodule_of_forall {S : Set M}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : ∀ x ∈ S, X x = 0) :
    X ∈ vanishingVectorFieldSubmodule I M S := by
  exact hX

/-- Vanishing on the empty set gives the top submodule of smooth sections. -/
@[simp]
theorem vanishingVectorFieldSubmodule_empty :
    vanishingVectorFieldSubmodule I M (∅ : Set M) = ⊤ := by
  ext X
  simp only [mem_vanishingVectorFieldSubmodule_iff, mem_empty_iff_false, false_implies,
    implies_true, Submodule.mem_top]

/-- Larger vanishing loci determine smaller submodules of smooth sections. -/
@[gcongr]
theorem vanishingVectorFieldSubmodule_antitone {S T : Set M} (hST : S ⊆ T) :
    vanishingVectorFieldSubmodule I M T ≤ vanishingVectorFieldSubmodule I M S := by
  intro _ hX x hx
  exact hX x (hST hx)

/-- For any covering smooth frame system `(e, U, hU, hcover)` on `M`, the subset-vanishing
subspace `vanishingVectorFieldSubmodule I M S` is closed in `ContMDiffSection.frameUniformSpace`. -/
theorem isClosed_vanishingVectorFields_frameTopology (S : Set M)
    {ι : Type*}
    (e : ι → Trivialization E (π E (TangentSpace I : M → Type _)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameUniformSpace (I := I) (n := ∞) e U hU
    IsClosed (vanishingVectorFieldSubmodule I M S :
      Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
  let instFrame := ContMDiffSection.frameUniformSpace (I := I) (n := ∞) e U hU
  have heq : (vanishingVectorFieldSubmodule I M S :
      Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      ⋂ x ∈ S, (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x) ⁻¹' {0} := by
    ext s
    simp only [SetLike.mem_coe, mem_vanishingVectorFieldSubmodule_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  refine isClosed_biInter fun x _ ↦ ?_
  have hcle := (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x)
  have instT2 : T2Space (TangentSpace I x) := hcle.toHomeomorph.isEmbedding.t2Space
  exact isClosed_singleton.preimage
    (ContMDiffSection.continuous_eval_const (I := I) (n := ∞) e U hU hcover x)

private theorem isFrechetSpace_closed_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [UniformSpace V] [hV : IsFrechetSpace ℝ V] (W : Submodule ℝ V)
    (hW : IsClosed (W : Set V)) : IsFrechetSpace ℝ W := by
  have instUAG_V : IsUniformAddGroup V := hV.isUniformAddGroup
  have instUAG_W : IsUniformAddGroup W :=
    ⟨(⟨rfl⟩ : IsUniformInducing (Subtype.val : W → V)).uniformContinuous_iff.mpr
      (uniformContinuous_sub.comp
        (uniformContinuous_subtype_val.prodMap uniformContinuous_subtype_val))⟩
  have instT2_V : T2Space V := IsFrechetSpace.t2Space ℝ (E := V)
  have instCS_V : CompleteSpace V := hV.completeSpace
  have instCS_W : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨p, _, hp, _, _⟩ := Seminorm.exists_monotone_frechetMetrics_of_isFrechetSpace (𝕜 := ℝ)
    (E := V)
  have hpW : WithSeminorms (SeminormFamily.comp p W.subtype) :=
    LinearMap.withSeminorms_induced hp W.subtype
  exact IsFrechetSpace.of_withSeminorms hpW

/-- For any covering smooth frame system `(e, U, hU, hcover)` on `M`, the subset-vanishing smooth
vector field space `vanishingVectorFieldSubmodule I M S` is a real Fréchet space under the
subspace uniformity induced by `ContMDiffSection.frameUniformSpace`. -/
theorem isFrechetSpace_vanishingVectorFields [CompleteSpace E] [LocallyCompactSpace E] (S : Set M)
    {ι : Type*} [Countable ι]
    (e : ι → Trivialization E (π E (TangentSpace I : M → Type _)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    [∀ i, SigmaCompactSpace (U i)] (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := ContMDiffSection.frameUniformSpace (I := I) (n := ∞) e U hU
    IsFrechetSpace ℝ (vanishingVectorFieldSubmodule I M S) := by
  let instFrame := ContMDiffSection.frameUniformSpace (I := I) (n := ∞) e U hU
  have instFS : IsFrechetSpace ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    _root_.FrechetLie.isFrechetSpace_contMDiffSection (I := I) (n := ∞) e U hU hcover
  exact isFrechetSpace_closed_submodule (vanishingVectorFieldSubmodule I M S)
    (isClosed_vanishingVectorFields_frameTopology I M S e U hU hcover)

end SubmodulePart

/-- **Compact manifold with boundary specialization**: on any compact Hausdorff second-countable
smooth manifold with boundary `M` modeled on $\mathcal{R}\partial(d + 1)$, there exists a finite
covering smooth frame system making the boundary-vanishing smooth vector fields a real Fréchet
space. -/
theorem exists_finite_frameCover_isFrechetSpace_boundaryVanishingVectorFields (d : ℕ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
    [IsManifold (𝓡∂ (d + 1)) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ (k : ℕ) (e : Fin k → Trivialization (EuclideanSpace ℝ (Fin (d + 1)))
        (π (EuclideanSpace ℝ (Fin (d + 1))) (TangentSpace (𝓡∂ (d + 1)) : M → Type _)))
      (_ : ∀ i, MemTrivializationAtlas (e i))
      (U : Fin k → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet),
      (∀ x, ∃ i, x ∈ U i) ∧
      let _ := ContMDiffSection.frameUniformSpace (I := 𝓡∂ (d + 1)) (n := ∞) e U hU
      IsFrechetSpace ℝ (vanishingVectorFieldSubmodule (𝓡∂ (d + 1)) M
        ((𝓡∂ (d + 1)).boundary M)) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : M ↦ (trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
      (TangentSpace (𝓡∂ (d + 1)) : M → Type _) b).baseSet)
    (fun b ↦ (trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
      (TangentSpace (𝓡∂ (d + 1)) : M → Type _) b).open_baseSet)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  let eqv := s.equivFin
  let e : Fin s.card → Trivialization (EuclideanSpace ℝ (Fin (d + 1)))
      (π (EuclideanSpace ℝ (Fin (d + 1))) (TangentSpace (𝓡∂ (d + 1)) : M → Type _)) :=
    fun i ↦ trivializationAt (EuclideanSpace ℝ (Fin (d + 1)))
      (TangentSpace (𝓡∂ (d + 1)) : M → Type _) (eqv.symm i).1
  let U : Fin s.card → TopologicalSpace.Opens M := fun i ↦ ⟨(e i).baseSet, (e i).open_baseSet⟩
  have hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet := fun _ ↦ Subset.rfl
  have instSC : ∀ i, SigmaCompactSpace (U i) := fun i ↦
    have instLC : LocallyCompactSpace (U i) := (U i).isOpen.locallyCompactSpace
    inferInstance
  have hcover : ∀ x : M, ∃ i : Fin s.card, x ∈ U i := fun x ↦ by
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨eqv ⟨b, hb⟩, by simpa [U, e] using hxb⟩
  exact ⟨s.card, e, fun _ ↦ inferInstance, U, hU, hcover,
    isFrechetSpace_vanishingVectorFields (𝓡∂ (d + 1)) M ((𝓡∂ (d + 1)).boundary M) e U hU hcover⟩

end VanishingSubalgebra

/-! ### Section 3: Adjoint Representation of `TauCeti.Diff` and Boundary-Fixing Subgroups -/

section AdjointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] [IsManifold I ∞ M] in
private theorem diffeo_mfderiv_isInvertible (f : TauCeti.Diff I M ∞) (x : M) :
    (mfderiv I I f x).IsInvertible := by
  have hf : MDifferentiableAt I I f x := f.contMDiff.mdifferentiable (by simp) x
  have hfs : MDifferentiableAt I I f.symm (f x) := f.symm.contMDiff.mdifferentiable (by simp) (f x)
  have h1 : ∀ v : TangentSpace I x, mfderiv I I f.symm (f x) (mfderiv I I f x v) = v := by
    intro v
    have hcomp := mfderiv_comp x hfs hf
    have hid : (f.symm : M → M) ∘ (f : M → M) = id := funext f.symm_apply_apply
    rw [hid, mfderiv_id] at hcomp
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v) hcomp.symm
  have h2 : ∀ w : TangentSpace I (f x), mfderiv I I f x (mfderiv I I f.symm (f x) w) = w := by
    intro w
    have haux : ∀ (y : M) (hy : y = x) (L : TangentSpace I (f x) →L[ℝ] TangentSpace I y)
        (L' : TangentSpace I (f x) →L[ℝ] TangentSpace I x),
        (∀ u, (L u : E) = (L' u : E)) →
        (mfderiv I I f y).comp L = ContinuousLinearMap.id ℝ (TangentSpace I (f x)) →
        mfderiv I I f x (L' w) = w := fun y hy L L' hLL' hL ↦ by
      subst hy
      have heq : L = L' := ContinuousLinearMap.ext hLL'
      rw [← heq]
      exact congrArg (fun T : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) ↦ T w) hL
    have hfx : f.symm (f x) = x := f.symm_apply_apply x
    have hf' : MDifferentiableAt I I f (f.symm (f x)) := hfx.symm ▸ hf
    have hcomp := mfderiv_comp (f x) hf' hfs
    have hid : (f : M → M) ∘ (f.symm : M → M) = id := funext f.apply_symm_apply
    rw [hid, mfderiv_id] at hcomp
    exact haux (f.symm (f x)) hfx (mfderiv I I f.symm (f x)) (mfderiv I I f.symm (f x))
      (fun _ ↦ rfl) hcomp.symm
  exact ⟨ContinuousLinearEquiv.equivOfInverse (mfderiv I I f x) (mfderiv I I f.symm (f x)) h1 h2,
    rfl⟩

omit [CompleteSpace E] in
private theorem mpullback_diffeo_comp (g f : TauCeti.Diff I M ∞)
    (X : SmoothVectorFieldLie I M) :
    VectorField.mpullback I I (g * f : TauCeti.Diff I M ∞) (fun x ↦ X x) =
      VectorField.mpullback I I f (VectorField.mpullback I I g (fun x ↦ X x)) := by
  ext x
  have h := VectorField.mpullbackWithin_comp_of_right (I := I) (I' := I) (I'' := I)
    (f := f) (g := g) (V := fun y ↦ X y) (s := univ) (t := univ) (x₀ := x)
    (g.contMDiff.mdifferentiable (by simp) (f x)).mdifferentiableWithinAt
    (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I)
    (by simpa [mfderivWithin_univ] using diffeo_mfderiv_isInvertible I M f x)
  have hmul : ((g * f : TauCeti.Diff I M ∞) : M → M) = (g : M → M) ∘ (f : M → M) := rfl
  rw [hmul]
  simpa only [mpullbackWithin_univ] using h

private noncomputable def diffeoPullbackFun (f : TauCeti.Diff I M ∞)
    (X : SmoothVectorFieldLie I M) : SmoothVectorFieldLie I M :=
  ⟨{ toFun := VectorField.mpullback I I f (fun x ↦ X x)
     contMDiff_toFun := X.toSection.contMDiff.mpullback_vectorField f.contMDiff
       (diffeo_mfderiv_isInvertible I M f) (by simp) }⟩

/-- Pullback along a smooth self-diffeomorphism `f : TauCeti.Diff I M ∞` as a Lie algebra
automorphism `SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M`. -/
noncomputable def diffeoPullbackLieEquiv (f : TauCeti.Diff I M ∞) :
    SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M where
  toFun := diffeoPullbackFun I M f
  invFun := diffeoPullbackFun I M f⁻¹
  left_inv X := by
    ext x
    have h := congrFun (mpullback_diffeo_comp I M f f⁻¹ X).symm x
    simpa [diffeoPullbackFun, SmoothVectorFieldLie.coe_apply, VectorField.mpullback_id] using h
  right_inv X := by
    ext x
    have h := congrFun (mpullback_diffeo_comp I M f⁻¹ f X).symm x
    simpa [diffeoPullbackFun, SmoothVectorFieldLie.coe_apply, VectorField.mpullback_id] using h
  map_add' X Y := by
    ext x
    change VectorField.mpullback I I f (fun y ↦ (X + Y) y) x =
      VectorField.mpullback I I f (fun y ↦ X y) x + VectorField.mpullback I I f (fun y ↦ Y y) x
    exact VectorField.mpullback_add_apply
  map_smul' c X := by
    ext x
    change VectorField.mpullback I I f (fun y ↦ (c • X) y) x =
      c • VectorField.mpullback I I f (fun y ↦ X y) x
    exact VectorField.mpullback_const_smul_apply
  map_lie' {X Y} := by
    have instIM : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    ext x
    change VectorField.mpullback I I f (VectorField.mlieBracket I (fun y ↦ X y) (fun y ↦ Y y)) x =
      VectorField.mlieBracket I (VectorField.mpullback I I f (fun y ↦ X y))
        (VectorField.mpullback I I f (fun y ↦ Y y)) x
    exact VectorField.mpullback_mlieBracket (n := minSmoothness ℝ 2)
      (X.toSection.contMDiff.mdifferentiable (by simp) (f x))
      (Y.toSection.contMDiff.mdifferentiable (by simp) (f x))
      ((f.contMDiff.of_le (show (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ by simp)) x) le_rfl

/-- Pointwise evaluation of `diffeoPullbackLieEquiv`. -/
@[simp, grind =]
theorem diffeoPullbackLieEquiv_apply (f : TauCeti.Diff I M ∞) (X : SmoothVectorFieldLie I M)
    (x : M) :
    diffeoPullbackLieEquiv I M f X x = VectorField.mpullback I I f (fun y ↦ X y) x := by
  rfl

/-- The inverse of `diffeoPullbackLieEquiv I M f` is `diffeoPullbackLieEquiv I M f⁻¹`. -/
@[simp]
theorem diffeoPullbackLieEquiv_symm (f : TauCeti.Diff I M ∞) :
    (diffeoPullbackLieEquiv I M f).symm = diffeoPullbackLieEquiv I M f⁻¹ := by
  ext X x
  rfl

/-- Pointwise evaluation of `(diffeoPullbackLieEquiv I M f).symm`. -/
theorem diffeoPullbackLieEquiv_symm_apply (f : TauCeti.Diff I M ∞) (X : SmoothVectorFieldLie I M)
    (x : M) :
    (diffeoPullbackLieEquiv I M f).symm X x =
      VectorField.mpullback I I (f⁻¹ : TauCeti.Diff I M ∞) (fun y ↦ X y) x := by
  rfl

/-- The **adjoint Lie algebra automorphism** $\mathrm{Ad}_f = (f^{-1})^* \in
\mathrm{Aut}_{\mathrm{Lie}}(\mathfrak{X}(M))$ attached to `f : TauCeti.Diff I M ∞`. -/
noncomputable def diffeoAdjointEquiv (f : TauCeti.Diff I M ∞) :
    SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M :=
  diffeoPullbackLieEquiv I M f⁻¹

/-- Pointwise evaluation of `diffeoAdjointEquiv`. -/
@[simp, grind =]
theorem diffeoAdjointEquiv_apply (f : TauCeti.Diff I M ∞) (X : SmoothVectorFieldLie I M)
    (x : M) :
    diffeoAdjointEquiv I M f X x =
      VectorField.mpullback I I (f⁻¹ : TauCeti.Diff I M ∞) (fun y ↦ X y) x := by
  rfl

/-- The inverse of `diffeoAdjointEquiv I M f` is `diffeoAdjointEquiv I M f⁻¹`. -/
@[simp]
theorem diffeoAdjointEquiv_symm (f : TauCeti.Diff I M ∞) :
    (diffeoAdjointEquiv I M f).symm = diffeoAdjointEquiv I M f⁻¹ := by
  ext X x
  rfl

/-- Pointwise evaluation of `(diffeoAdjointEquiv I M f).symm`. -/
theorem diffeoAdjointEquiv_symm_apply (f : TauCeti.Diff I M ∞) (X : SmoothVectorFieldLie I M)
    (x : M) :
    (diffeoAdjointEquiv I M f).symm X x = VectorField.mpullback I I f (fun y ↦ X y) x := by
  rw [diffeoAdjointEquiv_symm, diffeoAdjointEquiv_apply, inv_inv]

/-- Identity law for `diffeoAdjointEquiv`: $\mathrm{Ad}_1 = \mathrm{id}$. -/
@[simp]
theorem diffeoAdjointEquiv_one :
    diffeoAdjointEquiv I M 1 = LieEquiv.refl := by
  ext X x
  change diffeoAdjointEquiv I M 1 X x = X x
  rw [diffeoAdjointEquiv_apply, inv_one]
  exact congrFun (VectorField.mpullback_id (I := I) (V := fun y ↦ X y)) x

/-- Composition law for `diffeoAdjointEquiv`: $\mathrm{Ad}_{g \circ f} = \mathrm{Ad}_g \circ
\mathrm{Ad}_f$. -/
theorem diffeoAdjointEquiv_mul (g f : TauCeti.Diff I M ∞) :
    diffeoAdjointEquiv I M (g * f) =
      (diffeoAdjointEquiv I M f).trans (diffeoAdjointEquiv I M g) := by
  ext X x
  change diffeoAdjointEquiv I M (g * f) X x =
    diffeoAdjointEquiv I M g (diffeoAdjointEquiv I M f X) x
  rw [diffeoAdjointEquiv_apply, diffeoAdjointEquiv_apply, mul_inv_rev]
  exact congrFun (mpullback_diffeo_comp I M f⁻¹ g⁻¹ X) x

/-- The **adjoint representation homomorphism** $\mathrm{Ad} \colon \mathrm{Diff}^\infty(M) \to
\mathrm{GL}(\mathfrak{X}(M))$ (whose values are Lie algebra automorphisms
`diffeoAdjointEquiv I M f`). -/
noncomputable def diffeoAdjointHom :
    TauCeti.Diff I M ∞ →* (SmoothVectorFieldLie I M ≃ₗ[ℝ] SmoothVectorFieldLie I M) where
  toFun f := (diffeoAdjointEquiv I M f).toLinearEquiv
  map_one' := by
    ext X x
    exact congrArg (fun e : SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M ↦ e X x)
      (diffeoAdjointEquiv_one I M)
  map_mul' g f := by
    ext X x
    exact congrArg (fun e : SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M ↦ e X x)
      (diffeoAdjointEquiv_mul I M g f)

/-- Pointwise evaluation of `diffeoAdjointHom`. -/
@[simp, grind =]
theorem diffeoAdjointHom_apply (f : TauCeti.Diff I M ∞) (X : SmoothVectorFieldLie I M) (x : M) :
    diffeoAdjointHom I M f X x = diffeoAdjointEquiv I M f X x := by
  rfl

/-- Any smooth self-diffeomorphism `f` fixing `S : Set M` pointwise preserves the vanishing
Lie subalgebra `vanishingVectorFieldLieSubalgebra I M S` under the adjoint action. -/
theorem diffeoAdjointEquiv_mem_vanishing_of_mem_fixingSubgroup (S : Set M)
    {f : TauCeti.Diff I M ∞} (hf : f ∈ Diffeomorph.fixingSubgroup (I := I) (n := ∞) S)
    {X : SmoothVectorFieldLie I M} (hX : X ∈ vanishingVectorFieldLieSubalgebra I M S) :
    diffeoAdjointEquiv I M f X ∈ vanishingVectorFieldLieSubalgebra I M S := by
  rw [mem_vanishingVectorFieldLieSubalgebra_iff] at hX ⊢
  intro x hx
  have hfinv : (f⁻¹ : TauCeti.Diff I M ∞) x = x :=
    Diffeomorph.apply_eq_of_mem_fixingSubgroup (inv_mem hf) hx
  rw [diffeoAdjointEquiv_apply, VectorField.mpullback_apply, hfinv, hX x hx, map_zero]

/-- Restricted **adjoint Lie algebra automorphism** of `f ∈ Diffeomorph.fixingSubgroup S` on
`vanishingVectorFieldLieSubalgebra I M S`. -/
noncomputable def fixingSubgroupAdjointEquiv (S : Set M)
    (f : Diffeomorph.fixingSubgroup (I := I) (n := ∞) S) :
    vanishingVectorFieldLieSubalgebra I M S ≃ₗ⁅ℝ⁆
      vanishingVectorFieldLieSubalgebra I M S where
  toFun X := ⟨diffeoAdjointEquiv I M f.1 X.1,
    diffeoAdjointEquiv_mem_vanishing_of_mem_fixingSubgroup I M S f.2 X.2⟩
  invFun X := ⟨diffeoAdjointEquiv I M f.1⁻¹ X.1,
    diffeoAdjointEquiv_mem_vanishing_of_mem_fixingSubgroup I M S (inv_mem f.2) X.2⟩
  left_inv X := Subtype.ext <| by
    have h := congrArg (fun e ↦ e X.1) (diffeoAdjointEquiv_mul I M f.1⁻¹ f.1)
    simpa [diffeoAdjointEquiv_one] using h.symm
  right_inv X := Subtype.ext <| by
    have h := congrArg (fun e ↦ e X.1) (diffeoAdjointEquiv_mul I M f.1 f.1⁻¹)
    simpa [diffeoAdjointEquiv_one] using h.symm
  map_add' X Y := Subtype.ext ((diffeoAdjointEquiv I M f.1).map_add X.1 Y.1)
  map_smul' c X := Subtype.ext ((diffeoAdjointEquiv I M f.1).map_smul c X.1)
  map_lie' {X Y} := Subtype.ext ((diffeoAdjointEquiv I M f.1).map_lie X.1 Y.1)

/-- Pointwise evaluation of `fixingSubgroupAdjointEquiv`. -/
@[simp, grind =]
theorem fixingSubgroupAdjointEquiv_apply (S : Set M)
    (f : Diffeomorph.fixingSubgroup (I := I) (n := ∞) S)
    (X : vanishingVectorFieldLieSubalgebra I M S) (x : M) :
    (fixingSubgroupAdjointEquiv I M S f X).1 x = diffeoAdjointEquiv I M f.1 X.1 x := by
  rfl

/-- The inverse of `fixingSubgroupAdjointEquiv I M S f` is
`fixingSubgroupAdjointEquiv I M S f⁻¹`. -/
@[simp]
theorem fixingSubgroupAdjointEquiv_symm (S : Set M)
    (f : Diffeomorph.fixingSubgroup (I := I) (n := ∞) S) :
    (fixingSubgroupAdjointEquiv I M S f).symm = fixingSubgroupAdjointEquiv I M S f⁻¹ := by
  ext X x
  rfl

/-- Pointwise evaluation of `(fixingSubgroupAdjointEquiv I M S f).symm`. -/
theorem fixingSubgroupAdjointEquiv_symm_apply (S : Set M)
    (f : Diffeomorph.fixingSubgroup (I := I) (n := ∞) S)
    (X : vanishingVectorFieldLieSubalgebra I M S) (x : M) :
    ((fixingSubgroupAdjointEquiv I M S f).symm X).1 x =
      diffeoAdjointEquiv I M f.1⁻¹ X.1 x := by
  rfl

/-- Restricted **adjoint representation homomorphism** of `Diffeomorph.fixingSubgroup S` on
`vanishingVectorFieldLieSubalgebra I M S`. -/
noncomputable def fixingSubgroupAdjointHom (S : Set M) :
    Diffeomorph.fixingSubgroup (I := I) (n := ∞) S →*
      (vanishingVectorFieldLieSubalgebra I M S ≃ₗ[ℝ]
        vanishingVectorFieldLieSubalgebra I M S) where
  toFun f := (fixingSubgroupAdjointEquiv I M S f).toLinearEquiv
  map_one' := by
    ext X x
    change (fixingSubgroupAdjointEquiv I M S 1 X).1 x = X.1 x
    rw [fixingSubgroupAdjointEquiv_apply]
    exact congrArg (fun e : SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M ↦ e X.1 x)
      (diffeoAdjointEquiv_one I M)
  map_mul' g f := by
    ext X x
    change (fixingSubgroupAdjointEquiv I M S (g * f) X).1 x =
      (fixingSubgroupAdjointEquiv I M S g (fixingSubgroupAdjointEquiv I M S f X)).1 x
    rw [fixingSubgroupAdjointEquiv_apply, fixingSubgroupAdjointEquiv_apply]
    exact congrArg (fun e : SmoothVectorFieldLie I M ≃ₗ⁅ℝ⁆ SmoothVectorFieldLie I M ↦ e X.1 x)
      (diffeoAdjointEquiv_mul I M g.1 f.1)

/-- Pointwise evaluation of `fixingSubgroupAdjointHom`. -/
@[simp, grind =]
theorem fixingSubgroupAdjointHom_apply (S : Set M)
    (f : Diffeomorph.fixingSubgroup (I := I) (n := ∞) S)
    (X : vanishingVectorFieldLieSubalgebra I M S) (x : M) :
    (fixingSubgroupAdjointHom I M S f X).1 x = diffeoAdjointEquiv I M f.1 X.1 x := by
  rfl

/-- Canonical **adjoint Lie algebra automorphism** of `f : TauCeti.DiscDiff (d + 1)` on the
boundary-vanishing smooth vector field Lie subalgebra of $\overline{B}^{d+1}$. -/
noncomputable def discDiffAdjointEquiv (d : ℕ) (f : TauCeti.DiscDiff (d + 1)) :
    boundaryVanishingLieSubalgebra d
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≃ₗ⁅ℝ⁆
      boundaryVanishingLieSubalgebra d
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  fixingSubgroupAdjointEquiv (𝓡∂ (d + 1))
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    ((𝓡∂ (d + 1)).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) f

/-- Pointwise evaluation of `discDiffAdjointEquiv`. -/
@[simp, grind =]
theorem discDiffAdjointEquiv_apply (d : ℕ) (f : TauCeti.DiscDiff (d + 1))
    (X : boundaryVanishingLieSubalgebra d
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (discDiffAdjointEquiv d f X).1 x =
      diffeoAdjointEquiv (𝓡∂ (d + 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) f.1 X.1 x := by
  rfl

/-- The inverse of `discDiffAdjointEquiv d f` is `discDiffAdjointEquiv d f⁻¹`. -/
@[simp]
theorem discDiffAdjointEquiv_symm (d : ℕ) (f : TauCeti.DiscDiff (d + 1)) :
    (discDiffAdjointEquiv d f).symm = discDiffAdjointEquiv d f⁻¹ := by
  ext X x
  rfl

/-- Pointwise evaluation of `(discDiffAdjointEquiv d f).symm`. -/
theorem discDiffAdjointEquiv_symm_apply (d : ℕ) (f : TauCeti.DiscDiff (d + 1))
    (X : boundaryVanishingLieSubalgebra d
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ((discDiffAdjointEquiv d f).symm X).1 x =
      diffeoAdjointEquiv (𝓡∂ (d + 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) f.1⁻¹ X.1 x := by
  rfl

/-- Canonical **adjoint representation homomorphism** of `TauCeti.DiscDiff (d + 1)` on the
boundary-vanishing smooth vector field Lie subalgebra of $\overline{B}^{d+1}$. -/
noncomputable def discDiffAdjointHom (d : ℕ) :
    TauCeti.DiscDiff (d + 1) →*
      (boundaryVanishingLieSubalgebra d
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≃ₗ[ℝ]
        boundaryVanishingLieSubalgebra d
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  fixingSubgroupAdjointHom (𝓡∂ (d + 1))
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    ((𝓡∂ (d + 1)).boundary (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))

/-- Pointwise evaluation of `discDiffAdjointHom`. -/
@[simp, grind =]
theorem discDiffAdjointHom_apply (d : ℕ) (f : TauCeti.DiscDiff (d + 1))
    (X : boundaryVanishingLieSubalgebra d
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (discDiffAdjointHom d f X).1 x =
      diffeoAdjointEquiv (𝓡∂ (d + 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) f.1 X.1 x := by
  rfl

end AdjointAction

/-! ### Section 4: Sanity Realizations -/

section SanityExamples

-- Non-abelian realization on `ℝ`: `X(t) = 1` and `Y(t) = t` satisfy `⁅X, Y⁆ ≠ 0`.
example : ∃ X Y : SmoothVectorFieldLie 𝓘(ℝ, ℝ) ℝ, ⁅X, Y⁆ ≠ 0 := by
  let vX : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t := fun _ ↦ (1 : ℝ)
  let vY : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t := fun t ↦ t
  let X : SmoothVectorFieldLie 𝓘(ℝ, ℝ) ℝ :=
    ⟨{ toFun := vX
       contMDiff_toFun := fun x ↦ by
         rw [Bundle.contMDiffAt_section_iff]
         have htriv : (fun y : ℝ ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x ⟨y, vX y⟩).2) =
             (fun _ : ℝ ↦ (1 : ℝ)) := by
           ext y
           simp [vX]
         rw [htriv]
         exact contMDiffAt_const }⟩
  let Y : SmoothVectorFieldLie 𝓘(ℝ, ℝ) ℝ :=
    ⟨{ toFun := vY
       contMDiff_toFun := fun x ↦ by
         rw [Bundle.contMDiffAt_section_iff]
         have htriv : (fun y : ℝ ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x ⟨y, vY y⟩).2) =
             (id : ℝ → ℝ) := by
           ext y
           simp [vY]
         rw [htriv]
         exact contMDiffAt_id }⟩
  refine ⟨X, Y, fun h0 ↦ ?_⟩
  have hval := congrArg (fun Z : SmoothVectorFieldLie 𝓘(ℝ, ℝ) ℝ ↦ Z 0) h0
  rw [SmoothVectorFieldLie.bracket_apply, SmoothVectorFieldLie.zero_apply] at hval
  have hbr : VectorField.mlieBracket 𝓘(ℝ, ℝ) vX vY 0 = (1 : ℝ) := by
    have h := VectorField.mlieBracket_const_left_model_space (𝕜 := ℝ) (F := ℝ) (1 : ℝ) vY 0
    have hid : fderiv ℝ (fun t : ℝ ↦ t) 0 = ContinuousLinearMap.id ℝ ℝ := fderiv_fun_id
    change VectorField.mlieBracket 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) 0 = (1 : ℝ)
    rw [h, hid, ContinuousLinearMap.id_apply]
  change VectorField.mlieBracket 𝓘(ℝ, ℝ) vX vY 0 = (0 : ℝ) at hval
  rw [hbr] at hval
  exact (one_ne_zero : (1 : ℝ) ≠ 0) hval

-- Nontriviality realization for `boundaryVanishingLieSubalgebra 0 [0, 1]` via `t ↦ t * (1 - t)`.
example :
    let _instCS : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
      instIccChartedSpace 0 1
    let _instIM : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) := instIsManifoldIcc 0 1
    Nontrivial (boundaryVanishingLieSubalgebra 0 (Set.Icc (0 : ℝ) 1)) := by
  intro _instCS _instIM
  let instFact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  let vfun : (t : Set.Icc (0 : ℝ) 1) → TangentSpace (𝓡∂ (0 + 1)) t :=
    fun t ↦ e1 (fun _ : Fin 1 ↦ (if (t : ℝ) < 1 then (1 : ℝ) else -1) * ((t : ℝ) * (1 - (t : ℝ))))
  have hv_contMDiff : ContMDiff (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)).tangent ∞
      (fun t : Set.Icc (0 : ℝ) 1 ↦
        (⟨t, vfun t⟩ : TangentBundle (𝓡∂ (0 + 1)) (Set.Icc (0 : ℝ) 1))) := by
    intro x
    rw [Bundle.contMDiffAt_section_iff]
    change ContMDiffAt (𝓡∂ (0 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun y : Set.Icc (0 : ℝ) 1 ↦
        (trivializationAt (EuclideanSpace ℝ (Fin 1))
          (TangentSpace (𝓡∂ (0 + 1)) : Set.Icc (0 : ℝ) 1 → Type _) x ⟨y, vfun y⟩).2) x
    have hcoeff : ∀ y ∈ (extChartAt (𝓡∂ (0 + 1)) x).source,
        (trivializationAt (EuclideanSpace ℝ (Fin 1))
          (TangentSpace (𝓡∂ (0 + 1)) : Set.Icc (0 : ℝ) 1 → Type _) x ⟨y, vfun y⟩).2 =
        e1 (fun _ : Fin 1 ↦ (if (x : ℝ) < 1 then (1 : ℝ) else -1) * ((y : ℝ) * (1 - (y : ℝ)))) := by
      intro y _
      change tangentCoordChange (𝓡∂ 1) y x y (vfun y) = _
      rw [TauCeti.tangentCoordChange_Icc y x y (mem_extChartAt_source y)]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, vfun]
      rw [← map_smul]
      congr 1; ext _
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hy1 : (y : ℝ) < 1 <;> by_cases hx1 : (x : ℝ) < 1 <;> simp [hy1, hx1]
    have hsub_val : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) x := by
      rw [contMDiffAt_iff]
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have hlin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) ↦
          if (x : ℝ) < 1 then p0 z + 0 else 1 - p0 z) := by
        split_ifs
        · exact p0.contDiff.add contDiff_const
        · exact contDiff_const.sub p0.contDiff
      refine hlin.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
        have hval := TauCeti.subtypeVal_extChartAt_Icc_symm x hz
        simpa only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          id_eq, p0, EuclideanSpace.proj, PiLp.proj_apply] using hval
      · have hval := TauCeti.subtypeVal_extChartAt_Icc_symm x (mem_extChartAt_target x)
        simpa only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          id_eq, p0, EuclideanSpace.proj, PiLp.proj_apply] using hval
    have hpoly : ContMDiffAt (𝓡∂ (0 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun y : Set.Icc (0 : ℝ) 1 ↦
          e1 (fun _ : Fin 1 ↦ (if (x : ℝ) < 1 then (1 : ℝ) else -1) * ((y : ℝ) * (1 - (y : ℝ)))))
        x := by
      let fR : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
        e1 (fun _ : Fin 1 ↦ (if (x : ℝ) < 1 then (1 : ℝ) else -1) * (t * (1 - t)))
      have hfR : ContDiff ℝ ∞ fR :=
        e1.contDiff.comp (contDiff_pi.mpr fun _ ↦
          contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)))
      exact (hfR.contMDiff.contMDiffAt).comp x hsub_val
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ (0 + 1)) x).mem_nhds
      (mem_extChartAt_source (I := 𝓡∂ (0 + 1)) x)] with y hy
    exact hcoeff y hy
  let X : SmoothVectorFieldLie (𝓡∂ (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    ⟨{ toFun := vfun, contMDiff_toFun := hv_contMDiff }⟩
  have hXmem : X ∈ boundaryVanishingLieSubalgebra 0 (Set.Icc (0 : ℝ) 1) := by
    rw [mem_boundaryVanishingLieSubalgebra_iff, boundary_Icc]
    rintro t (rfl | rfl)
    · change (vfun ⊥ : EuclideanSpace ℝ (Fin 1)) = 0
      have h0 : (fun _ : Fin 1 ↦ (if ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 then (1 : ℝ) else -1) *
          (((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) * (1 - ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ)))) = 0 := by
        ext _; simp
      exact (congrArg e1 h0).trans (map_zero e1)
    · change (vfun ⊤ : EuclideanSpace ℝ (Fin 1)) = 0
      have h1 : (fun _ : Fin 1 ↦ (if ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 then (1 : ℝ) else -1) *
          (((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) * (1 - ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ)))) = 0 := by
        ext _; simp
      exact (congrArg e1 h1).trans (map_zero e1)
  refine ⟨⟨X, hXmem⟩, 0, fun h0 ↦ ?_⟩
  have hhalf := congrArg (fun Z : boundaryVanishingLieSubalgebra 0 (Set.Icc (0 : ℝ) 1) ↦
    p0 (Z.1 ⟨1 / 2, by norm_num⟩)) h0
  simp only [ZeroMemClass.coe_zero, SmoothVectorFieldLie.zero_apply] at hhalf
  change p0 (vfun ⟨1 / 2, by norm_num⟩) = 0 at hhalf
  have hp0 : p0 (vfun ⟨1 / 2, by norm_num⟩) =
      (if ((⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 then (1 : ℝ) else -1) *
        (((1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ))) := rfl
  rw [hp0] at hhalf
  split_ifs at hhalf <;> norm_num at hhalf

end SanityExamples

end PaperLib.FrechetLie
