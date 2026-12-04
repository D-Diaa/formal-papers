module

public import PaperLib.Geometry.Complex.NordenMetric
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Symplectic.Finrank

/-!
# Curvature-Like Tensors and Weyl and Bochner Tensors on Norden Spaces

Domain-agnostic algebraic theory of curvature-like and Kähler curvature-like `(0, 4)`-tensors,
Kulkarni–Nomizu building blocks `ψ₁`, `ψ₂`, `π₁`, `π₂`, `π₃` (built on
`LinearMap.BilinForm.kulkarniNomizu` and `LanczosIdentity`), the pseudo-Riemannian Weyl tensor
(bridged to `ContMDiffNondegenerateMetric.weylTensor`), the Kähler–Norden Bochner tensor, and the
corresponding smooth `(0, 4)`-curvature tensors on almost complex manifolds with Norden metric
(built on `ContMDiffNondegenerateMetric.riemannTensor`).

## Main declarations

- **Pointwise curvature-like tensors & Ricci/scalar invariants (`Norden`)**:
  `IsCurvatureLikeTensor`, `IsKahlerCurvatureLikeTensor`, `IsHybridBilin`, `curvRicci`,
  `curvScalar`, `curvScalarStar`, `IsCurvatureLikeTensor.swap_pairs`, `curvRicci_isSymm`,
  `IsKahlerCurvatureLikeTensor.curvRicci_isHybrid`, `curvRicci_smul_metric`,
  `curvScalar_smul_metric`, `curvScalarStar_smul_metric`.
- **Canonical Kulkarni–Nomizu forms, Weyl & Bochner tensors (`Norden`)**:
  `psi1`, `psi2`, `pi1`, `pi2`, `pi3`, `pi3_eq_neg_psi1`, `isCurvatureLikeTensor_psi1`,
  `isCurvatureLikeTensor_psi2`, `isKahlerCurvatureLikeTensor_psi1_sub_psi2`, `curvRicci_psi1`,
  `curvRicci_psi2`, `curvRicci_psi1_sub_psi2`, `curvScalar_psi1_sub_psi2`,
  `curvScalarStar_psi1_sub_psi2`, `weylTensor`, `bochnerTensor`, `weylTensor_psi1_eq_zero`,
  `bochnerTensor_psi1_sub_psi2_eq_zero`, `bochnerTensor_pi1_sub_pi2_eq_zero`,
  `bochnerTensor_pi3_eq_zero`, `weylTensor_smul_metric`, `bochnerTensor_smul_metric`.
- **Smooth curvature tensors on Norden manifolds (`Norden`)**:
  `curvRicci_riemannTensor`, `curvScalar_riemannTensor`, `weylTensor_riemannTensor`,
  `AlmostComplexNordenStructure.curvTensor4`,
  `AlmostComplexNordenStructure.curvTensor4_eq_riemannTensor`,
  `AlmostComplexNordenStructure.isCurvatureLikeTensor_curvTensor4`,
  `AlmostComplexNordenStructure.weylTensor4`,
  `AlmostComplexNordenStructure.weylTensor4_eq_weylTensor`,
  `AlmostComplexNordenStructure.bochnerTensor4`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Norden

/-! ### 1. Curvature-Like Tensors, Ricci Invariants, and Building Blocks -/

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A multilinear `(0, 4)`-tensor `L` on `V` is **curvature-like** if it is antisymmetric in the
first two slots, antisymmetric in the last two slots, and satisfies the first Bianchi identity. -/
def IsCurvatureLikeTensor (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y z u : V, L x y z u = -L y x z u) ∧
  (∀ x y z u : V, L x y z u = -L x y u z) ∧
  (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0)

theorem isCurvatureLikeTensor_def (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsCurvatureLikeTensor L =
      ((∀ x y z u : V, L x y z u = -L y x z u) ∧
       (∀ x y z u : V, L x y z u = -L x y u z) ∧
       (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0)) := by rfl

@[simp, grind =] theorem isCurvatureLikeTensor_iff
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsCurvatureLikeTensor L ↔
      (∀ x y z u : V, L x y z u = -L y x z u) ∧
      (∀ x y z u : V, L x y z u = -L x y u z) ∧
      (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0) := Iff.rfl

namespace IsCurvatureLikeTensor
variable {L L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem antisymm_left (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u = -L y x z u := hL.1 x y z u

theorem antisymm_right (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u = -L x y u z := hL.2.1 x y z u

theorem bianchi (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u + L y z x u + L z x y u = 0 := hL.2.2 x y z u

/-- Every curvature-like tensor satisfies pair-interchange symmetry `L(x, y, z, u) = L(z, u, x, y)`.
-/
theorem swap_pairs (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u = L z u x y := by
  have h₁ := hL.bianchi x y z u
  have h₂ := hL.bianchi y x u z
  have h₃ := hL.bianchi z u x y
  have h₄ := hL.bianchi y z u x
  rw [hL.antisymm_left y x u z, hL.antisymm_right x y u z] at h₂
  rw [hL.antisymm_right u x z y, hL.antisymm_left u x y z,
    hL.antisymm_left x z u y, hL.antisymm_right z x u y] at h₃
  rw [hL.antisymm_right y z u x, hL.antisymm_right z u y x,
    hL.antisymm_right u y z x] at h₄
  linarith

theorem add (h₁ : IsCurvatureLikeTensor L₁) (h₂ : IsCurvatureLikeTensor L₂) :
    IsCurvatureLikeTensor (L₁ + L₂) :=
  ⟨fun x y z u ↦ by simp [h₁.1 x y z u, h₂.1 x y z u]; ring,
   fun x y z u ↦ by simp [h₁.2.1 x y z u, h₂.2.1 x y z u]; ring,
   fun x y z u ↦ by
     have b1 := h₁.2.2 x y z u; have b2 := h₂.2.2 x y z u
     simp only [LinearMap.add_apply]; linarith⟩

theorem smul (c : ℝ) (hL : IsCurvatureLikeTensor L) : IsCurvatureLikeTensor (c • L) :=
  ⟨fun x y z u ↦ by simp [hL.1 x y z u],
   fun x y z u ↦ by simp [hL.2.1 x y z u],
   fun x y z u ↦ by
     have b := hL.2.2 x y z u
     simp only [LinearMap.smul_apply, smul_eq_mul]; linear_combination c * b⟩

theorem neg (hL : IsCurvatureLikeTensor L) : IsCurvatureLikeTensor (-L) :=
  ⟨fun x y z u ↦ by simp [hL.1 x y z u],
   fun x y z u ↦ by simp [hL.2.1 x y z u],
   fun x y z u ↦ by
     have b := hL.2.2 x y z u
     simp only [LinearMap.neg_apply]; linarith⟩

theorem sub (h₁ : IsCurvatureLikeTensor L₁) (h₂ : IsCurvatureLikeTensor L₂) :
    IsCurvatureLikeTensor (L₁ - L₂) :=
  ⟨fun x y z u ↦ by simp [h₁.1 x y z u, h₂.1 x y z u]; ring,
   fun x y z u ↦ by simp [h₁.2.1 x y z u, h₂.2.1 x y z u]; ring,
   fun x y z u ↦ by
     have b1 := h₁.2.2 x y z u; have b2 := h₂.2.2 x y z u
     simp only [LinearMap.sub_apply]; linarith⟩

end IsCurvatureLikeTensor

theorem isCurvatureLikeTensor_zero :
    IsCurvatureLikeTensor (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- A `(0, 4)`-tensor `L` on `(V, J)` is **Kähler curvature-like** if it is curvature-like and
satisfies `L(x, y, J z, J u) = -L(x, y, z, u)`. -/
def IsKahlerCurvatureLikeTensor (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u

theorem isKahlerCurvatureLikeTensor_def (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsKahlerCurvatureLikeTensor J L =
      (IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u) := by rfl

@[simp, grind =] theorem isKahlerCurvatureLikeTensor_iff (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsKahlerCurvatureLikeTensor J L ↔
      IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u := Iff.rfl

namespace IsKahlerCurvatureLikeTensor
variable {J : AlmostComplexStructure V} {L L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem isCurvatureLikeTensor (hL : IsKahlerCurvatureLikeTensor J L) :
    IsCurvatureLikeTensor L := hL.1

theorem apply_J_J_right (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L x y (J z) (J u) = -L x y z u := hL.2 x y z u

theorem apply_J_J_left (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L (J x) (J y) z u = -L x y z u := by
  rw [hL.1.swap_pairs (J x) (J y) z u, hL.2 z u x y, hL.1.swap_pairs z u x y]

theorem apply_J_right (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L x y (J z) u = L x y z (J u) := by
  have h := hL.2 x y z (J u)
  rw [J.apply_apply, map_neg, neg_eq_iff_eq_neg] at h
  linarith

theorem add (h₁ : IsKahlerCurvatureLikeTensor J L₁)
    (h₂ : IsKahlerCurvatureLikeTensor J L₂) : IsKahlerCurvatureLikeTensor J (L₁ + L₂) :=
  ⟨h₁.1.add h₂.1, fun x y z u ↦ by simp [h₁.2 x y z u, h₂.2 x y z u]; ring⟩

theorem smul (c : ℝ) (hL : IsKahlerCurvatureLikeTensor J L) :
    IsKahlerCurvatureLikeTensor J (c • L) :=
  ⟨hL.1.smul c, fun x y z u ↦ by simp [hL.2 x y z u]⟩

theorem neg (hL : IsKahlerCurvatureLikeTensor J L) :
    IsKahlerCurvatureLikeTensor J (-L) :=
  ⟨hL.1.neg, fun x y z u ↦ by simp [hL.2 x y z u]⟩

theorem sub (h₁ : IsKahlerCurvatureLikeTensor J L₁)
    (h₂ : IsKahlerCurvatureLikeTensor J L₂) : IsKahlerCurvatureLikeTensor J (L₁ - L₂) :=
  ⟨h₁.1.sub h₂.1, fun x y z u ↦ by simp [h₁.2 x y z u, h₂.2 x y z u]; ring⟩

end IsKahlerCurvatureLikeTensor

theorem isKahlerCurvatureLikeTensor_zero (J : AlmostComplexStructure V) :
    IsKahlerCurvatureLikeTensor J (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  ⟨isCurvatureLikeTensor_zero, fun _ _ _ _ ↦ by simp⟩

/-- A bilinear form `S` on `(V, J)` is **hybrid** with respect to `J` if `S(x, J y) = S(y, J x)`
for all `x, y ∈ V`. -/
def IsHybridBilin (J : AlmostComplexStructure V) (S : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ x y : V, S x (J y) = S y (J x)

theorem isHybridBilin_def (J : AlmostComplexStructure V) (S : LinearMap.BilinForm ℝ V) :
    IsHybridBilin J S = ∀ x y : V, S x (J y) = S y (J x) := by rfl

@[simp, grind =] theorem isHybridBilin_iff (J : AlmostComplexStructure V)
    (S : LinearMap.BilinForm ℝ V) :
    IsHybridBilin J S ↔ ∀ x y : V, S x (J y) = S y (J x) := Iff.rfl

theorem isHybridBilin_iff_apply_J_J {J : AlmostComplexStructure V}
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) :
    IsHybridBilin J S ↔ ∀ x y : V, S (J x) (J y) = -S x y := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h1 := h (J x) y
    rw [hS.eq y (J (J x)), J.apply_apply, map_neg, LinearMap.neg_apply] at h1
    exact h1
  · have h1 := h (J x) y
    rw [J.apply_apply, map_neg, LinearMap.neg_apply, neg_inj] at h1
    rw [h1, hS.eq (J x) y]

namespace IsHybridBilin
variable {J : AlmostComplexStructure V} {S S₁ S₂ : LinearMap.BilinForm ℝ V}

theorem apply_J_comm (hS : IsHybridBilin J S) (x y : V) : S x (J y) = S y (J x) := hS x y

theorem apply_J_left (hS : IsHybridBilin J S) (hSym : S.IsSymm) (x y : V) :
    S (J x) y = S x (J y) := by rw [hSym.eq (J x) y, hS y x, hSym.eq x (J y)]

theorem apply_J_J (hS : IsHybridBilin J S) (hSym : S.IsSymm) (x y : V) :
    S (J x) (J y) = -S x y := (isHybridBilin_iff_apply_J_J hSym).mp hS x y

theorem add (h₁ : IsHybridBilin J S₁) (h₂ : IsHybridBilin J S₂) :
    IsHybridBilin J (S₁ + S₂) := fun x y ↦ by simp [h₁ x y, h₂ x y]

theorem smul (c : ℝ) (hS : IsHybridBilin J S) : IsHybridBilin J (c • S) :=
  fun x y ↦ by simp [hS x y]

theorem neg (hS : IsHybridBilin J S) : IsHybridBilin J (-S) := fun x y ↦ by simp [hS x y]

theorem sub (h₁ : IsHybridBilin J S₁) (h₂ : IsHybridBilin J S₂) :
    IsHybridBilin J (S₁ - S₂) := fun x y ↦ by simp [h₁ x y, h₂ x y]

end IsHybridBilin

theorem isHybridBilin_zero (J : AlmostComplexStructure V) : IsHybridBilin J 0 :=
  fun _ _ ↦ by simp

theorem IsNordenMetric.isHybridBilin {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) : IsHybridBilin J g :=
  fun x y ↦ by rw [← hg.apply_left, hg.apply_comm]

theorem IsNordenMetric.isHybridBilin_associatedNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) :
    IsHybridBilin J (associatedNordenMetric J g) :=
  hg.isNordenMetric_associatedNordenMetric.isHybridBilin

private def curvSlice (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private theorem compRight_add (A B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (A + B).compRight T = A.compRight T + B.compRight T := by ext u v; simp

private theorem compRight_sub (A B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (A - B).compRight T = A.compRight T - B.compRight T := by ext u v; simp

private theorem compRight_smul (c : ℝ) (A : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (c • A).compRight T = c • A.compRight T := by ext u v; simp

/-- The first Kulkarni–Nomizu tensor
`ψ₁(g, S)(x, y, z, u) = g(y, z) S(x, u) - g(x, z) S(y, u) + g(x, u) S(y, z) - g(y, u) S(x, z)`,
defined directly via `LinearMap.BilinForm.kulkarniNomizu`. -/
def psi1 (g S : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu g S

theorem psi1_def (g S : LinearMap.BilinForm ℝ V) :
    psi1 g S = LinearMap.BilinForm.kulkarniNomizu g S := by rfl

@[simp, grind =] theorem psi1_apply (g S : LinearMap.BilinForm ℝ V) (x y z u : V) :
    psi1 g S x y z u = g y z * S x u - g x z * S y u + g x u * S y z - g y u * S x z := by
  rw [psi1_def, LinearMap.BilinForm.kulkarniNomizu_apply]; ring

/-- The second Kulkarni–Nomizu tensor
`ψ₂(J, g, S)(x, y, z, u) = g(y, J z) S(x, J u) - g(x, J z) S(y, J u) +`
`g(x, J u) S(y, J z) - g(y, J u) S(x, J z)`, defined via `kulkarniNomizu` on `g(·, J·)` and
`S(·, J·)`. -/
def psi2 (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu (g.compRight J.toLinearMap) (S.compRight J.toLinearMap)

theorem psi2_def (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J g S =
      LinearMap.BilinForm.kulkarniNomizu (g.compRight J.toLinearMap) (S.compRight J.toLinearMap) :=
  by rfl

@[simp, grind =] theorem psi2_apply (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V)
    (x y z u : V) :
    psi2 J g S x y z u =
      g y (J z) * S x (J u) - g x (J z) * S y (J u) +
        g x (J u) * S y (J z) - g y (J u) * S x (J z) := by
  rw [psi2_def, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [LinearMap.BilinForm.compRight_apply]; ring

/-- The basic constant-curvature tensor `π₁(g) = (1/2) ψ₁(g, g)`. -/
def pi1 (g : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • psi1 g g

theorem pi1_def (g : LinearMap.BilinForm ℝ V) : pi1 g = (1 / 2 : ℝ) • psi1 g g := by rfl

@[simp, grind =] theorem pi1_apply (g : LinearMap.BilinForm ℝ V) (x y z u : V) :
    pi1 g x y z u = g y z * g x u - g x z * g y u := by
  simp only [pi1_def, LinearMap.smul_apply, smul_eq_mul, psi1_apply]; ring

/-- The basic tensor `π₂(J, g) = (1/2) ψ₂(J, g, g)`. -/
def pi2 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • psi2 J g g

theorem pi2_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi2 J g = (1 / 2 : ℝ) • psi2 J g g := by rfl

@[simp, grind =] theorem pi2_apply (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (x y z u : V) :
    pi2 J g x y z u = g y (J z) * g x (J u) - g x (J z) * g y (J u) := by
  simp only [pi2_def, LinearMap.smul_apply, smul_eq_mul, psi2_apply]; ring

/-- The third basic Kähler tensor `π₃(J, g) = ψ₂(J, g, g̃)`. -/
def pi3 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  psi2 J g (associatedNordenMetric J g)

theorem pi3_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = psi2 J g (associatedNordenMetric J g) := by rfl

/-- On an almost complex space `(V, J)`, `π₃(J, g) = -ψ₁(g, g̃)`. -/
theorem pi3_eq_neg_psi1 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = -psi1 g (associatedNordenMetric J g) := by
  ext x y z u
  simp only [pi3_def, psi2_apply, LinearMap.neg_apply, psi1_apply, associatedNordenMetric_apply,
    J.apply_apply, map_neg]
  ring

theorem psi1_add_right (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi1 g (S₁ + S₂) = psi1 g S₁ + psi1 g S₂ := by
  simp only [psi1_def, map_add]

theorem psi1_sub_right (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi1 g (S₁ - S₂) = psi1 g S₁ - psi1 g S₂ := by
  simp only [psi1_def, map_sub]

theorem psi1_smul_left (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi1 (c • g) S = c • psi1 g S := by
  simp only [psi1_def, map_smul, LinearMap.smul_apply]

theorem psi1_smul_right (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi1 g (c • S) = c • psi1 g S := by
  simp only [psi1_def, map_smul]

theorem psi2_add_right (J : AlmostComplexStructure V) (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi2 J g (S₁ + S₂) = psi2 J g S₁ + psi2 J g S₂ := by
  simp only [psi2_def, compRight_add, map_add]

theorem psi2_sub_right (J : AlmostComplexStructure V) (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi2 J g (S₁ - S₂) = psi2 J g S₁ - psi2 J g S₂ := by
  simp only [psi2_def, compRight_sub, map_sub]

theorem psi2_smul_left (J : AlmostComplexStructure V) (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J (c • g) S = c • psi2 J g S := by
  simp only [psi2_def, compRight_smul, map_smul, LinearMap.smul_apply]

theorem psi2_smul_right (J : AlmostComplexStructure V) (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J g (c • S) = c • psi2 J g S := by
  simp only [psi2_def, compRight_smul, map_smul]

theorem pi1_smul (c : ℝ) (g : LinearMap.BilinForm ℝ V) : pi1 (c • g) = (c ^ 2) • pi1 g := by
  ext x y z u
  simp only [pi1_def, psi1_smul_left, psi1_smul_right, LinearMap.smul_apply, smul_eq_mul]; ring

theorem pi2_smul (J : AlmostComplexStructure V) (c : ℝ) (g : LinearMap.BilinForm ℝ V) :
    pi2 J (c • g) = (c ^ 2) • pi2 J g := by
  ext x y z u
  simp only [pi2_def, psi2_smul_left, psi2_smul_right, LinearMap.smul_apply, smul_eq_mul]; ring

theorem pi3_smul (J : AlmostComplexStructure V) (c : ℝ) (g : LinearMap.BilinForm ℝ V) :
    pi3 J (c • g) = (c ^ 2) • pi3 J g := by
  have hassoc : associatedNordenMetric J (c • g) = c • associatedNordenMetric J g := by
    ext u v; simp [associatedNordenMetric_apply]
  ext x y z u
  simp only [pi3_def, hassoc, psi2_smul_left, psi2_smul_right, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem psi1_sub_psi2_associated (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    psi1 g (associatedNordenMetric J g) - psi2 J g (associatedNordenMetric J g) =
      (-2 : ℝ) • pi3 J g := by
  rw [← pi3_def, ← neg_neg (psi1 g (associatedNordenMetric J g)), ← pi3_eq_neg_psi1 J g]
  ext x y z u; simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul]; ring

/-- When `g` and `S` are symmetric, `ψ₁(g, S)` is curvature-like. -/
theorem isCurvatureLikeTensor_psi1 {g S : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hS : S.IsSymm) : IsCurvatureLikeTensor (psi1 g S) :=
  ⟨LinearMap.BilinForm.kulkarniNomizu_antisymm_first g S,
   LinearMap.BilinForm.kulkarniNomizu_antisymm_last g S,
   hg.kulkarniNomizu_cyclic_eq_zero hS⟩

/-- When `(V, J, g)` is a Norden space and `S` is hybrid, `ψ₂(J, g, S)` is curvature-like. -/
theorem isCurvatureLikeTensor_psi2 {J : AlmostComplexStructure V} {g S : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hSh : IsHybridBilin J S) :
    IsCurvatureLikeTensor (psi2 J g S) := by
  have hSJ : (S.compRight J.toLinearMap).IsSymm := ⟨hSh⟩
  have hgJ : g.compRight J.toLinearMap = associatedNordenMetric J g := by
    ext u v; simp [associatedNordenMetric_apply]
  refine ⟨LinearMap.BilinForm.kulkarniNomizu_antisymm_first _ _,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_last _ _, ?_⟩
  simpa only [psi2_def, hgJ] using
    hg.isSymm_associatedNordenMetric.kulkarniNomizu_cyclic_eq_zero hSJ

theorem psi1_apply_J_J (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V)
    (x y z u : V) : psi1 g S x y (J z) (J u) = psi2 J g S x y z u := by
  simp only [psi1_apply, psi2_apply]

/-- When `(V, J, g)` is a Norden space and `S` is symmetric and hybrid, `ψ₁(g, S) - ψ₂(J, g, S)` is
Kähler curvature-like. -/
theorem isKahlerCurvatureLikeTensor_psi1_sub_psi2 {J : AlmostComplexStructure V}
    {g S : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) : IsKahlerCurvatureLikeTensor J (psi1 g S - psi2 J g S) := by
  refine ⟨(isCurvatureLikeTensor_psi1 hg.isSymm hS).sub
    (isCurvatureLikeTensor_psi2 hg hSh), fun x y z u ↦ ?_⟩
  simp only [LinearMap.sub_apply, psi1_apply, psi2_apply, J.apply_apply, map_neg]
  ring

theorem isCurvatureLikeTensor_pi1 {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) :
    IsCurvatureLikeTensor (pi1 g) :=
  (isCurvatureLikeTensor_psi1 hg hg).smul _

theorem isCurvatureLikeTensor_pi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : IsCurvatureLikeTensor (pi2 J g) :=
  (isCurvatureLikeTensor_psi2 hg hg.isHybridBilin).smul _

theorem isKahlerCurvatureLikeTensor_pi1_sub_pi2 {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) :
    IsKahlerCurvatureLikeTensor J (pi1 g - pi2 J g) := by
  have heq : pi1 g - pi2 J g = (1 / 2 : ℝ) • (psi1 g g - psi2 J g g) := by
    ext x y z u; simp [pi1_def, pi2_def]; ring
  rw [heq]
  exact (isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg hg.isSymm hg.isHybridBilin).smul _

theorem isKahlerCurvatureLikeTensor_pi3 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) : IsKahlerCurvatureLikeTensor J (pi3 J g) := by
  have heq : pi3 J g = (-1 / 2 : ℝ) •
      (psi1 g (associatedNordenMetric J g) - psi2 J g (associatedNordenMetric J g)) := by
    rw [psi1_sub_psi2_associated J g, smul_smul]; norm_num
  rw [heq]
  exact (isKahlerCurvatureLikeTensor_psi1_sub_psi2 hg hg.isSymm_associatedNordenMetric
    hg.isHybridBilin_associatedNordenMetric).smul _

section FiniteDim
variable [FiniteDimensional ℝ V]

/-- The **Ricci tensor** `ρ_g(L)(y, z) = tr_g((u, v) ↦ L(u, y, z, v))` of a `(0, 4)`-tensor `L`.
-/
def curvRicci (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun y z ↦ g.metricTrace hnd (curvSlice L y z))
    (fun y₁ y₂ z ↦ by
      have h : curvSlice L (y₁ + y₂) z = curvSlice L y₁ z + curvSlice L y₂ z := by
        ext u v; simp [curvSlice]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c y z ↦ by
      have h : curvSlice L (c • y) z = c • curvSlice L y z := by
        ext u v; simp [curvSlice]
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)
    (fun y z₁ z₂ ↦ by
      have h : curvSlice L y (z₁ + z₂) = curvSlice L y z₁ + curvSlice L y z₂ := by
        ext u v; simp [curvSlice]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c y z ↦ by
      have h : curvSlice L y (c • z) = c • curvSlice L y z := by
        ext u v; simp [curvSlice]
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)

private theorem curvRicci_eq_trace_slice (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (curvSlice L y z) := rfl

theorem curvRicci_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

@[simp, grind =] theorem curvRicci_apply (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

theorem curvRicci_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (L₁ + L₂) = curvRicci g hnd L₁ + curvRicci g hnd L₂ := by
  ext y z
  have h : curvSlice (L₁ + L₂) y z = curvSlice L₁ y z + curvSlice L₂ y z := by
    ext u v; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_add]; rfl

theorem curvRicci_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (L₁ - L₂) = curvRicci g hnd L₁ - curvRicci g hnd L₂ := by
  ext y z
  have h : curvSlice (L₁ - L₂) y z = curvSlice L₁ y z - curvSlice L₂ y z := by
    ext u v; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_sub]; rfl

theorem curvRicci_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (c • L) = c • curvRicci g hnd L := by
  ext y z
  have h : curvSlice (c • L) y z = c • curvSlice L y z := by
    ext u v; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_smul]; rfl

theorem curvRicci_neg (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (-L) = -curvRicci g hnd L := by
  rw [← neg_one_smul ℝ L, curvRicci_smul, neg_one_smul]

@[simp] theorem curvRicci_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    curvRicci g hnd 0 = 0 := by
  rw [← zero_smul ℝ (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ), curvRicci_smul, zero_smul]

/-- The **scalar curvature** `τ_g(L) = tr_g(ρ_g(L))` of a `(0, 4)`-tensor `L`. -/
def curvScalar (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  g.metricTrace hnd (curvRicci g hnd L)

theorem curvScalar_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd L = g.metricTrace hnd (curvRicci g hnd L) := by rfl

theorem curvScalar_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (L₁ + L₂) = curvScalar g hnd L₁ + curvScalar g hnd L₂ := by
  simp [curvScalar_def, curvRicci_add]

theorem curvScalar_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (L₁ - L₂) = curvScalar g hnd L₁ - curvScalar g hnd L₂ := by
  simp [curvScalar_def, curvRicci_sub]

theorem curvScalar_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (c • L) = c * curvScalar g hnd L := by
  simp [curvScalar_def, curvRicci_smul]

theorem curvScalar_neg (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (-L) = -curvScalar g hnd L := by
  simp [curvScalar_def, curvRicci_neg]

@[simp] theorem curvScalar_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    curvScalar g hnd 0 = 0 := by simp [curvScalar_def]

/-- The **associated scalar curvature** `τ*_{J, g}(L) = tr_g(ρ_g(L)(·, J·))` of a `(0, 4)`-tensor
`L`. -/
def curvScalarStar (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  g.metricTrace hnd ((curvRicci g hnd L).compRight J.toLinearMap)

theorem curvScalarStar_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd L = g.metricTrace hnd ((curvRicci g hnd L).compRight J.toLinearMap) := by
  rfl

theorem curvScalarStar_add (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (L₁ + L₂) = curvScalarStar J g hnd L₁ + curvScalarStar J g hnd L₂ := by
  simp [curvScalarStar_def, curvRicci_add, compRight_add]

theorem curvScalarStar_sub (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (L₁ - L₂) = curvScalarStar J g hnd L₁ - curvScalarStar J g hnd L₂ := by
  simp [curvScalarStar_def, curvRicci_sub, compRight_sub]

theorem curvScalarStar_smul (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (c : ℝ) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (c • L) = c * curvScalarStar J g hnd L := by
  simp [curvScalarStar_def, curvRicci_smul, compRight_smul]

theorem curvScalarStar_neg (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (-L) = -curvScalarStar J g hnd L := by
  rw [← neg_one_smul ℝ L, curvScalarStar_smul]; ring

@[simp] theorem curvScalarStar_zero (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) : curvScalarStar J g hnd 0 = 0 := by
  rw [← zero_smul ℝ (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ), curvScalarStar_smul, zero_mul]

/-- The Ricci tensor `ρ_g(L)` of a curvature-like tensor `L` with respect to symmetric
nondegenerate `g` is symmetric. -/
theorem curvRicci_isSymm {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : IsCurvatureLikeTensor L) :
    (curvRicci g hnd L).IsSymm := by
  refine ⟨fun y z ↦ ?_⟩
  rw [curvRicci_eq_trace_slice, curvRicci_eq_trace_slice,
    ← LinearMap.BilinForm.metricTrace_flip hg hnd (curvSlice L y z)]
  congr 1; ext u v
  simp only [LinearMap.BilinForm.flip_apply, curvSlice, LinearMap.mk₂_apply]
  rw [hL.swap_pairs v y z u, hL.antisymm_left z u v y, hL.antisymm_right u z v y]; ring

/-- The Ricci tensor `ρ_g(L)` of a Kähler curvature-like tensor `L` on a Norden space `(V, J, g)`
is hybrid with respect to `J`. -/
theorem IsKahlerCurvatureLikeTensor.curvRicci_isHybrid {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g)
    {L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : IsKahlerCurvatureLikeTensor J L) :
    IsHybridBilin J (curvRicci g hg.nondegenerate L) := by
  intro x y
  have hslice : (curvSlice L x (J y)).comp J.toLinearMap J.toLinearMap = -curvSlice L (J x) y := by
    ext u v
    change L (J u) x (J y) (J v) = -L u (J x) y v
    rw [hL.apply_J_J_right (J u) x y v, hL.1.swap_pairs (J u) x y v, hL.apply_J_right y v u x,
      hL.1.swap_pairs y v u (J x)]
  rw [curvRicci_eq_trace_slice, ← neg_neg (g.metricTrace hg.nondegenerate (curvSlice L x (J y))),
    ← hg.metricTrace_comp_J, hslice, LinearMap.BilinForm.metricTrace_neg, neg_neg,
    ← curvRicci_eq_trace_slice, (curvRicci_isSymm hg.isSymm hg.nondegenerate hL.1).eq (J x) y]

/-- Scaling both `g` and `L` by `c ≠ 0` leaves the Ricci tensor invariant: `ρ_{c g}(c L) = ρ_g(L)`.
-/
theorem curvRicci_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    curvRicci (c • g) hnd_c (c • L) = curvRicci g hnd L := by
  ext y z
  have h : curvSlice (c • L) y z = c • curvSlice L y z := by ext u v; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c),
    LinearMap.BilinForm.metricTrace_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
    curvRicci_eq_trace_slice]

/-- Scaling `(g, L) ↦ (c g, c L)` scales `τ` by `c⁻¹`. -/
theorem curvScalar_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    curvScalar (c • g) hnd_c (c • L) = c⁻¹ * curvScalar g hnd L := by
  rw [curvScalar_def, curvRicci_smul_metric g hnd L hc hnd_c,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c), curvScalar_def]

/-- Scaling `(g, L) ↦ (c g, c L)` scales `τ*` by `c⁻¹`. -/
theorem curvScalarStar_smul_metric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    curvScalarStar J (c • g) hnd_c (c • L) = c⁻¹ * curvScalarStar J g hnd L := by
  rw [curvScalarStar_def, curvRicci_smul_metric g hnd L hc hnd_c,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c), curvScalarStar_def]

/-- Ricci trace of `ψ₁(g, S)`:
`ρ_g(ψ₁(g, S)) = (dim_ℝ V - 2) S + tr_g(S) g`. -/
theorem curvRicci_psi1 {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
    (S : LinearMap.BilinForm ℝ V) :
    curvRicci g hnd (psi1 g S) =
      ((Module.finrank ℝ V : ℝ) - 2) • S + g.metricTrace hnd S • g := by
  let b := Module.finBasis ℝ V
  ext y z
  rw [curvRicci_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ b]
  simp only [LinearMap.mk₂_apply, psi1_def, LinearMap.BilinForm.kulkarniNomizu_comm g S,
    LinearMap.BilinForm.sum_kulkarniNomizu_dualBasis g hnd S b y z,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Ricci trace of `ψ₂(J, g, S)` on a Norden space when `S` is symmetric and hybrid:
`ρ_g(ψ₂(J, g, S)) = 2 S + tr_g(S(·, J·)) g̃`. -/
theorem curvRicci_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi2 J g S) =
      (2 : ℝ) • S +
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          associatedNordenMetric J g := by
  ext y z
  have hdec : curvSlice (psi2 J g S) y z =
      g y (J z) • S.compRight J.toLinearMap -
        (g.toDual hg.nondegenerate (J z)).smulRight (S y ∘ₗ J.toLinearMap) +
        S y (J z) • associatedNordenMetric J g -
        (S.flip (J z)).smulRight (g.toDual hg.nondegenerate (J y)) := by
    ext u v
    simp only [curvSlice, LinearMap.mk₂_apply, psi2_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.compRight_apply,
      LinearMap.smulRight_apply, associatedNordenMetric_apply]
    change g y (J z) * S u (J v) - g u (J z) * S y (J v) + g u (J v) * S y (J z) -
        g y (J v) * S u (J z) =
      g y (J z) * S u (J v) - g (J z) u * S y (J v) + S y (J z) * g u (J v) -
        S u (J z) * g (J y) v
    rw [hg.apply_comm u (J z), hg.apply_left y v]; ring
  rw [curvRicci_eq_trace_slice, hdec, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    hg.metricTrace_associatedNordenMetric_g, mul_zero,
    LinearMap.BilinForm.metricTrace_smulRight_symm hg.isSymm hg.nondegenerate,
    LinearMap.BilinForm.metricTrace_smulRight]
  simp only [LinearMap.BilinForm.metricSharp_toDual_apply, LinearMap.comp_apply,
    LinearMap.BilinForm.flip_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    associatedNordenMetric_apply]
  have h1 : S y (J.toLinearMap (J.toLinearMap z)) = -S y z := by
    have hJJ : J.toLinearMap (J.toLinearMap z) = -z := J.apply_apply z
    rw [hJJ, map_neg]
  have h2 : S (J.toLinearMap y) (J.toLinearMap z) = -S y z := hSh.apply_J_J hS y z
  rw [h1, h2]; ring

/-- Ricci trace of `(ψ₁ - ψ₂)(S)` on a Norden space when `S` is symmetric and hybrid. -/
theorem curvRicci_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi1 g S - psi2 J g S) =
      ((Module.finrank ℝ V : ℝ) - 4) • S + g.metricTrace hg.nondegenerate S • g -
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          associatedNordenMetric J g := by
  rw [curvRicci_sub, curvRicci_psi1 hg.nondegenerate S, curvRicci_psi2 hg hS hSh]
  ext y z; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
private theorem finrank_real_eq_two_mul_half (J : AlmostComplexStructure V) :
    (Module.finrank ℝ V : ℝ) = 2 * ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by
  have heven : 2 * (Module.finrank ℝ V / 2) = Module.finrank ℝ V := by
    have h := J.even_finrank_real
    rw [even_iff_two_dvd] at h
    exact Nat.mul_div_cancel' h
  exact_mod_cast heven.symm

/-- Scalar curvature `τ_g` of `(ψ₁ - ψ₂)(S)`:
`τ_g((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S)` where `2n = dim_ℝ V`. -/
theorem curvScalar_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvScalar g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) * g.metricTrace hg.nondegenerate S := by
  have hfr := finrank_real_eq_two_mul_half J
  rw [curvScalar_def, curvRicci_psi1_sub_psi2 hg hS hSh, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, hg.metricTrace_associatedNordenMetric_g, hfr]
  ring

/-- Associated scalar curvature `τ*_{J, g}` of `(ψ₁ - ψ₂)(S)`:
`τ*_{J, g}((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S(·, J·))` where `2n = dim_ℝ V`. -/
theorem curvScalarStar_psi1_sub_psi2 {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) :
    curvScalarStar J g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) *
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) := by
  have hfr := finrank_real_eq_two_mul_half J
  have hassoc : (associatedNordenMetric J g).compRight J.toLinearMap = -g := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, associatedNordenMetric_apply,
      LinearMap.neg_apply]
    change g u (J (J v)) = -g u v
    rw [J.apply_apply, map_neg]
  have hgJ : g.compRight J.toLinearMap = associatedNordenMetric J g := by
    ext u v; simp [associatedNordenMetric_apply]
  rw [curvScalarStar_def, curvRicci_psi1_sub_psi2 hg hS hSh, compRight_sub, compRight_add,
    compRight_smul, compRight_smul, compRight_smul, hgJ, hassoc,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, hg.metricTrace_associatedNordenMetric_g, hfr]
  ring

/-! ### 2. Weyl and Bochner Curvature Tensors -/

/-- The pseudo-Riemannian **Weyl conformal curvature tensor** `W_g(L)` for `m = dim_ℝ V`:
`W_g(L) = L - (1 / (m - 2)) (ψ₁(g, ρ_g(L)) - (τ_g(L) / (m - 1)) π₁(g))`. -/
def weylTensor (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let m : ℝ := Module.finrank ℝ V
  L - (1 / (m - 2)) • (psi1 g (curvRicci g hnd L) - (curvScalar g hnd L / (m - 1)) • pi1 g)

theorem weylTensor_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd L =
      L - (1 / ((Module.finrank ℝ V : ℝ) - 2)) •
        (psi1 g (curvRicci g hnd L) -
          (curvScalar g hnd L / ((Module.finrank ℝ V : ℝ) - 1)) • pi1 g) := by rfl

theorem weylTensor_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (L₁ + L₂) = weylTensor g hnd L₁ + weylTensor g hnd L₂ := by
  ext x y z u
  simp only [weylTensor_def, curvRicci_add, psi1_add_right, curvScalar_add,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem weylTensor_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (L₁ - L₂) = weylTensor g hnd L₁ - weylTensor g hnd L₂ := by
  ext x y z u
  simp only [weylTensor_def, curvRicci_sub, psi1_sub_right, curvScalar_sub,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem weylTensor_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (c • L) = c • weylTensor g hnd L := by
  ext x y z u
  simp only [weylTensor_def, curvRicci_smul, psi1_smul_right, curvScalar_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem weylTensor_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    weylTensor g hnd 0 = 0 := by
  ext x y z u; simp [weylTensor_def]

/-- The Kähler–Norden **Bochner curvature tensor** `B_{J, g}(L)` for `n = dim_ℝ V / 2`:
`B_{J, g}(L) = L - (1 / (2(n - 2))) (ψ₁ - ψ₂)(ρ_g(L))` plus the scalar part
`(1 / (4(n - 1)(n - 2))) (τ_g(L)(π₁ - π₂) + τ*_{J, g}(L) π₃)`. -/
def bochnerTensor (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let n : ℝ := (Module.finrank ℝ V / 2 : ℕ)
  L - (1 / (2 * (n - 2))) • (psi1 g (curvRicci g hnd L) - psi2 J g (curvRicci g hnd L)) +
    (1 / (4 * (n - 1) * (n - 2))) •
      (curvScalar g hnd L • (pi1 g - pi2 J g) + curvScalarStar J g hnd L • pi3 J g)

theorem bochnerTensor_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd L =
      let n : ℝ := (Module.finrank ℝ V / 2 : ℕ)
      L - (1 / (2 * (n - 2))) • (psi1 g (curvRicci g hnd L) - psi2 J g (curvRicci g hnd L)) +
        (1 / (4 * (n - 1) * (n - 2))) •
          (curvScalar g hnd L • (pi1 g - pi2 J g) + curvScalarStar J g hnd L • pi3 J g) := by rfl

theorem bochnerTensor_add (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (L₁ + L₂) = bochnerTensor J g hnd L₁ + bochnerTensor J g hnd L₂ := by
  ext x y z u
  simp only [bochnerTensor_def, curvRicci_add, psi1_add_right, psi2_add_right, curvScalar_add,
    curvScalarStar_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem bochnerTensor_sub (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (L₁ - L₂) = bochnerTensor J g hnd L₁ - bochnerTensor J g hnd L₂ := by
  ext x y z u
  simp only [bochnerTensor_def, curvRicci_sub, psi1_sub_right, psi2_sub_right, curvScalar_sub,
    curvScalarStar_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem bochnerTensor_smul (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (c : ℝ) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (c • L) = c • bochnerTensor J g hnd L := by
  ext x y z u
  simp only [bochnerTensor_def, curvRicci_smul, psi1_smul_right, psi2_smul_right,
    curvScalar_smul, curvScalarStar_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem bochnerTensor_zero (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) : bochnerTensor J g hnd 0 = 0 := by
  ext x y z u; simp [bochnerTensor_def]

/-- Vanishing of the Weyl tensor on `ψ₁(g, S)` for `dim_ℝ V ≥ 3`. -/
theorem weylTensor_psi1_eq_zero {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
    (hdim : 3 ≤ Module.finrank ℝ V) (S : LinearMap.BilinForm ℝ V) :
    weylTensor g hnd (psi1 g S) = 0 := by
  have hm2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have hm1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have htau : curvScalar g hnd (psi1 g S) =
      2 * ((Module.finrank ℝ V : ℝ) - 1) * g.metricTrace hnd S := by
    rw [curvScalar_def, curvRicci_psi1 hnd S, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self]
    ring
  ext x y z u
  simp only [weylTensor_def, curvRicci_psi1 hnd S, htau, psi1_add_right, psi1_smul_right,
    pi1_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply]
  field_simp [hm2, hm1]
  ring

/-- Vanishing of the Bochner tensor on `(ψ₁ - ψ₂)(S)` for `dim_ℝ V ≥ 6` (`n ≥ 3`). -/
theorem bochnerTensor_psi1_sub_psi2_eq_zero {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V)
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    bochnerTensor J g hg.nondegenerate (psi1 g S - psi2 J g S) = 0 := by
  have hn3 : 3 ≤ Module.finrank ℝ V / 2 := by omega
  have hn2 : ((Module.finrank ℝ V / 2 : ℕ) : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by exact_mod_cast hn3
    linarith
  have hn1 : ((Module.finrank ℝ V / 2 : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by exact_mod_cast hn3
    linarith
  have hfr := finrank_real_eq_two_mul_half J
  have hric := curvRicci_psi1_sub_psi2 hg hS hSh
  have htau := curvScalar_psi1_sub_psi2 hg hS hSh
  have htaus := curvScalarStar_psi1_sub_psi2 hg hS hSh
  have hpsi_g : psi1 g (associatedNordenMetric J g) - psi2 J g (associatedNordenMetric J g) =
      (-2 : ℝ) • pi3 J g := psi1_sub_psi2_associated J g
  ext x y z u
  simp only [bochnerTensor_def, hric, htau, htaus, psi1_sub_right, psi1_add_right, psi1_smul_right,
    psi2_sub_right, psi2_add_right, psi2_smul_right, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
  have hpi3 : psi1 g (associatedNordenMetric J g) x y z u -
      psi2 J g (associatedNordenMetric J g) x y z u = (-2 : ℝ) * pi3 J g x y z u := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) ↦ T x y z u) hpsi_g
  have hpi12 : pi1 g x y z u - pi2 J g x y z u =
      (1 / 2 : ℝ) * (psi1 g g x y z u - psi2 J g g x y z u) := by
    simp [pi1_def, pi2_def]; ring
  rw [hpi12, hfr]
  have hpi3_eq : psi1 g (associatedNordenMetric J g) x y z u =
      psi2 J g (associatedNordenMetric J g) x y z u - 2 * pi3 J g x y z u := by linarith
  rw [hpi3_eq]
  field_simp [hn2, hn1]
  ring

/-- Vanishing of the Bochner tensor on `π₁ - π₂` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi1_sub_pi2_eq_zero {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi1 g - pi2 J g) = 0 := by
  have heq : pi1 g - pi2 J g = (1 / 2 : ℝ) • (psi1 g g - psi2 J g g) := by
    ext x y z u; simp [pi1_def, pi2_def]; ring
  rw [heq, bochnerTensor_smul,
    bochnerTensor_psi1_sub_psi2_eq_zero hg hdim hg.isSymm hg.isHybridBilin, smul_zero]

/-- Vanishing of the Bochner tensor on `π₃` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi3_eq_zero {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}
    (hg : IsNordenMetric J g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi3 J g) = 0 := by
  have heq : pi3 J g = (-1 / 2 : ℝ) •
      (psi1 g (associatedNordenMetric J g) - psi2 J g (associatedNordenMetric J g)) := by
    rw [psi1_sub_psi2_associated J g, smul_smul]; norm_num
  rw [heq, bochnerTensor_smul,
    bochnerTensor_psi1_sub_psi2_eq_zero hg hdim hg.isSymm_associatedNordenMetric
      hg.isHybridBilin_associatedNordenMetric, smul_zero]

/-- Conformal rescaling `(g, L) ↦ (c g, c L)` scales the Weyl tensor by `c`. -/
theorem weylTensor_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    weylTensor (c • g) hnd_c (c • L) = c • weylTensor g hnd L := by
  ext x y z u
  simp only [weylTensor_def, curvRicci_smul_metric g hnd L hc hnd_c,
    curvScalar_smul_metric g hnd L hc hnd_c, psi1_smul_left, pi1_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hc]

/-- Conformal rescaling `(g, L) ↦ (c g, c L)` scales the Bochner tensor by `c`. -/
theorem bochnerTensor_smul_metric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    bochnerTensor J (c • g) hnd_c (c • L) = c • bochnerTensor J g hnd L := by
  ext x y z u
  simp only [bochnerTensor_def, curvRicci_smul_metric g hnd L hc hnd_c,
    curvScalar_smul_metric g hnd L hc hnd_c, curvScalarStar_smul_metric J g hnd L hc hnd_c,
    psi1_smul_left, psi2_smul_left, pi1_smul, pi2_smul, pi3_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hc]

end FiniteDim
end Pointwise

/-! ### 3. Smooth Curvature Tensors on Norden Manifolds -/

section SmoothCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffCovariantDerivative_subsingleton
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Subsingleton (cov'.ContMDiffCovariantDerivative ∞) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ by cases h₁; cases h₂; rfl⟩

private theorem riemannTensor_congr_cov (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h₁ : cov₁.ContMDiffCovariantDerivative ∞) (h₂ : cov₂.ContMDiffCovariantDerivative ∞)
    (hcov : cov₁ = cov₂) (x : M) :
    @ContMDiffNondegenerateMetric.riemannTensor E _ _ _ H _ I M _ _ _ _ g cov₁ h₁ x =
      @ContMDiffNondegenerateMetric.riemannTensor E _ _ _ H _ I M _ _ _ _ g cov₂ h₂ x := by
  subst hcov
  have heq : h₁ = h₂ := (contMDiffCovariantDerivative_subsingleton cov₁).elim h₁ h₂
  subst heq; rfl

/-- The algebraic Ricci tensor `curvRicci` of `g.riemannTensor cov'` coincides with
`cov'.ricciTensor`. -/
theorem curvRicci_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    curvRicci (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      cov'.ricciTensor x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  ext y z
  rw [curvRicci_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    g.ricciTensor_eq_sum_riemannTensor_dualBasis cov' x b y z]
  rfl

/-- The algebraic scalar curvature `curvScalar` of `g.riemannTensor cov'` coincides with
`g.scalarCurvature cov'`. -/
theorem curvScalar_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    curvScalar (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      g.scalarCurvature cov' x := by
  rw [curvScalar_def, curvRicci_riemannTensor, g.scalarCurvature_def]

/-- The algebraic Weyl tensor `Norden.weylTensor` evaluated on `g.riemannTensor cov'` coincides
with `ContMDiffNondegenerateMetric.weylTensor`. -/
theorem weylTensor_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    weylTensor (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      g.weylTensor cov' x := by
  ext u v w z
  simp only [weylTensor_def, g.weylTensor_def, curvRicci_riemannTensor, curvScalar_riemannTensor,
    psi1_def, pi1_def, LinearMap.BilinForm.kulkarniNomizu_comm (g x).toBilinForm,
    g.schoutenTensor_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.BilinForm.kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

namespace AlmostComplexNordenStructure
variable (S : AlmostComplexNordenStructure I M)

/-- The Riemann `(0, 4)`-curvature tensor `R(u, v, w, z) = g(R(u, v) w, z)` of `(M, J, g)`,
defined via `ContMDiffNondegenerateMetric.riemannTensor`. -/
def curvTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.metric.riemannTensor S.cov x

theorem curvTensor4_def (x : M) :
    S.curvTensor4 x = S.metric.riemannTensor S.cov x := by rfl

theorem curvTensor4_eq_riemannTensor (x : M) :
    S.curvTensor4 x = S.metric.riemannTensor S.metric.leviCivitaConnection x :=
  riemannTensor_congr_cov S.metric S.instContMDiffCovariantDerivative
    (ContMDiffNondegenerateMetric.instContMDiffCovariantDerivativeLeviCivita S.metric)
    S.cov_def x

@[simp, grind =] theorem curvTensor4_apply (x : M) (u v w z : TangentSpace I x) :
    S.curvTensor4 x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := by
  rw [curvTensor4_def, S.metric.riemannTensor_apply]

theorem isCurvatureLikeTensor_curvTensor4 (x : M) :
    IsCurvatureLikeTensor (S.curvTensor4 x) :=
  ⟨fun u v w z ↦ S.metric.riemannTensor_antisymm_first S.cov x u v w z,
   fun u v w z ↦ S.isLeviCivitaConnection.isMetricCompatible.riemannTensor_antisymm_last x u v w z,
   fun u v w z ↦ S.metric.riemannTensor_cyclic_eq_zero S.cov S.isLeviCivitaConnection.torsion
     x u v w z⟩

/-- The Weyl conformal curvature tensor `W(R)` of `(M, J, g)` at `x : M`, defined directly via
`ContMDiffNondegenerateMetric.weylTensor`. -/
def weylTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.metric.weylTensor S.cov x

theorem weylTensor4_def (x : M) :
    S.weylTensor4 x = S.metric.weylTensor S.cov x := by rfl

theorem weylTensor4_eq_weylTensor (x : M) :
    S.weylTensor4 x =
      weylTensor (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x) :=
  (weylTensor_riemannTensor S.metric S.cov x).symm

/-- The Bochner curvature tensor `B(R)` of `(M, J, g)` at `x : M`. -/
def bochnerTensor4 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
    (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x)

theorem bochnerTensor4_def (x : M) :
    S.bochnerTensor4 x =
      bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curvTensor4 x) := by rfl

end AlmostComplexNordenStructure
end SmoothCurvature

end Norden
