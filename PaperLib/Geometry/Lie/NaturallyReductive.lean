/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Naturally Reductive Decompositions and the Koszul Form

Algebraic theory of naturally reductive decompositions of real metric Lie algebras, connecting the
symmetric Koszul form $U(X, Y) = \nabla_X Y - \frac{1}{2}[X, Y]$ to projections of
reductive decompositions `LieAlgebra.IsReductiveDecomposition K P`:

1. **The Koszul form `LieAlgebra.koszulForm`**: bilinear symmetric form
   $U(X, Y) = \nabla_X Y - \frac{1}{2}[X, Y]$, characterized by
   $2\langle U(X, Y), Z\rangle = -(\langle X, [Y, Z]\rangle + \langle Y, [X, Z]\rangle)$ and the
   adjoint formula $U(X, Y) = -\frac{1}{2}(\mathrm{ad}_X^* Y + \mathrm{ad}_Y^* X)$, specializing on
   the diagonal to `LieAlgebra.eulerArnoldDrift`.
2. **Projected Koszul form `LieAlgebra.koszulProj`**: projection of $U(X, Y)$ onto $P$ along $K$
   for a reductive decomposition $(K, P)$, with orthogonal projection identities when $K \perp P$.
3. **Naturally reductive decompositions `LieAlgebra.IsNaturallyReductiveDecomposition`**:
   orthogonality $K \perp P$ together with skew-adjointness of $Y \mapsto [X, Y]_P$ on $P$ for
   every $X \in P$, and the polarization equivalence with vanishing diagonal inner products
   $\langle [X, Y], X\rangle = 0$ on $P$.
4. **Main equivalence and special cases**: `LieAlgebra.koszulProj_eq_zero_iff` and
   `LieAlgebra.koszulProj_self_eq_zero_iff` characterize natural reductivity by vanishing of
   `koszulProj` on $P \times P$ (respectively on the diagonal of $P$); symmetric orthogonal
   decompositions and involutive isometric Lie automorphisms are naturally reductive; and
   bi-invariant metrics make $(\bot, \top)$ naturally reductive with vanishing Koszul form and
   Euler--Arnold drift.
5. **Concrete separation witnesses on `LieAlgebra.Milnor3`**: bi-invariant $\mathfrak{su}(2)$
   (`Milnor3 2 2 2`) yields a naturally reductive non-symmetric pair $(\bot, \top)$, while the
   axially symmetric Berger metric (`Milnor3 1 1 2`) admits a symmetric naturally reductive
   splitting whose Koszul form and Euler--Arnold drift are nonzero and whose $(\bot, \top)$ pair
   fails natural reductivity.

## Main declarations

* `LieAlgebra.koszulForm`, `LieAlgebra.inner_koszulForm`, `LieAlgebra.koszulForm_comm`,
  `LieAlgebra.koszulForm_self_eq_eulerArnoldDrift`, `LieAlgebra.koszulForm_eq_neg_half_adjoint_add`
* `LieAlgebra.koszulProj`, `LieAlgebra.koszulProj_mem_right`, `LieAlgebra.koszulProj_comm`,
  `LieAlgebra.inner_koszulProj_eq_inner_koszulForm`
* `LieAlgebra.IsNaturallyReductiveDecomposition`, `LieAlgebra.projAd`,
  `LieAlgebra.isNaturallyReductiveDecomposition_iff_inner_bracket`,
  `LieAlgebra.isNaturallyReductiveDecomposition_iff_inner_bracket_self`,
  `LieAlgebra.isNaturallyReductiveDecomposition_iff_adjoint_projAd`
* `LieAlgebra.koszulProj_eq_zero_iff`, `LieAlgebra.koszulProj_self_eq_zero_iff`,
  `LieAlgebra.isNaturallyReductiveDecomposition_of_isSymmetricDecomposition`,
  `LieAlgebra.isNaturallyReductiveDecomposition_of_isInvolutive`,
  `LieAlgebra.isNaturallyReductiveDecomposition_bot_top_of_lieInvariant`,
  `LieAlgebra.koszulForm_eq_zero_of_lieInvariant`
* `LieAlgebra.Milnor3.exists_isNaturallyReductive_and_not_isSymmetric`,
  `LieAlgebra.Milnor3.exists_nonBiInvariant_isNaturallyReductive_and_not_bot_top`,
  `LieAlgebra.Milnor3.not_isNaturallyReductiveDecomposition_bot_top_berger`
-/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### 1. The Koszul Form on a Metric Lie Algebra -/

section KoszulForm

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The Koszul symmetric bilinear form $U(X, Y) = \nabla_X Y - \frac{1}{2}[X, Y]$ of a
finite-dimensional real metric Lie algebra. -/
def koszulForm (X Y : L) : L :=
  metricLeviCivita X Y - (1 / 2 : ℝ) • ⁅X, Y⁆

/-- Definitional unfolding of `LieAlgebra.koszulForm`. -/
theorem koszulForm_def (X Y : L) :
    koszulForm X Y = metricLeviCivita X Y - (1 / 2 : ℝ) • ⁅X, Y⁆ := by
  rfl

/-- Splitting of the algebraic Levi-Civita connection into its skew and symmetric parts:
$\nabla_X Y = \frac{1}{2}[X, Y] + U(X, Y)$. -/
theorem metricLeviCivita_eq_half_lie_add_koszulForm (X Y : L) :
    metricLeviCivita X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ + koszulForm X Y := by
  rw [koszulForm_def, add_sub_cancel]

/-- Inner product characterization of the Koszul form:
$2\langle U(X, Y), Z \rangle = -(\langle X, [Y, Z] \rangle + \langle Y, [X, Z] \rangle)$. -/
theorem inner_koszulForm (X Y Z : L) :
    2 * ⟪koszulForm X Y, Z⟫ = -(⟪X, ⁅Y, Z⁆⟫ + ⟪Y, ⁅X, Z⁆⟫) := by
  rw [koszulForm_def, inner_sub_left, real_inner_smul_left, mul_sub,
    two_mul_inner_metricLeviCivita, ← lie_skew Z X, inner_neg_left,
    real_inner_comm X ⁅Y, Z⁆, real_inner_comm Y ⁅X, Z⁆]
  ring

/-- Characterization of `koszulForm X Y` by its defining inner product identity. -/
theorem eq_koszulForm_iff (X Y W : L) :
    W = koszulForm X Y ↔ ∀ Z : L, 2 * ⟪W, Z⟫ = -(⟪X, ⁅Y, Z⁆⟫ + ⟪Y, ⁅X, Z⁆⟫) := by
  refine ⟨fun h Z ↦ h ▸ inner_koszulForm X Y Z, fun h ↦ ?_⟩
  refine ext_inner_right ℝ fun Z ↦ ?_
  linarith [h Z, inner_koszulForm X Y Z]

/-- Symmetry of the Koszul form: $U(X, Y) = U(Y, X)$. -/
theorem koszulForm_comm (X Y : L) : koszulForm X Y = koszulForm Y X := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  linarith [inner_koszulForm X Y Z, inner_koszulForm Y X Z]

@[simp]
theorem koszulForm_add_left (X₁ X₂ Y : L) :
    koszulForm (X₁ + X₂) Y = koszulForm X₁ Y + koszulForm X₂ Y := by
  refine ext_inner_right ℝ fun Z ↦ mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ?_
  simp only [mul_add, inner_add_left, inner_koszulForm, add_lie, inner_add_right]
  ring

@[simp]
theorem koszulForm_add_right (X Y₁ Y₂ : L) :
    koszulForm X (Y₁ + Y₂) = koszulForm X Y₁ + koszulForm X Y₂ := by
  rw [koszulForm_comm, koszulForm_add_left, koszulForm_comm Y₁ X, koszulForm_comm Y₂ X]

@[simp]
theorem koszulForm_smul_left (c : ℝ) (X Y : L) :
    koszulForm (c • X) Y = c • koszulForm X Y := by
  refine ext_inner_right ℝ fun Z ↦ mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ?_
  rw [inner_koszulForm, real_inner_smul_left, real_inner_smul_left, smul_lie,
    real_inner_smul_right]
  have h1 := congrArg (c * ·) (inner_koszulForm X Y Z)
  linarith

@[simp]
theorem koszulForm_smul_right (c : ℝ) (X Y : L) :
    koszulForm X (c • Y) = c • koszulForm X Y := by
  rw [koszulForm_comm, koszulForm_smul_left, koszulForm_comm]

@[simp]
theorem koszulForm_zero_left (Y : L) : koszulForm (0 : L) Y = 0 := by
  simpa only [zero_smul] using koszulForm_smul_left (0 : ℝ) (0 : L) Y

@[simp]
theorem koszulForm_zero_right (X : L) : koszulForm X (0 : L) = 0 := by
  simpa only [zero_smul] using koszulForm_smul_right (0 : ℝ) X (0 : L)

@[simp]
theorem koszulForm_neg_left (X Y : L) : koszulForm (-X) Y = -koszulForm X Y := by
  simpa only [neg_one_smul] using koszulForm_smul_left (-1 : ℝ) X Y

@[simp]
theorem koszulForm_neg_right (X Y : L) : koszulForm X (-Y) = -koszulForm X Y := by
  simpa only [neg_one_smul] using koszulForm_smul_right (-1 : ℝ) X Y

@[simp]
theorem koszulForm_sub_left (X₁ X₂ Y : L) :
    koszulForm (X₁ - X₂) Y = koszulForm X₁ Y - koszulForm X₂ Y := by
  rw [sub_eq_add_neg, koszulForm_add_left, koszulForm_neg_left, ← sub_eq_add_neg]

@[simp]
theorem koszulForm_sub_right (X Y₁ Y₂ : L) :
    koszulForm X (Y₁ - Y₂) = koszulForm X Y₁ - koszulForm X Y₂ := by
  rw [sub_eq_add_neg, koszulForm_add_right, koszulForm_neg_right, ← sub_eq_add_neg]

/-- On the diagonal, the Koszul form coincides with the Euler--Arnold drift: $U(X, X) = B(X)$. -/
theorem koszulForm_self_eq_eulerArnoldDrift (X : L) :
    koszulForm X X = eulerArnoldDrift X := by
  rw [koszulForm_def, lie_self, smul_zero, sub_zero, eulerArnoldDrift_def]

/-- The diagonal Koszul form is orthogonal to $X$: $\langle U(X, X), X \rangle = 0$. -/
@[simp]
theorem inner_koszulForm_self (X : L) : ⟪koszulForm X X, X⟫ = 0 := by
  rw [koszulForm_self_eq_eulerArnoldDrift, inner_eulerArnoldDrift_self]

/-- Polarization identity expressing the Koszul form in terms of the Euler--Arnold drift:
$2 U(X, Y) = B(X + Y) - B(X) - B(Y)$. -/
theorem two_smul_koszulForm_eq_eulerArnoldDrift (X Y : L) :
    (2 : ℝ) • koszulForm X Y =
      eulerArnoldDrift (X + Y) - eulerArnoldDrift X - eulerArnoldDrift Y := by
  rw [← koszulForm_self_eq_eulerArnoldDrift (X + Y), ← koszulForm_self_eq_eulerArnoldDrift X,
    ← koszulForm_self_eq_eulerArnoldDrift Y, koszulForm_add_left, koszulForm_add_right,
    koszulForm_add_right, koszulForm_comm Y X]
  module

/-- Adjoint-operator expression for the Koszul form:
$U(X, Y) = -\frac{1}{2}(\mathrm{ad}_X^* Y + \mathrm{ad}_Y^* X)$. -/
theorem koszulForm_eq_neg_half_adjoint_add (X Y : L) :
    koszulForm X Y =
      -(1 / 2 : ℝ) •
        ((LinearMap.toContinuousLinearMap (ad ℝ L X)).adjoint Y +
          (LinearMap.toContinuousLinearMap (ad ℝ L Y)).adjoint X) := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  have hL :
      2 * ⟪-(1 / 2 : ℝ) •
        ((LinearMap.toContinuousLinearMap (ad ℝ L X)).adjoint Y +
          (LinearMap.toContinuousLinearMap (ad ℝ L Y)).adjoint X), Z⟫ =
      -(⟪Y, ⁅X, Z⁆⟫ + ⟪X, ⁅Y, Z⁆⟫) := by
    rw [real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    change 2 * (-(1 / 2 : ℝ) * (⟪Y, ⁅X, Z⁆⟫ + ⟪X, ⁅Y, Z⁆⟫)) = _
    ring
  linarith [inner_koszulForm X Y Z, hL]

/-- Equivariance of `koszulForm` under isometric Lie algebra equivalences. -/
theorem map_koszulForm {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆)
    (X Y : L) : e (koszulForm X Y) = koszulForm (e X) (e Y) := by
  rw [koszulForm_def, map_sub, map_smul, map_metricLeviCivita e he, he, koszulForm_def]

end KoszulForm

/-! ### 2. Orthogonal Projection Helpers and the Projected Koszul Form -/

section OrthogonalProjection

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- When $K \perp P$, pairing a $P$-projected vector with $Z \in P$ drops the projection:
$\langle U_P, Z \rangle = \langle U, Z \rangle$. -/
theorem inner_projection_right_eq_inner {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0)
    {Z : L} (hZ : Z ∈ P) (U : L) :
    ⟪P.projection K.toSubmodule h.isCompl.symm U, Z⟫ = ⟪U, Z⟫ := by
  have hsplit := Submodule.projection_add_projection_eq_self h.isCompl U
  have hK : ⟪K.toSubmodule.projection P h.isCompl U, Z⟫ = 0 :=
    hperp _ (Submodule.projection_apply_mem h.isCompl U) Z hZ
  have hadd := congrArg (fun W ↦ ⟪W, Z⟫) hsplit
  rw [inner_add_left, hK, zero_add] at hadd
  exact hadd

/-- Symmetric version of `inner_projection_right_eq_inner` for $Z \in P$ on the left. -/
theorem inner_right_projection_right_eq {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0)
    {Z : L} (hZ : Z ∈ P) (U : L) :
    ⟪Z, P.projection K.toSubmodule h.isCompl.symm U⟫ = ⟪Z, U⟫ := by
  rw [real_inner_comm, inner_projection_right_eq_inner h hperp hZ U, real_inner_comm]

/-- When $K \perp P$, the projection onto $P$ along $K$ is symmetric for the inner product:
$\langle U_P, V \rangle = \langle U, V_P \rangle$. -/
theorem inner_projection_right_symm {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0)
    (U V : L) :
    ⟪P.projection K.toSubmodule h.isCompl.symm U, V⟫ =
      ⟪U, P.projection K.toSubmodule h.isCompl.symm V⟫ := by
  rw [← inner_projection_right_eq_inner h hperp (Submodule.projection_apply_mem h.isCompl.symm V) U,
    inner_right_projection_right_eq h hperp (Submodule.projection_apply_mem h.isCompl.symm U) V]

/-- When $K \perp P$, any $P$-projected vector is orthogonal to $K$. -/
theorem inner_projection_right_eq_zero_of_mem_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0)
    {x : L} (hx : x ∈ K) (U : L) :
    ⟪P.projection K.toSubmodule h.isCompl.symm U, x⟫ = 0 := by
  rw [real_inner_comm]
  exact hperp x hx _ (Submodule.projection_apply_mem h.isCompl.symm U)

/-- When $K \perp P$, a vector $W \in P$ orthogonal to all of $P$ must vanish. -/
theorem eq_zero_of_mem_right_of_forall_inner_eq_zero {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0)
    {W : L} (hW : W ∈ P) (hinner : ∀ Z ∈ P, ⟪W, Z⟫ = 0) : W = 0 := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl Z
  have hu : ⟪W, (u : L)⟫ = 0 := by
    rw [real_inner_comm]
    exact hperp (u : L) u.2 W hW
  rw [inner_add_right, hu, zero_add, hinner (v : L) v.2, inner_zero_left]

end OrthogonalProjection

section KoszulProj

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The projection of the Koszul form $U(X, Y)$ onto the reductive complement $P$ along $K$:
$U(X, Y)_P$. -/
def koszulProj {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) : L :=
  P.projection K.toSubmodule h.isCompl.symm (koszulForm X Y)

/-- Definitional unfolding of `LieAlgebra.koszulProj`. -/
theorem koszulProj_def {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) :
    koszulProj h X Y = P.projection K.toSubmodule h.isCompl.symm (koszulForm X Y) := by
  rfl

/-- Values of `koszulProj` always lie in the reductive complement $P$. -/
theorem koszulProj_mem_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) : koszulProj h X Y ∈ P := by
  rw [koszulProj_def]
  exact Submodule.projection_apply_mem h.isCompl.symm (koszulForm X Y)

/-- Symmetry of the projected Koszul form: `koszulProj h X Y = koszulProj h Y X`. -/
theorem koszulProj_comm {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) : koszulProj h X Y = koszulProj h Y X := by
  rw [koszulProj_def, koszulProj_def, koszulForm_comm]

@[simp]
theorem koszulProj_add_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X₁ X₂ Y : L) :
    koszulProj h (X₁ + X₂) Y = koszulProj h X₁ Y + koszulProj h X₂ Y := by
  simp only [koszulProj_def, koszulForm_add_left, map_add]

@[simp]
theorem koszulProj_add_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y₁ Y₂ : L) :
    koszulProj h X (Y₁ + Y₂) = koszulProj h X Y₁ + koszulProj h X Y₂ := by
  simp only [koszulProj_def, koszulForm_add_right, map_add]

@[simp]
theorem koszulProj_smul_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (c : ℝ) (X Y : L) :
    koszulProj h (c • X) Y = c • koszulProj h X Y := by
  simp only [koszulProj_def, koszulForm_smul_left, map_smul]

@[simp]
theorem koszulProj_smul_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (c : ℝ) (X Y : L) :
    koszulProj h X (c • Y) = c • koszulProj h X Y := by
  simp only [koszulProj_def, koszulForm_smul_right, map_smul]

@[simp]
theorem koszulProj_zero_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (Y : L) : koszulProj h (0 : L) Y = 0 := by
  simp only [koszulProj_def, koszulForm_zero_left, map_zero]

@[simp]
theorem koszulProj_zero_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X : L) : koszulProj h X (0 : L) = 0 := by
  simp only [koszulProj_def, koszulForm_zero_right, map_zero]

@[simp]
theorem koszulProj_neg_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) : koszulProj h (-X) Y = -koszulProj h X Y := by
  simp only [koszulProj_def, koszulForm_neg_left, map_neg]

@[simp]
theorem koszulProj_neg_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) : koszulProj h X (-Y) = -koszulProj h X Y := by
  simp only [koszulProj_def, koszulForm_neg_right, map_neg]

@[simp]
theorem koszulProj_sub_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X₁ X₂ Y : L) :
    koszulProj h (X₁ - X₂) Y = koszulProj h X₁ Y - koszulProj h X₂ Y := by
  simp only [koszulProj_def, koszulForm_sub_left, map_sub]

@[simp]
theorem koszulProj_sub_right {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y₁ Y₂ : L) :
    koszulProj h X (Y₁ - Y₂) = koszulProj h X Y₁ - koszulProj h X Y₂ := by
  simp only [koszulProj_def, koszulForm_sub_right, map_sub]

/-- On the diagonal, `koszulProj` equals the $P$-projection of the Euler--Arnold drift. -/
theorem koszulProj_self_eq_projection_eulerArnoldDrift {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X : L) :
    koszulProj h X X = P.projection K.toSubmodule h.isCompl.symm (eulerArnoldDrift X) := by
  rw [koszulProj_def, koszulForm_self_eq_eulerArnoldDrift]

/-- Polarization identity for the projected Koszul form. -/
theorem two_smul_koszulProj_eq_polarize {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : L) :
    (2 : ℝ) • koszulProj h X Y =
      koszulProj h (X + Y) (X + Y) - koszulProj h X X - koszulProj h Y Y := by
  rw [koszulProj_add_left, koszulProj_add_right, koszulProj_add_right, koszulProj_comm h Y X]
  module

/-- When $K \perp P$ and $Z \in P$, pairing with `koszulProj h X Y` equals pairing with
`koszulForm X Y`. -/
theorem inner_koszulProj_eq_inner_koszulForm {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ k ∈ K, ∀ p ∈ P, ⟪k, p⟫ = 0)
    {Z : L} (hZ : Z ∈ P) (X Y : L) :
    ⟪koszulProj h X Y, Z⟫ = ⟪koszulForm X Y, Z⟫ := by
  rw [koszulProj_def]
  exact inner_projection_right_eq_inner h hperp hZ (koszulForm X Y)

/-- Explicit inner product formula for `koszulProj` against $Z \in P$ when $K \perp P$. -/
theorem two_mul_inner_koszulProj {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ k ∈ K, ∀ p ∈ P, ⟪k, p⟫ = 0)
    {Z : L} (hZ : Z ∈ P) (X Y : L) :
    2 * ⟪koszulProj h X Y, Z⟫ = -(⟪X, ⁅Y, Z⁆⟫ + ⟪Y, ⁅X, Z⁆⟫) := by
  rw [inner_koszulProj_eq_inner_koszulForm h hperp hZ X Y, inner_koszulForm]

/-- When $K \perp P$, `koszulProj h X Y` is orthogonal to every element of $K$. -/
theorem inner_koszulProj_eq_zero_of_mem_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ k ∈ K, ∀ p ∈ P, ⟪k, p⟫ = 0)
    {Z : L} (hZ : Z ∈ K) (X Y : L) : ⟪koszulProj h X Y, Z⟫ = 0 := by
  rw [koszulProj_def]
  exact inner_projection_right_eq_zero_of_mem_left h hperp hZ (koszulForm X Y)

end KoszulProj

/-! ### 3. Naturally Reductive Decompositions and Skew-Adjoint Projected Adjoint -/

section NaturallyReductive

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- A reductive decomposition `(K, P)` of a real metric Lie algebra `L` is *naturally reductive* if
$K \perp P$ and the projected operator $Y \mapsto [X, Y]_P$ on $P$ is skew-adjoint for every
$X \in P$:
$\langle [X, Y]_P, Z \rangle = -\langle Y, [X, Z]_P \rangle$ for all $X, Y, Z \in P$. -/
def IsNaturallyReductiveDecomposition {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) : Prop :=
  (∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧
    ∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P,
      ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Z⟫ =
        -⟪Y, P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆⟫

/-- Definitional unfolding of `LieAlgebra.IsNaturallyReductiveDecomposition`. -/
theorem isNaturallyReductiveDecomposition_def {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) :
    IsNaturallyReductiveDecomposition h =
      ((∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧
        ∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P,
          ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Z⟫ =
            -⟪Y, P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆⟫) := by
  rfl

/-- Characterization of `LieAlgebra.IsNaturallyReductiveDecomposition`. -/
@[simp, grind =]
theorem isNaturallyReductiveDecomposition_iff {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) :
    IsNaturallyReductiveDecomposition h ↔
      (∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧
        ∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P,
          ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Z⟫ =
            -⟪Y, P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆⟫ := by
  exact Iff.rfl

namespace IsNaturallyReductiveDecomposition

variable {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} {h : IsReductiveDecomposition K P}

/-- Orthogonality $K \perp P$ for a naturally reductive decomposition. -/
theorem orthogonal (hnr : IsNaturallyReductiveDecomposition h) {x y : L}
    (hx : x ∈ K) (hy : y ∈ P) : ⟪x, y⟫ = 0 :=
  ((isNaturallyReductiveDecomposition_iff h).mp hnr).1 x hx y hy

/-- Symmetry of orthogonality $P \perp K$ for a naturally reductive decomposition. -/
theorem inner_orthogonal (hnr : IsNaturallyReductiveDecomposition h) {x y : L}
    (hx : x ∈ K) (hy : y ∈ P) : ⟪y, x⟫ = 0 := by
  rw [real_inner_comm, hnr.orthogonal hx hy]

/-- Skew-adjointness of the projected bracket on $P$. -/
theorem inner_proj_bracket_eq_neg (hnr : IsNaturallyReductiveDecomposition h) {X Y Z : L}
    (hX : X ∈ P) (hY : Y ∈ P) (hZ : Z ∈ P) :
    ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Z⟫ =
      -⟪Y, P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆⟫ :=
  ((isNaturallyReductiveDecomposition_iff h).mp hnr).2 X hX Y hY Z hZ

/-- Additive skew-adjointness form for the projected bracket on $P$. -/
theorem inner_proj_bracket_add (hnr : IsNaturallyReductiveDecomposition h) {X Y Z : L}
    (hX : X ∈ P) (hY : Y ∈ P) (hZ : Z ∈ P) :
    ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Z⟫ +
      ⟪Y, P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆⟫ = 0 := by
  rw [hnr.inner_proj_bracket_eq_neg hX hY hZ, neg_add_cancel]

/-- Unprojected skew-symmetry on $P$: $\langle [X, Y], Z \rangle = -\langle Y, [X, Z] \rangle$
for all $X, Y, Z \in P$. -/
theorem inner_bracket_eq_neg (hnr : IsNaturallyReductiveDecomposition h) {X Y Z : L}
    (hX : X ∈ P) (hY : Y ∈ P) (hZ : Z ∈ P) :
    ⟪⁅X, Y⁆, Z⟫ = -⟪Y, ⁅X, Z⁆⟫ := by
  have hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0 := fun _ hx _ hy ↦ hnr.orthogonal hx hy
  have h1 := inner_projection_right_eq_inner h hperp hZ ⁅X, Y⁆
  have h2 := inner_right_projection_right_eq h hperp hY ⁅X, Z⁆
  rw [← h1, ← h2]
  exact hnr.inner_proj_bracket_eq_neg hX hY hZ

/-- Vanishing of $\langle [X, Y]_P, Y \rangle = 0$ on $P$. -/
theorem inner_proj_bracket_self (hnr : IsNaturallyReductiveDecomposition h) {X Y : L}
    (hX : X ∈ P) (hY : Y ∈ P) :
    ⟪P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆, Y⟫ = 0 := by
  linarith [hnr.inner_proj_bracket_eq_neg hX hY hY,
    real_inner_comm (P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆) Y]

/-- Vanishing of $\langle [X, Y], X \rangle = 0$ for all $X, Y \in P$. -/
theorem inner_bracket_self (hnr : IsNaturallyReductiveDecomposition h) {X Y : L}
    (hX : X ∈ P) (hY : Y ∈ P) : ⟪⁅X, Y⁆, X⟫ = 0 := by
  rw [hnr.inner_bracket_eq_neg hX hY hX, lie_self, inner_zero_right, neg_zero]

end IsNaturallyReductiveDecomposition

/-- When $K \perp P$, natural reductivity reduces to the unprojected skew-symmetry
$\langle [X, Y], Z \rangle = -\langle Y, [X, Z] \rangle$ on $P$. -/
theorem isNaturallyReductiveDecomposition_iff_inner_bracket
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsReductiveDecomposition K P)
    (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) :
    IsNaturallyReductiveDecomposition h ↔
      ∀ X ∈ P, ∀ Y ∈ P, ∀ Z ∈ P, ⟪⁅X, Y⁆, Z⟫ = -⟪Y, ⁅X, Z⁆⟫ := by
  refine ⟨fun hnr _ hX _ hY _ hZ ↦ hnr.inner_bracket_eq_neg hX hY hZ, fun hbr ↦ ?_⟩
  rw [isNaturallyReductiveDecomposition_iff]
  refine ⟨hperp, fun X hX Y hY Z hZ ↦ ?_⟩
  rw [inner_projection_right_eq_inner h hperp hZ, inner_right_projection_right_eq h hperp hY]
  exact hbr X hX Y hY Z hZ

/-- Polarization criterion on $P$: when $K \perp P$, $(K, P)$ is naturally reductive if and only if
$\langle [X, Y], X \rangle = 0$ for all $X, Y \in P$. -/
theorem isNaturallyReductiveDecomposition_iff_inner_bracket_self
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsReductiveDecomposition K P)
    (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) :
    IsNaturallyReductiveDecomposition h ↔
      ∀ X ∈ P, ∀ Y ∈ P, ⟪⁅X, Y⁆, X⟫ = 0 := by
  rw [isNaturallyReductiveDecomposition_iff_inner_bracket h hperp]
  refine ⟨fun hbr X hX Y hY ↦ ?_, fun hself ↦ ?_⟩
  · have h1 := hbr X hX Y hY X hX
    rw [lie_self, inner_zero_right, neg_zero] at h1
    exact h1
  · have hcyc : ∀ A ∈ P, ∀ B ∈ P, ∀ C ∈ P, ⟪⁅A, B⁆, C⟫ = ⟪⁅B, C⁆, A⟫ := by
      intro A hA B hB C hC
      have hAC := hself (A + C) (P.add_mem hA hC) B hB
      have hA0 := hself A hA B hB
      have hC0 := hself C hC B hB
      rw [add_lie, inner_add_left, inner_add_right, inner_add_right, hA0, hC0, zero_add, add_zero,
        ← lie_skew C B, inner_neg_left] at hAC
      linarith
    intro X hX Y hY Z hZ
    rw [hcyc X hX Y hY Z hZ, hcyc Y hY Z hZ X hX, ← lie_skew Z X, inner_neg_left,
      real_inner_comm ⁅X, Z⁆ Y]

/-- The projected adjoint endomorphism $Y \mapsto [X, Y]_P$ on $P$ associated to $X \in P$. -/
def projAd {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsReductiveDecomposition K P)
    (X : P) : P →ₗ[ℝ] P where
  toFun Y := ⟨P.projection K.toSubmodule h.isCompl.symm ⁅(X : L), (Y : L)⁆,
    Submodule.projection_apply_mem h.isCompl.symm _⟩
  map_add' Y₁ Y₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, lie_add, map_add]
  map_smul' c Y := Subtype.ext <| by
    simp only [SetLike.val_smul, lie_smul, map_smul, RingHom.id_apply]

/-- Definitional unfolding of `LieAlgebra.projAd`. -/
theorem projAd_def {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : P) :
    projAd h X Y = ⟨P.projection K.toSubmodule h.isCompl.symm ⁅(X : L), (Y : L)⁆,
      Submodule.projection_apply_mem h.isCompl.symm _⟩ := by
  rfl

/-- Evaluation of `LieAlgebra.projAd`. -/
@[simp, grind =]
theorem projAd_apply {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : P) :
    projAd h X Y = P.projectionOnto K.toSubmodule h.isCompl.symm ⁅(X : L), (Y : L)⁆ := by
  rfl

/-- Ambient coercion of `LieAlgebra.projAd h X Y` into `L`. -/
theorem coe_projAd_apply {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y : P) :
    (projAd h X Y : L) = P.projection K.toSubmodule h.isCompl.symm ⁅(X : L), (Y : L)⁆ := by
  rfl

/-- Inner product formula for `projAd h X` on the submodule `P`. -/
theorem inner_projAd_left {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (X Y Z : P) :
    ⟪projAd h X Y, Z⟫ =
      ⟪P.projection K.toSubmodule h.isCompl.symm ⁅(X : L), (Y : L)⁆, (Z : L)⟫ := by
  rfl

/-- Natural reductivity means $K \perp P$ and skew-adjointness of `projAd h X` for all $X \in P$.
-/
theorem isNaturallyReductiveDecomposition_iff_skew_projAd {K : LieSubalgebra ℝ L}
    {P : Submodule ℝ L} (h : IsReductiveDecomposition K P) :
    IsNaturallyReductiveDecomposition h ↔
      (∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧
        ∀ X Y Z : P, ⟪projAd h X Y, Z⟫ = -⟪Y, projAd h X Z⟫ := by
  rw [isNaturallyReductiveDecomposition_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsk X Y Z ↦ hsk X.1 X.2 Y.1 Y.2 Z.1 Z.2, ?_⟩
  intro hsk X hX Y hY Z hZ
  exact hsk ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩

/-- In finite dimension, $(K, P)$ is naturally reductive if and only if $K \perp P$ and the
continuous linear operator `projAd h X` on $P$ satisfies
$(\mathrm{projAd}_X)^* = -\mathrm{projAd}_X$ for every $X \in P$. -/
theorem isNaturallyReductiveDecomposition_iff_adjoint_projAd [FiniteDimensional ℝ L]
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsReductiveDecomposition K P) :
    IsNaturallyReductiveDecomposition h ↔
      (∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧
        ∀ X : P, (LinearMap.toContinuousLinearMap (projAd h X)).adjoint =
          -(LinearMap.toContinuousLinearMap (projAd h X)) := by
  rw [isNaturallyReductiveDecomposition_iff_skew_projAd]
  refine and_congr_right fun _ ↦ forall_congr' fun X ↦ ?_
  refine ⟨fun hsk ↦ ?_, fun had Y Z ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun Y ↦ ext_inner_right ℝ fun Z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
      LinearMap.coe_toContinuousLinearMap']
    linarith [hsk Y Z]
  · have h1 := congrArg (fun T : P →L[ℝ] P ↦ ⟪T Y, Z⟫) had
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left,
      LinearMap.coe_toContinuousLinearMap'] at h1
    linarith

end NaturallyReductive

/-! ### 4. Main Equivalence and Special Cases -/

section MainTheorems

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- **Main equivalence (Koszul projection criterion).** Given an orthogonal reductive
decomposition $(K, P)$ ($K \perp P$), the projected Koszul form `koszulProj h` vanishes identically
on $P \times P$ if and only if $(K, P)$ is naturally reductive. -/
theorem koszulProj_eq_zero_iff [FiniteDimensional ℝ L]
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) :
    (∀ X ∈ P, ∀ Y ∈ P, koszulProj h X Y = 0) ↔ IsNaturallyReductiveDecomposition h := by
  refine ⟨fun hzero ↦ ?_, fun hnr X hX Y hY ↦ ?_⟩
  · rw [isNaturallyReductiveDecomposition_iff_inner_bracket_self h hperp]
    intro X hX Y hY
    have hYX := congrArg (fun W ↦ 2 * ⟪W, Y⟫) (hzero X hX X hX)
    rw [inner_zero_left, mul_zero, two_mul_inner_koszulProj h hperp hY X X] at hYX
    linarith [real_inner_comm X ⁅X, Y⁆]
  · refine eq_zero_of_mem_right_of_forall_inner_eq_zero h hperp (koszulProj_mem_right h X Y)
      fun Z hZ ↦ ?_
    have h2 : 2 * ⟪koszulProj h X Y, Z⟫ = 0 := by
      have hskew := hnr.inner_bracket_eq_neg hZ hY hX
      rw [two_mul_inner_koszulProj h hperp hZ X Y, ← lie_skew Y Z, ← lie_skew X Z,
        inner_neg_right, inner_neg_right]
      linarith [real_inner_comm X ⁅Z, Y⁆, hskew]
    linarith

/-- **Diagonal Koszul projection criterion (by polarization).** Given $K \perp P$, $(K, P)$ is
naturally reductive if and only if the $P$-projection of the Euler--Arnold drift vanishes
identically on $P$. -/
theorem koszulProj_self_eq_zero_iff [FiniteDimensional ℝ L]
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L}
    (h : IsReductiveDecomposition K P) (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) :
    (∀ X ∈ P, koszulProj h X X = 0) ↔ IsNaturallyReductiveDecomposition h := by
  rw [← koszulProj_eq_zero_iff h hperp]
  refine ⟨fun hdiag X hX Y hY ↦ ?_, fun hzero X hX ↦ hzero X hX X hX⟩
  have hpol := two_smul_koszulProj_eq_polarize h X Y
  rw [hdiag (X + Y) (P.add_mem hX hY), hdiag X hX, hdiag Y hY, sub_zero, sub_zero] at hpol
  exact smul_eq_zero.mp hpol |>.resolve_left (by norm_num)

/-- Unconditional equivalence characterizing natural reductivity by $K \perp P$ together with
vanishing of `koszulProj h` on $P \times P$. -/
theorem isNaturallyReductiveDecomposition_iff_orthogonal_and_koszulProj [FiniteDimensional ℝ L]
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsReductiveDecomposition K P) :
    IsNaturallyReductiveDecomposition h ↔
      (∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) ∧ ∀ X ∈ P, ∀ Y ∈ P, koszulProj h X Y = 0 :=
  ⟨fun hnr ↦
      ⟨fun _ hx _ hy ↦ hnr.orthogonal hx hy,
        (koszulProj_eq_zero_iff h (fun _ hx _ hy ↦ hnr.orthogonal hx hy)).mpr hnr⟩,
    fun ⟨hperp, hzero⟩ ↦ (koszulProj_eq_zero_iff h hperp).mp hzero⟩

/-- Every symmetric decomposition `(K, P)` with $K \perp P$ is naturally reductive, because
$[P, P] \subseteq K$ forces every $P$-projected bracket $[X, Y]_P$ ($X, Y \in P$) to vanish. -/
theorem isNaturallyReductiveDecomposition_of_isSymmetricDecomposition
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsSymmetricDecomposition K P)
    (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) :
    IsNaturallyReductiveDecomposition h.isReductiveDecomposition := by
  rw [isNaturallyReductiveDecomposition_iff]
  refine ⟨hperp, fun X hX Y hY Z hZ ↦ ?_⟩
  have hXY : P.projection K.toSubmodule h.isCompl.symm ⁅X, Y⁆ = 0 :=
    (Submodule.projection_apply_eq_zero_iff h.isCompl.symm).mpr (h.lie_mem_left hX hY)
  have hXZ : P.projection K.toSubmodule h.isCompl.symm ⁅X, Z⁆ = 0 :=
    (Submodule.projection_apply_eq_zero_iff h.isCompl.symm).mpr (h.lie_mem_left hX hZ)
  rw [hXY, hXZ, inner_zero_left, inner_zero_right, neg_zero]

/-- For a symmetric decomposition `(K, P)` with $K \perp P$, `koszulProj` vanishes on
$P \times P$. -/
theorem koszulProj_eq_zero_of_isSymmetricDecomposition [FiniteDimensional ℝ L]
    {K : LieSubalgebra ℝ L} {P : Submodule ℝ L} (h : IsSymmetricDecomposition K P)
    (hperp : ∀ x ∈ K, ∀ y ∈ P, ⟪x, y⟫ = 0) {X Y : L} (hX : X ∈ P) (hY : Y ∈ P) :
    koszulProj h.isReductiveDecomposition X Y = 0 :=
  (koszulProj_eq_zero_iff h.isReductiveDecomposition hperp).mpr
    (isNaturallyReductiveDecomposition_of_isSymmetricDecomposition h hperp) X hX Y hY

/-- Every involutive isometric Lie algebra automorphism $\sigma$ of $L$ induces a naturally
reductive decomposition `(σ.toLieHom.fixedSubalgebra, σ.antiFixedSubmodule)`. -/
theorem isNaturallyReductiveDecomposition_of_isInvolutive
    {σ : L ≃ₗ⁅ℝ⁆ L} (hσ : σ.IsInvolutive) (hiso : ∀ x y : L, ⟪σ x, σ y⟫ = ⟪x, y⟫) :
    IsNaturallyReductiveDecomposition
      (hσ.isSymmetricDecomposition (IsUnit.mk0 (2 : ℝ) two_ne_zero)).isReductiveDecomposition := by
  refine isNaturallyReductiveDecomposition_of_isSymmetricDecomposition
    (hσ.isSymmetricDecomposition (IsUnit.mk0 (2 : ℝ) two_ne_zero)) fun x hx y hy ↦ ?_
  have hfix : σ x = x := LieHom.mem_fixedSubalgebra.mp hx
  have hanti : σ y = -y := LieEquiv.mem_antiFixedSubmodule_iff.mp hy
  have heq : ⟪x, y⟫ = -⟪x, y⟫ := by
    calc
      ⟪x, y⟫ = ⟪σ x, σ y⟫ := (hiso x y).symm
      _ = ⟪x, -y⟫ := by rw [hfix, hanti]
      _ = -⟪x, y⟫ := inner_neg_right x y
  linarith

private lemma projection_bot_top (W : L) :
    (⊤ : Submodule ℝ L).projection (⊥ : LieSubalgebra ℝ L).toSubmodule
      (isReductiveDecomposition_bot_top (R := ℝ) (L := L)).isCompl.symm W = W :=
  Submodule.projection_apply_of_mem_left _ Submodule.mem_top

private lemma orthogonal_bot_top :
    ∀ x ∈ (⊥ : LieSubalgebra ℝ L), ∀ y ∈ (⊤ : Submodule ℝ L), ⟪x, y⟫ = 0 := fun x hx _ _ ↦ by
  rw [(LieSubalgebra.mem_bot _).mp hx, inner_zero_left]

/-- For an $\mathrm{ad}$-invariant inner product on $L$, the trivial decomposition $(\bot, \top)$
is naturally reductive. -/
theorem isNaturallyReductiveDecomposition_bot_top_of_lieInvariant
    (hinv : LinearMap.BilinForm.lieInvariant L (innerₗ L)) :
    IsNaturallyReductiveDecomposition (isReductiveDecomposition_bot_top (R := ℝ) (L := L)) := by
  rw [isNaturallyReductiveDecomposition_iff]
  refine ⟨orthogonal_bot_top, fun X _ Y _ Z _ ↦ ?_⟩
  rw [projection_bot_top, projection_bot_top]
  simpa only [innerₗ_apply_apply] using hinv X Y Z

/-- The trivial decomposition $(\bot, \top)$ is naturally reductive if and only if the inner
product on $L$ is $\mathrm{ad}$-invariant. -/
theorem isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant :
    IsNaturallyReductiveDecomposition (isReductiveDecomposition_bot_top (R := ℝ) (L := L)) ↔
      LinearMap.BilinForm.lieInvariant L (innerₗ L) := by
  refine ⟨fun hnr X Y Z ↦ ?_, isNaturallyReductiveDecomposition_bot_top_of_lieInvariant⟩
  simpa only [innerₗ_apply_apply] using
    hnr.inner_bracket_eq_neg Submodule.mem_top Submodule.mem_top Submodule.mem_top

/-- For an $\mathrm{ad}$-invariant inner product on finite-dimensional $L$, the Koszul form
vanishes identically. -/
theorem koszulForm_eq_zero_of_lieInvariant [FiniteDimensional ℝ L]
    (hinv : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X Y : L) : koszulForm X Y = 0 := by
  have h1 := (koszulProj_eq_zero_iff (isReductiveDecomposition_bot_top (R := ℝ) (L := L))
    orthogonal_bot_top).mpr (isNaturallyReductiveDecomposition_bot_top_of_lieInvariant hinv)
    X Submodule.mem_top Y Submodule.mem_top
  rwa [koszulProj_def, projection_bot_top] at h1

/-- Equivalence between vanishing of `koszulForm` and $\mathrm{ad}$-invariance of the inner
product. -/
theorem koszulForm_eq_zero_iff_lieInvariant [FiniteDimensional ℝ L] :
    (∀ X Y : L, koszulForm X Y = 0) ↔ LinearMap.BilinForm.lieInvariant L (innerₗ L) := by
  refine ⟨fun hzero ↦ ?_, koszulForm_eq_zero_of_lieInvariant⟩
  rw [← isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant,
    ← koszulProj_eq_zero_iff (isReductiveDecomposition_bot_top (R := ℝ) (L := L))
      orthogonal_bot_top]
  intro X _ Y _
  rw [koszulProj_def, projection_bot_top, hzero X Y]

/-- Equivalence between vanishing of the Euler--Arnold drift and $\mathrm{ad}$-invariance of the
inner product (via polarization). -/
theorem eulerArnoldDrift_eq_zero_iff_lieInvariant [FiniteDimensional ℝ L] :
    (∀ X : L, eulerArnoldDrift X = 0) ↔ LinearMap.BilinForm.lieInvariant L (innerₗ L) := by
  rw [← isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant,
    ← koszulProj_self_eq_zero_iff (isReductiveDecomposition_bot_top (R := ℝ) (L := L))
      orthogonal_bot_top]
  refine ⟨fun h X _ ↦ ?_, fun h X ↦ ?_⟩
  · rw [koszulProj_self_eq_projection_eulerArnoldDrift, h X, map_zero]
  · have hX := h X Submodule.mem_top
    rwa [koszulProj_self_eq_projection_eulerArnoldDrift, projection_bot_top] at hX

/-- Whenever `koszulForm X Y = 0`, the Levi-Civita connection reduces to $\frac{1}{2}[X, Y]$. -/
theorem metricLeviCivita_eq_half_lie_of_koszulForm_eq_zero [FiniteDimensional ℝ L]
    {X Y : L} (h : koszulForm X Y = 0) :
    metricLeviCivita X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ := by
  rw [metricLeviCivita_eq_half_lie_add_koszulForm, h, add_zero]

/-- Whenever `koszulForm X X = 0`, the Euler--Arnold drift vanishes at $X$. -/
theorem eulerArnoldDrift_eq_zero_of_koszulForm_eq_zero [FiniteDimensional ℝ L]
    {X : L} (h : koszulForm X X = 0) : eulerArnoldDrift X = 0 := by
  rw [← koszulForm_self_eq_eulerArnoldDrift, h]

/-- If $(\bot, \top)$ is naturally reductive (equivalently, the inner product is
$\mathrm{ad}$-invariant), then $\nabla_X Y = \frac{1}{2}[X, Y]$. -/
theorem metricLeviCivita_eq_half_lie_of_isNaturallyReductive_bot_top [FiniteDimensional ℝ L]
    (h : IsNaturallyReductiveDecomposition (isReductiveDecomposition_bot_top (R := ℝ) (L := L)))
    (X Y : L) : metricLeviCivita X Y = (1 / 2 : ℝ) • ⁅X, Y⁆ :=
  metricLeviCivita_eq_half_lie_of_koszulForm_eq_zero
    (koszulForm_eq_zero_of_lieInvariant
      (isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant.mp h) X Y)

/-- If $(\bot, \top)$ is naturally reductive, then the Euler--Arnold drift vanishes everywhere. -/
theorem eulerArnoldDrift_eq_zero_of_isNaturallyReductive_bot_top [FiniteDimensional ℝ L]
    (h : IsNaturallyReductiveDecomposition (isReductiveDecomposition_bot_top (R := ℝ) (L := L)))
    (X : L) : eulerArnoldDrift X = 0 :=
  eulerArnoldDrift_eq_zero_of_koszulForm_eq_zero
    (koszulForm_eq_zero_of_lieInvariant
      (isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant.mp h) X X)

end MainTheorems

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses on `LieAlgebra.Milnor3` -/

namespace Milnor3

private lemma inner_eq_dotProduct {l₁ l₂ l₃ : ℝ} (u v : Milnor3 l₁ l₂ l₃) :
    ⟪u, v⟫ =
      u.toEuclidean 0 * v.toEuclidean 0 +
        u.toEuclidean 1 * v.toEuclidean 1 +
        u.toEuclidean 2 * v.toEuclidean 2 := by
  change ⟪u.toEuclidean, v.toEuclidean⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private lemma toEuclidean_add_apply {l₁ l₂ l₃ : ℝ} (u v : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (u + v).toEuclidean i = u.toEuclidean i + v.toEuclidean i := by
  rfl

private lemma toEuclidean_neg_apply {l₁ l₂ l₃ : ℝ} (u : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (-u).toEuclidean i = -u.toEuclidean i := by
  rfl

private lemma toEuclidean_zero_apply {l₁ l₂ l₃ : ℝ} (i : Fin 3) :
    (0 : Milnor3 l₁ l₂ l₃).toEuclidean i = 0 := by
  rfl

private lemma toEuclidean_ofEuclidean_apply {l₁ l₂ l₃ : ℝ}
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (ofEuclidean (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) v).toEuclidean i = v i := by
  rfl

/-- Every isotropic metric Lie algebra `Milnor3 c c c` (in particular $\mathfrak{su}(2)$ at
$c = 2$) has an $\mathrm{ad}$-invariant inner product. -/
theorem lieInvariant_inner_of_eq (c : ℝ) :
    LinearMap.BilinForm.lieInvariant (Milnor3 c c c) (innerₗ (Milnor3 c c c)) := by
  intro u v w
  simp only [innerₗ_apply_apply, inner_eq_dotProduct, toEuclidean_lie_zero, toEuclidean_lie_one,
    toEuclidean_lie_two]
  ring

/-- On `Milnor3 c c c`, the trivial decomposition $(\bot, \top)$ is naturally reductive. -/
theorem isNaturallyReductiveDecomposition_bot_top_of_eq (c : ℝ) :
    IsNaturallyReductiveDecomposition
      (isReductiveDecomposition_bot_top (R := ℝ) (L := Milnor3 c c c)) :=
  isNaturallyReductiveDecomposition_bot_top_of_lieInvariant (lieInvariant_inner_of_eq c)

/-- When $l_3 \ne 0$, $(\bot, \top)$ is not a symmetric decomposition of `Milnor3 l₁ l₂ l₃`. -/
theorem not_isSymmetricDecomposition_bot_top_of_ne_zero {l₁ l₂ l₃ : ℝ} (hl₃ : l₃ ≠ 0) :
    ¬ IsSymmetricDecomposition (⊥ : LieSubalgebra ℝ (Milnor3 l₁ l₂ l₃)) ⊤ := by
  intro hs
  have hmem := hs.lie_mem_left (y₁ := orthonormalBasis l₁ l₂ l₃ 0)
    (y₂ := orthonormalBasis l₁ l₂ l₃ 1) Submodule.mem_top Submodule.mem_top
  rw [(isMilnorBasis l₁ l₂ l₃).lie_zero_one, LieSubalgebra.mem_bot] at hmem
  have h2 := congrArg (fun x : Milnor3 l₁ l₂ l₃ ↦ x.toEuclidean 2) hmem
  simp only [toEuclidean_smul, toEuclidean_orthonormalBasis, ↓reduceIte, mul_one] at h2
  exact hl₃ h2

/-- Separation witness on bi-invariant $\mathfrak{su}(2) \cong \mathrm{Milnor3}(2, 2, 2)$:
$(\bot, \top)$ is naturally reductive (with vanishing Koszul form and Euler--Arnold drift), yet
is not a symmetric decomposition. -/
theorem exists_isNaturallyReductive_and_not_isSymmetric :
    ∃ (K : LieSubalgebra ℝ (Milnor3 2 2 2)) (P : Submodule ℝ (Milnor3 2 2 2))
      (h : IsReductiveDecomposition K P),
      IsNaturallyReductiveDecomposition h ∧ ¬ IsSymmetricDecomposition K P ∧
        (∀ X Y : Milnor3 2 2 2, koszulForm X Y = 0) ∧
        (∀ X : Milnor3 2 2 2, eulerArnoldDrift X = 0) :=
  ⟨⊥, ⊤, isReductiveDecomposition_bot_top, isNaturallyReductiveDecomposition_bot_top_of_eq 2,
    not_isSymmetricDecomposition_bot_top_of_ne_zero (by norm_num),
    koszulForm_eq_zero_of_lieInvariant (lieInvariant_inner_of_eq 2),
    fun X ↦ eulerArnoldDrift_eq_zero_of_isNaturallyReductive_bot_top
      (isNaturallyReductiveDecomposition_bot_top_of_eq 2) X⟩

/-- The axial reflection $(x_0, x_1, x_2) \mapsto (-x_0, -x_1, x_2)$ on `Milnor3 l₁ l₂ l₃`,
yielding the symmetric Cartan splitting $\mathfrak{so}(2) \oplus \mathfrak{p}$ for the Berger
metrics. -/
def bergerInvolution (l₁ l₂ l₃ : ℝ) : Milnor3 l₁ l₂ l₃ ≃ₗ⁅ℝ⁆ Milnor3 l₁ l₂ l₃ :=
  let flip (u : Milnor3 l₁ l₂ l₃) : Milnor3 l₁ l₂ l₃ :=
    ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 0, -u.toEuclidean 1, u.toEuclidean 2])
  have hflip0 (u : Milnor3 l₁ l₂ l₃) : (flip u).toEuclidean 0 = -u.toEuclidean 0 :=
    toEuclidean_ofEuclidean_apply _ 0
  have hflip1 (u : Milnor3 l₁ l₂ l₃) : (flip u).toEuclidean 1 = -u.toEuclidean 1 :=
    toEuclidean_ofEuclidean_apply _ 1
  have hflip2 (u : Milnor3 l₁ l₂ l₃) : (flip u).toEuclidean 2 = u.toEuclidean 2 :=
    toEuclidean_ofEuclidean_apply _ 2
  have fin3 {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (i : Fin 3) : Q i := by
    fin_cases i <;> assumption
  { toFun := flip
    invFun := flip
    map_add' u v := by
      refine ext (fin3 ?_ ?_ ?_)
      · rw [hflip0, toEuclidean_add_apply, toEuclidean_add_apply, hflip0, hflip0]; ring
      · rw [hflip1, toEuclidean_add_apply, toEuclidean_add_apply, hflip1, hflip1]; ring
      · rw [hflip2, toEuclidean_add_apply, toEuclidean_add_apply, hflip2, hflip2]
    map_smul' c u := by
      refine ext (fin3 ?_ ?_ ?_)
      · rw [hflip0, RingHom.id_apply, toEuclidean_smul, toEuclidean_smul, hflip0]; ring
      · rw [hflip1, RingHom.id_apply, toEuclidean_smul, toEuclidean_smul, hflip1]; ring
      · rw [hflip2, RingHom.id_apply, toEuclidean_smul, toEuclidean_smul, hflip2]
    left_inv u := by
      refine ext (fin3 ?_ ?_ ?_)
      · rw [hflip0, hflip0, neg_neg]
      · rw [hflip1, hflip1, neg_neg]
      · rw [hflip2, hflip2]
    right_inv u := by
      refine ext (fin3 ?_ ?_ ?_)
      · rw [hflip0, hflip0, neg_neg]
      · rw [hflip1, hflip1, neg_neg]
      · rw [hflip2, hflip2]
    map_lie' {u v} := by
      refine ext (fin3 ?_ ?_ ?_)
      · rw [hflip0, toEuclidean_lie_zero, toEuclidean_lie_zero, hflip1, hflip2, hflip2, hflip1]
        ring
      · rw [hflip1, toEuclidean_lie_one, toEuclidean_lie_one, hflip2, hflip0, hflip0, hflip2]
        ring
      · rw [hflip2, toEuclidean_lie_two, toEuclidean_lie_two, hflip0, hflip1, hflip1, hflip0]
        ring }

/-- Definitional unfolding of `Milnor3.bergerInvolution`. -/
theorem bergerInvolution_def (l₁ l₂ l₃ : ℝ) (u : Milnor3 l₁ l₂ l₃) :
    bergerInvolution l₁ l₂ l₃ u =
      ofEuclidean (WithLp.toLp 2 ![-u.toEuclidean 0, -u.toEuclidean 1, u.toEuclidean 2]) := by
  rfl

/-- Coordinate evaluation of `Milnor3.bergerInvolution`. -/
@[simp, grind =]
theorem bergerInvolution_apply (l₁ l₂ l₃ : ℝ) (u : Milnor3 l₁ l₂ l₃) (i : Fin 3) :
    (bergerInvolution l₁ l₂ l₃ u).toEuclidean i =
      ![-u.toEuclidean 0, -u.toEuclidean 1, u.toEuclidean 2] i := by
  rw [bergerInvolution_def, toEuclidean_ofEuclidean_apply]

/-- `bergerInvolution` is an involutive Lie algebra automorphism. -/
theorem isInvolutive_bergerInvolution (l₁ l₂ l₃ : ℝ) :
    (bergerInvolution l₁ l₂ l₃).IsInvolutive := fun u ↦ by
  refine ext fun i ↦ ?_
  fin_cases i <;> simp

/-- `bergerInvolution` preserves the inner product on `Milnor3 l₁ l₂ l₃`. -/
theorem inner_bergerInvolution (l₁ l₂ l₃ : ℝ) (u v : Milnor3 l₁ l₂ l₃) :
    ⟪bergerInvolution l₁ l₂ l₃ u, bergerInvolution l₁ l₂ l₃ v⟫ = ⟪u, v⟫ := by
  simp only [inner_eq_dotProduct, bergerInvolution_apply]
  dsimp
  ring

/-- The fixed subalgebra and anti-fixed submodule of `bergerInvolution l₁ l₂ l₃` form a
naturally reductive decomposition of `Milnor3 l₁ l₂ l₃`. -/
theorem isNaturallyReductiveDecomposition_bergerInvolution (l₁ l₂ l₃ : ℝ) :
    IsNaturallyReductiveDecomposition
      ((isInvolutive_bergerInvolution l₁ l₂ l₃).isSymmetricDecomposition
        (IsUnit.mk0 (2 : ℝ) two_ne_zero)).isReductiveDecomposition :=
  isNaturallyReductiveDecomposition_of_isInvolutive
    (isInvolutive_bergerInvolution l₁ l₂ l₃) (inner_bergerInvolution l₁ l₂ l₃)

/-- Concrete non-bi-invariant naturally reductive witness on the Berger sphere `Milnor3 1 1 2`:
`bergerInvolution` produces a nontrivial proper naturally reductive decomposition `(K, P)` with
vanishing `koszulProj` on `P × P`, even though the metric is not `ad`-invariant and has nonzero
`koszulForm` and `eulerArnoldDrift`. -/
theorem exists_nonBiInvariant_isNaturallyReductive_and_not_bot_top :
    ∃ (K : LieSubalgebra ℝ (Milnor3 1 1 2)) (P : Submodule ℝ (Milnor3 1 1 2))
      (h : IsReductiveDecomposition K P),
      K ≠ ⊥ ∧ P ≠ ⊤ ∧ IsNaturallyReductiveDecomposition h ∧
        (∀ X ∈ P, ∀ Y ∈ P, koszulProj h X Y = 0) ∧
        ¬ LinearMap.BilinForm.lieInvariant (Milnor3 1 1 2) (innerₗ (Milnor3 1 1 2)) ∧
        (∃ X Y : Milnor3 1 1 2, koszulForm X Y ≠ 0) ∧
        (∃ X : Milnor3 1 1 2, eulerArnoldDrift X ≠ 0) := by
  let σ := bergerInvolution 1 1 2
  let h := ((isInvolutive_bergerInvolution 1 1 2).isSymmetricDecomposition
    (IsUnit.mk0 (2 : ℝ) two_ne_zero)).isReductiveDecomposition
  have hnr := isNaturallyReductiveDecomposition_bergerInvolution 1 1 2
  let e := orthonormalBasis 1 1 2
  have he2K : e 2 ∈ σ.toLieHom.fixedSubalgebra := by
    rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
    refine ext fun i ↦ ?_
    fin_cases i <;> simp [σ, e]
  have he2P : e 2 ∉ σ.antiFixedSubmodule := by
    intro hmem
    have h2 := congrArg (fun x : Milnor3 1 1 2 ↦ x.toEuclidean 2)
      (LieEquiv.mem_antiFixedSubmodule_iff.mp hmem)
    rw [bergerInvolution_apply, toEuclidean_neg_apply] at h2
    simp only [e, toEuclidean_orthonormalBasis, ↓reduceIte] at h2
    norm_num at h2
  have he2_ne : e 2 ≠ 0 := by
    intro hz
    have h2 := congrArg (fun x : Milnor3 1 1 2 ↦ x.toEuclidean 2) hz
    rw [toEuclidean_zero_apply, toEuclidean_orthonormalBasis] at h2
    norm_num at h2
  have hnot_inv :
      ¬ LinearMap.BilinForm.lieInvariant (Milnor3 1 1 2) (innerₗ (Milnor3 1 1 2)) := by
    intro hinv
    have hc := hinv (e 0) (e 2) (e 1)
    simp only [innerₗ_apply_apply] at hc
    rw [(isMilnorBasis 1 1 2).lie_zero_two, (isMilnorBasis 1 1 2).lie_zero_one,
      real_inner_smul_left, real_inner_smul_right, e.inner_eq_one 1, e.inner_eq_one 2] at hc
    norm_num at hc
  refine ⟨σ.toLieHom.fixedSubalgebra, σ.antiFixedSubmodule, h, ?_, ?_, hnr,
    (koszulProj_eq_zero_iff h (fun _ hx _ hy ↦ hnr.orthogonal hx hy)).mpr hnr, hnot_inv, ?_, ?_⟩
  · intro hbot
    rw [hbot, LieSubalgebra.mem_bot] at he2K
    exact he2_ne he2K
  · intro htop
    rw [htop] at he2P
    exact he2P Submodule.mem_top
  · refine ⟨e 0, e 2, fun hz ↦ ?_⟩
    have h1 := congrArg (fun x : Milnor3 1 1 2 ↦ 2 * ⟪x, e 1⟫) hz
    rw [inner_zero_left, mul_zero, inner_koszulForm, (isMilnorBasis 1 1 2).lie_two_one,
      (isMilnorBasis 1 1 2).lie_zero_one, real_inner_smul_right, real_inner_smul_right,
      e.inner_eq_one 0, e.inner_eq_one 2] at h1
    norm_num at h1
  · refine ⟨e 0 + e 2, fun hz ↦ ?_⟩
    have h1 := congrArg (fun x : Milnor3 1 1 2 ↦ ⟪x, e 1⟫) hz
    rw [inner_zero_left, (isMilnorBasis 1 1 2).inner_eulerArnoldDrift_one,
      inner_add_left, inner_add_left, e.inner_eq_one 0,
      e.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
      e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), e.inner_eq_one 2] at h1
    norm_num at h1

/-- Negative witness on `Milnor3 1 1 2`: although $(\bot, \top)$ is an orthogonal reductive
decomposition, it is not naturally reductive. -/
theorem not_isNaturallyReductiveDecomposition_bot_top_berger :
    ¬ IsNaturallyReductiveDecomposition
      (isReductiveDecomposition_bot_top (R := ℝ) (L := Milnor3 1 1 2)) := by
  rw [isNaturallyReductiveDecomposition_bot_top_iff_lieInvariant]
  intro hinv
  have hc := hinv (orthonormalBasis 1 1 2 0) (orthonormalBasis 1 1 2 2) (orthonormalBasis 1 1 2 1)
  simp only [innerₗ_apply_apply] at hc
  rw [(isMilnorBasis 1 1 2).lie_zero_two, (isMilnorBasis 1 1 2).lie_zero_one,
    real_inner_smul_left, real_inner_smul_right, (orthonormalBasis 1 1 2).inner_eq_one 1,
    (orthonormalBasis 1 1 2).inner_eq_one 2] at hc
  norm_num at hc

end Milnor3

end LieAlgebra
