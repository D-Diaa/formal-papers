module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Unitary Representations, Sesquilinear Matrix Coefficients, and Spherical Bi-Invariance

This module develops concrete unitary group representations `UnitaryRep G V` on complex inner
product spaces, their sesquilinear matrix coefficients `matrixCoeff π v₁ v₂ g = ⟪v₂, π g v₁⟫_ℂ`,
unitary inversion symmetry, Cauchy–Schwarz pointwise bounds, two-sided `G`-translation
equivariance, spherical bi-`K`-invariance, Harish-Chandra / Parseval orthonormal expansions,
orbit-continuity measurability criteria, and concrete realizations on `Circle = U(1)` and
`Matrix.unitaryGroup n ℂ = U(n)` along the Gan–Gross–Prasad subgroup inclusion `U(1) ↪ U(2)`.

Following Ichino–Ikeda (*Geom. Funct. Anal.* 19, 2010, §1) and N. Harris (*Int. Math. Res. Not.*
2014, §2), `matrixCoeff π v₁ v₂ g` is normalized to be `ℂ`-linear in `v₁` and conjugate-linear in
`v₂`.

## Main declarations

* `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.UnitaryRep`: concrete unitary group
  representations `π : G → V →ₗᵢ[ℂ] V` on complex inner product spaces, together with
  `UnitaryRep.toLinearIsometryEquiv`, `UnitaryRep.trivial`, `UnitaryRep.compHom`,
  `UnitaryRep.restrictSubgroup`, and `UnitaryRep.restrictSubmodule`.
* `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.matrixCoeff`: sesquilinear matrix
  coefficient `Φ_π(v₁, v₂)(g) = ⟪v₂, π g v₁⟫_ℂ`, with `matrixCoeff_one`, `matrixCoeff_inv`,
  `norm_matrixCoeff_le`, `matrixCoeff_translate_both`, `matrixCoeff_biInvariant_of_fixed`, and
  `matrixCoeff_inv_mul_eq_sum_orthonormalBasis`.
* `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.circleCharRep`,
  `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.stdUnitaryGroup`,
  `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.u2StdRep`,
  `UnitaryShimura.FactorizableBesselSquare.MatrixCoeff.ggpCircleToU2`: concrete unitary
  representations of `U(1)` and `U(n)`, explicit spherical bi-invariance witness
  `u2Basis1_spherical_biInvariant_ggpRange`, and non-spherical sharpness witness
  `u2Basis0_not_biInvariant_ggpRange`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate Matrix Topology

namespace UnitaryShimura.FactorizableBesselSquare.MatrixCoeff

/-! ### 1. Unitary Representations on Complex Inner Product Spaces -/

/-- A concrete unitary representation of a group `G` on a complex inner product space `V`,
given by a family of `ℂ`-linear isometries `π g : V →ₗᵢ[ℂ] V` respecting identity and group
multiplication. -/
@[ext]
structure UnitaryRep (G : Type*) [Group G] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Action of each group element `g : G` as a `ℂ`-linear isometry `V →ₗᵢ[ℂ] V`. -/
  toFun : G → V →ₗᵢ[ℂ] V
  /-- The group identity acts as the identity `ℂ`-linear isometry. -/
  map_one' : toFun 1 = LinearIsometry.id
  /-- Group multiplication acts as composition of `ℂ`-linear isometries. -/
  map_mul' : ∀ g₁ g₂ : G, toFun (g₁ * g₂) = (toFun g₁).comp (toFun g₂)

namespace UnitaryRep

variable {G H K : Type*} [Group G] [Group H] [Group K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

instance instCoeFun : CoeFun (UnitaryRep G V) (fun _ ↦ G → V →ₗᵢ[ℂ] V) where
  coe := UnitaryRep.toFun

@[simp]
theorem map_one (π : UnitaryRep G V) : π 1 = LinearIsometry.id := π.map_one'

theorem map_one_apply (π : UnitaryRep G V) (v : V) : π 1 v = v := by
  rw [π.map_one]
  rfl

theorem map_mul (π : UnitaryRep G V) (g₁ g₂ : G) :
    π (g₁ * g₂) = (π g₁).comp (π g₂) :=
  π.map_mul' g₁ g₂

@[scoped simp]
theorem map_mul_apply (π : UnitaryRep G V) (g₁ g₂ : G) (v : V) :
    π (g₁ * g₂) v = π g₁ (π g₂ v) := by
  rw [π.map_mul]
  rfl

@[scoped simp]
theorem map_inv_apply_self (π : UnitaryRep G V) (g : G) (v : V) :
    π g⁻¹ (π g v) = v := by
  rw [← π.map_mul_apply, inv_mul_cancel, π.map_one_apply]

@[scoped simp]
theorem map_apply_inv_self (π : UnitaryRep G V) (g : G) (v : V) :
    π g (π g⁻¹ v) = v := by
  rw [← π.map_mul_apply, mul_inv_cancel, π.map_one_apply]

theorem map_pow_apply (π : UnitaryRep G V) (g : G) :
    ∀ (n : ℕ) (v : V), π (g ^ n) v = (⇑(π g))^[n] v
  | 0, v => by simp
  | n + 1, v => by
    rw [pow_succ', π.map_mul_apply, Function.iterate_succ_apply', map_pow_apply π g n v]

theorem norm_apply (π : UnitaryRep G V) (g : G) (v : V) : ‖π g v‖ = ‖v‖ :=
  (π g).norm_map v

theorem inner_apply (π : UnitaryRep G V) (g : G) (v₁ v₂ : V) :
    inner ℂ (π g v₁) (π g v₂) = inner ℂ v₁ v₂ :=
  (π g).inner_map_map v₁ v₂

/-- Unitary adjoint law on the right: `⟪v₁, π(g) v₂⟫_ℂ = ⟪π(g⁻¹) v₁, v₂⟫_ℂ`. -/
theorem inner_apply_right (π : UnitaryRep G V) (g : G) (v₁ v₂ : V) :
    inner ℂ v₁ (π g v₂) = inner ℂ (π g⁻¹ v₁) v₂ := by
  calc
    inner ℂ v₁ (π g v₂) = inner ℂ (π g⁻¹ v₁) (π g⁻¹ (π g v₂)) :=
      (π.inner_apply g⁻¹ v₁ (π g v₂)).symm
    _ = inner ℂ (π g⁻¹ v₁) v₂ := by rw [π.map_inv_apply_self]

/-- Unitary adjoint law on the left: `⟪π(g) v₁, v₂⟫_ℂ = ⟪v₁, π(g⁻¹) v₂⟫_ℂ`. -/
theorem inner_apply_left (π : UnitaryRep G V) (g : G) (v₁ v₂ : V) :
    inner ℂ (π g v₁) v₂ = inner ℂ v₁ (π g⁻¹ v₂) := by
  calc
    inner ℂ (π g v₁) v₂ = inner ℂ (π g⁻¹ (π g v₁)) (π g⁻¹ v₂) :=
      (π.inner_apply g⁻¹ (π g v₁) v₂).symm
    _ = inner ℂ v₁ (π g⁻¹ v₂) := by rw [π.map_inv_apply_self]

/-- Every element of a group `G` acts invertibly as a `ℂ`-linear isometric equivalence
`V ≃ₗᵢ[ℂ] V` with inverse `π g⁻¹`. -/
def toLinearIsometryEquiv (π : UnitaryRep G V) (g : G) : V ≃ₗᵢ[ℂ] V where
  toLinearEquiv :=
    { (π g).toLinearMap with
      invFun := π g⁻¹
      left_inv := π.map_inv_apply_self g
      right_inv := π.map_apply_inv_self g }
  norm_map' := (π g).norm_map

@[scoped simp]
theorem toLinearIsometryEquiv_apply (π : UnitaryRep G V) (g : G) (v : V) :
    π.toLinearIsometryEquiv g v = π g v := rfl

@[scoped simp]
theorem toLinearIsometryEquiv_symm_apply (π : UnitaryRep G V) (g : G) (v : V) :
    (π.toLinearIsometryEquiv g).symm v = π g⁻¹ v := rfl

/-- The trivial unitary representation of `G'` on `V'`, sending every `g : G'` to
`LinearIsometry.id`. -/
def trivial (G' : Type*) [Group G'] (V' : Type*)
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] : UnitaryRep G' V' where
  toFun _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

@[scoped simp]
theorem trivial_apply (g : G) (v : V) : UnitaryRep.trivial G V g v = v := rfl

/-- Pullback (restriction) of a unitary representation `π` of `G` along a group homomorphism
`ι : H →* G`. -/
def compHom (π : UnitaryRep G V) (ι : H →* G) : UnitaryRep H V where
  toFun h := π (ι h)
  map_one' := by rw [MonoidHom.map_one, π.map_one]
  map_mul' h₁ h₂ := by rw [MonoidHom.map_mul, π.map_mul]

@[scoped simp]
theorem compHom_apply (π : UnitaryRep G V) (ι : H →* G) (h : H) (v : V) :
    π.compHom ι h v = π (ι h) v := rfl

@[simp]
theorem compHom_id (π : UnitaryRep G V) : π.compHom (MonoidHom.id G) = π := by
  ext g v
  rfl

theorem compHom_comp (π : UnitaryRep G V) (ι₁ : H →* G) (ι₂ : K →* H) :
    (π.compHom ι₁).compHom ι₂ = π.compHom (ι₁.comp ι₂) := by
  ext k v
  rfl

/-- Restriction of a unitary representation `π` of `G` to a subgroup `S : Subgroup G`. -/
def restrictSubgroup (π : UnitaryRep G V) (S : Subgroup G) : UnitaryRep S V :=
  π.compHom S.subtype

@[scoped simp]
theorem restrictSubgroup_apply (π : UnitaryRep G V) (S : Subgroup G) (s : S) (v : V) :
    π.restrictSubgroup S s v = π (s : G) v := rfl

/-- Restriction of a unitary representation `π` of `G` to a `G`-invariant `ℂ`-submodule
`U : Submodule ℂ V` (for instance, a finite-dimensional `K`-type or `H`-stable subspace). -/
def restrictSubmodule (π : UnitaryRep G V) (U : Submodule ℂ V)
    (hU : ∀ (g : G) {u : V}, u ∈ U → π g u ∈ U) : UnitaryRep G U where
  toFun g :=
    { toLinearMap := (π g).toLinearMap.restrict (fun _ hu ↦ hU g hu)
      norm_map' u := (π g).norm_map (u : V) }
  map_one' := by
    ext u : 1
    exact Subtype.ext (π.map_one_apply (u : V))
  map_mul' g₁ g₂ := by
    ext u : 1
    exact Subtype.ext (π.map_mul_apply g₁ g₂ (u : V))

@[scoped simp]
theorem coe_restrictSubmodule_apply (π : UnitaryRep G V) (U : Submodule ℂ V)
    (hU : ∀ (g : G) {u : V}, u ∈ U → π g u ∈ U) (g : G) (u : U) :
    ((π.restrictSubmodule U hU g u : U) : V) = π g (u : V) := rfl

end UnitaryRep

open scoped UnitaryRep

/-! ### 2. Sesquilinear Matrix Coefficients and Spherical Bi-Invariance -/

variable {G H : Type*} [Group G] [Group H]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The matrix coefficient `Φ_π(v₁, v₂)(g) = ⟪v₂, π(g) v₁⟫_ℂ` of a unitary representation `π`,
normalized following Ichino–Ikeda so that `Φ_π(v₁, v₂)(g)` is `ℂ`-linear in `v₁` and
conjugate-linear in `v₂`. -/
def matrixCoeff (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) : ℂ :=
  inner ℂ v₂ (π g v₁)

theorem matrixCoeff_apply (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ v₂ g = inner ℂ v₂ (π g v₁) := rfl

/-- Identity evaluation: `Φ_π(v₁, v₂)(1) = ⟪v₂, v₁⟫_ℂ`. -/
@[simp]
theorem matrixCoeff_one (π : UnitaryRep G V) (v₁ v₂ : V) :
    matrixCoeff π v₁ v₂ 1 = inner ℂ v₂ v₁ := by
  rw [matrixCoeff, π.map_one_apply]

/-- Diagonal identity evaluation: `Φ_π(v, v)(1) = ‖v‖²`. -/
theorem matrixCoeff_self_one (π : UnitaryRep G V) (v : V) :
    matrixCoeff π v v 1 = (‖v‖ : ℂ) ^ 2 := by
  rw [matrixCoeff_one, inner_self_eq_norm_sq_to_K]
  rfl

@[simp]
theorem matrixCoeff_zero_left (π : UnitaryRep G V) (v₂ : V) (g : G) :
    matrixCoeff π 0 v₂ g = 0 := by
  rw [matrixCoeff, map_zero, inner_zero_right]

@[simp]
theorem matrixCoeff_zero_right (π : UnitaryRep G V) (v₁ : V) (g : G) :
    matrixCoeff π v₁ 0 g = 0 := by
  rw [matrixCoeff, inner_zero_left]

theorem matrixCoeff_add_left (π : UnitaryRep G V) (v₁ v₁' v₂ : V) (g : G) :
    matrixCoeff π (v₁ + v₁') v₂ g = matrixCoeff π v₁ v₂ g + matrixCoeff π v₁' v₂ g := by
  rw [matrixCoeff, map_add, inner_add_right]
  rfl

theorem matrixCoeff_add_right (π : UnitaryRep G V) (v₁ v₂ v₂' : V) (g : G) :
    matrixCoeff π v₁ (v₂ + v₂') g = matrixCoeff π v₁ v₂ g + matrixCoeff π v₁ v₂' g := by
  rw [matrixCoeff, inner_add_left]
  rfl

/-- `ℂ`-linearity of `matrixCoeff` in the first vector argument `v₁`. -/
@[simp]
theorem matrixCoeff_smul_left (π : UnitaryRep G V) (c : ℂ) (v₁ v₂ : V) (g : G) :
    matrixCoeff π (c • v₁) v₂ g = c * matrixCoeff π v₁ v₂ g := by
  rw [matrixCoeff, map_smul, inner_smul_right]
  rfl

/-- Conjugate-linearity of `matrixCoeff` in the second vector argument `v₂`. -/
@[simp]
theorem matrixCoeff_smul_right (π : UnitaryRep G V) (c : ℂ) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ (c • v₂) g = starRingEnd ℂ c * matrixCoeff π v₁ v₂ g := by
  rw [matrixCoeff, inner_smul_left]
  rfl

@[simp]
theorem matrixCoeff_neg_left (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    matrixCoeff π (-v₁) v₂ g = -matrixCoeff π v₁ v₂ g := by
  rw [matrixCoeff, map_neg, inner_neg_right]
  rfl

@[simp]
theorem matrixCoeff_neg_right (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ (-v₂) g = -matrixCoeff π v₁ v₂ g := by
  rw [matrixCoeff, inner_neg_left]
  rfl

theorem matrixCoeff_sub_left (π : UnitaryRep G V) (v₁ v₁' v₂ : V) (g : G) :
    matrixCoeff π (v₁ - v₁') v₂ g = matrixCoeff π v₁ v₂ g - matrixCoeff π v₁' v₂ g := by
  rw [sub_eq_add_neg, matrixCoeff_add_left, matrixCoeff_neg_left, sub_eq_add_neg]

theorem matrixCoeff_sub_right (π : UnitaryRep G V) (v₁ v₂ v₂' : V) (g : G) :
    matrixCoeff π v₁ (v₂ - v₂') g = matrixCoeff π v₁ v₂ g - matrixCoeff π v₁ v₂' g := by
  rw [sub_eq_add_neg, matrixCoeff_add_right, matrixCoeff_neg_right, sub_eq_add_neg]

@[simp]
theorem matrixCoeff_trivial (v₁ v₂ : V) (g : G) :
    matrixCoeff (UnitaryRep.trivial G V) v₁ v₂ g = inner ℂ v₂ v₁ := rfl

@[simp]
theorem matrixCoeff_compHom (π : UnitaryRep G V) (ι : H →* G) (v₁ v₂ : V) (h : H) :
    matrixCoeff (π.compHom ι) v₁ v₂ h = matrixCoeff π v₁ v₂ (ι h) := rfl

@[simp]
theorem matrixCoeff_restrictSubgroup (π : UnitaryRep G V) (S : Subgroup G)
    (v₁ v₂ : V) (s : S) :
    matrixCoeff (π.restrictSubgroup S) v₁ v₂ s = matrixCoeff π v₁ v₂ (s : G) := rfl

@[simp]
theorem matrixCoeff_restrictSubmodule (π : UnitaryRep G V) (U : Submodule ℂ V)
    (hU : ∀ (g : G) {u : V}, u ∈ U → π g u ∈ U) (u₁ u₂ : U) (g : G) :
    matrixCoeff (π.restrictSubmodule U hU) u₁ u₂ g =
      matrixCoeff π (u₁ : V) (u₂ : V) g := rfl

/-- Unitary inversion symmetry: `Φ_π(v₁, v₂)(g⁻¹) = conj (Φ_π(v₂, v₁)(g))`. -/
theorem matrixCoeff_inv (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ v₂ g⁻¹ = starRingEnd ℂ (matrixCoeff π v₂ v₁ g) := by
  rw [matrixCoeff, matrixCoeff, π.inner_apply_right, inv_inv, inner_conj_symm]

/-- Conjugate form of unitary inversion symmetry:
`conj (Φ_π(v₁, v₂)(g)) = Φ_π(v₂, v₁)(g⁻¹)`. -/
theorem conj_matrixCoeff (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    starRingEnd ℂ (matrixCoeff π v₁ v₂ g) = matrixCoeff π v₂ v₁ g⁻¹ :=
  (matrixCoeff_inv π v₂ v₁ g).symm

/-- Diagonal inversion symmetry: `Φ_π(v, v)(g⁻¹) = conj (Φ_π(v, v)(g))`. -/
theorem matrixCoeff_self_inv (π : UnitaryRep G V) (v : V) (g : G) :
    matrixCoeff π v v g⁻¹ = starRingEnd ℂ (matrixCoeff π v v g) :=
  matrixCoeff_inv π v v g

/-- Cauchy–Schwarz pointwise bound: `‖Φ_π(v₁, v₂)(g)‖ ≤ ‖v₁‖ * ‖v₂‖`. -/
theorem norm_matrixCoeff_le (π : UnitaryRep G V) (v₁ v₂ : V) (g : G) :
    ‖matrixCoeff π v₁ v₂ g‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  calc
    ‖matrixCoeff π v₁ v₂ g‖ = ‖inner ℂ v₂ (π g v₁)‖ := rfl
    _ ≤ ‖v₂‖ * ‖π g v₁‖ := norm_inner_le_norm v₂ (π g v₁)
    _ = ‖v₂‖ * ‖v₁‖ := by rw [π.norm_apply]
    _ = ‖v₁‖ * ‖v₂‖ := mul_comm ‖v₂‖ ‖v₁‖

/-- Diagonal Cauchy–Schwarz pointwise bound: `‖Φ_π(v, v)(g)‖ ≤ ‖v‖²`. -/
theorem norm_matrixCoeff_self_le (π : UnitaryRep G V) (v : V) (g : G) :
    ‖matrixCoeff π v v g‖ ≤ ‖v‖ ^ 2 := by
  rw [sq]
  exact norm_matrixCoeff_le π v v g

/-- Right translation in `G` corresponds to `π`-action in the first vector slot:
`Φ_π(π(g₁) v₁, v₂)(g) = Φ_π(v₁, v₂)(g * g₁)`. -/
theorem matrixCoeff_translate_left (π : UnitaryRep G V) (g₁ : G) (v₁ v₂ : V) (g : G) :
    matrixCoeff π (π g₁ v₁) v₂ g = matrixCoeff π v₁ v₂ (g * g₁) := by
  rw [matrixCoeff, matrixCoeff, π.map_mul_apply]

/-- Left translation in `G` corresponds to `π`-action in the second vector slot:
`Φ_π(v₁, π(g₂) v₂)(g) = Φ_π(v₁, v₂)(g₂⁻¹ * g)`. -/
theorem matrixCoeff_translate_right (π : UnitaryRep G V) (g₂ : G) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ (π g₂ v₂) g = matrixCoeff π v₁ v₂ (g₂⁻¹ * g) := by
  rw [matrixCoeff, matrixCoeff, π.map_mul_apply, ← π.inner_apply_left]

/-- Two-sided `G`-translation equivariance of matrix coefficients:
`Φ_π(π(g₁) v₁, π(g₂) v₂)(g) = Φ_π(v₁, v₂)(g₂⁻¹ * g * g₁)`. -/
theorem matrixCoeff_translate_both (π : UnitaryRep G V) (g₁ g₂ : G) (v₁ v₂ : V) (g : G) :
    matrixCoeff π (π g₁ v₁) (π g₂ v₂) g = matrixCoeff π v₁ v₂ (g₂⁻¹ * g * g₁) := by
  rw [matrixCoeff_translate_left, matrixCoeff_translate_right, mul_assoc]

/-- Unitary inner-product identity for translated orbit vectors:
`⟪π(g₂) v₂, π(g₁) v₁⟫_ℂ = Φ_π(v₁, v₂)(g₂⁻¹ * g₁)`. -/
theorem inner_apply_eq_matrixCoeff_inv_mul (π : UnitaryRep G V) (v₁ v₂ : V) (g₁ g₂ : G) :
    inner ℂ (π g₂ v₂) (π g₁ v₁) = matrixCoeff π v₁ v₂ (g₂⁻¹ * g₁) := by
  rw [π.inner_apply_left, ← π.map_mul_apply]
  rfl

/-- Right `K`-invariance of `Φ_π(v₀, v₂)` when `v₀` is `K`-fixed. -/
theorem matrixCoeff_mul_right_of_fixed (π : UnitaryRep G V) {K : Subgroup G} {v₀ : V}
    (hv₀ : ∀ k ∈ K, π k v₀ = v₀) (v₂ : V) (g : G) {k : G} (hk : k ∈ K) :
    matrixCoeff π v₀ v₂ (g * k) = matrixCoeff π v₀ v₂ g := by
  rw [← matrixCoeff_translate_left, hv₀ k hk]

/-- Left `K`-invariance of `Φ_π(v₁, v₀)` when `v₀` is `K`-fixed. -/
theorem matrixCoeff_mul_left_of_fixed (π : UnitaryRep G V) {K : Subgroup G} {v₀ : V}
    (hv₀ : ∀ k ∈ K, π k v₀ = v₀) (v₁ : V) (g : G) {k : G} (hk : k ∈ K) :
    matrixCoeff π v₁ v₀ (k * g) = matrixCoeff π v₁ v₀ g := by
  have hk_inv : π k⁻¹ v₀ = v₀ := hv₀ k⁻¹ (K.inv_mem hk)
  calc
    matrixCoeff π v₁ v₀ (k * g) = matrixCoeff π v₁ v₀ ((k⁻¹)⁻¹ * g) := by rw [inv_inv]
    _ = matrixCoeff π v₁ (π k⁻¹ v₀) g := (matrixCoeff_translate_right π k⁻¹ v₁ v₀ g).symm
    _ = matrixCoeff π v₁ v₀ g := by rw [hk_inv]

/-- Spherical bi-`K`-invariance: if `v₀` is `K`-fixed (`∀ k ∈ K, π k v₀ = v₀`), then
`Φ_π(v₀, v₀)(k₁ * g * k₂) = Φ_π(v₀, v₀)(g)` for all `k₁, k₂ ∈ K` and `g ∈ G`. -/
theorem matrixCoeff_biInvariant_of_fixed (π : UnitaryRep G V) {K : Subgroup G} {v₀ : V}
    (hv₀ : ∀ k ∈ K, π k v₀ = v₀) {k₁ k₂ : G} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (g : G) :
    matrixCoeff π v₀ v₀ (k₁ * g * k₂) = matrixCoeff π v₀ v₀ g := by
  rw [matrixCoeff_mul_right_of_fixed π hv₀ v₀ (k₁ * g) hk₂]
  exact matrixCoeff_mul_left_of_fixed π hv₀ v₀ g hk₁

/-- Normalized spherical matrix coefficient at the identity: if `‖v₀‖ = 1`, then
`Φ_π(v₀, v₀)(1) = 1`. -/
theorem matrixCoeff_spherical_one_of_norm_eq_one (π : UnitaryRep G V) {v₀ : V}
    (hv₀ : ‖v₀‖ = 1) :
    matrixCoeff π v₀ v₀ 1 = 1 := by
  rw [matrixCoeff_self_one, hv₀, ofReal_one, one_pow]

/-- Parseval decomposition of a matrix coefficient along a finite orthonormal basis `e` of `V`:
`Φ_π(v₁, v₂)(g) = ∑ i, ⟪v₂, e i⟫_ℂ * Φ_π(v₁, e i)(g)`. -/
theorem matrixCoeff_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (π : UnitaryRep G V) (e : OrthonormalBasis ι ℂ V) (v₁ v₂ : V) (g : G) :
    matrixCoeff π v₁ v₂ g =
      ∑ i : ι, inner ℂ v₂ (e i) * matrixCoeff π v₁ (e i) g :=
  (e.sum_inner_mul_inner v₂ (π g v₁)).symm

/-- Harish-Chandra / Parseval addition formula for matrix coefficients along a finite orthonormal
basis `e` of `V`:
`Φ_π(v₁, v₂)(g₂⁻¹ * g₁) = ∑ i, conj (Φ_π(v₂, e i)(g₂)) * Φ_π(v₁, e i)(g₁)`. -/
theorem matrixCoeff_inv_mul_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (π : UnitaryRep G V) (e : OrthonormalBasis ι ℂ V) (v₁ v₂ : V) (g₁ g₂ : G) :
    matrixCoeff π v₁ v₂ (g₂⁻¹ * g₁) =
      ∑ i : ι, starRingEnd ℂ (matrixCoeff π v₂ (e i) g₂) * matrixCoeff π v₁ (e i) g₁ := by
  rw [← inner_apply_eq_matrixCoeff_inv_mul, ← e.sum_inner_mul_inner (π g₂ v₂) (π g₁ v₁)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixCoeff, matrixCoeff, inner_conj_symm]

/-- Strong continuity of the orbit `g ↦ π g v₁` implies continuity of `Φ_π(v₁, v₂)`. -/
theorem continuous_matrixCoeff_of_continuous_orbit [TopologicalSpace G]
    (π : UnitaryRep G V) {v₁ : V} (hv₁ : Continuous fun g : G ↦ π g v₁) (v₂ : V) :
    Continuous (matrixCoeff π v₁ v₂) :=
  continuous_const.inner hv₁

/-- On a topological space equipped with measurable open sets, strong orbit continuity implies
`AEStronglyMeasurable` for every matrix coefficient `Φ_π(v₁, v₂)`. -/
theorem aestronglyMeasurable_matrixCoeff_of_continuous_orbit
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) (π : UnitaryRep G V) {v₁ : V}
    (hv₁ : Continuous fun g : G ↦ π g v₁) (v₂ : V) :
    AEStronglyMeasurable (matrixCoeff π v₁ v₂) μ :=
  (continuous_matrixCoeff_of_continuous_orbit π hv₁ v₂).aestronglyMeasurable

/-! ### 3. Concrete Unitary Representations of `U(1)` and `U(n)` and Spherical Witnesses -/

/-- The weight-`m` unitary character representation of `Circle = U(1)` on `ℂ`, acting by
`z ↦ (z : ℂ) ^ m • id`. -/
def circleCharRep (m : ℤ) : UnitaryRep Circle ℂ where
  toFun z :=
    { toLinearMap := ((z : ℂ) ^ m) • LinearMap.id
      norm_map' w := by simp [norm_zpow, Circle.norm_coe] }
  map_one' := by
    ext w
    simp
  map_mul' z₁ z₂ := by
    ext w
    simp [Circle.coe_mul, mul_zpow, mul_assoc]

@[scoped simp]
theorem circleCharRep_apply (m : ℤ) (z : Circle) (w : ℂ) :
    circleCharRep m z w = (z : ℂ) ^ m * w := rfl

@[simp]
theorem matrixCoeff_circleCharRep (m : ℤ) (w₁ w₂ : ℂ) (z : Circle) :
    matrixCoeff (circleCharRep m) w₁ w₂ z =
      starRingEnd ℂ w₂ * ((z : ℂ) ^ m * w₁) := by
  simp [matrixCoeff, mul_comm]

theorem matrixCoeff_circleCharRep_one_one (m : ℤ) (z : Circle) :
    matrixCoeff (circleCharRep m) (1 : ℂ) (1 : ℂ) z = (z : ℂ) ^ m := by
  simp [matrixCoeff_circleCharRep]

/-- Continuity of the orbit map `z ↦ circleCharRep m z w` on `Circle`. -/
theorem continuous_circleCharRep_orbit (m : ℤ) (w : ℂ) :
    Continuous fun z : Circle ↦ circleCharRep m z w := by
  change Continuous fun z : Circle ↦ (z : ℂ) ^ m * w
  have hzpow : Continuous fun z : Circle ↦ (z : ℂ) ^ m :=
    Continuous.zpow₀ continuous_subtype_val m (fun z ↦ Or.inl (Circle.coe_ne_zero z))
  exact hzpow.mul continuous_const

/-- Defining unitary representation of the `n × n` complex unitary group
`Matrix.unitaryGroup n ℂ` on `EuclideanSpace ℂ n`. -/
def stdUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    UnitaryRep (Matrix.unitaryGroup n ℂ) (EuclideanSpace ℂ n) where
  toFun U :=
    { toLinearMap := Matrix.toEuclideanLin (U : Matrix n n ℂ)
      norm_map' v := by
        have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp U.2
        have hdot :
            dotProduct (star ((U : Matrix n n ℂ).mulVec v.ofLp))
              ((U : Matrix n n ℂ).mulVec v.ofLp) =
              dotProduct (star v.ofLp) v.ofLp := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
            Matrix.vecMul_one]
        have hinner :
            inner ℂ (Matrix.toEuclideanLin (U : Matrix n n ℂ) v)
              (Matrix.toEuclideanLin (U : Matrix n n ℂ) v) = inner ℂ v v := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply]
          simpa [dotProduct, mul_comm] using hdot
        have hsq :
            ‖Matrix.toEuclideanLin (U : Matrix n n ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (x := v), hinner]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  map_one' := by
    ext v i
    simp
  map_mul' U₁ U₂ := by
    ext v i
    simp [Matrix.mulVec_mulVec]

@[scoped simp]
theorem stdUnitaryGroup_apply_ofLp {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v : EuclideanSpace ℂ n) :
    (stdUnitaryGroup n U v).ofLp = (U : Matrix n n ℂ).mulVec v.ofLp := rfl

/-- Standard defining unitary representation of `U(2)` on `EuclideanSpace ℂ (Fin 2)`. -/
abbrev u2StdRep :
    UnitaryRep (Matrix.unitaryGroup (Fin 2) ℂ) (EuclideanSpace ℂ (Fin 2)) :=
  stdUnitaryGroup (Fin 2)

/-- First standard orthonormal basis vector `e₀ = (1, 0)` of `EuclideanSpace ℂ (Fin 2)`. -/
def u2Basis0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)

/-- Second standard orthonormal basis vector `e₁ = (0, 1)` of `EuclideanSpace ℂ (Fin 2)`. -/
def u2Basis1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)

private lemma star_circle_coe_zpow_mul (z : Circle) (a : ℤ) :
    star ((z : ℂ) ^ a) * (z : ℂ) ^ a = 1 := by
  have hnorm : ‖(z : ℂ) ^ a‖ = 1 := by simp [norm_zpow, Circle.norm_coe]
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
  simp

/-- Weight-`a` Gan–Gross–Prasad block-diagonal embedding `U(1) →* U(2)` sending `z ∈ Circle`
to `diag((z : ℂ) ^ a, 1) ∈ Matrix.unitaryGroup (Fin 2) ℂ` (`a = 1` is the canonical GGP
subgroup inclusion `U(1) ↪ U(2)`). -/
def ggpCircleToU2 (a : ℤ) : Circle →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun z :=
    ⟨Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (z : ℂ) ^ a else 1), by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
        split_ifs
        · exact star_circle_coe_zpow_mul z a
        · simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩
  map_one' :=
    Subtype.ext <| by
      ext i j
      change Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then ((1 : Circle) : ℂ) ^ a else 1) i j =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' z₁ z₂ :=
    Subtype.ext <| by
      rw [Submonoid.coe_mul]
      change Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then ((z₁ * z₂ : Circle) : ℂ) ^ a else 1) =
        Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (z₁ : ℂ) ^ a else 1) *
          Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (z₂ : ℂ) ^ a else 1)
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        split_ifs
        · rw [Circle.coe_mul, mul_zpow]
        · simp
      · simp [Matrix.diagonal_apply_ne _ hij]

@[scoped simp]
theorem coe_ggpCircleToU2 (a : ℤ) (z : Circle) :
    (ggpCircleToU2 a z : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (z : ℂ) ^ a else 1) := rfl

@[scoped simp]
theorem u2StdRep_ggpCircleToU2_u2Basis0 (a : ℤ) (z : Circle) :
    u2StdRep (ggpCircleToU2 a z) u2Basis0 = ((z : ℂ) ^ a) • u2Basis0 := by
  ext i
  fin_cases i
  · simp [u2StdRep, u2Basis0, Matrix.mulVec_diagonal]
  · simp [u2StdRep, u2Basis0, Matrix.mulVec_diagonal]

@[scoped simp]
theorem u2StdRep_ggpCircleToU2_u2Basis1 (a : ℤ) (z : Circle) :
    u2StdRep (ggpCircleToU2 a z) u2Basis1 = u2Basis1 := by
  ext i
  fin_cases i
  · simp [u2StdRep, u2Basis1, Matrix.mulVec_diagonal]
  · simp [u2StdRep, u2Basis1, Matrix.mulVec_diagonal]

@[scoped simp]
theorem norm_u2Basis0 : ‖u2Basis0‖ = 1 := by simp [u2Basis0]

@[scoped simp]
theorem norm_u2Basis1 : ‖u2Basis1‖ = 1 := by simp [u2Basis1]

@[scoped simp]
theorem inner_u2Basis0_u2Basis1 : inner ℂ u2Basis0 u2Basis1 = 0 := by
  simp [u2Basis0, u2Basis1, PiLp.inner_apply, PiLp.single_apply]

@[simp]
theorem matrixCoeff_u2_ggp_u2Basis0 (a : ℤ) (z : Circle) :
    matrixCoeff u2StdRep u2Basis0 u2Basis0 (ggpCircleToU2 a z) = (z : ℂ) ^ a := by
  rw [matrixCoeff, u2StdRep_ggpCircleToU2_u2Basis0, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_u2Basis0]
  simp

@[simp]
theorem matrixCoeff_u2_ggp_u2Basis1 (a : ℤ) (z : Circle) :
    matrixCoeff u2StdRep u2Basis1 u2Basis1 (ggpCircleToU2 a z) = 1 := by
  rw [matrixCoeff, u2StdRep_ggpCircleToU2_u2Basis1,
    inner_self_eq_norm_sq_to_K, norm_u2Basis1]
  simp

/-- Non-trivial spherical bi-`K`-invariance witness on `G = U(2)`: `u2Basis1` is fixed by the
embedded `U(1)` subgroup `(ggpCircleToU2 1).range ≤ U(2)`, so its matrix coefficient on `U(2)`
is bi-invariant under `(ggpCircleToU2 1).range` and normalized to `1` at the identity. -/
theorem u2Basis1_spherical_biInvariant_ggpRange (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (z₁ z₂ : Circle) :
    matrixCoeff u2StdRep u2Basis1 u2Basis1
        (ggpCircleToU2 1 z₁ * U * ggpCircleToU2 1 z₂) =
      matrixCoeff u2StdRep u2Basis1 u2Basis1 U ∧
    matrixCoeff u2StdRep u2Basis1 u2Basis1 1 = 1 := by
  have hfix : ∀ k ∈ (ggpCircleToU2 1).range, u2StdRep k u2Basis1 = u2Basis1 := by
    rintro k ⟨z, rfl⟩
    exact u2StdRep_ggpCircleToU2_u2Basis1 1 z
  exact ⟨matrixCoeff_biInvariant_of_fixed u2StdRep hfix ⟨z₁, rfl⟩ ⟨z₂, rfl⟩ U,
    matrixCoeff_spherical_one_of_norm_eq_one u2StdRep norm_u2Basis1⟩

/-- Sharpness of the `K`-fixedness hypothesis in `matrixCoeff_biInvariant_of_fixed`: on the
non-fixed basis vector `u2Basis0`, left multiplication by `ggpCircleToU2 1 (-1)` flips the
matrix coefficient at `1` from `1` to `-1`. -/
theorem u2Basis0_not_biInvariant_ggpRange :
    matrixCoeff u2StdRep u2Basis0 u2Basis0 (ggpCircleToU2 1 (-1 : Circle) * 1 * 1) ≠
      matrixCoeff u2StdRep u2Basis0 u2Basis0 1 := by
  rw [mul_one, mul_one, matrixCoeff_u2_ggp_u2Basis0,
    matrixCoeff_spherical_one_of_norm_eq_one u2StdRep norm_u2Basis0]
  norm_num

/-- Concrete witnesses for `toLinearIsometryEquiv`, `restrictSubgroup`, and `restrictSubmodule`
on `(Circle, ℂ)` and `(U(2), EuclideanSpace ℂ (Fin 2))`. -/
theorem concrete_unitaryRep_constructions_witness :
    (circleCharRep 1).toLinearIsometryEquiv (-1 : Circle) (1 : ℂ) = -1 ∧
    u2StdRep.toLinearIsometryEquiv (ggpCircleToU2 1 (-1 : Circle)) u2Basis0 = -u2Basis0 ∧
    matrixCoeff (u2StdRep.restrictSubgroup (ggpCircleToU2 1).range)
      u2Basis1 u2Basis1 ⟨ggpCircleToU2 1 (-1 : Circle), ⟨-1, rfl⟩⟩ = 1 ∧
    matrixCoeff ((circleCharRep 0).restrictSubgroup ⊤) (1 : ℂ) (1 : ℂ) ⟨-1, trivial⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [UnitaryRep.toLinearIsometryEquiv_apply, u2StdRep_ggpCircleToU2_u2Basis0]
    simp
  · simp
  · simp

/-- Concrete `restrictSubmodule` witnesses on the two orthogonal `U(1)`-isotypic lines
`ℂ ∙ u2Basis0` and `ℂ ∙ u2Basis1` inside `EuclideanSpace ℂ (Fin 2)`. -/
theorem concrete_restrictSubmodule_isotypic_witness (a : ℤ) (z : Circle) :
    ∃ (L₀ L₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (hL₀ : ∀ (w : Circle) {u : EuclideanSpace ℂ (Fin 2)},
        u ∈ L₀ → (u2StdRep.compHom (ggpCircleToU2 a)) w u ∈ L₀)
      (hL₁ : ∀ (w : Circle) {u : EuclideanSpace ℂ (Fin 2)},
        u ∈ L₁ → (u2StdRep.compHom (ggpCircleToU2 a)) w u ∈ L₁)
      (e₀ : L₀) (e₁ : L₁),
      matrixCoeff ((u2StdRep.compHom (ggpCircleToU2 a)).restrictSubmodule L₀ hL₀) e₀ e₀ z =
        (z : ℂ) ^ a ∧
      matrixCoeff ((u2StdRep.compHom (ggpCircleToU2 a)).restrictSubmodule L₁ hL₁) e₁ e₁ z = 1 := by
  refine ⟨Submodule.span ℂ {u2Basis0}, Submodule.span ℂ {u2Basis1}, ?_, ?_,
    ⟨u2Basis0, Submodule.subset_span (Set.mem_singleton u2Basis0)⟩,
    ⟨u2Basis1, Submodule.subset_span (Set.mem_singleton u2Basis1)⟩, ?_, ?_⟩
  · intro w u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c * (w : ℂ) ^ a, ?_⟩
    rw [UnitaryRep.compHom_apply, map_smul, u2StdRep_ggpCircleToU2_u2Basis0, smul_smul]
  · intro w u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    obtain ⟨c, rfl⟩ := hu
    refine ⟨c, ?_⟩
    rw [UnitaryRep.compHom_apply, map_smul, u2StdRep_ggpCircleToU2_u2Basis1]
  · simp
  · simp

end UnitaryShimura.FactorizableBesselSquare.MatrixCoeff
