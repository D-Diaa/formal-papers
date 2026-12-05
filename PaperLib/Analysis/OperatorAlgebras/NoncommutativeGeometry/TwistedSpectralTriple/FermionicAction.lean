module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TwistedSpectralTriple.KreinInner
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Fermionic Action, KO-Dimension Symmetry, Twisted Gauge Invariance, and Grassmann Extension

Bounded and unbounded untwisted and twisted fermionic bilinear forms `⟨J x, D y⟩` and
`⟨J x, R (D y)⟩` on a complex Hilbert space `H`, following Chamseddine–Connes–Marcolli (2007)
and Devastato–Farnsworth–Lizzi–Martinetti (2018). Covers complex bilinearity in both arguments,
unbounded domain restrictions to the `R`-fixed subspace `H_R = ker (R - 1)` and chiral/eigenspace
submodules `fixedSubspace Γ`, KO-dimension sign symmetry `(ε * ε')` and antisymmetry (both
untwisted and twisted on `H_R`), twisted gauge invariance for bounded operators and
inner-fluctuated Dirac operators, Grassmann / exterior-algebra extension with cancellation for
symmetric forms and non-degeneracy for alternating forms, and finite-dimensional sharpness and
KO-dimension 2/4 witnesses on `EuclideanSpace ℂ (Fin 2)` and `EuclideanSpace ℂ (Fin 4)`.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `NoncommutativeGeometry.fermionicBilin`, `NoncommutativeGeometry.fermionicBilinForm`,
  `NoncommutativeGeometry.twistedFermionicBilin`,
  `NoncommutativeGeometry.twistedFermionicBilinForm`
* `NoncommutativeGeometry.domainFermionicBilin`,
  `NoncommutativeGeometry.domainFermionicBilinForm`,
  `NoncommutativeGeometry.domainTwistedFermionicBilin`,
  `NoncommutativeGeometry.domainTwistedFermionicBilinForm`,
  `NoncommutativeGeometry.fixedTwistedFermionicBilin`,
  `NoncommutativeGeometry.fixedTwistedFermionicBilinForm`
* `NoncommutativeGeometry.domainFermionicBilin_symm`,
  `NoncommutativeGeometry.domainFermionicBilin_antisymm`,
  `NoncommutativeGeometry.domainFermionicBilin_diag_eq_zero`,
  `NoncommutativeGeometry.chiralFermionicBilinForm`,
  `NoncommutativeGeometry.domainChiralFermionicBilinForm`
* `NoncommutativeGeometry.domainTwistedFermionicBilin_eq_smul_domainFermionicBilin_of_fixed`,
  `NoncommutativeGeometry.domainTwistedFermionicBilin_symm_of_fixed`,
  `NoncommutativeGeometry.fixedTwistedFermionicBilin_symm`,
  `NoncommutativeGeometry.fixedTwistedFermionicBilin_antisymm`
* `NoncommutativeGeometry.twistedFermionicBilin_twistAdUnitary_conj`,
  `NoncommutativeGeometry.domainTwistedFermionicBilin_vadd_fluctuatePotential`,
  `NoncommutativeGeometry.domainTwistedFermionicBilin_fluctuateDirac`
* `NoncommutativeGeometry.grassmannExtend`,
  `NoncommutativeGeometry.grassmannExtend_eq_zero_of_symm`,
  `NoncommutativeGeometry.grassmannExtend_antisymm_eq_two_sum`,
  `NoncommutativeGeometry.grassmannExtend_nondegenerate_witness`
* `NoncommutativeGeometry.exists_twistedFermionicBilin_not_antisymm_fin_two`,
  `NoncommutativeGeometry.exists_ko_dim_two_four_twistedFermionicBilin_fin_four`
-/

public section
noncomputable section
open Complex
open scoped ENNReal Topology InnerProductSpace ComplexStarModule

namespace NoncommutativeGeometry

private theorem eq_zero_of_eq_neg_complex {z : ℂ} (h : z = -z) : z = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

section BoundedAndDomainForms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_conj_smul_left (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (x v : H) :
    ⟪J (c • x), v⟫_ℂ = c * ⟪J x, v⟫_ℂ := by
  rw [map_smulₛₗ, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The untwisted fermionic bilinear pairing `⟪J x, D y⟫_ℂ` of a bounded operator `D`. -/
def fermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y : H) : ℂ := ⟪J x, D y⟫_ℂ

/-- Definitional formula for `fermionicBilin`. -/
theorem fermionicBilin_def (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y : H) :
    fermionicBilin J D x y = ⟪J x, D y⟫_ℂ := by rfl

/-- Evaluation formula `fermionicBilin J D x y = ⟪J x, D y⟫_ℂ`. -/
@[simp, grind =] theorem fermionicBilin_apply (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y : H) :
    fermionicBilin J D x y = ⟪J x, D y⟫_ℂ := by rfl

/-- Left additivity of `fermionicBilin`. -/
theorem fermionicBilin_add_left (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x₁ x₂ y : H) :
    fermionicBilin J D (x₁ + x₂) y = fermionicBilin J D x₁ y + fermionicBilin J D x₂ y := by
  simp [inner_add_left]

/-- Complex linearity of `fermionicBilin` in its first argument. -/
theorem fermionicBilin_smul_left (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (c : ℂ) (x y : H) :
    fermionicBilin J D (c • x) y = c * fermionicBilin J D x y :=
  inner_conj_smul_left J c x (D y)

/-- Right additivity of `fermionicBilin`. -/
theorem fermionicBilin_add_right (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y₁ y₂ : H) :
    fermionicBilin J D x (y₁ + y₂) = fermionicBilin J D x y₁ + fermionicBilin J D x y₂ := by
  simp [inner_add_right]

/-- Complex linearity of `fermionicBilin` in its second argument. -/
theorem fermionicBilin_smul_right (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (c : ℂ) (x y : H) :
    fermionicBilin J D x (c • y) = c * fermionicBilin J D x y := by
  simp [inner_smul_right]

/-- Bundled `ℂ`-bilinear form `H →ₗ[ℂ] H →ₗ[ℂ] ℂ` associated with `fermionicBilin J D`. -/
def fermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) : H →ₗ[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fermionicBilin J D x
      map_add' := fermionicBilin_add_right J D x
      map_smul' := fun c ↦ fermionicBilin_smul_right J D c x }
  map_add' x₁ x₂ := by ext y; exact fermionicBilin_add_left J D x₁ x₂ y
  map_smul' c x := by ext y; exact fermionicBilin_smul_left J D c x y

/-- Definitional formula for `fermionicBilinForm`. -/
theorem fermionicBilinForm_def (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y : H) :
    fermionicBilinForm J D x y = fermionicBilin J D x y := by rfl

/-- Evaluation formula `fermionicBilinForm J D x y = ⟪J x, D y⟫_ℂ`. -/
@[simp, grind =] theorem fermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H)
    (x y : H) : fermionicBilinForm J D x y = ⟪J x, D y⟫_ℂ := by rfl

/-- The twisted fermionic bilinear pairing `⟪J x, R (D y)⟫_ℂ` induced by `R : H →L[ℂ] H`. -/
def twistedFermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y : H) : ℂ :=
  ⟪J x, R (D y)⟫_ℂ

/-- Definitional formula for `twistedFermionicBilin`. -/
theorem twistedFermionicBilin_def (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y : H) :
    twistedFermionicBilin J R D x y = ⟪J x, R (D y)⟫_ℂ := by rfl

/-- Evaluation formula `twistedFermionicBilin J R D x y = ⟪J x, R (D y)⟫_ℂ`. -/
@[simp, grind =] theorem twistedFermionicBilin_apply (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H)
    (x y : H) : twistedFermionicBilin J R D x y = ⟪J x, R (D y)⟫_ℂ := by rfl

/-- Expression of `twistedFermionicBilin` in terms of `kreinInner R`. -/
theorem twistedFermionicBilin_eq_kreinInner (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y : H) :
    twistedFermionicBilin J R D x y = kreinInner R (J x) (D y) := by
  rw [twistedFermionicBilin_apply, kreinInner_apply]

/-- Expression of `twistedFermionicBilin` as `fermionicBilin J (R * D)`. -/
theorem twistedFermionicBilin_eq_fermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y : H) :
    twistedFermionicBilin J R D x y = fermionicBilin J (R * D) x y := by rfl

/-- When `R = 1`, `twistedFermionicBilin` reduces to `fermionicBilin`. -/
theorem twistedFermionicBilin_one (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →L[ℂ] H) (x y : H) :
    twistedFermionicBilin J 1 D x y = fermionicBilin J D x y := by simp

/-- Left additivity of `twistedFermionicBilin`. -/
theorem twistedFermionicBilin_add_left (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x₁ x₂ y : H) :
    twistedFermionicBilin J R D (x₁ + x₂) y =
      twistedFermionicBilin J R D x₁ y + twistedFermionicBilin J R D x₂ y := by
  simp [inner_add_left]

/-- Complex linearity of `twistedFermionicBilin` in its first argument. -/
theorem twistedFermionicBilin_smul_left (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (c : ℂ) (x y : H) :
    twistedFermionicBilin J R D (c • x) y = c * twistedFermionicBilin J R D x y :=
  inner_conj_smul_left J c x (R (D y))

/-- Right additivity of `twistedFermionicBilin`. -/
theorem twistedFermionicBilin_add_right (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y₁ y₂ : H) :
    twistedFermionicBilin J R D x (y₁ + y₂) =
      twistedFermionicBilin J R D x y₁ + twistedFermionicBilin J R D x y₂ := by
  simp [inner_add_right]

/-- Complex linearity of `twistedFermionicBilin` in its second argument. -/
theorem twistedFermionicBilin_smul_right (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (c : ℂ) (x y : H) :
    twistedFermionicBilin J R D x (c • y) = c * twistedFermionicBilin J R D x y := by
  simp [inner_smul_right]

/-- Bundled `ℂ`-bilinear form `H →ₗ[ℂ] H →ₗ[ℂ] ℂ` associated with `twistedFermionicBilin`. -/
def twistedFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) : H →ₗ[ℂ] H →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := twistedFermionicBilin J R D x
      map_add' := twistedFermionicBilin_add_right J R D x
      map_smul' := fun c ↦ twistedFermionicBilin_smul_right J R D c x }
  map_add' x₁ x₂ := by ext y; exact twistedFermionicBilin_add_left J R D x₁ x₂ y
  map_smul' c x := by ext y; exact twistedFermionicBilin_smul_left J R D c x y

/-- Definitional formula for `twistedFermionicBilinForm`. -/
theorem twistedFermionicBilinForm_def (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H) (x y : H) :
    twistedFermionicBilinForm J R D x y = twistedFermionicBilin J R D x y := by rfl

/-- Evaluation formula `twistedFermionicBilinForm J R D x y = ⟪J x, R (D y)⟫_ℂ`. -/
@[simp, grind =] theorem twistedFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H) (R D : H →L[ℂ] H)
    (x y : H) : twistedFermionicBilinForm J R D x y = ⟪J x, R (D y)⟫_ℂ := by rfl

/-- The untwisted fermionic bilinear pairing `⟪J x, D y⟫_ℂ` on `D.domain` for an unbounded
operator `D : H →ₗ.[ℂ] H`. -/
def domainFermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) (x y : D.domain) : ℂ :=
  ⟪J (x : H), D y⟫_ℂ

/-- Definitional formula for `domainFermionicBilin`. -/
theorem domainFermionicBilin_def (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) (x y : D.domain) :
    domainFermionicBilin J D x y = ⟪J (x : H), D y⟫_ℂ := by rfl

/-- Evaluation formula `domainFermionicBilin J D x y = ⟪J (x : H), D y⟫_ℂ`. -/
@[simp, grind =] theorem domainFermionicBilin_apply (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : D.domain) : domainFermionicBilin J D x y = ⟪J (x : H), D y⟫_ℂ := by rfl

/-- Left additivity of `domainFermionicBilin`. -/
theorem domainFermionicBilin_add_left (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x₁ x₂ y : D.domain) :
    domainFermionicBilin J D (x₁ + x₂) y =
      domainFermionicBilin J D x₁ y + domainFermionicBilin J D x₂ y := by
  simp [inner_add_left]

/-- Complex linearity of `domainFermionicBilin` in its first argument. -/
theorem domainFermionicBilin_smul_left (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) (c : ℂ)
    (x y : D.domain) :
    domainFermionicBilin J D (c • x) y = c * domainFermionicBilin J D x y :=
  inner_conj_smul_left J c (x : H) (D y)

/-- Right additivity of `domainFermionicBilin`. -/
theorem domainFermionicBilin_add_right (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y₁ y₂ : D.domain) :
    domainFermionicBilin J D x (y₁ + y₂) =
      domainFermionicBilin J D x y₁ + domainFermionicBilin J D x y₂ := by
  simp [D.map_add, inner_add_right]

/-- Complex linearity of `domainFermionicBilin` in its second argument. -/
theorem domainFermionicBilin_smul_right (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) (c : ℂ)
    (x y : D.domain) :
    domainFermionicBilin J D x (c • y) = c * domainFermionicBilin J D x y := by
  simp [D.map_smul, inner_smul_right]

/-- Bundled `ℂ`-bilinear form on `D.domain` associated with `domainFermionicBilin J D`. -/
def domainFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H) :
    D.domain →ₗ[ℂ] D.domain →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := domainFermionicBilin J D x
      map_add' := domainFermionicBilin_add_right J D x
      map_smul' := fun c ↦ domainFermionicBilin_smul_right J D c x }
  map_add' x₁ x₂ := by ext y; exact domainFermionicBilin_add_left J D x₁ x₂ y
  map_smul' c x := by ext y; exact domainFermionicBilin_smul_left J D c x y

/-- Evaluation formula for `domainFermionicBilinForm`. -/
@[simp, grind =] theorem domainFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : D.domain) : domainFermionicBilinForm J D x y = ⟪J (x : H), D y⟫_ℂ := by rfl

/-- Reduction of `domainFermionicBilin` on `(D₀ : H →ₗ[ℂ] H).toPMap ⊤` to `fermionicBilin`. -/
theorem domainFermionicBilin_toPMap_top (J : H ≃ₗᵢ⋆[ℂ] H) (D₀ : H →L[ℂ] H)
    (x y : ((D₀ : H →ₗ[ℂ] H).toPMap ⊤).domain) :
    domainFermionicBilin J ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) x y = fermionicBilin J D₀ x y := by
  rfl

/-- The twisted fermionic bilinear pairing `⟪J x, R (D y)⟫_ℂ` on `D.domain` for an unbounded
operator `D : H →ₗ.[ℂ] H` and bounded operator `R : H →L[ℂ] H`. -/
def domainTwistedFermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : D.domain) : ℂ :=
  ⟪J (x : H), R (D y)⟫_ℂ

/-- Definitional formula for `domainTwistedFermionicBilin`. -/
theorem domainTwistedFermionicBilin_def (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : D.domain) : domainTwistedFermionicBilin J R D x y = ⟪J (x : H), R (D y)⟫_ℂ := by
  rfl

/-- Evaluation formula `domainTwistedFermionicBilin J R D x y = ⟪J (x : H), R (D y)⟫_ℂ`. -/
@[simp, grind =] theorem domainTwistedFermionicBilin_apply (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x y : D.domain) :
    domainTwistedFermionicBilin J R D x y = ⟪J (x : H), R (D y)⟫_ℂ := by rfl

/-- Expression of `domainTwistedFermionicBilin` via `kreinInner R`. -/
theorem domainTwistedFermionicBilin_eq_kreinInner (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x y : D.domain) :
    domainTwistedFermionicBilin J R D x y = kreinInner R (J (x : H)) (D y) := by
  rw [domainTwistedFermionicBilin_apply, kreinInner_apply]

/-- When `R = 1`, `domainTwistedFermionicBilin` reduces to `domainFermionicBilin`. -/
theorem domainTwistedFermionicBilin_one (J : H ≃ₗᵢ⋆[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : D.domain) : domainTwistedFermionicBilin J 1 D x y = domainFermionicBilin J D x y := by
  simp

/-- Left additivity of `domainTwistedFermionicBilin`. -/
theorem domainTwistedFermionicBilin_add_left (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x₁ x₂ y : D.domain) :
    domainTwistedFermionicBilin J R D (x₁ + x₂) y =
      domainTwistedFermionicBilin J R D x₁ y + domainTwistedFermionicBilin J R D x₂ y := by
  simp [inner_add_left]

/-- Complex linearity of `domainTwistedFermionicBilin` in its first argument. -/
theorem domainTwistedFermionicBilin_smul_left (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (c : ℂ) (x y : D.domain) :
    domainTwistedFermionicBilin J R D (c • x) y = c * domainTwistedFermionicBilin J R D x y :=
  inner_conj_smul_left J c (x : H) (R (D y))

/-- Right additivity of `domainTwistedFermionicBilin`. -/
theorem domainTwistedFermionicBilin_add_right (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x y₁ y₂ : D.domain) :
    domainTwistedFermionicBilin J R D x (y₁ + y₂) =
      domainTwistedFermionicBilin J R D x y₁ + domainTwistedFermionicBilin J R D x y₂ := by
  simp [D.map_add, inner_add_right]

/-- Complex linearity of `domainTwistedFermionicBilin` in its second argument. -/
theorem domainTwistedFermionicBilin_smul_right (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (c : ℂ) (x y : D.domain) :
    domainTwistedFermionicBilin J R D x (c • y) = c * domainTwistedFermionicBilin J R D x y := by
  simp [D.map_smul, inner_smul_right]

/-- Bundled `ℂ`-bilinear form on `D.domain` associated with `domainTwistedFermionicBilin`. -/
def domainTwistedFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    D.domain →ₗ[ℂ] D.domain →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := domainTwistedFermionicBilin J R D x
      map_add' := domainTwistedFermionicBilin_add_right J R D x
      map_smul' := fun c ↦ domainTwistedFermionicBilin_smul_right J R D c x }
  map_add' x₁ x₂ := by ext y; exact domainTwistedFermionicBilin_add_left J R D x₁ x₂ y
  map_smul' c x := by ext y; exact domainTwistedFermionicBilin_smul_left J R D c x y

/-- Evaluation formula for `domainTwistedFermionicBilinForm`. -/
@[simp, grind =] theorem domainTwistedFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H)
    (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (x y : D.domain) :
    domainTwistedFermionicBilinForm J R D x y = ⟪J (x : H), R (D y)⟫_ℂ := by rfl

/-- Reduction of `domainTwistedFermionicBilin` on `(D₀ : H →ₗ[ℂ] H).toPMap ⊤` to
`twistedFermionicBilin`. -/
theorem domainTwistedFermionicBilin_toPMap_top (J : H ≃ₗᵢ⋆[ℂ] H) (R D₀ : H →L[ℂ] H)
    (x y : ((D₀ : H →ₗ[ℂ] H).toPMap ⊤).domain) :
    domainTwistedFermionicBilin J R ((D₀ : H →ₗ[ℂ] H).toPMap ⊤) x y =
      twistedFermionicBilin J R D₀ x y := by
  rfl

/-- Restriction of `domainTwistedFermionicBilin J R D` to the `R`-fixed domain subspace
`D.domain ⊓ fixedSubspace R`. -/
def fixedTwistedFermionicBilin (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : ↥(D.domain ⊓ fixedSubspace R)) : ℂ :=
  domainTwistedFermionicBilin J R D ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- Definitional formula for `fixedTwistedFermionicBilin`. -/
theorem fixedTwistedFermionicBilin_def (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H)
    (x y : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin J R D x y =
      domainTwistedFermionicBilin J R D ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by rfl

/-- Evaluation formula for `fixedTwistedFermionicBilin`. -/
@[simp, grind =] theorem fixedTwistedFermionicBilin_apply (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x y : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin J R D x y = ⟪J (x : H), R (D ⟨y.1, y.2.1⟩)⟫_ℂ := by rfl

/-- Bundled `ℂ`-bilinear form on `↥(D.domain ⊓ fixedSubspace R)` associated with
`fixedTwistedFermionicBilin`. -/
def fixedTwistedFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    ↥(D.domain ⊓ fixedSubspace R) →ₗ[ℂ] ↥(D.domain ⊓ fixedSubspace R) →ₗ[ℂ] ℂ :=
  (domainTwistedFermionicBilinForm J R D).compl₁₂
    (Submodule.inclusion inf_le_left) (Submodule.inclusion inf_le_left)

/-- Evaluation formula for `fixedTwistedFermionicBilinForm`. -/
@[simp, grind =] theorem fixedTwistedFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H) (R : H →L[ℂ] H)
    (D : H →ₗ.[ℂ] H) (x y : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilinForm J R D x y = fixedTwistedFermionicBilin J R D x y := by rfl

/-- Restriction of `fermionicBilinForm J D` to the positive-chirality subspace
`H⁺ = fixedSubspace Γ`. -/
def chiralFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (Γ D : H →L[ℂ] H) :
    fixedSubspace Γ →ₗ[ℂ] fixedSubspace Γ →ₗ[ℂ] ℂ :=
  (fermionicBilinForm J D).domRestrict₁₂ (fixedSubspace Γ) (fixedSubspace Γ)

/-- Evaluation formula for `chiralFermionicBilinForm`. -/
@[simp, grind =] theorem chiralFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H) (Γ D : H →L[ℂ] H)
    (x y : fixedSubspace Γ) :
    chiralFermionicBilinForm J Γ D x y = fermionicBilin J D x y := by rfl

/-- Restriction of `domainFermionicBilinForm J D` to the chiral domain subspace
`D.domain ⊓ fixedSubspace Γ`. -/
def domainChiralFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (Γ : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) :
    ↥(D.domain ⊓ fixedSubspace Γ) →ₗ[ℂ] ↥(D.domain ⊓ fixedSubspace Γ) →ₗ[ℂ] ℂ :=
  (domainFermionicBilinForm J D).compl₁₂
    (Submodule.inclusion inf_le_left) (Submodule.inclusion inf_le_left)

/-- Evaluation formula for `domainChiralFermionicBilinForm`. -/
@[simp, grind =] theorem domainChiralFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H)
    (Γ : H →L[ℂ] H) (D : H →ₗ.[ℂ] H) (x y : ↥(D.domain ⊓ fixedSubspace Γ)) :
    domainChiralFermionicBilinForm J Γ D x y =
      domainFermionicBilin J D ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by rfl

/-- Restriction of `domainFermionicBilinForm J D` to the `μ`-eigenspace
`ker (Γ - μ • 1) ∩ dom D` of `Γ : H →L[ℂ] H`. -/
def domainEigenspaceFermionicBilinForm (J : H ≃ₗᵢ⋆[ℂ] H) (Γ : H →L[ℂ] H) (μ : ℂ)
    (D : H →ₗ.[ℂ] H) :
    ↥(D.domain ⊓ LinearMap.ker ((Γ : H →ₗ[ℂ] H) - μ • 1)) →ₗ[ℂ]
      ↥(D.domain ⊓ LinearMap.ker ((Γ : H →ₗ[ℂ] H) - μ • 1)) →ₗ[ℂ] ℂ :=
  (domainFermionicBilinForm J D).compl₁₂
    (Submodule.inclusion inf_le_left) (Submodule.inclusion inf_le_left)

/-- Evaluation formula for `domainEigenspaceFermionicBilinForm`. -/
@[simp, grind =] theorem domainEigenspaceFermionicBilinForm_apply (J : H ≃ₗᵢ⋆[ℂ] H)
    (Γ : H →L[ℂ] H) (μ : ℂ) (D : H →ₗ.[ℂ] H)
    (x y : ↥(D.domain ⊓ LinearMap.ker ((Γ : H →ₗ[ℂ] H) - μ • 1))) :
    domainEigenspaceFermionicBilinForm J Γ μ D x y =
      domainFermionicBilin J D ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by rfl

end BoundedAndDomainForms

section KOSignSymmetry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem inner_conj_left_eq (J : H ≃ₗᵢ⋆[ℂ] H) (u v : H) :
    ⟪J u, v⟫_ℂ = ⟪J.symm v, u⟫_ℂ := by
  calc ⟪J u, v⟫_ℂ = ⟪J u, J (J.symm v)⟫_ℂ := by rw [J.apply_symm_apply]
    _ = starRingEnd ℂ ⟪u, J.symm v⟫_ℂ := J.toLinearIsometry.inner_map_map_eq_conj u (J.symm v)
    _ = ⟪J.symm v, u⟫_ℂ := inner_conj_symm _ _

omit [CompleteSpace H] in
private theorem conj_symm_eq_of_sq_one {J : H ≃ₗᵢ⋆[ℂ] H} {ε : ℤ} (hε : ε ^ 2 = 1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (v : H) : J.symm v = ε • J v :=
  J.symm_apply_eq.mpr <| by
    rw [map_zsmul, hJJ, smul_smul, ← sq, hε, one_smul]

/-- **Untwisted KO-sign symmetry**: if `J² = ε I`, `D` is self-adjoint, `J(dom D) ⊆ dom D`,
and `D J = ε' J D` on `dom D` (`ε² = ε'² = 1`), then
`domainFermionicBilin J D y x = (ε * ε' : ℂ) * domainFermionicBilin J D x y`. -/
theorem domainFermionicBilin_symm {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →ₗ.[ℂ] H} {ε ε' : ℤ}
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hJJ : ∀ v : H, J (J v) = ε • v)
    (hD : IsSelfAdjoint D) (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v)) (x y : D.domain) :
    domainFermionicBilin J D y x = (ε * ε' : ℂ) * domainFermionicBilin J D x y := by
  have hJdx : (ε * ε') • D ⟨J x, hdom x⟩ = J.symm (D x) := by
    rw [hDJ x, smul_smul, mul_assoc, ← sq, hε', mul_one, conj_symm_eq_of_sq_one hε hJJ]
  rw [domainFermionicBilin_apply, domainFermionicBilin_apply, inner_conj_left_eq, ← hJdx,
    ← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, map_intCast, Int.cast_mul,
    hD.isFormalAdjoint ⟨J x, hdom x⟩ y]

/-- When `ε * ε' = -1`, `domainFermionicBilin J D` is antisymmetric on `D.domain`. -/
theorem domainFermionicBilin_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →ₗ.[ℂ] H} {ε ε' : ℤ}
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v)) (x y : D.domain) :
    domainFermionicBilin J D y x = -domainFermionicBilin J D x y := by
  rw [domainFermionicBilin_symm hε hε' hJJ hD hdom hDJ x y, ← Int.cast_mul, hprod,
    Int.cast_neg, Int.cast_one, neg_one_mul]

/-- When `ε * ε' = -1`, `domainFermionicBilin J D` vanishes on the diagonal. -/
theorem domainFermionicBilin_diag_eq_zero {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →ₗ.[ℂ] H} {ε ε' : ℤ}
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v)) (x : D.domain) :
    domainFermionicBilin J D x x = 0 :=
  eq_zero_of_eq_neg_complex
    (domainFermionicBilin_antisymm hε hε' hprod hJJ hD hdom hDJ x x)

/-- **Bounded untwisted KO-sign symmetry** for a self-adjoint operator `D : H →L[ℂ] H`. -/
theorem fermionicBilin_symm {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →L[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1)
    (hε' : ε' ^ 2 = 1) (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hDJ : ∀ v : H, D (J v) = ε' • J (D v)) (x y : H) :
    fermionicBilin J D y x = (ε * ε' : ℂ) * fermionicBilin J D x y := by
  have hs := domainFermionicBilin_symm (D := (D : H →ₗ[ℂ] H).toPMap ⊤) hε hε' hJJ
    (LinearPMap.isSelfAdjoint_toPMap_top hD) (fun _ ↦ Submodule.mem_top)
    (fun ⟨v, _⟩ ↦ hDJ v) ⟨x, Submodule.mem_top⟩ ⟨y, Submodule.mem_top⟩
  simp only [domainFermionicBilin_toPMap_top] at hs
  exact hs

/-- Bounded antisymmetry of `fermionicBilin J D` when `ε * ε' = -1`. -/
theorem fermionicBilin_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →L[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1)
    (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1) (hJJ : ∀ v : H, J (J v) = ε • v)
    (hD : IsSelfAdjoint D) (hDJ : ∀ v : H, D (J v) = ε' • J (D v)) (x y : H) :
    fermionicBilin J D y x = -fermionicBilin J D x y := by
  rw [fermionicBilin_symm hε hε' hJJ hD hDJ x y, ← Int.cast_mul, hprod,
    Int.cast_neg, Int.cast_one, neg_one_mul]

/-- Diagonal vanishing of `fermionicBilin J D` when `ε * ε' = -1`. -/
theorem fermionicBilin_diag_eq_zero {J : H ≃ₗᵢ⋆[ℂ] H} {D : H →L[ℂ] H} {ε ε' : ℤ}
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hDJ : ∀ v : H, D (J v) = ε' • J (D v)) (x : H) :
    fermionicBilin J D x x = 0 :=
  eq_zero_of_eq_neg_complex (fermionicBilin_antisymm hε hε' hprod hJJ hD hDJ x x)

/-- Chirality restriction to `H⁺ = fixedSubspace Γ` preserves KO-sign symmetry (bounded). -/
theorem chiralFermionicBilinForm_symm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H) {D : H →L[ℂ] H}
    {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hJJ : ∀ v : H, J (J v) = ε • v)
    (hD : IsSelfAdjoint D) (hDJ : ∀ v : H, D (J v) = ε' • J (D v)) (x y : fixedSubspace Γ) :
    chiralFermionicBilinForm J Γ D y x = (ε * ε' : ℂ) * chiralFermionicBilinForm J Γ D x y :=
  fermionicBilin_symm hε hε' hJJ hD hDJ x y

/-- Chirality restriction to `H⁺ = fixedSubspace Γ` preserves antisymmetry when `ε * ε' = -1`. -/
theorem chiralFermionicBilinForm_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H) {D : H →L[ℂ] H}
    {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hDJ : ∀ v : H, D (J v) = ε' • J (D v)) (x y : fixedSubspace Γ) :
    chiralFermionicBilinForm J Γ D y x = -chiralFermionicBilinForm J Γ D x y :=
  fermionicBilin_antisymm hε hε' hprod hJJ hD hDJ x y

/-- Unbounded chirality restriction to `D.domain ⊓ fixedSubspace Γ` preserves KO-sign symmetry. -/
theorem domainChiralFermionicBilinForm_symm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H)
    {D : H →ₗ.[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (x y : ↥(D.domain ⊓ fixedSubspace Γ)) :
    domainChiralFermionicBilinForm J Γ D y x =
      (ε * ε' : ℂ) * domainChiralFermionicBilinForm J Γ D x y :=
  domainFermionicBilin_symm hε hε' hJJ hD hdom hDJ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- Unbounded chirality restriction to `D.domain ⊓ fixedSubspace Γ` preserves antisymmetry when
`ε * ε' = -1`. -/
theorem domainChiralFermionicBilinForm_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H)
    {D : H →ₗ.[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (x y : ↥(D.domain ⊓ fixedSubspace Γ)) :
    domainChiralFermionicBilinForm J Γ D y x = -domainChiralFermionicBilinForm J Γ D x y :=
  domainFermionicBilin_antisymm hε hε' hprod hJJ hD hdom hDJ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- Restriction of `domainFermionicBilinForm` to any `Γ`-eigenspace preserves KO-sign symmetry. -/
theorem domainEigenspaceFermionicBilinForm_symm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H) (μ : ℂ)
    {D : H →ₗ.[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (x y : ↥(D.domain ⊓ LinearMap.ker ((Γ : H →ₗ[ℂ] H) - μ • 1))) :
    domainEigenspaceFermionicBilinForm J Γ μ D y x =
      (ε * ε' : ℂ) * domainEigenspaceFermionicBilinForm J Γ μ D x y :=
  domainFermionicBilin_symm hε hε' hJJ hD hdom hDJ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- Restriction of `domainFermionicBilinForm` to any `Γ`-eigenspace preserves antisymmetry when
`ε * ε' = -1`. -/
theorem domainEigenspaceFermionicBilinForm_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} (Γ : H →L[ℂ] H) (μ : ℂ)
    {D : H →ₗ.[ℂ] H} {ε ε' : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (x y : ↥(D.domain ⊓ LinearMap.ker ((Γ : H →ₗ[ℂ] H) - μ • 1))) :
    domainEigenspaceFermionicBilinForm J Γ μ D y x =
      -domainEigenspaceFermionicBilinForm J Γ μ D x y :=
  domainFermionicBilin_antisymm hε hε' hprod hJJ hD hdom hDJ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩

/-- **Twisted-to-untwisted reduction on `H_R`**: if `IsSelfAdjoint R`,
`∀ v, R (J v) = s • J (R v)`, and `R x = x`, then
`domainTwistedFermionicBilin J R D x y = (s : ℂ) * domainFermionicBilin J D x y`. -/
theorem domainTwistedFermionicBilin_eq_smul_domainFermionicBilin_of_fixed
    {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H} {D : H →ₗ.[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    {x : D.domain} (hx : R x = x) (y : D.domain) :
    domainTwistedFermionicBilin J R D x y = (s : ℂ) * domainFermionicBilin J D x y := by
  rw [domainTwistedFermionicBilin_apply, domainFermionicBilin_apply,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hR.star_eq,
    hRJ (x : H), hx, ← Int.cast_smul_eq_zsmul ℂ, inner_smul_left, map_intCast]

/-- **Twisted KO-sign symmetry on `H_R`**: under `IsSelfAdjoint R`, `R (J v) = s • J (R v)`, and
`R x = x`, `R y = y`, the twisted fermionic pairing satisfies
`domainTwistedFermionicBilin J R D y x = (ε * ε' : ℂ) * domainTwistedFermionicBilin J R D x y`. -/
theorem domainTwistedFermionicBilin_symm_of_fixed {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H}
    {D : H →ₗ.[ℂ] H} {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    {x y : D.domain} (hx : R x = x) (hy : R y = y) :
    domainTwistedFermionicBilin J R D y x =
      (ε * ε' : ℂ) * domainTwistedFermionicBilin J R D x y := by
  rw [domainTwistedFermionicBilin_eq_smul_domainFermionicBilin_of_fixed hR hRJ hy x,
    domainTwistedFermionicBilin_eq_smul_domainFermionicBilin_of_fixed hR hRJ hx y,
    domainFermionicBilin_symm hε hε' hJJ hD hdom hDJ x y]
  ring

/-- Antisymmetry of `domainTwistedFermionicBilin J R D` on `H_R` when `ε * ε' = -1`. -/
theorem domainTwistedFermionicBilin_antisymm_of_fixed {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H}
    {D : H →ₗ.[ℂ] H} {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    {x y : D.domain} (hx : R x = x) (hy : R y = y) :
    domainTwistedFermionicBilin J R D y x = -domainTwistedFermionicBilin J R D x y := by
  rw [domainTwistedFermionicBilin_symm_of_fixed hε hε' hJJ hD hdom hDJ hR hRJ hx hy,
    ← Int.cast_mul, hprod, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- Diagonal vanishing of `domainTwistedFermionicBilin J R D` on `H_R` when `ε * ε' = -1`. -/
theorem domainTwistedFermionicBilin_diag_eq_zero_of_fixed {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H}
    {D : H →ₗ.[ℂ] H} {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    {x : D.domain} (hx : R x = x) :
    domainTwistedFermionicBilin J R D x x = 0 :=
  eq_zero_of_eq_neg_complex
    (domainTwistedFermionicBilin_antisymm_of_fixed hε hε' hprod hJJ hD hdom hDJ hR hRJ hx hx)

/-- **KO-sign symmetry of `fixedTwistedFermionicBilin`** on `↥(D.domain ⊓ fixedSubspace R)`. -/
theorem fixedTwistedFermionicBilin_symm {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H} {D : H →ₗ.[ℂ] H}
    {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hJJ : ∀ v : H, J (J v) = ε • v)
    (hD : IsSelfAdjoint D) (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    (x y : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin J R D y x =
      (ε * ε' : ℂ) * fixedTwistedFermionicBilin J R D x y :=
  domainTwistedFermionicBilin_symm_of_fixed hε hε' hJJ hD hdom hDJ hR hRJ
    ((mem_fixedSubspace_iff R x.1).mp x.2.2) ((mem_fixedSubspace_iff R y.1).mp y.2.2)

/-- Antisymmetry of `fixedTwistedFermionicBilin` on `↥(D.domain ⊓ fixedSubspace R)` when
`ε * ε' = -1`. -/
theorem fixedTwistedFermionicBilin_antisymm {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H} {D : H →ₗ.[ℂ] H}
    {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    (x y : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin J R D y x = -fixedTwistedFermionicBilin J R D x y :=
  domainTwistedFermionicBilin_antisymm_of_fixed hε hε' hprod hJJ hD hdom hDJ hR hRJ
    ((mem_fixedSubspace_iff R x.1).mp x.2.2) ((mem_fixedSubspace_iff R y.1).mp y.2.2)

/-- Diagonal vanishing of `fixedTwistedFermionicBilin` when `ε * ε' = -1`. -/
theorem fixedTwistedFermionicBilin_diag_eq_zero {J : H ≃ₗᵢ⋆[ℂ] H} {R : H →L[ℂ] H}
    {D : H →ₗ.[ℂ] H} {ε ε' s : ℤ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hprod : ε * ε' = -1)
    (hJJ : ∀ v : H, J (J v) = ε • v) (hD : IsSelfAdjoint D)
    (hdom : ∀ v : D.domain, J v ∈ D.domain)
    (hDJ : ∀ v : D.domain, D ⟨J v, hdom v⟩ = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    (x : ↥(D.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin J R D x x = 0 :=
  eq_zero_of_eq_neg_complex
    (fixedTwistedFermionicBilin_antisymm hε hε' hprod hJJ hD hdom hDJ hR hRJ x x)

/-- Bounded twisted KO-sign symmetry on `fixedSubspace R`. -/
theorem twistedFermionicBilin_symm_of_fixed {J : H ≃ₗᵢ⋆[ℂ] H} {R D : H →L[ℂ] H} {ε ε' s : ℤ}
    (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (hJJ : ∀ v : H, J (J v) = ε • v)
    (hD : IsSelfAdjoint D) (hDJ : ∀ v : H, D (J v) = ε' • J (D v))
    (hR : IsSelfAdjoint R) (hRJ : ∀ v : H, R (J v) = s • J (R v))
    {x y : H} (hx : R x = x) (hy : R y = y) :
    twistedFermionicBilin J R D y x = (ε * ε' : ℂ) * twistedFermionicBilin J R D x y :=
  domainTwistedFermionicBilin_symm_of_fixed (D := (D : H →ₗ[ℂ] H).toPMap ⊤) hε hε' hJJ
    (LinearPMap.isSelfAdjoint_toPMap_top hD) (fun _ ↦ Submodule.mem_top)
    (fun ⟨v, _⟩ ↦ hDJ v) hR hRJ (x := ⟨x, Submodule.mem_top⟩) (y := ⟨y, Submodule.mem_top⟩)
    hx hy

/-- Specialization of `fixedTwistedFermionicBilin_symm` to `T.dirac` under a weak twisted real
structure `R_real : T.WeakTwistedRealStructure ε ε'`. -/
theorem TwistedSpectralTriple.WeakTwistedRealStructure.fixedTwistedFermionicBilin_symm
    {𝕜 A : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A] [Star A]
    [Module 𝕜 (H →L[ℂ] H)] {T : TwistedSpectralTriple 𝕜 A H} {ε ε' s : ℤ}
    (R_real : T.WeakTwistedRealStructure ε ε') {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hRJ : ∀ v : H, R (R_real.conj v) = s • R_real.conj (R v))
    (x y : ↥(T.dirac.domain ⊓ fixedSubspace R)) :
    fixedTwistedFermionicBilin R_real.conj R T.dirac y x =
      (ε * ε' : ℂ) * fixedTwistedFermionicBilin R_real.conj R T.dirac x y :=
  NoncommutativeGeometry.fixedTwistedFermionicBilin_symm R_real.eps_sq R_real.epsPrime_sq
    R_real.conj_conj T.isSelfAdjoint_dirac R_real.conj_mem_domain R_real.dirac_conj hR hRJ x y

end KOSignSymmetry

section TwistedGaugeInvariance
section WeakInvolutive
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
  [InvolutiveStar A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module 𝕜 (H →L[ℂ] H)] {T : TwistedSpectralTriple 𝕜 A H} {ε ε' : ℤ}

private theorem apply_twistAdUnitary_of_selfAdjoint
    (R_real : T.WeakTwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    (u : A) (z : H) :
    (R : H →L[ℂ] H) (R_real.twistAdUnitary u z) =
      R_real.adUnitary u ((R : H →L[ℂ] H) z) := by
  have hsymm : R.symm = R := (isSelfAdjoint_coe_iff_symm_eq R).mp hR
  have hRR : (R : H →L[ℂ] H) * (R : H →L[ℂ] H) = 1 :=
    (isSelfAdjoint_coe_iff_mul_self_eq_one R).mp hR
  rw [← innerTwist_adUnitary R_real himpl hs u, innerTwist_apply, hsymm]
  exact congrArg (fun L : H →L[ℂ] H ↦ L (R_real.adUnitary u ((R : H →L[ℂ] H) z))) hRR

/-- **Bounded twisted gauge covariance (general form)**: for any `O : H →L[ℂ] H` and `u : A`,
`twistedFermionicBilin R_real.conj R (R_real.twistAdUnitary u * O * R_real.adUnitary (star u)) x y`
equals
`twistedFermionicBilin R_real.conj R O (R_real.adUnitary (star u) x) (R_real.adUnitary (star u) y)`.
-/
theorem twistedFermionicBilin_twistAdUnitary_mul_adUnitary_star
    (R_real : T.WeakTwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    (O : H →L[ℂ] H) (u : A) (x y : H) :
    twistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.twistAdUnitary u * O * R_real.adUnitary (star u)) x y =
      twistedFermionicBilin R_real.conj (R : H →L[ℂ] H) O
        (R_real.adUnitary (star u) x) (R_real.adUnitary (star u) y) := by
  rw [twistedFermionicBilin_apply, twistedFermionicBilin_apply,
    mul_apply_eq_comp, mul_apply_eq_comp,
    apply_twistAdUnitary_of_selfAdjoint R_real hR himpl hs u,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    R_real.star_adUnitary, R_real.conj_adUnitary_apply]

/-- **Bounded twisted gauge invariance**: when `T.rep (star u) * T.rep u = 1`,
`twistedFermionicBilin` is invariant under simultaneous twisted gauge transformation of `O`
and `Ad(u)` transformation of the spinors `(x, y)`. -/
theorem twistedFermionicBilin_twistAdUnitary_conj
    (R_real : T.WeakTwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    (O : H →L[ℂ] H) {u : A} (hu2 : T.rep (star u) * T.rep u = 1) (x y : H) :
    twistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.twistAdUnitary u * O * R_real.adUnitary (star u))
        (R_real.adUnitary u x) (R_real.adUnitary u y) =
      twistedFermionicBilin R_real.conj (R : H →L[ℂ] H) O x y := by
  rw [twistedFermionicBilin_twistAdUnitary_mul_adUnitary_star R_real hR himpl hs]
  have hleft : R_real.adUnitary (star u) (R_real.adUnitary u x) = x := by
    rw [← mul_apply_eq_comp, R_real.star_mul_adUnitary hu2, one_apply_eq_self]
  have hright : R_real.adUnitary (star u) (R_real.adUnitary u y) = y := by
    rw [← mul_apply_eq_comp, R_real.star_mul_adUnitary hu2, one_apply_eq_self]
  rw [hleft, hright]

end WeakInvolutive

section UnboundedFluctuated
variable {𝕜 A H : Type*} [CommSemiring 𝕜] [NonUnitalSemiring A] [Module 𝕜 A]
  [InvolutiveStar A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module 𝕜 (H →L[ℂ] H)] [SMulCommClass 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)]
  [IsScalarTower 𝕜 (H →L[ℂ] H) (H →L[ℂ] H)] {T : TwistedSpectralTriple 𝕜 A H} {ε ε' : ℤ}

/-- **Unbounded twisted gauge invariance (potential form)**: for any twisted one-form
`Aρ ∈ T.twistedOneForms` and unitary `u` with `T.rep u * T.rep (star u) = 1`, passing to
`T.gaugeTransformOneForm u Aρ` equals transforming the spinors by `R_real.adUnitary (star u)`. -/
theorem domainTwistedFermionicBilin_vadd_fluctuatePotential
    (R_real : T.TwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) {u : A}
    (hu : T.rep u * T.rep (star u) = 1) (x y : T.dirac.domain) :
    domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        ((R_real.fluctuatePotential (T.gaugeTransformOneForm u Aρ) : H →ₗ[ℂ] H) +ᵥ T.dirac) x y =
      domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        ((R_real.fluctuatePotential Aρ : H →ₗ[ℂ] H) +ᵥ T.dirac)
        ⟨R_real.adUnitary (star u) x, R_real.adUnitary_mem_domain (star u) x⟩
        ⟨R_real.adUnitary (star u) y, R_real.adUnitary_mem_domain (star u) y⟩ := by
  have hρu : T.rep (T.twist u) * T.rep (T.twist (star u)) = 1 := by
    rw [← himpl u, ← himpl (star u), ← innerTwist_mul, hu, innerTwist_one]
  rw [domainTwistedFermionicBilin_apply, domainTwistedFermionicBilin_apply,
    ← R_real.twistAdUnitary_vadd_fluctuatePotential hAω hu hρu y,
    apply_twistAdUnitary_of_selfAdjoint R_real.toWeakTwistedRealStructure hR himpl hs u,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    R_real.star_adUnitary, R_real.conj_adUnitary_apply]

/-- **Unbounded twisted gauge invariance (fluctuated Dirac form)**: under
`T.TwistedRealStructure ε ε'`, for self-adjoint `Aρ ∈ T.twistedOneForms` whose gauge transform
is self-adjoint, `domainTwistedFermionicBilin` of the gauge-transformed fluctuated Dirac operator
matches that of `R_real.fluctuateDirac Aρ hA` at `(Ad(u^*) x, Ad(u^*) y)`. -/
theorem domainTwistedFermionicBilin_fluctuateDirac
    (R_real : T.TwistedRealStructure ε ε') {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A, innerTwist R (T.rep a) = T.rep (T.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T.twistedOneForms) (hA : IsSelfAdjoint Aρ) {u : A}
    (hu : T.rep u * T.rep (star u) = 1)
    (hAu : IsSelfAdjoint (T.gaugeTransformOneForm u Aρ)) (x y : T.dirac.domain) :
    domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.fluctuateDirac (T.gaugeTransformOneForm u Aρ) hAu).dirac x y =
      domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.fluctuateDirac Aρ hA).dirac
        ⟨R_real.adUnitary (star u) x, R_real.adUnitary_mem_domain (star u) x⟩
        ⟨R_real.adUnitary (star u) y, R_real.adUnitary_mem_domain (star u) y⟩ := by
  simpa only [TwistedSpectralTriple.WeakTwistedRealStructure.fluctuateDirac_dirac] using
    domainTwistedFermionicBilin_vadd_fluctuatePotential R_real hR himpl hs hAω hu x y

/-- Unital specialization of `domainTwistedFermionicBilin_fluctuateDirac` when `T.rep 1 = 1` and
`u * star u = 1`. -/
theorem domainTwistedFermionicBilin_fluctuateDirac_of_unitary {A' : Type*} [Semiring A']
    [Module 𝕜 A'] [StarRing A'] {T' : TwistedSpectralTriple 𝕜 A' H}
    (R_real : T'.TwistedRealStructure ε ε') (h1 : T'.rep 1 = 1) {R : H ≃ₗᵢ[ℂ] H} {s : ℤ}
    (hR : IsSelfAdjoint (R : H →L[ℂ] H))
    (himpl : ∀ a : A', innerTwist R (T'.rep a) = T'.rep (T'.twist a))
    (hs : s ^ 2 = 1 ∧ ∀ x : H, R (R_real.conj x) = s • R_real.conj (R x))
    {Aρ : H →L[ℂ] H} (hAω : Aρ ∈ T'.twistedOneForms) (hA : IsSelfAdjoint Aρ) {u : A'}
    (hu : u * star u = 1) (hAu : IsSelfAdjoint (T'.gaugeTransformOneForm u Aρ))
    (x y : T'.dirac.domain) :
    domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.fluctuateDirac (T'.gaugeTransformOneForm u Aρ) hAu).dirac x y =
      domainTwistedFermionicBilin R_real.conj (R : H →L[ℂ] H)
        (R_real.fluctuateDirac Aρ hA).dirac
        ⟨R_real.adUnitary (star u) x, R_real.adUnitary_mem_domain (star u) x⟩
        ⟨R_real.adUnitary (star u) y, R_real.adUnitary_mem_domain (star u) y⟩ :=
  domainTwistedFermionicBilin_fluctuateDirac R_real hR himpl hs hAω hA
    (by rw [← map_mul T'.rep, hu, h1]) hAu x y

end UnboundedFluctuated
end TwistedGaugeInvariance

section GrassmannExtension

/-- **Grassmann / exterior-algebra extension** of a `ℂ`-bilinear form `B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ`
along a frame `e : ι → E` evaluated on Grassmann spinors `θ₁, θ₂ : ι → ExteriorAlgebra ℂ V`:
`∑ i, ∑ j, B (e i) (e j) • (θ₁ i * θ₂ j)`. -/
def grassmannExtend {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid E] [Module ℂ E] (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (e : ι → E)
    (θ₁ θ₂ : ι → ExteriorAlgebra ℂ V) : ExteriorAlgebra ℂ V :=
  ∑ i, ∑ j, B (e i) (e j) • (θ₁ i * θ₂ j)

/-- Definitional formula for `grassmannExtend`. -/
theorem grassmannExtend_def {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid E] [Module ℂ E] (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (e : ι → E)
    (θ₁ θ₂ : ι → ExteriorAlgebra ℂ V) :
    grassmannExtend B e θ₁ θ₂ = ∑ i, ∑ j, B (e i) (e j) • (θ₁ i * θ₂ j) := by rfl

/-- Left additivity of `grassmannExtend`. -/
theorem grassmannExtend_add_left {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid E] [Module ℂ E] (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (e : ι → E)
    (θ₁ θ₁' θ₂ : ι → ExteriorAlgebra ℂ V) :
    grassmannExtend B e (θ₁ + θ₁') θ₂ =
      grassmannExtend B e θ₁ θ₂ + grassmannExtend B e θ₁' θ₂ := by
  simp [grassmannExtend_def, add_mul, smul_add, Finset.sum_add_distrib]

/-- Right additivity of `grassmannExtend`. -/
theorem grassmannExtend_add_right {ι V E : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid E] [Module ℂ E] (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (e : ι → E)
    (θ₁ θ₂ θ₂' : ι → ExteriorAlgebra ℂ V) :
    grassmannExtend B e θ₁ (θ₂ + θ₂') =
      grassmannExtend B e θ₁ θ₂ + grassmannExtend B e θ₁ θ₂' := by
  simp [grassmannExtend_def, mul_add, smul_add, Finset.sum_add_distrib]

/-- **Vanishing for symmetric bilinear forms**: if `∀ x y, B y x = B x y` and
`θ i = ExteriorAlgebra.ι ℂ (v i)`, then `grassmannExtend B e θ θ = 0`. -/
theorem grassmannExtend_eq_zero_of_symm {ι V E : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℂ V] [AddCommMonoid E] [Module ℂ E] {B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ}
    (hB : ∀ x y : E, B y x = B x y) (e : ι → E) {v : ι → V}
    (θ : ι → ExteriorAlgebra ℂ V) (hθ : ∀ i, θ i = ExteriorAlgebra.ι ℂ (v i)) :
    grassmannExtend B e θ θ = 0 := by
  let S : ExteriorAlgebra ℂ V := grassmannExtend B e θ θ
  have hswap : S = -S := by
    calc S = ∑ j : ι, ∑ i : ι, B (e i) (e j) • (θ i * θ j) := by
          rw [show S = grassmannExtend B e θ θ from rfl, grassmannExtend_def, Finset.sum_comm]
      _ = ∑ j : ι, ∑ i : ι, -(B (e j) (e i) • (θ j * θ i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hB (e j) (e i), hθ i, hθ j, eq_neg_iff_add_eq_zero.mpr
            (ExteriorAlgebra.ι_add_mul_swap (v i) (v j)), smul_neg]
      _ = -S := by simp [S, grassmannExtend_def, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • S = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hswap]
    exact add_neg_cancel S
  have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_zero] at hinv

private theorem sum_diag_zero_of_swap_eq {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommMonoid M] (f : ι → ι → M) (hdiag : ∀ i, f i i = 0)
    (hsym : ∀ i j, f j i = f i j) :
    ∑ i : ι, ∑ j : ι, f i j =
      (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), f i j) +
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), f i j) := by
  have hsplit : ∀ i : ι, ∑ j : ι, f i j =
      (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
        (∑ j ∈ Finset.univ.filter (· < i), f i j) := fun i ↦ by
    have hlt_le : ∑ j : ι, f i j =
        (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ ¬i < j), f i j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·) (f i)).symm
    have hrem : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬i < j), f i j =
        ∑ j ∈ Finset.univ.filter (· < i), f i j := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun j ↦ ¬i < j)) (· = i) (f i)).symm
      have heq0 : ∑ j ∈ (Finset.univ.filter (fun j ↦ ¬i < j)).filter (· = i), f i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_filter] at hj; rw [hj.2, hdiag]
      have hflt : (Finset.univ.filter (fun j ↦ ¬i < j)).filter (fun j ↦ ¬j = i) =
          Finset.univ.filter (· < i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩
      rw [heq0, zero_add, hflt] at h1
      exact h1
    rw [hlt_le, hrem]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  calc ∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i), f i j
      = ∑ i : ι, ∑ j : ι, if j < i then f i j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ j : ι, ∑ i : ι, if j < i then f j i else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [hsym]
    _ = ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]

/-- **Upper-triangular doubling for antisymmetric forms**: if `∀ x y, B y x = -B x y` and
`θ i = ExteriorAlgebra.ι ℂ (v i)`, then `grassmannExtend B e θ θ` equals
`(2 : ℂ) • ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), B (e i) (e j) • (θ i * θ j)`. -/
theorem grassmannExtend_antisymm_eq_two_sum {ι V E : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommGroup V] [Module ℂ V] [AddCommMonoid E] [Module ℂ E] {B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ}
    (hB : ∀ x y : E, B y x = -B x y) (e : ι → E) {v : ι → V}
    (θ : ι → ExteriorAlgebra ℂ V) (hθ : ∀ i, θ i = ExteriorAlgebra.ι ℂ (v i)) :
    grassmannExtend B e θ θ =
      (2 : ℂ) • ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), B (e i) (e j) • (θ i * θ j) := by
  have hdiag : ∀ i : ι, B (e i) (e i) • (θ i * θ i) = 0 := fun i ↦ by
    rw [hθ i, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have hsym : ∀ i j : ι, B (e j) (e i) • (θ j * θ i) = B (e i) (e j) • (θ i * θ j) := fun i j ↦ by
    rw [hB (e i) (e j), hθ i, hθ j, eq_neg_iff_add_eq_zero.mpr
      (ExteriorAlgebra.ι_add_mul_swap (v j) (v i)), neg_smul, smul_neg, neg_neg]
  rw [grassmannExtend_def, sum_diag_zero_of_swap_eq _ hdiag hsym, ← two_smul ℂ]

/-- **Non-degeneracy of Grassmann extension for alternating forms**: if `∀ x y, B y x = -B x y`,
`v : ι → V` is `ℂ`-linearly independent, `i₀ ≠ j₀`, and `B (e i₀) (e j₀) ≠ 0`, then
`grassmannExtend B e θ θ ≠ 0`. -/
theorem grassmannExtend_nondegenerate_witness {ι V E : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℂ V] [AddCommMonoid E] [Module ℂ E] {B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ}
    (hB : ∀ x y : E, B y x = -B x y) (e : ι → E) {v : ι → V}
    (hv : LinearIndependent ℂ v) (θ : ι → ExteriorAlgebra ℂ V)
    (hθ : ∀ i, θ i = ExteriorAlgebra.ι ℂ (v i)) {i₀ j₀ : ι} (hij : i₀ ≠ j₀)
    (hnonzero : B (e i₀) (e j₀) ≠ 0) :
    grassmannExtend B e θ θ ≠ 0 := by
  classical
  let b := Module.Basis.sumExtend hv
  let φ₀ : Module.Dual ℂ V := b.coord (Sum.inl i₀)
  let φ₁ : Module.Dual ℂ V := b.coord (Sum.inl j₀)
  have hφ₀ (i : ι) : φ₀ (v i) = if i = i₀ then 1 else 0 := by
    rw [← Module.Basis.sumExtend_apply_inl hv i]
    change b.coord (Sum.inl i₀) (b (Sum.inl i)) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hφ₁ (i : ι) : φ₁ (v i) = if i = j₀ then 1 else 0 := by
    rw [← Module.Basis.sumExtend_apply_inl hv i]
    change b.coord (Sum.inl j₀) (b (Sum.inl i)) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hcontract_pair (i j : ι) :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) φ₀
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) φ₁ (θ i * θ j)) =
        (φ₁ (v i) * φ₀ (v j) - φ₁ (v j) * φ₀ (v i)) • (1 : ExteriorAlgebra ℂ V) := by
    rw [hθ i, hθ j, CliffordAlgebra.contractLeft_ι_mul]
    have hιj : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) φ₁
        (ExteriorAlgebra.ι ℂ (v j)) = φ₁ (v j) • (1 : ExteriorAlgebra ℂ V) := by
      rw [CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
    rw [hιj, mul_smul_comm, mul_one, map_sub, map_smul, map_smul,
      CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_smul, smul_smul, ← sub_smul]
  have htotal :
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) φ₀
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) φ₁
            (grassmannExtend B e θ θ)) =
        algebraMap ℂ (ExteriorAlgebra ℂ V) (-2 * B (e i₀) (e j₀)) := by
    rw [grassmannExtend_def, map_sum, map_sum]
    simp_rw [map_sum, map_smul, hcontract_pair, smul_smul, ← Finset.sum_smul]
    rw [Algebra.algebraMap_eq_smul_one]
    congr 1
    have hterm (i j : ι) :
        B (e i) (e j) * (φ₁ (v i) * φ₀ (v j) - φ₁ (v j) * φ₀ (v i)) =
          (if i = j₀ ∧ j = i₀ then B (e j₀) (e i₀) else 0) -
            (if i = i₀ ∧ j = j₀ then B (e i₀) (e j₀) else 0) := by
      rw [hφ₀ i, hφ₀ j, hφ₁ i, hφ₁ j]
      by_cases hi1 : i = i₀ <;> by_cases hi2 : i = j₀ <;>
        by_cases hj1 : j = i₀ <;> by_cases hj2 : j = j₀ <;>
        simp [hi1, hi2, hj1, hj2, hij, hij.symm]
    have hsum_pair (a b : ι) (c : ℂ) :
        (∑ i : ι, ∑ j : ι, if i = a ∧ j = b then c else 0) = c := by
      rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ a)).elim)]
      rw [Finset.sum_eq_single b
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj)
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp
    simp_rw [hterm, Finset.sum_sub_distrib, hsum_pair]
    rw [hB (e i₀) (e j₀)]
    ring
  intro hzero
  rw [hzero, map_zero, map_zero, eq_comm, ExteriorAlgebra.algebraMap_eq_zero_iff] at htotal
  exact mul_ne_zero (by norm_num) hnonzero htotal

/-- Specialization of `grassmannExtend_nondegenerate_witness` to the canonical Grassmann
generators `θ i = ExteriorAlgebra.ι ℂ (Pi.single i 1)` on `ExteriorAlgebra ℂ (ι → ℂ)`. -/
theorem grassmannExtend_nondegenerate_pi_single {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℂ E] {B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ}
    (hB : ∀ x y : E, B y x = -B x y) (e : ι → E) {i₀ j₀ : ι} (hij : i₀ ≠ j₀)
    (hnonzero : B (e i₀) (e j₀) ≠ 0) :
    grassmannExtend B e (fun i ↦ ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ)))
      (fun i ↦ ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))) ≠ 0 :=
  grassmannExtend_nondegenerate_witness hB e (Pi.linearIndependent_single_one ι ℂ)
    (fun i ↦ ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))) (fun _ ↦ rfl) hij hnonzero

end GrassmannExtension

section SharpnessWitnesses
open TauCeti

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private def toE2CLM : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] E2 →L[ℂ] E2 := Matrix.toEuclideanCLM

private theorem toE2CLM_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : E2) (i : Fin 2) :
    (toE2CLM M v) i = ∑ j : Fin 2, M i j * v j := by
  rw [toE2CLM, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem conj_toE2CLM_of_real (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j, (M i j).im = 0) (w : E2) :
    (WithLp.toLp 2 fun k ↦ starRingEnd ℂ ((toE2CLM M w) k)) =
      toE2CLM M (WithLp.toLp 2 fun k ↦ starRingEnd ℂ (w k)) := by
  ext k
  change starRingEnd ℂ ((toE2CLM M w) k) =
    (toE2CLM M (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (w j))) k
  simp only [toE2CLM_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hreal : starRingEnd ℂ (M k j) = M k j := Complex.ext rfl (by simp [hM k j])
  rw [hreal]

private def conjE2 (O : Matrix (Fin 2) (Fin 2) ℂ) (hO_real : ∀ i j, (O i j).im = 0)
    (hO_herm : O.IsHermitian) (hO_sq : O * O = 1) : E2 ≃ₗᵢ⋆[ℂ] E2 where
  toFun v := toE2CLM O (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i))
  invFun v := toE2CLM O (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i))
  left_inv v := by
    ext i
    change (toE2CLM O (WithLp.toLp 2 fun k ↦
      starRingEnd ℂ ((toE2CLM O (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v j))) k))) i = v i
    rw [conj_toE2CLM_of_real O hO_real]
    have hcc : (WithLp.toLp 2 fun k ↦ starRingEnd ℂ ((WithLp.toLp 2 fun j ↦
        starRingEnd ℂ (v j)) k)) = v := by
      ext k; simp
    rw [hcc]
    change ((toE2CLM O * toE2CLM O) v) i = v i
    rw [← map_mul, hO_sq, map_one]; rfl
  right_inv v := by
    ext i
    change (toE2CLM O (WithLp.toLp 2 fun k ↦
      starRingEnd ℂ ((toE2CLM O (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v j))) k))) i = v i
    rw [conj_toE2CLM_of_real O hO_real]
    have hcc : (WithLp.toLp 2 fun k ↦ starRingEnd ℂ ((WithLp.toLp 2 fun j ↦
        starRingEnd ℂ (v j)) k)) = v := by
      ext k; simp
    rw [hcc]
    change ((toE2CLM O * toE2CLM O) v) i = v i
    rw [← map_mul, hO_sq, map_one]; rfl
  map_add' x y := by
    have hadd : (WithLp.toLp 2 fun i ↦ starRingEnd ℂ ((x + y) i)) =
        (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i)) +
          (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (y i)) := by ext i; simp
    rw [hadd, map_add]
  map_smul' c x := by
    have hsm : (WithLp.toLp 2 fun i ↦ starRingEnd ℂ ((c • x) i)) =
        starRingEnd ℂ c • (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (x i)) := by ext i; simp
    rw [hsm, map_smul]
  norm_map' v := by
    have hU : toE2CLM O ∈ unitary (E2 →L[ℂ] E2) := by
      rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose,
        hO_herm.eq, hO_sq, map_one]
      exact ⟨rfl, rfl⟩
    change ‖toE2CLM O (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i))‖ = ‖v‖
    rw [show toE2CLM O (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i)) =
        ((⟨toE2CLM O, hU⟩ : unitary (E2 →L[ℂ] E2)) : E2 →L[ℂ] E2)
          (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i)) from rfl, Unitary.norm_map]
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, norm_conj]

private theorem conjE2_apply (O : Matrix (Fin 2) (Fin 2) ℂ) (hO_real : ∀ i j, (O i j).im = 0)
    (hO_herm : O.IsHermitian) (hO_sq : O * O = 1) (v : E2) (i : Fin 2) :
    conjE2 O hO_real hO_herm hO_sq v i =
      ∑ j : Fin 2, O i j * starRingEnd ℂ (v j) := by
  change (toE2CLM O (WithLp.toLp 2 fun j ↦ starRingEnd ℂ (v j))) i = _
  rw [toE2CLM_apply]

/-- **Witness 1 (Failure of antisymmetry off `H_R`)**: on `EuclideanSpace ℂ (Fin 2)` with
`R = σ_z = pauli ![0, 0, 1]` (`R^* = R`, `R^2 = 1`), `J` of sign `ε = +1`, and self-adjoint `D`
satisfying `D J = -J D` (`ε' = -1`, so `ε * ε' = -1`) and `R D ≠ ± D R`, `twistedFermionicBilin`
is not antisymmetric on `H` (indeed `twistedFermionicBilin J R D x x ≠ 0` at a concrete `x`). -/
theorem exists_twistedFermionicBilin_not_antisymm_fin_two :
    ∃ (J : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2))
      (R D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (ε ε' : ℤ),
      ε ^ 2 = 1 ∧ ε' ^ 2 = 1 ∧ ε * ε' = -1 ∧
      (∀ x, J (J x) = ε • x) ∧ IsSelfAdjoint D ∧ (∀ x, D (J x) = ε' • J (D x)) ∧
      IsSelfAdjoint R ∧ R * R = 1 ∧
      R * D ≠ D * R ∧ R * D ≠ -(D * R) ∧
      ∃ x y : EuclideanSpace ℂ (Fin 2),
        twistedFermionicBilin J R D y x ≠ -twistedFermionicBilin J R D x y := by
  let O_vec : Fin 3 → ℝ := ![4 / 5, 0, 3 / 5]
  let D_vec : Fin 3 → ℝ := ![-3 / 5, 0, 4 / 5]
  let O_mat : Matrix (Fin 2) (Fin 2) ℂ := pauli O_vec
  let D_mat : Matrix (Fin 2) (Fin 2) ℂ := pauli D_vec
  let R_mat : Matrix (Fin 2) (Fin 2) ℂ := pauli ![0, 0, 1]
  have hO_real : ∀ i j, (O_mat i j).im = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [O_mat, pauli_apply, O_vec]
  have hD_real : ∀ i j, (D_mat i j).im = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [D_mat, pauli_apply, D_vec]
  have hO_herm : O_mat.IsHermitian := isHermitian_pauli O_vec
  have hO_sq : O_mat * O_mat = 1 := by
    rw [show O_mat = pauli O_vec from rfl, pauli_mul_self]
    have hdot : O_vec ⬝ᵥ O_vec = 1 := by simp [dotProduct, Fin.sum_univ_three, O_vec]; norm_num
    rw [hdot]; simp
  let J := conjE2 O_mat hO_real hO_herm hO_sq
  let D : E2 →L[ℂ] E2 := toE2CLM D_mat
  let R : E2 →L[ℂ] E2 := toE2CLM R_mat
  have hD_sa : IsSelfAdjoint D := IsSelfAdjoint.map toE2CLM (isHermitian_pauli D_vec)
  have hR_sa : IsSelfAdjoint R := IsSelfAdjoint.map toE2CLM (isHermitian_pauli ![0, 0, 1])
  have hR_sq : R * R = 1 := by
    rw [show R = toE2CLM R_mat from rfl, ← map_mul, show R_mat = pauli ![0, 0, 1] from rfl,
      pauli_mul_self]
    simp [dotProduct, Fin.sum_univ_three]
  have hJJ : ∀ x : E2, J (J x) = (1 : ℤ) • x := fun x ↦ by
    rw [one_zsmul]; exact J.left_inv x
  have hDJ : ∀ x : E2, D (J x) = (-1 : ℤ) • J (D x) := fun x ↦ by
    let w : E2 := WithLp.toLp 2 fun k ↦ starRingEnd ℂ (x k)
    have hL : D (J x) = (toE2CLM (D_mat * O_mat)) w := by
      rw [map_mul]; rfl
    have hR' : (-1 : ℤ) • J (D x) = -(toE2CLM (O_mat * D_mat)) w := by
      rw [neg_one_zsmul, map_mul]
      change -(toE2CLM O_mat (WithLp.toLp 2 fun k ↦ starRingEnd ℂ ((toE2CLM D_mat x) k))) = _
      rw [conj_toE2CLM_of_real D_mat hD_real x]; rfl
    have hDO : D_mat * O_mat = -(O_mat * D_mat) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [D_mat, O_mat, pauli_apply, D_vec, O_vec, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    rw [hL, hR', hDO, map_neg, neg_apply]
  have hRD_ne : R * D ≠ D * R := fun h ↦ by
    have h' : toE2CLM (R_mat * D_mat) = toE2CLM (D_mat * R_mat) := by
      simpa only [map_mul] using h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (toE2CLM.injective h')
    simp [R_mat, D_mat, pauli_apply, D_vec, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hRD_neg_ne : R * D ≠ -(D * R) := fun h ↦ by
    have h' : toE2CLM (R_mat * D_mat) = toE2CLM (-(D_mat * R_mat)) := by
      simpa only [map_mul, map_neg] using h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (toE2CLM.injective h')
    simp [R_mat, D_mat, pauli_apply, D_vec, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  have hnot_anti : twistedFermionicBilin J R D e₀ e₀ ≠ -twistedFermionicBilin J R D e₀ e₀ := by
    have hval : twistedFermionicBilin J R D e₀ e₀ = ((24 / 25 : ℝ) : ℂ) := by
      rw [twistedFermionicBilin_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, J, R, D, conjE2_apply, toE2CLM_apply, Fin.sum_univ_two,
        e₀, O_mat, D_mat, R_mat, pauli_apply, O_vec, D_vec]
      norm_num [Complex.ext_iff]
      simp only [map_ofNat]
      norm_num
    rw [hval]
    intro heq
    have hre := congrArg Complex.re heq
    norm_num at hre
  exact ⟨J, R, D, 1, -1, rfl, rfl, rfl, hJJ, hD_sa, hDJ, hR_sa, hR_sq, hRD_ne, hRD_neg_ne,
    ⟨e₀, e₀, hnot_anti⟩⟩

private abbrev E4 := EuclideanSpace ℂ (Fin 4)

private def toE4CLM : Matrix (Fin 4) (Fin 4) ℂ ≃⋆ₐ[ℂ] E4 →L[ℂ] E4 := Matrix.toEuclideanCLM

private theorem toE4CLM_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (v : E4) (i : Fin 4) :
    (toE4CLM M v) i = ∑ j : Fin 4, M i j * v j := by
  rw [toE4CLM, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private def gamma0Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private def ko24DiracMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1; 0, -1, -1, 0; 0, -1, 1, 0; 1, 0, 0, -1]

private def ko24Conj : E4 ≃ₗᵢ⋆[ℂ] E4 where
  toFun v := WithLp.toLp 2
    ![-starRingEnd ℂ (v 2), -starRingEnd ℂ (v 3), starRingEnd ℂ (v 0), starRingEnd ℂ (v 1)]
  invFun v := WithLp.toLp 2
    ![starRingEnd ℂ (v 2), starRingEnd ℂ (v 3), -starRingEnd ℂ (v 0), -starRingEnd ℂ (v 1)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' v := by
    simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_four]
    congr 1
    simp [norm_neg]
    ring

private theorem ko24Conj_apply (v : E4) (i : Fin 4) :
    ko24Conj v i =
      ![-starRingEnd ℂ (v 2), -starRingEnd ℂ (v 3), starRingEnd ℂ (v 0), starRingEnd ℂ (v 1)] i :=
  rfl

/-- **Witness 2 (Non-trivial KO-dim 2/4 witness on `EuclideanSpace ℂ (Fin 4)`)**:
With `ε = -1`, `ε' = +1`, `R = γ⁰ = diag(1, 1, -1, -1)` (`R^* = R`, `R^2 = 1`, `R J = -J R`),
and a self-adjoint Dirac operator `D` satisfying `D J = J D` and `R D ≠ ± D R`:
1. `fixedTwistedFermionicBilin J R D` is antisymmetric and **non-zero** on
   `H_R = fixedSubspace R`;
2. `twistedFermionicBilin J R D` fails antisymmetry off `H_R`. -/
theorem exists_ko_dim_two_four_twistedFermionicBilin_fin_four :
    ∃ (J : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 4))
      (R : EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4))
      (D₀ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))
      (D : EuclideanSpace ℂ (Fin 4) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 4)),
      D = (D₀ : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)).toPMap ⊤ ∧
      (∀ x, J (J x) = (-1 : ℤ) • x) ∧
      IsSelfAdjoint D ∧
      (∀ x : D.domain, J x ∈ D.domain) ∧
      (∀ (x : D.domain) (hx : J x ∈ D.domain), D ⟨J x, hx⟩ = (1 : ℤ) • J (D x)) ∧
      IsSelfAdjoint (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) ∧
      (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) *
        (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) = 1 ∧
      (∀ x, R (J x) = (-1 : ℤ) • J (R x)) ∧
      (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) * D₀ ≠
        D₀ * (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) ∧
      (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) * D₀ ≠
        -(D₀ * (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))) ∧
      (∀ x y : ↥(D.domain ⊓
          fixedSubspace (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))),
        fixedTwistedFermionicBilin J
          (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) D y x =
        -fixedTwistedFermionicBilin J
          (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) D x y) ∧
      (∃ x y : ↥(D.domain ⊓
          fixedSubspace (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))),
        fixedTwistedFermionicBilin J
          (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) D x y ≠ 0) ∧
      (∃ x : D.domain,
        domainTwistedFermionicBilin J
          (R : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) D x x ≠ 0) := by
  let R_clm : E4 →L[ℂ] E4 := toE4CLM gamma0Mat
  let D_clm : E4 →L[ℂ] E4 := toE4CLM ko24DiracMat
  have hR_herm : gamma0Mat.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0Mat]
  have hD_herm : ko24DiracMat.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ko24DiracMat]
  have hR_sa : IsSelfAdjoint R_clm := IsSelfAdjoint.map toE4CLM hR_herm
  have hD_sa : IsSelfAdjoint D_clm := IsSelfAdjoint.map toE4CLM hD_herm
  have hR_sq : R_clm * R_clm = 1 := by
    rw [show R_clm = toE4CLM gamma0Mat from rfl, ← map_mul]
    have hm : gamma0Mat * gamma0Mat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gamma0Mat, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hm, map_one]
  let R : E4 ≃ₗᵢ[ℂ] E4 := Unitary.linearIsometryEquiv ⟨R_clm, by
    rw [Unitary.mem_iff, hR_sa.star_eq, hR_sq]; exact ⟨rfl, rfl⟩⟩
  let D : E4 →ₗ.[ℂ] E4 := (D_clm : E4 →ₗ[ℂ] E4).toPMap ⊤
  have hJJ : ∀ x : E4, ko24Conj (ko24Conj x) = (-1 : ℤ) • x := fun x ↦ by
    ext i; fin_cases i <;> simp [ko24Conj]
  have hDJ : ∀ (x : D.domain) (hx : ko24Conj x ∈ D.domain),
      D ⟨ko24Conj x, hx⟩ = (1 : ℤ) • ko24Conj (D x) := fun ⟨x, _⟩ _ ↦ by
    rw [one_zsmul]
    ext i
    change (toE4CLM ko24DiracMat (ko24Conj x)) i = ko24Conj (toE4CLM ko24DiracMat x) i
    fin_cases i <;>
      simp [toE4CLM_apply, ko24Conj_apply, ko24DiracMat, Fin.sum_univ_four] <;> ring
  have hRJ : ∀ x : E4, R (ko24Conj x) = (-1 : ℤ) • ko24Conj (R x) := fun x ↦ by
    rw [neg_one_zsmul]
    ext i
    change (toE4CLM gamma0Mat (ko24Conj x)) i = -(ko24Conj (toE4CLM gamma0Mat x) i)
    fin_cases i <;> simp [toE4CLM_apply, ko24Conj_apply, gamma0Mat, Fin.sum_univ_four]
  have hR_eq : (R : E4 →L[ℂ] E4) = toE4CLM gamma0Mat := rfl
  have hRD_ne : (R : E4 →L[ℂ] E4) * D_clm ≠ D_clm * (R : E4 →L[ℂ] E4) := fun h ↦ by
    have h' : toE4CLM (gamma0Mat * ko24DiracMat) = toE4CLM (ko24DiracMat * gamma0Mat) := by
      simpa only [hR_eq, D_clm, map_mul] using h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 3) (toE4CLM.injective h')
    simp [gamma0Mat, ko24DiracMat, Matrix.mul_apply, Fin.sum_univ_four] at h03
    norm_num at h03
  have hRD_neg_ne : (R : E4 →L[ℂ] E4) * D_clm ≠ -(D_clm * (R : E4 →L[ℂ] E4)) := fun h ↦ by
    have h' : toE4CLM (gamma0Mat * ko24DiracMat) = toE4CLM (-(ko24DiracMat * gamma0Mat)) := by
      simpa only [hR_eq, D_clm, map_mul, map_neg] using h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) (toE4CLM.injective h')
    simp [gamma0Mat, ko24DiracMat, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00
  have hR_coe_sa : IsSelfAdjoint (R : E4 →L[ℂ] E4) := hR_sa
  have hanti : ∀ x y : ↥(D.domain ⊓ fixedSubspace (R : E4 →L[ℂ] E4)),
      fixedTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D y x =
        -fixedTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D x y :=
    fixedTwistedFermionicBilin_antisymm rfl rfl rfl hJJ
      (LinearPMap.isSelfAdjoint_toPMap_top hD_sa) (fun _ ↦ Submodule.mem_top)
      (fun x ↦ hDJ x Submodule.mem_top) hR_coe_sa hRJ
  let e₀ : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
  let e₁ : E4 := WithLp.toLp 2 ![0, 1, 0, 0]
  have he₀_fixed : e₀ ∈ fixedSubspace (R : E4 →L[ℂ] E4) := by
    rw [mem_fixedSubspace_iff]
    ext i
    change (toE4CLM gamma0Mat e₀) i = e₀ i
    fin_cases i <;> simp [toE4CLM_apply, Fin.sum_univ_four, e₀, gamma0Mat]
  have he₁_fixed : e₁ ∈ fixedSubspace (R : E4 →L[ℂ] E4) := by
    rw [mem_fixedSubspace_iff]
    ext i
    change (toE4CLM gamma0Mat e₁) i = e₁ i
    fin_cases i <;> simp [toE4CLM_apply, Fin.sum_univ_four, e₁, gamma0Mat]
  have hD_apply (y : D.domain) : D y = toE4CLM ko24DiracMat (y : E4) := rfl
  have hnonzero :
      fixedTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D
        ⟨e₀, Submodule.mem_top, he₀_fixed⟩ ⟨e₁, Submodule.mem_top, he₁_fixed⟩ ≠ 0 := by
    have hval : fixedTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D
        ⟨e₀, Submodule.mem_top, he₀_fixed⟩ ⟨e₁, Submodule.mem_top, he₁_fixed⟩ = 1 := by
      rw [fixedTwistedFermionicBilin_apply, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, Fin.sum_univ_four, hR_eq, hD_apply, toE4CLM_apply,
        ko24Conj_apply, e₀, e₁, gamma0Mat, ko24DiracMat]
      norm_num
    rw [hval]; exact one_ne_zero
  let u : E4 := WithLp.toLp 2 ![1, 0, 1, 0]
  have hoff : domainTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D
      ⟨u, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩ ≠ 0 := by
    have hval : domainTwistedFermionicBilin ko24Conj (R : E4 →L[ℂ] E4) D
        ⟨u, Submodule.mem_top⟩ ⟨u, Submodule.mem_top⟩ = -2 := by
      rw [domainTwistedFermionicBilin_apply, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, Fin.sum_univ_four, hR_eq, hD_apply, toE4CLM_apply,
        ko24Conj_apply, u, gamma0Mat, ko24DiracMat]
      norm_num
    rw [hval]; norm_num
  exact ⟨ko24Conj, R, D_clm, D, rfl, hJJ, LinearPMap.isSelfAdjoint_toPMap_top hD_sa,
    fun _ ↦ Submodule.mem_top, hDJ, hR_coe_sa, hR_sq, hRJ, hRD_ne, hRD_neg_ne, hanti,
    ⟨⟨e₀, Submodule.mem_top, he₀_fixed⟩, ⟨e₁, Submodule.mem_top, he₁_fixed⟩, hnonzero⟩,
    ⟨⟨u, Submodule.mem_top⟩, hoff⟩⟩

end SharpnessWitnesses

end NoncommutativeGeometry
end
