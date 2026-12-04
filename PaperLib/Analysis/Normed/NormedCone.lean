/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Order.ScottContinuity

import Mathlib.Basic.ENNReal.Inv

/-!
# Cancellative and Normed Cones

This module develops the foundational theory of cancellative `ℝ≥0`-cones and Selinger-style
normed cones, together with their intrinsic cone partial order, cone subtraction, bounded directed
nets, cone completeness, the inf-sup characterization of least upper bounds, and the net-based
bridge to `Mathlib.Order.ScottContinuity`.

## Main declarations

* `Order.CancelCone`: a cancellative commutative additive monoid equipped with an `ℝ≥0`-module
  structure.
* `Order.coneLE`, `Order.coneSub`: the algebraic cone preorder `∃ z, y = x + z` and its unique
  witness subtraction under cancellative addition.
* `Order.NormedCone`: a cancellative cone equipped with a positive-definite, positively
  homogeneous, subadditive, and order-monotone `ℝ≥0∞`-valued norm `Order.NormedCone.coneNorm`.
* `Order.NormedCone.toPartialOrder`: the canonical partial order induced by `Order.coneLE` on a
  normed cone, together with the scoped instance in `Order.ConeOrder`.
* `Order.instNormedConeNNReal`, `Order.instNormedConePiNNReal`: canonical normed cone instances
  on `ℝ≥0` and `X → ℝ≥0` (with supremum norm), whose cone order coincides with the standard order,
  together with `Order.NormedCone.coneNorm_nnreal`, `Order.NormedCone.coneNorm_pi_nnreal`,
  `Order.NormedCone.coneNorm_pi_apply_le`, and `Order.NormedCone.coneNorm_pi_le_iff`.
* `Order.IsConeLUB`, `Order.IsBoundedDirected`, `Order.IsConeComplete`: least upper bounds in the
  cone order, norm-bounded directed nets, and completeness of normed cones, verified for `ℝ≥0`
  and `X → ℝ≥0`.
* `Order.eq_of_isLUB_of_iInf_coneNorm_coneSub_eq_zero`,
  `Order.isLUB_of_iInf_coneNorm_coneSub_eq_zero`: Selinger's inf-sup lemma identifying an upper
  bound `u` with the cone-order least upper bound when `⨅ i, coneNorm (coneSub (hu i)) = 0`.
* `Order.ScottContinuous.isLUB_directed`, `Order.scottContinuous_iff_isLUB_directed`,
  `Order.IsConeScottContinuous`: net-based characterization of `ScottContinuous` and its
  specialization to normed cones.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Order

universe u v w

/-! ### Cancellative cones, cone order, and cone subtraction -/

/-- A cancellative cone is a cancellative commutative additive monoid equipped with a compatible
scalar multiplication by `ℝ≥0`. -/
class CancelCone (P : Type u) extends AddCancelCommMonoid P, Module ℝ≥0 P

section CancelCone

variable {P : Type u} [CancelCone P]

/-- The algebraic cone preorder on a cancellative cone: `x` precedes `y` if `y = x + z` for some
element `z` of the cone. -/
def coneLE (x y : P) : Prop :=
  ∃ z : P, y = x + z

/-- Definitional unfolding of `Order.coneLE`. -/
theorem coneLE_def (x y : P) : coneLE x y = ∃ z : P, y = x + z :=
  rfl

/-- Characterization of the cone preorder in terms of an additive witness. -/
theorem coneLE_iff {x y : P} : coneLE x y ↔ ∃ z : P, y = x + z :=
  Iff.rfl

/-- Reflexivity of the cone preorder. -/
@[refl, simp]
theorem coneLE_refl (x : P) : coneLE x x :=
  ⟨0, (add_zero x).symm⟩

/-- Transitivity of the cone preorder. -/
theorem coneLE_trans {x y z : P} (hxy : coneLE x y) (hyz : coneLE y z) : coneLE x z := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨b, rfl⟩
  exact ⟨a + b, add_assoc x a b⟩

/-- Zero is the bottom element of the cone preorder. -/
@[simp]
theorem coneLE_zero_left (x : P) : coneLE (0 : P) x :=
  ⟨x, (zero_add x).symm⟩

/-- Every element precedes its sum with any element on the right. -/
theorem coneLE_add_right (x y : P) : coneLE x (x + y) :=
  ⟨y, rfl⟩

/-- Every element precedes its sum with any element on the left. -/
theorem coneLE_add_left (x y : P) : coneLE y (x + y) :=
  ⟨x, add_comm x y⟩

/-- Addition is monotone in both arguments with respect to the cone preorder. -/
theorem coneLE_add_coneLE {x₁ x₂ y₁ y₂ : P} (hx : coneLE x₁ x₂) (hy : coneLE y₁ y₂) :
    coneLE (x₁ + y₁) (x₂ + y₂) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, add_add_add_comm x₁ a y₁ b⟩

/-- Scalar multiplication by `ℝ≥0` is monotone with respect to the cone preorder. -/
theorem coneLE_smul (r : ℝ≥0) {x y : P} (h : coneLE x y) : coneLE (r • x) (r • y) := by
  rcases h with ⟨z, rfl⟩
  exact ⟨r • z, smul_add r x z⟩

/-- Left cancellation of addition for the cone preorder. -/
theorem coneLE_of_add_le_add_left {a x y : P} (h : coneLE (a + x) (a + y)) : coneLE x y := by
  rcases h with ⟨z, hz⟩
  refine ⟨z, add_left_cancel (a := a) ?_⟩
  rw [← add_assoc, ← hz]

/-- Left addition preserves and reflects the cone preorder. -/
@[simp]
theorem coneLE_add_left_iff {a x y : P} : coneLE (a + x) (a + y) ↔ coneLE x y :=
  ⟨coneLE_of_add_le_add_left, coneLE_add_coneLE (coneLE_refl a)⟩

/-- Right addition preserves and reflects the cone preorder. -/
@[simp]
theorem coneLE_add_right_iff {a x y : P} : coneLE (x + a) (y + a) ↔ coneLE x y := by
  rw [add_comm x a, add_comm y a, coneLE_add_left_iff]

/-- Uniqueness of the additive witness in a cancellative cone. -/
theorem coneLE_unique {x y z₁ z₂ : P} (h₁ : y = x + z₁) (h₂ : y = x + z₂) : z₁ = z₂ :=
  add_left_cancel (h₁.symm.trans h₂)

/-- The unique cone difference `z` satisfying `y = x + z`, defined whenever `coneLE x y`. -/
noncomputable def coneSub {x y : P} (h : coneLE x y) : P :=
  Classical.choose h

/-- Definitional unfolding of `Order.coneSub`. -/
theorem coneSub_def {x y : P} (h : coneLE x y) : coneSub h = Classical.choose h :=
  rfl

/-- Adding `coneSub h` on the right of `x` recovers `y`. -/
@[simp]
theorem add_coneSub {x y : P} (h : coneLE x y) : x + coneSub h = y :=
  (Classical.choose_spec h).symm

/-- Adding `coneSub h` on the left of `x` recovers `y`. -/
@[simp]
theorem coneSub_add {x y : P} (h : coneLE x y) : coneSub h + x = y := by
  rw [add_comm, add_coneSub]

/-- Characterization of the cone difference `coneSub h`. -/
theorem coneSub_eq_iff {x y z : P} (h : coneLE x y) : coneSub h = z ↔ y = x + z :=
  ⟨fun hz ↦ by rw [← hz, add_coneSub], fun hy ↦ coneLE_unique (add_coneSub h).symm hy⟩

/-- The cone difference of an element with itself is zero. -/
@[simp]
theorem coneSub_self {x : P} (h : coneLE x x) : coneSub h = 0 :=
  (coneSub_eq_iff h).mpr (add_zero x).symm

/-- The cone difference from zero is the element itself. -/
@[simp]
theorem coneSub_zero_left {x : P} (h : coneLE (0 : P) x) : coneSub h = x :=
  (coneSub_eq_iff h).mpr (zero_add x).symm

/-- The cone difference of `x + z` and `x` is `z`. -/
@[simp]
theorem coneSub_add_right {x z : P} (h : coneLE x (x + z)) : coneSub h = z :=
  (coneSub_eq_iff h).mpr rfl

/-- Cone subtraction commutes with `ℝ≥0`-scalar multiplication. -/
theorem coneSub_smul (r : ℝ≥0) {x y : P} (h : coneLE x y) :
    coneSub (coneLE_smul r h) = r • coneSub h := by
  rw [coneSub_eq_iff, ← smul_add, add_coneSub]

/-- Cocycle identity for cone subtraction along a chain `x ≤ y ≤ z`. -/
theorem coneSub_trans {x y z : P} (hxy : coneLE x y) (hyz : coneLE y z) :
    coneSub (coneLE_trans hxy hyz) = coneSub hxy + coneSub hyz := by
  rw [coneSub_eq_iff, ← add_assoc, add_coneSub, add_coneSub]

/-- Cone subtraction is antitone in its left argument. -/
theorem coneSub_anti_left {x₁ x₂ y : P} (h₁₂ : coneLE x₁ x₂) (h₂ : coneLE x₂ y)
    (h₁ : coneLE x₁ y) : coneLE (coneSub h₂) (coneSub h₁) := by
  have heq : coneSub h₁ = coneSub h₁₂ + coneSub h₂ := coneSub_trans h₁₂ h₂
  rw [heq]
  exact coneLE_add_left (coneSub h₁₂) (coneSub h₂)

/-- Cone subtraction is monotone in its right argument. -/
theorem coneSub_mono_right {x y₁ y₂ : P} (hy : coneLE y₁ y₂) (h₁ : coneLE x y₁)
    (h₂ : coneLE x y₂) : coneLE (coneSub h₁) (coneSub h₂) := by
  have heq : coneSub h₂ = coneSub h₁ + coneSub hy := coneSub_trans h₁ hy
  rw [heq]
  exact coneLE_add_right (coneSub h₁) (coneSub hy)

end CancelCone

/-! ### Normed cones and the cone partial order -/

/-- A normed cone is a cancellative `ℝ≥0`-cone equipped with an `ℝ≥0∞`-valued norm that is
positive definite, positively homogeneous, subadditive, and monotone with respect to addition. -/
class NormedCone (P : Type u) extends CancelCone P where
  /-- The `ℝ≥0∞`-valued cone norm. -/
  coneNorm : P → ℝ≥0∞
  /-- The norm of zero is zero. -/
  coneNorm_zero : coneNorm 0 = 0
  /-- Positive definiteness: only zero has norm zero. -/
  coneNorm_eq_zero : ∀ {x : P}, coneNorm x = 0 → x = 0
  /-- Positive homogeneity with respect to `ℝ≥0`-scalar multiplication. -/
  coneNorm_smul : ∀ (r : ℝ≥0) (x : P), coneNorm (r • x) = (r : ℝ≥0∞) * coneNorm x
  /-- Subadditivity (triangle inequality). -/
  coneNorm_add_le : ∀ x y : P, coneNorm (x + y) ≤ coneNorm x + coneNorm y
  /-- Monotonicity with respect to adding an element on the right. -/
  coneNorm_le_add_right : ∀ x y : P, coneNorm x ≤ coneNorm (x + y)

open NormedCone

attribute [simp] NormedCone.coneNorm_zero

section NormedCone

variable {P : Type u} [NormedCone P]

/-- An element of a normed cone has zero norm if and only if it is zero. -/
@[simp]
theorem NormedCone.coneNorm_eq_zero_iff {x : P} : coneNorm x = 0 ↔ x = 0 :=
  ⟨coneNorm_eq_zero, fun hx ↦ hx ▸ coneNorm_zero⟩

/-- Monotonicity of the cone norm with respect to adding an element on the left. -/
theorem NormedCone.coneNorm_le_add_left (x y : P) : coneNorm y ≤ coneNorm (x + y) := by
  rw [add_comm]
  exact coneNorm_le_add_right y x

/-- The cone norm is monotone with respect to the cone order. -/
theorem NormedCone.coneNorm_mono {x y : P} (h : coneLE x y) : coneNorm x ≤ coneNorm y := by
  rcases h with ⟨z, rfl⟩
  exact coneNorm_le_add_right x z

/-- Strictness of addition in a normed cone: if `x + y = 0`, then both summands vanish. -/
theorem eq_zero_of_add_eq_zero {x y : P} (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := by
    apply coneNorm_eq_zero
    have hle : coneNorm x ≤ 0 := by
      calc
        coneNorm x ≤ coneNorm (x + y) := coneNorm_le_add_right x y
        _ = coneNorm (0 : P) := by rw [h]
        _ = 0 := coneNorm_zero
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨hx, ?_⟩
  rwa [hx, zero_add] at h

/-- Antisymmetry of the cone order in a normed cone. -/
theorem coneLE_antisymm {x y : P} (hxy : coneLE x y) (hyx : coneLE y x) : x = y := by
  rcases hxy with ⟨z, rfl⟩
  rcases hyx with ⟨w, hw⟩
  have hzw : z + w = 0 := by
    apply add_left_cancel (a := x)
    rw [← add_assoc, ← hw, add_zero]
  have hz : z = 0 := (eq_zero_of_add_eq_zero hzw).1
  rw [hz, add_zero]

/-- Only zero lies below zero in the cone order of a normed cone. -/
@[simp]
theorem coneLE_zero_right_iff {x : P} : coneLE x (0 : P) ↔ x = 0 :=
  ⟨fun h ↦ coneLE_antisymm h (coneLE_zero_left x), fun h ↦ h ▸ coneLE_refl (0 : P)⟩

end NormedCone

/-- The canonical partial order induced by `Order.coneLE` on a normed cone.

This is defined explicitly rather than registered as a global instance to avoid diamond conflicts
with standard partial orders on types such as `ℝ≥0` and `X → ℝ≥0`. Open `Order.ConeOrder` to
activate it locally. -/
@[instance_reducible]
def NormedCone.toPartialOrder (P : Type u) [NormedCone P] : PartialOrder P where
  le := @coneLE P _
  le_refl := @coneLE_refl P _
  le_trans := fun _ _ _ ↦ coneLE_trans (P := P)
  le_antisymm := fun _ _ ↦ coneLE_antisymm (P := P)

namespace ConeOrder

/-- Scoped partial order instance for normed cones under `open scoped Order.ConeOrder`. -/
scoped instance instPartialOrderNormedCone (P : Type u) [NormedCone P] : PartialOrder P :=
  NormedCone.toPartialOrder P

end ConeOrder

/-! ### Canonical normed cone instances on `ℝ≥0` and `X → ℝ≥0` -/

/-- Canonical normed cone structure on `ℝ≥0` with norm given by the coercion to `ℝ≥0∞`. -/
instance instNormedConeNNReal : NormedCone ℝ≥0 where
  coneNorm x := (x : ℝ≥0∞)
  coneNorm_zero := ENNReal.coe_zero
  coneNorm_eq_zero hx := ENNReal.coe_eq_zero.mp hx
  coneNorm_smul r x := ENNReal.coe_mul r x
  coneNorm_add_le x y := by rw [ENNReal.coe_add]
  coneNorm_le_add_right x y := ENNReal.coe_le_coe.mpr le_self_add

/-- Canonical normed cone structure on `X → ℝ≥0` with the supremum norm `⨆ a, (x a : ℝ≥0∞)`. -/
noncomputable instance instNormedConePiNNReal (X : Type u) : NormedCone (X → ℝ≥0) where
  coneNorm x := ⨆ a : X, (x a : ℝ≥0∞)
  coneNorm_zero := by simp
  coneNorm_eq_zero {x} hx := by
    funext a
    have ha : (x a : ℝ≥0∞) ≤ 0 := hx ▸ le_iSup (fun b : X ↦ (x b : ℝ≥0∞)) a
    exact ENNReal.coe_eq_zero.mp (nonpos_iff_eq_zero.mp ha)
  coneNorm_smul r x := by
    change ⨆ a : X, ((r * x a : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) * ⨆ a : X, (x a : ℝ≥0∞)
    simp_rw [ENNReal.coe_mul]
    rw [ENNReal.mul_iSup]
  coneNorm_add_le x y := by
    refine iSup_le fun a ↦ ?_
    change ((x a + y a : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [ENNReal.coe_add]
    exact add_le_add (le_iSup (fun b : X ↦ (x b : ℝ≥0∞)) a)
      (le_iSup (fun b : X ↦ (y b : ℝ≥0∞)) a)
  coneNorm_le_add_right x y :=
    iSup_mono fun a ↦ ENNReal.coe_le_coe.mpr le_self_add

/-- Formula for `coneNorm` on `ℝ≥0`. -/
@[simp]
theorem NormedCone.coneNorm_nnreal (x : ℝ≥0) : coneNorm x = (x : ℝ≥0∞) :=
  rfl

/-- Formula for `coneNorm` on `X → ℝ≥0`. -/
theorem NormedCone.coneNorm_pi_nnreal {X : Type u} (x : X → ℝ≥0) :
    coneNorm x = ⨆ a : X, (x a : ℝ≥0∞) :=
  rfl

/-- Each coordinate of `x : X → ℝ≥0` is bounded by `coneNorm x`. -/
theorem NormedCone.coneNorm_pi_apply_le {X : Type u} (x : X → ℝ≥0) (a : X) :
    (x a : ℝ≥0∞) ≤ coneNorm x :=
  le_iSup (fun b : X ↦ (x b : ℝ≥0∞)) a

/-- Upper bound characterization of the supremum cone norm on `X → ℝ≥0`. -/
theorem NormedCone.coneNorm_pi_le_iff {X : Type u} {x : X → ℝ≥0} {c : ℝ≥0∞} :
    coneNorm x ≤ c ↔ ∀ a : X, (x a : ℝ≥0∞) ≤ c :=
  iSup_le_iff

/-- On `ℝ≥0`, the cone order coincides with the standard order `≤`. -/
theorem nnreal_coneLE_iff {x y : ℝ≥0} : coneLE x y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, rfl⟩
    exact le_self_add
  · intro h
    exact ⟨y - x, (add_tsub_cancel_of_le h).symm⟩

/-- On `X → ℝ≥0`, the cone order coincides with the pointwise order `≤`. -/
theorem pi_nnreal_coneLE_iff {X : Type u} {x y : X → ℝ≥0} : coneLE x y ↔ x ≤ y := by
  constructor
  · rintro ⟨z, rfl⟩ a
    exact le_self_add
  · intro h
    refine ⟨y - x, ?_⟩
    funext a
    exact (add_tsub_cancel_of_le (h a)).symm

/-- On `ℝ≥0`, cone subtraction agrees with truncated subtraction. -/
@[simp]
theorem coneSub_nnreal {x y : ℝ≥0} (h : coneLE x y) : coneSub h = y - x :=
  (coneSub_eq_iff h).mpr (add_tsub_cancel_of_le (nnreal_coneLE_iff.mp h)).symm

/-- On `X → ℝ≥0`, cone subtraction agrees with pointwise truncated subtraction. -/
@[simp]
theorem coneSub_pi_nnreal {X : Type u} {x y : X → ℝ≥0} (h : coneLE x y) : coneSub h = y - x := by
  rw [coneSub_eq_iff]
  funext a
  exact (add_tsub_cancel_of_le (pi_nnreal_coneLE_iff.mp h a)).symm

/-! ### Bounded directed nets, cone completeness, and Selinger's inf-sup lemma -/

section Completeness

variable {P : Type u} [NormedCone P]

/-- Least upper bound of a subset `s : Set P` with respect to the cone partial order
`Order.NormedCone.toPartialOrder P`. -/
abbrev IsConeLUB (s : Set P) (w : P) : Prop :=
  @IsLUB P (NormedCone.toPartialOrder P).toLE s w

/-- Explicit characterization of `Order.IsConeLUB` in terms of `Order.coneLE`. -/
theorem isConeLUB_iff {s : Set P} {w : P} :
    IsConeLUB s w ↔ (∀ x ∈ s, coneLE x w) ∧ ∀ u : P, (∀ x ∈ s, coneLE x u) → coneLE w u :=
  Iff.rfl

/-- Characterization of `Order.IsConeLUB` for the range of an indexed family `v : ι → P`. -/
theorem isConeLUB_range_iff {ι : Type v} {v : ι → P} {w : P} :
    IsConeLUB (Set.range v) w ↔
      (∀ i, coneLE (v i) w) ∧ ∀ u : P, (∀ i, coneLE (v i) u) → coneLE w u := by
  simp [isConeLUB_iff]

/-- Least upper bounds in the cone partial order are unique. -/
theorem IsConeLUB.unique {s : Set P} {w₁ w₂ : P} (h₁ : IsConeLUB s w₁) (h₂ : IsConeLUB s w₂) :
    w₁ = w₂ :=
  coneLE_antisymm (h₁.2 h₂.1) (h₂.2 h₁.1)

/-- On `ℝ≥0`, `Order.IsConeLUB` coincides with Mathlib's `IsLUB`. -/
theorem isConeLUB_nnreal_iff {s : Set ℝ≥0} {w : ℝ≥0} : IsConeLUB s w ↔ IsLUB s w := by
  simp [isConeLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds, nnreal_coneLE_iff]

/-- On `X → ℝ≥0`, `Order.IsConeLUB` coincides with Mathlib's `IsLUB`. -/
theorem isConeLUB_pi_nnreal_iff {X : Type u} {s : Set (X → ℝ≥0)} {w : X → ℝ≥0} :
    IsConeLUB s w ↔ IsLUB s w := by
  simp [isConeLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds, pi_nnreal_coneLE_iff]

/-- A net `s : ι → P` in a normed cone is bounded directed if `ι` is nonempty, `s` is directed
with respect to `coneLE`, and the cone norms `coneNorm (s i)` are uniformly bounded by some finite
nonnegative real `M : ℝ≥0`. -/
def IsBoundedDirected {ι : Type v} (s : ι → P) : Prop :=
  Nonempty ι ∧ Directed coneLE s ∧ ∃ M : ℝ≥0, ∀ i, coneNorm (s i) ≤ (M : ℝ≥0∞)

/-- Definitional unfolding of `Order.IsBoundedDirected`. -/
theorem isBoundedDirected_def {ι : Type v} (s : ι → P) :
    IsBoundedDirected s =
      (Nonempty ι ∧ Directed coneLE s ∧ ∃ M : ℝ≥0, ∀ i, coneNorm (s i) ≤ (M : ℝ≥0∞)) :=
  rfl

/-- Characterization of `Order.IsBoundedDirected`. -/
theorem isBoundedDirected_iff {ι : Type v} {s : ι → P} :
    IsBoundedDirected s ↔
      Nonempty ι ∧ Directed coneLE s ∧ ∃ M : ℝ≥0, ∀ i, coneNorm (s i) ≤ (M : ℝ≥0∞) :=
  Iff.rfl

/-- A nonempty directed net bounded above by an element of finite cone norm is bounded directed. -/
theorem isBoundedDirected_of_upperBound {ι : Type v} {s : ι → P} (hne : Nonempty ι)
    (hdir : Directed coneLE s) {u : P} (hu : ∀ i, coneLE (s i) u) (hfin : coneNorm u ≠ ⊤) :
    IsBoundedDirected s := by
  refine ⟨hne, hdir, (coneNorm u).toNNReal, fun i ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  exact NormedCone.coneNorm_mono (hu i)

end Completeness

/-- A normed cone `P` is cone-complete if every bounded directed net in `P` admits a least upper
bound with respect to the cone order. -/
def IsConeComplete (P : Type u) [NormedCone P] : Prop :=
  ∀ ⦃ι : Type u⦄ (s : ι → P), IsBoundedDirected s → ∃ w : P, IsConeLUB (Set.range s) w

/-- Definitional unfolding of `Order.IsConeComplete`. -/
theorem isConeComplete_def (P : Type u) [NormedCone P] :
    IsConeComplete P =
      (∀ ⦃ι : Type u⦄ (s : ι → P), IsBoundedDirected s → ∃ w : P, IsConeLUB (Set.range s) w) :=
  rfl

section CompletenessResults

variable {P : Type u} [NormedCone P]

/-- Cone completeness lifts to bounded directed nets indexed by an arbitrary universe `Type v`. -/
theorem IsConeComplete.exists_isConeLUB {ι : Type v} (hP : IsConeComplete P) {s : ι → P}
    (hs : IsBoundedDirected s) : ∃ w : P, IsConeLUB (Set.range s) w := by
  rcases hs with ⟨⟨i₀⟩, hdir, M, hM⟩
  let s' : Set.range s → P := Subtype.val
  have hs' : IsBoundedDirected s' := by
    refine ⟨⟨⟨s i₀, ⟨i₀, rfl⟩⟩⟩, ?_, M, ?_⟩
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      rcases hdir i j with ⟨k, hik, hjk⟩
      exact ⟨⟨s k, ⟨k, rfl⟩⟩, hik, hjk⟩
    · rintro ⟨_, i, rfl⟩
      exact hM i
  rcases hP s' hs' with ⟨w, hw⟩
  have hrange : Set.range s' = Set.range s := Subtype.range_coe
  exact ⟨w, hrange ▸ hw⟩

/-- `ℝ≥0` is cone-complete. -/
theorem isConeComplete_nnreal : IsConeComplete ℝ≥0 := by
  intro ι s ⟨hne, _, M, hM⟩
  have hbdd : BddAbove (Set.range s) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ENNReal.coe_le_coe.mp (hM i)
  refine ⟨sSup (Set.range s), isConeLUB_nnreal_iff.mpr ?_⟩
  exact isLUB_csSup (Set.range_nonempty s) hbdd

/-- `X → ℝ≥0` with the supremum norm is cone-complete for every type `X`. -/
theorem isConeComplete_pi_nnreal (X : Type u) : IsConeComplete (X → ℝ≥0) := by
  intro ι s ⟨hne, _, M, hM⟩
  have hcoord : ∀ a : X, BddAbove (Set.range fun i ↦ s i a) := fun a ↦ by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ENNReal.coe_le_coe.mp ((NormedCone.coneNorm_pi_apply_le (s i) a).trans (hM i))
  refine ⟨fun a ↦ sSup (Set.range fun i ↦ s i a), isConeLUB_range_iff.mpr ⟨?_, ?_⟩⟩
  · intro i
    rw [pi_nnreal_coneLE_iff]
    intro a
    exact le_csSup (hcoord a) ⟨i, rfl⟩
  · intro u hu
    rw [pi_nnreal_coneLE_iff]
    intro a
    exact csSup_le (Set.range_nonempty fun i ↦ s i a) (by
      rintro _ ⟨i, rfl⟩
      exact pi_nnreal_coneLE_iff.mp (hu i) a)

/-- Selinger's inf-sup identity: if `w` is the cone-order least upper bound of a family `v : ι → P`
and `u` is an upper bound of `v` whose cone differences `u - v i` have infimum norm `0`, then
`w = u`. -/
theorem eq_of_isLUB_of_iInf_coneNorm_coneSub_eq_zero {ι : Type v} {v : ι → P} {w u : P}
    (hw : IsConeLUB (Set.range v) w) (hu : ∀ i, coneLE (v i) u)
    (hinf : (⨅ i : ι, coneNorm (coneSub (hu i))) = 0) : w = u := by
  have hw_ub : ∀ i, coneLE (v i) w := (isConeLUB_range_iff.mp hw).1
  have hwu : coneLE w u := (isConeLUB_range_iff.mp hw).2 u hu
  have hle : coneNorm (coneSub hwu) ≤ 0 := by
    calc
      coneNorm (coneSub hwu) ≤ ⨅ i : ι, coneNorm (coneSub (hu i)) :=
        le_iInf fun i ↦ NormedCone.coneNorm_mono (coneSub_anti_left (hw_ub i) hwu (hu i))
      _ = 0 := hinf
  have hzero : coneSub hwu = 0 := coneNorm_eq_zero (nonpos_iff_eq_zero.mp hle)
  calc
    w = w + coneSub hwu := by rw [hzero, add_zero]
    _ = u := add_coneSub hwu

/-- Selinger's inf-sup lemma: if a family `v : ι → P` admits a cone-order least upper bound and
`u` is an upper bound of `v` with `⨅ i, coneNorm (coneSub (hu i)) = 0`, then `u` is the cone-order
least upper bound of `v`. -/
theorem isLUB_of_iInf_coneNorm_coneSub_eq_zero {ι : Type v} {v : ι → P} {u : P}
    (hex : ∃ w : P, IsConeLUB (Set.range v) w) (hu : ∀ i, coneLE (v i) u)
    (hinf : (⨅ i : ι, coneNorm (coneSub (hu i))) = 0) : IsConeLUB (Set.range v) u := by
  rcases hex with ⟨w, hw⟩
  rwa [← eq_of_isLUB_of_iInf_coneNorm_coneSub_eq_zero hw hu hinf]

/-- In a cone-complete normed cone, any upper bound `u` of a bounded directed net `v` satisfying
`⨅ i, coneNorm (coneSub (hu i)) = 0` is the cone-order least upper bound of `v`. -/
theorem IsConeComplete.isLUB_of_iInf_coneNorm_coneSub_eq_zero {ι : Type v} (hP : IsConeComplete P)
    {v : ι → P} (hv : IsBoundedDirected v) {u : P} (hu : ∀ i, coneLE (v i) u)
    (hinf : (⨅ i : ι, coneNorm (coneSub (hu i))) = 0) : IsConeLUB (Set.range v) u :=
  Order.isLUB_of_iInf_coneNorm_coneSub_eq_zero (hP.exists_isConeLUB hv) hu hinf

end CompletenessResults

/-! ### Bridge to `ScottContinuous` -/

section ScottBridge

/-- A Scott-continuous function between preorders preserves least upper bounds of all nonempty
directed nets (in any index universe). -/
theorem ScottContinuous.isLUB_directed {α : Type u} {β : Type v} {ι : Type w}
    [Preorder α] [Preorder β] {f : α → β} (hf : ScottContinuous f) {s : ι → α}
    (hne : Nonempty ι) (hdir : Directed (· ≤ ·) s) {a : α} (ha : IsLUB (Set.range s) a) :
    IsLUB (Set.range (f ∘ s)) (f a) := by
  rw [Set.range_comp]
  exact hf (Set.range_nonempty s) (directedOn_range.mpr hdir) ha

/-- Characterization of `ScottContinuous` in terms of preservation of least upper bounds of
nonempty directed nets. -/
theorem scottContinuous_iff_isLUB_directed {α : Type u} {β : Type v}
    [Preorder α] [Preorder β] {f : α → β} :
    ScottContinuous f ↔
      ∀ ⦃ι : Type u⦄ (s : ι → α), Nonempty ι → Directed (· ≤ ·) s →
        ∀ ⦃a : α⦄, IsLUB (Set.range s) a → IsLUB (Set.range (f ∘ s)) (f a) := by
  constructor
  · intro hf ι s hne hdir a ha
    exact ScottContinuous.isLUB_directed hf hne hdir ha
  · intro h d hd hdir a ha
    have hne : Nonempty d := hd.to_subtype
    have hdir' : Directed (· ≤ ·) (Subtype.val : d → α) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hdir x hx y hy with ⟨z, hz, hxz, hyz⟩
      exact ⟨⟨z, hz⟩, hxz, hyz⟩
    have ha' : IsLUB (Set.range (Subtype.val : d → α)) a := by
      rwa [Subtype.range_coe]
    have hres := h (Subtype.val : d → α) hne hdir' ha'
    rwa [Set.range_comp, Subtype.range_coe] at hres

/-- Scott continuity between normed cones with respect to their canonical cone partial orders. -/
abbrev IsConeScottContinuous {P : Type u} {Q : Type v} [NormedCone P] [NormedCone Q]
    (f : P → Q) : Prop :=
  @ScottContinuous P Q (NormedCone.toPartialOrder P).toPreorder
    (NormedCone.toPartialOrder Q).toPreorder f

/-- Net-based preservation of cone-order least upper bounds for cone-Scott-continuous maps. -/
theorem IsConeScottContinuous.isConeLUB_directed {P : Type u} {Q : Type v} {ι : Type w}
    [NormedCone P] [NormedCone Q] {f : P → Q} (hf : IsConeScottContinuous f) {s : ι → P}
    (hne : Nonempty ι) (hdir : Directed coneLE s) {a : P} (ha : IsConeLUB (Set.range s) a) :
    IsConeLUB (Set.range (f ∘ s)) (f a) :=
  @ScottContinuous.isLUB_directed P Q ι (NormedCone.toPartialOrder P).toPreorder
    (NormedCone.toPartialOrder Q).toPreorder f hf s hne hdir a ha

/-- Characterization of `Order.IsConeScottContinuous` via nonempty directed nets. -/
theorem isConeScottContinuous_iff_isLUB_directed {P : Type u} {Q : Type v}
    [NormedCone P] [NormedCone Q] {f : P → Q} :
    IsConeScottContinuous f ↔
      ∀ ⦃ι : Type u⦄ (s : ι → P), Nonempty ι → Directed coneLE s →
        ∀ ⦃a : P⦄, IsConeLUB (Set.range s) a → IsConeLUB (Set.range (f ∘ s)) (f a) :=
  @scottContinuous_iff_isLUB_directed P Q (NormedCone.toPartialOrder P).toPreorder
    (NormedCone.toPartialOrder Q).toPreorder f

/-- Every cone-Scott-continuous map is monotone with respect to `Order.coneLE`. -/
theorem IsConeScottContinuous.coneMono {P : Type u} {Q : Type v} [NormedCone P] [NormedCone Q]
    {f : P → Q} (hf : IsConeScottContinuous f) {x y : P} (h : coneLE x y) :
    coneLE (f x) (f y) :=
  @ScottContinuous.monotone P Q (NormedCone.toPartialOrder P).toPreorder
    (NormedCone.toPartialOrder Q).toPreorder f hf x y h

/-- On `ℝ≥0`, cone-Scott continuity coincides with Mathlib's `ScottContinuous`. -/
theorem isConeScottContinuous_nnreal_iff {f : ℝ≥0 → ℝ≥0} :
    IsConeScottContinuous f ↔ ScottContinuous f := by
  constructor
  · intro hf d hd hdir a ha
    have hdir' : DirectedOn coneLE d := fun x hx y hy ↦ by
      rcases hdir x hx y hy with ⟨z, hz, hxz, hyz⟩
      exact ⟨z, hz, nnreal_coneLE_iff.mpr hxz, nnreal_coneLE_iff.mpr hyz⟩
    exact isConeLUB_nnreal_iff.mp (hf hd hdir' (isConeLUB_nnreal_iff.mpr ha))
  · intro hf d hd hdir a ha
    have hdir' : DirectedOn (· ≤ ·) d := fun x hx y hy ↦ by
      rcases hdir x hx y hy with ⟨z, hz, hxz, hyz⟩
      exact ⟨z, hz, nnreal_coneLE_iff.mp hxz, nnreal_coneLE_iff.mp hyz⟩
    exact isConeLUB_nnreal_iff.mpr (hf hd hdir' (isConeLUB_nnreal_iff.mp ha))

end ScottBridge

end Order
