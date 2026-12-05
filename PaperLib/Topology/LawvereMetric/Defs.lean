module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Lawvere Metric Spaces, Weights, Yoneda Lemma, and Function Pairing

This module develops foundational definitions and basic calculus for Lawvere metric spaces
(categories enriched over $([0, \infty], \ge, +, 0)$), following Lawvere (1973), Borceux (1994),
and Stubbe (2005). A Lawvere metric on a type `X` is a function `d : X → X → ℝ≥0∞`
satisfying `d x x = 0` and the triangle inequality `d x z ≤ d x y + d y z`, with no symmetry,
separation, or finiteness assumptions required.

## Main declarations

* **Lawvere metric spaces and morphisms**: `LawvereMetric.IsLawvereMetric`,
  `LawvereMetric.lawvereOp`, `LawvereMetric.IsSymmetric`, `LawvereMetric.IsSeparated`,
  `LawvereMetric.IsFinitary`, `LawvereMetric.IsNonExpansive`, `LawvereMetric.IsIsometry`,
  `LawvereMetric.specializationLE`, `LawvereMetric.specializationPreorder`,
  `LawvereMetric.specializationPartialOrder`, `LawvereMetric.isSeparated_iff_antisymm`.
* **Canonical spaces and function indicators**: `LawvereMetric.lawvereLeft`,
  `LawvereMetric.lawvereRight`, `LawvereMetric.rhoDist`, `LawvereMetric.constAt`,
  `LawvereMetric.isLawvereMetric_lawvereLeft`, `LawvereMetric.isSeparated_lawvereLeft`,
  `LawvereMetric.isLawvereMetric_lawvereRight`, `LawvereMetric.isSeparated_lawvereRight`,
  `LawvereMetric.isLawvereMetric_rhoDist`, `LawvereMetric.isSeparated_rhoDist`,
  `LawvereMetric.rhoDist_unique`.
* **Adjunctions, weights, and coweights**: `LawvereMetric.IsLeftAdjoint`,
  `LawvereMetric.IsWeight`, `LawvereMetric.IsCoweight`,
  `LawvereMetric.isWeight_iff_isNonExpansive`, `LawvereMetric.isCoweight_iff_isNonExpansive`,
  closure of weights and coweights under constants, translation (`+ r`, `- r`), `⨆`, `⨅`,
  `sSup`, `sInf`, `min`, `max`, complements `b - φ`, and representable weights `d (-, x)` and
  coweights `d (x, -)`.
* **Yoneda lemma and weight push/pull adjunction**: `LawvereMetric.yoneda_lemma`,
  `LawvereMetric.yoneda_lemma_coweight`, `LawvereMetric.yonedaMap`,
  `LawvereMetric.isIsometry_yonedaMap`, `LawvereMetric.yonedaEmbedding`,
  `LawvereMetric.isIsometry_yonedaEmbedding`, `LawvereMetric.pushWeight`,
  `LawvereMetric.pullWeight`, `LawvereMetric.rhoDist_pushWeight_eq`,
  `LawvereMetric.pushWeight_isLeftAdjoint_pullWeight`.
* **Function pairing and subtraction-vs-tensor duality**: `LawvereMetric.fork`,
  `LawvereMetric.fork_eq_iSup_min_const`, `LawvereMetric.rhoDist_sub_eq_sub_fork`,
  `LawvereMetric.fork_eq_sub_rhoDist`, `LawvereMetric.IsInhabitedWeight`,
  `LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero`, `LawvereMetric.IsVacuousWeight`,
  `LawvereMetric.isVacuousWeight_iff_eq_top`.
* **Non-vacuity and separation witnesses**: `LawvereMetric.not_isSymmetric_lawvereLeft`,
  `LawvereMetric.not_isFinitary_lawvereLeft`, `LawvereMetric.not_isSeparated_const_zero_bool`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace LawvereMetric

/-! ### 1. Lawvere Metric Spaces, Morphisms, and Specialization Order -/

section Core

variable {X Y Z : Type*}

/-- A Lawvere metric on a type `X` is a distance function `d : X → X → ℝ≥0∞` satisfying zero
self-distance (`d x x = 0`) and the triangle inequality (`d x z ≤ d x y + d y z`). -/
class IsLawvereMetric {X : Type*} (d : X → X → ℝ≥0∞) : Prop where
  /-- Self-distance vanishes at every point. -/
  self : ∀ x : X, d x x = 0
  /-- Distances satisfy the triangle inequality. -/
  triangle : ∀ x y z : X, d x z ≤ d x y + d y z

/-- Unpacked characterization of `IsLawvereMetric d`. -/
@[simp, grind =]
lemma isLawvereMetric_iff {d : X → X → ℝ≥0∞} :
    IsLawvereMetric d ↔ (∀ x : X, d x x = 0) ∧ (∀ x y z : X, d x z ≤ d x y + d y z) :=
  ⟨fun h ↦ ⟨h.self, h.triangle⟩, fun ⟨hs, ht⟩ ↦ ⟨hs, ht⟩⟩

/-- The opposite Lawvere distance `lawvereOp d x y = d y x`. -/
def lawvereOp {X : Type*} (d : X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ := d y x

/-- Definitional equation for `lawvereOp`. -/
lemma lawvereOp_def (d : X → X → ℝ≥0∞) : lawvereOp d = fun x y ↦ d y x := rfl

@[simp, grind =] lemma lawvereOp_apply (d : X → X → ℝ≥0∞) (x y : X) : lawvereOp d x y = d y x := rfl

@[simp] lemma lawvereOp_lawvereOp (d : X → X → ℝ≥0∞) : lawvereOp (lawvereOp d) = d := rfl

/-- `lawvereOp d` is a Lawvere metric if and only if `d` is. -/
theorem isLawvereMetric_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsLawvereMetric (lawvereOp d) ↔ IsLawvereMetric d := by
  simp only [isLawvereMetric_iff, lawvereOp_apply]
  refine ⟨fun ⟨hs, ht⟩ ↦ ⟨hs, fun x y z ↦ ?_⟩, fun ⟨hs, ht⟩ ↦ ⟨hs, fun x y z ↦ ?_⟩⟩ <;>
    simpa only [add_comm] using ht z y x

/-- The opposite of a Lawvere metric is a Lawvere metric. -/
theorem IsLawvereMetric.lawvereOp {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsLawvereMetric (lawvereOp d) := isLawvereMetric_lawvereOp_iff.mpr hd

/-- Typeclass instance propagating `IsLawvereMetric` to `lawvereOp d`. -/
instance instIsLawvereMetricLawvereOp {d : X → X → ℝ≥0∞} [hd : IsLawvereMetric d] :
    IsLawvereMetric (lawvereOp d) := hd.lawvereOp

/-- A Lawvere distance `d` is *symmetric* if `d x y = d y x` for all `x, y`. -/
def IsSymmetric {X : Type*} (d : X → X → ℝ≥0∞) : Prop := ∀ x y : X, d x y = d y x

lemma isSymmetric_def (d : X → X → ℝ≥0∞) : IsSymmetric d = (∀ x y : X, d x y = d y x) := rfl

@[simp, grind =]
lemma isSymmetric_iff {d : X → X → ℝ≥0∞} : IsSymmetric d ↔ ∀ x y : X, d x y = d y x := Iff.rfl

lemma IsSymmetric.symm {d : X → X → ℝ≥0∞} (h : IsSymmetric d) (x y : X) : d x y = d y x := h x y

/-- A distance `d` is symmetric iff it equals its opposite `lawvereOp d`. -/
theorem isSymmetric_iff_lawvereOp_eq {d : X → X → ℝ≥0∞} : IsSymmetric d ↔ lawvereOp d = d :=
  ⟨fun h ↦ funext fun x ↦ funext fun y ↦ h y x, fun h x y ↦ congrFun (congrFun h y) x⟩

theorem isSymmetric_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsSymmetric (lawvereOp d) ↔ IsSymmetric d :=
  ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- A Lawvere distance `d` is *separated* if `d x y = 0` and `d y x = 0` imply `x = y`. -/
def IsSeparated {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y

lemma isSeparated_def (d : X → X → ℝ≥0∞) :
    IsSeparated d = (∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y) := rfl

@[simp, grind =]
lemma isSeparated_iff {d : X → X → ℝ≥0∞} :
    IsSeparated d ↔ ∀ ⦃x y : X⦄, d x y = 0 → d y x = 0 → x = y := Iff.rfl

lemma IsSeparated.eq_of_eq_zero {d : X → X → ℝ≥0∞} (h : IsSeparated d) {x y : X}
    (hxy : d x y = 0) (hyx : d y x = 0) : x = y := h hxy hyx

theorem isSeparated_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsSeparated (lawvereOp d) ↔ IsSeparated d :=
  ⟨fun h _ _ hxy hyx ↦ h hyx hxy, fun h _ _ hxy hyx ↦ h hyx hxy⟩

/-- For a symmetric distance, separation reduces to `d x y = 0 → x = y`. -/
theorem IsSymmetric.isSeparated_iff {d : X → X → ℝ≥0∞} (hsym : IsSymmetric d) :
    IsSeparated d ↔ ∀ ⦃x y : X⦄, d x y = 0 → x = y :=
  ⟨fun h _ _ hxy ↦ h hxy (by rw [hsym.symm, hxy]), fun h _ _ hxy _ ↦ h hxy⟩

/-- A Lawvere distance `d` is *finitary* if `d x y < ⊤` for all `x, y`. -/
def IsFinitary {X : Type*} (d : X → X → ℝ≥0∞) : Prop := ∀ x y : X, d x y < ⊤

lemma isFinitary_def (d : X → X → ℝ≥0∞) : IsFinitary d = (∀ x y : X, d x y < ⊤) := rfl

@[simp, grind =] lemma isFinitary_iff {d : X → X → ℝ≥0∞} : IsFinitary d ↔ ∀ x y : X, d x y < ⊤ :=
  Iff.rfl

lemma IsFinitary.lt_top {d : X → X → ℝ≥0∞} (h : IsFinitary d) (x y : X) : d x y < ⊤ := h x y

lemma IsFinitary.ne_top {d : X → X → ℝ≥0∞} (h : IsFinitary d) (x y : X) : d x y ≠ ⊤ := (h x y).ne

theorem isFinitary_lawvereOp_iff {d : X → X → ℝ≥0∞} :
    IsFinitary (lawvereOp d) ↔ IsFinitary d := ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- A map `f : X → Y` is *non-expansive* from `(X, dX)` to `(Y, dY)` if
`dY (f x₁) (f x₂) ≤ dX x₁ x₂` for all `x₁, x₂ : X`. -/
def IsNonExpansive {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ x₁ x₂ : X, dY (f x₁) (f x₂) ≤ dX x₁ x₂

lemma isNonExpansive_def (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsNonExpansive dX dY f = (∀ x₁ x₂ : X, dY (f x₁) (f x₂) ≤ dX x₁ x₂) := rfl

@[simp, grind =]
lemma isNonExpansive_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y} :
    IsNonExpansive dX dY f ↔ ∀ x₁ x₂ : X, dY (f x₁) (f x₂) ≤ dX x₁ x₂ := Iff.rfl

lemma IsNonExpansive.apply_le {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsNonExpansive dX dY f) (x₁ x₂ : X) : dY (f x₁) (f x₂) ≤ dX x₁ x₂ := hf x₁ x₂

/-- The identity map is non-expansive for any distance function. -/
theorem isNonExpansive_id (d : X → X → ℝ≥0∞) : IsNonExpansive d d id := fun _ _ ↦ le_rfl

/-- Composition of non-expansive maps is non-expansive. -/
theorem IsNonExpansive.comp {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {dZ : Z → Z → ℝ≥0∞}
    {g : Y → Z} {f : X → Y} (hg : IsNonExpansive dY dZ g) (hf : IsNonExpansive dX dY f) :
    IsNonExpansive dX dZ (g ∘ f) := fun x₁ x₂ ↦ (hg (f x₁) (f x₂)).trans (hf x₁ x₂)

theorem isNonExpansive_lawvereOp_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y} :
    IsNonExpansive (lawvereOp dX) (lawvereOp dY) f ↔ IsNonExpansive dX dY f :=
  ⟨fun h x₁ x₂ ↦ h x₂ x₁, fun h x₁ x₂ ↦ h x₂ x₁⟩

/-- A map `f : X → Y` is an *isometry* from `(X, dX)` to `(Y, dY)` if
`dY (f x₁) (f x₂) = dX x₁ x₂` for all `x₁, x₂ : X`. -/
def IsIsometry {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  ∀ x₁ x₂ : X, dY (f x₁) (f x₂) = dX x₁ x₂

lemma isIsometry_def (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsIsometry dX dY f = (∀ x₁ x₂ : X, dY (f x₁) (f x₂) = dX x₁ x₂) := rfl

@[simp, grind =]
lemma isIsometry_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y} :
    IsIsometry dX dY f ↔ ∀ x₁ x₂ : X, dY (f x₁) (f x₂) = dX x₁ x₂ := Iff.rfl

lemma IsIsometry.apply_eq {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsIsometry dX dY f) (x₁ x₂ : X) : dY (f x₁) (f x₂) = dX x₁ x₂ := hf x₁ x₂

/-- Every isometry is non-expansive. -/
theorem IsIsometry.isNonExpansive {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsIsometry dX dY f) : IsNonExpansive dX dY f := fun x₁ x₂ ↦ (hf x₁ x₂).le

/-- The identity map is an isometry for any distance function. -/
theorem isIsometry_id (d : X → X → ℝ≥0∞) : IsIsometry d d id := fun _ _ ↦ rfl

/-- Composition of isometries is an isometry. -/
theorem IsIsometry.comp {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {dZ : Z → Z → ℝ≥0∞}
    {g : Y → Z} {f : X → Y} (hg : IsIsometry dY dZ g) (hf : IsIsometry dX dY f) :
    IsIsometry dX dZ (g ∘ f) := fun x₁ x₂ ↦ (hg (f x₁) (f x₂)).trans (hf x₁ x₂)

theorem isIsometry_lawvereOp_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y} :
    IsIsometry (lawvereOp dX) (lawvereOp dY) f ↔ IsIsometry dX dY f :=
  ⟨fun h x₁ x₂ ↦ h x₂ x₁, fun h x₁ x₂ ↦ h x₂ x₁⟩

/-- An isometry out of a separated Lawvere metric space is injective. -/
theorem IsIsometry.injective {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y}
    (hf : IsIsometry dX dY f) (hdX : IsLawvereMetric dX) (hsep : IsSeparated dX) :
    Function.Injective f := by
  intro x₁ x₂ hfx
  have h12 : dX x₁ x₂ = 0 := by rw [← hf x₁ x₂, ← hfx, hf x₁ x₁, hdX.self x₁]
  have h21 : dX x₂ x₁ = 0 := by rw [← hf x₂ x₁, ← hfx, hf x₁ x₁, hdX.self x₁]
  exact hsep h12 h21

/-- The underlying specialization preorder relation `x ⊑_d y` defined by `d x y = 0`. -/
def specializationLE {X : Type*} (d : X → X → ℝ≥0∞) (x y : X) : Prop := d x y = 0

lemma specializationLE_def (d : X → X → ℝ≥0∞) (x y : X) :
    specializationLE d x y = (d x y = 0) := rfl

@[simp, grind =] lemma specializationLE_iff {d : X → X → ℝ≥0∞} {x y : X} :
    specializationLE d x y ↔ d x y = 0 := Iff.rfl

lemma specializationLE_lawvereOp_iff {d : X → X → ℝ≥0∞} {x y : X} :
    specializationLE (lawvereOp d) x y ↔ specializationLE d y x := Iff.rfl

/-- Reflexivity of the specialization order of a Lawvere metric. -/
theorem specializationLE_refl {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    specializationLE d x x := hd.self x

/-- Transitivity of the specialization order of a Lawvere metric. -/
theorem specializationLE_trans {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {x y z : X}
    (hxy : specializationLE d x y) (hyz : specializationLE d y z) : specializationLE d x z := by
  have hle : d x z ≤ d x y + d y z := hd.triangle x y z
  rw [specializationLE_iff] at hxy hyz ⊢; rw [hxy, hyz, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Every non-expansive map preserves the specialization order. -/
theorem IsNonExpansive.specializationLE_mono {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsNonExpansive dX dY f) {x₁ x₂ : X} (h : specializationLE dX x₁ x₂) :
    specializationLE dY (f x₁) (f x₂) := by
  have hle : dY (f x₁) (f x₂) ≤ dX x₁ x₂ := hf x₁ x₂
  rw [specializationLE_iff] at h ⊢; rw [h] at hle; exact nonpos_iff_eq_zero.mp hle

/-- The underlying `Preorder` on `X` induced by a Lawvere metric `d`. -/
@[instance_reducible]
def specializationPreorder {X : Type*} (d : X → X → ℝ≥0∞) (hd : IsLawvereMetric d) :
    Preorder X where
  le := specializationLE d
  le_refl := specializationLE_refl hd
  le_trans _ _ _ := specializationLE_trans hd

@[simp] lemma specializationPreorder_le (d : X → X → ℝ≥0∞) (hd : IsLawvereMetric d) (x y : X) :
    (specializationPreorder d hd).le x y ↔ d x y = 0 := Iff.rfl

/-- A Lawvere metric is separated if and only if its specialization relation is antisymmetric. -/
theorem isSeparated_iff_antisymm {d : X → X → ℝ≥0∞} :
    IsSeparated d ↔ Std.Antisymm (specializationLE d) :=
  ⟨fun h ↦ ⟨fun _ _ hxy hyx ↦ h hxy hyx⟩, fun h _ _ hxy hyx ↦ h.antisymm _ _ hxy hyx⟩

/-- The underlying `PartialOrder` on `X` induced by a separated Lawvere metric `d`. -/
@[instance_reducible]
def specializationPartialOrder {X : Type*} (d : X → X → ℝ≥0∞) (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) : PartialOrder X where
  __ := specializationPreorder d hd
  le_antisymm _ _ hxy hyx := hsep hxy hyx

lemma specializationPartialOrder_le (d : X → X → ℝ≥0∞) (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) (x y : X) :
    (specializationPartialOrder d hd hsep).le x y ↔ d x y = 0 := Iff.rfl

end Core

/-! ### 2. Canonical Lawvere Metrics on `ℝ≥0∞` and Function Spaces -/

section CanonicalSpaces

variable {X : Type*}

/-- The canonical Lawvere metric `d_L(a, b) = b - a` on `ℝ≥0∞`. -/
def lawvereLeft (a b : ℝ≥0∞) : ℝ≥0∞ := b - a

/-- Definitional equation for `lawvereLeft`. -/
lemma lawvereLeft_def : lawvereLeft = fun a b : ℝ≥0∞ ↦ b - a := rfl

@[simp, grind =] lemma lawvereLeft_apply (a b : ℝ≥0∞) : lawvereLeft a b = b - a := rfl

/-- The opposite Lawvere metric `d_R(a, b) = a - b` on `ℝ≥0∞`. -/
def lawvereRight (a b : ℝ≥0∞) : ℝ≥0∞ := a - b

lemma lawvereRight_def : lawvereRight = fun a b : ℝ≥0∞ ↦ a - b := rfl

@[simp, grind =] lemma lawvereRight_apply (a b : ℝ≥0∞) : lawvereRight a b = a - b := rfl

@[simp] theorem lawvereOp_lawvereLeft : lawvereOp lawvereLeft = lawvereRight := rfl

@[simp] theorem lawvereOp_lawvereRight : lawvereOp lawvereRight = lawvereLeft := rfl

/-- `lawvereLeft` is a Lawvere metric on `ℝ≥0∞`. -/
theorem isLawvereMetric_lawvereLeft : IsLawvereMetric lawvereLeft where
  self a := tsub_self a
  triangle a b c := by
    rw [lawvereLeft_apply, lawvereLeft_apply, lawvereLeft_apply, tsub_le_iff_right]
    exact ((le_tsub_add : c ≤ c - b + b).trans
      (add_le_add le_rfl (le_tsub_add : b ≤ b - a + a))).trans_eq (by ac_rfl)

/-- Typeclass instance for `IsLawvereMetric lawvereLeft`. -/
instance instIsLawvereMetricLawvereLeft : IsLawvereMetric lawvereLeft := isLawvereMetric_lawvereLeft

/-- `lawvereRight` is a Lawvere metric on `ℝ≥0∞`. -/
theorem isLawvereMetric_lawvereRight : IsLawvereMetric lawvereRight :=
  isLawvereMetric_lawvereLeft.lawvereOp

/-- Typeclass instance for `IsLawvereMetric lawvereRight`. -/
instance instIsLawvereMetricLawvereRight : IsLawvereMetric lawvereRight :=
  isLawvereMetric_lawvereRight

/-- `lawvereLeft` is separated. -/
theorem isSeparated_lawvereLeft : IsSeparated lawvereLeft := fun a b hab hba ↦ by
  rw [lawvereLeft_apply, tsub_eq_zero_iff_le] at hab hba
  exact le_antisymm hba hab

/-- `lawvereRight` is separated. -/
theorem isSeparated_lawvereRight : IsSeparated lawvereRight :=
  isSeparated_lawvereOp_iff.mpr isSeparated_lawvereLeft

theorem specializationLE_lawvereLeft_iff {a b : ℝ≥0∞} :
    specializationLE lawvereLeft a b ↔ b ≤ a := by
  rw [specializationLE_iff, lawvereLeft_apply, tsub_eq_zero_iff_le]

theorem specializationLE_lawvereRight_iff {a b : ℝ≥0∞} :
    specializationLE lawvereRight a b ↔ a ≤ b := by
  rw [specializationLE_iff, lawvereRight_apply, tsub_eq_zero_iff_le]

/-- The canonical Lawvere metric `ρ_X(f, g) = ⨆ x, g x - f x` on `X → ℝ≥0∞`. -/
noncomputable def rhoDist (X : Type*) (f g : X → ℝ≥0∞) : ℝ≥0∞ := ⨆ x : X, g x - f x

lemma rhoDist_def (X : Type*) (f g : X → ℝ≥0∞) : rhoDist X f g = ⨆ x : X, g x - f x := rfl

lemma rhoDist_le_iff {f g : X → ℝ≥0∞} {r : ℝ≥0∞} :
    rhoDist X f g ≤ r ↔ ∀ x : X, g x - f x ≤ r := iSup_le_iff

lemma rhoDist_le_iff_le_add {f g : X → ℝ≥0∞} {r : ℝ≥0∞} :
    rhoDist X f g ≤ r ↔ ∀ x : X, g x ≤ r + f x := by
  simp only [rhoDist_le_iff, tsub_le_iff_right]

lemma sub_le_rhoDist (f g : X → ℝ≥0∞) (x : X) : g x - f x ≤ rhoDist X f g :=
  le_iSup (fun y ↦ g y - f y) x

lemma le_rhoDist_add (f g : X → ℝ≥0∞) (x : X) : g x ≤ rhoDist X f g + f x :=
  tsub_le_iff_right.mp (sub_le_rhoDist f g x)

@[simp] theorem rhoDist_self (X : Type*) (f : X → ℝ≥0∞) : rhoDist X f f = 0 := by simp [rhoDist_def]

@[simp] theorem rhoDist_empty [IsEmpty X] (f g : X → ℝ≥0∞) : rhoDist X f g = 0 := by
  simp [rhoDist_def]

/-- On a singleton type `X`, `rhoDist X` specializes to `lawvereLeft`. -/
@[simp] theorem rhoDist_unique [Unique X] (f g : X → ℝ≥0∞) :
    rhoDist X f g = lawvereLeft (f default) (g default) := by
  rw [rhoDist_def, iSup_unique, lawvereLeft_apply]

@[simp] theorem rhoDist_const [Nonempty X] (a b : ℝ≥0∞) :
    rhoDist X (fun _ ↦ a) (fun _ ↦ b) = lawvereLeft a b := by
  rw [rhoDist_def, iSup_const, lawvereLeft_apply]

/-- `rhoDist X` satisfies the triangle inequality. -/
theorem rhoDist_triangle (X : Type*) (f g h : X → ℝ≥0∞) :
    rhoDist X f h ≤ rhoDist X f g + rhoDist X g h := by
  rw [rhoDist_le_iff_le_add]
  intro x
  exact ((le_rhoDist_add g h x).trans (add_le_add le_rfl (le_rhoDist_add f g x))).trans_eq
    (by ac_rfl)

/-- `rhoDist X` is a Lawvere metric on `X → ℝ≥0∞`. -/
theorem isLawvereMetric_rhoDist (X : Type*) : IsLawvereMetric (rhoDist X) where
  self := rhoDist_self X
  triangle := rhoDist_triangle X

/-- Typeclass instance for `IsLawvereMetric (rhoDist X)`. -/
instance instIsLawvereMetricRhoDist (X : Type*) : IsLawvereMetric (rhoDist X) :=
  isLawvereMetric_rhoDist X

@[simp] theorem rhoDist_eq_zero_iff (X : Type*) {f g : X → ℝ≥0∞} :
    rhoDist X f g = 0 ↔ ∀ x : X, g x ≤ f x := by
  rw [← nonpos_iff_eq_zero, rhoDist_le_iff]; simp only [nonpos_iff_eq_zero, tsub_eq_zero_iff_le]

theorem specializationLE_rhoDist_iff (X : Type*) {f g : X → ℝ≥0∞} :
    specializationLE (rhoDist X) f g ↔ ∀ x : X, g x ≤ f x := by
  rw [specializationLE_iff, rhoDist_eq_zero_iff]

/-- `rhoDist X` is separated. -/
theorem isSeparated_rhoDist (X : Type*) : IsSeparated (rhoDist X) := fun f g hfg hgf ↦ by
  rw [rhoDist_eq_zero_iff] at hfg hgf; exact funext fun x ↦ le_antisymm (hgf x) (hfg x)

/-- Left tensor shift `r + f` shifts `rhoDist X` down by `r`. -/
theorem rhoDist_const_add_left (X : Type*) (r : ℝ≥0∞) (f g : X → ℝ≥0∞) :
    rhoDist X (fun x ↦ r + f x) g = rhoDist X f g - r := by
  simp only [rhoDist_def, add_comm r, ← tsub_tsub, ENNReal.iSup_sub]

/-- Right cotensor shift `g - r` shifts `rhoDist X` down by `r`. -/
theorem rhoDist_sub_const_right (X : Type*) (r : ℝ≥0∞) (f g : X → ℝ≥0∞) :
    rhoDist X f (fun x ↦ g x - r) = rhoDist X f g - r := by
  simp only [rhoDist_def, tsub_right_comm, ENNReal.iSup_sub]

/-- The indicator function `constAt r A x`, equal to `r` for `x ∈ A` and `⊤` for `x ∉ A`. -/
noncomputable def constAt {X : Type*} (r : ℝ≥0∞) (A : Set X) (x : X) : ℝ≥0∞ := by
  classical exact if x ∈ A then r else ⊤

lemma constAt_def (r : ℝ≥0∞) (A : Set X) (x : X) :
    constAt r A x = by classical exact if x ∈ A then r else ⊤ := rfl

lemma constAt_eq_ite (r : ℝ≥0∞) (A : Set X) (x : X) [Decidable (x ∈ A)] :
    constAt r A x = if x ∈ A then r else ⊤ := by
  classical by_cases hx : x ∈ A <;> simp [constAt_def, hx]

@[simp, grind =] lemma constAt_of_mem {r : ℝ≥0∞} {A : Set X} {x : X} (hx : x ∈ A) :
    constAt r A x = r := by classical simp [constAt_def, hx]

@[simp, grind =] lemma constAt_of_notMem {r : ℝ≥0∞} {A : Set X} {x : X} (hx : x ∉ A) :
    constAt r A x = ⊤ := by classical simp [constAt_def, hx]

@[simp] lemma constAt_univ (r : ℝ≥0∞) : constAt r (Set.univ : Set X) = fun _ ↦ r :=
  funext fun _ ↦ constAt_of_mem (Set.mem_univ _)

@[simp] lemma constAt_empty (r : ℝ≥0∞) : constAt r (∅ : Set X) = fun _ ↦ ⊤ :=
  funext fun _ ↦ constAt_of_notMem (Set.notMem_empty _)

@[simp] lemma constAt_top (A : Set X) : constAt (⊤ : ℝ≥0∞) A = fun _ ↦ ⊤ := by
  funext x; classical by_cases hx : x ∈ A
  · exact constAt_of_mem hx
  · exact constAt_of_notMem hx

lemma constAt_add (r s : ℝ≥0∞) (A : Set X) (x : X) :
    constAt (r + s) A x = constAt r A x + constAt s A x := by
  classical by_cases hx : x ∈ A <;> simp [hx]

end CanonicalSpaces

/-! ### 3. Adjunctions, Weights, and Coweights -/

section AdjunctionsAndWeights

variable {X Y : Type*}

/-- A map `f : X → Y` is *left adjoint* to `g : Y → X` (and `g` is *right adjoint* to `f`)
if both are non-expansive and `dY (f x) y = dX x (g y)` for all `x : X` and `y : Y`. -/
def IsLeftAdjoint {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞)
    (f : X → Y) (g : Y → X) : Prop :=
  IsNonExpansive dX dY f ∧ IsNonExpansive dY dX g ∧ ∀ x : X, ∀ y : Y, dY (f x) y = dX x (g y)

lemma isLeftAdjoint_def (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) (g : Y → X) :
    IsLeftAdjoint dX dY f g =
      (IsNonExpansive dX dY f ∧ IsNonExpansive dY dX g ∧
        ∀ x : X, ∀ y : Y, dY (f x) y = dX x (g y)) := rfl

@[simp, grind =]
lemma isLeftAdjoint_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} {f : X → Y} {g : Y → X} :
    IsLeftAdjoint dX dY f g ↔
      IsNonExpansive dX dY f ∧ IsNonExpansive dY dX g ∧
        ∀ x : X, ∀ y : Y, dY (f x) y = dX x (g y) := Iff.rfl

lemma IsLeftAdjoint.isNonExpansive_left {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} {g : Y → X} (h : IsLeftAdjoint dX dY f g) : IsNonExpansive dX dY f := h.1

lemma IsLeftAdjoint.isNonExpansive_right {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} {g : Y → X} (h : IsLeftAdjoint dX dY f g) : IsNonExpansive dY dX g := h.2.1

lemma IsLeftAdjoint.eq {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} {g : Y → X} (h : IsLeftAdjoint dX dY f g) (x : X) (y : Y) :
    dY (f x) y = dX x (g y) := h.2.2 x y

/-- Between Lawvere metric spaces, `∀ x y, dY (f x) y = dX x (g y)` implies non-expansiveness
of both `f` and `g`, hence `IsLeftAdjoint dX dY f g`. -/
theorem isLeftAdjoint_iff_of_isLawvereMetric {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY) {f : X → Y} {g : Y → X} :
    IsLeftAdjoint dX dY f g ↔ ∀ x : X, ∀ y : Y, dY (f x) y = dX x (g y) := by
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_, h⟩⟩
  · have hgf : dX x₂ (g (f x₂)) = 0 := by rw [← h x₂ (f x₂), hdY.self]
    exact (h x₁ (f x₂) ▸ hdX.triangle x₁ x₂ (g (f x₂))).trans_eq (by rw [hgf, add_zero])
  · have hfg : dY (f (g y₁)) y₁ = 0 := by rw [h (g y₁) y₁, hdX.self]
    exact ((h (g y₁) y₂).symm ▸ hdY.triangle (f (g y₁)) y₁ y₂).trans_eq (by rw [hfg, zero_add])

/-- Reversing distances swaps left and right adjoints. -/
theorem isLeftAdjoint_lawvereOp_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} {g : Y → X} :
    IsLeftAdjoint (lawvereOp dY) (lawvereOp dX) g f ↔ IsLeftAdjoint dX dY f g := by
  simp only [isLeftAdjoint_iff, isNonExpansive_lawvereOp_iff, lawvereOp_apply]
  exact ⟨fun ⟨hg, hf, h⟩ ↦ ⟨hf, hg, fun x y ↦ (h y x).symm⟩,
    fun ⟨hf, hg, h⟩ ↦ ⟨hg, hf, fun y x ↦ (h x y).symm⟩⟩

/-- Every Lawvere adjunction restricts to a Galois connection on specialization orders. -/
theorem IsLeftAdjoint.specializationLE_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} {g : Y → X} (h : IsLeftAdjoint dX dY f g) (x : X) (y : Y) :
    specializationLE dY (f x) y ↔ specializationLE dX x (g y) := by
  rw [specializationLE_def, specializationLE_def, h.eq x y]

/-- A *weight* on `(X, d)` is a function `φ : X → ℝ≥0∞` satisfying `φ x ≤ φ y + d x y`. -/
def IsWeight {X : Type*} (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) : Prop :=
  ∀ x y : X, φ x ≤ φ y + d x y

lemma isWeight_def (d : X → X → ℝ≥0∞) (φ : X → ℝ≥0∞) :
    IsWeight d φ = (∀ x y : X, φ x ≤ φ y + d x y) := rfl

@[simp, grind =] lemma isWeight_iff {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsWeight d φ ↔ ∀ x y : X, φ x ≤ φ y + d x y := Iff.rfl

lemma IsWeight.le_add {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) (x y : X) :
    φ x ≤ φ y + d x y := hφ x y

lemma IsWeight.sub_le {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) (x y : X) :
    φ x - φ y ≤ d x y := tsub_le_iff_right.mpr ((hφ x y).trans_eq (add_comm _ _))

/-- A *coweight* on `(X, d)` is a weight on `(X, lawvereOp d)`, i.e., `lam y ≤ lam x + d x y`. -/
def IsCoweight {X : Type*} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) : Prop :=
  ∀ x y : X, lam y ≤ lam x + d x y

lemma isCoweight_def (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) :
    IsCoweight d lam = (∀ x y : X, lam y ≤ lam x + d x y) := rfl

@[simp, grind =] lemma isCoweight_iff {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsCoweight d lam ↔ ∀ x y : X, lam y ≤ lam x + d x y := Iff.rfl

lemma IsCoweight.le_add {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) (x y : X) :
    lam y ≤ lam x + d x y := hlam x y

lemma IsCoweight.sub_le {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) (x y : X) :
    lam y - lam x ≤ d x y := tsub_le_iff_right.mpr ((hlam x y).trans_eq (add_comm _ _))

theorem isWeight_lawvereOp_iff {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsWeight (lawvereOp d) lam ↔ IsCoweight d lam := ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

theorem isCoweight_lawvereOp_iff {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsCoweight (lawvereOp d) φ ↔ IsWeight d φ := ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- A function `φ : X → ℝ≥0∞` is a weight on `(X, d)` iff it is non-expansive into
`(ℝ≥0∞, lawvereRight)`. -/
theorem isWeight_iff_isNonExpansive {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} :
    IsWeight d φ ↔ IsNonExpansive d lawvereRight φ := by
  simp only [isWeight_iff, isNonExpansive_iff, lawvereRight_apply, tsub_le_iff_right, add_comm]

/-- A function `lam : X → ℝ≥0∞` is a coweight on `(X, d)` iff it is non-expansive into
`(ℝ≥0∞, lawvereLeft)`. -/
theorem isCoweight_iff_isNonExpansive {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsCoweight d lam ↔ IsNonExpansive d lawvereLeft lam := by
  simp only [isCoweight_iff, isNonExpansive_iff, lawvereLeft_apply, tsub_le_iff_right, add_comm]

/-- Constant functions are weights. -/
theorem isWeight_const (d : X → X → ℝ≥0∞) (c : ℝ≥0∞) : IsWeight d (fun _ ↦ c) :=
  fun _ _ ↦ le_self_add

/-- Constant functions are coweights. -/
theorem isCoweight_const (d : X → X → ℝ≥0∞) (c : ℝ≥0∞) : IsCoweight d (fun _ ↦ c) :=
  fun _ _ ↦ le_self_add

/-- Weights are closed under adding a constant on the right. -/
theorem IsWeight.add_const {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) (r : ℝ≥0∞) :
    IsWeight d (fun x ↦ φ x + r) := fun x y ↦
  (add_le_add (hφ x y) (le_refl r)).trans_eq (add_right_comm (φ y) (d x y) r)

/-- Weights are closed under adding a constant on the left. -/
theorem IsWeight.const_add {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) (r : ℝ≥0∞) :
    IsWeight d (fun x ↦ r + φ x) := by simpa only [add_comm r] using hφ.add_const r

/-- Coweights are closed under adding a constant on the right. -/
theorem IsCoweight.add_const {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam)
    (r : ℝ≥0∞) : IsCoweight d (fun x ↦ lam x + r) :=
  isWeight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr hlam).add_const r)

/-- Coweights are closed under adding a constant on the left. -/
theorem IsCoweight.const_add {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam)
    (r : ℝ≥0∞) : IsCoweight d (fun x ↦ r + lam x) :=
  isWeight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr hlam).const_add r)

/-- Weights are closed under subtracting a constant on the right. -/
theorem IsWeight.sub_const {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) (r : ℝ≥0∞) :
    IsWeight d (fun x ↦ φ x - r) := fun x y ↦ tsub_le_iff_right.mpr
  (((hφ x y).trans (add_le_add (le_tsub_add : φ y ≤ φ y - r + r) le_rfl)).trans_eq
    (add_right_comm (φ y - r) r (d x y)))

/-- Coweights are closed under subtracting a constant on the right. -/
theorem IsCoweight.sub_const {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam)
    (r : ℝ≥0∞) : IsCoweight d (fun x ↦ lam x - r) :=
  isWeight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr hlam).sub_const r)

/-- Pointwise `⨆` of weights is a weight. -/
theorem isWeight_iSup {ι : Sort*} {d : X → X → ℝ≥0∞} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsWeight d (Φ i)) : IsWeight d (⨆ i : ι, Φ i) := fun x y ↦ by
  simp only [iSup_apply, iSup_le_iff]
  exact fun i ↦ (hΦ i x y).trans (by gcongr; exact le_iSup (fun j ↦ Φ j y) i)

/-- Pointwise `⨆` of weights written explicitly is a weight. -/
theorem isWeight_iSup_apply {ι : Sort*} {d : X → X → ℝ≥0∞} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsWeight d (Φ i)) : IsWeight d (fun x ↦ ⨆ i : ι, Φ i x) := by
  simpa only [← iSup_apply] using isWeight_iSup hΦ

/-- Pointwise `⨆` of coweights is a coweight. -/
theorem isCoweight_iSup {ι : Sort*} {d : X → X → ℝ≥0∞} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsCoweight d (Λ i)) : IsCoweight d (⨆ i : ι, Λ i) :=
  isWeight_lawvereOp_iff.mp (isWeight_iSup fun i ↦ isWeight_lawvereOp_iff.mpr (hΛ i))

/-- Pointwise `⨆` of coweights written explicitly is a coweight. -/
theorem isCoweight_iSup_apply {ι : Sort*} {d : X → X → ℝ≥0∞} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsCoweight d (Λ i)) : IsCoweight d (fun x ↦ ⨆ i : ι, Λ i x) :=
  isWeight_lawvereOp_iff.mp (isWeight_iSup_apply fun i ↦ isWeight_lawvereOp_iff.mpr (hΛ i))

/-- Pointwise `⨅` of weights is a weight. -/
theorem isWeight_iInf {ι : Sort*} {d : X → X → ℝ≥0∞} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsWeight d (Φ i)) : IsWeight d (⨅ i : ι, Φ i) := fun x y ↦ by
  simp only [iInf_apply, ENNReal.iInf_add, le_iInf_iff]
  exact fun i ↦ (iInf_le (fun j ↦ Φ j x) i).trans (hΦ i x y)

/-- Pointwise `⨅` of weights written explicitly is a weight. -/
theorem isWeight_iInf_apply {ι : Sort*} {d : X → X → ℝ≥0∞} {Φ : ι → X → ℝ≥0∞}
    (hΦ : ∀ i : ι, IsWeight d (Φ i)) : IsWeight d (fun x ↦ ⨅ i : ι, Φ i x) := by
  simpa only [← iInf_apply] using isWeight_iInf hΦ

/-- Pointwise `⨅` of coweights is a coweight. -/
theorem isCoweight_iInf {ι : Sort*} {d : X → X → ℝ≥0∞} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsCoweight d (Λ i)) : IsCoweight d (⨅ i : ι, Λ i) :=
  isWeight_lawvereOp_iff.mp (isWeight_iInf fun i ↦ isWeight_lawvereOp_iff.mpr (hΛ i))

/-- Pointwise `⨅` of coweights written explicitly is a coweight. -/
theorem isCoweight_iInf_apply {ι : Sort*} {d : X → X → ℝ≥0∞} {Λ : ι → X → ℝ≥0∞}
    (hΛ : ∀ i : ι, IsCoweight d (Λ i)) : IsCoweight d (fun x ↦ ⨅ i : ι, Λ i x) :=
  isWeight_lawvereOp_iff.mp (isWeight_iInf_apply fun i ↦ isWeight_lawvereOp_iff.mpr (hΛ i))

/-- Pointwise `sSup` of a set of weights is a weight. -/
theorem isWeight_sSup {d : X → X → ℝ≥0∞} {S : Set (X → ℝ≥0∞)} (hS : ∀ φ ∈ S, IsWeight d φ) :
    IsWeight d (sSup S) := by
  rw [sSup_eq_iSup]; exact isWeight_iSup fun φ ↦ isWeight_iSup fun hφ ↦ hS φ hφ

/-- Pointwise `sSup` of a set of coweights is a coweight. -/
theorem isCoweight_sSup {d : X → X → ℝ≥0∞} {S : Set (X → ℝ≥0∞)} (hS : ∀ lam ∈ S, IsCoweight d lam) :
    IsCoweight d (sSup S) :=
  isWeight_lawvereOp_iff.mp (isWeight_sSup fun lam hl ↦ isWeight_lawvereOp_iff.mpr (hS lam hl))

/-- Pointwise `sInf` of a set of weights is a weight. -/
theorem isWeight_sInf {d : X → X → ℝ≥0∞} {S : Set (X → ℝ≥0∞)} (hS : ∀ φ ∈ S, IsWeight d φ) :
    IsWeight d (sInf S) := by
  rw [sInf_eq_iInf]; exact isWeight_iInf fun φ ↦ isWeight_iInf fun hφ ↦ hS φ hφ

/-- Pointwise `sInf` of a set of coweights is a coweight. -/
theorem isCoweight_sInf {d : X → X → ℝ≥0∞} {S : Set (X → ℝ≥0∞)} (hS : ∀ lam ∈ S, IsCoweight d lam) :
    IsCoweight d (sInf S) :=
  isWeight_lawvereOp_iff.mp (isWeight_sInf fun lam hl ↦ isWeight_lawvereOp_iff.mpr (hS lam hl))

/-- Pointwise minimum of two weights is a weight. -/
theorem IsWeight.min {d : X → X → ℝ≥0∞} {φ₁ φ₂ : X → ℝ≥0∞}
    (h₁ : IsWeight d φ₁) (h₂ : IsWeight d φ₂) : IsWeight d (fun x ↦ min (φ₁ x) (φ₂ x)) := by
  intro x y
  rcases le_total (φ₁ y) (φ₂ y) with hle | hle
  · simpa only [min_eq_left hle] using (min_le_left (φ₁ x) (φ₂ x)).trans (h₁ x y)
  · simpa only [min_eq_right hle] using (min_le_right (φ₁ x) (φ₂ x)).trans (h₂ x y)

/-- Pointwise maximum of two weights is a weight. -/
theorem IsWeight.max {d : X → X → ℝ≥0∞} {φ₁ φ₂ : X → ℝ≥0∞}
    (h₁ : IsWeight d φ₁) (h₂ : IsWeight d φ₂) : IsWeight d (fun x ↦ max (φ₁ x) (φ₂ x)) :=
  fun x y ↦ max_le ((h₁ x y).trans (by gcongr; exact le_max_left _ _))
    ((h₂ x y).trans (by gcongr; exact le_max_right _ _))

/-- Pointwise minimum of two coweights is a coweight. -/
theorem IsCoweight.min {d : X → X → ℝ≥0∞} {lam₁ lam₂ : X → ℝ≥0∞}
    (h₁ : IsCoweight d lam₁) (h₂ : IsCoweight d lam₂) :
    IsCoweight d (fun x ↦ min (lam₁ x) (lam₂ x)) :=
  isWeight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr h₁).min (isWeight_lawvereOp_iff.mpr h₂))

/-- Pointwise maximum of two coweights is a coweight. -/
theorem IsCoweight.max {d : X → X → ℝ≥0∞} {lam₁ lam₂ : X → ℝ≥0∞}
    (h₁ : IsCoweight d lam₁) (h₂ : IsCoweight d lam₂) :
    IsCoweight d (fun x ↦ max (lam₁ x) (lam₂ x)) :=
  isWeight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr h₁).max (isWeight_lawvereOp_iff.mpr h₂))

/-- For any weight `φ` and `b : ℝ≥0∞`, `fun x ↦ b - φ x` is a coweight. -/
theorem IsWeight.const_sub_isCoweight {d : X → X → ℝ≥0∞} {φ : X → ℝ≥0∞} (hφ : IsWeight d φ)
    (b : ℝ≥0∞) : IsCoweight d (fun x ↦ b - φ x) := fun x y ↦
  tsub_le_iff_right.mpr ((le_tsub_add.trans (add_le_add le_rfl (hφ x y))).trans_eq (by ac_rfl))

/-- For any coweight `lam` and `b : ℝ≥0∞`, `fun x ↦ b - lam x` is a weight. -/
theorem IsCoweight.const_sub_isWeight {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam)
    (b : ℝ≥0∞) : IsWeight d (fun x ↦ b - lam x) :=
  isCoweight_lawvereOp_iff.mp ((isWeight_lawvereOp_iff.mpr hlam).const_sub_isCoweight b)

/-- The representable function `fun y ↦ d y x` is a weight on `(X, d)`. -/
theorem isWeight_dist_right {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsWeight d (fun y ↦ d y x) := fun y z ↦ (hd.triangle y z x).trans_eq (add_comm _ _)

/-- The corepresentable function `fun y ↦ d x y` is a coweight on `(X, d)`. -/
theorem isCoweight_dist_left {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsCoweight d (fun y ↦ d x y) := fun y z ↦ hd.triangle x y z

end AdjunctionsAndWeights

/-! ### 4. Yoneda Lemma and Weight Pushforward/Pullback Adjunction -/

section YonedaAndAdjunction

variable {X Y Z : Type*}

/-- **Yoneda Lemma for Lawvere Metric Spaces**: for any weight `φ` of `(X, d)` and `x : X`,
`ρ_X(d(-, x), φ) = φ(x)`. -/
theorem yoneda_lemma {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) {φ : X → ℝ≥0∞}
    (hφ : IsWeight d φ) : rhoDist X (fun y ↦ d y x) φ = φ x :=
  le_antisymm (rhoDist_le_iff_le_add.mpr fun y ↦ hφ y x)
    (by simpa only [hd.self x, tsub_zero] using sub_le_rhoDist (fun y ↦ d y x) φ x)

/-- **Dual Yoneda Lemma**: for any coweight `lam` of `(X, d)` and `x : X`,
`ρ_X(d(x, -), lam) = lam(x)`. -/
theorem yoneda_lemma_coweight {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X)
    {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) :
    rhoDist X (fun y ↦ d x y) lam = lam x :=
  yoneda_lemma hd.lawvereOp x (isWeight_lawvereOp_iff.mpr hlam)

/-- The Yoneda map `yonedaMap d x y = d y x`. -/
def yonedaMap {X : Type*} (d : X → X → ℝ≥0∞) (x : X) : X → ℝ≥0∞ := fun y ↦ d y x

lemma yonedaMap_def (d : X → X → ℝ≥0∞) (x : X) : yonedaMap d x = fun y ↦ d y x := rfl

@[simp, grind =] lemma yonedaMap_apply (d : X → X → ℝ≥0∞) (x y : X) : yonedaMap d x y = d y x := rfl

/-- Each Yoneda image `yonedaMap d x` is a weight of `(X, d)`. -/
theorem isWeight_yonedaMap {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsWeight d (yonedaMap d x) := isWeight_dist_right hd x

/-- Evaluation of `yoneda_lemma` on `yonedaMap d x`. -/
theorem rhoDist_yonedaMap {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) {φ : X → ℝ≥0∞}
    (hφ : IsWeight d φ) : rhoDist X (yonedaMap d x) φ = φ x := yoneda_lemma hd x hφ

/-- The Yoneda map `yonedaMap d : (X, d) → (X → ℝ≥0∞, rhoDist X)` is an isometry. -/
theorem isIsometry_yonedaMap {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsIsometry d (rhoDist X) (yonedaMap d) := fun x y ↦ yoneda_lemma hd x (isWeight_yonedaMap hd y)

/-- On a separated Lawvere metric space, `yonedaMap d` is injective. -/
theorem yonedaMap_injective {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hsep : IsSeparated d) : Function.Injective (yonedaMap d) :=
  (isIsometry_yonedaMap hd).injective hd hsep

/-- The Yoneda embedding into the subtype `{ φ : X → ℝ≥0∞ // IsWeight d φ }` of weights. -/
def yonedaEmbedding {X : Type*} (d : X → X → ℝ≥0∞) (hd : IsLawvereMetric d) (x : X) :
    { φ : X → ℝ≥0∞ // IsWeight d φ } := ⟨yonedaMap d x, isWeight_yonedaMap hd x⟩

@[simp, grind =] lemma yonedaEmbedding_coe {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    (yonedaEmbedding d hd x).1 = yonedaMap d x := rfl

/-- The Yoneda embedding `yonedaEmbedding d hd` is an isometry into the subtype of weights. -/
theorem isIsometry_yonedaEmbedding {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsIsometry d (fun φ ψ : { φ : X → ℝ≥0∞ // IsWeight d φ } ↦ rhoDist X φ.1 ψ.1)
      (yonedaEmbedding d hd) := fun x y ↦ isIsometry_yonedaMap hd x y

/-- Forward push of functions along `f : X → Y`: `pushWeight dY f φ y = ⨅ x, φ x + dY y (f x)`. -/
noncomputable def pushWeight {X Y : Type*} (dY : Y → Y → ℝ≥0∞) (f : X → Y) (φ : X → ℝ≥0∞)
    (y : Y) : ℝ≥0∞ := ⨅ x : X, φ x + dY y (f x)

lemma pushWeight_def (dY : Y → Y → ℝ≥0∞) (f : X → Y) (φ : X → ℝ≥0∞) (y : Y) :
    pushWeight dY f φ y = ⨅ x : X, φ x + dY y (f x) := rfl

/-- Pullback of functions along `f : X → Y`: `pullWeight f ψ x = ψ (f x)`. -/
def pullWeight {X Y : Type*} (f : X → Y) (ψ : Y → ℝ≥0∞) (x : X) : ℝ≥0∞ := ψ (f x)

lemma pullWeight_def (f : X → Y) (ψ : Y → ℝ≥0∞) : pullWeight f ψ = fun x ↦ ψ (f x) := rfl

@[simp, grind =] lemma pullWeight_apply (f : X → Y) (ψ : Y → ℝ≥0∞) (x : X) :
    pullWeight f ψ x = ψ (f x) := rfl

@[simp] lemma pullWeight_id (ψ : X → ℝ≥0∞) : pullWeight id ψ = ψ := rfl

@[simp] lemma pullWeight_comp (g : Y → Z) (f : X → Y) (ψ : Z → ℝ≥0∞) :
    pullWeight f (pullWeight g ψ) = pullWeight (g ∘ f) ψ := rfl

/-- `pushWeight dY f φ` is always a weight on `(Y, dY)`. -/
theorem isWeight_pushWeight {dY : Y → Y → ℝ≥0∞} (hdY : IsLawvereMetric dY)
    (f : X → Y) (φ : X → ℝ≥0∞) : IsWeight dY (pushWeight dY f φ) := by
  intro y₁ y₂
  simp only [pushWeight_def, ENNReal.iInf_add, le_iInf_iff]
  exact fun x ↦ ((iInf_le (fun x' ↦ φ x' + dY y₁ (f x')) x).trans
    (add_le_add le_rfl (hdY.triangle y₁ y₂ (f x)))).trans_eq (by ac_rfl)

/-- Pulling back a weight along a non-expansive map yields a weight. -/
theorem isWeight_pullWeight {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} (f : X → Y)
    (hf : IsNonExpansive dX dY f) {ψ : Y → ℝ≥0∞} (hψ : IsWeight dY ψ) :
    IsWeight dX (pullWeight f ψ) := fun x₁ x₂ ↦
  (hψ (f x₁) (f x₂)).trans (add_le_add le_rfl (hf x₁ x₂))

/-- On any weight `φ`, pushing forward along `id` recovers `φ`. -/
theorem pushWeight_id {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) {φ : X → ℝ≥0∞}
    (hφ : IsWeight d φ) : pushWeight d id φ = φ := funext fun y ↦
  le_antisymm ((iInf_le (fun x ↦ φ x + d y x) y).trans_eq (by rw [hd.self y, add_zero]))
    (le_iInf fun x ↦ hφ y x)

/-- Pushing forward a representable weight `yonedaMap dX x` along a non-expansive map yields
`yonedaMap dY (f x)`. -/
theorem pushWeight_yonedaMap {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY) {f : X → Y}
    (hf : IsNonExpansive dX dY f) (x : X) :
    pushWeight dY f (yonedaMap dX x) = yonedaMap dY (f x) := funext fun y ↦ by
  simp only [yonedaMap_apply]
  exact le_antisymm
    ((iInf_le (fun x' ↦ dX x' x + dY y (f x')) x).trans_eq (by rw [hdX.self x, zero_add]))
    (le_iInf fun x' ↦ ((hdY.triangle y (f x') (f x)).trans
      (add_le_add le_rfl (hf x' x))).trans_eq (add_comm _ _))

/-- `pushWeight` is functorial under composition of non-expansive maps. -/
theorem pushWeight_comp {dY : Y → Y → ℝ≥0∞} {dZ : Z → Z → ℝ≥0∞}
    (hdY : IsLawvereMetric dY) (hdZ : IsLawvereMetric dZ) {g : Y → Z}
    (hg : IsNonExpansive dY dZ g) (f : X → Y) (φ : X → ℝ≥0∞) :
    pushWeight dZ g (pushWeight dY f φ) = pushWeight dZ (g ∘ f) φ := by
  funext z
  simp only [pushWeight_def, ENNReal.iInf_add]
  rw [iInf_comm]
  refine iInf_congr fun x ↦ ?_
  simp only [add_assoc, ← ENNReal.add_iInf, Function.comp_apply]
  refine congrArg (φ x + ·) (le_antisymm
    ((iInf_le (fun y ↦ dY y (f x) + dZ z (g y)) (f x)).trans_eq
      (by rw [hdY.self (f x), zero_add]))
    (le_iInf fun y ↦ ((hdZ.triangle z (g y) (g (f x))).trans
      (add_le_add le_rfl (hg y (f x)))).trans_eq (add_comm _ _)))

/-- `pushWeight dY f` is non-expansive on pointwise functions `(X → ℝ≥0∞) → (Y → ℝ≥0∞)`. -/
theorem isNonExpansive_pushWeight (dY : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsNonExpansive (rhoDist X) (rhoDist Y) (pushWeight dY f) := fun φ₁ φ₂ ↦ by
  rw [rhoDist_le_iff_le_add]
  intro y
  simp only [pushWeight_def, ENNReal.add_iInf, le_iInf_iff]
  exact fun x ↦ ((iInf_le (fun x' ↦ φ₂ x' + dY y (f x')) x).trans
    (add_le_add (le_rhoDist_add φ₁ φ₂ x) le_rfl)).trans_eq (by ac_rfl)

/-- `pullWeight f` is non-expansive on pointwise functions `(Y → ℝ≥0∞) → (X → ℝ≥0∞)`. -/
theorem isNonExpansive_pullWeight (f : X → Y) :
    IsNonExpansive (rhoDist Y) (rhoDist X) (pullWeight f) := fun ψ₁ ψ₂ ↦
  rhoDist_le_iff.mpr fun x ↦ sub_le_rhoDist ψ₁ ψ₂ (f x)

/-- Pointwise-map adjunction identity: for any `φ : X → ℝ≥0∞` and any weight `ψ` on `(Y, dY)`,
`rhoDist Y (pushWeight dY f φ) ψ = rhoDist X φ (pullWeight f ψ)`. -/
theorem rhoDist_pushWeight_eq {dY : Y → Y → ℝ≥0∞} (hdY : IsLawvereMetric dY) (f : X → Y)
    (φ : X → ℝ≥0∞) {ψ : Y → ℝ≥0∞} (hψ : IsWeight dY ψ) :
    rhoDist Y (pushWeight dY f φ) ψ = rhoDist X φ (pullWeight f ψ) := by
  refine eq_of_forall_ge_iff fun r ↦ ?_
  simp only [rhoDist_le_iff_le_add, pushWeight_def, ENNReal.add_iInf, le_iInf_iff, pullWeight_apply]
  refine ⟨fun h x ↦ by simpa only [hdY.self (f x), add_zero] using h (f x) x, fun h y x ↦ ?_⟩
  exact ((hψ y (f x)).trans (add_le_add (h x) le_rfl)).trans_eq (by ac_rfl)

/-- `pushWeight dY f` is left adjoint to `pullWeight f` on the subtypes of weights. -/
theorem pushWeight_isLeftAdjoint_pullWeight {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdY : IsLawvereMetric dY) {f : X → Y} (hf : IsNonExpansive dX dY f) :
    IsLeftAdjoint
      (fun φ ψ : { φ : X → ℝ≥0∞ // IsWeight dX φ } ↦ rhoDist X φ.1 ψ.1)
      (fun ψ₁ ψ₂ : { ψ : Y → ℝ≥0∞ // IsWeight dY ψ } ↦ rhoDist Y ψ₁.1 ψ₂.1)
      (fun φ ↦ ⟨pushWeight dY f φ.1, isWeight_pushWeight hdY f φ.1⟩)
      (fun ψ ↦ ⟨pullWeight f ψ.1, isWeight_pullWeight f hf ψ.2⟩) :=
  ⟨fun φ₁ φ₂ ↦ isNonExpansive_pushWeight dY f φ₁.1 φ₂.1,
   fun ψ₁ ψ₂ ↦ isNonExpansive_pullWeight f ψ₁.1 ψ₂.1,
   fun φ ψ ↦ rhoDist_pushWeight_eq hdY f φ.1 ψ.2⟩

end YonedaAndAdjunction

/-! ### 5. Function Pairing (`fork`) and Subtraction-vs-Tensor Duality -/

section ForkAndSubVsTensor

variable {X : Type*}

/-- The function pairing `fork φ lam = ⨅ x, φ x + lam x` (`φ ⋔ λ`). -/
noncomputable def fork {X : Type*} (φ lam : X → ℝ≥0∞) : ℝ≥0∞ := ⨅ x : X, φ x + lam x

/-- Scoped notation `φ ⋔ lam` for `fork φ lam`. -/
scoped[LawvereMetric] infixl:65 " ⋔ " => fork

lemma fork_def (φ lam : X → ℝ≥0∞) : fork φ lam = ⨅ x : X, φ x + lam x := rfl

lemma fork_comm (φ lam : X → ℝ≥0∞) : fork φ lam = fork lam φ := by simp only [fork_def, add_comm]

@[simp] lemma fork_empty [IsEmpty X] (φ lam : X → ℝ≥0∞) : fork φ lam = ⊤ := by simp [fork_def]

@[simp] lemma fork_top_left (lam : X → ℝ≥0∞) : fork (fun _ ↦ ⊤) lam = ⊤ := by simp [fork_def]

@[simp] lemma fork_top_right (φ : X → ℝ≥0∞) : fork φ (fun _ ↦ ⊤) = ⊤ := by simp [fork_def]

lemma fork_le_add (φ lam : X → ℝ≥0∞) (x : X) : fork φ lam ≤ φ x + lam x :=
  iInf_le (fun y ↦ φ y + lam y) x

lemma le_fork_iff {φ lam : X → ℝ≥0∞} {r : ℝ≥0∞} :
    r ≤ fork φ lam ↔ ∀ x : X, r ≤ φ x + lam x := le_iInf_iff

lemma fork_mono {φ₁ φ₂ lam₁ lam₂ : X → ℝ≥0∞} (hφ : ∀ x, φ₁ x ≤ φ₂ x)
    (hlam : ∀ x, lam₁ x ≤ lam₂ x) : fork φ₁ lam₁ ≤ fork φ₂ lam₂ :=
  iInf_mono fun x ↦ add_le_add (hφ x) (hlam x)

lemma fork_const_add (a : ℝ≥0∞) (φ lam : X → ℝ≥0∞) :
    fork (fun x ↦ a + φ x) lam = a + fork φ lam := by
  simpa only [fork_def, add_assoc] using ENNReal.add_iInf.symm

lemma fork_add_const (a : ℝ≥0∞) (φ lam : X → ℝ≥0∞) :
    fork (fun x ↦ φ x + a) lam = fork φ lam + a :=
  (iInf_congr fun x ↦ add_right_comm (φ x) a (lam x)).trans ENNReal.iInf_add.symm

lemma fork_const_left (a : ℝ≥0∞) (lam : X → ℝ≥0∞) :
    fork (fun _ ↦ a) lam = a + ⨅ x : X, lam x := by simp only [fork_def, ENNReal.add_iInf]

lemma fork_const_right (φ : X → ℝ≥0∞) (a : ℝ≥0∞) :
    fork φ (fun _ ↦ a) = (⨅ x : X, φ x) + a := by simp only [fork_def, ENNReal.iInf_add]

@[simp] lemma fork_const_const [Nonempty X] (a b : ℝ≥0∞) :
    fork (fun _ : X ↦ a) (fun _ : X ↦ b) = a + b := by simp [fork_def]

/-- Pairing a representable weight `yonedaMap d x` with a coweight `lam` evaluates `lam x`. -/
theorem fork_yonedaMap_coweight {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X)
    {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) : fork (yonedaMap d x) lam = lam x :=
  le_antisymm
    ((fork_le_add (yonedaMap d x) lam x).trans_eq (by rw [yonedaMap_apply, hd.self, zero_add]))
    (le_fork_iff.mpr fun y ↦ (hlam y x).trans_eq (add_comm _ _))

/-- Pairing a weight `φ` with a representable coweight `d x -` evaluates `φ x`. -/
theorem fork_weight_dist_left {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X)
    {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) : fork φ (fun y ↦ d x y) = φ x :=
  (fork_comm φ _).trans
    (fork_yonedaMap_coweight hd.lawvereOp x (isCoweight_lawvereOp_iff.mpr hφ))

/-- **Lemma (`sub vs tensor`, part (i))**: `fork φ lam` is the supremum of truncated pairings
`fork (fun x ↦ min (r : ℝ≥0∞) (φ x)) lam` over `r : ℝ≥0`. -/
theorem fork_eq_iSup_min_const (φ lam : X → ℝ≥0∞) :
    fork φ lam = ⨆ r : ℝ≥0, fork (fun x ↦ min (r : ℝ≥0∞) (φ x)) lam := by
  refine le_antisymm ?_ (iSup_le fun r ↦ fork_mono (fun _ ↦ min_le_right _ _) (fun _ ↦ le_rfl))
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨c, hac, hcf⟩ := exists_between ha
  lift c to ℝ≥0 using hcf.ne_top
  refine hac.trans_le (le_iSup_of_le
    (f := fun r : ℝ≥0 ↦ fork (fun x ↦ min (r : ℝ≥0∞) (φ x)) lam) c (le_fork_iff.mpr fun x ↦ ?_))
  rcases le_total (c : ℝ≥0∞) (φ x) with hle | hle
  · rw [min_eq_left hle]; exact le_self_add
  · rw [min_eq_right hle]; exact hcf.le.trans (fork_le_add φ lam x)

/-- **Lemma (`sub vs tensor`, part (ii))**: `rhoDist X φ (fun x ↦ b - lam x) = b - fork lam φ`. -/
theorem rhoDist_sub_eq_sub_fork (b : ℝ≥0∞) (φ lam : X → ℝ≥0∞) :
    rhoDist X φ (fun x ↦ b - lam x) = b - fork lam φ := by
  simp only [rhoDist_def, fork_def, tsub_tsub, ENNReal.sub_iInf]

/-- **Lemma (`sub vs tensor`, part (iii), general finite-bound form)**: if `b ≠ ⊤` and
`fork φ lam ≤ b`, then `fork φ lam = b - rhoDist X φ (fun x ↦ b - lam x)`. -/
theorem fork_eq_sub_rhoDist_of_ne_top {b : ℝ≥0∞} (hb : b ≠ ⊤) {φ lam : X → ℝ≥0∞}
    (hle : fork φ lam ≤ b) : fork φ lam = b - rhoDist X φ (fun x ↦ b - lam x) := by
  rw [rhoDist_sub_eq_sub_fork, fork_comm lam φ, ENNReal.sub_sub_cancel hb hle]

/-- **Lemma (`sub vs tensor`, part (iii))**: for `b : ℝ≥0` with `fork φ lam ≤ (b : ℝ≥0∞)`,
`fork φ lam = (b : ℝ≥0∞) - rhoDist X φ (fun x ↦ (b : ℝ≥0∞) - lam x)`. -/
theorem fork_eq_sub_rhoDist (b : ℝ≥0) {φ lam : X → ℝ≥0∞} (hle : fork φ lam ≤ (b : ℝ≥0∞)) :
    fork φ lam = (b : ℝ≥0∞) - rhoDist X φ (fun x ↦ (b : ℝ≥0∞) - lam x) :=
  fork_eq_sub_rhoDist_of_ne_top ENNReal.coe_ne_top hle

/-- Whenever `fork φ lam < ⊤`, there exists `b : ℝ≥0` realizing `fork_eq_sub_rhoDist`. -/
theorem exists_sub_rhoDist_eq_fork {φ lam : X → ℝ≥0∞} (hlt : fork φ lam < ⊤) :
    ∃ b : ℝ≥0, fork φ lam ≤ (b : ℝ≥0∞) ∧
      fork φ lam = (b : ℝ≥0∞) - rhoDist X φ (fun x ↦ (b : ℝ≥0∞) - lam x) := by
  have hcoe : ((fork φ lam).toNNReal : ℝ≥0∞) = fork φ lam := ENNReal.coe_toNNReal hlt.ne
  exact ⟨(fork φ lam).toNNReal, hcoe.symm.le, fork_eq_sub_rhoDist _ hcoe.symm.le⟩

/-- A function `lam : X → ℝ≥0∞` is *inhabited* if `fork lam (fun _ ↦ 0) = 0`. -/
def IsInhabitedWeight {X : Type*} (lam : X → ℝ≥0∞) : Prop := fork lam (fun _ ↦ 0) = 0

lemma isInhabitedWeight_def (lam : X → ℝ≥0∞) :
    IsInhabitedWeight lam = (fork lam (fun _ ↦ 0) = 0) := rfl

@[simp, grind =] lemma isInhabitedWeight_iff {lam : X → ℝ≥0∞} :
    IsInhabitedWeight lam ↔ fork lam (fun _ ↦ 0) = 0 := Iff.rfl

/-- `lam` is inhabited if and only if `⨅ x, lam x = 0`. -/
theorem isInhabitedWeight_iff_iInf_eq_zero {lam : X → ℝ≥0∞} :
    IsInhabitedWeight lam ↔ ⨅ x : X, lam x = 0 := by
  simp only [isInhabitedWeight_iff, fork_def, add_zero]

/-- `lam` is inhabited if and only if `fork lam (constAt 0 Set.univ) = 0`. -/
theorem isInhabitedWeight_iff_constAt {lam : X → ℝ≥0∞} :
    IsInhabitedWeight lam ↔ fork lam (constAt 0 Set.univ) = 0 := by
  simp only [isInhabitedWeight_iff, constAt_univ]

/-- Every representable weight `yonedaMap d x` is inhabited. -/
theorem isInhabitedWeight_yonedaMap {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsInhabitedWeight (yonedaMap d x) := by
  rw [isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
  exact (iInf_le (fun y ↦ d y x) x).trans_eq (hd.self x)

/-- Every representable coweight `fun y ↦ d x y` is inhabited. -/
theorem isInhabitedWeight_dist_left {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (x : X) :
    IsInhabitedWeight (fun y ↦ d x y) := isInhabitedWeight_yonedaMap hd.lawvereOp x

/-- No function on an empty type is inhabited. -/
theorem not_isInhabitedWeight_empty [IsEmpty X] (lam : X → ℝ≥0∞) : ¬ IsInhabitedWeight lam := by
  simp [isInhabitedWeight_iff]

/-- A function `lam : X → ℝ≥0∞` is *vacuous* if `fork lam μ = ⊤` for every `μ : X → ℝ≥0∞`. -/
def IsVacuousWeight {X : Type*} (lam : X → ℝ≥0∞) : Prop := ∀ μ : X → ℝ≥0∞, fork lam μ = ⊤

lemma isVacuousWeight_def (lam : X → ℝ≥0∞) :
    IsVacuousWeight lam = (∀ μ : X → ℝ≥0∞, fork lam μ = ⊤) := rfl

@[simp, grind =] lemma isVacuousWeight_iff {lam : X → ℝ≥0∞} :
    IsVacuousWeight lam ↔ ∀ μ : X → ℝ≥0∞, fork lam μ = ⊤ := Iff.rfl

/-- `lam` is vacuous if and only if `lam = fun _ ↦ ⊤`. -/
theorem isVacuousWeight_iff_eq_top {lam : X → ℝ≥0∞} :
    IsVacuousWeight lam ↔ lam = fun _ ↦ ⊤ := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h μ ↦ by subst h; simp⟩
  have h0 : (⨅ y : X, lam y) = ⊤ := by simpa only [fork_def, add_zero] using h (fun _ ↦ 0)
  exact top_le_iff.mp (h0.symm.le.trans (iInf_le lam x))

/-- `lam` is vacuous if and only if `∀ x, lam x = ⊤`. -/
theorem isVacuousWeight_iff_forall_eq_top {lam : X → ℝ≥0∞} :
    IsVacuousWeight lam ↔ ∀ x : X, lam x = ⊤ := isVacuousWeight_iff_eq_top.trans funext_iff

/-- A vacuous function is never inhabited. -/
theorem IsVacuousWeight.not_isInhabitedWeight {lam : X → ℝ≥0∞} (h : IsVacuousWeight lam) :
    ¬ IsInhabitedWeight lam := by
  rw [isInhabitedWeight_iff, h (fun _ ↦ 0)]; exact ENNReal.top_ne_zero

end ForkAndSubVsTensor

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `lawvereLeft` on `ℝ≥0∞` is not symmetric. -/
theorem not_isSymmetric_lawvereLeft : ¬ IsSymmetric lawvereLeft := fun h ↦ by
  have h01 := h 0 1; simp at h01

/-- `lawvereRight` on `ℝ≥0∞` is not symmetric. -/
theorem not_isSymmetric_lawvereRight : ¬ IsSymmetric lawvereRight := by
  simpa only [← lawvereOp_lawvereLeft, isSymmetric_lawvereOp_iff] using not_isSymmetric_lawvereLeft

/-- `lawvereLeft` on `ℝ≥0∞` is not finitary. -/
theorem not_isFinitary_lawvereLeft : ¬ IsFinitary lawvereLeft := fun h ↦ by
  have h0top := h 0 ⊤; simp at h0top

/-- `lawvereRight` on `ℝ≥0∞` is not finitary. -/
theorem not_isFinitary_lawvereRight : ¬ IsFinitary lawvereRight := by
  simpa only [← lawvereOp_lawvereLeft, isFinitary_lawvereOp_iff] using not_isFinitary_lawvereLeft

/-- On any nonempty type `X`, `rhoDist X` is neither symmetric nor finitary. -/
theorem not_isSymmetric_not_isFinitary_rhoDist (X : Type*) [Nonempty X] :
    ¬ IsSymmetric (rhoDist X) ∧ ¬ IsFinitary (rhoDist X) :=
  ⟨fun h ↦ by have h01 := h (fun _ ↦ 0) (fun _ ↦ 1); simp at h01,
   fun h ↦ by have h0top := h (fun _ ↦ 0) (fun _ ↦ ⊤); simp at h0top⟩

/-- The zero distance on any type is a symmetric, finitary Lawvere metric. -/
theorem isLawvereMetric_const_zero (X : Type*) : IsLawvereMetric (fun _ _ : X ↦ (0 : ℝ≥0∞)) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- The zero distance on `Bool` is not separated, separating symmetry and finitariness from
point separation. -/
theorem not_isSeparated_const_zero_bool : ¬ IsSeparated (fun _ _ : Bool ↦ (0 : ℝ≥0∞)) :=
  fun h ↦ Bool.false_ne_true (h rfl rfl)

/-- A finite separated, finitary, non-symmetric Lawvere metric on `Bool`. -/
theorem exists_finitary_separated_not_isSymmetric_bool :
    ∃ d : Bool → Bool → ℝ≥0∞,
      IsLawvereMetric d ∧ IsFinitary d ∧ IsSeparated d ∧ ¬ IsSymmetric d := by
  refine ⟨fun a b ↦ if a = true ∧ b = false then 1 else 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x ↦ by cases x <;> simp, fun x y z ↦ ?_⟩; cases x <;> cases y <;> cases z <;> simp
  · intro x y; cases x <;> cases y <;> simp
  · intro x y hxy hyx; cases x <;> cases y <;> simp at hxy hyx ⊢
  · intro h; have htf := h true false; simp at htf

/-- On `(ℝ≥0∞, lawvereLeft)`, the identity function is a coweight but not a weight. -/
theorem isCoweight_id_lawvereLeft_not_isWeight :
    IsCoweight lawvereLeft id ∧ ¬ IsWeight lawvereLeft id :=
  ⟨fun a b ↦ by simpa only [id_eq, lawvereLeft_apply] using (le_add_tsub : b ≤ a + (b - a)),
   fun h ↦ by have h10 := h 1 0; simp at h10⟩

/-- On any nonempty type, `fun _ ↦ 0` is inhabited, `fun _ ↦ ⊤` is vacuous, and `fun _ ↦ 1` is
neither inhabited nor vacuous. -/
theorem exists_neither_isInhabitedWeight_nor_isVacuousWeight (X : Type*) [Nonempty X] :
    IsInhabitedWeight (fun _ : X ↦ (0 : ℝ≥0∞)) ∧
      IsVacuousWeight (fun _ : X ↦ (⊤ : ℝ≥0∞)) ∧
      ¬ IsInhabitedWeight (fun _ : X ↦ (1 : ℝ≥0∞)) ∧
      ¬ IsVacuousWeight (fun _ : X ↦ (1 : ℝ≥0∞)) :=
  ⟨by simp, isVacuousWeight_iff_eq_top.mpr rfl, by simp,
   fun h ↦ ENNReal.one_ne_top (isVacuousWeight_iff_forall_eq_top.mp h (Classical.arbitrary X))⟩

end Witnesses

end LawvereMetric
