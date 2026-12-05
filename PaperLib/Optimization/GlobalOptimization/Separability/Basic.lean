/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Splicing and Objective Separability

Domain-agnostic structural and variational theory of coordinate splicing, coordinate-subset
dependence, argmin separability, minimum-points-shift invariance, and additive, multiplicative,
and composite objective decompositions on product spaces `∀ i : ι, α i`:
1. **Coordinate splicing and dependence**: `coordSplice`, `DependsOnlyOn`, algebraic/box
   identities, and closure under composition, sums, and products.
2. **Argmin separability and shift invariance**: `IsArgminSeparableOn`, `IsCoordSeparableOn`,
   `HasCoordMinShiftInvarianceOn`, univariate `Function.update` equivalence, and shift invariance
   from universal single-coordinate separability.
3. **Additive separability**: `IsAdditivelySeparableOn`, block-difference isolation, exact
   telescoping, argmin separability, and singleton shift invariance.
4. **Multiplicative separability**: `IsMultiplicativelySeparableOn`, logarithmic reduction for
   positive factors, constant-strict-sign argmin separability, and `Fin 2 → ℝ` sharpness witnesses.
5. **Composite separability**: `IsCompositelySeparableOn`, `MonotoneOn` minimizer preservation,
   `StrictMonoOn` argmin-separability equivalence, and `Fin 2 → ℝ` sharpness witness.

## Main declarations

- `PaperLib.Optimization.coordSplice`, `PaperLib.Optimization.coordSplice_mem_pi`,
  `PaperLib.Optimization.DependsOnlyOn`, `PaperLib.Optimization.IsArgminSeparableOn`,
  `PaperLib.Optimization.IsCoordSeparableOn`,
  `PaperLib.Optimization.HasCoordMinShiftInvarianceOn`,
  `PaperLib.Optimization.hasCoordMinShiftInvarianceOn_of_forall_isCoordSeparableOn`.
- `PaperLib.Optimization.IsAdditivelySeparableOn`,
  `PaperLib.Optimization.IsMultiplicativelySeparableOn`,
  `PaperLib.Optimization.IsAdditivelySeparableOn.sub_eq_sum_coordSplice_sub`,
  `PaperLib.Optimization.IsAdditivelySeparableOn.isArgminSeparableOn`,
  `PaperLib.Optimization.IsAdditivelySeparableOn.hasCoordMinShiftInvarianceOn_of_singleton`,
  `PaperLib.Optimization.isAdditivelySeparableOn_log_of_pos_prod`,
  `PaperLib.Optimization.isArgminSeparableOn_prod_of_const_strict_sign`,
  `PaperLib.Optimization.not_isArgminSeparableOn_zero_absorption_fin_two`,
  `PaperLib.Optimization.not_isArgminSeparableOn_sign_changing_fin_two`.
- `PaperLib.Optimization.IsCompositelySeparableOn`,
  `PaperLib.Optimization.isMinOn_comp_of_monotoneOn`,
  `PaperLib.Optimization.isArgminSeparableOn_pi_comp_iff_of_strictMonoOn`,
  `PaperLib.Optimization.IsCompositelySeparableOn.isArgminSeparableOn`,
  `PaperLib.Optimization.not_isArgminSeparableOn_comp_monotone_max_fin_two`.
-/

public section

namespace PaperLib.Optimization

/-! ### Coordinate splicing -/

section CoordSplice

variable {ι : Type*} {α : ι → Type*}

/-- Coordinate splicing on `∀ i, α i`: `coordSplice S x y` takes `y i` for `i ∈ S` and retains
`x i` for `i ∉ S`. -/
noncomputable def coordSplice (S : Set ι) (x y : ∀ i, α i) (i : ι) : α i := by
  classical exact if i ∈ S then y i else x i

/-- Definitional unfolding of `PaperLib.Optimization.coordSplice`. -/
theorem coordSplice_def (S : Set ι) (x y : ∀ i, α i) (i : ι) :
    coordSplice S x y i = (by classical exact if i ∈ S then y i else x i) := by rfl

/-- Evaluating `coordSplice S x y` at `i ∈ S` yields `y i`. -/
@[simp, grind =] theorem coordSplice_of_mem {S : Set ι} (x y : ∀ i, α i) {i : ι} (hi : i ∈ S) :
    coordSplice S x y i = y i := by classical simp [coordSplice_def, hi]

/-- Evaluating `coordSplice S x y` at `i ∉ S` yields `x i`. -/
@[simp, grind =] theorem coordSplice_of_notMem {S : Set ι} (x y : ∀ i, α i) {i : ι} (hi : i ∉ S) :
    coordSplice S x y i = x i := by classical simp [coordSplice_def, hi]

/-- Splicing over `∅` leaves the base vector `x` unchanged. -/
@[simp, grind =] theorem coordSplice_empty (x y : ∀ i, α i) : coordSplice ∅ x y = x := by
  ext i; simp

/-- Splicing over `Set.univ` replaces every coordinate by `y`. -/
@[simp, grind =] theorem coordSplice_univ (x y : ∀ i, α i) : coordSplice Set.univ x y = y := by
  ext i; simp

/-- Splicing `x` with itself over any subset `S` returns `x`. -/
@[simp, grind =] theorem coordSplice_self (S : Set ι) (x : ∀ i, α i) : coordSplice S x x = x := by
  classical ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Left idempotence of `coordSplice` on the same subset `S`. -/
@[simp, grind =] theorem coordSplice_idem_left (S : Set ι) (x y z : ∀ i, α i) :
    coordSplice S (coordSplice S x y) z = coordSplice S x z := by
  classical ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Right idempotence of `coordSplice` on the same subset `S`. -/
@[simp, grind =] theorem coordSplice_idem_right (S : Set ι) (x y z : ∀ i, α i) :
    coordSplice S x (coordSplice S y z) = coordSplice S x z := by
  classical ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Complement symmetry: splicing over `Sᶜ` swaps the two vector arguments. -/
@[simp, grind =] theorem coordSplice_compl (S : Set ι) (x y : ∀ i, α i) :
    coordSplice Sᶜ x y = coordSplice S y x := by
  classical ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Splicing over a singleton `{i}` agrees with `Function.update x i (y i)`. -/
@[simp, grind =] theorem coordSplice_singleton_eq_update [DecidableEq ι] (i : ι)
    (x y : ∀ j, α j) : coordSplice {i} x y = Function.update x i (y i) := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Left nested associativity of coordinate splicing across subsets `S` and `T`. -/
theorem coordSplice_assoc_left (S T : Set ι) (x y z : ∀ i, α i) :
    coordSplice T (coordSplice S x y) z = coordSplice (S ∪ T) x (coordSplice T y z) := by
  classical ext i; by_cases hT : i ∈ T
  · simp [hT]
  · by_cases hS : i ∈ S <;> simp [hS, hT]

/-- Right nested associativity of coordinate splicing across subsets `S` and `T`. -/
theorem coordSplice_assoc_right (S T : Set ι) (x y z : ∀ i, α i) :
    coordSplice S x (coordSplice T y z) = coordSplice (S ∩ T) (coordSplice (S \ T) x y) z := by
  classical ext i; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Sequential splicing with the same vector `y` over `S` then `T` splices over `S ∪ T`. -/
theorem coordSplice_union_same_right (S T : Set ι) (x y : ∀ i, α i) :
    coordSplice T (coordSplice S x y) y = coordSplice (S ∪ T) x y := by
  rw [coordSplice_assoc_left, coordSplice_self]

/-- Splices over disjoint coordinate subsets `S` and `T` commute in the override slots. -/
theorem coordSplice_comm_of_disjoint {S T : Set ι} (hST : Disjoint S T) (z x y : ∀ i, α i) :
    coordSplice S (coordSplice T z x) y = coordSplice T (coordSplice S z y) x := by
  classical ext i; by_cases hS : i ∈ S
  · simp [hS, Disjoint.notMem_of_mem_left hST hS]
  · by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Cartesian box sets `Set.pi I Ω` are closed under `coordSplice` for every subset `S`. -/
theorem coordSplice_mem_pi {S I : Set ι} {Ω : ∀ i, Set (α i)} {x y : ∀ i, α i}
    (hx : x ∈ Set.pi I Ω) (hy : y ∈ Set.pi I Ω) : coordSplice S x y ∈ Set.pi I Ω := by
  classical intro i hi; by_cases hS : i ∈ S
  · simpa [hS] using hy i hi
  · simpa [hS] using hx i hi

end CoordSplice

/-! ### Coordinate-subset dependence -/

section DependsOnlyOn

variable {ι : Type*} {α : ι → Type*} {β γ : Type*}

/-- A map `f : (∀ i, α i) → β` *depends only on* `S : Set ι` if `f x = f y` whenever `x` and `y`
agree on `S`. -/
@[expose] def DependsOnlyOn (S : Set ι) (f : (∀ i, α i) → β) : Prop :=
  ∀ ⦃x y : ∀ i, α i⦄, (∀ i ∈ S, x i = y i) → f x = f y

theorem dependsOnlyOn_def (S : Set ι) (f : (∀ i, α i) → β) :
    DependsOnlyOn S f = (∀ ⦃x y : ∀ i, α i⦄, (∀ i ∈ S, x i = y i) → f x = f y) := by rfl

@[grind =] theorem dependsOnlyOn_iff {S : Set ι} {f : (∀ i, α i) → β} :
    DependsOnlyOn S f ↔ ∀ ⦃x y : ∀ i, α i⦄, (∀ i ∈ S, x i = y i) → f x = f y := Iff.rfl

/-- If `f` depends only on `S`, splicing `y` onto `S` over any base `x` evaluates to `f y`. -/
theorem DependsOnlyOn.coordSplice_right {S : Set ι} {f : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (x y : ∀ i, α i) : f (coordSplice S x y) = f y :=
  hf fun _ hi ↦ coordSplice_of_mem x y hi

/-- If `f` depends only on `S`, splicing over `Sᶜ` leaves `f x` unchanged. -/
theorem DependsOnlyOn.coordSplice_compl {S : Set ι} {f : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (x y : ∀ i, α i) : f (coordSplice Sᶜ x y) = f x := by
  rw [PaperLib.Optimization.coordSplice_compl, hf.coordSplice_right]

/-- If `f` depends only on `S` and `Disjoint S T`, splicing over `T` leaves `f x` unchanged. -/
theorem DependsOnlyOn.coordSplice_of_disjoint {S T : Set ι} {f : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (hST : Disjoint S T) (x y : ∀ i, α i) :
    f (coordSplice T x y) = f x :=
  hf fun _ hi ↦ coordSplice_of_notMem x y (Disjoint.notMem_of_mem_left hST hi)

/-- Updating a single coordinate `i ∉ S` leaves `f` invariant when `DependsOnlyOn S f`. -/
theorem DependsOnlyOn.update_of_notMem [DecidableEq ι] {S : Set ι} {f : (∀ j, α j) → β}
    (hf : DependsOnlyOn S f) {i : ι} (hi : i ∉ S) (x : ∀ j, α j) (a : α i) :
    f (Function.update x i a) = f x :=
  hf fun _ hj ↦ Function.update_of_ne (fun hji ↦ hi (by rwa [← hji])) a x

/-- Splice characterization of `DependsOnlyOn S f`: `f (coordSplice S x y) = f y` for all `x, y`. -/
theorem dependsOnlyOn_iff_coordSplice_right {S : Set ι} {f : (∀ i, α i) → β} :
    DependsOnlyOn S f ↔ ∀ x y : ∀ i, α i, f (coordSplice S x y) = f y := by
  refine ⟨fun hf x y ↦ hf.coordSplice_right x y, fun h x y hxy ↦ ?_⟩
  have hsp : coordSplice S x y = x := by
    classical ext i; by_cases hi : i ∈ S <;> simp [hi, hxy i]
  rw [← hsp, h x y]

/-- Complement-splice characterization of `DependsOnlyOn S f`. -/
theorem dependsOnlyOn_iff_coordSplice_compl {S : Set ι} {f : (∀ i, α i) → β} :
    DependsOnlyOn S f ↔ ∀ x y : ∀ i, α i, f (coordSplice Sᶜ x y) = f x := by
  rw [dependsOnlyOn_iff_coordSplice_right]
  exact ⟨fun h x y ↦ by rw [coordSplice_compl, h y x],
    fun h x y ↦ by simpa [coordSplice_compl] using h y x⟩

/-- Every constant map depends only on any subset `S`. -/
theorem dependsOnlyOn_const (S : Set ι) (b : β) : DependsOnlyOn S (fun _ : ∀ i, α i ↦ b) :=
  fun _ _ _ ↦ rfl

/-- Depending only on `∅` is equivalent to being constant on `∀ i, α i`. -/
theorem dependsOnlyOn_empty_iff {f : (∀ i, α i) → β} :
    DependsOnlyOn (∅ : Set ι) f ↔ ∀ x y : ∀ i, α i, f x = f y :=
  ⟨fun hf x y ↦ @hf x y fun _ hi ↦ False.elim hi, fun h x y _ ↦ h x y⟩

/-- Every function on `∀ i, α i` depends only on `Set.univ`. -/
theorem dependsOnlyOn_univ (f : (∀ i, α i) → β) : DependsOnlyOn Set.univ f :=
  fun _ _ h ↦ congrArg f (funext fun i ↦ h i (Set.mem_univ i))

/-- Coordinate evaluation at `i` depends only on `S` whenever `i ∈ S`. -/
theorem dependsOnlyOn_eval {i : ι} {S : Set ι} (hi : i ∈ S) :
    DependsOnlyOn S (fun x : ∀ j, α j ↦ x i) := fun _ _ h ↦ h i hi

/-- Upward monotonicity of `DependsOnlyOn` in the coordinate set. -/
theorem DependsOnlyOn.mono {S T : Set ι} {f : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (hST : S ⊆ T) : DependsOnlyOn T f :=
  fun _ _ h ↦ hf fun i hi ↦ h i (hST hi)

/-- Closure of `DependsOnlyOn` under post-composition. -/
theorem DependsOnlyOn.comp {S : Set ι} {f : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (g : β → γ) : DependsOnlyOn S (g ∘ f) :=
  fun _ _ h ↦ congrArg g (hf h)

/-- Closure of `DependsOnlyOn` under pointwise addition. -/
theorem DependsOnlyOn.add [Add β] {S : Set ι} {f g : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (hg : DependsOnlyOn S g) : DependsOnlyOn S (fun x ↦ f x + g x) :=
  fun _ _ h ↦ congrArg₂ (· + ·) (hf h) (hg h)

/-- Closure of `DependsOnlyOn` under pointwise subtraction. -/
theorem DependsOnlyOn.sub [Sub β] {S : Set ι} {f g : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (hg : DependsOnlyOn S g) : DependsOnlyOn S (fun x ↦ f x - g x) :=
  fun _ _ h ↦ congrArg₂ (· - ·) (hf h) (hg h)

/-- Closure of `DependsOnlyOn` under pointwise negation. -/
theorem DependsOnlyOn.neg [Neg β] {S : Set ι} {f : (∀ i, α i) → β} (hf : DependsOnlyOn S f) :
    DependsOnlyOn S (fun x ↦ -f x) := fun _ _ h ↦ congrArg Neg.neg (hf h)

/-- Closure of `DependsOnlyOn` under pointwise multiplication. -/
theorem DependsOnlyOn.mul [Mul β] {S : Set ι} {f g : (∀ i, α i) → β}
    (hf : DependsOnlyOn S f) (hg : DependsOnlyOn S g) : DependsOnlyOn S (fun x ↦ f x * g x) :=
  fun _ _ h ↦ congrArg₂ (· * ·) (hf h) (hg h)

/-- Closure of `DependsOnlyOn` under finite sums. -/
theorem DependsOnlyOn.sum {κ : Type*} [AddCommMonoid β] {S : Set ι} {s : Finset κ}
    {g : κ → (∀ i, α i) → β} (hg : ∀ k ∈ s, DependsOnlyOn S (g k)) :
    DependsOnlyOn S (fun x ↦ ∑ k ∈ s, g k x) :=
  fun _ _ h ↦ Finset.sum_congr rfl fun k hk ↦ hg k hk h

/-- Closure of `DependsOnlyOn` under finite products. -/
theorem DependsOnlyOn.prod {κ : Type*} [CommMonoid β] {S : Set ι} {s : Finset κ}
    {g : κ → (∀ i, α i) → β} (hg : ∀ k ∈ s, DependsOnlyOn S (g k)) :
    DependsOnlyOn S (fun x ↦ ∏ k ∈ s, g k x) :=
  fun _ _ h ↦ Finset.prod_congr rfl fun k hk ↦ hg k hk h

end DependsOnlyOn

/-! ### Argmin separability and minimum-points-shift invariance -/

section ArgminSeparability

variable {ι κ : Type*} {α : ι → Type*} {β : Type*} [Preorder β]

/-- Coordinate-group argmin separability of `f` on `Ω` across `(G k)_{k : κ}` relative to context
`c`: `x ∈ Ω` minimizes `f` on `Ω` iff for every `k : κ`, `x` minimizes
`y ↦ f (coordSplice (G k) c y)` on `Ω`. -/
@[expose] def IsArgminSeparableOn (Ω : Set (∀ i, α i)) (G : κ → Set ι) (c : ∀ i, α i)
    (f : (∀ i, α i) → β) : Prop :=
  ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
    (IsMinOn f Ω x ↔ ∀ k : κ, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω x)

theorem isArgminSeparableOn_def (Ω : Set (∀ i, α i)) (G : κ → Set ι) (c : ∀ i, α i)
    (f : (∀ i, α i) → β) :
    IsArgminSeparableOn Ω G c f = (∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ k : κ, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω x)) := by rfl

@[grind =] theorem isArgminSeparableOn_iff {Ω : Set (∀ i, α i)} {G : κ → Set ι}
    {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsArgminSeparableOn Ω G c f ↔ ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ k : κ, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω x) := Iff.rfl

/-- Single-coordinate separability of `f` on `Ω` relative to context `c`. -/
@[expose] def IsCoordSeparableOn (Ω : Set (∀ i, α i)) (c : ∀ i, α i) (f : (∀ i, α i) → β) :
    Prop :=
  ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
    (IsMinOn f Ω x ↔ ∀ i : ι, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω x)

theorem isCoordSeparableOn_def (Ω : Set (∀ i, α i)) (c : ∀ i, α i) (f : (∀ i, α i) → β) :
    IsCoordSeparableOn Ω c f = (∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ i : ι, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω x)) := by rfl

@[grind =] theorem isCoordSeparableOn_iff {Ω : Set (∀ i, α i)} {c : ∀ i, α i}
    {f : (∀ i, α i) → β} :
    IsCoordSeparableOn Ω c f ↔ ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ i : ι, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω x) := Iff.rfl

/-- `IsCoordSeparableOn` coincides with `IsArgminSeparableOn` across singletons `i ↦ {i}`. -/
theorem isCoordSeparableOn_iff_isArgminSeparableOn {Ω : Set (∀ i, α i)} {c : ∀ i, α i}
    {f : (∀ i, α i) → β} :
    IsCoordSeparableOn Ω c f ↔ IsArgminSeparableOn Ω (fun i : ι ↦ ({i} : Set ι)) c f := Iff.rfl

/-- Minimum-points-shift invariance of `f` along coordinate `i` on `Ω`: univariate minimizers along
`i` are preserved under shifting the remaining coordinates between any `c₁, c₂ ∈ Ω`. -/
@[expose] def HasCoordMinShiftInvarianceOn (Ω : Set (∀ j, α j)) (i : ι) (f : (∀ j, α j) → β) :
    Prop :=
  ∀ ⦃c₁ c₂ x : ∀ j, α j⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
    (IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x ↔
      IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x)

theorem hasCoordMinShiftInvarianceOn_def (Ω : Set (∀ j, α j)) (i : ι) (f : (∀ j, α j) → β) :
    HasCoordMinShiftInvarianceOn Ω i f = (∀ ⦃c₁ c₂ x : ∀ j, α j⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
      (IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x ↔
        IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x)) := by rfl

@[grind =] theorem hasCoordMinShiftInvarianceOn_iff {Ω : Set (∀ j, α j)} {i : ι}
    {f : (∀ j, α j) → β} :
    HasCoordMinShiftInvarianceOn Ω i f ↔ ∀ ⦃c₁ c₂ x : ∀ j, α j⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
      (IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x ↔
        IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x) := Iff.rfl

/-- Symmetric one-way criterion for `HasCoordMinShiftInvarianceOn`. -/
theorem hasCoordMinShiftInvarianceOn_iff_imp {Ω : Set (∀ j, α j)} {i : ι} {f : (∀ j, α j) → β} :
    HasCoordMinShiftInvarianceOn Ω i f ↔
      ∀ ⦃c₁ c₂ x : ∀ j, α j⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
        IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x →
        IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x :=
  ⟨fun h _ _ _ hc₁ hc₂ hx ↦ (h hc₁ hc₂ hx).mp,
    fun h _ _ _ hc₁ hc₂ hx ↦ ⟨h hc₁ hc₂ hx, h hc₂ hc₁ hx⟩⟩

/-- On `Set.pi Set.univ Ω`, minimizing the singleton-spliced slice at `c` is equivalent to `x i`
minimizing `a ↦ f (Function.update c i a)` on `Ω i`. -/
theorem isMinOn_coordSplice_singleton_pi_iff [DecidableEq ι] {Ω : ∀ j, Set (α j)}
    {c x : ∀ j, α j} (hc : c ∈ Set.pi Set.univ Ω) {i : ι} {f : (∀ j, α j) → β} :
    IsMinOn (fun y ↦ f (coordSplice {i} c y)) (Set.pi Set.univ Ω) x ↔
      IsMinOn (fun a ↦ f (Function.update c i a)) (Ω i) (x i) := by
  simp only [isMinOn_iff, coordSplice_singleton_eq_update]
  refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ h (y i) (hy i (Set.mem_univ i))⟩
  have hmem : Function.update c i a ∈ Set.pi Set.univ Ω := by
    intro j hj; by_cases hji : j = i
    · subst hji; simpa using ha
    · simpa [hji] using hc j hj
  simpa using h (Function.update c i a) hmem

/-- Contrapositive perturbation certificate: if `x` minimizes coordinate `i` at `c₁`, yet at `c₂` a
feasible probe `a ∈ Ω i` strictly improves upon `x i`, then `HasCoordMinShiftInvarianceOn` fails. -/
theorem not_hasCoordMinShiftInvarianceOn_of_lt_update [DecidableEq ι] {Ω : ∀ j, Set (α j)}
    {c₁ c₂ x : ∀ j, α j} (hc₁ : c₁ ∈ Set.pi Set.univ Ω) (hc₂ : c₂ ∈ Set.pi Set.univ Ω)
    (hx : x ∈ Set.pi Set.univ Ω) {i : ι} {a : α i} (ha : a ∈ Ω i) {f : (∀ j, α j) → β}
    (hmin : IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) (Set.pi Set.univ Ω) x)
    (hlt : f (Function.update c₂ i a) < f (Function.update c₂ i (x i))) :
    ¬ HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i f := by
  intro hshift
  have hmin₂ := (hshift hc₁ hc₂ hx).mp hmin
  rw [isMinOn_coordSplice_singleton_pi_iff hc₂] at hmin₂
  exact hlt.not_ge (hmin₂ ha)

/-- Universal single-coordinate separability across all `c ∈ Set.pi Set.univ Ω` plus existence of a
global minimizer on the box implies `HasCoordMinShiftInvarianceOn` along every coordinate `i`. -/
theorem hasCoordMinShiftInvarianceOn_of_forall_isCoordSeparableOn {Ω : ∀ j, Set (α j)}
    {f : (∀ j, α j) → β}
    (hsep : ∀ c ∈ Set.pi Set.univ Ω, IsCoordSeparableOn (Set.pi Set.univ Ω) c f)
    (hmin : ∃ m ∈ Set.pi Set.univ Ω, IsMinOn f (Set.pi Set.univ Ω) m) (i : ι) :
    HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i f := by
  rcases hmin with ⟨m, hmΩ, hmMin⟩
  rw [hasCoordMinShiftInvarianceOn_iff_imp]
  intro c₁ c₂ x hc₁ hc₂ hx hxMin
  let z : ∀ j, α j := coordSplice {i} m x
  have hzΩ : z ∈ Set.pi Set.univ Ω := coordSplice_mem_pi hmΩ hx
  have hzAll : ∀ j : ι, IsMinOn (fun y ↦ f (coordSplice {j} c₁ y)) (Set.pi Set.univ Ω) z := by
    intro j; by_cases hji : j = i
    · subst hji; intro y hy
      change f (coordSplice {j} c₁ (coordSplice {j} m x)) ≤ f (coordSplice {j} c₁ y)
      rw [coordSplice_idem_right]; exact hxMin hy
    · have hzm : coordSplice {j} c₁ z = coordSplice {j} c₁ m := by
        classical ext r; by_cases hrj : r = j
        · subst hrj; simp [z, hji]
        · simp [hrj]
      have hmSlice := ((hsep c₁ hc₁ hmΩ).mp hmMin) j
      intro y hy; change f (coordSplice {j} c₁ z) ≤ f (coordSplice {j} c₁ y)
      rw [hzm]; exact hmSlice hy
  have hzSlice₂ := ((hsep c₂ hc₂ hzΩ).mp ((hsep c₁ hc₁ hzΩ).mpr hzAll)) i
  intro y hy
  have hle : f (coordSplice {i} c₂ z) ≤ f (coordSplice {i} c₂ y) := hzSlice₂ hy
  rwa [coordSplice_idem_right {i} c₂ m x] at hle

end ArgminSeparability

/-! ### Additive separability -/

section AdditiveSeparabilityDefs

variable {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommMonoid β]

/-- Additive separability of `f` on `Ω` across pairwise disjoint coordinate blocks
`(G k)_{k ∈ s}`. -/
@[expose] def IsAdditivelySeparableOn (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι)
    (f : (∀ i, α i) → β) : Prop :=
  (s : Set κ).PairwiseDisjoint G ∧
    ∃ g : κ → (∀ i, α i) → β,
      (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∑ k ∈ s, g k x

theorem isAdditivelySeparableOn_def (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι)
    (f : (∀ i, α i) → β) :
    IsAdditivelySeparableOn Ω s G f = ((s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β,
        (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∑ k ∈ s, g k x) := by rfl

@[grind =] theorem isAdditivelySeparableOn_iff {Ω : Set (∀ i, α i)} {s : Finset κ}
    {G : κ → Set ι} {f : (∀ i, α i) → β} :
    IsAdditivelySeparableOn Ω s G f ↔ (s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β,
        (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∑ k ∈ s, g k x := Iff.rfl

/-- Constructor for `IsAdditivelySeparableOn` from an explicit sum `∑ k ∈ s, g k x`. -/
theorem IsAdditivelySeparableOn.of_sum (Ω : Set (∀ i, α i)) {s : Finset κ} {G : κ → Set ι}
    {g : κ → (∀ i, α i) → β} (hdisj : (s : Set κ).PairwiseDisjoint G)
    (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k)) :
    IsAdditivelySeparableOn Ω s G (fun x ↦ ∑ k ∈ s, g k x) := ⟨hdisj, g, hdep, fun _ _ ↦ rfl⟩
end AdditiveSeparabilityDefs

section AdditiveTelescoping

variable {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommGroup β]

/-- Block-difference isolation: splicing block `G k` from `c` to `x` changes `f` by
`g k x - g k c`. -/
theorem coordSplice_sub_eq_of_sum_dependsOnlyOn {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∑ k ∈ s, g k x)
    {c x : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω)
    {k : κ} (hk : k ∈ s) :
    f (coordSplice (G k) c x) - f c = g k x - g k c := by
  classical
  rw [hf _ (coordSplice_mem_pi hc hx), hf c hc, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ s,
      g j (coordSplice (G k) c x) - g j c = if j = k then g k x - g k c else 0 := by
    intro j hj; by_cases hjk : j = k
    · subst hjk; simp [(hdep j hj).coordSplice_right c x]
    · simp [hjk, (hdep j hj).coordSplice_of_disjoint (hdisj hj hk hjk) c x]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s k]; simp [hk]

private lemma coordSplice_sub_coordSplice_eq {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∑ k ∈ s, g k x)
    {c x y : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω)
    (hy : y ∈ Set.pi Set.univ Ω) {k : κ} (hk : k ∈ s) :
    f (coordSplice (G k) c y) - f (coordSplice (G k) c x) = g k y - g k x := by
  have h1 := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hf hc hy hk
  have h2 := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hf hc hx hk
  calc
    f (coordSplice (G k) c y) - f (coordSplice (G k) c x)
        = (f (coordSplice (G k) c y) - f c) - (f (coordSplice (G k) c x) - f c) := by abel
    _ = (g k y - g k c) - (g k x - g k c) := by rw [h1, h2]
    _ = g k y - g k x := by abel

/-- Exact additive telescoping `f x - f c = ∑ k ∈ s, (f (coordSplice (G k) c x) - f c)` on a box. -/
theorem IsAdditivelySeparableOn.sub_eq_sum_coordSplice_sub {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {f : (∀ i, α i) → β}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) s G f)
    {c x : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω) :
    f x - f c = ∑ k ∈ s, (f (coordSplice (G k) c x) - f c) := by
  rcases hf with ⟨hdisj, g, hdep, hsum⟩
  have hcongr : ∑ k ∈ s, (f (coordSplice (G k) c x) - f c) = ∑ k ∈ s, (g k x - g k c) :=
    Finset.sum_congr rfl fun k hk ↦
      coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hsum hc hx hk
  rw [hcongr, Finset.sum_sub_distrib, ← hsum x hx, ← hsum c hc]

end AdditiveTelescoping

section AdditiveArgmin

variable {ι κ : Type*} {α : ι → Type*} {β : Type*}
  [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]

/-- Every additively separable function on `Set.pi Set.univ Ω` is argmin-separable across `(G k)`
relative to every context `c ∈ Set.pi Set.univ Ω`. -/
theorem IsAdditivelySeparableOn.isArgminSeparableOn {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {f : (∀ i, α i) → β}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) s G f)
    {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) (fun k : s ↦ G k) c f := by
  rcases hf with ⟨hdisj, g, hdep, hsum⟩
  intro x hx; constructor
  · intro hxMin ⟨k, hk⟩ y hy
    have hzDiff := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hsum hx hy hk
    have hnonneg : 0 ≤ g k y - g k x := hzDiff ▸ sub_nonneg.mpr (hxMin (coordSplice_mem_pi hx hy))
    exact sub_nonneg.mp
      ((coordSplice_sub_coordSplice_eq hdisj hdep hsum hc hx hy hk).symm ▸ hnonneg)
  · intro hSlices y hy
    refine sub_nonneg.mp ?_
    rw [hsum y hy, hsum x hx, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [← coordSplice_sub_coordSplice_eq hdisj hdep hsum hc hx hy hk]
    exact sub_nonneg.mpr (hSlices ⟨k, hk⟩ hy)

/-- `Fintype`-indexed specialization of `IsAdditivelySeparableOn.isArgminSeparableOn`. -/
theorem IsAdditivelySeparableOn.isArgminSeparableOn_fintype [Fintype κ] {Ω : ∀ i, Set (α i)}
    {G : κ → Set ι} {f : (∀ i, α i) → β}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) Finset.univ G f)
    {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  have hsub := hf.isArgminSeparableOn hc
  intro x hx; rw [hsub hx]
  exact ⟨fun h k ↦ h ⟨k, Finset.mem_univ k⟩, fun h ⟨k, _⟩ ↦ h k⟩

/-- Any singleton block `G k₀ = {i}` in an additively separable decomposition on `Set.pi Set.univ Ω`
satisfies `HasCoordMinShiftInvarianceOn`. -/
theorem IsAdditivelySeparableOn.hasCoordMinShiftInvarianceOn_of_singleton {Ω : ∀ j, Set (α j)}
    {s : Finset κ} {G : κ → Set ι} {f : (∀ j, α j) → β}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) s G f)
    {k₀ : κ} (hk₀ : k₀ ∈ s) {i : ι} (hGi : G k₀ = {i}) :
    HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i f := by
  rcases hf with ⟨hdisj, g, hdep, hsum⟩
  rw [hasCoordMinShiftInvarianceOn_iff_imp]
  intro c₁ c₂ x hc₁ hc₂ hx hxMin y hy
  have heq : f (coordSplice {i} c₂ y) - f (coordSplice {i} c₂ x) =
      f (coordSplice {i} c₁ y) - f (coordSplice {i} c₁ x) := by
    rw [← hGi, coordSplice_sub_coordSplice_eq hdisj hdep hsum hc₂ hx hy hk₀,
      coordSplice_sub_coordSplice_eq hdisj hdep hsum hc₁ hx hy hk₀]
  exact sub_nonneg.mp (heq ▸ sub_nonneg.mpr (hxMin hy))

/-- Full single-coordinate additive separability across `i ↦ {i}` implies `IsCoordSeparableOn` at
every context `c ∈ Set.pi Set.univ Ω`. -/
theorem IsAdditivelySeparableOn.isCoordSeparableOn [Fintype ι] {Ω : ∀ i, Set (α i)}
    {f : (∀ i, α i) → β}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) Finset.univ (fun i : ι ↦ ({i} : Set ι)) f)
    {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c f := hf.isArgminSeparableOn_fintype hc

end AdditiveArgmin

/-! ### Multiplicative separability and sign sharpness -/

section MultiplicativeDefs

variable {ι κ : Type*} {α : ι → Type*} {β : Type*} [CommMonoid β]

/-- Multiplicative block factorization of `f` on `Ω` across pairwise disjoint coordinate blocks
`(G k)_{k ∈ s}`. -/
@[expose] def IsMultiplicativelySeparableOn (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι)
    (f : (∀ i, α i) → β) : Prop :=
  (s : Set κ).PairwiseDisjoint G ∧
    ∃ g : κ → (∀ i, α i) → β,
      (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∏ k ∈ s, g k x

theorem isMultiplicativelySeparableOn_def (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι)
    (f : (∀ i, α i) → β) :
    IsMultiplicativelySeparableOn Ω s G f = ((s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β,
        (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∏ k ∈ s, g k x) := by rfl

@[grind =] theorem isMultiplicativelySeparableOn_iff {Ω : Set (∀ i, α i)} {s : Finset κ}
    {G : κ → Set ι} {f : (∀ i, α i) → β} :
    IsMultiplicativelySeparableOn Ω s G f ↔ (s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β,
        (∀ k ∈ s, DependsOnlyOn (G k) (g k)) ∧ ∀ x ∈ Ω, f x = ∏ k ∈ s, g k x := Iff.rfl

/-- Constructor for `IsMultiplicativelySeparableOn` from an explicit product `∏ k ∈ s, g k x`. -/
theorem IsMultiplicativelySeparableOn.of_prod (Ω : Set (∀ i, α i)) {s : Finset κ} {G : κ → Set ι}
    {g : κ → (∀ i, α i) → β} (hdisj : (s : Set κ).PairwiseDisjoint G)
    (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k)) :
    IsMultiplicativelySeparableOn Ω s G (fun x ↦ ∏ k ∈ s, g k x) := ⟨hdisj, g, hdep, fun _ _ ↦ rfl⟩
end MultiplicativeDefs

section MultiplicativeLogReduction

variable {ι κ : Type*} {α : ι → Type*}

/-- When every factor `g k` is strictly positive on `Ω`, `f` is strictly positive on `Ω` and
`Real.log (f x) = ∑ k ∈ s, Real.log (g k x)` for all `x ∈ Ω`. -/
theorem pos_and_log_eq_sum_of_pos_prod {Ω : Set (∀ i, α i)} {s : Finset κ}
    {g : κ → (∀ i, α i) → ℝ} {f : (∀ i, α i) → ℝ}
    (hpos : ∀ k ∈ s, ∀ x ∈ Ω, 0 < g k x) (hf : ∀ x ∈ Ω, f x = ∏ k ∈ s, g k x) :
    (∀ x ∈ Ω, 0 < f x) ∧ ∀ x ∈ Ω, Real.log (f x) = ∑ k ∈ s, Real.log (g k x) :=
  ⟨fun x hx ↦ hf x hx ▸ Finset.prod_pos fun k hk ↦ hpos k hk x hx,
    fun x hx ↦ by rw [hf x hx, Real.log_prod fun k hk ↦ (hpos k hk x hx).ne']⟩

/-- Logarithmic reduction of strictly positive real product decompositions to additive
separability. -/
theorem isAdditivelySeparableOn_log_of_pos_prod {Ω : Set (∀ i, α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → ℝ} {f : (∀ i, α i) → ℝ}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hpos : ∀ k ∈ s, ∀ x ∈ Ω, 0 < g k x) (hf : ∀ x ∈ Ω, f x = ∏ k ∈ s, g k x) :
    IsAdditivelySeparableOn Ω s G (fun x ↦ Real.log (f x)) :=
  ⟨hdisj, fun k x ↦ Real.log (g k x), fun k hk ↦ (hdep k hk).comp Real.log,
    (pos_and_log_eq_sum_of_pos_prod hpos hf).2⟩

end MultiplicativeLogReduction

section MultiplicativeConstStrictSign

variable {ι κ : Type*} {α : ι → Type*} {β : Type*} [CommRing β]

private lemma prod_coordSplice_eq_signed [DecidableEq κ] {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ k ∈ s, g k x)
    (σ : κ → β) (hσ : ∀ k ∈ s, σ k = 1 ∨ σ k = -1)
    {u w : ∀ i, α i} (hu : u ∈ Set.pi Set.univ Ω) (hw : w ∈ Set.pi Set.univ Ω)
    {k : κ} (hk : k ∈ s) :
    f (coordSplice (G k) u w) =
      (∏ j ∈ s, σ j) * ((∏ j ∈ s.erase k, σ j * g j u) * (σ k * g k w)) := by
  have hsp : coordSplice (G k) u w ∈ Set.pi Set.univ Ω := coordSplice_mem_pi hu hw
  have hsq : ∀ j ∈ s, σ j * (σ j * g j (coordSplice (G k) u w)) = g j (coordSplice (G k) u w) := by
    intro j hj; rcases hσ j hj with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hprod_eq : f (coordSplice (G k) u w) =
      (∏ j ∈ s, σ j) * ∏ j ∈ s, (σ j * g j (coordSplice (G k) u w)) := by
    rw [hf _ hsp, ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl hsq).symm
  have herase_congr : ∏ j ∈ s.erase k, (σ j * g j (coordSplice (G k) u w)) =
      ∏ j ∈ s.erase k, (σ j * g j u) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [(hdep j (Finset.mem_of_mem_erase hj)).coordSplice_of_disjoint
      (hdisj (Finset.mem_of_mem_erase hj) hk (Finset.ne_of_mem_erase hj)) u w]
  rw [hprod_eq, ← Finset.mul_prod_erase s (fun j ↦ σ j * g j (coordSplice (G k) u w)) hk,
    (hdep k hk).coordSplice_right u w, herase_congr]
  ring

variable [LinearOrder β] [IsStrictOrderedRing β]

private lemma exists_sign_factors {D : Set (∀ i, α i)} (s : Finset κ) {g : κ → (∀ i, α i) → β}
    (hsign : ∀ k ∈ s, (∀ x ∈ D, 0 < g k x) ∨ (∀ x ∈ D, g k x < 0)) :
    ∃ σ : κ → β, (∀ k ∈ s, σ k = 1 ∨ σ k = -1) ∧ (∀ k ∈ s, ∀ x ∈ D, 0 < σ k * g k x) ∧
      ((∏ k ∈ s, σ k) = 1 ∨ (∏ k ∈ s, σ k) = -1) := by
  classical
  let σ : κ → β := fun k ↦ if ∀ x ∈ D, 0 < g k x then 1 else -1
  have hσ_val : ∀ k ∈ s, σ k = 1 ∨ σ k = -1 := fun k _ ↦ by dsimp only [σ]; split_ifs <;> simp
  have hp_pos : ∀ k ∈ s, ∀ x ∈ D, 0 < σ k * g k x := by
    intro k hk x hx; dsimp only [σ]; split_ifs with h
    · simpa using h x hx
    · exact (hsign k hk).elim (fun hp ↦ False.elim (h hp))
        (fun hn ↦ by simpa using neg_pos.mpr (hn x hx))
  have htot : ∀ t : Finset κ, (∀ k ∈ t, σ k = 1 ∨ σ k = -1) →
      (∏ k ∈ t, σ k) = 1 ∨ (∏ k ∈ t, σ k) = -1 := by
    intro t; induction t using Finset.cons_induction with
    | empty => exact fun _ ↦ Or.inl Finset.prod_empty
    | cons a r _ ih =>
      intro htr; rw [Finset.prod_cons]
      rcases htr a (Finset.mem_cons_self a r) with ha1 | ham1 <;>
        rcases ih (fun k hk ↦ htr k (Finset.mem_cons_of_mem hk)) with hr1 | hrm1
      · exact Or.inl (by simp [ha1, hr1])
      · exact Or.inr (by simp [ha1, hrm1])
      · exact Or.inr (by simp [ham1, hr1])
      · exact Or.inl (by simp [ham1, hrm1])
  exact ⟨σ, hσ_val, hp_pos, htot s hσ_val⟩

private lemma prod_coordSplice_transfer {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ k ∈ s, g k x)
    (σ : κ → β) (hσ : ∀ k ∈ s, σ k = 1 ∨ σ k = -1)
    (hp_pos : ∀ k ∈ s, ∀ x ∈ Set.pi Set.univ Ω, 0 < σ k * g k x)
    (htot : (∏ j ∈ s, σ j) = 1 ∨ (∏ j ∈ s, σ j) = -1)
    {u v x y : ∀ i, α i} (hu : u ∈ Set.pi Set.univ Ω) (hv : v ∈ Set.pi Set.univ Ω)
    (hx : x ∈ Set.pi Set.univ Ω) (hy : y ∈ Set.pi Set.univ Ω) {k : κ} (hk : k ∈ s)
    (hle : f (coordSplice (G k) u x) ≤ f (coordSplice (G k) u y)) :
    f (coordSplice (G k) v x) ≤ f (coordSplice (G k) v y) := by
  classical
  have hPu : 0 < ∏ j ∈ s.erase k, σ j * g j u :=
    Finset.prod_pos fun j hj ↦ hp_pos j (Finset.mem_of_mem_erase hj) u hu
  have hPv : 0 < ∏ j ∈ s.erase k, σ j * g j v :=
    Finset.prod_pos fun j hj ↦ hp_pos j (Finset.mem_of_mem_erase hj) v hv
  rw [prod_coordSplice_eq_signed hdisj hdep hf σ hσ hu hx hk,
    prod_coordSplice_eq_signed hdisj hdep hf σ hσ hu hy hk] at hle
  rw [prod_coordSplice_eq_signed hdisj hdep hf σ hσ hv hx hk,
    prod_coordSplice_eq_signed hdisj hdep hf σ hσ hv hy hk]
  rcases htot with htot1 | htotm1
  · simp only [htot1, one_mul] at hle ⊢
    exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hle hPu) hPv.le
  · simp only [htotm1, neg_one_mul, neg_le_neg_iff] at hle ⊢
    exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hle hPu) hPv.le

/-- Constant-strict-sign multiplicative argmin separability: whenever every factor `g k` (`k ∈ s`)
is either strictly positive across all of `Set.pi Set.univ Ω` or strictly negative across all of
`Set.pi Set.univ Ω`, `f` is argmin-separable on `Set.pi Set.univ Ω` across `(G k)_{k : s}` at every
context `c ∈ Set.pi Set.univ Ω`. -/
theorem isArgminSeparableOn_prod_of_const_strict_sign {Ω : ∀ i, Set (α i)} {s : Finset κ}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hsign : ∀ k ∈ s,
      (∀ x ∈ Set.pi Set.univ Ω, 0 < g k x) ∨ (∀ x ∈ Set.pi Set.univ Ω, g k x < 0))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ k ∈ s, g k x)
    {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) (fun k : s ↦ G k) c f := by
  classical
  rcases exists_sign_factors s hsign with ⟨σ, hσ_val, hp_pos, htot_cases⟩
  have hf_signed : ∀ x ∈ Set.pi Set.univ Ω, f x = (∏ k ∈ s, σ k) * ∏ k ∈ s, (σ k * g k x) := by
    intro x hx; rw [hf x hx, ← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun k hk ↦ ?_).symm
    rcases hσ_val k hk with h1 | hm1
    · simp [h1]
    · simp [hm1]
  intro x hx; constructor
  · intro hxMin ⟨k, hk⟩ y hy
    have hzx : f (coordSplice (G k) x x) ≤ f (coordSplice (G k) x y) := by
      simpa using hxMin (coordSplice_mem_pi hx hy)
    exact prod_coordSplice_transfer hdisj hdep hf σ hσ_val hp_pos htot_cases hx hc hx hy hk hzx
  · intro hSlices y hy
    change f x ≤ f y
    rw [hf_signed x hx, hf_signed y hy]
    rcases htot_cases with htot1 | htotm1
    · simp only [htot1, one_mul]
      refine Finset.prod_le_prod₀ (fun k hk ↦ (hp_pos k hk x hx).le) fun k hk ↦ ?_
      have hPc : 0 < ∏ j ∈ s.erase k, σ j * g j c :=
        Finset.prod_pos fun j hj ↦ hp_pos j (Finset.mem_of_mem_erase hj) c hc
      have hle : f (coordSplice (G k) c x) ≤ f (coordSplice (G k) c y) := hSlices ⟨k, hk⟩ hy
      rw [prod_coordSplice_eq_signed hdisj hdep hf σ hσ_val hc hx hk,
        prod_coordSplice_eq_signed hdisj hdep hf σ hσ_val hc hy hk, htot1, one_mul, one_mul] at hle
      exact le_of_mul_le_mul_left hle hPc
    · simp only [htotm1, neg_one_mul, neg_le_neg_iff]
      refine Finset.prod_le_prod₀ (fun k hk ↦ (hp_pos k hk y hy).le) fun k hk ↦ ?_
      have hPc : 0 < ∏ j ∈ s.erase k, σ j * g j c :=
        Finset.prod_pos fun j hj ↦ hp_pos j (Finset.mem_of_mem_erase hj) c hc
      have hle : f (coordSplice (G k) c x) ≤ f (coordSplice (G k) c y) := hSlices ⟨k, hk⟩ hy
      rw [prod_coordSplice_eq_signed hdisj hdep hf σ hσ_val hc hx hk,
        prod_coordSplice_eq_signed hdisj hdep hf σ hσ_val hc hy hk,
        htotm1, neg_one_mul, neg_one_mul, neg_le_neg_iff] at hle
      exact le_of_mul_le_mul_left hle hPc

/-- `Fintype`-indexed specialization of `isArgminSeparableOn_prod_of_const_strict_sign`. -/
theorem isArgminSeparableOn_prod_fintype_of_const_strict_sign [Fintype κ] {Ω : ∀ i, Set (α i)}
    {G : κ → Set ι} {g : κ → (∀ i, α i) → β} {f : (∀ i, α i) → β}
    (hdisj : (Set.univ : Set κ).PairwiseDisjoint G) (hdep : ∀ k : κ, DependsOnlyOn (G k) (g k))
    (hsign : ∀ k : κ,
      (∀ x ∈ Set.pi Set.univ Ω, 0 < g k x) ∨ (∀ x ∈ Set.pi Set.univ Ω, g k x < 0))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ k : κ, g k x)
    {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  have hsub := isArgminSeparableOn_prod_of_const_strict_sign (s := Finset.univ)
    (by simpa using hdisj) (fun k _ ↦ hdep k) (fun k _ ↦ hsign k) hf hc
  intro x hx; rw [hsub hx]
  exact ⟨fun h k ↦ h ⟨k, Finset.mem_univ k⟩, fun h ⟨k, _⟩ ↦ h k⟩

/-- Singleton-block minimum-points-shift invariance for constant-strict-sign products. -/
theorem hasCoordMinShiftInvarianceOn_prod_of_const_strict_sign {Ω : ∀ j, Set (α j)}
    {s : Finset κ} {G : κ → Set ι} {g : κ → (∀ j, α j) → β} {f : (∀ j, α j) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ k ∈ s, DependsOnlyOn (G k) (g k))
    (hsign : ∀ k ∈ s,
      (∀ x ∈ Set.pi Set.univ Ω, 0 < g k x) ∨ (∀ x ∈ Set.pi Set.univ Ω, g k x < 0))
    (hf : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ k ∈ s, g k x)
    {k₀ : κ} (hk₀ : k₀ ∈ s) {i : ι} (hGi : G k₀ = {i}) :
    HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i f := by
  classical
  rcases exists_sign_factors s hsign with ⟨σ, hσ_val, hp_pos, htot_cases⟩
  rw [hasCoordMinShiftInvarianceOn_iff_imp]
  intro c₁ c₂ x hc₁ hc₂ hx hxMin y hy
  have hle₁ : f (coordSplice (G k₀) c₁ x) ≤ f (coordSplice (G k₀) c₁ y) := by
    simpa [hGi] using hxMin hy
  simpa [hGi] using prod_coordSplice_transfer hdisj hdep hf σ hσ_val hp_pos htot_cases
    hc₁ hc₂ hx hy hk₀ hle₁

end MultiplicativeConstStrictSign

/-! ### Sharpness counterexamples for relaxed multiplicative sign hypotheses -/

section MultiplicativeCounterexamples

/-- Zero-absorption sharpness counterexample on `Fin 2 → ℝ`: `f x = (x 0 - 1)^2 * (x 1 - 1)^2` has
nonnegative coordinate factors on `[0, 1]²`, yet at `c = (1, 1)` the point `x₀ = (0, 0)` minimizes
both spliced slices (`0`) while `f (0, 0) = 1 > 0 = f (1, 1)`, refuting `IsArgminSeparableOn`. -/
theorem not_isArgminSeparableOn_zero_absorption_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    let G : Fin 2 → Set (Fin 2) := fun k ↦ {k}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 * (x 1 - 1) ^ 2
    let c : Fin 2 → ℝ := fun _ ↦ 1; let x₀ : Fin 2 → ℝ := fun _ ↦ 0
    c ∈ Ω ∧ x₀ ∈ Ω ∧ IsMultiplicativelySeparableOn Ω Finset.univ G f ∧
      (∀ k : Fin 2, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω x₀) ∧
      f c < f x₀ ∧ ¬ IsArgminSeparableOn Ω G c f := by
  intro Ω G f c x₀
  have hcΩ : c ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hx₀Ω : x₀ ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hmul : IsMultiplicativelySeparableOn Ω Finset.univ G f := by
    refine ⟨fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij, fun k x ↦ (x k - 1) ^ 2, ?_,
      fun x _ ↦ by simp [f, Fin.prod_univ_two]⟩
    intro k _ x y hxy; dsimp only; rw [hxy k (Set.mem_singleton k)]
  have hSlices : ∀ k : Fin 2, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω x₀ := by
    intro k y _; fin_cases k <;> simp [G, f, c, x₀]
  have hlt : f c < f x₀ := by norm_num [f, c, x₀]
  exact ⟨hcΩ, hx₀Ω, hmul, hSlices, hlt, fun hsep ↦
    not_le_of_gt hlt (((hsep hx₀Ω).mpr hSlices) hcΩ)⟩

/-- Sign-changing factor sharpness counterexample on `Fin 2 → ℝ`: `f x = x 0 * x 1` on `[-1, 1]²`
at `c = (1, 1)` has `xstar = (-1, -1)` minimizing both spliced slices (`-1`) while
`f (-1, -1) = 1 > -1 = f (-1, 1)`, refuting `IsArgminSeparableOn` and
`HasCoordMinShiftInvarianceOn`. -/
theorem not_isArgminSeparableOn_sign_changing_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
    let G : Fin 2 → Set (Fin 2) := fun k ↦ {k}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let c : Fin 2 → ℝ := fun _ ↦ 1; let xstar : Fin 2 → ℝ := fun _ ↦ -1
    let xalt : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    c ∈ Ω ∧ xstar ∈ Ω ∧ xalt ∈ Ω ∧ IsMultiplicativelySeparableOn Ω Finset.univ G f ∧
      (∀ k : Fin 2, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω xstar) ∧
      f xalt < f xstar ∧ ¬ IsArgminSeparableOn Ω G c f ∧ ¬ HasCoordMinShiftInvarianceOn Ω 0 f := by
  intro Ω G f c xstar xalt
  have hcΩ : c ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hxstarΩ : xstar ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hxaltΩ : xalt ∈ Ω := fun i _ ↦ by fin_cases i <;> simp [xalt]
  have hmul : IsMultiplicativelySeparableOn Ω Finset.univ G f :=
    ⟨fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij, fun k x ↦ x k,
      fun k _ ↦ dependsOnlyOn_eval (Set.mem_singleton k),
      fun x _ ↦ by simp [f, Fin.prod_univ_two]⟩
  have hSlices : ∀ k : Fin 2, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) Ω xstar := by
    intro k y hy; have hyk : -1 ≤ y k := (hy k (Set.mem_univ k)).1
    fin_cases k <;> simpa [G, f, c, xstar] using hyk
  have hlt : f xalt < f xstar := by norm_num [f, xalt, xstar]
  have hnotShift : ¬ HasCoordMinShiftInvarianceOn Ω 0 f :=
    not_hasCoordMinShiftInvarianceOn_of_lt_update hcΩ hxstarΩ hxstarΩ (a := (1 : ℝ))
      ⟨by norm_num, by norm_num⟩ (hSlices 0) (by norm_num [f, xstar, Function.update])
  exact ⟨hcΩ, hxstarΩ, hxaltΩ, hmul, hSlices, hlt,
    fun hsep ↦ not_le_of_gt hlt (((hsep hxstarΩ).mpr hSlices) hxaltΩ), hnotShift⟩
end MultiplicativeCounterexamples

/-! ### Composite separability and strict-monotonicity sharpness -/

section CompositeSeparability

variable {ι κ : Type*} {α : ι → Type*}

/-- Composite separability of `f` on `Ω` across `(G k)_{k : κ}` relative to context `c`: `f` agrees
on `Ω` with `H ∘ g` for an argmin-separable `g` and `StrictMonoOn H (g '' Ω)`. -/
@[expose] def IsCompositelySeparableOn {β : Type*} [Preorder β] (Ω : Set (∀ i, α i))
    (G : κ → Set ι) (c : ∀ i, α i) (f : (∀ i, α i) → β) : Prop :=
  ∃ (g : (∀ i, α i) → β) (H : β → β),
    IsArgminSeparableOn Ω G c g ∧ StrictMonoOn H (g '' Ω) ∧ ∀ x ∈ Ω, f x = H (g x)

theorem isCompositelySeparableOn_def {β : Type*} [Preorder β] (Ω : Set (∀ i, α i))
    (G : κ → Set ι) (c : ∀ i, α i) (f : (∀ i, α i) → β) :
    IsCompositelySeparableOn Ω G c f = (∃ (g : (∀ i, α i) → β) (H : β → β),
      IsArgminSeparableOn Ω G c g ∧ StrictMonoOn H (g '' Ω) ∧ ∀ x ∈ Ω, f x = H (g x)) := by rfl

@[grind =] theorem isCompositelySeparableOn_iff {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsCompositelySeparableOn Ω G c f ↔ ∃ (g : (∀ i, α i) → β) (H : β → β),
      IsArgminSeparableOn Ω G c g ∧ StrictMonoOn H (g '' Ω) ∧ ∀ x ∈ Ω, f x = H (g x) := Iff.rfl

/-- Forward minimizer preservation under an outer map `H` that is monotone on `g '' Ω`. -/
theorem isMinOn_comp_of_monotoneOn {X β γ : Type*} [Preorder β] [Preorder γ] {Ω : Set X}
    {g : X → β} {H : β → γ} (hH : MonotoneOn H (g '' Ω)) {x : X} (hx : x ∈ Ω)
    (hmin : IsMinOn g Ω x) : IsMinOn (H ∘ g) Ω x :=
  fun _ hy ↦ hH (Set.mem_image_of_mem g hx) (Set.mem_image_of_mem g hy) (hmin hy)

/-- Forward spliced-slice minimizer preservation on a Cartesian box under `MonotoneOn H`. -/
theorem isMinOn_coordSplice_comp_of_monotoneOn {β γ : Type*} [Preorder β] [Preorder γ]
    {Ω : ∀ i, Set (α i)} {S : Set ι} {c x : ∀ i, α i}
    (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω) {g : (∀ i, α i) → β} {H : β → γ}
    (hH : MonotoneOn H (g '' Set.pi Set.univ Ω))
    (hmin : IsMinOn (fun y ↦ g (coordSplice S c y)) (Set.pi Set.univ Ω) x) :
    IsMinOn (fun y ↦ (H ∘ g) (coordSplice S c y)) (Set.pi Set.univ Ω) x :=
  fun _ hy ↦ hH (Set.mem_image_of_mem g (coordSplice_mem_pi hc hx))
    (Set.mem_image_of_mem g (coordSplice_mem_pi hc hy)) (hmin hy)

/-- Exact minimizer equivalence under `StrictMonoOn H (g '' Ω)` when `β` is linearly ordered. -/
theorem isMinOn_comp_iff_of_strictMonoOn {X β γ : Type*} [LinearOrder β] [Preorder γ] {Ω : Set X}
    {g : X → β} {H : β → γ} (hH : StrictMonoOn H (g '' Ω)) {x : X} (hx : x ∈ Ω) :
    IsMinOn (H ∘ g) Ω x ↔ IsMinOn g Ω x := by
  simp only [isMinOn_iff, Function.comp_apply]
  exact forall₂_congr fun y hy ↦
    hH.le_iff_le (Set.mem_image_of_mem g hx) (Set.mem_image_of_mem g hy)

/-- Exact spliced-slice minimizer equivalence on `Set.pi Set.univ Ω` under `StrictMonoOn H`. -/
theorem isMinOn_coordSplice_pi_comp_iff_of_strictMonoOn {β γ : Type*} [LinearOrder β] [Preorder γ]
    {Ω : ∀ i, Set (α i)} {S : Set ι} {c x : ∀ i, α i}
    (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω) {g : (∀ i, α i) → β} {H : β → γ}
    (hH : StrictMonoOn H (g '' Set.pi Set.univ Ω)) :
    IsMinOn (fun y ↦ (H ∘ g) (coordSplice S c y)) (Set.pi Set.univ Ω) x ↔
      IsMinOn (fun y ↦ g (coordSplice S c y)) (Set.pi Set.univ Ω) x := by
  simp only [isMinOn_iff, Function.comp_apply]
  exact forall₂_congr fun y hy ↦ hH.le_iff_le
    (Set.mem_image_of_mem g (coordSplice_mem_pi hc hx))
    (Set.mem_image_of_mem g (coordSplice_mem_pi hc hy))

/-- Exact argmin-separability equivalence on `Set.pi Set.univ Ω` under `StrictMonoOn H`. -/
theorem isArgminSeparableOn_pi_comp_iff_of_strictMonoOn {β γ : Type*} [LinearOrder β] [Preorder γ]
    {Ω : ∀ i, Set (α i)} {G : κ → Set ι} {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω)
    {g : (∀ i, α i) → β} {H : β → γ} (hH : StrictMonoOn H (g '' Set.pi Set.univ Ω)) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c (H ∘ g) ↔
      IsArgminSeparableOn (Set.pi Set.univ Ω) G c g := by
  simp only [isArgminSeparableOn_iff]; refine forall₂_congr fun x hx ↦ ?_
  rw [isMinOn_comp_iff_of_strictMonoOn hH hx]
  exact iff_congr Iff.rfl
    (forall_congr' fun k ↦ isMinOn_coordSplice_pi_comp_iff_of_strictMonoOn hc hx hH)

/-- Exact single-coordinate separability equivalence on `Set.pi Set.univ Ω` under
`StrictMonoOn H`. -/
theorem isCoordSeparableOn_pi_comp_iff_of_strictMonoOn {β γ : Type*} [LinearOrder β] [Preorder γ]
    {Ω : ∀ i, Set (α i)} {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω)
    {g : (∀ i, α i) → β} {H : β → γ} (hH : StrictMonoOn H (g '' Set.pi Set.univ Ω)) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (H ∘ g) ↔
      IsCoordSeparableOn (Set.pi Set.univ Ω) c g :=
  isArgminSeparableOn_pi_comp_iff_of_strictMonoOn hc hH

/-- Exact minimum-points-shift invariance equivalence on `Set.pi Set.univ Ω` under
`StrictMonoOn H`. -/
theorem hasCoordMinShiftInvarianceOn_pi_comp_iff_of_strictMonoOn {β γ : Type*}
    [LinearOrder β] [Preorder γ] {Ω : ∀ j, Set (α j)} {i : ι}
    {g : (∀ j, α j) → β} {H : β → γ} (hH : StrictMonoOn H (g '' Set.pi Set.univ Ω)) :
    HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i (H ∘ g) ↔
      HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i g := by
  simp only [hasCoordMinShiftInvarianceOn_iff]
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ forall_congr' fun x ↦ ?_
  refine imp_congr_right fun hc₁ ↦ imp_congr_right fun hc₂ ↦ imp_congr_right fun hx ↦ ?_
  rw [isMinOn_coordSplice_pi_comp_iff_of_strictMonoOn hc₁ hx hH,
    isMinOn_coordSplice_pi_comp_iff_of_strictMonoOn hc₂ hx hH]

/-- Every compositely separable function on `Set.pi Set.univ Ω` is argmin-separable at `c`. -/
theorem IsCompositelySeparableOn.isArgminSeparableOn {β : Type*} [LinearOrder β]
    {Ω : ∀ i, Set (α i)} {G : κ → Set ι} {c : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω)
    {f : (∀ i, α i) → β} (hf : IsCompositelySeparableOn (Set.pi Set.univ Ω) G c f) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  rcases hf with ⟨g, H, hgSep, hH, hfg⟩
  have hcomp := (isArgminSeparableOn_pi_comp_iff_of_strictMonoOn hc hH).mpr hgSep
  intro x hx
  have hMinEq : IsMinOn f (Set.pi Set.univ Ω) x ↔ IsMinOn (H ∘ g) (Set.pi Set.univ Ω) x := by
    simp only [isMinOn_iff, Function.comp_apply]
    exact forall₂_congr fun y hy ↦ by rw [hfg x hx, hfg y hy]
  have hSliceEq : (∀ k : κ, IsMinOn (fun y ↦ f (coordSplice (G k) c y)) (Set.pi Set.univ Ω) x) ↔
      ∀ k : κ, IsMinOn (fun y ↦ (H ∘ g) (coordSplice (G k) c y)) (Set.pi Set.univ Ω) x := by
    refine forall_congr' fun k ↦ ?_; simp only [isMinOn_iff, Function.comp_apply]
    exact forall₂_congr fun y hy ↦ by
      rw [hfg _ (coordSplice_mem_pi hc hx), hfg _ (coordSplice_mem_pi hc hy)]
  rw [hMinEq, hSliceEq]; exact hcomp hx

/-- Non-strict monotone outer map sharpness counterexample on `Fin 2 → ℝ`: `g x = x 0 + x 1` is
additively and argmin-separable on `[-1, 1]²` at every context and `H t = max t 0` is monotone on
`ℝ`, yet at `c = (-1, -1)` the point `xstar = (1, 1)` minimizes both spliced slices (`0`) while
`(H ∘ g) (1, 1) = 2 > 0 = (H ∘ g) (-1, -1)`, refuting `IsArgminSeparableOn` for `H ∘ g`. -/
theorem not_isArgminSeparableOn_comp_monotone_max_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
    let G : Fin 2 → Set (Fin 2) := fun k ↦ {k}; let H : ℝ → ℝ := fun t ↦ max t 0
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    let c : Fin 2 → ℝ := fun _ ↦ -1; let xstar : Fin 2 → ℝ := fun _ ↦ 1
    Monotone H ∧ IsAdditivelySeparableOn Ω Finset.univ G g ∧
      (∀ u ∈ Ω, IsArgminSeparableOn Ω G u g) ∧ c ∈ Ω ∧ xstar ∈ Ω ∧
      (∀ k : Fin 2, IsMinOn (fun y ↦ (H ∘ g) (coordSplice (G k) c y)) Ω xstar) ∧
      (H ∘ g) c < (H ∘ g) xstar ∧ ¬ IsArgminSeparableOn Ω G c (H ∘ g) := by
  intro Ω G H g c xstar
  have hgAdd : IsAdditivelySeparableOn Ω Finset.univ G g :=
    ⟨fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij, fun k x ↦ x k,
      fun k _ ↦ dependsOnlyOn_eval (Set.mem_singleton k), fun x _ ↦ by simp [g, Fin.sum_univ_two]⟩
  have hcΩ : c ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hxstarΩ : xstar ∈ Ω := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hSlices : ∀ k : Fin 2, IsMinOn (fun y ↦ (H ∘ g) (coordSplice (G k) c y)) Ω xstar := by
    intro k y _; fin_cases k <;> simp [G, H, g, c, xstar]
  have hlt : (H ∘ g) c < (H ∘ g) xstar := by norm_num [H, g, c, xstar]
  exact ⟨fun _ _ hab ↦ max_le_max_right 0 hab, hgAdd,
    fun _ hu ↦ hgAdd.isArgminSeparableOn_fintype hu,
    hcΩ, hxstarΩ, hSlices, hlt, fun hsep ↦ not_le_of_gt hlt (((hsep hxstarΩ).mpr hSlices) hcΩ)⟩
end CompositeSeparability

end PaperLib.Optimization
