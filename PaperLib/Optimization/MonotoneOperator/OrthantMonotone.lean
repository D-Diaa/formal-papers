/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Coordinatewise Monotone Objectives and Coercive Attainment on the Nonnegative Orthant

Reusable optimization theory for the nonnegative orthant `nonnegOrthant n = {x | ∀ i, 0 ≤ x i}`,
coordinatewise monotone (`IsCoordMono`) and strictly coordinatewise monotone (`IsCoordStrictMono`)
objectives, and coercive global minimum attainment for lower semicontinuous functionals on closed
subsets of topological spaces.

## Main declarations

* `OrthantMonotone.nonnegOrthant`, `OrthantMonotone.mem_nonnegOrthant_iff`,
  `OrthantMonotone.isClosed_nonnegOrthant`, `OrthantMonotone.zero_mem_nonnegOrthant`:
  the nonnegative orthant in `n → ℝ` and its basic closure and nonemptiness API.
* `OrthantMonotone.IsCoordMono`, `OrthantMonotone.IsCoordStrictMono`,
  `OrthantMonotone.isCoordMono_iff_monotoneOn`,
  `OrthantMonotone.isCoordStrictMono_iff_strictMonoOn`,
  `OrthantMonotone.isCoordMono_iff_update`, `OrthantMonotone.isCoordStrictMono_iff_update`:
  coordinatewise (strict) monotonicity on the nonnegative orthant, product-order equivalences, and
  single-coordinate update characterizations on finite index types.
* `OrthantMonotone.isCoordStrictMono_sum`, `OrthantMonotone.isCoordStrictMono_sum_rpow`,
  `OrthantMonotone.isCoordMono_finset_sup'`, `OrthantMonotone.isCoordMono_weighted_sum`,
  `OrthantMonotone.isCoordStrictMono_weighted_sum`:
  canonical coordinatewise monotone objectives, positive linear combinations, and compositions.
* `OrthantMonotone.exists_isLeast_of_lowerSemicontinuousOn_of_tendsto_cocompact`,
  `OrthantMonotone.exists_isLeast_of_continuousOn_of_tendsto_cocompact`,
  `OrthantMonotone.exists_isLeast_comp_nonneg_of_lowerSemicontinuousOn`:
  coercive global minimum attainment for lower semicontinuous and continuous objectives and
  compositions with continuous coercive maps into the nonnegative orthant.
* `OrthantMonotone.IsCoordMono.tendsto_cocompact_iff_tendsto_axis`,
  `OrthantMonotone.tendsto_nonnegOrthant_sum_cocompact`,
  `OrthantMonotone.tendsto_nonnegOrthant_sup_cocompact`,
  `OrthantMonotone.tendsto_nonnegOrthant_sum_rpow_cocompact`:
  axis-ray coercivity equivalence and coercivity of canonical orthant objectives.
* `OrthantMonotone.isCoordStrictMono_sum_fin_two`,
  `OrthantMonotone.isCoordMono_and_not_isCoordStrictMono_max_fin_two`,
  `OrthantMonotone.not_isCoordMono_sub_fin_two`,
  `OrthantMonotone.exists_isLeast_sum_fin_two_nonnegOrthant`,
  `OrthantMonotone.not_exists_isLeast_exp_neg_Ici`:
  non-vacuity and sharpness witnesses on `Fin 2 → ℝ` and `[0, ∞)`.
-/

@[expose] public section

open Filter Set Topology

namespace OrthantMonotone

/-! ### Nonnegative orthant -/

section NonnegOrthant

variable {n : Type*}

/-- The nonnegative orthant `{x : n → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (n : Type*) : Set (n → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional equation for `OrthantMonotone.nonnegOrthant`. -/
theorem nonnegOrthant_def (n : Type*) :
    nonnegOrthant n = {x : n → ℝ | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {x : n → ℝ} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Characterization of `nonnegOrthant n` as the Cartesian product of `[0, ∞)`. -/
theorem nonnegOrthant_eq_univ_pi (n : Type*) :
    nonnegOrthant n = Set.univ.pi (fun _ : n ↦ Set.Ici (0 : ℝ)) := by
  ext x
  simp only [mem_nonnegOrthant_iff, Set.mem_univ_pi, Set.mem_Ici]

/-- The nonnegative orthant `nonnegOrthant n` is closed in the product topology on `n → ℝ`. -/
theorem isClosed_nonnegOrthant (n : Type*) : IsClosed (nonnegOrthant n) := by
  rw [nonnegOrthant_eq_univ_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

/-- The origin belongs to `nonnegOrthant n`. -/
theorem zero_mem_nonnegOrthant (n : Type*) : (0 : n → ℝ) ∈ nonnegOrthant n :=
  fun _ ↦ le_rfl

/-- The nonnegative orthant `nonnegOrthant n` is nonempty. -/
theorem nonnegOrthant_nonempty (n : Type*) : (nonnegOrthant n).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant n⟩

/-- Updating a coordinate of a point in `nonnegOrthant n` with a nonnegative value preserves
membership in `nonnegOrthant n`. -/
theorem update_mem_nonnegOrthant [DecidableEq n] {x : n → ℝ} (hx : x ∈ nonnegOrthant n)
    (i : n) {t : ℝ} (ht : 0 ≤ t) : Function.update x i t ∈ nonnegOrthant n := by
  intro j
  by_cases hji : j = i
  · subst hji; simpa using ht
  · simpa [Function.update_of_ne hji] using hx j

end NonnegOrthant

/-! ### Coordinatewise monotonicity predicates and characterizations -/

section CoordMono

variable {n : Type*}

/-- Coordinatewise monotonicity of `f : (n → ℝ) → ℝ` on `nonnegOrthant n`: whenever `x, y` lie in
`nonnegOrthant n` and `x i ≤ y i` for all `i`, one has `f x ≤ f y`. -/
def IsCoordMono (f : (n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n, (∀ i, x i ≤ y i) → f x ≤ f y

/-- Definitional equation for `OrthantMonotone.IsCoordMono`. -/
theorem isCoordMono_def (f : (n → ℝ) → ℝ) :
    IsCoordMono f =
      (∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n, (∀ i, x i ≤ y i) → f x ≤ f y) := rfl

@[simp, grind =]
theorem isCoordMono_iff {f : (n → ℝ) → ℝ} :
    IsCoordMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n, (∀ i, x i ≤ y i) → f x ≤ f y := Iff.rfl

/-- Strict coordinatewise monotonicity of `f : (n → ℝ) → ℝ` on `nonnegOrthant n`: whenever `x, y`
lie in `nonnegOrthant n`, `x i ≤ y i` for all `i`, and `x i < y i` for some `i`, one has
`f x < f y`. -/
def IsCoordStrictMono (f : (n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n,
    (∀ i, x i ≤ y i) → (∃ i, x i < y i) → f x < f y

/-- Definitional equation for `OrthantMonotone.IsCoordStrictMono`. -/
theorem isCoordStrictMono_def (f : (n → ℝ) → ℝ) :
    IsCoordStrictMono f =
      (∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n,
        (∀ i, x i ≤ y i) → (∃ i, x i < y i) → f x < f y) := rfl

@[simp, grind =]
theorem isCoordStrictMono_iff {f : (n → ℝ) → ℝ} :
    IsCoordStrictMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ y ∈ nonnegOrthant n,
        (∀ i, x i ≤ y i) → (∃ i, x i < y i) → f x < f y := Iff.rfl

/-- Apply coordinatewise monotonicity to two points in `nonnegOrthant n`. -/
theorem IsCoordMono.le_of_forall_le {f : (n → ℝ) → ℝ} (hf : IsCoordMono f)
    {x y : n → ℝ} (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n)
    (hxy : ∀ i, x i ≤ y i) : f x ≤ f y :=
  hf x hx y hy hxy

/-- Apply strict coordinatewise monotonicity to two points in `nonnegOrthant n`. -/
theorem IsCoordStrictMono.lt_of_le_of_exists_lt {f : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f)
    {x y : n → ℝ} (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n)
    (hxy : ∀ i, x i ≤ y i) (hlt : ∃ i, x i < y i) : f x < f y :=
  hf x hx y hy hxy hlt

/-- Every strictly coordinatewise monotone function on `nonnegOrthant n` is coordinatewise
monotone. -/
theorem IsCoordStrictMono.isCoordMono {f : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f) :
    IsCoordMono f := by
  intro x hx y hy hxy
  by_cases hlt : ∃ i, x i < y i
  · exact (hf x hx y hy hxy hlt).le
  · push Not at hlt
    rw [show x = y from funext fun i ↦ le_antisymm (hxy i) (hlt i)]

/-- Coordinatewise monotonicity transfers along functions agreeing on `nonnegOrthant n`. -/
theorem IsCoordMono.congr {f g : (n → ℝ) → ℝ} (hf : IsCoordMono f)
    (hfg : EqOn f g (nonnegOrthant n)) : IsCoordMono g := fun x hx y hy hxy ↦ by
  rw [← hfg hx, ← hfg hy]
  exact hf x hx y hy hxy

/-- Strict coordinatewise monotonicity transfers along functions agreeing on `nonnegOrthant n`. -/
theorem IsCoordStrictMono.congr {f g : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f)
    (hfg : EqOn f g (nonnegOrthant n)) : IsCoordStrictMono g := fun x hx y hy hxy hlt ↦ by
  rw [← hfg hx, ← hfg hy]
  exact hf x hx y hy hxy hlt

/-- `IsCoordMono f` is equivalent to `MonotoneOn f (nonnegOrthant n)` with respect to the product
partial order on `n → ℝ`. -/
theorem isCoordMono_iff_monotoneOn {f : (n → ℝ) → ℝ} :
    IsCoordMono f ↔ MonotoneOn f (nonnegOrthant n) :=
  Iff.rfl

/-- `IsCoordStrictMono f` is equivalent to `StrictMonoOn f (nonnegOrthant n)` with respect to the
product partial order on `n → ℝ`. -/
theorem isCoordStrictMono_iff_strictMonoOn {f : (n → ℝ) → ℝ} :
    IsCoordStrictMono f ↔ StrictMonoOn f (nonnegOrthant n) := by
  refine ⟨fun hf x hx y hy hlt ↦ ?_, fun hf x hx y hy hle hlt ↦ hf hx hy (Pi.lt_def.mpr ⟨hle, hlt⟩)⟩
  rw [Pi.lt_def] at hlt
  exact hf x hx y hy hlt.1 hlt.2

/-- On a finite index type `n`, coordinatewise monotonicity is equivalent to monotonicity under
every single-coordinate increase `Function.update x i t` (`x i ≤ t`). -/
theorem isCoordMono_iff_update [Finite n] [DecidableEq n] {f : (n → ℝ) → ℝ} :
    IsCoordMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ i : n, ∀ t : ℝ, x i ≤ t → f x ≤ f (Function.update x i t) := by
  have := Fintype.ofFinite n
  constructor
  · intro hf x hx i t hxt
    refine hf x hx _ (update_mem_nonnegOrthant hx i ((hx i).trans hxt)) fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using hxt
    · simp [Function.update_of_ne hji]
  · intro hupd x hx y hy hxy
    have hstep : ∀ s : Finset n, f x ≤ f (fun i ↦ if i ∈ s then y i else x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        let z : n → ℝ := fun i ↦ if i ∈ s then y i else x i
        have hz : z ∈ nonnegOrthant n := fun i ↦ by
          dsimp [z]; split_ifs <;> [exact hy i; exact hx i]
        have hEq : Function.update z a (y a) = fun i ↦ if i ∈ insert a s then y i else x i := by
          ext i
          by_cases hia : i = a
          · subst hia; simp
          · simp [z, hia]
        exact ih.trans (hEq ▸ hupd z hz a (y a) (by simpa [z, ha] using hxy a))
    simpa using hstep Finset.univ

/-- On a finite index type `n`, strict coordinatewise monotonicity is equivalent to strict
monotonicity under every strict single-coordinate increase `Function.update x i t` (`x i < t`). -/
theorem isCoordStrictMono_iff_update [Finite n] [DecidableEq n] {f : (n → ℝ) → ℝ} :
    IsCoordStrictMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ i : n, ∀ t : ℝ, x i < t → f x < f (Function.update x i t) := by
  constructor
  · intro hf x hx i t hxt
    refine hf x hx _ (update_mem_nonnegOrthant hx i ((hx i).trans hxt.le))
      (fun j ↦ ?_) ⟨i, by simpa using hxt⟩
    by_cases hji : j = i
    · subst hji; simpa using hxt.le
    · simp [Function.update_of_ne hji]
  · intro hupd
    have hmono : IsCoordMono f := isCoordMono_iff_update.mpr fun x hx i t hxt ↦ by
      rcases hxt.eq_or_lt with rfl | hlt
      · simp
      · exact (hupd x hx i t hlt).le
    intro x hx y hy hxy ⟨i₀, hi₀⟩
    refine (hupd x hx i₀ (y i₀) hi₀).trans_le
      (hmono _ (update_mem_nonnegOrthant hx i₀ (hy i₀)) y hy fun j ↦ ?_)
    by_cases hji : j = i₀
    · subst hji; simp
    · simpa [Function.update_of_ne hji] using hxy j

/-- On a finite index type `n`, coordinatewise monotonicity is equivalent to `MonotoneOn` along
every coordinate ray `[0, ∞)`. -/
theorem isCoordMono_iff_monotoneOn_update [Finite n] [DecidableEq n] {f : (n → ℝ) → ℝ} :
    IsCoordMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ i : n,
        MonotoneOn (fun t ↦ f (Function.update x i t)) (Set.Ici 0) := by
  rw [isCoordMono_iff_update]
  refine ⟨fun h x hx i s hs t _ hst ↦ ?_, fun h x hx i t hxt ↦ ?_⟩
  · simpa [Function.update_idem] using
      h (Function.update x i s) (update_mem_nonnegOrthant hx i hs) i t (by simpa using hst)
  · simpa using h x hx i (hx i) ((hx i).trans hxt) hxt

/-- On a finite index type `n`, strict coordinatewise monotonicity is equivalent to `StrictMonoOn`
along every coordinate ray `[0, ∞)`. -/
theorem isCoordStrictMono_iff_strictMonoOn_update [Finite n] [DecidableEq n] {f : (n → ℝ) → ℝ} :
    IsCoordStrictMono f ↔
      ∀ x ∈ nonnegOrthant n, ∀ i : n,
        StrictMonoOn (fun t ↦ f (Function.update x i t)) (Set.Ici 0) := by
  rw [isCoordStrictMono_iff_update]
  refine ⟨fun h x hx i s hs t _ hst ↦ ?_, fun h x hx i t hxt ↦ ?_⟩
  · simpa [Function.update_idem] using
      h (Function.update x i s) (update_mem_nonnegOrthant hx i hs) i t (by simpa using hst)
  · simpa using h x hx i (hx i) ((hx i).trans hxt.le) hxt

end CoordMono

/-! ### Closure operations and canonical examples -/

section Examples

variable {n : Type*}

/-- The sum of two coordinatewise monotone functions is coordinatewise monotone. -/
theorem IsCoordMono.add {f g : (n → ℝ) → ℝ} (hf : IsCoordMono f) (hg : IsCoordMono g) :
    IsCoordMono (fun x ↦ f x + g x) :=
  fun x hx y hy hxy ↦ add_le_add (hf x hx y hy hxy) (hg x hx y hy hxy)

/-- The sum of two strictly coordinatewise monotone functions is strictly coordinatewise
monotone. -/
theorem IsCoordStrictMono.add {f g : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f)
    (hg : IsCoordStrictMono g) : IsCoordStrictMono (fun x ↦ f x + g x) :=
  fun x hx y hy hxy hlt ↦ add_lt_add (hf x hx y hy hxy hlt) (hg x hx y hy hxy hlt)

/-- Adding a coordinatewise monotone function to a strictly coordinatewise monotone function
preserves strict coordinatewise monotonicity. -/
theorem IsCoordStrictMono.add_isCoordMono {f g : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f)
    (hg : IsCoordMono g) : IsCoordStrictMono (fun x ↦ f x + g x) :=
  fun x hx y hy hxy hlt ↦ add_lt_add_of_lt_of_le (hf x hx y hy hxy hlt) (hg x hx y hy hxy)

/-- Adding a strictly coordinatewise monotone function to a coordinatewise monotone function
yields a strictly coordinatewise monotone function. -/
theorem IsCoordMono.add_isCoordStrictMono {f g : (n → ℝ) → ℝ} (hf : IsCoordMono f)
    (hg : IsCoordStrictMono g) : IsCoordStrictMono (fun x ↦ f x + g x) :=
  fun x hx y hy hxy hlt ↦ add_lt_add_of_le_of_lt (hf x hx y hy hxy) (hg x hx y hy hxy hlt)

/-- Multiplying a coordinatewise monotone function by a nonnegative scalar preserves coordinatewise
monotonicity. -/
theorem IsCoordMono.const_mul {f : (n → ℝ) → ℝ} (hf : IsCoordMono f) {c : ℝ} (hc : 0 ≤ c) :
    IsCoordMono (fun x ↦ c * f x) :=
  fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hf x hx y hy hxy) hc

/-- Multiplying a strictly coordinatewise monotone function by a positive scalar preserves strict
coordinatewise monotonicity. -/
theorem IsCoordStrictMono.const_mul {f : (n → ℝ) → ℝ} (hf : IsCoordStrictMono f)
    {c : ℝ} (hc : 0 < c) : IsCoordStrictMono (fun x ↦ c * f x) :=
  fun x hx y hy hxy hlt ↦ mul_lt_mul_of_pos_left (hf x hx y hy hxy hlt) hc

/-- Any nonnegative finite linear combination of coordinatewise monotone functions is coordinatewise
monotone. -/
theorem isCoordMono_sum_family {ι : Type*} {s : Finset ι} {c : ι → ℝ} {F : ι → (n → ℝ) → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hF : ∀ j ∈ s, IsCoordMono (F j)) :
    IsCoordMono (fun x ↦ ∑ j ∈ s, c j * F j x) := fun x hx y hy hxy ↦
  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hF j hj x hx y hy hxy) (hc j hj)

/-- Any nonempty positive finite linear combination of strictly coordinatewise monotone functions
is strictly coordinatewise monotone. -/
theorem isCoordStrictMono_sum_family {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ι → ℝ} {F : ι → (n → ℝ) → ℝ} (hc : ∀ j ∈ s, 0 < c j)
    (hF : ∀ j ∈ s, IsCoordStrictMono (F j)) :
    IsCoordStrictMono (fun x ↦ ∑ j ∈ s, c j * F j x) := fun x hx y hy hxy hlt ↦ by
  obtain ⟨j₀, hj₀⟩ := hs
  exact Finset.sum_lt_sum
    (fun j hj ↦ mul_le_mul_of_nonneg_left ((hF j hj).isCoordMono x hx y hy hxy) (hc j hj).le)
    ⟨j₀, hj₀, mul_lt_mul_of_pos_left (hF j₀ hj₀ x hx y hy hxy hlt) (hc j₀ hj₀)⟩

/-- Post-composition of a coordinatewise monotone function with a monotone scalar function is
coordinatewise monotone. -/
theorem IsCoordMono.comp_monotone {f : (n → ℝ) → ℝ} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hf : IsCoordMono f) : IsCoordMono (φ ∘ f) :=
  fun x hx y hy hxy ↦ hφ (hf x hx y hy hxy)

/-- Post-composition of a strictly coordinatewise monotone function with a strictly monotone scalar
function is strictly coordinatewise monotone. -/
theorem IsCoordStrictMono.comp_strictMono {f : (n → ℝ) → ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hf : IsCoordStrictMono f) : IsCoordStrictMono (φ ∘ f) :=
  fun x hx y hy hxy hlt ↦ hφ (hf x hx y hy hxy hlt)

/-- Post-composition of a coordinatewise monotone function with a scalar function monotone on a
range set `s` is coordinatewise monotone. -/
theorem IsCoordMono.comp_monotoneOn {f : (n → ℝ) → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : MonotoneOn φ s) (hf : IsCoordMono f) (hmaps : MapsTo f (nonnegOrthant n) s) :
    IsCoordMono (φ ∘ f) :=
  fun x hx y hy hxy ↦ hφ (hmaps hx) (hmaps hy) (hf x hx y hy hxy)

/-- Post-composition of a strictly coordinatewise monotone function with a scalar function strictly
monotone on a range set `s` is strictly coordinatewise monotone. -/
theorem IsCoordStrictMono.comp_strictMonoOn {f : (n → ℝ) → ℝ} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : StrictMonoOn φ s) (hf : IsCoordStrictMono f) (hmaps : MapsTo f (nonnegOrthant n) s) :
    IsCoordStrictMono (φ ∘ f) :=
  fun x hx y hy hxy hlt ↦ hφ (hmaps hx) (hmaps hy) (hf x hx y hy hxy hlt)

/-- A nonnegative weighted coordinate sum `x ↦ ∑ i, w i * x i` is coordinatewise monotone. -/
theorem isCoordMono_weighted_sum [Fintype n] {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsCoordMono (fun x : n → ℝ ↦ ∑ i, w i * x i) := fun _ _ _ _ hxy ↦
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hw i)

/-- A positive weighted coordinate sum `x ↦ ∑ i, w i * x i` is strictly coordinatewise monotone. -/
theorem isCoordStrictMono_weighted_sum [Fintype n] {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    IsCoordStrictMono (fun x : n → ℝ ↦ ∑ i, w i * x i) := fun _ _ _ _ hxy ⟨i₀, hi₀⟩ ↦
  Finset.sum_lt_sum
    (fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hw i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw i₀)⟩

/-- The unweighted coordinate sum `x ↦ ∑ i, x i` is strictly coordinatewise monotone on
`nonnegOrthant n`. -/
theorem isCoordStrictMono_sum [Fintype n] :
    IsCoordStrictMono (fun x : n → ℝ ↦ ∑ i, x i) := fun _ _ _ _ hxy ⟨i₀, hi₀⟩ ↦
  Finset.sum_lt_sum (fun i _ ↦ hxy i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- For `0 < p`, the power sum `x ↦ ∑ i, (x i) ^ p` is strictly coordinatewise monotone on
`nonnegOrthant n`. -/
theorem isCoordStrictMono_sum_rpow [Fintype n] {p : ℝ} (hp : 0 < p) :
    IsCoordStrictMono (fun x : n → ℝ ↦ ∑ i, (x i) ^ p) := fun _ hx _ _ hxy ⟨i₀, hi₀⟩ ↦
  Finset.sum_lt_sum
    (fun i _ ↦ Real.rpow_le_rpow (hx i) (hxy i) hp.le)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_lt_rpow (hx i₀) hi₀ hp⟩

/-- On a nonempty finite index type `n`, the coordinate maximum `x ↦ Finset.univ.sup' hne x` is
coordinatewise monotone on `nonnegOrthant n`. -/
theorem isCoordMono_finset_sup' [Fintype n] (hne : (Finset.univ : Finset n).Nonempty) :
    IsCoordMono (fun x : n → ℝ ↦ Finset.univ.sup' hne x) := fun _ _ y _ hxy ↦
  Finset.sup'_le hne _ fun i hi ↦ (hxy i).trans (Finset.le_sup' y hi)

end Examples

/-! ### Coercive lower-semicontinuous global attainment -/

section CoerciveAttainment

/-- A lower semicontinuous real-valued function on a closed nonempty subset `S` of a topological
space `α` that tends to `+∞` along `cocompact α ⊓ 𝓟 S` attains its global minimum on `S`. -/
theorem exists_isLeast_of_lowerSemicontinuousOn_of_tendsto_cocompact
    {α : Type*} [TopologicalSpace α] {S : Set α} {g : α → ℝ}
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hg_lsc : LowerSemicontinuousOn g S)
    (hg_coercive : Tendsto g (cocompact α ⊓ 𝓟 S) atTop) :
    ∃ x ∈ S, IsLeast (g '' S) (g x) := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hev : ∀ᶠ x in cocompact α ⊓ 𝓟 S, g x₀ ≤ g x :=
    hg_coercive.eventually (eventually_ge_atTop (g x₀))
  rcases (hasBasis_cocompact.inf_principal S).eventually_iff.1 hev with ⟨K, hK, hKg⟩
  have hsub : insert x₀ (K ∩ S) ⊆ S := insert_subset_iff.2 ⟨hx₀, inter_subset_right⟩
  obtain ⟨x, hxT, hxmin⟩ :=
    (hg_lsc.mono hsub).exists_isMinOn (insert_nonempty x₀ _) ((hK.inter_right hS_closed).insert x₀)
  refine ⟨x, hsub hxT, ⟨⟨x, hsub hxT, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hyS, rfl⟩
  by_cases hyK : y ∈ K
  · exact hxmin (Or.inr ⟨hyK, hyS⟩)
  · exact (hxmin (Or.inl rfl)).trans (hKg ⟨hyK, hyS⟩)

/-- A continuous real-valued function on a closed nonempty subset `S` of a topological space `α`
that tends to `+∞` along `cocompact α ⊓ 𝓟 S` attains its global minimum on `S`. -/
theorem exists_isLeast_of_continuousOn_of_tendsto_cocompact
    {α : Type*} [TopologicalSpace α] {S : Set α} {g : α → ℝ}
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hg_cont : ContinuousOn g S)
    (hg_coercive : Tendsto g (cocompact α ⊓ 𝓟 S) atTop) :
    ∃ x ∈ S, IsLeast (g '' S) (g x) :=
  exists_isLeast_of_lowerSemicontinuousOn_of_tendsto_cocompact
    hS_closed hS_ne hg_cont.lowerSemicontinuousOn hg_coercive

/-- Composition attainment on the nonnegative orthant: if `f : (n → ℝ) → ℝ` is lower
semicontinuous and coercive on `nonnegOrthant n`, and `φ : α → (n → ℝ)` is continuous on a closed
nonempty set `S`, maps `S` into `nonnegOrthant n`, and sends `cocompact α ⊓ 𝓟 S` into
`cocompact (n → ℝ)`, then `f ∘ φ` attains its global minimum on `S`. -/
theorem exists_isLeast_comp_nonneg_of_lowerSemicontinuousOn
    {α n : Type*} [TopologicalSpace α] {S : Set α} {φ : α → (n → ℝ)} {f : (n → ℝ) → ℝ}
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hf_lsc : LowerSemicontinuousOn f (nonnegOrthant n))
    (hf_coercive : Tendsto f (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) atTop)
    (hφ_cont : ContinuousOn φ S)
    (hφ_maps : MapsTo φ S (nonnegOrthant n))
    (hφ_coercive : Tendsto φ (cocompact α ⊓ 𝓟 S) (cocompact (n → ℝ))) :
    ∃ x ∈ S, IsLeast ((f ∘ φ) '' S) (f (φ x)) := by
  have hφ_inf : Tendsto φ (cocompact α ⊓ 𝓟 S) (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) :=
    tendsto_inf.2 ⟨hφ_coercive, hφ_maps.tendsto.mono_left inf_le_right⟩
  exact exists_isLeast_of_lowerSemicontinuousOn_of_tendsto_cocompact
    hS_closed hS_ne (hf_lsc.comp hφ_cont hφ_maps) (hf_coercive.comp hφ_inf)

/-- The positive `i`-th coordinate ray `t ↦ Function.update 0 i t` tends to
`cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)` as `t → +∞`. -/
theorem tendsto_update_zero_cocompact {n : Type*} [DecidableEq n] (i : n) :
    Tendsto (Function.update (0 : n → ℝ) i) atTop (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) := by
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨B, hB⟩ := (hK.image (continuous_apply i)).bddAbove
    refine (eventually_gt_atTop B).mono fun t ht hmem ↦ ?_
    have hle : (Function.update (0 : n → ℝ) i t) i ≤ B :=
      hB ⟨Function.update (0 : n → ℝ) i t, hmem, rfl⟩
    simp only [Function.update_self] at hle
    exact not_lt_of_ge hle ht
  · rw [tendsto_principal]
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      update_mem_nonnegOrthant (zero_mem_nonnegOrthant n) i ht

/-- A coordinatewise monotone objective on `nonnegOrthant n` (`[DecidableEq n]`) is coercive along
`cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)` if and only if it tends to `+∞` along every positive
coordinate ray `t ↦ f (Function.update 0 i t)`. -/
theorem IsCoordMono.tendsto_cocompact_iff_tendsto_axis {n : Type*} [DecidableEq n]
    {f : (n → ℝ) → ℝ} (hf : IsCoordMono f) :
    Tendsto f (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) atTop ↔
      ∀ i : n, Tendsto (fun t : ℝ ↦ f (Function.update 0 i t)) atTop atTop := by
  refine ⟨fun h i ↦ h.comp (tendsto_update_zero_cocompact i), fun haxis ↦ ?_⟩
  rw [tendsto_atTop]
  intro M
  have hR : ∀ i : n, ∃ R : ℝ, 0 ≤ R ∧ ∀ t, R ≤ t → M ≤ f (Function.update 0 i t) := fun i ↦ by
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((haxis i).eventually (eventually_ge_atTop M))
    exact ⟨max R 0, le_max_right R 0, fun t ht ↦ hR t ((le_max_left R 0).trans ht)⟩
  choose R _ hR_ge using hR
  let K : Set (n → ℝ) := Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) (R i)
  refine (hasBasis_cocompact.inf_principal (nonnegOrthant n)).eventually_iff.2
    ⟨K, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
  rintro x ⟨hxK, hxnn⟩
  have hex : ∃ i : n, R i < x i := by
    by_contra hnot
    push Not at hnot
    exact hxK fun i _ ↦ ⟨hxnn i, hnot i⟩
  obtain ⟨i, hi⟩ := hex
  have hupd_mem : Function.update (0 : n → ℝ) i (x i) ∈ nonnegOrthant n :=
    update_mem_nonnegOrthant (zero_mem_nonnegOrthant n) i (hxnn i)
  have hupd_le : ∀ j, Function.update (0 : n → ℝ) i (x i) j ≤ x j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hxnn j]
  exact (hR_ge i (x i) hi.le).trans (hf _ hupd_mem x hxnn hupd_le)

/-- On a finite index type `n`, the coordinate sum `x ↦ ∑ i, x i` is coercive on
`nonnegOrthant n`. -/
theorem tendsto_nonnegOrthant_sum_cocompact {n : Type*} [Fintype n] :
    Tendsto (fun x : n → ℝ ↦ ∑ i, x i) (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) atTop := by
  classical
  rw [isCoordStrictMono_sum.isCoordMono.tendsto_cocompact_iff_tendsto_axis]
  intro i
  have hfun : (fun t : ℝ ↦ ∑ j : n, Function.update (0 : n → ℝ) i t j) = id := by
    ext t; simp [Function.update_apply]
  rw [hfun]
  exact tendsto_id

/-- On a nonempty finite index type `n`, the coordinate maximum `x ↦ Finset.univ.sup' hne x` is
coercive on `nonnegOrthant n`. -/
theorem tendsto_nonnegOrthant_sup_cocompact {n : Type*} [Fintype n]
    (hne : (Finset.univ : Finset n).Nonempty) :
    Tendsto (fun x : n → ℝ ↦ Finset.univ.sup' hne x)
      (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) atTop := by
  classical
  rw [(isCoordMono_finset_sup' hne).tendsto_cocompact_iff_tendsto_axis]
  intro i
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_) tendsto_id
  calc id t = Function.update (0 : n → ℝ) i t i := by simp
    _ ≤ Finset.univ.sup' hne (Function.update (0 : n → ℝ) i t) :=
      Finset.le_sup' (f := Function.update (0 : n → ℝ) i t) (Finset.mem_univ i)

/-- On a finite index type `n`, for `0 < p`, the power sum `x ↦ ∑ i, (x i) ^ p` is coercive on
`nonnegOrthant n`. -/
theorem tendsto_nonnegOrthant_sum_rpow_cocompact {n : Type*} [Fintype n] {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : n → ℝ ↦ ∑ i, (x i) ^ p)
      (cocompact (n → ℝ) ⊓ 𝓟 (nonnegOrthant n)) atTop := by
  classical
  rw [(isCoordStrictMono_sum_rpow hp).isCoordMono.tendsto_cocompact_iff_tendsto_axis]
  intro i
  have hfun : (fun t : ℝ ↦ ∑ j : n, (Function.update (0 : n → ℝ) i t j) ^ p) =
      fun t : ℝ ↦ t ^ p := by
    ext t
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Function.update_of_ne hji, Real.zero_rpow hp.ne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hfun]
  exact tendsto_rpow_atTop hp

end CoerciveAttainment

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness on `Fin 2 → ℝ`: the coordinate sum `x ↦ x 0 + x 1` is strictly coordinatewise
monotone on `nonnegOrthant (Fin 2)`. -/
theorem isCoordStrictMono_sum_fin_two :
    IsCoordStrictMono (fun x : Fin 2 → ℝ ↦ x 0 + x 1) :=
  isCoordStrictMono_sum.congr fun x _ ↦ Fin.sum_univ_two x

/-- Concrete sharpness witness on `Fin 2 → ℝ`: `x ↦ max (x 0) (x 1)` is coordinatewise monotone
but not strictly coordinatewise monotone on `nonnegOrthant (Fin 2)`. -/
theorem isCoordMono_and_not_isCoordStrictMono_max_fin_two :
    IsCoordMono (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) ∧
      ¬ IsCoordStrictMono (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) := by
  refine ⟨fun _ _ _ _ hxy ↦ max_le_max (hxy 0) (hxy 1), fun hstrict ↦ ?_⟩
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![1, 1]
  have hx : x ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : y ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [y]
  have hle : ∀ i : Fin 2, x i ≤ y i := fun i ↦ by fin_cases i <;> norm_num [x, y]
  have hval := hstrict x hx y hy hle ⟨1, by norm_num [x, y]⟩
  norm_num [x, y] at hval

/-- Concrete negative witness on `Fin 2 → ℝ`: `x ↦ x 0 - x 1` is not coordinatewise monotone on
`nonnegOrthant (Fin 2)`. -/
theorem not_isCoordMono_sub_fin_two :
    ¬ IsCoordMono (fun x : Fin 2 → ℝ ↦ x 0 - x 1) := by
  intro hmono
  let x : Fin 2 → ℝ := ![0, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hx : x ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : y ∈ nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [y]
  have hle : ∀ i : Fin 2, x i ≤ y i := fun i ↦ by fin_cases i <;> norm_num [x, y]
  have hval := hmono x hx y hy hle
  norm_num [x, y] at hval

/-- Non-vacuous coercive attainment witness on `Fin 2 → ℝ`: `x ↦ x 0 + x 1` attains its global
minimum on `nonnegOrthant (Fin 2)`. -/
theorem exists_isLeast_sum_fin_two_nonnegOrthant :
    ∃ x ∈ nonnegOrthant (Fin 2),
      IsLeast ((fun y : Fin 2 → ℝ ↦ y 0 + y 1) '' nonnegOrthant (Fin 2)) (x 0 + x 1) := by
  have hcont : ContinuousOn (fun y : Fin 2 → ℝ ↦ y 0 + y 1) (nonnegOrthant (Fin 2)) :=
    ((continuous_apply (0 : Fin 2)).add (continuous_apply (1 : Fin 2))).continuousOn
  have hcoerc : Tendsto (fun y : Fin 2 → ℝ ↦ y 0 + y 1)
      (cocompact (Fin 2 → ℝ) ⊓ 𝓟 (nonnegOrthant (Fin 2))) atTop := by
    have heq : (fun y : Fin 2 → ℝ ↦ y 0 + y 1) = (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i) := by
      ext y; exact (Fin.sum_univ_two y).symm
    rw [heq]
    exact tendsto_nonnegOrthant_sum_cocompact
  exact exists_isLeast_of_continuousOn_of_tendsto_cocompact
    (isClosed_nonnegOrthant (Fin 2)) (nonnegOrthant_nonempty (Fin 2)) hcont hcoerc

/-- Sharpness witness for coercivity: the continuous positive function `t ↦ Real.exp (-t)` on the
closed nonempty half-line `[0, ∞)` is bounded below yet attains no global minimum. -/
theorem not_exists_isLeast_exp_neg_Ici :
    ¬ ∃ x ∈ Set.Ici (0 : ℝ),
      IsLeast ((fun t : ℝ ↦ Real.exp (-t)) '' Set.Ici (0 : ℝ)) (Real.exp (-x)) := by
  rintro ⟨x, hx, _, hmin⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hmem : Real.exp (-(x + 1)) ∈ (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ici (0 : ℝ) :=
    ⟨x + 1, Set.mem_Ici.mpr (by linarith), rfl⟩
  have hle : Real.exp (-x) ≤ Real.exp (-(x + 1)) := hmin hmem
  have hlt : Real.exp (-(x + 1)) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  exact not_lt_of_ge hle hlt

end Witnesses

end OrthantMonotone
