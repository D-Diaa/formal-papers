module

public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

/-!
# Multi-Increment Forward Difference Operators and Linear Endomorphisms

This module extends Mathlib's single-step forward difference operator `fwdDiff` (`Δ_[h]`) and
TauCeti's multi-increment (mixed) forward difference operator `TauCeti.fwdDiffList` with algebraic
calculus between additive commutative monoids and abelian groups together with bundled `F`-linear
endomorphisms on function spaces:

1. *Single-step and iterated forward differences*:
   Zero-increment and zero-function annihilation, negation and subtraction rules, pairwise
   commutation (`fwdDiff_comm`, `fwdDiff_iter_comm`), argument translation covariance
   (`fwdDiff_shift`, `fwdDiff_iter_shift`), and precomposition with additive homomorphisms
   (`fwdDiff_comp_addMonoidHom`, `fwdDiff_iter_comp_addMonoidHom`).
2. *Multi-increment forward differences*:
   Singleton, zero-function, constant-annihilation, subtraction, commutation with `fwdDiff`,
   reversal invariance (`TauCeti.fwdDiffList_reverse`), translation covariance
   (`TauCeti.fwdDiffList_shift`), and homomorphism intertwining
   (`TauCeti.fwdDiffList_comp_addMonoidHom`) complementing `TauCeti.fwdDiffList_nil`,
   `TauCeti.fwdDiffList_cons`, `TauCeti.fwdDiffList_append`, `TauCeti.fwdDiffList_replicate`,
   `TauCeti.fwdDiffList_add`, `TauCeti.fwdDiffList_neg`, `TauCeti.fwdDiffList_const_smul`, and
   `TauCeti.fwdDiffList_eq_of_perm`.
3. *Bundled `F`-linear forward difference endomorphisms*:
   Linear endomorphisms `GroupPolynomial.fwdDiffLinearMap` and
   `GroupPolynomial.fwdDiffListLinearMap` on `Y → G` over any semiring `F` acting linearly on `G`,
   together with their commutation, endomorphism power, list-concatenation, replication, and
   permutation laws.

## Main declarations

* `fwdDiff_comm`, `fwdDiff_iter_comm`, `fwdDiff_comp_addMonoidHom`,
  `fwdDiff_iter_comp_addMonoidHom`: commutation and homomorphism intertwining for `fwdDiff` and its
  iterates.
* `TauCeti.fwdDiffList_const_of_ne_nil`, `TauCeti.fwdDiff_fwdDiffList_comm`,
  `TauCeti.fwdDiffList_reverse`, `TauCeti.fwdDiffList_shift`,
  `TauCeti.fwdDiffList_comp_addMonoidHom`: constant annihilation, commutation, reversal symmetry,
  translation covariance, and homomorphism intertwining for `TauCeti.fwdDiffList`.
* `GroupPolynomial.fwdDiffLinearMap`, `GroupPolynomial.fwdDiffListLinearMap`: single-step and
  multi-increment forward differences bundled as `F`-linear endomorphisms of `Y → G`.
-/

@[expose] public section

section ForwardDiff

open Function
open scoped fwdDiff

section SameDomain

variable {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]

/-- Applying the forward difference operator `Δ_[h]` to `ψ` at `y` gives `ψ (y + h) - ψ y`. -/
@[simp, grind =]
theorem fwdDiff_apply (h : Y) (ψ : Y → G) (y : Y) : Δ_[h] ψ y = ψ (y + h) - ψ y := rfl

/-- The forward difference with zero increment is the zero function. -/
@[simp, grind =]
theorem fwdDiff_zero_left (ψ : Y → G) : Δ_[(0 : Y)] ψ = 0 := by
  ext y
  simp [fwdDiff]

/-- The forward difference of the zero function is zero. -/
@[simp, grind =]
theorem fwdDiff_zero_right (h : Y) : Δ_[h] (0 : Y → G) = 0 := by
  ext y
  simp [fwdDiff]

/-- The forward difference operator commutes with negation of functions. -/
@[simp, grind =]
theorem fwdDiff_neg (h : Y) (ψ : Y → G) : Δ_[h] (-ψ) = -Δ_[h] ψ := by
  ext y
  simp only [fwdDiff, Pi.neg_apply]
  abel

/-- The forward difference operator distributes over subtraction of functions. -/
@[simp, grind =]
theorem fwdDiff_sub (h : Y) (ψ φ : Y → G) : Δ_[h] (ψ - φ) = Δ_[h] ψ - Δ_[h] φ := by
  ext y
  simp only [fwdDiff, Pi.sub_apply]
  abel

/-- The forward difference operator commutes with argument translation `y ↦ y + a`. -/
theorem fwdDiff_shift (h a : Y) (ψ : Y → G) :
    Δ_[h] (fun y ↦ ψ (y + a)) = fun y ↦ Δ_[h] ψ (y + a) :=
  funext (fwdDiff_comp_add h ψ a)

/-- Any iterate of the forward difference operator applied to the zero function is zero. -/
@[simp, grind =]
theorem fwdDiff_iter_zero_right (h : Y) (n : ℕ) : Δ_[h]^[n] (0 : Y → G) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, fwdDiff_zero_right]

/-- Any positive iterate of the forward difference operator applied to a constant function is
zero. -/
@[simp]
theorem fwdDiff_iter_const_succ (h : Y) (g : G) (n : ℕ) :
    Δ_[h]^[n + 1] (fun _ : Y ↦ g) = 0 := by
  rw [iterate_succ_apply, fwdDiff_const]
  exact fwdDiff_iter_zero_right h n

/-- Any iterate of the forward difference operator commutes with negation of functions. -/
@[simp, grind =]
theorem fwdDiff_iter_neg (h : Y) (n : ℕ) (ψ : Y → G) : Δ_[h]^[n] (-ψ) = -Δ_[h]^[n] ψ := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, fwdDiff_neg, ih, iterate_succ_apply]

/-- Any iterate of the forward difference operator distributes over subtraction of functions. -/
@[simp, grind =]
theorem fwdDiff_iter_sub (h : Y) (n : ℕ) (ψ φ : Y → G) :
    Δ_[h]^[n] (ψ - φ) = Δ_[h]^[n] ψ - Δ_[h]^[n] φ := by
  rw [sub_eq_add_neg, fwdDiff_iter_add, fwdDiff_iter_neg, ← sub_eq_add_neg]

/-- Any iterate of the forward difference operator commutes with argument translation
`y ↦ y + a`. -/
theorem fwdDiff_iter_shift (h a : Y) (n : ℕ) (ψ : Y → G) :
    Δ_[h]^[n] (fun y ↦ ψ (y + a)) = fun y ↦ Δ_[h]^[n] ψ (y + a) :=
  funext (fwdDiff_iter_comp_add h ψ a n)

/-- Forward difference operators with arbitrary increments commute:
`Δ_[h₁] (Δ_[h₂] ψ) = Δ_[h₂] (Δ_[h₁] ψ)`. -/
theorem fwdDiff_comm (h₁ h₂ : Y) (ψ : Y → G) : Δ_[h₁] (Δ_[h₂] ψ) = Δ_[h₂] (Δ_[h₁] ψ) := by
  ext y
  simp only [fwdDiff, add_right_comm y h₂ h₁]
  abel

/-- Iterated forward difference operators with arbitrary increments commute. -/
theorem fwdDiff_iter_comm (h₁ h₂ : Y) (m n : ℕ) (ψ : Y → G) :
    Δ_[h₁]^[m] (Δ_[h₂]^[n] ψ) = Δ_[h₂]^[n] (Δ_[h₁]^[m] ψ) :=
  Commute.iterate_left (Commute.iterate_right (fwdDiff_comm h₁ h₂) n) m ψ

end SameDomain

section Hom

variable {Y₁ Y₂ G : Type*} [AddCommMonoid Y₁] [AddCommMonoid Y₂] [AddCommGroup G]

/-- Precomposing `ψ` with an additive homomorphism `a` transforms `Δ_[h] (ψ ∘ a)` into
`(Δ_[a h] ψ) ∘ a`. -/
theorem fwdDiff_comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y₂] [AddMonoidHomClass F Y₁ Y₂]
    (h : Y₁) (ψ : Y₂ → G) (a : F) :
    Δ_[h] (ψ ∘ a) = (Δ_[a h] ψ) ∘ a := by
  ext y
  simp [fwdDiff, map_add]

/-- Precomposing `ψ` with an additive homomorphism `a` transforms `Δ_[h]^[n] (ψ ∘ a)` into
`(Δ_[a h]^[n] ψ) ∘ a`. -/
theorem fwdDiff_iter_comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y₂] [AddMonoidHomClass F Y₁ Y₂]
    (h : Y₁) (n : ℕ) (ψ : Y₂ → G) (a : F) :
    Δ_[h]^[n] (ψ ∘ a) = (Δ_[a h]^[n] ψ) ∘ a := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, fwdDiff_comp_addMonoidHom, ih, iterate_succ_apply]

end Hom

end ForwardDiff

namespace TauCeti

open scoped fwdDiff

section SameDomain

variable {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]

/-- The multi-increment forward difference along a singleton list `[h]` is `Δ_[h]`. -/
theorem fwdDiffList_singleton (h : Y) (ψ : Y → G) :
    fwdDiffList [h] ψ = Δ_[h] ψ := by
  rw [fwdDiffList_cons, fwdDiffList_nil]

/-- The multi-increment forward difference of the zero function is zero. -/
@[simp, grind =]
theorem fwdDiffList_zero (hs : List Y) : fwdDiffList hs (0 : Y → G) = 0 := by
  induction hs with
  | nil => exact fwdDiffList_nil 0
  | cons h hs ih => rw [fwdDiffList_cons, ih, fwdDiff_zero_right]

/-- Any nonempty multi-increment forward difference along `h :: hs` annihilates constant
functions. -/
theorem fwdDiffList_const_cons (h : Y) (hs : List Y) (g : G) :
    fwdDiffList (h :: hs) (fun _ : Y ↦ g) = 0 := by
  induction hs generalizing h with
  | nil =>
    rw [fwdDiffList_cons, fwdDiffList_nil, fwdDiff_const]
    rfl
  | cons h' hs ih => rw [fwdDiffList_cons, ih h', fwdDiff_zero_right]

/-- Any multi-increment forward difference along a nonempty list `hs ≠ []` annihilates constant
functions. -/
theorem fwdDiffList_const_of_ne_nil {hs : List Y} (hhs : hs ≠ []) (g : G) :
    fwdDiffList hs (fun _ : Y ↦ g) = 0 := by
  cases hs with
  | nil => exact absurd rfl hhs
  | cons h tl => exact fwdDiffList_const_cons h tl g

/-- Multi-increment forward differences distribute over function subtraction. -/
@[simp, grind =]
theorem fwdDiffList_sub (hs : List Y) (ψ φ : Y → G) :
    fwdDiffList hs (ψ - φ) = fwdDiffList hs ψ - fwdDiffList hs φ := by
  induction hs with
  | nil => rw [fwdDiffList_nil, fwdDiffList_nil, fwdDiffList_nil]
  | cons h hs ih => rw [fwdDiffList_cons, ih, fwdDiff_sub, fwdDiffList_cons, fwdDiffList_cons]

/-- Any single-step forward difference `Δ_[h]` commutes with `TauCeti.fwdDiffList`. -/
theorem fwdDiff_fwdDiffList_comm (h : Y) (hs : List Y) (ψ : Y → G) :
    Δ_[h] (fwdDiffList hs ψ) = fwdDiffList hs (Δ_[h] ψ) := by
  induction hs with
  | nil => rw [fwdDiffList_nil, fwdDiffList_nil]
  | cons h' hs ih => rw [fwdDiffList_cons, fwdDiff_comm, ih, fwdDiffList_cons]

/-- Reversing the increment list leaves `TauCeti.fwdDiffList` unchanged. -/
@[simp, grind =]
theorem fwdDiffList_reverse (hs : List Y) (ψ : Y → G) :
    fwdDiffList hs.reverse ψ = fwdDiffList hs ψ :=
  fwdDiffList_eq_of_perm (List.reverse_perm hs) ψ

/-- Multi-increment forward differences commute with argument translation `y ↦ y + a`. -/
theorem fwdDiffList_shift (hs : List Y) (a : Y) (ψ : Y → G) :
    fwdDiffList hs (fun y ↦ ψ (y + a)) = fun y ↦ fwdDiffList hs ψ (y + a) := by
  induction hs with
  | nil => rw [fwdDiffList_nil, fwdDiffList_nil]
  | cons h hs ih => rw [fwdDiffList_cons, ih, fwdDiff_shift, fwdDiffList_cons]

end SameDomain

section Hom

variable {Y₁ Y₂ G : Type*} [AddCommMonoid Y₁] [AddCommMonoid Y₂] [AddCommGroup G]

/-- Precomposing `ψ` with an additive homomorphism `a` intertwines `TauCeti.fwdDiffList` along
`hs` with `List.map` of `a` along `hs`. -/
theorem fwdDiffList_comp_addMonoidHom {F : Type*} [FunLike F Y₁ Y₂] [AddMonoidHomClass F Y₁ Y₂]
    (hs : List Y₁) (ψ : Y₂ → G) (a : F) :
    fwdDiffList hs (ψ ∘ a) = (fwdDiffList (hs.map a) ψ) ∘ a := by
  induction hs with
  | nil => rw [List.map_nil, fwdDiffList_nil, fwdDiffList_nil]
  | cons h hs ih =>
    rw [fwdDiffList_cons, ih, fwdDiff_comp_addMonoidHom, List.map_cons, fwdDiffList_cons]

end Hom

end TauCeti

namespace GroupPolynomial

open scoped fwdDiff

section LinearForwardDifferenceOperators

variable (F : Type*) {Y G : Type*} [Semiring F] [AddCommMonoid Y] [AddCommGroup G] [Module F G]

/-- The single-step forward difference operator `Δ_[h]` on `Y → G` bundled as an `F`-linear
endomorphism for any semiring `F` acting linearly on `G`. -/
def fwdDiffLinearMap (h : Y) : (Y → G) →ₗ[F] (Y → G) where
  toFun := Δ_[h]
  map_add' := fwdDiff_add h
  map_smul' := fwdDiff_const_smul h

/-- Explicit structure definition for `GroupPolynomial.fwdDiffLinearMap`. -/
theorem fwdDiffLinearMap_def (h : Y) :
    (fwdDiffLinearMap F h : (Y → G) →ₗ[F] (Y → G)) =
      { toFun := Δ_[h], map_add' := fwdDiff_add h, map_smul' := fwdDiff_const_smul h } := rfl

/-- Applying `GroupPolynomial.fwdDiffLinearMap` at increment `h` to `ψ` computes `Δ_[h] ψ`. -/
@[simp, grind =]
theorem fwdDiffLinearMap_apply (h : Y) (ψ : Y → G) :
    fwdDiffLinearMap F h ψ = Δ_[h] ψ := rfl

/-- At increment `0 : Y`, `GroupPolynomial.fwdDiffLinearMap` is the zero `F`-linear
endomorphism. -/
@[simp, grind =]
theorem fwdDiffLinearMap_zero :
    fwdDiffLinearMap F (0 : Y) = (0 : (Y → G) →ₗ[F] (Y → G)) := by
  ext ψ y
  simp

/-- Single-step `F`-linear forward difference operators on `Y → G` commute across arbitrary
increments `h₁, h₂ : Y`. -/
theorem fwdDiffLinearMap_comm (h₁ h₂ : Y) :
    Commute (fwdDiffLinearMap F (G := G) h₁) (fwdDiffLinearMap F (G := G) h₂) := by
  ext ψ y
  exact congr_fun (fwdDiff_comm h₁ h₂ ψ) y

/-- The `n`-th endomorphism power of `GroupPolynomial.fwdDiffLinearMap` coincides on functions
with the `n`-th constant-step iterate `Δ_[h]^[n]`. -/
@[simp, grind =]
theorem fwdDiffLinearMap_pow_apply (h : Y) (n : ℕ) (ψ : Y → G) :
    (fwdDiffLinearMap F h ^ n) ψ = Δ_[h]^[n] ψ :=
  pow_apply_eq_iterate (fwdDiffLinearMap F h) n ψ

/-- The multi-increment forward difference operator along a list of increments `hs` in `Y` bundled
as an `F`-linear endomorphism of `Y → G`. -/
def fwdDiffListLinearMap (hs : List Y) : (Y → G) →ₗ[F] (Y → G) where
  toFun := TauCeti.fwdDiffList hs
  map_add' := TauCeti.fwdDiffList_add hs
  map_smul' c ψ := TauCeti.fwdDiffList_const_smul c hs ψ

/-- Explicit structure definition for `GroupPolynomial.fwdDiffListLinearMap`. -/
theorem fwdDiffListLinearMap_def (hs : List Y) :
    (fwdDiffListLinearMap F hs : (Y → G) →ₗ[F] (Y → G)) =
      { toFun := TauCeti.fwdDiffList hs
        map_add' := TauCeti.fwdDiffList_add hs
        map_smul' := fun c ψ ↦ TauCeti.fwdDiffList_const_smul c hs ψ } := rfl

/-- Applying `GroupPolynomial.fwdDiffListLinearMap` along `hs` to `ψ` computes
`TauCeti.fwdDiffList hs ψ`. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_apply (hs : List Y) (ψ : Y → G) :
    fwdDiffListLinearMap F hs ψ = TauCeti.fwdDiffList hs ψ := rfl

/-- Along the empty list, `GroupPolynomial.fwdDiffListLinearMap` is the identity `F`-linear
endomorphism. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_nil :
    fwdDiffListLinearMap F ([] : List Y) = (LinearMap.id : (Y → G) →ₗ[F] (Y → G)) := by
  ext ψ y
  simp

/-- Prepending an increment `h` composes `GroupPolynomial.fwdDiffLinearMap` at `h` with
`GroupPolynomial.fwdDiffListLinearMap` along `hs`. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_cons (h : Y) (hs : List Y) :
    fwdDiffListLinearMap F (h :: hs) =
      (fwdDiffLinearMap F (G := G) h).comp (fwdDiffListLinearMap F hs) := by
  ext ψ y
  simp

/-- Along a singleton list `[h]`, `GroupPolynomial.fwdDiffListLinearMap` equals
`GroupPolynomial.fwdDiffLinearMap` at `h`. -/
theorem fwdDiffListLinearMap_singleton (h : Y) :
    fwdDiffListLinearMap F [h] = (fwdDiffLinearMap F h : (Y → G) →ₗ[F] (Y → G)) := by
  ext ψ y
  simp

/-- Concatenating increment lists composes the corresponding `F`-linear multi-increment forward
difference endomorphisms. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_append (hs₁ hs₂ : List Y) :
    fwdDiffListLinearMap F (hs₁ ++ hs₂) =
      (fwdDiffListLinearMap F (G := G) hs₁).comp (fwdDiffListLinearMap F hs₂) := by
  ext ψ y
  simp [TauCeti.fwdDiffList_append]

/-- Specializing `GroupPolynomial.fwdDiffListLinearMap` to `List.replicate` of length `k` at step
`h` yields the `k`-th endomorphism power of `GroupPolynomial.fwdDiffLinearMap`. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_replicate (k : ℕ) (h : Y) :
    fwdDiffListLinearMap F (List.replicate k h) =
      (fwdDiffLinearMap F h ^ k : (Y → G) →ₗ[F] (Y → G)) := by
  ext ψ y
  simp [TauCeti.fwdDiffList_replicate]

/-- `GroupPolynomial.fwdDiffListLinearMap` is invariant under permutations of the increment
list. -/
theorem fwdDiffListLinearMap_perm {hs₁ hs₂ : List Y} (hp : hs₁.Perm hs₂) :
    (fwdDiffListLinearMap F hs₁ : (Y → G) →ₗ[F] (Y → G)) = fwdDiffListLinearMap F hs₂ := by
  ext ψ y
  exact congr_fun (TauCeti.fwdDiffList_eq_of_perm hp ψ) y

/-- Reversing the increment list leaves `GroupPolynomial.fwdDiffListLinearMap` unchanged. -/
@[simp, grind =]
theorem fwdDiffListLinearMap_reverse (hs : List Y) :
    (fwdDiffListLinearMap F hs.reverse : (Y → G) →ₗ[F] (Y → G)) = fwdDiffListLinearMap F hs :=
  fwdDiffListLinearMap_perm F (List.reverse_perm hs)

end LinearForwardDifferenceOperators

end GroupPolynomial
