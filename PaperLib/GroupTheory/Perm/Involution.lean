module

public import Mathlib.Logic.Equiv.Option
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Involutions with Unique Fixed Points, Augmentation, and Dihedral Alternating Signs

This module develops the combinatorial theory of products of involutions on a carrier `α`,
building on `TauCeti.IsPerfectMatching`, `Function.Involutive.cycleReversal`,
`TauCeti.orbitCount`, and the transposition orbit-count step lemmas:

1. **Unique-fixed-point involutions**: `Equiv.Perm.IsUniqueFixedPointInvolution σ a`, its
   dot-notation, conjugation, and transport API, and `Fin 3` positive/negative witnesses.
2. **Augmented involutions on `Option α`**: `Equiv.Perm.augmentInvolution σ a`, turning a
   unique-fixed-point involution into a `TauCeti.IsPerfectMatching` on `Option α`, and its
   algebraic product factorizations.
3. **Products of two perfect matchings**: non-existence of odd returning words
   `σ₁ (((σ₂ * σ₁) ^ z) x) ≠ x`, cycle separation
   `¬ (σ₂ * σ₁).SameCycle x (σ₁ x)`, and dihedral cycle-preservation identities.
4. **Shared cycle of unique fixed points**: trajectory tracking and return-time analysis from
   `none`, showing that for two involutions on a finite type with unique fixed points `a, b`,
   both `σ₂ * σ₁` and `σ₁ * σ₂` carry `a` and `b` in the same cycle.
5. **Dihedral alternating 2-coloring and the Garsia–Milne principle**: `IsAlternatingSign`,
   unconditional construction of `uniqueFixedPointSign`, the alternating-sign proof that `a`
   and `b` share a cycle, and `Fin 3` positive/negative witnesses.
6. **Augmented orbit-count formula**: `orbitCount_optionCongr` and
   `orbitCount_mul_augmentInvolution` showing
   `TauCeti.orbitCount (augmentInvolution σ₁ a * augmentInvolution σ₂ b) =`
   `TauCeti.orbitCount (σ₁ * σ₂) + 1`.

## Main declarations

- `IsUniqueFixedPointInvolution`, `isUniqueFixedPointInvolution_conj_iff`,
  `isUniqueFixedPointInvolution_permCongr_iff`, `exists_isUniqueFixedPointInvolution_fin_three`,
  `exists_not_isUniqueFixedPointInvolution_fin_three`
- `augmentInvolution`, `IsUniqueFixedPointInvolution.isPerfectMatching_augmentInvolution`,
  `augmentInvolution_mul_augmentInvolution_eq_symm`, `augmentInvolution_mul_augmentInvolution_eq`
- `apply_mul_zpow_ne_self_of_isPerfectMatching`, `apply_mul_pow_ne_self_of_isPerfectMatching`,
  `not_sameCycle_mul_apply_self_of_isPerfectMatching`,
  `sameCycle_mul_apply_iff_of_isPerfectMatching`
- `not_sameCycle_mul_augmentInvolution_some_none`,
  `exists_pos_mul_augmentInvolution_pow_none_eq_none_and_apply_sub_one_eq_some`,
  `sameCycle_mul_of_isUniqueFixedPointInvolution`,
  `sameCycle_mul_comm_of_isUniqueFixedPointInvolution`
- `IsAlternatingSign`, `uniqueFixedPointSign`, `isAlternatingSign_uniqueFixedPointSign`,
  `exists_isAlternatingSign`, `IsAlternatingSign.sameCycle_mul`,
  `IsAlternatingSign.sameCycle_mul_comm`, `exists_isAlternatingSign_fin_three`,
  `exists_not_isAlternatingSign_fin_three`
- `not_sameCycle_optionCongr_some_none`, `orbitCount_optionCongr`,
  `orbitCount_mul_augmentInvolution`, `orbitCount_mul_augmentInvolution_sub_one`,
  `orbitCount_mul_comm_augmentInvolution`
-/

public section

namespace Equiv.Perm

section UniqueFixedPointInvolutions

variable {α β : Type*}

/-- A permutation `σ` of `α` is an involution with unique fixed point `a` if `σ` is involutive
and `a` is the sole element fixed by `σ`. -/
@[expose]
def IsUniqueFixedPointInvolution (σ : Perm α) (a : α) : Prop :=
  Function.Involutive σ ∧ ∀ x : α, σ x = x ↔ x = a

/-- Definitional unfolding of `Equiv.Perm.IsUniqueFixedPointInvolution`. -/
lemma isUniqueFixedPointInvolution_def (σ : Perm α) (a : α) :
    IsUniqueFixedPointInvolution σ a =
      (Function.Involutive σ ∧ ∀ x : α, σ x = x ↔ x = a) :=
  rfl

/-- Characterization of `Equiv.Perm.IsUniqueFixedPointInvolution`. -/
lemma isUniqueFixedPointInvolution_iff (σ : Perm α) (a : α) :
    IsUniqueFixedPointInvolution σ a ↔
      Function.Involutive σ ∧ ∀ x : α, σ x = x ↔ x = a :=
  Iff.rfl

/-- An involution with a unique fixed point is involutive. -/
lemma IsUniqueFixedPointInvolution.involutive {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : Function.Involutive σ :=
  h.1

/-- Applying an involution with a unique fixed point twice returns the input. -/
lemma IsUniqueFixedPointInvolution.apply_apply {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) (x : α) : σ (σ x) = x :=
  h.1 x

/-- The square of an involution with a unique fixed point is `1`. -/
lemma IsUniqueFixedPointInvolution.mul_self {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : σ * σ = 1 :=
  Equiv.ext h.apply_apply

/-- The group inverse of an involution with a unique fixed point is itself. -/
lemma IsUniqueFixedPointInvolution.inv_eq_self {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : σ⁻¹ = σ :=
  Equiv.ext fun x ↦ σ.injective (by simp [h.apply_apply])

/-- The equivalence inverse `.symm` of an involution with a unique fixed point is itself. -/
lemma IsUniqueFixedPointInvolution.symm_eq_self {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : σ.symm = σ :=
  h.inv_eq_self

/-- Fixed-point characterization of an involution with unique fixed point `a`. -/
lemma IsUniqueFixedPointInvolution.apply_eq_self_iff {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) (x : α) : σ x = x ↔ x = a :=
  h.2 x

/-- An involution with unique fixed point `a` fixes `a`. -/
lemma IsUniqueFixedPointInvolution.apply_self {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : σ a = a :=
  (h.2 a).mpr rfl

/-- Every element `x ≠ a` is moved by an involution with unique fixed point `a`. -/
lemma IsUniqueFixedPointInvolution.ne_self_of_ne {σ : Perm α} {a x : α}
    (h : IsUniqueFixedPointInvolution σ a) (hx : x ≠ a) : σ x ≠ x :=
  mt (h.2 x).mp hx

/-- Every element `x ≠ a` is sent away from `a` by an involution with unique fixed point `a`. -/
lemma IsUniqueFixedPointInvolution.apply_ne_fixed_of_ne {σ : Perm α} {a x : α}
    (h : IsUniqueFixedPointInvolution σ a) (hx : x ≠ a) : σ x ≠ a := fun heq ↦
  hx (by rw [← h.apply_apply x, heq, h.apply_self])

/-- The unique fixed point of an involution is uniquely determined by the permutation. -/
lemma IsUniqueFixedPointInvolution.eq_of_isUniqueFixedPointInvolution {σ : Perm α} {a b : α}
    (ha : IsUniqueFixedPointInvolution σ a) (hb : IsUniqueFixedPointInvolution σ b) : a = b :=
  (hb.apply_eq_self_iff a).mp ha.apply_self

/-- Conjugating an involution with unique fixed point `a` by `π` yields an involution with unique
fixed point `π a`. -/
lemma IsUniqueFixedPointInvolution.conj {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) (π : Perm α) :
    IsUniqueFixedPointInvolution (π * σ * π⁻¹) (π a) := by
  refine ⟨fun x ↦ by simp [mul_apply, h.apply_apply],
    fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hpa : π⁻¹ x = a :=
      (h.apply_eq_self_iff _).mp (π.injective (by simpa [mul_apply] using hx))
    simp [← hpa]
  · simp [hx, mul_apply, h.apply_self]

/-- Conjugation invariance of `Equiv.Perm.IsUniqueFixedPointInvolution`. -/
theorem isUniqueFixedPointInvolution_conj_iff (π σ : Perm α) (a : α) :
    IsUniqueFixedPointInvolution (π * σ * π⁻¹) (π a) ↔
      IsUniqueFixedPointInvolution σ a :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj π⁻¹, fun h ↦ h.conj π⟩

/-- Transporting an involution with unique fixed point `a` along `e : α ≃ β` yields
an involution with unique fixed point `e a`. -/
lemma IsUniqueFixedPointInvolution.permCongr (e : α ≃ β) {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) :
    IsUniqueFixedPointInvolution (e.permCongr σ) (e a) := by
  refine ⟨fun y ↦ by simp [Equiv.permCongr_apply, h.apply_apply],
    fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · have hea : e.symm y = a :=
      (h.apply_eq_self_iff _).mp (e.injective (by simpa [Equiv.permCongr_apply] using hy))
    simp [← hea]
  · simp [hy, Equiv.permCongr_apply, h.apply_self]

/-- Transport invariance of `Equiv.Perm.IsUniqueFixedPointInvolution` under `Equiv.permCongr`. -/
theorem isUniqueFixedPointInvolution_permCongr_iff (e : α ≃ β) (σ : Perm α) (a : α) :
    IsUniqueFixedPointInvolution (e.permCongr σ) (e a) ↔ IsUniqueFixedPointInvolution σ a :=
  ⟨fun h ↦ by
    have hcomp : e.symm.permCongr (e.permCongr σ) = σ := by ext x; simp
    simpa [hcomp] using h.permCongr e.symm, fun h ↦ h.permCongr e⟩

/-- On `Fin 3`, the transposition `Equiv.swap 0 1` is an involution with unique fixed point `2`. -/
theorem isUniqueFixedPointInvolution_swap_fin_three :
    IsUniqueFixedPointInvolution (Equiv.swap (0 : Fin 3) 1) 2 := by
  rw [isUniqueFixedPointInvolution_iff, Function.Involutive]
  decide

/-- Positive witness on `Fin 3`: there exists an involution with a unique fixed point. -/
theorem exists_isUniqueFixedPointInvolution_fin_three :
    ∃ (σ : Perm (Fin 3)) (a : Fin 3), IsUniqueFixedPointInvolution σ a :=
  ⟨Equiv.swap 0 1, 2, isUniqueFixedPointInvolution_swap_fin_three⟩

/-- On `Fin 3`, the identity permutation does not have a unique fixed point. -/
theorem not_isUniqueFixedPointInvolution_one_fin_three (a : Fin 3) :
    ¬ IsUniqueFixedPointInvolution (1 : Perm (Fin 3)) a := by
  intro h
  have h0 : (0 : Fin 3) = a := (h.apply_eq_self_iff 0).mp rfl
  have h1 : (1 : Fin 3) = a := (h.apply_eq_self_iff 1).mp rfl
  omega

/-- Negative witness on `Fin 3`: not every permutation is an involution with a unique fixed
point. -/
theorem exists_not_isUniqueFixedPointInvolution_fin_three :
    ∃ (σ : Perm (Fin 3)) (a : Fin 3), ¬ IsUniqueFixedPointInvolution σ a :=
  ⟨1, 0, not_isUniqueFixedPointInvolution_one_fin_three 0⟩

end UniqueFixedPointInvolutions

section AugmentedInvolutions

private lemma optionCongr_mul {α : Type*} (σ₁ σ₂ : Perm α) :
    (σ₁ * σ₂).optionCongr = σ₁.optionCongr * σ₂.optionCongr := by
  ext (_ | x) <;> rfl

variable {α : Type*} [DecidableEq α]

/-- Given a permutation `σ` of `α` and a point `a : α`, `augmentInvolution σ a` extends `σ` to
`Option α` via `σ.optionCongr * Equiv.swap (some a) none`. When `σ` is an involution with unique
fixed point `a`, this pairs `some a` with `none` and produces a perfect matching on `Option α`. -/
@[expose]
def augmentInvolution (σ : Perm α) (a : α) : Perm (Option α) :=
  σ.optionCongr * Equiv.swap (some a) none

/-- Definitional unfolding of `Equiv.Perm.augmentInvolution`. -/
lemma augmentInvolution_def (σ : Perm α) (a : α) :
    augmentInvolution σ a = σ.optionCongr * Equiv.swap (some a) none :=
  rfl

/-- `augmentInvolution σ a` sends `none` to `some (σ a)`. -/
@[simp, grind =]
lemma augmentInvolution_none (σ : Perm α) (a : α) :
    augmentInvolution σ a none = some (σ a) := by
  simp [augmentInvolution, mul_apply]

/-- When `σ` has unique fixed point `a`, `augmentInvolution σ a` sends `none` to `some a`. -/
lemma IsUniqueFixedPointInvolution.augmentInvolution_none {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : augmentInvolution σ a none = some a := by
  simp [h.apply_self]

/-- `augmentInvolution σ a` sends `some a` to `none`. -/
@[simp, grind =]
lemma augmentInvolution_some_self (σ : Perm α) (a : α) :
    augmentInvolution σ a (some a) = none := by
  simp [augmentInvolution, mul_apply]

/-- For `y ≠ a`, `augmentInvolution σ a` acts on `some y` as `some (σ y)`. -/
lemma augmentInvolution_some_of_ne (σ : Perm α) {a y : α} (hy : y ≠ a) :
    augmentInvolution σ a (some y) = some (σ y) := by
  rw [augmentInvolution, mul_apply,
    Equiv.swap_apply_of_ne_of_ne (by simpa using hy) (by simp)]
  rfl

/-- When `σ` is an involution with unique fixed point `a`, `augmentInvolution σ a` is
involutive. -/
lemma IsUniqueFixedPointInvolution.involutive_augmentInvolution {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) : Function.Involutive (augmentInvolution σ a) := by
  rintro (_ | y)
  · rw [h.augmentInvolution_none, augmentInvolution_some_self]
  · by_cases hy : y = a
    · subst hy
      rw [augmentInvolution_some_self, h.augmentInvolution_none]
    · rw [augmentInvolution_some_of_ne σ hy,
        augmentInvolution_some_of_ne σ (h.apply_ne_fixed_of_ne hy), h.apply_apply]

/-- When `σ` is an involution with unique fixed point `a`, `augmentInvolution σ a` is a
fixed-point-free involution (`TauCeti.IsPerfectMatching`) on `Option α`. -/
theorem IsUniqueFixedPointInvolution.isPerfectMatching_augmentInvolution {σ : Perm α} {a : α}
    (h : IsUniqueFixedPointInvolution σ a) :
    TauCeti.IsPerfectMatching (augmentInvolution σ a) := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨h.involutive_augmentInvolution, ?_⟩
  rintro (_ | y)
  · simp
  · by_cases hy : y = a
    · subst hy
      simp
    · rw [augmentInvolution_some_of_ne σ hy]
      simpa using h.ne_self_of_ne hy

/-- Commutation relation between `Equiv.swap (some a) none` and `σ.optionCongr`. -/
lemma swap_some_none_mul_optionCongr (σ : Perm α) (a : α) :
    Equiv.swap (some a) none * σ.optionCongr =
      σ.optionCongr * Equiv.swap (some (σ.symm a)) none := by
  ext (_ | x)
  · simp [mul_apply]
  · by_cases hx : x = σ.symm a
    · subst hx
      simp [mul_apply]
    · have hx' : σ x ≠ a := fun h ↦ hx (by rw [← h, σ.symm_apply_apply])
      rw [mul_apply, mul_apply, Equiv.optionCongr_apply, Option.map_some,
        Equiv.swap_apply_of_ne_of_ne (by simpa using hx') (by simp),
        Equiv.swap_apply_of_ne_of_ne (by simpa using hx) (by simp),
        Equiv.optionCongr_apply, Option.map_some]

/-- Factorization of the product of two augmented permutations on `Option α`. -/
theorem augmentInvolution_mul_augmentInvolution_eq_symm (σ₁ σ₂ : Perm α) (a b : α) :
    augmentInvolution σ₁ a * augmentInvolution σ₂ b =
      (σ₁ * σ₂).optionCongr * Equiv.swap (some (σ₂.symm a)) none *
        Equiv.swap (some b) none := by
  simp only [augmentInvolution, optionCongr_mul, mul_assoc]
  rw [← mul_assoc (Equiv.swap (some a) none), swap_some_none_mul_optionCongr, mul_assoc]

/-- When `σ₂` is involutive, the product of two augmented permutations factors as
`(σ₁ * σ₂).optionCongr * Equiv.swap (some (σ₂ a)) none * Equiv.swap (some b) none`. -/
theorem augmentInvolution_mul_augmentInvolution_eq (σ₁ : Perm α) {σ₂ : Perm α}
    (h₂ : Function.Involutive σ₂) (a b : α) :
    augmentInvolution σ₁ a * augmentInvolution σ₂ b =
      (σ₁ * σ₂).optionCongr * Equiv.swap (some (σ₂ a)) none *
        Equiv.swap (some b) none := by
  have hsymm : σ₂.symm a = σ₂ a := σ₂.injective (by simp [h₂ a])
  rw [augmentInvolution_mul_augmentInvolution_eq_symm, hsymm]

end AugmentedInvolutions

section PerfectMatchingProducts

variable {α : Type*}

private lemma mul_zpow_apply_of_involutive {σ₁ σ₂ : Perm α}
    (h₁ : Function.Involutive σ₁) (h₂ : Function.Involutive σ₂) (z : ℤ) (x : α) :
    ((σ₂ * σ₁) ^ z) (σ₁ x) = σ₁ (((σ₂ * σ₁) ^ (-z)) x) := by
  have hsc := (h₂.semiconj_mul h₁).perm_zpow_right (-z) x
  rw [inv_zpow, ← zpow_neg, neg_neg] at hsc
  exact hsc.symm

/-- For any two perfect matchings `σ₁, σ₂` on `α`, any `x : α`, and any `z : ℤ`,
`σ₁ (((σ₂ * σ₁) ^ z) x) ≠ x`. -/
theorem apply_mul_zpow_ne_self_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (h₂ : TauCeti.IsPerfectMatching σ₂)
    (z : ℤ) (x : α) :
    σ₁ (((σ₂ * σ₁) ^ z) x) ≠ x := fun heq ↦
  h₂.not_sameCycle_self_apply h₁ x
    ⟨z, by rw [← h₁.apply_apply (((σ₂ * σ₁) ^ z) x), heq]⟩

/-- For any two perfect matchings `σ₁, σ₂` on `α`, any `k : ℕ`, and any `x : α`,
`σ₁ (((σ₂ * σ₁) ^ k) x) ≠ x`. -/
theorem apply_mul_pow_ne_self_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (h₂ : TauCeti.IsPerfectMatching σ₂)
    (k : ℕ) (x : α) :
    σ₁ (((σ₂ * σ₁) ^ k) x) ≠ x := by
  simpa using apply_mul_zpow_ne_self_of_isPerfectMatching h₁ h₂ (k : ℤ) x

/-- For any two perfect matchings `σ₁, σ₂` on `α` and `x : α`, no positive power `k ≥ 1`
satisfies `σ₁ (((σ₂ * σ₁) ^ k) x) = x`. -/
theorem not_exists_pos_apply_mul_pow_eq_self_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (h₂ : TauCeti.IsPerfectMatching σ₂) (x : α) :
    ¬ ∃ k ≥ 1, σ₁ (((σ₂ * σ₁) ^ k) x) = x := fun ⟨k, _, hk⟩ ↦
  apply_mul_pow_ne_self_of_isPerfectMatching h₁ h₂ k x hk

/-- For any two perfect matchings `σ₁, σ₂` on `α` and any `x : α`, `x` and `σ₁ x` lie in
distinct cycles of `σ₂ * σ₁`. -/
theorem not_sameCycle_mul_apply_self_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (h₂ : TauCeti.IsPerfectMatching σ₂) (x : α) :
    ¬ (σ₂ * σ₁).SameCycle x (σ₁ x) :=
  h₂.not_sameCycle_self_apply h₁ x

/-- For any two perfect matchings `σ₁, σ₂` on `α`, applying `σ₁` preserves
`SameCycle (σ₂ * σ₁)`. -/
theorem sameCycle_mul_apply_iff_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (h₂ : TauCeti.IsPerfectMatching σ₂) (x y : α) :
    (σ₂ * σ₁).SameCycle (σ₁ x) (σ₁ y) ↔ (σ₂ * σ₁).SameCycle x y :=
  h₂.involutive.sameCycle_apply_apply_iff h₁.involutive

/-- For a perfect matching `σ₁` and permutation `σ₂` on `α`, `σ₂ x` and `σ₁ x` lie in
the same cycle of `σ₂ * σ₁`. -/
theorem sameCycle_mul_apply_right_apply_left_of_isPerfectMatching {σ₁ σ₂ : Perm α}
    (h₁ : TauCeti.IsPerfectMatching σ₁) (x : α) :
    (σ₂ * σ₁).SameCycle (σ₂ x) (σ₁ x) :=
  SameCycle.symm ⟨1, by simp [mul_apply, h₁.apply_apply]⟩

end PerfectMatchingProducts

section SameCycleOfUniqueFixedPoints

variable {α : Type*}

private lemma sameCycle_of_mul_pow_apply_eq {σ₁ σ₂ : Perm α} {a b : α} {k : ℕ}
    (h : ((σ₂ * σ₁) ^ k) a = b) : (σ₂ * σ₁).SameCycle a b :=
  ⟨k, by simpa using h⟩

private lemma sameCycle_of_apply_mul_pow_apply_eq {σ₁ σ₂ : Perm α} {a b : α}
    (hb : σ₂ b = b) {k : ℕ} (h : σ₁ (((σ₂ * σ₁) ^ k) a) = b) :
    (σ₂ * σ₁).SameCycle a b :=
  sameCycle_of_mul_pow_apply_eq (k := k + 1) (by rw [pow_succ', mul_apply, mul_apply, h, hb])

section DecidableAugmented

variable [DecidableEq α]

/-- If `σ₁` has unique fixed point `a` and `augmentInvolution σ₁ a` sends
`((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none` to `some a`, then that
iterate equals `none`. -/
theorem mul_augmentInvolution_pow_none_eq_none_of_apply_eq_some {σ₁ : Perm α} (σ₂ : Perm α)
    {a : α} (b : α) (h₁ : IsUniqueFixedPointInvolution σ₁ a) {k : ℕ}
    (hk : augmentInvolution σ₁ a
      (((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none) = some a) :
    ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none = none :=
  (augmentInvolution σ₁ a).injective (by rw [hk, h₁.augmentInvolution_none])

/-- For involutions `σ₁, σ₂` with unique fixed points `a, b` and any `z : ℤ`,
`((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ z) none ≠ some a`. -/
theorem mul_augmentInvolution_zpow_none_ne_some_left {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b)
    (z : ℤ) :
    ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ z) none ≠ some a := by
  have h₁' := h₁.isPerfectMatching_augmentInvolution
  have h₂' := h₂.isPerfectMatching_augmentInvolution
  rw [← augmentInvolution_some_self σ₁ a,
    mul_zpow_apply_of_involutive h₁'.involutive h₂'.involutive z (some a)]
  exact apply_mul_zpow_ne_self_of_isPerfectMatching h₁' h₂' (-z) (some a)

/-- For involutions `σ₁, σ₂` with unique fixed points `a, b` and any `k : ℕ`,
`((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none ≠ some a`. -/
theorem mul_augmentInvolution_pow_none_ne_some_left {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b)
    (k : ℕ) :
    ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none ≠ some a := by
  simpa using mul_augmentInvolution_zpow_none_ne_some_left h₁ h₂ (k : ℤ)

/-- For involutions `σ₁, σ₂` with unique fixed points `a, b`, no positive power `k ≥ 1`
sends `none` to `some a` under `augmentInvolution σ₂ b * augmentInvolution σ₁ a`. -/
theorem not_exists_pos_mul_augmentInvolution_pow_none_eq_some {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    ¬ ∃ k ≥ 1,
      ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none = some a :=
  fun ⟨k, _, hk⟩ ↦ mul_augmentInvolution_pow_none_ne_some_left h₁ h₂ k hk

/-- For involutions `σ₁, σ₂` with unique fixed points `a, b`, `some a` and `none` lie
in distinct cycles of `augmentInvolution σ₂ b * augmentInvolution σ₁ a`. -/
theorem not_sameCycle_mul_augmentInvolution_some_none {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    ¬ (augmentInvolution σ₂ b * augmentInvolution σ₁ a).SameCycle (some a) none := by
  intro h
  rcases h.symm with ⟨z, hz⟩
  exact mul_augmentInvolution_zpow_none_ne_some_left h₁ h₂ z hz

/-- For involutions `σ₁, σ₂` with unique fixed points `a, b`, `some a` and `none` lie in
distinct cycles of `augmentInvolution σ₁ a * augmentInvolution σ₂ b`. -/
theorem not_sameCycle_mul_comm_augmentInvolution_some_none {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    ¬ (augmentInvolution σ₁ a * augmentInvolution σ₂ b).SameCycle (some a) none := by
  have hinv : augmentInvolution σ₁ a * augmentInvolution σ₂ b =
      (augmentInvolution σ₂ b * augmentInvolution σ₁ a)⁻¹ := by
    rw [mul_inv_rev]
    congr 1 <;> exact Equiv.ext fun x ↦ by
      rw [Perm.inv_def, Equiv.eq_symm_apply]
      first | exact h₁.involutive_augmentInvolution x | exact h₂.involutive_augmentInvolution x
  rw [hinv, sameCycle_inv]
  exact not_sameCycle_mul_augmentInvolution_some_none h₁ h₂

/-- Whenever `k ≥ 1` returns `none` to `none` under
`augmentInvolution σ₂ b * augmentInvolution σ₁ a`, the prior half-step lands at `some b`. -/
theorem apply_mul_augmentInvolution_pow_sub_one_none_eq_some_of_pow_eq_none (σ₁ σ₂ : Perm α)
    (a b : α) {k : ℕ} (hk : 1 ≤ k)
    (heq : ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none = none) :
    augmentInvolution σ₁ a
      (((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ (k - 1)) none) = some b := by
  have hstep : augmentInvolution σ₂ b (augmentInvolution σ₁ a
      (((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ (k - 1)) none)) = none := by
    rw [← mul_apply, ← mul_apply, ← pow_succ', Nat.sub_add_cancel hk, heq]
  exact (augmentInvolution σ₂ b).injective (by rw [hstep, augmentInvolution_some_self])

/-- While `σ₁ (((σ₂ * σ₁) ^ i) a) ≠ b` for all `i < j`, the augmented trajectory from
`none` tracks `some (σ₁ (((σ₂ * σ₁) ^ j) a))`. -/
theorem apply_mul_augmentInvolution_pow_none_eq_some_of_forall_ne {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    ∀ (j : ℕ), (∀ i < j, σ₁ (((σ₂ * σ₁) ^ i) a) ≠ b) →
      augmentInvolution σ₁ a
        (((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ j) none) =
        some (σ₁ (((σ₂ * σ₁) ^ j) a)) := by
  intro j
  induction j with
  | zero => intro _; simp [h₁.augmentInvolution_none, h₁.apply_self]
  | succ j ih =>
    intro hne
    have hstep₂ : ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ (j + 1)) none =
        some (((σ₂ * σ₁) ^ (j + 1)) a) := by
      rw [pow_succ', mul_apply, mul_apply, ih fun i hi ↦ hne i (Nat.lt_succ_of_lt hi),
        augmentInvolution_some_of_ne σ₂ (hne j (Nat.lt_succ_self j)), pow_succ', mul_apply,
        mul_apply]
    have hnea : ((σ₂ * σ₁) ^ (j + 1)) a ≠ a := fun ha ↦
      mul_augmentInvolution_pow_none_ne_some_left h₁ h₂ (j + 1) (by rw [hstep₂, ha])
    rw [hstep₂, augmentInvolution_some_of_ne σ₁ hnea]

/-- On a finite type `α`, some positive power `k ≥ 1` of
`augmentInvolution σ₂ b * augmentInvolution σ₁ a` returns `none` to `none` with preceding
half-step `some b`. -/
theorem exists_pos_mul_augmentInvolution_pow_none_eq_none_and_apply_sub_one_eq_some [Finite α]
    (σ₁ σ₂ : Perm α) (a b : α) :
    ∃ k ≥ 1, ((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ k) none = none ∧
      augmentInvolution σ₁ a
        (((augmentInvolution σ₂ b * augmentInvolution σ₁ a) ^ (k - 1)) none) = some b := by
  let τ := augmentInvolution σ₂ b * augmentInvolution σ₁ a
  obtain ⟨k, hkpos, _, hkeq⟩ := (SameCycle.refl τ none).exists_pow_eq''
  exact ⟨k, hkpos, hkeq,
    apply_mul_augmentInvolution_pow_sub_one_none_eq_some_of_pow_eq_none
      σ₁ σ₂ a b hkpos hkeq⟩

end DecidableAugmented

/-- For two involutions `σ₁, σ₂` on a finite type `α` with unique fixed points `a` and `b`,
the product `σ₂ * σ₁` has a cycle containing both `a` and `b`. -/
theorem sameCycle_mul_of_isUniqueFixedPointInvolution [Finite α] {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    (σ₂ * σ₁).SameCycle a b := by
  classical
  obtain ⟨k, _, _, hkb⟩ :=
    exists_pos_mul_augmentInvolution_pow_none_eq_none_and_apply_sub_one_eq_some σ₁ σ₂ a b
  by_cases hall : ∀ i < k - 1, σ₁ (((σ₂ * σ₁) ^ i) a) ≠ b
  · have hagree := apply_mul_augmentInvolution_pow_none_eq_some_of_forall_ne h₁ h₂ (k - 1) hall
    rw [hkb] at hagree
    exact sameCycle_of_apply_mul_pow_apply_eq h₂.apply_self (Option.some.inj hagree.symm)
  · push Not at hall
    rcases hall with ⟨i, _, hi⟩
    exact sameCycle_of_apply_mul_pow_apply_eq h₂.apply_self hi

/-- For two involutions `σ₁, σ₂` on a finite type `α` with unique fixed points `a` and `b`,
the product `σ₁ * σ₂` has a cycle containing both `a` and `b`. -/
theorem sameCycle_mul_comm_of_isUniqueFixedPointInvolution [Finite α] {σ₁ σ₂ : Perm α}
    {a b : α} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    (σ₁ * σ₂).SameCycle a b :=
  (sameCycle_mul_of_isUniqueFixedPointInvolution h₂ h₁).symm

end SameCycleOfUniqueFixedPoints

section AlternatingSign

variable {α : Type*}

/-- Alternating 2-coloring `sgn : α → Bool` for `σ₁, σ₂` with points `a, b`: `a, b` get
`false`, `σ₁` flips every `x ≠ a`, and `σ₂` flips every `x ≠ b`. -/
@[expose]
def IsAlternatingSign (σ₁ σ₂ : Perm α) (a b : α) (sgn : α → Bool) : Prop :=
  sgn a = false ∧ sgn b = false ∧
    (∀ x : α, x ≠ a → sgn (σ₁ x) = !sgn x) ∧
    (∀ x : α, x ≠ b → sgn (σ₂ x) = !sgn x)

/-- Definitional unfolding of `Equiv.Perm.IsAlternatingSign`. -/
lemma isAlternatingSign_def (σ₁ σ₂ : Perm α) (a b : α) (sgn : α → Bool) :
    IsAlternatingSign σ₁ σ₂ a b sgn =
      (sgn a = false ∧ sgn b = false ∧
        (∀ x : α, x ≠ a → sgn (σ₁ x) = !sgn x) ∧
        (∀ x : α, x ≠ b → sgn (σ₂ x) = !sgn x)) :=
  rfl

/-- Characterization of `Equiv.Perm.IsAlternatingSign`. -/
lemma isAlternatingSign_iff (σ₁ σ₂ : Perm α) (a b : α) (sgn : α → Bool) :
    IsAlternatingSign σ₁ σ₂ a b sgn ↔
      sgn a = false ∧ sgn b = false ∧
        (∀ x : α, x ≠ a → sgn (σ₁ x) = !sgn x) ∧
        (∀ x : α, x ≠ b → sgn (σ₂ x) = !sgn x) :=
  Iff.rfl

/-- Under `IsAlternatingSign σ₁ σ₂ a b sgn`, the distinguished point `a` has sign `false`. -/
lemma IsAlternatingSign.sgn_left {σ₁ σ₂ : Perm α} {a b : α} {sgn : α → Bool}
    (h : IsAlternatingSign σ₁ σ₂ a b sgn) : sgn a = false :=
  h.1

/-- Under `IsAlternatingSign σ₁ σ₂ a b sgn`, the distinguished point `b` has sign `false`. -/
lemma IsAlternatingSign.sgn_right {σ₁ σ₂ : Perm α} {a b : α} {sgn : α → Bool}
    (h : IsAlternatingSign σ₁ σ₂ a b sgn) : sgn b = false :=
  h.2.1

/-- Under `IsAlternatingSign σ₁ σ₂ a b sgn`, `σ₁` flips the sign of every `x ≠ a`. -/
lemma IsAlternatingSign.sgn_apply_left_of_ne {σ₁ σ₂ : Perm α} {a b x : α}
    {sgn : α → Bool} (h : IsAlternatingSign σ₁ σ₂ a b sgn) (hx : x ≠ a) :
    sgn (σ₁ x) = !sgn x :=
  h.2.2.1 x hx

/-- Under `IsAlternatingSign σ₁ σ₂ a b sgn`, `σ₂` flips the sign of every `x ≠ b`. -/
lemma IsAlternatingSign.sgn_apply_right_of_ne {σ₁ σ₂ : Perm α} {a b x : α}
    {sgn : α → Bool} (h : IsAlternatingSign σ₁ σ₂ a b sgn) (hx : x ≠ b) :
    sgn (σ₂ x) = !sgn x :=
  h.2.2.2 x hx

/-- Symmetry of `Equiv.Perm.IsAlternatingSign` under swapping `(σ₁, a)` and `(σ₂, b)`. -/
lemma IsAlternatingSign.symm {σ₁ σ₂ : Perm α} {a b : α} {sgn : α → Bool}
    (h : IsAlternatingSign σ₁ σ₂ a b sgn) : IsAlternatingSign σ₂ σ₁ b a sgn :=
  ⟨h.sgn_right, h.sgn_left, h.2.2.2, h.2.2.1⟩

/-- Away from `a` and `σ₁⁻¹ b`, a step of `σ₂ * σ₁` preserves an alternating sign. -/
theorem IsAlternatingSign.sgn_mul_apply_of_ne {σ₁ σ₂ : Perm α} {a b x : α}
    {sgn : α → Bool} (h : IsAlternatingSign σ₁ σ₂ a b sgn)
    (hx : x ≠ a) (hσ₁x : σ₁ x ≠ b) :
    sgn ((σ₂ * σ₁) x) = sgn x := by
  rw [mul_apply, h.sgn_apply_right_of_ne hσ₁x, h.sgn_apply_left_of_ne hx, Bool.not_not]

/-- Away from `b` and `σ₂⁻¹ a`, a step of `σ₁ * σ₂` preserves an alternating sign. -/
theorem IsAlternatingSign.sgn_mul_comm_apply_of_ne {σ₁ σ₂ : Perm α} {a b x : α}
    {sgn : α → Bool} (h : IsAlternatingSign σ₁ σ₂ a b sgn)
    (hx : x ≠ b) (hσ₂x : σ₂ x ≠ a) :
    sgn ((σ₁ * σ₂) x) = sgn x :=
  h.symm.sgn_mul_apply_of_ne hx hσ₂x

private noncomputable def perfectMatchingOrbitSign {γ : Type*} (τ₁ τ₂ : Perm γ)
    (u : γ) : Bool :=
  let s := Relation.EqvGen.setoid fun x y : γ ↦ y = τ₁ x ∨ y = τ₂ x
  @decide ((τ₂ * τ₁).SameCycle u (Quotient.out (Quotient.mk s u)))
    (Classical.propDecidable _)

private lemma perfectMatchingOrbitSign_eq_of_sameCycle {γ : Type*} {τ₁ τ₂ : Perm γ}
    (h₁ : TauCeti.IsPerfectMatching τ₁) (h₂ : TauCeti.IsPerfectMatching τ₂) {u v : γ}
    (huv : (τ₂ * τ₁).SameCycle u v) :
    perfectMatchingOrbitSign τ₁ τ₂ u = perfectMatchingOrbitSign τ₁ τ₂ v := by
  let s := Relation.EqvGen.setoid fun x y : γ ↦ y = τ₁ x ∨ y = τ₂ x
  have hrep : Quotient.out (Quotient.mk s u) = Quotient.out (Quotient.mk s v) :=
    congrArg Quotient.out (Quotient.sound
      ((h₂.involutive.eqvGen_iff_sameCycle h₁.involutive).mpr (Or.inl huv)))
  classical
  change @decide ((τ₂ * τ₁).SameCycle u (Quotient.out (Quotient.mk s u)))
      (Classical.propDecidable _) =
    @decide ((τ₂ * τ₁).SameCycle v (Quotient.out (Quotient.mk s v)))
      (Classical.propDecidable _)
  rw [hrep]
  exact congrArg (fun p ↦ @decide p (Classical.propDecidable _))
    (propext ⟨fun h ↦ huv.symm.trans h, fun h ↦ huv.trans h⟩)

private lemma perfectMatchingOrbitSign_apply_left {γ : Type*} {τ₁ τ₂ : Perm γ}
    (h₁ : TauCeti.IsPerfectMatching τ₁) (h₂ : TauCeti.IsPerfectMatching τ₂) (u : γ) :
    perfectMatchingOrbitSign τ₁ τ₂ (τ₁ u) = !perfectMatchingOrbitSign τ₁ τ₂ u := by
  let s := Relation.EqvGen.setoid fun x y : γ ↦ y = τ₁ x ∨ y = τ₂ x
  have hrep : Quotient.out (Quotient.mk s (τ₁ u)) = Quotient.out (Quotient.mk s u) :=
    congrArg Quotient.out (Quotient.sound (Relation.EqvGen.rel u (τ₁ u) (Or.inl rfl))).symm
  set r := Quotient.out (Quotient.mk s u)
  have horb : (τ₂ * τ₁).SameCycle u r ∨ (τ₂ * τ₁).SameCycle (τ₁ u) r :=
    (h₂.involutive.eqvGen_iff_sameCycle h₁.involutive).mp
      (Relation.EqvGen.symm _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk s u))))
  classical
  change @decide ((τ₂ * τ₁).SameCycle (τ₁ u) (Quotient.out (Quotient.mk s (τ₁ u)))) _ =
    !(@decide ((τ₂ * τ₁).SameCycle u r) _)
  rw [hrep]
  by_cases hur : (τ₂ * τ₁).SameCycle u r
  · have hnot : ¬ (τ₂ * τ₁).SameCycle (τ₁ u) r := fun h ↦
      h₂.not_sameCycle_self_apply h₁ u (hur.trans h.symm)
    rw [decide_eq_true hur, decide_eq_false hnot]; rfl
  · rw [decide_eq_false hur, decide_eq_true (horb.resolve_left hur)]; rfl

private lemma perfectMatchingOrbitSign_apply_right {γ : Type*} {τ₁ τ₂ : Perm γ}
    (h₁ : TauCeti.IsPerfectMatching τ₁) (h₂ : TauCeti.IsPerfectMatching τ₂) (u : γ) :
    perfectMatchingOrbitSign τ₁ τ₂ (τ₂ u) = !perfectMatchingOrbitSign τ₁ τ₂ u := by
  rw [perfectMatchingOrbitSign_eq_of_sameCycle h₁ h₂
      (sameCycle_mul_apply_right_apply_left_of_isPerfectMatching h₁ u),
    perfectMatchingOrbitSign_apply_left h₁ h₂ u]

/-- Canonical dihedral alternating 2-coloring on `α` for two permutations `σ₁, σ₂` and points
`a, b : α`, built by normalizing the dihedral-orbit parity of the augmented permutations on
`Option α` so that `a` receives `false`. -/
@[expose]
noncomputable def uniqueFixedPointSign (σ₁ σ₂ : Perm α) (a b : α) (x : α) : Bool :=
  let _ := Classical.typeDecidableEq α
  let τ₁ := augmentInvolution σ₁ a
  let τ₂ := augmentInvolution σ₂ b
  let s := Relation.EqvGen.setoid fun u v : Option α ↦ v = τ₁ u ∨ v = τ₂ u
  bne (@decide ((τ₂ * τ₁).SameCycle (some x) (Quotient.out (Quotient.mk s (some x))))
        (Classical.propDecidable _))
      (@decide ((τ₂ * τ₁).SameCycle (some a) (Quotient.out (Quotient.mk s (some a))))
        (Classical.propDecidable _))

/-- Definitional unfolding of `Equiv.Perm.uniqueFixedPointSign`. -/
lemma uniqueFixedPointSign_def (σ₁ σ₂ : Perm α) (a b x : α) :
    uniqueFixedPointSign σ₁ σ₂ a b x =
      (let _ := Classical.typeDecidableEq α
      let τ₁ := augmentInvolution σ₁ a
      let τ₂ := augmentInvolution σ₂ b
      let s := Relation.EqvGen.setoid fun u v : Option α ↦ v = τ₁ u ∨ v = τ₂ u
      bne (@decide ((τ₂ * τ₁).SameCycle (some x) (Quotient.out (Quotient.mk s (some x))))
            (Classical.propDecidable _))
          (@decide ((τ₂ * τ₁).SameCycle (some a) (Quotient.out (Quotient.mk s (some a))))
            (Classical.propDecidable _))) :=
  rfl

/-- `uniqueFixedPointSign` is normalized to `false` at `a`. -/
@[simp, grind =]
lemma uniqueFixedPointSign_self (σ₁ σ₂ : Perm α) (a b : α) :
    uniqueFixedPointSign σ₁ σ₂ a b a = false :=
  bne_self_eq_false _

/-- For any two involutions `σ₁, σ₂` with unique fixed points `a, b`, `uniqueFixedPointSign`
satisfies `Equiv.Perm.IsAlternatingSign`. -/
theorem isAlternatingSign_uniqueFixedPointSign {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    IsAlternatingSign σ₁ σ₂ a b (uniqueFixedPointSign σ₁ σ₂ a b) := by
  let _ := Classical.typeDecidableEq α
  let τ₁ := augmentInvolution σ₁ a
  let τ₂ := augmentInvolution σ₂ b
  have h₁' : TauCeti.IsPerfectMatching τ₁ := h₁.isPerfectMatching_augmentInvolution
  have h₂' : TauCeti.IsPerfectMatching τ₂ := h₂.isPerfectMatching_augmentInvolution
  have hsc_ab : (τ₂ * τ₁).SameCycle (some a) (some b) :=
    ⟨1, by change τ₂ (τ₁ (some a)) = some b
           rw [augmentInvolution_some_self, h₂.augmentInvolution_none]⟩
  have hsgn_ab := (perfectMatchingOrbitSign_eq_of_sameCycle h₁' h₂' hsc_ab).symm
  refine ⟨uniqueFixedPointSign_self σ₁ σ₂ a b, ?_, ?_, ?_⟩
  · change bne (perfectMatchingOrbitSign τ₁ τ₂ (some b))
      (perfectMatchingOrbitSign τ₁ τ₂ (some a)) = false
    rw [hsgn_ab, bne_self_eq_false]
  · intro x hx
    change bne (perfectMatchingOrbitSign τ₁ τ₂ (some (σ₁ x)))
        (perfectMatchingOrbitSign τ₁ τ₂ (some a)) =
      !bne (perfectMatchingOrbitSign τ₁ τ₂ (some x))
        (perfectMatchingOrbitSign τ₁ τ₂ (some a))
    rw [← augmentInvolution_some_of_ne σ₁ hx, perfectMatchingOrbitSign_apply_left h₁' h₂']
    cases perfectMatchingOrbitSign τ₁ τ₂ (some x) <;>
      cases perfectMatchingOrbitSign τ₁ τ₂ (some a) <;> rfl
  · intro x hx
    change bne (perfectMatchingOrbitSign τ₁ τ₂ (some (σ₂ x)))
        (perfectMatchingOrbitSign τ₁ τ₂ (some a)) =
      !bne (perfectMatchingOrbitSign τ₁ τ₂ (some x))
        (perfectMatchingOrbitSign τ₁ τ₂ (some a))
    rw [← augmentInvolution_some_of_ne σ₂ hx, perfectMatchingOrbitSign_apply_right h₁' h₂']
    cases perfectMatchingOrbitSign τ₁ τ₂ (some x) <;>
      cases perfectMatchingOrbitSign τ₁ τ₂ (some a) <;> rfl

/-- Unconditional existence of a dihedral alternating 2-coloring for any two involutions with
unique fixed points `a` and `b`. -/
theorem exists_isAlternatingSign {σ₁ σ₂ : Perm α} {a b : α}
    (h₁ : IsUniqueFixedPointInvolution σ₁ a) (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    ∃ sgn : α → Bool, IsAlternatingSign σ₁ σ₂ a b sgn :=
  ⟨uniqueFixedPointSign σ₁ σ₂ a b, isAlternatingSign_uniqueFixedPointSign h₁ h₂⟩

/-- Garsia–Milne sign propagation along `(σ₂ * σ₁) ^ (m + 1) a`: if `a ≠ b`, `a, b` lie in
distinct cycles of `σ₂ * σ₁`, and `((σ₂ * σ₁) ^ (i + 1)) a ≠ a` for all `i < m`, then
`sgn (((σ₂ * σ₁) ^ (m + 1)) a) = true`. -/
lemma IsAlternatingSign.sgn_mul_pow_succ_eq_true_of_forall_ne {σ₁ σ₂ : Perm α} {a b : α}
    {sgn : α → Bool} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) (hsgn : IsAlternatingSign σ₁ σ₂ a b sgn)
    (hab : a ≠ b) (hnot : ¬ (σ₂ * σ₁).SameCycle a b) :
    ∀ (m : ℕ), (∀ i < m, ((σ₂ * σ₁) ^ (i + 1)) a ≠ a) →
      sgn (((σ₂ * σ₁) ^ (m + 1)) a) = true := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [pow_one, mul_apply, h₁.apply_self, hsgn.sgn_apply_right_of_ne hab, hsgn.sgn_left]
    rfl
  | succ m ih =>
    intro hne
    have ihm : sgn (((σ₂ * σ₁) ^ (m + 1)) a) = true :=
      ih fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    have hxa : ((σ₂ * σ₁) ^ (m + 1)) a ≠ a := hne m (Nat.lt_succ_self m)
    have hσ₁x : σ₁ (((σ₂ * σ₁) ^ (m + 1)) a) ≠ b := fun hb ↦
      hnot (sameCycle_of_apply_mul_pow_apply_eq h₂.apply_self hb)
    rw [pow_succ', mul_apply, hsgn.sgn_mul_apply_of_ne hxa hσ₁x, ihm]

/-- Garsia–Milne involution principle: any alternating 2-coloring for two unique-fixed-point
involutions `σ₁, σ₂` on a finite type `α` forces their fixed points `a` and `b` to lie in the
same cycle of `σ₂ * σ₁`. -/
theorem IsAlternatingSign.sameCycle_mul [Finite α] {σ₁ σ₂ : Perm α} {a b : α}
    {sgn : α → Bool} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) (hsgn : IsAlternatingSign σ₁ σ₂ a b sgn) :
    (σ₂ * σ₁).SameCycle a b := by
  classical
  by_cases hab : a = b
  · exact hab ▸ SameCycle.refl _ a
  · by_contra hnot
    obtain ⟨k, hkpos, _, hkeq⟩ := (SameCycle.refl (σ₂ * σ₁) a).exists_pow_eq''
    have hex : ∃ m : ℕ, ((σ₂ * σ₁) ^ (m + 1)) a = a :=
      ⟨k - 1, by rwa [Nat.sub_add_cancel hkpos]⟩
    let m := Nat.find hex
    have hm_eq : ((σ₂ * σ₁) ^ (m + 1)) a = a := Nat.find_spec hex
    have hm_min : ∀ i < m, ((σ₂ * σ₁) ^ (i + 1)) a ≠ a := fun i hi ↦ Nat.find_min hex hi
    have htrue := hsgn.sgn_mul_pow_succ_eq_true_of_forall_ne h₁ h₂ hab hnot m hm_min
    rw [hm_eq, hsgn.sgn_left] at htrue
    exact Bool.false_ne_true htrue

/-- Garsia–Milne involution principle (commuted product): any alternating 2-coloring for two
unique-fixed-point involutions `σ₁, σ₂` on a finite type `α` forces `a` and `b` to lie in the
same cycle of `σ₁ * σ₂`. -/
theorem IsAlternatingSign.sameCycle_mul_comm [Finite α] {σ₁ σ₂ : Perm α} {a b : α}
    {sgn : α → Bool} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) (hsgn : IsAlternatingSign σ₁ σ₂ a b sgn) :
    (σ₁ * σ₂).SameCycle a b :=
  (hsgn.symm.sameCycle_mul h₂ h₁).symm

/-- Explicit alternating sign assignment on `Fin 3` for `Equiv.swap 0 1` (fixed point `2`) and
`Equiv.swap 1 2` (fixed point `0`), sending only `1` to `true`. -/
theorem isAlternatingSign_fin_three :
    IsAlternatingSign (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
      2 0 (fun x ↦ decide (x = 1)) := by
  rw [isAlternatingSign_iff]
  decide

/-- Positive witness on `Fin 3`: there exist permutations, fixed points, and an alternating sign
assignment. -/
theorem exists_isAlternatingSign_fin_three :
    ∃ (σ₁ σ₂ : Perm (Fin 3)) (a b : Fin 3) (sgn : Fin 3 → Bool),
      IsAlternatingSign σ₁ σ₂ a b sgn :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, 2, 0, fun x ↦ decide (x = 1), isAlternatingSign_fin_three⟩

/-- On `Fin 3`, the constant `true` function is never an alternating sign assignment. -/
theorem not_isAlternatingSign_const_true_fin_three
    (σ₁ σ₂ : Perm (Fin 3)) (a b : Fin 3) :
    ¬ IsAlternatingSign σ₁ σ₂ a b (fun _ ↦ true) :=
  fun h ↦ Bool.false_ne_true h.sgn_left.symm

/-- Negative witness on `Fin 3`: not every Boolean coloring is an alternating sign assignment. -/
theorem exists_not_isAlternatingSign_fin_three :
    ∃ (σ₁ σ₂ : Perm (Fin 3)) (a b : Fin 3) (sgn : Fin 3 → Bool),
      ¬ IsAlternatingSign σ₁ σ₂ a b sgn :=
  ⟨1, 1, 0, 0, fun _ ↦ true, not_isAlternatingSign_const_true_fin_three 1 1 0 0⟩

end AlternatingSign

section AugmentedOrbitCount

variable {α : Type*}

/-- For any permutation `π` on `α` and any `b : α`, `some b` and `none` lie in distinct cycles of
`π.optionCongr`. -/
theorem not_sameCycle_optionCongr_some_none (π : Perm α) (b : α) :
    ¬ SameCycle (π.optionCongr : Perm (Option α)) (some b) none := by
  intro h
  have hfix : Function.IsFixedPt (π.optionCongr : Perm (Option α)) none := rfl
  exact Option.some_ne_none b (h.eq_of_right hfix)

/-- Extending a permutation `π` on a finite type `α` via `Equiv.optionCongr` adds the singleton
orbit `{none}` and increases `TauCeti.orbitCount` by `1`. -/
@[simp, grind =]
theorem orbitCount_optionCongr [Finite α] (π : Perm α) :
    TauCeti.orbitCount π.optionCongr = TauCeti.orbitCount π + 1 :=
  (TauCeti.orbitCount_add_one_eq_of_semiconj (f := some) (p := none) (Option.some_injective α)
    Option.some_ne_none
    (fun y hy ↦ by cases y with
      | none => exact (hy rfl).elim
      | some x => exact ⟨x, rfl⟩)
    (fun _ ↦ rfl)).symm

/-- For any two involutions `σ₁, σ₂` on a finite type `α` with unique fixed points `a, b`,
augmenting both on `Option α` increases the orbit count of their product by `1`:
`TauCeti.orbitCount (augmentInvolution σ₁ a * augmentInvolution σ₂ b) =`
`TauCeti.orbitCount (σ₁ * σ₂) + 1`. -/
theorem orbitCount_mul_augmentInvolution [Finite α] [DecidableEq α] {σ₁ σ₂ : Perm α}
    {a b : α} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    TauCeti.orbitCount (augmentInvolution σ₁ a * augmentInvolution σ₂ b) =
      TauCeti.orbitCount (σ₁ * σ₂) + 1 := by
  have hcomm₁ : augmentInvolution σ₁ a = Equiv.swap (some a) none * σ₁.optionCongr := by
    rw [augmentInvolution, swap_some_none_mul_optionCongr, h₁.symm_eq_self, h₁.apply_self]
  have hprod : Equiv.swap (some a) none * (augmentInvolution σ₁ a * augmentInvolution σ₂ b) =
      (σ₁ * σ₂).optionCongr * Equiv.swap (some b) none := by
    rw [hcomm₁, ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul, augmentInvolution,
      ← mul_assoc, optionCongr_mul]
  have hmerge₁ := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle
    (not_sameCycle_mul_comm_augmentInvolution_some_none h₁ h₂)
  have hmerge₂ := TauCeti.orbitCount_mul_swap_add_one (τ := (σ₁ * σ₂).optionCongr)
    (p := none) (a := some b) rfl (Option.some_ne_none b)
  rw [hprod] at hmerge₁
  rw [orbitCount_optionCongr] at hmerge₂
  omega

/-- Subtracted form of `Equiv.Perm.orbitCount_mul_augmentInvolution`:
`TauCeti.orbitCount (augmentInvolution σ₁ a * augmentInvolution σ₂ b) - 1 =`
`TauCeti.orbitCount (σ₁ * σ₂)`. -/
theorem orbitCount_mul_augmentInvolution_sub_one [Finite α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} {a b : α} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    TauCeti.orbitCount (augmentInvolution σ₁ a * augmentInvolution σ₂ b) - 1 =
      TauCeti.orbitCount (σ₁ * σ₂) := by
  rw [orbitCount_mul_augmentInvolution h₁ h₂, Nat.add_sub_cancel]

/-- Commuted form of `Equiv.Perm.orbitCount_mul_augmentInvolution`:
`TauCeti.orbitCount (augmentInvolution σ₂ b * augmentInvolution σ₁ a) =`
`TauCeti.orbitCount (σ₂ * σ₁) + 1`. -/
theorem orbitCount_mul_comm_augmentInvolution [Finite α] [DecidableEq α] {σ₁ σ₂ : Perm α}
    {a b : α} (h₁ : IsUniqueFixedPointInvolution σ₁ a)
    (h₂ : IsUniqueFixedPointInvolution σ₂ b) :
    TauCeti.orbitCount (augmentInvolution σ₂ b * augmentInvolution σ₁ a) =
      TauCeti.orbitCount (σ₂ * σ₁) + 1 :=
  orbitCount_mul_augmentInvolution h₂ h₁

end AugmentedOrbitCount

end Equiv.Perm
