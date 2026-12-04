module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic

import Mathlib.Data.Fin.Basic

/-!
# Tuple Constructors for $n$-ary Operations and Hyperoperations

This module provides total tuple constructors on `Fin m → α` used to formulate $n$-ary
operations, $m$-ary hyperoperations, Dörnte $n$-ary associativity, scalar identities, and
right-padding with a distinguished neutral element:

- `NAryTuple.const`: constant tuple `(e, …, e)`.
- `NAryTuple.single`: tuple `(x, e, …, e)` for `2 ≤ m`.
- `NAryTuple.pair`: tuple `(x, y, e, …, e)` for `2 ≤ m`.
- `NAryTuple.innerSlice`: contiguous length-`m` window `(x_i, …, x_{i+m-1})` inside a
  `(2m - 1)`-tuple.
- `NAryTuple.outerTuple`: outer length-`m` tuple obtained by replacing the window at `i` in a
  `(2m - 1)`-tuple with a single element `y`.
- `NAryTuple.padConst`: right-padding a `k`-tuple with `n - k` copies of `e` for `k ≤ n`.

## Main declarations
- `NAryTuple.const`, `NAryTuple.single`, `NAryTuple.pair`, `NAryTuple.innerSlice`,
  `NAryTuple.outerTuple`, `NAryTuple.padConst`: core tuple constructors and their coordinate
  evaluation, update, permutation, and map-composition APIs.
-/

public section

namespace NAryTuple
variable {α β : Type*}

/-- Constant `m`-tuple `(e, …, e)`. -/
def const (m : ℕ) (e : α) : Fin m → α := fun _ ↦ e

/-- Definitional unfolding of `NAryTuple.const`. -/
lemma const_def (m : ℕ) (e : α) : const m e = fun _ ↦ e := by rfl

@[simp, grind =] lemma const_apply (m : ℕ) (e : α) (i : Fin m) : const m e i = e := by rfl

@[simp] lemma map_const (φ : α → β) (m : ℕ) (e : α) : φ ∘ const m e = const m (φ e) := by rfl

/-- Tuple `(x, e, …, e)` of length `m ≥ 2` with `x` at index `0` and `e` elsewhere. -/
def single {m : ℕ} (hm : 2 ≤ m) (x e : α) : Fin m → α :=
  Function.update (fun _ ↦ e) ⟨0, by omega⟩ x

/-- Definitional unfolding of `NAryTuple.single`. -/
lemma single_def {m : ℕ} (hm : 2 ≤ m) (x e : α) :
    single hm x e = Function.update (fun _ ↦ e) ⟨0, by omega⟩ x := by rfl

@[simp, grind =] lemma single_zero {m : ℕ} (hm : 2 ≤ m) (x e : α) :
    single hm x e ⟨0, by omega⟩ = x := by
  simp [single_def]

@[simp, grind =] lemma single_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (x e : α) {i : Fin m}
    (hi : i.1 ≠ 0) : single hm x e i = e := by
  have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
  simp [single_def, hne]

@[simp, grind =] lemma single_self {m : ℕ} (hm : 2 ≤ m) (e : α) :
    single hm e e = const m e := by
  funext i; by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp
  · simp [hi]

@[simp] lemma update_single_zero {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    Function.update (single hm x e) ⟨0, by omega⟩ y = single hm y e := by
  funext i; by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp
  · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [hi, hne]

@[simp] lemma map_single (φ : α → β) {m : ℕ} (hm : 2 ≤ m) (x e : α) :
    φ ∘ single hm x e = single hm (φ x) (φ e) := by
  funext i; by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp
  · simp [hi]

/-- Tuple `(x, y, e, …, e)` of length `m ≥ 2` with `x` at index `0`, `y` at index `1`, and `e`
elsewhere. -/
def pair {m : ℕ} (hm : 2 ≤ m) (x y e : α) : Fin m → α :=
  Function.update (Function.update (fun _ ↦ e) ⟨0, by omega⟩ x) ⟨1, by omega⟩ y

/-- Definitional unfolding of `NAryTuple.pair`. -/
lemma pair_def {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    pair hm x y e =
      Function.update (Function.update (fun _ ↦ e) ⟨0, by omega⟩ x) ⟨1, by omega⟩ y := by rfl

@[simp, grind =] lemma pair_zero {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    pair hm x y e ⟨0, by omega⟩ = x := by
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [pair_def, hne]

@[simp, grind =] lemma pair_one {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    pair hm x y e ⟨1, by omega⟩ = y := by
  simp [pair_def]

@[simp, grind =] lemma pair_of_two_le {m : ℕ} (hm : 2 ≤ m) (x y e : α) {i : Fin m}
    (hi : 2 ≤ i.1) : pair hm x y e i = e := by
  have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have hval := congrArg Fin.val h; simp at hval; omega
  have h1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have hval := congrArg Fin.val h; simp at hval; omega
  simp [pair_def, h0, h1]

@[simp, grind =] lemma pair_eq_single {m : ℕ} (hm : 2 ≤ m) (x e : α) :
    pair hm x e e = single hm x e := by
  funext i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
    · simp [h0, show 2 ≤ i.1 by omega]

@[simp] lemma update_single_one {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    Function.update (single hm x e) ⟨1, by omega⟩ y = pair hm x y e := by rfl

@[simp] lemma update_pair_zero {m : ℕ} (hm : 2 ≤ m) (x y z e : α) :
    Function.update (pair hm x y e) ⟨0, by omega⟩ z = pair hm z y e := by
  funext i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
    · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      simp [hne, show 2 ≤ i.1 by omega]

@[simp] lemma update_pair_one {m : ℕ} (hm : 2 ≤ m) (x y z e : α) :
    Function.update (pair hm x y e) ⟨1, by omega⟩ z = pair hm x z e := by
  funext i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
    have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [hne]
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
    · have hne : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp [hne, show 2 ≤ i.1 by omega]

/-- Composing `NAryTuple.pair` with the transposition `(0 1)` swaps its first two entries. -/
lemma pair_swap {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    pair hm x y e ∘ Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ = pair hm y x e := by
  funext i; simp only [Function.comp_apply]
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
    · have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hne1 : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      simp [show 2 ≤ i.1 by omega]

@[simp] lemma map_pair (φ : α → β) {m : ℕ} (hm : 2 ≤ m) (x y e : α) :
    φ ∘ pair hm x y e = pair hm (φ x) (φ y) (φ e) := by
  funext i; simp only [Function.comp_apply]
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
    · simp [show 2 ≤ i.1 by omega]

/-- Contiguous length-`m` window `(x_i, x_{i+1}, …, x_{i+m-1})` inside a `(2m - 1)`-tuple `x`. -/
def innerSlice {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) : Fin m → α :=
  fun k ↦ x ⟨i.1 + k.1, by omega⟩

/-- Definitional unfolding of `NAryTuple.innerSlice`. -/
lemma innerSlice_def {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) :
    innerSlice x i = fun k ↦ x ⟨i.1 + k.1, by omega⟩ := by rfl

@[simp, grind =] lemma innerSlice_apply {m : ℕ} (x : Fin (2 * m - 1) → α) (i k : Fin m) :
    innerSlice x i k = x ⟨i.1 + k.1, by omega⟩ := by rfl

@[simp] lemma map_innerSlice (φ : α → β) {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) :
    φ ∘ innerSlice x i = innerSlice (φ ∘ x) i := by rfl

/-- Outer length-`m` tuple `(x_0, …, x_{i-1}, y, x_{i+m}, …, x_{2m-2})` obtained by replacing the
contiguous window starting at `i` in a `(2m - 1)`-tuple `x` with a single element `y`. -/
def outerTuple {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α) : Fin m → α :=
  fun k ↦
    if k.1 < i.1 then x ⟨k.1, by omega⟩
    else if k.1 = i.1 then y
    else x ⟨k.1 + m - 1, by omega⟩

/-- Definitional unfolding of `NAryTuple.outerTuple`. -/
lemma outerTuple_def {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α) :
    outerTuple x i y = fun k ↦
      if k.1 < i.1 then x ⟨k.1, by omega⟩
      else if k.1 = i.1 then y
      else x ⟨k.1 + m - 1, by omega⟩ := by rfl

@[simp, grind =] lemma outerTuple_of_lt {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α)
    {k : Fin m} (hk : k.1 < i.1) : outerTuple x i y k = x ⟨k.1, by omega⟩ := by
  simp [outerTuple_def, hk]

@[simp, grind =] lemma outerTuple_self {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α) :
    outerTuple x i y i = y := by
  simp [outerTuple_def]

@[simp, grind =] lemma outerTuple_of_gt {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α)
    {k : Fin m} (hk : i.1 < k.1) : outerTuple x i y k = x ⟨k.1 + m - 1, by omega⟩ := by
  have h1 : ¬k.1 < i.1 := by omega
  have h2 : k.1 ≠ i.1 := by omega
  simp [outerTuple_def, h1, h2]

@[simp, grind =] lemma outerTuple_update_self {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m)
    (y z : α) : Function.update (outerTuple x i y) i z = outerTuple x i z := by
  funext k
  by_cases hlt : k.1 < i.1
  · have hne : k ≠ i := fun h ↦ by subst h; omega
    simp [hne, hlt]
  · by_cases heq : k.1 = i.1
    · rw [show k = i from Fin.ext heq]; simp
    · have hgt : i.1 < k.1 := by omega
      have hne : k ≠ i := fun h ↦ by subst h; omega
      simp [hne, hgt]

@[simp] lemma map_outerTuple (φ : α → β) {m : ℕ} (x : Fin (2 * m - 1) → α) (i : Fin m) (y : α) :
    φ ∘ outerTuple x i y = outerTuple (φ ∘ x) i (φ y) := by
  funext k; simp only [Function.comp_apply]
  by_cases hlt : k.1 < i.1
  · simp [hlt]
  · by_cases heq : k.1 = i.1
    · rw [show k = i from Fin.ext heq]; simp
    · simp [show i.1 < k.1 by omega]

/-- Padding a `k`-tuple `v` on the right with `n - k` copies of `e` to form an `n`-tuple
`(v_0, …, v_{k-1}, e, …, e)`. -/
def padConst {k n : ℕ} (_hk : k ≤ n) (e : α) (v : Fin k → α) : Fin n → α :=
  fun i ↦ if h : i.1 < k then v ⟨i.1, h⟩ else e

/-- Definitional unfolding of `NAryTuple.padConst`. -/
lemma padConst_def {k n : ℕ} (hk : k ≤ n) (e : α) (v : Fin k → α) :
    padConst hk e v = fun i ↦ if h : i.1 < k then v ⟨i.1, h⟩ else e := by rfl

@[simp, grind =] lemma padConst_of_lt {k n : ℕ} (hk : k ≤ n) (e : α) (v : Fin k → α) {i : Fin n}
    (hi : i.1 < k) : padConst hk e v i = v ⟨i.1, hi⟩ := by
  simp [padConst_def, hi]

@[simp, grind =] lemma padConst_of_ge {k n : ℕ} (hk : k ≤ n) (e : α) (v : Fin k → α) {i : Fin n}
    (hi : k ≤ i.1) : padConst hk e v i = e := by
  have hlt : ¬i.1 < k := by omega
  simp [padConst_def, hlt]

@[simp] lemma padConst_refl {n : ℕ} (e : α) (v : Fin n → α) :
    padConst (Nat.le_refl n) e v = v := by
  funext i; simp [i.isLt]

@[simp] lemma map_padConst (φ : α → β) {k n : ℕ} (hk : k ≤ n) (e : α) (v : Fin k → α) :
    φ ∘ padConst hk e v = padConst hk (φ e) (φ ∘ v) := by
  funext i; simp only [Function.comp_apply]
  by_cases hi : i.1 < k
  · simp [hi]
  · simp [show k ≤ i.1 by omega]

end NAryTuple

end
