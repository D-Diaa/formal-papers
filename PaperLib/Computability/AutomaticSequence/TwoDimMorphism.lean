module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Uniform Morphisms and the Number-Wall Grid Bijection

This module develops two-dimensional `[k, l]`-uniform morphisms, `[k', l']`-codings,
two-dimensional `[k, l]`-automatic sequences, and the number-wall grid permutation `𝒫` in
`namespace TauCeti`:

1. **Two-dimensional uniform morphisms (`UniformMorphism2D`)**: `k × l` block substitution rules
   `φ : UniformMorphism2D k l α`, finite grid expansion `φ.expandGrid`, iterated prefix grids
   `φ.iterGrid a₀ d : Fin (k ^ d) → Fin (l ^ d) → α`, prolongability (`φ.block a₀ 0 0 = a₀`),
   and the infinite fixed-point array `φ.fixedPoint a₀ : ℕ → ℕ → α` satisfying the self-similarity
   recurrence `φ.fixedPoint a₀ (k * m + r) (l * n + s) = φ.block (φ.fixedPoint a₀ m n) r s`,
   unique characterization `eq_fixedPoint_iff`, and coherence with `iterGrid`.
2. **Two-dimensional codings (`Coding2D`) and `IsAutomatic2D`**: `k' × l'` block codings
   `τ : Coding2D k' l' α β`, finite and infinite coding application `τ.applyGrid` and
   `τ.applySeq`, finiteness of the range of any `[k, l]`-automatic 2D sequence, the 2D Thue–Morse
   `[2, 2]`-morphism and its `[1, 2]`-coding as concrete positive witnesses, and `m, n ↦ m + n`
   as a negative witness.
3. **Number-wall grid bijection (`numberWallPermEquiv` and `numberWallPerm`)**: the explicit
   equivalence `ℕ × ℕ ≃ {p : ℤ × ℕ // |p.1| ≤ (p.2 : ℤ)}` sending
   `(m, n) ↦ (-n + ⌊m / 2⌋, n + ⌈m / 2⌉)` with inverse `(a, b) ↦ (a + b, ⌊(b - a) / 2⌋)`, and
   the induced grid permutation `numberWallPerm s m n = s (m + n).toNat ((n - m) / 2).toNat`.

## Main declarations

- `TauCeti.UniformMorphism2D`, `TauCeti.UniformMorphism2D.IsProlongable`,
  `TauCeti.UniformMorphism2D.expandGrid`, `TauCeti.UniformMorphism2D.iterGrid`,
  `TauCeti.UniformMorphism2D.fixedPoint`,
  `TauCeti.UniformMorphism2D.fixedPoint_zero_zero`,
  `TauCeti.UniformMorphism2D.IsProlongable.fixedPoint_mul_add`,
  `TauCeti.UniformMorphism2D.IsProlongable.eq_fixedPoint_iff`,
  `TauCeti.UniformMorphism2D.IsProlongable.iterGrid_eq_fixedPoint`.
- `TauCeti.Coding2D`, `TauCeti.Coding2D.applyGrid`, `TauCeti.Coding2D.applySeq`,
  `TauCeti.IsAutomatic2D`, `TauCeti.IsAutomatic2D.finite_range`,
  `TauCeti.isAutomatic2D_const`, `TauCeti.not_isAutomatic2D_add`,
  `TauCeti.thueMorseMorphism2D`, `TauCeti.thueMorse2DCoding`,
  `TauCeti.isAutomatic2D_thueMorse2D`.
- `TauCeti.numberWallPermEquiv`, `TauCeti.numberWallPerm`,
  `TauCeti.numberWallPerm_forward`.
-/

@[expose] public section

universe u v

namespace TauCeti

/-- A two-dimensional **`[k, l]`-uniform morphism specification** on an alphabet `α`, assigning
to each letter `a : α` a `k × l` matrix block `block a : Fin k → Fin l → α`. -/
@[ext]
structure UniformMorphism2D (k l : ℕ) (α : Type u) where
  /-- The `(r, s)`-th entry of the `k × l` block image of `a : α`. -/
  block : α → Fin k → Fin l → α

namespace UniformMorphism2D

section GridAction

variable {k l : ℕ} {α : Type u}

/-- A `[k, l]`-uniform morphism `φ` is **prolongable** at `a₀ : α` if `φ.block a₀ 0 0 = a₀`. -/
def IsProlongable [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) (a₀ : α) : Prop :=
  φ.block a₀ 0 0 = a₀

/-- Definitional unfolding of `UniformMorphism2D.IsProlongable`. -/
theorem isProlongable_def [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) (a₀ : α) :
    φ.IsProlongable a₀ = (φ.block a₀ 0 0 = a₀) := (rfl)

/-- Prolongability characterization: `φ.IsProlongable a₀ ↔ φ.block a₀ 0 0 = a₀`. -/
@[simp, grind =]
theorem isProlongable_iff [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) (a₀ : α) :
    φ.IsProlongable a₀ ↔ φ.block a₀ 0 0 = a₀ := Iff.rfl

/-- Projection extracting `φ.block a₀ 0 0 = a₀` from `hφ : φ.IsProlongable a₀`. -/
theorem IsProlongable.block_zero_zero [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hφ : φ.IsProlongable a₀) : φ.block a₀ 0 0 = a₀ := hφ

/-- Expand an `M × N` grid `w` under a `[k, l]`-uniform morphism `φ` into an
`(M * k) × (N * l)` grid by replacing each entry `w i j` with `φ.block (w i j)`. -/
def expandGrid (φ : UniformMorphism2D k l α) {M N : ℕ} (w : Fin M → Fin N → α)
    (i : Fin (M * k)) (j : Fin (N * l)) : α :=
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by have hj := j.isLt; simp [h0] at hj
  φ.block (w ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul hk).2 i.isLt⟩
    ⟨(j : ℕ) / l, (Nat.div_lt_iff_lt_mul hl).2 j.isLt⟩)
    ⟨(i : ℕ) % k, Nat.mod_lt i hk⟩ ⟨(j : ℕ) % l, Nat.mod_lt j hl⟩

/-- Definitional unfolding of `UniformMorphism2D.expandGrid`. -/
theorem expandGrid_def (φ : UniformMorphism2D k l α) {M N : ℕ} (w : Fin M → Fin N → α) :
    φ.expandGrid w = fun (i : Fin (M * k)) (j : Fin (N * l)) ↦
      have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
      have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by have hj := j.isLt; simp [h0] at hj
      φ.block (w ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul hk).2 i.isLt⟩
        ⟨(j : ℕ) / l, (Nat.div_lt_iff_lt_mul hl).2 j.isLt⟩)
        ⟨(i : ℕ) % k, Nat.mod_lt i hk⟩ ⟨(j : ℕ) % l, Nat.mod_lt j hl⟩ := (rfl)

/-- Component evaluation formula for `UniformMorphism2D.expandGrid` when `k, l ≠ 0`. -/
@[simp, grind =]
theorem expandGrid_apply [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) {M N : ℕ}
    (w : Fin M → Fin N → α) (i : Fin (M * k)) (j : Fin (N * l)) :
    φ.expandGrid w i j =
      φ.block (w ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne k))).2 i.isLt⟩
        ⟨(j : ℕ) / l, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne l))).2 j.isLt⟩)
        ⟨(i : ℕ) % k, Nat.mod_lt i (Nat.pos_of_ne_zero (NeZero.ne k))⟩
        ⟨(j : ℕ) % l, Nat.mod_lt j (Nat.pos_of_ne_zero (NeZero.ne l))⟩ := (rfl)

/-- Block-coordinate evaluation of `φ.expandGrid w` at `(k * m + r, l * n + s)`. -/
theorem expandGrid_mul_add [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) {M N : ℕ}
    (w : Fin M → Fin N → α) (m : Fin M) (n : Fin N) (r : Fin k) (s : Fin l)
    (hm : k * (m : ℕ) + r < M * k) (hn : l * (n : ℕ) + s < N * l) :
    φ.expandGrid w ⟨k * m + r, hm⟩ ⟨l * n + s, hn⟩ = φ.block (w m n) r s := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hdm : (k * (m : ℕ) + r) / k = m := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
  have hdn : (l * (n : ℕ) + s) / l = n := by
    rw [Nat.mul_add_div hl, Nat.div_eq_of_lt s.isLt, add_zero]
  have hrm : (k * (m : ℕ) + r) % k = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hrn : (l * (n : ℕ) + s) % l = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  simp [hdm, hdn, hrm, hrn]

/-- The `d`-th iterated `(k ^ d) × (l ^ d)` prefix grid generated from `a₀` by `φ`. -/
def iterGrid (φ : UniformMorphism2D k l α) (a₀ : α) :
    (d : ℕ) → Fin (k ^ d) → Fin (l ^ d) → α
  | 0 => fun _ _ ↦ a₀
  | d + 1 => φ.expandGrid (φ.iterGrid a₀ d)

/-- The `0`-th iterated grid of `φ` at `a₀` is the `1 × 1` grid with single entry `a₀`. -/
@[simp, grind =]
theorem iterGrid_zero (φ : UniformMorphism2D k l α) (a₀ : α)
    (i : Fin (k ^ 0)) (j : Fin (l ^ 0)) :
    φ.iterGrid a₀ 0 i j = a₀ := (rfl)

/-- Applying one grid expansion step to `φ.iterGrid a₀ d` gives `φ.iterGrid a₀ (d + 1)`. -/
theorem iterGrid_succ (φ : UniformMorphism2D k l α) (a₀ : α) (d : ℕ) :
    φ.iterGrid a₀ (d + 1) = φ.expandGrid (φ.iterGrid a₀ d) := (rfl)

/-- Component evaluation formula for `φ.iterGrid a₀ (d + 1)`. -/
theorem iterGrid_succ_apply [NeZero k] [NeZero l] (φ : UniformMorphism2D k l α) (a₀ : α)
    (d : ℕ) (i : Fin (k ^ (d + 1))) (j : Fin (l ^ (d + 1))) :
    φ.iterGrid a₀ (d + 1) i j =
      φ.block (φ.iterGrid a₀ d
        ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne k))).2
          (_root_.pow_succ k d ▸ i.isLt)⟩
        ⟨(j : ℕ) / l, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne l))).2
          (_root_.pow_succ l d ▸ j.isLt)⟩)
        ⟨(i : ℕ) % k, Nat.mod_lt i (Nat.pos_of_ne_zero (NeZero.ne k))⟩
        ⟨(j : ℕ) % l, Nat.mod_lt j (Nat.pos_of_ne_zero (NeZero.ne l))⟩ := (rfl)

end GridAction

section FixedPoint

variable {k l : ℕ} {α : Type u}

/-- The infinite two-dimensional fixed-point array `ℕ → ℕ → α` generated from `a₀` by a
`[k, l]`-uniform morphism `φ`, defined by well-founded recursion on `m + n` when `2 ≤ k` and
`2 ≤ l` (and defaulting to `a₀` otherwise). -/
def fixedPoint (φ : UniformMorphism2D k l α) (a₀ : α) (m n : ℕ) : α :=
  if h0 : m = 0 ∧ n = 0 then a₀
  else if hkl : 2 ≤ k ∧ 2 ≤ l then
    φ.block (φ.fixedPoint a₀ (m / k) (n / l))
      ⟨m % k, Nat.mod_lt m (by omega)⟩ ⟨n % l, Nat.mod_lt n (by omega)⟩
  else a₀
termination_by m + n
decreasing_by
  have hm_le : m / k ≤ m := Nat.div_le_self m k
  have hn_le : n / l ≤ n := Nat.div_le_self n l
  rcases not_and_or.mp h0 with hm | hn
  · have : m / k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hkl.1
    omega
  · have : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hkl.2
    omega

/-- Definitional unfolding of `UniformMorphism2D.fixedPoint`. -/
theorem fixedPoint_def (φ : UniformMorphism2D k l α) (a₀ : α) (m n : ℕ) :
    φ.fixedPoint a₀ m n =
      if m = 0 ∧ n = 0 then a₀
      else if hkl : 2 ≤ k ∧ 2 ≤ l then
        φ.block (φ.fixedPoint a₀ (m / k) (n / l))
          ⟨m % k, Nat.mod_lt m (by omega)⟩ ⟨n % l, Nat.mod_lt n (by omega)⟩
      else a₀ := by
  conv_lhs => rw [fixedPoint.eq_def]
  split_ifs <;> rfl

/-- At the origin `(0, 0)`, `φ.fixedPoint a₀ 0 0 = a₀`. -/
@[simp, grind =]
theorem fixedPoint_zero_zero (φ : UniformMorphism2D k l α) (a₀ : α) :
    φ.fixedPoint a₀ 0 0 = a₀ := by
  rw [fixedPoint_def]
  simp

/-- **2D self-similarity**: for `2 ≤ k`, `2 ≤ l`, and `φ` prolongable at `a₀`,
`φ.fixedPoint a₀ (k * m + r) (l * n + s) = φ.block (φ.fixedPoint a₀ m n) r s`. -/
theorem IsProlongable.fixedPoint_mul_add [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hk : 2 ≤ k) (hl : 2 ≤ l) (hφ : φ.IsProlongable a₀)
    (r : Fin k) (s : Fin l) (m n : ℕ) :
    φ.fixedPoint a₀ (k * m + r) (l * n + s) = φ.block (φ.fixedPoint a₀ m n) r s := by
  rw [fixedPoint_def]
  by_cases h0 : k * m + r = 0 ∧ l * n + s = 0
  · have hm : m = 0 := by
      by_contra hm0
      have hkm : 2 ≤ k * m := hk.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hm0))
      omega
    have hn : n = 0 := by
      by_contra hn0
      have hln : 2 ≤ l * n := hl.trans (Nat.le_mul_of_pos_right l (Nat.pos_of_ne_zero hn0))
      omega
    obtain rfl := hm
    obtain rfl := hn
    obtain rfl : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    obtain rfl : s = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    simp [hφ.block_zero_zero]
  · have hkl : 2 ≤ k ∧ 2 ≤ l := ⟨hk, hl⟩
    have hdm : (k * m + r) / k = m := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, add_zero]
    have hdn : (l * n + s) / l = n := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, add_zero]
    have hrm : (k * m + r) % k = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hrn : (l * n + s) % l = s := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    split_ifs
    · simp only [hdm, hdn]
      congr 1
      · exact Fin.ext hrm
      · exact Fin.ext hrn

/-- Euclidean-division form of 2D self-similarity. -/
theorem IsProlongable.fixedPoint_div_mod [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hk : 2 ≤ k) (hl : 2 ≤ l) (hφ : φ.IsProlongable a₀) (m n : ℕ) :
    φ.fixedPoint a₀ m n =
      φ.block (φ.fixedPoint a₀ (m / k) (n / l))
        ⟨m % k, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k))⟩
        ⟨n % l, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l))⟩ := by
  conv_lhs => rw [← Nat.div_add_mod m k, ← Nat.div_add_mod n l]
  exact hφ.fixedPoint_mul_add hk hl ⟨m % k, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k))⟩
    ⟨n % l, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l))⟩ (m / k) (n / l)

/-- **Unique 2D fixed-point characterization**: for `2 ≤ k`, `2 ≤ l`, and `φ` prolongable at `a₀`,
an infinite array `x : ℕ → ℕ → α` equals `φ.fixedPoint a₀` if and only if `x 0 0 = a₀` and
`x (k * m + r) (l * n + s) = φ.block (x m n) r s` for all `m, n : ℕ`, `r : Fin k`, `s : Fin l`. -/
theorem IsProlongable.eq_fixedPoint_iff [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hk : 2 ≤ k) (hl : 2 ≤ l) (hφ : φ.IsProlongable a₀) {x : ℕ → ℕ → α} :
    x = φ.fixedPoint a₀ ↔
      x 0 0 = a₀ ∧
        ∀ (m n : ℕ) (r : Fin k) (s : Fin l), x (k * m + r) (l * n + s) = φ.block (x m n) r s := by
  constructor
  · rintro rfl
    exact ⟨φ.fixedPoint_zero_zero a₀, fun m n r s ↦ hφ.fixedPoint_mul_add hk hl r s m n⟩
  · rintro ⟨hx0, hstep⟩
    funext m n
    suffices h : ∀ t m n : ℕ, m + n = t → x m n = φ.fixedPoint a₀ m n from h (m + n) m n rfl
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro m n hmn
      by_cases h0 : m = 0 ∧ n = 0
      · rcases h0 with ⟨rfl, rfl⟩
        rw [hx0, φ.fixedPoint_zero_zero]
      · have hm_le : m / k ≤ m := Nat.div_le_self m k
        have hn_le : n / l ≤ n := Nat.div_le_self n l
        have hlt : m / k + n / l < t := by
          rcases not_and_or.mp h0 with hm | hn
          · have : m / k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hk
            omega
          · have : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hl
            omega
        let r : Fin k := ⟨m % k, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k))⟩
        let s : Fin l := ⟨n % l, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l))⟩
        calc
          x m n = x (k * (m / k) + r) (l * (n / l) + s) := by
            rw [Nat.div_add_mod m k, Nat.div_add_mod n l]
          _ = φ.block (x (m / k) (n / l)) r s := hstep (m / k) (n / l) r s
          _ = φ.block (φ.fixedPoint a₀ (m / k) (n / l)) r s := by
            rw [ih (m / k + n / l) hlt (m / k) (n / l) rfl]
          _ = φ.fixedPoint a₀ m n := (hφ.fixedPoint_div_mod hk hl m n).symm

/-- Every entry of the `d`-th iterated prefix grid `φ.iterGrid a₀ d` agrees with the infinite
fixed-point array `φ.fixedPoint a₀`. -/
theorem IsProlongable.iterGrid_eq_fixedPoint [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hk : 2 ≤ k) (hl : 2 ≤ l) (hφ : φ.IsProlongable a₀)
    (d : ℕ) (i : Fin (k ^ d)) (j : Fin (l ^ d)) :
    φ.iterGrid a₀ d i j = φ.fixedPoint a₀ i j := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    simp
  | succ d ih =>
    rw [iterGrid_succ_apply, ih, ← hφ.fixedPoint_div_mod hk hl]

/-- Coherence of iterated prefix grids: for `d₁ ≤ d₂`, `φ.iterGrid a₀ d₁` agrees with the
top-left `(k ^ d₁) × (l ^ d₁)` block of `φ.iterGrid a₀ d₂`. -/
theorem IsProlongable.iterGrid_eq_of_le [NeZero k] [NeZero l] {φ : UniformMorphism2D k l α}
    {a₀ : α} (hk : 2 ≤ k) (hl : 2 ≤ l) (hφ : φ.IsProlongable a₀)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (i : Fin (k ^ d₁)) (j : Fin (l ^ d₁)) :
    φ.iterGrid a₀ d₂
      (Fin.castLE (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne k)) hd) i)
      (Fin.castLE (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne l)) hd) j) =
      φ.iterGrid a₀ d₁ i j := by
  rw [hφ.iterGrid_eq_fixedPoint hk hl d₂, hφ.iterGrid_eq_fixedPoint hk hl d₁]
  rfl

end FixedPoint

section Witnesses

/-- Every initial letter `a₀ : α` admits a prolongable `[k, l]`-uniform morphism. -/
theorem exists_isProlongable (k l : ℕ) [NeZero k] [NeZero l] {α : Type u} (a₀ : α) :
    ∃ φ : UniformMorphism2D k l α, φ.IsProlongable a₀ :=
  ⟨⟨fun a _ _ ↦ a⟩, rfl⟩

/-- On any nontrivial alphabet `α`, every initial letter `a₀ : α` admits a non-prolongable
`[k, l]`-uniform morphism. -/
theorem exists_not_isProlongable (k l : ℕ) [NeZero k] [NeZero l] {α : Type u} [Nontrivial α]
    (a₀ : α) :
    ∃ φ : UniformMorphism2D k l α, ¬ φ.IsProlongable a₀ := by
  obtain ⟨b, hb⟩ := exists_ne a₀
  exact ⟨⟨fun _ _ _ ↦ b⟩, hb⟩

end Witnesses

end UniformMorphism2D

section CodingAndAutomatic2D

/-- A two-dimensional **`[k', l']`-coding** from alphabet `α` to alphabet `β`, assigning to each
letter `a : α` a `k' × l'` block `block a : Fin k' → Fin l' → β`. -/
@[ext]
structure Coding2D (k' l' : ℕ) (α : Type u) (β : Type v) where
  /-- The `(r, s)`-th entry of the `k' × l'` output block of `a : α`. -/
  block : α → Fin k' → Fin l' → β

namespace Coding2D

variable {k' l' : ℕ} {α : Type u} {β : Type v}

/-- Apply a `[k', l']`-coding `τ` to an `M × N` grid `w`, producing an `(M * k') × (N * l')`
grid over `β`. -/
def applyGrid (τ : Coding2D k' l' α β) {M N : ℕ} (w : Fin M → Fin N → α)
    (i : Fin (M * k')) (j : Fin (N * l')) : β :=
  have hk : 0 < k' := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
  have hl : 0 < l' := Nat.pos_of_ne_zero fun h0 ↦ by have hj := j.isLt; simp [h0] at hj
  τ.block (w ⟨(i : ℕ) / k', (Nat.div_lt_iff_lt_mul hk).2 i.isLt⟩
    ⟨(j : ℕ) / l', (Nat.div_lt_iff_lt_mul hl).2 j.isLt⟩)
    ⟨(i : ℕ) % k', Nat.mod_lt i hk⟩ ⟨(j : ℕ) % l', Nat.mod_lt j hl⟩

/-- Definitional unfolding of `Coding2D.applyGrid`. -/
theorem applyGrid_def (τ : Coding2D k' l' α β) {M N : ℕ} (w : Fin M → Fin N → α) :
    τ.applyGrid w = fun (i : Fin (M * k')) (j : Fin (N * l')) ↦
      have hk : 0 < k' := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.isLt; simp [h0] at hi
      have hl : 0 < l' := Nat.pos_of_ne_zero fun h0 ↦ by have hj := j.isLt; simp [h0] at hj
      τ.block (w ⟨(i : ℕ) / k', (Nat.div_lt_iff_lt_mul hk).2 i.isLt⟩
        ⟨(j : ℕ) / l', (Nat.div_lt_iff_lt_mul hl).2 j.isLt⟩)
        ⟨(i : ℕ) % k', Nat.mod_lt i hk⟩ ⟨(j : ℕ) % l', Nat.mod_lt j hl⟩ := (rfl)

/-- Component evaluation formula for `Coding2D.applyGrid` when `k', l' ≠ 0`. -/
@[simp, grind =]
theorem applyGrid_apply [NeZero k'] [NeZero l'] (τ : Coding2D k' l' α β) {M N : ℕ}
    (w : Fin M → Fin N → α) (i : Fin (M * k')) (j : Fin (N * l')) :
    τ.applyGrid w i j =
      τ.block
        (w ⟨(i : ℕ) / k', (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne k'))).2 i.isLt⟩
           ⟨(j : ℕ) / l', (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne l'))).2 j.isLt⟩)
        ⟨(i : ℕ) % k', Nat.mod_lt i (Nat.pos_of_ne_zero (NeZero.ne k'))⟩
        ⟨(j : ℕ) % l', Nat.mod_lt j (Nat.pos_of_ne_zero (NeZero.ne l'))⟩ := (rfl)

/-- Apply a `[k', l']`-coding `τ` (`k', l' ≠ 0`) to an infinite 2D sequence `x : ℕ → ℕ → α`,
replacing each entry `x m n` with the `k' × l'` block `τ.block (x m n)`. -/
def applySeq [NeZero k'] [NeZero l'] (τ : Coding2D k' l' α β) (x : ℕ → ℕ → α)
    (m n : ℕ) : β :=
  τ.block (x (m / k') (n / l')) ⟨m % k', Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k'))⟩
    ⟨n % l', Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l'))⟩

/-- Definitional unfolding of `Coding2D.applySeq`. -/
theorem applySeq_def [NeZero k'] [NeZero l'] (τ : Coding2D k' l' α β) (x : ℕ → ℕ → α)
    (m n : ℕ) :
    τ.applySeq x m n =
      τ.block (x (m / k') (n / l')) ⟨m % k', Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k'))⟩
        ⟨n % l', Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l'))⟩ := (rfl)

/-- Applying a `[1, 1]`-coding evaluates `τ.block (x m n) 0 0`. -/
@[simp, grind =]
theorem applySeq_one (τ : Coding2D 1 1 α β) (x : ℕ → ℕ → α) (m n : ℕ) :
    τ.applySeq x m n = τ.block (x m n) 0 0 := by
  rw [applySeq_def, Nat.div_one, Nat.div_one]
  congr 1 <;> ext <;> exact Nat.mod_one _

/-- Block-coordinate evaluation of `τ.applySeq x` at `(k' * m + r, l' * n + s)`. -/
@[simp, grind =]
theorem applySeq_mul_add [NeZero k'] [NeZero l'] (τ : Coding2D k' l' α β) (x : ℕ → ℕ → α)
    (m n : ℕ) (r : Fin k') (s : Fin l') :
    τ.applySeq x (k' * m + r) (l' * n + s) = τ.block (x m n) r s := by
  have hk : 0 < k' := Nat.pos_of_ne_zero (NeZero.ne k')
  have hl : 0 < l' := Nat.pos_of_ne_zero (NeZero.ne l')
  have hdm : (k' * m + r) / k' = m := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
  have hdn : (l' * n + s) / l' = n := by
    rw [Nat.mul_add_div hl, Nat.div_eq_of_lt s.isLt, add_zero]
  have hrm : (k' * m + r) % k' = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hrn : (l' * n + s) % l' = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  rw [applySeq_def, hdm, hdn]
  congr 1
  · ext; exact hrm
  · ext; exact hrn

/-- Agreement of finite coded grids `τ.applyGrid (φ.iterGrid a₀ d)` with the infinite coded
sequence `τ.applySeq (φ.fixedPoint a₀)` for `2 ≤ k`, `2 ≤ l`, and `φ` prolongable at `a₀`. -/
theorem applyGrid_iterGrid_eq_applySeq {k l : ℕ} [NeZero k] [NeZero l] [NeZero k'] [NeZero l']
    (hk : 2 ≤ k) (hl : 2 ≤ l) {φ : UniformMorphism2D k l α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (τ : Coding2D k' l' α β) (d : ℕ)
    (i : Fin (k ^ d * k')) (j : Fin (l ^ d * l')) :
    τ.applyGrid (φ.iterGrid a₀ d) i j = τ.applySeq (φ.fixedPoint a₀) i j := by
  rw [applyGrid_apply, applySeq_def, hφ.iterGrid_eq_fixedPoint hk hl d]

end Coding2D

/-- A two-dimensional sequence `S : ℕ → ℕ → β` is **`[k, l]`-automatic** if `2 ≤ k`, `2 ≤ l`,
and `S` is the image under some `[k', l']`-coding (`k', l' ≠ 0`) of the fixed point of a
prolongable `[k, l]`-uniform morphism over a finite alphabet. -/
def IsAutomatic2D (k l : ℕ) [NeZero k] [NeZero l] {β : Type v} (S : ℕ → ℕ → β) : Prop :=
  2 ≤ k ∧ 2 ≤ l ∧
    ∃ (α : Type) (_ : Fintype α) (k' l' : ℕ) (_ : NeZero k') (_ : NeZero l')
      (φ : UniformMorphism2D k l α) (a₀ : α) (τ : Coding2D k' l' α β),
      φ.IsProlongable a₀ ∧ S = τ.applySeq (φ.fixedPoint a₀)

/-- Characterization of `IsAutomatic2D`. -/
theorem isAutomatic2D_iff (k l : ℕ) [NeZero k] [NeZero l] {β : Type v} (S : ℕ → ℕ → β) :
    IsAutomatic2D k l S ↔
      2 ≤ k ∧ 2 ≤ l ∧
        ∃ (α : Type) (_ : Fintype α) (k' l' : ℕ) (_ : NeZero k') (_ : NeZero l')
          (φ : UniformMorphism2D k l α) (a₀ : α) (τ : Coding2D k' l' α β),
          φ.IsProlongable a₀ ∧ S = τ.applySeq (φ.fixedPoint a₀) := Iff.rfl

/-- Every `[k, l]`-automatic two-dimensional sequence takes only finitely many values. -/
theorem IsAutomatic2D.finite_range {k l : ℕ} [NeZero k] [NeZero l] {β : Type v}
    {S : ℕ → ℕ → β} (hS : IsAutomatic2D k l S) :
    (Set.range (Function.uncurry S)).Finite := by
  rcases hS with ⟨_, _, α, _, k', l', _, _, φ, a₀, τ, _, rfl⟩
  let f : α × Fin k' × Fin l' → β := fun p ↦ τ.block p.1 p.2.1 p.2.2
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨⟨m, n⟩, rfl⟩
  exact ⟨(φ.fixedPoint a₀ (m / k') (n / l'),
    ⟨m % k', Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne k'))⟩,
    ⟨n % l', Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne l'))⟩), rfl⟩

/-- Every constant two-dimensional sequence is `[k, l]`-automatic for any `2 ≤ k`, `2 ≤ l`. -/
theorem isAutomatic2D_const {k l : ℕ} [NeZero k] [NeZero l] (hk : 2 ≤ k) (hl : 2 ≤ l)
    {β : Type v} (b : β) :
    IsAutomatic2D k l fun _ _ : ℕ ↦ b := by
  refine ⟨hk, hl, Unit, inferInstance, 1, 1, inferInstance, inferInstance,
    ⟨fun _ _ _ ↦ ()⟩, (), ⟨fun _ _ _ ↦ b⟩, rfl, funext fun m ↦ funext fun n ↦ rfl⟩

/-- Negative witness for `IsAutomatic2D`: the sum array `(m, n) ↦ m + n` on `ℕ` takes infinitely
many values and is therefore not `[k, l]`-automatic for any `k, l`. -/
theorem not_isAutomatic2D_add (k l : ℕ) [NeZero k] [NeZero l] :
    ¬ IsAutomatic2D k l fun m n : ℕ ↦ m + n := fun h ↦ by
  have hfin := h.finite_range
  have hsub : Set.univ ⊆ Set.range (Function.uncurry fun m n : ℕ ↦ m + n) := by
    intro m _
    exact ⟨(m, 0), by simp⟩
  exact Set.infinite_univ (hfin.subset hsub)

/-- The two-dimensional Thue–Morse `[2, 2]`-morphism on `Fin 2`:
`0 ↦ [[0, 1], [1, 0]]`, `1 ↦ [[1, 0], [0, 1]]`. -/
def thueMorseMorphism2D : UniformMorphism2D 2 2 (Fin 2) where
  block a r s :=
    match a, r, s with
    | 0, 0, 0 => 0 | 0, 0, 1 => 1
    | 0, 1, 0 => 1 | 0, 1, 1 => 0
    | 1, 0, 0 => 1 | 1, 0, 1 => 0
    | 1, 1, 0 => 0 | 1, 1, 1 => 1

/-- `thueMorseMorphism2D` is prolongable at `0`. -/
theorem isProlongable_thueMorseMorphism2D : thueMorseMorphism2D.IsProlongable 0 := by
  simp [thueMorseMorphism2D]

/-- A `[1, 2]`-coding on `Fin 2` doubling each symbol horizontally:
`0 ↦ [0, 0]`, `1 ↦ [1, 1]`. -/
def thueMorse2DCoding : Coding2D 1 2 (Fin 2) (Fin 2) where
  block a _ _ := a

/-- Explicit verification of the `4 × 4` second iterate `thueMorseMorphism2D.iterGrid 0 2`. -/
theorem thueMorseMorphism2D_iterGrid_two :
    (thueMorseMorphism2D.iterGrid 0 2 0 0 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 0 1 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 0 2 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 0 3 = 0) ∧
    (thueMorseMorphism2D.iterGrid 0 2 1 0 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 1 1 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 1 2 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 1 3 = 1) ∧
    (thueMorseMorphism2D.iterGrid 0 2 2 0 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 2 1 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 2 2 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 2 3 = 1) ∧
    (thueMorseMorphism2D.iterGrid 0 2 3 0 = 0 ∧
     thueMorseMorphism2D.iterGrid 0 2 3 1 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 3 2 = 1 ∧
     thueMorseMorphism2D.iterGrid 0 2 3 3 = 0) := by
  simp [UniformMorphism2D.iterGrid, thueMorseMorphism2D]

/-- Explicit verification of the `4 × 8` coded grid
`thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2)`. -/
theorem thueMorse2DCoding_iterGrid_two :
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 0 0 = 0 ∧
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 0 1 = 0 ∧
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 0 2 = 1 ∧
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 0 3 = 1 ∧
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 1 0 = 1 ∧
    thueMorse2DCoding.applyGrid (thueMorseMorphism2D.iterGrid 0 2) 1 2 = 0 := by
  simp [Coding2D.applyGrid_apply, thueMorse2DCoding, UniformMorphism2D.iterGrid,
    thueMorseMorphism2D]

/-- Positive non-constant witness for `IsAutomatic2D`: the `[1, 2]`-coded 2D Thue–Morse array is
`[2, 2]`-automatic and takes both values `0` and `1`. -/
theorem isAutomatic2D_thueMorse2D :
    IsAutomatic2D 2 2 (thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0)) ∧
      thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0) 0 0 = 0 ∧
      thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0) 0 2 = 1 := by
  refine ⟨⟨le_rfl, le_rfl, Fin 2, inferInstance, 1, 2, inferInstance, inferInstance,
    thueMorseMorphism2D, 0, thueMorse2DCoding, isProlongable_thueMorseMorphism2D, rfl⟩, ?_, ?_⟩
  · change thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0)
      (1 * 0 + (0 : Fin 1)) (2 * 0 + (0 : Fin 2)) = 0
    rw [Coding2D.applySeq_mul_add, UniformMorphism2D.fixedPoint_zero_zero]
    rfl
  · change thueMorse2DCoding.applySeq (thueMorseMorphism2D.fixedPoint 0)
      (1 * 0 + (0 : Fin 1)) (2 * 1 + (0 : Fin 2)) = 1
    rw [Coding2D.applySeq_mul_add]
    have hfp : thueMorseMorphism2D.fixedPoint 0 0 1 = 1 := by
      simpa [thueMorseMorphism2D] using
        isProlongable_thueMorseMorphism2D.fixedPoint_mul_add le_rfl le_rfl 0 1 0 0
    rw [hfp]
    rfl

end CodingAndAutomatic2D

section NumberWallPermutation

/-- The **number-wall grid bijection** `ℕ × ℕ ≃ {p : ℤ × ℕ // |p.1| ≤ (p.2 : ℤ)}` mapping
`(m, n) ↦ (-n + ⌊m / 2⌋, n + ⌈m / 2⌉)` with explicit inverse
`(a, b) ↦ (a + b, ⌊(b - a) / 2⌋)`. -/
def numberWallPermEquiv : (ℕ × ℕ) ≃ {p : ℤ × ℕ // |p.1| ≤ (p.2 : ℤ)} where
  toFun p :=
    ⟨(-(p.2 : ℤ) + ((p.1 / 2 : ℕ) : ℤ), p.2 + (p.1 + 1) / 2), by
      have hm : p.1 / 2 ≤ (p.1 + 1) / 2 := Nat.div_le_div_right (Nat.le_succ p.1)
      rw [abs_le]
      constructor <;> omega⟩
  invFun p := ((p.1.1 + p.1.2).toNat, ((p.1.2 - p.1.1) / 2).toNat)
  left_inv p := by
    rcases p with ⟨m, n⟩
    ext <;> dsimp only
    · have harg : (-(n : ℤ) + ((m / 2 : ℕ) : ℤ)) + ((n + (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) := by
        omega
      rw [harg, Int.toNat_natCast]
    · have hdiv :
          (((n + (m + 1) / 2 : ℕ) : ℤ) - (-(n : ℤ) + ((m / 2 : ℕ) : ℤ))) / 2 = (n : ℤ) := by
        omega
      rw [hdiv, Int.toNat_natCast]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    rcases abs_le.mp hab with ⟨hneg, hpos⟩
    have ha_b : 0 ≤ a + b := by omega
    have hb_a : 0 ≤ b - a := by omega
    let m : ℕ := (a + b).toNat
    let n : ℕ := ((b - a) / 2).toNat
    have hm_coe : (m : ℤ) = a + b := Int.toNat_of_nonneg ha_b
    have hn_nonneg : 0 ≤ ((b : ℤ) - a) / 2 := Int.ediv_nonneg hb_a (by decide)
    have hn_coe : (n : ℤ) = ((b : ℤ) - a) / 2 := Int.toNat_of_nonneg hn_nonneg
    ext <;> dsimp only [m, n]
    · change -(n : ℤ) + ((m / 2 : ℕ) : ℤ) = a
      omega
    · change n + (m + 1) / 2 = b
      omega

/-- First coordinate of `numberWallPermEquiv (m, n)`: `-n + ⌊m / 2⌋`. -/
@[simp, grind =]
theorem numberWallPermEquiv_apply_fst (m n : ℕ) :
    (numberWallPermEquiv (m, n)).1.1 = -(n : ℤ) + ((m / 2 : ℕ) : ℤ) := (rfl)

/-- Second coordinate of `numberWallPermEquiv (m, n)`: `n + ⌈m / 2⌉`. -/
@[simp, grind =]
theorem numberWallPermEquiv_apply_snd (m n : ℕ) :
    (numberWallPermEquiv (m, n)).1.2 = n + (m + 1) / 2 := (rfl)

/-- Inverse formula for `numberWallPermEquiv`. -/
@[simp, grind =]
theorem numberWallPermEquiv_symm_apply (p : {p : ℤ × ℕ // |p.1| ≤ (p.2 : ℤ)}) :
    numberWallPermEquiv.symm p = ((p.1.1 + p.1.2).toNat, ((p.1.2 - p.1.1) / 2).toNat) := (rfl)

/-- The **number-wall permutation** `𝒫` sending a 2D array `s : ℕ → ℕ → α` to the wedge array
`m : ℤ, n : ℕ ↦ s (m + n).toNat ((n - m) / 2).toNat` (`|m| ≤ n`). -/
def numberWallPerm {α : Type*} (s : ℕ → ℕ → α) (m : ℤ) (n : ℕ) : α :=
  s (m + n).toNat ((n - m) / 2).toNat

/-- Definitional unfolding of `numberWallPerm`. -/
theorem numberWallPerm_def {α : Type*} (s : ℕ → ℕ → α) (m : ℤ) (n : ℕ) :
    numberWallPerm s m n = s (m + n).toNat ((n - m) / 2).toNat := (rfl)

/-- Evaluating `numberWallPerm s` at the forward image `(-n + ⌊m / 2⌋, n + ⌈m / 2⌉)` recovers
`s m n`. -/
@[simp, grind =]
theorem numberWallPerm_forward {α : Type*} (s : ℕ → ℕ → α) (m n : ℕ) :
    numberWallPerm s (-(n : ℤ) + (m : ℤ) / 2) (n + (m + 1) / 2) = s m n := by
  have hinv := numberWallPermEquiv.left_inv (m, n)
  have h1 : (numberWallPermEquiv.symm (numberWallPermEquiv (m, n))).1 = m := congrArg Prod.fst hinv
  have h2 : (numberWallPermEquiv.symm (numberWallPermEquiv (m, n))).2 = n := congrArg Prod.snd hinv
  rw [numberWallPerm_def]
  have hdiv : ((m / 2 : ℕ) : ℤ) = (m : ℤ) / 2 := by
    simp [Int.natCast_ediv]
  rw [← hdiv]
  change s (numberWallPermEquiv.symm (numberWallPermEquiv (m, n))).1
    (numberWallPermEquiv.symm (numberWallPermEquiv (m, n))).2 = s m n
  rw [h1, h2]

/-- Inside the wedge `|m| ≤ n`, `numberWallPerm s m n` evaluates `s` at
`numberWallPermEquiv.symm ⟨(m, n), h⟩`. -/
theorem numberWallPerm_eq_symm {α : Type*} (s : ℕ → ℕ → α) {m : ℤ} {n : ℕ}
    (h : |m| ≤ (n : ℤ)) :
    numberWallPerm s m n =
      s (numberWallPermEquiv.symm ⟨(m, n), h⟩).1 (numberWallPermEquiv.symm ⟨(m, n), h⟩).2 :=
  rfl

/-- Concrete verification of rows `-1`, `0`, and `1` of the number-wall permutation `𝒫` on an
arbitrary 2D array `s : ℕ → ℕ → α`. -/
theorem numberWallPerm_example {α : Type*} (s : ℕ → ℕ → α) :
    (numberWallPerm s (-1) 1 = s 0 1 ∧ numberWallPerm s (-1) 2 = s 1 1 ∧
     numberWallPerm s (-1) 3 = s 2 2 ∧ numberWallPerm s (-1) 4 = s 3 2) ∧
    (numberWallPerm s 0 0 = s 0 0 ∧ numberWallPerm s 0 1 = s 1 0 ∧
     numberWallPerm s 0 2 = s 2 1 ∧ numberWallPerm s 0 3 = s 3 1 ∧
     numberWallPerm s 0 4 = s 4 2 ∧ numberWallPerm s 0 5 = s 5 2) ∧
    (numberWallPerm s 1 1 = s 2 0 ∧ numberWallPerm s 1 2 = s 3 0 ∧
     numberWallPerm s 1 3 = s 4 1 ∧ numberWallPerm s 1 4 = s 5 1) := by
  simp [numberWallPerm_def]

end NumberWallPermutation

end TauCeti
