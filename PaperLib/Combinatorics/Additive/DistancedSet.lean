module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# `q`-Distanced Sets, Maximal `q`-Distanced Subsets of `[n]`, and Cardinality Spectra

This module develops the theory of `q`-distanced subsets of `ℤ` and `ℕ`, maximal `q`-distanced
subsets of the integer interval `[n] = {1, ..., n}` (`Finset.Icc 1 n`), their sharp upper and
lower cardinality bounds, the full intermediate cardinality spectrum theorem, and a general
discrete Minkowski-interval finite-sum realization lemma.

1. **`q`-distanced sets (`Set.IsDistanced`, `Finset.IsDistanced`)**: A set `S ⊆ ℤ` (or
   `S : Finset ℕ`) is *`q`-distanced* if any two distinct elements lie at distance at least `q`.
   We establish monotonicity in the subset, antitonicity in `q`, translation and negation
   invariance on `ℤ`, decidability on `Finset ℕ`, the canonical `ℕ → ℤ` embedding bridge, and
   nontrivial positive and negative witnesses for every `q ≥ 2`.
2. **Maximal `q`-distanced subsets of `[n]` (`Finset.IsMaximalDistanced`,
   `Finset.maximalDistancedFinset`)**: A subset `S ⊆ Finset.Icc 1 n` is maximal `q`-distanced if
   `S` is `q`-distanced and no element of `Finset.Icc 1 n \ S` can be adjoined without violating
   the `q`-distanced property. For `q ≥ 1`, maximality is equivalent to every `t ∈ Finset.Icc 1 n`
   lying strictly within distance `q` of some element of `S`. Every `q`-distanced subset of `[n]`
   extends to a maximal one, so `Finset.maximalDistancedFinset q n` is always nonempty.
3. **Sharp cardinality bounds and full spectrum**: For every `q ≥ 1` and `n : ℕ`, every
   `q`-distanced subset of `[n]` has cardinality at most `⌈n / q⌉ = (n + q - 1) / q`, and every
   maximal `q`-distanced subset of `[n]` has cardinality at least
   `⌈n / (2 * q - 1)⌉ = (n + (2 * q - 1) - 1) / (2 * q - 1)`. Conversely, via an explicit
   gap-bucket construction, every integer `x` in the closed interval
   `[⌈n / (2 * q - 1)⌉, ⌈n / q⌉]` is attained as the cardinality of some maximal `q`-distanced
   subset of `[n]`.
4. **Discrete Minkowski-interval sums (`Finset.exists_sum_eq_of_mem_Icc`)**: Given finite families
   of lower and upper bounds `lo i ≤ hi i` on a `Finset ι`, every natural number between
   `∑ i ∈ I, lo i` and `∑ i ∈ I, hi i` is realized as `∑ i ∈ I, f i` with `lo i ≤ f i ≤ hi i`.

## Main declarations

* `Set.IsDistanced`, `Set.isDistanced_def`, `Set.isDistanced_iff`,
  `Set.isDistanced_image_add_left_iff`, `Set.isDistanced_image_neg_iff`,
  `Set.exists_isDistanced_and_not_isDistanced_int`: `q`-distanced sets in `ℤ`.
* `Finset.IsDistanced`, `Finset.isDistanced_def`, `Finset.isDistanced_iff`,
  `Finset.isDistanced_iff_set_int`, `Finset.isDistanced_iff_image_int`,
  `Finset.exists_isDistanced_and_not_isDistanced_nat`: `q`-distanced finsets in `ℕ`.
* `Finset.IsMaximalDistanced`, `Finset.isMaximalDistanced_iff_exists_dist_lt`,
  `Finset.isMaximalDistanced_zero_iff`, `Finset.isMaximalDistanced_of_le_one_iff`,
  `Finset.exists_superset_isMaximalDistanced`, `Finset.maximalDistancedFinset`,
  `Finset.mem_maximalDistancedFinset_iff`, `Finset.maximalDistancedFinset_nonempty`:
  maximal `q`-distanced subsets of `[n]` and the family `H_q(n)`.
* `Finset.card_le_ceil_div_of_isDistanced`, `Finset.card_le_natCeil_div_of_isDistanced`,
  `Finset.le_two_mul_sub_one_mul_card_of_isMaximalDistanced`,
  `Finset.ceil_div_two_mul_sub_one_le_card_of_isMaximalDistanced`,
  `Finset.natCeil_div_two_mul_sub_one_le_card_of_isMaximalDistanced`:
  sharp upper and lower cardinality bounds.
* `Finset.exists_isMaximalDistanced_card_iff`,
  `Finset.exists_isMaximalDistanced_card_iff_natCeil`: full cardinality spectrum theorem.
* `Finset.exists_sum_eq_of_mem_Icc`, `Finset.exists_sum_eq_iff_mem_Icc`:
  discrete Minkowski-interval sum realization.
-/

@[expose] public section

/-! ### `q`-distanced subsets of `ℤ` -/

namespace Set

/-- A subset `S ⊆ ℤ` is *`q`-distanced* if any two distinct elements `x, y ∈ S` satisfy
`|x - y| ≥ q`. -/
def IsDistanced (q : ℕ) (S : Set ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (q : ℤ) ≤ |x - y|

/-- Definitional equality for `Set.IsDistanced`. -/
theorem isDistanced_def (q : ℕ) (S : Set ℤ) :
    S.IsDistanced q = ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (q : ℤ) ≤ |x - y| := rfl

/-- Logical characterization of `Set.IsDistanced`. -/
@[grind =]
theorem isDistanced_iff {q : ℕ} {S : Set ℤ} :
    S.IsDistanced q ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (q : ℤ) ≤ |x - y| := Iff.rfl

theorem not_isDistanced_iff {q : ℕ} {S : Set ℤ} :
    ¬ S.IsDistanced q ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ |x - y| < q := by
  simp only [isDistanced_iff]; push Not; rfl

@[simp]
theorem isDistanced_empty (q : ℕ) : (∅ : Set ℤ).IsDistanced q :=
  fun _ hx ↦ False.elim hx

@[simp]
theorem isDistanced_singleton (q : ℕ) (a : ℤ) : ({a} : Set ℤ).IsDistanced q := by
  intro x hx y hy hxy
  rw [Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

@[simp]
theorem isDistanced_zero (S : Set ℤ) : S.IsDistanced 0 :=
  fun _ _ _ _ _ ↦ abs_nonneg _

@[simp]
theorem isDistanced_one (S : Set ℤ) : S.IsDistanced 1 := by
  intro x _ y _ hxy
  exact Int.one_le_abs (sub_ne_zero.mpr hxy)

theorem isDistanced_pair_iff {q : ℕ} {a b : ℤ} :
    ({a, b} : Set ℤ).IsDistanced q ↔ a ≠ b → (q : ℤ) ≤ |a - b| := by
  constructor
  · intro h hab
    exact h a (Set.mem_insert a {b}) b (Set.mem_insert_of_mem a rfl) hab
  · intro h x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact h hxy
    · rw [abs_sub_comm]; exact h hxy.symm
    · exact absurd rfl hxy

/-- Every subset of a `q`-distanced set in `ℤ` is `q`-distanced. -/
theorem IsDistanced.mono {q : ℕ} {S T : Set ℤ} (hT : T.IsDistanced q) (hST : S ⊆ T) :
    S.IsDistanced q :=
  fun x hx y hy hxy ↦ hT x (hST hx) y (hST hy) hxy

/-- A `q₂`-distanced set in `ℤ` is `q₁`-distanced for every `q₁ ≤ q₂`. -/
theorem IsDistanced.anti_param {q₁ q₂ : ℕ} {S : Set ℤ} (hS : S.IsDistanced q₂) (hq : q₁ ≤ q₂) :
    S.IsDistanced q₁ :=
  fun x hx y hy hxy ↦ le_trans (Int.ofNat_le.mpr hq) (hS x hx y hy hxy)

theorem isDistanced_insert_iff {q : ℕ} {a : ℤ} {S : Set ℤ} :
    (insert a S).IsDistanced q ↔ S.IsDistanced q ∧ ∀ s ∈ S, a ≠ s → (q : ℤ) ≤ |a - s| := by
  constructor
  · intro h
    refine ⟨h.mono (Set.subset_insert a S), fun s hs has ↦
      h a (Set.mem_insert a S) s (Set.mem_insert_of_mem a hs) has⟩
  · rintro ⟨hS, ha⟩ x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxS <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · exact ha y hyS hxy
    · rw [abs_sub_comm]; exact ha x hxS hxy.symm
    · exact hS x hxS y hyS hxy

/-- Left translation preserves the `q`-distanced property on `ℤ`. -/
theorem isDistanced_image_add_left_iff (q : ℕ) (a : ℤ) (S : Set ℤ) :
    ((a + ·) '' S).IsDistanced q ↔ S.IsDistanced q := by
  constructor
  · intro h x hx y hy hxy
    have h1 := h (a + x) ⟨x, hx, rfl⟩ (a + y) ⟨y, hy, rfl⟩ (by omega)
    simpa only [add_sub_add_left_eq_sub] using h1
  · intro h u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    dsimp only at huv ⊢
    rw [add_sub_add_left_eq_sub]
    exact h x hx y hy (by omega)

/-- Right translation preserves the `q`-distanced property on `ℤ`. -/
theorem isDistanced_image_add_right_iff (q : ℕ) (a : ℤ) (S : Set ℤ) :
    ((· + a) '' S).IsDistanced q ↔ S.IsDistanced q := by
  have heq : ((· + a) '' S) = ((a + ·) '' S) := by
    ext z; simp [add_comm]
  rw [heq, isDistanced_image_add_left_iff]

/-- Negation preserves the `q`-distanced property on `ℤ`. -/
theorem isDistanced_image_neg_iff (q : ℕ) (S : Set ℤ) :
    (Neg.neg '' S).IsDistanced q ↔ S.IsDistanced q := by
  constructor
  · intro h x hx y hy hxy
    have h1 := h (-x) ⟨x, hx, rfl⟩ (-y) ⟨y, hy, rfl⟩ (by omega)
    have habs : |-x - -y| = |x - y| := by
      rw [neg_sub_neg, abs_sub_comm]
    rwa [habs] at h1
  · intro h u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have habs : |-x - -y| = |x - y| := by
      rw [neg_sub_neg, abs_sub_comm]
    rw [habs]
    exact h x hx y hy (by omega)

/-- For every `q ≥ 2`, there exist nontrivial subsets of `ℤ` that are `q`-distanced and
nontrivial subsets of `ℤ` that fail to be `q`-distanced. -/
theorem exists_isDistanced_and_not_isDistanced_int {q : ℕ} (hq : 2 ≤ q) :
    (∃ S : Set ℤ, S.Nontrivial ∧ S.IsDistanced q) ∧
      (∃ S : Set ℤ, S.Nontrivial ∧ ¬ S.IsDistanced q) := by
  refine ⟨⟨{0, (q : ℤ)}, ⟨0, Set.mem_insert _ _, (q : ℤ), Set.mem_insert_of_mem _ rfl, by omega⟩,
    isDistanced_pair_iff.mpr fun _ ↦ ?_⟩,
    ⟨{0, 1}, ⟨0, Set.mem_insert _ _, 1, Set.mem_insert_of_mem _ rfl, by omega⟩, ?_⟩⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg q)]
  · rw [isDistanced_pair_iff]
    intro h
    have h1 := h (by omega)
    have habs : |(0 : ℤ) - 1| = 1 := by decide
    omega

end Set

/-! ### `q`-distanced finsets in `ℕ` -/

namespace Finset

/-- A finite set `S : Finset ℕ` is *`q`-distanced* if any two distinct elements `x, y ∈ S` satisfy
`Nat.dist x y ≥ q`. -/
def IsDistanced (q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → q ≤ Nat.dist x y

/-- Decidability of `Finset.IsDistanced q S`. -/
instance instDecidableIsDistanced (q : ℕ) (S : Finset ℕ) : Decidable (S.IsDistanced q) :=
  inferInstanceAs (Decidable (∀ x ∈ S, ∀ y ∈ S, x ≠ y → q ≤ Nat.dist x y))

/-- Definitional equality for `Finset.IsDistanced`. -/
theorem isDistanced_def (q : ℕ) (S : Finset ℕ) :
    S.IsDistanced q = ∀ x ∈ S, ∀ y ∈ S, x ≠ y → q ≤ Nat.dist x y := rfl

/-- Logical characterization of `Finset.IsDistanced`. -/
@[grind =]
theorem isDistanced_iff {q : ℕ} {S : Finset ℕ} :
    S.IsDistanced q ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → q ≤ Nat.dist x y := Iff.rfl

theorem not_isDistanced_iff {q : ℕ} {S : Finset ℕ} :
    ¬ S.IsDistanced q ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Nat.dist x y < q := by
  simp only [isDistanced_iff]; push Not; rfl

@[simp]
theorem isDistanced_empty (q : ℕ) : (∅ : Finset ℕ).IsDistanced q :=
  fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)

@[simp]
theorem isDistanced_singleton (q a : ℕ) : ({a} : Finset ℕ).IsDistanced q := by
  intro x hx y hy hxy
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

@[simp]
theorem isDistanced_zero (S : Finset ℕ) : S.IsDistanced 0 :=
  fun _ _ _ _ _ ↦ Nat.zero_le _

@[simp]
theorem isDistanced_one (S : Finset ℕ) : S.IsDistanced 1 := by
  intro x _ y _ hxy
  unfold Nat.dist
  omega

theorem isDistanced_pair_iff {q a b : ℕ} :
    ({a, b} : Finset ℕ).IsDistanced q ↔ a ≠ b → q ≤ Nat.dist a b := by
  constructor
  · intro h hab
    exact h a (by simp) b (by simp) hab
  · intro h x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact h hxy
    · rw [Nat.dist_comm]; exact h hxy.symm
    · exact absurd rfl hxy

/-- Every subset of a `q`-distanced finset in `ℕ` is `q`-distanced. -/
theorem IsDistanced.mono {q : ℕ} {S T : Finset ℕ} (hT : T.IsDistanced q) (hST : S ⊆ T) :
    S.IsDistanced q :=
  fun x hx y hy hxy ↦ hT x (hST hx) y (hST hy) hxy

/-- A `q₂`-distanced finset in `ℕ` is `q₁`-distanced for every `q₁ ≤ q₂`. -/
theorem IsDistanced.anti_param {q₁ q₂ : ℕ} {S : Finset ℕ} (hS : S.IsDistanced q₂) (hq : q₁ ≤ q₂) :
    S.IsDistanced q₁ :=
  fun x hx y hy hxy ↦ le_trans hq (hS x hx y hy hxy)

theorem isDistanced_insert_iff {q a : ℕ} {S : Finset ℕ} :
    (insert a S).IsDistanced q ↔ S.IsDistanced q ∧ ∀ s ∈ S, a ≠ s → q ≤ Nat.dist a s := by
  constructor
  · intro h
    refine ⟨h.mono (Finset.subset_insert a S), fun s hs has ↦
      h a (Finset.mem_insert_self a S) s (Finset.mem_insert_of_mem hs) has⟩
  · rintro ⟨hS, ha⟩ x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · exact ha y hyS hxy
    · rw [Nat.dist_comm]; exact ha x hxS hxy.symm
    · exact hS x hxS y hyS hxy

theorem isDistanced_iff_le_sub {q : ℕ} {S : Finset ℕ} :
    S.IsDistanced q ↔ ∀ x ∈ S, ∀ y ∈ S, x < y → q ≤ y - x := by
  constructor
  · intro h x hx y hy hxy
    have hd := h x hx y hy (ne_of_lt hxy)
    unfold Nat.dist at hd
    omega
  · intro h x hx y hy hxy
    unfold Nat.dist
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have := h x hx y hy hlt; omega
    · have := h y hy x hx hgt; omega

/-- A finite set `S : Finset ℕ` is `q`-distanced if and only if its canonical image in `ℤ` is
`q`-distanced in the sense of `Set.IsDistanced`. -/
theorem isDistanced_iff_set_int (q : ℕ) (S : Finset ℕ) :
    S.IsDistanced q ↔ ((Nat.cast : ℕ → ℤ) '' (S : Set ℕ)).IsDistanced q := by
  constructor
  · intro h u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun hEq ↦ huv (congrArg (Nat.cast : ℕ → ℤ) hEq)
    have hd := h x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    unfold Nat.dist at hd
    rcases le_total x y with hle | hle
    · rw [abs_of_nonpos (by omega : (x : ℤ) - y ≤ 0)]; omega
    · rw [abs_of_nonneg (by omega : 0 ≤ (x : ℤ) - y)]; omega
  · intro h x hx y hy hxy
    have hd := h (x : ℤ) ⟨x, Finset.mem_coe.mpr hx, rfl⟩ (y : ℤ) ⟨y, Finset.mem_coe.mpr hy, rfl⟩
      (by omega)
    unfold Nat.dist
    rcases le_total x y with hle | hle
    · rw [abs_of_nonpos (by omega : (x : ℤ) - y ≤ 0)] at hd; omega
    · rw [abs_of_nonneg (by omega : 0 ≤ (x : ℤ) - y)] at hd; omega

/-- A finite set `S : Finset ℕ` is `q`-distanced if and only if `S.image (Nat.cast : ℕ → ℤ)` is
`q`-distanced as a subset of `ℤ`. -/
theorem isDistanced_iff_image_int (q : ℕ) (S : Finset ℕ) :
    S.IsDistanced q ↔ ((S.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ).IsDistanced q := by
  rw [Finset.coe_image, isDistanced_iff_set_int]

/-- For every `q ≥ 2`, there exist nontrivial finsets in `ℕ` that are `q`-distanced and
nontrivial finsets in `ℕ` that fail to be `q`-distanced. -/
theorem exists_isDistanced_and_not_isDistanced_nat {q : ℕ} (hq : 2 ≤ q) :
    (∃ S : Finset ℕ, S.Nontrivial ∧ S.IsDistanced q) ∧
      (∃ S : Finset ℕ, S.Nontrivial ∧ ¬ S.IsDistanced q) := by
  refine ⟨⟨{1, 1 + q}, ⟨1, by simp, 1 + q, by simp, by omega⟩,
    isDistanced_pair_iff.mpr fun _ ↦ by unfold Nat.dist; omega⟩,
    ⟨{1, 2}, ⟨1, by simp, 2, by simp, by omega⟩, ?_⟩⟩
  rw [isDistanced_pair_iff]
  intro h
  have := h (by omega)
  unfold Nat.dist at this
  omega

/-! ### Maximal `q`-distanced subsets of `[n] = Finset.Icc 1 n` -/

/-- A finite set `S : Finset ℕ` is a *maximal `q`-distanced subset of `[n] = {1, ..., n}`* if
`S ⊆ Finset.Icc 1 n`, `S` is `q`-distanced, and no element `t ∈ Finset.Icc 1 n \ S` can be
inserted into `S` while remaining `q`-distanced. -/
def IsMaximalDistanced (q n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 n ∧ S.IsDistanced q ∧
    ∀ t ∈ Finset.Icc 1 n, t ∉ S → ¬ (insert t S).IsDistanced q

/-- Decidability of `Finset.IsMaximalDistanced q n S`. -/
instance instDecidableIsMaximalDistanced (q n : ℕ) (S : Finset ℕ) :
    Decidable (S.IsMaximalDistanced q n) :=
  inferInstanceAs (Decidable (S ⊆ Finset.Icc 1 n ∧ S.IsDistanced q ∧
    ∀ t ∈ Finset.Icc 1 n, t ∉ S → ¬ (insert t S).IsDistanced q))

/-- Definitional equality for `Finset.IsMaximalDistanced`. -/
theorem isMaximalDistanced_def (q n : ℕ) (S : Finset ℕ) :
    S.IsMaximalDistanced q n =
      (S ⊆ Finset.Icc 1 n ∧ S.IsDistanced q ∧
        ∀ t ∈ Finset.Icc 1 n, t ∉ S → ¬ (insert t S).IsDistanced q) := rfl

/-- Logical characterization of `Finset.IsMaximalDistanced`. -/
@[grind =]
theorem isMaximalDistanced_iff {q n : ℕ} {S : Finset ℕ} :
    S.IsMaximalDistanced q n ↔
      S ⊆ Finset.Icc 1 n ∧ S.IsDistanced q ∧
        ∀ t ∈ Finset.Icc 1 n, t ∉ S → ¬ (insert t S).IsDistanced q := Iff.rfl

/-- For `q ≥ 1`, a subset `S ⊆ Finset.Icc 1 n` is maximal `q`-distanced if and only if `S` is
`q`-distanced and every element `t ∈ Finset.Icc 1 n` lies at distance strictly less than `q` from
some element of `S`. -/
theorem isMaximalDistanced_iff_exists_dist_lt {q n : ℕ} (hq : 0 < q) {S : Finset ℕ} :
    S.IsMaximalDistanced q n ↔
      S ⊆ Finset.Icc 1 n ∧ S.IsDistanced q ∧ ∀ t ∈ Finset.Icc 1 n, ∃ s ∈ S, Nat.dist t s < q := by
  rw [isMaximalDistanced_iff]
  refine ⟨fun ⟨hSub, hDist, hMax⟩ ↦ ⟨hSub, hDist, fun t ht ↦ ?_⟩,
    fun ⟨hSub, hDist, hCov⟩ ↦ ⟨hSub, hDist, fun t ht htS hins ↦ ?_⟩⟩
  · by_cases htS : t ∈ S
    · exact ⟨t, htS, by simpa only [Nat.dist_self] using hq⟩
    · have hnot := hMax t ht htS
      rw [isDistanced_insert_iff, not_and_or] at hnot
      have hfail : ¬ ∀ s ∈ S, t ≠ s → q ≤ Nat.dist t s := hnot.resolve_left (not_not.mpr hDist)
      push Not at hfail
      rcases hfail with ⟨s, hs, _, hlt⟩
      exact ⟨s, hs, hlt⟩
  · rcases hCov t ht with ⟨s, hs, hlt⟩
    have hts : t ≠ s := fun hEq ↦ htS (hEq ▸ hs)
    have hge := (isDistanced_insert_iff.mp hins).2 s hs hts
    omega

/-- When `n = 0`, the empty set is the unique maximal `q`-distanced subset of `[0]`. -/
@[simp]
theorem isMaximalDistanced_zero_iff (q : ℕ) (S : Finset ℕ) :
    S.IsMaximalDistanced q 0 ↔ S = ∅ := by
  rw [isMaximalDistanced_iff]
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc]
  constructor
  · rintro ⟨hSub, _, _⟩
    exact Finset.subset_empty.mp hSub
  · rintro rfl
    exact ⟨Finset.empty_subset _, isDistanced_empty q,
      fun _ ht ↦ False.elim (Finset.notMem_empty _ ht)⟩

/-- When `q ≤ 1`, the full interval `Finset.Icc 1 n` is the unique maximal `q`-distanced subset
of `[n]`. -/
theorem isMaximalDistanced_of_le_one_iff {q n : ℕ} (hq : q ≤ 1) {S : Finset ℕ} :
    S.IsMaximalDistanced q n ↔ S = Finset.Icc 1 n := by
  have hall : ∀ T : Finset ℕ, T.IsDistanced q := fun T ↦ (isDistanced_one T).anti_param hq
  rw [isMaximalDistanced_iff]
  constructor
  · rintro ⟨hSub, _, hMax⟩
    refine Finset.Subset.antisymm hSub fun t ht ↦ ?_
    by_contra htS
    exact hMax t ht htS (hall _)
  · rintro rfl
    exact ⟨Finset.Subset.refl _, hall _, fun _ ht htS ↦ absurd ht htS⟩

/-- Every maximal `q`-distanced subset of `[n]` with `0 < q` and `0 < n` is nonempty. -/
theorem IsMaximalDistanced.nonempty_of_pos {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {S : Finset ℕ}
    (hS : S.IsMaximalDistanced q n) : S.Nonempty := by
  rcases ((isMaximalDistanced_iff_exists_dist_lt hq).mp hS).2.2 1
    (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) with ⟨s, hs, _⟩
  exact ⟨s, hs⟩

/-- Every `q`-distanced subset of `[n]` is contained in a maximal `q`-distanced subset of `[n]`. -/
theorem exists_superset_isMaximalDistanced {q n : ℕ} {S : Finset ℕ}
    (hSub : S ⊆ Finset.Icc 1 n) (hDist : S.IsDistanced q) :
    ∃ T : Finset ℕ, S ⊆ T ∧ T.IsMaximalDistanced q n := by
  let F : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter (fun T ↦ S ⊆ T ∧ T.IsDistanced q)
  have hSmem : S ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, Finset.Subset.refl S, hDist⟩
  obtain ⟨T, hTmem, hTmax⟩ := F.exists_max_image Finset.card ⟨S, hSmem⟩
  rcases Finset.mem_filter.mp hTmem with ⟨hTpow, hST, hTdist⟩
  have hTsub : T ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp hTpow
  refine ⟨T, hST, hTsub, hTdist, fun t ht htT hins ↦ ?_⟩
  have hinsMem : insert t T ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      hST.trans (Finset.subset_insert t T), hins⟩
    exact Finset.insert_subset ht hTsub
  have hcard := hTmax (insert t T) hinsMem
  rw [Finset.card_insert_of_notMem htT] at hcard
  omega

/-- Concrete positive witness: `{1, 3, 5}` is a maximal `2`-distanced subset of `[5]`. -/
theorem isMaximalDistanced_two_five_witness_pos :
    ({1, 3, 5} : Finset ℕ).IsMaximalDistanced 2 5 := by decide

/-- Concrete minimal-cardinality positive witness: `{2, 4}` is a maximal `2`-distanced subset
of `[5]`. -/
theorem isMaximalDistanced_two_five_witness_min :
    ({2, 4} : Finset ℕ).IsMaximalDistanced 2 5 := by decide

/-- Concrete negative witness: `{1, 5}` is not a maximal `2`-distanced subset of `[5]` (since `3`
can be adjoined). -/
theorem isMaximalDistanced_two_five_witness_neg :
    ¬ ({1, 5} : Finset ℕ).IsMaximalDistanced 2 5 := by decide

/-- The finite family `H_q(n)` of all maximal `q`-distanced subsets of `[n] = {1, ..., n}`. -/
def maximalDistancedFinset (q n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (Finset.IsMaximalDistanced q n)

/-- Definitional equality for `Finset.maximalDistancedFinset`. -/
theorem maximalDistancedFinset_def (q n : ℕ) :
    maximalDistancedFinset q n =
      (Finset.Icc 1 n).powerset.filter (Finset.IsMaximalDistanced q n) := rfl

/-- Membership in `Finset.maximalDistancedFinset q n` is equivalent to
`Finset.IsMaximalDistanced`. -/
@[simp, grind =]
theorem mem_maximalDistancedFinset_iff {q n : ℕ} {S : Finset ℕ} :
    S ∈ maximalDistancedFinset q n ↔ S.IsMaximalDistanced q n := by
  simp only [maximalDistancedFinset, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The family `Finset.maximalDistancedFinset q n` is nonempty for all `q, n : ℕ`. -/
theorem maximalDistancedFinset_nonempty (q n : ℕ) : (maximalDistancedFinset q n).Nonempty := by
  obtain ⟨T, _, hT⟩ :=
    exists_superset_isMaximalDistanced (Finset.empty_subset (Finset.Icc 1 n)) (isDistanced_empty q)
  exact ⟨T, (mem_maximalDistancedFinset_iff).mpr hT⟩

/-! ### Sharp upper and lower cardinality bounds -/

private lemma add_sub_one_div_le_iff {n d m : ℕ} (hd : 1 ≤ d) :
    (n + d - 1) / d ≤ m ↔ n ≤ m * d := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d), mul_comm d m]
  omega

private lemma natCeil_div_eq_add_sub_one_div {n d : ℕ} (hd : 1 ≤ d) :
    ⌈(n : ℝ) / (d : ℕ)⌉₊ = (n + d - 1) / d := by
  have hdpos : (0 : ℝ) < (d : ℕ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hdpos]
    have hle : n ≤ ((n + d - 1) / d) * d := (add_sub_one_div_le_iff hd).mp le_rfl
    exact_mod_cast hle
  · rw [add_sub_one_div_le_iff hd]
    have hle : (n : ℝ) / (d : ℕ) ≤ ⌈(n : ℝ) / (d : ℕ)⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hdpos] at hle
    exact_mod_cast hle

/-- Every `q`-distanced subset of `[n]` (`q ≥ 1`) has cardinality at most `(n + q - 1) / q`. -/
theorem card_le_ceil_div_of_isDistanced {q n : ℕ} (hq : 1 ≤ q) {S : Finset ℕ}
    (hSub : S ⊆ Finset.Icc 1 n) (hDist : S.IsDistanced q) :
    S.card ≤ (n + q - 1) / q := by
  have hmaps : Set.MapsTo (fun x ↦ (x - 1) / q) (S : Set ℕ)
      ((Finset.range ((n + q - 1) / q) : Finset ℕ) : Set ℕ) := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hSub (Finset.mem_coe.mp hx))
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hstep : (x - 1) / q + 1 = (x - 1 + q) / q :=
      (Nat.add_div_right (x - 1) (by omega : 0 < q)).symm
    have hle : (x - 1 + q) / q ≤ (n + q - 1) / q := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun x ↦ (x - 1) / q) (S : Set ℕ) := by
    intro x hx y hy hEq
    dsimp only at hEq
    by_contra hxy
    have hxIcc := Finset.mem_Icc.mp (hSub (Finset.mem_coe.mp hx))
    have hyIcc := Finset.mem_Icc.mp (hSub (Finset.mem_coe.mp hy))
    have hdist := isDistanced_iff_le_sub.mp hDist
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hgap := hdist x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hlt
      have h1 : (x - 1) / q + 1 = (x - 1 + q) / q :=
        (Nat.add_div_right (x - 1) (by omega : 0 < q)).symm
      have h2 : (x - 1 + q) / q ≤ (y - 1) / q := Nat.div_le_div_right (by omega)
      omega
    · have hgap := hdist y (Finset.mem_coe.mp hy) x (Finset.mem_coe.mp hx) hgt
      have h1 : (y - 1) / q + 1 = (y - 1 + q) / q :=
        (Nat.add_div_right (y - 1) (by omega : 0 < q)).symm
      have h2 : (y - 1 + q) / q ≤ (x - 1) / q := Nat.div_le_div_right (by omega)
      omega
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (fun x ↦ (x - 1) / q) hmaps hinj

/-- Real-ceiling form of `Finset.card_le_ceil_div_of_isDistanced`: every `q`-distanced subset of
`[n]` (`q ≥ 1`) has cardinality at most `⌈(n : ℝ) / q⌉₊`. -/
theorem card_le_natCeil_div_of_isDistanced {q n : ℕ} (hq : 1 ≤ q) {S : Finset ℕ}
    (hSub : S ⊆ Finset.Icc 1 n) (hDist : S.IsDistanced q) :
    S.card ≤ ⌈(n : ℝ) / q⌉₊ := by
  rw [natCeil_div_eq_add_sub_one_div hq]
  exact card_le_ceil_div_of_isDistanced hq hSub hDist

/-- Every maximal `q`-distanced subset `S` of `[n]` (`q ≥ 1`) satisfies
`n ≤ (2 * q - 1) * S.card`. -/
theorem le_two_mul_sub_one_mul_card_of_isMaximalDistanced {q n : ℕ} (hq : 1 ≤ q) {S : Finset ℕ}
    (hS : S.IsMaximalDistanced q n) :
    n ≤ (2 * q - 1) * S.card := by
  have hcov : Finset.Icc 1 n ⊆ S.biUnion (fun s ↦ Finset.Icc (s + 1 - q) (s + q - 1)) := by
    intro t ht
    rcases ((isMaximalDistanced_iff_exists_dist_lt (by omega : 0 < q)).mp hS).2.2 t ht with
      ⟨s, hs, hlt⟩
    rw [Finset.mem_biUnion]
    refine ⟨s, hs, Finset.mem_Icc.mpr ?_⟩
    unfold Nat.dist at hlt
    omega
  have hcard1 : n ≤ (S.biUnion (fun s ↦ Finset.Icc (s + 1 - q) (s + q - 1))).card := by
    have := Finset.card_le_card hcov
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have hcard2 :
      (S.biUnion (fun s ↦ Finset.Icc (s + 1 - q) (s + q - 1))).card ≤
        ∑ s ∈ S, (Finset.Icc (s + 1 - q) (s + q - 1)).card :=
    Finset.card_biUnion_le
  have hcard3 :
      ∑ s ∈ S, (Finset.Icc (s + 1 - q) (s + q - 1)).card ≤ ∑ _s ∈ S, (2 * q - 1) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Nat.card_Icc]
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hcard3
  exact le_trans hcard1 (le_trans hcard2 hcard3)

/-- Every maximal `q`-distanced subset of `[n]` (`q ≥ 1`) has cardinality at least
`(n + (2 * q - 1) - 1) / (2 * q - 1)`. -/
theorem ceil_div_two_mul_sub_one_le_card_of_isMaximalDistanced {q n : ℕ} (hq : 1 ≤ q)
    {S : Finset ℕ} (hS : S.IsMaximalDistanced q n) :
    (n + (2 * q - 1) - 1) / (2 * q - 1) ≤ S.card := by
  rw [add_sub_one_div_le_iff (by omega : 1 ≤ 2 * q - 1), mul_comm]
  exact le_two_mul_sub_one_mul_card_of_isMaximalDistanced hq hS

/-- Real-ceiling form of `Finset.ceil_div_two_mul_sub_one_le_card_of_isMaximalDistanced`: every
maximal `q`-distanced subset of `[n]` (`q ≥ 1`) has cardinality at least
`⌈(n : ℝ) / (2 * q - 1 : ℕ)⌉₊`. -/
theorem natCeil_div_two_mul_sub_one_le_card_of_isMaximalDistanced {q n : ℕ} (hq : 1 ≤ q)
    {S : Finset ℕ} (hS : S.IsMaximalDistanced q n) :
    ⌈(n : ℝ) / (2 * q - 1 : ℕ)⌉₊ ≤ S.card := by
  rw [natCeil_div_eq_add_sub_one_div (by omega : 1 ≤ 2 * q - 1)]
  exact ceil_div_two_mul_sub_one_le_card_of_isMaximalDistanced hq hS

/-! ### Full intermediate cardinality spectrum theorem -/

private lemma sum_range_min_sub_mul (c D : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, min c (D - i * c) = min D (k * c) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    omega

/-- Full cardinality spectrum theorem for maximal `q`-distanced subsets of `[n]`: for every
`q ≥ 1` and all `n, x : ℕ`, there exists a maximal `q`-distanced subset of `[n]` of cardinality
`x` if and only if `(n + (2 * q - 1) - 1) / (2 * q - 1) ≤ x ≤ (n + q - 1) / q`. -/
theorem exists_isMaximalDistanced_card_iff {q n x : ℕ} (hq : 1 ≤ q) :
    (∃ S : Finset ℕ, S.IsMaximalDistanced q n ∧ S.card = x) ↔
      (n + (2 * q - 1) - 1) / (2 * q - 1) ≤ x ∧ x ≤ (n + q - 1) / q := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨ceil_div_two_mul_sub_one_le_card_of_isMaximalDistanced hq hS,
      card_le_ceil_div_of_isDistanced hq hS.1 hS.2.1⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hn : n = 0
    · subst hn
      have hx0 : x = 0 := by
        have hdiv : (0 + q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
        omega
      subst hx0
      exact ⟨∅, (isMaximalDistanced_zero_iff q ∅).mpr rfl, rfl⟩
    · have hnpos : 1 ≤ n := by omega
      have hmul_lo : n ≤ x * (2 * q - 1) :=
        (add_sub_one_div_le_iff (by omega : 1 ≤ 2 * q - 1)).mp hlo
      have hxpos : 1 ≤ x := by
        by_contra hx0
        have : x = 0 := by omega
        subst this
        omega
      have hmul_hi : x * q ≤ n + q - 1 := by
        calc
          x * q ≤ ((n + q - 1) / q) * q := Nat.mul_le_mul_right q hhi
          _ ≤ n + q - 1 := Nat.div_mul_le_self (n + q - 1) q
      have hbase_le : (x - 1) * q ≤ n - 1 := by
        have : x * q = (x - 1) * q + q := by
          conv_lhs => rw [show x = (x - 1) + 1 by omega, Nat.add_mul, one_mul]
        omega
      let D : ℕ := (n - 1) - (x - 1) * q
      have hD_le : D ≤ (x + 1) * (q - 1) := by
        have hident : (x - 1) * q + (x + 1) * (q - 1) + 1 = x * (2 * q - 1) := by
          have h1 : (x - 1) * q + q = x * q := by
            conv_rhs => rw [show x = (x - 1) + 1 by omega, Nat.add_mul, one_mul]
          have h2 : (x + 1) * (q - 1) + (x + 1) = (x + 1) * q := by
            rw [← Nat.mul_add_one, show q - 1 + 1 = q by omega]
          have h3 : x * (2 * q - 1) + x = x * (2 * q) := by
            rw [← Nat.mul_add_one, show 2 * q - 1 + 1 = 2 * q by omega]
          have h4 : (x + 1) * q = x * q + q := by rw [Nat.add_mul, one_mul]
          have h5 : x * (2 * q) = x * q + x * q := by rw [two_mul, Nat.mul_add]
          omega
        omega
      let δ : ℕ → ℕ := fun i ↦ min (q - 1) (D - i * (q - 1))
      have hδ_le : ∀ i : ℕ, δ i ≤ q - 1 := fun i ↦ min_le_left _ _
      have hδ_sum : ∑ i ∈ Finset.range (x + 1), δ i = D := by
        simpa only [δ, min_eq_left hD_le] using sum_range_min_sub_mul (q - 1) D (x + 1)
      let s : ℕ → ℕ := fun j ↦ 1 + j * q + ∑ i ∈ Finset.range (j + 1), δ i
      have hs_zero : s 0 = 1 + δ 0 := by simp [s]
      have hs_succ : ∀ j : ℕ, s (j + 1) = s j + q + δ (j + 1) := by
        intro j
        simp only [s, Finset.sum_range_succ, Nat.add_mul, one_mul]
        omega
      have hs_strictMono : StrictMono s := by
        refine strictMono_nat_of_lt_succ fun j ↦ ?_
        rw [hs_succ]
        omega
      have hs_gap_lo : ∀ j : ℕ, s j + q ≤ s (j + 1) := by
        intro j; rw [hs_succ]; omega
      have hs_gap_hi : ∀ j : ℕ, s (j + 1) ≤ s j + (2 * q - 1) := by
        intro j; rw [hs_succ]; have := hδ_le (j + 1); omega
      have hs_last : s (x - 1) + δ x = n := by
        have hsplit : ∑ i ∈ Finset.range x, δ i + δ x = D := by
          rw [← Finset.sum_range_succ, hδ_sum]
        have hxsub : x - 1 + 1 = x := by omega
        simp only [s, hxsub]
        omega
      refine ⟨(Finset.range x).image s, ?_, ?_⟩
      · rw [isMaximalDistanced_iff_exists_dist_lt (by omega : 0 < q)]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          have hle1 : 1 ≤ s j := by
            have := hs_strictMono.monotone (Nat.zero_le j)
            omega
          have hlen : s j ≤ n := by
            have := hs_strictMono.monotone (show j ≤ x - 1 by omega)
            omega
          exact Finset.mem_Icc.mpr ⟨hle1, hlen⟩
        · rw [isDistanced_iff_le_sub]
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
          have hij : i < j := hs_strictMono.lt_iff_lt.mp hab
          have hle : s (i + 1) ≤ s j := hs_strictMono.monotone (Nat.succ_le_of_lt hij)
          have hgap := hs_gap_lo i
          omega
        · intro t ht
          rcases Finset.mem_Icc.mp ht with ⟨ht1, htn⟩
          by_cases hle0 : t ≤ s 0
          · refine ⟨s 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
            have := hδ_le 0
            unfold Nat.dist
            omega
          · by_cases hgeLast : s (x - 1) ≤ t
            · refine ⟨s (x - 1),
                Finset.mem_image.mpr ⟨x - 1, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
              have := hδ_le x
              unfold Nat.dist
              omega
            · let J : Finset ℕ := (Finset.range x).filter (fun j ↦ s j ≤ t)
              have hJ0 : 0 ∈ J := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega⟩
              let j := J.max' ⟨0, hJ0⟩
              have hjmem : j ∈ J := Finset.max'_mem J ⟨0, hJ0⟩
              have hjlt : j < x := Finset.mem_range.mp (Finset.mem_filter.mp hjmem).1
              have hjsle : s j ≤ t := (Finset.mem_filter.mp hjmem).2
              have hjne : j ≠ x - 1 := by
                intro hEq
                rw [hEq] at hjsle
                exact hgeLast hjsle
              have hj1lt : j + 1 < x := by omega
              have htlt : t < s (j + 1) := by
                by_contra hnot
                have hj1mem : j + 1 ∈ J :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1lt, by omega⟩
                have hle := Finset.le_max' J (j + 1) hj1mem
                omega
              have hgap := hs_gap_hi j
              by_cases hmid : t < s j + q
              · refine ⟨s j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjlt, rfl⟩, ?_⟩
                unfold Nat.dist
                omega
              · refine ⟨s (j + 1), Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hj1lt, rfl⟩,
                  ?_⟩
                unfold Nat.dist
                omega
      · rw [Finset.card_image_of_injective _ hs_strictMono.injective, Finset.card_range]

/-- Real-ceiling form of `Finset.exists_isMaximalDistanced_card_iff`: for every `q ≥ 1` and all
`n, x : ℕ`, there exists a maximal `q`-distanced subset of `[n]` of cardinality `x` if and only if
`⌈(n : ℝ) / (2 * q - 1 : ℕ)⌉₊ ≤ x ≤ ⌈(n : ℝ) / q⌉₊`. -/
theorem exists_isMaximalDistanced_card_iff_natCeil {q n x : ℕ} (hq : 1 ≤ q) :
    (∃ S : Finset ℕ, S.IsMaximalDistanced q n ∧ S.card = x) ↔
      ⌈(n : ℝ) / (2 * q - 1 : ℕ)⌉₊ ≤ x ∧ x ≤ ⌈(n : ℝ) / q⌉₊ := by
  rw [natCeil_div_eq_add_sub_one_div (by omega : 1 ≤ 2 * q - 1),
    natCeil_div_eq_add_sub_one_div hq]
  exact exists_isMaximalDistanced_card_iff hq

/-! ### Discrete Minkowski-interval finite-sum realization -/

/-- Discrete intermediate-value realization for finite sums of natural numbers: given bounds
`lo i ≤ hi i` on `I : Finset ι` and a target `x` with `∑ i ∈ I, lo i ≤ x ≤ ∑ i ∈ I, hi i`, there
exists `f : ι → ℕ` with `lo i ≤ f i ≤ hi i` for all `i ∈ I` and `∑ i ∈ I, f i = x`. -/
theorem exists_sum_eq_of_mem_Icc {ι : Type*} (I : Finset ι) (lo hi : ι → ℕ)
    (hle : ∀ i ∈ I, lo i ≤ hi i) {x : ℕ}
    (hx_lo : ∑ i ∈ I, lo i ≤ x) (hx_hi : x ≤ ∑ i ∈ I, hi i) :
    ∃ f : ι → ℕ, (∀ i ∈ I, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ I, f i = x := by
  classical
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty] at hx_lo hx_hi
    refine ⟨lo, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), ?_⟩
    simp only [Finset.sum_empty]
    omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx_lo hx_hi
    have ha_le : lo a ≤ hi a := hle a (Finset.mem_insert_self a s)
    have hs_le : ∀ i ∈ s, lo i ≤ hi i := fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    have hsum_le : ∑ i ∈ s, lo i ≤ ∑ i ∈ s, hi i := Finset.sum_le_sum hs_le
    let v : ℕ := min (hi a) (x - ∑ i ∈ s, lo i)
    have hv_lo : lo a ≤ v := by omega
    have hv_hi : v ≤ hi a := min_le_left _ _
    have hv_le_x : v ≤ x := by omega
    have hx'_lo : ∑ i ∈ s, lo i ≤ x - v := by omega
    have hx'_hi : x - v ≤ ∑ i ∈ s, hi i := by omega
    obtain ⟨g, hg_bounds, hg_sum⟩ := ih hs_le hx'_lo hx'_hi
    refine ⟨Function.update g a v, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [Function.update_self]
        exact ⟨hv_lo, hv_hi⟩
      · have hia : i ≠ a := fun hEq ↦ ha (hEq ▸ his)
        simp only [Function.update_of_ne hia]
        exact hg_bounds i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have hsum_eq : ∑ i ∈ s, Function.update g a v i = ∑ i ∈ s, g i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun hEq ↦ ha (hEq ▸ hi)
        exact Function.update_of_ne hia v g
      rw [hsum_eq, hg_sum]
      omega

/-- Necessary and sufficient condition for a natural number `x` to be realized as `∑ i ∈ I, f i`
with `lo i ≤ f i ≤ hi i` on `I : Finset ι` (assuming `lo i ≤ hi i` on `I`). -/
theorem exists_sum_eq_iff_mem_Icc {ι : Type*} (I : Finset ι) (lo hi : ι → ℕ)
    (hle : ∀ i ∈ I, lo i ≤ hi i) (x : ℕ) :
    (∃ f : ι → ℕ, (∀ i ∈ I, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ I, f i = x) ↔
      ∑ i ∈ I, lo i ≤ x ∧ x ≤ ∑ i ∈ I, hi i := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨Finset.sum_le_sum fun i hi ↦ (hf i hi).1, Finset.sum_le_sum fun i hi ↦ (hf i hi).2⟩
  · rintro ⟨hx_lo, hx_hi⟩
    exact exists_sum_eq_of_mem_Icc I lo hi hle hx_lo hx_hi

end Finset
