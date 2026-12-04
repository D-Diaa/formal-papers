module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carry-Free Base-`B` Digit Boxes and Linear Relation Lifting

This module develops the discrete digit-box and carry-free base-`B` evaluation infrastructure
underlying Behrend's 1946 progression-free sphere construction, Ruzsa's 1993 theory of linear
equations of genus one, and Elkin's thin convex-shell refinement.

1. **Bounded digit boxes (`rdxDigitBox`, `rdxMaxCorner`, `rdxDigitRev`, `rdxCoordSplitEquiv`,
   `rdxNormSq`)**: the finite box `{0, ..., m - 1} ^ d` realized as a `Finset (Fin d → ℕ)` of
   exact cardinality `m ^ d`, its upper corner `(m - 1, ..., m - 1)`, coordinate reversal,
   head-tail product decomposition `(Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ)`, and squared Euclidean
   norm.
2. **Homogeneous, `1`-shifted, and signed base-`B` evaluations (`rdxEvalNat`, `rdxEvalHom`,
   `rdxEval`, `rdxSignedEval`)**: Horner head-tail recursions, `ℤ`-linearity of `rdxSignedEval`,
   geometric-series identities (`mul_sum_pow_fin_eq_pow_sub_one`), the interval enclosure
   `rdxEval B v ∈ Finset.Icc 1 (B ^ d)` for `1 ≤ m ≤ B`, and Ruzsa's tighter headroom bound
   `rdxEval B v ≤ m * B ^ (d - 1)` for `d ≥ 1`.
3. **Carry-free signed uniqueness and injectivity (`eq_zero_of_rdxSignedEval_eq_zero`,
   `injOn_rdxEval`, `card_image_rdxEval`)**: inductive uniqueness of signed base-`B` expansions
   with digits of magnitude strictly below `B`, injectivity of `rdxEval B` on `rdxDigitBox d m`
   when `m ≤ B`, and exact image cardinality `m ^ d`.
4. **Carry-free lifting of translation-invariant linear relations (`rdxPosWeightSum`,
   `rdxNegWeightSum`, `coord_linear_eq_of_rdxEval_sum_eq_zero`)**: decomposition of coefficient
   vectors `a : Fin k → ℤ` into positive and negative weight sums, asymmetric sign-split box
   estimates avoiding a factor-of-two triangle-inequality loss, coordinatewise lifting of
   `∑ i, a i * rdxEval B (v i) = 0` under `rdxPosWeightSum a * (m - 1) < B`, multiplier-base
   corollaries for `B = K * m`, Ruzsa's three-variable star equation, and Euclidean sphere
   rigidity (`eq_of_rdxEval_star_eq_on_sphere`).
5. **Concrete witnesses and sharpness counterexamples**: explicit evaluations at
   `(d, m, B) = (2, 3, 5)` and `(3, 3, 7)`, a carry wrap-around counterexample on the Euclidean
   sphere `x₀² + x₁² + x₂² = 5` in `rdxDigitBox 3 3` at `B = 2` satisfying
   `1 * 5 + 4 * 10 = 5 * 9` without coordinatewise equality, and exact characterizations of
   injectivity failure when `B < m`.

## Main declarations

* `Additive.ConvexShell.RadixDigitBox.rdxDigitBox`,
  `Additive.ConvexShell.RadixDigitBox.mem_rdxDigitBox`,
  `Additive.ConvexShell.RadixDigitBox.card_rdxDigitBox`,
  `Additive.ConvexShell.RadixDigitBox.rdxMaxCorner`,
  `Additive.ConvexShell.RadixDigitBox.rdxDigitRev`,
  `Additive.ConvexShell.RadixDigitBox.rdxCoordSplitEquiv`,
  `Additive.ConvexShell.RadixDigitBox.rdxNormSq`.
* `Additive.ConvexShell.RadixDigitBox.rdxEvalNat`,
  `Additive.ConvexShell.RadixDigitBox.rdxEvalHom`,
  `Additive.ConvexShell.RadixDigitBox.rdxEval`,
  `Additive.ConvexShell.RadixDigitBox.rdxSignedEval`,
  `Additive.ConvexShell.RadixDigitBox.mul_sum_pow_fin_eq_pow_sub_one`,
  `Additive.ConvexShell.RadixDigitBox.rdxEval_mem_Icc`,
  `Additive.ConvexShell.RadixDigitBox.rdxEval_le_mul_pow_pred`,
  `Additive.ConvexShell.RadixDigitBox.rdxEval_strict_headroom_of_lt`.
* `Additive.ConvexShell.RadixDigitBox.eq_zero_of_rdxSignedEval_eq_zero`,
  `Additive.ConvexShell.RadixDigitBox.injOn_rdxEvalHom`,
  `Additive.ConvexShell.RadixDigitBox.injOn_rdxEval`,
  `Additive.ConvexShell.RadixDigitBox.card_image_rdxEval`,
  `Additive.ConvexShell.RadixDigitBox.injOn_rdxEval_iff`.
* `Additive.ConvexShell.RadixDigitBox.rdxPosWeightSum`,
  `Additive.ConvexShell.RadixDigitBox.rdxNegWeightSum`,
  `Additive.ConvexShell.RadixDigitBox.sum_eq_rdxPosWeightSum_sub_rdxNegWeightSum`,
  `Additive.ConvexShell.RadixDigitBox.sum_abs_eq_rdxPosWeightSum_add_rdxNegWeightSum`,
  `Additive.ConvexShell.RadixDigitBox.coord_linear_eq_of_rdxEval_sum_eq_zero`,
  `Additive.ConvexShell.RadixDigitBox.coord_linear_eq_of_rdxEval_sum_eq_zero_mul_base`,
  `Additive.ConvexShell.RadixDigitBox.coord_star_eq_of_rdxEval_star_eq`,
  `Additive.ConvexShell.RadixDigitBox.eq_of_rdxEval_star_eq_on_sphere`.
* `Additive.ConvexShell.RadixDigitBox.exists_sphere_carry_wrap_rdxEval_two`,
  `Additive.ConvexShell.RadixDigitBox.exists_collision_rdxEval_two_box_two_three`,
  `Additive.ConvexShell.RadixDigitBox.rdxSignedEval_boundary_collision`.
-/

@[expose] public section

open scoped Finset

namespace Additive.ConvexShell.RadixDigitBox

/-! ### 1. Bounded Digit Boxes, Reversal, and Coordinate Splitting -/

/-- The discrete `d`-dimensional digit box `{0, ..., m - 1} ^ d` in `Fin d → ℕ`. -/
def rdxDigitBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range m

/-- Membership in `rdxDigitBox d m` means every coordinate lies strictly below `m`. -/
@[scoped simp]
theorem mem_rdxDigitBox {d m : ℕ} {v : Fin d → ℕ} :
    v ∈ rdxDigitBox d m ↔ ∀ j : Fin d, v j < m := by
  simp [rdxDigitBox]

/-- The digit box `rdxDigitBox d m` has exact cardinality `m ^ d`. -/
@[scoped simp]
theorem card_rdxDigitBox (d m : ℕ) : #(rdxDigitBox d m) = m ^ d := by
  simp [rdxDigitBox]

/-- When `d ≥ 1` and `m = 0`, the digit box `rdxDigitBox d 0` is empty. -/
@[scoped simp]
theorem rdxDigitBox_zero_right {d : ℕ} (hd : 0 < d) :
    rdxDigitBox d 0 = ∅ := by
  ext v
  simp only [mem_rdxDigitBox, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨⟨0, hd⟩, Nat.not_lt_zero _⟩

/-- The zero vector belongs to `rdxDigitBox d m` whenever `0 < m`. -/
theorem zero_mem_rdxDigitBox {d m : ℕ} (hm : 0 < m) :
    (0 : Fin d → ℕ) ∈ rdxDigitBox d m := by
  rw [mem_rdxDigitBox]
  exact fun _ ↦ hm

/-- `rdxDigitBox d m` is nonempty whenever `0 < m`. -/
theorem rdxDigitBox_nonempty {d m : ℕ} (hm : 0 < m) :
    (rdxDigitBox d m).Nonempty :=
  ⟨0, zero_mem_rdxDigitBox hm⟩

/-- `rdxDigitBox d m` is monotone in the digit bound `m`. -/
theorem rdxDigitBox_mono {d m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    rdxDigitBox d m₁ ⊆ rdxDigitBox d m₂ := by
  intro v hv
  rw [mem_rdxDigitBox] at hv ⊢
  exact fun j ↦ lt_of_lt_of_le (hv j) h

/-- The upper-corner vector `(m - 1, ..., m - 1)` of `rdxDigitBox d m`. -/
def rdxMaxCorner (d m : ℕ) : Fin d → ℕ :=
  fun _ ↦ m - 1

/-- Coordinate evaluation of `rdxMaxCorner d m`. -/
@[scoped simp]
theorem rdxMaxCorner_apply (d m : ℕ) (j : Fin d) :
    rdxMaxCorner d m j = m - 1 := rfl

/-- When `1 ≤ m`, the upper corner `rdxMaxCorner d m` lies in `rdxDigitBox d m`. -/
theorem rdxMaxCorner_mem_rdxDigitBox {d m : ℕ} (hm : 1 ≤ m) :
    rdxMaxCorner d m ∈ rdxDigitBox d m := by
  rw [mem_rdxDigitBox]
  intro j
  rw [rdxMaxCorner_apply]
  omega

/-- Every vector in `rdxDigitBox d m` is coordinatewise bounded above by `rdxMaxCorner d m`. -/
theorem le_rdxMaxCorner_of_mem {d m : ℕ} {v : Fin d → ℕ}
    (hv : v ∈ rdxDigitBox d m) (j : Fin d) :
    v j ≤ rdxMaxCorner d m j := by
  have hj : v j < m := (mem_rdxDigitBox.mp hv) j
  rw [rdxMaxCorner_apply]
  omega

/-- Digit-reversal map sending `v : Fin d → ℕ` to `j ↦ v j.rev`. -/
def rdxDigitRev {d : ℕ} (v : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ v j.rev

/-- Coordinate evaluation of `rdxDigitRev`. -/
@[scoped simp]
theorem rdxDigitRev_apply {d : ℕ} (v : Fin d → ℕ) (j : Fin d) :
    rdxDigitRev v j = v j.rev := rfl

/-- Digit reversal is an involution on `Fin d → ℕ`. -/
@[scoped simp]
theorem rdxDigitRev_rdxDigitRev {d : ℕ} (v : Fin d → ℕ) :
    rdxDigitRev (rdxDigitRev v) = v := by
  ext j
  simp [rdxDigitRev_apply]

/-- Digit reversal preserves membership in `rdxDigitBox d m`. -/
@[scoped simp]
theorem rdxDigitRev_mem_rdxDigitBox {d m : ℕ} {v : Fin d → ℕ} :
    rdxDigitRev v ∈ rdxDigitBox d m ↔ v ∈ rdxDigitBox d m := by
  simp only [mem_rdxDigitBox, rdxDigitRev_apply]
  exact ⟨fun hv j ↦ by simpa using hv j.rev, fun hv j ↦ hv j.rev⟩

/-- Digit reversal maps `rdxDigitBox d m` onto itself. -/
theorem image_rdxDigitRev_rdxDigitBox (d m : ℕ) :
    (rdxDigitBox d m).image rdxDigitRev = rdxDigitBox d m := by
  ext v
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ rdxDigitRev_mem_rdxDigitBox.mpr hu,
    fun hv ↦ ⟨rdxDigitRev v, rdxDigitRev_mem_rdxDigitBox.mpr hv, rdxDigitRev_rdxDigitRev v⟩⟩

/-- Canonical head-tail equivalence `(Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ)` splitting digit `0`. -/
def rdxCoordSplitEquiv (d : ℕ) : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
  { toFun := fun v ↦ (v 0, Fin.tail v)
    invFun := fun p ↦ Fin.cons p.1 p.2
    left_inv := fun v ↦ Fin.cons_self_tail v
    right_inv := fun p ↦ Prod.ext (by simp) (by simp) }

/-- Forward evaluation of `rdxCoordSplitEquiv`. -/
@[scoped simp]
theorem rdxCoordSplitEquiv_apply {d : ℕ} (v : Fin (d + 1) → ℕ) :
    rdxCoordSplitEquiv d v = (v 0, Fin.tail v) := rfl

/-- Inverse evaluation of `rdxCoordSplitEquiv`. -/
@[scoped simp]
theorem rdxCoordSplitEquiv_symm_apply {d : ℕ} (p : ℕ × (Fin d → ℕ)) :
    (rdxCoordSplitEquiv d).symm p = Fin.cons p.1 p.2 := rfl

/-- Head-tail characterization of membership in `rdxDigitBox (d + 1) m`. -/
theorem mem_rdxDigitBox_succ_iff {d m : ℕ} {v : Fin (d + 1) → ℕ} :
    v ∈ rdxDigitBox (d + 1) m ↔ v 0 < m ∧ Fin.tail v ∈ rdxDigitBox d m := by
  simp only [mem_rdxDigitBox, Fin.forall_fin_succ, Fin.tail_def]

/-- `Fin.cons a w` belongs to `rdxDigitBox (d + 1) m` iff `a < m` and `w ∈ rdxDigitBox d m`. -/
@[scoped simp]
theorem cons_mem_rdxDigitBox_iff {d m a : ℕ} {w : Fin d → ℕ} :
    Fin.cons a w ∈ rdxDigitBox (d + 1) m ↔ a < m ∧ w ∈ rdxDigitBox d m := by
  rw [mem_rdxDigitBox_succ_iff, Fin.cons_zero, Fin.tail_cons]

/-- `rdxCoordSplitEquiv d` identifies `rdxDigitBox (d + 1) m` with
`Finset.range m ×ˢ rdxDigitBox d m`. -/
theorem map_rdxCoordSplitEquiv_rdxDigitBox (d m : ℕ) :
    (rdxDigitBox (d + 1) m).map (rdxCoordSplitEquiv d).toEmbedding =
      Finset.range m ×ˢ rdxDigitBox d m := by
  ext ⟨a, w⟩
  simp only [Finset.mem_map_equiv, rdxCoordSplitEquiv_symm_apply, cons_mem_rdxDigitBox_iff,
    Finset.mem_product, Finset.mem_range]

/-- Squared Euclidean norm `∑ j : Fin d, (v j) ^ 2` of a digit vector `v : Fin d → ℕ`. -/
def rdxNormSq {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, (v j) ^ 2

/-- Definitional unfolding of `rdxNormSq`. -/
theorem rdxNormSq_def {d : ℕ} (v : Fin d → ℕ) :
    rdxNormSq v = ∑ j : Fin d, (v j) ^ 2 := rfl

/-- Squared Euclidean norm of the zero vector. -/
@[scoped simp]
theorem rdxNormSq_zero (d : ℕ) :
    rdxNormSq (0 : Fin d → ℕ) = 0 := by
  simp [rdxNormSq]

/-- Digit reversal preserves `rdxNormSq`. -/
@[scoped simp]
theorem rdxNormSq_rdxDigitRev {d : ℕ} (v : Fin d → ℕ) :
    rdxNormSq (rdxDigitRev v) = rdxNormSq v :=
  Equiv.sum_comp Fin.revPerm (fun j ↦ (v j) ^ 2)

/-- Every vector in `rdxDigitBox d m` has squared Euclidean norm at most `d * (m - 1) ^ 2`. -/
theorem rdxNormSq_le_of_mem_rdxDigitBox {d m : ℕ} {v : Fin d → ℕ}
    (hv : v ∈ rdxDigitBox d m) :
    rdxNormSq v ≤ d * (m - 1) ^ 2 := by
  calc
    rdxNormSq v ≤ ∑ j : Fin d, (rdxMaxCorner d m j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (le_rdxMaxCorner_of_mem hv j) 2
    _ = d * (m - 1) ^ 2 := by simp [rdxMaxCorner_apply]

/-! ### 2. Homogeneous, Shifted, and Signed Base-`B` Evaluations -/

/-- Homogeneous `ℕ`-valued base-`B` evaluation `∑ j : Fin d, v j * B ^ j.val`. -/
def rdxEvalNat {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, v j * B ^ j.val

/-- Homogeneous `ℤ`-valued base-`B` evaluation `∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val`. -/
def rdxEvalHom {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : ℤ :=
  ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val

/-- Behrend-Ruzsa `1`-shifted base-`B` evaluation `1 + rdxEvalHom B v` into `{1, ..., B ^ d}`. -/
def rdxEval {d : ℕ} (B : ℕ) (v : Fin d → ℕ) : ℤ :=
  1 + rdxEvalHom B v

/-- Signed `ℤ`-valued base-`B` evaluation `∑ j : Fin d, c j * (B : ℤ) ^ j.val`. -/
def rdxSignedEval {d : ℕ} (B : ℕ) (c : Fin d → ℤ) : ℤ :=
  ∑ j : Fin d, c j * (B : ℤ) ^ j.val

/-- Definitional unfolding of `rdxEvalNat`. -/
theorem rdxEvalNat_def {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    rdxEvalNat B v = ∑ j : Fin d, v j * B ^ j.val := rfl

/-- Definitional unfolding of `rdxEvalHom`. -/
theorem rdxEvalHom_def {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    rdxEvalHom B v = ∑ j : Fin d, (v j : ℤ) * (B : ℤ) ^ j.val := rfl

/-- Definitional unfolding of `rdxEval`. -/
theorem rdxEval_def {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    rdxEval B v = 1 + rdxEvalHom B v := rfl

/-- Definitional unfolding of `rdxSignedEval`. -/
theorem rdxSignedEval_def {d : ℕ} (B : ℕ) (c : Fin d → ℤ) :
    rdxSignedEval B c = ∑ j : Fin d, c j * (B : ℤ) ^ j.val := rfl

/-- Coercing `rdxEvalNat B v` to `ℤ` yields `rdxEvalHom B v`. -/
@[scoped simp]
theorem rdxEvalHom_coe_nat {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    (rdxEvalNat B v : ℤ) = rdxEvalHom B v := by
  simp [rdxEvalNat, rdxEvalHom]

/-- `rdxEvalHom B v` agrees with `rdxSignedEval B` on cast digit vectors. -/
theorem rdxEvalHom_eq_signed {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    rdxEvalHom B v = rdxSignedEval B (fun j ↦ (v j : ℤ)) := rfl

/-- `rdxEvalNat` vanishes at the zero digit vector. -/
@[scoped simp]
theorem rdxEvalNat_zero_vec {d : ℕ} (B : ℕ) :
    rdxEvalNat B (0 : Fin d → ℕ) = 0 := by
  simp [rdxEvalNat]

/-- `rdxEvalHom` vanishes at the zero digit vector. -/
@[scoped simp]
theorem rdxEvalHom_zero_vec {d : ℕ} (B : ℕ) :
    rdxEvalHom B (0 : Fin d → ℕ) = 0 := by
  simp [rdxEvalHom]

/-- `rdxEval` maps the zero digit vector to `1`. -/
@[scoped simp]
theorem rdxEval_zero_vec {d : ℕ} (B : ℕ) :
    rdxEval B (0 : Fin d → ℕ) = 1 := by
  simp [rdxEval]

/-- `rdxSignedEval` vanishes at the zero coefficient vector. -/
@[scoped simp]
theorem rdxSignedEval_zero_vec {d : ℕ} (B : ℕ) :
    rdxSignedEval B (0 : Fin d → ℤ) = 0 := by
  simp [rdxSignedEval]

/-- Horner head-tail recursion for `rdxSignedEval B` on `Fin (d + 1) → ℤ`. -/
theorem rdxSignedEval_succ {d : ℕ} (B : ℕ) (c : Fin (d + 1) → ℤ) :
    rdxSignedEval B c = c 0 + (B : ℤ) * rdxSignedEval B (Fin.tail c) := by
  rw [rdxSignedEval_def, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    rdxSignedEval_def, Finset.mul_sum]
  refine congrArg (c 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.val_succ, pow_succ', Fin.tail_def]
  ring

/-- Horner head-tail recursion for `rdxEvalNat B` on `Fin (d + 1) → ℕ`. -/
theorem rdxEvalNat_succ {d : ℕ} (B : ℕ) (v : Fin (d + 1) → ℕ) :
    rdxEvalNat B v = v 0 + B * rdxEvalNat B (Fin.tail v) := by
  rw [rdxEvalNat_def, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    rdxEvalNat_def, Finset.mul_sum]
  refine congrArg (v 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.val_succ, pow_succ', Fin.tail_def]
  ring

/-- Horner head-tail recursion for `rdxEvalHom B` on `Fin (d + 1) → ℕ`. -/
theorem rdxEvalHom_succ {d : ℕ} (B : ℕ) (v : Fin (d + 1) → ℕ) :
    rdxEvalHom B v = (v 0 : ℤ) + (B : ℤ) * rdxEvalHom B (Fin.tail v) :=
  rdxSignedEval_succ B (fun j ↦ (v j : ℤ))

/-- Additivity of `rdxSignedEval B`. -/
theorem rdxSignedEval_add {d : ℕ} (B : ℕ) (c₁ c₂ : Fin d → ℤ) :
    rdxSignedEval B (c₁ + c₂) = rdxSignedEval B c₁ + rdxSignedEval B c₂ := by
  simp only [rdxSignedEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Negation equivariance of `rdxSignedEval B`. -/
theorem rdxSignedEval_neg {d : ℕ} (B : ℕ) (c : Fin d → ℤ) :
    rdxSignedEval B (-c) = -rdxSignedEval B c := by
  simp only [rdxSignedEval_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction linearity of `rdxSignedEval B`. -/
theorem rdxSignedEval_sub {d : ℕ} (B : ℕ) (c₁ c₂ : Fin d → ℤ) :
    rdxSignedEval B (c₁ - c₂) = rdxSignedEval B c₁ - rdxSignedEval B c₂ := by
  rw [sub_eq_add_neg, rdxSignedEval_add, rdxSignedEval_neg, sub_eq_add_neg]

/-- `ℤ`-scalar multiplication linearity of `rdxSignedEval B`. -/
theorem rdxSignedEval_smul {d : ℕ} (B : ℕ) (a : ℤ) (c : Fin d → ℤ) :
    rdxSignedEval B (a • c) = a * rdxSignedEval B c := by
  rw [rdxSignedEval_def, rdxSignedEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Finite-sum linearity of `rdxSignedEval B` across an arbitrary index finset. -/
theorem rdxSignedEval_sum {d : ℕ} {ι : Type*} (B : ℕ) (s : Finset ι)
    (f : ι → Fin d → ℤ) :
    rdxSignedEval B (fun j ↦ ∑ i ∈ s, f i j) = ∑ i ∈ s, rdxSignedEval B (f i) := by
  simp only [rdxSignedEval_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- Additivity of `rdxEvalHom B` under coordinatewise addition on `Fin d → ℕ`. -/
theorem rdxEvalHom_add {d : ℕ} (B : ℕ) (u v : Fin d → ℕ) :
    rdxEvalHom B (u + v) = rdxEvalHom B u + rdxEvalHom B v := by
  simp only [rdxEvalHom_def, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- Differences of `rdxEval B` cancel the `+ 1` shift and equal `rdxSignedEval B` of the
coordinate difference. -/
theorem rdxEval_sub_rdxEval {d : ℕ} (B : ℕ) (u v : Fin d → ℕ) :
    rdxEval B u - rdxEval B v = rdxSignedEval B (fun j ↦ (u j : ℤ) - (v j : ℤ)) := by
  rw [rdxEval_def, rdxEval_def, add_sub_add_left_eq_sub, rdxEvalHom_eq_signed,
    rdxEvalHom_eq_signed, ← rdxSignedEval_sub]
  rfl

/-- Finite geometric series identity `((B : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val = B ^ d - 1`. -/
theorem mul_sum_pow_fin_eq_pow_sub_one (d B : ℕ) :
    ((B : ℤ) - 1) * (∑ j : Fin d, (B : ℤ) ^ j.val) = (B : ℤ) ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, mul_add]
    have hprev : (∑ j : Fin d, (B : ℤ) ^ (j.castSucc).val) = ∑ j : Fin d, (B : ℤ) ^ j.val := rfl
    rw [hprev, ih, pow_succ]
    ring

/-- When `m = B` and `1 ≤ B`, the upper corner evaluates under `rdxEvalHom B` to `B ^ d - 1`. -/
theorem rdxEvalHom_rdxMaxCorner_self {d B : ℕ} (hB : 1 ≤ B) :
    rdxEvalHom B (rdxMaxCorner d B) = (B : ℤ) ^ d - 1 := by
  have hB_cast : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := Int.ofNat_sub hB
  calc
    rdxEvalHom B (rdxMaxCorner d B)
      = ((B : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val := by
        rw [rdxEvalHom_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rdxMaxCorner_apply, hB_cast]
    _ = (B : ℤ) ^ d - 1 := mul_sum_pow_fin_eq_pow_sub_one d B

/-- When `m = B` and `1 ≤ B`, the upper corner evaluates under `rdxEval B` to `B ^ d`. -/
theorem rdxEval_rdxMaxCorner_self {d B : ℕ} (hB : 1 ≤ B) :
    rdxEval B (rdxMaxCorner d B) = (B : ℤ) ^ d := by
  rw [rdxEval_def, rdxEvalHom_rdxMaxCorner_self hB]
  ring

/-- `rdxEvalHom B v` is always nonnegative. -/
theorem rdxEvalHom_nonneg {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    0 ≤ rdxEvalHom B v := by
  rw [rdxEvalHom_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `rdxEval B v` is always at least `1`. -/
theorem one_le_rdxEval {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    (1 : ℤ) ≤ rdxEval B v := by
  rw [rdxEval_def]
  linarith [rdxEvalHom_nonneg B v]

/-- Triangle-inequality bound on `|rdxSignedEval B c|` when `|c j| ≤ M` for all `j`. -/
theorem abs_rdxSignedEval_le_mul_sum_pow {d : ℕ} (B : ℕ) {c : Fin d → ℤ} {M : ℤ}
    (hc : ∀ j : Fin d, |c j| ≤ M) :
    |rdxSignedEval B c| ≤ M * ∑ j : Fin d, (B : ℤ) ^ j.val := by
  rw [rdxSignedEval_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hpow : (0 : ℤ) ≤ (B : ℤ) ^ j.val := by positivity
  rw [abs_mul, abs_of_nonneg hpow]
  exact mul_le_mul_of_nonneg_right (hc j) hpow

/-- If `|c j| < B` for every `j`, then `|rdxSignedEval B c| ≤ B ^ d - 1`. -/
theorem abs_rdxSignedEval_le_pow_sub_one {d B : ℕ} {c : Fin d → ℤ}
    (hc : ∀ j : Fin d, |c j| < (B : ℤ)) :
    |rdxSignedEval B c| ≤ (B : ℤ) ^ d - 1 := by
  have hc' : ∀ j : Fin d, |c j| ≤ (B : ℤ) - 1 := fun j ↦ by
    have hj := hc j
    omega
  calc
    |rdxSignedEval B c| ≤ ((B : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val :=
      abs_rdxSignedEval_le_mul_sum_pow B hc'
    _ = (B : ℤ) ^ d - 1 := mul_sum_pow_fin_eq_pow_sub_one d B

/-- Geometric-sum upper bound on `rdxEvalHom B v` for `v ∈ rdxDigitBox d m`. -/
theorem rdxEvalHom_le_mul_sum_pow {d m : ℕ} (B : ℕ) {v : Fin d → ℕ}
    (hv : v ∈ rdxDigitBox d m) :
    rdxEvalHom B v ≤ ((m : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val := by
  rw [rdxEvalHom_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : v j < m := (mem_rdxDigitBox.mp hv) j
  have hjz : (v j : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hpow : (0 : ℤ) ≤ (B : ℤ) ^ j.val := by positivity
  exact mul_le_mul_of_nonneg_right hjz hpow

/-- If `v ∈ rdxDigitBox d m` with `m ≤ B`, then `rdxEvalHom B v ≤ B ^ d - 1`. -/
theorem rdxEvalHom_le_pow_sub_one {d m B : ℕ} {v : Fin d → ℕ}
    (hmB : m ≤ B) (hv : v ∈ rdxDigitBox d m) :
    rdxEvalHom B v ≤ (B : ℤ) ^ d - 1 := by
  have hsum_nonneg : (0 : ℤ) ≤ ∑ j : Fin d, (B : ℤ) ^ j.val :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmB_z : (m : ℤ) - 1 ≤ (B : ℤ) - 1 := by omega
  calc
    rdxEvalHom B v ≤ ((m : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val :=
      rdxEvalHom_le_mul_sum_pow B hv
    _ ≤ ((B : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val :=
      mul_le_mul_of_nonneg_right hmB_z hsum_nonneg
    _ = (B : ℤ) ^ d - 1 := mul_sum_pow_fin_eq_pow_sub_one d B

/-- If `v ∈ rdxDigitBox d m` with `m ≤ B`, then `rdxEval B v ≤ B ^ d`. -/
theorem rdxEval_le_pow {d m B : ℕ} {v : Fin d → ℕ}
    (hmB : m ≤ B) (hv : v ∈ rdxDigitBox d m) :
    rdxEval B v ≤ (B : ℤ) ^ d := by
  rw [rdxEval_def]
  linarith [rdxEvalHom_le_pow_sub_one hmB hv]

/-- Whenever `m ≤ B`, `rdxEval B` maps `rdxDigitBox d m` into `Finset.Icc 1 (B ^ d)`. -/
theorem rdxEval_mem_Icc {d m B : ℕ} {v : Fin d → ℕ}
    (hmB : m ≤ B) (hv : v ∈ rdxDigitBox d m) :
    rdxEval B v ∈ Finset.Icc (1 : ℤ) ((B : ℤ) ^ d) :=
  Finset.mem_Icc.mpr ⟨one_le_rdxEval B v, rdxEval_le_pow hmB hv⟩

/-- Geometric-sum upper bound on `rdxEval B v` for `v ∈ rdxDigitBox d m`. -/
theorem rdxEval_le_one_add_mul_sum_pow {d m : ℕ} (B : ℕ) {v : Fin d → ℕ}
    (hv : v ∈ rdxDigitBox d m) :
    rdxEval B v ≤ 1 + ((m : ℤ) - 1) * ∑ j : Fin d, (B : ℤ) ^ j.val := by
  rw [rdxEval_def]
  linarith [rdxEvalHom_le_mul_sum_pow B hv]

/-- Algebraic Ruzsa headroom bound: for `1 ≤ d` and `m ≤ B`,
`1 + (m - 1) * ∑_{j < d} B ^ j ≤ m * B ^ (d - 1)`. -/
theorem one_add_mul_sum_pow_le_mul_pow_pred {d m B : ℕ}
    (hd : 1 ≤ d) (hmB : m ≤ B) :
    1 + ((m : ℤ) - 1) * (∑ j : Fin d, (B : ℤ) ^ j.val) ≤ (m : ℤ) * (B : ℤ) ^ (d - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, Fin.sum_univ_castSucc, Fin.val_last]
  have hprev : (∑ j : Fin r, (B : ℤ) ^ (j.castSucc).val) = ∑ j : Fin r, (B : ℤ) ^ j.val := rfl
  rw [hprev, mul_add]
  have hsum_nonneg : (0 : ℤ) ≤ ∑ j : Fin r, (B : ℤ) ^ j.val :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmB_z : (m : ℤ) - 1 ≤ (B : ℤ) - 1 := by omega
  have htail : ((m : ℤ) - 1) * (∑ j : Fin r, (B : ℤ) ^ j.val) ≤ (B : ℤ) ^ r - 1 := by
    calc
      ((m : ℤ) - 1) * (∑ j : Fin r, (B : ℤ) ^ j.val)
        ≤ ((B : ℤ) - 1) * (∑ j : Fin r, (B : ℤ) ^ j.val) :=
          mul_le_mul_of_nonneg_right hmB_z hsum_nonneg
      _ = (B : ℤ) ^ r - 1 := mul_sum_pow_fin_eq_pow_sub_one r B
  linarith

/-- Tighter Ruzsa upper bound: for `1 ≤ d`, `m ≤ B`, and `v ∈ rdxDigitBox d m`,
`rdxEval B v ≤ m * B ^ (d - 1)`. -/
theorem rdxEval_le_mul_pow_pred {d m B : ℕ} {v : Fin d → ℕ}
    (hd : 1 ≤ d) (hmB : m ≤ B) (hv : v ∈ rdxDigitBox d m) :
    rdxEval B v ≤ (m : ℤ) * (B : ℤ) ^ (d - 1) :=
  (rdxEval_le_one_add_mul_sum_pow B hv).trans (one_add_mul_sum_pow_le_mul_pow_pred hd hmB)

/-- Strict base-headroom chain when `1 ≤ d`, `2 ≤ B`, and `m < B`:
`rdxEval B v ≤ 1 + (m - 1) * ∑ j, B ^ j ≤ m * B ^ (d - 1) < B ^ d`. -/
theorem rdxEval_strict_headroom_of_lt {d m B : ℕ} {v : Fin d → ℕ}
    (hd : 1 ≤ d) (hB : 2 ≤ B) (hmB : m < B) (hv : v ∈ rdxDigitBox d m) :
    rdxEval B v ≤ 1 + ((m : ℤ) - 1) * (∑ j : Fin d, (B : ℤ) ^ j.val) ∧
      1 + ((m : ℤ) - 1) * (∑ j : Fin d, (B : ℤ) ^ j.val) ≤ (m : ℤ) * (B : ℤ) ^ (d - 1) ∧
      (m : ℤ) * (B : ℤ) ^ (d - 1) < (B : ℤ) ^ d := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  refine ⟨rdxEval_le_one_add_mul_sum_pow B hv,
    one_add_mul_sum_pow_le_mul_pow_pred hd hmB.le, ?_⟩
  rw [Nat.add_sub_cancel, pow_succ']
  have hB_pos : (0 : ℤ) < (B : ℤ) := by omega
  have hpow_pos : (0 : ℤ) < (B : ℤ) ^ r := by positivity
  have hmB_z : (m : ℤ) < (B : ℤ) := by exact_mod_cast hmB
  exact mul_lt_mul_of_pos_right hmB_z hpow_pos

/-! ### 3. Carry-Free Signed Base-`B` Uniqueness and Injectivity -/

/-- **Carry-Free Signed Digit Uniqueness**: if every signed digit satisfies `|c j| < B` and
`rdxSignedEval B c = 0`, then every digit `c j` vanishes. -/
theorem eq_zero_of_rdxSignedEval_eq_zero {d B : ℕ} {c : Fin d → ℤ}
    (hB : ∀ j : Fin d, |c j| < (B : ℤ)) (hsum : rdxSignedEval B c = 0) :
    ∀ j : Fin d, c j = 0 := by
  induction d with
  | zero => exact fun j ↦ j.elim0
  | succ d ih =>
    have hB_pos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg (c 0)) (hB 0)
    have hsucc : c 0 + (B : ℤ) * rdxSignedEval B (Fin.tail c) = 0 := by
      rw [← rdxSignedEval_succ]
      exact hsum
    obtain ⟨q, hq⟩ : (B : ℤ) ∣ c 0 := ⟨-rdxSignedEval B (Fin.tail c), by linarith⟩
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      have hc0_ge : (B : ℤ) ≤ |c 0| := by
        rw [hq, abs_mul, abs_of_pos hB_pos]
        nlinarith
      exact not_lt_of_ge hc0_ge (hB 0)
    have hc0 : c 0 = 0 := by rw [hq, hq0, mul_zero]
    have htail_sum : rdxSignedEval B (Fin.tail c) = 0 := by
      have hmul : (B : ℤ) * rdxSignedEval B (Fin.tail c) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hB_pos.ne'
    have htail_zero : ∀ j : Fin d, Fin.tail c j = 0 := ih (fun j ↦ hB j.succ) htail_sum
    exact fun j ↦ Fin.cases hc0 htail_zero j

/-- Under `|c j| < B` for all `j`, `rdxSignedEval B c = 0` holds iff `c = 0`. -/
theorem rdxSignedEval_eq_zero_iff {d B : ℕ} {c : Fin d → ℤ}
    (hB : ∀ j : Fin d, |c j| < (B : ℤ)) :
    rdxSignedEval B c = 0 ↔ c = 0 :=
  ⟨fun h ↦ funext (eq_zero_of_rdxSignedEval_eq_zero hB h), fun h ↦ h ▸ rdxSignedEval_zero_vec B⟩

/-- Two signed digit vectors with `|c₁ j - c₂ j| < B` and equal `rdxSignedEval B` coincide. -/
theorem eq_of_rdxSignedEval_eq {d B : ℕ} {c₁ c₂ : Fin d → ℤ}
    (hB : ∀ j : Fin d, |c₁ j - c₂ j| < (B : ℤ))
    (heq : rdxSignedEval B c₁ = rdxSignedEval B c₂) :
    c₁ = c₂ := by
  have hsub : rdxSignedEval B (c₁ - c₂) = 0 := by rw [rdxSignedEval_sub, heq, sub_self]
  have hzero := eq_zero_of_rdxSignedEval_eq_zero hB hsub
  ext j
  linarith [hzero j]

/-- Any two vectors in `rdxDigitBox d m` have coordinate differences strictly smaller than `B`
in absolute value whenever `m ≤ B`. -/
theorem abs_sub_lt_of_mem_rdxDigitBox {d m B : ℕ} {u v : Fin d → ℕ}
    (hmB : m ≤ B) (hu : u ∈ rdxDigitBox d m) (hv : v ∈ rdxDigitBox d m) (j : Fin d) :
    |(u j : ℤ) - (v j : ℤ)| < (B : ℤ) := by
  have huj : u j < m := (mem_rdxDigitBox.mp hu) j
  have hvj : v j < m := (mem_rdxDigitBox.mp hv) j
  rw [abs_lt]
  exact ⟨by omega, by omega⟩

/-- `rdxEvalHom B` is injective on `↑(rdxDigitBox d m)` whenever `m ≤ B`. -/
theorem injOn_rdxEvalHom {d m B : ℕ} (hmB : m ≤ B) :
    Set.InjOn (rdxEvalHom B) (rdxDigitBox d m : Set (Fin d → ℕ)) := by
  intro u hu v hv heq
  have hu' : u ∈ rdxDigitBox d m := Finset.mem_coe.mp hu
  have hv' : v ∈ rdxDigitBox d m := Finset.mem_coe.mp hv
  have hcast := eq_of_rdxSignedEval_eq (fun j ↦ abs_sub_lt_of_mem_rdxDigitBox hmB hu' hv' j) heq
  exact funext fun j ↦ Int.ofNat.inj (congrFun hcast j)

/-- `rdxEvalNat B` is injective on `↑(rdxDigitBox d m)` whenever `m ≤ B`. -/
theorem injOn_rdxEvalNat {d m B : ℕ} (hmB : m ≤ B) :
    Set.InjOn (rdxEvalNat B) (rdxDigitBox d m : Set (Fin d → ℕ)) := by
  intro u hu v hv heq
  apply injOn_rdxEvalHom hmB hu hv
  rw [← rdxEvalHom_coe_nat, ← rdxEvalHom_coe_nat, heq]

/-- `rdxEval B` is injective on `↑(rdxDigitBox d m)` whenever `m ≤ B`. -/
theorem injOn_rdxEval {d m B : ℕ} (hmB : m ≤ B) :
    Set.InjOn (rdxEval B) (rdxDigitBox d m : Set (Fin d → ℕ)) := by
  intro u hu v hv heq
  apply injOn_rdxEvalHom hmB hu hv
  rw [rdxEval_def, rdxEval_def] at heq
  linarith

/-- On `rdxDigitBox d m` (`m ≤ B`), `rdxEval B u = rdxEval B v` holds iff `u = v`. -/
theorem rdxEval_eq_iff_of_mem {d m B : ℕ} {u v : Fin d → ℕ}
    (hmB : m ≤ B) (hu : u ∈ rdxDigitBox d m) (hv : v ∈ rdxDigitBox d m) :
    rdxEval B u = rdxEval B v ↔ u = v :=
  ⟨fun h ↦ injOn_rdxEval hmB hu hv h, fun h ↦ congrArg (rdxEval B) h⟩

/-- For `m ≤ B`, the image of `rdxDigitBox d m` under `rdxEvalHom B` has exact size `m ^ d`. -/
theorem card_image_rdxEvalHom {d m B : ℕ} (hmB : m ≤ B) :
    #((rdxDigitBox d m).image (rdxEvalHom B)) = m ^ d := by
  rw [Finset.card_image_of_injOn (injOn_rdxEvalHom hmB), card_rdxDigitBox]

/-- For `m ≤ B`, the image of `rdxDigitBox d m` under `rdxEval B` has exact size `m ^ d`. -/
theorem card_image_rdxEval {d m B : ℕ} (hmB : m ≤ B) :
    #((rdxDigitBox d m).image (rdxEval B)) = m ^ d := by
  rw [Finset.card_image_of_injOn (injOn_rdxEval hmB), card_rdxDigitBox]

/-- Slice embedding lemma: for any subset `S ⊆ rdxDigitBox d m` with `m ≤ B`,
`S.image (rdxEval B)` lies inside `Finset.Icc 1 (B ^ d)` and preserves cardinality `#S`. -/
theorem image_rdxEval_subset_Icc_and_card {d m B : ℕ} {S : Finset (Fin d → ℕ)}
    (hmB : m ≤ B) (hS : S ⊆ rdxDigitBox d m) :
    S.image (rdxEval B) ⊆ Finset.Icc (1 : ℤ) ((B : ℤ) ^ d) ∧
      #(S.image (rdxEval B)) = #S := by
  refine ⟨fun x hx ↦ ?_, Finset.card_image_of_injOn ((injOn_rdxEval hmB).mono hS)⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact rdxEval_mem_Icc hmB (hS hv)

/-! ### 4. Carry-Free Lifting of Translation-Invariant Weighted Linear Relations -/

/-- Sum of strictly positive entries of a weight vector `a : Fin k → ℤ`. -/
def rdxPosWeightSum {k : ℕ} (a : Fin k → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < a i), a i

/-- Sum of magnitudes `-a i` over strictly negative entries of `a : Fin k → ℤ`. -/
def rdxNegWeightSum {k : ℕ} (a : Fin k → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ a i < 0), (-a i)

/-- Conditional-sum rewrite for `rdxPosWeightSum`. -/
theorem rdxPosWeightSum_eq_sum_ite {k : ℕ} (a : Fin k → ℤ) :
    rdxPosWeightSum a = ∑ i : Fin k, (if 0 < a i then a i else 0) :=
  Finset.sum_filter _ _

/-- Conditional-sum rewrite for `rdxNegWeightSum`. -/
theorem rdxNegWeightSum_eq_sum_ite {k : ℕ} (a : Fin k → ℤ) :
    rdxNegWeightSum a = ∑ i : Fin k, (if a i < 0 then -a i else 0) :=
  Finset.sum_filter _ _

/-- `rdxPosWeightSum` vanishes on the zero weight vector. -/
@[scoped simp]
theorem rdxPosWeightSum_zero (k : ℕ) :
    rdxPosWeightSum (0 : Fin k → ℤ) = 0 := by
  simp [rdxPosWeightSum]

/-- `rdxNegWeightSum` vanishes on the zero weight vector. -/
@[scoped simp]
theorem rdxNegWeightSum_zero (k : ℕ) :
    rdxNegWeightSum (0 : Fin k → ℤ) = 0 := by
  simp [rdxNegWeightSum]

/-- `rdxPosWeightSum a` is always nonnegative. -/
theorem rdxPosWeightSum_nonneg {k : ℕ} (a : Fin k → ℤ) :
    0 ≤ rdxPosWeightSum a := by
  rw [rdxPosWeightSum_eq_sum_ite]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with h
  · exact h.le
  · rfl

/-- `rdxNegWeightSum a` is always nonnegative. -/
theorem rdxNegWeightSum_nonneg {k : ℕ} (a : Fin k → ℤ) :
    0 ≤ rdxNegWeightSum a := by
  rw [rdxNegWeightSum_eq_sum_ite]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs with h
  · omega
  · rfl

/-- Negating the weight vector swaps `rdxPosWeightSum` and `rdxNegWeightSum`. -/
@[scoped simp]
theorem rdxPosWeightSum_neg {k : ℕ} (a : Fin k → ℤ) :
    rdxPosWeightSum (-a) = rdxNegWeightSum a := by
  rw [rdxPosWeightSum_eq_sum_ite, rdxNegWeightSum_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply]
  split_ifs with h₁ h₂
  · rfl
  · omega
  · omega
  · rfl

/-- Negating the weight vector swaps `rdxNegWeightSum` and `rdxPosWeightSum`. -/
@[scoped simp]
theorem rdxNegWeightSum_neg {k : ℕ} (a : Fin k → ℤ) :
    rdxNegWeightSum (-a) = rdxPosWeightSum a := by
  have h := rdxPosWeightSum_neg (-a)
  rw [neg_neg] at h
  exact h.symm

/-- Decomposition of the signed sum `∑ i, a i` into positive minus negative weight sums. -/
theorem sum_eq_rdxPosWeightSum_sub_rdxNegWeightSum {k : ℕ} (a : Fin k → ℤ) :
    (∑ i : Fin k, a i) = rdxPosWeightSum a - rdxNegWeightSum a := by
  rw [rdxPosWeightSum_eq_sum_ite, rdxNegWeightSum_eq_sum_ite, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by omega

/-- Decomposition of the `ℓ¹` norm `∑ i, |a i|` into positive plus negative weight sums. -/
theorem sum_abs_eq_rdxPosWeightSum_add_rdxNegWeightSum {k : ℕ} (a : Fin k → ℤ) :
    (∑ i : Fin k, |a i|) = rdxPosWeightSum a + rdxNegWeightSum a := by
  rw [rdxPosWeightSum_eq_sum_ite, rdxNegWeightSum_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_eq_max_neg]
  omega

/-- For a translation-invariant relation (`∑ i, a i = 0`), positive and negative weight sums are
equal. -/
theorem rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero {k : ℕ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) :
    rdxNegWeightSum a = rdxPosWeightSum a := by
  linarith [sum_eq_rdxPosWeightSum_sub_rdxNegWeightSum a]

/-- If `∑ i, a i = 0` and `rdxPosWeightSum a = 0`, then every coefficient `a i` is zero. -/
theorem eq_zero_of_sum_eq_zero_of_rdxPosWeightSum_eq_zero {k : ℕ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) (hp : rdxPosWeightSum a = 0) :
    ∀ i : Fin k, a i = 0 := by
  have habs : ∑ i : Fin k, |a i| = 0 := by
    rw [sum_abs_eq_rdxPosWeightSum_add_rdxNegWeightSum,
      rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero ha, hp, add_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (a i)).mp habs
  exact fun i ↦ abs_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Asymmetric upper bound on `∑ i, a i * x i` when `0 ≤ x i ≤ M` for every `i`. -/
theorem sum_mul_le_rdxPosWeightSum_mul {k : ℕ} (a : Fin k → ℤ) {x : Fin k → ℤ} {M : ℤ}
    (hx_nonneg : ∀ i : Fin k, 0 ≤ x i) (hx_le : ∀ i : Fin k, x i ≤ M) :
    ∑ i : Fin k, a i * x i ≤ rdxPosWeightSum a * M := by
  rw [rdxPosWeightSum_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hpos
  · exact mul_le_mul_of_nonneg_left (hx_le i) hpos.le
  · rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (hx_nonneg i)

/-- Asymmetric lower bound `-rdxNegWeightSum a * M ≤ ∑ i, a i * x i` when `0 ≤ x i ≤ M`. -/
theorem neg_rdxNegWeightSum_mul_le_sum_mul {k : ℕ} (a : Fin k → ℤ) {x : Fin k → ℤ} {M : ℤ}
    (hx_nonneg : ∀ i : Fin k, 0 ≤ x i) (hx_le : ∀ i : Fin k, x i ≤ M) :
    -rdxNegWeightSum a * M ≤ ∑ i : Fin k, a i * x i := by
  have hneg := sum_mul_le_rdxPosWeightSum_mul (-a) hx_nonneg hx_le
  rw [rdxPosWeightSum_neg] at hneg
  have hsum : (∑ i : Fin k, (-a) i * x i) = -∑ i : Fin k, a i * x i := by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Symmetric absolute-value bound on `∑ i, a i * x i` when `0 ≤ x i ≤ M` (`0 ≤ M`). -/
theorem abs_sum_mul_le_max_weightSum_mul {k : ℕ} (a : Fin k → ℤ) {x : Fin k → ℤ} {M : ℤ}
    (hM : 0 ≤ M) (hx_nonneg : ∀ i : Fin k, 0 ≤ x i) (hx_le : ∀ i : Fin k, x i ≤ M) :
    |∑ i : Fin k, a i * x i| ≤ max (rdxPosWeightSum a) (rdxNegWeightSum a) * M := by
  have hup := sum_mul_le_rdxPosWeightSum_mul a hx_nonneg hx_le
  have hlow := neg_rdxNegWeightSum_mul_le_sum_mul a hx_nonneg hx_le
  have hp_le := mul_le_mul_of_nonneg_right (le_max_left (rdxPosWeightSum a) (rdxNegWeightSum a)) hM
  have hn_le :=
    mul_le_mul_of_nonneg_right (le_max_right (rdxPosWeightSum a) (rdxNegWeightSum a)) hM
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- When `∑ i, a i = 0` and `0 ≤ x i ≤ M`, `|∑ i, a i * x i| ≤ rdxPosWeightSum a * M` without a
factor-of-two loss. -/
theorem abs_sum_mul_le_rdxPosWeightSum_mul_of_sum_eq_zero {k : ℕ} {a : Fin k → ℤ}
    {x : Fin k → ℤ} {M : ℤ}
    (ha : ∑ i : Fin k, a i = 0) (hx_nonneg : ∀ i : Fin k, 0 ≤ x i)
    (hx_le : ∀ i : Fin k, x i ≤ M) :
    |∑ i : Fin k, a i * x i| ≤ rdxPosWeightSum a * M := by
  have hup := sum_mul_le_rdxPosWeightSum_mul a hx_nonneg hx_le
  have hlow := neg_rdxNegWeightSum_mul_le_sum_mul a hx_nonneg hx_le
  rw [rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero ha] at hlow
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Weighted linear combinations of `rdxEvalHom B (v i)` equal `rdxSignedEval B` of the
coordinatewise linear combination. -/
theorem sum_mul_rdxEvalHom_eq_rdxSignedEval {d k : ℕ} (B : ℕ) (a : Fin k → ℤ)
    (v : Fin k → Fin d → ℕ) :
    ∑ i : Fin k, a i * rdxEvalHom B (v i) =
      rdxSignedEval B (fun j ↦ ∑ i : Fin k, a i * (v i j : ℤ)) := by
  rw [rdxSignedEval_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rdxEvalHom_eq_signed, ← rdxSignedEval_smul]
  rfl

/-- General affine identity expanding `∑ i, a i * rdxEval B (v i)` into its shift sum plus
`rdxSignedEval B`. -/
theorem sum_mul_rdxEval_eq {d k : ℕ} (B : ℕ) (a : Fin k → ℤ)
    (v : Fin k → Fin d → ℕ) :
    ∑ i : Fin k, a i * rdxEval B (v i) =
      (∑ i : Fin k, a i) + rdxSignedEval B (fun j ↦ ∑ i : Fin k, a i * (v i j : ℤ)) := by
  have hexp :
      ∑ i : Fin k, a i * rdxEval B (v i) =
        (∑ i : Fin k, a i) + ∑ i : Fin k, a i * rdxEvalHom B (v i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rdxEval_def]
    ring
  rw [hexp, sum_mul_rdxEvalHom_eq_rdxSignedEval]

/-- Translation-invariant relations (`∑ i, a i = 0`) cancel the `+ 1` shift in `rdxEval B`. -/
theorem sum_mul_rdxEval_eq_rdxSignedEval_of_sum_eq_zero {d k : ℕ} (B : ℕ)
    {a : Fin k → ℤ} (ha : ∑ i : Fin k, a i = 0) (v : Fin k → Fin d → ℕ) :
    ∑ i : Fin k, a i * rdxEval B (v i) =
      rdxSignedEval B (fun j ↦ ∑ i : Fin k, a i * (v i j : ℤ)) := by
  rw [sum_mul_rdxEval_eq, ha, zero_add]

/-- Coordinatewise solutions to a translation-invariant linear relation always map to integer
solutions under `rdxEval B`. -/
theorem sum_mul_rdxEval_eq_zero_of_coord_eq_zero {d k : ℕ} (B : ℕ)
    {a : Fin k → ℤ} {v : Fin k → Fin d → ℕ}
    (ha : ∑ i : Fin k, a i = 0)
    (hcoord : ∀ j : Fin d, ∑ i : Fin k, a i * (v i j : ℤ) = 0) :
    ∑ i : Fin k, a i * rdxEval B (v i) = 0 := by
  have hfun : (fun j : Fin d ↦ ∑ i : Fin k, a i * (v i j : ℤ)) = 0 := funext hcoord
  rw [sum_mul_rdxEval_eq_rdxSignedEval_of_sum_eq_zero B ha v, hfun, rdxSignedEval_zero_vec]

/-- Homogeneous carry-free relation lifting under `max (rdxPosWeightSum a) (rdxNegWeightSum a) *
(m - 1) < B`. -/
theorem coord_linear_eq_of_rdxEvalHom_sum_eq_zero {d k m B : ℕ}
    {a : Fin k → ℤ} {v : Fin k → Fin d → ℕ}
    (hm : 1 ≤ m) (hv : ∀ i : Fin k, v i ∈ rdxDigitBox d m)
    (hB : max (rdxPosWeightSum a) (rdxNegWeightSum a) * ((m : ℤ) - 1) < (B : ℤ))
    (hrel : ∑ i : Fin k, a i * rdxEvalHom B (v i) = 0) :
    ∀ j : Fin d, ∑ i : Fin k, a i * (v i j : ℤ) = 0 := by
  rw [sum_mul_rdxEvalHom_eq_rdxSignedEval] at hrel
  refine eq_zero_of_rdxSignedEval_eq_zero (fun j ↦ ?_) hrel
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
  refine lt_of_le_of_lt
    (abs_sum_mul_le_max_weightSum_mul a hm_nonneg (fun _ ↦ Nat.cast_nonneg _) fun i ↦ ?_) hB
  have hij : v i j < m := (mem_rdxDigitBox.mp (hv i)) j
  omega

/-- **Carry-Free Relation Lifting Theorem**: if `∑ i, a i = 0`, `v i ∈ rdxDigitBox d m` (`1 ≤ m`),
`rdxPosWeightSum a * (m - 1) < B`, and `∑ i, a i * rdxEval B (v i) = 0`, then
`∑ i, a i * (v i j : ℤ) = 0` holds in every coordinate `j : Fin d`. -/
theorem coord_linear_eq_of_rdxEval_sum_eq_zero {d k m B : ℕ}
    {a : Fin k → ℤ} {v : Fin k → Fin d → ℕ}
    (ha : ∑ i : Fin k, a i = 0) (hm : 1 ≤ m) (hv : ∀ i : Fin k, v i ∈ rdxDigitBox d m)
    (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ))
    (hrel : ∑ i : Fin k, a i * rdxEval B (v i) = 0) :
    ∀ j : Fin d, ∑ i : Fin k, a i * (v i j : ℤ) = 0 := by
  have hmax : max (rdxPosWeightSum a) (rdxNegWeightSum a) = rdxPosWeightSum a := by
    rw [rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero ha, max_self]
  have hhom : ∑ i : Fin k, a i * rdxEvalHom B (v i) = 0 := by
    rw [sum_mul_rdxEvalHom_eq_rdxSignedEval,
      ← sum_mul_rdxEval_eq_rdxSignedEval_of_sum_eq_zero B ha v]
    exact hrel
  refine coord_linear_eq_of_rdxEvalHom_sum_eq_zero hm hv ?_ hhom
  rwa [hmax]

/-- Exact carry-free equivalence between integer relations on `rdxEval B` and coordinatewise
linear relations on `rdxDigitBox d m`. -/
theorem rdxEval_sum_eq_zero_iff_coord_linear_eq {d k m B : ℕ}
    {a : Fin k → ℤ} {v : Fin k → Fin d → ℕ}
    (ha : ∑ i : Fin k, a i = 0) (hm : 1 ≤ m) (hv : ∀ i : Fin k, v i ∈ rdxDigitBox d m)
    (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ)) :
    (∑ i : Fin k, a i * rdxEval B (v i) = 0) ↔
      ∀ j : Fin d, ∑ i : Fin k, a i * (v i j : ℤ) = 0 :=
  ⟨coord_linear_eq_of_rdxEval_sum_eq_zero ha hm hv hB,
    sum_mul_rdxEval_eq_zero_of_coord_eq_zero B ha⟩

/-- Sufficient carry-headroom inequality for a multiplier base `B = K * m` when `1 ≤ K`, `1 ≤ m`,
and `rdxPosWeightSum a ≤ K`. -/
theorem mul_sub_one_lt_mul_of_rdxPosWeightSum_le {k K m : ℕ} {a : Fin k → ℤ}
    (hK : 1 ≤ K) (hm : 1 ≤ m) (haK : rdxPosWeightSum a ≤ (K : ℤ)) :
    rdxPosWeightSum a * ((m : ℤ) - 1) < ((K * m : ℕ) : ℤ) := by
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hle := mul_le_mul_of_nonneg_right haK hm_nonneg
  have hK_pos : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  push_cast
  linarith

/-- Multiplier-base relation lifting corollary for `B = K * m` across all `K : ℕ` when
`rdxPosWeightSum a ≤ K` and `1 ≤ m`. -/
theorem coord_linear_eq_of_rdxEval_sum_eq_zero_mul_base {d k K m : ℕ}
    {a : Fin k → ℤ} {v : Fin k → Fin d → ℕ}
    (ha : ∑ i : Fin k, a i = 0) (hm : 1 ≤ m) (hv : ∀ i : Fin k, v i ∈ rdxDigitBox d m)
    (haK : rdxPosWeightSum a ≤ (K : ℤ))
    (hrel : ∑ i : Fin k, a i * rdxEval (K * m) (v i) = 0) :
    ∀ j : Fin d, ∑ i : Fin k, a i * (v i j : ℤ) = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hp0 : rdxPosWeightSum a = 0 :=
      le_antisymm (by simpa using haK) (rdxPosWeightSum_nonneg a)
    have hall := eq_zero_of_sum_eq_zero_of_rdxPosWeightSum_eq_zero ha hp0
    exact fun _ ↦ by simp [hall]
  · exact coord_linear_eq_of_rdxEval_sum_eq_zero ha hm hv
      (mul_sub_one_lt_mul_of_rdxPosWeightSum_le hK hm haK) hrel

/-- Positive weight sum of the three-variable Ruzsa star coefficient vector
`![c₁, c₂, -(c₁ + c₂)]` when `0 ≤ c₁` and `0 ≤ c₂`. -/
theorem rdxPosWeightSum_star_three {c₁ c₂ : ℤ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    rdxPosWeightSum ![c₁, c₂, -(c₁ + c₂)] = c₁ + c₂ := by
  rw [rdxPosWeightSum_eq_sum_ite, Fin.sum_univ_three]
  change (if 0 < c₁ then c₁ else 0) + (if 0 < c₂ then c₂ else 0) +
    (if 0 < -(c₁ + c₂) then -(c₁ + c₂) else 0) = c₁ + c₂
  omega

/-- **Ruzsa Three-Variable Star Equation Lifting**: if `0 ≤ c₁`, `0 ≤ c₂`, `1 ≤ m`,
`x, y, z ∈ rdxDigitBox d m`, and `(c₁ + c₂) * (m - 1) < B`, then
`c₁ * rdxEval B x + c₂ * rdxEval B y = (c₁ + c₂) * rdxEval B z` lifts coordinatewise to
`c₁ * x j + c₂ * y j = (c₁ + c₂) * z j` for every `j : Fin d`. -/
theorem coord_star_eq_of_rdxEval_star_eq {d m B : ℕ} {c₁ c₂ : ℤ}
    {x y z : Fin d → ℕ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hm : 1 ≤ m)
    (hx : x ∈ rdxDigitBox d m) (hy : y ∈ rdxDigitBox d m) (hz : z ∈ rdxDigitBox d m)
    (hB : (c₁ + c₂) * ((m : ℤ) - 1) < (B : ℤ))
    (hstar : c₁ * rdxEval B x + c₂ * rdxEval B y = (c₁ + c₂) * rdxEval B z) :
    ∀ j : Fin d, c₁ * (x j : ℤ) + c₂ * (y j : ℤ) = (c₁ + c₂) * (z j : ℤ) := by
  let a : Fin 3 → ℤ := ![c₁, c₂, -(c₁ + c₂)]
  let v : Fin 3 → Fin d → ℕ := ![x, y, z]
  have ha : ∑ i : Fin 3, a i = 0 := by
    rw [Fin.sum_univ_three]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  have hv : ∀ i : Fin 3, v i ∈ rdxDigitBox d m := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hp : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ) := by
    change rdxPosWeightSum ![c₁, c₂, -(c₁ + c₂)] * ((m : ℤ) - 1) < (B : ℤ)
    rw [rdxPosWeightSum_star_three hc₁ hc₂]
    exact hB
  have hrel : ∑ i : Fin 3, a i * rdxEval B (v i) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [a, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linarith
  have hcoord := coord_linear_eq_of_rdxEval_sum_eq_zero ha hm hv hp hrel
  intro j
  have hj := hcoord j
  rw [Fin.sum_univ_three] at hj
  simp only [a, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hj
  linarith

/-- Classical Behrend `B = 2 * m - 1` three-term progression lifting: when `1 ≤ m` and
`x, y, z ∈ rdxDigitBox d m`, `rdxEval (2 * m - 1) x + rdxEval (2 * m - 1) y =
2 * rdxEval (2 * m - 1) z` implies `x j + y j = 2 * z j` for every coordinate `j`. -/
theorem coord_threeAP_eq_of_rdxEval_eq {d m : ℕ} {x y z : Fin d → ℕ}
    (hm : 1 ≤ m)
    (hx : x ∈ rdxDigitBox d m) (hy : y ∈ rdxDigitBox d m) (hz : z ∈ rdxDigitBox d m)
    (hap : rdxEval (2 * m - 1) x + rdxEval (2 * m - 1) y = 2 * rdxEval (2 * m - 1) z) :
    ∀ j : Fin d, x j + y j = 2 * z j := by
  have hB : ((1 : ℤ) + 1) * ((m : ℤ) - 1) < ((2 * m - 1 : ℕ) : ℤ) := by omega
  have hstar :
      (1 : ℤ) * rdxEval (2 * m - 1) x + (1 : ℤ) * rdxEval (2 * m - 1) y =
        ((1 : ℤ) + 1) * rdxEval (2 * m - 1) z := by linarith
  have hlift :=
    coord_star_eq_of_rdxEval_star_eq (by norm_num) (by norm_num) hm hx hy hz hB hstar
  intro j
  have hj := hlift j
  omega

/-- **Euclidean Sphere Star-Equation Rigidity**: if `0 < c₁`, `0 < c₂`, `1 ≤ m`,
`(c₁ + c₂) * (m - 1) < B`, and `x, y, z ∈ rdxDigitBox d m` lie on a common Euclidean sphere
`rdxNormSq x = rdxNormSq z` and `rdxNormSq y = rdxNormSq z`, then
`c₁ * rdxEval B x + c₂ * rdxEval B y = (c₁ + c₂) * rdxEval B z` forces `x = z ∧ y = z`. -/
theorem eq_of_rdxEval_star_eq_on_sphere {d m B : ℕ} {c₁ c₂ : ℤ}
    {x y z : Fin d → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm : 1 ≤ m)
    (hx : x ∈ rdxDigitBox d m) (hy : y ∈ rdxDigitBox d m) (hz : z ∈ rdxDigitBox d m)
    (hsph_x : rdxNormSq x = rdxNormSq z) (hsph_y : rdxNormSq y = rdxNormSq z)
    (hB : (c₁ + c₂) * ((m : ℤ) - 1) < (B : ℤ))
    (hstar : c₁ * rdxEval B x + c₂ * rdxEval B y = (c₁ + c₂) * rdxEval B z) :
    x = z ∧ y = z := by
  have hcoord := coord_star_eq_of_rdxEval_star_eq hc₁.le hc₂.le hm hx hy hz hB hstar
  have hsq_sum :
      c₁ * c₂ * (∑ j : Fin d, ((x j : ℤ) - (y j : ℤ)) ^ 2) =
        (c₁ + c₂) * (c₁ * (rdxNormSq x : ℤ) + c₂ * (rdxNormSq y : ℤ) -
          (c₁ + c₂) * (rdxNormSq z : ℤ)) := by
    have hpt :
        ∀ j : Fin d,
          c₁ * c₂ * ((x j : ℤ) - (y j : ℤ)) ^ 2 =
            (c₁ + c₂) * (c₁ * (x j : ℤ) ^ 2 + c₂ * (y j : ℤ) ^ 2 -
              (c₁ + c₂) * (z j : ℤ) ^ 2) := fun j ↦ by
      have hj := hcoord j
      calc
        c₁ * c₂ * ((x j : ℤ) - (y j : ℤ)) ^ 2
          = (c₁ + c₂) * (c₁ * (x j : ℤ) ^ 2 + c₂ * (y j : ℤ) ^ 2) -
              (c₁ * (x j : ℤ) + c₂ * (y j : ℤ)) ^ 2 := by ring
        _ = (c₁ + c₂) * (c₁ * (x j : ℤ) ^ 2 + c₂ * (y j : ℤ) ^ 2) -
              ((c₁ + c₂) * (z j : ℤ)) ^ 2 := by rw [hj]
        _ = (c₁ + c₂) * (c₁ * (x j : ℤ) ^ 2 + c₂ * (y j : ℤ) ^ 2 -
              (c₁ + c₂) * (z j : ℤ) ^ 2) := by ring
    rw [Finset.mul_sum]
    calc
      ∑ j : Fin d, c₁ * c₂ * ((x j : ℤ) - (y j : ℤ)) ^ 2
        = ∑ j : Fin d, (c₁ + c₂) * (c₁ * (x j : ℤ) ^ 2 + c₂ * (y j : ℤ) ^ 2 -
            (c₁ + c₂) * (z j : ℤ) ^ 2) := Finset.sum_congr rfl fun j _ ↦ hpt j
      _ = (c₁ + c₂) * (c₁ * (rdxNormSq x : ℤ) + c₂ * (rdxNormSq y : ℤ) -
            (c₁ + c₂) * (rdxNormSq z : ℤ)) := by
          rw [← Finset.mul_sum]
          simp only [rdxNormSq_def, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hrhs :
      c₁ * (rdxNormSq x : ℤ) + c₂ * (rdxNormSq y : ℤ) - (c₁ + c₂) * (rdxNormSq z : ℤ) = 0 := by
    rw [hsph_x, hsph_y]
    ring
  rw [hrhs, mul_zero] at hsq_sum
  have hsum_zero : ∑ j : Fin d, ((x j : ℤ) - (y j : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hsq_sum).resolve_left (mul_pos hc₁ hc₂).ne'
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ((x j : ℤ) - (y j : ℤ))).mp hsum_zero
  have hxy : x = y := by
    ext j
    have hj0 : (x j : ℤ) - (y j : ℤ) = 0 := sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
    exact Int.ofNat.inj (sub_eq_zero.mp hj0)
  have hxz : x = z := by
    ext j
    have hj := hcoord j
    rw [← hxy] at hj
    have hsum_pos : 0 < c₁ + c₂ := add_pos hc₁ hc₂
    have hj_eq : (x j : ℤ) = (z j : ℤ) := by nlinarith
    exact Int.ofNat.inj hj_eq
  exact ⟨hxz, hxy.symm.trans hxz⟩

/-! ### 5. Concrete Witnesses and Proved Sharpness Counterexamples -/

/-- Concrete digit-box witness at `(d, m, B) = (2, 3, 5)`: membership, cardinality `9`, upper
corner `![2, 2]`, reversal `![2, 1]`, coordinate split `(1, ![2])`, and `rdxNormSq ![1, 2] = 5`. -/
theorem witness_box_two_three :
    #(rdxDigitBox 2 3) = 9 ∧
      (![1, 2] : Fin 2 → ℕ) ∈ rdxDigitBox 2 3 ∧
      rdxMaxCorner 2 3 = ![2, 2] ∧
      rdxDigitRev (![1, 2] : Fin 2 → ℕ) = ![2, 1] ∧
      rdxCoordSplitEquiv 1 (![1, 2] : Fin 2 → ℕ) = (1, ![2]) ∧
      rdxNormSq (![1, 2] : Fin 2 → ℕ) = 5 := by
  refine ⟨by simp [card_rdxDigitBox], ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rdxDigitBox]
    decide
  · exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · refine Prod.ext rfl ?_
    ext j
    fin_cases j
    rfl
  · rw [rdxNormSq_def, Fin.sum_univ_two]
    norm_num

/-- Concrete digit-box witness at `(d, m, B) = (3, 3, 7)`: membership, cardinality `27`, upper
corner `![2, 2, 2]`, reversal `![1, 0, 2]`, coordinate split `(2, ![0, 1])`, and
`rdxNormSq ![2, 0, 1] = 5`. -/
theorem witness_box_three_three :
    #(rdxDigitBox 3 3) = 27 ∧
      (![2, 0, 1] : Fin 3 → ℕ) ∈ rdxDigitBox 3 3 ∧
      rdxMaxCorner 3 3 = ![2, 2, 2] ∧
      rdxDigitRev (![2, 0, 1] : Fin 3 → ℕ) = ![1, 0, 2] ∧
      rdxCoordSplitEquiv 2 (![2, 0, 1] : Fin 3 → ℕ) = (2, ![0, 1]) ∧
      rdxNormSq (![2, 0, 1] : Fin 3 → ℕ) = 5 := by
  refine ⟨by simp [card_rdxDigitBox], ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rdxDigitBox]
    decide
  · ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
  · ext j
    fin_cases j
    · rfl
    · rfl
    · rfl
  · refine Prod.ext rfl ?_
    ext j
    fin_cases j
    · rfl
    · rfl
  · rw [rdxNormSq_def, Fin.sum_univ_three]
    norm_num

/-- Concrete evaluation profile at `(d, m, B) = (2, 3, 5)` across `rdxEvalNat`, `rdxEvalHom`,
`rdxEval`, and `rdxSignedEval`. -/
theorem witness_eval_two_three_five :
    rdxEvalNat 5 (![1, 2] : Fin 2 → ℕ) = 11 ∧
      rdxEvalHom 5 (![1, 2] : Fin 2 → ℕ) = 11 ∧
      rdxEval 5 (![1, 2] : Fin 2 → ℕ) = 12 ∧
      rdxEval 5 (rdxMaxCorner 2 3) = 13 ∧
      rdxSignedEval 5 (![1, -2] : Fin 2 → ℤ) = -9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rdxEvalNat_def, Fin.sum_univ_two]
    norm_num
  · rw [rdxEvalHom_def, Fin.sum_univ_two]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_two]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_two]
    norm_num [rdxMaxCorner_apply]
  · rw [rdxSignedEval_def, Fin.sum_univ_two]
    norm_num

/-- Concrete evaluation profile at `(d, m, B) = (3, 3, 7)` across `rdxEvalNat`, `rdxEvalHom`,
`rdxEval`, and `rdxSignedEval`. -/
theorem witness_eval_three_three_seven :
    rdxEvalNat 7 (![2, 0, 1] : Fin 3 → ℕ) = 51 ∧
      rdxEvalHom 7 (![2, 0, 1] : Fin 3 → ℕ) = 51 ∧
      rdxEval 7 (![2, 0, 1] : Fin 3 → ℕ) = 52 ∧
      rdxEval 7 (rdxMaxCorner 3 3) = 115 ∧
      rdxSignedEval 7 (![2, -3, 1] : Fin 3 → ℤ) = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rdxEvalNat_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxEvalHom_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_three]
    norm_num [rdxMaxCorner_apply]
  · rw [rdxSignedEval_def, Fin.sum_univ_three]
    norm_num

/-- Concrete positive and negative weight-sum evaluations for `![1, 1, -2]` and `![1, 4, -5]`. -/
theorem witness_weightSums_star :
    rdxPosWeightSum (![1, 1, -2] : Fin 3 → ℤ) = 2 ∧
      rdxNegWeightSum (![1, 1, -2] : Fin 3 → ℤ) = 2 ∧
      rdxPosWeightSum (![1, 4, -5] : Fin 3 → ℤ) = 5 ∧
      rdxNegWeightSum (![1, 4, -5] : Fin 3 → ℤ) = 5 := by
  have hp1 : rdxPosWeightSum (![1, 1, -2] : Fin 3 → ℤ) = 2 := by
    simpa using (rdxPosWeightSum_star_three (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num))
  have hp2 : rdxPosWeightSum (![1, 4, -5] : Fin 3 → ℤ) = 5 := by
    simpa using (rdxPosWeightSum_star_three (c₁ := 1) (c₂ := 4) (by norm_num) (by norm_num))
  have hs1 : ∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℤ) i = 0 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hs2 : ∑ i : Fin 3, (![1, 4, -5] : Fin 3 → ℤ) i = 0 := by
    rw [Fin.sum_univ_three]
    norm_num
  refine ⟨hp1, ?_, hp2, ?_⟩
  · rw [rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero hs1, hp1]
  · rw [rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero hs2, hp2]

/-- **Sharpness Counterexample 1a (Sphere Norms and Base-`2` Evaluations)**: the three cyclic
vectors `![2, 1, 0], ![1, 0, 2], ![0, 2, 1]` belong to `rdxDigitBox 3 3`, all lie on the Euclidean
sphere `rdxNormSq v = 5`, and map under `rdxEval 2` to the distinct integers `5, 10, 9`. -/
theorem sphere_five_eval_two_values :
    (![2, 1, 0] : Fin 3 → ℕ) ∈ rdxDigitBox 3 3 ∧
      (![1, 0, 2] : Fin 3 → ℕ) ∈ rdxDigitBox 3 3 ∧
      (![0, 2, 1] : Fin 3 → ℕ) ∈ rdxDigitBox 3 3 ∧
      rdxNormSq (![2, 1, 0] : Fin 3 → ℕ) = 5 ∧
      rdxNormSq (![1, 0, 2] : Fin 3 → ℕ) = 5 ∧
      rdxNormSq (![0, 2, 1] : Fin 3 → ℕ) = 5 ∧
      (rdxEval 2 (![2, 1, 0] : Fin 3 → ℕ),
        rdxEval 2 (![1, 0, 2] : Fin 3 → ℕ),
        rdxEval 2 (![0, 2, 1] : Fin 3 → ℕ)) = (5, 10, 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rdxDigitBox]
    decide
  · rw [mem_rdxDigitBox]
    decide
  · rw [mem_rdxDigitBox]
    decide
  · rw [rdxNormSq_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxNormSq_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxNormSq_def, Fin.sum_univ_three]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, rdxEval_def, rdxEvalHom_def, rdxEval_def, rdxEvalHom_def,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

/-- **Sharpness Counterexample 1b (Carry Wrap-Around on a Euclidean Sphere When `B` Is Too
Small)**: at `d = 3, m = 3, B = 2`, there exist three vectors `x, y, z ∈ rdxDigitBox 3 3` on the
Euclidean sphere `rdxNormSq = 5` whose `rdxEval 2` images `5, 10, 9` are pairwise distinct and
satisfy `1 * rdxEval 2 x + 4 * rdxEval 2 y = (1 + 4) * rdxEval 2 z`, while coordinatewise equality
`1 * x j + 4 * y j = 5 * z j` fails. -/
theorem exists_sphere_carry_wrap_rdxEval_two :
    ∃ x y z : Fin 3 → ℕ,
      x ∈ rdxDigitBox 3 3 ∧ y ∈ rdxDigitBox 3 3 ∧ z ∈ rdxDigitBox 3 3 ∧
      rdxNormSq x = 5 ∧ rdxNormSq y = 5 ∧ rdxNormSq z = 5 ∧
      (rdxEval 2 x ≠ rdxEval 2 y ∧ rdxEval 2 x ≠ rdxEval 2 z ∧ rdxEval 2 y ≠ rdxEval 2 z ∧
        1 * rdxEval 2 x + 4 * rdxEval 2 y = (1 + 4) * rdxEval 2 z ∧
        ¬ ∀ j : Fin 3, 1 * (x j : ℤ) + 4 * (y j : ℤ) = (1 + 4) * (z j : ℤ)) := by
  obtain ⟨hx, hy, hz, hnx, hny, hnz, heval⟩ := sphere_five_eval_two_values
  have hex : rdxEval 2 (![2, 1, 0] : Fin 3 → ℕ) = 5 := by injection heval
  have hey : rdxEval 2 (![1, 0, 2] : Fin 3 → ℕ) = 10 := by
    injection heval with _ htl
    injection htl
  have hez : rdxEval 2 (![0, 2, 1] : Fin 3 → ℕ) = 9 := by
    injection heval with _ htl
    injection htl with _ hlast
  refine ⟨![2, 1, 0], ![1, 0, 2], ![0, 2, 1], hx, hy, hz, hnx, hny, hnz, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hex, hey]
    norm_num
  · rw [hex, hez]
    norm_num
  · rw [hey, hez]
    norm_num
  · rw [hex, hey, hez]
    norm_num
  · intro hcoord
    have h0 := hcoord 0
    norm_num at h0

/-- **Sharpness Counterexample 2a (Explicit Collision When `B < m`)**: in `rdxDigitBox 2 3` at
`B = 2`, the distinct vectors `![2, 0]` and `![0, 1]` both map to `3` under `rdxEval 2`. -/
theorem exists_collision_rdxEval_two_box_two_three :
    (![2, 0] : Fin 2 → ℕ) ∈ rdxDigitBox 2 3 ∧
      (![0, 1] : Fin 2 → ℕ) ∈ rdxDigitBox 2 3 ∧
      (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] ∧
      rdxEval 2 (![2, 0] : Fin 2 → ℕ) = 3 ∧
      rdxEval 2 (![0, 1] : Fin 2 → ℕ) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_rdxDigitBox]
    decide
  · rw [mem_rdxDigitBox]
    decide
  · intro h
    have h0 : (![2, 0] : Fin 2 → ℕ) 0 = (![0, 1] : Fin 2 → ℕ) 0 := congrFun h 0
    norm_num at h0
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_two]
    norm_num
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_two]
    norm_num

/-- Consequently, `rdxEval 2` is not injective on `rdxDigitBox 2 3` and its image has strictly
fewer than `3 ^ 2 = 9` elements. -/
theorem not_injOn_rdxEval_two_box_two_three :
    ¬ Set.InjOn (rdxEval 2) (rdxDigitBox 2 3 : Set (Fin 2 → ℕ)) ∧
      #((rdxDigitBox 2 3).image (rdxEval 2)) < 3 ^ 2 := by
  obtain ⟨hu, hv, hne, heu, hev⟩ := exists_collision_rdxEval_two_box_two_three
  have hnot_inj : ¬ Set.InjOn (rdxEval 2) (rdxDigitBox 2 3 : Set (Fin 2 → ℕ)) :=
    fun hinj ↦ hne (hinj hu hv (heu.trans hev.symm))
  refine ⟨hnot_inj, ?_⟩
  by_contra hge
  have hle : #((rdxDigitBox 2 3).image (rdxEval 2)) ≤ #(rdxDigitBox 2 3) := Finset.card_image_le
  have hcard : #(rdxDigitBox 2 3) = 3 ^ 2 := card_rdxDigitBox 2 3
  have heq : #((rdxDigitBox 2 3).image (rdxEval 2)) = #(rdxDigitBox 2 3) := by omega
  exact hnot_inj (Finset.injOn_of_card_image_eq heq)

/-- **Sharpness Counterexample 2b (General Converse for `2 ≤ d` and `1 ≤ B < m`)**: whenever
`2 ≤ d`, `1 ≤ B`, and `B < m`, `rdxEval B` fails to be injective on `rdxDigitBox d m`. -/
theorem not_injOn_rdxEval_of_lt {d m B : ℕ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) (hBm : B < m) :
    ¬ Set.InjOn (rdxEval B) (rdxDigitBox d m : Set (Fin d → ℕ)) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
  let u : Fin (r + 2) → ℕ := Fin.cons B (0 : Fin (r + 1) → ℕ)
  let v : Fin (r + 2) → ℕ := Fin.cons 0 (Fin.cons 1 (0 : Fin r → ℕ))
  have hm_pos : 0 < m := by omega
  have h1m : 1 < m := by omega
  have hu : u ∈ rdxDigitBox (r + 2) m :=
    cons_mem_rdxDigitBox_iff.mpr ⟨hBm, zero_mem_rdxDigitBox hm_pos⟩
  have hv : v ∈ rdxDigitBox (r + 2) m :=
    cons_mem_rdxDigitBox_iff.mpr ⟨hm_pos,
      cons_mem_rdxDigitBox_iff.mpr ⟨h1m, zero_mem_rdxDigitBox hm_pos⟩⟩
  have hne : u ≠ v := by
    intro heq
    have h0 : u 0 = v 0 := congrFun heq 0
    simp only [u, v, Fin.cons_zero] at h0
    omega
  have heval_u : rdxEval B u = 1 + (B : ℤ) := by
    rw [rdxEval_def, rdxEvalHom_succ]
    simp only [u, Fin.cons_zero, Fin.tail_cons, rdxEvalHom_zero_vec, mul_zero, add_zero]
  have heval_v : rdxEval B v = 1 + (B : ℤ) := by
    rw [rdxEval_def, rdxEvalHom_succ]
    simp only [v, Fin.cons_zero, Fin.tail_cons, Nat.cast_zero, zero_add]
    rw [rdxEvalHom_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, rdxEvalHom_zero_vec, Nat.cast_one, mul_zero,
      add_zero, mul_one]
  exact fun hinj ↦ hne (hinj hu hv (heval_u.trans heval_v.symm))

/-- Exact necessary and sufficient condition for injectivity of `rdxEval B` on `rdxDigitBox d m`
when `2 ≤ d` and `1 ≤ B`. -/
theorem injOn_rdxEval_iff {d m B : ℕ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) :
    Set.InjOn (rdxEval B) (rdxDigitBox d m : Set (Fin d → ℕ)) ↔ m ≤ B := by
  refine ⟨fun hinj ↦ ?_, injOn_rdxEval⟩
  by_contra hnot
  exact not_injOn_rdxEval_of_lt hd hB (lt_of_not_ge hnot) hinj

/-- Exact necessary and sufficient condition for `#((rdxDigitBox d m).image (rdxEval B)) = m ^ d`
when `2 ≤ d` and `1 ≤ B`. -/
theorem card_image_rdxEval_eq_pow_iff {d m B : ℕ}
    (hd : 2 ≤ d) (hB : 1 ≤ B) :
    #((rdxDigitBox d m).image (rdxEval B)) = m ^ d ↔ m ≤ B := by
  rw [← card_rdxDigitBox d m, Finset.card_image_iff, injOn_rdxEval_iff hd hB]

/-- **Boundary Sharpness for Signed Uniqueness**: for every `1 ≤ B`, the nonzero signed vector
`![-(B : ℤ), 1] : Fin 2 → ℤ` satisfies `|c j| ≤ B` for every `j` yet evaluates to `0` under
`rdxSignedEval B`, showing that strict inequality `|c j| < B` in
`eq_zero_of_rdxSignedEval_eq_zero` cannot be relaxed to `|c j| ≤ B`. -/
theorem rdxSignedEval_boundary_collision {B : ℕ} (hB : 1 ≤ B) :
    (∀ j : Fin 2, |(![-(B : ℤ), 1] : Fin 2 → ℤ) j| ≤ (B : ℤ)) ∧
      (![-(B : ℤ), 1] : Fin 2 → ℤ) 1 ≠ 0 ∧
      rdxSignedEval B (![-(B : ℤ), 1] : Fin 2 → ℤ) = 0 := by
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, by norm_num, ?_⟩
  · change |(-(B : ℤ))| ≤ (B : ℤ)
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg B)]
  · change |(1 : ℤ)| ≤ (B : ℤ)
    rw [abs_one]
    exact_mod_cast hB
  · rw [rdxSignedEval_def, Fin.sum_univ_two]
    change (-(B : ℤ)) * (B : ℤ) ^ 0 + 1 * (B : ℤ) ^ 1 = 0
    ring

end Additive.ConvexShell.RadixDigitBox
