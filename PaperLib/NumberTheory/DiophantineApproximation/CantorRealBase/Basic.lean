module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PaperLib.Dynamics.SymbolicDynamics.Repetition

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Cantor Real Bases: Valuation, Digit Box, Maximal Value, and Word Predicates

This module defines Cantor real bases (Charlier–Cisternino 2021), shifted bases, partial products,
`β`-valuations, canonical digit bounds and digit box `∏ n, {0, ..., ⌈β n⌉ - 1}`, the maximal
representable value `x_β = ∑ n, (⌈β n⌉ - 1) / ∏_{i ≤ n} β_i`, alternate (periodic) bases, and
word-finiteness/periodicity helpers on `ℕ → ℕ` using `SymbolicDynamics.FullShift.shift`, `Lex`, and
`SymbolicDynamics.FullShift.IsEventuallyPeriodic`.

## Main definitions

* `PaperLib.CantorRealBase`: structure representing a sequence `β : ℕ → ℝ` with `∀ n, 1 < β n` and
  `∏_{i < N} β i → +∞`.
* `PaperLib.CantorRealBase.IsAlternate`: predicate stating that `β` is periodic of period `p ≥ 1`.
* `PaperLib.CantorRealBase.shift`, `PaperLib.CantorRealBase.partialProd`,
  `PaperLib.CantorRealBase.digitBound`, `PaperLib.CantorRealBase.inDigitBox`,
  `PaperLib.CantorRealBase.valTerm`, `PaperLib.CantorRealBase.val`,
  `PaperLib.CantorRealBase.IsValSummable`, `PaperLib.CantorRealBase.maxVal`,
  `PaperLib.CantorRealBase.HasFiniteMaxVal`.
* `PaperLib.CantorRealBase.IsFiniteWord`, `PaperLib.CantorRealBase.IsInfiniteWord`,
  `PaperLib.CantorRealBase.HasFiniteLength`.

## Main results

* `PaperLib.CantorRealBase.maxVal_eq_div`, `PaperLib.CantorRealBase.one_le_maxVal`,
  `PaperLib.CantorRealBase.maxVal_eq_one_iff`,
  `PaperLib.CantorRealBase.hasFiniteMaxVal_of_finite_range`,
  `PaperLib.CantorRealBase.IsAlternate.hasFiniteMaxVal`.
* `PaperLib.CantorRealBase.exists_period_mul_of_isEventuallyPeriodic`,
  `PaperLib.CantorRealBase.shift_injective_of_not_isEventuallyPeriodic`.

## References

* W. Parry, *On the β-expansions of real numbers*, Acta Math. Acad. Sci. Hungar. **11** (1960),
  401–416, `doi:10.1007/bf02020954`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* É. Charlier and C. Cisternino, *Expansions in Cantor real bases*, Monatsh. Math. **195** (2021),
  585–610, `doi:10.1007/s00605-021-01598-6`.
-/

public section

open Filter Finset Topology

namespace PaperLib

/-- A **Cantor real base** is a sequence `β : ℕ → ℝ` of real numbers strictly greater than `1`
whose partial products `∏ i ∈ range N, β i` diverge to `+∞`. -/
@[ext]
structure CantorRealBase where
  /-- The underlying sequence of real bases `(β_n)_{n ∈ ℕ}`. -/
  base : ℕ → ℝ
  /-- Every base element is strictly greater than `1`. -/
  one_lt : ∀ n : ℕ, 1 < base n
  /-- The partial products diverge to `+∞`. -/
  tendsto_prod : Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N, base i) atTop atTop

namespace CantorRealBase

/-! ### Partial products and shifted bases -/

section Basic

variable (β : CantorRealBase)

/-- Coercion of a `CantorRealBase` to its underlying sequence `ℕ → ℝ`. -/
instance instCoeFun : CoeFun CantorRealBase (fun _ ↦ ℕ → ℝ) := ⟨CantorRealBase.base⟩

/-- Partial product `P_β(n) = ∏_{i < n} β_i` (`P_β(0) = 1`, `P_β(n + 1) = ∏_{i ≤ n} β_i`). -/
def partialProd (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, β.base i

/-- Definitional unfolding of `partialProd`. -/
theorem partialProd_def (n : ℕ) : β.partialProd n = ∏ i ∈ Finset.range n, β.base i := by rfl

@[simp, grind =]
theorem partialProd_zero : β.partialProd 0 = 1 := by simp [partialProd]

@[simp, grind =]
theorem partialProd_succ (n : ℕ) : β.partialProd (n + 1) = β.partialProd n * β.base n := by
  simp [partialProd, Finset.prod_range_succ]

/-- Every base entry is strictly positive. -/
theorem base_pos (n : ℕ) : 0 < β.base n := zero_lt_one.trans (β.one_lt n)

/-- Every partial product is at least `1`. -/
theorem one_le_partialProd (n : ℕ) : 1 ≤ β.partialProd n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialProd_succ]
    exact one_le_mul_of_one_le_of_one_le ih (β.one_lt n).le

/-- Every partial product is strictly positive. -/
theorem partialProd_pos (n : ℕ) : 0 < β.partialProd n :=
  zero_lt_one.trans_le (β.one_le_partialProd n)

/-- Partial products are strictly increasing. -/
theorem partialProd_strictMono : StrictMono β.partialProd :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [partialProd_succ]
    exact lt_mul_of_one_lt_right (β.partialProd_pos n) (β.one_lt n)

/-- Reciprocals of partial products tend to `0`. -/
theorem tendsto_inv_partialProd : Tendsto (fun n ↦ (β.partialProd n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp β.tendsto_prod

/-- The `n`-th shifted Cantor base `β^{(n)} = (β_{n + k})_{k ∈ ℕ}`. -/
def shift (n : ℕ) : CantorRealBase where
  base k := β.base (n + k)
  one_lt k := β.one_lt (n + k)
  tendsto_prod := by
    have hmul : ∀ N : ℕ,
        ∏ i ∈ Finset.range (n + N), β.base i =
          β.partialProd n * ∏ i ∈ Finset.range N, β.base (n + i) := by
      intro N
      induction N with
      | zero => simp [partialProd]
      | succ N ih =>
        rw [← Nat.add_assoc, Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]
    have hinv : ∀ N : ℕ,
        ∏ i ∈ Finset.range N, β.base (n + i) =
          (β.partialProd n)⁻¹ * ∏ i ∈ Finset.range (n + N), β.base i := by
      intro N
      rw [hmul N, ← mul_assoc, inv_mul_cancel₀ (β.partialProd_pos n).ne', one_mul]
    simp_rw [hinv]
    have ht : Tendsto (fun N ↦ ∏ i ∈ Finset.range (n + N), β.base i) atTop atTop := by
      have hcomp := β.tendsto_prod.comp (tendsto_add_atTop_nat n)
      refine hcomp.congr fun N ↦ ?_
      simp [Nat.add_comm]
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (β.partialProd_pos n)) ht

/-- Definitional unfolding of `shift`. -/
theorem shift_def (n : ℕ) : (β.shift n).base = fun k ↦ β.base (n + k) := by rfl

@[simp, grind =]
theorem shift_base (n k : ℕ) : (β.shift n).base k = β.base (n + k) := by rfl

@[simp, grind =]
theorem shift_zero : β.shift 0 = β := by
  ext k; simp

@[simp, grind =]
theorem shift_shift (m n : ℕ) : (β.shift m).shift n = β.shift (m + n) := by
  ext k; simp [Nat.add_assoc]

/-- Multiplicativity of partial products under shifting: `P_β(n + k) = P_β(n) * P_{β^{(n)}}(k)`. -/
theorem partialProd_add (n k : ℕ) :
    β.partialProd (n + k) = β.partialProd n * (β.shift n).partialProd k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, partialProd_succ, partialProd_succ, ih, mul_assoc, shift_base]

/-- Splitting a partial product at `1`: `P_β(k + 1) = β_0 * P_{β^{(1)}}(k)`. -/
theorem partialProd_succ_eq_mul_shift (k : ℕ) :
    β.partialProd (k + 1) = β.base 0 * (β.shift 1).partialProd k := by
  have h := β.partialProd_add 1 k
  rw [Nat.add_comm] at h
  simpa using h

/-- A Cantor real base `β` is an **alternate base** of length `p ≥ 1` if it is `p`-periodic. -/
def IsAlternate (p : ℕ) : Prop :=
  0 < p ∧ ∀ n : ℕ, β.base (n + p) = β.base n

/-- Definitional unfolding of `IsAlternate`. -/
theorem isAlternate_def (p : ℕ) :
    β.IsAlternate p = (0 < p ∧ ∀ n : ℕ, β.base (n + p) = β.base n) := by rfl

@[grind =]
theorem isAlternate_iff (p : ℕ) :
    β.IsAlternate p ↔ 0 < p ∧ ∀ n : ℕ, β.base (n + p) = β.base n := Iff.rfl

/-- An alternate base of length `p` satisfies `β_{n + k * p} = β_n`. -/
theorem IsAlternate.base_add_mul {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (n k : ℕ) :
    β.base (n + k * p) = β.base n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hβ.2, ih]

/-- An alternate base of length `p` satisfies `β_n = β_{n % p}`. -/
theorem IsAlternate.base_mod {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (n : ℕ) :
    β.base (n % p) = β.base n := by
  have h := hβ.base_add_mul (n % p) (n / p)
  rw [mul_comm, Nat.mod_add_div] at h
  exact h.symm

/-- Shifting an alternate base of length `p` depends only on the shift modulo `p`. -/
theorem IsAlternate.shift_mod {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (n : ℕ) :
    β.shift (n % p) = β.shift n := by
  ext k
  simp only [shift_base]
  rw [← hβ.base_mod (n % p + k), ← hβ.base_mod (n + k), Nat.mod_add_mod]

/-- Shifting an alternate base of length `p` preserves `IsAlternate p`. -/
theorem IsAlternate.shift {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (n : ℕ) :
    (β.shift n).IsAlternate p :=
  ⟨hβ.1, fun k ↦ by simpa [Nat.add_assoc] using hβ.2 (n + k)⟩

/-- Construct a `CantorRealBase` from a sequence with a uniform lower bound `c > 1`. -/
def ofLowerBound (f : ℕ → ℝ) (c : ℝ) (hc : 1 < c) (hf : ∀ n, c ≤ f n) : CantorRealBase where
  base := f
  one_lt n := hc.trans_le (hf n)
  tendsto_prod := by
    have hle : ∀ N : ℕ, c ^ N ≤ ∏ i ∈ Finset.range N, f i := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hf N) (by linarith)
          (le_trans (pow_nonneg (by linarith) N) ih)
    exact tendsto_atTop_mono hle (tendsto_pow_atTop_atTop_of_one_lt hc)

@[simp, grind =]
theorem ofLowerBound_base (f : ℕ → ℝ) (c : ℝ) (hc : 1 < c) (hf : ∀ n, c ≤ f n) (n : ℕ) :
    (ofLowerBound f c hc hf).base n = f n := by rfl

/-- Construct a `CantorRealBase` from a sequence taking finitely many values all `> 1`. -/
noncomputable def ofFiniteRange (f : ℕ → ℝ) (h1 : ∀ n, 1 < f n)
    (hfin : (Set.range f).Finite) : CantorRealBase where
  base := f
  one_lt := h1
  tendsto_prod := by
    have hne : hfin.toFinset.Nonempty := ⟨f 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
    let c : ℝ := hfin.toFinset.min' hne
    have hc_mem : c ∈ hfin.toFinset := Finset.min'_mem _ hne
    obtain ⟨n₀, hn₀⟩ := hfin.mem_toFinset.mp hc_mem
    have hc : 1 < c := by rw [← hn₀]; exact h1 n₀
    have hle : ∀ n, c ≤ f n := fun n ↦
      Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨n, rfl⟩)
    exact (ofLowerBound f c hc hle).tendsto_prod

@[simp, grind =]
theorem ofFiniteRange_base (f : ℕ → ℝ) (h1 : ∀ n, 1 < f n)
    (hfin : (Set.range f).Finite) (n : ℕ) :
    (ofFiniteRange f h1 hfin).base n = f n := by rfl

end Basic

/-! ### Digit bounds, digit box, valuation, and maximal value `x_β` -/

section Valuation

variable (β : CantorRealBase)

/-- Canonical maximum digit `⌈β_n⌉ - 1 ∈ ℕ` at position `n`. -/
noncomputable def digitBound (n : ℕ) : ℕ := ⌈β.base n⌉₊ - 1

/-- Definitional unfolding of `digitBound`. -/
theorem digitBound_def (n : ℕ) : β.digitBound n = ⌈β.base n⌉₊ - 1 := by rfl

/-- Since `1 < β_n`, we have `2 ≤ ⌈β_n⌉₊`. -/
theorem two_le_ceil_base (n : ℕ) : 2 ≤ ⌈β.base n⌉₊ := by
  have h1 : 1 < ⌈β.base n⌉₊ := Nat.lt_ceil.mpr (by simpa using β.one_lt n)
  omega

/-- Every canonical digit bound is at least `1`. -/
theorem one_le_digitBound (n : ℕ) : 1 ≤ β.digitBound n := by
  have := β.two_le_ceil_base n
  rw [digitBound_def]
  omega

/-- Casting `digitBound n` to `ℝ` equals `(⌈β_n⌉₊ : ℝ) - 1`. -/
theorem digitBound_cast (n : ℕ) :
    (β.digitBound n : ℝ) = (⌈β.base n⌉₊ : ℝ) - 1 := by
  have h2 := β.two_le_ceil_base n
  rw [digitBound_def, Nat.cast_sub (by omega : 1 ≤ ⌈β.base n⌉₊), Nat.cast_one]

/-- `β_n - 1 ≤ digitBound n`. -/
theorem base_sub_one_le_digitBound (n : ℕ) : β.base n - 1 ≤ (β.digitBound n : ℝ) := by
  rw [digitBound_cast]
  linarith [Nat.le_ceil (β.base n)]

/-- `digitBound n < β_n`. -/
theorem digitBound_lt_base (n : ℕ) : (β.digitBound n : ℝ) < β.base n := by
  rw [digitBound_cast]
  have h := Nat.ceil_lt_add_one (β.base_pos n).le
  linarith

/-- `digitBound n = β_n - 1` iff `β_n` is a natural number (necessarily `≥ 2`). -/
theorem digitBound_eq_base_sub_one_iff (n : ℕ) :
    (β.digitBound n : ℝ) = β.base n - 1 ↔ ∃ m : ℕ, 2 ≤ m ∧ β.base n = (m : ℝ) := by
  rw [digitBound_cast]
  constructor
  · intro h
    refine ⟨⌈β.base n⌉₊, β.two_le_ceil_base n, ?_⟩
    linarith
  · rintro ⟨m, _, hm⟩
    rw [hm, Nat.ceil_natCast]

@[simp, grind =]
theorem shift_digitBound (m n : ℕ) : (β.shift m).digitBound n = β.digitBound (m + n) := by rfl

/-- Membership of an infinite word `a : ℕ → ℕ` in the canonical digit box
`∏_{n ∈ ℕ} {0, ..., ⌈β_n⌉ - 1}`. -/
def inDigitBox (a : ℕ → ℕ) : Prop := ∀ n : ℕ, a n ≤ β.digitBound n

/-- Definitional unfolding of `inDigitBox`. -/
theorem inDigitBox_def (a : ℕ → ℕ) : β.inDigitBox a = ∀ n : ℕ, a n ≤ β.digitBound n := by rfl

@[grind =]
theorem inDigitBox_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.inDigitBox a ↔ ∀ n : ℕ, a n ≤ β.digitBound n := Iff.rfl

/-- The `n`-th term `a_n / ∏_{i ≤ n} β_i` in the `β`-valuation series. -/
noncomputable def valTerm (a : ℕ → ℕ) (n : ℕ) : ℝ := (a n : ℝ) / β.partialProd (n + 1)

/-- Definitional unfolding of `valTerm`. -/
theorem valTerm_def (a : ℕ → ℕ) (n : ℕ) :
    β.valTerm a n = (a n : ℝ) / β.partialProd (n + 1) := by rfl

theorem valTerm_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ β.valTerm a n :=
  div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos (n + 1)).le

/-- The `β`-valuation `val_β(a) = ∑' n, a_n / ∏_{i ≤ n} β_i`. -/
noncomputable def val (a : ℕ → ℕ) : ℝ := ∑' n : ℕ, β.valTerm a n

/-- Definitional unfolding of `val`. -/
theorem val_def (a : ℕ → ℕ) : β.val a = ∑' n : ℕ, β.valTerm a n := by rfl

/-- Summability predicate for the `β`-valuation series of `a : ℕ → ℕ`. -/
def IsValSummable (a : ℕ → ℕ) : Prop := Summable (β.valTerm a)

/-- Definitional unfolding of `IsValSummable`. -/
theorem isValSummable_def (a : ℕ → ℕ) : β.IsValSummable a = Summable (β.valTerm a) := by rfl

@[simp, grind =]
theorem isValSummable_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.IsValSummable a ↔ Summable (β.valTerm a) := Iff.rfl

/-- `valTerm` is nonnegative, so `val` is nonnegative. -/
theorem val_nonneg (a : ℕ → ℕ) : 0 ≤ β.val a :=
  tsum_nonneg (β.valTerm_nonneg a)

/-- The `n`-th maximal-value term `(⌈β_n⌉ - 1) / ∏_{i ≤ n} β_i`. -/
noncomputable def maxValTerm (n : ℕ) : ℝ := β.valTerm β.digitBound n

/-- Definitional unfolding of `maxValTerm`. -/
theorem maxValTerm_def (n : ℕ) : β.maxValTerm n = β.valTerm β.digitBound n := by rfl

/-- The maximal representable value `x_β = ∑' n, (⌈β_n⌉ - 1) / ∏_{i ≤ n} β_i`. -/
noncomputable def maxVal : ℝ := β.val β.digitBound

/-- Definitional unfolding of `maxVal`. -/
theorem maxVal_def : β.maxVal = β.val β.digitBound := by rfl

/-- Predicate stating that `x_β < +∞` (i.e., the series defining `x_β` converges). -/
def HasFiniteMaxVal : Prop := β.IsValSummable β.digitBound

/-- Definitional unfolding of `HasFiniteMaxVal`. -/
theorem hasFiniteMaxVal_def : β.HasFiniteMaxVal = β.IsValSummable β.digitBound := by rfl

@[simp, grind =]
theorem hasFiniteMaxVal_iff {β : CantorRealBase} :
    β.HasFiniteMaxVal ↔ Summable (β.valTerm β.digitBound) := Iff.rfl

/-- Shifting preserves membership in the canonical digit box. -/
theorem inDigitBox_shift {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : β.inDigitBox a) (n : ℕ) :
    (β.shift n).inDigitBox (SymbolicDynamics.FullShift.shift n a) := fun k ↦ by
  simpa using ha (n + k)

/-- Relating `valTerm` of a shifted word to the original `valTerm`. -/
theorem valTerm_shift (a : ℕ → ℕ) (n k : ℕ) :
    β.valTerm a (n + k) =
      (β.partialProd n)⁻¹ * (β.shift n).valTerm (SymbolicDynamics.FullShift.shift n a) k := by
  rw [valTerm_def, valTerm_def, SymbolicDynamics.FullShift.shift_apply, Nat.add_assoc,
    partialProd_add]
  have h1 : β.partialProd n ≠ 0 := (β.partialProd_pos n).ne'
  have h2 : (β.shift n).partialProd (k + 1) ≠ 0 := ((β.shift n).partialProd_pos (k + 1)).ne'
  field_simp

/-- Summability of `val_β(a)` is invariant under shifting by `n`. -/
theorem isValSummable_shift_iff {β : CantorRealBase} {a : ℕ → ℕ} (n : ℕ) :
    (β.shift n).IsValSummable (SymbolicDynamics.FullShift.shift n a) ↔ β.IsValSummable a := by
  rw [isValSummable_iff, isValSummable_iff, ← summable_nat_add_iff (f := β.valTerm a) n]
  have hfun : (fun k ↦ β.valTerm a (k + n)) =
      fun k ↦ (β.partialProd n)⁻¹ *
        (β.shift n).valTerm (SymbolicDynamics.FullShift.shift n a) k := by
    ext k; rw [Nat.add_comm, β.valTerm_shift a n k]
  rw [hfun]
  exact (summable_mul_left_iff (inv_ne_zero (β.partialProd_pos n).ne')).symm

/-- Splitting `val_β(a)` into its first `n` terms and the shifted tail. -/
theorem val_eq_sum_add_shift {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : β.IsValSummable a) (n : ℕ) :
    β.val a = (∑ k ∈ Finset.range n, β.valTerm a k) +
      (β.partialProd n)⁻¹ * (β.shift n).val (SymbolicDynamics.FullShift.shift n a) := by
  rw [val_def, ← ha.sum_add_tsum_nat_add n]
  congr 1
  have hfun : (fun k ↦ β.valTerm a (k + n)) =
      fun k ↦ (β.partialProd n)⁻¹ *
        (β.shift n).valTerm (SymbolicDynamics.FullShift.shift n a) k := by
    ext k; rw [Nat.add_comm, β.valTerm_shift a n k]
  rw [hfun, tsum_mul_left, val_def]

/-- `HasFiniteMaxVal` is invariant under shifting by `n`. -/
theorem hasFiniteMaxVal_shift_iff {β : CantorRealBase} (n : ℕ) :
    (β.shift n).HasFiniteMaxVal ↔ β.HasFiniteMaxVal := by
  have heq : SymbolicDynamics.FullShift.shift n β.digitBound = (β.shift n).digitBound := by
    ext k; simp
  rw [HasFiniteMaxVal, ← heq, isValSummable_shift_iff, hasFiniteMaxVal_def]

/-- If `x_β < +∞` and `a` lies in the canonical digit box, then `val_β(a)` converges. -/
theorem HasFiniteMaxVal.isValSummable_of_inDigitBox {β : CantorRealBase}
    (hβ : β.HasFiniteMaxVal) {a : ℕ → ℕ} (ha : β.inDigitBox a) : β.IsValSummable a := by
  refine Summable.of_nonneg_of_le (β.valTerm_nonneg a) (fun n ↦ ?_) hβ
  rw [valTerm_def, valTerm_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha n) (β.partialProd_pos (n + 1)).le

/-- If `x_β < +∞` and `a` lies in the canonical digit box, then `val_β(a) ≤ x_β`. -/
theorem HasFiniteMaxVal.val_le_maxVal {β : CantorRealBase}
    (hβ : β.HasFiniteMaxVal) {a : ℕ → ℕ} (ha : β.inDigitBox a) : β.val a ≤ β.maxVal := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (hβ.isValSummable_of_inDigitBox ha) hβ
  rw [valTerm_def, valTerm_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha n) (β.partialProd_pos (n + 1)).le

/-- One-step recurrence for `x_β`: `x_{β^{(n)}} = (x_{β^{(n+1)}} + ⌈β_n⌉ - 1) / β_n`. -/
theorem maxVal_shift_eq_div {β : CantorRealBase} (hβ : β.HasFiniteMaxVal) (n : ℕ) :
    (β.shift n).maxVal = ((β.shift (n + 1)).maxVal + (β.digitBound n : ℝ)) / β.base n := by
  have hfn : (β.shift n).HasFiniteMaxVal := (hasFiniteMaxVal_shift_iff n).mpr hβ
  have h1 := val_eq_sum_add_shift hfn 1
  have hshift : ((β.shift n).shift 1) = β.shift (n + 1) := by simp
  have hword : SymbolicDynamics.FullShift.shift 1 (β.shift n).digitBound =
      (β.shift (n + 1)).digitBound := by
    ext k; simp [Nat.add_assoc]
  rw [maxVal_def, h1, Finset.sum_range_one, valTerm_def, hshift, hword]
  simp only [partialProd_succ, partialProd_zero, one_mul, shift_base, Nat.add_zero,
    shift_digitBound, ← maxVal_def]
  have hb : β.base n ≠ 0 := (β.base_pos n).ne'
  field_simp
  ring

/-- `n = 0` specialization: `x_β = (x_{β^{(1)}} + ⌈β_0⌉ - 1) / β_0`. -/
theorem maxVal_eq_div {β : CantorRealBase} (hβ : β.HasFiniteMaxVal) :
    β.maxVal = ((β.shift 1).maxVal + (β.digitBound 0 : ℝ)) / β.base 0 := by
  simpa using maxVal_shift_eq_div hβ 0

/-- Telescoping lower bound: `∑_{k < N} (β_k - 1) / P_β(k+1) = 1 - 1 / P_β(N)`. -/
theorem sum_base_sub_one_div_partialProd (N : ℕ) :
    ∑ k ∈ Finset.range N, (β.base k - 1) / β.partialProd (k + 1) = 1 - (β.partialProd N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, partialProd_succ]
    have h1 : β.partialProd N ≠ 0 := (β.partialProd_pos N).ne'
    have h2 : β.base N ≠ 0 := (β.base_pos N).ne'
    field_simp
    ring

/-- The telescoping series `∑_k (β_k - 1) / P_β(k+1)` has sum `1`. -/
theorem hasSum_base_sub_one_div_partialProd :
    HasSum (fun k ↦ (β.base k - 1) / β.partialProd (k + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ div_nonneg (by linarith [β.one_lt k])
    (β.partialProd_pos (k + 1)).le)]
  simp_rw [β.sum_base_sub_one_div_partialProd]
  simpa using tendsto_const_nhds.sub β.tendsto_inv_partialProd

/-- Whenever `x_β < +∞`, we have `1 ≤ x_β`. -/
theorem one_le_maxVal {β : CantorRealBase} (hβ : β.HasFiniteMaxVal) : 1 ≤ β.maxVal := by
  rw [← β.hasSum_base_sub_one_div_partialProd.tsum_eq, maxVal_def, val_def]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) β.hasSum_base_sub_one_div_partialProd.summable hβ
  rw [valTerm_def]
  exact div_le_div_of_nonneg_right (β.base_sub_one_le_digitBound k) (β.partialProd_pos (k + 1)).le

/-- `x_β = 1` if and only if every `β_n` is an integer `≥ 2`. -/
theorem maxVal_eq_one_iff {β : CantorRealBase} (hβ : β.HasFiniteMaxVal) :
    β.maxVal = 1 ↔ ∀ n : ℕ, ∃ m : ℕ, 2 ≤ m ∧ β.base n = (m : ℝ) := by
  have hhs := β.hasSum_base_sub_one_div_partialProd
  have hle : ∀ k, (β.base k - 1) / β.partialProd (k + 1) ≤ β.valTerm β.digitBound k := fun k ↦
    div_le_div_of_nonneg_right (β.base_sub_one_le_digitBound k) (β.partialProd_pos (k + 1)).le
  constructor
  · intro h1 n
    rw [← digitBound_eq_base_sub_one_iff]
    by_contra hne
    have hlt : (β.base n - 1) / β.partialProd (n + 1) < β.valTerm β.digitBound n := by
      rw [valTerm_def]
      refine div_lt_div_of_pos_right ?_ (β.partialProd_pos (n + 1))
      exact lt_of_le_of_ne (β.base_sub_one_le_digitBound n) (Ne.symm hne)
    have hstrict : (1 : ℝ) < β.maxVal := by
      rw [← hhs.tsum_eq, maxVal_def, val_def]
      exact hhs.summable.tsum_lt_tsum hle hlt hβ
    linarith
  · intro hint
    have heq : ∀ k, β.valTerm β.digitBound k = (β.base k - 1) / β.partialProd (k + 1) := fun k ↦ by
      rw [valTerm_def, (β.digitBound_eq_base_sub_one_iff k).mpr (hint k)]
    rw [maxVal_def, val_def]
    simp_rw [heq]
    exact hhs.tsum_eq

/-- If `β` has a lower bound `c > 1` and bounded `digitBound`, then `x_β < +∞`. -/
theorem hasFiniteMaxVal_of_bounded {β : CantorRealBase} {c : ℝ} (hc : 1 < c)
    (hlo : ∀ n, c ≤ β.base n) {M : ℕ} (hhi : ∀ n, β.digitBound n ≤ M) : β.HasFiniteMaxVal := by
  have hgeom : Summable (fun n : ℕ ↦ (M : ℝ) * (c⁻¹) ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ ↦ (c⁻¹) ^ n) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hc)
    have h2 : Summable (fun n : ℕ ↦ (c⁻¹) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.mul_left (M : ℝ)
  refine Summable.of_nonneg_of_le (β.valTerm_nonneg β.digitBound) (fun n ↦ ?_) hgeom
  rw [valTerm_def]
  have hprod : c ^ (n + 1) ≤ β.partialProd (n + 1) := by
    have hstep : ∀ k : ℕ, c ^ k ≤ β.partialProd k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, partialProd_succ]
        exact mul_le_mul ih (hlo k) (by linarith) (β.partialProd_pos k).le
    exact hstep (n + 1)
  have hdiv : (β.digitBound n : ℝ) / β.partialProd (n + 1) ≤ (M : ℝ) / c ^ (n + 1) := by
    calc (β.digitBound n : ℝ) / β.partialProd (n + 1)
        ≤ (M : ℝ) / β.partialProd (n + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hhi n) (β.partialProd_pos (n + 1)).le
      _ ≤ (M : ℝ) / c ^ (n + 1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) (pow_pos (by linarith) _) hprod
  simpa [div_eq_mul_inv, inv_pow] using hdiv

/-- Every Cantor base taking only finitely many values has `x_β < +∞`. -/
theorem hasFiniteMaxVal_of_finite_range {β : CantorRealBase}
    (hfin : (Set.range β.base).Finite) : β.HasFiniteMaxVal := by
  have hne : hfin.toFinset.Nonempty := ⟨β.base 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  let c : ℝ := hfin.toFinset.min' hne
  obtain ⟨n₀, hn₀⟩ := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hc : 1 < c := by change 1 < hfin.toFinset.min' hne; rw [← hn₀]; exact β.one_lt n₀
  have hlo : ∀ n, c ≤ β.base n := fun n ↦
    Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨n, rfl⟩)
  let B : ℝ := hfin.toFinset.max' hne
  have hB : ∀ n, β.base n ≤ B := fun n ↦
    Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨n, rfl⟩)
  refine hasFiniteMaxVal_of_bounded hc hlo (M := ⌈B⌉₊) fun n ↦ ?_
  calc β.digitBound n ≤ ⌈β.base n⌉₊ := Nat.sub_le _ _
    _ ≤ ⌈B⌉₊ := Nat.ceil_mono (hB n)

/-- Every alternate base takes finitely many values, hence has `x_β < +∞`. -/
theorem IsAlternate.hasFiniteMaxVal {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) : β.HasFiniteMaxVal := by
  refine hasFiniteMaxVal_of_finite_range ?_
  refine ((Finset.range p).finite_toSet.image β.base).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n % p, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt n hβ.1)), hβ.base_mod n⟩

end Valuation

/-! ### Lexicographic order and word predicates on `ℕ → ℕ` -/

section Words

/-- An infinite word `a : ℕ → ℕ` is **finite** if it ends with infinitely many zeros. -/
def IsFiniteWord (a : ℕ → ℕ) : Prop := ∃ N : ℕ, ∀ n ≥ N, a n = 0

/-- Definitional unfolding of `IsFiniteWord`. -/
theorem isFiniteWord_def (a : ℕ → ℕ) : IsFiniteWord a = ∃ N : ℕ, ∀ n ≥ N, a n = 0 := by rfl

@[grind =]
theorem isFiniteWord_iff {a : ℕ → ℕ} : IsFiniteWord a ↔ ∃ N : ℕ, ∀ n ≥ N, a n = 0 := Iff.rfl

/-- An infinite word `a : ℕ → ℕ` is **infinite** (has infinitely many nonzero digits) if it is not
finite. -/
def IsInfiniteWord (a : ℕ → ℕ) : Prop := ∀ N : ℕ, ∃ n ≥ N, a n ≠ 0

/-- Definitional unfolding of `IsInfiniteWord`. -/
theorem isInfiniteWord_def (a : ℕ → ℕ) : IsInfiniteWord a = ∀ N : ℕ, ∃ n ≥ N, a n ≠ 0 := by rfl

@[grind =]
theorem isInfiniteWord_iff {a : ℕ → ℕ} : IsInfiniteWord a ↔ ∀ N : ℕ, ∃ n ≥ N, a n ≠ 0 := Iff.rfl

theorem isInfiniteWord_iff_not_isFiniteWord {a : ℕ → ℕ} :
    IsInfiniteWord a ↔ ¬ IsFiniteWord a := by
  simp [IsInfiniteWord, IsFiniteWord]

/-- A finite word `a` has **finite length `n`** if `a k = 0` for all `k ≥ n` and either `n = 0`
or `a (n - 1) ≠ 0`. -/
def HasFiniteLength (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k ≥ n, a k = 0) ∧ (n = 0 ∨ a (n - 1) ≠ 0)

/-- Definitional unfolding of `HasFiniteLength`. -/
theorem hasFiniteLength_def (a : ℕ → ℕ) (n : ℕ) :
    HasFiniteLength a n = ((∀ k ≥ n, a k = 0) ∧ (n = 0 ∨ a (n - 1) ≠ 0)) := by rfl

@[grind =]
theorem hasFiniteLength_iff {a : ℕ → ℕ} {n : ℕ} :
    HasFiniteLength a n ↔ (∀ k ≥ n, a k = 0) ∧ (n = 0 ∨ a (n - 1) ≠ 0) := Iff.rfl

/-- Any eventually periodic word admits a positive period divisible by any given `p ≥ 1`. -/
theorem exists_period_mul_of_isEventuallyPeriodic {A : Type*} {a : ℕ → A}
    (ha : SymbolicDynamics.FullShift.IsEventuallyPeriodic a) {p : ℕ} (hp : 0 < p) :
    ∃ m n : ℕ, 0 < n ∧ p ∣ n ∧ ∀ k ≥ m, a (k + n) = a k := by
  rcases ha with ⟨n, hn, m, hper⟩
  refine ⟨m, p * n, Nat.mul_pos hp hn, dvd_mul_right p n, fun k hk ↦ ?_⟩
  have hmul : ∀ r : ℕ, a (k + r * n) = a k := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  exact hmul p

/-- If `a` is not eventually periodic, then all shifts `SymbolicDynamics.FullShift.shift m a`
(`m ∈ ℕ`) are pairwise distinct. -/
theorem shift_injective_of_not_isEventuallyPeriodic {A : Type*} {a : ℕ → A}
    (ha : ¬ SymbolicDynamics.FullShift.IsEventuallyPeriodic a) {m n : ℕ} (hmn : m ≠ n) :
    SymbolicDynamics.FullShift.shift m a ≠ SymbolicDynamics.FullShift.shift n a := by
  intro heq
  apply ha
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm heq.symm (by omega)
  refine ⟨n - m, by omega, m, fun k hk ↦ ?_⟩
  have h := congrFun heq (k - m)
  simp only [SymbolicDynamics.FullShift.shift_apply] at h
  have h1 : m + (k - m) = k := by omega
  have h2 : n + (k - m) = k + (n - m) := by omega
  rw [h1, h2] at h
  exact h.symm

end Words

end CantorRealBase

end PaperLib
