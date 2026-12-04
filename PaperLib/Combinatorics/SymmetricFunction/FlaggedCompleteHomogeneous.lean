module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Flagged Complete Homogeneous Weights and Recurrences

This module defines generalized skew and straight-shape complete homogeneous weights
`SymmetricFunction.skewGenH` and `SymmetricFunction.genH`, the positive-support truncation
`SymmetricFunction.posSupportFun`, and the double-alphabet flagged complete homogeneous weight
`SymmetricFunction.flagH x y a c b`, together with boundary values, explicit sum expansions, and the
five fundamental recurrences for `flagH` over any commutative ring `R`.

## Main declarations

- `SymmetricFunction.skewGenH`, `SymmetricFunction.skewGenH_def`,
  `SymmetricFunction.skewGenH_of_lt`, `SymmetricFunction.skewGenH_self`,
  `SymmetricFunction.skewGenH_eq_zero_of_le_of_lt`: generalized skew complete homogeneous weight
  over bounded weakly increasing sequences and its boundary identities.
- `SymmetricFunction.genH`, `SymmetricFunction.genH_def`, `SymmetricFunction.genH_of_neg`,
  `SymmetricFunction.genH_zero`, `SymmetricFunction.genH_zero_bound_of_pos`: generalized
  straight-shape complete homogeneous weight and boundary identities.
- `SymmetricFunction.posSupportFun`, `SymmetricFunction.posSupportFun_def`,
  `SymmetricFunction.posSupportFun_of_pos`, `SymmetricFunction.posSupportFun_of_nonpos`,
  `SymmetricFunction.posSupportFun_eq_self`: positive-support truncation `k ↦ if 0 < k then f k
  else 0`.
- `SymmetricFunction.flagH`, `SymmetricFunction.flagH_def`, `SymmetricFunction.flagH_eq_sum`,
  `SymmetricFunction.flagH_of_neg`, `SymmetricFunction.flagH_zero`,
  `SymmetricFunction.flagH_zero_bound_of_pos`: double-alphabet flagged complete homogeneous weight
  and its sum and boundary characterizations.
- `SymmetricFunction.flagH_one`, `SymmetricFunction.flagH_succ_bound`,
  `SymmetricFunction.flagH_sub_pred_shift`, `SymmetricFunction.flagH_pred_bound`,
  `SymmetricFunction.flagH_succ_shift`: degree-`1` expansion, flag-increment/decrement recurrences,
  and content-shift recurrences for `flagH`.
-/

public section

namespace SymmetricFunction

open Finset

/-! ### Bounded monotone sequence equivalences and generalized `h`-weights -/

/-- `Fintype` instance for bounded monotone sequences `Fin m → ℕ` in `[a, b)`. -/
scoped instance instFintypeBoundedMonoSeq (m a b : ℕ) :
    Fintype {f : Fin m → ℕ // Monotone f ∧ ∀ k, a ≤ f k ∧ f k < b} :=
  Fintype.ofEquiv {g : Fin m → Fin b // Monotone g ∧ ∀ k, a ≤ (g k : ℕ)}
    { toFun := fun g ↦ ⟨fun k ↦ (g.1 k : ℕ), fun _ _ hij ↦ g.2.1 hij,
        fun k ↦ ⟨g.2.2 k, (g.1 k).isLt⟩⟩
      invFun := fun f ↦ ⟨fun k ↦ ⟨f.1 k, (f.2.2 k).2⟩, fun _ _ hij ↦ f.2.1 hij,
        fun k ↦ (f.2.2 k).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Fintype` instance for upper-bounded monotone sequences `Fin m → ℕ` in `[0, b)`. -/
scoped instance instFintypeUpperBoundedMonoSeq (m b : ℕ) :
    Fintype {f : Fin m → ℕ // Monotone f ∧ ∀ k, f k < b} :=
  Fintype.ofEquiv {g : Fin m → Fin b // Monotone g}
    { toFun := fun g ↦ ⟨fun k ↦ (g.1 k : ℕ), fun _ _ hij ↦ g.2 hij,
        fun k ↦ (g.1 k).isLt⟩
      invFun := fun f ↦ ⟨fun k ↦ ⟨f.1 k, f.2.2 k⟩, fun _ _ hij ↦ f.2.1 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def zeroLowerBoundedMonoSeqEquiv (m b : ℕ) :
    {f : Fin m → ℕ // Monotone f ∧ ∀ k, 0 ≤ f k ∧ f k < b} ≃
      {f : Fin m → ℕ // Monotone f ∧ ∀ k, f k < b} where
  toFun f := ⟨f.1, f.2.1, fun k ↦ (f.2.2 k).2⟩
  invFun f := ⟨f.1, f.2.1, fun k ↦ ⟨Nat.zero_le _, f.2.2 k⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Generalized skew complete homogeneous weight `skewGenH u a b r q d`: when `r ≤ q`, sums
`∏ k : Fin (q - r).toNat, u (f.1 k : ℤ) (r + (k : ℤ) - d)` over all weakly increasing sequences
`f : Fin (q - r).toNat → ℕ` bounded by `a ≤ f k < b`, and returns `0` when `q < r`. -/
@[expose]
def skewGenH {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (a b : ℕ) (r q d : ℤ) : R :=
  if r ≤ q then
    ∑ f : {f : Fin (q - r).toNat → ℕ // Monotone f ∧ ∀ k, a ≤ f k ∧ f k < b},
      ∏ k : Fin (q - r).toNat, u (f.1 k : ℤ) (r + (k : ℤ) - d)
  else 0

/-- Definitional formula for `SymmetricFunction.skewGenH`. -/
theorem skewGenH_def {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (a b : ℕ) (r q d : ℤ) :
    skewGenH u a b r q d =
      if r ≤ q then
        ∑ f : {f : Fin (q - r).toNat → ℕ // Monotone f ∧ ∀ k, a ≤ f k ∧ f k < b},
          ∏ k : Fin (q - r).toNat, u (f.1 k : ℤ) (r + (k : ℤ) - d)
      else 0 :=
  rfl

/-- When the upper interval endpoint `q` is strictly below `r`, `skewGenH u a b r q d` vanishes. -/
@[simp, grind =]
theorem skewGenH_of_lt {R : Type*} [CommSemiring R] {u : ℤ → ℤ → R} {a b : ℕ}
    {r q d : ℤ} (h : q < r) : skewGenH u a b r q d = 0 :=
  ite_eq_right (fun hrq ↦ absurd h (not_lt.mpr hrq))

/-- On the empty interval `[r, r)`, `skewGenH u a b r r d` equals `1`. -/
@[simp, grind =]
theorem skewGenH_self {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (a b : ℕ) (r d : ℤ) :
    skewGenH u a b r r d = 1 := by
  rw [skewGenH_def, ite_eq_left (le_refl r)]
  have hzero : (r - r).toNat = 0 := by omega
  have hempty : IsEmpty (Fin (r - r).toNat) := ⟨fun k ↦ by have := k.isLt; omega⟩
  let x₀ : {f : Fin (r - r).toNat → ℕ // Monotone f ∧ ∀ k, a ≤ f k ∧ f k < b} :=
    ⟨fun k ↦ (hempty.false k).elim,
      fun k ↦ (hempty.false k).elim,
      fun k ↦ (hempty.false k).elim⟩
  have huniv : (Finset.univ : Finset
      {f : Fin (r - r).toNat → ℕ // Monotone f ∧ ∀ k, a ≤ f k ∧ f k < b}) = {x₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ x₀, fun f _ ↦ Subtype.ext (funext fun k ↦ (hempty.false k).elim)⟩
  rw [huniv, Finset.sum_singleton]
  exact Finset.prod_eq_one fun k _ ↦ (hempty.false k).elim

/-- When `b ≤ a` and `r < q`, there are no bounded sequences of length `(q - r).toNat > 0`, so
`skewGenH u a b r q d = 0`. -/
theorem skewGenH_eq_zero_of_le_of_lt {R : Type*} [CommSemiring R] {u : ℤ → ℤ → R}
    {a b : ℕ} {r q d : ℤ} (hab : b ≤ a) (hrq : r < q) : skewGenH u a b r q d = 0 := by
  rw [skewGenH_def, ite_eq_left hrq.le]
  have hpos : 0 < (q - r).toNat := by omega
  exact Finset.sum_eq_zero fun f _ ↦ False.elim (by
    obtain ⟨ha, hb⟩ := f.2.2 ⟨0, hpos⟩
    omega)

/-- Generalized straight-shape complete homogeneous weight `genH u b q d := skewGenH u 0 b 0 q d`.
-/
@[expose]
def genH {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (b : ℕ) (q d : ℤ) : R :=
  skewGenH u 0 b 0 q d

/-- Definitional formula for `SymmetricFunction.genH`. -/
theorem genH_def {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (b : ℕ) (q d : ℤ) :
    genH u b q d = skewGenH u 0 b 0 q d :=
  rfl

/-- For negative degree `q < 0`, `genH u b q d` vanishes. -/
@[simp, grind =]
theorem genH_of_neg {R : Type*} [CommSemiring R] {u : ℤ → ℤ → R} {b : ℕ} {q d : ℤ}
    (hq : q < 0) : genH u b q d = 0 :=
  skewGenH_of_lt hq

/-- In degree `0`, `genH u b 0 d` equals `1`. -/
@[simp, grind =]
theorem genH_zero {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (b : ℕ) (d : ℤ) :
    genH u b 0 d = 1 :=
  skewGenH_self u 0 b 0 d

/-- With zero alphabet bound `b = 0` and positive degree `0 < q`, `genH u 0 q d` vanishes. -/
@[simp, grind =]
theorem genH_zero_bound_of_pos {R : Type*} [CommSemiring R] {u : ℤ → ℤ → R} {q d : ℤ}
    (hq : 0 < q) : genH u 0 q d = 0 :=
  skewGenH_eq_zero_of_le_of_lt le_rfl hq

private theorem genH_eq_sum {R : Type*} [CommSemiring R] (u : ℤ → ℤ → R) (b : ℕ)
    {q : ℤ} (hq : 0 ≤ q) (d : ℤ) :
    genH u b q d =
      ∑ f : {f : Fin q.toNat → ℕ // Monotone f ∧ ∀ k, f k < b},
        ∏ k : Fin q.toNat, u (f.1 k : ℤ) ((k : ℤ) - d) := by
  rw [genH_def, skewGenH_def, ite_eq_left hq, sub_zero]
  refine Fintype.sum_equiv (zeroLowerBoundedMonoSeqEquiv q.toNat b) _ _ fun f ↦ ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [zeroLowerBoundedMonoSeqEquiv]

/-- Positive-support truncation of an integer-indexed function `f : ℤ → R`, sending `k > 0` to
`f k` and `k ≤ 0` to `0`. -/
@[expose]
def posSupportFun {R : Type*} [Zero R] (f : ℤ → R) (k : ℤ) : R :=
  if 0 < k then f k else 0

/-- Definitional formula for `SymmetricFunction.posSupportFun`. -/
theorem posSupportFun_def {R : Type*} [Zero R] (f : ℤ → R) (k : ℤ) :
    posSupportFun f k = if 0 < k then f k else 0 :=
  rfl

/-- On strictly positive integers `0 < k`, `posSupportFun f k` equals `f k`. -/
@[simp, grind =]
theorem posSupportFun_of_pos {R : Type*} [Zero R] (f : ℤ → R) {k : ℤ} (hk : 0 < k) :
    posSupportFun f k = f k :=
  ite_eq_left hk

/-- On nonpositive integers `k ≤ 0`, `posSupportFun f k` vanishes. -/
@[simp, grind =]
theorem posSupportFun_of_nonpos {R : Type*} [Zero R] (f : ℤ → R) {k : ℤ} (hk : k ≤ 0) :
    posSupportFun f k = 0 :=
  ite_eq_right (fun h ↦ absurd h (not_lt.mpr hk))

/-- A function vanishing on `k ≤ 0` equals its positive-support truncation `posSupportFun f`. -/
theorem posSupportFun_eq_self {R : Type*} [Zero R] {f : ℤ → R} (hf : ∀ k ≤ 0, f k = 0) :
    posSupportFun f = f := by
  ext k
  by_cases hk : 0 < k
  · exact posSupportFun_of_pos f hk
  · rw [posSupportFun_of_nonpos f (not_lt.mp hk), hf k (not_lt.mp hk)]

/-- Double-alphabet flagged complete homogeneous weight `flagH x y a c b` of degree `a`, content
shift `c`, and row bound `b`. -/
@[expose]
def flagH {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) : R :=
  genH (fun i k ↦ posSupportFun x (i + 1) + posSupportFun y (i + k + 1)) b a (-c)

/-- Definitional formula for `SymmetricFunction.flagH`. -/
theorem flagH_def {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) :
    flagH x y a c b =
      genH (fun i k ↦ posSupportFun x (i + 1) + posSupportFun y (i + k + 1)) b a (-c) :=
  rfl

/-- Explicit sum expansion of `flagH x y a c b` for nonnegative integer degree `0 ≤ a`. -/
theorem flagH_eq_sum {R : Type*} [CommRing R] (x y : ℤ → R) {a : ℤ} (ha : 0 ≤ a)
    (c : ℤ) (b : ℕ) :
    flagH x y a c b =
      ∑ f : {f : Fin a.toNat → ℕ // Monotone f ∧ ∀ k, f k < b},
        ∏ k : Fin a.toNat,
          (posSupportFun x ((f.1 k : ℤ) + 1) +
            posSupportFun y ((f.1 k : ℤ) + (k : ℤ) + c + 1)) := by
  rw [flagH_def, genH_eq_sum _ b ha (-c)]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  ring_nf

/-- For negative degree `a < 0`, `flagH x y a c b` vanishes. -/
@[simp, grind =]
theorem flagH_of_neg {R : Type*} [CommRing R] (x y : ℤ → R) {a : ℤ} (ha : a < 0)
    (c : ℤ) (b : ℕ) : flagH x y a c b = 0 :=
  genH_of_neg ha

/-- In degree `0`, `flagH x y 0 c b` equals `1`. -/
@[simp, grind =]
theorem flagH_zero {R : Type*} [CommRing R] (x y : ℤ → R) (c : ℤ) (b : ℕ) :
    flagH x y 0 c b = 1 :=
  genH_zero _ b (-c)

/-- With zero flag bound `b = 0` and positive degree `0 < a`, `flagH x y a c 0` vanishes. -/
@[simp, grind =]
theorem flagH_zero_bound_of_pos {R : Type*} [CommRing R] (x y : ℤ → R)
    {a : ℤ} (ha : 0 < a) (c : ℤ) : flagH x y a c 0 = 0 :=
  genH_zero_bound_of_pos ha

/-! ### Fundamental recurrences for `flagH` -/

/-- Degree-`1` evaluation of `flagH x y 1 c b` as a sum over `[1, b]` and `[c + 1, c + b]`. -/
theorem flagH_one {R : Type*} [CommRing R] (x y : ℤ → R) (c : ℤ) (b : ℕ) :
    flagH x y 1 c b =
      ∑ i ∈ Finset.Icc (1 : ℤ) b, posSupportFun x i +
        ∑ j ∈ Finset.Icc (c + 1) (c + b), posSupportFun y j := by
  rw [flagH_eq_sum x y (by decide : (0 : ℤ) ≤ 1) c b]
  let e : {f : Fin (1 : ℤ).toNat → ℕ // Monotone f ∧ ∀ k, f k < b} ≃ Fin b :=
    { toFun := fun f ↦ ⟨f.1 ⟨0, by decide⟩, f.2.2 ⟨0, by decide⟩⟩
      invFun := fun m ↦ ⟨fun _ ↦ m.1, fun _ _ _ ↦ le_rfl, fun _ ↦ m.isLt⟩
      left_inv := fun f ↦ Subtype.ext (funext fun k ↦ by
        have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
        rw [hk])
      right_inv := fun m ↦ Fin.ext rfl }
  rw [Fintype.sum_equiv e _ (fun m : Fin b ↦
      posSupportFun x ((m.1 : ℤ) + 1) + posSupportFun y ((m.1 : ℤ) + c + 1)) (fun f ↦ by
    have hprod : ∏ k : Fin 1,
        (posSupportFun x ((f.1 k : ℤ) + 1) +
          posSupportFun y ((f.1 k : ℤ) + (k : ℤ) + c + 1)) =
        posSupportFun x ((f.1 ⟨0, by decide⟩ : ℤ) + 1) +
          posSupportFun y ((f.1 ⟨0, by decide⟩ : ℤ) + c + 1) := by
      rw [Fin.prod_univ_one]
      simp
    exact hprod)]
  rw [Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ posSupportFun x ((m : ℤ) + 1)) b,
    Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ posSupportFun y ((m : ℤ) + c + 1)) b]
  congr 1
  · refine Finset.sum_bij (fun m _ ↦ (m : ℤ) + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨(i - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      rfl
  · refine Finset.sum_bij (fun m _ ↦ c + (m : ℤ) + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨(j - c - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      ring_nf

private def flagHPrefixEquiv (m b : ℕ) :
    {f : {f : Fin (m + 1) → ℕ // Monotone f ∧ ∀ k, f k < b + 1} //
        f.1 (Fin.last m) = b} ≃
      {g : Fin m → ℕ // Monotone g ∧ ∀ k, g k < b + 1} where
  toFun f := ⟨fun k ↦ f.1.1 k.castSucc,
    fun _ _ hij ↦ f.1.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
    fun k ↦ f.1.2.2 k.castSucc⟩
  invFun g := ⟨⟨Fin.snoc g.1 b, by
    intro i j hij
    revert i hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro i _
      rw [Fin.snoc_last]
      refine Fin.lastCases (by simp) (fun i' ↦ ?_) i
      rw [Fin.snoc_castSucc]
      exact Nat.le_of_lt_succ (g.2.2 i')
    · refine Fin.lastCases (fun hij ↦ absurd hij (not_le.mpr (Fin.castSucc_lt_last j')))
        (fun i' hij ↦ ?_)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact g.2.1 (Fin.castSucc_le_castSucc_iff.mp hij),
    fun k ↦ Fin.lastCases (by simp) (fun k' ↦ by simpa using g.2.2 k') k⟩, by simp⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun k ↦
    Fin.lastCases (by simpa using f.2.symm) (fun k' ↦ by simp) k))
  right_inv g := Subtype.ext (funext fun k ↦ by simp)

private def flagHSmallEquiv (m b : ℕ) :
    {f : {f : Fin (m + 1) → ℕ // Monotone f ∧ ∀ k, f k < b + 1} //
        f.1 (Fin.last m) < b} ≃
      {g : Fin (m + 1) → ℕ // Monotone g ∧ ∀ k, g k < b} where
  toFun f := ⟨f.1.1, f.1.2.1, fun k ↦
    (f.1.2.1 (Fin.le_last k)).trans_lt f.2⟩
  invFun g := ⟨⟨g.1, g.2.1, fun k ↦ (g.2.2 k).trans (Nat.lt_succ_self b)⟩,
    g.2.2 (Fin.last m)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Flag-increment recurrence for `flagH` (Pascal-type identity in the row flag bound `b`). -/
theorem flagH_succ_bound {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) :
    flagH x y a c (b + 1) =
      (posSupportFun x (b + 1) + posSupportFun y (a + b + c)) * flagH x y (a - 1) c (b + 1) +
        flagH x y a c b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have ha1 : a - 1 < 0 := by omega
    rw [flagH_of_neg x y ha, flagH_of_neg x y ha1, flagH_of_neg x y ha, mul_zero, add_zero]
  · have ha1 : (0 : ℤ) - 1 < 0 := by omega
    rw [flagH_zero, flagH_of_neg x y ha1, flagH_zero, mul_zero, zero_add]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m + 1 : ℕ) := ⟨(a - 1).toNat, by omega⟩
    have ha_nonneg : (0 : ℤ) ≤ (m + 1 : ℕ) := by omega
    have hm_nonneg : (0 : ℤ) ≤ (m : ℕ) := by omega
    have hm_eq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
    rw [flagH_eq_sum x y ha_nonneg c (b + 1), hm_eq, flagH_eq_sum x y hm_nonneg c (b + 1),
      flagH_eq_sum x y ha_nonneg c b]
    have htoNat : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := by omega
    have htoNat' : ((m : ℕ) : ℤ).toNat = m := by omega
    rw [htoNat, htoNat']
    classical
    let F := {f : Fin (m + 1) → ℕ // Monotone f ∧ ∀ k, f k < b + 1}
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset F)
      (fun f ↦ f.1 (Fin.last m) = b)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun f hf ↦ flagHPrefixEquiv m b ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ h
        exact congrArg Subtype.val ((flagHPrefixEquiv m b).injective h)
      · intro g _
        refine ⟨((flagHPrefixEquiv m b).symm g).1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ((flagHPrefixEquiv m b).symm g).2⟩,
          (flagHPrefixEquiv m b).apply_symm_apply g⟩
      · intro f hf
        have hlast : f.1 (Fin.last m) = b := (Finset.mem_filter.mp hf).2
        rw [Fin.prod_univ_castSucc, mul_comm]
        congr 1
        rw [hlast, Fin.val_last]
        have harg : (b : ℤ) + (m : ℤ) + c + 1 = ((m + 1 : ℕ) : ℤ) + (b : ℤ) + c := by
          push_cast
          ring
        rw [harg]
    · refine Finset.sum_bij
        (fun f hf ↦ flagHSmallEquiv m b ⟨f, by
          have hne : ¬ f.1 (Fin.last m) = b := (Finset.mem_filter.mp hf).2
          have hlt := f.2.2 (Fin.last m)
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ h
        exact congrArg Subtype.val ((flagHSmallEquiv m b).injective h)
      · intro g _
        have hne : ¬ ((flagHSmallEquiv m b).symm g).1.1 (Fin.last m) = b :=
          ne_of_lt ((flagHSmallEquiv m b).symm g).2
        exact ⟨((flagHSmallEquiv m b).symm g).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
          (flagHSmallEquiv m b).apply_symm_apply g⟩
      · intro f hf
        rfl

private theorem flagH_sub_pred_shift_nat {R : Type*} [CommRing R] (x y : ℤ → R) :
    ∀ (m b : ℕ) (c : ℤ),
      flagH x y (m : ℤ) c b - flagH x y (m : ℤ) (c - 1) b =
        (posSupportFun y ((m : ℤ) + (b : ℤ) + c - 1) - posSupportFun y c) *
          flagH x y ((m : ℤ) - 1) c b := by
  intro m
  induction m with
  | zero =>
    intro b c
    have h1 : (0 : ℤ) - 1 < 0 := by omega
    rw [Nat.cast_zero, flagH_zero, flagH_zero, flagH_of_neg x y h1, sub_self, mul_zero]
  | succ m ihm =>
    intro b
    induction b with
    | zero =>
      intro c
      have hm1 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
      rw [flagH_zero_bound_of_pos x y hm1, flagH_zero_bound_of_pos x y hm1, sub_self]
      rcases m with _ | m
      · have harg : ((0 + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + c - 1 = c := by omega
        rw [harg, sub_self, zero_mul]
      · have hm2 : (0 : ℤ) < ((m + 2 : ℕ) : ℤ) - 1 := by omega
        rw [flagH_zero_bound_of_pos x y hm2, mul_zero]
    | succ b ihb =>
      intro c
      have h1 := flagH_succ_bound x y ((m + 1 : ℕ) : ℤ) c b
      have h2 := flagH_succ_bound x y ((m + 1 : ℕ) : ℤ) (c - 1) b
      have hm_eq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hm_eq] at h1 h2 ⊢
      have h3 := ihm (b + 1) c
      have h4 := ihb c
      rw [hm_eq] at h4
      have harg1 : ((m + 1 : ℕ) : ℤ) + (b : ℤ) + (c - 1) = (m : ℤ) + (b : ℤ) + c := by
        push_cast; ring
      have harg2 : (m : ℤ) + ((b + 1 : ℕ) : ℤ) + c - 1 = (m : ℤ) + (b : ℤ) + c := by
        push_cast; ring
      have harg3 : ((m + 1 : ℕ) : ℤ) + ((b + 1 : ℕ) : ℤ) + c - 1 =
          ((m + 1 : ℕ) : ℤ) + (b : ℤ) + c := by
        push_cast; ring
      have harg4 : ((m + 1 : ℕ) : ℤ) + (b : ℤ) + c - 1 = (m : ℤ) + (b : ℤ) + c := by
        push_cast; ring
      rw [harg1] at h2
      rw [harg2] at h3
      rw [harg4] at h4
      rw [harg3]
      have h5 := flagH_succ_bound x y (m : ℤ) c b
      linear_combination h1 - h2 + (posSupportFun x ((b : ℤ) + 1) +
        posSupportFun y ((m : ℤ) + (b : ℤ) + c)) * h3 + h4 -
        (posSupportFun y ((m : ℤ) + (b : ℤ) + c) - posSupportFun y c) * h5

/-- Content-shift difference recurrence for `flagH`. -/
theorem flagH_sub_pred_shift {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) :
    flagH x y a c b - flagH x y a (c - 1) b =
      (posSupportFun y (a + b + c - 1) - posSupportFun y c) * flagH x y (a - 1) c b := by
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    exact flagH_sub_pred_shift_nat x y m b c
  · have ha1 : a - 1 < 0 := by omega
    rw [flagH_of_neg x y ha, flagH_of_neg x y ha, flagH_of_neg x y ha1, sub_self, mul_zero]

/-- Flag-decrement recurrence for `flagH`. -/
theorem flagH_pred_bound {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) :
    flagH x y a c b =
      flagH x y a (c - 1) (b + 1) -
        (posSupportFun x (b + 1) + posSupportFun y c) * flagH x y (a - 1) c (b + 1) := by
  have h1 := flagH_succ_bound x y a c b
  have h2 := flagH_sub_pred_shift x y a c (b + 1)
  have harg : a + ((b + 1 : ℕ) : ℤ) + c - 1 = a + (b : ℤ) + c := by push_cast; ring
  rw [harg] at h2
  linear_combination -h1 + h2

/-- Joint degree-and-shift recurrence for `flagH`. -/
theorem flagH_succ_shift {R : Type*} [CommRing R] (x y : ℤ → R) (a c : ℤ) (b : ℕ) :
    flagH x y (a + 1) (c + 1) b =
      flagH x y (a + 1) c b +
        (posSupportFun y (a + b + c + 1) - posSupportFun y (c + 1)) * flagH x y a (c + 1) b := by
  have h := flagH_sub_pred_shift x y (a + 1) (c + 1) b
  have h1 : (c + 1 : ℤ) - 1 = c := by ring
  have h2 : (a + 1 : ℤ) - 1 = a := by ring
  have h3 : (a + 1 : ℤ) + (b : ℤ) + (c + 1 : ℤ) - 1 = a + (b : ℤ) + c + 1 := by ring
  rw [h1, h2, h3] at h
  linear_combination h

end SymmetricFunction
