module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# Chowla's Autocorrelation Conjectures for the Liouville Function

This module formalizes S. Chowla's autocorrelation conjectures for the Liouville function
$\lambda(n) = (-1)^{\Omega(n)}$ (`ArithmeticFunction.liouville`), following S. Chowla,
*The Riemann Hypothesis and Hilbert's Tenth Problem*, Gordon and Breach, New York, 1965
(Problem 57), together with unconditional structural equivalences, sharpness refutations for the
degenerate empty shift set, discrete-limit characterizations along $N \in \mathbb{N}$, and
translation invariance of shift sets.

All open conjectures are stated purely as `Prop` predicates on canonical Mathlib carriers, and
every theorem in this module is proved under standard Lean axioms.

## Main declarations

* `ArithmeticFunction.ChowlaShiftsConjecture`,
  `ArithmeticFunction.chowlaShiftsConjecture_def`,
  `ArithmeticFunction.chowlaShiftsConjecture_iff`: Chowla's autocorrelation conjecture for a
  finite set of nonnegative integer shifts $s \subset \mathbb{N}$ and its unfolding API.
* `ArithmeticFunction.ChowlaConsecutiveConjecture`,
  `ArithmeticFunction.chowlaConsecutiveConjecture_def`,
  `ArithmeticFunction.chowlaConsecutiveConjecture_iff`: Chowla's consecutive $k$-tuple
  autocorrelation conjecture and its unfolding API.
* `ArithmeticFunction.BinaryChowlaConjecture`,
  `ArithmeticFunction.binaryChowlaConjecture_def`,
  `ArithmeticFunction.binaryChowlaConjecture_iff`: Chowla's binary autocorrelation conjecture
  $\frac{1}{x} \sum_{1 \le n \le \lfloor x \rfloor} \lambda(n)\,\lambda(n + 1) \to 0$ and its
  unfolding API.
* `ArithmeticFunction.chowlaConsecutiveConjecture_iff_shifts`,
  `ArithmeticFunction.chowlaConsecutiveConjecture_two_iff`,
  `ArithmeticFunction.chowlaShiftsConjecture_pair_zero_one_iff`,
  `ArithmeticFunction.chowlaConsecutiveConjecture_one_iff`: exact equivalences relating the
  consecutive $k$-tuple, shift-set, binary ($k = 2$, $s = \{0, 1\}$), and single-term ($k = 1$)
  formulations.
* `ArithmeticFunction.not_chowlaShiftsConjecture_empty`,
  `ArithmeticFunction.not_chowlaConsecutiveConjecture_zero`,
  `ArithmeticFunction.ChowlaShiftsConjecture.nonempty`,
  `ArithmeticFunction.ChowlaConsecutiveConjecture.pos`: sharpness refutations at $s = \emptyset$
  and $k = 0$, showing non-emptiness ($s \neq \emptyset$, $k > 0$) is necessary.
* `ArithmeticFunction.chowlaShiftsConjecture_iff_nat`,
  `ArithmeticFunction.chowlaConsecutiveConjecture_iff_nat`,
  `ArithmeticFunction.binaryChowlaConjecture_iff_nat`: equivalence between the continuous limit as
  $x \to \infty$ in $\mathbb{R}$ and the discrete limit along $N \to \infty$ in $\mathbb{N}$.
* `ArithmeticFunction.chowlaShiftsConjecture_map_add_right_iff`: translation invariance
  $s + c \leftrightarrow s$ for any shift $c \in \mathbb{N}$.
-/

public section

open Filter
open scoped Topology

namespace ArithmeticFunction

/-! ### 1. Canonical Open-Conjecture Predicates and Unfolding API -/

/-- **Chowla's shift autocorrelation conjecture** for a finite set of shifts
$s \subset \mathbb{N}$ (S. Chowla, 1965): as $x \to \infty$,
$$\frac{1}{x} \sum_{1 \le n \le \lfloor x \rfloor}
  \prod_{h \in s} \lambda(n + h) \longrightarrow 0,$$
where $\lambda$ is the Liouville function `ArithmeticFunction.liouville`. -/
def ChowlaShiftsConjecture (s : Finset ℕ) : Prop :=
  Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ h ∈ s, (liouville (n + h) : ℝ)) / x)
    atTop (𝓝 0)

/-- Definitional equality for `ArithmeticFunction.ChowlaShiftsConjecture`. -/
theorem chowlaShiftsConjecture_def (s : Finset ℕ) :
    ChowlaShiftsConjecture s =
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ h ∈ s, (liouville (n + h) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-- Unfolding characterization of `ArithmeticFunction.ChowlaShiftsConjecture`. -/
@[simp, grind =]
theorem chowlaShiftsConjecture_iff (s : Finset ℕ) :
    ChowlaShiftsConjecture s ↔
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ h ∈ s, (liouville (n + h) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-- **Chowla's consecutive $k$-tuple autocorrelation conjecture** for $k \in \mathbb{N}$
(S. Chowla, 1965): as $x \to \infty$,
$$\frac{1}{x} \sum_{1 \le n \le \lfloor x \rfloor}
  \prod_{0 \le j < k} \lambda(n + j) \longrightarrow 0.$$ -/
def ChowlaConsecutiveConjecture (k : ℕ) : Prop :=
  Tendsto
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ Finset.range k, (liouville (n + j) : ℝ)) / x)
    atTop (𝓝 0)

/-- Definitional equality for `ArithmeticFunction.ChowlaConsecutiveConjecture`. -/
theorem chowlaConsecutiveConjecture_def (k : ℕ) :
    ChowlaConsecutiveConjecture k =
      Tendsto
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ Finset.range k, (liouville (n + j) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-- Unfolding characterization of `ArithmeticFunction.ChowlaConsecutiveConjecture`. -/
@[simp, grind =]
theorem chowlaConsecutiveConjecture_iff (k : ℕ) :
    ChowlaConsecutiveConjecture k ↔
      Tendsto
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ j ∈ Finset.range k, (liouville (n + j) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-- **Chowla's binary autocorrelation conjecture** for the Liouville function (S. Chowla, 1965):
as $x \to \infty$,
$$\frac{1}{x} \sum_{1 \le n \le \lfloor x \rfloor}
  \lambda(n)\,\lambda(n + 1) \longrightarrow 0.$$ -/
def BinaryChowlaConjecture : Prop :=
  Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n * liouville (n + 1) : ℝ)) / x)
    atTop (𝓝 0)

/-- Definitional equality for `ArithmeticFunction.BinaryChowlaConjecture`. -/
theorem binaryChowlaConjecture_def :
    BinaryChowlaConjecture =
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n * liouville (n + 1) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-- Unfolding characterization of `ArithmeticFunction.BinaryChowlaConjecture`. -/
@[simp, grind =]
theorem binaryChowlaConjecture_iff :
    BinaryChowlaConjecture ↔
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n * liouville (n + 1) : ℝ)) / x)
        atTop (𝓝 0) := by
  rfl

/-! ### 2. Structural Specializations -/

/-- `ChowlaConsecutiveConjecture k` coincides with `ChowlaShiftsConjecture (Finset.range k)`. -/
theorem chowlaConsecutiveConjecture_iff_shifts (k : ℕ) :
    ChowlaConsecutiveConjecture k ↔ ChowlaShiftsConjecture (Finset.range k) :=
  Iff.rfl

/-- At $k = 2$, `ChowlaConsecutiveConjecture 2` is equivalent to `BinaryChowlaConjecture`. -/
theorem chowlaConsecutiveConjecture_two_iff :
    ChowlaConsecutiveConjecture 2 ↔ BinaryChowlaConjecture := by
  simp only [chowlaConsecutiveConjecture_iff, binaryChowlaConjecture_iff, Finset.prod_range_succ,
    Finset.range_zero, Finset.prod_empty, one_mul, add_zero]

/-- For the two-element shift set $\{0, 1\}$, `ChowlaShiftsConjecture {0, 1}` is equivalent to
`BinaryChowlaConjecture`. -/
theorem chowlaShiftsConjecture_pair_zero_one_iff :
    ChowlaShiftsConjecture {0, 1} ↔ BinaryChowlaConjecture := by
  have hpair : ({0, 1} : Finset ℕ) = Finset.range 2 := by decide
  rw [hpair, ← chowlaConsecutiveConjecture_iff_shifts, chowlaConsecutiveConjecture_two_iff]

/-- At $k = 1$, `ChowlaConsecutiveConjecture 1` is equivalent to the vanishing of the mean value
$\frac{1}{x} \sum_{1 \le n \le \lfloor x \rfloor} \lambda(n) \to 0$ as $x \to \infty$. -/
theorem chowlaConsecutiveConjecture_one_iff :
    ChowlaConsecutiveConjecture 1 ↔
      Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (liouville n : ℝ)) / x) atTop (𝓝 0) := by
  simp only [chowlaConsecutiveConjecture_iff, Finset.range_one, Finset.prod_singleton, add_zero]

/-! ### 3. Sharpness and Non-Emptiness Necessity -/

/-- `ChowlaShiftsConjecture` fails for the empty shift set $\emptyset$, since the empty product
equals $1$ and $\lfloor x \rfloor / x \to 1 \neq 0$ as $x \to \infty$. -/
theorem not_chowlaShiftsConjecture_empty : ¬ ChowlaShiftsConjecture ∅ := by
  rw [chowlaShiftsConjecture_iff]
  intro h
  have hsum :
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ i ∈ (∅ : Finset ℕ), (liouville (n + i) : ℝ)) / x) =
      fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x := by
    ext x
    simp [Nat.card_Icc]
  rw [hsum] at h
  exact zero_ne_one (tendsto_nhds_unique h tendsto_nat_floor_div_atTop)

/-- `ChowlaConsecutiveConjecture` fails at $k = 0$. -/
theorem not_chowlaConsecutiveConjecture_zero : ¬ ChowlaConsecutiveConjecture 0 := by
  rw [chowlaConsecutiveConjecture_iff_shifts, Finset.range_zero]
  exact not_chowlaShiftsConjecture_empty

/-- Any shift set $s$ satisfying `ChowlaShiftsConjecture s` is nonempty. -/
theorem ChowlaShiftsConjecture.nonempty {s : Finset ℕ} (hs : ChowlaShiftsConjecture s) :
    s.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact not_chowlaShiftsConjecture_empty hs

/-- Any tuple length $k$ satisfying `ChowlaConsecutiveConjecture k` is strictly positive. -/
theorem ChowlaConsecutiveConjecture.pos {k : ℕ} (hk : ChowlaConsecutiveConjecture k) :
    0 < k := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact not_chowlaConsecutiveConjecture_zero hk

/-! ### 4. Equivalent Discrete-Limit Characterizations Along `ℕ` -/

private lemma tendsto_floor_div_atTop_nhds_zero_iff (a : ℕ → ℝ) :
    Tendsto (fun x : ℝ ↦ a ⌊x⌋₊ / x) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ a N / (N : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hcomp := h.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Nat.floor_natCast] using hcomp
  · intro hN
    have hmul :
        Tendsto (fun x : ℝ ↦ (a ⌊x⌋₊ / (⌊x⌋₊ : ℝ)) * ((⌊x⌋₊ : ℝ) / x)) atTop (𝓝 (0 * 1)) :=
      (hN.comp tendsto_nat_floor_atTop).mul tendsto_nat_floor_div_atTop
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpos : (⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
    exact div_mul_div_cancel₀ hpos

/-- `ChowlaShiftsConjecture s` is equivalent to the discrete limit along $N \in \mathbb{N}$ as
$N \to \infty$. -/
theorem chowlaShiftsConjecture_iff_nat (s : Finset ℕ) :
    ChowlaShiftsConjecture s ↔
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, ∏ h ∈ s, (liouville (n + h) : ℝ)) / (N : ℝ))
        atTop (𝓝 0) :=
  tendsto_floor_div_atTop_nhds_zero_iff
    (fun N ↦ ∑ n ∈ Finset.Icc 1 N, ∏ h ∈ s, (liouville (n + h) : ℝ))

/-- `ChowlaConsecutiveConjecture k` is equivalent to the discrete limit along $N \in \mathbb{N}$
as $N \to \infty$. -/
theorem chowlaConsecutiveConjecture_iff_nat (k : ℕ) :
    ChowlaConsecutiveConjecture k ↔
      Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.range k, (liouville (n + j) : ℝ)) / (N : ℝ))
        atTop (𝓝 0) :=
  tendsto_floor_div_atTop_nhds_zero_iff
    (fun N ↦ ∑ n ∈ Finset.Icc 1 N, ∏ j ∈ Finset.range k, (liouville (n + j) : ℝ))

/-- `BinaryChowlaConjecture` is equivalent to the discrete limit along $N \in \mathbb{N}$ as
$N \to \infty$. -/
theorem binaryChowlaConjecture_iff_nat :
    BinaryChowlaConjecture ↔
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (liouville n * liouville (n + 1) : ℝ)) / (N : ℝ))
        atTop (𝓝 0) :=
  tendsto_floor_div_atTop_nhds_zero_iff
    (fun N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n * liouville (n + 1) : ℝ))

/-! ### 5. Translation Invariance of Shift Sets -/

private lemma abs_liouville_cast_le_one (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [liouville_apply hn]
    push_cast
    simp

private lemma abs_prod_liouville_shifts_le_one (s : Finset ℕ) (m : ℕ) :
    |∏ h ∈ s, (liouville (m + h) : ℝ)| ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons h t _ ih =>
    rw [Finset.prod_cons, abs_mul]
    simpa only [mul_one] using
      mul_le_mul (abs_liouville_cast_le_one (m + h)) ih (abs_nonneg _) zero_le_one

private lemma abs_sum_Icc_shift_one_sub_le {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, f (n + 1)) - ∑ n ∈ Finset.Icc 1 N, f n| ≤ 2 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_sub_distrib,
    Finset.sum_Ico_sub f (Nat.le_add_left 1 N)]
  calc
    |f (N + 1) - f 1| ≤ |f (N + 1)| + |f 1| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (hf (N + 1)) (hf 1)
    _ = 2 := by norm_num

private lemma abs_sum_Icc_shift_sub_le {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (c N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, f (n + c)) - ∑ n ∈ Finset.Icc 1 N, f n| ≤ 2 * (c : ℝ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hstep :
        |(∑ n ∈ Finset.Icc 1 N, f (n + 1 + c)) - ∑ n ∈ Finset.Icc 1 N, f (n + c)| ≤ 2 :=
      abs_sum_Icc_shift_one_sub_le (f := fun n ↦ f (n + c)) (fun m ↦ hf (m + c)) N
    have hrewrite :
        (∑ n ∈ Finset.Icc 1 N, f (n + (c + 1))) - ∑ n ∈ Finset.Icc 1 N, f n =
          ((∑ n ∈ Finset.Icc 1 N, f (n + 1 + c)) - ∑ n ∈ Finset.Icc 1 N, f (n + c)) +
            ((∑ n ∈ Finset.Icc 1 N, f (n + c)) - ∑ n ∈ Finset.Icc 1 N, f n) := by
      have hsum :
          (∑ n ∈ Finset.Icc 1 N, f (n + (c + 1))) = ∑ n ∈ Finset.Icc 1 N, f (n + 1 + c) :=
        Finset.sum_congr rfl fun n _ ↦ by congr 1; omega
      linarith
    rw [hrewrite]
    calc
      |((∑ n ∈ Finset.Icc 1 N, f (n + 1 + c)) - ∑ n ∈ Finset.Icc 1 N, f (n + c)) +
          ((∑ n ∈ Finset.Icc 1 N, f (n + c)) - ∑ n ∈ Finset.Icc 1 N, f n)|
        ≤ |(∑ n ∈ Finset.Icc 1 N, f (n + 1 + c)) - ∑ n ∈ Finset.Icc 1 N, f (n + c)| +
            |(∑ n ∈ Finset.Icc 1 N, f (n + c)) - ∑ n ∈ Finset.Icc 1 N, f n| := abs_add_le _ _
      _ ≤ 2 + 2 * (c : ℝ) := add_le_add hstep ih
      _ = 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma tendsto_sum_Icc_shift_div_zero_iff {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (c : ℕ) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f (n + c)) / (N : ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)) atTop (𝓝 0) := by
  have hdiff :
      Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, f (n + c)) / (N : ℝ) -
            (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
        atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ ↦ (2 * (c : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun N : ℕ ↦ -((2 * (c : ℝ)) / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hbound.neg
    have hle_abs (N : ℕ) :
        |(∑ n ∈ Finset.Icc 1 N, f (n + c)) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)| ≤ (2 * (c : ℝ)) / (N : ℝ) := by
      rw [← sub_div, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (abs_sum_Icc_shift_sub_le hf c N) (Nat.cast_nonneg N)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hbound
      (fun N ↦ (abs_le.mp (hle_abs N)).1) (fun N ↦ (abs_le.mp (hle_abs N)).2)
  constructor
  · intro h
    simpa using h.sub hdiff
  · intro h
    simpa using h.add hdiff

/-- **Translation invariance of Chowla's shift conjecture**: translating every element of a finite
shift set $s \subset \mathbb{N}$ by $c \in \mathbb{N}$ preserves `ChowlaShiftsConjecture`. -/
theorem chowlaShiftsConjecture_map_add_right_iff (s : Finset ℕ) (c : ℕ) :
    ChowlaShiftsConjecture (s.map ⟨(· + c), add_left_injective c⟩) ↔ ChowlaShiftsConjecture s := by
  rw [chowlaShiftsConjecture_iff_nat, chowlaShiftsConjecture_iff_nat]
  have hprod (n : ℕ) :
      (∏ h ∈ s.map ⟨(· + c), add_left_injective c⟩, (liouville (n + h) : ℝ)) =
        ∏ h ∈ s, (liouville (n + c + h) : ℝ) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    dsimp
    congr 2
    omega
  simp_rw [hprod]
  exact tendsto_sum_Icc_shift_div_zero_iff (abs_prod_liouville_shifts_le_one s) c

end ArithmeticFunction
