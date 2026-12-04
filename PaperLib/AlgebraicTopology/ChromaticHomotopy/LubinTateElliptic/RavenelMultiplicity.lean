/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Tamaki Triple-Loop Monomials, Serre Weight Pairs, and Ravenel Loop Multiplicity

Under standard Lean axioms, combinatorial foundations for triple- and higher-loop Morava
$K$-theory:

- **Tamaki triple-loop monomials** (`ChromaticHomotopy.TamakiTripleLoopMonomial`): admissibility,
  Snaith weight, distinguished weight-$p$ generators $u_0^p$, $u_1$, and $x_{1, 0}$, exact
  weight-$p$ classification, exact cardinality $3$, and `[Nontrivial]` positive/negative witnesses.
- **Serre weight pairs** (`ChromaticHomotopy.serreWeightPairs`): finite decompositions $i + 2j = w$
  and exact cardinality $\lfloor w / 2 \rfloor + 1$.
- **Ravenel's weight-$p$ loop multiplicity** (`ChromaticHomotopy.ravenelLoopWeightPMultiplicity`):
  closed geometric-sum formula, height-invariance for $2 \le n \le 3$, and strict height jump from
  $1$ to $2$ at $n = 4$ loops for heights $h \ge 2$.

## Main declarations

- `ChromaticHomotopy.TamakiTripleLoopMonomial`,
  `ChromaticHomotopy.TamakiTripleLoopMonomial.IsAdmissible`,
  `ChromaticHomotopy.TamakiTripleLoopMonomial.weight`,
  `ChromaticHomotopy.tamakiGenUZeroPowP`, `ChromaticHomotopy.tamakiGenUOne`,
  `ChromaticHomotopy.tamakiGenXOneZero`,
  `ChromaticHomotopy.weight_eq_prime_iff_tamakiGenerators`,
  `ChromaticHomotopy.natCard_weight_eq_prime_tamakiTripleLoopMonomial`.
- `ChromaticHomotopy.serreWeightPairs`, `ChromaticHomotopy.card_serreWeightPairs`.
- `ChromaticHomotopy.ravenelLoopWeightPMultiplicity`,
  `ChromaticHomotopy.ravenelLoopWeightPMultiplicity_eq_div`,
  `ChromaticHomotopy.ravenelLoopWeightPMultiplicity_eq_one_of_le_three`,
  `ChromaticHomotopy.ravenelLoopWeightPMultiplicity_at_four_height_one`,
  `ChromaticHomotopy.ravenelLoopWeightPMultiplicity_at_four_of_two_le`.
-/

@[expose] public section

namespace ChromaticHomotopy

section TamakiAndRavenelCombinatorics

private lemma eq_false_of_ite_pow_eq_zero {b : Bool} {p n : ℕ} (hp : 0 < p)
    (h : (if b = true then p ^ n else 0) = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (Nat.pow_pos hp).ne'

/-- Basis monomial in Tamaki's triple-loop Morava $K$-theory algebra
$P(u_a \mid 0 \le a \le h) \otimes \Lambda(x_{i, j} \mid i + j \le h,\, i > 0)
  \otimes \bigotimes_{1 \le j \le h - 1} T^{p^{h - j}}(y_{i, j} \mid i > 0)$. -/
@[ext]
structure TamakiTripleLoopMonomial (h : ℕ) where
  /-- Polynomial exponents $e_a \in \mathbb{N}$ of $u_a$ ($0 \le a \le h$, weight $p^a$). -/
  polyExp : Fin (h + 1) → ℕ
  /-- Exterior presence mask for $x_{i+1, j}$ ($i \in \mathrm{Fin}\,h$,
  $j \in \mathrm{Fin}(h + 1)$). -/
  extMask : Fin h → Fin (h + 1) → Bool
  /-- Finitely supported exponents for $y_{i+1, j+1}$ ($i \in \mathbb{N}$,
  $j \in \mathrm{Fin}(h - 1)$, weight $p^{i + j + 2}$). -/
  truncExp : (ℕ × Fin (h - 1)) →₀ ℕ

/-- Admissibility predicate for `TamakiTripleLoopMonomial h` at base $p$: exterior generators
$x_{i+1, j}$ appear only when $(i + 1) + j \le h$, and truncated-polynomial exponents satisfy
$f(i, j) < p^{h - (j + 1)}$. -/
def TamakiTripleLoopMonomial.IsAdmissible (p : ℕ) {h : ℕ}
    (μ : TamakiTripleLoopMonomial h) : Prop :=
  (∀ (i : Fin h) (j : Fin (h + 1)), μ.extMask i j = true → i.val + 1 + j.val ≤ h) ∧
  (∀ ij : ℕ × Fin (h - 1), μ.truncExp ij < p ^ (h - (ij.2.val + 1)))

/-- Unfolding characterization of `TamakiTripleLoopMonomial.IsAdmissible`. -/
@[grind =]
lemma TamakiTripleLoopMonomial.isAdmissible_iff (p : ℕ) {h : ℕ}
    (μ : TamakiTripleLoopMonomial h) :
    μ.IsAdmissible p ↔
      (∀ (i : Fin h) (j : Fin (h + 1)), μ.extMask i j = true → i.val + 1 + j.val ≤ h) ∧
      (∀ ij : ℕ × Fin (h - 1), μ.truncExp ij < p ^ (h - (ij.2.val + 1))) := Iff.rfl

/-- Total Snaith weight of a `TamakiTripleLoopMonomial h` at base $p$. -/
def TamakiTripleLoopMonomial.weight (p : ℕ) {h : ℕ} (μ : TamakiTripleLoopMonomial h) : ℕ :=
  (∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val) +
  (∑ i : Fin h, ∑ j : Fin (h + 1), if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) +
  μ.truncExp.sum (fun ij e ↦ e * p ^ (ij.1 + ij.2.val + 2))

/-- Definitional unfolding of `TamakiTripleLoopMonomial.weight`. -/
lemma TamakiTripleLoopMonomial.weight_def (p : ℕ) {h : ℕ} (μ : TamakiTripleLoopMonomial h) :
    μ.weight p =
      (∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val) +
      (∑ i : Fin h, ∑ j : Fin (h + 1),
        if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) +
      μ.truncExp.sum (fun ij e ↦ e * p ^ (ij.1 + ij.2.val + 2)) := rfl

/-- First weight-$p$ generator $u_0^p$ in `TamakiTripleLoopMonomial h`. -/
def tamakiGenUZeroPowP (p h : ℕ) : TamakiTripleLoopMonomial h where
  polyExp a := if a.val = 0 then p else 0
  extMask _ _ := false
  truncExp := 0

/-- Definitional unfolding of `tamakiGenUZeroPowP p h`. -/
lemma tamakiGenUZeroPowP_def (p h : ℕ) :
    tamakiGenUZeroPowP p h = ⟨fun a ↦ if a.val = 0 then p else 0, fun _ _ ↦ false, 0⟩ := rfl

/-- The polynomial exponent of `tamakiGenUZeroPowP p h` is `p` at index `0` and `0` elsewhere. -/
@[simp, grind =]
lemma tamakiGenUZeroPowP_polyExp (p : ℕ) {h : ℕ} (a : Fin (h + 1)) :
    (tamakiGenUZeroPowP p h).polyExp a = if a.val = 0 then p else 0 := rfl

/-- Every exterior presence bit of `tamakiGenUZeroPowP p h` is `false`. -/
@[simp, grind =]
lemma tamakiGenUZeroPowP_extMask (p : ℕ) {h : ℕ} (i : Fin h) (j : Fin (h + 1)) :
    (tamakiGenUZeroPowP p h).extMask i j = false := rfl

/-- The truncated-polynomial exponent tuple of `tamakiGenUZeroPowP p h` is zero. -/
@[simp, grind =]
lemma tamakiGenUZeroPowP_truncExp (p h : ℕ) : (tamakiGenUZeroPowP p h).truncExp = 0 := rfl

/-- For $p \ge 1$, `tamakiGenUZeroPowP p h` is admissible at base $p$. -/
theorem isAdmissible_tamakiGenUZeroPowP {p h : ℕ} (hp : 1 ≤ p) :
    (tamakiGenUZeroPowP p h).IsAdmissible p :=
  ⟨fun _ _ hfalse ↦ Bool.noConfusion hfalse, fun _ ↦ Nat.one_le_pow _ p hp⟩

/-- Second weight-$p$ generator $u_1$ in `TamakiTripleLoopMonomial h`. -/
def tamakiGenUOne (h : ℕ) : TamakiTripleLoopMonomial h where
  polyExp a := if a.val = 1 then 1 else 0
  extMask _ _ := false
  truncExp := 0

/-- Definitional unfolding of `tamakiGenUOne h`. -/
lemma tamakiGenUOne_def (h : ℕ) :
    tamakiGenUOne h = ⟨fun a ↦ if a.val = 1 then 1 else 0, fun _ _ ↦ false, 0⟩ := rfl

/-- The polynomial exponent of `tamakiGenUOne h` is `1` at index `1` and `0` elsewhere. -/
@[simp, grind =]
lemma tamakiGenUOne_polyExp {h : ℕ} (a : Fin (h + 1)) :
    (tamakiGenUOne h).polyExp a = if a.val = 1 then 1 else 0 := rfl

/-- Every exterior presence bit of `tamakiGenUOne h` is `false`. -/
@[simp, grind =]
lemma tamakiGenUOne_extMask {h : ℕ} (i : Fin h) (j : Fin (h + 1)) :
    (tamakiGenUOne h).extMask i j = false := rfl

/-- The truncated-polynomial exponent tuple of `tamakiGenUOne h` is zero. -/
@[simp, grind =]
lemma tamakiGenUOne_truncExp (h : ℕ) : (tamakiGenUOne h).truncExp = 0 := rfl

/-- For $p \ge 1$, `tamakiGenUOne h` is admissible at base $p$. -/
theorem isAdmissible_tamakiGenUOne {p h : ℕ} (hp : 1 ≤ p) :
    (tamakiGenUOne h).IsAdmissible p :=
  ⟨fun _ _ hfalse ↦ Bool.noConfusion hfalse, fun _ ↦ Nat.one_le_pow _ p hp⟩

/-- Third weight-$p$ generator $x_{1, 0}$ in `TamakiTripleLoopMonomial h`. -/
def tamakiGenXOneZero (h : ℕ) : TamakiTripleLoopMonomial h where
  polyExp _ := 0
  extMask i j := decide (i.val = 0 ∧ j.val = 0)
  truncExp := 0

/-- Definitional unfolding of `tamakiGenXOneZero h`. -/
lemma tamakiGenXOneZero_def (h : ℕ) :
    tamakiGenXOneZero h =
      ⟨fun _ ↦ 0, fun i j ↦ decide (i.val = 0 ∧ j.val = 0), 0⟩ := rfl

/-- Every polynomial exponent of `tamakiGenXOneZero h` is `0`. -/
@[simp, grind =]
lemma tamakiGenXOneZero_polyExp {h : ℕ} (a : Fin (h + 1)) :
    (tamakiGenXOneZero h).polyExp a = 0 := rfl

/-- The exterior presence mask of `tamakiGenXOneZero h` selects precisely `(0, 0)`. -/
@[simp, grind =]
lemma tamakiGenXOneZero_extMask {h : ℕ} (i : Fin h) (j : Fin (h + 1)) :
    (tamakiGenXOneZero h).extMask i j = decide (i.val = 0 ∧ j.val = 0) := rfl

/-- The truncated-polynomial exponent tuple of `tamakiGenXOneZero h` is zero. -/
@[simp, grind =]
lemma tamakiGenXOneZero_truncExp (h : ℕ) : (tamakiGenXOneZero h).truncExp = 0 := rfl

/-- For $p \ge 1$, `tamakiGenXOneZero h` is admissible at base $p$. -/
theorem isAdmissible_tamakiGenXOneZero {p h : ℕ} (hp : 1 ≤ p) :
    (tamakiGenXOneZero h).IsAdmissible p := by
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ Nat.one_le_pow _ p hp⟩
  have hi0 : (i : ℕ) = 0 := (of_decide_eq_true hij).1
  have hj0 : (j : ℕ) = 0 := (of_decide_eq_true hij).2
  have hpos : 0 < h := i.pos
  omega

/-- The Snaith weight of `tamakiGenUZeroPowP p h` at base $p$ equals $p$. -/
@[simp, grind =]
theorem weight_tamakiGenUZeroPowP (p h : ℕ) : (tamakiGenUZeroPowP p h).weight p = p := by
  rw [TamakiTripleLoopMonomial.weight_def]
  simp only [tamakiGenUZeroPowP_polyExp, tamakiGenUZeroPowP_extMask, tamakiGenUZeroPowP_truncExp,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, Finsupp.sum_zero_index]
  rw [Finset.sum_eq_single (⟨0, Nat.succ_pos h⟩ : Fin (h + 1))]
  · simp
  · intro b _ hb; simp [show (b : ℕ) ≠ 0 from fun h0 ↦ hb (Fin.ext h0)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- For $h \ge 1$, the Snaith weight of `tamakiGenUOne h` at base $p$ equals $p$. -/
@[simp, grind =]
theorem weight_tamakiGenUOne {p h : ℕ} (hh : 1 ≤ h) : (tamakiGenUOne h).weight p = p := by
  rw [TamakiTripleLoopMonomial.weight_def]
  simp only [tamakiGenUOne_polyExp, tamakiGenUOne_extMask, tamakiGenUOne_truncExp,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, Finsupp.sum_zero_index]
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (h + 1))]
  · simp
  · intro b _ hb; simp [show (b : ℕ) ≠ 1 from fun h1 ↦ hb (Fin.ext h1)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- For $h \ge 1$, the Snaith weight of `tamakiGenXOneZero h` at base $p$ equals $p$. -/
@[simp, grind =]
theorem weight_tamakiGenXOneZero {p h : ℕ} (hh : 1 ≤ h) : (tamakiGenXOneZero h).weight p = p := by
  rw [TamakiTripleLoopMonomial.weight_def]
  simp only [tamakiGenXOneZero_polyExp, tamakiGenXOneZero_extMask, tamakiGenXOneZero_truncExp,
    zero_mul, Finset.sum_const_zero, zero_add, Finsupp.sum_zero_index, add_zero]
  rw [Finset.sum_eq_single (⟨0, hh⟩ : Fin h)]
  · rw [Finset.sum_eq_single (⟨0, Nat.succ_pos h⟩ : Fin (h + 1))]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma tamaki_extMask_eq_false_of_sum_zero {p h : ℕ} (hp : 0 < p)
    {m : Fin h → Fin (h + 1) → Bool}
    (hz : ∑ i : Fin h, ∑ j : Fin (h + 1), (if m i j then p ^ (i.val + 1 + j.val) else 0) = 0)
    (i : Fin h) (j : Fin (h + 1)) : m i j = false :=
  eq_false_of_ite_pow_eq_zero hp <|
    Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i))
      j (Finset.mem_univ j)

private lemma tamaki_polyExp_eq_zero_of_erase_sum_zero {p h : ℕ} (hp : 0 < p)
    {e : Fin (h + 1) → ℕ} {a₀ : Fin (h + 1)}
    (hz : ∑ a ∈ Finset.univ.erase a₀, e a * p ^ a.val = 0)
    {a : Fin (h + 1)} (ha : a ≠ a₀) : e a = 0 :=
  (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hz a
    (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩))).resolve_right (Nat.pow_pos hp).ne'

private lemma tamaki_eq_uOne_of_poly_sum_eq_prime {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h)
    {μ : TamakiTripleLoopMonomial h} (htr0 : μ.truncExp = 0)
    (he0 : μ.polyExp ⟨0, Nat.succ_pos h⟩ = 0)
    (hSp_p : ∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val = p)
    (hSe0 : ∑ i : Fin h, ∑ j : Fin (h + 1),
      (if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) = 0) :
    μ = tamakiGenUOne h := by
  let a0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
  let a1 : Fin (h + 1) := ⟨1, by omega⟩
  have he1 : μ.polyExp a1 = 1 := by
    by_contra hne1
    by_cases h0 : μ.polyExp a1 = 0
    · have hp2 : p ^ 2 ∣ ∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val := Finset.dvd_sum fun a _ ↦ by
        by_cases ha0 : a = a0
        · rw [ha0, he0, zero_mul]; exact dvd_zero _
        · by_cases ha1 : a = a1
          · simp [ha1, h0]
          · have h1 : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
            have h2 : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
            exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) _
      rw [hSp_p] at hp2
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hp2
      nlinarith
    · have hge2 : 2 ≤ μ.polyExp a1 := by omega
      have hle1 : μ.polyExp a1 * p ≤ ∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val := by
        simpa [a1] using Finset.single_le_sum
          (f := fun b : Fin (h + 1) ↦ μ.polyExp b * p ^ b.val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a1)
      nlinarith
  have hrest0 : ∑ a ∈ Finset.univ.erase a1, μ.polyExp a * p ^ a.val = 0 := by
    have hsp := Finset.add_sum_erase Finset.univ
      (fun a : Fin (h + 1) ↦ μ.polyExp a * p ^ a.val) (Finset.mem_univ a1)
    have hval : p ^ a1.val = p := by simp [a1]
    rw [he1, one_mul, hval, hSp_p] at hsp
    omega
  refine TamakiTripleLoopMonomial.ext (funext fun a ↦ ?_)
    (funext fun i ↦ funext fun j ↦ tamaki_extMask_eq_false_of_sum_zero (by omega) hSe0 i j) htr0
  by_cases ha : a = a1
  · subst ha; simpa [a1] using he1
  · simp [show a.val ≠ 1 from fun h1 ↦ ha (Fin.ext h1),
      tamaki_polyExp_eq_zero_of_erase_sum_zero (by omega) hrest0 ha]

private lemma tamaki_eq_xOneZero_of_ext_sum_eq_prime {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h)
    {μ : TamakiTripleLoopMonomial h} (htr0 : μ.truncExp = 0)
    (hSp0 : ∑ a : Fin (h + 1), μ.polyExp a * p ^ a.val = 0)
    (hSe_p : ∑ i : Fin h, ∑ j : Fin (h + 1),
      (if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) = p) :
    μ = tamakiGenXOneZero h := by
  let i0 : Fin h := ⟨0, hh⟩
  let j0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
  have hx00 : μ.extMask i0 j0 = true := by
    by_contra hfalse
    simp only [Bool.not_eq_true] at hfalse
    have hp2 : p ^ 2 ∣ ∑ i : Fin h, ∑ j : Fin (h + 1),
        (if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) :=
      Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ by
        by_cases hij : i = i0 ∧ j = j0
        · simp [hij.1, hij.2, hfalse]
        · have hge2 : 2 ≤ i.val + 1 + j.val := by
            by_contra hlt
            exact hij ⟨Fin.ext (by dsimp [i0]; omega), Fin.ext (by dsimp [j0]; omega)⟩
          split_ifs
          · exact Nat.pow_dvd_pow p hge2
          · exact dvd_zero _
    rw [hSe_p] at hp2
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) hp2
    nlinarith
  have hSe_split : p +
      (∑ j ∈ Finset.univ.erase j0,
        if μ.extMask i0 j then p ^ (i0.val + 1 + j.val) else 0) +
      (∑ i ∈ Finset.univ.erase i0, ∑ j : Fin (h + 1),
        if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) = p := by
    have hi := Finset.add_sum_erase Finset.univ
      (fun i : Fin h ↦ ∑ j : Fin (h + 1),
        if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) (Finset.mem_univ i0)
    have hj := Finset.add_sum_erase Finset.univ
      (fun j : Fin (h + 1) ↦ if μ.extMask i0 j then p ^ (i0.val + 1 + j.val) else 0)
      (Finset.mem_univ j0)
    rw [← hj, hSe_p, hx00] at hi
    simpa [i0, j0] using hi
  have hj_rest0 : ∑ j ∈ Finset.univ.erase j0,
      (if μ.extMask i0 j then p ^ (i0.val + 1 + j.val) else 0) = 0 := by omega
  have hi_rest0 : ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin (h + 1),
      (if μ.extMask i j then p ^ (i.val + 1 + j.val) else 0) = 0 := by omega
  refine TamakiTripleLoopMonomial.ext (funext fun a ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_) htr0
  · exact (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hSp0 a
      (Finset.mem_univ a))).resolve_right (Nat.pow_pos (by omega)).ne'
  · by_cases hi : i = i0
    · subst hi
      by_cases hj : j = j0
      · subst hj; rw [tamakiGenXOneZero_extMask]; simpa [i0, j0] using hx00
      · rw [tamakiGenXOneZero_extMask, decide_eq_false (by intro hc; exact hj (Fin.ext hc.2))]
        exact eq_false_of_ite_pow_eq_zero (by omega)
          (Finset.sum_eq_zero_iff.mp hj_rest0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    · rw [tamakiGenXOneZero_extMask, decide_eq_false (by intro hc; exact hi (Fin.ext hc.1))]
      have hzi := Finset.sum_eq_zero_iff.mp hi_rest0 i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      exact eq_false_of_ite_pow_eq_zero (by omega)
        (Finset.sum_eq_zero_iff.mp hzi j (Finset.mem_univ j))

/-- Exact classification of weight-$p$ admissible basis monomials in Tamaki's triple-loop algebra
for $p \ge 2$ and $h \ge 1$: an admissible monomial has Snaith weight $p$ if and only if it is
$u_0^p$, $u_1$, or $x_{1, 0}$. -/
theorem weight_eq_prime_iff_tamakiGenerators {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h)
    (μ : TamakiTripleLoopMonomial h) :
    (μ.IsAdmissible p ∧ μ.weight p = p) ↔
      μ = tamakiGenUZeroPowP p h ∨
      μ = tamakiGenUOne h ∨
      μ = tamakiGenXOneZero h := by
  constructor
  · rintro ⟨_, hw⟩
    rw [TamakiTripleLoopMonomial.weight_def] at hw
    set Sp := ∑ a : Fin (h + 1), μ.polyExp a * p ^ (a : ℕ)
    set Se := ∑ i : Fin h, ∑ j : Fin (h + 1),
      if μ.extMask i j then p ^ ((i : ℕ) + 1 + (j : ℕ)) else 0
    set St := μ.truncExp.sum (fun ij e ↦ e * p ^ (ij.1 + (ij.2 : ℕ) + 2))
    have htr0 : μ.truncExp = 0 := by
      by_contra hne
      obtain ⟨ij, hij⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hle : μ.truncExp ij * p ^ (ij.1 + (ij.2 : ℕ) + 2) ≤ St :=
        Finset.single_le_sum (f := fun x ↦ μ.truncExp x * p ^ (x.1 + (x.2 : ℕ) + 2))
          (fun _ _ ↦ Nat.zero_le _) hij
      have hge : 1 * p ^ 2 ≤ μ.truncExp ij * p ^ (ij.1 + (ij.2 : ℕ) + 2) :=
        Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hij))
          (Nat.pow_le_pow_right (by omega) (by omega))
      nlinarith
    have hw' : Sp + Se = p := by simpa [St, htr0] using hw
    let a0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩
    have hdvd_Se : p ∣ Se := Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ by
      split_ifs
      · exact dvd_pow_self p (by omega)
      · exact dvd_zero p
    have hSp_split : Sp = μ.polyExp a0 + ∑ a ∈ Finset.univ.erase a0, μ.polyExp a * p ^ a.val := by
      have hsp := Finset.add_sum_erase Finset.univ (fun a : Fin (h + 1) ↦ μ.polyExp a * p ^ a.val)
        (Finset.mem_univ a0)
      simpa [a0, Sp] using hsp.symm
    have hdvd_Sp_rest : p ∣ ∑ a ∈ Finset.univ.erase a0, μ.polyExp a * p ^ a.val :=
      Finset.dvd_sum fun a ha ↦ by
        have ha0 : (a : ℕ) ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase ha) (Fin.ext h0)
        exact dvd_mul_of_dvd_right (dvd_pow_self p ha0) _
    have hdvd_e0 : p ∣ μ.polyExp a0 := by
      have htot : p ∣ Sp + Se := hw' ▸ dvd_refl p
      rw [hSp_split, add_assoc] at htot
      exact (Nat.dvd_add_iff_left (dvd_add hdvd_Sp_rest hdvd_Se)).mpr htot
    rcases hdvd_e0 with ⟨q₀, hq₀⟩
    by_cases hq0 : q₀ = 0
    · have he0 : μ.polyExp a0 = 0 := by simp [hq₀, hq0]
      by_cases hSe0 : Se = 0
      · exact Or.inr (Or.inl (tamaki_eq_uOne_of_poly_sum_eq_prime hp hh htr0 he0 (by omega) hSe0))
      · rcases hdvd_Se with ⟨qe, hqe⟩
        have hqe1 : qe = 1 := by
          have hne0 : qe ≠ 0 := fun h0 ↦ hSe0 (by simp [hqe, h0])
          have hle1 : qe ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : p * qe ≤ p * 1) (by omega)
          omega
        have hSe_p : Se = p := by simp [hqe, hqe1]
        exact Or.inr (Or.inr
          (tamaki_eq_xOneZero_of_ext_sum_eq_prime hp hh htr0 (by omega) hSe_p))
    · left
      have hq1 : q₀ = 1 := by
        have hle1 : q₀ ≤ 1 := Nat.le_of_mul_le_mul_left (by omega : p * q₀ ≤ p * 1) (by omega)
        omega
      have he0 : μ.polyExp a0 = p := by simp [hq₀, hq1]
      have hrest0 : ∑ a ∈ Finset.univ.erase a0, μ.polyExp a * p ^ a.val = 0 := by omega
      have hSe0 : Se = 0 := by omega
      refine TamakiTripleLoopMonomial.ext (funext fun a ↦ ?_)
        (funext fun i ↦ funext fun j ↦ tamaki_extMask_eq_false_of_sum_zero (by omega) hSe0 i j)
        htr0
      by_cases ha : a = a0
      · subst ha; rw [tamakiGenUZeroPowP_polyExp]; simpa [a0] using he0
      · simp [show a.val ≠ 0 from fun h0 ↦ ha (Fin.ext h0),
          tamaki_polyExp_eq_zero_of_erase_sum_zero (by omega) hrest0 ha]
  · rintro (rfl | rfl | rfl)
    · exact ⟨isAdmissible_tamakiGenUZeroPowP (by omega), weight_tamakiGenUZeroPowP p h⟩
    · exact ⟨isAdmissible_tamakiGenUOne (by omega), weight_tamakiGenUOne hh⟩
    · exact ⟨isAdmissible_tamakiGenXOneZero (by omega), weight_tamakiGenXOneZero hh⟩

/-- Exact cardinality $3$ of the weight-$p$ admissible basis slice of Tamaki's triple-loop algebra
for every $p \ge 2$ and $h \ge 1$. -/
theorem natCard_weight_eq_prime_tamakiTripleLoopMonomial {p h : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h) :
    Nat.card {μ : TamakiTripleLoopMonomial h // μ.IsAdmissible p ∧ μ.weight p = p} = 3 := by
  let g₀ : {μ : TamakiTripleLoopMonomial h // μ.IsAdmissible p ∧ μ.weight p = p} :=
    ⟨tamakiGenUZeroPowP p h, isAdmissible_tamakiGenUZeroPowP (by omega),
      weight_tamakiGenUZeroPowP p h⟩
  let g₁ : {μ : TamakiTripleLoopMonomial h // μ.IsAdmissible p ∧ μ.weight p = p} :=
    ⟨tamakiGenUOne h, isAdmissible_tamakiGenUOne (by omega), weight_tamakiGenUOne hh⟩
  let g₂ : {μ : TamakiTripleLoopMonomial h // μ.IsAdmissible p ∧ μ.weight p = p} :=
    ⟨tamakiGenXOneZero h, isAdmissible_tamakiGenXOneZero (by omega), weight_tamakiGenXOneZero hh⟩
  have h01 : g₀ ≠ g₁ := fun hEq ↦ by
    have hv := congrFun (congrArg TamakiTripleLoopMonomial.polyExp (congrArg Subtype.val hEq))
      ⟨0, Nat.succ_pos h⟩
    simp [g₀, g₁] at hv; omega
  have h02 : g₀ ≠ g₂ := fun hEq ↦ by
    have hv := congrFun (congrArg TamakiTripleLoopMonomial.polyExp (congrArg Subtype.val hEq))
      ⟨0, Nat.succ_pos h⟩
    simp [g₀, g₂] at hv; omega
  have h12 : g₁ ≠ g₂ := fun hEq ↦ by
    have hv := congrFun (congrArg TamakiTripleLoopMonomial.polyExp (congrArg Subtype.val hEq))
      ⟨1, by omega⟩
    simp [g₁, g₂] at hv
  let f : Fin 3 → {μ : TamakiTripleLoopMonomial h // μ.IsAdmissible p ∧ μ.weight p = p} :=
    fun idx ↦ if idx.1 = 0 then g₀ else if idx.1 = 1 then g₁ else g₂
  have hbij : Function.Bijective f := by
    refine ⟨fun x y heq ↦ ?_, ?_⟩
    · fin_cases x <;> fin_cases y <;>
        simp [f, h01, h01.symm, h02, h02.symm, h12, h12.symm] at heq ⊢
    · rintro ⟨μ, hμ⟩
      rcases (weight_eq_prime_iff_tamakiGenerators hp hh μ).mp hμ with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp

private lemma nontrivial_tamakiTripleLoopMonomial_two :
    Nontrivial (TamakiTripleLoopMonomial 2) :=
  ⟨tamakiGenUZeroPowP 3 2, tamakiGenUOne 2, fun hEq ↦ by
    have h0 := congrFun (congrArg TamakiTripleLoopMonomial.polyExp hEq) ⟨0, by decide⟩
    simp at h0⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `TamakiTripleLoopMonomial.IsAdmissible`. -/
theorem exists_nontrivial_isAdmissible_tamakiTripleLoopMonomial :
    ∃ (_ : Nontrivial (TamakiTripleLoopMonomial 2)) (μ : TamakiTripleLoopMonomial 2),
      μ.IsAdmissible 3 :=
  ⟨nontrivial_tamakiTripleLoopMonomial_two, tamakiGenUOne 2,
    isAdmissible_tamakiGenUOne (by decide)⟩

/-- Negative `[Nontrivial]` non-tautology witness for `TamakiTripleLoopMonomial.IsAdmissible`:
activating $x_{2, 2}$ at height $h = 2$ violates $(i + 1) + j = 4 \le 2$. -/
theorem exists_nontrivial_not_isAdmissible_tamakiTripleLoopMonomial :
    ∃ (_ : Nontrivial (TamakiTripleLoopMonomial 2)) (μ : TamakiTripleLoopMonomial 2),
      ¬ μ.IsAdmissible 3 := by
  refine ⟨nontrivial_tamakiTripleLoopMonomial_two, ⟨fun _ ↦ 0, fun _ _ ↦ true, 0⟩, fun hV ↦ ?_⟩
  have hle := hV.1 ⟨1, by decide⟩ ⟨2, by decide⟩ rfl
  simp at hle

/-- Finite set of Snaith-weight decompositions $\{(i, j) \in \mathbb{N}^2 \mid i + 2j = w\}$
governing Serre's odd-primary even-sphere loop splitting. -/
def serreWeightPairs (w : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter (fun ij ↦ ij.1 + 2 * ij.2 = w)

/-- Definitional unfolding of `serreWeightPairs w`. -/
lemma serreWeightPairs_def (w : ℕ) :
    serreWeightPairs w =
      (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter (fun ij ↦ ij.1 + 2 * ij.2 = w) := rfl

/-- Membership characterization for `serreWeightPairs w`: `(i, j)` lies in `serreWeightPairs w`
if and only if $i + 2 j = w$. -/
@[simp, grind =]
lemma mem_serreWeightPairs_iff {w : ℕ} {ij : ℕ × ℕ} :
    ij ∈ serreWeightPairs w ↔ ij.1 + 2 * ij.2 = w := by
  rw [serreWeightPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- Exact cardinality of `serreWeightPairs w`: there are $\lfloor w / 2 \rfloor + 1$ pairs
$(i, j) \in \mathbb{N}^2$ satisfying $i + 2j = w$. -/
@[simp, grind =]
theorem card_serreWeightPairs (w : ℕ) : (serreWeightPairs w).card = w / 2 + 1 := by
  have hbij : (serreWeightPairs w).card = (Finset.range (w / 2 + 1)).card := by
    refine Finset.card_bij (fun ij _ ↦ ij.2) (fun ij hij ↦ ?_) (fun ij₁ h₁ ij₂ h₂ heq ↦ ?_)
      (fun j hj ↦ ?_)
    · rw [mem_serreWeightPairs_iff] at hij; rw [Finset.mem_range]; omega
    · rw [mem_serreWeightPairs_iff] at h₁ h₂; exact Prod.ext (by omega) heq
    · rw [Finset.mem_range] at hj
      exact ⟨(w - 2 * j, j), mem_serreWeightPairs_iff.mpr (by omega), rfl⟩
  rw [hbij, Finset.card_range]

/-- Ravenel's weight-$p$ loop multiplicity
$\min\!\left(\sum_{i = 0}^{h - 1} p^i, \lfloor n / 2 \rfloor\right)$ (which equals
$\min\!\left(\frac{p^h - 1}{p - 1}, \lfloor n / 2 \rfloor\right)$ for $p \ge 2$) governing the
height-dependence of $K(h)_*(\Omega^n S^{n+1})(p)$. -/
def ravenelLoopWeightPMultiplicity (p h n : ℕ) : ℕ :=
  min (∑ i ∈ Finset.range h, p ^ i) (n / 2)

/-- Definitional unfolding of `ravenelLoopWeightPMultiplicity p h n`. -/
lemma ravenelLoopWeightPMultiplicity_def (p h n : ℕ) :
    ravenelLoopWeightPMultiplicity p h n = min (∑ i ∈ Finset.range h, p ^ i) (n / 2) := rfl

/-- For $p \ge 2$, the geometric sum in `ravenelLoopWeightPMultiplicity` equals
$(p^h - 1)/(p - 1)$. -/
theorem ravenelLoopWeightPMultiplicity_eq_div {p : ℕ} (hp : 2 ≤ p) (h n : ℕ) :
    ravenelLoopWeightPMultiplicity p h n = min ((p ^ h - 1) / (p - 1)) (n / 2) := by
  rw [ravenelLoopWeightPMultiplicity_def]
  congr 1
  have hmul : (∑ i ∈ Finset.range h, p ^ i) * (p - 1) = p ^ h - 1 := by
    induction h with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have h2 : p ^ k * 1 ≤ p ^ k * p := Nat.mul_le_mul_left _ (by omega)
      zify [h1, show 1 ≤ p by omega, show 1 ≤ p ^ k * p by omega]
      ring
  exact Nat.eq_div_of_mul_eq_left (by omega) hmul

/-- Height-invariance of `ravenelLoopWeightPMultiplicity` for $2 \le n \le 3$: for every $p \in
\mathbb{N}$ and height $h \ge 1$, `ravenelLoopWeightPMultiplicity p h n = 1` is independent of
$h$. -/
theorem ravenelLoopWeightPMultiplicity_eq_one_of_le_three {p h n : ℕ}
    (hh : 1 ≤ h) (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    ravenelLoopWeightPMultiplicity p h n = 1 := by
  rw [ravenelLoopWeightPMultiplicity_def, show n / 2 = 1 by omega]
  have hge : 1 ≤ ∑ i ∈ Finset.range h, p ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range h := Finset.mem_range.mpr (by omega)
    calc 1 = p ^ 0 := (pow_zero p).symm
      _ ≤ ∑ i ∈ Finset.range h, p ^ i :=
        Finset.single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _) h0
  exact min_eq_right hge

/-- At height $h = 1$ and $n = 4$ loops, `ravenelLoopWeightPMultiplicity p 1 4 = 1`. -/
@[simp, grind =]
theorem ravenelLoopWeightPMultiplicity_at_four_height_one (p : ℕ) :
    ravenelLoopWeightPMultiplicity p 1 4 = 1 := by
  simp [ravenelLoopWeightPMultiplicity_def]

/-- Strict jump at $n = 4$ loops for heights $h \ge 2$: `ravenelLoopWeightPMultiplicity p h 4 = 2`,
demonstrating height-dependence of $K(h)_*(\Omega^4 S^5)(p)$. -/
theorem ravenelLoopWeightPMultiplicity_at_four_of_two_le {p h : ℕ}
    (hp : 2 ≤ p) (hh : 2 ≤ h) :
    ravenelLoopWeightPMultiplicity p h 4 = 2 := by
  rw [ravenelLoopWeightPMultiplicity_def, show (4 : ℕ) / 2 = 2 by decide]
  have h2_ge : 2 ≤ ∑ i ∈ Finset.range h, p ^ i := by
    have hsub : Finset.range 2 ⊆ Finset.range h := Finset.range_mono hh
    have hsum : ∑ i ∈ Finset.range 2, p ^ i ≤ ∑ i ∈ Finset.range h, p ^ i :=
      Finset.sum_le_sum_of_subset hsub
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsum
    omega
  exact min_eq_right h2_ge

end TamakiAndRavenelCombinatorics

end ChromaticHomotopy
