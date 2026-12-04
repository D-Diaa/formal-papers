module

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finitely Supported Base-$\varphi$ Multiset Representations and Elementary Carries

This module extends `PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic` with general
finitely supported base-$\varphi$ digit representations `PaperLib.BasePhi.Rep := ℤ →₀ ℕ`
(allowing arbitrary nonnegative integer multiplicities at each exponent $i \in \mathbb{Z}$),
their real evaluation `PaperLib.BasePhi.repEval`, value-equivalence `PaperLib.BasePhi.ValueEquiv`
($\doteq$), indicator embedding `PaperLib.BasePhi.ofFinset` bridging to `PaperLib.BasePhi.eval`,
the elementary rewriting steps `PaperLib.BasePhi.doubleCarry`
($2\varphi^k \mapsto \varphi^{k + 1} + \varphi^{k - 2}$) and `PaperLib.BasePhi.goldenShift`
($\varphi^{k + 1} + \varphi^k \mapsto \varphi^{k + 2}$), and set-combinator closure lemmas
(`PaperLib.BasePhi.IsBergman.filter`, `PaperLib.BasePhi.IsBergman.insert`,
`PaperLib.BasePhi.IsBergman.union`).

## Main declarations

- `PaperLib.BasePhi.Rep`, `PaperLib.BasePhi.repEval`, `PaperLib.BasePhi.ValueEquiv`,
  `PaperLib.BasePhi.ofFinset`, `PaperLib.BasePhi.repEval_ofFinset`: general finitely supported
  base-$\varphi$ representations, real evaluation, value-equivalence, and bridge to
  `PaperLib.BasePhi.eval`.
- `PaperLib.BasePhi.doubleCarry`, `PaperLib.BasePhi.doubleCarry_valueEquiv`,
  `PaperLib.BasePhi.goldenShift`, `PaperLib.BasePhi.goldenShift_valueEquiv`: elementary
  base-$\varphi$ carry and shift operations and their value-invariance.
- `PaperLib.BasePhi.IsBergman.filter`, `PaperLib.BasePhi.IsBergman.insert`,
  `PaperLib.BasePhi.IsBergman.union`: closure of `PaperLib.BasePhi.IsBergman` under filtering,
  isolated insertion, and well-separated union.
-/

public section

open scoped goldenRatio

namespace PaperLib.BasePhi

/-! ### General finitely supported base-$\varphi$ representations -/

/-- A general finite base-$\varphi$ representation with arbitrary nonnegative integer digits
indexed by $\mathbb{Z}$. -/
abbrev Rep : Type := ℤ →₀ ℕ

/-- The real value $\sum_{i \in \mathbb{Z}} a_i \varphi^i$ of a general base-$\varphi$
representation. -/
noncomputable def repEval (a : Rep) : ℝ :=
  a.sum fun i c ↦ (c : ℝ) * φ ^ i

/-- Definitional unfolding of `PaperLib.BasePhi.repEval`. -/
theorem repEval_def (a : Rep) : repEval a = a.sum fun i c ↦ (c : ℝ) * φ ^ i := by
  rfl

@[simp, grind =]
theorem repEval_zero : repEval 0 = 0 := by
  simp [repEval]

@[simp, grind =]
theorem repEval_single (i : ℤ) (c : ℕ) : repEval (Finsupp.single i c) = (c : ℝ) * φ ^ i := by
  simp [repEval]

@[simp, grind =]
theorem repEval_add (a b : Rep) : repEval (a + b) = repEval a + repEval b := by
  simp only [repEval]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun i c₁ c₂ ↦ by push_cast; ring)

/-- Two base-$\varphi$ representations are value-equivalent ($a \doteq b$) when they evaluate to
the same real number. -/
def ValueEquiv (a b : Rep) : Prop :=
  repEval a = repEval b

@[inherit_doc] scoped infix:50 " ≐ " => PaperLib.BasePhi.ValueEquiv

/-- Definitional unfolding of `PaperLib.BasePhi.ValueEquiv`. -/
theorem valueEquiv_def (a b : Rep) : (a ≐ b) ↔ repEval a = repEval b :=
  Iff.rfl

theorem valueEquiv_refl (a : Rep) : a ≐ a := by
  rfl

theorem valueEquiv_symm {a b : Rep} (h : a ≐ b) : b ≐ a :=
  h.symm

theorem valueEquiv_trans {a b c : Rep} (hab : a ≐ b) (hbc : b ≐ c) : a ≐ c :=
  hab.trans hbc

/-- Indicator base-$\varphi$ representation `∑ i ∈ S, Finsupp.single i 1` associated with a finite
set of exponents $S \subset \mathbb{Z}$. -/
noncomputable def ofFinset (S : Finset ℤ) : Rep :=
  ∑ i ∈ S, Finsupp.single i 1

/-- Definitional unfolding of `PaperLib.BasePhi.ofFinset`. -/
theorem ofFinset_def (S : Finset ℤ) : ofFinset S = ∑ i ∈ S, Finsupp.single i 1 := by
  rfl

/-- Applying `ofFinset S` at index `i` gives `1` if `i ∈ S` and `0` otherwise. -/
@[simp, grind =]
theorem ofFinset_apply (S : Finset ℤ) (i : ℤ) :
    ofFinset S i = if i ∈ S then 1 else 0 := by
  rw [ofFinset_def]
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih]
    by_cases hia : a = i
    · subst hia
      simp [ha]
    · simp [hia, Ne.symm hia]

/-- Evaluating `PaperLib.BasePhi.ofFinset S` agrees with `PaperLib.BasePhi.eval S`. -/
@[simp, grind =]
theorem repEval_ofFinset (S : Finset ℤ) : repEval (ofFinset S) = eval S := by
  simp only [ofFinset_def, eval_def]
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- Double-carry rewriting step $2\varphi^k \mapsto \varphi^{k + 1} + \varphi^{k - 2}$ on a general
base-$\varphi$ representation when $a_k \ge 2$. -/
noncomputable def doubleCarry (a : Rep) (k : ℤ) : Rep :=
  if 2 ≤ a k then
    a - Finsupp.single k 2 + Finsupp.single (k + 1) 1 + Finsupp.single (k - 2) 1
  else a

/-- Definitional unfolding of `PaperLib.BasePhi.doubleCarry`. -/
theorem doubleCarry_def (a : Rep) (k : ℤ) :
    doubleCarry a k =
      if 2 ≤ a k then
        a - Finsupp.single k 2 + Finsupp.single (k + 1) 1 + Finsupp.single (k - 2) 1
      else a := by
  rfl

/-- Double carry preserves the real value of a base-$\varphi$ representation. -/
theorem doubleCarry_valueEquiv (a : Rep) (k : ℤ) : doubleCarry a k ≐ a := by
  rw [doubleCarry_def, valueEquiv_def]
  split_ifs with h
  · have hsplit : a = (a - Finsupp.single k 2) + Finsupp.single k 2 := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    calc
      repEval (a - Finsupp.single k 2 + Finsupp.single (k + 1) 1 + Finsupp.single (k - 2) 1)
        = repEval (a - Finsupp.single k 2) + (φ ^ (k + 1) + φ ^ (k - 2)) := by
          simp [repEval_add]; ring
      _ = repEval (a - Finsupp.single k 2) + 2 * φ ^ k := by
          rw [← PaperLib.Real.two_mul_goldenRatio_zpow]
      _ = repEval ((a - Finsupp.single k 2) + Finsupp.single k 2) := by
          simp [repEval_add]
      _ = repEval a := congrArg repEval hsplit.symm
  · rfl

/-- Golden-mean shift rewriting step $\varphi^{k + 1} + \varphi^k \mapsto \varphi^{k + 2}$ on a
general base-$\varphi$ representation when $a_k \ge 1$ and $a_{k + 1} \ge 1$. -/
noncomputable def goldenShift (a : Rep) (k : ℤ) : Rep :=
  if 1 ≤ a k ∧ 1 ≤ a (k + 1) then
    a - Finsupp.single k 1 - Finsupp.single (k + 1) 1 + Finsupp.single (k + 2) 1
  else a

/-- Definitional unfolding of `PaperLib.BasePhi.goldenShift`. -/
theorem goldenShift_def (a : Rep) (k : ℤ) :
    goldenShift a k =
      if 1 ≤ a k ∧ 1 ≤ a (k + 1) then
        a - Finsupp.single k 1 - Finsupp.single (k + 1) 1 + Finsupp.single (k + 2) 1
      else a := by
  rfl

/-- Golden-mean shift preserves the real value of a base-$\varphi$ representation. -/
theorem goldenShift_valueEquiv (a : Rep) (k : ℤ) : goldenShift a k ≐ a := by
  rw [goldenShift_def, valueEquiv_def]
  split_ifs with h
  · have hsplit : a = (a - Finsupp.single k 1 - Finsupp.single (k + 1) 1) +
        (Finsupp.single k 1 + Finsupp.single (k + 1) 1) := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hj1 : k = j
      · subst hj1
        have hne : k + 1 ≠ k := by omega
        simp [hne]; omega
      · by_cases hj2 : k + 1 = j
        · subst hj2
          simp [hj1]; omega
        · simp [hj1, hj2]
    calc
      repEval (a - Finsupp.single k 1 - Finsupp.single (k + 1) 1 + Finsupp.single (k + 2) 1)
        = repEval (a - Finsupp.single k 1 - Finsupp.single (k + 1) 1) + φ ^ (k + 2) := by
          simp [repEval_add]
      _ = repEval (a - Finsupp.single k 1 - Finsupp.single (k + 1) 1) + (φ ^ (k + 1) + φ ^ k) := by
          rw [PaperLib.Real.goldenRatio_zpow_add_two]
      _ = repEval ((a - Finsupp.single k 1 - Finsupp.single (k + 1) 1) +
            (Finsupp.single k 1 + Finsupp.single (k + 1) 1)) := by
          simp [repEval_add]; ring
      _ = repEval a := congrArg repEval hsplit.symm
  · rfl

/-! ### Closure lemmas for `PaperLib.BasePhi.IsBergman` -/

/-- Filtering a Bergman set preserves the Bergman property. -/
theorem IsBergman.filter {S : Finset ℤ} (hS : IsBergman S) (p : ℤ → Prop)
    [DecidablePred p] : IsBergman (S.filter p) :=
  hS.subset (Finset.filter_subset p S)

/-- Inserting an exponent `i` whose adjacent exponents `i - 1` and `i + 1` do not belong to `S`
preserves the Bergman property. -/
theorem IsBergman.insert {S : Finset ℤ} (hS : IsBergman S) {i : ℤ}
    (h_prev : i - 1 ∉ S) (h_next : i + 1 ∉ S) : IsBergman (insert i S) := by
  intro j hj hj1
  simp only [Finset.mem_insert] at hj hj1
  rcases hj with rfl | hjS <;> rcases hj1 with hj1eq | hj1S
  · omega
  · exact h_next hj1S
  · exact h_prev (by rwa [show j = i - 1 by omega] at hjS)
  · exact hS j hjS hj1S

/-- The union of two Bergman sets containing no adjacent pair of exponents across them is a
Bergman set. -/
theorem IsBergman.union {S T : Finset ℤ} (hS : IsBergman S) (hT : IsBergman T)
    (hST : ∀ a ∈ S, ∀ b ∈ T, a ≠ b + 1 ∧ b ≠ a + 1) : IsBergman (S ∪ T) := by
  intro i hi hi1
  simp only [Finset.mem_union] at hi hi1
  rcases hi with hiS | hiT <;> rcases hi1 with hi1S | hi1T
  · exact hS i hiS hi1S
  · exact (hST i hiS (i + 1) hi1T).2 rfl
  · exact (hST (i + 1) hi1S i hiT).1 rfl
  · exact hT i hiT hi1T

end PaperLib.BasePhi
