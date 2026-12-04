/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.ComputeDegree

/-!
# Classical Coefficient Root-Magnitude Bounds for Monic Polynomials

This module formalizes the four classical paired lower and upper coefficient bounds on the
moduli of roots of a monic polynomial $p(X) = X^n + \sum_{k=0}^{n-1} a_k X^k \in K[X]$ over a
normed field $K$ (as in Horn and Johnson, *Matrix Analysis*, 2nd ed., 2012, and Marden,
*Geometry of Polynomials*, 1966):

1. **Cauchy's upper and lower bounds** (`PaperLib.Polynomial.cauchyUpperBound`,
   `PaperLib.Polynomial.cauchyLowerBound`):
   $\max(\|a_0\|, \max_{1 \le k < n} (1 + \|a_k\|))$ and
   $\|a_0\| / \max(1, \max_{1 \le k < n} (\|a_0\| + \|a_k\|))$, together with the strict
   inequality criterion $\|z\| < B_{\mathrm{Cau}}^+(p)$ when $n \ge 2$,
   $1 < B_{\mathrm{Cau}}^+(p)$, and $\|a_0\| < B_{\mathrm{Cau}}^+(p)$.
2. **Montel's upper and lower bounds** (`PaperLib.Polynomial.montelUpperBound`,
   `PaperLib.Polynomial.montelLowerBound`):
   $\max(1, \sum_{k=0}^{n-1} \|a_k\|)$ and $\|a_0\| / \max(\|a_0\|, 1 + \sum_{k=1}^{n-1} \|a_k\|)$.
3. **Carmichael--Mason's upper and lower bounds** (`PaperLib.Polynomial.carmichaelMasonUpperBound`,
   `PaperLib.Polynomial.carmichaelMasonLowerBound`):
   $\sqrt{1 + \sum_{k=0}^{n-1} \|a_k\|^2}$ and $\|a_0\| / \sqrt{1 + \sum_{k=0}^{n-1} \|a_k\|^2}$.
4. **Frobenius's upper and lower bounds** (`PaperLib.Polynomial.frobeniusUpperBound`,
   `PaperLib.Polynomial.frobeniusLowerBound`):
   $\sqrt{(n - 1) + \sum_{k=0}^{n-1} \|a_k\|^2}$ and
   $\|a_0\| / \sqrt{1 + (n - 1)\|a_0\|^2 + \sum_{k=1}^{n-1} \|a_k\|^2}$.
5. **Witnesses and sharpness**: exact evaluations on $X - c$, $X^2 - 1$, $X^2 - 2X + 1$, and
   $X^3 + 2X^2 + 3X + 1$.

## Main declarations

* `PaperLib.Polynomial.cauchyUpperBound`, `PaperLib.Polynomial.cauchyLowerBound`,
  `PaperLib.Polynomial.montelUpperBound`, `PaperLib.Polynomial.montelLowerBound`,
  `PaperLib.Polynomial.carmichaelMasonUpperBound`, `PaperLib.Polynomial.carmichaelMasonLowerBound`,
  `PaperLib.Polynomial.frobeniusUpperBound`, `PaperLib.Polynomial.frobeniusLowerBound`.
* `PaperLib.Polynomial.IsRoot.norm_le_cauchyUpperBound`,
  `PaperLib.Polynomial.IsRoot.norm_lt_cauchyUpperBound_of_norm_coeff_zero_lt`,
  `PaperLib.Polynomial.IsRoot.norm_le_montelUpperBound`,
  `PaperLib.Polynomial.IsRoot.norm_le_carmichaelMasonUpperBound`,
  `PaperLib.Polynomial.IsRoot.norm_le_frobeniusUpperBound`.
* `PaperLib.Polynomial.IsRoot.cauchyLowerBound_le_norm`,
  `PaperLib.Polynomial.IsRoot.montelLowerBound_le_norm`,
  `PaperLib.Polynomial.IsRoot.carmichaelMasonLowerBound_le_norm`,
  `PaperLib.Polynomial.IsRoot.frobeniusLowerBound_le_norm`.
* `PaperLib.Polynomial.cauchyUpperBound_X_sq_sub_one`,
  `PaperLib.Polynomial.exists_root_attaining_cauchyUpperBound`,
  `PaperLib.Polynomial.root_bounds_X_sq_sub_two_X_add_one`.
-/

public section

open scoped Polynomial NNReal

namespace PaperLib.Polynomial

open _root_.Polynomial

section Definitions

variable {K : Type*} [NormedField K]

/-- **Cauchy's upper root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`max ‖p.coeff 0‖ (sup_{1 ≤ k < deg⁺ p} (1 + ‖p.coeff k‖))` when `1 ≤ p.natDegree`. -/
noncomputable def cauchyUpperBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    max ‖p.coeff 0‖
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊)

/-- **Cauchy's lower root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`‖p.coeff 0‖ / max 1 (sup_{1 ≤ k < deg⁺ p} (‖p.coeff 0‖ + ‖p.coeff k‖))` otherwise. -/
noncomputable def cauchyLowerBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    ‖p.coeff 0‖ /
      max 1 ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊)

/-- **Montel's upper root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`max 1 (∑ k < deg⁺ p, ‖p.coeff k‖)` when `1 ≤ p.natDegree`. -/
noncomputable def montelUpperBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    max 1 (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖)

/-- **Montel's lower root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`‖p.coeff 0‖ / max ‖p.coeff 0‖ (1 + ∑_{1 ≤ k < deg⁺ p} ‖p.coeff k‖)` otherwise. -/
noncomputable def montelLowerBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    ‖p.coeff 0‖ /
      max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖)

/-- **Carmichael--Mason's upper root bound** for a polynomial `p : K[X]`: `0` when
`p.natDegree = 0`, and `√(1 + ∑_{0 ≤ k < deg⁺ p} ‖p.coeff k‖^2)` when `1 ≤ p.natDegree`. -/
noncomputable def carmichaelMasonUpperBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2)

/-- **Carmichael--Mason's lower root bound** for a polynomial `p : K[X]`: `0` when
`p.natDegree = 0`, and `‖p.coeff 0‖ / √(1 + ∑_{0 ≤ k < deg⁺ p} ‖p.coeff k‖^2)` otherwise. -/
noncomputable def carmichaelMasonLowerBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    ‖p.coeff 0‖ / Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2)

/-- **Frobenius's upper root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`√((deg⁺ p - 1) + ∑_{0 ≤ k < deg⁺ p} ‖p.coeff k‖^2)` when `1 ≤ p.natDegree`. -/
noncomputable def frobeniusUpperBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    Real.sqrt (((p.natDegree - 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2)

/-- **Frobenius's lower root bound** for a polynomial `p : K[X]`: `0` when `p.natDegree = 0`, and
`‖p.coeff 0‖ / √(1 + (deg⁺ p - 1) * ‖p.coeff 0‖^2 + ∑_{1 ≤ k < deg⁺ p} ‖p.coeff k‖^2)`
otherwise. -/
noncomputable def frobeniusLowerBound (p : K[X]) : ℝ :=
  if p.natDegree = 0 then 0 else
    ‖p.coeff 0‖ /
      Real.sqrt (1 + ((p.natDegree - 1 : ℕ) : ℝ) * ‖p.coeff 0‖ ^ 2 +
        ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Polynomial.cauchyUpperBound`. -/
theorem cauchyUpperBound_def (p : K[X]) :
    cauchyUpperBound p = if p.natDegree = 0 then 0 else
      max ‖p.coeff 0‖
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.cauchyLowerBound`. -/
theorem cauchyLowerBound_def (p : K[X]) :
    cauchyLowerBound p = if p.natDegree = 0 then 0 else
      ‖p.coeff 0‖ /
        max 1 ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.montelUpperBound`. -/
theorem montelUpperBound_def (p : K[X]) :
    montelUpperBound p = if p.natDegree = 0 then 0 else
      max 1 (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.montelLowerBound`. -/
theorem montelLowerBound_def (p : K[X]) :
    montelLowerBound p = if p.natDegree = 0 then 0 else
      ‖p.coeff 0‖ /
        max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.carmichaelMasonUpperBound`. -/
theorem carmichaelMasonUpperBound_def (p : K[X]) :
    carmichaelMasonUpperBound p = if p.natDegree = 0 then 0 else
      Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.carmichaelMasonLowerBound`. -/
theorem carmichaelMasonLowerBound_def (p : K[X]) :
    carmichaelMasonLowerBound p = if p.natDegree = 0 then 0 else
      ‖p.coeff 0‖ / Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.frobeniusUpperBound`. -/
theorem frobeniusUpperBound_def (p : K[X]) :
    frobeniusUpperBound p = if p.natDegree = 0 then 0 else
      Real.sqrt (((p.natDegree - 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) := by
  rfl

/-- Definitional unfolding of `PaperLib.Polynomial.frobeniusLowerBound`. -/
theorem frobeniusLowerBound_def (p : K[X]) :
    frobeniusLowerBound p = if p.natDegree = 0 then 0 else
      ‖p.coeff 0‖ /
        Real.sqrt (1 + ((p.natDegree - 1 : ℕ) : ℝ) * ‖p.coeff 0‖ ^ 2 +
          ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖ ^ 2) := by
  rfl

end Definitions

section BasicAPI

variable {K : Type*} [NormedField K]

@[simp, grind =] theorem cauchyUpperBound_zero : cauchyUpperBound (0 : K[X]) = 0 := by
  simp [cauchyUpperBound_def]

@[simp, grind =] theorem cauchyLowerBound_zero : cauchyLowerBound (0 : K[X]) = 0 := by
  simp [cauchyLowerBound_def]

@[simp, grind =] theorem montelUpperBound_zero : montelUpperBound (0 : K[X]) = 0 := by
  simp [montelUpperBound_def]

@[simp, grind =] theorem montelLowerBound_zero : montelLowerBound (0 : K[X]) = 0 := by
  simp [montelLowerBound_def]

@[simp, grind =] theorem carmichaelMasonUpperBound_zero :
    carmichaelMasonUpperBound (0 : K[X]) = 0 := by
  simp [carmichaelMasonUpperBound_def]

@[simp, grind =] theorem carmichaelMasonLowerBound_zero :
    carmichaelMasonLowerBound (0 : K[X]) = 0 := by
  simp [carmichaelMasonLowerBound_def]

@[simp, grind =] theorem frobeniusUpperBound_zero : frobeniusUpperBound (0 : K[X]) = 0 := by
  simp [frobeniusUpperBound_def]

@[simp, grind =] theorem frobeniusLowerBound_zero : frobeniusLowerBound (0 : K[X]) = 0 := by
  simp [frobeniusLowerBound_def]

@[simp, grind =] theorem cauchyUpperBound_C (a : K) : cauchyUpperBound (C a) = 0 := by
  simp [cauchyUpperBound_def]

@[simp, grind =] theorem cauchyLowerBound_C (a : K) : cauchyLowerBound (C a) = 0 := by
  simp [cauchyLowerBound_def]

@[simp, grind =] theorem montelUpperBound_C (a : K) : montelUpperBound (C a) = 0 := by
  simp [montelUpperBound_def]

@[simp, grind =] theorem montelLowerBound_C (a : K) : montelLowerBound (C a) = 0 := by
  simp [montelLowerBound_def]

@[simp, grind =] theorem carmichaelMasonUpperBound_C (a : K) :
    carmichaelMasonUpperBound (C a) = 0 := by
  simp [carmichaelMasonUpperBound_def]

@[simp, grind =] theorem carmichaelMasonLowerBound_C (a : K) :
    carmichaelMasonLowerBound (C a) = 0 := by
  simp [carmichaelMasonLowerBound_def]

@[simp, grind =] theorem frobeniusUpperBound_C (a : K) : frobeniusUpperBound (C a) = 0 := by
  simp [frobeniusUpperBound_def]

@[simp, grind =] theorem frobeniusLowerBound_C (a : K) : frobeniusLowerBound (C a) = 0 := by
  simp [frobeniusLowerBound_def]

@[simp, grind =] theorem cauchyUpperBound_X_sub_C (a : K) :
    cauchyUpperBound (X - C a) = ‖a‖ := by
  simp [cauchyUpperBound_def]

@[simp, grind =] theorem cauchyLowerBound_X_sub_C (a : K) :
    cauchyLowerBound (X - C a) = ‖a‖ := by
  simp [cauchyLowerBound_def]

@[simp, grind =] theorem montelUpperBound_X_sub_C (a : K) :
    montelUpperBound (X - C a) = max 1 ‖a‖ := by
  simp [montelUpperBound_def]

@[simp, grind =] theorem montelLowerBound_X_sub_C (a : K) :
    montelLowerBound (X - C a) = ‖a‖ / max ‖a‖ 1 := by
  simp [montelLowerBound_def]

@[simp, grind =] theorem carmichaelMasonUpperBound_X_sub_C (a : K) :
    carmichaelMasonUpperBound (X - C a) = Real.sqrt (1 + ‖a‖ ^ 2) := by
  simp [carmichaelMasonUpperBound_def]

@[simp, grind =] theorem carmichaelMasonLowerBound_X_sub_C (a : K) :
    carmichaelMasonLowerBound (X - C a) = ‖a‖ / Real.sqrt (1 + ‖a‖ ^ 2) := by
  simp [carmichaelMasonLowerBound_def]

@[simp, grind =] theorem frobeniusUpperBound_X_sub_C (a : K) :
    frobeniusUpperBound (X - C a) = ‖a‖ := by
  simp [frobeniusUpperBound_def, Real.sqrt_sq (norm_nonneg a)]

@[simp, grind =] theorem frobeniusLowerBound_X_sub_C (a : K) :
    frobeniusLowerBound (X - C a) = ‖a‖ := by
  simp [frobeniusLowerBound_def]

@[simp] theorem cauchyUpperBound_nonneg (p : K[X]) : 0 ≤ cauchyUpperBound p := by
  rw [cauchyUpperBound_def]; split_ifs <;> positivity

@[simp] theorem cauchyLowerBound_nonneg (p : K[X]) : 0 ≤ cauchyLowerBound p := by
  rw [cauchyLowerBound_def]; split_ifs <;> positivity

@[simp] theorem montelUpperBound_nonneg (p : K[X]) : 0 ≤ montelUpperBound p := by
  rw [montelUpperBound_def]; split_ifs <;> positivity

@[simp] theorem montelLowerBound_nonneg (p : K[X]) : 0 ≤ montelLowerBound p := by
  rw [montelLowerBound_def]; split_ifs <;> positivity

@[simp] theorem carmichaelMasonUpperBound_nonneg (p : K[X]) :
    0 ≤ carmichaelMasonUpperBound p := by
  rw [carmichaelMasonUpperBound_def]; split_ifs <;> positivity

@[simp] theorem carmichaelMasonLowerBound_nonneg (p : K[X]) :
    0 ≤ carmichaelMasonLowerBound p := by
  rw [carmichaelMasonLowerBound_def]; split_ifs <;> positivity

@[simp] theorem frobeniusUpperBound_nonneg (p : K[X]) : 0 ≤ frobeniusUpperBound p := by
  rw [frobeniusUpperBound_def]; split_ifs <;> positivity

@[simp] theorem frobeniusLowerBound_nonneg (p : K[X]) : 0 ≤ frobeniusLowerBound p := by
  rw [frobeniusLowerBound_def]; split_ifs <;> positivity

/-- When `2 ≤ p.natDegree`, Cauchy's upper bound satisfies `1 ≤ cauchyUpperBound p`. -/
theorem one_le_cauchyUpperBound {p : K[X]} (hp : 2 ≤ p.natDegree) : 1 ≤ cauchyUpperBound p := by
  rw [cauchyUpperBound_def, ite_eq_right (by intro h; omega)]
  have hmem : (1 : ℕ) ∈ Finset.Ico 1 p.natDegree := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : (1 : ℝ≥0) + ‖p.coeff 1‖₊ ≤
      (Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊ :=
    Finset.le_sup (f := fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊) hmem
  have h1 : (1 : ℝ) ≤ ((1 : ℝ≥0) + ‖p.coeff 1‖₊ : ℝ≥0) := by
    exact_mod_cast le_add_of_nonneg_right zero_le
  have h2 : (((1 : ℝ≥0) + ‖p.coeff 1‖₊ : ℝ≥0) : ℝ) ≤
      ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊) := by
    exact_mod_cast hle
  exact h1.trans (h2.trans (le_max_right _ _))

/-- When `2 ≤ p.natDegree`, `carmichaelMasonUpperBound p ≤ frobeniusUpperBound p`. -/
theorem carmichaelMasonUpperBound_le_frobeniusUpperBound {p : K[X]} (hp : 2 ≤ p.natDegree) :
    carmichaelMasonUpperBound p ≤ frobeniusUpperBound p := by
  rw [carmichaelMasonUpperBound_def, frobeniusUpperBound_def,
    ite_eq_right (by intro h; omega), ite_eq_right (by intro h; omega)]
  refine Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)
  exact_mod_cast (by omega : 1 ≤ p.natDegree - 1)

/-- When `2 ≤ p.natDegree`, `frobeniusLowerBound p ≤ carmichaelMasonLowerBound p`. -/
theorem frobeniusLowerBound_le_carmichaelMasonLowerBound {p : K[X]} (hp : 2 ≤ p.natDegree) :
    frobeniusLowerBound p ≤ carmichaelMasonLowerBound p := by
  rw [frobeniusLowerBound_def, carmichaelMasonLowerBound_def,
    ite_eq_right (by intro h; omega), ite_eq_right (by intro h; omega)]
  have hsplit : ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2 =
      ‖p.coeff 0‖ ^ 2 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖ ^ 2 := by
    have hins : insert 0 (Finset.Ico 1 p.natDegree) = Finset.range p.natDegree := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hins, Finset.sum_insert (by simp)]
  have hden_pos : 0 < Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) :=
    Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine div_le_div_of_nonneg_left (norm_nonneg _) hden_pos (Real.sqrt_le_sqrt ?_)
  rw [hsplit, ← add_assoc]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have h1n : (1 : ℝ) ≤ ((p.natDegree - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ p.natDegree - 1)
  exact le_mul_of_one_le_left (sq_nonneg _) h1n

end BasicAPI

section UpperBounds

variable {K : Type*} [NormedField K]

private lemma norm_pow_le_sum_norm_coeff_mul_pow {p : K[X]} (hp : p.Monic) {z : K}
    (hz : p.IsRoot z) :
    ‖z‖ ^ p.natDegree ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k := by
  have heq : z ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k := by
    have h := hz.eq_zero
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  calc ‖z‖ ^ p.natDegree = ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖ := by
          rw [← norm_pow, heq, norm_neg]
    _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow])

private lemma norm_le_cauchyUpperBound_aux {p : K[X]} (hp : p.Monic) (hdeg2 : 2 ≤ p.natDegree)
    {z : K} (hz : p.IsRoot z) (hgt1 : 1 < ‖z‖) (hgeM : cauchyUpperBound p ≤ ‖z‖)
    (hstrict : cauchyUpperBound p < ‖z‖ ∨ ‖p.coeff 0‖ < cauchyUpperBound p) : False := by
  set n := p.natDegree
  set M := cauchyUpperBound p
  set r := ‖z‖
  have hM_eq : M = max ‖p.coeff 0‖
      ↑((Finset.Ico 1 n).sup fun k ↦ (1 : ℝ≥0) + ‖p.coeff k‖₊) := by
    dsimp only [M]
    rw [cauchyUpperBound_def, ite_eq_right (by intro h; omega)]
  have hM1 : 1 ≤ M := one_le_cauchyUpperBound hdeg2
  have ha0 : ‖p.coeff 0‖ ≤ M := hM_eq ▸ le_max_left _ _
  have hak : ∀ k ∈ Finset.Ico 1 n, ‖p.coeff k‖ ≤ M - 1 := fun k hk ↦ by
    have hsup : (1 : ℝ≥0) + ‖p.coeff k‖₊ ≤
        (Finset.Ico 1 n).sup fun j ↦ (1 : ℝ≥0) + ‖p.coeff j‖₊ :=
      Finset.le_sup (f := fun j ↦ (1 : ℝ≥0) + ‖p.coeff j‖₊) hk
    have hcoe : (1 : ℝ) + ‖p.coeff k‖ ≤
        ↑((Finset.Ico 1 n).sup fun j ↦ (1 : ℝ≥0) + ‖p.coeff j‖₊) := by
      exact_mod_cast hsup
    linarith [hM_eq ▸ le_max_right ‖p.coeff 0‖
      ↑((Finset.Ico 1 n).sup fun j ↦ (1 : ℝ≥0) + ‖p.coeff j‖₊)]
  have hsplit : ∑ k ∈ Finset.range n, ‖p.coeff k‖ * r ^ k =
      ‖p.coeff 0‖ + ∑ k ∈ Finset.Ico 1 n, ‖p.coeff k‖ * r ^ k := by
    have hins : insert 0 (Finset.Ico 1 n) = Finset.range n := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hins, Finset.sum_insert (by simp), pow_zero, mul_one]
  have hgeom : (r - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k = r ^ n - r := by
    have hfull : (r - 1) * ∑ k ∈ Finset.range n, r ^ k = r ^ n - 1 := by
      rw [geom_sum_eq hgt1.ne', mul_div_cancel₀ _ (sub_ne_zero.mpr hgt1.ne')]
    have hins : insert 0 (Finset.Ico 1 n) = Finset.range n := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hins, Finset.sum_insert (by simp), pow_zero, mul_add, mul_one] at hfull
    linarith
  have hupper : ∑ k ∈ Finset.range n, ‖p.coeff k‖ * r ^ k ≤
      ‖p.coeff 0‖ + (M - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k := by
    rw [hsplit]
    refine add_le_add le_rfl ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_right (hak k hk) (pow_nonneg (norm_nonneg z) k)
  have htri : r ^ n ≤ ‖p.coeff 0‖ + (M - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k :=
    (norm_pow_le_sum_norm_coeff_mul_pow hp hz).trans hupper
  have hmul : (r - 1) * r ^ n ≤ (r - 1) * (‖p.coeff 0‖ + (M - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k) :=
    mul_le_mul_of_nonneg_left htri (sub_nonneg.mpr hgt1.le)
  have hrhs : (r - 1) * (‖p.coeff 0‖ + (M - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k) =
      (r - 1) * ‖p.coeff 0‖ + (M - 1) * (r ^ n - r) := by
    calc (r - 1) * (‖p.coeff 0‖ + (M - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k)
        = (r - 1) * ‖p.coeff 0‖ + (M - 1) * ((r - 1) * ∑ k ∈ Finset.Ico 1 n, r ^ k) := by ring
      _ = (r - 1) * ‖p.coeff 0‖ + (M - 1) * (r ^ n - r) := by rw [hgeom]
  have hrn_gt1 : 1 < r ^ n := one_lt_pow₀ hgt1 (by omega)
  have hid : (r - 1) * r ^ n - ((r - 1) * ‖p.coeff 0‖ + (M - 1) * (r ^ n - r)) =
      (r ^ n - 1) * (r - M) + (M - ‖p.coeff 0‖) * (r - 1) := by ring
  have hpos : 0 < (r ^ n - 1) * (r - M) + (M - ‖p.coeff 0‖) * (r - 1) := by
    rcases hstrict with hlt | hlt
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hrn_gt1) (sub_pos.mpr hlt))
        (mul_nonneg (sub_nonneg.mpr ha0) (sub_nonneg.mpr hgt1.le))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hrn_gt1.le) (sub_nonneg.mpr hgeM))
        (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgt1))
  rw [hrhs] at hmul
  linarith

private lemma isRoot_eq_X_sub_C_or_two_le {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    p = X - C z ∨ 2 ≤ p.natDegree := by
  rcases Nat.lt_trichotomy p.natDegree 1 with h0 | h1 | h2
  · have hdeg0 : p.natDegree = 0 := Nat.lt_one_iff.mp h0
    have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
    simp [hp1] at hz
  · have hp_eq := hp.eq_X_add_C h1
    have hz_eq : p.coeff 0 = -z := by
      have hev := hz.eq_zero
      rw [hp_eq, eval_add, eval_X, eval_C] at hev
      exact eq_neg_of_add_eq_zero_right hev
    exact Or.inl (by rw [hp_eq, hz_eq, map_neg, ← sub_eq_add_neg])
  · exact Or.inr h2

/-- **Cauchy's upper root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `‖z‖ ≤ cauchyUpperBound p`. -/
theorem IsRoot.norm_le_cauchyUpperBound {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ cauchyUpperBound p := by
  rcases isRoot_eq_X_sub_C_or_two_le hp hz with rfl | h2
  · rw [cauchyUpperBound_X_sub_C]
  · by_contra! hgt
    have hgt1 : 1 < ‖z‖ := (one_le_cauchyUpperBound (by omega : 2 ≤ p.natDegree)).trans_lt hgt
    exact norm_le_cauchyUpperBound_aux hp h2 hz hgt1 hgt.le (Or.inl hgt)

/-- **Strict Cauchy upper root bound.** If `p : K[X]` is monic with `2 ≤ p.natDegree`,
`1 < cauchyUpperBound p`, and `‖p.coeff 0‖ < cauchyUpperBound p`, then every root `z : K` of `p`
satisfies strictly `‖z‖ < cauchyUpperBound p`. -/
theorem IsRoot.norm_lt_cauchyUpperBound_of_norm_coeff_zero_lt {p : K[X]} (hp : p.Monic)
    (hdeg2 : 2 ≤ p.natDegree) (hcauchy1 : 1 < cauchyUpperBound p)
    (hc0 : ‖p.coeff 0‖ < cauchyUpperBound p) {z : K} (hz : p.IsRoot z) :
    ‖z‖ < cauchyUpperBound p := by
  refine lt_of_le_of_ne (IsRoot.norm_le_cauchyUpperBound hp hz) fun heq ↦ ?_
  have hgt1 : 1 < ‖z‖ := heq.symm ▸ hcauchy1
  exact norm_le_cauchyUpperBound_aux hp hdeg2 hz hgt1 heq.symm.le (Or.inr hc0)

/-- **Montel's upper root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `‖z‖ ≤ montelUpperBound p`. -/
theorem IsRoot.norm_le_montelUpperBound {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ montelUpperBound p := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hpos
  · have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
    simp [hp1] at hz
  · rw [montelUpperBound_def, ite_eq_right (by intro h; omega)]
    rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
    · exact hle1.trans (le_max_left _ _)
    · have htri := norm_pow_le_sum_norm_coeff_mul_pow hp hz
      have hsum : ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ k ≤
          (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ p.natDegree - 1 := Nat.lt_succ_iff.mp
          ((Finset.mem_range.mp hk).trans_le (by omega))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt1.le hkn) (norm_nonneg _)
      have hpow : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      have hmul : ‖z‖ * ‖z‖ ^ (p.natDegree - 1) ≤
          (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) :=
        hpow ▸ htri.trans hsum
      have hpow_pos : 0 < ‖z‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
      exact ((mul_le_mul_iff_left₀ hpow_pos).mp hmul).trans (le_max_right _ _)

/-- **Carmichael--Mason's upper root bound theorem.** Every root `z : K` of a monic polynomial
`p : K[X]` satisfies `‖z‖ ≤ carmichaelMasonUpperBound p`. -/
theorem IsRoot.norm_le_carmichaelMasonUpperBound {p : K[X]} (hp : p.Monic) {z : K}
    (hz : p.IsRoot z) : ‖z‖ ≤ carmichaelMasonUpperBound p := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hpos
  · have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
    simp [hp1] at hz
  · rw [carmichaelMasonUpperBound_def, ite_eq_right (by intro h; omega)]
    set S₂ := ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2
    rcases le_or_gt ‖z‖ 1 with hle1 | hgt1
    · exact Real.le_sqrt_of_sq_le ((pow_le_one₀ (norm_nonneg _) hle1).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    · have htri := norm_pow_le_sum_norm_coeff_mul_pow hp hz
      have hsq : (‖z‖ ^ p.natDegree) ^ 2 ≤
          S₂ * ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ k) ^ 2 := by
        refine (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) htri 2).trans ?_
        simpa only [S₂] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range p.natDegree)
            (fun k ↦ ‖p.coeff k‖) (fun k ↦ ‖z‖ ^ k)
      have hgeom : (‖z‖ ^ 2 - 1) * ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ k) ^ 2 =
          (‖z‖ ^ 2) ^ p.natDegree - 1 := by
        have hne : ‖z‖ ^ 2 ≠ 1 := ne_of_gt (one_lt_pow₀ hgt1 two_ne_zero)
        have hsum_eq : ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ k) ^ 2 =
            ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ 2) ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq, geom_sum_eq hne, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
      have hz2_gt1 : 1 < ‖z‖ ^ 2 := one_lt_pow₀ hgt1 two_ne_zero
      have hz2n_pos : 0 < (‖z‖ ^ 2) ^ p.natDegree := pow_pos (by positivity) _
      have hmul : (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2) ^ p.natDegree ≤ S₂ * ((‖z‖ ^ 2) ^ p.natDegree - 1) := by
        calc (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2) ^ p.natDegree
            = (‖z‖ ^ 2 - 1) * (‖z‖ ^ p.natDegree) ^ 2 := by ring
          _ ≤ (‖z‖ ^ 2 - 1) * (S₂ * ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ k) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hz2_gt1.le)
          _ = S₂ * ((‖z‖ ^ 2 - 1) * ∑ k ∈ Finset.range p.natDegree, (‖z‖ ^ k) ^ 2) := by ring
          _ = S₂ * ((‖z‖ ^ 2) ^ p.natDegree - 1) := by rw [hgeom]
      have hS2_le : S₂ * ((‖z‖ ^ 2) ^ p.natDegree - 1) ≤ S₂ * (‖z‖ ^ 2) ^ p.natDegree :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hfin : ‖z‖ ^ 2 - 1 ≤ S₂ := (mul_le_mul_iff_left₀ hz2n_pos).mp (hmul.trans hS2_le)
      exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Frobenius's upper root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `‖z‖ ≤ frobeniusUpperBound p`. -/
theorem IsRoot.norm_le_frobeniusUpperBound {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    ‖z‖ ≤ frobeniusUpperBound p := by
  rcases isRoot_eq_X_sub_C_or_two_le hp hz with rfl | h2
  · rw [frobeniusUpperBound_X_sub_C]
  · exact (IsRoot.norm_le_carmichaelMasonUpperBound hp hz).trans
      (carmichaelMasonUpperBound_le_frobeniusUpperBound h2)

end UpperBounds

section LowerBounds

variable {K : Type*} [NormedField K]

private noncomputable def reciprocalMonic (p : K[X]) : K[X] :=
  X ^ p.natDegree +
    ∑ j ∈ Finset.range p.natDegree, C (p.coeff (p.natDegree - j) * (p.coeff 0)⁻¹) * X ^ j

private lemma coeff_reciprocalMonic_lt (p : K[X]) {j : ℕ} (hj : j < p.natDegree) :
    (reciprocalMonic p).coeff j = p.coeff (p.natDegree - j) * (p.coeff 0)⁻¹ := by
  simp only [reciprocalMonic, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [ite_eq_right hj.ne, zero_add, Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro b _ hbj; exact ite_eq_right hbj.symm
  · intro hjmem; exact absurd (Finset.mem_range.mpr hj) hjmem

private lemma coeff_reciprocalMonic_eq (p : K[X]) :
    (reciprocalMonic p).coeff p.natDegree = 1 := by
  simp only [reciprocalMonic, coeff_add, coeff_X_pow, ↓reduceIte, finsetSum_coeff,
    coeff_C_mul_X_pow]
  have h0 : ∑ x ∈ Finset.range p.natDegree,
      (if p.natDegree = x then p.coeff (p.natDegree - x) * (p.coeff 0)⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Finset.mem_range.mp hx).ne'
  rw [h0, add_zero]

private lemma coeff_reciprocalMonic_gt (p : K[X]) {j : ℕ} (hj : p.natDegree < j) :
    (reciprocalMonic p).coeff j = 0 := by
  simp only [reciprocalMonic, coeff_add, coeff_X_pow, ite_eq_right hj.ne',
    zero_add, finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by
    have := Finset.mem_range.mp hx; omega)

private lemma natDegree_reciprocalMonic (p : K[X]) :
    (reciprocalMonic p).natDegree = p.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun _ h ↦ coeff_reciprocalMonic_gt p h)
    (by rw [coeff_reciprocalMonic_eq]; exact one_ne_zero)

private lemma monic_reciprocalMonic (p : K[X]) : (reciprocalMonic p).Monic := by
  rw [Monic, leadingCoeff, natDegree_reciprocalMonic, coeff_reciprocalMonic_eq]

private lemma isRoot_inv_reciprocalMonic {p : K[X]} (hp : p.Monic) (hc0 : p.coeff 0 ≠ 0)
    {z : K} (hz : p.IsRoot z) : (reciprocalMonic p).IsRoot z⁻¹ := by
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    exact hc0 (by simpa [_root_.Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] using hz)
  have hpos : 0 < p.natDegree := by
    by_contra! h0
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero h0
    have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
    simp [hp1] at hz
  rw [_root_.Polynomial.IsRoot.def, eval_eq_sum_range, natDegree_reciprocalMonic,
    Finset.sum_range_succ, coeff_reciprocalMonic_eq, one_mul]
  have hsum : ∑ j ∈ Finset.range p.natDegree, (reciprocalMonic p).coeff j * (z⁻¹) ^ j =
      (p.coeff 0)⁻¹ * (z⁻¹) ^ p.natDegree *
        ∑ k ∈ Finset.Ico 1 (p.natDegree + 1), p.coeff k * z ^ k := by
    have hpt : ∀ j ∈ Finset.range p.natDegree,
        (reciprocalMonic p).coeff j * (z⁻¹) ^ j =
          (p.coeff 0)⁻¹ * (z⁻¹) ^ p.natDegree *
            (p.coeff (p.natDegree - j) * z ^ (p.natDegree - j)) := by
      intro j hj
      have hjlt : j < p.natDegree := Finset.mem_range.mp hj
      rw [coeff_reciprocalMonic_lt p hjlt]
      have hpow : (z⁻¹) ^ p.natDegree * z ^ (p.natDegree - j) = (z⁻¹) ^ j := by
        rw [inv_pow, inv_pow]
        have hmul : z ^ (p.natDegree - j) * z ^ j = z ^ p.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hjlt.le]
        rw [← hmul, mul_inv, mul_comm (z ^ (p.natDegree - j))⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hz_ne), mul_one]
      calc p.coeff (p.natDegree - j) * (p.coeff 0)⁻¹ * (z⁻¹) ^ j
          = (p.coeff 0)⁻¹ * p.coeff (p.natDegree - j) *
              ((z⁻¹) ^ p.natDegree * z ^ (p.natDegree - j)) := by rw [hpow]; ring
        _ = (p.coeff 0)⁻¹ * (z⁻¹) ^ p.natDegree *
              (p.coeff (p.natDegree - j) * z ^ (p.natDegree - j)) := by ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ p.natDegree - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨p.natDegree - k, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hsum]
  have hp_sum : ∑ k ∈ Finset.Ico 1 (p.natDegree + 1), p.coeff k * z ^ k = -(p.coeff 0) := by
    have hev := hz.eq_zero
    rw [eval_eq_sum_range] at hev
    have hins : insert 0 (Finset.Ico 1 (p.natDegree + 1)) = Finset.range (p.natDegree + 1) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hins, Finset.sum_insert (by simp), pow_zero, mul_one] at hev
    exact eq_neg_of_add_eq_zero_right hev
  rw [hp_sum]
  calc (p.coeff 0)⁻¹ * (z⁻¹) ^ p.natDegree * -p.coeff 0 + (z⁻¹) ^ p.natDegree
      = -((p.coeff 0)⁻¹ * p.coeff 0) * (z⁻¹) ^ p.natDegree + (z⁻¹) ^ p.natDegree := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hc0]; ring

private lemma reciprocalMonic_coeff_zero (p : K[X]) (hp : p.Monic) (hpos : 0 < p.natDegree) :
    (reciprocalMonic p).coeff 0 = (p.coeff 0)⁻¹ := by
  rw [coeff_reciprocalMonic_lt p hpos, Nat.sub_zero, ← leadingCoeff, hp.leadingCoeff, one_mul]

private lemma reciprocalMonic_coeff_Ico (p : K[X]) {k : ℕ} (hk : k < p.natDegree) :
    (reciprocalMonic p).coeff k = p.coeff (p.natDegree - k) * (p.coeff 0)⁻¹ :=
  coeff_reciprocalMonic_lt p hk

private lemma isRoot_lower_setup {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    0 < p.natDegree := by
  by_contra! h0
  have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero h0
  have hp1 : p = 1 := hp.natDegree_eq_zero.mp hdeg0
  simp [hp1] at hz

/-- **Cauchy's lower root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `cauchyLowerBound p ≤ ‖z‖`. -/
theorem IsRoot.cauchyLowerBound_le_norm {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    cauchyLowerBound p ≤ ‖z‖ := by
  have hpos := isRoot_lower_setup hp hz
  rw [cauchyLowerBound_def, ite_eq_right (by intro h; omega)]
  rcases eq_or_ne (p.coeff 0) 0 with hc0 | hc0
  · simp [hc0]
  · have hz_ne : z ≠ 0 := fun hz0 ↦
      hc0 (by simpa [hz0, _root_.Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] using hz)
    have hrec := IsRoot.norm_le_cauchyUpperBound (monic_reciprocalMonic p)
      (isRoot_inv_reciprocalMonic hp hc0 hz)
    rw [cauchyUpperBound_def, natDegree_reciprocalMonic, ite_eq_right (by intro h; omega),
      reciprocalMonic_coeff_zero p hp hpos, norm_inv, norm_inv] at hrec
    have hden_pos : 0 < max (1 : ℝ)
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) := by
      positivity
    have hupper_eq : max ‖p.coeff 0‖⁻¹
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖(reciprocalMonic p).coeff k‖₊) ≤
        ‖p.coeff 0‖⁻¹ * max (1 : ℝ)
          ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) := by
      refine max_le ?_ ?_
      · exact le_mul_of_one_le_right (inv_nonneg.mpr (norm_nonneg _)) (le_max_left _ _)
      · have hsup_le :
            ((Finset.Ico 1 p.natDegree).sup fun k ↦ (1 : ℝ≥0) + ‖(reciprocalMonic p).coeff k‖₊) ≤
              ‖p.coeff 0‖₊⁻¹ *
                (Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊ := by
          refine Finset.sup_le fun j hj ↦ ?_
          have hj_lt : j < p.natDegree := (Finset.mem_Ico.mp hj).2
          have hj_pos : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hrev_mem : p.natDegree - j ∈ Finset.Ico 1 p.natDegree :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hterm : (1 : ℝ≥0) + ‖(reciprocalMonic p).coeff j‖₊ =
              ‖p.coeff 0‖₊⁻¹ * (‖p.coeff 0‖₊ + ‖p.coeff (p.natDegree - j)‖₊) := by
            rw [reciprocalMonic_coeff_Ico p hj_lt, nnNorm_mul, nnNorm_inv, mul_add,
              inv_mul_cancel₀ (nnNorm_ne_zero_iff.mpr hc0), mul_comm ‖p.coeff 0‖₊⁻¹]
          rw [hterm]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup (f := fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) hrev_mem) zero_le
        have hcoe : (↑((Finset.Ico 1 p.natDegree).sup
              fun k ↦ (1 : ℝ≥0) + ‖(reciprocalMonic p).coeff k‖₊) : ℝ) ≤
            ‖p.coeff 0‖⁻¹ *
              ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) := by
          exact_mod_cast hsup_le
        exact hcoe.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (inv_nonneg.mpr (norm_nonneg _)))
    have hinv_le : ‖z‖⁻¹ ≤ ‖p.coeff 0‖⁻¹ * max (1 : ℝ)
        ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) :=
      hrec.trans hupper_eq
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
    rw [div_le_iff₀ hden_pos]
    calc ‖p.coeff 0‖ = (‖z‖ * ‖z‖⁻¹) * ‖p.coeff 0‖ := by
          rw [mul_inv_cancel₀ hz_pos.ne', one_mul]
      _ ≤ ‖z‖ * (‖p.coeff 0‖⁻¹ * max (1 : ℝ)
            ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊)) *
            ‖p.coeff 0‖ := by
          gcongr
      _ = ‖z‖ * max (1 : ℝ)
            ↑((Finset.Ico 1 p.natDegree).sup fun k ↦ ‖p.coeff 0‖₊ + ‖p.coeff k‖₊) := by
          field_simp [hc0_pos.ne']

/-- **Montel's lower root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `montelLowerBound p ≤ ‖z‖`. -/
theorem IsRoot.montelLowerBound_le_norm {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    montelLowerBound p ≤ ‖z‖ := by
  have hpos := isRoot_lower_setup hp hz
  rw [montelLowerBound_def, ite_eq_right (by intro h; omega)]
  rcases eq_or_ne (p.coeff 0) 0 with hc0 | hc0
  · simp [hc0]
  · have hz_ne : z ≠ 0 := fun hz0 ↦
      hc0 (by simpa [hz0, _root_.Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] using hz)
    have hrec := IsRoot.norm_le_montelUpperBound (monic_reciprocalMonic p)
      (isRoot_inv_reciprocalMonic hp hc0 hz)
    rw [montelUpperBound_def, natDegree_reciprocalMonic, ite_eq_right (by intro h; omega),
      norm_inv] at hrec
    have hsum_split : ∑ k ∈ Finset.range p.natDegree, ‖(reciprocalMonic p).coeff k‖ =
        ‖p.coeff 0‖⁻¹ + ‖p.coeff 0‖⁻¹ * ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖ := by
      have hins : insert 0 (Finset.Ico 1 p.natDegree) = Finset.range p.natDegree := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [← hins, Finset.sum_insert (by simp), reciprocalMonic_coeff_zero p hp hpos, norm_inv]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ p.natDegree - j) ?_ ?_ ?_ fun j hj ↦ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨p.natDegree - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · have hjlt : j < p.natDegree := (Finset.mem_Ico.mp hj).2
        rw [reciprocalMonic_coeff_Ico p hjlt, norm_mul, norm_inv, mul_comm]
    rw [hsum_split] at hrec
    have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
    have hden_pos : 0 < max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖) := by
      positivity
    have hinv_le : ‖z‖⁻¹ ≤ ‖p.coeff 0‖⁻¹ *
        max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖) := by
      refine hrec.trans (max_le ?_ ?_)
      · calc (1 : ℝ) = ‖p.coeff 0‖⁻¹ * ‖p.coeff 0‖ := (inv_mul_cancel₀ hc0_pos.ne').symm
          _ ≤ ‖p.coeff 0‖⁻¹ * _ :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hc0_pos.le)
      · calc ‖p.coeff 0‖⁻¹ + ‖p.coeff 0‖⁻¹ * ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖
            = ‖p.coeff 0‖⁻¹ * (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖) := by ring
          _ ≤ ‖p.coeff 0‖⁻¹ * _ :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hc0_pos.le)
    rw [div_le_iff₀ hden_pos]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    calc ‖p.coeff 0‖ = (‖z‖ * ‖z‖⁻¹) * ‖p.coeff 0‖ := by rw [mul_inv_cancel₀ hz_pos.ne', one_mul]
      _ ≤ ‖z‖ * (‖p.coeff 0‖⁻¹ *
            max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖)) *
            ‖p.coeff 0‖ := by gcongr
      _ = ‖z‖ * max ‖p.coeff 0‖ (1 + ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖) := by
          field_simp [hc0_pos.ne']

/-- **Carmichael--Mason's lower root bound theorem.** Every root `z : K` of a monic polynomial
`p : K[X]` satisfies `carmichaelMasonLowerBound p ≤ ‖z‖`. -/
theorem IsRoot.carmichaelMasonLowerBound_le_norm {p : K[X]} (hp : p.Monic) {z : K}
    (hz : p.IsRoot z) : carmichaelMasonLowerBound p ≤ ‖z‖ := by
  have hpos := isRoot_lower_setup hp hz
  rw [carmichaelMasonLowerBound_def, ite_eq_right (by intro h; omega)]
  rcases eq_or_ne (p.coeff 0) 0 with hc0 | hc0
  · simp [hc0]
  · have hz_ne : z ≠ 0 := fun hz0 ↦
      hc0 (by simpa [hz0, _root_.Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero] using hz)
    have hrec := IsRoot.norm_le_carmichaelMasonUpperBound (monic_reciprocalMonic p)
      (isRoot_inv_reciprocalMonic hp hc0 hz)
    rw [carmichaelMasonUpperBound_def, natDegree_reciprocalMonic,
      ite_eq_right (by intro h; omega), norm_inv] at hrec
    have hsum_split : ∑ k ∈ Finset.range p.natDegree, ‖(reciprocalMonic p).coeff k‖ ^ 2 =
        (‖p.coeff 0‖ ^ 2)⁻¹ +
          (‖p.coeff 0‖ ^ 2)⁻¹ * ∑ k ∈ Finset.Ico 1 p.natDegree, ‖p.coeff k‖ ^ 2 := by
      have hins : insert 0 (Finset.Ico 1 p.natDegree) = Finset.range p.natDegree := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [← hins, Finset.sum_insert (by simp), reciprocalMonic_coeff_zero p hp hpos,
        norm_inv, inv_pow]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ p.natDegree - j) ?_ ?_ ?_ fun j hj ↦ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨p.natDegree - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · have hjlt : j < p.natDegree := (Finset.mem_Ico.mp hj).2
        rw [reciprocalMonic_coeff_Ico p hjlt, norm_mul, norm_inv, mul_pow, inv_pow, mul_comm]
    have hden_eq : 1 + ∑ k ∈ Finset.range p.natDegree, ‖(reciprocalMonic p).coeff k‖ ^ 2 =
        (‖p.coeff 0‖ ^ 2)⁻¹ * (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) := by
      have hins : insert 0 (Finset.Ico 1 p.natDegree) = Finset.range p.natDegree := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [hsum_split, ← hins, Finset.sum_insert (by simp)]
      have hc0_sq : ‖p.coeff 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc0)
      field_simp [hc0_sq]
      ring
    rw [hden_eq, Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg _)),
      Real.sqrt_inv (‖p.coeff 0‖ ^ 2), Real.sqrt_sq (norm_nonneg _)] at hrec
    have hc0_pos : 0 < ‖p.coeff 0‖ := norm_pos_iff.mpr hc0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hden_pos : 0 < Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) :=
      Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [div_le_iff₀ hden_pos]
    calc ‖p.coeff 0‖ = (‖z‖ * ‖z‖⁻¹) * ‖p.coeff 0‖ := by rw [mul_inv_cancel₀ hz_pos.ne', one_mul]
      _ ≤ ‖z‖ * (‖p.coeff 0‖⁻¹ * Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2)) *
            ‖p.coeff 0‖ := by gcongr
      _ = ‖z‖ * Real.sqrt (1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ ^ 2) := by
          field_simp [hc0_pos.ne']

/-- **Frobenius's lower root bound theorem.** Every root `z : K` of a monic polynomial `p : K[X]`
satisfies `frobeniusLowerBound p ≤ ‖z‖`. -/
theorem IsRoot.frobeniusLowerBound_le_norm {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z) :
    frobeniusLowerBound p ≤ ‖z‖ := by
  rcases isRoot_eq_X_sub_C_or_two_le hp hz with rfl | h2
  · rw [frobeniusLowerBound_X_sub_C]
  · exact (frobeniusLowerBound_le_carmichaelMasonLowerBound h2).trans
      (IsRoot.carmichaelMasonLowerBound_le_norm hp hz)

end LowerBounds

section Witnesses

/-- Exact Cauchy bounds and sharpness witness on `X ^ 2 - 1 : ℂ[X]`: `cauchyUpperBound = 1`,
`cauchyLowerBound = 1`, and `z = 1` attains `‖z‖ = cauchyUpperBound`. -/
theorem cauchyUpperBound_X_sq_sub_one :
    let p : ℂ[X] := X ^ 2 - 1
    cauchyUpperBound p = 1 ∧ cauchyLowerBound p = 1 := by
  intro p
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = -1 := by simp [p]
  have hc1 : p.coeff 1 = 0 := by simp [p, coeff_one]
  have hn0 : ‖p.coeff 0‖ = 1 := by simp [hc0]
  have hnn0 : ‖p.coeff 0‖₊ = 1 := by simp [hc0]
  have hnn1 : ‖p.coeff 1‖₊ = 0 := by simp [hc1]
  have hico : Finset.Ico 1 2 = {1} := rfl
  rw [cauchyUpperBound_def, cauchyLowerBound_def]
  simp only [hdeg, OfNat.ofNat_ne_zero, ↓reduceIte, hico, Finset.sup_singleton,
    hn0, hnn0, hnn1]
  norm_num

/-- Sharpness witness showing `1 < cauchyUpperBound p` cannot be omitted in
`IsRoot.norm_lt_cauchyUpperBound_of_norm_coeff_zero_lt`: `p(X) = X ^ 2 - 1` has `p.IsRoot 1` and
`‖(1 : ℂ)‖ = cauchyUpperBound p`. -/
theorem exists_root_attaining_cauchyUpperBound :
    ∃ (p : ℂ[X]) (z : ℂ), p.Monic ∧ 2 ≤ p.natDegree ∧ p.IsRoot z ∧
      ‖z‖ = cauchyUpperBound p := by
  refine ⟨X ^ 2 - 1, 1, monic_X_pow_sub_C 1 two_ne_zero, ?_, ?_, ?_⟩
  · have hdeg : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    exact hdeg.ge
  · simp [_root_.Polynomial.IsRoot.def]
  · rw [cauchyUpperBound_X_sq_sub_one.1, norm_one]

/-- Non-vacuity witness on `X ^ 2 - 2 * X + 1 : ℂ[X]`: exact evaluations of all eight bounds and
strict inclusion `1 / 3 < ‖1‖ < 3`. -/
theorem root_bounds_X_sq_sub_two_X_add_one :
    let p : ℂ[X] := X ^ 2 - 2 * X + 1
    cauchyUpperBound p = 3 ∧ cauchyLowerBound p = 1 / 3 ∧
      montelUpperBound p = 3 ∧ montelLowerBound p = 1 / 3 ∧
      carmichaelMasonUpperBound p = Real.sqrt 6 ∧
      carmichaelMasonLowerBound p = 1 / Real.sqrt 6 ∧
      frobeniusUpperBound p = Real.sqrt 6 ∧
      frobeniusLowerBound p = 1 / Real.sqrt 6 ∧
      p.IsRoot 1 ∧ cauchyLowerBound p < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < cauchyUpperBound p := by
  intro p
  have hdeg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = -2 := by simp [p, coeff_one]
  have hn0 : ‖p.coeff 0‖ = 1 := by simp [hc0]
  have hn1 : ‖p.coeff 1‖ = 2 := by rw [hc1, norm_neg]; norm_num
  have hnn0 : ‖p.coeff 0‖₊ = 1 := by simp [hc0]
  have hnn1 : ‖p.coeff 1‖₊ = 2 := NNReal.coe_inj.mp hn1
  have hico : Finset.Ico 1 2 = {1} := rfl
  have hrng : Finset.range 2 = {0, 1} := by decide
  rw [cauchyUpperBound_def, cauchyLowerBound_def, montelUpperBound_def, montelLowerBound_def,
    carmichaelMasonUpperBound_def, carmichaelMasonLowerBound_def,
    frobeniusUpperBound_def, frobeniusLowerBound_def]
  simp only [hdeg, OfNat.ofNat_ne_zero, ↓reduceIte, hico, hrng, Finset.sup_singleton,
    Finset.sum_singleton, Finset.sum_pair zero_ne_one, hn0, hn1, hnn0, hnn1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by simp [p, _root_.Polynomial.IsRoot.def]; norm_num, by norm_num,
    by norm_num⟩

/-- Non-vacuity witness on the degree-3 polynomial `X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℂ[X]`. -/
private theorem root_bounds_cubic_witness :
    let p : ℂ[X] := X ^ 3 + 2 * X ^ 2 + 3 * X + 1
    cauchyUpperBound p = 4 ∧ cauchyLowerBound p = 1 / 4 ∧
      montelUpperBound p = 6 ∧ montelLowerBound p = 1 / 6 ∧
      carmichaelMasonUpperBound p = Real.sqrt 15 ∧
      carmichaelMasonLowerBound p = 1 / Real.sqrt 15 ∧
      frobeniusUpperBound p = 4 ∧ frobeniusLowerBound p = 1 / 4 := by
  intro p
  have hdeg : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = 3 := by simp [p, coeff_one]
  have hc2 : p.coeff 2 = 2 := by simp [p, coeff_one, coeff_X]
  have hn0 : ‖p.coeff 0‖ = 1 := by simp [hc0]
  have hn1 : ‖p.coeff 1‖ = 3 := by rw [hc1]; norm_num
  have hn2 : ‖p.coeff 2‖ = 2 := by rw [hc2]; norm_num
  have hnn0 : ‖p.coeff 0‖₊ = 1 := by simp [hc0]
  have hnn1 : ‖p.coeff 1‖₊ = 3 := NNReal.coe_inj.mp hn1
  have hnn2 : ‖p.coeff 2‖₊ = 2 := NNReal.coe_inj.mp hn2
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  have hrng : Finset.range 3 = {0, 1, 2} := by decide
  have hsum_ico : ∀ f : ℕ → ℝ, (∑ k ∈ ({1, 2} : Finset ℕ), f k) = f 1 + f 2 := fun f ↦
    Finset.sum_pair (by decide)
  have hsum_rng : ∀ f : ℕ → ℝ, (∑ k ∈ ({0, 1, 2} : Finset ℕ), f k) = f 0 + f 1 + f 2 := fun f ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
  rw [cauchyUpperBound_def, cauchyLowerBound_def, montelUpperBound_def, montelLowerBound_def,
    carmichaelMasonUpperBound_def, carmichaelMasonLowerBound_def,
    frobeniusUpperBound_def, frobeniusLowerBound_def]
  simp only [hdeg, OfNat.ofNat_ne_zero, ↓reduceIte, hico, hrng, Finset.sup_insert,
    Finset.sup_singleton, hsum_ico, hsum_rng, hn0, hn1, hn2, hnn0, hnn1, hnn2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show ((3 : ℕ) - 1 : ℕ) = 2 by rfl]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [show ((3 : ℕ) - 1 : ℕ) = 2 by rfl]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

end Witnesses

end PaperLib.Polynomial
