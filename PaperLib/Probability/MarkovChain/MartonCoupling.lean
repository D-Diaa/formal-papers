/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Marton Couplings, Dependent MGF, and Schur Oscillation Bounds

Marton's coupling inequality on finite dependent products `(i : Fin m) → α i`, dependent
bounded-differences MGF and McDiarmid tail inequalities, the Schur-test quadratic bound for
upper-triangular geometric mixing sums, and a dependent binary non-vacuity/tightness witness.

## Main declarations

* `ProbabilityTheory.prefixSliceMass`, `ProbabilityTheory.prefixCondWeight` (`_def`, `_nonneg`,
  `sum_prefixCondWeight`, `isProbDist_prefixCondWeight`, `_apply_of_lt_ne`,
  `prefixSliceMass_zero_eq_sum`): prefix slice masses and conditional laws.
* `ProbabilityTheory.IsMartonCoupling`, `ProbabilityTheory.FiniteMartonCoupling`,
  `ProbabilityTheory.FiniteMartonCoupling.isMarton`: Marton coupling predicate and kernel-bundled
  type.
* `ProbabilityTheory.sum_schur_osc_sq_le`: Schur-test geometric mixing quadratic bound.
* `ProbabilityTheory.martonCoupling_mgf_le`,
  `ProbabilityTheory.martonCoupling_measureReal_abs_sub_integral_ge_le`:
  Marton's dependent bounded-differences MGF and McDiarmid concentration inequalities.
* `ProbabilityTheory.exists_martonCoupling_nonvacuous_witness`:
  concrete dependent `Fin 2 → Bool` non-vacuity and tightness witness.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Marton Coupling and Prefix Conditional Laws -/

section MartonDefs

variable {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Prefix probability weight matching `z` on coordinates `< i` and taking value `a` at `i`. -/
noncomputable def prefixSliceMass (w : (∀ i, α i) → ℝ) (i : Fin m) (z : ∀ j, α j)
    (a : α i) : ℝ :=
  ∑ x : ∀ j, α j, if (∀ j : Fin m, j < i → x j = z j) ∧ x i = a then w x else 0

/-- Conditional probability weight given coordinates `< i` match `z` and coordinate `i` is `a`. -/
noncomputable def prefixCondWeight (w : (∀ i, α i) → ℝ) (i : Fin m) (z : ∀ j, α j)
    (a : α i) (x : ∀ j, α j) : ℝ :=
  let p := prefixSliceMass w i z a
  if 0 < p then (if (∀ j : Fin m, j < i → x j = z j) ∧ x i = a then w x / p else 0) else 0

/-- Definitional unfolding of `ProbabilityTheory.prefixSliceMass`. -/
theorem prefixSliceMass_def (w : (∀ i, α i) → ℝ) (i : Fin m) (z : ∀ j, α j) (a : α i) :
    prefixSliceMass w i z a =
      ∑ x : ∀ j, α j, if (∀ j : Fin m, j < i → x j = z j) ∧ x i = a then w x else 0 := rfl

/-- Definitional unfolding of `ProbabilityTheory.prefixCondWeight`. -/
theorem prefixCondWeight_def (w : (∀ i, α i) → ℝ) (i : Fin m) (z : ∀ j, α j) (a : α i)
    (x : ∀ j, α j) : prefixCondWeight w i z a x = if 0 < prefixSliceMass w i z a then
      (if (∀ j : Fin m, j < i → x j = z j) ∧ x i = a then w x / prefixSliceMass w i z a else 0)
    else 0 := rfl

/-- Nonnegativity of `ProbabilityTheory.prefixSliceMass` for nonnegative weights. -/
theorem prefixSliceMass_nonneg {w : (∀ i, α i) → ℝ} (hw : ∀ x, 0 ≤ w x) (i : Fin m)
    (z : ∀ j, α j) (a : α i) : 0 ≤ prefixSliceMass w i z a :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hw x; exact le_rfl]

/-- Nonnegativity of `ProbabilityTheory.prefixCondWeight` for nonnegative weights. -/
theorem prefixCondWeight_nonneg {w : (∀ i, α i) → ℝ} (hw : ∀ x, 0 ≤ w x) (i : Fin m)
    (z : ∀ j, α j) (a : α i) (x : ∀ j, α j) : 0 ≤ prefixCondWeight w i z a x := by
  rw [prefixCondWeight_def]; split_ifs <;> [exact div_nonneg (hw x) (by linarith); rfl; rfl]

/-- Zero weight yields zero prefix slice mass. -/
@[simp] theorem prefixSliceMass_const_zero (i : Fin m) (z : ∀ j, α j) (a : α i) :
    prefixSliceMass (fun _ ↦ (0 : ℝ)) i z a = 0 := by simp [prefixSliceMass_def]

/-- `prefixCondWeight` vanishes whenever the prefix slice mass is nonpositive. -/
@[simp] theorem prefixCondWeight_of_nonpos {w : (∀ i, α i) → ℝ} {i : Fin m} {z : ∀ j, α j}
    {a : α i} (hp : prefixSliceMass w i z a ≤ 0) (x : ∀ j, α j) :
    prefixCondWeight w i z a x = 0 := by simp [prefixCondWeight_def, not_lt.2 hp]

/-- `prefixCondWeight` vanishes at any trajectory disagreeing with `a` at coordinate `i`. -/
@[simp] theorem prefixCondWeight_apply_of_ne {w : (∀ i, α i) → ℝ} {i : Fin m} {z : ∀ j, α j}
    {a : α i} {x : ∀ j, α j} (hxa : x i ≠ a) :
    prefixCondWeight w i z a x = 0 := by simp [prefixCondWeight_def, hxa]

/-- `prefixCondWeight` vanishes at any trajectory disagreeing with `z` before coordinate `i`. -/
theorem prefixCondWeight_apply_of_lt_ne {w : (∀ i, α i) → ℝ} {i : Fin m} {z : ∀ j, α j}
    {a : α i} {x : ∀ j, α j} {j : Fin m} (hji : j < i) (hxj : x j ≠ z j) :
    prefixCondWeight w i z a x = 0 := by
  rw [prefixCondWeight_def]; split_ifs with hp hc <;> [exact absurd (hc.1 j hji) hxj; rfl; rfl]

/-- Conditional prefix weights sum to `1` whenever the slice mass is strictly positive. -/
theorem sum_prefixCondWeight {w : (∀ i, α i) → ℝ} (i : Fin m) (z : ∀ j, α j) (a : α i)
    (hp : 0 < prefixSliceMass w i z a) : ∑ x : ∀ j, α j, prefixCondWeight w i z a x = 1 := by
  simp only [prefixCondWeight_def, hp, ↓reduceIte]
  rw [show ∑ x : ∀ j, α j, (if (∀ j : Fin m, j < i → x j = z j) ∧ x i = a then
        w x / prefixSliceMass w i z a else 0) = prefixSliceMass w i z a / prefixSliceMass w i z a
      by rw [prefixSliceMass_def, Finset.sum_div]
         exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring]
  exact div_self hp.ne'

/-- Conditional prefix weights form a finite probability distribution on positive-mass slices. -/
theorem isProbDist_prefixCondWeight {w : (∀ i, α i) → ℝ} (hw : ∀ x, 0 ≤ w x) (i : Fin m)
    (z : ∀ j, α j) (a : α i) (hp : 0 < prefixSliceMass w i z a) :
    IsProbDist (prefixCondWeight w i z a) :=
  ⟨prefixCondWeight_nonneg hw i z a, sum_prefixCondWeight i z a hp⟩

/-- **Marton coupling predicate** for a probability weight `w : (∀ i : Fin m, α i) → ℝ` with
upper-triangular mixing matrix `Γ : Matrix (Fin m) (Fin m) ℝ`. -/
structure IsMartonCoupling (w : (∀ i, α i) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- Diagonal entries are at least `1`. -/ diag_ge_one : ∀ i : Fin m, 1 ≤ Γ i i
  /-- Strictly upper-triangular entries are nonnegative. -/
  off_nonneg : ∀ i j : Fin m, i < j → 0 ≤ Γ i j
  /-- Conditional coupling witness for every positive-mass prefix pair `(a, a')` at `i`. -/
  coupling : ∀ (i : Fin m) (z : ∀ j, α j) (a a' : α i),
    0 < prefixSliceMass w i z a → 0 < prefixSliceMass w i z a' →
    ∃ J : (∀ j, α j) → (∀ j, α j) → ℝ,
      (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = prefixCondWeight w i z a x) ∧
      (∀ y, ∑ x, J x y = prefixCondWeight w i z a' y) ∧
      (∀ j : Fin m, j < i → ∑ x, ∑ y, (if x j = y j then (0 : ℝ) else J x y) = 0) ∧
      (∑ x, ∑ y, (if x i = y i then (0 : ℝ) else J x y) ≤ Γ i i) ∧
      (∀ j : Fin m, i < j → ∑ x, ∑ y, (if x j = y j then (0 : ℝ) else J x y) ≤ Γ i j)

/-- Bundled finite Marton coupling pairing an explicit conditional coupling kernel family with
`IsMartonCoupling` bounds for `w` and `Γ`. -/
@[ext] structure FiniteMartonCoupling (w : (∀ i, α i) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Type _ where
  /-- Diagonal entries are at least `1`. -/ diag_ge_one : ∀ i : Fin m, 1 ≤ Γ i i
  /-- Strictly upper-triangular entries are nonnegative. -/
  off_nonneg : ∀ i j : Fin m, i < j → 0 ≤ Γ i j
  /-- Chosen conditional coupling kernel for every positive-mass prefix pair `(a, a')` at `i`. -/
  kernel : ∀ (i : Fin m) (z : ∀ j, α j) (a a' : α i),
    0 < prefixSliceMass w i z a → 0 < prefixSliceMass w i z a' → (∀ j, α j) → (∀ j, α j) → ℝ
  /-- Nonnegativity of each coupling kernel. -/
  kernel_nonneg : ∀ i z a a' ha ha' x y, 0 ≤ kernel i z a a' ha ha' x y
  /-- Left marginal equals `prefixCondWeight w i z a`. -/
  kernel_row : ∀ i z a a' ha ha' x, ∑ y, kernel i z a a' ha ha' x y = prefixCondWeight w i z a x
  /-- Right marginal equals `prefixCondWeight w i z a'`. -/
  kernel_col : ∀ i z a a' ha ha' y, ∑ x, kernel i z a a' ha ha' x y = prefixCondWeight w i z a' y
  /-- Zero disagreement on prefix coordinates `< i`. -/
  kernel_prev : ∀ i z a a' ha ha' (j : Fin m), j < i →
    ∑ x, ∑ y, (if x j = y j then (0 : ℝ) else kernel i z a a' ha ha' x y) = 0
  /-- Disagreement at coordinate `i` is at most `Γ i i`. -/
  kernel_diag : ∀ i z a a' ha ha',
    ∑ x, ∑ y, (if x i = y i then (0 : ℝ) else kernel i z a a' ha ha' x y) ≤ Γ i i
  /-- Disagreement at future coordinate `j > i` is at most `Γ i j`. -/
  kernel_fut : ∀ i z a a' ha ha' (j : Fin m), i < j →
    ∑ x, ∑ y, (if x j = y j then (0 : ℝ) else kernel i z a a' ha ha' x y) ≤ Γ i j

/-- Extract `ProbabilityTheory.IsMartonCoupling` from a bundled `FiniteMartonCoupling`. -/
theorem FiniteMartonCoupling.isMarton {w : (∀ i, α i) → ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (M : FiniteMartonCoupling w Γ) : IsMartonCoupling w Γ :=
  ⟨M.diag_ge_one, M.off_nonneg, fun i z a a' ha ha' ↦
    ⟨M.kernel i z a a' ha ha', M.kernel_nonneg i z a a' ha ha', M.kernel_row i z a a' ha ha',
      M.kernel_col i z a a' ha ha', M.kernel_prev i z a a' ha ha', M.kernel_diag i z a a' ha ha',
      M.kernel_fut i z a a' ha ha'⟩⟩

end MartonDefs

/-- At coordinate `0`, `prefixSliceMass` imposes no prefix constraint and sums over `x 0 = a`. -/
@[simp] theorem prefixSliceMass_zero_eq_sum {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (w : (∀ i, α i) → ℝ) (z : ∀ j, α j)
    (a : α 0) : prefixSliceMass w 0 z a = ∑ x : ∀ j, α j, if x 0 = a then w x else 0 := by
  rw [prefixSliceMass_def]; exact Finset.sum_congr rfl fun x _ ↦ by simp

/-! ### 2. Dependent Bounded-Differences MGF and McDiarmid Inequalities -/

section MartonMGF

private def piFinConsEquiv {m : ℕ} (α : Fin (m + 1) → Type*) :
    (∀ j : Fin (m + 1), α j) ≃ α 0 × (∀ j : Fin m, α j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ); invFun p := Fin.cons p.1 p.2
  left_inv x := by funext j; refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by ext <;> simp

private lemma sum_piFinConsEquiv {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (G : (∀ j : Fin (m + 1), α j) → ℝ) : ∑ x : ∀ j : Fin (m + 1), α j, G x =
      ∑ a : α 0, ∑ y : ∀ j : Fin m, α j.succ, G (Fin.cons a y) := by
  rw [Fintype.sum_equiv (piFinConsEquiv α) G (fun p ↦ G (Fin.cons p.1 p.2))
      (fun x ↦ congrArg G ((piFinConsEquiv α).left_inv x).symm), Fintype.sum_prod_type]

private theorem sum_weight_mul_exp_sub_le_finite {α : Type*} [Fintype α]
    {w : α → ℝ} (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a, w a = 1)
    {X : α → ℝ} {D : ℝ} (hosc : ∀ a a', 0 < w a → 0 < w a' → |X a - X a'| ≤ D) (lam : ℝ) :
    ∑ a, w a * Real.exp (lam * (X a - ∑ a', w a' * X a')) ≤ Real.exp (D ^ 2 * lam ^ 2 / 8) := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, 0 < w a₀ := by
    by_contra! hle
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero fun a _ ↦ le_antisymm (hle a) (hw_nonneg a)
    linarith
  let X' : α → ℝ := fun a ↦ if 0 < w a then X a else X a₀
  have hosc' : ∀ a a', |X' a - X' a'| ≤ D := fun a a' ↦ by
    by_cases ha : 0 < w a <;> by_cases ha' : 0 < w a' <;> simp only [X', ha, ha', ↓reduceIte]
    exacts [hosc a a' ha ha', hosc a a₀ ha ha₀, hosc a₀ a' ha₀ ha', hosc a₀ a₀ ha₀ ha₀]
  have hsum_eq (g : ℝ → ℝ) : ∑ a, w a * g (X a) = ∑ a, w a * g (X' a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases ha : 0 < w a <;> simp [X', ha, show ¬0 < w a → w a = 0 from
        fun h ↦ le_antisymm (not_lt.1 h) (hw_nonneg a)]
  have hw : IsProbDist w := ⟨hw_nonneg, hw_sum⟩
  let _ : MeasurableSpace α := ⊤; let μ : Measure α := hw.toPMF.toMeasure
  have hint (f : α → ℝ) : ∫ a, f a ∂μ = ∑ a, w a * f a := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [smul_eq_mul, measureReal_def, show μ = hw.toPMF.toMeasure from rfl,
        PMF.toMeasure_apply_singleton hw.toPMF a MeasurableSpace.measurableSet_top,
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hw_nonneg a)]
  have hhoeff := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le μ
    (measurable_of_countable X').aemeasurable hosc' lam
  rw [hint, hint, (hsum_eq fun y ↦ y).symm,
    ← hsum_eq (fun y ↦ Real.exp (lam * (y - ∑ a', w a' * X a')))] at hhoeff
  exact hhoeff.trans (le_of_eq (by congr 1; ring))

private lemma bounded_diff_abs_sub_le {m : ℕ} {α : Fin m → Type*} [∀ i, DecidableEq (α i)]
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ}
    (hbd : ∀ x y : ∀ i, α i, f x - f y ≤ ∑ i : Fin m, if x i = y i then 0 else c i)
    (x y : ∀ i, α i) : |f x - f y| ≤ ∑ i : Fin m, if x i = y i then 0 else c i := by
  refine abs_le.mpr ⟨?_, hbd x y⟩
  have h2 := hbd y x
  have heq : (∑ i : Fin m, if y i = x i then (0 : ℝ) else c i) =
      ∑ i : Fin m, if x i = y i then 0 else c i :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hxy : x i = y i <;> simp [hxy, eq_comm]
  linarith

private lemma tail_slice_eq_div {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (w : (∀ i, α i) → ℝ) (a : α 0) (p0 : ℝ)
    (i : Fin m) (z : ∀ j : Fin m, α j.succ) (b : α i.succ) :
    prefixSliceMass (fun y : ∀ j : Fin m, α j.succ ↦ w (Fin.cons a y) / p0) i z b =
      prefixSliceMass w i.succ (Fin.cons a z) b / p0 := by
  have hsum : (∑ x : ∀ j, α j, if (∀ j, j < i.succ → x j = Fin.cons a z j) ∧ x i.succ = b then
      w x else 0) = ∑ x : ∀ j, α j,
        if x 0 = a ∧ (∀ j : Fin m, j < i → x j.succ = z j) ∧ x i.succ = b then w x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      simp only [show ((∀ j : Fin (m + 1), j < i.succ → x j = Fin.cons a z j) ∧ x i.succ = b) ↔
        (x 0 = a ∧ (∀ j : Fin m, j < i → x j.succ = z j) ∧ x i.succ = b) from
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 (Fin.succ_pos i), fun j hj ↦ by
            simpa using h1 j.succ (Fin.succ_lt_succ_iff.mpr hj), h2⟩,
          fun ⟨h0, h1, h2⟩ ↦ ⟨fun j hj ↦ Fin.cases (by simpa using h0) (fun k hk ↦ by
            simpa using h1 k (Fin.succ_lt_succ_iff.mp hk)) j hj, h2⟩⟩]
  rw [prefixSliceMass_def, prefixSliceMass_def, hsum, sum_piFinConsEquiv,
    Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun y _ ↦ by simp [ha'])
      (fun ha ↦ absurd (mem_univ a) ha), Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp only [Fin.cons_zero, Fin.cons_succ, true_and]; split_ifs <;> ring

private lemma sum_ite_eq_cons {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (J : (∀ j, α j) → (∀ j, α j) → ℝ) (a : α 0)
    (hJx : ∀ x y, x 0 ≠ a → J x y = 0) (hJy : ∀ x y, y 0 ≠ a → J x y = 0) (k : Fin m) :
    ∑ x : ∀ j, α j, ∑ y : ∀ j, α j, (if x k.succ = y k.succ then (0 : ℝ) else J x y) =
      ∑ u : ∀ j : Fin m, α j.succ, ∑ v : ∀ j : Fin m, α j.succ,
        (if u k = v k then (0 : ℝ) else J (Fin.cons a u) (Fin.cons a v)) := by
  rw [sum_piFinConsEquiv, Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun y _ ↦ by split_ifs <;> [rfl; exact hJx _ _ (by simpa using ha')])
      (fun ha ↦ absurd (mem_univ a) ha)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_piFinConsEquiv, Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun v _ ↦ by
      split_ifs <;> [rfl; exact hJy _ _ (by simpa using ha')]) (fun ha ↦ absurd (mem_univ a) ha)]
  exact Finset.sum_congr rfl fun v _ ↦ by simp

private theorem hasMartonCoupling_tail {m : ℕ} {α : Fin (m + 1) → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {w : (∀ i, α i) → ℝ} {Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hm : IsMartonCoupling w Γ) (a : α 0)
    (hp0 : 0 < ∑ y : ∀ j : Fin m, α j.succ, w (Fin.cons a y)) :
    let p0 := ∑ y : ∀ j : Fin m, α j.succ, w (Fin.cons a y)
    IsMartonCoupling (fun y : ∀ j : Fin m, α j.succ ↦ w (Fin.cons a y) / p0)
      (Matrix.of fun i j : Fin m ↦ Γ i.succ j.succ) := by
  dsimp only; set p0 := ∑ y : ∀ j : Fin m, α j.succ, w (Fin.cons a y)
  let w_tail : (∀ j : Fin m, α j.succ) → ℝ := fun y ↦ w (Fin.cons a y) / p0
  have pos_of_div {t : ℝ} (ht : 0 < t / p0) : 0 < t := by
    by_contra! h; exact ht.not_ge (div_nonpos_of_nonpos_of_nonneg h hp0.le)
  refine ⟨fun i ↦ hm.diag_ge_one i.succ,
    fun i j hij ↦ hm.off_nonneg i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
    fun i z b b' hpb hpb' ↦ ?_⟩
  obtain ⟨J, hJ_nonneg, hJ_row, hJ_col, hJ_prev, hJ_diag, hJ_fut⟩ := hm.coupling i.succ
    (Fin.cons a z) b b' (pos_of_div (tail_slice_eq_div w a p0 i z b ▸ hpb))
    (pos_of_div (tail_slice_eq_div w a p0 i z b' ▸ hpb'))
  have hJ_zero_x0 (x y : ∀ j : Fin (m + 1), α j) (hx0 : x 0 ≠ a) : J x y = 0 := by
    have h := hJ_row x; rw [prefixCondWeight_apply_of_lt_ne (Fin.succ_pos i) (by simpa)] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hJ_nonneg x y').1 h y (mem_univ y)
  have hJ_zero_y0 (x y : ∀ j : Fin (m + 1), α j) (hy0 : y 0 ≠ a) : J x y = 0 := by
    have h := hJ_col y; rw [prefixCondWeight_apply_of_lt_ne (Fin.succ_pos i) (by simpa)] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hJ_nonneg x' y).1 h x (mem_univ x)
  have hcond_tail (c : α i.succ) (hc : 0 < prefixSliceMass w_tail i z c)
      (y : ∀ j : Fin m, α j.succ) : prefixCondWeight w i.succ (Fin.cons a z) c (Fin.cons a y) =
        prefixCondWeight w_tail i z c y := by
    have hslice := tail_slice_eq_div w a p0 i z c
    have hc_full : 0 < prefixSliceMass w i.succ (Fin.cons a z) c := pos_of_div (hslice ▸ hc)
    have hiff : ((∀ j : Fin (m + 1), j < i.succ → Fin.cons a y j = Fin.cons a z j) ∧
        Fin.cons a y i.succ = c) ↔ ((∀ j : Fin m, j < i → y j = z j) ∧ y i = c) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ by simpa using h1 j.succ (Fin.succ_lt_succ_iff.mpr hj),
          by simpa using h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ Fin.cases (by simp)
          (fun k hk ↦ by simpa using h1 k (Fin.succ_lt_succ_iff.mp hk)) j hj, by simpa using h2⟩⟩
    simp only [prefixCondWeight_def, hc_full, hc, ↓reduceIte]
    by_cases hcond : (∀ j : Fin m, j < i → y j = z j) ∧ y i = c
    · rw [ite_eq_left_of_eq_true (h := eq_true (hiff.mpr hcond)),
        ite_eq_left_of_eq_true (h := eq_true hcond),
        show w_tail y = w (Fin.cons a y) / p0 from rfl, hslice]; field_simp [hp0.ne']
    · rw [ite_eq_right_of_eq_false (h := eq_false fun h ↦ hcond (hiff.mp h)),
        ite_eq_right_of_eq_false (h := eq_false hcond)]
  refine ⟨fun y y' ↦ J (Fin.cons a y) (Fin.cons a y'), fun _ _ ↦ hJ_nonneg _ _, fun y ↦ ?_,
    fun y' ↦ ?_, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · have hsum := hJ_row (Fin.cons a y)
    rw [sum_piFinConsEquiv, Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun y' _ ↦
        hJ_zero_y0 _ _ ha') (fun ha ↦ absurd (mem_univ a) ha)] at hsum; rwa [← hcond_tail b hpb y]
  · have hsum := hJ_col (Fin.cons a y')
    rw [sum_piFinConsEquiv, Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun x _ ↦
        hJ_zero_x0 _ _ ha') (fun ha ↦ absurd (mem_univ a) ha)] at hsum
    rwa [← hcond_tail b' hpb' y']
  · rw [← sum_ite_eq_cons J a hJ_zero_x0 hJ_zero_y0 j]
    exact hJ_prev j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rw [← sum_ite_eq_cons J a hJ_zero_x0 hJ_zero_y0 i]; exact hJ_diag
  · rw [← sum_ite_eq_cons J a hJ_zero_x0 hJ_zero_y0 j]
    exact hJ_fut j.succ (Fin.succ_lt_succ_iff.mpr hj)

private theorem marton_sum_mgf_le_aux :
    ∀ (m : ℕ) {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      {w : (∀ i, α i) → ℝ}, (∀ x, 0 ≤ w x) → (∑ x, w x = 1) →
      ∀ {Γ : Matrix (Fin m) (Fin m) ℝ}, IsMartonCoupling w Γ →
      ∀ {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ}, (∀ i, 0 ≤ c i) →
      (∀ x y : ∀ i, α i, f x - f y ≤ ∑ i : Fin m, if x i = y i then 0 else c i) → ∀ lam : ℝ,
      ∑ x : ∀ i, α i, w x * Real.exp (lam * (f x - ∑ x', w x' * f x')) ≤
        Real.exp ((lam ^ 2 / 8) *
          ∑ i : Fin m, (Γ i i * c i + ∑ j : Fin m, if i < j then Γ i j * c j else 0) ^ 2)
  | 0, α, _, _, w, _, hw_sum, _, _, f, _, _, _, lam => by
    have hsum0 (g : (∀ i : Fin 0, α i) → ℝ) : ∑ x, g x = g (fun i ↦ Fin.elim0 i) :=
      Fintype.sum_eq_single _ fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx
    simp_rw [hsum0] at hw_sum ⊢; simp [hw_sum]
  | m + 1, α, _, _, w, hw_nonneg, hw_sum, Γ, hm, f, c, hc, hbd, lam => by
    let p0 : α 0 → ℝ := fun a ↦ ∑ y : ∀ j : Fin m, α j.succ, w (Fin.cons a y)
    have hp0_nonneg (a : α 0) : 0 ≤ p0 a := Finset.sum_nonneg fun y _ ↦ hw_nonneg _
    have hp0_sum : ∑ a : α 0, p0 a = 1 := by rwa [← sum_piFinConsEquiv]
    have hp0_zero (a : α 0) (ha : ¬ 0 < p0 a) (y : ∀ j : Fin m, α j.succ) :
        w (Fin.cons a y) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hw_nonneg _).1
      (le_antisymm (not_lt.1 ha) (hp0_nonneg a)) y (mem_univ y)
    let w_tail : α 0 → (∀ j : Fin m, α j.succ) → ℝ := fun a y ↦ w (Fin.cons a y) / p0 a
    let Φ : α 0 → ℝ := fun a ↦
      if 0 < p0 a then ∑ y : ∀ j : Fin m, α j.succ, w_tail a y * f (Fin.cons a y) else 0
    have hslice0 (z : ∀ j : Fin (m + 1), α j) (b : α 0) : prefixSliceMass w 0 z b = p0 b := by
      rw [prefixSliceMass_zero_eq_sum, sum_piFinConsEquiv, Finset.sum_eq_single b
          (fun b' _ hb' ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hb'])
          (fun hb ↦ absurd (mem_univ b) hb)]
      exact Finset.sum_congr rfl fun y _ ↦ by simp
    have hosc_Phi (a a' : α 0) (ha : 0 < p0 a) (ha' : 0 < p0 a') :
        |Φ a - Φ a'| ≤ Γ 0 0 * c 0 + ∑ j : Fin m, Γ 0 j.succ * c j.succ := by
      obtain ⟨y₀, _⟩ : (Finset.univ : Finset (∀ j : Fin m, α j.succ)).Nonempty := by
        by_contra h; dsimp only [p0] at ha
        rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at ha; exact lt_irrefl 0 ha
      let z₀ : ∀ j : Fin (m + 1), α j := Fin.cons a y₀
      obtain ⟨J, hJ_nonneg, hJ_row, hJ_col, _, hJ_diag, hJ_fut⟩ :=
        hm.coupling 0 z₀ a a' (by rwa [hslice0]) (by rwa [hslice0])
      have hΦ_eq (b : α 0) (hb : 0 < p0 b) :
          Φ b = ∑ x : ∀ i, α i, prefixCondWeight w 0 z₀ b x * f x := by
        simp only [Φ, hb, ↓reduceIte]; rw [sum_piFinConsEquiv, Finset.sum_eq_single b
          (fun b' _ hb' ↦ Finset.sum_eq_zero fun y _ ↦ by
            rw [prefixCondWeight_apply_of_ne (by simpa using hb'), zero_mul])
          (fun h ↦ absurd (mem_univ b) h)]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [prefixCondWeight_def, hslice0, hb, w_tail]
      rw [hΦ_eq a ha, hΦ_eq a' ha', show ∑ x, prefixCondWeight w 0 z₀ a x * f x -
          ∑ y, prefixCondWeight w 0 z₀ a' y * f y = ∑ x, ∑ y, J x y * (f x - f y) by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        · exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hJ_row x]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, hJ_col y]]
      calc |∑ x, ∑ y, J x y * (f x - f y)|
          ≤ ∑ x, ∑ y, J x y * |f x - f y| := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hJ_nonneg x y)]))
        _ ≤ ∑ x, ∑ y, J x y * ∑ i : Fin (m + 1), (if x i = y i then 0 else c i) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (bounded_diff_abs_sub_le hbd x y) (hJ_nonneg x y)
        _ = ∑ x, ∑ i : Fin (m + 1), ∑ y, J x y * (if x i = y i then 0 else c i) :=
            Finset.sum_congr rfl fun x _ ↦ by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ i : Fin (m + 1), c i * ∑ x, ∑ y, (if x i = y i then 0 else J x y) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              split_ifs <;> ring
        _ = c 0 * ∑ x, ∑ y, (if x 0 = y 0 then 0 else J x y) +
              ∑ j : Fin m, c j.succ * ∑ x, ∑ y, (if x j.succ = y j.succ then 0 else J x y) :=
            Fin.sum_univ_succ _
        _ ≤ Γ 0 0 * c 0 + ∑ j : Fin m, Γ 0 j.succ * c j.succ := add_le_add
            (by rw [mul_comm (Γ 0 0)]; exact mul_le_mul_of_nonneg_left hJ_diag (hc 0))
            (Finset.sum_le_sum fun j _ ↦ by
              rw [mul_comm (Γ 0 j.succ)]
              exact mul_le_mul_of_nonneg_left (hJ_fut j.succ (Fin.succ_pos j)) (hc j.succ))
    let μ_f := ∑ x', w x' * f x'
    have hmean : μ_f = ∑ a : α 0, p0 a * Φ a := by
      rw [show μ_f = ∑ x', w x' * f x' from rfl, sum_piFinConsEquiv]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 0 < p0 a
      · simp only [Φ, ha, ↓reduceIte, w_tail, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by field_simp [ha.ne']
      · simp [Φ, ha, hp0_zero a ha]
    have htail_step (a : α 0) (ha : 0 < p0 a) :
        ∑ y : ∀ j : Fin m, α j.succ, w_tail a y * Real.exp (lam * (f (Fin.cons a y) - Φ a)) ≤
          Real.exp ((lam ^ 2 / 8) * ∑ i : Fin m, (Γ i.succ i.succ * c i.succ +
            ∑ j : Fin m, if i < j then Γ i.succ j.succ * c j.succ else 0) ^ 2) := by
      have hw_tail_sum : ∑ y, w_tail a y = 1 := by rw [← Finset.sum_div]; exact div_self ha.ne'
      have hbd_tail : ∀ y y', f (Fin.cons a y) - f (Fin.cons a y') ≤
          ∑ i : Fin m, if y i = y' i then 0 else c i.succ := fun y y' ↦
        (hbd (Fin.cons a y) (Fin.cons a y')).trans (le_of_eq (by rw [Fin.sum_univ_succ]; simp))
      simpa only [Φ, ha, ↓reduceIte, Matrix.of_apply] using
        marton_sum_mgf_le_aux m (fun y ↦ div_nonneg (hw_nonneg _) ha.le) hw_tail_sum
          (hasMartonCoupling_tail hm a ha) (fun i ↦ hc i.succ) hbd_tail lam
    have hsplit_lhs : ∑ x : ∀ i, α i, w x * Real.exp (lam * (f x - μ_f)) =
        ∑ a : α 0, p0 a * Real.exp (lam * (Φ a - ∑ a', p0 a' * Φ a')) *
          (∑ y : ∀ j : Fin m, α j.succ,
            w_tail a y * Real.exp (lam * (f (Fin.cons a y) - Φ a))) := by
      rw [← hmean, sum_piFinConsEquiv]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : 0 < p0 a
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [show Real.exp (lam * (f (Fin.cons a y) - μ_f)) = Real.exp (lam * (Φ a - μ_f)) *
            Real.exp (lam * (f (Fin.cons a y) - Φ a)) by rw [← Real.exp_add]; congr 1; ring]
        dsimp only [w_tail]; field_simp [ha.ne']
      · simp [le_antisymm (not_lt.1 ha) (hp0_nonneg a), hp0_zero a ha]
    rw [hsplit_lhs]
    let D0 := Γ 0 0 * c 0 + ∑ j : Fin m, Γ 0 j.succ * c j.succ
    let Vtail := ∑ i : Fin m, (Γ i.succ i.succ * c i.succ +
      ∑ j : Fin m, if i < j then Γ i.succ j.succ * c j.succ else 0) ^ 2
    have hstep1 : ∑ a : α 0, p0 a * Real.exp (lam * (Φ a - ∑ a', p0 a' * Φ a')) *
          (∑ y, w_tail a y * Real.exp (lam * (f (Fin.cons a y) - Φ a))) ≤
        (∑ a : α 0, p0 a * Real.exp (lam * (Φ a - ∑ a', p0 a' * Φ a'))) *
          Real.exp ((lam ^ 2 / 8) * Vtail) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases ha : 0 < p0 a
      · exact mul_le_mul_of_nonneg_left (htail_step a ha)
          (mul_nonneg (hp0_nonneg a) (Real.exp_pos _).le)
      · simp [le_antisymm (not_lt.1 ha) (hp0_nonneg a)]
    refine hstep1.trans ((mul_le_mul_of_nonneg_right (sum_weight_mul_exp_sub_le_finite hp0_nonneg
      hp0_sum hosc_Phi lam) (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1
    have h0 : (Γ 0 0 * c 0 + ∑ j : Fin (m + 1), if 0 < j then Γ 0 j * c j else 0) = D0 := by
      congr 1; rw [Fin.sum_univ_succ]; simp [Fin.succ_pos]
    have hsucc (i : Fin m) : (Γ i.succ i.succ * c i.succ + ∑ j : Fin (m + 1),
        if i.succ < j then Γ i.succ j * c j else 0) = Γ i.succ i.succ * c i.succ +
          ∑ j : Fin m, if i < j then Γ i.succ j.succ * c j.succ else 0 := by
      congr 1; rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff, show ¬(i.succ < 0) from not_lt_of_ge (Fin.zero_le _)]
    simp_rw [h0, hsucc]; ring

/-- **Marton's dependent bounded-differences MGF inequality**: for any finite product probability
weight admitting a Marton coupling with mixing matrix `Γ`, and any `f` satisfying
`f x - f y ≤ ∑ i, if x i = y i then 0 else c i`,
`∑ x, w x * exp (λ * (f x - 𝔼 f)) ≤ exp ((λ^2 / 8) * ∑ i, (Γ i i * c i + ∑_{j > i} Γ i j * c j)^2)`.
-/
theorem martonCoupling_mgf_le {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {w : (∀ i, α i) → ℝ} (hw : IsProbDist w)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hm : IsMartonCoupling w Γ) {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : ∀ i, α i, f x - f y ≤ ∑ i : Fin m, if x i = y i then 0 else c i) (lam : ℝ) :
    ∑ x : ∀ i, α i, w x * Real.exp (lam * (f x - ∑ x', w x' * f x')) ≤
      Real.exp ((lam ^ 2 / 8) *
        ∑ i : Fin m, (Γ i i * c i + ∑ j : Fin m, if i < j then Γ i j * c j else 0) ^ 2) :=
  marton_sum_mgf_le_aux m hw.nonneg hw.sum_eq_one hm hc hbd lam

private lemma isProbDist_measureReal_singleton {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure β) [IsProbabilityMeasure P] :
    IsProbDist (fun x : β ↦ P.real {x}) :=
  ⟨fun _ ↦ ENNReal.toReal_nonneg, by
    rw [show ∑ x : β, P.real {x} = P.real Set.univ by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _), ← measure_biUnion_finset
        (fun _ _ _ _ h ↦ Set.disjoint_singleton.2 h) (fun x _ ↦ measurableSet_singleton x),
        show (⋃ x ∈ (Finset.univ : Finset β), ({x} : Set β)) = Set.univ by ext x; simp]]
    exact probReal_univ⟩

private lemma integral_eq_sum_measureReal {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure β) [IsFiniteMeasure P]
    (g : β → ℝ) : ∫ x, g x ∂P = ∑ x : β, P.real {x} * g x := by
  rw [integral_fintype Integrable.of_finite]; exact Finset.sum_congr rfl fun x _ ↦ smul_eq_mul _ _

private lemma measureReal_setOf_eq_sum {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure β) [IsFiniteMeasure P]
    (Q : β → Prop) [DecidablePred Q] :
    P.real {x | Q x} = ∑ x : β, if Q x then P.real {x} else 0 := by
  have hset : MeasurableSet {x : β | Q x} := by
    rw [show {x : β | Q x} = ⋃ x ∈ Finset.univ.filter Q, ({x} : Set β) by ext x; simp]
    exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x
  rw [← integral_indicator_one hset, show ∫ x, ({x | Q x} : Set β).indicator 1 x ∂P =
      ∫ x, (if Q x then (1 : ℝ) else 0) ∂P from integral_congr_ae (Filter.Eventually.of_forall
        fun x ↦ by by_cases hQ : Q x <;> simp [Set.indicator, hQ]), integral_eq_sum_measureReal]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- **Marton's dependent McDiarmid tail inequality** on a finite product probability space:
if `f` satisfies `f x - f y ≤ ∑ i, if x i = y i then 0 else c i` with positive effective
variance `V_eff := ∑ i, (Γ i i * c i + ∑_{j > i} Γ i j * c j)^2 > 0`, then for all `u ≥ 0`,
`P(|f - 𝔼 f| ≥ u) ≤ 2 * exp (- 2 * u^2 / V_eff)`. -/
theorem martonCoupling_measureReal_abs_sub_integral_ge_le {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {P : Measure (∀ i, α i)} [IsProbabilityMeasure P]
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hm : IsMartonCoupling (fun x ↦ P.real {x}) Γ)
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ x y : ∀ i, α i, f x - f y ≤ ∑ i : Fin m, if x i = y i then 0 else c i)
    {u : ℝ} (hu : 0 ≤ u)
    (hV_pos : 0 < ∑ i : Fin m, (Γ i i * c i + ∑ j : Fin m, if i < j then Γ i j * c j else 0) ^ 2) :
    P.real {x | u ≤ |f x - ∫ x', f x' ∂P|} ≤ 2 * Real.exp (- 2 * u ^ 2 /
      ∑ i : Fin m, (Γ i i * c i + ∑ j : Fin m, if i < j then Γ i j * c j else 0) ^ 2) := by
  let w : (∀ i, α i) → ℝ := fun x ↦ P.real {x}
  have hw : IsProbDist w := isProbDist_measureReal_singleton P
  let V_eff := ∑ i : Fin m, (Γ i i * c i + ∑ j : Fin m, if i < j then Γ i j * c j else 0) ^ 2
  have hone (g : (∀ i, α i) → ℝ)
      (hg : ∀ x y, g x - g y ≤ ∑ i : Fin m, if x i = y i then 0 else c i) :
      P.real {x | u ≤ g x - ∫ x', g x' ∂P} ≤ Real.exp (- 2 * u ^ 2 / V_eff) := by
    let lam := 4 * u / V_eff
    have hlam : 0 ≤ lam := div_nonneg (mul_nonneg (by norm_num) hu) hV_pos.le
    rw [integral_eq_sum_measureReal P g,
      measureReal_setOf_eq_sum P (fun x ↦ u ≤ g x - ∑ x', w x' * g x')]
    have hmarkov : (∑ x, if u ≤ g x - ∑ x', w x' * g x' then w x else 0) * Real.exp (lam * u) ≤
        ∑ x, w x * Real.exp (lam * (g x - ∑ x', w x' * g x')) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun x _ ↦ ?_; split_ifs with hge
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hge hlam))
          (hw.nonneg x)
      · rw [zero_mul]; exact mul_nonneg (hw.nonneg x) (Real.exp_pos _).le
    calc (∑ x, if u ≤ g x - ∑ x', w x' * g x' then w x else 0)
        ≤ (∑ x, w x * Real.exp (lam * (g x - ∑ x', w x' * g x'))) * Real.exp (-(lam * u)) := by
          rw [Real.exp_neg]; exact (le_mul_inv_iff₀ (Real.exp_pos _)).2 hmarkov
      _ ≤ Real.exp ((lam ^ 2 / 8) * V_eff) * Real.exp (-(lam * u)) :=
          mul_le_mul_of_nonneg_right (martonCoupling_mgf_le hw hm hc hg lam) (Real.exp_pos _).le
      _ = Real.exp (- 2 * u ^ 2 / V_eff) := by
          rw [← Real.exp_add]; congr 1; dsimp only [lam]; have hV : V_eff ≠ 0 := hV_pos.ne'
          field_simp; ring
  have hbd_neg (x y : ∀ i, α i) : (-f x) - (-f y) ≤ ∑ i : Fin m, if x i = y i then 0 else c i := by
    rw [show -f x - -f y = f y - f x by ring]
    exact (hbd y x).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : x i = y i <;> simp [h, eq_comm]))
  have hup := hone f hbd
  have hdn : P.real {x | u ≤ -(f x - ∫ x', f x' ∂P)} ≤ Real.exp (- 2 * u ^ 2 / V_eff) := by
    rw [show {x : ∀ i, α i | u ≤ -(f x - ∫ x', f x' ∂P)} =
        {x : ∀ i, α i | u ≤ -f x - ∫ x', -f x' ∂P} by
      ext x; rw [integral_neg]; simp only [Set.mem_ofPred_eq, sub_neg_eq_add, neg_sub]
      constructor <;> intro h <;> linarith]
    exact hone (fun x ↦ -f x) hbd_neg
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hup hdn).trans (le_of_eq (by ring)))

end MartonMGF

/-! ### 3. Schur-Test Bound and Dependent Binary Witness -/

section SchurAndWitness

/-- **Schur-test quadratic bound for upper-triangular geometric mixing sums**:
for `0 ≤ ε < 1` and any `C : Fin m → ℝ`,
`∑ k, (C k + ∑_{j > k} ε^(j - k - 1) * C j)^2 ≤ ((2 - ε) / (1 - ε))^2 * ∑ k, C k ^ 2`. -/
theorem sum_schur_osc_sq_le {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (C : Fin m → ℝ) :
    ∑ k : Fin m, (C k + ∑ j : Fin m, if k.1 < j.1 then ε ^ (j.1 - k.1 - 1) * C j else 0) ^ 2 ≤
      ((2 - ε) / (1 - ε)) ^ 2 * ∑ k : Fin m, C k ^ 2 := by
  let K : Fin m → Fin m → ℝ := fun k j ↦
    if k = j then 1 else if k.1 < j.1 then ε ^ (j.1 - k.1 - 1) else 0
  have hK_nonneg (k j : Fin m) : 0 ≤ K k j := by
    dsimp only [K]; split_ifs <;> [exact zero_le_one; exact pow_nonneg hε0 _; exact le_rfl]
  have hD_eq (k : Fin m) : C k + ∑ j : Fin m,
      (if k.1 < j.1 then ε ^ (j.1 - k.1 - 1) * C j else 0) = ∑ j : Fin m, K k j * C j := by
    rw [show ∑ j : Fin m, K k j * C j = (∑ j : Fin m, if k = j then C j else 0) +
          (∑ j : Fin m, if k.1 < j.1 then ε ^ (j.1 - k.1 - 1) * C j else 0) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [K]
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [hkj, ↓reduceIte, zero_add]; split_ifs <;> ring]
    simp
  have hgeom : ∑ r ∈ Finset.range m, ε ^ r ≤ 1 / (1 - ε) := by
    rw [show ∑ r ∈ Finset.range m, ε ^ r = (1 - ε ^ m) / (1 - ε) by
      rw [geom_sum_eq hε1.ne, ← neg_div_neg_eq]; ring_nf,
      div_le_div_iff_of_pos_right (sub_pos.2 hε1)]; linarith [pow_nonneg hε0 m]
  have hR : (1 : ℝ) + 1 / (1 - ε) = (2 - ε) / (1 - ε) := by
    have : (1 - ε) ≠ 0 := (sub_pos.2 hε1).ne'; field_simp; ring
  have hsum_sub (S : Finset (Fin m)) (f : Fin m → ℕ)
      (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) (hbnd : ∀ a ∈ S, f a < m) :
      ∑ a ∈ S, ε ^ (f a) ≤ 1 / (1 - ε) := (Finset.sum_image hinj).symm.le.trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr; exact Finset.mem_range.2 (hbnd a ha))
      (fun _ _ _ ↦ pow_nonneg hε0 _)).trans hgeom)
  have hrow (k : Fin m) : ∑ j : Fin m, K k j ≤ (2 - ε) / (1 - ε) := by
    rw [← hR, show ∑ j : Fin m, K k j =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k.1 < j.1), ε ^ (j.1 - k.1 - 1) by
      rw [Finset.sum_filter, show (1 : ℝ) = ∑ j : Fin m, if k = j then (1 : ℝ) else 0 by simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [K]; by_cases hkj : k = j <;> simp [hkj]]
    gcongr; exact hsum_sub _ (fun j ↦ j.1 - k.1 - 1)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [mem_filter, mem_univ, true_and] at hj₁ hj₂; ext; omega)
      (fun j hj ↦ by simp only [mem_filter, mem_univ, true_and] at hj; omega)
  have hcol (j : Fin m) : ∑ k : Fin m, K k j ≤ (2 - ε) / (1 - ε) := by
    rw [← hR, show ∑ k : Fin m, K k j =
        1 + ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), ε ^ (j.1 - k.1 - 1) by
      rw [Finset.sum_filter, show (1 : ℝ) = ∑ k : Fin m, if k = j then (1 : ℝ) else 0 by simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [K]; by_cases hkj : k = j <;> simp [hkj]]
    gcongr; exact hsum_sub _ (fun k ↦ j.1 - k.1 - 1)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [mem_filter, mem_univ, true_and] at hk₁ hk₂; ext; omega)
      (fun k hk ↦ by simp only [mem_filter, mem_univ, true_and] at hk; omega)
  simp_rw [hD_eq]
  have hcs (k : Fin m) :
      (∑ j : Fin m, K k j * C j) ^ 2 ≤ ((2 - ε) / (1 - ε)) * ∑ j : Fin m, K k j * C j ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j ↦ Real.sqrt (K k j)) (fun j ↦ Real.sqrt (K k j) * C j)
    rw [show ∑ j : Fin m, Real.sqrt (K k j) * (Real.sqrt (K k j) * C j) = ∑ j : Fin m, K k j * C j
        from Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hK_nonneg k j)],
      show ∑ j : Fin m, Real.sqrt (K k j) ^ 2 = ∑ j : Fin m, K k j
        from Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hK_nonneg k j),
      show ∑ j : Fin m, (Real.sqrt (K k j) * C j) ^ 2 = ∑ j : Fin m, K k j * C j ^ 2
        from Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hK_nonneg k j)]] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (hrow k)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK_nonneg k j) (sq_nonneg _)))
  calc ∑ k : Fin m, (∑ j : Fin m, K k j * C j) ^ 2
      ≤ ∑ k : Fin m, ((2 - ε) / (1 - ε)) * ∑ j : Fin m, K k j * C j ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcs k
    _ = ((2 - ε) / (1 - ε)) * ∑ j : Fin m, (∑ k : Fin m, K k j) * C j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ ≤ ((2 - ε) / (1 - ε)) ^ 2 * ∑ j : Fin m, C j ^ 2 := (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
        (div_nonneg (by linarith) (sub_pos.2 hε1).le)).trans
        (by rw [← Finset.mul_sum]; ring_nf; rfl)

/-- **Non-vacuous dependent binary witness and tightness check**: on `Fin 2 → Bool`, the joint
distribution with uniform first bit and stay probability `3 / 4` (`w x = 3 / 8` if `x 0 = x 1`
else `1 / 8`) is non-product, satisfies `IsMartonCoupling w Γ` with `Γ = !![1, 1 / 2; 0, 1]`, and
for `f x = (if x 0 then 1 else 0) + (if x 1 then 1 else 0)` (`c = 1`, `V_eff = 13 / 4`) obeys both
Marton MGF and McDiarmid bounds while strictly exceeding the independent (`V_eff = 2`) bounds. -/
theorem exists_martonCoupling_nonvacuous_witness :
    ∃ (w : (Fin 2 → Bool) → ℝ) (P : Measure (Fin 2 → Bool))
      (Γ : Matrix (Fin 2) (Fin 2) ℝ) (f : (Fin 2 → Bool) → ℝ) (c : Fin 2 → ℝ),
      IsProbDist w ∧ IsProbabilityMeasure P ∧ (∀ x, P.real {x} = w x) ∧
      (w (fun _ ↦ true) ≠ (∑ y : Fin 2 → Bool, if y 0 = true then w y else 0) *
        (∑ y : Fin 2 → Bool, if y 1 = true then w y else 0)) ∧
      Γ 0 0 = 1 ∧ Γ 0 1 = 1 / 2 ∧ Γ 1 0 = 0 ∧ Γ 1 1 = 1 ∧ IsMartonCoupling w Γ ∧
      (∀ i, 0 ≤ c i) ∧
      (∀ x y : Fin 2 → Bool, f x - f y ≤ ∑ i : Fin 2, if x i = y i then 0 else c i) ∧
      (∑ i : Fin 2, (Γ i i * c i + ∑ j : Fin 2, if i < j then Γ i j * c j else 0) ^ 2 =
        13 / 4) ∧ (∑ x, w x * f x = 1) ∧ (∫ x', f x' ∂P = 1) ∧
      (Real.exp ((1 : ℝ) ^ 2 / 8 * 2) <
        ∑ x, w x * Real.exp (1 * (f x - ∑ x', w x' * f x'))) ∧
      (∑ x, w x * Real.exp (1 * (f x - ∑ x', w x' * f x')) ≤
        Real.exp ((1 : ℝ) ^ 2 / 8 * (13 / 4))) ∧
      (P.real {x | (1 : ℝ) ≤ |f x - ∫ x', f x' ∂P|} = 3 / 4) ∧
      (2 * Real.exp (- 2 * (1 : ℝ) ^ 2 / 2) < P.real {x | (1 : ℝ) ≤ |f x - ∫ x', f x' ∂P|}) ∧
      (P.real {x | (1 : ℝ) ≤ |f x - ∫ x', f x' ∂P|} ≤
        2 * Real.exp (- 2 * (1 : ℝ) ^ 2 / (13 / 4))) := by
  let w : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 = x 1 then 3 / 8 else 1 / 8
  let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i < j then 1 / 2 else 0
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun p ↦ by ext <;> rfl }
  have hsum2 (g : (Fin 2 → Bool) → ℝ) : ∑ x : Fin 2 → Bool, g x =
      g (e2.symm (false, false)) + g (e2.symm (false, true)) +
        g (e2.symm (true, false)) + g (e2.symm (true, true)) := by
    rw [Fintype.sum_equiv e2 g (fun p ↦ g (e2.symm p))
        (fun x ↦ congrArg g (e2.left_inv x).symm), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]; ring
  have hw : IsProbDist w := ⟨fun x ↦ by dsimp only [w]; split_ifs <;> norm_num,
    by rw [hsum2]; norm_num [w, e2]⟩
  let P : Measure (Fin 2 → Bool) := hw.toPMF.toMeasure
  have hP_inst : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure hw.toPMF
  have hP_real (x : Fin 2 → Bool) : P.real {x} = w x := by
    rw [measureReal_def, show P = hw.toPMF.toMeasure from rfl,
      PMF.toMeasure_apply_singleton hw.toPMF x (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hw.nonneg x)]
  have hdep : w (fun _ ↦ true) ≠ (∑ y : Fin 2 → Bool, if y 0 = true then w y else 0) *
      (∑ y : Fin 2 → Bool, if y 1 = true then w y else 0) := by
    rw [hsum2, hsum2]; norm_num [w, e2]
  have hfin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hx_cases (x : Fin 2 → Bool) : x = e2.symm (false, false) ∨
      x = e2.symm (false, true) ∨ x = e2.symm (true, false) ∨ x = e2.symm (true, true) := by
    have h (a b : Bool) (ha : x 0 = a) (hb : x 1 = b) : x = e2.symm (a, b) :=
      funext fun i ↦ by fin_cases i <;> simp [e2, ha, hb]
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      first | exact Or.inl (h _ _ h0 h1) | exact Or.inr (Or.inl (h _ _ h0 h1)) |
        exact Or.inr (Or.inr (Or.inl (h _ _ h0 h1))) | exact Or.inr (Or.inr (Or.inr (h _ _ h0 h1)))
  have hm : IsMartonCoupling w Γ := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [Γ], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [Γ], ?_⟩
    intro i z a a' ha ha'; rcases hfin2 i with rfl | rfl
    · have hslice0 (b : Bool) : prefixSliceMass w 0 z b = 1 / 2 := by
        rw [prefixSliceMass_zero_eq_sum, hsum2]; cases b <;> norm_num [w, e2]
      by_cases haa' : a = a'
      · subst haa'
        have hzd (k : Fin 2) (x y : Fin 2 → Bool) : (if x k = y k then (0 : ℝ) else
            if x = y then prefixCondWeight w 0 z a x else 0) = 0 := by
          by_cases hxy : x = y <;> simp [hxy]
        refine ⟨fun x y ↦ if x = y then prefixCondWeight w 0 z a x else 0, fun x y ↦ by
            dsimp only; split_ifs <;> [exact prefixCondWeight_nonneg hw.nonneg _ _ _ _; rfl],
          fun _ ↦ by simp, fun _ ↦ by simp, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.zero_le j)),
          by simp [hzd 0, Γ], fun j _ ↦ by simp [hzd j, show (0 : ℝ) ≤ Γ 0 j from by
            rcases hfin2 j with rfl | rfl <;> norm_num [Γ]]⟩
      · have hpc0 (b : Bool) (x : Fin 2 → Bool) : prefixCondWeight w 0 z b x =
            if x 0 = b then (if x 1 = b then 3 / 4 else 1 / 4) else 0 := by
          rw [prefixCondWeight_def, hslice0 b]
          rcases hx_cases x with rfl | rfl | rfl | rfl <;> cases b <;> norm_num [w, e2]
        let J0 : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun x y ↦ if x 0 = a ∧ y 0 = a' then
          if x 1 = a ∧ y 1 = a then 1 / 4 else if x 1 = a' ∧ y 1 = a' then 1 / 4
          else if x 1 = a ∧ y 1 = a' then 1 / 2 else 0 else 0
        refine ⟨J0, fun _ _ ↦ by dsimp only [J0]; split_ifs <;> norm_num, fun x ↦ ?_,
          fun y ↦ ?_, fun j hj ↦ absurd hj (not_lt_of_ge (Fin.zero_le j)), ?_, fun j hj ↦ ?_⟩
        · rw [hsum2, hpc0 a x]; rcases hx_cases x with rfl | rfl | rfl | rfl <;>
            cases a <;> cases a' <;> first | exact absurd rfl haa' | norm_num [J0, e2]
        · rw [hsum2, hpc0 a' y]; rcases hx_cases y with rfl | rfl | rfl | rfl <;>
            cases a <;> cases a' <;> first | exact absurd rfl haa' | norm_num [J0, e2]
        · rw [hsum2]; simp_rw [hsum2]
          cases a <;> cases a' <;> first | exact absurd rfl haa' | norm_num [J0, e2, Γ]
        · rcases hfin2 j with rfl | rfl
          · exact absurd hj (by decide)
          · rw [hsum2]; simp_rw [hsum2]
            cases a <;> cases a' <;> first | exact absurd rfl haa' | norm_num [J0, e2, Γ]
    · let J1 : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun x y ↦
        prefixCondWeight w 1 z a x * prefixCondWeight w 1 z a' y
      have htot : ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, J1 x y = 1 := by
        simp_rw [J1, ← Finset.mul_sum, sum_prefixCondWeight _ _ _ ha', mul_one]
        exact sum_prefixCondWeight _ _ _ ha
      refine ⟨J1, fun _ _ ↦ mul_nonneg (prefixCondWeight_nonneg hw.nonneg _ _ _ _)
          (prefixCondWeight_nonneg hw.nonneg _ _ _ _),
        fun x ↦ by simp_rw [J1, ← Finset.mul_sum, sum_prefixCondWeight _ _ _ ha', mul_one],
        fun y ↦ by simp_rw [J1, ← Finset.sum_mul, sum_prefixCondWeight _ _ _ ha, one_mul],
        fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩
      · rcases hfin2 j with rfl | rfl
        · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          split_ifs with hxy; · rfl
          by_cases hx0 : x 0 = z 0 <;> dsimp only [J1]
          · rw [prefixCondWeight_apply_of_lt_ne hj (fun hy0 ↦ hxy (hx0.trans hy0.symm)), mul_zero]
          · rw [prefixCondWeight_apply_of_lt_ne hj hx0, zero_mul]
        · exact absurd hj (by decide)
      · rw [show Γ 1 1 = 1 by norm_num [Γ], ← htot]
        exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          split_ifs <;> [exact mul_nonneg (prefixCondWeight_nonneg hw.nonneg _ _ _ _)
            (prefixCondWeight_nonneg hw.nonneg _ _ _ _); exact le_rfl]
      · rcases hfin2 j with rfl | rfl <;> exact absurd hj (by decide)
  have hbd : ∀ x y : Fin 2 → Bool, f x - f y ≤ ∑ i : Fin 2, if x i = y i then 0 else c i := by
    intro x y; rw [Fin.sum_univ_two]
    rcases hx_cases x with rfl | rfl | rfl | rfl <;>
      rcases hx_cases y with rfl | rfl | rfl | rfl <;> norm_num [f, c, e2]
  have hV_eq : ∑ i : Fin 2, (Γ i i * c i + ∑ j : Fin 2, if i < j then Γ i j * c j else 0) ^ 2 =
      13 / 4 := by rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [Γ, c]
  have hmean : ∑ x, w x * f x = 1 := by rw [hsum2]; norm_num [w, f, e2]
  have hint : ∫ x', f x' ∂P = 1 := by
    rw [integral_eq_sum_measureReal]; simp_rw [hP_real]; exact hmean
  have hm_meas : IsMartonCoupling (fun x ↦ P.real {x}) Γ := by simpa only [hP_real] using hm
  have hmgf_le := martonCoupling_mgf_le hw hm (fun _ ↦ by norm_num) hbd 1; rw [hV_eq] at hmgf_le
  have hmgf_val : ∑ x, w x * Real.exp (1 * (f x - ∑ x', w x' * f x')) =
      (3 / 8) * Real.exp 1 + 1 / 4 + (3 / 8) * Real.exp (-1) := by
    rw [hmean, hsum2]; norm_num [w, f, e2]; ring
  have hexp_quarter : Real.exp ((1 : ℝ) ^ 2 / 8 * 2) < 1.3 := lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    (by rw [← Real.exp_nat_mul, show (4 : ℕ) * ((1 : ℝ) ^ 2 / 8 * 2) = 1 by norm_num]
        linarith [Real.exp_one_lt_d9])
  have hmgf_gt : Real.exp ((1 : ℝ) ^ 2 / 8 * 2) <
      ∑ x, w x * Real.exp (1 * (f x - ∑ x', w x' * f x')) := by
    rw [hmgf_val]; have hinv : 1 / (2.72 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith [Real.exp_one_gt_d9]
  have htail_eq : P.real {x | (1 : ℝ) ≤ |f x - ∫ x', f x' ∂P|} = 3 / 4 := by
    rw [hint, measureReal_setOf_eq_sum]; simp_rw [hP_real]; rw [hsum2]; norm_num [w, f, e2]
  have htail_gt : 2 * Real.exp (- 2 * (1 : ℝ) ^ 2 / 2) <
      P.real {x | (1 : ℝ) ≤ |f x - ∫ x', f x' ∂P|} := by
    rw [htail_eq, show - 2 * (1 : ℝ) ^ 2 / 2 = -1 by norm_num, Real.exp_neg,
      show 2 * (Real.exp 1)⁻¹ = 2 / Real.exp 1 from div_eq_mul_inv 2 (Real.exp 1),
      div_lt_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have htail_le := martonCoupling_measureReal_abs_sub_integral_ge_le hm_meas (fun _ ↦ by norm_num)
    hbd (u := 1) (by norm_num) (by rw [hV_eq]; norm_num); rw [hV_eq] at htail_le
  exact ⟨w, P, Γ, f, c, hw, hP_inst, hP_real, hdep, rfl, rfl, rfl, rfl, hm, fun _ ↦ by norm_num,
    hbd, hV_eq, hmean, hint, hmgf_gt, hmgf_le, htail_eq, htail_gt, htail_le⟩

end SchurAndWitness

end ProbabilityTheory
