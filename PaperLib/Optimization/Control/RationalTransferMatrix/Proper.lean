module

public import PaperLib.Optimization.Control.ContinuousBehavioral.ProperRational
public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Matrix
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Proper Rational Transfer Matrices and the Stable Subalgebra $\mathcal{RH}_\infty$

Extensions of scalar and matrix rational properness (`PaperLib.RatFunc.IsProper`,
`PaperLib.Matrix.IsProperRatFunc` from
`PaperLib.Optimization.Control.ContinuousBehavioral.ProperRational`), scalar proper complex
Hurwitz-stable real rational functions (`RatFunc.IsRHInfty`), entrywise $\mathcal{RH}_\infty$
transfer matrices (`Matrix.IsRHInfty`), the subtype ring/module `Matrix.RHInfty`, and non-vacuity
and sharpness witnesses:

1. **Numerator/denominator arithmetic and `RatFunc.IsProper` closure**:
   Negation and scalar-multiplication formulas for `RatFunc.num` and `RatFunc.denom`,
   fraction representations for addition and multiplication, cross-degree bounds, and properness
   closure under negation (`iff`), scalar multiplication, natural powers, finite products, and
   inversion.
2. **Scalar $\mathcal{RH}_\infty$ rational functions (`RatFunc.IsProperRHInfty`)**:
   Proper real rational functions whose reduced denominator maps to a complex Hurwitz-stable
   polynomial (`Polynomial.IsComplexHurwitzStable`), closed under `0`, `1`, constants,
   rational clearing, negation, addition, subtraction, multiplication, scalar multiplication,
   powers, finite sums/products, and unit/inverse characterizations.
3. **Matrix properness extensions (`Matrix.IsProperRatFunc`)**:
   Closure under scalar multiplication, negation (`iff`), powers, block formation, determinants,
   and adjugates over arbitrary fields.
4. **Matrix $\mathcal{RH}_\infty$ transfer matrices (`Matrix.IsRHInfty`, `Matrix.RHInfty`)**:
   Entrywise $\mathcal{RH}_\infty$ predicate closed under matrix ring and block operations,
   determinant, and adjugate, together with the subtype `Matrix.RHInfty m p` equipped with
   `AddCommGroup`, `Module ℝ`, and square-matrix `Ring` instances.
5. **Non-vacuity and sharpness witnesses**:
   Scalar and `2 × 2` witnesses separating properness, $\mathcal{RH}_\infty$, and invertibility.

## Main declarations

* `RatFunc.finset_prod_closed`, `RatFunc.finset_sum_closed`, `RatFunc.denom_neg_eq`,
  `RatFunc.num_neg_eq`, `RatFunc.denom_smul`, `RatFunc.num_smul`, `RatFunc.natDegree_add_cross_le`,
  `RatFunc.natDegree_mul_num_le`, `RatFunc.add_eq_div`, `RatFunc.mul_eq_div`,
  `RatFunc.isProper_neg_iff`, `RatFunc.isProper_smul`, `RatFunc.isProper_pow`,
  `RatFunc.isProper_prod`, `RatFunc.isProper_inv_iff`.
* `RatFunc.IsProperRHInfty`, `RatFunc.isProperRHInfty_def`, `RatFunc.isProperRHInfty_iff`,
  `RatFunc.isProperRHInfty_div`, `RatFunc.IsProperRHInfty.inv_iff`,
  `RatFunc.IsProperRHInfty.exists_mul_eq_one_iff`.
* `Matrix.IsProperRatFunc.smul`, `Matrix.isProperRatFunc_neg_iff`,
  `Matrix.IsProperRatFunc.pow`, `Matrix.IsProperRatFunc.fromBlocks`,
  `Matrix.IsProperRatFunc.det`, `Matrix.IsProperRatFunc.adjugate`.
* `Matrix.IsRHInfty`, `Matrix.isRHInfty_def`, `Matrix.isRHInfty_iff`,
  `Matrix.IsRHInfty.isProperRatFunc`, `Matrix.IsRHInfty.det`, `Matrix.IsRHInfty.adjugate`.
* `Matrix.RHInfty`, `Matrix.RHInfty.instAddCommGroup`, `Matrix.RHInfty.instModule`,
  `Matrix.RHInfty.instRing`.
* `RatFunc.exists_isProperRHInfty_witnesses`, `Matrix.exists_rhInfty_fin_two_witness`.
-/

public section

open Polynomial

/-! ### 1. Numerator/Denominator Helpers and `RatFunc.IsProper` Extensions -/

namespace RatFunc

section Helpers

/-- Finite product closure for a predicate preserved by `1` and `*` in a commutative monoid. -/
theorem finset_prod_closed {α ι : Type*} [CommMonoid α] {P : α → Prop}
    (h1 : P 1) (hmul : ∀ {x y}, P x → P y → P (x * y))
    (s : Finset ι) (f : ι → α) (hf : ∀ i ∈ s, P (f i)) : P (∏ i ∈ s, f i) :=
  Finset.prod_induction f P (fun _ _ hx hy ↦ hmul hx hy) h1 hf

/-- Finite sum closure for a predicate preserved by `0` and `+` in an additive commutative
monoid. -/
theorem finset_sum_closed {α ι : Type*} [AddCommMonoid α] {P : α → Prop}
    (h0 : P 0) (hadd : ∀ {x y}, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → α) (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) :=
  Finset.sum_induction f P (fun _ _ hx hy ↦ hadd hx hy) h0 hf

/-- Reduced denominator is invariant under negation. -/
theorem denom_neg_eq {K : Type*} [Field K] (r : RatFunc K) : (-r).denom = r.denom := by
  refine Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (-r))
    (RatFunc.monic_denom r) (associated_of_dvd_dvd ?_ ?_)
  · rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero r)]
    exact ⟨-r.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  · rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero (-r))]
    exact ⟨-(-r).num, by rw [map_neg, neg_div, RatFunc.num_div_denom, neg_neg]⟩

/-- Reduced numerator commutes with negation. -/
theorem num_neg_eq {K : Type*} [Field K] (r : RatFunc K) : (-r).num = -r.num := by
  have hmul := RatFunc.num_denom_neg r
  rw [denom_neg_eq r] at hmul
  exact mul_right_cancel₀ (RatFunc.denom_ne_zero r) hmul

/-- Reduced denominator is invariant under nonzero scalar multiplication. -/
theorem denom_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (r : RatFunc K) :
    (c • r).denom = r.denom := by
  refine Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (c • r))
    (RatFunc.monic_denom r) (associated_of_dvd_dvd ?_ ?_)
  · rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero r)]
    exact ⟨Polynomial.C c * r.num, by
      rw [RatFunc.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C, mul_div_assoc,
        RatFunc.num_div_denom]⟩
  · rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero (c • r))]
    exact ⟨Polynomial.C c⁻¹ * (c • r).num, by
      rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc, RatFunc.num_div_denom,
        ← RatFunc.smul_eq_C_mul, inv_smul_smul₀ hc]⟩

/-- Reduced numerator scales by `Polynomial.C c` under scalar multiplication. -/
theorem num_smul {K : Type*} [Field K] (c : K) (r : RatFunc K) :
    (c • r).num = Polynomial.C c * r.num := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hmul : (c • r).num * r.denom = (Polynomial.C c * r.num) * (c • r).denom := by
      rw [RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero r), RatFunc.smul_eq_C_mul,
        map_mul, RatFunc.algebraMap_C, mul_div_assoc, RatFunc.num_div_denom]
    rw [denom_smul hc r] at hmul
    exact mul_right_cancel₀ (RatFunc.denom_ne_zero r) hmul

/-- Cross-multiplied numerator degree bound for the sum of two proper rational functions. -/
theorem natDegree_add_cross_le {K : Type*} [Field K] {r₁ r₂ : RatFunc K}
    (h₁ : PaperLib.RatFunc.IsProper r₁) (h₂ : PaperLib.RatFunc.IsProper r₂) :
    (r₁.num * r₂.denom + r₁.denom * r₂.num).natDegree ≤ (r₁.denom * r₂.denom).natDegree := by
  have h₁' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₁).mp h₁
  have h₂' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₂).mp h₂
  rw [Polynomial.natDegree_mul (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add_right h₁' _))
    ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left h₂' _)))

/-- Product numerator degree bound for two proper rational functions. -/
theorem natDegree_mul_num_le {K : Type*} [Field K] {r₁ r₂ : RatFunc K}
    (h₁ : PaperLib.RatFunc.IsProper r₁) (h₂ : PaperLib.RatFunc.IsProper r₂) :
    (r₁.num * r₂.num).natDegree ≤ (r₁.denom * r₂.denom).natDegree := by
  have h₁' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₁).mp h₁
  have h₂' := (PaperLib.RatFunc.isProper_iff_natDegree_le r₂).mp h₂
  rw [Polynomial.natDegree_mul (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)]
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h₁' h₂')

/-- Fraction representation of `r₁ + r₂` over `r₁.denom * r₂.denom`. -/
theorem add_eq_div {K : Type*} [Field K] (r₁ r₂ : RatFunc K) :
    r₁ + r₂ = algebraMap K[X] (RatFunc K) (r₁.num * r₂.denom + r₁.denom * r₂.num) /
      algebraMap K[X] (RatFunc K) (r₁.denom * r₂.denom) := by
  conv_lhs => rw [← r₁.num_div_denom, ← r₂.num_div_denom]
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₁))
    (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₂)),
    ← map_mul, ← map_mul, ← map_add, ← map_mul]

/-- Fraction representation of `r₁ * r₂` over `r₁.denom * r₂.denom`. -/
theorem mul_eq_div {K : Type*} [Field K] (r₁ r₂ : RatFunc K) :
    r₁ * r₂ = algebraMap K[X] (RatFunc K) (r₁.num * r₂.num) /
      algebraMap K[X] (RatFunc K) (r₁.denom * r₂.denom) := by
  conv_lhs => rw [← r₁.num_div_denom, ← r₂.num_div_denom]
  rw [div_mul_div_comm, ← map_mul, ← map_mul]

end Helpers

section ProperExtensions

@[simp]
theorem isProper_neg_iff {K : Type*} [Field K] (r : RatFunc K) :
    PaperLib.RatFunc.IsProper (-r) ↔ PaperLib.RatFunc.IsProper r :=
  ⟨fun h ↦ by simpa using h.neg, PaperLib.RatFunc.IsProper.neg⟩

/-- Scalar multiplication preserves properness of a rational function. -/
theorem isProper_smul {K : Type*} [Field K] (c : K) {r : RatFunc K}
    (hr : PaperLib.RatFunc.IsProper r) : PaperLib.RatFunc.IsProper (c • r) := by
  rw [RatFunc.smul_eq_C_mul]
  exact (PaperLib.RatFunc.isProper_C c).mul hr

/-- Natural-number powers preserve properness of a rational function. -/
theorem isProper_pow {K : Type*} [Field K] {r : RatFunc K}
    (hr : PaperLib.RatFunc.IsProper r) (n : ℕ) : PaperLib.RatFunc.IsProper (r ^ n) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hr

/-- Finite products of proper rational functions are proper. -/
theorem isProper_prod {K ι : Type*} [Field K] (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, PaperLib.RatFunc.IsProper (f i)) :
    PaperLib.RatFunc.IsProper (∏ i ∈ s, f i) :=
  finset_prod_closed PaperLib.RatFunc.isProper_one PaperLib.RatFunc.IsProper.mul s f hf

/-- A nonzero proper rational function `r` has proper inverse `r⁻¹` if and only if its
numerator and denominator have equal natural degrees. -/
theorem isProper_inv_iff {K : Type*} [Field K] {r : RatFunc K}
    (hr : PaperLib.RatFunc.IsProper r) (hr0 : r ≠ 0) :
    PaperLib.RatFunc.IsProper r⁻¹ ↔ r.num.natDegree = r.denom.natDegree := by
  have hrnum : r.num ≠ 0 := RatFunc.num_ne_zero hr0
  have hmul : r⁻¹.num * r.num = r.denom * r⁻¹.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hrnum).mpr (by conv_lhs => rw [← r.num_div_denom, inv_div])
  have hdeg_eq :
      r⁻¹.num.natDegree + r.num.natDegree = r.denom.natDegree + r⁻¹.denom.natDegree := by
    rw [← Polynomial.natDegree_mul (RatFunc.num_ne_zero (inv_ne_zero hr0)) hrnum,
      ← Polynomial.natDegree_mul (RatFunc.denom_ne_zero r) (RatFunc.denom_ne_zero r⁻¹), hmul]
  rw [PaperLib.RatFunc.isProper_iff_natDegree_le]
  have hr' := (PaperLib.RatFunc.isProper_iff_natDegree_le r).mp hr
  omega

end ProperExtensions

/-! ### 2. Scalar Proper Complex Hurwitz-Stable Rational Functions ($\mathcal{RH}_\infty$) -/

section RHInfty

/-- A real rational function `r : RatFunc ℝ` belongs to `IsProperRHInfty` ($\mathcal{RH}_\infty$)
if it is proper (`r.IsProper`) and its reduced denominator maps to a complex Hurwitz-stable
polynomial. -/
def IsProperRHInfty (r : RatFunc ℝ) : Prop :=
  PaperLib.RatFunc.IsProper r ∧ (r.denom.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable

/-- Definitional unfolding of `RatFunc.IsProperRHInfty`. -/
theorem isProperRHInfty_def (r : RatFunc ℝ) :
    r.IsProperRHInfty =
      (PaperLib.RatFunc.IsProper r ∧ (r.denom.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable) := by
  rfl

@[grind =]
lemma isProperRHInfty_iff (r : RatFunc ℝ) :
    r.IsProperRHInfty ↔
      PaperLib.RatFunc.IsProper r ∧ (r.denom.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
  rfl

/-- Every rational function in `RatFunc.IsProperRHInfty` is proper. -/
theorem IsProperRHInfty.isProper {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    PaperLib.RatFunc.IsProper r :=
  hr.1

/-- The complexified reduced denominator of an `IsProperRHInfty` rational function is complex
Hurwitz stable. -/
theorem IsProperRHInfty.isComplexHurwitzStable_denom {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    (r.denom.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable :=
  hr.2

/-- The reduced denominator of an `IsProperRHInfty` rational function is real Hurwitz stable. -/
theorem IsProperRHInfty.isHurwitzStable_denom {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    PaperLib.Polynomial.IsHurwitzStable r.denom :=
  (Polynomial.isComplexHurwitzStable_map_real_iff r.denom).mp hr.2

@[simp]
theorem isProperRHInfty_zero : (0 : RatFunc ℝ).IsProperRHInfty := by
  simp [IsProperRHInfty, Polynomial.isComplexHurwitzStable_one]

@[simp]
theorem isProperRHInfty_one : (1 : RatFunc ℝ).IsProperRHInfty := by
  simp [IsProperRHInfty, Polynomial.isComplexHurwitzStable_one]

@[simp]
theorem isProperRHInfty_C (c : ℝ) : (RatFunc.C c).IsProperRHInfty := by
  simp [IsProperRHInfty, Polynomial.isComplexHurwitzStable_one]

/-- Rational clearing for `RatFunc.IsProperRHInfty`: if `p.natDegree ≤ q.natDegree` and
`(q.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable`, then `p / q` lies in `IsProperRHInfty`. -/
theorem isProperRHInfty_div {p q : ℝ[X]} (hdeg : p.natDegree ≤ q.natDegree)
    (hq : (q.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q).IsProperRHInfty := by
  have hq0 : q ≠ 0 := fun h ↦ hq.ne_zero (by simp [h])
  exact ⟨PaperLib.RatFunc.isProper_div_of_natDegree_le hq0 hdeg,
    hq.of_dvd (Polynomial.map_dvd (algebraMap ℝ ℂ) (RatFunc.denom_div_dvd p q))⟩

/-- `RatFunc.IsProperRHInfty` is closed under negation. -/
theorem IsProperRHInfty.neg {r : RatFunc ℝ} (hr : r.IsProperRHInfty) : (-r).IsProperRHInfty := by
  rw [isProperRHInfty_iff, denom_neg_eq r]
  exact ⟨hr.1.neg, hr.2⟩

@[simp]
theorem isProperRHInfty_neg_iff (r : RatFunc ℝ) :
    (-r).IsProperRHInfty ↔ r.IsProperRHInfty :=
  ⟨fun h ↦ by simpa using h.neg, IsProperRHInfty.neg⟩

/-- `RatFunc.IsProperRHInfty` is closed under addition. -/
theorem IsProperRHInfty.add {r₁ r₂ : RatFunc ℝ}
    (h₁ : r₁.IsProperRHInfty) (h₂ : r₂.IsProperRHInfty) :
    (r₁ + r₂).IsProperRHInfty := by
  rw [add_eq_div]
  refine isProperRHInfty_div (natDegree_add_cross_le h₁.1 h₂.1) ?_
  rw [Polynomial.map_mul, Polynomial.isComplexHurwitzStable_mul_iff]
  exact ⟨h₁.2, h₂.2⟩

/-- `RatFunc.IsProperRHInfty` is closed under subtraction. -/
theorem IsProperRHInfty.sub {r₁ r₂ : RatFunc ℝ}
    (h₁ : r₁.IsProperRHInfty) (h₂ : r₂.IsProperRHInfty) :
    (r₁ - r₂).IsProperRHInfty := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- `RatFunc.IsProperRHInfty` is closed under multiplication. -/
theorem IsProperRHInfty.mul {r₁ r₂ : RatFunc ℝ}
    (h₁ : r₁.IsProperRHInfty) (h₂ : r₂.IsProperRHInfty) :
    (r₁ * r₂).IsProperRHInfty := by
  rw [mul_eq_div]
  refine isProperRHInfty_div (natDegree_mul_num_le h₁.1 h₂.1) ?_
  rw [Polynomial.map_mul, Polynomial.isComplexHurwitzStable_mul_iff]
  exact ⟨h₁.2, h₂.2⟩

/-- `RatFunc.IsProperRHInfty` is closed under real scalar multiplication. -/
theorem IsProperRHInfty.smul (c : ℝ) {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    (c • r).IsProperRHInfty := by
  rw [RatFunc.smul_eq_C_mul]
  exact (isProperRHInfty_C c).mul hr

/-- `RatFunc.IsProperRHInfty` is closed under natural-number powers. -/
theorem IsProperRHInfty.pow {r : RatFunc ℝ} (hr : r.IsProperRHInfty) (n : ℕ) :
    (r ^ n).IsProperRHInfty := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hr

/-- Finite sums of `RatFunc.IsProperRHInfty` elements lie in `RatFunc.IsProperRHInfty`. -/
theorem isProperRHInfty_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (hf : ∀ i ∈ s, (f i).IsProperRHInfty) : (∑ i ∈ s, f i).IsProperRHInfty :=
  finset_sum_closed isProperRHInfty_zero IsProperRHInfty.add s f hf

/-- Finite products of `RatFunc.IsProperRHInfty` elements lie in `RatFunc.IsProperRHInfty`. -/
theorem isProperRHInfty_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℝ)
    (hf : ∀ i ∈ s, (f i).IsProperRHInfty) : (∏ i ∈ s, f i).IsProperRHInfty :=
  finset_prod_closed isProperRHInfty_one IsProperRHInfty.mul s f hf

/-- Sufficiency for `r⁻¹ ∈ IsProperRHInfty`: if `r.num` maps to a complex Hurwitz-stable
polynomial and `r.num.natDegree = r.denom.natDegree`, then `r⁻¹.IsProperRHInfty`. -/
theorem IsProperRHInfty.inv_of_isComplexHurwitzStable {r : RatFunc ℝ}
    (hnum : (r.num.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable)
    (hdeg : r.num.natDegree = r.denom.natDegree) : r⁻¹.IsProperRHInfty := by
  have hinv_eq :
      r⁻¹ = algebraMap ℝ[X] (RatFunc ℝ) r.denom / algebraMap ℝ[X] (RatFunc ℝ) r.num := by
    conv_lhs => rw [← r.num_div_denom, inv_div]
  rw [hinv_eq]
  exact isProperRHInfty_div (le_of_eq hdeg.symm) hnum

/-- Inverse criterion for nonzero `r : RatFunc ℝ` in `IsProperRHInfty` (guarded by `r ≠ 0` against
totalized `0⁻¹ = 0`). -/
theorem IsProperRHInfty.inv_iff {r : RatFunc ℝ} (hr : r.IsProperRHInfty) (hr0 : r ≠ 0) :
    r⁻¹.IsProperRHInfty ↔ (r.num.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ∧
      r.num.natDegree = r.denom.natDegree := by
  refine ⟨fun hinv ↦ ?_,
    fun ⟨hnum, hdeg⟩ ↦ IsProperRHInfty.inv_of_isComplexHurwitzStable hnum hdeg⟩
  exact ⟨hinv.isComplexHurwitzStable_denom.of_dvd (Polynomial.map_dvd (algebraMap ℝ ℂ)
    (RatFunc.associated_denom_inv hr0).symm.dvd), (isProper_inv_iff hr.1 hr0).mp hinv.1⟩

/-- Unit criterion in `IsProperRHInfty`: `r` admits an `IsProperRHInfty` multiplicative inverse if
and only if its reduced numerator is complex Hurwitz stable and has the same degree as its
denominator. -/
theorem IsProperRHInfty.exists_mul_eq_one_iff {r : RatFunc ℝ} (hr : r.IsProperRHInfty) :
    (∃ s : RatFunc ℝ, s.IsProperRHInfty ∧ r * s = 1) ↔
      (r.num.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ∧
        r.num.natDegree = r.denom.natDegree := by
  refine ⟨?_, fun ⟨hnum, hdeg⟩ ↦ ?_⟩
  · rintro ⟨s, hs, hrs⟩
    exact (hr.inv_iff (left_ne_zero_of_mul_eq_one hrs)).mp
      ((eq_inv_of_mul_eq_one_right hrs) ▸ hs)
  · have hrnum : r.num ≠ 0 := fun h ↦ hnum.ne_zero (by simp [h])
    exact ⟨r⁻¹, IsProperRHInfty.inv_of_isComplexHurwitzStable hnum hdeg,
      mul_inv_cancel₀ (mt RatFunc.num_eq_zero_iff.mpr hrnum)⟩

end RHInfty

end RatFunc

/-! ### 3. Matrix Properness Extensions and $\mathcal{RH}_\infty$ Transfer Matrices -/

namespace Matrix

section ProperMatrixExtensions

/-- Scalar multiplication preserves `Matrix.IsProperRatFunc`. -/
theorem IsProperRatFunc.smul {m n K : Type*} [Field K] (c : K)
    {A : Matrix m n (RatFunc K)} (hA : PaperLib.Matrix.IsProperRatFunc A) :
    PaperLib.Matrix.IsProperRatFunc (c • A) :=
  fun i j ↦ RatFunc.isProper_smul c (hA i j)

@[simp]
theorem isProperRatFunc_neg_iff {m n K : Type*} [Field K] (A : Matrix m n (RatFunc K)) :
    PaperLib.Matrix.IsProperRatFunc (-A) ↔ PaperLib.Matrix.IsProperRatFunc A :=
  ⟨fun h ↦ by simpa using h.neg, PaperLib.Matrix.IsProperRatFunc.neg⟩

/-- Natural-number powers of a square proper rational matrix remain proper. -/
theorem IsProperRatFunc.pow {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n (RatFunc K)} (hA : PaperLib.Matrix.IsProperRatFunc A) (k : ℕ) :
    PaperLib.Matrix.IsProperRatFunc (A ^ k) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul hA

/-- Block matrix formation from proper rational blocks yields a proper rational matrix. -/
theorem IsProperRatFunc.fromBlocks {m₁ m₂ p₁ p₂ K : Type*} [Field K]
    {A : Matrix m₁ p₁ (RatFunc K)} {B : Matrix m₁ p₂ (RatFunc K)}
    {C : Matrix m₂ p₁ (RatFunc K)} {D : Matrix m₂ p₂ (RatFunc K)}
    (hA : PaperLib.Matrix.IsProperRatFunc A) (hB : PaperLib.Matrix.IsProperRatFunc B)
    (hC : PaperLib.Matrix.IsProperRatFunc C) (hD : PaperLib.Matrix.IsProperRatFunc D) :
    PaperLib.Matrix.IsProperRatFunc (Matrix.fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- The determinant of a square proper rational matrix is a proper rational function. -/
theorem IsProperRatFunc.det {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n (RatFunc K)} (hA : PaperLib.Matrix.IsProperRatFunc A) :
    PaperLib.RatFunc.IsProper A.det := by
  rw [Matrix.det_apply]
  refine PaperLib.RatFunc.IsProper.sum fun σ _ ↦ ?_
  have hprod : PaperLib.RatFunc.IsProper (∏ i : n, A (σ i) i) :=
    RatFunc.isProper_prod Finset.univ _ fun i _ ↦ hA (σ i) i
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact RatFunc.isProper_smul _ hprod

/-- The adjugate of a square proper rational matrix is proper. -/
theorem IsProperRatFunc.adjugate {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n (RatFunc K)} (hA : PaperLib.Matrix.IsProperRatFunc A) :
    PaperLib.Matrix.IsProperRatFunc A.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine IsProperRatFunc.det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; rw [Matrix.updateRow_self]; by_cases hb : b = i <;> simp [hb]
  · rw [Matrix.updateRow_ne ha]; exact hA a b

end ProperMatrixExtensions

section MatrixRHInfty

variable {m n p : Type*}

/-- A rational transfer matrix `G : Matrix m p (RatFunc ℝ)` belongs to `Matrix.IsRHInfty`
($\mathcal{RH}_\infty^{m \times p}$) if every entry satisfies `RatFunc.IsProperRHInfty`. -/
def IsRHInfty (G : Matrix m p (RatFunc ℝ)) : Prop :=
  ∀ i j, (G i j).IsProperRHInfty

/-- Definitional unfolding of `Matrix.IsRHInfty`. -/
theorem isRHInfty_def (G : Matrix m p (RatFunc ℝ)) :
    G.IsRHInfty = ∀ i j, (G i j).IsProperRHInfty := by
  rfl

@[grind =]
lemma isRHInfty_iff (G : Matrix m p (RatFunc ℝ)) :
    G.IsRHInfty ↔ ∀ i j, (G i j).IsProperRHInfty := by
  rfl

/-- Entrywise projection of `Matrix.IsRHInfty`. -/
theorem IsRHInfty.apply {G : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) (i : m) (j : p) :
    (G i j).IsProperRHInfty :=
  hG i j

/-- Every matrix in `Matrix.IsRHInfty` is proper. -/
theorem IsRHInfty.isProperRatFunc {G : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) :
    PaperLib.Matrix.IsProperRatFunc G :=
  fun i j ↦ (hG i j).isProper

@[simp]
theorem isRHInfty_zero : (0 : Matrix m p (RatFunc ℝ)).IsRHInfty :=
  fun _ _ ↦ RatFunc.isProperRHInfty_zero

@[simp]
theorem isRHInfty_one [DecidableEq n] : (1 : Matrix n n (RatFunc ℝ)).IsRHInfty :=
  fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `Matrix.IsRHInfty` is closed under negation. -/
theorem IsRHInfty.neg {G : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) : (-G).IsRHInfty :=
  fun i j ↦ (hG i j).neg

/-- `Matrix.IsRHInfty` is closed under addition. -/
theorem IsRHInfty.add {G H : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (G + H).IsRHInfty :=
  fun i j ↦ (hG i j).add (hH i j)

/-- `Matrix.IsRHInfty` is closed under subtraction. -/
theorem IsRHInfty.sub {G H : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (G - H).IsRHInfty :=
  fun i j ↦ (hG i j).sub (hH i j)

/-- `Matrix.IsRHInfty` is closed under real scalar multiplication. -/
theorem IsRHInfty.smul (c : ℝ) {G : Matrix m p (RatFunc ℝ)} (hG : G.IsRHInfty) :
    (c • G).IsRHInfty :=
  fun i j ↦ (hG i j).smul c

/-- `Matrix.IsRHInfty` is closed under matrix multiplication. -/
theorem IsRHInfty.mul [Fintype n] {G : Matrix m n (RatFunc ℝ)} {H : Matrix n p (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) : (G * H).IsRHInfty :=
  fun i j ↦ RatFunc.isProperRHInfty_sum Finset.univ _ fun k _ ↦ (hG i k).mul (hH k j)

/-- `Matrix.IsRHInfty` is closed under natural-number matrix powers. -/
theorem IsRHInfty.pow [Fintype n] [DecidableEq n] {G : Matrix n n (RatFunc ℝ)}
    (hG : G.IsRHInfty) (k : ℕ) : (G ^ k).IsRHInfty := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact ih.mul hG

/-- Block matrix formation preserves `Matrix.IsRHInfty`. -/
theorem IsRHInfty.fromBlocks {m₁ m₂ p₁ p₂ : Type*}
    {A : Matrix m₁ p₁ (RatFunc ℝ)} {B : Matrix m₁ p₂ (RatFunc ℝ)}
    {C : Matrix m₂ p₁ (RatFunc ℝ)} {D : Matrix m₂ p₂ (RatFunc ℝ)}
    (hA : A.IsRHInfty) (hB : B.IsRHInfty) (hC : C.IsRHInfty) (hD : D.IsRHInfty) :
    (Matrix.fromBlocks A B C D).IsRHInfty := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- The determinant of a square `Matrix.IsRHInfty` matrix lies in `RatFunc.IsProperRHInfty`. -/
theorem IsRHInfty.det [Fintype n] [DecidableEq n] {G : Matrix n n (RatFunc ℝ)}
    (hG : G.IsRHInfty) : G.det.IsProperRHInfty := by
  rw [Matrix.det_apply]
  refine RatFunc.isProperRHInfty_sum Finset.univ _ fun σ _ ↦ ?_
  have hprod : (∏ i : n, G (σ i) i).IsProperRHInfty :=
    RatFunc.isProperRHInfty_prod Finset.univ _ fun i _ ↦ hG (σ i) i
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  exact hprod.smul _

/-- The adjugate of a square `Matrix.IsRHInfty` matrix lies in `Matrix.IsRHInfty`. -/
theorem IsRHInfty.adjugate [Fintype n] [DecidableEq n] {G : Matrix n n (RatFunc ℝ)}
    (hG : G.IsRHInfty) : G.adjugate.IsRHInfty := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine IsRHInfty.det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; rw [Matrix.updateRow_self]; by_cases hb : b = i <;> simp [hb]
  · rw [Matrix.updateRow_ne ha]; exact hG a b

end MatrixRHInfty

/-! ### 4. Subtype Algebra `Matrix.RHInfty` -/

/-- Subtype of proper complex Hurwitz-stable real rational transfer matrices
`Matrix m p (RatFunc ℝ)` ($\mathcal{RH}_\infty^{m \times p}$). -/
@[expose] def RHInfty (m p : Type*) :=
  {G : Matrix m p (RatFunc ℝ) // G.IsRHInfty}

namespace RHInfty

section Rectangular

variable {m p : Type*}

/-- Canonical coercion from `Matrix.RHInfty m p` to `Matrix m p (RatFunc ℝ)`. -/
instance instCoeOut : CoeOut (RHInfty m p) (Matrix m p (RatFunc ℝ)) :=
  ⟨Subtype.val⟩

/-- Extensionality for `Matrix.RHInfty`. -/
@[ext]
theorem ext {A B : RHInfty m p} (h : (A : Matrix m p (RatFunc ℝ)) = B) : A = B :=
  Subtype.ext h

/-- The underlying matrix of `A : Matrix.RHInfty m p` satisfies `Matrix.IsRHInfty`. -/
theorem isRHInfty (A : RHInfty m p) : (A : Matrix m p (RatFunc ℝ)).IsRHInfty :=
  A.2

/-- Zero element of `Matrix.RHInfty m p`. -/
noncomputable instance instZero : Zero (RHInfty m p) := ⟨⟨0, Matrix.isRHInfty_zero⟩⟩

/-- Negation on `Matrix.RHInfty m p`. -/
noncomputable instance instNeg : Neg (RHInfty m p) := ⟨fun A ↦ ⟨-A.1, A.2.neg⟩⟩

/-- Addition on `Matrix.RHInfty m p`. -/
noncomputable instance instAdd : Add (RHInfty m p) := ⟨fun A B ↦ ⟨A.1 + B.1, A.2.add B.2⟩⟩

/-- Subtraction on `Matrix.RHInfty m p`. -/
noncomputable instance instSub : Sub (RHInfty m p) := ⟨fun A B ↦ ⟨A.1 - B.1, A.2.sub B.2⟩⟩

/-- Natural-number scalar multiplication on `Matrix.RHInfty m p`. -/
noncomputable instance instSMulNat : SMul ℕ (RHInfty m p) :=
  ⟨fun k A ↦ ⟨k • A.1, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact A.2.smul (k : ℝ)⟩⟩

/-- Integer scalar multiplication on `Matrix.RHInfty m p`. -/
noncomputable instance instSMulInt : SMul ℤ (RHInfty m p) :=
  ⟨fun k A ↦ ⟨k • A.1, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact A.2.smul (k : ℝ)⟩⟩

/-- Real scalar multiplication on `Matrix.RHInfty m p`. -/
noncomputable instance instSMulReal : SMul ℝ (RHInfty m p) := ⟨fun c A ↦ ⟨c • A.1, A.2.smul c⟩⟩

@[simp] theorem coe_zero : ((0 : RHInfty m p) : Matrix m p (RatFunc ℝ)) = 0 := rfl

@[simp] theorem coe_neg (A : RHInfty m p) :
    ((-A : RHInfty m p) : Matrix m p (RatFunc ℝ)) = -(A : Matrix m p (RatFunc ℝ)) := rfl

@[simp] theorem coe_add (A B : RHInfty m p) :
    ((A + B : RHInfty m p) : Matrix m p (RatFunc ℝ)) =
      (A : Matrix m p (RatFunc ℝ)) + (B : Matrix m p (RatFunc ℝ)) := rfl

@[simp] theorem coe_sub (A B : RHInfty m p) :
    ((A - B : RHInfty m p) : Matrix m p (RatFunc ℝ)) =
      (A : Matrix m p (RatFunc ℝ)) - (B : Matrix m p (RatFunc ℝ)) := rfl

@[simp] theorem coe_smul (c : ℝ) (A : RHInfty m p) :
    ((c • A : RHInfty m p) : Matrix m p (RatFunc ℝ)) = c • (A : Matrix m p (RatFunc ℝ)) := rfl

/-- Additive commutative group structure on `Matrix.RHInfty m p`. -/
noncomputable instance instAddCommGroup : AddCommGroup (RHInfty m p) :=
  (Subtype.coe_injective : Function.Injective (Subtype.val : RHInfty m p →
    Matrix m p (RatFunc ℝ))).addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space (`Module ℝ`) structure on `Matrix.RHInfty m p`. -/
noncomputable instance instModule : Module ℝ (RHInfty m p) :=
  (Subtype.coe_injective : Function.Injective (Subtype.val : RHInfty m p →
    Matrix m p (RatFunc ℝ))).module ℝ ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

end Rectangular

/-- Multiplicative identity on square `Matrix.RHInfty n n`. -/
noncomputable instance instOne {n : Type*} [DecidableEq n] : One (RHInfty n n) :=
  ⟨⟨1, Matrix.isRHInfty_one⟩⟩

@[simp]
theorem coe_one {n : Type*} [DecidableEq n] :
    ((1 : RHInfty n n) : Matrix n n (RatFunc ℝ)) = 1 := rfl

/-- Matrix multiplication on square `Matrix.RHInfty n n`. -/
noncomputable instance instMul {n : Type*} [Fintype n] : Mul (RHInfty n n) :=
  ⟨fun A B ↦ ⟨A.1 * B.1, A.2.mul B.2⟩⟩

@[simp]
theorem coe_mul {n : Type*} [Fintype n] (A B : RHInfty n n) :
    ((A * B : RHInfty n n) : Matrix n n (RatFunc ℝ)) =
      (A : Matrix n n (RatFunc ℝ)) * (B : Matrix n n (RatFunc ℝ)) := rfl

/-- Natural-number cast into square `Matrix.RHInfty n n`. -/
noncomputable instance instNatCast {n : Type*} [DecidableEq n] : NatCast (RHInfty n n) :=
  ⟨fun k ↦ ⟨(k : Matrix n n (RatFunc ℝ)), by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℝ]
    exact Matrix.isRHInfty_one.smul (k : ℝ)⟩⟩

/-- Integer cast into square `Matrix.RHInfty n n`. -/
noncomputable instance instIntCast {n : Type*} [DecidableEq n] : IntCast (RHInfty n n) :=
  ⟨fun k ↦ ⟨(k : Matrix n n (RatFunc ℝ)), by
    rw [← zsmul_one, ← Int.cast_smul_eq_zsmul ℝ]
    exact Matrix.isRHInfty_one.smul (k : ℝ)⟩⟩

section SquareRing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Natural-number power on square `Matrix.RHInfty n n`. -/
noncomputable instance instNPow : NPow (RHInfty n n) := ⟨fun k A ↦ ⟨A.1 ^ k, A.2.pow k⟩⟩

@[simp]
theorem coe_pow (A : RHInfty n n) (k : ℕ) :
    ((A ^ k : RHInfty n n) : Matrix n n (RatFunc ℝ)) = (A : Matrix n n (RatFunc ℝ)) ^ k := rfl

/-- Unital associative ring structure on square `Matrix.RHInfty n n`. -/
noncomputable instance instRing : Ring (RHInfty n n) where
  __ := instAddCommGroup
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  left_distrib A B C := Subtype.ext (Matrix.mul_add A.1 B.1 C.1)
  right_distrib A B C := Subtype.ext (Matrix.add_mul A.1 B.1 C.1)
  zero_mul A := Subtype.ext (Matrix.zero_mul A.1)
  mul_zero A := Subtype.ext (Matrix.mul_zero A.1)
  npow k A := A ^ k
  npow_zero A := Subtype.ext (pow_zero A.1)
  npow_succ k A := Subtype.ext (pow_succ A.1 k)
  natCast k := k
  natCast_zero := Subtype.ext Nat.cast_zero
  natCast_succ k := Subtype.ext (Nat.cast_succ k)
  intCast k := k
  intCast_ofNat k := Subtype.ext (Int.cast_natCast k)
  intCast_negSucc k := Subtype.ext (Int.cast_negSucc k)

end SquareRing

end RHInfty

end Matrix

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace RatFunc

private lemma isComplexHurwitzStable_X_add_C_pos {a : ℝ} (ha : 0 < a) :
    ((Polynomial.X + Polynomial.C a).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
    Polynomial.isComplexHurwitzStable_X_add_C_iff]
  exact ha

private lemma isProperRHInfty_one_div_X_add_pos {a : ℝ} (ha : 0 < a) :
    ((1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C a)).IsProperRHInfty := by
  have heq : (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C a) =
      algebraMap ℝ[X] (RatFunc ℝ) 1 /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C a) := by
    simp
  rw [heq]
  exact isProperRHInfty_div (by simp) (isComplexHurwitzStable_X_add_C_pos ha)

/-- Concrete scalar witnesses separating $\mathcal{RH}_\infty$ units, strictly proper
$\mathcal{RH}_\infty$ non-units, and proper unstable rational functions. -/
theorem exists_isProperRHInfty_witnesses :
    (let u : RatFunc ℝ := (RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1)
     u.IsProperRHInfty ∧ ∃ v : RatFunc ℝ, v.IsProperRHInfty ∧ u * v = 1) ∧
    (let s : RatFunc ℝ := 1 / (RatFunc.X + RatFunc.C 1)
     s.IsProperRHInfty ∧ ¬ ∃ v : RatFunc ℝ, v.IsProperRHInfty ∧ s * v = 1) ∧
    (let w : RatFunc ℝ := 1 / (RatFunc.X - RatFunc.C 2)
     PaperLib.RatFunc.IsProper w ∧ ¬ w.IsProperRHInfty) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hu_eq : (RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ) =
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 2) /
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
      simp
    have hv_eq : (RatFunc.X + RatFunc.C 1) / (RatFunc.X + RatFunc.C 2 : RatFunc ℝ) =
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) /
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 2) := by
      simp
    have hu :
        ((RatFunc.X + RatFunc.C 2) / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ)).IsProperRHInfty := by
      rw [hu_eq]
      exact isProperRHInfty_div
        (by rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C])
        (isComplexHurwitzStable_X_add_C_pos one_pos)
    have hv :
        ((RatFunc.X + RatFunc.C 1) / (RatFunc.X + RatFunc.C 2 : RatFunc ℝ)).IsProperRHInfty := by
      rw [hv_eq]
      exact isProperRHInfty_div
        (by rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C])
        (isComplexHurwitzStable_X_add_C_pos two_pos)
    have hne1 : (RatFunc.X + RatFunc.C 1 : RatFunc ℝ) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1)
    have hne2 : (RatFunc.X + RatFunc.C 2 : RatFunc ℝ) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 2)
    exact ⟨hu, _, hv, by
      rw [div_mul_div_comm, mul_comm (RatFunc.X + RatFunc.C 2), div_self (mul_ne_zero hne1 hne2)]⟩
  · dsimp only
    have hs : (1 / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ)).IsProperRHInfty :=
      isProperRHInfty_one_div_X_add_pos one_pos
    refine ⟨hs, ?_⟩
    rw [hs.exists_mul_eq_one_iff]
    intro ⟨_, hdeg⟩
    have hs_eq : (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C 1) =
        algebraMap ℝ[X] (RatFunc ℝ) 1 /
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) := by
      simp
    have hs_ne : (1 / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ)) ≠ 0 := by
      rw [hs_eq]
      exact div_ne_zero (RatFunc.algebraMap_ne_zero one_ne_zero)
        (RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1))
    have hmul : (1 / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ)).num *
        (Polynomial.X + Polynomial.C 1) =
        1 * (1 / (RatFunc.X + RatFunc.C 1 : RatFunc ℝ)).denom :=
      (RatFunc.num_mul_eq_mul_denom_iff (Polynomial.X_add_C_ne_zero 1)).mpr hs_eq
    have hdeg_mul := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul (RatFunc.num_ne_zero hs_ne) (Polynomial.X_add_C_ne_zero 1),
      one_mul, Polynomial.natDegree_X_add_C, hdeg] at hdeg_mul
    omega
  · dsimp only
    have hw_eq : (1 : RatFunc ℝ) / (RatFunc.X - RatFunc.C 2) =
        algebraMap ℝ[X] (RatFunc ℝ) 1 /
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C 2) := by
      simp
    have hw_prop :
        PaperLib.RatFunc.IsProper ((1 : RatFunc ℝ) / (RatFunc.X - RatFunc.C 2)) := by
      rw [hw_eq]
      exact PaperLib.RatFunc.isProper_div_of_natDegree_le
        (Polynomial.X_sub_C_ne_zero 2) (by simp)
    refine ⟨hw_prop, fun hw_rh ↦ ?_⟩
    have hmul : (1 / (RatFunc.X - RatFunc.C 2 : RatFunc ℝ)).num *
        (Polynomial.X - Polynomial.C 2) =
        1 * (1 / (RatFunc.X - RatFunc.C 2 : RatFunc ℝ)).denom :=
      (RatFunc.num_mul_eq_mul_denom_iff (Polynomial.X_sub_C_ne_zero 2)).mpr hw_eq
    have hev : ((1 / (RatFunc.X - RatFunc.C 2 : RatFunc ℝ)).denom.map
        (algebraMap ℝ ℂ)).eval (2 : ℂ) = 0 := by
      have h := congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval (2 : ℂ)) hmul
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Complex.coe_algebraMap, Complex.ofReal_ofNat, sub_self, mul_zero, one_mul] at h
      exact h.symm
    have hre := hw_rh.isComplexHurwitzStable_denom.re_neg_of_eval_eq_zero hev
    norm_num at hre

end RatFunc

namespace Matrix

/-- Positive coupled `2 × 2` witness in `Matrix.RHInfty (Fin 2) (Fin 2)` whose determinant is in
`RatFunc.IsProperRHInfty` and whose adjugate remains in `Matrix.IsRHInfty`. -/
theorem exists_rhInfty_fin_two_witness :
    ∃ G : RHInfty (Fin 2) (Fin 2),
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)) 0 1 ≠ 0 ∧
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)).det.IsProperRHInfty ∧
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)).adjugate.IsRHInfty := by
  let a : RatFunc ℝ := 1 / (RatFunc.X + RatFunc.C 1)
  let b : RatFunc ℝ := 1 / (RatFunc.X + RatFunc.C 2)
  have ha : a.IsProperRHInfty := RatFunc.isProperRHInfty_one_div_X_add_pos one_pos
  have hb : b.IsProperRHInfty := RatFunc.isProperRHInfty_one_div_X_add_pos two_pos
  let G₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) := Matrix.of ![![a, b], ![0, a]]
  have hG₀ : G₀.IsRHInfty := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact RatFunc.isProperRHInfty_zero
    · exact ha
  refine ⟨⟨G₀, hG₀⟩, ?_, hG₀.det, hG₀.adjugate⟩
  change b ≠ 0
  have hden : (RatFunc.X + RatFunc.C (2 : ℝ)) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 2)
  exact div_ne_zero one_ne_zero hden

end Matrix
