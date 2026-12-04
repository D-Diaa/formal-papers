/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Multivariate Polynomial Reflection and Rational Inner Functions on $\mathbb{D}^n$

This module develops multivariate polynomial reflection `Complex.mvPolyReflect`, maximum-modulus
bounds on $\overline{\mathbb{D}^n}$, Rudin's characterization
`Complex.isRationalInner_iff_exists_reflect` of multivariate rational inner functions, and
$H^p(\mathbb{D}^n)$ inclusion.

## Main declarations

* `Complex.mvPolyReflectExp`, `Complex.mvPolyReflect`, `Complex.mvPolyReflect_involutive`,
  `Complex.mvPolyReflect_add_mul`, `Complex.eval_mvPolyReflect_eq`,
  `Complex.norm_eval_mvPolyReflect_eq`, `Complex.norm_eval_mvPolyReflect_le_of_nonvanishing`.
* `Complex.IsRationalInner`, `Complex.isRationalInner_iff_exists_reflect`,
  `Complex.IsRationalInner.norm_le_one`, `Complex.IsRationalInner.satisfiesPolydiscHardyBound`,
  `Complex.IsRationalInner.toPolydiscHardy`, `Complex.IsRationalInner.norm_toPolydiscHardy_le_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Multivariate Polynomial Reflection -/

section MvPolyReflect

/-- Reflected multi-index `(d j - α j)_j` for `d : Fin n → ℕ` and `α : Fin n →₀ ℕ`. -/
def mvPolyReflectExp {n : ℕ} (d : Fin n → ℕ) (α : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ d j - α j

@[simp, grind =]
theorem mvPolyReflectExp_apply {n : ℕ} (d : Fin n → ℕ) (α : Fin n →₀ ℕ) (j : Fin n) :
    mvPolyReflectExp d α j = d j - α j := by
  rfl

@[simp, grind =]
theorem mvPolyReflectExp_zero {n : ℕ} (d : Fin n → ℕ) :
    mvPolyReflectExp d 0 = Finsupp.equivFunOnFinite.symm d := by
  ext j; simp

theorem mvPolyReflectExp_involutive {n : ℕ} {d : Fin n → ℕ} {α : Fin n →₀ ℕ}
    (hα : ∀ j, α j ≤ d j) :
    mvPolyReflectExp d (mvPolyReflectExp d α) = α := by
  ext j; simp [Nat.sub_sub_self (hα j)]

theorem mvPolyReflectExp_add {n : ℕ} {d₁ d₂ : Fin n → ℕ} {α β : Fin n →₀ ℕ}
    (hα : ∀ j, α j ≤ d₁ j) (hβ : ∀ j, β j ≤ d₂ j) :
    mvPolyReflectExp (d₁ + d₂) (α + β) = mvPolyReflectExp d₁ α + mvPolyReflectExp d₂ β := by
  ext j
  simp only [mvPolyReflectExp_apply, Pi.add_apply, Finsupp.coe_add]
  have := hα j; have := hβ j; omega

/-- Reflection $\tilde{p}(z) = \sum_{\alpha \in \mathrm{supp}(p)} \overline{c_\alpha} \prod_j
z_j^{d_j - \alpha_j}$ of $p \in \mathbb{C}[z_1, \dots, z_n]$ relative to `d : Fin n → ℕ`. -/
def mvPolyReflect {n : ℕ} (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ α ∈ p.support, MvPolynomial.monomial (mvPolyReflectExp d α) (starRingEnd ℂ (p.coeff α))

/-- Definitional expansion of `Complex.mvPolyReflect`. -/
theorem mvPolyReflect_def {n : ℕ} (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d p =
      ∑ α ∈ p.support,
        MvPolynomial.monomial (mvPolyReflectExp d α) (starRingEnd ℂ (p.coeff α)) := by
  rfl

@[simp, grind =]
theorem mvPolyReflect_zero {n : ℕ} (d : Fin n → ℕ) :
    mvPolyReflect d (0 : MvPolynomial (Fin n) ℂ) = 0 := by simp [mvPolyReflect]

@[simp, grind =]
theorem mvPolyReflect_monomial {n : ℕ} (d : Fin n → ℕ) (α : Fin n →₀ ℕ) (c : ℂ) :
    mvPolyReflect d (monomial α c) = monomial (mvPolyReflectExp d α) (starRingEnd ℂ c) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · rw [mvPolyReflect_def, support_monomial, ite_eq_right hc, Finset.sum_singleton,
      coeff_monomial, ite_eq_left rfl]

@[simp, grind =]
theorem mvPolyReflect_C {n : ℕ} (d : Fin n → ℕ) (c : ℂ) :
    mvPolyReflect d (C c) = monomial (Finsupp.equivFunOnFinite.symm d) (starRingEnd ℂ c) := by
  rw [← monomial_zero', mvPolyReflect_monomial, mvPolyReflectExp_zero]

@[simp, grind =]
theorem mvPolyReflect_one {n : ℕ} (d : Fin n → ℕ) :
    mvPolyReflect d (1 : MvPolynomial (Fin n) ℂ) = ∏ j : Fin n, X j ^ d j := by
  rw [← C_1, mvPolyReflect_C, map_one, monomial_eq, C_1, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

@[simp, grind =]
theorem mvPolyReflect_add {n : ℕ} (d : Fin n → ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (p + q) = mvPolyReflect d p + mvPolyReflect d q := by
  classical
  have hsub (r : MvPolynomial (Fin n) ℂ) (hs : r.support ⊆ p.support ∪ q.support) :
      mvPolyReflect d r =
        ∑ α ∈ p.support ∪ q.support,
          monomial (mvPolyReflectExp d α) (starRingEnd ℂ (r.coeff α)) := by
    rw [mvPolyReflect_def]
    exact Finset.sum_subset hs fun α _ hα ↦ by
      rw [notMem_support_iff.mp hα, map_zero, monomial_zero]
  rw [hsub (p + q) support_add, hsub p Finset.subset_union_left,
    hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show (p + q).coeff α = p.coeff α + q.coeff α from rfl, map_add]
  ext β; simp [coeff_monomial]

@[simp, grind =]
theorem mvPolyReflect_neg {n : ℕ} (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (-p) = -mvPolyReflect d p :=
  eq_neg_of_add_eq_zero_left <| by rw [← mvPolyReflect_add, neg_add_cancel, mvPolyReflect_zero]

@[simp, grind =]
theorem mvPolyReflect_sub {n : ℕ} (d : Fin n → ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (p - q) = mvPolyReflect d p - mvPolyReflect d q := by
  rw [sub_eq_add_neg, mvPolyReflect_add, mvPolyReflect_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem mvPolyReflect_smul {n : ℕ} (d : Fin n → ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (c • p) = starRingEnd ℂ c • mvPolyReflect d p := by
  classical
  have hsub : (c • p).support ⊆ p.support := fun α hα ↦ by
    rw [mem_support_iff, coeff_smul, smul_eq_mul] at hα
    exact mem_support_iff.mpr (right_ne_zero_of_mul hα)
  rw [mvPolyReflect_def, Finset.sum_subset hsub (fun α _ hα ↦ by
    rw [notMem_support_iff.mp hα, map_zero, monomial_zero]), mvPolyReflect_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [coeff_smul, smul_eq_mul, map_mul, smul_monomial, smul_eq_mul]

@[simp, grind =]
theorem mvPolyReflect_C_mul {n : ℕ} (d : Fin n → ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (C c * p) = C (starRingEnd ℂ c) * mvPolyReflect d p := by
  simpa only [smul_eq_C_mul] using mvPolyReflect_smul d c p

theorem mvPolyReflect_sum {n : ℕ} {ι : Type*} (d : Fin n → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℂ) :
    mvPolyReflect d (∑ i ∈ s, f i) = ∑ i ∈ s, mvPolyReflect d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvPolyReflect_add, ih]

/-- Every partial degree of `Complex.mvPolyReflect d p` is at most `d j`. -/
theorem degreeOf_mvPolyReflect_le {n : ℕ} (d : Fin n → ℕ) (p : MvPolynomial (Fin n) ℂ)
    (j : Fin n) : (mvPolyReflect d p).degreeOf j ≤ d j := by
  rw [degreeOf_le_iff]
  intro β hβ
  rw [mvPolyReflect_def] at hβ
  obtain ⟨α, _, hα⟩ := Finset.mem_biUnion.mp (support_sum hβ)
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hα)
  exact Nat.sub_le (d j) (α j)

/-- Whenever `∀ j, p.degreeOf j ≤ d j`, `mvPolyReflect d` is an involution on `p`. -/
theorem mvPolyReflect_involutive {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) : mvPolyReflect d (mvPolyReflect d p) = p := by
  conv_lhs => rhs; rw [mvPolyReflect_def]
  rw [mvPolyReflect_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [mvPolyReflect_monomial, mvPolyReflectExp_involutive fun j ↦
    (monomial_le_degreeOf j hα).trans (hd j), starRingEnd_self_apply]

/-- Zero-characterization of `Complex.mvPolyReflect` under `∀ j, p.degreeOf j ≤ d j`. -/
theorem mvPolyReflect_eq_zero_iff {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) : mvPolyReflect d p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by rw [← mvPolyReflect_involutive hd, h, mvPolyReflect_zero], fun h ↦ by simp [h]⟩

/-- Multiplicativity of `Complex.mvPolyReflect` under adding degree bounds. -/
theorem mvPolyReflect_add_mul {n : ℕ} {d₁ d₂ : Fin n → ℕ} {p q : MvPolynomial (Fin n) ℂ}
    (hp : ∀ j, p.degreeOf j ≤ d₁ j) (hq : ∀ j, q.degreeOf j ≤ d₂ j) :
    mvPolyReflect (d₁ + d₂) (p * q) = mvPolyReflect d₁ p * mvPolyReflect d₂ q := by
  have hmul : p * q =
      ∑ α ∈ p.support, ∑ β ∈ q.support, monomial α (p.coeff α) * monomial β (q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  rw [hmul, mvPolyReflect_sum, mvPolyReflect_def, mvPolyReflect_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [mvPolyReflect_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [monomial_mul_monomial, mvPolyReflect_monomial, monomial_mul_monomial,
    mvPolyReflectExp_add (fun j ↦ (monomial_le_degreeOf j hα).trans (hp j))
      (fun j ↦ (monomial_le_degreeOf j hβ).trans (hq j)), map_mul]

/-- Raising the multi-degree bound from `d` to `d + m` multiplies `mvPolyReflect d p` by
$\prod_j X_j^{m_j}$. -/
theorem mvPolyReflect_add_right {n : ℕ} {d : Fin n → ℕ} (m : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℂ} (hp : ∀ j, p.degreeOf j ≤ d j) :
    mvPolyReflect (d + m) p = (∏ j : Fin n, X j ^ m j) * mvPolyReflect d p := by
  have heq := mvPolyReflect_add_mul
    (fun j ↦ by simp : ∀ j, (1 : MvPolynomial (Fin n) ℂ).degreeOf j ≤ m j) hp
  rwa [add_comm m d, one_mul, mvPolyReflect_one] at heq

/-- Coefficient of `mvPolyReflect d p` at `mvPolyReflectExp d α` when `∀ j, p.degreeOf j ≤ d j`. -/
theorem coeff_mvPolyReflect_exp {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {α : Fin n →₀ ℕ} (hα : ∀ j, α j ≤ d j) :
    (mvPolyReflect d p).coeff (mvPolyReflectExp d α) = starRingEnd ℂ (p.coeff α) := by
  rw [mvPolyReflect_def, coeff_sum]
  simp only [coeff_monomial]
  by_cases hmem : α ∈ p.support
  · rw [Finset.sum_eq_single α (fun β hβ hne ↦ ite_eq_right fun heq ↦ hne <| by
        have := congrArg (mvPolyReflectExp d) heq
        rwa [mvPolyReflectExp_involutive fun j ↦ (monomial_le_degreeOf j hβ).trans (hd j),
          mvPolyReflectExp_involutive hα] at this) (fun h ↦ absurd hmem h), ite_eq_left rfl]
  · rw [notMem_support_iff.mp hmem, map_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ ite_eq_right fun heq ↦ hmem ?_
    have := congrArg (mvPolyReflectExp d) heq
    rw [mvPolyReflectExp_involutive fun j ↦ (monomial_le_degreeOf j hβ).trans (hd j),
      mvPolyReflectExp_involutive hα] at this
    rwa [← this]

/-- If `p.coeff 0 ≠ 0` and `∀ j, p.degreeOf j ≤ d j`, then
`(mvPolyReflect d p).degreeOf j = d j`. -/
theorem degreeOf_mvPolyReflect_eq {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp0 : p.coeff 0 ≠ 0) (j : Fin n) :
    (mvPolyReflect d p).degreeOf j = d j := by
  refine le_antisymm (degreeOf_mvPolyReflect_le d p j) ?_
  have hmem : mvPolyReflectExp d 0 ∈ (mvPolyReflect d p).support := by
    rw [mem_support_iff, coeff_mvPolyReflect_exp hd (fun _ ↦ Nat.zero_le _)]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hp0
  exact (monomial_le_degreeOf j hmem).trans_eq (by simp)

/-- If `p ≠ 0` has `p.degreeOf j = d j` and `∀ i, p.degreeOf i ≤ d i`, then `X j` does not
divide `mvPolyReflect d p`. -/
theorem not_X_dvd_mvPolyReflect_of_degreeOf_eq {n : ℕ} {d : Fin n → ℕ} {j : Fin n}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ i, p.degreeOf i ≤ d i) (hj : p.degreeOf j = d j)
    (hp0 : p ≠ 0) : ¬ X j ∣ mvPolyReflect d p := by
  classical
  rintro ⟨q, hq⟩
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp0)
  obtain ⟨α, hα, hmax⟩ := p.support.exists_mem_eq_sup hne (fun α ↦ α j)
  have hαj : α j = d j := by rw [← hj, degreeOf_eq_sup, ← hmax]
  have hcoeff : (mvPolyReflect d p).coeff (mvPolyReflectExp d α) ≠ 0 := by
    rw [coeff_mvPolyReflect_exp hd fun i ↦ (monomial_le_degreeOf i hα).trans (hd i)]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (mem_support_iff.mp hα)
  rw [hq] at hcoeff
  have h0 : (X j * q).coeff (mvPolyReflectExp d α) = 0 := by
    rw [show (X j : MvPolynomial (Fin n) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
      q.as_sum, Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right]
    intro heq
    have := congrArg (fun γ : Fin n →₀ ℕ ↦ γ j) heq
    simp [hαj] at this
  exact hcoeff h0

/-- Holomorphic reflection identity off the coordinate hyperplanes (`∀ j, z j ≠ 0`). -/
theorem eval_mvPolyReflect_eq {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {z : Fin n → ℂ} (hz : ∀ j, z j ≠ 0) :
    eval z (mvPolyReflect d p) =
      (∏ j : Fin n, z j ^ d j) *
        starRingEnd ℂ (eval (fun j ↦ (starRingEnd ℂ (z j))⁻¹) p) := by
  conv_rhs => rw [p.as_sum]
  rw [mvPolyReflect_def, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαd : ∀ j, α j ≤ d j := fun j ↦ (monomial_le_degreeOf j hα).trans (hd j)
  rw [eval_monomial, eval_monomial, map_mul]
  have hL : (mvPolyReflectExp d α).prod (fun j e ↦ z j ^ e) = ∏ j : Fin n, z j ^ (d j - α j) :=
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  have hR : (α.prod fun j e ↦ ((starRingEnd ℂ (z j))⁻¹) ^ e) =
      ∏ j : Fin n, ((starRingEnd ℂ (z j))⁻¹) ^ α j :=
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  rw [hL, hR, map_prod]
  have hprod : ∏ j : Fin n, z j ^ (d j - α j) =
      (∏ j : Fin n, z j ^ d j) *
        ∏ j : Fin n, starRingEnd ℂ (((starRingEnd ℂ (z j))⁻¹) ^ α j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_inv₀, starRingEnd_self_apply, inv_pow, ← div_eq_mul_inv,
      pow_sub₀ _ (hz j) (hαd j), div_eq_mul_inv]
  rw [hprod]; ring

/-- Unit-torus reflection identity: for `∀ j, ‖ζ j‖ = 1` and `∀ j, p.degreeOf j ≤ d j`,
`eval ζ (mvPolyReflect d p) = (∏ j, ζ j ^ d j) * conj (eval ζ p)`. -/
theorem eval_mvPolyReflect_unit {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {ζ : Fin n → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    eval ζ (mvPolyReflect d p) = (∏ j : Fin n, ζ j ^ d j) * starRingEnd ℂ (eval ζ p) := by
  have hz : ∀ j, ζ j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (by rw [hζ j]; exact one_ne_zero)
  have hinv : (fun j ↦ (starRingEnd ℂ (ζ j))⁻¹) = ζ := funext fun j ↦
    inv_eq_of_mul_eq_one_left (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ j]; norm_num)
  rw [eval_mvPolyReflect_eq hd hz, hinv]

/-- Boundary modulus identity on the polytorus: `‖eval ζ (mvPolyReflect d p)‖ = ‖eval ζ p‖`. -/
theorem norm_eval_mvPolyReflect_eq {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {ζ : Fin n → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    ‖eval ζ (mvPolyReflect d p)‖ = ‖eval ζ p‖ := by
  rw [eval_mvPolyReflect_unit hd hζ, norm_mul, norm_prod,
    Finset.prod_eq_one (fun j _ ↦ by rw [norm_pow, hζ j, one_pow]), one_mul, Complex.norm_conj]

/-- Boundary zero-locus equivalence on the polytorus. -/
theorem eval_mvPolyReflect_eq_zero_iff_unit {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {ζ : Fin n → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    eval ζ (mvPolyReflect d p) = 0 ↔ eval ζ p = 0 := by
  rw [← norm_eq_zero, norm_eval_mvPolyReflect_eq hd hζ, norm_eq_zero]

end MvPolyReflect

/-! ### Section 2: Maximum Modulus Inequality and Rational Inner Functions -/

section PolydiscMaxModAndRationalInner

private lemma unitPolydisc_eq_ball' (n : ℕ) :
    unitPolydisc n = Metric.ball (0 : Fin n → ℂ) 1 := by
  ext z
  rw [mem_unitPolydisc_iff, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]

private lemma norm_fourier_one_eq_one (θ : AddCircle (1 : ℝ)) :
    ‖fourier (T := 1) (1 : ℤ) θ‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem norm_polydiscRadialPoint_one (n : ℕ) (θ : Fin n → AddCircle (1 : ℝ)) (j : Fin n) :
    ‖polydiscRadialPoint (fun _ ↦ 1) θ j‖ = 1 := by
  rw [norm_polydiscRadialPoint_apply, abs_one]

theorem polydiscTorusMeasure_setOf_eval_eq_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P ≠ 0) :
    polydiscTorusMeasure n
      {θ : Fin n → AddCircle (1 : ℝ) | eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0} = 0 := by
  let μ : Measure ℂ := Measure.map (fourier (T := 1) (1 : ℤ))
    (AddCircle.haarAddCircle (T := 1))
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hprob_μ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (fourier (T := 1) (1 : ℤ)).continuous.measurable
      MeasurableSet.univ]; simp⟩
  have hnull_sing : NullSingletonClass μ := ⟨fun w ↦ by
    rw [Measure.map_apply (fourier (T := 1) (1 : ℤ)).continuous.measurable
      (measurableSet_singleton w)]
    rcases Set.eq_empty_or_nonempty
        ((fourier (T := 1) (1 : ℤ) : AddCircle (1 : ℝ) → ℂ) ⁻¹' {w}) with he | ⟨θ₀, hθ₀⟩
    · simp [he]
    · have hhaar : (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) = volume := by
        have hv := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
        simpa using hv.symm
      refine nonpos_iff_eq_zero.mp ((measure_mono (t := Metric.closedBall θ₀ 0) fun θ hθ ↦ ?_
          ).trans_eq (by rw [hhaar]; simp))
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθ hθ₀
      have hinj : (AddCircle.toCircle θ : Circle) = AddCircle.toCircle θ₀ := by
        ext; simpa [fourier_apply] using hθ.trans hθ₀.symm
      simp [AddCircle.injective_toCircle one_ne_zero hinj]⟩
  have hpi := MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ : Fin n ↦ μ) P hP
  have hmp : MeasurePreserving (fun (θ : Fin n → AddCircle (1 : ℝ)) (j : Fin n) ↦
      fourier (T := 1) (1 : ℤ) (θ j)) (polydiscTorusMeasure n) (Measure.pi fun _ ↦ μ) := by
    rw [polydiscTorusMeasure_def]
    exact measurePreserving_pi _ _ fun _ ↦
      ⟨(fourier (T := 1) (1 : ℤ)).continuous.measurable, rfl⟩
  rw [← hmp.measure_preimage
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet] at hpi
  convert hpi using 2; ext θ
  have hpt : polydiscRadialPoint (fun _ : Fin n ↦ (1 : ℝ)) θ =
      fun j ↦ fourier (T := 1) (1 : ℤ) (θ j) := funext fun j ↦ by
    rw [polydiscRadialPoint_apply, Complex.ofReal_one, one_mul]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hpt]

private lemma norm_eval_le_of_sphere_le {A B : Polynomial ℂ} (hB_ne : B ≠ 0)
    (hB_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w B ≠ 0)
    (hbdry : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Polynomial.eval ζ B ≠ 0 →
      ‖Polynomial.eval ζ A‖ ≤ ‖Polynomial.eval ζ B‖) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖Polynomial.eval w A‖ ≤ ‖Polynomial.eval w B‖ := by
  classical
  let G : Polynomial ℂ := gcd A B
  have hG_ne : G ≠ 0 := fun h ↦ hB_ne (by simpa [G, h] using gcd_dvd_right A B)
  obtain ⟨A₁, hA₁⟩ := gcd_dvd_left A B
  obtain ⟨B₁, hB₁⟩ := gcd_dvd_right A B
  have hcop : IsCoprime A₁ B₁ := by
    have hc := isCoprime_div_gcd_div_gcd (p := A) (q := B) hB_ne
    have hdvd1 : A / gcd A B = A₁ := by
      nth_rw 1 [hA₁]; rw [mul_comm (gcd A B) A₁, mul_div_cancel_right₀ _ hG_ne]
    have hdvd2 : B / gcd A B = B₁ := by
      nth_rw 1 [hB₁]; rw [mul_comm (gcd A B) B₁, mul_div_cancel_right₀ _ hG_ne]
    rwa [hdvd1, hdvd2] at hc
  have hB₁_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w B₁ ≠ 0 := fun w hw h0 ↦
    hB_ball w hw (by rw [hB₁, Polynomial.eval_mul, h0, mul_zero])
  have hAB₁_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      ‖Polynomial.eval ζ A₁‖ ≤ ‖Polynomial.eval ζ B₁‖ := fun ζ hζ ↦ by
    have hζne : ζ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; norm_num)
    have hexists : ∀ N : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((N : ℝ) + 1)),
        Polynomial.eval (ζ * Complex.exp ((t : ℂ) * Complex.I)) B ≠ 0 := fun N ↦ by
      by_contra! hall
      have hinj : Set.InjOn (fun t : ℝ ↦ ζ * Complex.exp ((t : ℂ) * Complex.I))
          (Set.Ioo (0 : ℝ) (1 / ((N : ℝ) + 1))) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have hsin : Real.sin t₁ = Real.sin t₂ := by
          simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im (mul_left_cancel₀ hζne heq)
        have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ Real.pi / 2 := by
          have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [Real.two_le_pi]
        exact Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos, ht₁.1], ht₁.2.le.trans hle⟩
          ⟨by linarith [Real.pi_pos, ht₂.1], ht₂.2.le.trans hle⟩ hsin
      have hinf := (Set.Ioo_infinite (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))).image hinj
      refine hinf ((Finset.finite_toSet B.roots.toFinset).subset ?_)
      rintro _ ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB_ne]
      exact hall t ht
    choose t ht_mem ht_ne using hexists
    let u : ℕ → ℂ := fun N ↦ ζ * Complex.exp (((t N : ℝ) : ℂ) * Complex.I)
    have hlim : Tendsto u atTop (𝓝 ζ) := by
      have ht0 : Tendsto t atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 1)) _ _)
          (fun N ↦ (ht_mem N).1.le) (fun N ↦ (ht_mem N).2.le)
      simpa [u, Complex.exp_zero] using tendsto_const_nhds.mul
        (Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht0).mul tendsto_const_nhds))
    have hpt : ∀ k, ‖Polynomial.eval (u k) A₁‖ ≤ ‖Polynomial.eval (u k) B₁‖ := fun k ↦ by
      have hu1 : u k ∈ Metric.sphere (0 : ℂ) 1 := by
        simp [u, mem_sphere_zero_iff_norm.mp hζ]
      have hGu : Polynomial.eval (u k) G ≠ 0 := fun h0 ↦
        ht_ne k (by rw [hB₁, Polynomial.eval_mul, h0, zero_mul])
      have hle : ‖Polynomial.eval (u k) (G * A₁)‖ ≤ ‖Polynomial.eval (u k) (G * B₁)‖ := by
        rw [← hA₁, ← hB₁]; exact hbdry (u k) hu1 (ht_ne k)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul] at hle
      exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr hGu)
    exact le_of_tendsto_of_tendsto (A₁.continuous.continuousAt.norm.tendsto.comp hlim)
      (B₁.continuous.continuousAt.norm.tendsto.comp hlim) (Eventually.of_forall hpt)
  have hB₁_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Polynomial.eval ζ B₁ ≠ 0 := fun ζ hζ h0 ↦ by
    have hA0 : Polynomial.eval ζ A₁ = 0 := norm_le_zero_iff.mp <| by
      have hle := hAB₁_sphere ζ hζ; rwa [h0, norm_zero] at hle
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval ζ) huv
    simp [hA0, h0] at hev
  have hB₁_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Polynomial.eval w B₁ ≠ 0 := fun w hw ↦
    (mem_closedBall_zero_iff.mp hw).lt_or_eq.elim
      (fun h ↦ hB₁_ball w (mem_ball_zero_iff.mpr h))
      (fun h ↦ hB₁_sphere w (mem_sphere_zero_iff_norm.mpr h))
  let f : ℂ → ℂ := fun w ↦ Polynomial.eval w A₁ / Polynomial.eval w B₁
  have hf_diff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun w hw ↦ ((A₁.differentiable w).div
      (B₁.differentiable w) (hB₁_closed w hw)).differentiableWithinAt
  have hf_bdry : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f ζ‖ ≤ 1 := fun ζ hζ ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
    dsimp [f]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hB₁_sphere ζ hζ))]
    exact hAB₁_sphere ζ hζ
  intro w hw
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf_diff hf_bdry
    (subset_closure hw)
  dsimp [f] at hle
  rw [norm_div, div_le_one (norm_pos_iff.mpr (hB₁_ball w hw))] at hle
  calc ‖Polynomial.eval w A‖ = ‖Polynomial.eval w G‖ * ‖Polynomial.eval w A₁‖ := by
        rw [hA₁, Polynomial.eval_mul, norm_mul]
    _ ≤ ‖Polynomial.eval w G‖ * ‖Polynomial.eval w B₁‖ :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖Polynomial.eval w B‖ := by rw [← norm_mul, ← Polynomial.eval_mul, ← hB₁]

private lemma degreeOf_eval_C_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : ℂ) (j : Fin n) :
    (Polynomial.eval (C ζ) (finSuccEquiv ℂ n p)).degreeOf j ≤ p.degreeOf j.succ := by
  nth_rw 1 [(finSuccEquiv ℂ n p).as_sum_range]
  rw [show ∀ (s : Finset ℕ) (f : ℕ → Polynomial (MvPolynomial (Fin n) ℂ)),
      Polynomial.eval (C ζ) (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval (C ζ) (f i) from
      fun s f ↦ map_sum (Polynomial.evalRingHom (C ζ)) f s]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [Polynomial.eval_monomial, ← map_pow, mul_comm _ (C _)]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add]
  exact degreeOf_coeff_finSuccEquiv p j i

private lemma totalDegree_eval_C_finSuccEquiv_le {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : ℂ) : (Polynomial.eval (C ζ) (finSuccEquiv ℂ n p)).totalDegree ≤ p.totalDegree := by
  nth_rw 1 [(finSuccEquiv ℂ n p).as_sum_range]
  rw [show ∀ (s : Finset ℕ) (f : ℕ → Polynomial (MvPolynomial (Fin n) ℂ)),
      Polynomial.eval (C ζ) (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval (C ζ) (f i) from
      fun s f ↦ map_sum (Polynomial.evalRingHom (C ζ)) f s]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  rw [Polynomial.eval_monomial, ← map_pow]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  by_cases hci : (finSuccEquiv ℂ n p).coeff i = 0
  · simp [hci]
  · exact (totalDegree_coeff_finSuccEquiv_add_le p i hci).trans' (Nat.le_add_right _ _)

private lemma eval_eval_C_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : ℂ) (u' : Fin n → ℂ) :
    eval u' (Polynomial.eval (C ζ) (finSuccEquiv ℂ n p)) = eval (Fin.cons ζ u') p := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]
  simp only [RingHom.comp_id, eval_C]

private lemma eval_mvPolyReflect_eval_C_finSuccEquiv {n : ℕ} {d : Fin (n + 1) → ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℂ) (hd : ∀ j, p.degreeOf j ≤ d j)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (u' : Fin n → ℂ) :
    eval u' (mvPolyReflect (Fin.tail d) (Polynomial.eval (C ζ) (finSuccEquiv ℂ n p))) =
      starRingEnd ℂ (ζ ^ d 0) * eval (Fin.cons ζ u') (mvPolyReflect d p) := by
  have hζne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
  have hζinv : starRingEnd ℂ ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  conv_lhs =>
    rw [p.as_sum, map_sum,
      show ∀ (s : Finset (Fin (n + 1) →₀ ℕ))
        (f : (Fin (n + 1) →₀ ℕ) → Polynomial (MvPolynomial (Fin n) ℂ)),
        Polynomial.eval (C ζ) (∑ x ∈ s, f x) = ∑ x ∈ s, Polynomial.eval (C ζ) (f x) from
        fun s f ↦ map_sum (Polynomial.evalRingHom (C ζ)) f s,
      mvPolyReflect_sum, map_sum]
  conv_rhs =>
    rw [p.as_sum, mvPolyReflect_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαd : ∀ j, α j ≤ d j := fun j ↦ (monomial_le_degreeOf j hα).trans (hd j)
  have hmon : Polynomial.eval (C ζ) (finSuccEquiv ℂ n (monomial α (p.coeff α))) =
      monomial (Finsupp.tail α) (p.coeff α * ζ ^ α 0) := MvPolynomial.funext fun v ↦ by
    rw [eval_eval_C_finSuccEquiv, eval_monomial, eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.tail_apply]; ring
  rw [hmon, mvPolyReflect_monomial, eval_monomial, mvPolyReflect_monomial, eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_succ]
  simp only [mvPolyReflectExp_apply, Fin.cons_zero, Fin.cons_succ, map_mul, map_pow, hζinv]
  have hpow : (ζ⁻¹) ^ (α 0) = (ζ⁻¹) ^ (d 0) * ζ ^ (d 0 - α 0) := by
    rw [inv_pow, inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hζne),
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hζne), ← pow_add, Nat.add_sub_of_le (hαd 0)]
  rw [hpow]
  dsimp only [Fin.tail]
  simp only [Finsupp.tail_apply]
  ring

/-- Every reflection $\tilde{p}$ relative to `d ≥ deg p` of a polynomial `p` nonvanishing on
$\mathbb{D}^n$ satisfies $\|\mathrm{eval}\, z\, \tilde{p}\| \le \|\mathrm{eval}\, z\, p\|$ on
the closed unit polydisc $\overline{\mathbb{D}^n}$. -/
theorem norm_eval_mvPolyReflect_le_of_nonvanishing :
    ∀ {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ},
      (∀ j, p.degreeOf j ≤ d j) →
      (∀ z ∈ unitPolydisc n, eval z p ≠ 0) →
      ∀ z ∈ Metric.closedBall (0 : Fin n → ℂ) 1,
        ‖eval z (mvPolyReflect d p)‖ ≤ ‖eval z p‖ := by
  intro n
  induction n with
  | zero =>
    intro d p _ _ z _
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    have hdz : Finsupp.equivFunOnFinite.symm d = 0 := Subsingleton.elim _ _
    simp [mvPolyReflect_C, hdz]
  | succ n ih =>
    intro d p hd hp_nz z hz_cl
    suffices hball : ∀ w ∈ unitPolydisc (n + 1),
        ‖eval w (mvPolyReflect d p)‖ ≤ ‖eval w p‖ by
      have hz_mem : z ∈ closure (unitPolydisc (n + 1)) := by
        rw [unitPolydisc_eq_ball', closure_ball (0 : Fin (n + 1) → ℂ) one_ne_zero]; exact hz_cl
      exact (isClosed_le ((mvPolyReflect d p).continuous_eval.norm)
        (p.continuous_eval.norm)).closure_subset_iff.mpr hball hz_mem
    intro w hw
    let w' : Fin n → ℂ := Fin.tail w
    have hw' : w' ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun j ↦
      mem_unitPolydisc_iff.mp hw j.succ
    let B : Polynomial ℂ := Polynomial.map (eval w') (finSuccEquiv ℂ n p)
    let A : Polynomial ℂ := Polynomial.map (eval w') (finSuccEquiv ℂ n (mvPolyReflect d p))
    have hB_eval (u : ℂ) : Polynomial.eval u B = eval (Fin.cons u w') p := by
      dsimp [B]; rw [← eval_eq_eval_mv_eval']
    have hA_eval (u : ℂ) : Polynomial.eval u A = eval (Fin.cons u w') (mvPolyReflect d p) := by
      dsimp [A]; rw [← eval_eq_eval_mv_eval']
    have hB_ball : ∀ u ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval u B ≠ 0 := fun u hu ↦ by
      rw [hB_eval]
      exact hp_nz _ (mem_unitPolydisc_iff.mpr (Fin.cases (mem_ball_zero_iff.mp hu)
        (fun j ↦ mem_unitPolydisc_iff.mp hw' j)))
    have hB_ne : B ≠ 0 := fun h ↦ hB_ball 0 (mem_ball_self zero_lt_one) (by simp [h])
    have hbdry : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, Polynomial.eval ζ B ≠ 0 →
        ‖Polynomial.eval ζ A‖ ≤ ‖Polynomial.eval ζ B‖ := fun ζ hζ hBζ ↦ by
      have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      let pζ := Polynomial.eval (C ζ) (finSuccEquiv ℂ n p)
      let p_seq : ℕ → MvPolynomial (Fin n) ℂ := fun k ↦
        Polynomial.eval (C (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ)) (finSuccEquiv ℂ n p)
      have hp_seq_nz : ∀ k, ∀ u' ∈ unitPolydisc n, eval u' (p_seq k) ≠ 0 := fun k u' hu' ↦ by
        dsimp [p_seq]; rw [eval_eval_C_finSuccEquiv]
        refine hp_nz _ (mem_unitPolydisc_iff.mpr (Fin.cases ?_ fun j ↦
          mem_unitPolydisc_iff.mp hu' j))
        simp only [Fin.cons_zero]
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hnn : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
          have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk2.le
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, hζ1, mul_one]
        linarith [one_div_pos.mpr hk2]
      have hcoeff : ∀ α : Fin n →₀ ℕ,
          Tendsto (fun k : ℕ ↦ (p_seq k).coeff α) atTop (𝓝 (pζ.coeff α)) := fun α ↦ by
        let Q := finSuccEquiv ℂ n p
        let gα : Polynomial ℂ := ∑ i ∈ Finset.range (Q.natDegree + 1),
          Polynomial.C ((Q.coeff i).coeff α) * Polynomial.X ^ i
        have hseq_eq (k : ℕ) : (p_seq k).coeff α =
            Polynomial.eval (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ) gα := by
          dsimp [p_seq, gα, Q]
          nth_rw 1 [(finSuccEquiv ℂ n p).as_sum_range]
          rw [show ∀ (s : Finset ℕ) (f : ℕ → Polynomial (MvPolynomial (Fin n) ℂ)),
              Polynomial.eval (C (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ)) (∑ i ∈ s, f i) =
                ∑ i ∈ s,
                  Polynomial.eval (C (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ)) (f i) from
              fun s f ↦ map_sum (Polynomial.evalRingHom _) f s,
            show ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ),
              Polynomial.eval (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ) (∑ i ∈ s, f i) =
                ∑ i ∈ s, Polynomial.eval (((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ) (f i) from
              fun s f ↦ map_sum (Polynomial.evalRingHom _) f s,
            coeff_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, ← map_pow, mul_comm _ (C _), coeff_C_mul, mul_comm]
        have hlim_eq : pζ.coeff α = Polynomial.eval ζ gα := by
          dsimp [pζ, gα, Q]
          nth_rw 1 [(finSuccEquiv ℂ n p).as_sum_range]
          rw [show ∀ (s : Finset ℕ) (f : ℕ → Polynomial (MvPolynomial (Fin n) ℂ)),
              Polynomial.eval (C ζ) (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval (C ζ) (f i) from
              fun s f ↦ map_sum (Polynomial.evalRingHom _) f s,
            show ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ),
              Polynomial.eval ζ (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval ζ (f i) from
              fun s f ↦ map_sum (Polynomial.evalRingHom _) f s,
            coeff_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, ← map_pow, mul_comm _ (C _), coeff_C_mul, mul_comm]
        simp_rw [hseq_eq, hlim_eq]
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun k ↦ by dsimp; push_cast; rw [one_div]; ring
        have h1 : Tendsto (fun k : ℕ ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0)
        have hrad : Tendsto (fun k : ℕ ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * ζ) atTop (𝓝 ζ) := by
          simpa using h1.mul tendsto_const_nhds
        exact gα.continuous.continuousAt.tendsto.comp hrad
      have hpζ_alt := MvPolynomial.eq_zero_or_forall_eval_ne_zero_of_totalDegree_le
        (isOpen_unitPolydisc n)
        (by rw [unitPolydisc_eq_ball']; exact (convex_ball _ _).isPreconnected)
        (Eventually.of_forall fun k ↦ totalDegree_eval_C_finSuccEquiv_le p _)
        hcoeff (Frequently.of_forall hp_seq_nz)
      have hpζ_nz : ∀ u' ∈ unitPolydisc n, eval u' pζ ≠ 0 := by
        rcases hpζ_alt with hpζ0 | hok
        · exfalso; apply hBζ; rw [hB_eval, ← eval_eval_C_finSuccEquiv]
          change eval w' pζ = 0; rw [hpζ0, map_zero]
        · exact hok
      have hw'_cl : w' ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
        rw [← closure_ball (0 : Fin n → ℂ) one_ne_zero, ← unitPolydisc_eq_ball']
        exact subset_closure hw'
      have hih := ih
        (fun j ↦ (degreeOf_eval_C_finSuccEquiv p ζ j).trans (hd j.succ)) hpζ_nz w' hw'_cl
      change ‖eval w' (mvPolyReflect (Fin.tail d) (Polynomial.eval (C ζ) (finSuccEquiv ℂ n p)))‖ ≤
        ‖eval w' pζ‖ at hih
      rw [eval_mvPolyReflect_eval_C_finSuccEquiv p hd hζ1 w', norm_mul, Complex.norm_conj,
        norm_pow, hζ1, one_pow, one_mul, eval_eval_C_finSuccEquiv] at hih
      simpa only [hA_eval, hB_eval] using hih
    have hmain := norm_eval_le_of_sphere_le hB_ne hB_ball hbdry (w 0)
      (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw 0))
    simpa only [hA_eval, hB_eval, show Fin.cons (w 0) w' = w from Fin.cons_self_tail w] using hmain

private lemma differentiableOn_mvPoly_div {n : ℕ} (q p : MvPolynomial (Fin n) ℂ)
    (s : Set (Fin n → ℂ)) (hp_nz : ∀ z ∈ s, eval z p ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ eval z q / eval z p) s := by
  have heq : (fun z ↦ eval z q / eval z p) = (fun z ↦ eval z q) * (fun z ↦ (eval z p)⁻¹) :=
    funext fun z ↦ div_eq_mul_inv _ _
  rw [heq]
  exact fun z hz ↦ ((MvPolynomial.differentiable_eval q z).mul
    ((differentiableAt_inv (hp_nz z hz)).comp z
      (MvPolynomial.differentiable_eval p z))).differentiableWithinAt

/-- On $\mathbb{D}^n$, `‖eval z (mvPolyReflect d p) / eval z p‖ ≤ 1` when `p` is zero-free on
$\mathbb{D}^n$ and `∀ j, p.degreeOf j ≤ d j`. -/
theorem norm_eval_mvPolyReflect_div_le_one {n : ℕ} {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖eval z (mvPolyReflect d p) / eval z p‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (hp_nz z hz))]
  rw [unitPolydisc_eq_ball'] at hz
  exact norm_eval_mvPolyReflect_le_of_nonvanishing hd hp_nz z (ball_subset_closedBall hz)

/-- Strict interior contraction: if $p$ is nonvanishing on $\mathbb{D}^n$,
`IsRelPrime p (mvPolyReflect d p)`, and $0 < d_k$, then `‖eval z (mvPolyReflect d p)‖ < ‖eval z p‖`
for all $z \in \mathbb{D}^n$. -/
theorem norm_eval_mvPolyReflect_lt_of_isRelPrime {n : ℕ} {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) {k : Fin n} (hk : 0 < d k)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖eval z (mvPolyReflect d p)‖ < ‖eval z p‖ := by
  let f : (Fin n → ℂ) → ℂ := fun w ↦ eval w (mvPolyReflect d p) / eval w p
  have hf_diff : DifferentiableOn ℂ f (unitPolydisc n) :=
    differentiableOn_mvPoly_div _ _ _ hp_nz
  have hle : ∀ w ∈ unitPolydisc n, ‖f w‖ ≤ 1 := fun w hw ↦
    norm_eval_mvPolyReflect_div_le_one hd hp_nz hw
  have hne : ∀ w ∈ unitPolydisc n, ‖f w‖ < 1 := fun w hw ↦ (hle w hw).lt_of_ne fun heq ↦ by
    have hmax : IsMaxOn (norm ∘ f) (unitPolydisc n) w := fun y hy ↦ by
      change ‖f y‖ ≤ ‖f w‖; rw [heq]; exact hle y hy
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (by rw [unitPolydisc_eq_ball']; exact (convex_ball _ _).isPreconnected)
      (isOpen_unitPolydisc n) hf_diff hw hmax
    have hpoly : mvPolyReflect d p = C (f w) * p :=
      MvPolynomial.eq_of_eval_eq_on_nonempty_open (isOpen_unitPolydisc n)
        ⟨0, zero_mem_unitPolydisc n⟩ fun y hy ↦ by
          have hfw : f y = f w := hconst hy
          rw [map_mul, eval_C, ← hfw]; exact (div_mul_cancel₀ _ (hp_nz y hy)).symm
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
      (hrel dvd_rfl ⟨C (f w), by rw [hpoly, mul_comm]⟩)
    have h1 := degreeOf_mvPolyReflect_eq hd
      (fun h ↦ hp_nz 0 (zero_mem_unitPolydisc n) (by rw [eval_zero, constantCoeff_eq]; exact h))
      k
    rw [hpoly, hc, ← map_mul, degreeOf_C] at h1; omega
  have hlt := hne z hz
  dsimp [f] at hlt
  rwa [norm_div, div_lt_one (norm_pos_iff.mpr (hp_nz z hz))] at hlt

/-- A function $f : \mathbb{C}^n \to \mathbb{C}$ is a *rational inner function* on the open unit
polydisc $\mathbb{D}^n$ if it agrees on $\mathbb{D}^n$ with a ratio $q / p$ of polynomials
$p, q \in \mathbb{C}[z_1, \dots, z_n]$ such that $p$ never vanishes on $\mathbb{D}^n$ and
$|q(\zeta)| = |p(\zeta)|$ almost everywhere on the polytorus $\mathbb{T}^n$. -/
def IsRationalInner (n : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin n) ℂ,
    (∀ z ∈ unitPolydisc n, eval z p ≠ 0) ∧
    (∀ z ∈ unitPolydisc n, f z = eval z q / eval z p) ∧
    (∀ᵐ θ ∂polydiscTorusMeasure n,
      ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q‖ =
        ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p‖)

/-- Definitional unfolding of `Complex.IsRationalInner`. -/
theorem isRationalInner_def (n : ℕ) (f : (Fin n → ℂ) → ℂ) :
    IsRationalInner n f =
      (∃ p q : MvPolynomial (Fin n) ℂ,
        (∀ z ∈ unitPolydisc n, eval z p ≠ 0) ∧
        (∀ z ∈ unitPolydisc n, f z = eval z q / eval z p) ∧
        (∀ᵐ θ ∂polydiscTorusMeasure n,
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q‖ =
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p‖)) := by
  rfl

/-- Definitional equivalence for `Complex.IsRationalInner`. -/
@[simp, grind =]
theorem isRationalInner_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsRationalInner n f ↔
      ∃ p q : MvPolynomial (Fin n) ℂ,
        (∀ z ∈ unitPolydisc n, eval z p ≠ 0) ∧
        (∀ z ∈ unitPolydisc n, f z = eval z q / eval z p) ∧
        (∀ᵐ θ ∂polydiscTorusMeasure n,
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q‖ =
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p‖) := by
  exact Iff.rfl

theorem IsRationalInner.congr_unitPolydisc {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    (hf : IsRationalInner n f) (hfg : Set.EqOn f g (unitPolydisc n)) :
    IsRationalInner n g := by
  rcases hf with ⟨p, q, hp_nz, hf_eq, hae⟩
  exact ⟨p, q, hp_nz, fun z hz ↦ (hfg hz).symm.trans (hf_eq z hz), hae⟩

theorem IsRationalInner.differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsRationalInner n f) : DifferentiableOn ℂ f (unitPolydisc n) := by
  rcases hf with ⟨p, q, hp_nz, hf_eq, _⟩
  refine DifferentiableOn.congr ?_ (fun z hz ↦ hf_eq z hz)
  exact differentiableOn_mvPoly_div _ _ _ hp_nz

/-- Every reflection ratio `z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p` is rational inner
whenever `p` never vanishes on `unitPolydisc n` and `∀ j, p.degreeOf j ≤ d j`. -/
theorem isRationalInner_mvPolyReflect {n : ℕ} {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0) (u : Circle) :
    IsRationalInner n (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p) := by
  refine ⟨p, C (u : ℂ) * mvPolyReflect d p, hp_nz, fun z _ ↦ by simp, ?_⟩
  filter_upwards with θ
  rw [map_mul, eval_C, norm_mul, Circle.norm_coe, one_mul]
  exact norm_eval_mvPolyReflect_eq hd (norm_polydiscRadialPoint_one n θ)

private lemma sphere_infinite_unit : (Metric.sphere (0 : ℂ) 1).Infinite := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) (Set.Ioo 0 1) :=
    fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hsin : Real.sin t₁ = Real.sin t₂ := by
        simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im heq
      have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      exact Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos, ht₁.1], ht₁.2.le.trans hpi⟩
        ⟨by linarith [Real.pi_pos, ht₂.1], ht₂.2.le.trans hpi⟩ hsin
  refine ((Set.Ioo_infinite zero_lt_one).image hinj).mono ?_
  rintro _ ⟨t, _, rfl⟩
  simp

theorem eq_zero_of_eval_polydiscRadialPoint_one_eq_zero :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ),
      (∀ θ : Fin n → AddCircle (1 : ℝ), eval (polydiscRadialPoint (fun _ ↦ 1) θ) P = 0) →
      P = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hP
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) P
    have hc := hP 0; simp only [eval_C] at hc; rw [hc, map_zero]
  | succ n ih =>
    intro P hP
    let Q := finSuccEquiv ℂ n P
    have hcoeff_zero : ∀ θ' : Fin n → AddCircle (1 : ℝ),
        Polynomial.map (eval (polydiscRadialPoint (fun _ ↦ 1) θ')) Q = 0 := fun θ' ↦ by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hsub : Set.range (fun θ₀ : AddCircle (1 : ℝ) ↦ fourier (T := 1) (1 : ℤ) θ₀) ⊆
          {w : ℂ |
            (Polynomial.map (eval (polydiscRadialPoint (fun _ ↦ 1) θ')) Q).IsRoot w} := by
        rintro _ ⟨θ₀, rfl⟩
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval']
        have hcons : Fin.cons (fourier (T := 1) (1 : ℤ) θ₀)
            (polydiscRadialPoint (fun _ ↦ 1) θ') =
            polydiscRadialPoint (fun _ ↦ 1) (Fin.cons θ₀ θ') := by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [polydiscRadialPoint_apply]
        rw [hcons]; exact hP (Fin.cons θ₀ θ')
      have hsurj : Set.range (fun θ₀ : AddCircle (1 : ℝ) ↦ fourier (T := 1) (1 : ℤ) θ₀) =
          Metric.sphere (0 : ℂ) 1 := by
        ext w; simp only [Set.mem_range]; rw [mem_sphere_zero_iff_norm]
        refine ⟨fun ⟨θ₀, h⟩ ↦ h ▸ norm_fourier_one_eq_one θ₀, fun hw ↦
          ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩⟩
        rw [fourier_coe_apply]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
            ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
            (Complex.arg w : ℂ) * Complex.I := by
          push_cast; field_simp [hpi]
        rw [harg]; simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
      exact (hsurj ▸ sphere_infinite_unit).mono hsub
    apply (finSuccEquiv ℂ n).injective
    rw [map_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    change Q.coeff i = 0
    exact ih (Q.coeff i) fun θ' ↦ by
      simpa [Polynomial.coeff_map] using
        congrArg (fun f : Polynomial ℂ ↦ f.coeff i) (hcoeff_zero θ')

private lemma exists_monomial_of_mul_eq_prod_X_pow :
    ∀ {n : ℕ} {E : Fin n → ℕ} {h g : MvPolynomial (Fin n) ℂ},
      h * g = ∏ j : Fin n, X j ^ E j →
      ∃ (c : ℂ) (m : Fin n → ℕ), c ≠ 0 ∧ (∀ j, m j ≤ E j) ∧
        h = C c * ∏ j : Fin n, X j ^ m j := by
  intro n
  induction n with
  | zero =>
    intro E h g hhg
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) h
    obtain ⟨c', rfl⟩ := MvPolynomial.C_surjective (Fin 0) g
    rw [Fin.prod_univ_zero] at hhg
    have h1 : c * c' = 1 := by
      simpa using congrArg constantCoeff hhg
    exact ⟨c, fun j ↦ Fin.elim0 j, left_ne_zero_of_mul_eq_one h1, fun j ↦ Fin.elim0 j, by
      rw [Fin.prod_univ_zero, mul_one]⟩
  | succ n ih =>
    intro E h g hhg
    let H := finSuccEquiv ℂ n h
    let G := finSuccEquiv ℂ n g
    let M : MvPolynomial (Fin n) ℂ := ∏ j : Fin n, X j ^ E j.succ
    have hprod : H * G = Polynomial.C M * Polynomial.X ^ (E 0) := by
      have hmap := congrArg (finSuccEquiv ℂ n) hhg
      rw [map_mul (finSuccEquiv ℂ n), map_prod (finSuccEquiv ℂ n), Fin.prod_univ_succ] at hmap
      simp only [map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ] at hmap
      have hM : (∏ x : Fin n, Polynomial.C (X x) ^ E x.succ) = Polynomial.C M := by
        simp [M, map_prod, map_pow]
      rw [hM] at hmap; nth_rw 2 [mul_comm] at hmap
      exact hmap
    have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_ne_zero j)
    have hHG_ne : H * G ≠ 0 :=
      hprod ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hM_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
    have hnat_deg : H.natDegree + G.natDegree = E 0 := by
      rw [← Polynomial.natDegree_mul (left_ne_zero_of_mul hHG_ne) (right_ne_zero_of_mul hHG_ne),
        hprod, Polynomial.natDegree_C_mul_X_pow _ _ hM_ne]
    have hnat_trail : H.natTrailingDegree + G.natTrailingDegree = E 0 := by
      rw [← Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul hHG_ne)
        (right_ne_zero_of_mul hHG_ne), hprod,
        Polynomial.natTrailingDegree_mul_X_pow (Polynomial.C_ne_zero.mpr hM_ne) (E 0),
        Polynomial.natTrailingDegree_C, zero_add]
    have hH_eq : H.natTrailingDegree = H.natDegree := by
      have := H.natTrailingDegree_le_natDegree; have := G.natTrailingDegree_le_natDegree; omega
    have hH_mon : H = Polynomial.C H.leadingCoeff * Polynomial.X ^ H.natDegree := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · subst hi; rfl
      · exact (lt_or_gt_of_ne hi).elim
          (fun hlt ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hH_eq.symm ▸ hlt))
          Polynomial.coeff_eq_zero_of_natDegree_lt
    have hcoeff_prod : H.leadingCoeff * G.leadingCoeff = M := by
      rw [← Polynomial.leadingCoeff_mul, hprod, Polynomial.leadingCoeff_C_mul_X_pow]
    obtain ⟨c, m', hc, hm', hH_lc⟩ := ih hcoeff_prod
    refine ⟨c, Fin.cons H.natDegree m', hc, Fin.cases (by simp; omega) hm', ?_⟩
    apply (finSuccEquiv ℂ n).injective
    nth_rw 1 [show finSuccEquiv ℂ n h = H from rfl, hH_mon, hH_lc]
    have hC_map : finSuccEquiv ℂ n (C c) = Polynomial.C (C c) := by
      rw [finSuccEquiv_apply, eval₂Hom_C]; rfl
    rw [map_mul (finSuccEquiv ℂ n), map_prod (finSuccEquiv ℂ n), Fin.prod_univ_succ, hC_map]
    simp only [Fin.cons_zero, Fin.cons_succ, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      Polynomial.C_mul, map_prod]
    ring

private lemma degreeOf_mul_eq {n : ℕ} (k : Fin n) {p q : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).degreeOf k = p.degreeOf k + q.degreeOf k := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · let e : MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin m) ℂ) :=
      (MvPolynomial.renameEquiv ℂ (finSuccEquiv' k)).trans (MvPolynomial.optionEquivLeft ℂ (Fin m))
    have hdeg (r : MvPolynomial (Fin (m + 1)) ℂ) : (e r).natDegree = r.degreeOf k := by
      rw [show e r = (MvPolynomial.optionEquivLeft ℂ (Fin m))
          ((MvPolynomial.renameEquiv ℂ (finSuccEquiv' k)) r) from rfl,
        natDegree_optionEquivLeft, renameEquiv_apply]
      simpa using degreeOf_rename_of_injective (p := r) (finSuccEquiv' k).injective k
    rw [← hdeg, ← hdeg p, ← hdeg q, map_mul]
    exact Polynomial.natDegree_mul (fun h ↦ hp (e.injective (by simpa using h)))
      (fun h ↦ hq (e.injective (by simpa using h)))

private lemma pow_le_sub_of_dvd_mvPolyReflect {n : ℕ} {D : Fin n → ℕ}
    {p q h : MvPolynomial (Fin n) ℂ} (hp_ne : p ≠ 0) (hDp : ∀ j, p.degreeOf j ≤ D j)
    (hh : mvPolyReflect D p = q * h) {c : ℂ} {m : Fin n → ℕ}
    (hh_mon : h = C c * ∏ j : Fin n, X j ^ m j) (j : Fin n) :
    m j ≤ D j - p.degreeOf j := by
  have hX_not : ¬ X j ∣ mvPolyReflect (fun i ↦ p.degreeOf i) p :=
    not_X_dvd_mvPolyReflect_of_degreeOf_eq (fun _ ↦ le_rfl) rfl hp_ne
  have hdecomp : mvPolyReflect D p =
      (∏ i : Fin n, X i ^ (D i - p.degreeOf i)) * mvPolyReflect (fun i ↦ p.degreeOf i) p := by
    have hadd : D = (fun i ↦ p.degreeOf i) + fun i ↦ D i - p.degreeOf i :=
      funext fun i ↦ (Nat.add_sub_of_le (hDp i)).symm
    conv_lhs => rw [hadd]
    exact mvPolyReflect_add_right _ (fun _ ↦ le_rfl)
  have hpow_dvd : X j ^ m j ∣ mvPolyReflect D p := by
    rw [hh, hh_mon]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  rw [hdecomp] at hpow_dvd
  have hrelX : IsRelPrime (X j ^ m j) (mvPolyReflect (fun i ↦ p.degreeOf i) p) :=
    ((MvPolynomial.prime_X).irreducible.isRelPrime_iff_not_dvd.mpr hX_not).pow_left
  have hdvd_prod := hrelX.dvd_of_dvd_mul_right hpow_dvd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at hdvd_prod
  have hrel_rest : IsRelPrime ((X j : MvPolynomial (Fin n) ℂ) ^ m j)
      (∏ i ∈ Finset.univ.erase j, (X i : MvPolynomial (Fin n) ℂ) ^ (D i - p.degreeOf i)) := by
    have hprod_rel : ∀ s : Finset (Fin n), j ∉ s →
        IsRelPrime ((X j : MvPolynomial (Fin n) ℂ) ^ m j)
          (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℂ) ^ (D i - p.degreeOf i)) := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact isRelPrime_one_right
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hne : j ≠ i := fun heq ↦ hs (heq ▸ Finset.mem_insert_self j s)
        have hXi : ¬ (X j : MvPolynomial (Fin n) ℂ) ∣ X i := fun ⟨q', hq'⟩ ↦ by
          simpa [Pi.single_eq_of_ne hne] using congrArg (eval (Pi.single i (1 : ℂ))) hq'
        have hrel_i : IsRelPrime ((X j : MvPolynomial (Fin n) ℂ) ^ m j)
            (X i ^ (D i - p.degreeOf i)) :=
          ((MvPolynomial.prime_X).irreducible.isRelPrime_iff_not_dvd.mpr hXi).pow_left.pow_right
        exact hrel_i.mul_right (ih fun hj ↦ hs (Finset.mem_insert_of_mem hj))
    exact hprod_rel (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ)
  obtain ⟨r, hr⟩ := hrel_rest.dvd_of_dvd_mul_right hdvd_prod
  by_cases hr0 : r = 0
  · exact absurd (by rw [hr, hr0, mul_zero]) (pow_ne_zero _ (X_ne_zero j))
  · have hdegX (k : ℕ) : (X j ^ k : MvPolynomial (Fin n) ℂ).degreeOf j = k := by
      rw [show (X j : MvPolynomial (Fin n) ℂ) ^ k = monomial (Finsupp.single j k) 1 from by
        simp [monomial_eq]]
      simp [degreeOf_monomial_eq _ j (one_ne_zero : (1 : ℂ) ≠ 0)]
    have hdeg := congrArg (degreeOf j) hr
    rw [hdegX, degreeOf_mul_eq j (pow_ne_zero _ (X_ne_zero j)) hr0, hdegX] at hdeg
    omega

/-- **Rudin's representation theorem**: `f` is a rational inner function on $\mathbb{D}^n$ if and
only if there exist `p` nonvanishing on $\mathbb{D}^n$, `d ≥ deg p` with
`IsRelPrime p (mvPolyReflect d p)`, and `u : Circle` such that
`f z = u * eval z (mvPolyReflect d p) / eval z p` on $\mathbb{D}^n$. -/
theorem isRationalInner_iff_exists_reflect {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsRationalInner n f ↔
      ∃ (p : MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (u : Circle),
        (∀ j, p.degreeOf j ≤ d j) ∧
        (∀ z ∈ unitPolydisc n, eval z p ≠ 0) ∧
        IsRelPrime p (mvPolyReflect d p) ∧
        ∀ z ∈ unitPolydisc n, f z = (u : ℂ) * eval z (mvPolyReflect d p) / eval z p := by
  constructor
  · rintro ⟨p, q, hp_nz, hf_eq, hae⟩
    have hprob : IsProbabilityMeasure (polydiscTorusMeasure n) := inferInstance
    have hp_ne : p ≠ 0 := fun h ↦ hp_nz 0 (zero_mem_unitPolydisc n) (by simp [h])
    have hq_ne : q ≠ 0 := fun hq0 ↦ hp_ne <| eq_zero_of_eval_polydiscRadialPoint_one_eq_zero p <|
      congrFun (((p.continuous_eval.comp (continuous_polydiscRadialPoint _)).ae_eq_iff_eq
        (μ := polydiscTorusMeasure n) continuous_const).mp
        (hae.mono fun θ hθ ↦ by simpa [hq0] using hθ.symm))
    let _ := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial (Fin n) ℂ))
    let g := GCDMonoid.gcd p q
    have hg_ne : g ≠ 0 := fun h ↦ hp_ne (by simpa [g, h] using GCDMonoid.gcd_dvd_left p q)
    obtain ⟨p₀, hp₀⟩ := GCDMonoid.gcd_dvd_left p q
    obtain ⟨q₀, hq₀⟩ := GCDMonoid.gcd_dvd_right p q
    have hp₀_nz : ∀ z ∈ unitPolydisc n, eval z p₀ ≠ 0 := fun z hz h0 ↦
      hp_nz z hz (by rw [hp₀, map_mul, h0, mul_zero])
    have hp₀_ne : p₀ ≠ 0 := fun h ↦ hp₀_nz 0 (zero_mem_unitPolydisc n) (by simp [h])
    have hq₀_ne : q₀ ≠ 0 := fun h ↦ hq_ne (by rw [hq₀, h, mul_zero])
    have hrel₀ : IsRelPrime p₀ q₀ := fun r hrp hrq ↦ by
      have hgg : r * g ∣ 1 * g := by
        rw [mul_comm r g, one_mul]
        exact GCDMonoid.dvd_gcd (hp₀ ▸ mul_dvd_mul_left g hrp) (hq₀ ▸ mul_dvd_mul_left g hrq)
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right hg_ne).mp hgg)
    have hae_ne (r : MvPolynomial (Fin n) ℂ) (hr : r ≠ 0) :
        ∀ᵐ θ ∂polydiscTorusMeasure n, eval (polydiscRadialPoint (fun _ ↦ 1) θ) r ≠ 0 := by
      rw [ae_iff]; convert polydiscTorusMeasure_setOf_eval_eq_zero hr using 2; ext θ; simp
    have hall_norm₀ : ∀ θ : Fin n → AddCircle (1 : ℝ),
        ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q₀‖ =
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p₀‖ := by
      have hae_n : ∀ᵐ θ ∂polydiscTorusMeasure n,
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q₀‖ =
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p₀‖ := by
        filter_upwards [hae, hae_ne g hg_ne] with θ hθ hgθ
        have hθ' : ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) g‖ *
              ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q₀‖ =
            ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) g‖ *
              ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p₀‖ := by
          calc ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) g‖ *
                  ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q₀‖
                = ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) q‖ := by
                    rw [← norm_mul, ← map_mul, ← hq₀]
            _ = ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p‖ := hθ
            _ = ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) g‖ *
                  ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) p₀‖ := by
                    rw [← norm_mul, ← map_mul, ← hp₀]
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hgθ) hθ'
      exact congrFun
        (((q₀.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm.ae_eq_iff_eq
          (μ := polydiscTorusMeasure n)
          (p₀.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm).mp hae_n)
    let D : Fin n → ℕ := fun j ↦ max (p₀.degreeOf j) (q₀.degreeOf j)
    have hDp : ∀ j, p₀.degreeOf j ≤ D j := fun j ↦ le_max_left _ _
    have hDq : ∀ j, q₀.degreeOf j ≤ D j := fun j ↦ le_max_right _ _
    have hpoly_eq : q₀ * mvPolyReflect D q₀ = p₀ * mvPolyReflect D p₀ :=
      sub_eq_zero.mp <| eq_zero_of_eval_polydiscRadialPoint_one_eq_zero _ fun θ ↦ by
        let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
        have hζ := norm_polydiscRadialPoint_one n θ
        rw [map_sub, map_mul, map_mul, eval_mvPolyReflect_unit hDq hζ,
          eval_mvPolyReflect_unit hDp hζ]
        have hsq : eval ζ q₀ * starRingEnd ℂ (eval ζ q₀) =
            eval ζ p₀ * starRingEnd ℂ (eval ζ p₀) := by
          rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, hall_norm₀ θ]
        calc eval ζ q₀ * ((∏ j, ζ j ^ D j) * starRingEnd ℂ (eval ζ q₀)) -
                eval ζ p₀ * ((∏ j, ζ j ^ D j) * starRingEnd ℂ (eval ζ p₀))
            = (∏ j, ζ j ^ D j) * (eval ζ q₀ * starRingEnd ℂ (eval ζ q₀) -
                eval ζ p₀ * starRingEnd ℂ (eval ζ p₀)) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero]
    obtain ⟨h, hh⟩ : q₀ ∣ mvPolyReflect D p₀ :=
      hrel₀.symm.dvd_of_dvd_mul_left ⟨mvPolyReflect D q₀, hpoly_eq.symm⟩
    have hp₀_mul_h : mvPolyReflect D q₀ = p₀ * h := mul_left_cancel₀ hq₀_ne <| by
      calc q₀ * mvPolyReflect D q₀ = p₀ * mvPolyReflect D p₀ := hpoly_eq
        _ = q₀ * (p₀ * h) := by rw [hh]; ring
    have hh_unit_torus : ∀ θ : Fin n → AddCircle (1 : ℝ),
        ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) h‖ = 1 := by
      have hae_h1 : ∀ᵐ θ ∂polydiscTorusMeasure n,
          ‖eval (polydiscRadialPoint (fun _ ↦ 1) θ) h‖ = 1 := by
        filter_upwards [hae_ne p₀ hp₀_ne] with θ hpθ
        let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
        have hnorm : ‖eval ζ p₀‖ * ‖eval ζ h‖ = ‖eval ζ p₀‖ * 1 := by
          calc ‖eval ζ p₀‖ * ‖eval ζ h‖ = ‖eval ζ (p₀ * h)‖ := by rw [map_mul, norm_mul]
            _ = ‖eval ζ (mvPolyReflect D q₀)‖ := by rw [← hp₀_mul_h]
            _ = ‖eval ζ q₀‖ := norm_eval_mvPolyReflect_eq hDq (norm_polydiscRadialPoint_one n θ)
            _ = ‖eval ζ p₀‖ * 1 := by rw [hall_norm₀ θ, mul_one]
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hpθ) hnorm
      exact congrFun (((h.continuous_eval.comp (continuous_polydiscRadialPoint _)).norm.ae_eq_iff_eq
        (μ := polydiscTorusMeasure n) continuous_const).mp hae_h1)
    let E : Fin n → ℕ := fun j ↦ h.degreeOf j
    have hh_prod : h * mvPolyReflect E h = ∏ j : Fin n, X j ^ E j :=
      sub_eq_zero.mp <| eq_zero_of_eval_polydiscRadialPoint_one_eq_zero _ fun θ ↦ by
        let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
        rw [map_sub, map_mul, map_prod,
          eval_mvPolyReflect_unit (fun _ ↦ le_rfl) (norm_polydiscRadialPoint_one n θ)]
        have hsq : eval ζ h * starRingEnd ℂ (eval ζ h) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hh_unit_torus θ, one_pow,
            Complex.ofReal_one]
        calc eval ζ h * ((∏ j, ζ j ^ E j) * starRingEnd ℂ (eval ζ h)) - ∏ j, eval ζ (X j ^ E j)
            = (∏ j, ζ j ^ E j) * (eval ζ h * starRingEnd ℂ (eval ζ h)) - ∏ j, ζ j ^ E j := by
                simp only [map_pow, eval_X]; ring
          _ = (∏ j, ζ j ^ E j) * 1 - ∏ j, ζ j ^ E j := by rw [hsq]
          _ = 0 := by ring
    obtain ⟨c, m, hc, _, hh_mon⟩ := exists_monomial_of_mul_eq_prod_X_pow hh_prod
    have hc_norm : ‖c‖ = 1 := by
      have h0 := hh_unit_torus 0
      simpa [hh_mon, norm_polydiscRadialPoint_one n 0] using h0
    have hm_le := fun j ↦ pow_le_sub_of_dvd_mvPolyReflect hp₀_ne hDp hh hh_mon j
    let d : Fin n → ℕ := fun j ↦ p₀.degreeOf j + (D j - p₀.degreeOf j - m j)
    have hd_ge : ∀ j, p₀.degreeOf j ≤ d j := fun j ↦ Nat.le_add_right _ _
    have hD_eq : D = d + m := funext fun j ↦ by
      simp only [d, Pi.add_apply]; have := hDp j; have := hm_le j; omega
    have hq₀_eq : q₀ = C c⁻¹ * mvPolyReflect d p₀ := by
      have h1 : mvPolyReflect D p₀ = (∏ j : Fin n, X j ^ m j) * mvPolyReflect d p₀ := by
        conv_lhs => rw [hD_eq]
        exact mvPolyReflect_add_right m hd_ge
      rw [hh, hh_mon] at h1
      have hprod_ne : (∏ j : Fin n, (X j : MvPolynomial (Fin n) ℂ) ^ m j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (X_ne_zero j)
      have h2 : C c * q₀ = mvPolyReflect d p₀ := mul_left_cancel₀ hprod_ne <| by
        calc (∏ j : Fin n, X j ^ m j) * (C c * q₀) = q₀ * (C c * ∏ j : Fin n, X j ^ m j) := by ring
          _ = (∏ j : Fin n, X j ^ m j) * mvPolyReflect d p₀ := h1
      calc q₀ = C c⁻¹ * (C c * q₀) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        _ = C c⁻¹ * mvPolyReflect d p₀ := by rw [h2]
    let u : Circle := ⟨c⁻¹, mem_sphere_zero_iff_norm.mpr (by rw [norm_inv, hc_norm, inv_one])⟩
    refine ⟨p₀, d, u, hd_ge, hp₀_nz,
      fun r hrp hrq ↦ hrel₀ hrp (hq₀_eq ▸ dvd_mul_of_dvd_right hrq _), fun z hz ↦ ?_⟩
    have hgz : eval z g ≠ 0 := fun h0 ↦ hp_nz z hz (by
      dsimp [g] at h0; rw [hp₀, map_mul, h0, zero_mul])
    have hp₀_ev : eval z p = eval z g * eval z p₀ := by nth_rw 1 [hp₀]; rw [map_mul]
    have hq₀_ev : eval z q = eval z g * eval z q₀ := by nth_rw 1 [hq₀]; rw [map_mul]
    calc f z = eval z q / eval z p := hf_eq z hz
      _ = (eval z g * eval z q₀) / (eval z g * eval z p₀) := by rw [hp₀_ev, hq₀_ev]
      _ = eval z q₀ / eval z p₀ := mul_div_mul_left _ _ hgz
      _ = (u : ℂ) * eval z (mvPolyReflect d p₀) / eval z p₀ := by
            rw [hq₀_eq, map_mul, eval_C]
  · rintro ⟨p, d, u, hd, hp_nz, _, hf_eq⟩
    exact (isRationalInner_mvPolyReflect hd hp_nz u).congr_unitPolydisc
      (fun z hz ↦ (hf_eq z hz).symm)

theorem IsRationalInner.norm_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsRationalInner n f)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) : ‖f z‖ ≤ 1 := by
  obtain ⟨p, d, u, hd, hp_nz, _, hf_eq⟩ := isRationalInner_iff_exists_reflect.mp hf
  rw [hf_eq z hz, mul_div_assoc, norm_mul, Circle.norm_coe, one_mul]
  exact norm_eval_mvPolyReflect_div_le_one hd hp_nz hz

theorem IsRationalInner.satisfiesPolydiscHardyBound {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsRationalInner n f) {p : ℝ} (hp : 0 < p) : SatisfiesPolydiscHardyBound p n f := by
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨1, fun r hr ↦ ?_⟩
  rw [polydiscRadialMean_def]
  calc ∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂polydiscTorusMeasure n
      ≤ ∫ _ : Fin n → AddCircle (1 : ℝ), (1 : ℝ) ∂polydiscTorusMeasure n :=
        integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (integrable_const 1) (Eventually.of_forall fun θ ↦ Real.rpow_le_one (norm_nonneg _)
            (hf.norm_le_one (polydiscRadialPoint_mem_unitPolydisc hr θ)) hp.le)
    _ = 1 := by simp

/-- Package a rational inner function on `unitPolydisc n` as an element of `PolydiscHardy p n`
for any `0 < p`. -/
def IsRationalInner.toPolydiscHardy {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsRationalInner n f)
    (p : ℝ) [Fact (0 < p)] : PolydiscHardy p n :=
  PolydiscHardy.mkOfDifferentiableOn f hf.differentiableOn (hf.satisfiesPolydiscHardyBound Fact.out)

theorem IsRationalInner.norm_toPolydiscHardy_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsRationalInner n f) (p : ℝ) [Fact (0 < p)] : ‖hf.toPolydiscHardy p‖ ≤ 1 := by
  have hp : 0 < p := Fact.out
  have : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  have hpow : (‖hf.toPolydiscHardy p‖ : ℝ) ^ p ≤ (1 : ℝ) ^ p := by
    rw [PolydiscHardy.norm_rpow_eq_iSup, Real.one_rpow]
    refine ciSup_le fun r ↦ ?_
    rw [polydiscRadialMean_def]
    calc ∫ θ, ‖(hf.toPolydiscHardy p) (polydiscRadialPoint r.1 θ)‖ ^ p ∂polydiscTorusMeasure n
        ≤ ∫ _ : Fin n → AddCircle (1 : ℝ), (1 : ℝ) ∂polydiscTorusMeasure n :=
          integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (integrable_const 1) (Eventually.of_forall fun θ ↦ by
              dsimp only [IsRationalInner.toPolydiscHardy]
              rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hf.differentiableOn
                (hf.satisfiesPolydiscHardyBound Fact.out)
                (polydiscRadialPoint_mem_unitPolydisc r.2 θ)]
              exact Real.rpow_le_one (norm_nonneg _)
                (hf.norm_le_one (polydiscRadialPoint_mem_unitPolydisc r.2 θ)) hp.le)
      _ = 1 := by simp
  exact (Real.rpow_le_rpow_iff (PolydiscHardy.norm_nonneg (hf.toPolydiscHardy p))
    zero_le_one hp).mp hpow

end PolydiscMaxModAndRationalInner

end Complex
