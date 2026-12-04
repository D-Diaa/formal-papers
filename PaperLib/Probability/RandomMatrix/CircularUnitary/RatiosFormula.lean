/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Probability.RandomMatrix.CircularUnitary.RationalHankel
import PaperLib.Probability.RandomMatrix.CircularUnitary.RatiosExpansion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Conrey--Snaith Ratios Formula for CUE Logarithmic Derivatives

This module proves the Conrey--Snaith ratios formula under standard Lean axioms for expectations
of products of logarithmic derivatives of characteristic polynomials over the circular unitary
ensemble $U(N) = \mathrm{Matrix.unitaryGroup}\,(\mathrm{Fin}\,N)\,\mathbb{C}$, together with the
auxiliary exponential ratio kernels, derivative identities, Weyl-measure corollary, explicit
$N = 0$ and $N = 1$ base cases, and hypothesis-sharpness counterexamples.

## Main declarations

* **Ratio kernels and derivative identities**: `ProbabilityTheory.conreySnaithZ`,
  `ProbabilityTheory.conreySnaithZ_def`, `ProbabilityTheory.conreySnaithZLogDeriv`,
  `ProbabilityTheory.conreySnaithZLogDeriv_def`,
  `ProbabilityTheory.conreySnaithZLogDerivDeriv`,
  `ProbabilityTheory.conreySnaithZLogDerivDeriv_def`,
  `ProbabilityTheory.hasDerivAt_conreySnaithZ`,
  `ProbabilityTheory.conreySnaithZLogDeriv_eq_deriv_div`,
  `ProbabilityTheory.hasDerivAt_conreySnaithZLogDeriv`,
  `ProbabilityTheory.conreySnaithZLogDerivDeriv_eq_deriv`,
  `ProbabilityTheory.conreySnaithZLogDerivDeriv_add_conreySnaithZ_mul_neg`.
* **Product kernels and set-partition weights**: `ProbabilityTheory.conreySnaithZProd`,
  `ProbabilityTheory.conreySnaithZProd_def`, `ProbabilityTheory.conreySnaithZProdOffDiag`,
  `ProbabilityTheory.conreySnaithZProdOffDiag_def`, `ProbabilityTheory.conreySnaithH`,
  `ProbabilityTheory.conreySnaithH_inl`, `ProbabilityTheory.conreySnaithH_inr`,
  `ProbabilityTheory.conreySnaithH_pair`, `ProbabilityTheory.conreySnaithH_eq_zero`.
* **CUE logarithmic-derivative integral and combinatorial expansion**:
  `ProbabilityTheory.conreySnaithJ`, `ProbabilityTheory.conreySnaithJ_def`,
  `ProbabilityTheory.conreySnaithJ_eq_integral_unitaryWeylMeasure`,
  `ProbabilityTheory.conreySnaithJStar`, `ProbabilityTheory.conreySnaithJStar_def`.
* **Conrey--Snaith ratios theorem and Weyl corollary**:
  `ProbabilityTheory.conreySnaith_unitaryLogDeriv_ratios`,
  `ProbabilityTheory.conreySnaith_unitaryLogDeriv_ratios_weyl`.
* **Base cases and sharpness counterexamples under standard Lean axioms**:
  `ProbabilityTheory.conreySnaithJStar_singleton`,
  `ProbabilityTheory.conreySnaithJ_eq_conreySnaithJStar_zero`,
  `ProbabilityTheory.conreySnaithJ_one_singleton_eq`,
  `ProbabilityTheory.conreySnaithJ_one_singleton_eq_tsum`,
  `ProbabilityTheory.conreySnaithJ_eq_conreySnaithJStar_one_singleton`,
  `ProbabilityTheory.conreySnaith_ratios_ne_of_exp_collision`,
  `ProbabilityTheory.conreySnaithJ_one_neg_one_two`,
  `ProbabilityTheory.conreySnaithJStar_one_neg_one_two`,
  `ProbabilityTheory.conreySnaith_ratios_ne_of_nonpos_re`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### Conrey--Snaith ratio kernels and derivative identities -/

section RatioKernels

/-- The Conrey--Snaith ratio kernel $z(x) = (1 - e^{-x})^{-1}$ on $\mathbb{C}$. -/
noncomputable def conreySnaithZ (x : ℂ) : ℂ :=
  (1 - Complex.exp (-x))⁻¹

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithZ`. -/
theorem conreySnaithZ_def (x : ℂ) : conreySnaithZ x = (1 - Complex.exp (-x))⁻¹ := (rfl)

@[simp, grind =]
theorem conreySnaithZ_zero : conreySnaithZ 0 = 0 := by
  rw [conreySnaithZ_def, neg_zero, Complex.exp_zero, sub_self, inv_zero]

@[simp, grind =]
theorem conreySnaithZ_add_two_pi_mul_I (x : ℂ) :
    conreySnaithZ (x + 2 * Real.pi * Complex.I) = conreySnaithZ x := by
  rw [conreySnaithZ_def, conreySnaithZ_def,
    show -(x + 2 * (Real.pi : ℂ) * Complex.I) = -x - 2 * Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

@[simp, grind =]
theorem conreySnaithZ_sub_two_pi_mul_I (x : ℂ) :
    conreySnaithZ (x - 2 * Real.pi * Complex.I) = conreySnaithZ x := by
  rw [conreySnaithZ_def, conreySnaithZ_def,
    show -(x - 2 * (Real.pi : ℂ) * Complex.I) = -x + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem one_sub_exp_neg_ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    1 - Complex.exp (-x) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-x) = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm h1
  rw [Complex.norm_exp, norm_one, Complex.neg_re] at hn
  exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).ne hn

private theorem one_sub_exp_neg_ne_zero_of_re_neg {x : ℂ} (hx : x.re < 0) :
    1 - Complex.exp (-x) ≠ 0 := by
  intro h
  have h1 : Complex.exp (-x) = 1 := (sub_eq_zero.mp h).symm
  have hn := congrArg norm h1
  rw [Complex.norm_exp, norm_one, Complex.neg_re] at hn
  exact (Real.one_lt_exp_iff.mpr (neg_pos.mpr hx)).ne' hn

/-- Nonvanishing of `ProbabilityTheory.conreySnaithZ x` away from `1 - Complex.exp (-x) = 0`. -/
theorem conreySnaithZ_ne_zero {x : ℂ} (hx : 1 - Complex.exp (-x) ≠ 0) :
    conreySnaithZ x ≠ 0 := by
  rw [conreySnaithZ_def]
  exact inv_ne_zero hx

/-- The logarithmic derivative $(z'/z)(x) = -e^{-x} / (1 - e^{-x})$ of
`ProbabilityTheory.conreySnaithZ`. -/
noncomputable def conreySnaithZLogDeriv (x : ℂ) : ℂ :=
  -Complex.exp (-x) / (1 - Complex.exp (-x))

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithZLogDeriv`. -/
theorem conreySnaithZLogDeriv_def (x : ℂ) :
    conreySnaithZLogDeriv x = -Complex.exp (-x) / (1 - Complex.exp (-x)) := (rfl)

@[simp, grind =]
theorem conreySnaithZLogDeriv_zero : conreySnaithZLogDeriv 0 = 0 := by
  rw [conreySnaithZLogDeriv_def, neg_zero, Complex.exp_zero, sub_self, div_zero]

@[simp, grind =]
theorem conreySnaithZLogDeriv_two_pi_mul_I :
    conreySnaithZLogDeriv (2 * Real.pi * Complex.I) = 0 := by
  rw [conreySnaithZLogDeriv_def, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
    sub_self, div_zero]

@[simp, grind =]
theorem conreySnaithZLogDeriv_neg_two_pi_mul_I :
    conreySnaithZLogDeriv (-(2 * Real.pi * Complex.I)) = 0 := by
  rw [conreySnaithZLogDeriv_def, neg_neg, Complex.exp_two_pi_mul_I, sub_self, div_zero]

@[simp, grind =]
theorem conreySnaithZLogDeriv_add_two_pi_mul_I (x : ℂ) :
    conreySnaithZLogDeriv (x + 2 * Real.pi * Complex.I) = conreySnaithZLogDeriv x := by
  rw [conreySnaithZLogDeriv_def, conreySnaithZLogDeriv_def,
    show -(x + 2 * (Real.pi : ℂ) * Complex.I) = -x - 2 * Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

@[simp, grind =]
theorem conreySnaithZLogDeriv_sub_two_pi_mul_I (x : ℂ) :
    conreySnaithZLogDeriv (x - 2 * Real.pi * Complex.I) = conreySnaithZLogDeriv x := by
  rw [conreySnaithZLogDeriv_def, conreySnaithZLogDeriv_def,
    show -(x - 2 * (Real.pi : ℂ) * Complex.I) = -x + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The derivative $(z'/z)'(x) = e^{-x} / (1 - e^{-x})^2$ of
`ProbabilityTheory.conreySnaithZLogDeriv`. -/
noncomputable def conreySnaithZLogDerivDeriv (x : ℂ) : ℂ :=
  Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithZLogDerivDeriv`. -/
theorem conreySnaithZLogDerivDeriv_def (x : ℂ) :
    conreySnaithZLogDerivDeriv x = Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2 := (rfl)

@[simp, grind =]
theorem conreySnaithZLogDerivDeriv_zero : conreySnaithZLogDerivDeriv 0 = 0 := by
  rw [conreySnaithZLogDerivDeriv_def, neg_zero, Complex.exp_zero, sub_self, sq, mul_zero,
    div_zero]

@[simp, grind =]
theorem conreySnaithZLogDerivDeriv_add_two_pi_mul_I (x : ℂ) :
    conreySnaithZLogDerivDeriv (x + 2 * Real.pi * Complex.I) = conreySnaithZLogDerivDeriv x := by
  rw [conreySnaithZLogDerivDeriv_def, conreySnaithZLogDerivDeriv_def,
    show -(x + 2 * (Real.pi : ℂ) * Complex.I) = -x - 2 * Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

@[simp, grind =]
theorem conreySnaithZLogDerivDeriv_sub_two_pi_mul_I (x : ℂ) :
    conreySnaithZLogDerivDeriv (x - 2 * Real.pi * Complex.I) = conreySnaithZLogDerivDeriv x := by
  rw [conreySnaithZLogDerivDeriv_def, conreySnaithZLogDerivDeriv_def,
    show -(x - 2 * (Real.pi : ℂ) * Complex.I) = -x + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem hasDerivAt_exp_neg (x : ℂ) :
    HasDerivAt (fun t : ℂ ↦ Complex.exp (-t)) (-Complex.exp (-x)) x := by
  have hneg : HasDerivAt (fun t : ℂ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have hcomp := (Complex.hasDerivAt_exp (-x)).comp x hneg
  simpa [Function.comp_def, mul_neg_one] using hcomp

/-- Complex derivative of `ProbabilityTheory.conreySnaithZ` away from its poles. -/
theorem hasDerivAt_conreySnaithZ {x : ℂ} (hx : 1 - Complex.exp (-x) ≠ 0) :
    HasDerivAt conreySnaithZ (-Complex.exp (-x) / (1 - Complex.exp (-x)) ^ 2) x := by
  have hfun : conreySnaithZ = fun t : ℂ ↦ (1 - Complex.exp (-t))⁻¹ := funext conreySnaithZ_def
  rw [hfun]
  have hden : HasDerivAt (fun t : ℂ ↦ 1 - Complex.exp (-t)) (Complex.exp (-x)) x := by
    simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_exp_neg x)
  exact hden.fun_inv hx

/-- `ProbabilityTheory.conreySnaithZLogDeriv x` equals `deriv conreySnaithZ x / conreySnaithZ x`
away from `1 - Complex.exp (-x) = 0`. -/
theorem conreySnaithZLogDeriv_eq_deriv_div {x : ℂ} (hx : 1 - Complex.exp (-x) ≠ 0) :
    conreySnaithZLogDeriv x = deriv conreySnaithZ x / conreySnaithZ x := by
  rw [(hasDerivAt_conreySnaithZ hx).deriv, conreySnaithZLogDeriv_def, conreySnaithZ_def]
  field_simp

/-- Complex derivative of `ProbabilityTheory.conreySnaithZLogDeriv` away from its poles. -/
theorem hasDerivAt_conreySnaithZLogDeriv {x : ℂ} (hx : 1 - Complex.exp (-x) ≠ 0) :
    HasDerivAt conreySnaithZLogDeriv (conreySnaithZLogDerivDeriv x) x := by
  have hfun : conreySnaithZLogDeriv = fun t : ℂ ↦ -Complex.exp (-t) / (1 - Complex.exp (-t)) :=
    funext conreySnaithZLogDeriv_def
  rw [hfun]
  have hnum : HasDerivAt (fun t : ℂ ↦ -Complex.exp (-t)) (Complex.exp (-x)) x := by
    simpa using (hasDerivAt_exp_neg x).fun_neg
  have hden : HasDerivAt (fun t : ℂ ↦ 1 - Complex.exp (-t)) (Complex.exp (-x)) x := by
    simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_exp_neg x)
  have hq := hnum.fun_div hden hx
  convert hq using 1
  rw [conreySnaithZLogDerivDeriv_def]
  ring

/-- `ProbabilityTheory.conreySnaithZLogDerivDeriv x` equals `deriv conreySnaithZLogDeriv x`
away from `1 - Complex.exp (-x) = 0`. -/
theorem conreySnaithZLogDerivDeriv_eq_deriv {x : ℂ} (hx : 1 - Complex.exp (-x) ≠ 0) :
    conreySnaithZLogDerivDeriv x = deriv conreySnaithZLogDeriv x :=
  (hasDerivAt_conreySnaithZLogDeriv hx).deriv.symm

/-- Cancellation identity $(z'/z)'(x) + z(x) z(-x) = 0$ away from `1 - Complex.exp (-x) = 0`,
responsible for the $N = 0$ consistency of the Conrey--Snaith expansion. -/
theorem conreySnaithZLogDerivDeriv_add_conreySnaithZ_mul_neg (x : ℂ)
    (hx : 1 - Complex.exp (-x) ≠ 0) :
    conreySnaithZLogDerivDeriv x + conreySnaithZ x * conreySnaithZ (-x) = 0 := by
  have hx_neg : 1 - Complex.exp x ≠ 0 := by
    intro h
    have heq : Complex.exp x = 1 := (sub_eq_zero.mp h).symm
    apply hx
    rw [Complex.exp_neg, heq, inv_one, sub_self]
  rw [conreySnaithZLogDerivDeriv_def, conreySnaithZ_def, conreySnaithZ_def, neg_neg]
  have hexp : Complex.exp (-x) * Complex.exp x = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp [hx, hx_neg]
  linear_combination -hexp

end RatioKernels

/-! ### Product kernels and set-partition weights -/

section ProductAndPartitionWeights

/-- Bivariate product kernel $\prod_{\alpha \in A}\prod_{\beta \in B} z(\alpha + \beta)$. -/
noncomputable def conreySnaithZProd (A B : Finset ℂ) : ℂ :=
  ∏ α ∈ A, ∏ β ∈ B, conreySnaithZ (α + β)

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithZProd`. -/
theorem conreySnaithZProd_def (A B : Finset ℂ) :
    conreySnaithZProd A B = ∏ α ∈ A, ∏ β ∈ B, conreySnaithZ (α + β) := (rfl)

@[simp, grind =]
theorem conreySnaithZProd_empty_left (B : Finset ℂ) : conreySnaithZProd ∅ B = 1 := by
  rw [conreySnaithZProd_def, Finset.prod_empty]

@[simp, grind =]
theorem conreySnaithZProd_empty_right (A : Finset ℂ) : conreySnaithZProd A ∅ = 1 := by
  rw [conreySnaithZProd_def]
  simp only [Finset.prod_empty, Finset.prod_const_one]

@[simp, grind =]
theorem conreySnaithZProd_singleton (α β : ℂ) :
    conreySnaithZProd {α} {β} = conreySnaithZ (α + β) := by
  rw [conreySnaithZProd_def, Finset.prod_singleton, Finset.prod_singleton]

/-- Off-diagonal product kernel
$\prod_{(\alpha_1, \alpha_2) \in S \times S,\, \alpha_1 \ne \alpha_2} z(\alpha_1 - \alpha_2)$. -/
noncomputable def conreySnaithZProdOffDiag (S : Finset ℂ) : ℂ :=
  ∏ x ∈ S.offDiag, conreySnaithZ (x.1 - x.2)

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithZProdOffDiag`. -/
theorem conreySnaithZProdOffDiag_def (S : Finset ℂ) :
    conreySnaithZProdOffDiag S = ∏ x ∈ S.offDiag, conreySnaithZ (x.1 - x.2) := (rfl)

@[simp, grind =]
theorem conreySnaithZProdOffDiag_empty : conreySnaithZProdOffDiag ∅ = 1 := by
  rw [conreySnaithZProdOffDiag_def, Finset.offDiag_empty, Finset.prod_empty]

@[simp, grind =]
theorem conreySnaithZProdOffDiag_singleton (α : ℂ) : conreySnaithZProdOffDiag {α} = 1 := by
  rw [conreySnaithZProdOffDiag_def, Finset.offDiag_singleton, Finset.prod_empty]

/-- Two-element evaluation of `ProbabilityTheory.conreySnaithZProdOffDiag`. -/
theorem conreySnaithZProdOffDiag_pair {α₁ α₂ : ℂ} (h : α₁ ≠ α₂) :
    conreySnaithZProdOffDiag {α₁, α₂} = conreySnaithZ (α₁ - α₂) * conreySnaithZ (α₂ - α₁) := by
  rw [conreySnaithZProdOffDiag_def]
  have hoff : ({α₁, α₂} : Finset ℂ).offDiag = {(α₁, α₂), (α₂, α₁)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hne⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hne rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, h⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, h.symm⟩
  have hpne : (α₁, α₂) ≠ (α₂, α₁) := fun hpair ↦ h (congrArg Prod.fst hpair)
  rw [hoff, Finset.prod_pair hpne]

/-- The Conrey--Snaith partition block weight $H_{S, T}(W)$ on a subset $W \subseteq
\mathbb{C} \sqcup \mathbb{C}$: singleton blocks evaluate logarithmic-derivative differences,
mixed pairs $\{\mathrm{inl}(\alpha), \mathrm{inr}(\beta)\}$ evaluate $(z'/z)'(\alpha + \beta)$,
and all other blocks vanish. -/
noncomputable def conreySnaithH (S T : Finset ℂ) (W : Finset (ℂ ⊕ ℂ)) : ℂ := by
  classical
  exact
    if h1 : ∃ α : ℂ, W = {Sum.inl α} then
      let α := h1.choose
      (∑ αhat ∈ S, conreySnaithZLogDeriv (α - αhat)) -
        ∑ βhat ∈ T, conreySnaithZLogDeriv (α + βhat)
    else if h2 : ∃ β : ℂ, W = {Sum.inr β} then
      let β := h2.choose
      (∑ βhat ∈ T, conreySnaithZLogDeriv (β - βhat)) -
        ∑ αhat ∈ S, conreySnaithZLogDeriv (β + αhat)
    else if h3 : ∃ α β : ℂ, W = {Sum.inl α, Sum.inr β} then
      let α := h3.choose
      let β := h3.choose_spec.choose
      conreySnaithZLogDerivDeriv (α + β)
    else
      0

@[simp, grind =]
theorem conreySnaithH_inl (S T : Finset ℂ) (α : ℂ) :
    conreySnaithH S T {Sum.inl α} =
      (∑ αhat ∈ S, conreySnaithZLogDeriv (α - αhat)) -
        ∑ βhat ∈ T, conreySnaithZLogDeriv (α + βhat) := by
  classical
  rw [conreySnaithH]
  split_ifs with h1
  · have hmem : Sum.inl α ∈ ({Sum.inl h1.choose} : Finset (ℂ ⊕ ℂ)) :=
      h1.choose_spec ▸ Finset.mem_singleton_self _
    rw [Finset.mem_singleton, Sum.inl.injEq] at hmem
    have heq : h1.choose = α := hmem.symm
    simp only [heq]
  all_goals exact (h1 ⟨α, rfl⟩).elim

@[simp, grind =]
theorem conreySnaithH_inr (S T : Finset ℂ) (β : ℂ) :
    conreySnaithH S T {Sum.inr β} =
      (∑ βhat ∈ T, conreySnaithZLogDeriv (β - βhat)) -
        ∑ αhat ∈ S, conreySnaithZLogDeriv (β + αhat) := by
  classical
  rw [conreySnaithH]
  split_ifs with h1 h2
  · obtain ⟨α', h⟩ := h1
    have hmem : Sum.inr β ∈ ({Sum.inl α'} : Finset (ℂ ⊕ ℂ)) :=
      h ▸ Finset.mem_singleton_self _
    simp at hmem
  · have hmem : Sum.inr β ∈ ({Sum.inr h2.choose} : Finset (ℂ ⊕ ℂ)) :=
      h2.choose_spec ▸ Finset.mem_singleton_self _
    rw [Finset.mem_singleton, Sum.inr.injEq] at hmem
    have heq : h2.choose = β := hmem.symm
    simp only [heq]
  all_goals exact (h2 ⟨β, rfl⟩).elim

@[simp, grind =]
theorem conreySnaithH_pair (S T : Finset ℂ) (α β : ℂ) :
    conreySnaithH S T {Sum.inl α, Sum.inr β} = conreySnaithZLogDerivDeriv (α + β) := by
  classical
  have hcard : ({Sum.inl α, Sum.inr β} : Finset (ℂ ⊕ ℂ)).card = 2 :=
    Finset.card_pair (by simp)
  rw [conreySnaithH]
  split_ifs with h1 h2 h3
  · obtain ⟨α', h⟩ := h1
    have hc := congrArg Finset.card h
    rw [hcard, Finset.card_singleton] at hc
    omega
  · obtain ⟨β', h⟩ := h2
    have hc := congrArg Finset.card h
    rw [hcard, Finset.card_singleton] at hc
    omega
  · have hspec := h3.choose_spec.choose_spec
    have ha : Sum.inl α ∈
        ({Sum.inl h3.choose, Sum.inr h3.choose_spec.choose} : Finset (ℂ ⊕ ℂ)) :=
      hspec ▸ Finset.mem_insert_self _ _
    have hb : Sum.inr β ∈
        ({Sum.inl h3.choose, Sum.inr h3.choose_spec.choose} : Finset (ℂ ⊕ ℂ)) :=
      hspec ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at ha hb
    exact congrArg conreySnaithZLogDerivDeriv (congr (congrArg (· + ·) ha.symm) hb.symm)
  · exact (h3 ⟨α, β, rfl⟩).elim

/-- Vanishing of `ProbabilityTheory.conreySnaithH` outside singleton and mixed-pair blocks. -/
theorem conreySnaithH_eq_zero (S T : Finset ℂ) {W : Finset (ℂ ⊕ ℂ)}
    (h1 : ∀ α : ℂ, W ≠ {Sum.inl α}) (h2 : ∀ β : ℂ, W ≠ {Sum.inr β})
    (h3 : ∀ α β : ℂ, W ≠ {Sum.inl α, Sum.inr β}) :
    conreySnaithH S T W = 0 := by
  classical
  rw [conreySnaithH]
  split_ifs with h1' h2' h3'
  · obtain ⟨α, h⟩ := h1'; exact (h1 α h).elim
  · obtain ⟨β, h⟩ := h2'; exact (h2 β h).elim
  · obtain ⟨α, β, h⟩ := h3'; exact (h3 α β h).elim
  · rfl

@[simp, grind =]
theorem conreySnaithH_empty (S T : Finset ℂ) : conreySnaithH S T ∅ = 0 :=
  conreySnaithH_eq_zero S T (fun _ h ↦ Finset.singleton_ne_empty _ h.symm)
    (fun _ h ↦ Finset.singleton_ne_empty _ h.symm)
    fun _ _ h ↦ Finset.insert_ne_empty _ _ h.symm

end ProductAndPartitionWeights

/-! ### CUE logarithmic-derivative integral `J` and combinatorial expansion `J*` -/

section IntegralsAndExpansion

/-- The CUE logarithmic-derivative ratio integral
$$J_N(A; B) = \int_{U(N)} \prod_{\alpha \in A} \Bigl(-e^{-\alpha}\frac{P_U'(e^{-\alpha})}
{P_U(e^{-\alpha})}\Bigr) \prod_{\beta \in B} \Bigl(-e^{-\beta}\frac{P_{U^*}'(e^{-\beta})}
{P_{U^*}(e^{-\beta})}\Bigr)\,\mathrm{d}U$$
with respect to the normalized Haar probability measure on `Matrix.unitaryGroup (Fin N) ℂ`. -/
noncomputable def conreySnaithJ (N : ℕ) (A B : Finset ℂ) : ℂ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
    (∏ α ∈ A, (-Complex.exp (-α)) * unitaryLogDeriv U (Complex.exp (-α))) *
      (∏ β ∈ B, (-Complex.exp (-β)) * unitaryLogDeriv (star U) (Complex.exp (-β)))
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithJ`. -/
theorem conreySnaithJ_def (N : ℕ) (A B : Finset ℂ) :
    conreySnaithJ N A B =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (∏ α ∈ A, (-Complex.exp (-α)) * unitaryLogDeriv U (Complex.exp (-α))) *
          (∏ β ∈ B, (-Complex.exp (-β)) * unitaryLogDeriv (star U) (Complex.exp (-β)))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := (rfl)

@[simp, grind =]
theorem conreySnaithJ_empty (N : ℕ) : conreySnaithJ N ∅ ∅ = 1 := by
  rw [conreySnaithJ_def]
  simp

private theorem continuous_unitaryStar (N : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ star U) :=
  Continuous.subtype_mk continuous_subtype_val.star _

private theorem isClassFunction_conreySnaithIntegrand (N : ℕ) (A B : Finset ℂ) :
    TauCeti.IsClassFunction (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (∏ α ∈ A, (-Complex.exp (-α)) * unitaryLogDeriv U (Complex.exp (-α))) *
        (∏ β ∈ B, (-Complex.exp (-β)) * unitaryLogDeriv (star U) (Complex.exp (-β)))) :=
  TauCeti.isClassFunction_iff.mpr fun U V ↦ by
    have hU : ∀ α : ℂ, unitaryLogDeriv (V * U * V⁻¹) (Complex.exp (-α)) =
        unitaryLogDeriv U (Complex.exp (-α)) := fun α ↦
      TauCeti.isClassFunction_iff.mp
        (isClassFunction_unitaryLogDeriv (N := N) (Complex.exp (-α))) U V
    have hstar_inv : ∀ W : Matrix.unitaryGroup (Fin N) ℂ, star W = W⁻¹ := fun W ↦
      mul_right_cancel (b := W) <| by
        rw [inv_mul_cancel]
        exact Subtype.ext (Matrix.UnitaryGroup.star_mul_self W)
    have hstar : star (V * U * V⁻¹) = V * star U * V⁻¹ := by
      have hV1 : star V⁻¹ = V := by rw [← hstar_inv, star_star]
      rw [star_mul, star_mul, hV1, hstar_inv V, mul_assoc]
    have hUstar : ∀ β : ℂ, unitaryLogDeriv (star (V * U * V⁻¹)) (Complex.exp (-β)) =
        unitaryLogDeriv (star U) (Complex.exp (-β)) := fun β ↦ by
      rw [hstar]
      exact TauCeti.isClassFunction_iff.mp
        (isClassFunction_unitaryLogDeriv (N := N) (Complex.exp (-β))) (star U) V
    simp_rw [hU, hUstar]

private theorem continuous_conreySnaithIntegrand (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (∏ α ∈ A, (-Complex.exp (-α)) * unitaryLogDeriv U (Complex.exp (-α))) *
        (∏ β ∈ B, (-Complex.exp (-β)) * unitaryLogDeriv (star U) (Complex.exp (-β)))) := by
  refine (continuous_finsetProd A fun α hα ↦ ?_).mul (continuous_finsetProd B fun β hβ ↦ ?_)
  · have hnorm : ‖Complex.exp (-α)‖ ≠ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hA α hα))).ne
    exact continuous_const.mul (continuous_unitaryLogDeriv_of_norm_ne_one hnorm)
  · have hnorm : ‖Complex.exp (-β)‖ ≠ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hB β hβ))).ne
    exact continuous_const.mul
      ((continuous_unitaryLogDeriv_of_norm_ne_one hnorm).comp (continuous_unitaryStar N))

/-- Weyl-measure integration formula for `ProbabilityTheory.conreySnaithJ` when `A` and `B` lie
in the open right half-plane. -/
theorem conreySnaithJ_eq_integral_unitaryWeylMeasure (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re) :
    conreySnaithJ N A B =
      ∫ θ : Fin N → ℝ,
        (∏ α ∈ A, (-Complex.exp (-α)) *
          unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) (Complex.exp (-α))) *
          (∏ β ∈ B, (-Complex.exp (-β)) *
            unitaryLogDeriv (star (TauCeti.unitaryTorusDiag N θ)) (Complex.exp (-β)))
        ∂(TauCeti.unitaryWeylMeasure N) := by
  rw [conreySnaithJ_def]
  exact TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous
    (continuous_conreySnaithIntegrand N A B hA hB)
    (isClassFunction_conreySnaithIntegrand N A B)

/-- The Conrey--Snaith combinatorial sum $J_N^*(A; B)$ over equicardinal subsets $S \subseteq A$,
$T \subseteq B$ and set partitions of $(A \setminus S) \sqcup (B \setminus T)$ into blocks of
size at most $2$. -/
noncomputable def conreySnaithJStar (N : ℕ) (A B : Finset ℂ) : ℂ := by
  classical
  exact
    ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      if S.card = T.card then
        Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
          ((conreySnaithZProd S T *
              conreySnaithZProd (S.image Neg.neg) (T.image Neg.neg)) /
            (conreySnaithZProdOffDiag S * conreySnaithZProdOffDiag T)) *
          ∑ P : Finpartition ((A \ S).image Sum.inl ∪ (B \ T).image Sum.inr),
            if ∀ W ∈ P.parts, W.card ≤ 2 then
              ∏ W ∈ P.parts, conreySnaithH S T W
            else 0
      else 0

/-- Definitional unfolding of `ProbabilityTheory.conreySnaithJStar`. -/
theorem conreySnaithJStar_def (N : ℕ) (A B : Finset ℂ) :
    conreySnaithJStar N A B = by
      classical
      exact
        ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
          if S.card = T.card then
            Complex.exp (-(N : ℂ) * ((∑ α ∈ S, α) + (∑ β ∈ T, β))) *
              ((conreySnaithZProd S T *
                  conreySnaithZProd (S.image Neg.neg) (T.image Neg.neg)) /
                (conreySnaithZProdOffDiag S * conreySnaithZProdOffDiag T)) *
              ∑ P : Finpartition ((A \ S).image Sum.inl ∪ (B \ T).image Sum.inr),
                if ∀ W ∈ P.parts, W.card ≤ 2 then
                  ∏ W ∈ P.parts, conreySnaithH S T W
                else 0
          else 0 := (rfl)

end IntegralsAndExpansion

/-! ### Conrey--Snaith ratios formula and Weyl-measure corollary -/

section RatiosTheorem

open PaperLib.ProbabilityTheory

private theorem star_unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) :
    star (TauCeti.unitaryTorusDiag N θ) = TauCeti.unitaryTorusDiag N (fun j ↦ -(θ j)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [TauCeti.coe_unitaryTorusDiag, ← Complex.exp_conj]
  · simp [TauCeti.coe_unitaryTorusDiag, h, Ne.symm h]

private theorem neg_exp_mul_unitaryLogDeriv_torus {N : ℕ} (θ : Fin N → ℝ)
    {α : ℂ} (hα : 0 < α.re) :
    (-Complex.exp (-α)) * unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) (Complex.exp (-α)) =
      ∑ j : Fin N, cueShiftFun (Sum.inl α) (θ j) := by
  have hnorm : ‖Complex.exp (-α)‖ < 1 := norm_exp_neg_lt_one hα
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one θ hnorm.ne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cueShiftFun_inl]
  have he : Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ j : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hden1 : Complex.exp (-α) - Complex.exp (Complex.I * (θ j : ℂ)) ≠ 0 := fun h0 ↦
    hnorm.ne <| by simpa [Complex.norm_exp_I_mul_ofReal] using congrArg norm (sub_eq_zero.mp h0)
  have hden2 : 1 - Complex.exp (-α) * Complex.exp (-Complex.I * (θ j : ℂ)) ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, show -Complex.I * (θ j : ℂ) = ((-(θ j) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn
    exact hnorm.ne hn
  rw [← div_eq_mul_inv, div_eq_div_iff hden1 hden2]
  linear_combination (Complex.exp (-α)) * he

/-- **Conrey--Snaith ratios formula for CUE logarithmic derivatives** (Conrey & Snaith (2008),
*Correlations of eigenvalues and Riemann zeros*, Commun. Number Theory Phys. 2(3), 477--536,
Theorem 2.2): for every $N \in \mathbb{N}$ and finite sets $A, B \subset \mathbb{C}$ in the open
right half-plane whose shifts have pairwise distinct exponentials $e^{-\alpha}$ and $e^{-\beta}$,
$J_N(A; B) = J_N^*(A; B)$. Proved under standard Lean axioms. -/
theorem conreySnaith_unitaryLogDeriv_ratios
    (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂)) :
    conreySnaithJ N A B = conreySnaithJStar N A B := by
  rw [conreySnaithJ_eq_integral_unitaryWeylMeasure N A B hA hB]
  let S_all : Finset (ℂ ⊕ ℂ) := A.image Sum.inl ∪ B.image Sum.inr
  have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, h2⟩
      exact Sum.inl_ne_inr h2.symm
  have hint :
      (∫ θ : Fin N → ℝ,
          (∏ α ∈ A, (-Complex.exp (-α)) *
            unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) (Complex.exp (-α))) *
          (∏ β ∈ B, (-Complex.exp (-β)) *
            unitaryLogDeriv (star (TauCeti.unitaryTorusDiag N θ)) (Complex.exp (-β)))
          ∂(TauCeti.unitaryWeylMeasure N)) =
        ∫ θ : Fin N → ℝ, (∏ x ∈ S_all, ∑ j : Fin N, cueShiftFun x (θ j))
          ∂(TauCeti.unitaryWeylMeasure N) := by
    congr 1; ext θ
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    refine congr_arg₂ (· * ·)
      (Finset.prod_congr rfl fun α hα ↦ neg_exp_mul_unitaryLogDeriv_torus θ (hA α hα))
      (Finset.prod_congr rfl fun β hβ ↦ ?_)
    rw [star_unitaryTorusDiag, neg_exp_mul_unitaryLogDeriv_torus _ (hB β hβ)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [cueShiftFun_inl, cueShiftFun_inr]; congr 2 <;> congr 1 <;> push_cast <;> ring
  rw [hint,
    det_one_add_subsetAlgebra_integral N Subset.rfl (fun _ hx ↦ continuous_cueShiftFun hA hB hx),
    one_add_toeplitzDeviationMatrix,
    show (toeplitzSubsetMatrix N S_all cueShiftFun).det =
      (Matrix.of fun r s : Fin N ↦ subsetFourierCoeff _ (cueSym A B) ((r : ℤ) - (s : ℤ))).det by
        rw [matrix_subsetFourierCoeff_cueSym_eq_transpose_toeplitzSubsetMatrix,
          Matrix.det_transpose],
    det_toeplitz_cueSym_eq_szego_mul_det_one_sub_hankel N A B hA hB hA_exp hB_exp,
    cueSzegoLimit_def, cueSzegoLog_def, cueHankelLeft_def, cueHankelRight_def,
    eval_szego_mul_det_one_sub_cueHankel N A B hA hB hA_exp hB_exp conreySnaithH
      (fun S T α ↦ by simp only [conreySnaithH_inl, conreySnaithZLogDeriv_def])
      (fun S T β ↦ by simp only [conreySnaithH_inr, conreySnaithZLogDeriv_def])
      (fun S T α β ↦ by simp only [conreySnaithH_pair, conreySnaithZLogDerivDeriv_def])
      (fun S T W h1 h2 h3 ↦ conreySnaithH_eq_zero S T h1 h2 h3),
    conreySnaithJStar_def]
  simp only [conreySnaithZProd_def, conreySnaithZProdOffDiag_def, conreySnaithZ_def]

/-- Weyl-measure formulation of `ProbabilityTheory.conreySnaith_unitaryLogDeriv_ratios`. -/
theorem conreySnaith_unitaryLogDeriv_ratios_weyl
    (N : ℕ) (A B : Finset ℂ)
    (hA : ∀ α ∈ A, 0 < α.re) (hB : ∀ β ∈ B, 0 < β.re)
    (hA_exp : ∀ α₁ ∈ A, ∀ α₂ ∈ A, α₁ ≠ α₂ → Complex.exp (-α₁) ≠ Complex.exp (-α₂))
    (hB_exp : ∀ β₁ ∈ B, ∀ β₂ ∈ B, β₁ ≠ β₂ → Complex.exp (-β₁) ≠ Complex.exp (-β₂)) :
    ∫ θ : Fin N → ℝ,
        (∏ α ∈ A, (-Complex.exp (-α)) *
          unitaryLogDeriv (TauCeti.unitaryTorusDiag N θ) (Complex.exp (-α))) *
          (∏ β ∈ B, (-Complex.exp (-β)) *
            unitaryLogDeriv (star (TauCeti.unitaryTorusDiag N θ)) (Complex.exp (-β)))
        ∂(TauCeti.unitaryWeylMeasure N) =
      conreySnaithJStar N A B := by
  rw [← conreySnaithJ_eq_integral_unitaryWeylMeasure N A B hA hB]
  exact conreySnaith_unitaryLogDeriv_ratios N A B hA hB hA_exp hB_exp

end RatiosTheorem

/-! ### Unconditional base cases (`N = 0` and `N = 1`) and sharpness counterexamples -/

section BaseCasesAndSharpness

private theorem sum_finpartition_congr {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hXY : X = Y) (f : Finset (Finset α) → ℂ) :
    (∑ P : Finpartition X, f P.parts) = ∑ P : Finpartition Y, f P.parts := by
  subst hXY
  rfl

private theorem sum_finpartition_pair_empty (α β : ℂ) :
    ∑ P : Finpartition ({Sum.inl α, Sum.inr β} : Finset (ℂ ⊕ ℂ)),
      (if ∀ W ∈ P.parts, W.card ≤ 2 then ∏ W ∈ P.parts, conreySnaithH ∅ ∅ W else 0) =
      conreySnaithZLogDerivDeriv (α + β) := by
  classical
  let s : Finset (ℂ ⊕ ℂ) := {Sum.inl α, Sum.inr β}
  have hs_ne : s ≠ ∅ := by simp [s]
  have htop : (⊤ : Finpartition s).parts = {s} := by
    change (if h : s = ⊥ then (Finpartition.empty _).copy h.symm else
      Finpartition.indiscrete h).parts = {s}
    split_ifs with h
    · exact (hs_ne h).elim
    · rfl
  rw [Finset.sum_eq_single (⊤ : Finpartition s)]
  · have hcard : ∀ W ∈ (⊤ : Finpartition s).parts, W.card ≤ 2 := by
      intro W hW
      rw [htop, Finset.mem_singleton] at hW
      subst hW
      exact Finset.card_le_two
    split_ifs
    · rw [htop, Finset.prod_singleton]
      exact conreySnaithH_pair ∅ ∅ α β
    · contradiction
  · intro P _ hPne
    split_ifs with hcard
    · obtain ⟨W, hW⟩ := P.parts_nonempty hs_ne
      have hW_sub : W ⊆ s := P.le hW
      have hW_ne_empty : W ≠ ∅ := P.ne_bot hW
      have hW_ne_s : W ≠ s := by
        intro hEq
        apply hPne
        apply le_antisymm le_top
        intro Q hQ
        rw [htop, Finset.mem_singleton] at hQ
        subst hQ
        exact ⟨W, hW, hEq.symm.subset⟩
      have hW_sing : W = {Sum.inl α} ∨ W = {Sum.inr β} := by
        have hmem := Finset.nonempty_iff_ne_empty.mpr hW_ne_empty
        by_cases ha : Sum.inl α ∈ W
        · by_cases hb : Sum.inr β ∈ W
          · exfalso; apply hW_ne_s
            apply Finset.Subset.antisymm hW_sub
            intro x hx
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · left; ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
            rcases Finset.mem_insert.mp (hW_sub hx) with rfl | hx2
            · rfl
            · rw [Finset.mem_singleton] at hx2; exact (hb (hx2 ▸ hx)).elim
        · right; ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
          · rcases Finset.mem_insert.mp (hW_sub hx) with hxa | hxb
            · exact (ha (hxa ▸ hx)).elim
            · exact Finset.mem_singleton.mp hxb
          · obtain ⟨y, hy⟩ := hmem
            rcases Finset.mem_insert.mp (hW_sub hy) with hya | hyb
            · exact (ha (hya ▸ hy)).elim
            · rw [Finset.mem_singleton] at hyb
              exact hx ▸ hyb ▸ hy
      have hH0 : conreySnaithH ∅ ∅ W = 0 := by
        rcases hW_sing with rfl | rfl
        · rw [conreySnaithH_inl, Finset.sum_empty, Finset.sum_empty, sub_self]
        · rw [conreySnaithH_inr, Finset.sum_empty, Finset.sum_empty, sub_self]
      exact Finset.prod_eq_zero hW hH0
    · rfl
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem sum_finpartition_empty_eq_one (α β : ℂ) :
    ∑ P : Finpartition (∅ : Finset (ℂ ⊕ ℂ)),
      (if ∀ W ∈ P.parts, W.card ≤ 2 then ∏ W ∈ P.parts, conreySnaithH {α} {β} W else 0) = 1 := by
  classical
  let P0 : Finpartition (∅ : Finset (ℂ ⊕ ℂ)) :=
    (Finpartition.empty (Finset (ℂ ⊕ ℂ))).copy rfl
  have hP0 : P0.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  rw [Finset.sum_eq_single P0]
  · simp [hP0]
  · intro P _ hPne
    exfalso
    apply hPne
    ext W
    simp [hP0, P.parts_eq_empty_iff.mpr rfl]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Exact evaluation of `ProbabilityTheory.conreySnaithJStar` on singleton sets `{α}` and `{β}`
for every `N : ℕ`. -/
theorem conreySnaithJStar_singleton (N : ℕ) (α β : ℂ) :
    conreySnaithJStar N {α} {β} =
      conreySnaithZLogDerivDeriv (α + β) +
        Complex.exp (-(N : ℂ) * (α + β)) *
          (conreySnaithZ (α + β) * conreySnaithZ (-(α + β))) := by
  classical
  rw [conreySnaithJStar_def]
  have hpowA : ({α} : Finset ℂ).powerset = {∅, {α}} := by
    ext S; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  have hpowB : ({β} : Finset ℂ).powerset = {∅, {β}} := by
    ext T; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  have hneA : (∅ : Finset ℂ) ≠ {α} := (Finset.singleton_nonempty α).ne_empty.symm
  have hneB : (∅ : Finset ℂ) ≠ {β} := (Finset.singleton_nonempty β).ne_empty.symm
  rw [hpowA, hpowB, Finset.sum_pair hneA, Finset.sum_pair hneB, Finset.sum_pair hneB]
  have himgA : ({α} : Finset ℂ).image Neg.neg = {-α} := Finset.image_singleton _ _
  have himgB : ({β} : Finset ℂ).image Neg.neg = {-β} := Finset.image_singleton _ _
  have hset0 : (({α} : Finset ℂ) \ ∅).image Sum.inl ∪ (({β} : Finset ℂ) \ ∅).image Sum.inr =
      {Sum.inl α, Sum.inr β} := by simp
  have hset1 : (({α} : Finset ℂ) \ {α}).image Sum.inl ∪ (({β} : Finset ℂ) \ {β}).image Sum.inr =
      ∅ := by simp
  simp only [Finset.card_empty, Finset.card_singleton, ↓reduceIte,
    Finset.sum_empty, add_zero, mul_zero, Complex.exp_zero, one_mul,
    conreySnaithZProd_empty_left, conreySnaithZProdOffDiag_empty, div_one,
    Finset.image_empty, Finset.sum_singleton, conreySnaithZProd_singleton,
    conreySnaithZProdOffDiag_singleton, mul_one, zero_add, Nat.reduceEqDiff, himgA, himgB]
  rw [sum_finpartition_congr hset0 (fun parts ↦ if ∀ W ∈ parts, W.card ≤ 2 then
      ∏ W ∈ parts, conreySnaithH ∅ ∅ W else 0),
    sum_finpartition_congr hset1 (fun parts ↦ if ∀ W ∈ parts, W.card ≤ 2 then
      ∏ W ∈ parts, conreySnaithH {α} {β} W else 0),
    show -α + -β = -(α + β) by ring, sum_finpartition_pair_empty α β,
    sum_finpartition_empty_eq_one α β, mul_one]

/-- **Base case `N = 0` under standard Lean axioms**: for `α, β` in the open right half-plane,
`conreySnaithJ 0 {α} {β} = conreySnaithJStar 0 {α} {β}` (`= 0`). -/
theorem conreySnaithJ_eq_conreySnaithJStar_zero (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    conreySnaithJ 0 {α} {β} = conreySnaithJStar 0 {α} {β} := by
  have hJ0 : conreySnaithJ 0 {α} {β} = 0 := by
    rw [conreySnaithJ_def]
    have hlog0 : ∀ U : Matrix.unitaryGroup (Fin 0) ℂ, ∀ z : ℂ, unitaryLogDeriv U z = 0 := by
      intro U z
      rw [unitaryLogDeriv_def]
      have hchar : unitaryCharPoly U = 1 := by
        rw [unitaryCharPoly_def]
        exact Matrix.charpoly_isEmpty
      rw [hchar, Polynomial.derivative_one, Polynomial.eval_zero, zero_div]
    simp [hlog0]
  have hJStar0 : conreySnaithJStar 0 {α} {β} = 0 := by
    rw [conreySnaithJStar_singleton]
    simp only [CharP.cast_eq_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    exact conreySnaithZLogDerivDeriv_add_conreySnaithZ_mul_neg (α + β)
      (one_sub_exp_neg_ne_zero_of_re_pos (add_pos hα hβ))
  rw [hJ0, hJStar0]

private theorem star_unitaryTorusDiag_one (θ : ℝ) :
    star (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) = TauCeti.unitaryTorusDiag 1 fun _ ↦ -θ := by
  ext i j
  fin_cases i; fin_cases j
  simp [TauCeti.coe_unitaryTorusDiag, ← Complex.exp_conj]

private theorem unitaryLogDeriv_torus_one (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) z =
      (z - Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
  rw [unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one _ hz.ne, Fin.sum_univ_one]

private theorem circleAverage_one_sub_inv {c : ℂ} (hc : ‖c‖ < 1) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - c * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      1 := by
  let f : ℂ → ℂ := fun w ↦ (1 - c * w)⁻¹
  have hf : DifferentiableOn ℂ f (Metric.closedBall 0 1) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hcw : ‖c * w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg c) hw_norm).trans_lt hc
    have hne : 1 - c * w ≠ 0 := sub_ne_zero.mpr fun h ↦ hcw.ne (by rw [← h, norm_one])
    exact ((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.const_mul c)).inv hne |>.differentiableWithinAt
  have havg := Complex.circleAverage_eq_of_differentiableOn one_pos hf
  simpa [f] using havg

private theorem circleAverage_pow_div_one_sub {c : ℂ} (hc : ‖c‖ < 1) (k : ℕ) (hk : 0 < k) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * (θ : ℂ)) ^ k) /
            (1 - c * Complex.exp (Complex.I * (θ : ℂ))) ^ k =
      0 := by
  let f : ℂ → ℂ := fun w ↦ w ^ k / (1 - c * w) ^ k
  have hf : DifferentiableOn ℂ f (Metric.closedBall 0 1) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hcw : ‖c * w‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg c) hw_norm).trans_lt hc
    have hne : 1 - c * w ≠ 0 := sub_ne_zero.mpr fun h ↦ hcw.ne (by rw [← h, norm_one])
    have hid : DifferentiableAt ℂ (fun z : ℂ ↦ z) w := differentiableAt_id
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - c * z) w :=
      (differentiableAt_const (1 : ℂ)).fun_sub (hid.const_mul c)
    exact ((hid.pow k).fun_div (hden.pow k) (pow_ne_zero k hne)).differentiableWithinAt
  have havg := Complex.circleAverage_eq_of_differentiableOn one_pos hf
  have hf0 : f 0 = 0 := by simp [f, hk.ne']
  simpa [f, hf0] using havg

private theorem circleAverage_sub_exp_inv_pow {c : ℂ} (hc : ‖c‖ < 1) (k : ℕ) (hk : 0 < k) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * (θ : ℂ)) - c) ^ k)⁻¹ =
      0 := by
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Complex.exp (Complex.I * (θ : ℂ)) - c) ^ k)⁻¹ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * (θ : ℂ)) ^ k) /
          (1 - c * Complex.exp (Complex.I * (θ : ℂ))) ^ k := by
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) - c) ^ k)⁻¹ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) - c) ^ k)⁻¹ := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
        (fun θ : ℝ ↦ ((Complex.exp (Complex.I * (θ : ℂ)) - c) ^ k)⁻¹) (2 * Real.pi)
      simpa [sub_self, sub_zero] using h.symm
    rw [hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp_neg : Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
      rw [show Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ) =
          -(Complex.I * (θ : ℂ)) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_neg]
    have hne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hexp_neg,
      show (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ - c =
        (1 - c * Complex.exp (Complex.I * (θ : ℂ))) / Complex.exp (Complex.I * (θ : ℂ)) by
        field_simp,
      div_pow, inv_div]
  rw [heq]
  exact circleAverage_pow_div_one_sub hc k hk

/-- Exact closed-form evaluation of `ProbabilityTheory.conreySnaithJ` at `N = 1` on singletons
`{α}` and `{β}` with `0 < α.re`, `0 < β.re`. -/
theorem conreySnaithJ_one_singleton_eq (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    conreySnaithJ 1 {α} {β} = Complex.exp (-(α + β)) / (1 - Complex.exp (-(α + β))) := by
  set u : ℂ := Complex.exp (-α)
  set v : ℂ := Complex.exp (-β)
  have hu : ‖u‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hv : ‖v‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
  have huv_ne : 1 - u * v ≠ 0 := by
    have h : ‖u * v‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) hu.le
        _ < 1 := hv
    exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin 1) ℂ ↦
      ((-u) * unitaryLogDeriv U u) * ((-v) * unitaryLogDeriv (star U) v) := by
    simpa [u, v] using continuous_conreySnaithIntegrand 1 {α} {β}
      (fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hα)
      (fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hβ)
  rw [conreySnaithJ_def]
  simp_rw [Finset.prod_singleton]
  change ∫ U : Matrix.unitaryGroup (Fin 1) ℂ,
    ((-u) * unitaryLogDeriv U u) * ((-v) * unitaryLogDeriv (star U) v)
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ) = _
  rw [TauCeti.integral_haarProb_unitaryGroup_one_of_continuous hcont]
  have hpt : ∀ θ : ℝ,
      ((-u) * unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) u) *
          ((-v) * unitaryLogDeriv (star (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ)) v) =
        (u * v / (1 - u * v)) *
          (u * (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹ +
            (1 - v * Complex.exp (Complex.I * (θ : ℂ)))⁻¹) := by
    intro θ
    rw [star_unitaryTorusDiag_one, unitaryLogDeriv_torus_one θ hu,
      unitaryLogDeriv_torus_one (-θ) hv]
    have hzu : Complex.exp (Complex.I * (θ : ℂ)) - u ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, Complex.norm_exp_I_mul_ofReal])
    have hzv : 1 - v * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
      have h : ‖v * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hv
      exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
    have hzv_comm : 1 - Complex.exp (Complex.I * (θ : ℂ)) * v ≠ 0 := by
      rwa [mul_comm]
    have hzv' : v * Complex.exp (Complex.I * (θ : ℂ)) - 1 ≠ 0 :=
      fun h ↦ hzv (by linear_combination -h)
    have hexp_neg : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
    have hzeq : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [hexp_neg]
    have h1 : (-u) * (u - Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        u / (Complex.exp (Complex.I * (θ : ℂ)) - u) := by
      rw [show u - Complex.exp (Complex.I * (θ : ℂ)) =
          -(Complex.exp (Complex.I * (θ : ℂ)) - u) by ring,
        inv_neg, div_eq_mul_inv]
      ring
    have h2 : (-v) * (v - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹)⁻¹ =
        (v * Complex.exp (Complex.I * (θ : ℂ))) /
          (1 - v * Complex.exp (Complex.I * (θ : ℂ))) := by
      have hden : v - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
          (v * Complex.exp (Complex.I * (θ : ℂ)) - 1) / Complex.exp (Complex.I * (θ : ℂ)) := by
        field_simp [hzeq]
      rw [hden, inv_div]
      field_simp [hzv, hzv_comm, hzv']
      ring
    rw [h1, h2]
    field_simp [hzu, hzv, hzv_comm, huv_ne]
    ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ u * (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ ?_ fun θ ↦ ?_)
    · fun_prop
    · exact sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, Complex.norm_exp_I_mul_ofReal])
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 - v * Complex.exp (Complex.I * (θ : ℂ)))⁻¹) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ ?_ fun θ ↦ ?_
    · fun_prop
    · have h : ‖v * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hv
      exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have havg1 := circleAverage_sub_exp_inv_pow hu 1 one_pos
  have havg2 := circleAverage_one_sub_inv hv
  simp only [pow_one] at havg1
  have hpiC : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hi1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹ = 0 := by
    have h := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) havg1
    push_cast at h
    rwa [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, mul_zero] at h
  have hi2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - v * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = 2 * (Real.pi : ℂ) := by
    have h := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) havg2
    push_cast at h
    rwa [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, mul_one] at h
  rw [hi1, hi2, mul_zero, zero_add]
  have huv_exp : u * v = Complex.exp (-(α + β)) := by
    simp only [u, v, ← Complex.exp_add]; congr 1; ring
  rw [← huv_exp]
  field_simp [hpiC, huv_ne]

/-- Geometric-series representation $\sum_{k=1}^{\infty} e^{-k(\alpha + \beta)}$ of
`ProbabilityTheory.conreySnaithJ 1 {α} {β}` for `0 < α.re`, `0 < β.re`. -/
theorem conreySnaithJ_one_singleton_eq_tsum (α β : ℂ) (hα : 0 < α.re) (hβ : 0 < β.re) :
    conreySnaithJ 1 {α} {β} = ∑' k : ℕ, Complex.exp (-((k + 1 : ℕ) : ℂ) * (α + β)) := by
  rw [conreySnaithJ_one_singleton_eq α β hα hβ]
  set r : ℂ := Complex.exp (-(α + β)) with hr
  have hr_norm : ‖r‖ < 1 := by
    rw [hr, Complex.norm_exp, Complex.neg_re, Complex.add_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left r
  rw [div_eq_mul_inv, ← hgeom.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← pow_succ', hr, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- **Base case `N = 1` on singletons under standard Lean axioms**: for `α, β` in the open
right half-plane, `conreySnaithJ 1 {α} {β} = conreySnaithJStar 1 {α} {β}`. -/
theorem conreySnaithJ_eq_conreySnaithJStar_one_singleton (α β : ℂ)
    (hα : 0 < α.re) (hβ : 0 < β.re) :
    conreySnaithJ 1 {α} {β} = conreySnaithJStar 1 {α} {β} := by
  rw [conreySnaithJ_one_singleton_eq α β hα hβ, conreySnaithJStar_singleton]
  have hx : 1 - Complex.exp (-(α + β)) ≠ 0 :=
    one_sub_exp_neg_ne_zero_of_re_pos (add_pos hα hβ)
  have hx_neg : 1 - Complex.exp (α + β) ≠ 0 := by
    simpa [neg_neg] using one_sub_exp_neg_ne_zero_of_re_neg (x := -(α + β)) (by simp; linarith)
  rw [conreySnaithZLogDerivDeriv_def, conreySnaithZ_def, conreySnaithZ_def, neg_neg,
    Nat.cast_one, neg_one_mul]
  have hexp : Complex.exp (-(α + β)) * Complex.exp (α + β) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp [hx, hx_neg]
  linear_combination hexp

/-- **Sharpness counterexample 1 (distinct-exponential hypothesis)**: for `N = 1`,
`A = {1, 1 + 2πi}`, and `B = {1}` (where `0 < α.re` holds on `A` and `B` but `exp (-α)` collides
on `A`), `conreySnaithJ 1 A B ≠ conreySnaithJStar 1 A B`. -/
theorem conreySnaith_ratios_ne_of_exp_collision :
    conreySnaithJ 1 {1, 1 + 2 * Real.pi * Complex.I} {1} ≠
      conreySnaithJStar 1 {1, 1 + 2 * Real.pi * Complex.I} {1} := by
  classical
  let α₁ : ℂ := 1
  let α₂ : ℂ := 1 + 2 * Real.pi * Complex.I
  have hα_ne : α₁ ≠ α₂ := by
    intro h
    have him := congrArg Complex.im h
    simp [α₁, α₂, Real.pi_ne_zero] at him
  have hexp_eq : Complex.exp (-α₂) = Complex.exp (-α₁) := by
    simp only [α₁, α₂, neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  set u : ℂ := Complex.exp (-1 : ℂ)
  have hu : ‖u‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff]
  have hu2_ne : 1 - u ^ 2 ≠ 0 := by
    have h : ‖u ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu two_ne_zero
    exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
  have hJ : conreySnaithJ 1 {α₁, α₂} {1} = u ^ 4 / (1 - u ^ 2) ^ 2 := by
    have hcont : Continuous fun U : Matrix.unitaryGroup (Fin 1) ℂ ↦
        (∏ α ∈ ({α₁, α₂} : Finset ℂ), (-Complex.exp (-α)) *
          unitaryLogDeriv U (Complex.exp (-α))) *
          ((-u) * unitaryLogDeriv (star U) u) := by
      have hA : ∀ α ∈ ({α₁, α₂} : Finset ℂ), 0 < α.re := by
        intro α hα
        simp only [Finset.mem_insert, Finset.mem_singleton] at hα
        rcases hα with rfl | rfl <;> simp [α₁, α₂]
      simpa [u] using continuous_conreySnaithIntegrand 1 {α₁, α₂} {1} hA
        (fun y hy ↦ by simp [Finset.mem_singleton.mp hy])
    rw [conreySnaithJ_def]
    simp only [Finset.prod_singleton]
    change ∫ U : Matrix.unitaryGroup (Fin 1) ℂ,
      (∏ α ∈ ({α₁, α₂} : Finset ℂ), (-Complex.exp (-α)) *
        unitaryLogDeriv U (Complex.exp (-α))) *
        ((-u) * unitaryLogDeriv (star U) u)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ) = _
    rw [TauCeti.integral_haarProb_unitaryGroup_one_of_continuous hcont]
    have hpt : ∀ θ : ℝ,
        (∏ α ∈ ({α₁, α₂} : Finset ℂ),
          (-Complex.exp (-α)) *
            unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) (Complex.exp (-α))) *
          ((-u) * unitaryLogDeriv (star (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ)) u) =
          (u ^ 4 / (1 - u ^ 2)) * ((Complex.exp (Complex.I * (θ : ℂ)) - u) ^ 2)⁻¹ +
            (u ^ 3 / (1 - u ^ 2) ^ 2) * (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹ +
            (u ^ 4 / (1 - u ^ 2) ^ 2) * (1 - u * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
      intro θ
      rw [Finset.prod_pair hα_ne, hexp_eq]
      change ((-u) * unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) u) *
          ((-u) * unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) u) *
          ((-u) * unitaryLogDeriv (star (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ)) u) = _
      rw [star_unitaryTorusDiag_one, unitaryLogDeriv_torus_one θ hu,
        unitaryLogDeriv_torus_one (-θ) hu]
      have hzu : Complex.exp (Complex.I * (θ : ℂ)) - u ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, Complex.norm_exp_I_mul_ofReal])
      have hzv : 1 - u * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
        have h : ‖u * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hu
        exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
      have hzv_comm : 1 - Complex.exp (Complex.I * (θ : ℂ)) * u ≠ 0 := by
        rwa [mul_comm]
      have hzv' : u * Complex.exp (Complex.I * (θ : ℂ)) - 1 ≠ 0 :=
        fun h ↦ hzv (by linear_combination -h)
      have hexp_neg : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
      have hzeq : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      rw [hexp_neg]
      have h1 : (-u) * (u - Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
          u / (Complex.exp (Complex.I * (θ : ℂ)) - u) := by
        rw [show u - Complex.exp (Complex.I * (θ : ℂ)) =
            -(Complex.exp (Complex.I * (θ : ℂ)) - u) by ring,
          inv_neg, div_eq_mul_inv]
        ring
      have h2 : (-u) * (u - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹)⁻¹ =
          (u * Complex.exp (Complex.I * (θ : ℂ))) /
            (1 - u * Complex.exp (Complex.I * (θ : ℂ))) := by
        have hden : u - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
            (u * Complex.exp (Complex.I * (θ : ℂ)) - 1) / Complex.exp (Complex.I * (θ : ℂ)) := by
          field_simp [hzeq]
        rw [hden, inv_div]
        field_simp [hzv, hzv_comm, hzv']
        ring
      rw [h1, h2]
      field_simp [hzu, hzv, hzv_comm, hu2_ne]
      ring
    simp_rw [hpt]
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦
        (u ^ 4 / (1 - u ^ 2)) * ((Complex.exp (Complex.I * (θ : ℂ)) - u) ^ 2)⁻¹)
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Continuous.inv₀ ?_ fun θ ↦ ?_)
      · fun_prop
      · exact pow_ne_zero 2
          (sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, Complex.norm_exp_I_mul_ofReal]))
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦
        (u ^ 3 / (1 - u ^ 2) ^ 2) * (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹)
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Continuous.inv₀ ?_ fun θ ↦ ?_)
      · fun_prop
      · exact sub_ne_zero.mpr fun h ↦ hu.ne (by rw [← h, Complex.norm_exp_I_mul_ofReal])
    have hint3 : IntervalIntegrable (fun θ : ℝ ↦
        (u ^ 4 / (1 - u ^ 2) ^ 2) * (1 - u * Complex.exp (Complex.I * (θ : ℂ)))⁻¹)
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (Continuous.inv₀ ?_ fun θ ↦ ?_)
      · fun_prop
      · have h : ‖u * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]; exact hu
        exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have havg1 := circleAverage_sub_exp_inv_pow hu 1 one_pos
    have havg2 := circleAverage_sub_exp_inv_pow hu 2 two_pos
    have havg3 := circleAverage_one_sub_inv hu
    simp only [pow_one] at havg1
    have hpiC : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hi1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (θ : ℂ)) - u)⁻¹ = 0 := by
      have h := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) havg1
      push_cast at h
      rwa [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, mul_zero] at h
    have hi2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.exp (Complex.I * (θ : ℂ)) - u) ^ 2)⁻¹ = 0 := by
      have h := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) havg2
      push_cast at h
      rwa [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, mul_zero] at h
    have hi3 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - u * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = 2 * (Real.pi : ℂ) := by
      have h := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) havg3
      push_cast at h
      rwa [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul, mul_one] at h
    rw [hi2, hi1, hi3, mul_zero, mul_zero, add_zero, zero_add]
    rw [mul_comm (u ^ 4 / (1 - u ^ 2) ^ 2), ← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]
  have hJStar : conreySnaithJStar 1 {α₁, α₂} {1} = -2 * u ^ 6 / (1 - u ^ 2) ^ 3 := by
    rw [conreySnaithJStar_def]
    have hpowA : ({α₁, α₂} : Finset ℂ).powerset = {∅, {α₁}, {α₂}, {α₁, α₂}} := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases h1 : α₁ ∈ S <;> by_cases h2 : α₂ ∈ S
        · right; right; right; ext x
          exact ⟨fun hx ↦ hS hx, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> assumption⟩
        · right; left; ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
          rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
          · rfl
          · exact (h2 (Finset.mem_singleton.mp hx2 ▸ hx)).elim
        · right; right; left; ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h2⟩
          rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
          · exact (h1 hx).elim
          · exact Finset.mem_singleton.mp hx2
        · left; ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases Finset.mem_insert.mp (hS hx) with rfl | hx2
          · exact h1 hx
          · exact h2 (Finset.mem_singleton.mp hx2 ▸ hx)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
        · exact Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Subset.rfl
    have hpowB : ({1} : Finset ℂ).powerset = {∅, {1}} := by
      ext T; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    have hdisj :
        (∅ : Finset ℂ) ∉ ({({α₁} : Finset ℂ), {α₂}, {α₁, α₂}} : Finset (Finset ℂ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact Finset.singleton_ne_empty _ h.symm
      · exact Finset.singleton_ne_empty _ h.symm
      · exact Finset.insert_ne_empty _ _ h.symm
    have hdisj1 :
        ({α₁} : Finset ℂ) ∉ ({({α₂} : Finset ℂ), {α₁, α₂}} : Finset (Finset ℂ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff]
      rintro (h | h)
      · exact hα_ne ((h α₁).mp rfl)
      · exact hα_ne ((h α₂).mpr (Or.inr rfl)).symm
    have hdisj2 : ({α₂} : Finset ℂ) ≠ {α₁, α₂} := by
      intro h
      have hmem : α₁ ∈ ({α₂} : Finset ℂ) := h ▸ Finset.mem_insert_self _ _
      exact hα_ne (Finset.mem_singleton.mp hmem)
    have hBne : (∅ : Finset ℂ) ≠ {1} := (Finset.singleton_nonempty (1 : ℂ)).ne_empty.symm
    rw [hpowA, hpowB, Finset.sum_insert hdisj, Finset.sum_insert hdisj1, Finset.sum_pair hdisj2]
    simp only [Finset.sum_pair hBne, Finset.card_empty, Finset.card_singleton, ↓reduceIte,
      Finset.card_pair hα_ne, Nat.zero_ne_add_one, Nat.reduceEqDiff, add_zero, zero_add]
    have ht0 : ∑ P : Finpartition
        ((({α₁, α₂} : Finset ℂ) \ ∅).image Sum.inl ∪ (({1} : Finset ℂ) \ ∅).image Sum.inr),
        (if ∀ W ∈ P.parts, W.card ≤ 2 then ∏ W ∈ P.parts, conreySnaithH ∅ ∅ W else 0) = 0 := by
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      split_ifs with hcard
      · have hs_card :
            ((({α₁, α₂} : Finset ℂ) \ ∅).image Sum.inl ∪
              (({1} : Finset ℂ) \ ∅).image Sum.inr).card = 3 := by
          rw [Finset.sdiff_empty, Finset.sdiff_empty, Finset.card_union_of_disjoint]
          · rw [Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_pair hα_ne,
              Finset.card_singleton]
          · rw [Finset.disjoint_left]; simp
        have hsum_card := P.sum_card_parts
        rw [hs_card] at hsum_card
        have hex1 : ∃ W ∈ P.parts, W.card = 1 := by
          by_contra hall
          push Not at hall
          have heven : ∀ W ∈ P.parts, W.card = 2 := fun W hW ↦ by
            have hpos := (P.nonempty_of_mem_parts hW).card_pos
            have hle := hcard W hW
            have hne := hall W hW
            omega
          have h2 : ∑ W ∈ P.parts, W.card = 2 * P.parts.card := by
            rw [Finset.sum_congr rfl heven, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        obtain ⟨W, hW, hWc⟩ := hex1
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hWc
        have hH0 : conreySnaithH ∅ ∅ {x} = 0 := by
          rcases x with a | b
          · rw [conreySnaithH_inl, Finset.sum_empty, Finset.sum_empty, sub_self]
          · rw [conreySnaithH_inr, Finset.sum_empty, Finset.sum_empty, sub_self]
        exact Finset.prod_eq_zero hW hH0
      · rfl
    have hsdiff1 : ({α₁, α₂} : Finset ℂ) \ {α₁} = {α₂} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun hx ↦ ⟨Or.inr hx, fun h ↦ hα_ne (h ▸ hx)⟩⟩
      rintro ⟨rfl | rfl, hne⟩
      · exact (hne rfl).elim
      · rfl
    have hsdiff2 : ({α₁, α₂} : Finset ℂ) \ {α₂} = {α₁} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun hx ↦ ⟨Or.inl hx, fun h ↦ hα_ne (hx ▸ h)⟩⟩
      rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact (hne rfl).elim
    have hpart_atom : ∀ (S T : Finset ℂ) (x : ℂ),
        ∑ P : Finpartition ({Sum.inl x} : Finset (ℂ ⊕ ℂ)),
          (if ∀ W ∈ P.parts, W.card ≤ 2 then ∏ W ∈ P.parts, conreySnaithH S T W else 0) =
          conreySnaithH S T {Sum.inl x} := fun S T x ↦ by
      let P0 : Finpartition ({Sum.inl x} : Finset (ℂ ⊕ ℂ)) :=
        Finpartition.indiscrete (Finset.singleton_ne_empty (Sum.inl x))
      rw [Finset.sum_eq_single P0]
      · simp [P0]
      · intro P _ hPne
        exfalso
        apply hPne
        ext W
        simp only [P0, Finpartition.indiscrete_parts, Finset.mem_singleton]
        constructor
        · intro hW
          have hsub : W ⊆ {Sum.inl x} := P.le hW
          have hne : W.Nonempty := P.nonempty_of_mem_parts hW
          exact (Finset.subset_singleton_iff.mp hsub).resolve_left hne.ne_empty
        · rintro rfl
          obtain ⟨W, hW⟩ := P.parts_nonempty (Finset.singleton_ne_empty (Sum.inl x))
          have hsub : W ⊆ {Sum.inl x} := P.le hW
          have hne : W.Nonempty := P.nonempty_of_mem_parts hW
          have hWeq : W = {Sum.inl x} :=
            (Finset.subset_singleton_iff.mp hsub).resolve_left hne.ne_empty
          exact hWeq ▸ hW
      · intro h
        exact (h (Finset.mem_univ _)).elim
    have hset1 : (({α₁, α₂} : Finset ℂ) \ {α₁}).image Sum.inl ∪
        (({1} : Finset ℂ) \ {1}).image Sum.inr = {Sum.inl α₂} := by simp [hsdiff1]
    have hset2 : (({α₁, α₂} : Finset ℂ) \ {α₂}).image Sum.inl ∪
        (({1} : Finset ℂ) \ {1}).image Sum.inr = {Sum.inl α₁} := by simp [hsdiff2]
    rw [ht0, mul_zero, zero_add]
    simp only [Nat.cast_one, neg_one_mul, Finset.sum_singleton,
      conreySnaithZProd_singleton, conreySnaithZProdOffDiag_singleton, mul_one, div_one]
    rw [sum_finpartition_congr hset1 (fun parts ↦ if ∀ W ∈ parts, W.card ≤ 2 then
        ∏ W ∈ parts, conreySnaithH {α₁} {1} W else 0),
      sum_finpartition_congr hset2 (fun parts ↦ if ∀ W ∈ parts, W.card ≤ 2 then
        ∏ W ∈ parts, conreySnaithH {α₂} {1} W else 0),
      hpart_atom {α₁} {1} α₂, hpart_atom {α₂} {1} α₁]
    simp only [conreySnaithH_inl, Finset.sum_singleton]
    have hα₁_val : α₁ = 1 := rfl
    have hα₂_val : α₂ = 1 + 2 * Real.pi * Complex.I := rfl
    have h2pi : α₂ - α₁ = 2 * Real.pi * Complex.I := by rw [hα₁_val, hα₂_val]; ring
    have hn2pi : α₁ - α₂ = -(2 * Real.pi * Complex.I) := by rw [hα₁_val, hα₂_val]; ring
    have hα₁_add : α₁ + 1 = 2 := by rw [hα₁_val]; norm_num
    have hα₂_add : α₂ + 1 = 2 + 2 * Real.pi * Complex.I := by rw [hα₂_val]; ring
    simp_rw [Finset.image_singleton, conreySnaithZProd_singleton]
    rw [h2pi, hn2pi, hα₁_add, hα₂_add, conreySnaithZLogDeriv_two_pi_mul_I,
      conreySnaithZLogDeriv_neg_two_pi_mul_I, conreySnaithZLogDeriv_add_two_pi_mul_I,
      show -α₁ + -1 = -(2 : ℂ) by rw [hα₁_val]; norm_num,
      show -α₂ + -1 = -(2 : ℂ) - 2 * Real.pi * Complex.I by rw [hα₂_val]; ring,
      conreySnaithZ_add_two_pi_mul_I, conreySnaithZ_sub_two_pi_mul_I,
      show -(2 + 2 * (Real.pi : ℂ) * Complex.I) = -2 - 2 * Real.pi * Complex.I by ring,
      show Complex.exp (-2 - 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp (-2) by
        rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]
    rw [conreySnaithZ_def, conreySnaithZ_def, conreySnaithZLogDeriv_def, neg_neg]
    have hu_def : u = Complex.exp (-1 : ℂ) := rfl
    have hu2 : Complex.exp (-2 : ℂ) = u ^ 2 := by
      rw [hu_def, ← Complex.exp_nat_mul]; congr 1; norm_num
    have hu2_inv : Complex.exp (2 : ℂ) = (u ^ 2)⁻¹ := by
      rw [← hu2, Complex.exp_neg, inv_inv]
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    have h1u2_eq : 1 - Complex.exp (2 : ℂ) = -((1 - u ^ 2) / u ^ 2) := by
      rw [hu2_inv]
      field_simp [hu_ne]
      ring
    rw [hu2, h1u2_eq, inv_neg, inv_div]
    field_simp [hu2_ne]
    ring
  intro heq
  rw [hJ, hJStar] at heq
  have huR : u = ((Real.exp (-1) : ℝ) : ℂ) := by
    have hu_def : u = Complex.exp (-1 : ℂ) := rfl
    rw [hu_def, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
  rw [huR] at heq
  have hre := congrArg Complex.re heq
  have hlhs_re : (((Real.exp (-1) : ℝ) : ℂ) ^ 4 / (1 - ((Real.exp (-1) : ℝ) : ℂ) ^ 2) ^ 2).re =
      Real.exp (-1) ^ 4 / (1 - Real.exp (-1) ^ 2) ^ 2 := by
    norm_cast
  have hrhs_re : ((-2 * ((Real.exp (-1) : ℝ) : ℂ) ^ 6 /
        (1 - ((Real.exp (-1) : ℝ) : ℂ) ^ 2) ^ 3)).re =
      -2 * Real.exp (-1) ^ 6 / (1 - Real.exp (-1) ^ 2) ^ 3 := by
    norm_cast
  rw [hlhs_re, hrhs_re] at hre
  have hpos_e : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hlt1 : Real.exp (-1) ^ 2 < 1 := by
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have hden_pos : 0 < 1 - Real.exp (-1) ^ 2 := sub_pos.mpr hlt1
  have hlhs_pos : 0 < Real.exp (-1) ^ 4 / (1 - Real.exp (-1) ^ 2) ^ 2 := by positivity
  have hrhs_neg : -2 * Real.exp (-1) ^ 6 / (1 - Real.exp (-1) ^ 2) ^ 3 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hpos_e 6))
      (pow_pos hden_pos 3)
  linarith

/-- Evaluation witness for `ProbabilityTheory.conreySnaithJ` at `N = 1`, `A = {-1}`, `B = {2}`
(violating the right half-plane condition on `A`): the Haar integral vanishes. -/
theorem conreySnaithJ_one_neg_one_two : conreySnaithJ 1 {-1} {2} = 0 := by
  have hu : 1 < ‖Complex.exp (1 : ℂ)‖ := by
    rw [Complex.norm_exp]; simp [Real.one_lt_exp_iff]
  have hv : ‖Complex.exp (-2 : ℂ)‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff]
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin 1) ℂ ↦
      ((-Complex.exp 1) * unitaryLogDeriv U (Complex.exp 1)) *
        ((-Complex.exp (-2)) * unitaryLogDeriv (star U) (Complex.exp (-2))) := by
    refine (continuous_const.mul (continuous_unitaryLogDeriv_of_norm_ne_one hu.ne')).mul
      (continuous_const.mul ((continuous_unitaryLogDeriv_of_norm_ne_one hv.ne).comp
        (continuous_unitaryStar 1)))
  rw [conreySnaithJ_def]
  simp only [Finset.prod_singleton, neg_neg]
  rw [TauCeti.integral_haarProb_unitaryGroup_one_of_continuous hcont]
  have hpt : ∀ θ : ℝ,
      ((-Complex.exp 1) *
          unitaryLogDeriv (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ) (Complex.exp 1)) *
        ((-Complex.exp (-2)) *
          unitaryLogDeriv (star (TauCeti.unitaryTorusDiag 1 fun _ ↦ θ)) (Complex.exp (-2))) =
        (-Complex.exp 1 / (Complex.exp 1 - Complex.exp (Complex.I * (θ : ℂ)))) *
          (Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)) /
            (1 - Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    intro θ
    rw [star_unitaryTorusDiag_one,
      unitaryLogDeriv_unitaryTorusDiag_of_norm_ne_one _ hu.ne', Fin.sum_univ_one,
      unitaryLogDeriv_torus_one (-θ) hv]
    have hexp_neg : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg]
    have hzeq : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hden : Complex.exp (-2) - (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
        (Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)) - 1) /
          Complex.exp (Complex.I * (θ : ℂ)) := by
      field_simp [hzeq]
    have hpart : (-Complex.exp (-2)) *
        (Complex.exp (Complex.I * (θ : ℂ)) /
          (Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)) - 1)) =
        Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [show Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ)) - 1 =
          -(1 - Complex.exp (-2) * Complex.exp (Complex.I * (θ : ℂ))) by ring,
        div_eq_mul_inv, div_eq_mul_inv, inv_neg]
      ring
    rw [hexp_neg, hden, inv_div, hpart]
    congr 1
  simp_rw [hpt]
  let f : ℂ → ℂ := fun w ↦
    (-Complex.exp 1 / (Complex.exp 1 - w)) * (Complex.exp (-2) * w / (1 - Complex.exp (-2) * w))
  have hf : DifferentiableOn ℂ f (Metric.closedBall 0 1) := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have h1 : Complex.exp 1 - w ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hu.not_ge (h ▸ hw_norm)
    have h2 : 1 - Complex.exp (-2) * w ≠ 0 := by
      have h : ‖Complex.exp (-2) * w‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hw_norm).trans_lt hv
      exact sub_ne_zero.mpr fun heq ↦ h.ne (by rw [← heq, norm_one])
    have hf1 : DifferentiableAt ℂ (fun z : ℂ ↦ -Complex.exp 1 / (Complex.exp 1 - z)) w :=
      (differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) h1
    have hf2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.exp (-2) * z / (1 - Complex.exp (-2) * z)) w :=
      (differentiableAt_id.const_mul _).div
        ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) h2
    exact (hf1.mul hf2).differentiableWithinAt
  have havg := Complex.circleAverage_eq_of_differentiableOn one_pos hf
  have hf0 : f 0 = 0 := by simp [f]
  simpa [f, hf0] using havg

/-- Evaluation witness for `ProbabilityTheory.conreySnaithJStar` at `N = 1`, `A = {-1}`,
`B = {2}`: $J_1^*(\{-1\}; \{2\}) = e^{-1}/(1 - e^{-1})$. -/
theorem conreySnaithJStar_one_neg_one_two :
    conreySnaithJStar 1 {-1} {2} = Complex.exp (-1) / (1 - Complex.exp (-1)) := by
  rw [conreySnaithJStar_singleton]
  have hx : 1 - Complex.exp (-( -1 + 2 : ℂ)) ≠ 0 :=
    one_sub_exp_neg_ne_zero_of_re_pos (by simp)
  have hx_neg : 1 - Complex.exp (-1 + 2 : ℂ) ≠ 0 := by
    simpa [neg_neg] using one_sub_exp_neg_ne_zero_of_re_neg (x := -((-1 : ℂ) + 2)) (by simp)
  rw [conreySnaithZLogDerivDeriv_def, conreySnaithZ_def, conreySnaithZ_def, neg_neg,
    Nat.cast_one, neg_one_mul]
  rw [show (-1 : ℂ) + 2 = 1 by norm_num] at hx hx_neg ⊢
  have hexp : Complex.exp (-1 : ℂ) * Complex.exp (1 : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp [hx, hx_neg]
  linear_combination -hexp

/-- **Sharpness counterexample 2 (open right half-plane hypothesis)**: for `N = 1`, `A = {-1}`,
and `B = {2}`, `conreySnaithJ 1 {-1} {2} ≠ conreySnaithJStar 1 {-1} {2}`. -/
theorem conreySnaith_ratios_ne_of_nonpos_re :
    conreySnaithJ 1 {-1} {2} ≠ conreySnaithJStar 1 {-1} {2} := by
  rw [conreySnaithJ_one_neg_one_two, conreySnaithJStar_one_neg_one_two]
  have h1 : 1 - Complex.exp (-1 : ℂ) ≠ 0 := one_sub_exp_neg_ne_zero_of_re_pos (by simp)
  exact (div_ne_zero (Complex.exp_ne_zero _) h1).symm

end BaseCasesAndSharpness

end ProbabilityTheory
