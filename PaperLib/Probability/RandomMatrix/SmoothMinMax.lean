/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth Log-Sum-Exp Min-Max Approximation and Quadratic Comparison

Smooth log-sum-exp approximations (`logSumExpMax`, `logSumExpMinMax`), Gibbs weights
(`logSumExpMaxWt`, `logSumExpMinWt`), quantitative sandwich bounds against finite `sup'`/`inf'`,
first-order derivatives, and the bilinear integration-by-parts and quadratic comparison identities
used in Gordon's Gaussian Min-Max comparison.

## Main declarations

* `ProbabilityTheory.logSumExpMax`, `ProbabilityTheory.logSumExpMinMax`:
  smooth log-sum-exp maximum `β⁻¹ * log ∑_v exp(β y_v)` and softmin-of-softmax
  `-α⁻¹ * log ∑_u exp(-α * logSumExpMax β (z u))`.
* `ProbabilityTheory.logSumExpMaxWt`, `ProbabilityTheory.logSumExpMinWt`:
  softmax and outer softmin Gibbs probability weights.
* `ProbabilityTheory.sup'_le_logSumExpMax`, `ProbabilityTheory.logSumExpMax_le_sup'_add`,
  `ProbabilityTheory.inf'_sub_le_logSumExpMinMax`, `ProbabilityTheory.logSumExpMinMax_le_inf'_add`:
  quantitative approximation bounds within `α⁻¹ * log |I| + β⁻¹ * log |J|`.
* `ProbabilityTheory.hasDerivAt_logSumExpMax`, `ProbabilityTheory.hasDerivAt_logSumExpMinMax`,
  `ProbabilityTheory.hasDerivAt_logSumExpMaxWt`, `ProbabilityTheory.hasDerivAt_logSumExpMinWt`:
  exact first-order derivatives.
* `ProbabilityTheory.logSumExpMinMax_ibp_bilinear_identity`,
  `ProbabilityTheory.logSumExpMinMax_quadratic_comparison`:
  bilinear and quadratic increment comparison identities.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped BigOperators

namespace ProbabilityTheory

section SmoothMinMax

/-- Smooth log-sum-exp approximation `β⁻¹ * log ∑_{v ∈ J} exp(β * y v)` to `sup_{v ∈ J} y v`. -/
def logSumExpMax {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ v : J, Real.exp (β * y v))

/-- Unfolding lemma for `logSumExpMax`. -/
theorem logSumExpMax_def {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) :
    logSumExpMax β y = β⁻¹ * Real.log (∑ v : J, Real.exp (β * y v)) := rfl

/-- Smooth softmin-of-softmax approximation to `inf_{u ∈ I} sup_{v ∈ J} z u v`. -/
def logSumExpMinMax {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ) : ℝ :=
  -α⁻¹ * Real.log (∑ u : I, Real.exp (-α * logSumExpMax β (z u)))

/-- Unfolding lemma for `logSumExpMinMax`. -/
theorem logSumExpMinMax_def {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ) :
    logSumExpMinMax α β z = -α⁻¹ * Real.log (∑ u : I, Real.exp (-α * logSumExpMax β (z u))) := rfl

/-- Softmax Gibbs weight `exp(β * y v) / ∑_{v' ∈ J} exp(β * y v')`. -/
def logSumExpMaxWt {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) (v : J) : ℝ :=
  Real.exp (β * y v) / ∑ v' : J, Real.exp (β * y v')

/-- Unfolding lemma for `logSumExpMaxWt`. -/
theorem logSumExpMaxWt_def {J : Type*} [Fintype J] (β : ℝ) (y : J → ℝ) (v : J) :
    logSumExpMaxWt β y v = Real.exp (β * y v) / ∑ v' : J, Real.exp (β * y v') := rfl

/-- Outer softmin Gibbs weight `exp(-α * logSumExpMax β (z u)) / ∑_{u'} ...`. -/
def logSumExpMinWt {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ)
    (u : I) : ℝ :=
  Real.exp (-α * logSumExpMax β (z u)) / ∑ u' : I, Real.exp (-α * logSumExpMax β (z u'))

/-- Unfolding lemma for `logSumExpMinWt`. -/
theorem logSumExpMinWt_def {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ)
    (u : I) :
    logSumExpMinWt α β z u =
      Real.exp (-α * logSumExpMax β (z u)) / ∑ u' : I, Real.exp (-α * logSumExpMax β (z u')) :=
  rfl

private lemma sum_exp_pos_fintype {K : Type*} [Fintype K] [Nonempty K] (c : ℝ) (y : K → ℝ) :
    0 < ∑ k : K, Real.exp (c * y k) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Nonnegativity of softmax Gibbs weights. -/
theorem logSumExpMaxWt_nonneg {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) (v : J) :
    0 ≤ logSumExpMaxWt β y v :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos_fintype β y).le

/-- Upper bound `logSumExpMaxWt β y v ≤ 1`. -/
theorem logSumExpMaxWt_le_one {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) (v : J) :
    logSumExpMaxWt β y v ≤ 1 :=
  (div_le_one (sum_exp_pos_fintype β y)).mpr
    (Finset.single_le_sum (f := fun v' : J ↦ Real.exp (β * y v'))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ v))

/-- Softmax Gibbs weights sum to `1`. -/
theorem sum_logSumExpMaxWt {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (y : J → ℝ) :
    ∑ v : J, logSumExpMaxWt β y v = 1 := by
  simp only [logSumExpMaxWt, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_exp_pos_fintype β y).ne'

/-- Nonnegativity of outer softmin Gibbs weights. -/
theorem logSumExpMinWt_nonneg {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (u : I) :
    0 ≤ logSumExpMinWt α β z u :=
  div_nonneg (Real.exp_pos _).le
    (sum_exp_pos_fintype (-α) (fun u' ↦ logSumExpMax β (z u'))).le

/-- Upper bound `logSumExpMinWt α β z u ≤ 1`. -/
theorem logSumExpMinWt_le_one {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (u : I) :
    logSumExpMinWt α β z u ≤ 1 :=
  (div_le_one (sum_exp_pos_fintype (-α) (fun u' ↦ logSumExpMax β (z u')))).mpr
    (Finset.single_le_sum (f := fun u' : I ↦ Real.exp (-α * logSumExpMax β (z u')))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ u))

/-- Outer softmin Gibbs weights sum to `1`. -/
theorem sum_logSumExpMinWt {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) :
    ∑ u : I, logSumExpMinWt α β z u = 1 := by
  simp only [logSumExpMinWt, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_exp_pos_fintype (-α) (fun u' ↦ logSumExpMax β (z u'))).ne'

/-- Lower bound `sup'_{v ∈ J} y v ≤ logSumExpMax β y` for `0 < β`. -/
theorem sup'_le_logSumExpMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (y : J → ℝ) : Finset.univ.sup' Finset.univ_nonempty y ≤ logSumExpMax β y := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  have hlog : β * y v₀ ≤ Real.log (∑ v : J, Real.exp (β * y v)) := by
    rw [← Real.log_exp (β * y v₀)]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun v : J ↦ Real.exp (β * y v))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ v₀))
  rw [hv₀, logSumExpMax, mul_comm β⁻¹]
  exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

/-- Upper bound `logSumExpMax β y ≤ sup'_{v ∈ J} y v + β⁻¹ * log |J|` for `0 < β`. -/
theorem logSumExpMax_le_sup'_add {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (y : J → ℝ) :
    logSumExpMax β y ≤
      Finset.univ.sup' Finset.univ_nonempty y + β⁻¹ * Real.log (Fintype.card J) := by
  set M := Finset.univ.sup' Finset.univ_nonempty y
  have hsum : ∑ v : J, Real.exp (β * y v) ≤ (Fintype.card J : ℝ) * Real.exp (β * M) := by
    calc ∑ v : J, Real.exp (β * y v) ≤ ∑ _ : J, Real.exp (β * M) := Finset.sum_le_sum fun v _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' y (Finset.mem_univ v)) hβ.le)
      _ = (Fintype.card J : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ v : J, Real.exp (β * y v)) ≤ Real.log (Fintype.card J) + β * M :=
    (Real.log_le_log (sum_exp_pos_fintype β y) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [logSumExpMax]
  calc β⁻¹ * Real.log (∑ v : J, Real.exp (β * y v)) ≤ β⁻¹ * (Real.log (Fintype.card J) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card J) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

/-- Identity expressing `logSumExpMinMax` via negated `logSumExpMax`. -/
theorem logSumExpMinMax_eq_neg_logSumExpMax {I J : Type*} [Fintype I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) :
    logSumExpMinMax α β z = -logSumExpMax α (fun u : I ↦ -logSumExpMax β (z u)) := by
  simp only [logSumExpMinMax, logSumExpMax]
  rw [neg_mul]
  congr 3
  exact Finset.sum_congr rfl fun u _ ↦ congrArg Real.exp (by ring)

/-- Lower bound `inf'_u sup'_v z u v - (α⁻¹ log |I| + β⁻¹ log |J|) ≤ logSumExpMinMax α β z`. -/
theorem inf'_sub_le_logSumExpMinMax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (z u)) -
      (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) ≤
      logSumExpMinMax α β z := by
  rw [logSumExpMinMax_eq_neg_logSumExpMax, sub_add_eq_sub_sub]
  set S_out := logSumExpMax α (fun u : I ↦ -logSumExpMax β (z u))
  set S_sup_neg := Finset.univ.sup' Finset.univ_nonempty fun u : I ↦ -logSumExpMax β (z u)
  set S_inf_sm := Finset.univ.inf' Finset.univ_nonempty fun u : I ↦ logSumExpMax β (z u)
  set S_inf_sup := Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
    Finset.univ.sup' Finset.univ_nonempty (z u)
  set cI := α⁻¹ * Real.log (Fintype.card I)
  set cJ := β⁻¹ * Real.log (Fintype.card J)
  have h1 : S_out ≤ S_sup_neg + cI :=
    logSumExpMax_le_sup'_add hα (fun u : I ↦ -logSumExpMax β (z u))
  have hsup_eq : S_sup_neg = -S_inf_sm := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun u _ ↦ neg_le_neg ?_
      exact Finset.inf'_le (fun u' : I ↦ logSumExpMax β (z u')) (Finset.mem_univ u)
    · rw [neg_le]
      refine Finset.le_inf' (s := Finset.univ) Finset.univ_nonempty
        (f := fun u' : I ↦ logSumExpMax β (z u')) fun u _ ↦ neg_le.mp ?_
      exact Finset.le_sup' (fun u' : I ↦ -logSumExpMax β (z u')) (Finset.mem_univ u)
  have hinf_ge : S_inf_sup ≤ S_inf_sm := by
    refine Finset.le_inf' (s := Finset.univ) Finset.univ_nonempty
      (f := fun u' : I ↦ logSumExpMax β (z u')) fun u _ ↦ ?_
    exact (Finset.inf'_le (fun u' : I ↦ Finset.univ.sup' Finset.univ_nonempty (z u'))
      (Finset.mem_univ u)).trans (sup'_le_logSumExpMax hβ (z u))
  have hcJ : 0 ≤ cJ :=
    mul_nonneg (inv_nonneg.mpr hβ.le) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
  calc S_inf_sup - cI - cJ
      ≤ S_inf_sup - cI - 0 := sub_le_sub_left hcJ _
    _ = -(-S_inf_sup + cI) := by ring
    _ ≤ -(-S_inf_sm + cI) := neg_le_neg (add_le_add_left (neg_le_neg hinf_ge) cI)
    _ = -(S_sup_neg + cI) := by rw [hsup_eq]
    _ ≤ -S_out := neg_le_neg h1

/-- Upper bound `logSumExpMinMax α β z ≤ inf'_u sup'_v z u v + β⁻¹ * log |J|`. -/
theorem logSumExpMinMax_le_inf'_add {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    logSumExpMinMax α β z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (z u)) + β⁻¹ * Real.log (Fintype.card J) := by
  rw [logSumExpMinMax_eq_neg_logSumExpMax]
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : I ↦ Finset.univ.sup' Finset.univ_nonempty (z u))
  have h1 : logSumExpMax β (z u₀) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun u : I ↦
        Finset.univ.sup' Finset.univ_nonempty (z u)) + β⁻¹ * Real.log (Fintype.card J) := by
    rw [hu₀]
    exact logSumExpMax_le_sup'_add hβ (z u₀)
  have h2 : -logSumExpMax β (z u₀) ≤
      logSumExpMax α (fun u : I ↦ -logSumExpMax β (z u)) :=
    (Finset.le_sup' (fun u : I ↦ -logSumExpMax β (z u)) (Finset.mem_univ u₀)).trans
      (sup'_le_logSumExpMax hα (fun u : I ↦ -logSumExpMax β (z u)))
  linarith

/-- First-order derivative of `t ↦ logSumExpMax β (fun v ↦ f v t)`. -/
theorem hasDerivAt_logSumExpMax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ v, HasDerivAt (f v) (f' v) t) :
    HasDerivAt (fun s ↦ logSumExpMax β fun v ↦ f v s)
      (∑ v : J, logSumExpMaxWt β (fun v' ↦ f v' t) v * f' v) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ v : J, Real.exp (β * f v s))
      (∑ v : J, Real.exp (β * f v t) * (β * f' v)) t :=
    HasDerivAt.fun_sum fun v _ ↦ (Real.hasDerivAt_exp _).comp t ((hf v).const_mul β)
  have hlog := (hsum.log (sum_exp_pos_fintype β (fun v' ↦ f v' t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ v : J, Real.exp (β * f v t) * (β * f' v)) /
        ∑ v : J, Real.exp (β * f v t)) =
      ∑ v : J, logSumExpMaxWt β (fun v' ↦ f v' t) v * f' v := by
    simp only [logSumExpMaxWt, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
  rw [← hval]
  exact hlog

/-- First-order derivative of `t ↦ logSumExpMinMax α β (fun u v ↦ f u v t)`. -/
theorem hasDerivAt_logSumExpMinMax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ}
    (hf : ∀ u v, HasDerivAt (f u v) (f' u v) t) :
    HasDerivAt (fun s ↦ logSumExpMinMax α β fun u v ↦ f u v s)
      (∑ u : I, ∑ v : J,
        logSumExpMinWt α β (fun u' v' ↦ f u' v' t) u *
          logSumExpMaxWt β (fun v' ↦ f u v' t) v * f' u v) t := by
  have hinner (u : I) :
      HasDerivAt (fun s ↦ -logSumExpMax β fun v ↦ f u v s)
        (-(∑ v : J, logSumExpMaxWt β (fun v' ↦ f u v' t) v * f' u v)) t :=
    (hasDerivAt_logSumExpMax hβ fun v ↦ hf u v).neg
  have houter := hasDerivAt_logSumExpMax hα hinner
  have hrew : (fun s ↦ logSumExpMinMax α β fun u v ↦ f u v s) =
      fun s ↦ -logSumExpMax α fun u ↦ -logSumExpMax β fun v ↦ f u v s := by
    funext s; exact logSumExpMinMax_eq_neg_logSumExpMax α β _
  rw [hrew]
  have hq_eq (u : I) : logSumExpMaxWt α (fun u' ↦ -logSumExpMax β fun v ↦ f u' v t) u =
      logSumExpMinWt α β (fun u' v' ↦ f u' v' t) u := by
    simp [logSumExpMaxWt, logSumExpMinWt, neg_mul]
  convert houter.neg using 1
  simp only [hq_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- First-order derivative of the softmax weight `t ↦ logSumExpMaxWt β (fun v' ↦ f v' t) v`. -/
theorem hasDerivAt_logSumExpMaxWt {J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ v, HasDerivAt (f v) (f' v) t) (v : J) :
    HasDerivAt (fun s ↦ logSumExpMaxWt β (fun v' ↦ f v' s) v)
      (β * logSumExpMaxWt β (fun v' ↦ f v' t) v *
        (f' v - ∑ v' : J, logSumExpMaxWt β (fun w ↦ f w t) v' * f' v')) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * f v s))
      (Real.exp (β * f v t) * (β * f' v)) t :=
    (Real.hasDerivAt_exp _).comp t ((hf v).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ w : J, Real.exp (β * f w s))
      (∑ w : J, Real.exp (β * f w t) * (β * f' w)) t :=
    HasDerivAt.fun_sum fun w _ ↦ (Real.hasDerivAt_exp _).comp t ((hf w).const_mul β)
  have hS : ∑ w : J, Real.exp (β * f w t) ≠ 0 := (sum_exp_pos_fintype β (fun w ↦ f w t)).ne'
  have hval : (Real.exp (β * f v t) * (β * f' v) * ∑ w : J, Real.exp (β * f w t) -
        Real.exp (β * f v t) * ∑ w : J, Real.exp (β * f w t) * (β * f' w)) /
        (∑ w : J, Real.exp (β * f w t)) ^ 2 =
      β * logSumExpMaxWt β (fun w ↦ f w t) v *
        (f' v - ∑ w : J, logSumExpMaxWt β (fun w' ↦ f w' t) w * f' w) := by
    rw [show ∑ w : J, Real.exp (β * f w t) * (β * f' w) =
        β * ∑ w : J, Real.exp (β * f w t) * f' w by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring, sub_div]
    simp only [logSumExpMaxWt, div_eq_mul_inv, mul_sub]; congr 1
    · field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by field_simp
  exact hval ▸ hnum.fun_div hden hS

/-- First-order derivative of the outer softmin Gibbs weight `logSumExpMinWt`. -/
theorem hasDerivAt_logSumExpMinWt {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ}
    (hf : ∀ u v, HasDerivAt (f u v) (f' u v) t) (u : I) :
    HasDerivAt (fun s ↦ logSumExpMinWt α β (fun u' v' ↦ f u' v' s) u)
      (-α * logSumExpMinWt α β (fun u' v' ↦ f u' v' t) u *
        ((∑ v : J, logSumExpMaxWt β (fun v' ↦ f u v' t) v * f' u v) -
          ∑ u' : I, logSumExpMinWt α β (fun w₁ w₂ ↦ f w₁ w₂ t) u' *
            ∑ v : J, logSumExpMaxWt β (fun v' ↦ f u' v' t) v * f' u' v)) t := by
  have hm (u' : I) :
      HasDerivAt (fun s ↦ -logSumExpMax β fun v ↦ f u' v s)
        (-(∑ v : J, logSumExpMaxWt β (fun v' ↦ f u' v' t) v * f' u' v)) t :=
    (hasDerivAt_logSumExpMax hβ fun v ↦ hf u' v).neg
  have hwt := hasDerivAt_logSumExpMaxWt α hm u
  have heq : (fun s ↦ logSumExpMinWt α β (fun u' v' ↦ f u' v' s) u) =
      fun s ↦ logSumExpMaxWt α (fun u' ↦ -logSumExpMax β fun v ↦ f u' v s) u := by
    funext s; simp [logSumExpMinWt, logSumExpMaxWt, neg_mul]
  have hq_eq (u' : I) : logSumExpMaxWt α (fun w ↦ -logSumExpMax β fun v ↦ f w v t) u' =
      logSumExpMinWt α β (fun w₁ w₂ ↦ f w₁ w₂ t) u' := by
    simp [logSumExpMaxWt, logSumExpMinWt, neg_mul]
  rw [heq]
  convert hwt using 1
  simp only [hq_eq, Finset.sum_neg_distrib, Finset.mul_sum, mul_neg, neg_mul]
  ring

/-- Bilinear symmetry identity rewriting the Gaussian integration-by-parts gradient form in terms
of squared differences `(M_u - M_{u'})^2` and `(C_{u,v} - C_{u,v'})^2`. -/
theorem logSumExpMinMax_ibp_bilinear_identity {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z : I → J → ℝ) (C : I → J → ℝ) :
    let q := logSumExpMinWt α β z
    let p := fun u : I ↦ logSumExpMaxWt β (z u)
    let M := fun u : I ↦ ∑ v : J, p u v * C u v
    let Mbar := ∑ u : I, q u * M u
    ∑ u : I, ∑ v : J, C u v *
      ((-α * q u * (M u - Mbar)) * p u v + q u * (β * p u v * (C u v - M u))) =
    (1 / 2 : ℝ) *
      (-(α * ∑ u : I, ∑ u' : I, q u * q u' * (M u - M u') ^ 2) +
        β * ∑ u : I, q u * ∑ v : J, ∑ v' : J, p u v * p u v' * (C u v - C u v') ^ 2) := by
  intro q p M Mbar
  have hq_sum : ∑ u : I, q u = 1 := sum_logSumExpMinWt α β z
  have hp_sum (u : I) : ∑ v : J, p u v = 1 := sum_logSumExpMaxWt β (z u)
  have hpart1 :
      ∑ u : I, ∑ v : J, C u v * ((-α * q u * (M u - Mbar)) * p u v) =
        -(1 / 2 : ℝ) * α * ∑ u : I, ∑ u' : I, q u * q u' * (M u - M u') ^ 2 := by
    have hinner (u : I) :
        ∑ v : J, C u v * ((-α * q u * (M u - Mbar)) * p u v) =
          -α * q u * (M u - Mbar) * M u := by
      calc ∑ v : J, C u v * ((-α * q u * (M u - Mbar)) * p u v)
          = (-α * q u * (M u - Mbar)) * ∑ v : J, p u v * C u v := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
        _ = -α * q u * (M u - Mbar) * M u := rfl
    simp_rw [hinner]
    have hsq_id :
        ∑ u : I, ∑ u' : I, q u * q u' * (M u - M u') ^ 2 =
          2 * (∑ u : I, q u * M u ^ 2 - Mbar ^ 2) := by
      have hexp (u u' : I) : q u * q u' * (M u - M u') ^ 2 =
          (q u * M u ^ 2) * q u' + q u * (q u' * M u' ^ 2) - 2 * (q u * M u) * (q u' * M u') := by
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hq_sum, mul_one]
      have h2m : (∑ u : I, 2 * (q u * M u)) = 2 * Mbar := by
        dsimp [Mbar]; rw [← Finset.mul_sum]
      rw [h2m]; dsimp [Mbar]; ring
    have hlin_id : ∑ u : I, (-α * q u * (M u - Mbar) * M u) =
        -α * (∑ u : I, q u * M u ^ 2 - Mbar ^ 2) := by
      have hterm (u : I) : -α * q u * (M u - Mbar) * M u =
          (-α) * (q u * M u ^ 2 - Mbar * (q u * M u)) := by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [Mbar]; ring
    rw [hlin_id, hsq_id]; ring
  have hpart2 :
      ∑ u : I, ∑ v : J, C u v * (q u * (β * p u v * (C u v - M u))) =
        (1 / 2 : ℝ) * β * ∑ u : I, q u * ∑ v : J, ∑ v' : J,
          p u v * p u v' * (C u v - C u v') ^ 2 := by
    have hinner (u : I) :
        ∑ v : J, C u v * (q u * (β * p u v * (C u v - M u))) =
          β * q u * (∑ v : J, p u v * C u v ^ 2 - M u ^ 2) := by
      have hterm (v : J) : C u v * (q u * (β * p u v * (C u v - M u))) =
          (β * q u) * (p u v * C u v ^ 2 - M u * (p u v * C u v)) := by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [M]; ring
    have hsq_u (u : I) :
        ∑ v : J, ∑ v' : J, p u v * p u v' * (C u v - C u v') ^ 2 =
          2 * (∑ v : J, p u v * C u v ^ 2 - M u ^ 2) := by
      have hexp (v v' : J) : p u v * p u v' * (C u v - C u v') ^ 2 =
          (p u v * C u v ^ 2) * p u v' + p u v * (p u v' * C u v' ^ 2) -
            2 * (p u v * C u v) * (p u v' * C u v') := by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hp_sum u, mul_one]
      have h2m : (∑ v : J, 2 * (p u v * C u v)) = 2 * M u := by
        dsimp [M]; rw [← Finset.mul_sum]
      rw [h2m]; dsimp [M]; ring
    simp_rw [hinner, hsq_u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hsplit :
      ∑ u : I, ∑ v : J, C u v *
        ((-α * q u * (M u - Mbar)) * p u v + q u * (β * p u v * (C u v - M u))) =
      (∑ u : I, ∑ v : J, C u v * ((-α * q u * (M u - Mbar)) * p u v)) +
      (∑ u : I, ∑ v : J, C u v * (q u * (β * p u v * (C u v - M u)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hpart1, hpart2]
  ring

private lemma gordon_pair_sq_expand {I J ι : Type*} [Fintype J] [Fintype ι]
    (p : I → J → ℝ) (C : I → J → ι → ℝ) (u u' : I) :
    ∑ c : ι, (∑ v : J, p u v * C u v c - ∑ v' : J, p u' v' * C u' v' c) ^ 2 =
      (∑ v : J, ∑ v' : J, p u v * p u v' * ∑ c : ι, C u v c * C u v' c) +
      (∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ c : ι, C u' v c * C u' v' c) -
      2 * ∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ c : ι, C u v c * C u' v' c := by
  have hsq_c (c : ι) :
      (∑ v : J, p u v * C u v c - ∑ v' : J, p u' v' * C u' v' c) ^ 2 =
      (∑ v : J, p u v * C u v c) ^ 2 + (∑ v' : J, p u' v' * C u' v' c) ^ 2 -
        2 * ((∑ v : J, p u v * C u v c) * (∑ v' : J, p u' v' * C u' v' c)) := by ring
  have hprod (w w' : I) (c : ι) :
      (∑ v : J, p w v * C w v c) * (∑ v' : J, p w' v' * C w' v' c) =
      ∑ v : J, ∑ v' : J, p w v * p w' v' * (C w v c * C w' v' c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v' _ ↦ by ring
  have hsq_prod (w : I) (c : ι) :
      (∑ v : J, p w v * C w v c) ^ 2 =
      ∑ v : J, ∑ v' : J, p w v * p w v' * (C w v c * C w v' c) := by
    rw [sq, hprod]
  have hswap_sum (w w' : I) :
      (∑ c : ι, ∑ v : J, ∑ v' : J, p w v * p w' v' * (C w v c * C w' v' c)) =
      ∑ v : J, ∑ v' : J, p w v * p w' v' * ∑ c : ι, C w v c * C w' v' c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hsq_c, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsq_prod, hprod, hswap_sum]

/-- Quadratic form comparison under Gordon's variance and increment inequalities. -/
theorem logSumExpMinMax_quadratic_comparison {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ u v, ∑ a : ι₁, A u v a ^ 2 = ∑ b : ι₂, B u v b ^ 2)
    (hsame : ∀ u v₁ v₂, ∑ b : ι₂, (B u v₁ b - B u v₂ b) ^ 2 ≤
      ∑ a : ι₁, (A u v₁ a - A u v₂ a) ^ 2)
    (hdiff : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ →
      ∑ a : ι₁, (A u₁ v₁ a - A u₂ v₂ a) ^ 2 ≤ ∑ b : ι₂, (B u₁ v₁ b - B u₂ v₂ b) ^ 2)
    (q : I → ℝ) (hq : ∀ u, 0 ≤ q u) (p : I → J → ℝ) (hp : ∀ u v, 0 ≤ p u v) :
    (∑ a : ι₁, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2) ≤
      (∑ b : ι₂, ∑ u : I, ∑ u' : I,
        q u * q u' * (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2) ∧
    (∀ u : I,
      (∑ b : ι₂, ∑ v : J, ∑ v' : J, p u v * p u v' * (B u v b - B u v' b) ^ 2) ≤
        (∑ a : ι₁, ∑ v : J, ∑ v' : J, p u v * p u v' * (A u v a - A u v' a) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have hinner_same (u : I) (v v' : J) :
        ∑ a : ι₁, A u v a * A u v' a ≤ ∑ b : ι₂, B u v b * B u v' b := by
      have hd1 := hdiag u v
      have hd2 := hdiag u v'
      have hsub := hsame u v v'
      have hexpA : ∑ a : ι₁, (A u v a - A u v' a) ^ 2 =
          ∑ a : ι₁, A u v a ^ 2 + ∑ a : ι₁, A u v' a ^ 2 -
            2 * ∑ a : ι₁, A u v a * A u v' a := by
        have ht (a : ι₁) : (A u v a - A u v' a) ^ 2 =
            A u v a ^ 2 + A u v' a ^ 2 - 2 * (A u v a * A u v' a) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hexpB : ∑ b : ι₂, (B u v b - B u v' b) ^ 2 =
          ∑ b : ι₂, B u v b ^ 2 + ∑ b : ι₂, B u v' b ^ 2 -
            2 * ∑ b : ι₂, B u v b * B u v' b := by
        have ht (b : ι₂) : (B u v b - B u v' b) ^ 2 =
            B u v b ^ 2 + B u v' b ^ 2 - 2 * (B u v b * B u v' b) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hinner_diff {u u' : I} (hu : u ≠ u') (v v' : J) :
        ∑ b : ι₂, B u v b * B u' v' b ≤ ∑ a : ι₁, A u v a * A u' v' a := by
      have hd1 := hdiag u v
      have hd2 := hdiag u' v'
      have hsub := hdiff u u' v v' hu
      have hexpA : ∑ a : ι₁, (A u v a - A u' v' a) ^ 2 =
          ∑ a : ι₁, A u v a ^ 2 + ∑ a : ι₁, A u' v' a ^ 2 -
            2 * ∑ a : ι₁, A u v a * A u' v' a := by
        have ht (a : ι₁) : (A u v a - A u' v' a) ^ 2 =
            A u v a ^ 2 + A u' v' a ^ 2 - 2 * (A u v a * A u' v' a) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hexpB : ∑ b : ι₂, (B u v b - B u' v' b) ^ 2 =
          ∑ b : ι₂, B u v b ^ 2 + ∑ b : ι₂, B u' v' b ^ 2 -
            2 * ∑ b : ι₂, B u v b * B u' v' b := by
        have ht (b : ι₂) : (B u v b - B u' v' b) ^ 2 =
            B u v b ^ 2 + B u' v' b ^ 2 - 2 * (B u v b * B u' v' b) := by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hswapA :
        (∑ a : ι₁, ∑ u : I, ∑ u' : I,
          q u * q u' * (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2) =
        ∑ u : I, ∑ u' : I, q u * q u' *
          ∑ a : ι₁, (∑ v : J, p u v * A u v a - ∑ v' : J, p u' v' * A u' v' a) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.mul_sum]
    have hswapB :
        (∑ b : ι₂, ∑ u : I, ∑ u' : I,
          q u * q u' * (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2) =
        ∑ u : I, ∑ u' : I, q u * q u' *
          ∑ b : ι₂, (∑ v : J, p u v * B u v b - ∑ v' : J, p u' v' * B u' v' b) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswapA, hswapB]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun u' _ ↦ ?_
    by_cases hu : u = u'
    · subst hu; simp
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hq u) (hq u'))
      rw [gordon_pair_sq_expand p A u u', gordon_pair_sq_expand p B u u']
      have h1 : (∑ v : J, ∑ v' : J, p u v * p u v' * ∑ a : ι₁, A u v a * A u v' a) ≤
          ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ b : ι₂, B u v b * B u v' b :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_same u v v') (mul_nonneg (hp u v) (hp u v'))
      have h2 : (∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ a : ι₁, A u' v a * A u' v' a) ≤
          ∑ v : J, ∑ v' : J, p u' v * p u' v' * ∑ b : ι₂, B u' v b * B u' v' b :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_same u' v v') (mul_nonneg (hp u' v) (hp u' v'))
      have h3 : (∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ b : ι₂, B u v b * B u' v' b) ≤
          ∑ v : J, ∑ v' : J, p u v * p u' v' * ∑ a : ι₁, A u v a * A u' v' a :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
          mul_le_mul_of_nonneg_left (hinner_diff hu v v') (mul_nonneg (hp u v) (hp u' v'))
      linarith
  · intro u
    have hswapB :
        (∑ b : ι₂, ∑ v : J, ∑ v' : J, p u v * p u v' * (B u v b - B u v' b) ^ 2) =
        ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ b : ι₂, (B u v b - B u v' b) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [Finset.mul_sum]
    have hswapA :
        (∑ a : ι₁, ∑ v : J, ∑ v' : J, p u v * p u v' * (A u v a - A u v' a) ^ 2) =
        ∑ v : J, ∑ v' : J, p u v * p u v' * ∑ a : ι₁, (A u v a - A u v' a) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswapA, hswapB]
    exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦
      mul_le_mul_of_nonneg_left (hsame u v v') (mul_nonneg (hp u v) (hp u v'))

end SmoothMinMax

end ProbabilityTheory
