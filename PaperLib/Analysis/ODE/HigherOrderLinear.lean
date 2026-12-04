module

public import PaperLib.Analysis.ODE.ConstantCoeffODE.Basic
public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Higher-Order Scalar Monic Linear Ordinary Differential Equations

General theory of scalar `n`-th order monic linear ordinary differential equations
`y^{(n)}(t) + ∑_{k < n} a_k(t) y^{(k)}(t) = g(t)` on an order-connected real interval `J ⊆ ℝ`,
formulated via `iteratedDerivWithin` under standard Lean axioms.

## Main declarations

* Companion matrix: `ODE.scalarCompanionMatrix`, `ODE.trace_scalarCompanionMatrix`,
  `ODE.continuousOn_scalarCompanionMatrix`.
* Iterated differentiability on a set: `ODE.HasIteratedDerivWithinOn`,
  `ODE.HasIteratedDerivWithinOn.continuousOn_iteratedDerivWithin`,
  `ODE.HasIteratedDerivWithinOn.{zero,smul,neg,add,sub,sum,of_contDiffOn,of_contDiff}`,
  and `ODE.iteratedDerivWithin_{smul,add,sub,sum}`.
* Monic differential operator and solutions: `ODE.monicNthOrderOpWithin`,
  `ODE.monicNthOrderOpWithin_{zero_fun,smul,neg,add,sub,sum}`,
  `ODE.IsMonicNthOrderSolWithin`, `ODE.isMonicNthOrderSolWithin_zero`,
  `ODE.IsMonicNthOrderSolWithin.{smul,neg,add,sub,sum}`,
  `ODE.isMonicNthOrderSolWithin_iff_sub_hom`.
* Wronskian matrix and determinant: `ODE.wronskianMatrixWithin`, `ODE.wronskianDetWithin`,
  `ODE.wronskianLastUnit`, `ODE.wronskianMinorWithin`,
  `ODE.hasDerivWithinAt_wronskianMatrixWithin`, `ODE.continuousOn_wronskianMatrixWithin`,
  `ODE.continuousOn_wronskianDetWithin`, `ODE.continuousOn_wronskianMinorWithin`.
* Core theorems: `ODE.monicNthOrder_ivp_unique`, `ODE.wronskianDetWithin_eq_exp_neg_integral`,
  `ODE.wronskianDetWithin_ne_zero_iff`,
  `ODE.exists_unique_linear_comb_of_wronskianDetWithin_ne_zero`,
  `ODE.wronskianDetWithin_ne_zero_iff_linearIndependent`,
  `ODE.variationOfParametersParamWithin`, `ODE.variationOfParametersWithin`,
  `ODE.iteratedDerivWithin_variationOfParametersWithin`,
  `ODE.iteratedDerivWithin_top_variationOfParametersWithin`,
  `ODE.variationOfParametersWithin_isSol`.
* Bridges and witnesses: `ODE.monicNthOrderOpWithin_eq_realPolyDiffOp`,
  `ODE.monicNthOrderOpWithin_eq_nthOrderLinearOp`, `ODE.wronskianDetWithin_cos_sin`,
  `ODE.isMonicNthOrderSolWithin_cos_sin`, `ODE.exists_unique_cos_sin_comb`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped Matrix Matrix.Norms.Operator Polynomial

namespace ODE

private noncomputable def matrixOfCLM (n : ℕ) :
    (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ).toLinearMap with
    cont := continuous_id }

private theorem matrixOfCLM_apply (n : ℕ) (M : Fin n → Fin n → ℝ) :
    matrixOfCLM n M = Matrix.of M := rfl

/-! ### 1. Companion Matrix -/

section CompanionMatrix

/-- The `n × n` **companion matrix** associated with `y^{(n)} + ∑_{k < n} a_k(t) y^{(k)} = 0`.
Row `i < n - 1` has `1` on the superdiagonal `(i, i + 1)` and `0` elsewhere; row `n - 1` is
`(-a_0(t), …, -a_{n-1}(t))`. -/
noncomputable def scalarCompanionMatrix (n : ℕ) (a : Fin n → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -a j t

/-- Definitional formula for `ODE.scalarCompanionMatrix`. -/
theorem scalarCompanionMatrix_def (n : ℕ) (a : Fin n → ℝ → ℝ) :
    scalarCompanionMatrix n a = fun t ↦ Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -a j t := by rfl

/-- Entrywise evaluation of `ODE.scalarCompanionMatrix`. -/
@[simp, grind =]
theorem scalarCompanionMatrix_apply (n : ℕ) (a : Fin n → ℝ → ℝ) (t : ℝ) (i j : Fin n) :
    scalarCompanionMatrix n a t i j =
      if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -a j t := by rfl

/-- For `0 < n`, the trace of `ODE.scalarCompanionMatrix n a t` equals `-a (n - 1) t`. -/
theorem trace_scalarCompanionMatrix {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ → ℝ) (t : ℝ) :
    (scalarCompanionMatrix n a t).trace = -a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ t := by
  rw [Matrix.trace, Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  · simp [scalarCompanionMatrix_apply, show n - 1 + 1 = n by omega]
  · intro i _ hi
    have hlt : (i : ℕ) + 1 < n := by
      have hne : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h)
      omega
    simp [scalarCompanionMatrix_apply, hlt]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Continuity of `t ↦ scalarCompanionMatrix n a t` on `J` when every `a k` is continuous. -/
theorem continuousOn_scalarCompanionMatrix {n : ℕ} {a : Fin n → ℝ → ℝ} {J : Set ℝ}
    (ha : ∀ k, ContinuousOn (a k) J) :
    ContinuousOn (scalarCompanionMatrix n a) J := by
  have hpi : ContinuousOn (fun t (i j : Fin n) ↦ scalarCompanionMatrix n a t i j) J := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    by_cases hi : (i : ℕ) + 1 < n
    · simp only [scalarCompanionMatrix_apply, hi, ↓reduceIte]; exact continuousOn_const
    · simp only [scalarCompanionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
  exact (matrixOfCLM n).continuous.comp_continuousOn hpi

private theorem scalarCompanionMatrix_mulVec_lt {n : ℕ} (a : Fin n → ℝ → ℝ) (t : ℝ)
    (v : Fin n → ℝ) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (scalarCompanionMatrix n a t *ᵥ v) i = v ⟨(i : ℕ) + 1, hi⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
  · simp [scalarCompanionMatrix_apply, hi]
  · intro j _ hj
    have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj (Fin.ext h)
    simp [scalarCompanionMatrix_apply, hi, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem scalarCompanionMatrix_mulVec_last {n : ℕ} (a : Fin n → ℝ → ℝ) (t : ℝ)
    (v : Fin n → ℝ) {i : Fin n} (hi : ¬ (i : ℕ) + 1 < n) :
    (scalarCompanionMatrix n a t *ᵥ v) i = -∑ j : Fin n, a j t * v j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [scalarCompanionMatrix_apply, hi]

end CompanionMatrix

/-! ### 2. Iterated Differentiability Within a Set -/

section IteratedDerivWithin

/-- Predicate asserting that `y : ℝ → ℝ` admits within-`J` iterated derivatives of orders `0, …, n`
at every point of `J`. -/
def HasIteratedDerivWithinOn (n : ℕ) (y : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ k < n, ∀ t ∈ J,
    HasDerivWithinAt (iteratedDerivWithin k y J) (iteratedDerivWithin (k + 1) y J t) J t

/-- Definitional equality for `ODE.HasIteratedDerivWithinOn`. -/
theorem hasIteratedDerivWithinOn_def (n : ℕ) (y : ℝ → ℝ) (J : Set ℝ) :
    HasIteratedDerivWithinOn n y J =
      ∀ k < n, ∀ t ∈ J,
        HasDerivWithinAt (iteratedDerivWithin k y J) (iteratedDerivWithin (k + 1) y J t) J t := by
  rfl

/-- Characterization of `ODE.HasIteratedDerivWithinOn`. -/
@[simp, grind =]
theorem hasIteratedDerivWithinOn_iff (n : ℕ) (y : ℝ → ℝ) (J : Set ℝ) :
    HasIteratedDerivWithinOn n y J ↔
      ∀ k < n, ∀ t ∈ J,
        HasDerivWithinAt (iteratedDerivWithin k y J) (iteratedDerivWithin (k + 1) y J t) J t := by
  rfl

private theorem iteratedDerivWithin_zero_fun (k : ℕ) (J : Set ℝ) (t : ℝ) :
    iteratedDerivWithin k (0 : ℝ → ℝ) J t = 0 := by
  rw [show (0 : ℝ → ℝ) = (0 : ℝ) • (0 : ℝ → ℝ) by simp,
    iteratedDerivWithin_const_smul_field, zero_smul]

/-- Every iterated derivative of order `k < n` is continuous on `J` under
`ODE.HasIteratedDerivWithinOn n y J`. -/
theorem HasIteratedDerivWithinOn.continuousOn_iteratedDerivWithin {n k : ℕ} {y : ℝ → ℝ}
    {J : Set ℝ} (hy : HasIteratedDerivWithinOn n y J) (hk : k < n) :
    ContinuousOn (iteratedDerivWithin k y J) J :=
  fun t ht ↦ (hy k hk t ht).continuousWithinAt

/-- The zero function satisfies `ODE.HasIteratedDerivWithinOn` for every order `n` and set `J`. -/
theorem HasIteratedDerivWithinOn.zero (n : ℕ) (J : Set ℝ) :
    HasIteratedDerivWithinOn n (0 : ℝ → ℝ) J := by
  intro k _ t _
  have hcongr : iteratedDerivWithin k (0 : ℝ → ℝ) J = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ iteratedDerivWithin_zero_fun k J s
  rw [hcongr, iteratedDerivWithin_zero_fun]
  exact hasDerivWithinAt_const t J (0 : ℝ)

/-- Scalar multiplication commutes with `iteratedDerivWithin` on real-valued functions. -/
private theorem iteratedDerivWithin_smul (k : ℕ) (c : ℝ) (y : ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    iteratedDerivWithin k (c • y) J t = c * iteratedDerivWithin k y J t := by
  rw [iteratedDerivWithin_const_smul_field, smul_eq_mul]

/-- `ODE.HasIteratedDerivWithinOn` is preserved under scalar multiplication. -/
theorem HasIteratedDerivWithinOn.smul {n : ℕ} {y : ℝ → ℝ} {J : Set ℝ}
    (hy : HasIteratedDerivWithinOn n y J) (c : ℝ) :
    HasIteratedDerivWithinOn n (c • y) J := by
  intro k hk t ht
  have hfun : iteratedDerivWithin k (c • y) J = fun s ↦ c * iteratedDerivWithin k y J s :=
    funext fun s ↦ iteratedDerivWithin_smul k c y J s
  rw [hfun, iteratedDerivWithin_smul]
  exact (hy k hk t ht).const_mul c

/-- `ODE.HasIteratedDerivWithinOn` is preserved under negation. -/
theorem HasIteratedDerivWithinOn.neg {n : ℕ} {y : ℝ → ℝ} {J : Set ℝ}
    (hy : HasIteratedDerivWithinOn n y J) :
    HasIteratedDerivWithinOn n (-y) J := by
  have hneg : -y = (-1 : ℝ) • y := by ext t; simp
  rw [hneg]; exact hy.smul (-1)

/-- Additivity of `iteratedDerivWithin` for orders `k ≤ n` under `ODE.HasIteratedDerivWithinOn n`
and `UniqueDiffOn ℝ J`. -/
theorem iteratedDerivWithin_add {n k : ℕ} {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) (hk : k ≤ n) {t : ℝ} (ht : t ∈ J) :
    iteratedDerivWithin k (y₁ + y₂) J t =
      iteratedDerivWithin k y₁ J t + iteratedDerivWithin k y₂ J t := by
  induction k generalizing t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have hEq : EqOn (iteratedDerivWithin k (y₁ + y₂) J)
        (fun s ↦ iteratedDerivWithin k y₁ J s + iteratedDerivWithin k y₂ J s) J :=
      fun s hs ↦ ih (Nat.le_of_lt hkn) hs
    have hd := ((hy₁ k hkn t ht).add (hy₂ k hkn t ht)).congr hEq (hEq ht)
    rw [iteratedDerivWithin_succ]
    exact hd.derivWithin (hJU t ht)

/-- `ODE.HasIteratedDerivWithinOn` is preserved under addition on a `UniqueDiffOn` set `J`. -/
theorem HasIteratedDerivWithinOn.add {n : ℕ} {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) :
    HasIteratedDerivWithinOn n (y₁ + y₂) J := by
  intro k hk t ht
  have hEq : EqOn (iteratedDerivWithin k (y₁ + y₂) J)
      (fun s ↦ iteratedDerivWithin k y₁ J s + iteratedDerivWithin k y₂ J s) J :=
    fun s hs ↦ iteratedDerivWithin_add hJU hy₁ hy₂ (Nat.le_of_lt hk) hs
  rw [iteratedDerivWithin_add hJU hy₁ hy₂ hk ht]
  exact ((hy₁ k hk t ht).add (hy₂ k hk t ht)).congr hEq (hEq ht)

/-- Subtractivity of `iteratedDerivWithin` for orders `k ≤ n` under
`ODE.HasIteratedDerivWithinOn n` and `UniqueDiffOn ℝ J`. -/
theorem iteratedDerivWithin_sub {n k : ℕ} {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) (hk : k ≤ n) {t : ℝ} (ht : t ∈ J) :
    iteratedDerivWithin k (y₁ - y₂) J t =
      iteratedDerivWithin k y₁ J t - iteratedDerivWithin k y₂ J t := by
  rw [sub_eq_add_neg, iteratedDerivWithin_add hJU hy₁ hy₂.neg hk ht, iteratedDerivWithin_neg,
    sub_eq_add_neg]

/-- `ODE.HasIteratedDerivWithinOn` is preserved under subtraction on a `UniqueDiffOn` set `J`. -/
theorem HasIteratedDerivWithinOn.sub {n : ℕ} {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) :
    HasIteratedDerivWithinOn n (y₁ - y₂) J := by
  rw [sub_eq_add_neg]; exact hy₁.add hJU hy₂.neg

/-- `ODE.HasIteratedDerivWithinOn` is preserved under finite sums on a `UniqueDiffOn` set `J`. -/
theorem HasIteratedDerivWithinOn.sum {ι : Type*} {n : ℕ} {J : Set ℝ} (hJU : UniqueDiffOn ℝ J)
    (s : Finset ι) {y : ι → ℝ → ℝ} (hy : ∀ i ∈ s, HasIteratedDerivWithinOn n (y i) J) :
    HasIteratedDerivWithinOn n (∑ i ∈ s, y i) J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasIteratedDerivWithinOn.zero n J
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hy a (Finset.mem_insert_self a s)).add hJU
      (ih fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of `iteratedDerivWithin` for orders `k ≤ n` under
`ODE.HasIteratedDerivWithinOn n` and `UniqueDiffOn ℝ J`. -/
theorem iteratedDerivWithin_sum {ι : Type*} {n k : ℕ} {J : Set ℝ} (hJU : UniqueDiffOn ℝ J)
    (s : Finset ι) {y : ι → ℝ → ℝ} (hy : ∀ i ∈ s, HasIteratedDerivWithinOn n (y i) J)
    (hk : k ≤ n) {t : ℝ} (ht : t ∈ J) :
    iteratedDerivWithin k (∑ i ∈ s, y i) J t = ∑ i ∈ s, iteratedDerivWithin k (y i) J t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum := HasIteratedDerivWithinOn.sum hJU s fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rw [iteratedDerivWithin_add hJU (hy a (Finset.mem_insert_self a s)) hsum hk ht,
      ih fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)]

/-- A `Cⁿ` function on a `UniqueDiffOn` set `J` satisfies `ODE.HasIteratedDerivWithinOn n`. -/
theorem HasIteratedDerivWithinOn.of_contDiffOn {n : ℕ} {y : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy : ContDiffOn ℝ n y J) :
    HasIteratedDerivWithinOn n y J := by
  intro k hk t ht
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k y J) J :=
    hy.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hJU
  simpa [iteratedDerivWithin_succ] using (hdiff t ht).hasDerivWithinAt

/-- A globally `Cⁿ` function satisfies `ODE.HasIteratedDerivWithinOn n` on any `UniqueDiffOn`
set `J`. -/
theorem HasIteratedDerivWithinOn.of_contDiff {n : ℕ} {y : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy : ContDiff ℝ n y) :
    HasIteratedDerivWithinOn n y J :=
  .of_contDiffOn hJU hy.contDiffOn

end IteratedDerivWithin

/-! ### 3. Monic `n`-th Order Linear Operator and Solutions -/

section MonicOperator

/-- The scalar **monic `n`-th order linear differential operator within `J`**:
`L(y)(t) = y^{(n)}(t) + ∑_{k : Fin n} a_k(t) y^{(k)}(t)`. -/
noncomputable def monicNthOrderOpWithin (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ)
    (J : Set ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin n y J t + ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) y J t

/-- Definitional formula for `ODE.monicNthOrderOpWithin`. -/
theorem monicNthOrderOpWithin_def (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ) :
    monicNthOrderOpWithin n a y J = fun t ↦
      iteratedDerivWithin n y J t + ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) y J t := by
  rfl

/-- Pointwise evaluation of `ODE.monicNthOrderOpWithin`. -/
@[simp, grind =]
theorem monicNthOrderOpWithin_apply (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ)
    (t : ℝ) :
    monicNthOrderOpWithin n a y J t =
      iteratedDerivWithin n y J t + ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) y J t := by
  rfl

/-- `ODE.monicNthOrderOpWithin` vanishes on the zero function. -/
theorem monicNthOrderOpWithin_zero_fun (n : ℕ) (a : Fin n → ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    monicNthOrderOpWithin n a 0 J t = 0 := by
  simp [monicNthOrderOpWithin_apply]

/-- `ODE.monicNthOrderOpWithin` is homogeneous under scalar multiplication. -/
theorem monicNthOrderOpWithin_smul (n : ℕ) (a : Fin n → ℝ → ℝ) (c : ℝ) (y : ℝ → ℝ)
    (J : Set ℝ) (t : ℝ) :
    monicNthOrderOpWithin n a (c • y) J t = c * monicNthOrderOpWithin n a y J t := by
  simp only [monicNthOrderOpWithin_apply, iteratedDerivWithin_smul, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `ODE.monicNthOrderOpWithin` commutes with negation. -/
theorem monicNthOrderOpWithin_neg (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    monicNthOrderOpWithin n a (-y) J t = -monicNthOrderOpWithin n a y J t := by
  have hneg : -y = (-1 : ℝ) • y := by ext s; simp
  rw [hneg, monicNthOrderOpWithin_smul]; ring

/-- Pointwise additivity of `ODE.monicNthOrderOpWithin` under `ODE.HasIteratedDerivWithinOn n`
and `UniqueDiffOn ℝ J`. -/
theorem monicNthOrderOpWithin_add {n : ℕ} (a : Fin n → ℝ → ℝ) {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) {t : ℝ} (ht : t ∈ J) :
    monicNthOrderOpWithin n a (y₁ + y₂) J t =
      monicNthOrderOpWithin n a y₁ J t + monicNthOrderOpWithin n a y₂ J t := by
  simp only [monicNthOrderOpWithin_apply]
  rw [iteratedDerivWithin_add hJU hy₁ hy₂ le_rfl ht]
  have hsum : ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) (y₁ + y₂) J t =
      ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) y₁ J t +
      ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) y₂ J t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_add hJU hy₁ hy₂ (Nat.le_of_lt k.isLt) ht, mul_add]
  rw [hsum]; ring

/-- Pointwise subtractivity of `ODE.monicNthOrderOpWithin` under
`ODE.HasIteratedDerivWithinOn n` and `UniqueDiffOn ℝ J`. -/
theorem monicNthOrderOpWithin_sub {n : ℕ} (a : Fin n → ℝ → ℝ) {y₁ y₂ : ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (hy₁ : HasIteratedDerivWithinOn n y₁ J)
    (hy₂ : HasIteratedDerivWithinOn n y₂ J) {t : ℝ} (ht : t ∈ J) :
    monicNthOrderOpWithin n a (y₁ - y₂) J t =
      monicNthOrderOpWithin n a y₁ J t - monicNthOrderOpWithin n a y₂ J t := by
  rw [sub_eq_add_neg, monicNthOrderOpWithin_add a hJU hy₁ hy₂.neg ht, monicNthOrderOpWithin_neg,
    sub_eq_add_neg]

/-- Finite-sum linearity of `ODE.monicNthOrderOpWithin` under
`ODE.HasIteratedDerivWithinOn n` and `UniqueDiffOn ℝ J`. -/
theorem monicNthOrderOpWithin_sum {ι : Type*} {n : ℕ} (a : Fin n → ℝ → ℝ) {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (s : Finset ι) {y : ι → ℝ → ℝ}
    (hy : ∀ i ∈ s, HasIteratedDerivWithinOn n (y i) J) {t : ℝ} (ht : t ∈ J) :
    monicNthOrderOpWithin n a (∑ i ∈ s, y i) J t =
      ∑ i ∈ s, monicNthOrderOpWithin n a (y i) J t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hsum := HasIteratedDerivWithinOn.sum hJU s fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
    rw [monicNthOrderOpWithin_add a hJU (hy i (Finset.mem_insert_self i s)) hsum ht,
      ih fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)]

/-- Solution predicate for `y^{(n)}(t) + ∑_{k < n} a_k(t) y^{(k)}(t) = g(t)` within `J`. -/
def IsMonicNthOrderSolWithin (n : ℕ) (a : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (J : Set ℝ)
    (y : ℝ → ℝ) : Prop :=
  HasIteratedDerivWithinOn n y J ∧ ∀ t ∈ J, monicNthOrderOpWithin n a y J t = g t

/-- Definitional equality for `ODE.IsMonicNthOrderSolWithin`. -/
theorem isMonicNthOrderSolWithin_def (n : ℕ) (a : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (J : Set ℝ)
    (y : ℝ → ℝ) :
    IsMonicNthOrderSolWithin n a g J y =
      (HasIteratedDerivWithinOn n y J ∧ ∀ t ∈ J, monicNthOrderOpWithin n a y J t = g t) := by
  rfl

/-- Characterization of `ODE.IsMonicNthOrderSolWithin`. -/
@[simp, grind =]
theorem isMonicNthOrderSolWithin_iff (n : ℕ) (a : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (J : Set ℝ)
    (y : ℝ → ℝ) :
    IsMonicNthOrderSolWithin n a g J y ↔
      HasIteratedDerivWithinOn n y J ∧ ∀ t ∈ J, monicNthOrderOpWithin n a y J t = g t := by
  rfl

/-- The zero function solves the homogeneous monic `n`-th order linear ODE on any set `J`. -/
theorem isMonicNthOrderSolWithin_zero (n : ℕ) (a : Fin n → ℝ → ℝ) (J : Set ℝ) :
    IsMonicNthOrderSolWithin n a 0 J 0 :=
  ⟨HasIteratedDerivWithinOn.zero n J, fun t _ ↦ monicNthOrderOpWithin_zero_fun n a J t⟩

/-- Scalar multiplication of a solution scales the forcing term. -/
theorem IsMonicNthOrderSolWithin.smul {n : ℕ} {a : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {J : Set ℝ}
    {y : ℝ → ℝ} (hy : IsMonicNthOrderSolWithin n a g J y) (c : ℝ) :
    IsMonicNthOrderSolWithin n a (c • g) J (c • y) :=
  ⟨hy.1.smul c, fun t ht ↦ by rw [monicNthOrderOpWithin_smul, hy.2 t ht]; rfl⟩

/-- Negation of a solution negates the forcing term. -/
theorem IsMonicNthOrderSolWithin.neg {n : ℕ} {a : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {J : Set ℝ}
    {y : ℝ → ℝ} (hy : IsMonicNthOrderSolWithin n a g J y) :
    IsMonicNthOrderSolWithin n a (-g) J (-y) :=
  ⟨hy.1.neg, fun t ht ↦ by rw [monicNthOrderOpWithin_neg, hy.2 t ht]; rfl⟩

/-- Superposition of two solutions on a `UniqueDiffOn` set `J`. -/
theorem IsMonicNthOrderSolWithin.add {n : ℕ} {a : Fin n → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {J : Set ℝ}
    {y₁ y₂ : ℝ → ℝ} (hJU : UniqueDiffOn ℝ J)
    (hy₁ : IsMonicNthOrderSolWithin n a g₁ J y₁)
    (hy₂ : IsMonicNthOrderSolWithin n a g₂ J y₂) :
    IsMonicNthOrderSolWithin n a (g₁ + g₂) J (y₁ + y₂) :=
  ⟨hy₁.1.add hJU hy₂.1, fun t ht ↦ by
    rw [monicNthOrderOpWithin_add a hJU hy₁.1 hy₂.1 ht, hy₁.2 t ht, hy₂.2 t ht]; rfl⟩

/-- Difference of two solutions on a `UniqueDiffOn` set `J`. -/
theorem IsMonicNthOrderSolWithin.sub {n : ℕ} {a : Fin n → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {J : Set ℝ}
    {y₁ y₂ : ℝ → ℝ} (hJU : UniqueDiffOn ℝ J)
    (hy₁ : IsMonicNthOrderSolWithin n a g₁ J y₁)
    (hy₂ : IsMonicNthOrderSolWithin n a g₂ J y₂) :
    IsMonicNthOrderSolWithin n a (g₁ - g₂) J (y₁ - y₂) :=
  ⟨hy₁.1.sub hJU hy₂.1, fun t ht ↦ by
    rw [monicNthOrderOpWithin_sub a hJU hy₁.1 hy₂.1 ht, hy₁.2 t ht, hy₂.2 t ht]; rfl⟩

/-- Finite superposition of solutions on a `UniqueDiffOn` set `J`. -/
theorem IsMonicNthOrderSolWithin.sum {ι : Type*} {n : ℕ} {a : Fin n → ℝ → ℝ} {J : Set ℝ}
    (hJU : UniqueDiffOn ℝ J) (s : Finset ι) {gs ys : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IsMonicNthOrderSolWithin n a (gs i) J (ys i)) :
    IsMonicNthOrderSolWithin n a (∑ i ∈ s, gs i) J (∑ i ∈ s, ys i) :=
  ⟨HasIteratedDerivWithinOn.sum hJU s fun i hi ↦ (h i hi).1, fun t ht ↦ by
    rw [monicNthOrderOpWithin_sum a hJU s (fun i hi ↦ (h i hi).1) ht, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).2 t ht⟩

/-- Affine structure of the solution set: given a particular solution `yₚ`, a function `y` solves
the inhomogeneous ODE iff `y - yₚ` solves the homogeneous ODE. -/
theorem isMonicNthOrderSolWithin_iff_sub_hom {n : ℕ} {a : Fin n → ℝ → ℝ} {g : ℝ → ℝ}
    {J : Set ℝ} {y yₚ : ℝ → ℝ} (hJU : UniqueDiffOn ℝ J)
    (hyₚ : IsMonicNthOrderSolWithin n a g J yₚ) :
    IsMonicNthOrderSolWithin n a g J y ↔ IsMonicNthOrderSolWithin n a 0 J (y - yₚ) := by
  constructor
  · intro hy; simpa [sub_self] using hy.sub hJU hyₚ
  · intro hhom; simpa [sub_add_cancel, zero_add] using hhom.add hJU hyₚ

end MonicOperator

/-! ### 4. Wronskian Matrix, Determinant, and Minors -/

section Wronskian

/-- The `n × n` **Wronskian matrix** of `f : Fin n → ℝ → ℝ` within `J`, with `(i, j)` entry
`iteratedDerivWithin i (f j) J t`. -/
noncomputable def wronskianMatrixWithin (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ iteratedDerivWithin (i : ℕ) (f j) J t

/-- Definitional formula for `ODE.wronskianMatrixWithin`. -/
theorem wronskianMatrixWithin_def (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) :
    wronskianMatrixWithin n f J =
      fun t ↦ Matrix.of fun (i j : Fin n) ↦ iteratedDerivWithin (i : ℕ) (f j) J t := by rfl

/-- Entrywise evaluation of `ODE.wronskianMatrixWithin`. -/
@[simp, grind =]
theorem wronskianMatrixWithin_apply (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) (t : ℝ)
    (i j : Fin n) :
    wronskianMatrixWithin n f J t i j = iteratedDerivWithin (i : ℕ) (f j) J t := by rfl

/-- The **Wronskian determinant** of `f : Fin n → ℝ → ℝ` within `J`. -/
noncomputable def wronskianDetWithin (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) (t : ℝ) : ℝ :=
  (wronskianMatrixWithin n f J t).det

/-- Definitional formula for `ODE.wronskianDetWithin`. -/
theorem wronskianDetWithin_def (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) :
    wronskianDetWithin n f J = fun t ↦ (wronskianMatrixWithin n f J t).det := by rfl

/-- Pointwise evaluation of `ODE.wronskianDetWithin`. -/
@[simp, grind =]
theorem wronskianDetWithin_apply (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    wronskianDetWithin n f J t = (wronskianMatrixWithin n f J t).det := by rfl

/-- The last standard basis vector `e_{n-1} ∈ ℝⁿ`, with `1` at `n - 1` and `0` elsewhere. -/
def wronskianLastUnit (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) + 1 = n then 1 else 0

/-- Definitional formula for `ODE.wronskianLastUnit`. -/
theorem wronskianLastUnit_def (n : ℕ) :
    wronskianLastUnit n = fun (i : Fin n) ↦ if (i : ℕ) + 1 = n then (1 : ℝ) else 0 := by rfl

/-- Coordinate evaluation of `ODE.wronskianLastUnit`. -/
@[simp, grind =]
theorem wronskianLastUnit_apply (n : ℕ) (i : Fin n) :
    wronskianLastUnit n i = if (i : ℕ) + 1 = n then 1 else 0 := by rfl

/-- The `m`-th Cramer minor determinant `det(W(t)[col m ← e_{n-1}])`. -/
noncomputable def wronskianMinorWithin (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ)
    (m : Fin n) (t : ℝ) : ℝ :=
  ((wronskianMatrixWithin n f J t).updateCol m (wronskianLastUnit n)).det

/-- Definitional formula for `ODE.wronskianMinorWithin`. -/
theorem wronskianMinorWithin_def (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ) (m : Fin n) :
    wronskianMinorWithin n f J m =
      fun t ↦ ((wronskianMatrixWithin n f J t).updateCol m (wronskianLastUnit n)).det := by rfl

/-- Pointwise evaluation of `ODE.wronskianMinorWithin`. -/
@[simp, grind =]
theorem wronskianMinorWithin_apply (n : ℕ) (f : Fin n → ℝ → ℝ) (J : Set ℝ)
    (m : Fin n) (t : ℝ) :
    wronskianMinorWithin n f J m t =
      ((wronskianMatrixWithin n f J t).updateCol m (wronskianLastUnit n)).det := by rfl

private theorem hasDerivWithinAt_stateVec {n : ℕ} {a : Fin n → ℝ → ℝ} {J : Set ℝ} {y : ℝ → ℝ}
    (hy : IsMonicNthOrderSolWithin n a 0 J y) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s (i : Fin n) ↦ iteratedDerivWithin (i : ℕ) y J s)
      (scalarCompanionMatrix n a t *ᵥ fun i : Fin n ↦ iteratedDerivWithin (i : ℕ) y J t) J t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hd := hy.1 i.val i.isLt t ht
  by_cases hi : (i : ℕ) + 1 < n
  · rwa [scalarCompanionMatrix_mulVec_lt a t _ hi]
  · rw [scalarCompanionMatrix_mulVec_last a t _ hi]
    have hlast : (i : ℕ) + 1 = n := by omega
    have hsol := hy.2 t ht
    rw [monicNthOrderOpWithin_apply, Pi.zero_apply] at hsol
    have heq : iteratedDerivWithin ((i : ℕ) + 1) y J t =
        -∑ j : Fin n, a j t * iteratedDerivWithin (j : ℕ) y J t := by rw [hlast]; linarith
    rwa [← heq]

/-- **Companion matrix differential equation for the Wronskian.** If every `f j` solves the
homogeneous monic `n`-th order linear ODE on `J`, then `W'(t) = A(t) W(t)` within `J` at every
`t ∈ J`, where `A = scalarCompanionMatrix n a`. -/
theorem hasDerivWithinAt_wronskianMatrixWithin {n : ℕ} {a : Fin n → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ} {J : Set ℝ} (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (wronskianMatrixWithin n f J)
      (scalarCompanionMatrix n a t * wronskianMatrixWithin n f J t) J t := by
  have hpi : HasDerivWithinAt (fun s (i j : Fin n) ↦ wronskianMatrixWithin n f J s i j)
      (fun (i j : Fin n) ↦ (scalarCompanionMatrix n a t * wronskianMatrixWithin n f J t) i j)
      J t := by
    rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
    have hcol := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_stateVec (hf j) ht)) i
    refine hcol.congr_deriv ?_
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
  exact ((matrixOfCLM n).hasFDerivAt.comp_hasDerivWithinAt t hpi).congr_deriv (by ext i j; rfl)

/-- Continuity of the Wronskian matrix path on `J` under `ODE.HasIteratedDerivWithinOn n`. -/
theorem continuousOn_wronskianMatrixWithin {n : ℕ} {f : Fin n → ℝ → ℝ} {J : Set ℝ}
    (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J) :
    ContinuousOn (wronskianMatrixWithin n f J) J := by
  have hpi : ContinuousOn (fun t (i j : Fin n) ↦ wronskianMatrixWithin n f J t i j) J := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    exact (hf j).continuousOn_iteratedDerivWithin i.isLt
  exact (matrixOfCLM n).continuous.comp_continuousOn hpi

/-- Continuity of the Wronskian determinant on `J` under `ODE.HasIteratedDerivWithinOn n`. -/
theorem continuousOn_wronskianDetWithin {n : ℕ} {f : Fin n → ℝ → ℝ} {J : Set ℝ}
    (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J) :
    ContinuousOn (wronskianDetWithin n f J) J :=
  continuous_id.matrix_det.comp_continuousOn (continuousOn_wronskianMatrixWithin hf)

/-- Continuity of each Cramer minor determinant `wronskianMinorWithin n f J m` on `J` under
`ODE.HasIteratedDerivWithinOn n`. -/
theorem continuousOn_wronskianMinorWithin {n : ℕ} {f : Fin n → ℝ → ℝ} {J : Set ℝ}
    (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J) (m : Fin n) :
    ContinuousOn (wronskianMinorWithin n f J m) J := by
  have hpi : ContinuousOn
      (fun t (i j : Fin n) ↦ (wronskianMatrixWithin n f J t).updateCol m (wronskianLastUnit n) i j)
      J := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    by_cases hjm : j = m
    · subst hjm; simp only [Matrix.updateCol_self]; exact continuousOn_const
    · simp only [Matrix.updateCol_ne hjm, wronskianMatrixWithin_apply]
      exact (hf j).continuousOn_iteratedDerivWithin i.isLt
  exact continuous_id.matrix_det.comp_continuousOn
    ((matrixOfCLM n).continuous.comp_continuousOn hpi)

end Wronskian

/-! ### 5. IVP Uniqueness, Liouville–Abel Formula, and Fundamental Solution Sets -/

section CoreTheorems

private theorem linearSystem_ivp_unique {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hA : ContinuousOn A J) {Y : ℝ → Fin n → ℝ}
    (hY : ∀ t ∈ J, HasDerivWithinAt Y (A t *ᵥ Y t) J t) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hY₀ : Y t₀ = 0) :
    ∀ t ∈ J, Y t = 0 := by
  have hlip : ∀ {a b : ℝ}, Icc a b ⊆ J →
      ∃ K : NNReal, ∀ s ∈ Icc a b, LipschitzOnWith K (fun x : Fin n → ℝ ↦ A s *ᵥ x) Set.univ := by
    intro a b hsub
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub).norm
    refine ⟨⟨max C 0, le_max_right _ _⟩, fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
    refine (Matrix.linfty_opNorm_mulVec (A s) (x - y)).trans ?_
    gcongr
    have hle := hC s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Icc t t₀ ⊆ J := hJ.out ht ht₀
    obtain ⟨K, hK⟩ := hlip hsub
    have hYcont : ContinuousOn Y (Icc t t₀) :=
      fun s hs ↦ ((hY s (hsub hs)).continuousWithinAt).mono hsub
    have hYderiv : ∀ s ∈ Ioc t t₀, HasDerivWithinAt Y (A s *ᵥ Y s) (Iic s) s := by
      intro s hs
      have hmem : J ∈ 𝓝[Iic s] s :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Iic s) (Ici_mem_nhds hs.1))
          fun u hu ↦ hsub ⟨hu.2, hu.1.trans hs.2⟩
      exact (hY s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin hmem
    have h0deriv : ∀ s ∈ Ioc t t₀, HasDerivWithinAt (fun _ : ℝ ↦ (0 : Fin n → ℝ))
        (A s *ᵥ 0) (Iic s) s :=
      fun s _ ↦ by rw [Matrix.mulVec_zero]; exact hasDerivWithinAt_const s (Iic s) (0 : Fin n → ℝ)
    exact ODE_solution_unique_of_mem_Icc_left (fun s hs ↦ hK s (Ioc_subset_Icc_self hs))
      hYcont hYderiv (fun _ _ ↦ trivial) continuousOn_const h0deriv (fun _ _ ↦ trivial)
      hY₀ (left_mem_Icc.mpr hlt.le)
  · exact hY₀
  · have hsub : Icc t₀ t ⊆ J := hJ.out ht₀ ht
    obtain ⟨K, hK⟩ := hlip hsub
    have hYcont : ContinuousOn Y (Icc t₀ t) :=
      fun s hs ↦ ((hY s (hsub hs)).continuousWithinAt).mono hsub
    have hYderiv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt Y (A s *ᵥ Y s) (Ici s) s := by
      intro s hs
      have hmem : J ∈ 𝓝[Ici s] s :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iic_mem_nhds hs.2))
          fun u hu ↦ hsub ⟨hs.1.trans hu.1, hu.2⟩
      exact (hY s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hmem
    have h0deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt (fun _ : ℝ ↦ (0 : Fin n → ℝ))
        (A s *ᵥ 0) (Ici s) s :=
      fun s _ ↦ by rw [Matrix.mulVec_zero]; exact hasDerivWithinAt_const s (Ici s) (0 : Fin n → ℝ)
    exact ODE_solution_unique_of_mem_Icc_right (fun s hs ↦ hK s (Ico_subset_Icc_self hs))
      hYcont hYderiv (fun _ _ ↦ trivial) continuousOn_const h0deriv (fun _ _ ↦ trivial)
      hY₀ (right_mem_Icc.mpr hgt.le)

/-- **IVP uniqueness for scalar monic `n`-th order linear ODEs.** On an order-connected
`UniqueDiffOn` interval `J ⊆ ℝ` with continuous coefficients `a_k`, two solutions whose derivatives
of orders `0, …, n - 1` agree at `t₀ ∈ J` coincide on `J`. -/
theorem monicNthOrder_ivp_unique {n : ℕ} {a : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJU : UniqueDiffOn ℝ J) (ha : ∀ k, ContinuousOn (a k) J)
    {y₁ y₂ : ℝ → ℝ} (hy₁ : IsMonicNthOrderSolWithin n a g J y₁)
    (hy₂ : IsMonicNthOrderSolWithin n a g J y₂) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hinit : ∀ k : Fin n,
      iteratedDerivWithin (k : ℕ) y₁ J t₀ = iteratedDerivWithin (k : ℕ) y₂ J t₀) :
    EqOn y₁ y₂ J := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro t ht
    have h1 := hy₁.2 t ht; have h2 := hy₂.2 t ht
    simp only [monicNthOrderOpWithin_apply, iteratedDerivWithin_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] at h1 h2
    exact h1.trans h2.symm
  · have hsub : IsMonicNthOrderSolWithin n a 0 J (y₁ - y₂) := by
      simpa [sub_self] using hy₁.sub hJU hy₂
    have hY₀ : (fun k : Fin n ↦ iteratedDerivWithin (k : ℕ) (y₁ - y₂) J t₀) = 0 := by
      ext k
      rw [iteratedDerivWithin_sub hJU hy₁.1 hy₂.1 (Nat.le_of_lt k.isLt) ht₀, hinit k, sub_self]
      rfl
    have hzero := linearSystem_ivp_unique hJ (continuousOn_scalarCompanionMatrix ha)
      (fun s hs ↦ hasDerivWithinAt_stateVec hsub hs) ht₀ hY₀
    intro t ht
    have h0 := congr_fun (hzero t ht) ⟨0, hn⟩
    simp only [iteratedDerivWithin_zero, Pi.sub_apply, Pi.zero_apply] at h0
    exact sub_eq_zero.mp h0

/-- **Liouville–Abel formula for `n`-th order monic linear ODEs.** For `0 < n` on an
order-connected interval `J ⊆ ℝ` with continuous coefficients `a_k`,
`W(t) = exp(-∫_{t₀}^{t} a_{n-1}(s) ds) * W(t₀)` for all `t₀, t ∈ J`. -/
theorem wronskianDetWithin_eq_exp_neg_integral {n : ℕ} (hn : 0 < n)
    {a : Fin n → ℝ → ℝ} {f : Fin n → ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (ha : ∀ k, ContinuousOn (a k) J) (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    wronskianDetWithin n f J t =
      Real.exp (-∫ s in t₀..t, a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ s) *
        wronskianDetWithin n f J t₀ := by
  have h := Matrix.det_eq_exp_integral_trace_mul hJ (continuousOn_scalarCompanionMatrix ha)
    (fun _ hs ↦ hasDerivWithinAt_wronskianMatrixWithin hf hs) ht₀ ht
  simp only [wronskianDetWithin_apply]
  rw [h]; congr 2
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ trace_scalarCompanionMatrix hn a s

/-- **Wronskian nonvanishing dichotomy.** For `n` homogeneous solutions with continuous
coefficients on an order-connected interval `J ⊆ ℝ`, `W(t) ≠ 0 ↔ W(t₀) ≠ 0` for all `t₀, t ∈ J`. -/
theorem wronskianDetWithin_ne_zero_iff {n : ℕ} {a : Fin n → ℝ → ℝ} {f : Fin n → ℝ → ℝ}
    {J : Set ℝ} (hJ : J.OrdConnected) (ha : ∀ k, ContinuousOn (a k) J)
    (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    wronskianDetWithin n f J t ≠ 0 ↔ wronskianDetWithin n f J t₀ ≠ 0 :=
  Matrix.det_ne_zero_iff_of_hasDerivWithinAt_mul_left hJ (continuousOn_scalarCompanionMatrix ha)
    (fun _ hs ↦ hasDerivWithinAt_wronskianMatrixWithin hf hs) ht₀ ht

/-- **Fundamental solution spanning theorem.** If `f : Fin n → ℝ → ℝ` are homogeneous solutions
with nonvanishing Wronskian at `t₀ ∈ J`, every homogeneous solution `y` on `J` has a unique
representation `y(t) = ∑ j, c_j f_j(t)` on `J`. -/
theorem exists_unique_linear_comb_of_wronskianDetWithin_ne_zero {n : ℕ} {a : Fin n → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hJU : UniqueDiffOn ℝ J)
    (ha : ∀ k, ContinuousOn (a k) J) (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hW : wronskianDetWithin n f J t₀ ≠ 0)
    {y : ℝ → ℝ} (hy : IsMonicNthOrderSolWithin n a 0 J y) :
    ∃! c : Fin n → ℝ, ∀ t ∈ J, y t = ∑ j : Fin n, c j * f j t := by
  let W₀ : Matrix (Fin n) (Fin n) ℝ := wronskianMatrixWithin n f J t₀
  have hunit : IsUnit W₀.det := isUnit_iff_ne_zero.mpr hW
  let y₀ : Fin n → ℝ := fun k ↦ iteratedDerivWithin (k : ℕ) y J t₀
  let c : Fin n → ℝ := W₀⁻¹ *ᵥ y₀
  have hsum_deriv : ∀ (d : Fin n → ℝ) (k : Fin n),
      iteratedDerivWithin (k : ℕ) (∑ j : Fin n, d j • f j) J t₀ = (W₀ *ᵥ d) k := by
    intro d k
    rw [iteratedDerivWithin_sum hJU Finset.univ (fun j _ ↦ (hf j).1.smul (d j))
      (Nat.le_of_lt k.isLt) ht₀, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_smul, mul_comm]; rfl
  refine ⟨c, ?_, ?_⟩
  · let z : ℝ → ℝ := ∑ j : Fin n, c j • f j
    have hz : IsMonicNthOrderSolWithin n a 0 J z := by
      simpa using IsMonicNthOrderSolWithin.sum hJU Finset.univ (fun j _ ↦ (hf j).smul (c j))
    have hinit : ∀ k : Fin n,
        iteratedDerivWithin (k : ℕ) y J t₀ = iteratedDerivWithin (k : ℕ) z J t₀ := by
      intro k
      rw [hsum_deriv c k]
      have hmul : W₀ *ᵥ c = y₀ := by
        simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W₀ hunit, Matrix.one_mulVec]
      exact (congr_fun hmul k).symm
    have heq := monicNthOrder_ivp_unique hJ hJU ha hy hz ht₀ hinit
    intro t ht; simpa [z, Finset.sum_apply, smul_eq_mul] using heq ht
  · intro d hd
    let z' : ℝ → ℝ := ∑ j : Fin n, d j • f j
    have hEqOn : EqOn y z' J := fun t ht ↦ by
      simpa [z', Finset.sum_apply, smul_eq_mul] using hd t ht
    have hmul : W₀ *ᵥ d = y₀ := by
      ext k; rw [← hsum_deriv d k]; exact (iteratedDerivWithin_congr hEqOn ht₀).symm
    calc d = (W₀⁻¹ * W₀) *ᵥ d := by rw [Matrix.nonsing_inv_mul W₀ hunit, Matrix.one_mulVec]
      _ = W₀⁻¹ *ᵥ (W₀ *ᵥ d) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = c := by rw [hmul]

/-- **Wronskian criterion for linear independence of homogeneous solutions.** The Wronskian
determinant is nowhere zero on `J` iff the restricted functions `t : J ↦ f j t` are
`ℝ`-linearly independent. -/
theorem wronskianDetWithin_ne_zero_iff_linearIndependent {n : ℕ} {a : Fin n → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hJU : UniqueDiffOn ℝ J)
    (ha : ∀ k, ContinuousOn (a k) J) (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    (∀ t ∈ J, wronskianDetWithin n f J t ≠ 0) ↔
      LinearIndependent ℝ (fun j : Fin n ↦ fun t : J ↦ f j t) := by
  constructor
  · intro hW
    rw [Fintype.linearIndependent_iff]; intro c hc
    obtain ⟨c₀, _, hc_uniq⟩ := exists_unique_linear_comb_of_wronskianDetWithin_ne_zero hJ hJU ha hf
      ht₀ (hW t₀ ht₀) (isMonicNthOrderSolWithin_zero n a J)
    have h0 : c = c₀ := hc_uniq c fun t ht ↦ by
      simpa [Finset.sum_apply, smul_eq_mul] using (congr_fun hc ⟨t, ht⟩).symm
    have h1 : (0 : Fin n → ℝ) = c₀ := hc_uniq 0 fun _ _ ↦ by simp
    intro j; exact congr_fun (h0.trans h1.symm) j
  · intro hli t ht
    rw [wronskianDetWithin_ne_zero_iff hJ ha hf ht₀ ht]
    intro hdet
    obtain ⟨c, hc_ne, hWc⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by simpa [wronskianDetWithin_apply] using hdet)
    let z : ℝ → ℝ := ∑ j : Fin n, c j • f j
    have hz : IsMonicNthOrderSolWithin n a 0 J z := by
      simpa using IsMonicNthOrderSolWithin.sum hJU Finset.univ (fun j _ ↦ (hf j).smul (c j))
    have hinit : ∀ k : Fin n,
        iteratedDerivWithin (k : ℕ) z J t₀ = iteratedDerivWithin (k : ℕ) (0 : ℝ → ℝ) J t₀ := by
      intro k
      rw [iteratedDerivWithin_zero_fun,
        iteratedDerivWithin_sum hJU Finset.univ (fun j _ ↦ (hf j).1.smul (c j))
          (Nat.le_of_lt k.isLt) ht₀]
      have hk := congr_fun hWc k
      rw [Matrix.mulVec, dotProduct] at hk
      simpa [iteratedDerivWithin_smul, wronskianMatrixWithin_apply, mul_comm] using hk
    have hEqOn := monicNthOrder_ivp_unique hJ hJU ha hz
      (isMonicNthOrderSolWithin_zero n a J) ht₀ hinit
    have hcomb : ∑ j : Fin n, c j • (fun s : J ↦ f j s) = 0 := by
      ext ⟨s, hs⟩; simpa [z, Finset.sum_apply, smul_eq_mul] using hEqOn hs
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli c hcomb))

end CoreTheorems

/-! ### 6. Higher-Order Variation of Parameters -/

section VariationOfParameters

/-- The `m`-th variation-of-parameters coefficient function
`u_m(t) = ∫_{t₀}^{t} g(s) W_m(s) / W(s) ds`. -/
noncomputable def variationOfParametersParamWithin (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) (m : Fin n) (t : ℝ) : ℝ :=
  ∫ s in t₀..t, g s * wronskianMinorWithin n f J m s / wronskianDetWithin n f J s

/-- Definitional formula for `ODE.variationOfParametersParamWithin`. -/
theorem variationOfParametersParamWithin_def (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) (m : Fin n) :
    variationOfParametersParamWithin n f g J t₀ m =
      fun t ↦ ∫ s in t₀..t, g s * wronskianMinorWithin n f J m s / wronskianDetWithin n f J s := by
  rfl

/-- Pointwise evaluation of `ODE.variationOfParametersParamWithin`. -/
@[simp, grind =]
theorem variationOfParametersParamWithin_apply (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) (m : Fin n) (t : ℝ) :
    variationOfParametersParamWithin n f g J t₀ m t =
      ∫ s in t₀..t, g s * wronskianMinorWithin n f J m s / wronskianDetWithin n f J s := by rfl

/-- The `n`-th order **variation-of-parameters** particular solution `∑_m u_m(t) f_m(t)`. -/
noncomputable def variationOfParametersWithin (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) (t : ℝ) : ℝ :=
  ∑ m : Fin n, variationOfParametersParamWithin n f g J t₀ m t * f m t

/-- Definitional formula for `ODE.variationOfParametersWithin`. -/
theorem variationOfParametersWithin_def (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) :
    variationOfParametersWithin n f g J t₀ =
      fun t ↦ ∑ m : Fin n, variationOfParametersParamWithin n f g J t₀ m t * f m t := by rfl

/-- Pointwise evaluation of `ODE.variationOfParametersWithin`. -/
@[simp, grind =]
theorem variationOfParametersWithin_apply (n : ℕ) (f : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ) (t : ℝ) :
    variationOfParametersWithin n f g J t₀ t =
      ∑ m : Fin n, variationOfParametersParamWithin n f g J t₀ m t * f m t := by rfl

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {J : Set ℝ}
    (hJ : J.OrdConnected) {φ : ℝ → ℝ} (hφ : ContinuousOn φ J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun τ ↦ ∫ s in t₀..τ, φ s) (φ t) J t := by
  have ha_ex : ∃ a ∈ J, a ≤ t ∧ Ici a ∈ 𝓝[J] t := by
    by_cases h : ∃ x ∈ J, x < t
    · obtain ⟨a, haJ, halt⟩ := h
      exact ⟨a, haJ, halt.le, nhdsWithin_le_nhds (Ici_mem_nhds halt)⟩
    · push Not at h
      exact ⟨t, ht, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ h x hx⟩
  have hb_ex : ∃ b ∈ J, t ≤ b ∧ Iic b ∈ 𝓝[J] t := by
    by_cases h : ∃ x ∈ J, t < x
    · obtain ⟨b, hbJ, hblt⟩ := h
      exact ⟨b, hbJ, hblt.le, nhdsWithin_le_nhds (Iic_mem_nhds hblt)⟩
    · push Not at h
      exact ⟨t, ht, le_rfl, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ h x hx⟩
  obtain ⟨a, haJ, hat, ha_nhds⟩ := ha_ex
  obtain ⟨b, hbJ, htb, hb_nhds⟩ := hb_ex
  have hab : a ≤ b := hat.trans htb
  have hIcc_sub : Icc a b ⊆ J := hJ.out haJ hbJ
  have hIcc_nhds : Icc a b ∈ 𝓝[J] t := Filter.inter_mem ha_nhds hb_nhds
  let φ' : ℝ → ℝ := fun u ↦ φ (projIcc a b hab u)
  have hφ' : Continuous φ' :=
    (hφ.mono hIcc_sub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ Subtype.mem _
  have hφ'_eq : ∀ u ∈ Icc a b, φ' u = φ u := fun u hu ↦ by simp only [φ', projIcc_of_mem hab hu]
  have hd' : HasDerivWithinAt (fun τ ↦ (∫ s in t₀..t, φ s) + ∫ s in t..τ, φ' s) (φ t) J t := by
    have h1 := ((hφ'.integral_hasStrictDerivAt t t).hasDerivAt.const_add
      (∫ s in t₀..t, φ s)).hasDerivWithinAt (s := J)
    rwa [hφ'_eq t ⟨hat, htb⟩] at h1
  refine hd'.congr_of_eventuallyEq ?_ (by simp)
  refine Filter.mem_of_superset hIcc_nhds fun τ hτ ↦ ?_
  change (∫ s in t₀..τ, φ s) = (∫ s in t₀..t, φ s) + ∫ s in t..τ, φ' s
  have hint1 : IntervalIntegrable φ volume t₀ t :=
    (hφ.mono (hJ.uIcc_subset ht₀ ht)).intervalIntegrable
  have hint2 : IntervalIntegrable φ volume t τ :=
    (hφ.mono (hJ.uIcc_subset ht (hIcc_sub hτ))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  exact intervalIntegral.integral_congr fun u hu ↦
    (hφ'_eq u ((ordConnected_Icc.uIcc_subset ⟨hat, htb⟩ hτ) hu)).symm

private theorem cramer_variation_sum {n : ℕ} (f : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (J : Set ℝ)
    {t : ℝ} (hW : wronskianDetWithin n f J t ≠ 0) (i : Fin n) :
    ∑ m : Fin n,
      (g t * wronskianMinorWithin n f J m t / wronskianDetWithin n f J t) *
        iteratedDerivWithin (i : ℕ) (f m) J t =
      g t * wronskianLastUnit n i := by
  let W : Matrix (Fin n) (Fin n) ℝ := wronskianMatrixWithin n f J t
  let b : Fin n → ℝ := wronskianLastUnit n
  have hWdet : W.det ≠ 0 := by simpa [W, wronskianDetWithin_apply] using hW
  have hsum : ∑ m : Fin n,
      (g t * wronskianMinorWithin n f J m t / wronskianDetWithin n f J t) *
        iteratedDerivWithin (i : ℕ) (f m) J t =
      (g t / W.det) * (W *ᵥ W.cramer b) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.cramer_apply, wronskianMinorWithin_apply, wronskianDetWithin_apply]
    simp only [W, b, wronskianMatrixWithin_apply]; ring
  rw [hsum, Matrix.mulVec_cramer W b, Pi.smul_apply, smul_eq_mul]
  change g t / W.det * (W.det * b i) = g t * b i
  field_simp [hWdet]

private theorem variationOfParametersWithin_deriv_step {n : ℕ} {f : Fin n → ℝ → ℝ} {g : ℝ → ℝ}
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (hg : ContinuousOn g J)
    (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J)
    (hW : ∀ t ∈ J, wronskianDetWithin n f J t ≠ 0) (ht₀ : t₀ ∈ J)
    {k : ℕ} (hk : k < n) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s ↦ ∑ m : Fin n,
        variationOfParametersParamWithin n f g J t₀ m s * iteratedDerivWithin k (f m) J s)
      (g t * wronskianLastUnit n ⟨k, hk⟩ +
        ∑ m : Fin n,
          variationOfParametersParamWithin n f g J t₀ m t *
            iteratedDerivWithin (k + 1) (f m) J t) J t := by
  have hu : ∀ m : Fin n, HasDerivWithinAt (variationOfParametersParamWithin n f g J t₀ m)
      (g t * wronskianMinorWithin n f J m t / wronskianDetWithin n f J t) J t := fun m ↦
    hasDerivWithinAt_intervalIntegral_of_continuousOn hJ
      ((hg.mul (continuousOn_wronskianMinorWithin hf m)).div
        (continuousOn_wronskianDetWithin hf) hW) ht₀ ht
  have hsum := HasDerivWithinAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
    (hu m).mul ((hf m) k hk t ht)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, cramer_variation_sum f g J (hW t ht) ⟨k, hk⟩]

/-- **Lower-order derivatives of the variation-of-parameters solution.** For `k < n`, the `k`-th
derivative of `variationOfParametersWithin n f g J t₀` within `J` differentiates only the basis
functions `f m`, as all `u_m'` terms cancel by Cramer's rule. -/
theorem iteratedDerivWithin_variationOfParametersWithin {n k : ℕ} {f : Fin n → ℝ → ℝ}
    {g : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (hJU : UniqueDiffOn ℝ J)
    (hg : ContinuousOn g J) (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J)
    (hW : ∀ t ∈ J, wronskianDetWithin n f J t ≠ 0) (ht₀ : t₀ ∈ J) (hk : k < n) {t : ℝ}
    (ht : t ∈ J) :
    iteratedDerivWithin k (variationOfParametersWithin n f g J t₀) J t =
      ∑ m : Fin n,
        variationOfParametersParamWithin n f g J t₀ m t * iteratedDerivWithin k (f m) J t := by
  induction k generalizing t with
  | zero => simp [iteratedDerivWithin_zero, variationOfParametersWithin_apply]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le (Nat.le_of_lt hk)
    have hEq : EqOn (iteratedDerivWithin k (variationOfParametersWithin n f g J t₀) J)
        (fun s ↦ ∑ m : Fin n,
          variationOfParametersParamWithin n f g J t₀ m s * iteratedDerivWithin k (f m) J s) J :=
      fun s hs ↦ ih hkn hs
    have hd := (variationOfParametersWithin_deriv_step hJ hg hf hW ht₀ hkn ht).congr hEq (hEq ht)
    have hunit : wronskianLastUnit n ⟨k, hkn⟩ = 0 := by
      simp [wronskianLastUnit_apply, show k + 1 ≠ n by omega]
    rw [hunit, mul_zero, zero_add] at hd
    rw [iteratedDerivWithin_succ]
    exact hd.derivWithin (hJU t ht)

/-- **Top-order derivative of the variation-of-parameters solution.** For `0 < n`, the `n`-th
derivative within `J` adds the forcing term `g t` from the bottom row of the Cramer system. -/
theorem iteratedDerivWithin_top_variationOfParametersWithin {n : ℕ} (hn : 0 < n)
    {f : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected)
    (hJU : UniqueDiffOn ℝ J) (hg : ContinuousOn g J)
    (hf : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J)
    (hW : ∀ t ∈ J, wronskianDetWithin n f J t ≠ 0) (ht₀ : t₀ ∈ J) {t : ℝ} (ht : t ∈ J) :
    iteratedDerivWithin n (variationOfParametersWithin n f g J t₀) J t =
      g t + ∑ m : Fin n,
        variationOfParametersParamWithin n f g J t₀ m t * iteratedDerivWithin n (f m) J t := by
  have hk : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hEq : EqOn (iteratedDerivWithin (n - 1) (variationOfParametersWithin n f g J t₀) J)
      (fun s ↦ ∑ m : Fin n,
        variationOfParametersParamWithin n f g J t₀ m s *
          iteratedDerivWithin (n - 1) (f m) J s) J :=
    fun s hs ↦ iteratedDerivWithin_variationOfParametersWithin hJ hJU hg hf hW ht₀ hk hs
  have hd := (variationOfParametersWithin_deriv_step hJ hg hf hW ht₀ hk ht).congr hEq (hEq ht)
  have hunit : wronskianLastUnit n ⟨n - 1, hk⟩ = 1 := by
    simp [wronskianLastUnit_apply, hsucc]
  rw [hunit, mul_one, hsucc] at hd
  have htop : iteratedDerivWithin n (variationOfParametersWithin n f g J t₀) J t =
      derivWithin (iteratedDerivWithin (n - 1) (variationOfParametersWithin n f g J t₀) J) J t := by
    have hstep := congrFun
      (iteratedDerivWithin_succ (n := n - 1)
        (f := variationOfParametersWithin n f g J t₀) (s := J)) t
    rwa [hsucc] at hstep
  rw [htop]
  exact hd.derivWithin (hJU t ht)

/-- **`n`-th order variation of parameters.** For `0 < n`, if `f : Fin n → ℝ → ℝ` are homogeneous
solutions with nowhere-vanishing Wronskian on `J` and `g` is continuous on `J`, then
`variationOfParametersWithin n f g J t₀` solves `y^{(n)} + ∑_{k < n} a_k y^{(k)} = g` on `J`. -/
theorem variationOfParametersWithin_isSol {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ → ℝ}
    {f : Fin n → ℝ → ℝ} {g : ℝ → ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (hJU : UniqueDiffOn ℝ J) (hg : ContinuousOn g J)
    (hf : ∀ j : Fin n, IsMonicNthOrderSolWithin n a 0 J (f j))
    (hW : ∀ t ∈ J, wronskianDetWithin n f J t ≠ 0) (ht₀ : t₀ ∈ J) :
    IsMonicNthOrderSolWithin n a g J (variationOfParametersWithin n f g J t₀) := by
  have hf_iter : ∀ j : Fin n, HasIteratedDerivWithinOn n (f j) J := fun j ↦ (hf j).1
  refine ⟨?_, ?_⟩
  · intro k hk t ht
    have hEq : EqOn (iteratedDerivWithin k (variationOfParametersWithin n f g J t₀) J)
        (fun s ↦ ∑ m : Fin n,
          variationOfParametersParamWithin n f g J t₀ m s * iteratedDerivWithin k (f m) J s) J :=
      fun s hs ↦ iteratedDerivWithin_variationOfParametersWithin hJ hJU hg hf_iter hW ht₀ hk hs
    have hd := (variationOfParametersWithin_deriv_step hJ hg hf_iter hW ht₀ hk ht).congr
      hEq (hEq ht)
    by_cases hkn : k + 1 < n
    · have hunit : wronskianLastUnit n ⟨k, hk⟩ = 0 := by
        simp [wronskianLastUnit_apply, show k + 1 ≠ n by omega]
      rw [hunit, mul_zero, zero_add] at hd
      rwa [iteratedDerivWithin_variationOfParametersWithin hJ hJU hg hf_iter hW ht₀ hkn ht]
    · have hkeq : k + 1 = n := by omega
      have hunit : wronskianLastUnit n ⟨k, hk⟩ = 1 := by simp [wronskianLastUnit_apply, hkeq]
      rw [hunit, mul_one, hkeq] at hd
      rwa [hkeq, iteratedDerivWithin_top_variationOfParametersWithin hn hJ hJU hg hf_iter hW ht₀ ht]
  · intro t ht
    rw [monicNthOrderOpWithin_apply,
      iteratedDerivWithin_top_variationOfParametersWithin hn hJ hJU hg hf_iter hW ht₀ ht]
    have hsum :
        ∑ k : Fin n, a k t *
            iteratedDerivWithin (k : ℕ) (variationOfParametersWithin n f g J t₀) J t =
          ∑ m : Fin n, variationOfParametersParamWithin n f g J t₀ m t *
            ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) (f m) J t := by
      have h1 : ∀ k : Fin n,
          a k t * iteratedDerivWithin (k : ℕ) (variationOfParametersWithin n f g J t₀) J t =
            ∑ m : Fin n, variationOfParametersParamWithin n f g J t₀ m t *
              (a k t * iteratedDerivWithin (k : ℕ) (f m) J t) := fun k ↦ by
        rw [iteratedDerivWithin_variationOfParametersWithin hJ hJU hg hf_iter hW ht₀ k.isLt ht,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum, add_assoc, ← Finset.sum_add_distrib]
    have hvanish : ∑ m : Fin n,
        (variationOfParametersParamWithin n f g J t₀ m t * iteratedDerivWithin n (f m) J t +
          variationOfParametersParamWithin n f g J t₀ m t *
            ∑ k : Fin n, a k t * iteratedDerivWithin (k : ℕ) (f m) J t) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [← mul_add, ← monicNthOrderOpWithin_apply, (hf m).2 t ht, Pi.zero_apply, mul_zero]
    rw [hvanish, add_zero]

end VariationOfParameters

/-! ### 7. Bridges and Concrete Harmonic-Oscillator Witness -/

section BridgesAndWitness

/-- Bridge identifying `ODE.monicNthOrderOpWithin` for constant polynomial coefficients with
`PaperLib.ODE.realPolyDiffOp P` when `P : ℝ[X]` is monic of degree `n`. -/
theorem monicNthOrderOpWithin_eq_realPolyDiffOp {P : ℝ[X]} {n : ℕ} (hP : P.Monic)
    (hdeg : P.natDegree = n) {y : ℝ → ℝ} {J : Set ℝ} (hJU : UniqueDiffOn ℝ J)
    {t : ℝ} (ht : t ∈ J) (hy : ContDiffAt ℝ n y t) :
    monicNthOrderOpWithin n (fun k _ ↦ P.coeff (k : ℕ)) y J t =
      PaperLib.ODE.realPolyDiffOp P y t := by
  rw [monicNthOrderOpWithin_apply, PaperLib.ODE.realPolyDiffOp_apply, hdeg, Finset.sum_range_succ,
    ← hdeg, hP.coeff_natDegree, one_mul, hdeg, add_comm]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * iteratedDerivWithin k y J t)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.le_of_lt (Finset.mem_range.mp hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv hJU (hy.of_le (by exact_mod_cast hle)) ht]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hJU hy ht]

/-- Bridge identifying `ODE.monicNthOrderOpWithin n a` with `ODE.nthOrderLinearOp n` whose leading
coefficient is `1`. -/
theorem monicNthOrderOpWithin_eq_nthOrderLinearOp {n : ℕ} (a : Fin n → ℝ → ℝ) {y : ℝ → ℝ}
    {J : Set ℝ} (hJU : UniqueDiffOn ℝ J) {t : ℝ} (ht : t ∈ J) (hy : ContDiffAt ℝ n y t) :
    monicNthOrderOpWithin n a y J t =
      nthOrderLinearOp n (Fin.snoc a (fun _ ↦ 1)) y t := by
  rw [monicNthOrderOpWithin_apply, nthOrderLinearOp_apply, Fin.sum_univ_castSucc, add_comm]
  simp only [Fin.snoc_last, Fin.val_last, one_mul, Fin.snoc_castSucc, Fin.val_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hJU
      (hy.of_le (by exact_mod_cast Nat.le_of_lt k.isLt)) ht]
  · rw [iteratedDerivWithin_eq_iteratedDeriv hJU hy ht]

/-- Concrete witness: `![Real.cos, Real.sin]` solves `y'' + y = 0` on `Set.univ`. -/
theorem isMonicNthOrderSolWithin_cos_sin (j : Fin 2) :
    IsMonicNthOrderSolWithin 2 ![fun _ : ℝ ↦ (1 : ℝ), fun _ : ℝ ↦ (0 : ℝ)] 0 Set.univ
      (![Real.cos, Real.sin] j) := by
  have hJU : UniqueDiffOn ℝ (Set.univ : Set ℝ) := uniqueDiffOn_univ
  fin_cases j
  · refine ⟨HasIteratedDerivWithinOn.of_contDiff hJU Real.contDiff_cos, fun t _ ↦ ?_⟩
    have hcos : deriv Real.cos = fun x ↦ -Real.sin x :=
      funext fun x ↦ Real.deriv_cos (x := x)
    have h2 : iteratedDerivWithin 2 Real.cos Set.univ t = -Real.cos t := by
      rw [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_one, hcos]
      change deriv (-Real.sin) t = -Real.cos t
      exact (Real.hasDerivAt_sin t).neg.deriv
    simp [monicNthOrderOpWithin_apply, Fin.sum_univ_two, h2]
  · refine ⟨HasIteratedDerivWithinOn.of_contDiff hJU Real.contDiff_sin, fun t _ ↦ ?_⟩
    have h2 : iteratedDerivWithin 2 Real.sin Set.univ t = -Real.sin t := by
      rw [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
        Real.deriv_cos]
    simp [monicNthOrderOpWithin_apply, Fin.sum_univ_two, h2]

/-- Concrete witness: the Wronskian determinant of `![Real.cos, Real.sin]` on `Set.univ` is
identically `1`. -/
theorem wronskianDetWithin_cos_sin (t : ℝ) :
    wronskianDetWithin 2 ![Real.cos, Real.sin] Set.univ t = 1 := by
  rw [wronskianDetWithin_apply, Matrix.det_fin_two]
  simp only [wronskianMatrixWithin_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, iteratedDerivWithin_univ, iteratedDeriv_zero,
    iteratedDeriv_one, Real.deriv_cos, Real.deriv_sin]
  have h := Real.cos_sq_add_sin_sq t
  nlinarith

/-- Concrete spanning witness: every solution of `y'' + y = 0` on `Set.univ` is uniquely a linear
combination of `Real.cos` and `Real.sin`. -/
theorem exists_unique_cos_sin_comb {y : ℝ → ℝ}
    (hy : IsMonicNthOrderSolWithin 2 ![fun _ : ℝ ↦ (1 : ℝ), fun _ : ℝ ↦ (0 : ℝ)] 0 Set.univ y) :
    ∃! c : Fin 2 → ℝ, ∀ t : ℝ, y t = c 0 * Real.cos t + c 1 * Real.sin t := by
  have ha : ∀ k : Fin 2,
      ContinuousOn (![fun _ : ℝ ↦ (1 : ℝ), fun _ : ℝ ↦ (0 : ℝ)] k) Set.univ := by
    intro k; fin_cases k <;> exact continuousOn_const
  have h := exists_unique_linear_comb_of_wronskianDetWithin_ne_zero ordConnected_univ
    uniqueDiffOn_univ ha isMonicNthOrderSolWithin_cos_sin (Set.mem_univ 0)
    (by rw [wronskianDetWithin_cos_sin]; exact one_ne_zero) hy
  simpa [Fin.sum_univ_two] using h

end BridgesAndWitness

end ODE
