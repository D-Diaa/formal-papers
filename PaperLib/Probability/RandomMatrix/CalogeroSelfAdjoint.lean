module

public import PaperLib.Probability.RandomMatrix.CalogeroSutherlandTorus
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Self-Adjointness of the Calogero–Sutherland Operator on the Torus

This module establishes the formal `L²` symmetry (self-adjointness) of the trigonometric
Calogero–Sutherland differential-difference operator `calogeroSuthOp` on symmetric multivariate
polynomials over `ℂ` evaluated on the `d`-torus `[0, 2π]^d` with respect to the circular β-ensemble
weight `∏ a < b, |2 sin((φ_a - φ_b)/2)|^(2θ)` for `θ ≥ 1/2`.

Main result (under standard Lean axioms):
* `ProbabilityTheory.calogeroSuthOp_selfAdjoint_torus`: self-adjointness of `calogeroSuthOp`
  against `starRingEnd ℂ` on symmetric polynomials over the torus `[0, 2π]^d`.
-/

public section

noncomputable section

namespace ProbabilityTheory

open MvPolynomial MeasureTheory Filter Topology

/-! ### Torus evaluation and partial derivatives along coordinates -/

private def torusBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)

private def torusEval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun a ↦ Complex.exp (Complex.I * (φ a : ℂ))) P

private def torusEvalConj {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ) : ℂ :=
  starRingEnd ℂ (torusEval Q φ)

private theorem measurableSet_torusBox (d : ℕ) : MeasurableSet (torusBox d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private theorem isCompact_torusBox (d : ℕ) : IsCompact (torusBox d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem volume_torusBox_lt_top (d : ℕ) : volume (torusBox d) < ⊤ :=
  (isCompact_torusBox d).measure_lt_top

private theorem torusEval_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ) :
    torusEval (P + Q) φ = torusEval P φ + torusEval Q φ := by
  simp [torusEval]

private theorem continuous_torusEval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (torusEval P) := by
  have hterm : ∀ m : Fin d →₀ ℕ,
      Continuous fun φ : Fin d → ℝ ↦
        P.coeff m * ∏ a : Fin d, (Complex.exp (Complex.I * (φ a : ℂ))) ^ m a := by
    intro m
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun a _ ↦ ?_)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a)))).pow (m a)
  have hsum : (torusEval P : (Fin d → ℝ) → ℂ) =
      fun φ ↦ ∑ m ∈ P.support,
        P.coeff m * ∏ a : Fin d, (Complex.exp (Complex.I * (φ a : ℂ))) ^ m a := by
    ext φ
    simp [torusEval, MvPolynomial.eval_eq']
  rw [hsum]
  exact continuous_finsetSum P.support fun m _ ↦ hterm m

private theorem continuous_torusEvalConj {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    Continuous (torusEvalConj Q) :=
  Complex.continuous_conj.comp (continuous_torusEval Q)

private theorem norm_torusEval_le {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Fin d → ℝ, ‖torusEval P φ‖ ≤ C := by
  refine ⟨∑ m ∈ P.support, ‖P.coeff m‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun φ ↦ ?_⟩
  rw [torusEval, MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_mul, norm_prod]
  have hprod : ∏ a : Fin d, ‖(Complex.exp (Complex.I * (φ a : ℂ))) ^ m a‖ = 1 := by
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [norm_pow, mul_comm Complex.I (φ a : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hprod, mul_one]

private theorem norm_torusEvalConj_le {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Fin d → ℝ, ‖torusEvalConj Q φ‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := norm_torusEval_le Q
  refine ⟨C, hC0, fun φ ↦ ?_⟩
  rw [torusEvalConj, Complex.norm_conj]
  exact hC φ

private theorem torusEval_update_two_pi {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ)
    (a : Fin d) :
    torusEval P (Function.update φ a (2 * Real.pi)) = torusEval P (Function.update φ a 0) := by
  have harg : (fun b : Fin d ↦
      Complex.exp (Complex.I * (Function.update φ a (2 * Real.pi) b : ℂ))) =
      fun b : Fin d ↦ Complex.exp (Complex.I * (Function.update φ a 0 b : ℂ)) := by
    ext b
    by_cases hba : b = a
    · rw [hba]
      simp only [Function.update_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h2pi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h2pi, Complex.exp_two_pi_mul_I]
    · simp only [Function.update_of_ne hba]
  simp only [torusEval, harg]

private theorem torusEvalConj_update_two_pi {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ)
    (a : Fin d) :
    torusEvalConj Q (Function.update φ a (2 * Real.pi)) =
      torusEvalConj Q (Function.update φ a 0) := by
  rw [torusEvalConj, torusEvalConj, torusEval_update_two_pi]

private theorem eulerOp_mul {σ R : Type*} [CommRing R] (a : σ) (P Q : MvPolynomial σ R) :
    eulerOp a (P * Q) = eulerOp a P * Q + P * eulerOp a Q := by
  simp only [eulerOp_apply, Derivation.leibniz, smul_eq_mul]
  ring

private theorem hasDerivAt_torusEval_update {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ)
    (a : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ torusEval P (Function.update φ a s))
      (Complex.I * torusEval (eulerOp a P) (Function.update φ a t)) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hconst : (fun s ↦ torusEval (C c) (Function.update φ a s)) = fun _ ↦ c := by
      ext s; simp [torusEval]
    have h0 : eulerOp a (C c : MvPolynomial (Fin d) ℂ) = 0 := by
      simp [eulerOp_apply]
    rw [hconst, h0]
    simpa [torusEval] using hasDerivAt_const t c
  | add P Q hP hQ =>
    have hadd : (fun s ↦ torusEval (P + Q) (Function.update φ a s)) =
        fun s ↦ torusEval P (Function.update φ a s) + torusEval Q (Function.update φ a s) := by
      ext s; exact torusEval_add P Q _
    rw [hadd, map_add, torusEval_add, mul_add]
    exact hP.add hQ
  | mul_X P b hP =>
    have hX : HasDerivAt (fun s ↦ torusEval (X b) (Function.update φ a s))
        (Complex.I * torusEval (eulerOp a (X b)) (Function.update φ a t)) t := by
      by_cases hba : b = a
      · subst hba
        have hfn : (fun s : ℝ ↦ torusEval (X b) (Function.update φ b s)) =
            fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) := by
          ext s; simp [torusEval]
        have heul : eulerOp b (X b : MvPolynomial (Fin d) ℂ) = X b := by
          simp [eulerOp_apply]
        rw [hfn, heul]
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
        have hexp := hlin.cexp
        convert hexp using 1
        simp [torusEval, mul_comm]
      · have hfn : (fun s ↦ torusEval (X b) (Function.update φ a s)) =
            fun _ ↦ Complex.exp (Complex.I * (φ b : ℂ)) := by
          ext s; simp [torusEval, hba]
        have heul : eulerOp a (X b : MvPolynomial (Fin d) ℂ) = 0 := by
          simp [eulerOp_apply, MvPolynomial.pderiv_X_of_ne hba]
        rw [hfn, heul]
        simpa [torusEval] using hasDerivAt_const t (Complex.exp (Complex.I * (φ b : ℂ)))
    have hmul : (fun s ↦ torusEval (P * X b) (Function.update φ a s)) =
        fun s ↦ torusEval P (Function.update φ a s) * torusEval (X b) (Function.update φ a s) := by
      ext s; simp [torusEval]
    rw [hmul, eulerOp_mul, torusEval_add]
    have hres := hP.mul hX
    convert hres using 1
    simp only [torusEval, map_mul]
    ring

private theorem hasDerivAt_torusEvalConj_update {d : ℕ} (Q : MvPolynomial (Fin d) ℂ)
    (φ : Fin d → ℝ) (a : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ torusEvalConj Q (Function.update φ a s))
      (-Complex.I * torusEvalConj (eulerOp a Q) (Function.update φ a t)) t := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_torusEval_update Q φ a t)
  have hfn : (Complex.conjCLE ∘ fun s ↦ torusEval Q (Function.update φ a s)) =
      fun s ↦ torusEvalConj Q (Function.update φ a s) := by
    ext s
    exact Complex.conjCLE_apply _
  rw [hfn] at h
  convert h using 1
  simp [torusEvalConj]

/-! ### Smooth ε-regularized pair weights and their derivatives -/

private def pairBase {d : ℕ} (φ : Fin d → ℝ) (a b : Fin d) : ℝ :=
  4 * Real.sin ((φ a - φ b) / 2) ^ 2

private def upperPairs (d : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private def regFactor {d : ℕ} (ε : ℝ) (φ : Fin d → ℝ) (a b : Fin d) : ℝ :=
  pairBase φ a b / (pairBase φ a b + ε ^ 2)

private def wReg {d : ℕ} (θ ε : ℝ) (φ : Fin d → ℝ) : ℝ :=
  ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (pairBase φ a b + ε ^ 2) ^ θ

private theorem pairBase_nonneg {d : ℕ} (φ : Fin d → ℝ) (a b : Fin d) : 0 ≤ pairBase φ a b :=
  mul_nonneg (by norm_num) (sq_nonneg _)

private theorem pairBase_le_four {d : ℕ} (φ : Fin d → ℝ) (a b : Fin d) : pairBase φ a b ≤ 4 := by
  have hsq : Real.sin ((φ a - φ b) / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  dsimp [pairBase]
  linarith

private theorem pairBase_symm {d : ℕ} (φ : Fin d → ℝ) (a b : Fin d) :
    pairBase φ a b = pairBase φ b a := by
  dsimp [pairBase]
  have hneg : (φ a - φ b) / 2 = -((φ b - φ a) / 2) := by ring
  rw [hneg, Real.sin_neg, neg_sq]

private theorem pairBase_eq_two_abs_sin_sq {d : ℕ} (φ : Fin d → ℝ) (a b : Fin d) :
    (2 * |Real.sin ((φ a - φ b) / 2)|) ^ 2 = pairBase φ a b := by
  dsimp [pairBase]
  rw [mul_pow, sq_abs]
  ring

private theorem pairBase_add_sq_pos {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (φ : Fin d → ℝ) (a b : Fin d) :
    0 < pairBase φ a b + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (pairBase_nonneg φ a b) (sq_pos_of_ne_zero hε)

private theorem continuous_pairBase {d : ℕ} (a b : Fin d) :
    Continuous fun φ : Fin d → ℝ ↦ pairBase φ a b := by
  dsimp [pairBase]
  exact continuous_const.mul
    ((Real.continuous_sin.comp (((continuous_apply a).sub (continuous_apply b)).div_const 2)).pow 2)

private theorem regFactor_nonneg {d : ℕ} {ε : ℝ} (φ : Fin d → ℝ) (a b : Fin d) :
    0 ≤ regFactor ε φ a b :=
  div_nonneg (pairBase_nonneg φ a b) (add_nonneg (pairBase_nonneg φ a b) (sq_nonneg ε))

private theorem regFactor_le_one {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (φ : Fin d → ℝ) (a b : Fin d) :
    regFactor ε φ a b ≤ 1 := by
  dsimp [regFactor]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg ε))
    (pairBase_add_sq_pos hε φ a b).le

private theorem wReg_eq_prod_upperPairs {d : ℕ} (θ ε : ℝ) (φ : Fin d → ℝ) :
    wReg θ ε φ = ∏ p ∈ upperPairs d, (pairBase φ p.1 p.2 + ε ^ 2) ^ θ := by
  dsimp [wReg, upperPairs]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext b
  simp

private theorem continuous_wReg {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (ε : ℝ) :
    Continuous (wReg (d := d) θ ε) := by
  change Continuous fun φ : Fin d → ℝ ↦
    ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (pairBase φ a b + ε ^ 2) ^ θ
  refine continuous_finsetProd Finset.univ fun a _ ↦
    continuous_finsetProd (Finset.Ioi a) fun b _ ↦ ?_
  exact ((continuous_pairBase a b).add continuous_const).rpow_const fun _ ↦ Or.inr hθ

private theorem continuous_wReg_of_ne_zero {d : ℕ} (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (wReg (d := d) θ ε) := by
  change Continuous fun φ : Fin d → ℝ ↦
    ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (pairBase φ a b + ε ^ 2) ^ θ
  refine continuous_finsetProd Finset.univ fun a _ ↦
    continuous_finsetProd (Finset.Ioi a) fun b _ ↦ ?_
  exact ((continuous_pairBase a b).add continuous_const).rpow_const fun φ ↦
    Or.inl (pairBase_add_sq_pos hε φ a b).ne'

private theorem wReg_nonneg {d : ℕ} (θ ε : ℝ) (φ : Fin d → ℝ) : 0 ≤ wReg θ ε φ :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    Real.rpow_nonneg (add_nonneg (pairBase_nonneg _ _ _) (sq_nonneg _)) _

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 x (Finset.mem_insert_self x s)).trans (hfg x (Finset.mem_insert_self x s)))

private theorem wReg_le_const {d : ℕ} {θ ε : ℝ} (hθ : 0 ≤ θ) (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε)
    (φ : Fin d → ℝ) :
    wReg θ ε φ ≤ ∏ _a : Fin d, ∏ _b ∈ Finset.Ioi _a, (5 : ℝ) ^ θ := by
  refine finset_prod_le_prod_nonneg Finset.univ _ _
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (add_nonneg (pairBase_nonneg _ _ _) (sq_nonneg _)) _)
    fun a _ ↦ ?_
  refine finset_prod_le_prod_nonneg (Finset.Ioi a) _ _
    (fun _ _ ↦ Real.rpow_nonneg (add_nonneg (pairBase_nonneg _ _ _) (sq_nonneg _)) _)
    fun b _ ↦ ?_
  refine Real.rpow_le_rpow (add_nonneg (pairBase_nonneg _ _ _) (sq_nonneg _)) ?_ hθ
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  linarith [pairBase_le_four φ a b]

private theorem pairBase_update_two_pi {d : ℕ} (φ : Fin d → ℝ) (a i j : Fin d) :
    pairBase (Function.update φ a (2 * Real.pi)) i j =
      pairBase (Function.update φ a 0) i j := by
  dsimp [pairBase]
  by_cases hia : i = a <;> by_cases hja : j = a
  · rw [hia, hja]; simp
  · rw [hia]
    simp only [Function.update_self, Function.update_of_ne hja]
    have harg : (2 * Real.pi - φ j) / 2 = (0 - φ j) / 2 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, neg_sq]
  · rw [hja]
    simp only [Function.update_of_ne hia, Function.update_self]
    have harg : (φ i - 2 * Real.pi) / 2 = (φ i - 0) / 2 - Real.pi := by ring
    rw [harg, Real.sin_sub_pi, neg_sq]
  · simp only [Function.update_of_ne hia, Function.update_of_ne hja]

private theorem wReg_update_two_pi {d : ℕ} (θ ε : ℝ) (φ : Fin d → ℝ) (a : Fin d) :
    wReg θ ε (Function.update φ a (2 * Real.pi)) = wReg θ ε (Function.update φ a 0) := by
  dsimp [wReg]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pairBase_update_two_pi]

private theorem hasDerivAt_pairBase_left (c t : ℝ) :
    HasDerivAt (fun s ↦ 4 * Real.sin ((s - c) / 2) ^ 2) (2 * Real.sin (t - c)) t := by
  have h1 : HasDerivAt (fun s ↦ (s - c) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).sub_const c).div_const 2
  have h2 : HasDerivAt (fun s ↦ Real.sin ((s - c) / 2))
      (Real.cos ((t - c) / 2) * (1 / 2)) t := h1.sin
  have h3 : HasDerivAt (fun s ↦ Real.sin ((s - c) / 2) ^ 2)
      (Real.cos ((t - c) / 2) * (1 / 2) * Real.sin ((t - c) / 2) +
        Real.sin ((t - c) / 2) * (Real.cos ((t - c) / 2) * (1 / 2))) t := by
    convert h2.mul h2 using 1
    ext s
    simp [sq]
  have h4 := h3.const_mul 4
  convert h4 using 1
  have hsin : Real.sin (t - c) = 2 * Real.sin ((t - c) / 2) * Real.cos ((t - c) / 2) := by
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      Real.sin_two_mul ((t - c) / 2)
  rw [hsin]
  ring

private theorem hasDerivAt_pairBase_update {d : ℕ} (φ : Fin d → ℝ) (a i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ pairBase (Function.update φ a s) i j)
      (if i = a ∧ j ≠ a then 2 * Real.sin (t - φ j)
        else if j = a ∧ i ≠ a then 2 * Real.sin (t - φ i) else 0) t := by
  by_cases hia : i = a <;> by_cases hja : j = a
  · rw [hia, hja]
    have hfn : (fun s ↦ pairBase (Function.update φ a s) a a) = fun _ ↦ 0 := by
      ext s; simp [pairBase]
    rw [hfn]
    simpa using hasDerivAt_const t (0 : ℝ)
  · rw [hia]
    have hfn : (fun s ↦ pairBase (Function.update φ a s) a j) =
        fun s ↦ 4 * Real.sin ((s - φ j) / 2) ^ 2 := by
      ext s; simp [pairBase, hja]
    rw [hfn]
    simpa [hja] using hasDerivAt_pairBase_left (φ j) t
  · rw [hja]
    have hfn : (fun s ↦ pairBase (Function.update φ a s) i a) =
        fun s ↦ 4 * Real.sin ((s - φ i) / 2) ^ 2 := by
      ext s
      rw [pairBase_symm]
      simp [pairBase, hia]
    rw [hfn]
    have hif : (if i = a ∧ a ≠ a then 2 * Real.sin (t - φ a)
        else if a = a ∧ i ≠ a then 2 * Real.sin (t - φ i) else 0) = 2 * Real.sin (t - φ i) := by
      simp [hia]
    rw [hif]
    exact hasDerivAt_pairBase_left (φ i) t
  · have hfn : (fun s ↦ pairBase (Function.update φ a s) i j) =
        fun _ ↦ pairBase φ i j := by
      ext s; simp [pairBase, hia, hja]
    rw [hfn]
    simpa [hia, hja] using hasDerivAt_const t (pairBase φ i j)

private theorem sum_upperPairs_split {d : ℕ} (a : Fin d) (G : Fin d → ℝ) :
    ∑ p ∈ upperPairs d, (if p.1 = a then G p.2 else if p.2 = a then G p.1 else 0) =
      ∑ b ∈ Finset.univ.erase a, G b := by
  dsimp [upperPairs]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ i j : Fin d,
      (if i < j then (if i = a then G j else if j = a then G i else 0) else 0) =
        (if i = a ∧ a < j then G j else 0) + (if j = a ∧ i < a then G i else 0) := by
    intro i j
    by_cases hij : i < j
    · by_cases hia : i = a
      · have hja : j ≠ a := by rw [← hia]; exact ne_of_gt hij
        simp [hia, hja]
      · by_cases hja : j = a
        · simp [hia, hja]
        · simp [hia, hja]
    · by_cases hia : i = a
      · simp [hia]
      · by_cases hja : j = a
        · simp [hia, hja]
        · simp [hia, hja]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hIoi : Finset.Ioi a = Finset.univ.filter fun j ↦ a < j := by ext j; simp
  have hIio : Finset.Iio a = Finset.univ.filter fun i ↦ i < a := by ext i; simp
  have h1 : ∑ i : Fin d, ∑ j : Fin d, (if i = a ∧ a < j then G j else 0) =
      ∑ j ∈ Finset.Ioi a, G j := by
    have hrew : ∀ i : Fin d,
        (∑ j : Fin d, (if i = a ∧ a < j then G j else 0)) =
          if i = a then ∑ j ∈ Finset.Ioi a, G j else 0 := by
      intro i
      by_cases hia : i = a
      · rw [hia, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), hIoi, Finset.sum_filter]
        simp
      · simp [hia]
    simp_rw [hrew, Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_univ a)).elim
  have h2 : ∑ i : Fin d, ∑ j : Fin d, (if j = a ∧ i < a then G i else 0) =
      ∑ i ∈ Finset.Iio a, G i := by
    rw [Finset.sum_comm]
    have hrew : ∀ j : Fin d,
        (∑ i : Fin d, (if j = a ∧ i < a then G i else 0)) =
          if j = a then ∑ i ∈ Finset.Iio a, G i else 0 := by
      intro j
      by_cases hja : j = a
      · rw [hja, ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), hIio, Finset.sum_filter]
        simp
      · simp [hja]
    simp_rw [hrew, Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_univ a)).elim
  rw [h1, h2]
  have hunion : Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a := by
    ext b
    simp [Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, ne_comm]
  have hdisj : Disjoint (Finset.Ioi a) (Finset.Iio a) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [Finset.mem_Ioi] at hb1
    rw [Finset.mem_Iio] at hb2
    exact lt_asymm hb1 hb2
  rw [← hunion, Finset.sum_union hdisj]

private def derivWeightCoeff {d : ℕ} (ε : ℝ) (φ : Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, (2 * Real.sin (φ a - φ b)) / (pairBase φ a b + ε ^ 2)

private theorem continuous_derivWeightCoeff {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (a : Fin d) :
    Continuous (fun φ ↦ derivWeightCoeff ε φ a) := by
  dsimp [derivWeightCoeff]
  refine continuous_finsetSum (Finset.univ.erase a) fun b _ ↦ ?_
  refine Continuous.div ?_ ((continuous_pairBase a b).add continuous_const) fun φ ↦
    (pairBase_add_sq_pos hε φ a b).ne'
  exact continuous_const.mul
    (Real.continuous_sin.comp ((continuous_apply a).sub (continuous_apply b)))

private theorem hasDerivAt_wReg_update {d : ℕ} (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (φ : Fin d → ℝ) (a : Fin d) (t : ℝ) :
    HasDerivAt (fun s ↦ wReg θ ε (Function.update φ a s))
      (wReg θ ε (Function.update φ a t) * θ *
        derivWeightCoeff ε (Function.update φ a t) a) t := by
  have hfn : (fun s ↦ wReg θ ε (Function.update φ a s)) =
      fun s ↦ ∏ p ∈ upperPairs d, (pairBase (Function.update φ a s) p.1 p.2 + ε ^ 2) ^ θ := by
    ext s; exact wReg_eq_prod_upperPairs θ ε _
  rw [hfn]
  have hterm : ∀ p ∈ upperPairs d,
      HasDerivAt (fun s ↦ (pairBase (Function.update φ a s) p.1 p.2 + ε ^ 2) ^ θ)
        ((pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2) ^ θ *
          (θ * (if p.1 = a then 2 * Real.sin (t - φ p.2)
            else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) /
            (pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2))) t := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hp_lt
    have hbase := (hasDerivAt_pairBase_update φ a p.1 p.2 t).add_const (ε ^ 2)
    have hpos : 0 < pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2 :=
      pairBase_add_sq_pos hε _ _ _
    have hrpow := HasDerivAt.rpow_const hbase (p := θ) (Or.inl hpos.ne')
    convert hrpow using 1
    have hif : (if p.1 = a ∧ p.2 ≠ a then 2 * Real.sin (t - φ p.2)
        else if p.2 = a ∧ p.1 ≠ a then 2 * Real.sin (t - φ p.1) else 0) =
        (if p.1 = a then 2 * Real.sin (t - φ p.2)
          else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) := by
      by_cases h1 : p.1 = a
      · have h2 : p.2 ≠ a := fun h2 ↦ hne (h1.trans h2.symm)
        simp [h1, h2]
      · by_cases h2 : p.2 = a
        · simp [h1, h2]
        · simp [h1, h2]
    rw [hif, Real.rpow_sub hpos, Real.rpow_one]
    ring
  have hprod := HasDerivAt.fun_finsetProd hterm
  convert hprod using 1
  rw [wReg_eq_prod_upperPairs]
  have hsum_term : ∀ p ∈ upperPairs d,
      (∏ q ∈ (upperPairs d).erase p,
          (pairBase (Function.update φ a t) q.1 q.2 + ε ^ 2) ^ θ) •
        ((pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2) ^ θ *
          (θ * (if p.1 = a then 2 * Real.sin (t - φ p.2)
            else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) /
            (pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2))) =
        (∏ q ∈ upperPairs d, (pairBase (Function.update φ a t) q.1 q.2 + ε ^ 2) ^ θ) * θ *
          ((if p.1 = a then 2 * Real.sin (t - φ p.2)
            else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) /
            (pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2)) := by
    intro p hp
    rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul (upperPairs d) _ hp]
    ring
  rw [Finset.sum_congr rfl hsum_term, ← Finset.mul_sum]
  congr 1
  have hmatch : ∑ p ∈ upperPairs d,
      ((if p.1 = a then 2 * Real.sin (t - φ p.2)
        else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) /
        (pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2)) =
      derivWeightCoeff ε (Function.update φ a t) a := by
    let G : Fin d → ℝ := fun b ↦
      (2 * Real.sin (t - Function.update φ a t b)) /
        (pairBase (Function.update φ a t) a b + ε ^ 2)
    have hrew : ∀ p ∈ upperPairs d,
        ((if p.1 = a then 2 * Real.sin (t - φ p.2)
          else if p.2 = a then 2 * Real.sin (t - φ p.1) else 0) /
          (pairBase (Function.update φ a t) p.1 p.2 + ε ^ 2)) =
          (if p.1 = a then G p.2 else if p.2 = a then G p.1 else 0) := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := ne_of_lt hp_lt
      by_cases h1 : p.1 = a
      · have h2 : p.2 ≠ a := fun h2 ↦ hne (h1.trans h2.symm)
        simp [G, h1, h2]
      · by_cases h2 : p.2 = a
        · simp [G, h1, h2, pairBase_symm (Function.update φ a t) p.1 a]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hrew, sum_upperPairs_split a G]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    simp [G, hba]
  exact hmatch.symm

/-! ### Fubini and 1D integration by parts on the torus -/

private theorem setIntegral_eq_zero_of_hasDerivAt_periodic {n : ℕ} (a : Fin (n + 1))
    {H F : (Fin (n + 1) → ℝ) → ℂ} (hF_cont : Continuous F)
    (hH_deriv : ∀ (φ : Fin (n + 1) → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ H (Function.update φ a s)) (F (Function.update φ a t)) t)
    (hH_per : ∀ φ : Fin (n + 1) → ℝ,
      H (Function.update φ a (2 * Real.pi)) = H (Function.update φ a 0)) :
    ∫ φ in torusBox (n + 1), F φ = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a
  let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a
  have hpre : e ⁻¹' (I ×ˢ torusBox n) = torusBox (n + 1) := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_prod, torusBox, Set.mem_pi, Set.mem_univ, true_implies,
      e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨ha, hrest⟩ i
      by_cases hia : i = a
      · rw [hia]; exact ha
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hia
        rw [← hj]
        exact hrest j
    · intro h
      exact ⟨h a, fun j ↦ h (a.succAbove j)⟩
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro i
    by_cases hia : i = a
    · rw [hia]
      have hfn : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p a) = Prod.fst := by
        ext p
        exact congrArg Prod.fst (e.apply_symm_apply p)
      rw [hfn]
      exact continuous_fst
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hia
      rw [← hj]
      have hfn : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p (a.succAbove j)) = fun p ↦ p.2 j := by
        ext p
        exact congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
      rw [hfn]
      exact (continuous_apply j).comp continuous_snd
  have h_eq1 : ∫ φ in torusBox (n + 1), F φ =
      ∫ p in I ×ˢ torusBox n, F (e.symm p) := by
    rw [← hpre]
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ F (e.symm p))
      (I ×ˢ torusBox n)
    simpa using h
  have h_eq2 : ∫ p in I ×ˢ torusBox n, F (e.symm p) =
      ∫ y in torusBox n, ∫ t in I, F (e.symm (t, y)) := by
    have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume :=
      MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)
    have hswap := MeasureTheory.setIntegral_prod_swap I (torusBox n)
      (fun p : ℝ × (Fin n → ℝ) ↦ F (e.symm p)) (μ := volume) (ν := volume)
    rw [hvol, ← hswap]
    have hF_int_swap : IntegrableOn (fun q : (Fin n → ℝ) × ℝ ↦ F (e.symm q.swap))
        (torusBox n ×ˢ I) :=
      (hF_cont.comp (he_symm_cont.comp continuous_swap)).continuousOn.integrableOn_compact
        ((isCompact_torusBox n).prod isCompact_Icc)
    exact MeasureTheory.setIntegral_prod (fun q : (Fin n → ℝ) × ℝ ↦ F (e.symm q.swap))
      hF_int_swap
  have h_slice : ∀ y : Fin n → ℝ, ∫ t in I, F (e.symm (t, y)) = 0 := by
    intro y
    let φ₀ := e.symm (0, y)
    have h0_snd : a.removeNth φ₀ = y := congrArg Prod.snd (e.apply_symm_apply (0, y))
    have hupd : ∀ s : ℝ, Function.update φ₀ a s = e.symm (s, y) := by
      intro s
      apply e.injective
      rw [e.apply_symm_apply]
      ext1
      · simp [e]
      · simp [e, h0_snd]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s ↦ H (e.symm (s, y))) (F (e.symm (t, y))) t := by
      intro t _
      have h := hH_deriv φ₀ t
      simpa [hupd] using h
    have hint : IntervalIntegrable (fun t ↦ F (e.symm (t, y))) volume 0 (2 * Real.pi) :=
      (hF_cont.comp (he_symm_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        0 (2 * Real.pi)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper_y : H (e.symm (2 * Real.pi, y)) = H (e.symm (0, y)) := by
      simpa [hupd] using hH_per φ₀
    rw [hper_y, sub_self]
  rw [h_eq1, h_eq2]
  simp [h_slice]

private theorem ibp_euler_step {n : ℕ} (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (P Q : MvPolynomial (Fin (n + 1)) ℂ) (a : Fin (n + 1)) :
    ∫ φ in torusBox (n + 1),
        torusEval (eulerOp a P) φ * torusEvalConj (eulerOp a Q) φ * (wReg θ ε φ : ℂ) =
      ∫ φ in torusBox (n + 1),
        (torusEval (eulerOp a (eulerOp a P)) φ -
          Complex.I * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ) *
          torusEvalConj Q φ * (wReg θ ε φ : ℂ) := by
  let H : (Fin (n + 1) → ℝ) → ℂ := fun φ ↦
    torusEval (eulerOp a P) φ * torusEvalConj Q φ * (wReg θ ε φ : ℂ)
  let F : (Fin (n + 1) → ℝ) → ℂ := fun φ ↦
    (Complex.I * torusEval (eulerOp a (eulerOp a P)) φ) * torusEvalConj Q φ * (wReg θ ε φ : ℂ) +
      torusEval (eulerOp a P) φ * (-Complex.I * torusEvalConj (eulerOp a Q) φ) *
        (wReg θ ε φ : ℂ) +
      torusEval (eulerOp a P) φ * torusEvalConj Q φ *
        ((wReg θ ε φ : ℂ) * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ))
  have hW_cont : Continuous fun φ : Fin (n + 1) → ℝ ↦ (wReg θ ε φ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_wReg_of_ne_zero θ hε)
  have hF_cont : Continuous F := by
    change Continuous fun φ : Fin (n + 1) → ℝ ↦
      (Complex.I * torusEval (eulerOp a (eulerOp a P)) φ) * torusEvalConj Q φ * (wReg θ ε φ : ℂ) +
        torusEval (eulerOp a P) φ * (-Complex.I * torusEvalConj (eulerOp a Q) φ) *
          (wReg θ ε φ : ℂ) +
        torusEval (eulerOp a P) φ * torusEvalConj Q φ *
          ((wReg θ ε φ : ℂ) * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ))
    have hc1 : Continuous fun φ : Fin (n + 1) → ℝ ↦
        (Complex.I * torusEval (eulerOp a (eulerOp a P)) φ) * torusEvalConj Q φ *
          (wReg θ ε φ : ℂ) :=
      ((continuous_const.mul (continuous_torusEval (eulerOp a (eulerOp a P)))).mul
        (continuous_torusEvalConj Q)).mul hW_cont
    have hc2 : Continuous fun φ : Fin (n + 1) → ℝ ↦
        torusEval (eulerOp a P) φ * (-Complex.I * torusEvalConj (eulerOp a Q) φ) *
          (wReg θ ε φ : ℂ) :=
      ((continuous_torusEval (eulerOp a P)).mul
        (continuous_const.mul (continuous_torusEvalConj (eulerOp a Q)))).mul hW_cont
    have hc3 : Continuous fun φ : Fin (n + 1) → ℝ ↦
        torusEval (eulerOp a P) φ * torusEvalConj Q φ *
          ((wReg θ ε φ : ℂ) * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ)) :=
      ((continuous_torusEval (eulerOp a P)).mul (continuous_torusEvalConj Q)).mul
        ((hW_cont.mul continuous_const).mul
          (Complex.continuous_ofReal.comp (continuous_derivWeightCoeff hε a)))
    exact (hc1.add hc2).add hc3
  have hH_deriv : ∀ (φ : Fin (n + 1) → ℝ) (t : ℝ),
      HasDerivAt (fun s ↦ H (Function.update φ a s)) (F (Function.update φ a t)) t := by
    intro φ t
    have h1 := hasDerivAt_torusEval_update (eulerOp a P) φ a t
    have h2 := hasDerivAt_torusEvalConj_update Q φ a t
    have h3 := (hasDerivAt_wReg_update θ hε φ a t).ofReal_comp
    have h123 := (h1.mul h2).mul h3
    dsimp only [Pi.mul_apply] at h123
    convert h123 using 1
    dsimp only [F]
    push_cast
    ring
  have hH_per : ∀ φ : Fin (n + 1) → ℝ,
      H (Function.update φ a (2 * Real.pi)) = H (Function.update φ a 0) := by
    intro φ
    dsimp [H]
    rw [torusEval_update_two_pi, torusEvalConj_update_two_pi, wReg_update_two_pi]
  have hzero : ∫ φ in torusBox (n + 1), F φ = 0 :=
    setIntegral_eq_zero_of_hasDerivAt_periodic a hF_cont hH_deriv hH_per
  have hzero_mul : ∫ φ in torusBox (n + 1), (-Complex.I) * F φ = 0 := by
    rw [MeasureTheory.integral_const_mul, hzero, mul_zero]
  let lhsFn : (Fin (n + 1) → ℝ) → ℂ := fun φ ↦
    (torusEval (eulerOp a (eulerOp a P)) φ -
      Complex.I * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ) *
      torusEvalConj Q φ * (wReg θ ε φ : ℂ)
  let rhsFn : (Fin (n + 1) → ℝ) → ℂ := fun φ ↦
    torusEval (eulerOp a P) φ * torusEvalConj (eulerOp a Q) φ * (wReg θ ε φ : ℂ)
  have hdiff : (fun φ ↦ (-Complex.I) * F φ) = fun φ ↦ lhsFn φ - rhsFn φ := by
    ext φ
    dsimp [F, lhsFn, rhsFn]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hlhs_int : IntegrableOn lhsFn (torusBox (n + 1)) := by
    have hcont : Continuous lhsFn :=
      (((continuous_torusEval _).sub
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_derivWeightCoeff hε a))).mul
          (continuous_torusEval _))).mul (continuous_torusEvalConj _)).mul hW_cont
    exact hcont.continuousOn.integrableOn_compact (isCompact_torusBox (n + 1))
  have hrhs_int : IntegrableOn rhsFn (torusBox (n + 1)) := by
    have hcont : Continuous rhsFn :=
      ((continuous_torusEval _).mul (continuous_torusEvalConj _)).mul hW_cont
    exact hcont.continuousOn.integrableOn_compact (isCompact_torusBox (n + 1))
  rw [hdiff, MeasureTheory.integral_sub hlhs_int hrhs_int] at hzero_mul
  exact (sub_eq_zero.mp hzero_mul).symm

/-! ### Pairwise trigonometric identity and regularized operator identity -/

private theorem trig_pair_identity (x y : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))) *
        (-Complex.I * ((2 * Real.sin (x - y) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * (y : ℂ))) *
        ((4 * Real.sin ((x - y) / 2) ^ 2 : ℝ) : ℂ) := by
  let u : ℝ := (x + y) / 2
  let v : ℝ := (x - y) / 2
  have hx : x = u + v := by dsimp [u, v]; ring
  have hy : y = u - v := by dsimp [u, v]; ring
  have hxy : x - y = 2 * v := by dsimp [v]; ring
  have hhalf : (x - y) / 2 = v := rfl
  have hexp_x : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) *
        ((Complex.cos (v : ℂ) : ℂ) + (Complex.sin (v : ℂ) : ℂ) * Complex.I) := by
    rw [hx]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (v : ℂ), Complex.exp_mul_I]
  have hexp_y : Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) *
        ((Complex.cos (v : ℂ) : ℂ) - (Complex.sin (v : ℂ) : ℂ) * Complex.I) := by
    rw [hy]
    push_cast
    have harg : Complex.I * ((u : ℂ) - (v : ℂ)) =
        Complex.I * (u : ℂ) + (-(v : ℂ)) * Complex.I := by ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hsin2 : Real.sin (x - y) = 2 * Real.sin v * Real.cos v := by
    rw [hxy, Real.sin_two_mul]
  rw [hexp_x, hexp_y, hsin2, hhalf]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private theorem regFactor_mul_calogeroPairOp_eq {d : ℕ} (ε : ℝ)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsSymmetric) (φ : Fin d → ℝ) (a b : Fin d) :
    ((regFactor ε φ a b : ℝ) : ℂ) * torusEval (calogeroPairOp a b P) φ =
      (-Complex.I * (((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) /
          ((pairBase φ a b + ε ^ 2 : ℝ) : ℂ))) *
        (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ) := by
  by_cases hsin : Real.sin ((φ a - φ b) / 2) = 0
  · have hpb : pairBase φ a b = 0 := by simp [pairBase, hsin]
    have hreg : regFactor ε φ a b = 0 := by simp [regFactor, hpb]
    have hsin2 : Real.sin (φ a - φ b) = 0 := by
      have harg : φ a - φ b = 2 * ((φ a - φ b) / 2) := by ring
      rw [harg, Real.sin_two_mul, hsin]
      ring
    simp [hreg, hsin2]
  · let z₁ := Complex.exp (Complex.I * (φ a : ℂ))
    let z₂ := Complex.exp (Complex.I * (φ b : ℂ))
    have hz_diff_ne : z₁ - z₂ ≠ 0 := by
      let u : ℝ := (φ a + φ b) / 2
      let v : ℝ := (φ a - φ b) / 2
      have ha : φ a = u + v := by dsimp [u, v]; ring
      have hb : φ b = u - v := by dsimp [u, v]; ring
      have hexp_a : z₁ = Complex.exp (Complex.I * (u : ℂ)) *
          ((Complex.cos (v : ℂ) : ℂ) + (Complex.sin (v : ℂ) : ℂ) * Complex.I) := by
        dsimp [z₁]; rw [ha]; push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (v : ℂ), Complex.exp_mul_I]
      have hexp_b : z₂ = Complex.exp (Complex.I * (u : ℂ)) *
          ((Complex.cos (v : ℂ) : ℂ) - (Complex.sin (v : ℂ) : ℂ) * Complex.I) := by
        dsimp [z₂]; rw [hb]; push_cast
        have harg : Complex.I * ((u : ℂ) - (v : ℂ)) =
            Complex.I * (u : ℂ) + (-(v : ℂ)) * Complex.I := by ring
        rw [harg, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      have hfac : z₁ - z₂ =
          Complex.exp (Complex.I * (u : ℂ)) * (2 * (Real.sin v : ℂ) * Complex.I) := by
        rw [hexp_a, hexp_b, Complex.ofReal_sin]
        ring
      rw [hfac]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsin)) Complex.I_ne_zero)
    have hmul_sub := congrArg (MvPolynomial.eval fun c ↦ Complex.exp (Complex.I * (φ c : ℂ)))
      (calogeroPairOp_mul_sub hP a b)
    have hmul_sub' : (z₁ - z₂) * torusEval (calogeroPairOp a b P) φ =
        (z₁ + z₂) * (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ) := by
      simpa [torusEval, eulerOp_apply, z₁, z₂] using hmul_sub
    have htrig := trig_pair_identity (φ a) (φ b)
    have htrig' : (z₁ - z₂) * (-Complex.I * ((2 * Real.sin (φ a - φ b) : ℝ) : ℂ)) =
        (z₁ + z₂) * (pairBase φ a b : ℂ) := by
      simpa [z₁, z₂, pairBase] using htrig
    apply mul_left_cancel₀ hz_diff_ne
    dsimp [regFactor]
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
    calc
      (z₁ - z₂) * (((pairBase φ a b : ℂ) / ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2)) *
          torusEval (calogeroPairOp a b P) φ)
          = ((pairBase φ a b : ℂ) / ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2)) *
              ((z₁ - z₂) * torusEval (calogeroPairOp a b P) φ) := by ring
      _ = ((pairBase φ a b : ℂ) / ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2)) *
            ((z₁ + z₂) * (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ)) := by
          rw [hmul_sub']
      _ = ((z₁ + z₂) * (pairBase φ a b : ℂ)) / ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2) *
            (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ) := by ring
      _ = ((z₁ - z₂) * (-Complex.I * ((2 * Real.sin (φ a - φ b) : ℝ) : ℂ))) /
              ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2) *
            (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ) := by
          rw [htrig']
      _ = (z₁ - z₂) * ((-Complex.I * (((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) /
              ((pairBase φ a b : ℂ) + (ε : ℂ) ^ 2))) *
            (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ)) := by ring

private theorem sum_derivWeightCoeff_mul {d : ℕ} (ε : ℝ) (φ : Fin d → ℝ) (u : Fin d → ℂ) :
    ∑ a : Fin d, (derivWeightCoeff ε φ a : ℂ) * u a =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
        (((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) / ((pairBase φ a b + ε ^ 2 : ℝ) : ℂ)) *
          (u a - u b) := by
  let K : Fin d → Fin d → ℂ := fun a b ↦
    ((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) / ((pairBase φ a b + ε ^ 2 : ℝ) : ℂ)
  have hK_skew : ∀ a b, K b a = -K a b := by
    intro a b
    dsimp [K]
    rw [pairBase_symm φ b a]
    have hsin : Real.sin (φ b - φ a) = -Real.sin (φ a - φ b) := by
      rw [← Real.sin_neg, neg_sub]
    rw [hsin]
    push_cast
    ring
  have hK_diag : ∀ a, K a a = 0 := by
    intro a
    simp [K]
  have hlhs : ∑ a : Fin d, (derivWeightCoeff ε φ a : ℂ) * u a =
      ∑ a : Fin d, ∑ b : Fin d, K a b * u a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hd : (derivWeightCoeff ε φ a : ℂ) = ∑ b ∈ Finset.univ.erase a, K a b := by
      dsimp [derivWeightCoeff, K]
      push_cast
      rfl
    rw [hd, Finset.sum_mul]
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ K a b * u a) (Finset.mem_univ a)]
    simp [hK_diag a]
  have hsplit : ∀ a : Fin d, ∑ b : Fin d, K a b * u a =
      ∑ b ∈ Finset.Ioi a, K a b * u a + ∑ b ∈ Finset.Iio a, K a b * u a := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ K a b * u a) (Finset.mem_univ a),
      hK_diag a, zero_mul, zero_add]
    have hunion : Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a := by
      ext b; simp [Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, ne_comm]
    have hdisj : Disjoint (Finset.Ioi a) (Finset.Iio a) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_Ioi] at hb1
      rw [Finset.mem_Iio] at hb2
      exact lt_asymm hb1 hb2
    rw [← hunion, Finset.sum_union hdisj]
  have hswap : ∑ a : Fin d, ∑ b ∈ Finset.Iio a, K a b * u a =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, (-K a b) * u b := by
    rw [Finset.sum_comm' (t := fun a ↦ Finset.Iio a)]
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hK_skew]
    · intro a b; simp
  rw [hlhs]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private theorem setIntegral_finset_sum_univ {d : ℕ} (f : Fin d → (Fin d → ℝ) → ℂ)
    (hf : ∀ a : Fin d, Continuous (f a)) :
    ∑ a : Fin d, ∫ φ in torusBox d, f a φ =
      ∫ φ in torusBox d, ∑ a : Fin d, f a φ := by
  have hi : ∀ a : Fin d, IntegrableOn (f a) (torusBox d) := fun a ↦
    (hf a).continuousOn.integrableOn_compact (isCompact_torusBox d)
  have hsum : ∀ s : Finset (Fin d),
      (∑ a ∈ s, ∫ φ in torusBox d, f a φ) =
        ∫ φ in torusBox d, ∑ a ∈ s, f a φ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hs_int : IntegrableOn (fun φ ↦ ∑ b ∈ s, f b φ) (torusBox d) :=
        (continuous_finsetSum s fun b _ ↦ hf b).continuousOn.integrableOn_compact
          (isCompact_torusBox d)
      rw [Finset.sum_insert ha, ih, ← MeasureTheory.integral_add (hi a) hs_int]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusBox d) fun φ _ ↦ ?_
      rw [Finset.sum_insert ha]
  exact hsum Finset.univ

private def regOpEval {d : ℕ} (θ ε : ℝ) (P : MvPolynomial (Fin d) ℂ) (φ : Fin d → ℝ) : ℂ :=
  ∑ a : Fin d, torusEval (eulerOp a (eulerOp a P)) φ +
    (θ : ℂ) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
      ((regFactor ε φ a b : ℝ) : ℂ) * torusEval (calogeroPairOp a b P) φ

private theorem regLHS_eq_symmForm {d : ℕ} (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsSymmetric) (Q : MvPolynomial (Fin d) ℂ) :
    ∫ φ in torusBox d, regOpEval θ ε P φ * torusEvalConj Q φ * (wReg θ ε φ : ℂ) =
      ∑ a : Fin d,
        ∫ φ in torusBox d,
          torusEval (eulerOp a P) φ * torusEvalConj (eulerOp a Q) φ * (wReg θ ε φ : ℂ) := by
  cases d with
  | zero =>
    have h0 : ∀ φ : Fin 0 → ℝ, regOpEval θ ε P φ = 0 := by
      intro φ; simp [regOpEval]
    simp [h0]
  | succ n =>
    have hW_cont : Continuous fun φ : Fin (n + 1) → ℝ ↦ (wReg θ ε φ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_wReg_of_ne_zero θ hε)
    have h_cont : ∀ a : Fin (n + 1), Continuous fun φ ↦
        (torusEval (eulerOp a (eulerOp a P)) φ -
          Complex.I * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ) *
          torusEvalConj Q φ * (wReg θ ε φ : ℂ) := fun a ↦
      (((continuous_torusEval _).sub
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_derivWeightCoeff hε a))).mul
          (continuous_torusEval _))).mul (continuous_torusEvalConj _)).mul hW_cont
    simp_rw [ibp_euler_step θ hε P Q]
    rw [setIntegral_finset_sum_univ _ h_cont]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusBox (n + 1)) fun φ _ ↦ ?_
    have hsum_w :
        ∑ a : Fin (n + 1),
          (torusEval (eulerOp a (eulerOp a P)) φ -
            Complex.I * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ) *
            torusEvalConj Q φ * (wReg θ ε φ : ℂ) =
          regOpEval θ ε P φ * torusEvalConj Q φ * (wReg θ ε φ : ℂ) := by
      simp_rw [← Finset.sum_mul]
      congr 2
      dsimp only [regOpEval]
      rw [Finset.sum_sub_distrib, sub_eq_add_neg]
      congr 1
      have hfactor :
          ∑ a : Fin (n + 1),
            Complex.I * (θ : ℂ) * (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ =
            Complex.I * (θ : ℂ) *
              ∑ a : Fin (n + 1), (derivWeightCoeff ε φ a : ℂ) * torusEval (eulerOp a P) φ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [hfactor, sum_derivWeightCoeff_mul ε φ (fun a ↦ torusEval (eulerOp a P) φ)]
      calc
        -(Complex.I * (θ : ℂ) * ∑ a : Fin (n + 1), ∑ b ∈ Finset.Ioi a,
            (((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) / ((pairBase φ a b + ε ^ 2 : ℝ) : ℂ)) *
              (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ))
            = (θ : ℂ) * ∑ a : Fin (n + 1), ∑ b ∈ Finset.Ioi a,
                (-Complex.I *
                  (((2 * Real.sin (φ a - φ b) : ℝ) : ℂ) / ((pairBase φ a b + ε ^ 2 : ℝ) : ℂ))) *
                  (torusEval (eulerOp a P) φ - torusEval (eulerOp b P) φ) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              ring
        _ = (θ : ℂ) * ∑ a : Fin (n + 1), ∑ b ∈ Finset.Ioi a,
                ((regFactor ε φ a b : ℝ) : ℂ) * torusEval (calogeroPairOp a b P) φ := by
              congr 1
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              exact (regFactor_mul_calogeroPairOp_eq ε hP φ a b).symm
    exact hsum_w.symm

/-! ### Dominated convergence as `ε → 0⁺` -/

private theorem sin_half_diff_measure_zero {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    volume {φ : Fin d → ℝ | Real.sin ((φ a - φ b) / 2) = 0} = 0 := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ n =>
    let S : Set (Fin (n + 1) → ℝ) := {φ | Real.sin ((φ a - φ b) / 2) = 0}
    have hS_meas : MeasurableSet S := by
      have hc : Continuous fun φ : Fin (n + 1) → ℝ ↦ Real.sin ((φ a - φ b) / 2) :=
        Real.continuous_sin.comp (((continuous_apply a).sub (continuous_apply b)).div_const 2)
      exact (isClosed_singleton.preimage hc).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) a
    have hpre : volume S = volume (e.symm ⁻¹' S) :=
      (hmp.symm.measure_preimage_equiv S).symm
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hab.symm
    have hpre_eq : e.symm ⁻¹' S =
        {p : ℝ × (Fin n → ℝ) | Real.sin ((p.1 - p.2 j) / 2) = 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
      have hp : e (e.symm p) = p := e.apply_symm_apply p
      have hpa : e.symm p a = p.1 := congrArg Prod.fst hp
      have hpb : e.symm p b = p.2 j := by
        rw [← hj]
        exact congrFun (congrArg Prod.snd hp) j
      rw [hpa, hpb]
    have hswap := MeasureTheory.Measure.measurePreserving_swap
      (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure ℝ))
    let S' : Set ((Fin n → ℝ) × ℝ) := Prod.swap ⁻¹' (e.symm ⁻¹' S)
    have hm1 : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
    have hS'_meas : MeasurableSet S' := measurable_swap hm1
    have hvol1 : (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume :=
      MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)
    have hvol2 : (volume : Measure ((Fin n → ℝ) × ℝ)) = volume.prod volume :=
      MeasureTheory.Measure.volume_eq_prod (Fin n → ℝ) ℝ
    have hvol_eq : volume (e.symm ⁻¹' S) = volume S' := by
      rw [hvol1, hvol2]
      dsimp only [S']
      exact (hswap.measure_preimage
        (hm1.nullMeasurableSet : NullMeasurableSet _ (volume.prod volume))).symm
    have hS'_null : volume S' = 0 := by
      rw [hvol2]
      refine MeasureTheory.Measure.measure_prod_null_of_ae_null hS'_meas ?_
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hslice : Prod.mk y ⁻¹' S' =
          Set.range fun k : ℤ ↦ y j + 2 * (k : ℝ) * Real.pi := by
        ext t
        simp only [S', Set.mem_preimage, Prod.swap_prod_mk, hpre_eq, Set.mem_ofPred_eq,
          Set.mem_range, Real.sin_eq_zero_iff]
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          exact ⟨k, by linarith⟩
      dsimp only [Pi.zero_apply]
      rw [hslice]
      exact (Set.countable_range _).measure_zero volume
    rw [hpre, hvol_eq, hS'_null]

private theorem badPairs_measure_zero (d : ℕ) :
    volume (⋃ p ∈ upperPairs d, {φ : Fin d → ℝ | Real.sin ((φ p.1 - φ p.2) / 2) = 0}) = 0 := by
  refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet (upperPairs d))).mpr
    fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact sin_half_diff_measure_zero (ne_of_lt hlt)

private theorem norm_regOpEval_le {d : ℕ} (θ : ℝ) (P : MvPolynomial (Fin d) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), ε ≠ 0 → ∀ (φ : Fin d → ℝ),
      ‖regOpEval θ ε P φ‖ ≤ C := by
  have hexists_E : ∃ CE : ℝ, 0 ≤ CE ∧
      ∀ φ : Fin d → ℝ, ‖∑ a : Fin d, torusEval (eulerOp a (eulerOp a P)) φ‖ ≤ CE := by
    choose Cs hCs0 hCs using fun a : Fin d ↦ norm_torusEval_le (eulerOp a (eulerOp a P))
    refine ⟨∑ a : Fin d, Cs a, Finset.sum_nonneg fun a _ ↦ hCs0 a, fun φ ↦ ?_⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ hCs a φ)
  obtain ⟨CE, _, hCE⟩ := hexists_E
  have hexists_K : ∃ CK : ℝ, 0 ≤ CK ∧
      ∀ (a b : Fin d) (φ : Fin d → ℝ), ‖torusEval (calogeroPairOp a b P) φ‖ ≤ CK := by
    choose Ck hCk0 hCk using fun a b : Fin d ↦ norm_torusEval_le (calogeroPairOp a b P)
    refine ⟨∑ a : Fin d, ∑ b : Fin d, Ck a b,
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hCk0 a b, fun a b φ ↦ ?_⟩
    refine (hCk a b φ).trans ?_
    have h1 : Ck a b ≤ ∑ b' : Fin d, Ck a b' :=
      Finset.single_le_sum (fun b' _ ↦ hCk0 a b') (Finset.mem_univ b)
    exact h1.trans (Finset.single_le_sum
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCk0 a' b') (Finset.mem_univ a))
  obtain ⟨CK, hCK0, hCK⟩ := hexists_K
  let Csum : ℝ := ∑ a : Fin d, ∑ _b ∈ Finset.Ioi a, CK
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCK0
  refine ⟨CE + |θ| * Csum, add_nonneg (norm_nonneg _ |>.trans (hCE (fun _ ↦ 0)))
    (mul_nonneg (abs_nonneg θ) hCsum0), fun ε hε φ ↦ ?_⟩
  dsimp [regOpEval]
  refine (norm_add_le _ _).trans (add_le_add (hCE φ) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (regFactor_nonneg φ a b)]
  exact (mul_le_mul (regFactor_le_one hε φ a b) (hCK a b φ) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul CK)

private theorem tendsto_regLHS {d : ℕ} {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (P Q : MvPolynomial (Fin d) ℂ) :
    Tendsto
      (fun k : ℕ ↦
        ∫ φ in torusBox d,
          regOpEval θ (1 / ((k : ℝ) + 1)) P φ * torusEvalConj Q φ *
            (wReg θ (1 / ((k : ℝ) + 1)) φ : ℂ))
      atTop
      (𝓝 (∫ φ in torusBox d,
        torusEval (calogeroSuthOp d (θ : ℂ) P) φ * torusEvalConj Q φ *
          ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
            (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ))) := by
  have hθ0 : 0 ≤ θ := by linarith
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by positivity
  have hε_ne : ∀ k : ℕ, ε k ≠ 0 := fun k ↦ (hε_pos k).ne'
  have hε_le : ∀ k : ℕ, ε k ≤ 1 := fun k ↦ by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let F : ℕ → (Fin d → ℝ) → ℂ := fun k φ ↦
    regOpEval θ (ε k) P φ * torusEvalConj Q φ * (wReg θ (ε k) φ : ℂ)
  let fLim : (Fin d → ℝ) → ℂ := fun φ ↦
    torusEval (calogeroSuthOp d (θ : ℂ) P) φ * torusEvalConj Q φ *
      ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
        (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ)
  have hF_meas : ∀ k : ℕ,
      AEStronglyMeasurable (F k) (volume.restrict (torusBox d)) := by
    intro k
    have hreg_cont : Continuous (regOpEval θ (ε k) P) := by
      refine (continuous_finsetSum Finset.univ fun a _ ↦ continuous_torusEval _).add ?_
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ ↦
        continuous_finsetSum (Finset.Ioi a) fun b _ ↦ ?_)
      have hrf : Continuous fun φ : Fin d → ℝ ↦ regFactor (ε k) φ a b :=
        (continuous_pairBase a b).div ((continuous_pairBase a b).add continuous_const) fun φ ↦
          (pairBase_add_sq_pos (hε_ne k) φ a b).ne'
      exact (Complex.continuous_ofReal.comp hrf).mul (continuous_torusEval _)
    have hcont : Continuous (F k) :=
      (hreg_cont.mul (continuous_torusEvalConj Q)).mul
        (Complex.continuous_ofReal.comp (continuous_wReg hθ0 (ε k)))
    exact hcont.aestronglyMeasurable
  obtain ⟨CQ, hCQ0, hCQ⟩ := norm_torusEvalConj_le Q
  obtain ⟨Cop, hCop0, hCop⟩ := norm_regOpEval_le θ P
  let Cw : ℝ := ∏ _a : Fin d, ∏ _b ∈ Finset.Ioi _a, (5 : ℝ) ^ θ
  let B : ℝ := Cop * CQ * Cw
  have hB_int : Integrable (fun _ : Fin d → ℝ ↦ B) (volume.restrict (torusBox d)) :=
    integrableOn_const (hs := (volume_torusBox_lt_top d).ne)
  have h_bound : ∀ k : ℕ, ∀ᵐ φ ∂volume.restrict (torusBox d), ‖F k φ‖ ≤ B := by
    intro k
    refine Filter.Eventually.of_forall fun φ ↦ ?_
    have h_op := hCop (ε k) (hε_ne k) φ
    have h_w : ‖(wReg θ (ε k) φ : ℂ)‖ ≤ Cw := by
      rw [Complex.norm_real, Real.norm_of_nonneg (wReg_nonneg θ (ε k) φ)]
      exact wReg_le_const hθ0 (hε_le k) (hε_pos k).le φ
    dsimp [F, B]
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul h_op (hCQ φ) (norm_nonneg _) hCop0) h_w (norm_nonneg _)
      (mul_nonneg hCop0 hCQ0)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let badSet : Set (Fin d → ℝ) :=
    ⋃ p ∈ upperPairs d, {φ : Fin d → ℝ | Real.sin ((φ p.1 - φ p.2) / 2) = 0}
  have hbad_null : volume.restrict (torusBox d) badSet = 0 :=
    le_antisymm ((MeasureTheory.Measure.restrict_le_self badSet).trans (badPairs_measure_zero d).le)
      bot_le
  have hbad_ae : ∀ᵐ φ ∂volume.restrict (torusBox d), φ ∉ badSet := by
    rw [ae_iff]
    have heq : {a : Fin d → ℝ | ¬a ∉ badSet} = badSet := by ext a; simp
    rw [heq]
    exact hbad_null
  have h_lim : ∀ᵐ φ ∂volume.restrict (torusBox d),
      Tendsto (fun k ↦ F k φ) atTop (𝓝 (fLim φ)) := by
    filter_upwards [hbad_ae] with φ hφ_good
    have hgood : ∀ a : Fin d, ∀ b ∈ Finset.Ioi a, Real.sin ((φ a - φ b) / 2) ≠ 0 := by
      intro a b hb hzero
      apply hφ_good
      exact Set.mem_iUnion₂.mpr
        ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hb⟩, hzero⟩
    have hreg_lim : Tendsto (fun k ↦ regOpEval θ (ε k) P φ) atTop
        (𝓝 (torusEval (calogeroSuthOp d (θ : ℂ) P) φ)) := by
      have hcal : torusEval (calogeroSuthOp d (θ : ℂ) P) φ =
          ∑ a : Fin d, torusEval (eulerOp a (eulerOp a P)) φ +
            (θ : ℂ) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, torusEval (calogeroPairOp a b P) φ := by
        simp [calogeroSuthOp_apply, torusEval, MvPolynomial.smul_eq_C_mul]
      rw [hcal]
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      refine tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_finsetSum (Finset.Ioi a) fun b hb ↦ ?_
      have hpb_pos : 0 < pairBase φ a b := by
        dsimp [pairBase]
        positivity [sq_pos_of_ne_zero (hgood a b hb)]
      have hrf : Tendsto (fun k ↦ regFactor (ε k) φ a b) atTop (𝓝 1) := by
        have hden : Tendsto (fun k ↦ pairBase φ a b + ε k ^ 2) atTop (𝓝 (pairBase φ a b)) := by
          simpa using tendsto_const_nhds.add (hε_lim.pow 2)
        have hdiv : Tendsto (fun k ↦ pairBase φ a b / (pairBase φ a b + ε k ^ 2)) atTop
            (𝓝 (pairBase φ a b / pairBase φ a b)) :=
          (tendsto_const_nhds (x := pairBase φ a b)).div hden hpb_pos.ne'
        rw [div_self hpb_pos.ne'] at hdiv
        exact hdiv
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrf).mul tendsto_const_nhds
    have hw_lim : Tendsto (fun k ↦ (wReg θ (ε k) φ : ℂ)) atTop
        (𝓝 ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ)) := by
      have h_eq : (∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ)) =
          ∏ a : Fin d, ∏ b ∈ Finset.Ioi a, (pairBase φ a b) ^ θ := by
        refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
        rw [Real.rpow_mul (by positivity), Real.rpow_two, pairBase_eq_two_abs_sin_sq]
      rw [h_eq]
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_finsetProd Finset.univ fun a _ ↦
        tendsto_finsetProd (Finset.Ioi a) fun b _ ↦ ?_
      have hbase : Tendsto (fun k ↦ pairBase φ a b + ε k ^ 2) atTop (𝓝 (pairBase φ a b)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      exact (Real.continuous_rpow_const hθ0).continuousAt.tendsto.comp hbase
    exact (hreg_lim.mul tendsto_const_nhds).mul hw_lim
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas hB_int
    h_bound h_lim

/-! ### Main self-adjointness theorem -/

/-- The trigonometric Calogero–Sutherland operator `calogeroSuthOp d θ` is formally self-adjoint
on symmetric polynomials in `MvPolynomial (Fin d) ℂ` over the torus `[0, 2π]^d` with respect to
the circular β-ensemble weight `∏ a < b, (2 * |sin((φ a - φ b) / 2)|) ^ (2 * θ)` whenever
`1 / 2 ≤ θ`. -/
theorem calogeroSuthOp_selfAdjoint_torus
    (d : ℕ) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    {P Q : MvPolynomial (Fin d) ℂ} (hP : P.IsSymmetric) (hQ : Q.IsSymmetric) :
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      MvPolynomial.eval (fun a ↦ Complex.exp (Complex.I * (φ a : ℂ)))
          (calogeroSuthOp d (θ : ℂ) P) *
        starRingEnd ℂ (MvPolynomial.eval (fun a ↦ Complex.exp (Complex.I * (φ a : ℂ))) Q) *
        ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ) =
    ∫ φ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)),
      MvPolynomial.eval (fun a ↦ Complex.exp (Complex.I * (φ a : ℂ))) P *
        starRingEnd ℂ (MvPolynomial.eval (fun a ↦ Complex.exp (Complex.I * (φ a : ℂ)))
          (calogeroSuthOp d (θ : ℂ) Q)) *
        ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_ne : ∀ k : ℕ, ε k ≠ 0 := fun k ↦ by positivity
  have hconj_real : ∀ r : ℝ, starRingEnd ℂ (r : ℂ) = (r : ℂ) := fun r ↦
    Complex.ext (by simp) (by simp)
  have hconj_conj : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z ↦
    Complex.ext (by simp) (by simp)
  let symmForm : ℕ → MvPolynomial (Fin d) ℂ → MvPolynomial (Fin d) ℂ → ℂ := fun k A B ↦
    ∑ a : Fin d, ∫ φ in torusBox d,
      torusEval (eulerOp a A) φ * torusEvalConj (eulerOp a B) φ * (wReg θ (ε k) φ : ℂ)
  have hsymm_conj : ∀ k : ℕ, symmForm k P Q = starRingEnd ℂ (symmForm k Q P) := by
    intro k
    dsimp [symmForm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_conj]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusBox d) fun φ _ ↦ ?_
    simp only [map_mul, torusEvalConj, hconj_real, hconj_conj]
    ring
  have hreg_eq : ∀ k : ℕ,
      ∫ φ in torusBox d,
        regOpEval θ (ε k) P φ * torusEvalConj Q φ * (wReg θ (ε k) φ : ℂ) =
      starRingEnd ℂ (∫ φ in torusBox d,
        regOpEval θ (ε k) Q φ * torusEvalConj P φ * (wReg θ (ε k) φ : ℂ)) := by
    intro k
    have h1 : (∫ φ in torusBox d,
        regOpEval θ (ε k) P φ * torusEvalConj Q φ * (wReg θ (ε k) φ : ℂ)) = symmForm k P Q :=
      regLHS_eq_symmForm θ (hε_ne k) hP Q
    have h2 : (∫ φ in torusBox d,
        regOpEval θ (ε k) Q φ * torusEvalConj P φ * (wReg θ (ε k) φ : ℂ)) = symmForm k Q P :=
      regLHS_eq_symmForm θ (hε_ne k) hQ P
    rw [h1, h2, hsymm_conj k]
  have hlim_PQ := tendsto_regLHS hθ P Q
  have hlim_QP : Tendsto
      (fun k : ℕ ↦ starRingEnd ℂ (∫ φ in torusBox d,
        regOpEval θ (ε k) Q φ * torusEvalConj P φ * (wReg θ (ε k) φ : ℂ)))
      atTop
      (𝓝 (starRingEnd ℂ (∫ φ in torusBox d,
        torusEval (calogeroSuthOp d (θ : ℂ) Q) φ * torusEvalConj P φ *
          ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
            (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ)))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_regLHS hθ Q P)
  have heq_lim :
      ∫ φ in torusBox d,
        torusEval (calogeroSuthOp d (θ : ℂ) P) φ * torusEvalConj Q φ *
          ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
            (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ) =
      starRingEnd ℂ (∫ φ in torusBox d,
        torusEval (calogeroSuthOp d (θ : ℂ) Q) φ * torusEvalConj P φ *
          ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
            (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ)) :=
    tendsto_nhds_unique hlim_PQ (hlim_QP.congr fun k ↦ (hreg_eq k).symm)
  change ∫ φ in torusBox d,
      torusEval (calogeroSuthOp d (θ : ℂ) P) φ * torusEvalConj Q φ *
        ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ) =
    ∫ φ in torusBox d,
      torusEval P φ * torusEvalConj (calogeroSuthOp d (θ : ℂ) Q) φ *
        ((∏ a : Fin d, ∏ b ∈ Finset.Ioi a,
          (2 * |Real.sin ((φ a - φ b) / 2)|) ^ (2 * θ) : ℝ) : ℂ)
  rw [heq_lim, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_torusBox d) fun φ _ ↦ ?_
  simp only [map_mul, torusEvalConj, hconj_real, hconj_conj]
  ring

end ProbabilityTheory

end
