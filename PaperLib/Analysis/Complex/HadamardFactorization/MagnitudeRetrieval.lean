/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor
public import TauCeti.Analysis.Complex.FiniteOrder

import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Schwarz Involutions and Entire Hermite Magnitude Retrieval

This module develops the imaginary-axis and real-axis Schwarz involutions `Complex.conjNegConj`
(`f^\natural(z) = conj (f (-conj z))`) and `Complex.conjConj` (`f_*(z) = conj (f (conj z))`),
their holomorphy, differentiation, divisor-reflection, and growth-order properties, derivative
order preservation, Hadamard divisor-splitting factorization for `f * conjNegConj f =
g * conjNegConj g`, Mc Donald's entire Hermite phase and magnitude retrieval theorems, and
quadratic sharpness counterexamples without derivative measurements.

## Main declarations

* `Complex.conjNegConj`, `Complex.conjConj`, `Complex.orderLE_deriv`, `Complex.isFiniteOrder_deriv`:
  Schwarz involutions and growth-order preservation under differentiation.
* `Complex.exists_entire_mul_and_mul_conjNegConj`: Hadamard divisor-splitting factorization.
* `Complex.eq_smul_or_conjNegConj_of_hermite_eq`, `Complex.eq_smul_or_conjConj_of_hermite_eq`,
  `Complex.exists_accPt_of_volume_ne_zero`,
  `Complex.eq_smul_or_conjConj_of_norm_eq_on_accPt_image`,
  `Complex.eq_smul_or_conjConj_of_norm_eq_on_accPt`,
  `Complex.eq_smul_or_conjConj_of_norm_eq_on_pos_volume`: entire Hermite phase/magnitude retrieval.
* `Complex.exists_entire_finiteOrder_mul_conjNegConj_eq_not_phaseEquiv`,
  `Complex.exists_entire_finiteOrder_mul_conjConj_eq_not_phaseEquiv`: sharpness counterexamples.
-/

public section

open Filter Metric Bornology Set Topology Asymptotics
open PaperLib.Complex
open scoped BigOperators

namespace Complex

/-! ### 1. Imaginary-axis and real-axis Schwarz involutions -/

/-- The imaginary-axis Schwarz involution `f^\natural(z) = conj (f (-conj z))`. -/
def conjNegConj (f : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (f (-starRingEnd ℂ z))

/-- Definitional formula for `Complex.conjNegConj`. -/
theorem conjNegConj_def (f : ℂ → ℂ) (z : ℂ) :
    conjNegConj f z = starRingEnd ℂ (f (-starRingEnd ℂ z)) := by rfl

@[simp, grind =] theorem conjNegConj_apply (f : ℂ → ℂ) (z : ℂ) :
    conjNegConj f z = starRingEnd ℂ (f (-starRingEnd ℂ z)) := by rfl

/-- `Complex.conjNegConj` is an involution on `ℂ → ℂ`. -/
@[simp, grind =] theorem conjNegConj_conjNegConj (f : ℂ → ℂ) : conjNegConj (conjNegConj f) = f := by
  ext z; simp

@[simp, grind =] theorem conjNegConj_zero : conjNegConj 0 = 0 := by ext z; simp

@[simp, grind =] theorem conjNegConj_one : conjNegConj 1 = 1 := by ext z; simp

@[simp, grind =] theorem conjNegConj_add (f g : ℂ → ℂ) :
    conjNegConj (f + g) = conjNegConj f + conjNegConj g := by ext z; simp

@[simp, grind =] theorem conjNegConj_sub (f g : ℂ → ℂ) :
    conjNegConj (f - g) = conjNegConj f - conjNegConj g := by ext z; simp

@[simp, grind =] theorem conjNegConj_neg (f : ℂ → ℂ) : conjNegConj (-f) = -conjNegConj f := by
  ext z; simp

@[simp, grind =] theorem conjNegConj_mul (f g : ℂ → ℂ) :
    conjNegConj (f * g) = conjNegConj f * conjNegConj g := by ext z; simp

@[simp] theorem conjNegConj_const (c : ℂ) :
    conjNegConj (fun _ ↦ c) = fun _ ↦ starRingEnd ℂ c := by ext z; simp

/-- `Complex.conjNegConj` is conjugate-linear under scalar multiplication by `ℂ`. -/
@[simp, grind =] theorem conjNegConj_smul (c : ℂ) (f : ℂ → ℂ) :
    conjNegConj (c • f) = starRingEnd ℂ c • conjNegConj f := by ext z; simp

/-- `Complex.conjNegConj` commutes with postcomposition by `Complex.exp`. -/
theorem conjNegConj_comp_exp (f : ℂ → ℂ) :
    conjNegConj (fun z ↦ Complex.exp (f z)) = fun z ↦ Complex.exp (conjNegConj f z) := by
  ext z; simp [← Complex.exp_conj]

/-- The real-axis Schwarz involution `f_*(z) = conj (f (conj z))`. -/
def conjConj (f : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (f (starRingEnd ℂ z))

/-- Definitional formula for `Complex.conjConj`. -/
theorem conjConj_def (f : ℂ → ℂ) (z : ℂ) : conjConj f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by
  rfl

@[simp, grind =] theorem conjConj_apply (f : ℂ → ℂ) (z : ℂ) :
    conjConj f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by rfl

/-- `Complex.conjConj` is an involution on `ℂ → ℂ`. -/
@[simp, grind =] theorem conjConj_conjConj (f : ℂ → ℂ) : conjConj (conjConj f) = f := by ext z; simp

@[simp, grind =] theorem conjConj_zero : conjConj 0 = 0 := by ext z; simp

@[simp, grind =] theorem conjConj_one : conjConj 1 = 1 := by ext z; simp

@[simp, grind =] theorem conjConj_add (f g : ℂ → ℂ) :
    conjConj (f + g) = conjConj f + conjConj g := by ext z; simp

@[simp, grind =] theorem conjConj_sub (f g : ℂ → ℂ) :
    conjConj (f - g) = conjConj f - conjConj g := by ext z; simp

@[simp, grind =] theorem conjConj_neg (f : ℂ → ℂ) : conjConj (-f) = -conjConj f := by ext z; simp

@[simp, grind =] theorem conjConj_mul (f g : ℂ → ℂ) :
    conjConj (f * g) = conjConj f * conjConj g := by ext z; simp

@[simp] theorem conjConj_const (c : ℂ) :
    conjConj (fun _ ↦ c) = fun _ ↦ starRingEnd ℂ c := by ext z; simp

/-- `Complex.conjConj` is conjugate-linear under scalar multiplication by `ℂ`. -/
@[simp, grind =] theorem conjConj_smul (c : ℂ) (f : ℂ → ℂ) :
    conjConj (c • f) = starRingEnd ℂ c • conjConj f := by ext z; simp

/-- `Complex.conjConj` commutes with postcomposition by `Complex.exp`. -/
theorem conjConj_comp_exp (f : ℂ → ℂ) :
    conjConj (fun z ↦ Complex.exp (f z)) = fun z ↦ Complex.exp (conjConj f z) := by
  ext z; simp [← Complex.exp_conj]

/-- Quarter-turn rotation `z ↦ Complex.I * z` intertwines `conjNegConj` and `conjConj`. -/
theorem conjNegConj_comp_I_mul (f : ℂ → ℂ) (z : ℂ) :
    conjNegConj (fun w ↦ f (Complex.I * w)) z = conjConj f (Complex.I * z) := by simp [mul_neg]

/-- Along the imaginary axis `z = Complex.I * y` (`y : ℝ`), `conjNegConj f z = conj (f z)`. -/
theorem conjNegConj_I_mul_ofReal (f : ℂ → ℂ) (y : ℝ) :
    conjNegConj f (Complex.I * y) = starRingEnd ℂ (f (Complex.I * y)) := by simp

/-- Along the imaginary axis `z = Complex.I * y` (`y : ℝ`), `f z * conjNegConj f z = ‖f z‖ ^ 2`. -/
theorem mul_conjNegConj_I_mul_ofReal (f : ℂ → ℂ) (y : ℝ) :
    f (Complex.I * y) * conjNegConj f (Complex.I * y) = ((‖f (Complex.I * y)‖ ^ 2 : ℝ) : ℂ) := by
  rw [conjNegConj_I_mul_ofReal, Complex.mul_conj', Complex.ofReal_pow]

/-- Along the real axis `z = (x : ℂ)` (`x : ℝ`), `conjConj f x = conj (f x)`. -/
theorem conjConj_ofReal (f : ℂ → ℂ) (x : ℝ) : conjConj f x = starRingEnd ℂ (f x) := by simp

/-- Along the real axis `z = (x : ℂ)` (`x : ℝ`), `f x * conjConj f x = ‖f x‖ ^ 2`. -/
theorem mul_conjConj_ofReal (f : ℂ → ℂ) (x : ℝ) :
    f x * conjConj f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [conjConj_ofReal, Complex.mul_conj', Complex.ofReal_pow]

/-- Complex derivative of `Complex.conjConj f` at `z` from `HasDerivAt` at `conj z`. -/
theorem hasDerivAt_conjConj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (conjConj f) (starRingEnd ℂ f') z := by
  change HasDerivAt (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) (starRingEnd ℂ f') z
  rwa [hasDerivAt_conj_conj_iff, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Complex derivative of `Complex.conjNegConj f` at `z` from `HasDerivAt` at `-conj z`. -/
theorem hasDerivAt_conjNegConj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' (-starRingEnd ℂ z)) :
    HasDerivAt (conjNegConj f) (-starRingEnd ℂ f') z := by
  have hcomp : HasDerivAt (fun w : ℂ ↦ conjConj f (-w)) (starRingEnd ℂ f' * (-1)) z :=
    (hasDerivAt_conjConj (z := -z) (by simpa only [map_neg] using h)).comp z (hasDerivAt_neg z)
  rw [show conjNegConj f = fun w : ℂ ↦ conjConj f (-w) by ext w; simp]
  simpa only [mul_neg, mul_one] using hcomp

/-- If `f` is entire, then `Complex.conjNegConj f` is entire. -/
@[fun_prop] theorem differentiable_conjNegConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (conjNegConj f) :=
  fun z ↦ (hasDerivAt_conjNegConj (hf (-starRingEnd ℂ z)).hasDerivAt).differentiableAt

/-- Derivative of `Complex.conjNegConj f` for entire `f`: `(f^\natural)' = -(f')^\natural`. -/
theorem deriv_conjNegConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (conjNegConj f) z = -conjNegConj (deriv f) z := by
  simpa only [conjNegConj_apply] using
    (hasDerivAt_conjNegConj (hf (-starRingEnd ℂ z)).hasDerivAt).deriv

/-- If `f` is entire, then `Complex.conjConj f` is entire. -/
@[fun_prop] theorem differentiable_conjConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (conjConj f) :=
  fun z ↦ (hasDerivAt_conjConj (hf (starRingEnd ℂ z)).hasDerivAt).differentiableAt

/-- Derivative of `Complex.conjConj f` for entire `f`: `(f_*)' = (f')_*`. -/
theorem deriv_conjConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (conjConj f) z = conjConj (deriv f) z := by
  simpa only [conjConj_apply] using (hasDerivAt_conjConj (hf (starRingEnd ℂ z)).hasDerivAt).deriv

private theorem differentiable_polynomial_eval (P : Polynomial ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z) := by
  rw [show (fun z : ℂ ↦ P.eval z) = fun z ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k
    from funext P.eval_eq_sum_range]; fun_prop

/-- For any complex polynomial `P`, `conjConj P.eval` is a polynomial of degree `≤ P.natDegree`. -/
theorem exists_polynomial_conjConj (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ P.natDegree ∧ conjConj P.eval = Q.eval := by
  refine ⟨P.map (starRingEnd ℂ), P.natDegree_map_le, funext fun z ↦ ?_⟩
  rw [conjConj_apply, Polynomial.eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a => simp [Polynomial.eval₂_monomial]

/-- For any complex polynomial `P`, `conjNegConj P.eval` is a polynomial of degree
`≤ P.natDegree`. -/
theorem exists_polynomial_conjNegConj (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ P.natDegree ∧ conjNegConj P.eval = Q.eval := by
  obtain ⟨Q₀, hdeg, hQ₀⟩ := exists_polynomial_conjConj P
  refine ⟨Q₀.comp (-Polynomial.X), Q₀.natDegree_comp_le.trans (by simpa using hdeg), ?_⟩
  ext z; rw [show conjNegConj P.eval z = conjConj P.eval (-z) by simp, hQ₀,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]

/-- Reflection across the real axis sends the analytic vanishing order at `conj z` to `z`. -/
theorem analyticOrderNatAt_conjConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderNatAt (conjConj f) z = analyticOrderNatAt f (starRingEnd ℂ z) := by
  have hc : Differentiable ℂ (conjConj f) := differentiable_conjConj hf
  have han1 : AnalyticOnNhd ℂ (conjConj f) Set.univ := fun w _ ↦ hc.analyticAt w
  have han2 : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have hmer : meromorphicOrderAt (conjConj f) z = meromorphicOrderAt f (starRingEnd ℂ z) :=
    TauCeti.meromorphicOrderAt_conj_conj (f := f) (x := z)
  have hd1 := han1.meromorphicOn.divisor_eq_analyticOrderNatAt (hc.analyticAt z) (mem_univ z)
  have hd2 := han2.meromorphicOn.divisor_eq_analyticOrderNatAt
    (hf.analyticAt (starRingEnd ℂ z)) (mem_univ _)
  rw [han1.meromorphicOn.divisor_apply (mem_univ z)] at hd1
  rw [han2.meromorphicOn.divisor_apply (mem_univ (starRingEnd ℂ z))] at hd2
  exact Nat.cast_injective (R := ℤ) (hd1.symm.trans ((congrArg WithTop.untop₀ hmer).trans hd2))

/-- Reflection across the imaginary axis sends the analytic vanishing order at `-conj z` to `z`. -/
theorem analyticOrderNatAt_conjNegConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    analyticOrderNatAt (conjNegConj f) z = analyticOrderNatAt f (-starRingEnd ℂ z) := by
  have hcomp : analyticOrderAt (fun w : ℂ ↦ conjConj f (-w)) z =
      analyticOrderAt (conjConj f) (-z) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := conjConj f) (g := fun w : ℂ ↦ -w) (by fun_prop)
      (by simp)
  rw [show conjNegConj f = fun w : ℂ ↦ conjConj f (-w) by ext w; simp, analyticOrderNatAt, hcomp,
    ← analyticOrderNatAt, analyticOrderNatAt_conjConj hf (-z), map_neg]

/-- Nonzero zero divisor equivariance for `Complex.conjConj` on entire functions. -/
theorem nonzeroZeroDivisor_conjConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) :
    nonzeroZeroDivisor (conjConj f) w = nonzeroZeroDivisor f (starRingEnd ℂ w) := by
  rw [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt (differentiable_conjConj hf),
    nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf]
  by_cases hw : w = 0 <;> simp [hw, analyticOrderNatAt_conjConj hf w]

/-- Nonzero zero divisor equivariance for `Complex.conjNegConj` on entire functions. -/
theorem nonzeroZeroDivisor_conjNegConj {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) :
    nonzeroZeroDivisor (conjNegConj f) w = nonzeroZeroDivisor f (-starRingEnd ℂ w) := by
  rw [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt (differentiable_conjNegConj hf),
    nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf]
  by_cases hw : w = 0 <;> simp [hw, analyticOrderNatAt_conjNegConj hf w]

/-- `Complex.conjConj` preserves growth-order upper bounds `TauCeti.OrderLE`. -/
theorem orderLE_conjConj {f : ℂ → ℂ} {A : ℝ} (h : TauCeti.OrderLE f A) :
    TauCeti.OrderLE (conjConj f) A := by
  rw [TauCeti.orderLE_def] at h ⊢; intro A' hA'
  have ht : Tendsto (starRingEnd ℂ) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Function.comp_def, norm_conj] using
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)
  obtain ⟨C, hC⟩ := isBigO_iff.mp ((h A' hA').comp_tendsto ht)
  exact isBigO_iff.mpr ⟨C, hC.mono fun z hz ↦ by
    simpa only [Function.comp_apply, conjConj_apply, norm_conj] using hz⟩

@[simp, grind =] theorem orderLE_conjConj_iff {f : ℂ → ℂ} {A : ℝ} :
    TauCeti.OrderLE (conjConj f) A ↔ TauCeti.OrderLE f A :=
  ⟨fun h ↦ by simpa using orderLE_conjConj h, orderLE_conjConj⟩

@[simp, grind =] theorem isFiniteOrder_conjConj_iff {f : ℂ → ℂ} :
    TauCeti.IsFiniteOrder (conjConj f) ↔ TauCeti.IsFiniteOrder f := by
  simp only [TauCeti.isFiniteOrder_def, orderLE_conjConj_iff]

/-- `Complex.conjNegConj` preserves growth-order upper bounds `TauCeti.OrderLE`. -/
theorem orderLE_conjNegConj {f : ℂ → ℂ} {A : ℝ} (h : TauCeti.OrderLE f A) :
    TauCeti.OrderLE (conjNegConj f) A := by
  rw [show conjNegConj f = fun z : ℂ ↦ conjConj f ((-1 : ℂ) * z + 0) by ext z; simp]
  exact (orderLE_conjConj h).comp_mul_add (-1) 0

@[simp, grind =] theorem orderLE_conjNegConj_iff {f : ℂ → ℂ} {A : ℝ} :
    TauCeti.OrderLE (conjNegConj f) A ↔ TauCeti.OrderLE f A :=
  ⟨fun h ↦ by simpa using orderLE_conjNegConj h, orderLE_conjNegConj⟩

@[simp, grind =] theorem isFiniteOrder_conjNegConj_iff {f : ℂ → ℂ} :
    TauCeti.IsFiniteOrder (conjNegConj f) ↔ TauCeti.IsFiniteOrder f := by
  simp only [TauCeti.isFiniteOrder_def, orderLE_conjNegConj_iff]

/-- Cauchy's derivative estimate on unit circles preserves `TauCeti.OrderLE` for entire `f`. -/
theorem orderLE_deriv {f : ℂ → ℂ} {A : ℝ} (hf : Differentiable ℂ f)
    (h : TauCeti.OrderLE f A) : TauCeti.OrderLE (deriv f) A := by
  rcases lt_or_ge A 0 with hA | hA
  · have hc := h.isConst hf hA
    rw [show f = fun _ : ℂ ↦ f 0 from funext fun z ↦ hc z 0]; simp [deriv_const']
  · rw [TauCeti.orderLE_def]; intro A' hA'
    set B : ℝ := (A + A') / 2
    have hAB : A < B := by dsimp [B]; linarith
    have hBA' : B < A' := by dsimp [B]; linarith
    have hB0 : 0 < B := by linarith
    obtain ⟨C, hC_pos, hb⟩ := (h.isBigO hAB).exists_pos
    obtain ⟨R₀, _, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb.bound
    refine (IsBigO.of_bound C ?_).trans (TauCeti.isBigO_exp_mul_norm_rpow ((2 : ℝ) ^ B) hBA')
    filter_upwards [eventually_cobounded_le_norm (max (R₀ + 1) 1)] with z hz
    have hsphere (w : ℂ) (hw : w ∈ Metric.sphere z 1) :
        ‖f w‖ ≤ C * Real.exp ((2 : ℝ) ^ B * ‖z‖ ^ B) := by
      have hdist : ‖w - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have htri1 := norm_le_norm_add_norm_sub' z w; rw [norm_sub_rev, hdist] at htri1
      have htri2 := norm_le_norm_add_norm_sub' w z; rw [hdist] at htri2
      have hfw : ‖f w‖ ≤ C * Real.exp (‖w‖ ^ B) := by
        simpa [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] using
          hR₀ (by linarith [(le_max_left _ _).trans hz] : R₀ ≤ ‖w‖)
      exact hfw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((Real.rpow_le_rpow (norm_nonneg w)
          (by linarith [(le_max_right _ _).trans hz] : ‖w‖ ≤ 2 * ‖z‖) hB0.le).trans_eq
          (Real.mul_rpow zero_le_two (norm_nonneg z)))) hC_pos.le)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      hf.diffContOnCl hsphere
    rw [div_one] at hcauchy; simpa only [Real.norm_eq_abs, Real.abs_exp, mul_assoc] using hcauchy

/-- If an entire function `f` has finite growth order, then so does its derivative `deriv f`. -/
theorem isFiniteOrder_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : TauCeti.IsFiniteOrder f) : TauCeti.IsFiniteOrder (deriv f) := by
  rw [TauCeti.isFiniteOrder_def] at h ⊢; obtain ⟨A, hA⟩ := h; exact ⟨A, orderLE_deriv hf hA⟩

/-! ### 2. Divisor-splitting factorization for `f * conjNegConj f = g * conjNegConj g` -/

private theorem eq_zero_or_eq_zero_of_entire_mul_eq_zero {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hmul : ∀ z : ℂ, f z * g z = 0) : f = 0 ∨ g = 0 := by
  by_cases hf0 : f = 0; · exact Or.inl hf0
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuous.continuousAt.eventually_ne hz₀)
  have hgev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    exact (mul_eq_zero.mp (hmul z)).resolve_left (hball (by simpa [Metric.mem_ball] using hz))
  exact Or.inr (funext fun z ↦ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun w _ ↦ hg.analyticAt w) isPreconnected_univ (mem_univ z₀) hgev) (mem_univ z))

private theorem eq_zero_of_mul_conjNegConj_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, f z * conjNegConj f z = 0) : f = 0 := by
  have hrot : (fun z : ℂ ↦ f (Complex.I * z)) = 0 := by
    refine (hf.comp ((differentiable_const _).mul differentiable_id)).eq_of_ofReal_eq
      (differentiable_const 0) fun y ↦ ?_
    have hy := h (Complex.I * y); rw [mul_conjNegConj_I_mul_ofReal] at hy
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hy))
  ext w; simpa [← mul_assoc] using congrFun hrot (-Complex.I * w)

private theorem analyticOrderAt_ne_top_of_entire_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hf0
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨z₀, mem_univ z₀, hz₀⟩ (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq] at hm; exact fun h ↦ hm (by simp [h])

private theorem exists_div_pow_origin_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q 0 ≠ 0 ∧ (∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 * q z) ∧
      (∀ w : ℂ, MeromorphicOn.divisor q Set.univ w = (nonzeroZeroDivisor f w : ℤ)) ∧
      ∀ {A : ℝ}, TauCeti.OrderLE f A → TauCeti.OrderLE q A := by
  set m : ℕ := analyticOrderNatAt f 0
  have han_f : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have han_pow : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ m) Set.univ := fun z _ ↦ by fun_prop
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z : ℂ ↦ f z / z ^ m) Set.univ
  have hqm : MeromorphicOn (fun z : ℂ ↦ f z / z ^ m) Set.univ :=
    han_f.meromorphicOn.div han_pow.meromorphicOn
  have hqnf : MeromorphicNFOn q Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hpow_ord0 : meromorphicOrderAt (fun z : ℂ ↦ z ^ m) 0 = ((m : ℤ) : WithTop ℤ) := by
    have hid_ord : analyticOrderAt (fun z : ℂ ↦ z) 0 = 1 :=
      analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
    have hp_ord : analyticOrderAt ((fun z : ℂ ↦ z) ^ m) 0 = (m : ℕ∞) := by
      rw [analyticOrderAt_pow (f := fun z : ℂ ↦ z) analyticAt_id m, hid_ord, nsmul_eq_mul, mul_one]
    rw [(han_pow 0 (mem_univ 0)).meromorphicOrderAt_eq]
    change (analyticOrderAt ((fun z : ℂ ↦ z) ^ m) 0).map Nat.cast = _; rw [hp_ord]; rfl
  have hf_ord0 : meromorphicOrderAt f 0 = ((m : ℤ) : WithTop ℤ) := by
    rw [(hf.analyticAt 0).meromorphicOrderAt_eq]
    lift analyticOrderAt f 0 to ℕ using analyticOrderAt_ne_top_of_entire_ne_zero hf hf0 0 with k hk
    have hkm : m = k := by simp [m, analyticOrderNatAt, ← hk]
    simp [hkm]
  have hq_ord0 : meromorphicOrderAt q 0 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ 0), fun_meromorphicOrderAt_div
      (hf.analyticAt 0).meromorphicAt (han_pow 0 (mem_univ 0)).meromorphicAt, hf_ord0, hpow_ord0]
    simp
  have hq_ord_ne (z : ℂ) (hz : z ≠ 0) : meromorphicOrderAt q z = meromorphicOrderAt f z := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z), fun_meromorphicOrderAt_div
      (hf.analyticAt z).meromorphicAt (han_pow z (mem_univ z)).meromorphicAt]
    have hpz : meromorphicOrderAt (fun w : ℂ ↦ w ^ m) z = 0 := by
      rw [(han_pow z (mem_univ z)).meromorphicOrderAt_eq,
        (han_pow z (mem_univ z)).analyticOrderAt_eq_zero.mpr (pow_ne_zero m hz)]; rfl
    rw [hpz, sub_zero]
  have hq_an : AnalyticOnNhd ℂ q Set.univ := fun z _ ↦ by
    refine (hqnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rcases eq_or_ne z 0 with rfl | hz; · simp [hq_ord0]
    rw [hq_ord_ne z hz, (hf.analyticAt z).meromorphicOrderAt_eq]; cases analyticOrderAt f z <;> simp
  have hq_diff : Differentiable ℂ q := fun z ↦ (hq_an z (mem_univ z)).differentiableAt
  have hq0_ne : q 0 ≠ 0 := (hqnf (mem_univ 0)).meromorphicOrderAt_eq_zero_iff.mp hq_ord0
  have hprod (z : ℂ) : f z = z ^ m * q z := by
    have hev0 : ∀ᶠ w : ℂ in 𝓝[≠] z, w ≠ 0 := by
      rcases eq_or_ne z 0 with rfl | hz
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds hz)
    have hge : f =ᶠ[𝓝[≠] z] fun w ↦ w ^ m * q w := by
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z), hev0] with w hqw hw0
      rw [mul_comm, show q w = f w / w ^ m from hqw, div_mul_cancel₀ _ (pow_ne_zero m hw0)]
    exact ((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((continuous_pow m).mul hq_diff.continuous).continuousAt).mp hge).eq_of_nhds
  have hdiv_eq (w : ℂ) : MeromorphicOn.divisor q Set.univ w = (nonzeroZeroDivisor f w : ℤ) := by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hq_an.meromorphicOn.divisor_apply (mem_univ 0), hq_ord0]; simp
    · rw [hq_an.meromorphicOn.divisor_apply (mem_univ w), hq_ord_ne w hw,
        ← han_f.meromorphicOn.divisor_apply (mem_univ w),
        han_f.meromorphicOn.divisor_eq_analyticOrderNatAt (hf.analyticAt w) (mem_univ w),
        nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf w, ite_eq_right hw]
  refine ⟨q, hq_diff, hq0_ne, hprod, hdiv_eq, fun {A} hA ↦ (IsBigO.of_bound 1 ?_).orderLE hA⟩
  filter_upwards [eventually_cobounded_le_norm 1] with z hz
  rw [one_mul, hprod z, norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)

private theorem summable_nonzeroZeroDivisor_mul_norm_rpow {f : ℂ → ℂ} {A r : ℝ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (hord : TauCeti.OrderLE f A) (hAr : A < r) :
    Summable (fun ρ : Function.support (nonzeroZeroDivisor f) ↦
      (nonzeroZeroDivisor f ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
  obtain ⟨q, hq_diff, _, _, hdiv, hord_q⟩ := exists_div_pow_origin_order hf hf0
  have hsum_q := (hord_q hord).summable_divisor_mul_norm_rpow hq_diff hAr
  let e : Function.support (nonzeroZeroDivisor f) ≃ (MeromorphicOn.divisor q Set.univ).support :=
    ⟨fun ρ ↦ ⟨(ρ : ℂ), by rw [Function.mem_support, hdiv]; exact Nat.cast_ne_zero.mpr ρ.2⟩,
      fun ρ ↦ ⟨(ρ : ℂ), fun h0 ↦ ρ.2 (by rw [hdiv]; simp [h0])⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  exact (e.summable_iff.mpr hsum_q).congr fun ρ ↦ by dsimp [e]; rw [hdiv, Int.cast_natCast]

private theorem countable_support_of_isCanonicalDivisor {D : ℂ → ℕ} (hD : IsCanonicalDivisor D) :
    Countable (Function.support D) := by
  have huniv : (Set.univ : Set (Function.support D)) =
      ⋃ n : ℕ, {ρ : Function.support D | ‖(ρ : ℂ)‖ ≤ (n : ℝ)} := by
    ext ρ; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]; exact exists_nat_ge ‖(ρ : ℂ)‖
  exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion fun n ↦
    (hD.finite_support_norm_le n).countable)

private theorem exists_radius_avoiding_balls {S : Type*} [Countable S] (c : S → ℂ) (ε : S → ℝ)
    (hε_nn : ∀ i, 0 ≤ ε i) (hε_sum : Summable ε) (a : ℝ) :
    ∃ R ∈ Set.Icc a (a + 2 * (∑' i, ε i) + 1),
      ∀ z ∈ Metric.sphere (0 : ℂ) R, ∀ i : S, z ∉ Metric.ball (c i) (ε i) := by
  set M : ℝ := ∑' i, ε i; have hM_nn : 0 ≤ M := tsum_nonneg hε_nn
  set I : Set ℝ := Set.Icc a (a + 2 * M + 1)
  set U : Set ℝ := ⋃ i : S, Set.Ioo (‖c i‖ - ε i) (‖c i‖ + ε i)
  have hnot_sub : ¬ I ⊆ U := by
    intro hsub
    have hvolI : MeasureTheory.volume I = ENNReal.ofReal (2 * M + 1) := by
      rw [Real.volume_Icc, show a + 2 * M + 1 - a = 2 * M + 1 by ring]
    have hvolU : MeasureTheory.volume U ≤ ENNReal.ofReal (2 * M) := by
      refine (MeasureTheory.measure_iUnion_le _).trans ?_
      have hterm (i : S) : MeasureTheory.volume (Set.Ioo (‖c i‖ - ε i) (‖c i‖ + ε i)) =
          ENNReal.ofReal (2 * ε i) := by
        rw [Real.volume_Ioo, show ‖c i‖ + ε i - (‖c i‖ - ε i) = 2 * ε i by ring]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by linarith [hε_nn i]) (hε_sum.mul_left 2),
        tsum_mul_left]
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * M)).mp
      ((hvolI ▸ MeasureTheory.measure_mono hsub).trans hvolU)]
  obtain ⟨R, hRI, hRU⟩ := Set.not_subset.mp hnot_sub
  refine ⟨R, hRI, fun z hz i hzi ↦ hRU (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
  have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hdist : ‖z - c i‖ < ε i := by simpa [Metric.mem_ball, dist_eq_norm] using hzi
  have habs : |R - ‖c i‖| < ε i := (hzR ▸ abs_norm_sub_norm_le z (c i)).trans_lt hdist
  rw [abs_sub_lt_iff] at habs; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private theorem isFiniteOrder_exp_polynomial_eval (P : Polynomial ℂ) :
    TauCeti.IsFiniteOrder (fun z : ℂ ↦ Complex.exp (P.eval z)) := by
  rw [show (fun z : ℂ ↦ Complex.exp (P.eval z)) =
    fun z : ℂ ↦ ∏ k ∈ Finset.range (P.natDegree + 1), Complex.exp (P.coeff k * z ^ k)
    by ext z; rw [P.eval_eq_sum_range, Complex.exp_sum]]
  exact (TauCeti.OrderLE.prod (A := (P.natDegree : ℝ)) fun k hk ↦
    (TauCeti.orderLE_cexp_mul_pow (P.coeff k) k).mono
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).isFiniteOrder

private theorem exists_polynomial_canonicalProduct_factorization {f : ℂ → ℂ} {A : ℝ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (hA0 : 0 ≤ A) (hord : TauCeti.OrderLE f A) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ ⌊A⌋₊ ∧ ∀ z : ℂ, f z = z ^ analyticOrderNatAt f 0 *
      divisorCanonicalProduct ⌊A⌋₊ (nonzeroZeroDivisor f) z * Complex.exp (Q.eval z) := by
  set p : ℕ := ⌊A⌋₊; set D : ℂ → ℕ := nonzeroZeroDivisor f
  have hD : IsCanonicalDivisor D := isCanonicalDivisor_nonzeroZeroDivisor f
  have hp_le : (p : ℝ) ≤ A := Nat.floor_le hA0
  have hA_lt : A < (p : ℝ) + 1 := Nat.lt_floor_add_one A
  obtain ⟨q, hq_diff, hq0, hprod_q, hdiv_q, hord_q⟩ := exists_div_pow_origin_order hf hf0
  set r : ℝ := (2 * A + ((p : ℝ) + 1)) / 3; set r' : ℝ := (A + 2 * ((p : ℝ) + 1)) / 3
  set r'' : ℝ := (r' + ((p : ℝ) + 1)) / 2
  have ⟨hr0, hr1, hr2, hAr⟩ : 0 < r ∧ (p : ℝ) ≤ r ∧ r ≤ (p : ℝ) + 1 ∧ A < r :=
    ⟨by dsimp [r]; linarith, by dsimp [r]; linarith, by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hrr' : r < r' := by dsimp [r, r']; linarith
  have hr'r'' : r' < r'' := by dsimp [r', r'']; linarith
  have hsum_r := summable_nonzeroZeroDivisor_mul_norm_rpow hf hf0 hord hAr
  have hsum_p1 := hD.summable_mul_norm_rpow_of_le hr2 hsum_r
  set P : ℂ → ℂ := divisorCanonicalProduct p D
  have hP_diff : Differentiable ℂ P := differentiable_divisorCanonicalProduct hD hsum_p1
  have hq_an : AnalyticOnNhd ℂ q Set.univ := fun z _ ↦ hq_diff.analyticAt z
  have hP_an : AnalyticOnNhd ℂ P Set.univ := fun z _ ↦ hP_diff.analyticAt z
  have hdiv_eq : MeromorphicOn.divisor q Set.univ = MeromorphicOn.divisor P Set.univ := by
    ext z; rw [hdiv_q z, hP_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hP_diff.analyticAt z)
      (mem_univ z), analyticOrderNatAt_divisorCanonicalProduct hD hsum_p1 z]
  obtain ⟨L, hL_on, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hq_an hP_an
    ⟨0, mem_univ 0, hq0⟩ ⟨0, mem_univ 0, by simp [P]⟩ hdiv_eq
  have hL_diff : Differentiable ℂ L := differentiableOn_univ.mp hL_on
  obtain ⟨c, hc_pos, C, hC_pos, hP_lo⟩ :=
    exists_norm_divisorCanonicalProduct_ge_exp_neg_rpow hD hr0 hr1 hr2 hrr' hsum_r
  have hε_sum := summable_norm_rpow_of_summable_divisor_mul hsum_r
  let _ : Countable (Function.support D) := countable_support_of_isCanonicalDivisor hD
  set M_ε : ℝ := ∑' ρ : Function.support D, ‖(ρ : ℂ)‖ ^ (-r)
  have hMε_nn : 0 ≤ M_ε := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨C_q, hCq_pos, hb_q⟩ := ((hord_q hord).isBigO (hAr.trans hrr')).exists_pos
  obtain ⟨L₀, _, hL₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hb_q.bound
  have hexp_O : (fun w : ℂ ↦ Complex.exp (L w)) =O[cobounded ℂ]
      (fun w : ℂ ↦ Real.exp (((1 + C) * (2 : ℝ) ^ r') * ‖w‖ ^ r')) := by
    refine IsBigO.of_bound (C_q / c) ?_
    filter_upwards [eventually_cobounded_le_norm (max (max L₀ 1) (2 * M_ε + 2))] with w hw
    have hw_L₀ : L₀ ≤ ‖w‖ := ((le_max_left L₀ 1).trans (le_max_left _ _)).trans hw
    have hw_1 : 1 ≤ ‖w‖ := ((le_max_right L₀ 1).trans (le_max_left _ _)).trans hw
    have hw_M : 2 * M_ε + 2 ≤ ‖w‖ := (le_max_right _ _).trans hw
    obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_avoid⟩ := exists_radius_avoiding_balls
      (fun ρ : Function.support D ↦ (ρ : ℂ)) (fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r))
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hε_sum (‖w‖ + 1)
    have ⟨hR_le2, hR_pos⟩ : R ≤ 2 * ‖w‖ ∧ 0 < R := ⟨by linarith, by linarith⟩
    have hsphere (ξ : ℂ) (hξ : ξ ∈ Metric.sphere (0 : ℂ) R) :
        ‖Complex.exp (L ξ)‖ ≤ (C_q / c) * Real.exp (((1 + C) * (2 : ℝ) ^ r') * ‖w‖ ^ r') := by
      have hξR : ‖ξ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
      have hqξ : ‖q ξ‖ ≤ C_q * Real.exp (R ^ r') := by
        simpa [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hξR] using
          hL₀ (by linarith : L₀ ≤ ‖ξ‖)
      have hPξ : c * Real.exp (-C * R ^ r') ≤ ‖P ξ‖ := by
        simpa [P, hξR] using hP_lo ξ (hR_avoid ξ hξ)
      have hstep : ‖Complex.exp (L ξ)‖ ≤ (C_q * Real.exp (R ^ r')) / (c * Real.exp (-C * R ^ r')) :=
        (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hPξ (norm_nonneg _)).trans
          (by rw [mul_comm, ← norm_mul, ← show q ξ = P ξ * Complex.exp (L ξ) from
                hL_eq (mem_univ ξ)]; exact hqξ))
      have hdiv_ξ : ‖Complex.exp (L ξ)‖ ≤ (C_q / c) * Real.exp ((1 + C) * R ^ r') :=
        hstep.trans_eq (by rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring)
      refine hdiv_ξ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR_pos.le hR_le2 (by linarith))
        (by positivity)).trans_eq (by rw [Real.mul_rpow zero_le_two (norm_nonneg w)]; ring)
    have hexp_diff : Differentiable ℂ (fun ξ : ℂ ↦ Complex.exp (L ξ)) := hL_diff.cexp
    simpa only [Real.norm_eq_abs, Real.abs_exp] using
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        ⟨hexp_diff.differentiableOn, hexp_diff.continuous.continuousOn⟩
        (fun ξ hξ ↦ hsphere ξ (Metric.frontier_ball_subset_sphere hξ))
        (subset_closure (by rw [Metric.mem_ball, dist_zero_right]; linarith : w ∈ Metric.ball 0 R))
  have hL_O : L =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ r'') := hL_diff.isBigO_of_cexp_isBigO
    (by linarith) (hexp_O.trans (TauCeti.isBigO_exp_mul_norm_rpow ((1 + C) * (2 : ℝ) ^ r') hr'r''))
  have hr_o_real : (fun t : ℝ ↦ t ^ r'') =o[atTop] (fun t : ℝ ↦ t ^ (p + 1)) := by
    have hgf : ∀ᶠ t : ℝ in atTop, t ^ (p + 1) = 0 → t ^ r'' = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact False.elim (pow_ne_zero (p + 1) ht.ne' h0)
    refine (isLittleO_iff_tendsto' hgf).mpr
      ((tendsto_rpow_neg_atTop (by dsimp [r', r'']; linarith : 0 < (p : ℝ) + 1 - r'')).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_natCast t (p + 1), ← Real.rpow_sub ht]; congr 1; push_cast; ring
  have hr_o : (fun z : ℂ ↦ ‖z‖ ^ r'') =o[cobounded ℂ] (fun z : ℂ ↦ z ^ (p + 1)) :=
    ((hr_o_real.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans_isBigO (isBigO_of_le _ fun z ↦ by simp [norm_pow])
  obtain ⟨Q, hQ_deg, rfl⟩ :=
    hL_diff.exists_eq_polynomial_eval_of_isLittleO_pow (hL_O.trans_isLittleO hr_o)
  exact ⟨Q, hQ_deg, fun z ↦ by rw [hprod_q z, hL_eq (mem_univ z), mul_assoc]⟩

private theorem origin_and_divisor_symm_of_mul_conjNegConj_eq {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (heq : ∀ z : ℂ, f z * conjNegConj f z = g z * conjNegConj g z) :
    analyticOrderNatAt f 0 = analyticOrderNatAt g 0 ∧
      ∀ w : ℂ, nonzeroZeroDivisor f w + nonzeroZeroDivisor f (-starRingEnd ℂ w) =
        nonzeroZeroDivisor g w + nonzeroZeroDivisor g (-starRingEnd ℂ w) := by
  have hord_prod (h : ℂ → ℂ) (hh : Differentiable ℂ h) (hh0 : h ≠ 0) (z : ℂ) :
      analyticOrderNatAt (h * conjNegConj h) z =
        analyticOrderNatAt h z + analyticOrderNatAt h (-starRingEnd ℂ z) := by
    have h1 := analyticOrderAt_ne_top_of_entire_ne_zero hh hh0 z
    have h2 := analyticOrderAt_ne_top_of_entire_ne_zero (differentiable_conjNegConj hh)
      (fun hc ↦ hh0 (by rw [← conjNegConj_conjNegConj h, hc, conjNegConj_zero])) z
    rw [analyticOrderNatAt, analyticOrderAt_mul (hh.analyticAt z)
      ((differentiable_conjNegConj hh).analyticAt z), ENat.toNat_add h1 h2,
      ← analyticOrderNatAt, ← analyticOrderNatAt, analyticOrderNatAt_conjNegConj hh z]
  have hprod_eq : f * conjNegConj f = g * conjNegConj g := funext heq
  refine ⟨?_, fun w ↦ ?_⟩
  · have h0 := congrArg (fun φ : ℂ → ℂ ↦ analyticOrderNatAt φ 0) hprod_eq
    rw [hord_prod f hf hf0 0, hord_prod g hg hg0 0] at h0; simp only [map_zero, neg_zero] at h0
    omega
  · rcases eq_or_ne w 0 with rfl | hw; · simp
    have hw_eq := congrArg (fun φ : ℂ → ℂ ↦ analyticOrderNatAt φ w) hprod_eq
    rw [hord_prod f hf hf0 w, hord_prod g hg hg0 w] at hw_eq
    simpa only [nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hf,
      nonzeroZeroDivisor_eq_ite_analyticOrderNatAt hg, ite_eq_right hw,
      ite_eq_right (by simp [hw] : -starRingEnd ℂ w ≠ 0)] using hw_eq

private theorem eq_add_conjNegConj_of_mul_exp_eq {W L₁ L₂ : ℂ → ℂ}
    (hW : Differentiable ℂ W) (hW_ne : W ≠ 0) (hL₁ : Differentiable ℂ L₁)
    (hL₂ : Differentiable ℂ L₂) (heq : ∀ z : ℂ, W z * Complex.exp (L₁ z + conjNegConj L₁ z) =
      W z * Complex.exp (L₂ z + conjNegConj L₂ z)) :
    ∀ z : ℂ, L₁ z + conjNegConj L₁ z = L₂ z + conjNegConj L₂ z := by
  have hS₁ : Differentiable ℂ (fun z ↦ L₁ z + conjNegConj L₁ z) := by fun_prop
  have hS₂ : Differentiable ℂ (fun z ↦ L₂ z + conjNegConj L₂ z) := by fun_prop
  have hexp_diff_zero : (fun z : ℂ ↦ Complex.exp (L₁ z + conjNegConj L₁ z) -
      Complex.exp (L₂ z + conjNegConj L₂ z)) = 0 :=
    (eq_zero_or_eq_zero_of_entire_mul_eq_zero hW (hS₁.cexp.sub hS₂.cexp) fun z ↦ by
      dsimp only [Pi.sub_apply]; rw [mul_sub, heq z, sub_self]).resolve_left hW_ne
  set Δ : ℂ → ℂ := fun z ↦ (L₁ z + conjNegConj L₁ z) - (L₂ z + conjNegConj L₂ z)
  have hΔ_diff : Differentiable ℂ Δ := hS₁.sub hS₂
  have hexp_Δ (z : ℂ) : Complex.exp (Δ z) = 1 := by
    dsimp [Δ]; rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact sub_eq_zero.mp (congrFun hexp_diff_zero z)
  have hderiv_Δ (z : ℂ) : deriv Δ z = 0 := by
    have hd := (hΔ_diff z).hasDerivAt.cexp
    have hd0 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Δ w)) 0 z := by
      simpa only [funext hexp_Δ] using hasDerivAt_const z (1 : ℂ)
    exact (mul_eq_zero.mp (hd.unique hd0)).resolve_left (Complex.exp_ne_zero _)
  have hΔ0 : Δ 0 = 0 := by
    have hexp_re : Real.exp (Δ 0).re = 1 := by
      simpa only [Complex.norm_exp, norm_one] using congrArg norm (hexp_Δ 0)
    have hre : (Δ 0).re = 0 := by
      simpa only [Real.log_exp, Real.log_one] using congrArg Real.log hexp_re
    exact Complex.ext hre (by simp [Δ])
  exact fun z ↦ sub_eq_zero.mp ((is_const_of_deriv_eq_zero hΔ_diff hderiv_Δ z 0).trans hΔ0)

/-- **Hadamard divisor-splitting factorization.** If `f, g` are entire functions of finite growth
order with `f ≠ 0` and `f * conjNegConj f = g * conjNegConj g`, then `g ≠ 0` and there exist
nonzero entire functions `u, v` of finite growth order such that `f = u * v` and
`g = u * conjNegConj v`. -/
theorem exists_entire_mul_and_mul_conjNegConj {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g) (hf0 : f ≠ 0)
    (heq : ∀ z : ℂ, f z * conjNegConj f z = g z * conjNegConj g z) :
    g ≠ 0 ∧ ∃ u v : ℂ → ℂ, Differentiable ℂ u ∧ Differentiable ℂ v ∧
      TauCeti.IsFiniteOrder u ∧ TauCeti.IsFiniteOrder v ∧ u ≠ 0 ∧ v ≠ 0 ∧
      (∀ z : ℂ, f z = u z * v z) ∧ (∀ z : ℂ, g z = u z * conjNegConj v z) := by
  have hg0 : g ≠ 0 := fun hg_zero ↦ hf0 (eq_zero_of_mul_conjNegConj_eq_zero hf fun z ↦ by
    rw [heq z, hg_zero, Pi.zero_apply, zero_mul])
  refine ⟨hg0, ?_⟩
  obtain ⟨hm_eq, hD_symm⟩ := origin_and_divisor_symm_of_mul_conjNegConj_eq hf hg hf0 hg0 heq
  set m : ℕ := analyticOrderNatAt f 0
  set Df : ℂ → ℕ := nonzeroZeroDivisor f; set Dg : ℂ → ℕ := nonzeroZeroDivisor g
  set D₀ : ℂ → ℕ := fun w ↦ min (Df w) (Dg w)
  set D₁ : ℂ → ℕ := fun w ↦ Df w - D₀ w; set D₂ : ℂ → ℕ := fun w ↦ Dg w - D₀ w
  have hD₀1 : (fun w ↦ D₀ w + D₁ w) = Df := by ext w; dsimp [D₀, D₁]; omega
  have hD₀2 : (fun w ↦ D₀ w + D₂ w) = Dg := by ext w; dsimp [D₀, D₂]; omega
  have hD₂_eq : D₂ = fun w ↦ D₁ (-starRingEnd ℂ w) := by
    ext w; have := hD_symm w; dsimp [Df, Dg, D₀, D₁, D₂] at *; omega
  obtain ⟨Af, hAf0, hAf⟩ := hfo.exists_nonneg; obtain ⟨Ag, _, hAg⟩ := hgo.exists_nonneg
  set A : ℝ := max Af Ag; have hA0 : 0 ≤ A := le_trans hAf0 (le_max_left _ _)
  have hfA : TauCeti.OrderLE f A := hAf.mono (le_max_left _ _)
  have hgA : TauCeti.OrderLE g A := hAg.mono (le_max_right _ _)
  set p : ℕ := ⌊A⌋₊; set r : ℝ := (A + ((p : ℝ) + 1)) / 2
  have ⟨hp_le, hA_lt⟩ : (p : ℝ) ≤ A ∧ A < (p : ℝ) + 1 :=
    ⟨Nat.floor_le hA0, Nat.lt_floor_add_one A⟩
  have ⟨hr0, hr1, hr2, hAr⟩ : 0 < r ∧ (p : ℝ) ≤ r ∧ r ≤ (p : ℝ) + 1 ∧ A < r :=
    ⟨by dsimp [r]; linarith, by dsimp [r]; linarith, by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hD₀_can : IsCanonicalDivisor D₀ := (isCanonicalDivisor_nonzeroZeroDivisor f).min Dg
  have hD₁_can : IsCanonicalDivisor D₁ := (isCanonicalDivisor_nonzeroZeroDivisor f).sub D₀
  have hD₂_can : IsCanonicalDivisor D₂ := (isCanonicalDivisor_nonzeroZeroDivisor g).sub D₀
  have hsum_sub {E F : ℂ → ℕ} (hle : ∀ w, E w ≤ F w)
      (hF : Summable (fun ρ : Function.support F ↦ (F ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
      Summable (fun ρ : Function.support E ↦ (E ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
    let ι : Function.support E → Function.support F :=
      fun ρ ↦ ⟨(ρ : ℂ), fun h0 ↦ ρ.2 (Nat.eq_zero_of_le_zero (h0 ▸ hle ρ))⟩
    have hι : Function.Injective ι := fun a b hab ↦
      Subtype.ext (congrArg (fun x : Function.support F ↦ (x : ℂ)) hab)
    exact (hF.comp_injective hι).of_nonneg_of_le (fun _ ↦ by positivity) fun ρ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle ρ)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_D₀_r := hsum_sub (fun w ↦ min_le_left (Df w) (Dg w))
    (summable_nonzeroZeroDivisor_mul_norm_rpow hf hf0 hfA hAr)
  have hsum_D₁_r := hsum_sub (fun w ↦ Nat.sub_le (Df w) (D₀ w))
    (summable_nonzeroZeroDivisor_mul_norm_rpow hf hf0 hfA hAr)
  have hsum_D₂_r := hsum_sub (fun w ↦ Nat.sub_le (Dg w) (D₀ w))
    (summable_nonzeroZeroDivisor_mul_norm_rpow hg hg0 hgA hAr)
  have hsum_D₀_p1 := hD₀_can.summable_mul_norm_rpow_of_le hr2 hsum_D₀_r
  have hsum_D₁_p1 := hD₁_can.summable_mul_norm_rpow_of_le hr2 hsum_D₁_r
  have hsum_D₂_p1 := hD₂_can.summable_mul_norm_rpow_of_le hr2 hsum_D₂_r
  set P₀ : ℂ → ℂ := divisorCanonicalProduct p D₀; set P₁ : ℂ → ℂ := divisorCanonicalProduct p D₁
  have hP₀_diff : Differentiable ℂ P₀ := differentiable_divisorCanonicalProduct hD₀_can hsum_D₀_p1
  have hP₁_diff : Differentiable ℂ P₁ := differentiable_divisorCanonicalProduct hD₁_can hsum_D₁_p1
  have hP₁_conj (z : ℂ) : conjNegConj P₁ z = divisorCanonicalProduct p D₂ z := by
    rw [conjNegConj_apply, conj_divisorCanonicalProduct_neg_conj, ← hD₂_eq]
  obtain ⟨Qf, _, hQf⟩ := exists_polynomial_canonicalProduct_factorization hf hf0 hA0 hfA
  obtain ⟨Qg, _, hQg⟩ := exists_polynomial_canonicalProduct_factorization hg hg0 hA0 hgA
  have hf_fac (z : ℂ) : f z = z ^ m * (P₀ z * P₁ z) * Complex.exp (Qf.eval z) := by
    rw [hQf z]; change z ^ m * divisorCanonicalProduct p Df z * Complex.exp (Qf.eval z) = _
    rw [← hD₀1, divisorCanonicalProduct_add hD₀_can hD₁_can hsum_D₀_p1 hsum_D₁_p1 z]
  have hg_fac (z : ℂ) : g z = z ^ m * (P₀ z * conjNegConj P₁ z) * Complex.exp (Qg.eval z) := by
    rw [hQg z, ← hm_eq]; change z ^ m * divisorCanonicalProduct p Dg z * Complex.exp (Qg.eval z) = _
    rw [← hD₀2, divisorCanonicalProduct_add hD₀_can hD₂_can hsum_D₀_p1 hsum_D₂_p1 z, hP₁_conj z]
  set W : ℂ → ℂ := fun z ↦ z ^ m * conjNegConj (fun w : ℂ ↦ w ^ m) z *
    P₀ z * conjNegConj P₀ z * P₁ z * conjNegConj P₁ z
  have hW_diff : Differentiable ℂ W := by dsimp [W]; fun_prop
  have hff (z : ℂ) : f z * conjNegConj f z =
      W z * Complex.exp (Qf.eval z + conjNegConj Qf.eval z) := by
    have hcf : conjNegConj f z = conjNegConj (fun w : ℂ ↦ w ^ m) z *
        (conjNegConj P₀ z * conjNegConj P₁ z) * Complex.exp (conjNegConj Qf.eval z) := by
      rw [show f = (fun w : ℂ ↦ w ^ m) * (P₀ * P₁) * (fun w ↦ Complex.exp (Qf.eval w))
        from funext hf_fac]; simp [← Complex.exp_conj]
    rw [hf_fac z, hcf, Complex.exp_add]; dsimp [W]; ring
  have hgg (z : ℂ) : g z * conjNegConj g z =
      W z * Complex.exp (Qg.eval z + conjNegConj Qg.eval z) := by
    have hcg : conjNegConj g z = conjNegConj (fun w : ℂ ↦ w ^ m) z *
        (conjNegConj P₀ z * P₁ z) * Complex.exp (conjNegConj Qg.eval z) := by
      rw [show g = (fun w : ℂ ↦ w ^ m) * (P₀ * conjNegConj P₁) * (fun w ↦ Complex.exp (Qg.eval w))
        from funext hg_fac]; simp [← Complex.exp_conj]
    rw [hg_fac z, hcg, Complex.exp_add]; dsimp [W]; ring
  have hW_ne : W ≠ 0 := fun hW0 ↦ hf0 (eq_zero_of_mul_conjNegConj_eq_zero hf fun z ↦ by
    rw [hff z, hW0, Pi.zero_apply, zero_mul])
  have hpoly_symm := eq_add_conjNegConj_of_mul_exp_eq hW_diff hW_ne
    (differentiable_polynomial_eval Qf) (differentiable_polynomial_eval Qg)
    (fun z ↦ by rw [← hff z, ← hgg z, heq z])
  set Pu : Polynomial ℂ := Polynomial.C (1 / 2) * (Qf + Qg)
  set Pv : Polynomial ℂ := Polynomial.C (1 / 2) * (Qf - Qg)
  set u : ℂ → ℂ := fun z ↦ z ^ m * P₀ z * Complex.exp (Pu.eval z)
  set v : ℂ → ℂ := fun z ↦ P₁ z * Complex.exp (Pv.eval z)
  have hu_diff : Differentiable ℂ u :=
    ((differentiable_id.pow m).mul hP₀_diff).mul (differentiable_polynomial_eval Pu).cexp
  have hv_diff : Differentiable ℂ v := hP₁_diff.mul (differentiable_polynomial_eval Pv).cexp
  have hu_fo : TauCeti.IsFiniteOrder u :=
    ((by simpa using (Polynomial.X ^ m : Polynomial ℂ).isFiniteOrder_eval :
      TauCeti.IsFiniteOrder (fun z : ℂ ↦ z ^ m)).mul
      (orderLE_divisorCanonicalProduct hD₀_can hr0 hr1 hr2 hsum_D₀_r).isFiniteOrder).mul
      (isFiniteOrder_exp_polynomial_eval Pu)
  have hv_fo : TauCeti.IsFiniteOrder v :=
    (orderLE_divisorCanonicalProduct hD₁_can hr0 hr1 hr2 hsum_D₁_r).isFiniteOrder.mul
      (isFiniteOrder_exp_polynomial_eval Pv)
  have hf_uv (z : ℂ) : f z = u z * v z := by
    have hsum : Pu.eval z + Pv.eval z = Qf.eval z := by
      simp only [Pu, Pv, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C]; ring
    rw [hf_fac z, ← hsum, Complex.exp_add]; dsimp [u, v]; ring
  have hg_uv (z : ℂ) : g z = u z * conjNegConj v z := by
    have hcv : conjNegConj v z =
        conjNegConj P₁ z * Complex.exp ((conjNegConj Qf.eval z - conjNegConj Qg.eval z) / 2) := by
      have hpv : conjNegConj Pv.eval z =
          (conjNegConj Qf.eval z - conjNegConj Qg.eval z) / 2 := by
        simp only [Pv, conjNegConj_apply, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, map_mul, map_div₀, map_one, map_ofNat, map_sub]; ring
      rw [conjNegConj_apply, map_mul, ← conjNegConj_apply P₁ z, ← Complex.exp_conj,
        ← conjNegConj_apply Pv.eval z, hpv]
    have hsum : Pu.eval z + (conjNegConj Qf.eval z - conjNegConj Qg.eval z) / 2 = Qg.eval z := by
      have hpu : Pu.eval z = (Qf.eval z + Qg.eval z) / 2 := by
        simp only [Pu, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]; ring
      rw [hpu]; linear_combination (1 / 2 : ℂ) * hpoly_symm z
    rw [hg_fac z, ← hsum, Complex.exp_add, hcv]; dsimp [u]; ring
  have hu_ne : u ≠ 0 := fun hu0 ↦ hf0 (funext fun z ↦ by rw [hf_uv z, hu0, Pi.zero_apply, zero_mul])
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf0 (funext fun z ↦ by rw [hf_uv z, hv0, Pi.zero_apply, mul_zero])
  exact ⟨u, v, hu_diff, hv_diff, hu_fo, hv_fo, hu_ne, hv_ne, hf_uv, hg_uv⟩

/-! ### 3. Mc Donald's entire Hermite phase and magnitude retrieval theorems -/

private theorem exists_norm_eq_one_eq_smul_conjNegConj_of_wronskian_eq_zero {w : ℂ → ℂ}
    (hw : Differentiable ℂ w) (hw0 : w ≠ 0)
    (hW : ∀ z : ℂ, deriv w z * conjNegConj w z - w z * deriv (conjNegConj w) z = 0) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ w = α • conjNegConj w := by
  obtain ⟨z₁, hz₁⟩ := Function.ne_iff.mp hw0; set z₀ : ℂ := -starRingEnd ℂ z₁
  have hw_conj : Differentiable ℂ (conjNegConj w) := differentiable_conjNegConj hw
  have hz₀_ne : conjNegConj w z₀ ≠ 0 := by simpa [z₀] using hz₁
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hw_conj.continuous.continuousAt.eventually_ne hz₀_ne)
  have hball_ne (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) : conjNegConj w z ≠ 0 :=
    hball (by simpa [Metric.mem_ball] using hz)
  have hq_deriv (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) :
      HasDerivAt (fun ξ : ℂ ↦ w ξ / conjNegConj w ξ) 0 z := by
    have hd := (hw z).hasDerivAt.div (hw_conj z).hasDerivAt (hball_ne z hz)
    rwa [hW z, zero_div] at hd
  have hq_diffOn : DifferentiableOn ℂ (fun ξ : ℂ ↦ w ξ / conjNegConj w ξ) (Metric.ball z₀ δ) :=
    fun z hz ↦ (hq_deriv z hz).differentiableAt.differentiableWithinAt
  have hq_eqOn : Set.EqOn (deriv fun ξ : ℂ ↦ w ξ / conjNegConj w ξ) 0 (Metric.ball z₀ δ) :=
    fun z hz ↦ (hq_deriv z hz).deriv
  set α : ℂ := w z₀ / conjNegConj w z₀
  have hloc : (fun z : ℂ ↦ w z - α * conjNegConj w z) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    have hdiv : w z / conjNegConj w z = α :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ δ).isPreconnected
        hq_diffOn hq_eqOn hz (Metric.mem_ball_self hδ)
    rw [Pi.zero_apply, sub_eq_zero, ← hdiv, div_mul_cancel₀ _ (hball_ne z hz)]
  have hglob : w = α • conjNegConj w := funext fun z ↦
    sub_eq_zero.mp ((AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun ξ _ ↦ (hw.sub (hw_conj.const_mul α)).analyticAt ξ)
      isPreconnected_univ (mem_univ z₀) hloc) (mem_univ z))
  have hnorm_α : ‖α‖ = 1 := by
    have h2 := congrFun (congrArg conjNegConj hglob) z₁
    rw [conjNegConj_smul, conjNegConj_conjNegConj] at h2
    have hsq : w z₁ = (α * starRingEnd ℂ α) * w z₁ := by
      calc w z₁ = α * conjNegConj w z₁ := congrFun hglob z₁
        _ = (α * starRingEnd ℂ α) * w z₁ := by rw [h2, Pi.smul_apply, smul_eq_mul]; ring
    have hmul1 : α * starRingEnd ℂ α = 1 := mul_right_cancel₀ hz₁ (by linear_combination -hsq)
    rw [Complex.mul_conj', ← Complex.ofReal_pow] at hmul1
    nlinarith [norm_nonneg α, (by exact_mod_cast hmul1 : ‖α‖ ^ 2 = 1)]
  exact ⟨α, hnorm_α, hglob⟩

private theorem phaseEquiv_symm_imp {σ : (ℂ → ℂ) → ℂ → ℂ} (hinv : Function.Involutive σ)
    (hsmul : ∀ (c : ℂ) (h : ℂ → ℂ), σ (c • h) = starRingEnd ℂ c • σ h) {h₁ h₂ : ℂ → ℂ} :
    (∃ α : ℂ, ‖α‖ = 1 ∧ (h₁ = α • h₂ ∨ h₁ = α • σ h₂)) →
      ∃ α : ℂ, ‖α‖ = 1 ∧ (h₂ = α • h₁ ∨ h₂ = α • σ h₁) := by
  rintro ⟨α, hα, hfg | hfg⟩
  · have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact ⟨α⁻¹, by rw [norm_inv, hα, inv_one], Or.inl (by rw [hfg, inv_smul_smul₀ hα0])⟩
  · have hc := congrArg σ hfg; rw [hsmul, hinv h₂] at hc
    exact ⟨α, hα, Or.inr (by
      rw [hc, smul_smul, Complex.mul_conj', hα, Complex.ofReal_one, one_pow, one_smul])⟩

/-- Unimodular imaginary-axis phase equivalence between `f, g : ℂ → ℂ` is symmetric. -/
theorem exists_norm_eq_one_eq_smul_or_conjNegConj_comm {f g : ℂ → ℂ} :
    (∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjNegConj g)) ↔
      (∃ α : ℂ, ‖α‖ = 1 ∧ (g = α • f ∨ g = α • conjNegConj f)) :=
  ⟨phaseEquiv_symm_imp conjNegConj_conjNegConj conjNegConj_smul,
    phaseEquiv_symm_imp conjNegConj_conjNegConj conjNegConj_smul⟩

/-- Unimodular real-axis phase equivalence between `f, g : ℂ → ℂ` is symmetric. -/
theorem exists_norm_eq_one_eq_smul_or_conjConj_comm {f g : ℂ → ℂ} :
    (∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjConj g)) ↔
      (∃ α : ℂ, ‖α‖ = 1 ∧ (g = α • f ∨ g = α • conjConj f)) :=
  ⟨phaseEquiv_symm_imp conjConj_conjConj conjConj_smul,
    phaseEquiv_symm_imp conjConj_conjConj conjConj_smul⟩

/-- **Mc Donald's entire Hermite phase retrieval theorem (imaginary-axis formulation).**
If entire functions `f, g` of finite growth order satisfy `f * conjNegConj f = g * conjNegConj g`
and `deriv f * conjNegConj (deriv f) = deriv g * conjNegConj (deriv g)` on `ℂ`, then `f = α • g`
or `f = α • conjNegConj g` for a unimodular constant `α`. -/
theorem eq_smul_or_conjNegConj_of_hermite_eq {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g)
    (h0 : ∀ z : ℂ, f z * conjNegConj f z = g z * conjNegConj g z)
    (h1 : ∀ z : ℂ, deriv f z * conjNegConj (deriv f) z = deriv g z * conjNegConj (deriv g) z) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjNegConj g) := by
  by_cases hf0 : f = 0
  · have hg0 : g = 0 := eq_zero_of_mul_conjNegConj_eq_zero hg fun z ↦ by
      rw [← h0 z, hf0, Pi.zero_apply, zero_mul]
    exact ⟨1, norm_one, Or.inl (by simp [hf0, hg0])⟩
  · obtain ⟨_, u, v, hu, hv, _, _, hu0, hv0, hf_uv, hg_uv⟩ :=
      exists_entire_mul_and_mul_conjNegConj hf hg hfo hgo hf0 h0
    have hvc : Differentiable ℂ (conjNegConj v) := differentiable_conjNegConj hv
    have hdf : deriv f = deriv u * v + u * deriv v :=
      funext fun z ↦ by rw [show f = u * v from funext hf_uv]; exact deriv_mul (hu z) (hv z)
    have hdg : deriv g = deriv u * conjNegConj v - u * conjNegConj (deriv v) := by
      ext z; rw [show g = u * conjNegConj v from funext hg_uv]
      have hd := deriv_mul (hu z) (hvc z); rw [deriv_conjNegConj hv z] at hd
      change deriv (u * conjNegConj v) z =
        deriv u z * conjNegConj v z - u z * conjNegConj (deriv v) z
      linear_combination hd
    have hwronsk_prod (z : ℂ) :
        (deriv u z * conjNegConj u z - u z * deriv (conjNegConj u) z) *
          (deriv v z * conjNegConj v z - v z * deriv (conjNegConj v) z) = 0 := by
      have hdf_conj : conjNegConj (deriv f) z = conjNegConj (deriv u) z * conjNegConj v z +
          conjNegConj u z * conjNegConj (deriv v) z := by rw [hdf]; simp
      have hdg_conj : conjNegConj (deriv g) z =
          conjNegConj (deriv u) z * v z - conjNegConj u z * deriv v z := by rw [hdg]; simp
      have hz1 := sub_eq_zero.mpr (h1 z)
      rw [congrFun hdf z, hdf_conj, congrFun hdg z, hdg_conj] at hz1
      rw [deriv_conjNegConj hu z, deriv_conjNegConj hv z]
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hz1; linear_combination hz1
    rcases eq_zero_or_eq_zero_of_entire_mul_eq_zero (by fun_prop) (by fun_prop) hwronsk_prod with
      hWu | hWv
    · obtain ⟨α, hα, hu_eq⟩ := exists_norm_eq_one_eq_smul_conjNegConj_of_wronskian_eq_zero
        hu hu0 (fun z ↦ congrFun hWu z)
      refine ⟨α, hα, Or.inr (funext fun z ↦ ?_)⟩
      have hcg : conjNegConj g z = conjNegConj u z * v z := by
        rw [show g = u * conjNegConj v from funext hg_uv]; simp
      simp only [hf_uv z, congrFun hu_eq z, Pi.smul_apply, smul_eq_mul, hcg]; ring
    · obtain ⟨α, hα, hv_eq⟩ := exists_norm_eq_one_eq_smul_conjNegConj_of_wronskian_eq_zero
        hv hv0 (fun z ↦ congrFun hWv z)
      exact ⟨α, hα, Or.inl (funext fun z ↦ by
        simp only [hf_uv z, hg_uv z, congrFun hv_eq z, Pi.smul_apply, smul_eq_mul]; ring)⟩

/-- **Mc Donald's entire Hermite phase retrieval theorem (real-axis formulation).**
If entire functions `f, g` of finite growth order satisfy `f * conjConj f = g * conjConj g` and
`deriv f * conjConj (deriv f) = deriv g * conjConj (deriv g)` on `ℂ`, then `f = α • g` or
`f = α • conjConj g` for a unimodular constant `α`. -/
theorem eq_smul_or_conjConj_of_hermite_eq {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g)
    (h0 : ∀ z : ℂ, f z * conjConj f z = g z * conjConj g z)
    (h1 : ∀ z : ℂ, deriv f z * conjConj (deriv f) z = deriv g z * conjConj (deriv g) z) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjConj g) := by
  set F : ℂ → ℂ := fun z ↦ f (Complex.I * z); set G : ℂ → ℂ := fun z ↦ g (Complex.I * z)
  have hF : Differentiable ℂ F := hf.comp ((differentiable_const _).mul differentiable_id)
  have hG : Differentiable ℂ G := hg.comp ((differentiable_const _).mul differentiable_id)
  have hFo : TauCeti.IsFiniteOrder F := by simpa [F] using hfo.comp_mul_add Complex.I 0
  have hGo : TauCeti.IsFiniteOrder G := by simpa [G] using hgo.comp_mul_add Complex.I 0
  have hderiv_rot (h : ℂ → ℂ) (hh : Differentiable ℂ h) :
      deriv (fun z : ℂ ↦ h (Complex.I * z)) = Complex.I • fun z ↦ deriv h (Complex.I * z) := by
    ext z
    have hd : HasDerivAt (fun w : ℂ ↦ h (Complex.I * w)) (deriv h (Complex.I * z) * Complex.I) z :=
      (hh (Complex.I * z)).hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul Complex.I)
    rw [hd.deriv, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hF0 (z : ℂ) : F z * conjNegConj F z = G z * conjNegConj G z := by
    simp only [F, G, conjNegConj_comp_I_mul]; exact h0 (Complex.I * z)
  have hF1 (z : ℂ) : deriv F z * conjNegConj (deriv F) z =
      deriv G z * conjNegConj (deriv G) z := by
    rw [hderiv_rot f hf, hderiv_rot g hg, conjNegConj_smul, conjNegConj_smul]
    simp only [Pi.smul_apply, smul_eq_mul, conj_I, conjNegConj_comp_I_mul]
    linear_combination -(Complex.I ^ 2) * h1 (Complex.I * z)
  obtain ⟨α, hα, hFG | hFG⟩ := eq_smul_or_conjNegConj_of_hermite_eq hF hG hFo hGo hF0 hF1
  · exact ⟨α, hα, Or.inl (funext fun w ↦ by simpa [F, G, ← mul_assoc] using congrFun hFG (-I * w))⟩
  · refine ⟨α, hα, Or.inr (funext fun w ↦ ?_)⟩
    have hw := congrFun hFG (-Complex.I * w)
    have hcw : conjNegConj G (-Complex.I * w) = conjConj g w := by
      simpa only [G, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] using
        conjNegConj_comp_I_mul g (-Complex.I * w)
    dsimp only [F, Pi.smul_apply, smul_eq_mul] at hw ⊢; rw [hcw] at hw
    simpa only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] using hw

/-- Every subset `Γ ⊆ ℝ` of nonzero Lebesgue outer measure possesses an accumulation point in `ℝ`
(without any measurability assumption on `Γ`). -/
theorem exists_accPt_of_volume_ne_zero {Γ : Set ℝ} (hΓ : MeasureTheory.volume Γ ≠ 0) :
    ∃ x₀ : ℝ, AccPt x₀ (Filter.principal Γ) := by
  have huncount : ¬ Γ.Countable := fun hcnt ↦ hΓ (hcnt.measure_zero MeasureTheory.volume)
  have hcover : Γ = ⋃ N : ℕ, (Γ ∩ Set.Icc (-(N : ℝ)) N) := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩; obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact ⟨N, hx, (neg_le_neg hN).trans (neg_abs_le x), (le_abs_self x).trans hN⟩
  have hex_inf : ∃ N : ℕ, (Γ ∩ Set.Icc (-(N : ℝ)) N).Infinite := by
    by_contra! hall; exact huncount (hcover ▸ Set.countable_iUnion fun N ↦ (hall N).countable)
  obtain ⟨N, hinf⟩ := hex_inf
  obtain ⟨x₀, _, hx₀⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_Icc Set.inter_subset_right
  exact ⟨x₀, hx₀.mono (Filter.principal_mono.mpr Set.inter_subset_left)⟩

/-- **Real-line Hermite magnitude retrieval (complex accumulation-point formulation).**
If entire functions `f, g` of finite growth order satisfy `‖f γ‖ = ‖g γ‖` and
`‖deriv f γ‖ = ‖deriv g γ‖` on a subset `Γ ⊆ ℝ` whose image in `ℂ` has an accumulation point
`z₀ : ℂ`, then `f = α • g` or `f = α • conjConj g` for a unimodular constant `α`. -/
theorem eq_smul_or_conjConj_of_norm_eq_on_accPt_image {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g)
    {Γ : Set ℝ} {z₀ : ℂ} (hacc : AccPt z₀ (Filter.principal (((↑) : ℝ → ℂ) '' Γ)))
    (h0 : ∀ γ ∈ Γ, ‖f (γ : ℂ)‖ = ‖g (γ : ℂ)‖)
    (h1 : ∀ γ ∈ Γ, ‖deriv f (γ : ℂ)‖ = ‖deriv g (γ : ℂ)‖) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjConj g) := by
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] z₀, z ∈ ((↑) : ℝ → ℂ) '' Γ := accPt_iff_frequently_nhdsNE.mp hacc
  have id_from_real {φ ψ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ)
      (hn : ∀ γ ∈ Γ, ‖φ (γ : ℂ)‖ = ‖ψ (γ : ℂ)‖) :
      ∀ z : ℂ, φ z * conjConj φ z = ψ z * conjConj ψ z := by
    have hlhs : Differentiable ℂ (fun z ↦ φ z * conjConj φ z) := hφ.mul (differentiable_conjConj hφ)
    have hrhs : Differentiable ℂ (fun z ↦ ψ z * conjConj ψ z) := hψ.mul (differentiable_conjConj hψ)
    have hfreq_eq : ∃ᶠ z : ℂ in 𝓝[≠] z₀, φ z * conjConj φ z = ψ z * conjConj ψ z :=
      hfreq.mono fun _ ⟨γ, hγ, hγz⟩ ↦ by
        subst hγz; rw [mul_conjConj_ofReal, mul_conjConj_ofReal, hn γ hγ]
    exact fun z ↦ congrFun (AnalyticOnNhd.eq_of_frequently_eq
      (fun w _ ↦ hlhs.analyticAt w) (fun w _ ↦ hrhs.analyticAt w) hfreq_eq) z
  exact eq_smul_or_conjConj_of_hermite_eq hf hg hfo hgo
    (id_from_real hf hg h0) (id_from_real (by fun_prop) (by fun_prop) h1)

/-- **Real-line Hermite magnitude retrieval (real accumulation-point formulation).**
If entire functions `f, g` of finite growth order satisfy `‖f γ‖ = ‖g γ‖` and
`‖deriv f γ‖ = ‖deriv g γ‖` on `Γ ⊆ ℝ` having an accumulation point `x₀ : ℝ`, then `f = α • g` or
`f = α • conjConj g` for a unimodular constant `α`. -/
theorem eq_smul_or_conjConj_of_norm_eq_on_accPt {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g)
    {Γ : Set ℝ} {x₀ : ℝ} (hacc : AccPt x₀ (Filter.principal Γ))
    (h0 : ∀ γ ∈ Γ, ‖f (γ : ℂ)‖ = ‖g (γ : ℂ)‖)
    (h1 : ∀ γ ∈ Γ, ‖deriv f (γ : ℂ)‖ = ‖deriv g (γ : ℂ)‖) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjConj g) := by
  have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy ↦ by
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj] using hy
  have haccC : AccPt (x₀ : ℂ) (Filter.principal (((↑) : ℝ → ℂ) '' Γ)) :=
    accPt_iff_frequently_nhdsNE.mpr
      (htend.frequently ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun y hy ↦ ⟨y, hy, rfl⟩))
  exact eq_smul_or_conjConj_of_norm_eq_on_accPt_image hf hg hfo hgo haccC h0 h1

/-- **Real-line Hermite magnitude retrieval (positive-measure formulation).**
If entire functions `f, g` of finite growth order satisfy `‖f γ‖ = ‖g γ‖` and
`‖deriv f γ‖ = ‖deriv g γ‖` on a subset `Γ ⊆ ℝ` of nonzero Lebesgue outer measure, then
`f = α • g` or `f = α • conjConj g` for a unimodular constant `α`. -/
theorem eq_smul_or_conjConj_of_norm_eq_on_pos_volume {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : TauCeti.IsFiniteOrder f) (hgo : TauCeti.IsFiniteOrder g) {Γ : Set ℝ}
    (hΓ : MeasureTheory.volume Γ ≠ 0) (h0 : ∀ γ ∈ Γ, ‖f (γ : ℂ)‖ = ‖g (γ : ℂ)‖)
    (h1 : ∀ γ ∈ Γ, ‖deriv f (γ : ℂ)‖ = ‖deriv g (γ : ℂ)‖) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (f = α • g ∨ f = α • conjConj g) := by
  obtain ⟨x₀, hx₀⟩ := exists_accPt_of_volume_ne_zero hΓ
  exact eq_smul_or_conjConj_of_norm_eq_on_accPt hf hg hfo hgo hx₀ h0 h1

/-! ### 4. Sharpness counterexamples without derivative measurements -/

/-- **Sharpness of derivative measurements (imaginary-axis formulation).**
The quadratic polynomials `f(z) = (z - 1)(z - 2)` and `g(z) = (-z - 1)(z - 2)` are entire of
finite growth order and satisfy `f * conjNegConj f = g * conjNegConj g`, yet `f ≠ α • g` and
`f ≠ α • conjNegConj g` for every `α : ℂ`. -/
theorem exists_entire_finiteOrder_mul_conjNegConj_eq_not_phaseEquiv :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      TauCeti.IsFiniteOrder f ∧ TauCeti.IsFiniteOrder g ∧
      (∀ z : ℂ, f z * conjNegConj f z = g z * conjNegConj g z) ∧
      ∀ α : ℂ, f ≠ α • g ∧ f ≠ α • conjNegConj g := by
  set f : ℂ → ℂ := fun z ↦ (z - 1) * (z - 2); set g : ℂ → ℂ := fun z ↦ (-z - 1) * (z - 2)
  have hid : TauCeti.IsFiniteOrder (fun z : ℂ ↦ z) := by
    simpa only [Polynomial.eval_X] using Polynomial.X.isFiniteOrder_eval
  have hf_fo : TauCeti.IsFiniteOrder f :=
    (hid.add (TauCeti.isFiniteOrder_const (-1))).mul (hid.add (TauCeti.isFiniteOrder_const (-2)))
  have hg_fo : TauCeti.IsFiniteOrder g := by
    rw [show g = fun z ↦ ((-1 : ℂ) * z + (-1)) * (z + (-2)) by ext z; ring]
    exact (hid.comp_mul_add (-1) (-1)).mul (hid.add (TauCeti.isFiniteOrder_const (-2)))
  refine ⟨f, g, by fun_prop, by fun_prop, hf_fo, hg_fo, fun z ↦ ?_, fun α ↦ ⟨?_, ?_⟩⟩
  · simp only [f, g, conjNegConj_apply, map_mul, map_sub, map_neg, map_one, map_ofNat,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  · intro h; have hval := congrFun h (-1 : ℂ)
    simp only [f, g, Pi.smul_apply, smul_eq_mul] at hval; norm_num at hval
  · intro h; have hval := congrFun h (-2 : ℂ)
    simp only [f, g, conjNegConj_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_neg,
      map_one, map_ofNat] at hval; norm_num at hval

/-- **Sharpness of derivative measurements (real-axis formulation).**
The quadratic polynomials `f(z) = (z - i)(z - 2i)` and `g(z) = (z + i)(z - 2i)` are entire of
finite growth order and satisfy `f * conjConj f = g * conjConj g` and `‖f x‖ = ‖g x‖` for all
`x : ℝ`, yet `f ≠ α • g` and `f ≠ α • conjConj g` for every `α : ℂ`. -/
theorem exists_entire_finiteOrder_mul_conjConj_eq_not_phaseEquiv :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      TauCeti.IsFiniteOrder f ∧ TauCeti.IsFiniteOrder g ∧
      (∀ z : ℂ, f z * conjConj f z = g z * conjConj g z) ∧ (∀ x : ℝ, ‖f x‖ = ‖g x‖) ∧
      ∀ α : ℂ, f ≠ α • g ∧ f ≠ α • conjConj g := by
  set f : ℂ → ℂ := fun z ↦ (z - Complex.I) * (z - 2 * Complex.I)
  set g : ℂ → ℂ := fun z ↦ (z + Complex.I) * (z - 2 * Complex.I)
  have hid : TauCeti.IsFiniteOrder (fun z : ℂ ↦ z) := by
    simpa only [Polynomial.eval_X] using Polynomial.X.isFiniteOrder_eval
  have hf_fo : TauCeti.IsFiniteOrder f :=
    (hid.add (TauCeti.isFiniteOrder_const (-Complex.I))).mul
      (hid.add (TauCeti.isFiniteOrder_const (-(2 * Complex.I))))
  have hg_fo : TauCeti.IsFiniteOrder g :=
    (hid.add (TauCeti.isFiniteOrder_const Complex.I)).mul
      (hid.add (TauCeti.isFiniteOrder_const (-(2 * Complex.I))))
  have hquad (z : ℂ) : f z * conjConj f z = g z * conjConj g z := by
    simp only [f, g, conjConj_apply, map_mul, map_sub, map_add, map_ofNat, conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  refine ⟨f, g, by fun_prop, by fun_prop, hf_fo, hg_fo, hquad, fun x ↦ ?_, fun α ↦ ⟨?_, ?_⟩⟩
  · have hx := hquad x; rw [mul_conjConj_ofReal, mul_conjConj_ofReal] at hx
    nlinarith [norm_nonneg (f (x : ℂ)), norm_nonneg (g (x : ℂ)), Complex.ofReal_inj.mp hx]
  · intro h; have hval := congrFun h (-Complex.I)
    simp only [f, g, Pi.smul_apply, smul_eq_mul, neg_add_cancel, zero_mul, mul_zero] at hval
    have h6 : (-Complex.I - Complex.I) * (-Complex.I - 2 * Complex.I) = -6 := by
      linear_combination 6 * Complex.I_sq
    rw [h6] at hval; norm_num at hval
  · intro h; have hval := congrFun h (-2 * Complex.I)
    have hrhs : conjConj g (-2 * Complex.I) = 0 := by simp [g, map_ofNat]
    dsimp only [Pi.smul_apply, smul_eq_mul] at hval; rw [hrhs, mul_zero] at hval
    have h12 : f (-2 * Complex.I) = -12 := by dsimp [f]; linear_combination 12 * Complex.I_sq
    rw [h12] at hval; norm_num at hval

end Complex
