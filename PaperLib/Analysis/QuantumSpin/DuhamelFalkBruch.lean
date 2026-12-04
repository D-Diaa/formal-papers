/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Duhamel Inner Product, Peierls–Bogolubov, and Falk–Bruch Inequalities

This file develops finite-dimensional quantum statistical mechanics around the Gibbs state,
the Bogoliubov–Duhamel inner product, Peierls–Bogolubov perturbation bounds, symmetrized trace
inequalities, and the Falk–Bruch inequality.

For a Hermitian Hamiltonian $H \in M_m(\mathbb{C})$ on a finite Hilbert space, the Gibbs
partition function is $Z(H) = \mathrm{Tr}(e^{-H})$ and the Gibbs expectation is
$\omega_H(A) = Z(H)^{-1} \mathrm{Tr}(e^{-H} A)$. The Bogoliubov–Duhamel inner product is
$$
\langle A, B \rangle_H = \frac{1}{Z(H)} \int_0^1 \mathrm{Tr}\!\left(e^{-(1-s)H} A^\dagger
  e^{-sH} B\right) ds.
$$
Its real part is bounded above by the symmetrized expectation
$\frac{1}{2}\omega_H(A^\dagger A + A A^\dagger)$ via convexity of the Duhamel integrand, which
together with Cauchy–Schwarz yields Bogoliubov's inequality. Differentiating $\mathrm{Tr}(e^{A+tB})$
via the Banach-algebra Duhamel formula gives convexity of $t \mapsto \log \mathrm{Tr}(e^{A+tB})$
and the Peierls–Bogolubov Lipschitz bound
$|\log \mathrm{Tr}(e^{A+B}) - \log \mathrm{Tr}(e^A)| \le \|B\|$. Finally, spectralizing $H$ and
applying Jensen's inequality to the concave function
$\Phi(s) = \sqrt{s}/\tanh(1/\sqrt{s})$ ($s > 0$) yields the Falk–Bruch inequality and its
linearized form.

## Main declarations

* `QuantumSpin.gibbsPartition`, `QuantumSpin.gibbsPartition_pos`: Gibbs partition function and
  its positivity for nonempty Hermitian systems.
* `QuantumSpin.gibbsExpectation`, `QuantumSpin.gibbsExpectation_one`,
  `QuantumSpin.gibbsExpectation_conjTranspose_mul_self_nonneg`: normalized Gibbs state and
  positivity on $A^\dagger A$.
* `QuantumSpin.duhamelInner`, `QuantumSpin.duhamelInner_conj_symm`,
  `QuantumSpin.duhamelInner_self_nonneg`, `QuantumSpin.norm_duhamelInner_sq_le`:
  Bogoliubov–Duhamel inner product, conjugate symmetry, nonnegativity, and Cauchy–Schwarz.
* `QuantumSpin.duhamelInner_comm_left`, `QuantumSpin.duhamelInner_comm_eq_gibbs`,
  `QuantumSpin.gibbsExpectation_doubleComm_nonneg`, `QuantumSpin.convexOn_duhamelIntegrand`,
  `QuantumSpin.duhamelInner_self_le_symm_expectation`, `QuantumSpin.bogolubov_inequality`:
  commutator identities, integrand convexity, symmetrized bound, and Bogoliubov's inequality.
* `QuantumSpin.hasDerivAt_trace_exp_add_smul`, `QuantumSpin.hasDerivAt_trace_exp_add_smul_mul`,
  `QuantumSpin.convexOn_log_trace_exp_add`, `QuantumSpin.abs_log_trace_exp_add_sub_le`,
  `QuantumSpin.trace_exp_add_le_two_mul_of_commute`: trace exponential derivatives, log-trace
  convexity, Peierls–Bogolubov perturbation bound, and $\mathbb{Z}_2$-symmetric trace bounds.
* `QuantumSpin.falkBruchPhi`, `QuantumSpin.sqrt_le_falkBruchPhi`,
  `QuantumSpin.falkBruchPhi_le_sqrt_add`, `QuantumSpin.strictMonoOn_falkBruchPhi`,
  `QuantumSpin.concaveOn_falkBruchPhi`, `QuantumSpin.falkBruch_inequality`,
  `QuantumSpin.falkBruch_linear_inequality`: the Falk–Bruch function, its monotonicity and
  concavity, and the Falk–Bruch inequalities.

## References

* H. Falk, L. W. Bruch, *Inequality for the Bogoliubov–Duhamel Inner Product*, J. Math. Phys. 10
  (1969), 829–830.
* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed.,
  Springer (1997), Section 6.2.
-/

@[expose] public section

namespace QuantumSpin

open Complex Matrix MeasureTheory NormedSpace
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator Nat

noncomputable section

section BasicHelpers
private def traceCLM (m : Type*) [Fintype m] : Matrix m m ℂ →L[ℝ] ℂ where
  toFun M := M.trace
  map_add' := Matrix.trace_add
  map_smul' r A := by simp [Matrix.trace_smul]
  cont := by simp only [Matrix.trace, Matrix.diag_apply]; fun_prop

@[simp]
private lemma traceCLM_apply {m : Type*} [Fintype m] (M : Matrix m m ℂ) :
    traceCLM m M = M.trace := rfl
private lemma isHermitian_smul_real {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : (r • H).IsHermitian := by
  ext i j; simp [star_mul, hH.apply i j, mul_comm]
private lemma isHermitian_trace_ofReal {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : (M.trace.re : ℂ) = M.trace := by
  refine Complex.ext rfl (Complex.conj_eq_iff_im.mp <| ?_).symm
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun N : Matrix m m ℂ ↦ N i i) hM.eq
private lemma trace_conjTranspose_mul_self_re_nonneg {m : Type*} [Fintype m]
    (X : Matrix m m ℂ) : 0 ≤ (Xᴴ * X).trace.re := by
  classical
  rw [show (Xᴴ * X).trace = ((∑ i, ∑ j, Complex.normSq (X j i) : ℝ) : ℂ) by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← starRingEnd_apply]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, Complex.mul_conj], Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
private lemma trace_mul_four_cycle {m : Type*} [Fintype m] (A B C D : Matrix m m ℂ) :
    (A * B * C * D).trace = (D * A * B * C).trace := by
  rw [Matrix.trace_mul_comm]; simp_rw [mul_assoc]
private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun r : ℝ ↦ r) 1 x := hasDerivAt_id x
private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) x :=
  (hasDerivAt_id' x).const_sub 1
private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private lemma hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hx : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hx
private lemma exp_neg_smul_eq_sq {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (NormedSpace.exp (-((r / 2) • H)))ᴴ = NormedSpace.exp (-((r / 2) • H)) ∧
      NormedSpace.exp (-(r • H)) =
        NormedSpace.exp (-((r / 2) • H)) * NormedSpace.exp (-((r / 2) • H)) :=
  ⟨(isHermitian_smul_real hH (r / 2)).neg.exp.eq, by
    rw [show -(r • H) = -((r / 2) • H) + -((r / 2) • H) by rw [← neg_add, ← add_smul, add_halves],
      Matrix.exp_add_of_commute _ _ (Commute.refl _)]⟩
private lemma duhamelIntegrand_re_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) (s : ℝ) :
    0 ≤ (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * A).trace.re := by
  obtain ⟨hQ₁, hexp₁⟩ := exp_neg_smul_eq_sq hH (1 - s)
  obtain ⟨hQ₂, hexp₂⟩ := exp_neg_smul_eq_sq hH s
  set Q₁ := NormedSpace.exp (-(((1 - s) / 2) • H)); set Q₂ := NormedSpace.exp (-((s / 2) • H))
  rw [show (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * A).trace =
      ((Q₂ * A * Q₁)ᴴ * (Q₂ * A * Q₁)).trace by
    rw [hexp₁, hexp₂, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ₁, hQ₂]
    dsimp only [Q₁, Q₂]
    rw [show NormedSpace.exp (-(((1 - s) / 2) • H)) * NormedSpace.exp (-(((1 - s) / 2) • H)) *
        Aᴴ * (NormedSpace.exp (-((s / 2) • H)) * NormedSpace.exp (-((s / 2) • H))) * A =
      NormedSpace.exp (-(((1 - s) / 2) • H)) * (NormedSpace.exp (-(((1 - s) / 2) • H)) *
        (Aᴴ * NormedSpace.exp (-((s / 2) • H))) * (NormedSpace.exp (-((s / 2) • H)) * A)) by
      simp_rw [mul_assoc], Matrix.trace_mul_comm]; simp_rw [mul_assoc]]
  exact trace_conjTranspose_mul_self_re_nonneg _
private lemma commute_exp_smul_self {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (r : ℝ) : Commute (NormedSpace.exp (r • H)) H := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  exact Commute.exp_left ((Commute.refl H).smul_left r)
private lemma trace_exp_one_sub_smul_mul_exp_smul {m : Type*} [Fintype m] [DecidableEq m]
    (X B : Matrix m m ℂ) (s : ℝ) :
    (NormedSpace.exp ((1 - s) • X) * B * NormedSpace.exp (s • X)).trace =
      (NormedSpace.exp X * B).trace := by
  have hcomm : Commute (s • X) ((1 - s) • X) := ((Commute.refl X).smul_left s).smul_right (1 - s)
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
    add_sub_cancel, one_smul]

end BasicHelpers

/-! ### Gibbs State and Bogoliubov–Duhamel Inner Product -/

section GibbsAndDuhamel

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Gibbs partition function $Z(H) = \mathrm{Tr}(e^{-H})$ of a Hamiltonian $H$. -/
def gibbsPartition (H : Matrix m m ℂ) : ℝ := (NormedSpace.exp (-H)).trace.re

/-- Unfolding lemma for `gibbsPartition`. -/
theorem gibbsPartition_def (H : Matrix m m ℂ) :
    gibbsPartition H = (NormedSpace.exp (-H)).trace.re := rfl
private lemma gibbsPartition_nonneg {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    0 ≤ gibbsPartition H := by
  have hpos : (NormedSpace.exp (-H)).PosDef := hH.neg.posDef_exp
  rw [gibbsPartition_def, hpos.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using (hpos.eigenvalues_pos i).le

/-- For a nonempty system with Hermitian Hamiltonian $H$, the Gibbs partition function is strictly
positive. -/
theorem gibbsPartition_pos [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    0 < gibbsPartition H := by
  have hpos : (NormedSpace.exp (-H)).PosDef := hH.neg.posDef_exp
  rw [gibbsPartition_def, hpos.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_pos (fun i _ ↦ by simpa using hpos.eigenvalues_pos i) Finset.univ_nonempty

/-- The normalized Gibbs expectation $\omega_H(A) = Z(H)^{-1} \mathrm{Tr}(e^{-H} A)$. -/
def gibbsExpectation (H A : Matrix m m ℂ) : ℂ :=
  ((gibbsPartition H : ℂ)⁻¹) * (NormedSpace.exp (-H) * A).trace

/-- Unfolding lemma for `gibbsExpectation`. -/
theorem gibbsExpectation_def (H A : Matrix m m ℂ) :
    gibbsExpectation H A = ((gibbsPartition H : ℂ)⁻¹) * (NormedSpace.exp (-H) * A).trace := rfl

/-- The Gibbs expectation of the identity matrix is $1$. -/
theorem gibbsExpectation_one [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    gibbsExpectation H 1 = 1 := by
  rw [gibbsExpectation_def, mul_one, ← isHermitian_trace_ofReal hH.neg.exp, ← gibbsPartition_def]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (gibbsPartition_pos hH).ne')

/-- For Hermitian $H$, the Gibbs expectation of $A^\dagger A$ has nonnegative real part. -/
theorem gibbsExpectation_conjTranspose_mul_self_nonneg {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A : Matrix m m ℂ) : 0 ≤ (gibbsExpectation H (Aᴴ * A)).re := by
  obtain ⟨hQ, hexp⟩ := exp_neg_smul_eq_sq hH 1; rw [one_smul] at hexp
  set Q := NormedSpace.exp (-(((1 : ℝ) / 2) • H))
  rw [gibbsExpectation_def, show (NormedSpace.exp (-H) * (Aᴴ * A)).trace =
      ((A * Q)ᴴ * (A * Q)).trace by
    rw [hexp, Matrix.conjTranspose_mul, hQ,
      show Q * Q * (Aᴴ * A) = Q * ((Q * Aᴴ) * A) by simp_rw [mul_assoc],
      Matrix.trace_mul_comm]; simp_rw [mul_assoc], ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.2 (gibbsPartition_nonneg hH))
    (trace_conjTranspose_mul_self_re_nonneg _)

/-- The Bogoliubov–Duhamel inner product
$\langle A, B \rangle_H = Z(H)^{-1} \int_0^1 \mathrm{Tr}(e^{-(1-s)H} A^\dagger e^{-sH} B)\,ds$. -/
def duhamelInner (H A B : Matrix m m ℂ) : ℂ := ((gibbsPartition H : ℂ)⁻¹) * ∫ s in (0 : ℝ)..1,
  (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace

/-- Unfolding lemma for `duhamelInner`. -/
theorem duhamelInner_def (H A B : Matrix m m ℂ) : duhamelInner H A B = ((gibbsPartition H : ℂ)⁻¹) *
    ∫ s in (0 : ℝ)..1,
      (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace := rfl
private lemma intervalIntegrable_duhamel (H A B : Matrix m m ℂ) : IntervalIntegrable (fun s : ℝ ↦
    (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace) volume 0 1 := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  exact Continuous.intervalIntegrable (by fun_prop) 0 1
private lemma trace_duhamel_conj {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A B : Matrix m m ℂ) (s : ℝ) :
    star (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace =
      (NormedSpace.exp (-((1 - s) • H)) * Bᴴ * NormedSpace.exp (-(s • H)) * A).trace := by
  set E₁ := NormedSpace.exp (-((1 - s) • H)); set E₂ := NormedSpace.exp (-(s • H))
  have h1 : E₁ᴴ = E₁ := by
    rw [← Matrix.exp_conjTranspose, (isHermitian_smul_real hH (1 - s)).neg.eq]
  have h2 : E₂ᴴ = E₂ := by rw [← Matrix.exp_conjTranspose, (isHermitian_smul_real hH s).neg.eq]
  rw [← Matrix.trace_conjTranspose, show (E₁ * Aᴴ * E₂ * B)ᴴ = Bᴴ * E₂ * A * E₁ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      h1, h2, Matrix.conjTranspose_conjTranspose]; simp_rw [mul_assoc]]
  exact trace_mul_four_cycle Bᴴ E₂ A E₁

/-- Conjugate symmetry of the Bogoliubov–Duhamel inner product:
$\overline{\langle A, B \rangle_H} = \langle B, A \rangle_H$. -/
theorem duhamelInner_conj_symm {H : Matrix m m ℂ} (hH : H.IsHermitian) (A B : Matrix m m ℂ) :
    star (duhamelInner H A B) = duhamelInner H B A := by
  have hconj : (∫ s in (0 : ℝ)..1,
      star (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace) =
      star (∫ s in (0 : ℝ)..1,
        (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace) :=
    (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm
      (intervalIntegrable_duhamel H A B)
  have hint : (∫ s in (0 : ℝ)..1,
      star (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B).trace) =
      ∫ s in (0 : ℝ)..1,
        (NormedSpace.exp (-((1 - s) • H)) * Bᴴ * NormedSpace.exp (-(s • H)) * A).trace :=
    intervalIntegral.integral_congr fun s _ ↦ trace_duhamel_conj hH A B s
  rw [duhamelInner_def, duhamelInner_def, star_mul, mul_comm, ← hconj, hint,
    ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

/-- Additivity of `duhamelInner` in its second matrix argument. -/
theorem duhamelInner_add_right (H A B C : Matrix m m ℂ) :
    duhamelInner H A (B + C) = duhamelInner H A B + duhamelInner H A C := by
  simp only [duhamelInner_def, mul_add, Matrix.trace_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_duhamel H A B)
    (intervalIntegrable_duhamel H A C), mul_add]

/-- Additivity of `duhamelInner` in its first matrix argument. -/
theorem duhamelInner_add_left (H A B C : Matrix m m ℂ) :
    duhamelInner H (A + B) C = duhamelInner H A C + duhamelInner H B C := by
  simp only [duhamelInner_def, Matrix.conjTranspose_add, mul_add, add_mul, Matrix.trace_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_duhamel H A C)
    (intervalIntegrable_duhamel H B C), mul_add]

/-- Complex linearity of `duhamelInner` in its second matrix argument. -/
theorem duhamelInner_smul_right (H A B : Matrix m m ℂ) (c : ℂ) :
    duhamelInner H A (c • B) = c * duhamelInner H A B := by
  simp only [duhamelInner_def, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- Complex conjugate-linearity of `duhamelInner` in its first matrix argument. -/
theorem duhamelInner_smul_left (H A B : Matrix m m ℂ) (c : ℂ) :
    duhamelInner H (c • A) B = star c * duhamelInner H A B := by
  simp only [duhamelInner_def, Matrix.conjTranspose_smul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- Zero in the first matrix argument of `duhamelInner`. -/
@[simp] theorem duhamelInner_zero_left (H B : Matrix m m ℂ) : duhamelInner H 0 B = 0 := by
  simpa using duhamelInner_smul_left H 0 B 0

/-- Zero in the second matrix argument of `duhamelInner`. -/
@[simp] theorem duhamelInner_zero_right (H A : Matrix m m ℂ) : duhamelInner H A 0 = 0 := by
  simpa using duhamelInner_smul_right H A 0 0

/-- Subtraction in the first matrix argument of `duhamelInner`. -/
theorem duhamelInner_sub_left (H A B C : Matrix m m ℂ) :
    duhamelInner H (A - B) C = duhamelInner H A C - duhamelInner H B C := by
  rw [sub_eq_add_neg, duhamelInner_add_left, ← neg_one_smul ℂ B, duhamelInner_smul_left]
  simp [sub_eq_add_neg]

/-- Subtraction in the second matrix argument of `duhamelInner`. -/
theorem duhamelInner_sub_right (H A B C : Matrix m m ℂ) :
    duhamelInner H A (B - C) = duhamelInner H A B - duhamelInner H A C := by
  rw [sub_eq_add_neg, duhamelInner_add_right, ← neg_one_smul ℂ C, duhamelInner_smul_right]
  simp [sub_eq_add_neg]

/-- For Hermitian $H$, $\langle A, A \rangle_H$ has zero imaginary part. -/
theorem duhamelInner_self_im_zero {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    (duhamelInner H A A).im = 0 := Complex.conj_eq_iff_im.mp (duhamelInner_conj_symm hH A A)

/-- For Hermitian $H$, $\langle A, A \rangle_H$ has nonnegative real part. -/
theorem duhamelInner_self_nonneg {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    0 ≤ (duhamelInner H A A).re := by
  rw [duhamelInner_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_duhamel H A A)
  simp only [Complex.reCLM_apply] at hre; rw [← hre]
  exact mul_nonneg (inv_nonneg.2 (gibbsPartition_nonneg hH))
    (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ duhamelIntegrand_re_nonneg hH A s)

/-- Cauchy–Schwarz inequality for the Bogoliubov–Duhamel inner product:
$|\langle A, B \rangle_H|^2 \le \langle A, A \rangle_H \langle B, B \rangle_H$. -/
theorem norm_duhamelInner_sq_le {H : Matrix m m ℂ} (hH : H.IsHermitian) (A B : Matrix m m ℂ) :
    ‖duhamelInner H A B‖ ^ 2 ≤ (duhamelInner H A A).re * (duhamelInner H B B).re := by
  set a := (duhamelInner H A A).re; set b := (duhamelInner H B B).re; set z := duhamelInner H A B
  have ha_eq : duhamelInner H A A = (a : ℂ) := Complex.ext rfl (duhamelInner_self_im_zero hH A)
  have hb_eq : duhamelInner H B B = (b : ℂ) := Complex.ext rfl (duhamelInner_self_im_zero hH B)
  have hquad : ∀ c : ℂ, 0 ≤ a - 2 * (c * z).re + ‖c‖ ^ 2 * b := fun c ↦ by
    have h0 := duhamelInner_self_nonneg hH (A - c • B)
    have hexp : duhamelInner H (A - c • B) (A - c • B) = duhamelInner H A A -
        c * duhamelInner H A B - star c * duhamelInner H B A +
        star c * c * duhamelInner H B B := by
      rw [duhamelInner_sub_left, duhamelInner_sub_right, duhamelInner_sub_right,
        duhamelInner_smul_right, duhamelInner_smul_left, duhamelInner_smul_left,
        duhamelInner_smul_right]; ring
    rw [hexp, ha_eq, hb_eq, ← duhamelInner_conj_symm hH A B] at h0
    rw [show star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]] at h0
    have hconj : (star c * star z).re = (c * z).re := by
      rw [← star_mul, Complex.star_def, Complex.conj_re, mul_comm]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
    linarith
  have hreal : ∀ t : ℝ, 0 ≤ a - 2 * t * ‖z‖ ^ 2 + t ^ 2 * (b * ‖z‖ ^ 2) := fun t ↦ by
    have h := hquad ((t : ℂ) * star z); rw [show ((t : ℂ) * star z * z).re = t * ‖z‖ ^ 2 by
        rw [mul_assoc, mul_comm (star z) z, Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re],
      show ‖(t : ℂ) * star z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs]] at h
    linarith
  rcases eq_or_lt_of_le (duhamelInner_self_nonneg hH B) with hb0 | hbpos
  · have hb_zero : b = 0 := hb0.symm; rw [hb_zero, mul_zero]
    rcases le_or_gt (‖z‖ ^ 2) 0 with hz0 | hzpos
    · exact hz0
    · have ht := hreal ((a + 1) / (2 * ‖z‖ ^ 2))
      rw [hb_zero, zero_mul, mul_zero, add_zero] at ht; have hzne : ‖z‖ ≠ 0 := sq_pos_iff.mp hzpos
      have hmul : 2 * ((a + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = a + 1 := by field_simp
      linarith
  · have ht := hreal (1 / b); have hne : b ≠ 0 := hbpos.ne'
    rw [show 2 * (1 / b) * ‖z‖ ^ 2 = 2 * (‖z‖ ^ 2 / b) by ring,
      show (1 / b) ^ 2 * (b * ‖z‖ ^ 2) = ‖z‖ ^ 2 / b by field_simp] at ht
    exact (div_le_iff₀ hbpos).mp (by linarith)

end GibbsAndDuhamel

/-! ### Duhamel Commutator Identities and Bogoliubov's Inequality -/

section CommutatorAndBogolubov

variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma trace_duhamel_comm_integrand (H X Y : Matrix m m ℂ) (s : ℝ) :
    (NormedSpace.exp (-((1 - s) • H)) * (H * X - X * H) * NormedSpace.exp (-(s • H)) * Y).trace =
      (NormedSpace.exp (-((1 - s) • H)) * X *
        NormedSpace.exp (-(s • H)) * (Y * H - H * Y)).trace := by
  have hc1 : NormedSpace.exp (-((1 - s) • H)) * H = H * NormedSpace.exp (-((1 - s) • H)) := by
    rw [← neg_smul]; exact (commute_exp_smul_self H (-(1 - s))).eq
  have hc2 : NormedSpace.exp (-(s • H)) * H = H * NormedSpace.exp (-(s • H)) := by
    rw [← neg_smul]; exact (commute_exp_smul_self H (-s)).eq
  set E₁ := NormedSpace.exp (-((1 - s) • H)); set E₂ := NormedSpace.exp (-(s • H))
  have h1 : (E₁ * H * X * E₂ * Y).trace = (E₁ * X * E₂ * Y * H).trace := by
    rw [show E₁ * H * X * E₂ * Y = H * (E₁ * X * E₂ * Y) by rw [hc1]; noncomm_ring,
      Matrix.trace_mul_comm]
  have h2 : (E₁ * X * H * E₂ * Y).trace = (E₁ * X * E₂ * H * Y).trace := by
    rw [show E₁ * X * H * E₂ * Y = E₁ * X * (H * E₂) * Y by noncomm_ring, ← hc2]
    simp_rw [mul_assoc]
  rw [show E₁ * (H * X - X * H) * E₂ * Y = E₁ * H * X * E₂ * Y - E₁ * X * H * E₂ * Y by
      noncomm_ring,
    show E₁ * X * E₂ * (Y * H - H * Y) = E₁ * X * E₂ * Y * H - E₁ * X * E₂ * H * Y by
      noncomm_ring, Matrix.trace_sub, Matrix.trace_sub, h1, h2]

/-- Antisymmetry / integration-by-parts transfer of the commutator $[H, \cdot]$ across the
Bogoliubov–Duhamel inner product: $\langle [A, H], B \rangle_H = \langle A, [B, H] \rangle_H$. -/
theorem duhamelInner_comm_left {H : Matrix m m ℂ} (hH : H.IsHermitian) (A B : Matrix m m ℂ) :
    duhamelInner H (A * H - H * A) B = duhamelInner H A (B * H - H * B) := by
  simp only [duhamelInner_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq]
  exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ trace_duhamel_comm_integrand H Aᴴ B s)
private lemma hasDerivAt_duhamelMatrix (H X Y : Matrix m m ℂ) (s : ℝ) : HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp (-((1 - r) • H)) * X * NormedSpace.exp (-(r • H)) * Y)
      (NormedSpace.exp (-((1 - s) • H)) * (H * X - X * H) *
        NormedSpace.exp (-(s • H)) * Y) s := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-((1 - r) • H)))
      (NormedSpace.exp (-((1 - s) • H)) * H) s := by
    have hneg : HasDerivAt (fun r : ℝ ↦ -(1 - r)) 1 s := by
      convert (hasDerivAt_one_sub s).neg using 1; norm_num
    have hcomp := (hasDerivAt_exp_smul_const H (-(1 - s))).scomp s hneg
    have hfn : (fun r : ℝ ↦ NormedSpace.exp ((-(1 - r)) • H)) =
        fun r : ℝ ↦ NormedSpace.exp (-((1 - r) • H)) := by funext r; rw [neg_smul]
    have hd : (1 : ℝ) • (NormedSpace.exp (-(1 - s) • H) * H) =
        NormedSpace.exp (-((1 - s) • H)) * H := by rw [one_smul, neg_smul]
    rwa [Function.comp_def, hfn, hd] at hcomp
  have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-(r • H)))
      ((-H) * NormedSpace.exp (-(s • H))) s := by
    have h := hasDerivAt_exp_smul_const' (-H) s
    have hfn : (fun r : ℝ ↦ NormedSpace.exp (r • (-H))) =
        fun r : ℝ ↦ NormedSpace.exp (-(r • H)) := by funext r; rw [smul_neg, ← neg_smul]
    have hd : (-H) * NormedSpace.exp (s • (-H)) = (-H) * NormedSpace.exp (-(s • H)) := by
      rw [smul_neg, ← neg_smul]
    rwa [hfn, hd] at h
  exact (((h1.mul_const X).mul h2).mul_const Y).congr_deriv (by noncomm_ring)

/-- Fundamental commutator identity relating the Bogoliubov–Duhamel inner product and the Gibbs
state: $\langle A, B H - H B \rangle_H = \omega_H(B A^\dagger - A^\dagger B)$. -/
theorem duhamelInner_comm_eq_gibbs {H : Matrix m m ℂ} (_hH : H.IsHermitian) (A B : Matrix m m ℂ) :
    duhamelInner H A (B * H - H * B) = gibbsExpectation H (B * Aᴴ - Aᴴ * B) := by
  rw [duhamelInner_def, gibbsExpectation_def]; congr 1
  let F : ℝ → Matrix m m ℂ :=
    fun s ↦ NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * B
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ (F r).trace)
      (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * (B * H - H * B)).trace
      s := fun s _ ↦
    ((traceCLM m).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_duhamelMatrix H Aᴴ B s)).congr_deriv
      (trace_duhamel_comm_integrand H Aᴴ B s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_duhamel H A (B * H - H * B))]
  simp only [F, sub_self, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, sub_zero, one_smul,
    mul_one]
  rw [show (Aᴴ * NormedSpace.exp (-H) * B).trace = (NormedSpace.exp (-H) * (B * Aᴴ)).trace by
    rw [show Aᴴ * NormedSpace.exp (-H) * B = Aᴴ * (NormedSpace.exp (-H) * B) by rw [mul_assoc],
      Matrix.trace_mul_comm]; simp_rw [mul_assoc], mul_sub, Matrix.trace_sub, mul_assoc]

/-- Nonnegativity and reality of the double commutator Gibbs expectation
$\omega_H(A^\dagger [H, A] - [H, A] A^\dagger)$. -/
theorem gibbsExpectation_doubleComm_nonneg {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A : Matrix m m ℂ) :
    0 ≤ (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re ∧
      (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).im = 0 := by
  set C := A * H - H * A
  rw [show Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ = C * Aᴴ - Aᴴ * C by
      simp only [C]; noncomm_ring,
    show gibbsExpectation H (C * Aᴴ - Aᴴ * C) = duhamelInner H C C by
      rw [← duhamelInner_comm_eq_gibbs hH A C, ← duhamelInner_comm_left hH A C]]
  exact ⟨duhamelInner_self_nonneg hH C, duhamelInner_self_im_zero hH C⟩

/-- Convexity of the real Bogoliubov–Duhamel integrand
$s \mapsto \mathrm{Re}\,\mathrm{Tr}(e^{-(1-s)H} A^\dagger e^{-sH} A)$ on $\mathbb{R}$. -/
theorem convexOn_duhamelIntegrand {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦
      (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * A).trace.re) := by
  let ψ : Matrix m m ℂ → Matrix m m ℂ → ℝ → Matrix m m ℂ :=
    fun X Y s ↦ NormedSpace.exp (-((1 - s) • H)) * X * NormedSpace.exp (-(s • H)) * Y
  let f : ℝ → ℝ := fun s ↦ (ψ Aᴴ A s).trace.re
  let f' : ℝ → ℝ := fun s ↦ (ψ (H * Aᴴ - Aᴴ * H) A s).trace.re
  have hf : ContinuousOn f Set.univ := by
    let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
    exact (by fun_prop : Continuous f).continuousOn
  have hf1 : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦
    (Complex.reCLM.comp (traceCLM m)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_duhamelMatrix H Aᴴ A s)
  have hf2 : ∀ s : ℝ,
      HasDerivAt f' (ψ (A * H - H * A)ᴴ (A * H - H * A) s).trace.re s := fun s ↦ by
    have hd := (Complex.reCLM.comp (traceCLM m)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_duhamelMatrix H (H * Aᴴ - Aᴴ * H) A s)
    have hconj : (A * H - H * A)ᴴ = H * Aᴴ - Aᴴ * H := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq]
    exact hd.congr_deriv (congrArg Complex.re <| by
      rw [hconj]; exact trace_duhamel_comm_integrand H (H * Aᴴ - Aᴴ * H) A s)
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ hf
    (fun s _ ↦ (hf1 s).hasDerivWithinAt) (fun s _ ↦ (hf2 s).hasDerivWithinAt)
    (fun s _ ↦ duhamelIntegrand_re_nonneg hH (A * H - H * A) s)

/-- Upper bound on the Bogoliubov–Duhamel inner product by the symmetrized Gibbs expectation:
$\langle A, A \rangle_H \le \frac{1}{2} \omega_H(A^\dagger A + A A^\dagger)$. -/
theorem duhamelInner_self_le_symm_expectation {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A : Matrix m m ℂ) :
    (duhamelInner H A A).re ≤ (1 / 2 : ℝ) * (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re := by
  let g : ℝ → ℝ :=
    fun s ↦ (NormedSpace.exp (-((1 - s) • H)) * Aᴴ * NormedSpace.exp (-(s • H)) * A).trace.re
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≤ (1 - s) * g 0 + s * g 1 := fun s hs ↦ by
    simpa [g, smul_eq_mul] using
      (convexOn_duhamelIntegrand hH A).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hint_g : IntervalIntegrable g volume 0 1 := by
    let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_lin : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * g 0 + s * g 1) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_g hint_lin hpt
  have hint_eval : (∫ s in (0 : ℝ)..1, ((1 - s) * g 0 + s * g 1)) = (1 / 2 : ℝ) * (g 0 + g 1) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -((1 - r) * (1 - r) / 2) * g 0 + (r * r / 2) * g 1)
          ((1 - s) * g 0 + s * g 1) s := fun s _ ↦ by
      have hp1 := (hasDerivAt_fun_mul (hasDerivAt_one_sub s)
        (hasDerivAt_one_sub s)).congr_deriv (by ring : (-1) * (1 - s) + (1 - s) * (-1) = -2 * (1 -
          s))
      have hp2 := (hasDerivAt_fun_mul (hasDerivAt_id' s) (hasDerivAt_id' s)).congr_deriv
        (by ring : 1 * s + s * 1 = 2 * s)
      exact ((hp1.div_const 2).neg.mul_const (g 0)).congr_deriv (by ring) |>.add
        (((hp2.div_const 2).mul_const (g 1)).congr_deriv (by ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lin]; ring
  have hg01 : g 0 + g 1 = (NormedSpace.exp (-H) * (Aᴴ * A + A * Aᴴ)).trace.re := by
    have hg0 : g 0 = (NormedSpace.exp (-H) * (Aᴴ * A)).trace.re := by simp [g, mul_assoc]
    have hg1 : g 1 = (NormedSpace.exp (-H) * (A * Aᴴ)).trace.re := congrArg Complex.re <| by
      rw [show NormedSpace.exp (-((1 - 1 : ℝ) • H)) * Aᴴ * NormedSpace.exp (-((1 : ℝ) • H)) * A =
        Aᴴ * (NormedSpace.exp (-H) * A) by simp [mul_assoc], Matrix.trace_mul_comm]
      simp_rw [mul_assoc]
    rw [hg0, hg1, mul_add, Matrix.trace_add, Complex.add_re]
  rw [duhamelInner_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_duhamel H A A)
  simp only [Complex.reCLM_apply] at hre; rw [← hre]
  calc (gibbsPartition H)⁻¹ * ∫ s in (0 : ℝ)..1, g s
      ≤ (gibbsPartition H)⁻¹ * ((1 / 2 : ℝ) * (g 0 + g 1)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (inv_nonneg.2
          (gibbsPartition_nonneg hH))
    _ = (1 / 2 : ℝ) * (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re := by
        rw [hg01, gibbsExpectation_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; ring

/-- **Bogoliubov's inequality**:
$|\omega_H([B, A^\dagger])|^2 \le \frac{1}{2} \omega_H(A^\dagger A + A A^\dagger)
\omega_H([B, H] B^\dagger - B^\dagger [B, H])$. -/
theorem bogolubov_inequality {H : Matrix m m ℂ} (hH : H.IsHermitian) (A B : Matrix m m ℂ) :
    ‖gibbsExpectation H (B * Aᴴ - Aᴴ * B)‖ ^ 2 ≤
      (1 / 2 : ℝ) * (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re *
        (gibbsExpectation H ((B * H - H * B) * Bᴴ - Bᴴ * (B * H - H * B))).re := by
  rw [← duhamelInner_comm_eq_gibbs hH A B,
    show gibbsExpectation H ((B * H - H * B) * Bᴴ - Bᴴ * (B * H - H * B)) =
      duhamelInner H (B * H - H * B) (B * H - H * B) by
      rw [duhamelInner_comm_left hH B (B * H - H * B),
        duhamelInner_comm_eq_gibbs hH B (B * H - H * B)]]
  exact (norm_duhamelInner_sq_le hH A (B * H - H * B)).trans (mul_le_mul_of_nonneg_right
    (duhamelInner_self_le_symm_expectation hH A) (duhamelInner_self_nonneg hH (B * H - H * B)))

end CommutatorAndBogolubov

/-! ### Peierls–Bogolubov Perturbation, Log-Trace Convexity, and Commuting Trace Bounds -/

section PeierlsBogolubov

variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma hasDerivAt_exp_add_smul (A B : Matrix m m ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (A + r • B))
      (∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • (A + t • B)) * B * NormedSpace.exp (s • (A + t • B))) t := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (A + t • B)).comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const B).const_add A :
      HasDerivAt (fun r : ℝ ↦ A + r • B) B t)
  rwa [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ)] at hexp

/-- First derivative of the trace exponential along a linear perturbation:
$\frac{d}{dt} \mathrm{Tr}(e^{A + t B}) = \mathrm{Tr}(e^{A + t B} B)$. -/
theorem hasDerivAt_trace_exp_add_smul (A B : Matrix m m ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (A + r • B)).trace)
      (NormedSpace.exp (A + t • B) * B).trace t := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  have hd := (traceCLM m).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_add_smul A B t)
  have hic := (traceCLM m).intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop)
    0 1 : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • (A + t • B)) * B *
      NormedSpace.exp (s • (A + t • B))) volume 0 1)
  simp only [traceCLM_apply] at hic
  refine hd.congr_deriv ?_; dsimp only [Function.comp_def, traceCLM_apply]; rw [← hic]
  simp_rw [trace_exp_one_sub_smul_mul_exp_smul (A + t • B) B]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-- Second derivative formula for the trace exponential along a linear perturbation:
$\frac{d}{dt} \mathrm{Tr}(e^{A + t B} B) =
\int_0^1 \mathrm{Tr}(e^{(1-s)(A+tB)} B e^{s(A+tB)} B)\,ds$. -/
theorem hasDerivAt_trace_exp_add_smul_mul (A B : Matrix m m ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (A + r • B) * B).trace)
      (∫ s in (0 : ℝ)..1, (NormedSpace.exp ((1 - s) • (A + t • B)) * B *
        NormedSpace.exp (s • (A + t • B)) * B).trace) t := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
  have hd := (traceCLM m).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_add_smul A B t).mul_const B)
  have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • (A + t • B)) * B *
      NormedSpace.exp (s • (A + t • B))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hmul : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • (A + t • B)) * B *
        NormedSpace.exp (s • (A + t • B))) * B =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • (A + t • B)) * B *
        NormedSpace.exp (s • (A + t • B)) * B :=
    ((ContinuousLinearMap.mul ℝ (Matrix m m ℂ)).flip B).intervalIntegral_comp_comm hint |>.symm
  have hic := (traceCLM m).intervalIntegral_comp_comm (hint.mul_const B)
  simp only [traceCLM_apply] at hic; refine hd.congr_deriv ?_
  dsimp only [Function.comp_def, traceCLM_apply]; rw [hmul, ← hic]

/-- Convexity of $t \mapsto \log \mathrm{Tr}(e^{A + t B})$ for Hermitian $A$ and $B$. -/
theorem convexOn_log_trace_exp_add [Nonempty m] {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (NormedSpace.exp (A + t • B)).trace.re) := by
  let Z : ℝ → ℝ := fun t ↦ (NormedSpace.exp (A + t • B)).trace.re
  let Z₁ : ℝ → ℝ := fun t ↦ (NormedSpace.exp (A + t • B) * B).trace.re
  let Z₂ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1,
    (NormedSpace.exp ((1 - s) • (A + t • B)) * B * NormedSpace.exp (s • (A + t • B)) * B).trace.re
  have hZpos : ∀ t : ℝ, 0 < Z t := fun t ↦ by
    simpa [Z, gibbsPartition_def] using gibbsPartition_pos (hA.add (isHermitian_smul_real hB t)).neg
  have hZ : ∀ t : ℝ, HasDerivAt Z (Z₁ t) t := fun t ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trace_exp_add_smul A B t)
  have hZ1 : ∀ t : ℝ, HasDerivAt Z₁ (Z₂ t) t := fun t ↦ by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trace_exp_add_smul_mul A B t)
    let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix m m ℂ) := TauCeti.normedAlgebraRatOfReal
    have hic := Complex.reCLM.intervalIntegral_comp_comm
      (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun s : ℝ ↦ (NormedSpace.exp ((1 - s) • (A + t • B)) * B *
          NormedSpace.exp (s • (A + t • B)) * B).trace) volume 0 1)
    simp only [Complex.reCLM_apply] at hic; exact hd.congr_deriv hic.symm
  have hL1 : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Real.log (Z r)) (Z₁ t / Z t) t := fun t ↦
    ((Real.hasDerivAt_log (hZpos t).ne').comp t (hZ t)).congr_deriv (inv_mul_eq_div _ _)
  have hL2 : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Z₁ r / Z r)
      ((Z₂ t * Z t - Z₁ t * Z₁ t) / Z t ^ 2) t := fun t ↦ (hZ1 t).div (hZ t) (hZpos t).ne'
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (Z t)) Set.univ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hL1 t).continuousAt).continuousOn
  have hnonneg : ∀ t : ℝ, 0 ≤ (Z₂ t * Z t - Z₁ t * Z₁ t) / Z t ^ 2 := fun t ↦ by
    set H_t := -(A + t • B); have hHt : H_t.IsHermitian := (hA.add (isHermitian_smul_real hB t)).neg
    have hpart : gibbsPartition H_t = Z t := by simp [gibbsPartition_def, H_t, Z]
    have hdu1 : duhamelInner H_t B 1 = ((Z t)⁻¹ * Z₁ t : ℝ) := by
      rw [duhamelInner_def, hpart]
      have hconst : (fun s : ℝ ↦
          (NormedSpace.exp (-((1 - s) • H_t)) * Bᴴ * NormedSpace.exp (-(s • H_t)) * 1).trace) =
          fun _ : ℝ ↦ (NormedSpace.exp (A + t • B) * B).trace := funext fun s ↦ by
        simp only [H_t, smul_neg, neg_neg, hB.eq, mul_one]
        exact trace_exp_one_sub_smul_mul_exp_smul (A + t • B) B s
      rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
      have him : (NormedSpace.exp (A + t • B) * B).trace = (Z₁ t : ℂ) := by
        have hsym : (NormedSpace.exp (A + t • B) * B).trace =
            star (NormedSpace.exp (A + t • B) * B).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq,
            ← Matrix.exp_conjTranspose, (hA.add (isHermitian_smul_real hB t)).eq,
            Matrix.trace_mul_comm]
        exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hsym.symm)
      rw [him, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hduBB : (duhamelInner H_t B B).re = Z₂ t / Z t := by
      rw [duhamelInner_def, hpart, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have hre := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_duhamel H_t B B)
      simp only [Complex.reCLM_apply] at hre; rw [← hre, inv_mul_eq_div]
      exact congrArg (· / Z t) (intervalIntegral.integral_congr fun s _ ↦
        by simp [H_t, smul_neg, neg_neg, hB.eq])
    have hdu11 : (duhamelInner H_t 1 1).re = 1 := by
      have h1 : duhamelInner H_t 1 1 = 1 := by
        rw [duhamelInner_def, hpart]
        have hconst : (fun s : ℝ ↦ (NormedSpace.exp (-((1 - s) • H_t)) * (1 : Matrix m m ℂ)ᴴ *
            NormedSpace.exp (-(s • H_t)) * 1).trace) = fun _ : ℝ ↦ (Z t : ℂ) := funext fun s ↦ by
          simp only [H_t, smul_neg, neg_neg, Matrix.conjTranspose_one]
          rw [mul_one, trace_exp_one_sub_smul_mul_exp_smul (A + t • B) 1 s, mul_one]
          exact (isHermitian_trace_ofReal (hA.add (isHermitian_smul_real hB t)).exp).symm
        rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (hZpos t).ne', Complex.ofReal_one]
      rw [h1, Complex.one_re]
    have hcs := norm_duhamelInner_sq_le hHt B 1
    rw [hdu1, hduBB, hdu11, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hcs
    have hZne : Z t ≠ 0 := (hZpos t).ne'
    have hle : Z₁ t ^ 2 / Z t ^ 2 ≤ Z₂ t / Z t := by simpa [div_pow, inv_mul_eq_div] using hcs
    rwa [show (Z₂ t * Z t - Z₁ t * Z₁ t) / Z t ^ 2 = Z₂ t / Z t - Z₁ t ^ 2 / Z t ^ 2 by field_simp,
      sub_nonneg]
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ hcont
    (fun t _ ↦ (hL1 t).hasDerivWithinAt) (fun t _ ↦ (hL2 t).hasDerivWithinAt) fun t _ ↦ hnonneg t
private lemma re_trace_posDef_mul_hermitian_le {P B : Matrix m m ℂ}
    (hP : P.PosDef) (hB : B.IsHermitian) : |(P * B).trace.re| ≤ ‖B‖ * P.trace.re := by
  have htr : (P * B).trace.re = ∑ i, ∑ j, hP.1.eigenvalues i * hB.eigenvalues j *
      ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    simpa only [cfc_id' ℝ P hP.1.isSelfAdjoint, cfc_id' ℝ B hB.isSelfAdjoint, RCLike.re_to_complex,
      id_eq] using hP.1.re_trace_cfc_mul_cfc hB id id
  have heig : ∀ j, |hB.eigenvalues j| ≤ ‖B‖ := fun j ↦ by
    set v := hB.eigenvectorBasis j; have hv1 : ‖v‖ = 1 :=
      hB.eigenvectorBasis.orthonormal.norm_eq_one j
    calc |hB.eigenvalues j| = ‖(hB.eigenvalues j : ℂ) • v‖ := by
          rw [norm_smul, hv1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖toEuclideanCLM (n := m) (𝕜 := ℂ) B v‖ := by
          rw [show toEuclideanCLM (n := m) (𝕜 := ℂ) B v = (hB.eigenvalues j : ℂ) • v from
            hB.toEuclideanLin_eigenvectorBasis j]
      _ ≤ ‖B‖ := by
          simpa [hv1, l2_opNorm_toEuclideanCLM] using
            (toEuclideanCLM (n := m) (𝕜 := ℂ) B).le_opNorm v
  have hsum_inner : ∀ i, ∑ j, ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 :=
    fun i ↦ by
      simp_rw [norm_inner_symm (hP.1.eigenvectorBasis i)]
      simpa [hP.1.eigenvectorBasis.orthonormal.norm_eq_one i] using
        hB.eigenvectorBasis.sum_sq_norm_inner_right (hP.1.eigenvectorBasis i)
  have hPtr : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    rw [hP.1.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  rw [htr]
  calc |∑ i, ∑ j, hP.1.eigenvalues i * hB.eigenvalues j *
          ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2|
      ≤ ∑ i, ∑ j, |hP.1.eigenvalues i * hB.eigenvalues j *
          ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, hP.1.eigenvalues i * ‖B‖ *
          ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (hP.eigenvalues_pos i), abs_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (heig j) (hP.eigenvalues_pos i).le) (sq_nonneg _)
    _ = ‖B‖ * ∑ i, hP.1.eigenvalues i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (∑ j, hP.1.eigenvalues i * ‖B‖ *
            ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2) = hP.1.eigenvalues i * ‖B‖ *
            ∑ j, ‖⟪hP.1.eigenvectorBasis i, hB.eigenvectorBasis j⟫_ℂ‖ ^ 2 from
          (Finset.mul_sum _ _ _).symm, hsum_inner i, mul_one, mul_comm]
    _ = ‖B‖ * P.trace.re := by rw [hPtr]

/-- **Peierls–Bogolubov perturbation bound**: for Hermitian $A$ and $B$ on a nonempty finite
Hilbert space, $|\log \mathrm{Tr}(e^{A + B}) - \log \mathrm{Tr}(e^A)| \le \|B\|$. -/
theorem abs_log_trace_exp_add_sub_le [Nonempty m] {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |Real.log (NormedSpace.exp (A + B)).trace.re - Real.log (NormedSpace.exp A).trace.re| ≤
      ‖B‖ := by
  let f : ℝ → ℝ := fun t ↦ Real.log (NormedSpace.exp (A + t • B)).trace.re
  have hpos_all : ∀ t : ℝ, 0 < (NormedSpace.exp (A + t • B)).trace.re := fun t ↦ by
    simpa [gibbsPartition_def] using gibbsPartition_pos (hA.add (isHermitian_smul_real hB t)).neg
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      ((NormedSpace.exp (A + t • B) * B).trace.re / (NormedSpace.exp (A + t • B)).trace.re) t :=
    fun t ↦ by
      have hZ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trace_exp_add_smul A B t)
      exact ((Real.hasDerivAt_log (hpos_all t).ne').comp t hZ).congr_deriv (inv_mul_eq_div _ _)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(NormedSpace.exp (A + t • B) * B).trace.re / (NormedSpace.exp (A + t • B)).trace.re‖ ≤
        ‖B‖ := fun t _ ↦ by
    have hP := (hA.add (isHermitian_smul_real hB t)).posDef_exp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos_all t)]
    exact (div_le_iff₀ (hpos_all t)).2 (re_trace_posDef_mul_hermitian_le hP hB)
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf_deriv t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
private lemma exp_unitary_conj (U : Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) :
    NormedSpace.exp ((U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)) =
      (U : Matrix m m ℂ) * NormedSpace.exp A * star (U : Matrix m m ℂ) := by
  set u := Unitary.toUnits U; have hu : (u : Matrix m m ℂ) = (U : Matrix m m ℂ) := rfl
  have hUU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 := by simp
  have hu_inv : ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) = star (U : Matrix m m ℂ) := by
    rw [show ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) =
      (((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (u : Matrix m m ℂ)) * star (U : Matrix m m ℂ)
      by rw [mul_assoc, hu, hUU, mul_one], Units.inv_mul, one_mul]
  rw [← hu_inv, ← hu, Matrix.exp_units_conj u A]
private lemma exp_cfc_eq_cfc_exp {H : Matrix m m ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    NormedSpace.exp (cfc f H) = cfc (fun x : ℝ ↦ Real.exp (f x)) H := by
  have hcfc : cfc f H = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ (f (hH.eigenvalues i) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix m m ℂ) := by rw [hH.cfc_eq f]; rfl
  rw [hcfc, exp_unitary_conj, Matrix.exp_diagonal]
  have hdiag : diagonal (NormedSpace.exp (fun i ↦ (f (hH.eigenvalues i) : ℂ))) =
      diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.exp (f x)) ∘ hH.eigenvalues) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Pi.coe_exp, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]; rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    · simp [hij]
  rw [hdiag]; change hH.cfc (fun x : ℝ ↦ Real.exp (f x)) = _; rw [← hH.cfc_eq]
private lemma re_trace_exp_neg_add_exp_cfc {H₀ M : Matrix m m ℂ}
    (hH₀ : H₀.IsHermitian) (hM : M.IsHermitian) (hcomm : Commute H₀ M) (g : ℝ → ℝ) :
    (NormedSpace.exp (-H₀ + cfc g M)).trace.re = ∑ i, ∑ j,
      hH₀.neg.posDef_exp.1.eigenvalues i * Real.exp (g (hM.eigenvalues j)) *
        ‖⟪hH₀.neg.posDef_exp.1.eigenvectorBasis i, hM.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
  set ρ := NormedSpace.exp (-H₀); have hρ : ρ.PosDef := hH₀.neg.posDef_exp
  have hcomm' : Commute (-H₀) (cfc g M) :=
    (show Commute H₀ (cfc g M) from (hM.cfc_mul_eq_mul_cfc hM hcomm.symm.eq g).symm).neg_left
  rw [Matrix.exp_add_of_commute _ _ hcomm', exp_cfc_eq_cfc_exp hM g]
  change (ρ * cfc (fun x : ℝ ↦ Real.exp (g x)) M).trace.re = _
  conv_lhs => rw [← cfc_id' ℝ ρ hρ.1.isSelfAdjoint]
  exact hρ.1.re_trace_cfc_mul_cfc hM id (fun x : ℝ ↦ Real.exp (g x))

/-- Trace comparison for commuting Hermitian $H_0$ and $M$ with a unitary symmetry
$U H_0 U^\dagger = H_0$ and $U M U^\dagger = -M$: for $c \ge 0$,
$\mathrm{Tr}(e^{-H_0 + c M}) \le \mathrm{Tr}(e^{-H_0 + c |M|}) \le 2\,\mathrm{Tr}(e^{-H_0 + c
  M})$. -/
theorem trace_exp_add_le_two_mul_of_commute {H₀ M : Matrix m m ℂ}
    (hH₀ : H₀.IsHermitian) (hM : M.IsHermitian) (hcomm : Commute H₀ M)
    {U : Matrix.unitaryGroup m ℂ}
    (hUH₀ : (U : Matrix m m ℂ) * H₀ * star (U : Matrix m m ℂ) = H₀)
    (hUM : (U : Matrix m m ℂ) * M * star (U : Matrix m m ℂ) = -M)
    {c : ℝ} (hc : 0 ≤ c) :
    (NormedSpace.exp (-H₀ + c • M)).trace.re ≤
        (NormedSpace.exp (-H₀ + c • cfc (abs : ℝ → ℝ) M)).trace.re ∧
      (NormedSpace.exp (-H₀ + c • cfc (abs : ℝ → ℝ) M)).trace.re ≤
        2 * (NormedSpace.exp (-H₀ + c • M)).trace.re := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcM : c • M = cfc (fun x : ℝ ↦ c * x) M := by
    rw [cfc_const_mul (R := ℝ) c (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ M hM.isSelfAdjoint]
  have hcAbs : c • cfc (abs : ℝ → ℝ) M = cfc (fun x : ℝ ↦ c * |x|) M :=
    (cfc_const_mul (R := ℝ) c (abs : ℝ → ℝ) M (M.finite_real_spectrum.continuousOn _)).symm
  have hneg_eq : (NormedSpace.exp (-H₀ - c • M)).trace = (NormedSpace.exp (-H₀ + c • M)).trace := by
    have hconj : (U : Matrix m m ℂ) * (-H₀ + c • M) * star (U : Matrix m m ℂ) = -H₀ - c • M := by
      rw [mul_add, add_mul, mul_neg, neg_mul, hUH₀,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hUM, smul_neg, sub_eq_add_neg]
    rw [← hconj, exp_unitary_conj, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self U, one_mul]
  have hpos_tr : (NormedSpace.exp (-H₀ + c • M)).trace.re = ∑ i, ∑ j,
      hH₀.neg.posDef_exp.1.eigenvalues i * Real.exp (c * hM.eigenvalues j) *
        ‖⟪hH₀.neg.posDef_exp.1.eigenvectorBasis i, hM.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    rw [hcM]; exact re_trace_exp_neg_add_exp_cfc hH₀ hM hcomm (fun x : ℝ ↦ c * x)
  have habs_tr : (NormedSpace.exp (-H₀ + c • cfc (abs : ℝ → ℝ) M)).trace.re = ∑ i, ∑ j,
      hH₀.neg.posDef_exp.1.eigenvalues i * Real.exp (c * |hM.eigenvalues j|) *
        ‖⟪hH₀.neg.posDef_exp.1.eigenvectorBasis i, hM.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    rw [hcAbs]; exact re_trace_exp_neg_add_exp_cfc hH₀ hM hcomm (fun x : ℝ ↦ c * |x|)
  have hneg_tr : (NormedSpace.exp (-H₀ - c • M)).trace.re = ∑ i, ∑ j,
      hH₀.neg.posDef_exp.1.eigenvalues i * Real.exp (-c * hM.eigenvalues j) *
        ‖⟪hH₀.neg.posDef_exp.1.eigenvectorBasis i, hM.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    rw [sub_eq_add_neg, ← neg_smul, show (-c) • M = cfc (fun x : ℝ ↦ (-c) * x) M by
      rw [cfc_const_mul (R := ℝ) (-c) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ M hM.isSelfAdjoint]]
    simpa [neg_mul] using re_trace_exp_neg_add_exp_cfc hH₀ hM hcomm (fun x : ℝ ↦ (-c) * x)
  refine ⟨?_, ?_⟩
  · rw [hpos_tr, habs_tr]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _) hc))
        (hH₀.neg.posDef_exp.eigenvalues_pos i).le) (sq_nonneg _)
  · rw [show 2 * (NormedSpace.exp (-H₀ + c • M)).trace.re =
        (NormedSpace.exp (-H₀ + c • M)).trace.re + (NormedSpace.exp (-H₀ - c • M)).trace.re by
      rw [hneg_eq, two_mul], habs_tr, hpos_tr, hneg_tr, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hexp_le : Real.exp (c * |hM.eigenvalues j|) ≤
        Real.exp (c * hM.eigenvalues j) + Real.exp (-c * hM.eigenvalues j) := by
      rcases le_total 0 (hM.eigenvalues j) with hj | hj
      · rw [abs_of_nonneg hj]; linarith [Real.exp_pos (-c * hM.eigenvalues j)]
      · rw [abs_of_nonpos hj, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * hM.eigenvalues j)]
    rw [← add_mul, ← mul_add]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (hH₀.neg.posDef_exp.eigenvalues_pos i).le) (sq_nonneg _)

end PeierlsBogolubov

/-! ### Falk–Bruch Function and Inequalities -/

section FalkBruch

/-- The Falk–Bruch function $\Phi(s) = \sqrt{s}/\tanh(1/\sqrt{s})$ for $s > 0$, and $0$ for
$s \le 0$. -/
def falkBruchPhi (s : ℝ) : ℝ := if s ≤ 0 then 0 else Real.sqrt s / Real.tanh (1 / Real.sqrt s)

/-- Unfolding lemma for `falkBruchPhi`. -/
theorem falkBruchPhi_def (s : ℝ) :
    falkBruchPhi s = if s ≤ 0 then 0 else Real.sqrt s / Real.tanh (1 / Real.sqrt s) := rfl

/-- On nonpositive reals, `falkBruchPhi` vanishes. -/
theorem falkBruchPhi_of_nonpos {s : ℝ} (hs : s ≤ 0) : falkBruchPhi s = 0 := by
  simp [falkBruchPhi_def, hs]

/-- At zero, `falkBruchPhi` vanishes. -/
@[simp]
theorem falkBruchPhi_zero : falkBruchPhi 0 = 0 := falkBruchPhi_of_nonpos le_rfl

/-- On positive reals, `falkBruchPhi s = Real.sqrt s / Real.tanh (1 / Real.sqrt s)`. -/
theorem falkBruchPhi_of_pos {s : ℝ} (hs : 0 < s) :
    falkBruchPhi s = Real.sqrt s / Real.tanh (1 / Real.sqrt s) := by
  simp [falkBruchPhi_def, not_le.mpr hs]

/-- Lower bound $\sqrt{s} \le \Phi(s)$ for all $s \ge 0$. -/
theorem sqrt_le_falkBruchPhi {s : ℝ} (hs : 0 ≤ s) : Real.sqrt s ≤ falkBruchPhi s := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp
  · rw [falkBruchPhi_of_pos hspos]
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
    have htpos : 0 < Real.tanh (1 / Real.sqrt s) := by
      simpa only [Real.tanh_zero] using Real.tanh_strictMono (one_div_pos.2 hsq)
    exact (le_div_iff₀ htpos).2 (mul_le_of_le_one_right hsq.le (Real.tanh_lt_one _).le)

/-- Linear upper bound $\Phi(s) \le \sqrt{s} + s$ for all $s \ge 0$. -/
theorem falkBruchPhi_le_sqrt_add {s : ℝ} (hs : 0 ≤ s) : falkBruchPhi s ≤ Real.sqrt s + s := by
  rcases eq_or_lt_of_le hs with rfl | hspos
  · simp
  · rw [falkBruchPhi_of_pos hspos]
    set u := 1 / Real.sqrt s; have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hspos
    have hu : 0 < u := one_div_pos.2 hsq; have hsq_eq : Real.sqrt s = u⁻¹ := by simp [u]
    have hs_eq : s = u⁻¹ ^ 2 := by rw [← hsq_eq, Real.sq_sqrt hs]
    set E := Real.exp (2 * u); have hE_bound : 2 * u + 1 ≤ E := Real.add_one_le_exp (2 * u)
    have hE_pos : 0 < E - 1 := by linarith
    have htanh : Real.tanh u = (E - 1) / (E + 1) := by
      rw [Real.tanh_eq]; have hexp_u : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      rw [← mul_div_mul_right _ _ hexp_u, sub_mul, add_mul, ← Real.exp_add, ← two_mul,
        Real.exp_neg, inv_mul_cancel₀ hexp_u]
    rw [hsq_eq, hs_eq, htanh, div_div_eq_mul_div, div_le_iff₀ hE_pos]
    have hcross : u * (E + 1) ≤ (u + 1) * (E - 1) := by nlinarith
    have hne1 : u ≠ 0 := hu.ne'; rw [show u⁻¹ * (E + 1) = (u * (E + 1)) / u ^ 2 by field_simp,
      show (u⁻¹ + u⁻¹ ^ 2) * (E - 1) = ((u + 1) * (E - 1)) / u ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right hcross (sq_nonneg u)
private lemma falkBruchPhi_eq_cosh_div {s : ℝ} (hs : 0 < s) :
    falkBruchPhi s = Real.cosh (Real.sqrt s)⁻¹ / ((Real.sqrt s)⁻¹ * Real.sinh (Real.sqrt s)⁻¹) := by
  rw [falkBruchPhi_of_pos hs, Real.tanh_eq_sinh_div_cosh]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hsh : Real.sinh (Real.sqrt s)⁻¹ ≠ 0 :=
    (Real.sinh_pos_iff.2 (inv_pos.2 (Real.sqrt_pos.2 hs))).ne'
  have hch : Real.cosh (Real.sqrt s)⁻¹ ≠ 0 := (Real.cosh_pos _).ne'; rw [one_div]; field_simp
private lemma hasDerivAt_inv_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (-(Real.sqrt s)⁻¹ ^ 3 / 2) s := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  refine ((Real.hasDerivAt_sqrt hs.ne').inv hsq.ne').congr_deriv ?_
  have hne : Real.sqrt s ≠ 0 := hsq.ne'; field_simp
private lemma hasDerivAt_falkBruchPhi {s : ℝ} (hs : 0 < s) : HasDerivAt falkBruchPhi
      (((Real.sqrt s)⁻¹ ^ 2 + (Real.sqrt s)⁻¹ * Real.sinh (Real.sqrt s)⁻¹ *
        Real.cosh (Real.sqrt s)⁻¹) / (2 * Real.sinh (Real.sqrt s)⁻¹ ^ 2)) s := by
  set u := (Real.sqrt s)⁻¹ with hu_def; have hu : 0 < u := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hden : u * Real.sinh u ≠ 0 := mul_ne_zero hu.ne' (Real.sinh_pos_iff.2 hu).ne'
  have haux : HasDerivAt (fun x : ℝ ↦ Real.cosh x / (x * Real.sinh x))
      (-(u + Real.sinh u * Real.cosh u) / (u * Real.sinh u) ^ 2) u := by
    refine (hasDerivAt_fun_div (Real.hasDerivAt_cosh u)
      (hasDerivAt_fun_mul (hasDerivAt_id' u) (Real.hasDerivAt_sinh u)) hden).congr_deriv ?_
    rw [div_left_inj₀ (pow_ne_zero 2 hden)]; linear_combination -u * Real.cosh_sq_sub_sinh_sq u
  have hev : falkBruchPhi =ᶠ[nhds s]
      (fun x : ℝ ↦ Real.cosh (Real.sqrt x)⁻¹ / ((Real.sqrt x)⁻¹ * Real.sinh (Real.sqrt x)⁻¹)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx; exact falkBruchPhi_eq_cosh_div hx
  refine ((haux.comp s (hasDerivAt_inv_sqrt hs)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hne_u : u ≠ 0 := hu.ne'; have hne_s : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.2 hu).ne'
  rw [← hu_def]; field_simp
private lemma nat_falkBruch_coeff_le (n : ℕ) : 32 * n ^ 2 + 1 ≤ 9 ^ n + 24 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsq : n ≤ n ^ 2 := by nlinarith
    have hmul : 9 * (32 * n ^ 2 + 1) ≤ 9 * (9 ^ n + 24 * n) := Nat.mul_le_mul_left 9 ih
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, show 9 ^ (n + 1) = 9 * 9 ^ n by ring]; omega
private lemma falkBruch_secondDeriv_num_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ u * Real.sinh u + Real.cosh u * (Real.sinh u ^ 2 - 2 * u ^ 2) := by
  have hid : 4 * (u * Real.sinh u + Real.cosh u * (Real.sinh u ^ 2 - 2 * u ^ 2)) =
      Real.cosh (3 * u) - Real.cosh u + 4 * u * Real.sinh u - 8 * u ^ 2 * Real.cosh u := by
    have h3 : Real.cosh (3 * u) = Real.cosh u + 4 * Real.cosh u * Real.sinh u ^ 2 := by
      rw [show 3 * u = 2 * u + u by ring, Real.cosh_add, Real.cosh_two_mul, Real.sinh_two_mul]
      linear_combination Real.cosh u * Real.cosh_sq_sub_sinh_sq u
    linarith
  have h3 : HasSum (fun n : ℕ ↦ ((8 * n : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)!)
      (4 * u * Real.sinh u) := by
    rw [← hasSum_nat_add_iff' 1, show (∑ i ∈ Finset.range 1,
      ((8 * i : ℕ) : ℝ) * u ^ (2 * i) / ↑(2 * i)!) = 0 by simp, sub_zero]
    refine ((Real.hasSum_sinh u).mul_left (4 * u)).congr_fun fun n ↦ ?_
    have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1)! := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
    rw [hfac]; push_cast; rw [show u ^ (2 * (n + 1)) = u * u ^ (2 * n + 1) by ring]
    field_simp; norm_num
  have h4 : HasSum (fun n : ℕ ↦ ((8 * (2 * n) * (2 * n - 1) : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)!)
      (8 * u ^ 2 * Real.cosh u) := by
    rw [← hasSum_nat_add_iff' 1, show (∑ i ∈ Finset.range 1,
      ((8 * (2 * i) * (2 * i - 1) : ℕ) : ℝ) * u ^ (2 * i) / ↑(2 * i)!) = 0 by simp, sub_zero]
    refine ((Real.hasSum_cosh u).mul_left (8 * u ^ 2)).congr_fun fun n ↦ ?_
    have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hsub, hfac]; push_cast
    rw [show u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) by ring]; field_simp
  have hnonneg :
      0 ≤ Real.cosh (3 * u) - Real.cosh u + 4 * u * Real.sinh u - 8 * u ^ 2 * Real.cosh u := by
    refine (((Real.hasSum_cosh (3 * u)).sub (Real.hasSum_cosh u)).add h3).sub h4 |>.nonneg
      fun n ↦ ?_
    have hnat := nat_falkBruch_coeff_le n
    have hlin : (8 * (2 * n) * (2 * n - 1) : ℕ) + 24 * n = 32 * n ^ 2 + 8 * n := by
      cases n with | zero => simp | succ k => zify; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hlinR : ((8 * (2 * n) * (2 * n - 1) : ℕ) : ℝ) + ((24 * n : ℕ) : ℝ) =
        ((32 * n ^ 2 + 8 * n : ℕ) : ℝ) := by exact_mod_cast hlin
    have hcoeff : (9 : ℝ) ^ n - 1 + 8 * (n : ℝ) - ((8 * (2 * n) * (2 * n - 1) : ℕ) : ℝ) =
        ((9 ^ n + 24 * n - (32 * n ^ 2 + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hnat]; push_cast at hlinR ⊢; linarith
    rw [show (3 * u) ^ (2 * n) = ((9 ^ n : ℕ) : ℝ) * u ^ (2 * n) by rw [mul_pow, pow_mul]; norm_num,
      show ((9 ^ n : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)! - u ^ (2 * n) / ↑(2 * n)! +
        ((8 * n : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)! -
        ((8 * (2 * n) * (2 * n - 1) : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)! =
        ((9 ^ n + 24 * n - (32 * n ^ 2 + 1) : ℕ) : ℝ) * u ^ (2 * n) / ↑(2 * n)! by
        rw [← hcoeff]; push_cast; ring]
    positivity
  linarith
private lemma hasDerivAt_falkBruchPhi_deriv_aux {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + x * Real.sinh x * Real.cosh x) / (2 * Real.sinh x ^ 2))
      ((u * Real.sinh u + Real.cosh u * (Real.sinh u ^ 2 - 2 * u ^ 2)) /
        (2 * Real.sinh u ^ 3)) u := by
  have hne_s : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.2 hu).ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + x * Real.sinh x * Real.cosh x)
      (2 * u + Real.sinh u * Real.cosh u + u * (Real.cosh u ^ 2 + Real.sinh u ^ 2)) u := by
    have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      simpa only [sq] using
        (hasDerivAt_fun_mul (hasDerivAt_id' u) (hasDerivAt_id' u)).congr_deriv (by ring)
    exact (hx2.add (hasDerivAt_fun_mul
      (hasDerivAt_fun_mul (hasDerivAt_id' u) (Real.hasDerivAt_sinh u))
      (Real.hasDerivAt_cosh u))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.sinh x ^ 2) (4 * Real.sinh u * Real.cosh u) u := by
    have hs2 : HasDerivAt (fun x : ℝ ↦ Real.sinh x ^ 2) (2 * Real.sinh u * Real.cosh u) u := by
      simpa only [sq] using
        (hasDerivAt_fun_mul (Real.hasDerivAt_sinh u) (Real.hasDerivAt_sinh u)).congr_deriv (by ring)
    exact (hs2.const_mul 2).congr_deriv (by ring)
  refine (hasDerivAt_fun_div hnum hden (by positivity)).congr_deriv ?_
  field_simp; linear_combination -2 * u * Real.sinh u * Real.cosh_sq_sub_sinh_sq u
private lemma hasDerivAt_falkBruchPhi_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ ((Real.sqrt x)⁻¹ ^ 2 + (Real.sqrt x)⁻¹ * Real.sinh (Real.sqrt x)⁻¹ *
        Real.cosh (Real.sqrt x)⁻¹) / (2 * Real.sinh (Real.sqrt x)⁻¹ ^ 2))
      (-((Real.sqrt s)⁻¹ ^ 3 * ((Real.sqrt s)⁻¹ * Real.sinh (Real.sqrt s)⁻¹ +
        Real.cosh (Real.sqrt s)⁻¹ * (Real.sinh (Real.sqrt s)⁻¹ ^ 2 - 2 * (Real.sqrt s)⁻¹ ^ 2))) /
        (4 * Real.sinh (Real.sqrt s)⁻¹ ^ 3)) s := by
  have hu : 0 < (Real.sqrt s)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  refine ((hasDerivAt_falkBruchPhi_deriv_aux hu).comp s (hasDerivAt_inv_sqrt hs)).congr_deriv ?_
  ring

/-- Strict monotonicity of `falkBruchPhi` on $(0, \infty)$. -/
theorem strictMonoOn_falkBruchPhi : StrictMonoOn falkBruchPhi (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_falkBruchPhi hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioi] at hs; rw [(hasDerivAt_falkBruchPhi hs).deriv]
  have hu : 0 < (Real.sqrt s)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hsh : 0 < Real.sinh (Real.sqrt s)⁻¹ := Real.sinh_pos_iff.2 hu
  have hch : 0 < Real.cosh (Real.sqrt s)⁻¹ := Real.cosh_pos _; positivity

/-- Concavity of `falkBruchPhi` on $(0, \infty)$. -/
theorem concaveOn_falkBruchPhi : ConcaveOn ℝ (Set.Ioi 0) falkBruchPhi := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_falkBruchPhi hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by rw [interior_Ioi] at hs; exact (hasDerivAt_falkBruchPhi hs).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Ioi] at hs; exact (hasDerivAt_falkBruchPhi_deriv hs).hasDerivWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioi] at hs; have hu : 0 < (Real.sqrt s)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hnum := falkBruch_secondDeriv_num_nonneg hu
  have hsh : 0 < Real.sinh (Real.sqrt s)⁻¹ := Real.sinh_pos_iff.2 hu
  rw [neg_div, neg_nonpos]; exact div_nonneg (mul_nonneg (by positivity) hnum) (by positivity)
private lemma falkBruchPhi_deriv_ge_one {s : ℝ} (hs : 0 < s) :
    1 ≤ ((Real.sqrt s)⁻¹ ^ 2 + (Real.sqrt s)⁻¹ * Real.sinh (Real.sqrt s)⁻¹ *
      Real.cosh (Real.sqrt s)⁻¹) / (2 * Real.sinh (Real.sqrt s)⁻¹ ^ 2) := by
  set u := (Real.sqrt s)⁻¹; have hu : 0 < u := inv_pos.2 (Real.sqrt_pos.2 hs)
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu; rw [one_le_div (by positivity)]
  have hid : 2 * (u ^ 2 + u * Real.sinh u * Real.cosh u - 2 * Real.sinh u ^ 2) =
      2 + 2 * u ^ 2 + u * Real.sinh (2 * u) - 2 * Real.cosh (2 * u) := by
    rw [Real.sinh_two_mul, Real.cosh_two_mul]; linear_combination 2 * Real.cosh_sq_sub_sinh_sq u
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * (2 * u) ^ (2 * n) / ↑(2 * n)!)
      (u * Real.sinh (2 * u)) := by
    rw [← hasSum_nat_add_iff' 1, show (∑ i ∈ Finset.range 1,
      (i : ℝ) * (2 * u) ^ (2 * i) / ↑(2 * i)!) = 0 by simp, sub_zero]
    refine ((Real.hasSum_sinh (2 * u)).mul_left u).congr_fun fun n ↦ ?_
    have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1)! := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
    rw [hfac]; push_cast
    rw [show (2 * u) ^ (2 * (n + 1)) = (2 * u) * (2 * u) ^ (2 * n + 1) by ring]; field_simp
  have h2 := ((Real.hasSum_cosh (2 * u)).mul_left 2).congr_fun fun n ↦ (mul_div_assoc' _ _ _).symm
  have hsub : HasSum (fun n : ℕ ↦ ((n : ℝ) - 2) * (2 * u) ^ (2 * n) / ↑(2 * n)!)
      (u * Real.sinh (2 * u) - 2 * Real.cosh (2 * u)) := (h1.sub h2).congr_fun fun n ↦ by ring
  have hshift := (hasSum_nat_add_iff' 2).2 hsub
  rw [show (∑ i ∈ Finset.range 2, ((i : ℝ) - 2) * (2 * u) ^ (2 * i) / ↑(2 * i)!) =
      -2 - 2 * u ^ 2 by rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num; ring] at hshift
  have hnonneg : 0 ≤ u * Real.sinh (2 * u) - 2 * Real.cosh (2 * u) - (-2 - 2 * u ^ 2) := by
    refine hshift.nonneg fun n ↦ ?_; push_cast; rw [show (n : ℝ) + 2 - 2 = (n : ℝ) by ring]
    positivity
  linarith
private lemma falkBruchPhi_add_le {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    falkBruchPhi u + v ≤ falkBruchPhi (u + v) := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp
  · have huv : u < u + v := lt_add_of_pos_right u hvpos
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope falkBruchPhi _ huv
      (fun x hx ↦ (hasDerivAt_falkBruchPhi (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ hasDerivAt_falkBruchPhi (hu.trans hx.1)
    have hge := falkBruchPhi_deriv_ge_one (hu.trans hξ.1)
    rw [hslope, le_div_iff₀ (sub_pos.2 huv)] at hge; linarith
private def duhamelKernel (x y : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-((1 - s) * x + s * y))
private lemma duhamelKernel_nonneg (x y : ℝ) : 0 ≤ duhamelKernel x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
private lemma duhamelKernel_self (x : ℝ) : duhamelKernel x x = Real.exp (-x) := by
  have hc : (fun s : ℝ ↦ Real.exp (-((1 - s) * x + s * x))) = fun _ : ℝ ↦ Real.exp (-x) := by
    funext s; ring_nf
  rw [duhamelKernel, hc, intervalIntegral.integral_const, sub_zero, one_smul]
private lemma sub_mul_duhamelKernel (x y : ℝ) :
    (x - y) * duhamelKernel x y = Real.exp (-y) - Real.exp (-x) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-((1 - s) * x + s * y))
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g s * (x - y)) s := fun s _ ↦ by
    have h1 := (hasDerivAt_fun_mul (hasDerivAt_one_sub s)
      (hasDerivAt_const s x)).congr_deriv (by ring : (-1) * x + (1 - s) * 0 = -x)
    have h2 := (hasDerivAt_fun_mul (hasDerivAt_id' s) (hasDerivAt_const s y)).congr_deriv
      (by ring : 1 * y + s * 0 = y)
    exact (Real.hasDerivAt_exp _).comp s ((h1.add h2).neg.congr_deriv (by ring))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  simp only [g, sub_zero, one_mul, zero_mul, add_zero, zero_add, sub_self] at hFTC
  rwa [intervalIntegral.integral_mul_const, mul_comm] at hFTC
private lemma sq_sub_mul_duhamelKernel (x y : ℝ) :
    (x - y) ^ 2 * duhamelKernel x y = (x - y) * (Real.exp (-y) - Real.exp (-x)) := by
  rw [sq, mul_assoc, sub_mul_duhamelKernel]
private lemma trace_diagonal_mul_conj_mul_diagonal_mul {m : Type*} [Fintype m] [DecidableEq m]
    (d₁ d₂ : m → ℂ) (X : Matrix m m ℂ) :
    (diagonal d₁ * Xᴴ * diagonal d₂ * X).trace =
      ∑ i, ∑ j, d₁ i * d₂ j * (Complex.normSq (X j i) : ℂ) := by
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, ← starRingEnd_apply]
  rw [show d₁ i * (starRingEnd ℂ) (X j i) * d₂ j * X j i =
      d₁ i * d₂ j * ((starRingEnd ℂ) (X j i) * X j i) by ring, mul_comm _ (X j i),
    Complex.mul_conj]
private lemma exp_smul_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (r : ℝ) :
    NormedSpace.exp (r • H) = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ (Real.exp (r * hH.eigenvalues i) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix m m ℂ) := by
  have hspec : H = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      star (hH.eigenvectorUnitary : Matrix m m ℂ) := hH.spectral_theorem
  have hsmul : r • H = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      diagonal (fun i ↦ ((r * hH.eigenvalues i : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix m m ℂ) := by
    conv_lhs => rw [hspec]
    rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← diagonal_smul]
    refine congrArg (fun D ↦ (hH.eigenvectorUnitary : Matrix m m ℂ) * D *
      star (hH.eigenvectorUnitary : Matrix m m ℂ)) (congrArg diagonal (funext fun i ↦ ?_))
    change r • (RCLike.ofReal (hH.eigenvalues i) : ℂ) = ((r * hH.eigenvalues i : ℝ) : ℂ)
    rw [RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, Complex.ofReal_mul]
  rw [hsmul, exp_unitary_conj, Matrix.exp_diagonal]
  refine congrArg (fun D ↦ (hH.eigenvectorUnitary : Matrix m m ℂ) * D *
    star (hH.eigenvectorUnitary : Matrix m m ℂ)) (congrArg diagonal (funext fun i ↦ ?_))
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
private lemma conj_eigenvectorUnitary_mul {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X Y : Matrix m m ℂ) :
    (star (U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)) *
        (star (U : Matrix m m ℂ) * Y * (U : Matrix m m ℂ)) =
      star (U : Matrix m m ℂ) * (X * Y) * (U : Matrix m m ℂ) := by
  have hUU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 := Unitary.coe_mul_star_self U
  calc (star (U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)) *
        (star (U : Matrix m m ℂ) * Y * (U : Matrix m m ℂ))
      = star (U : Matrix m m ℂ) * X * ((U : Matrix m m ℂ) * star (U : Matrix m m ℂ)) *
          Y * (U : Matrix m m ℂ) := by simp_rw [mul_assoc]
    _ = _ := by rw [hUU, mul_one]; simp_rw [mul_assoc]
private lemma conj_eigenvectorUnitary_exp {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (r : ℝ) :
    star (hH.eigenvectorUnitary : Matrix m m ℂ) * NormedSpace.exp (r • H) *
        (hH.eigenvectorUnitary : Matrix m m ℂ) =
      diagonal (fun i ↦ (Real.exp (r * hH.eigenvalues i) : ℂ)) := by
  set U : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _; rw [exp_smul_spectral hH r]
  rw [show star U * (U * diagonal (fun i ↦ (Real.exp (r * hH.eigenvalues i) : ℂ)) * star U) * U =
      (star U * U) * diagonal (fun i ↦ (Real.exp (r * hH.eigenvalues i) : ℂ)) * (star U * U)
    by simp_rw [mul_assoc], hUU, one_mul, mul_one]
private lemma trace_conj_eigenvectorUnitary {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    (star (U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)).trace = X.trace := by
  have hUU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 := Unitary.coe_mul_star_self U
  rw [Matrix.trace_mul_comm, ← mul_assoc, hUU, one_mul]
private lemma spectral_duhamel_trace_re {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (C : Matrix m m ℂ) :
    (∫ s in (0 : ℝ)..1,
      (NormedSpace.exp (-((1 - s) • H)) * Cᴴ * NormedSpace.exp (-(s • H)) * C).trace.re) =
      ∑ p : m × m, duhamelKernel (hH.eigenvalues p.1) (hH.eigenvalues p.2) *
        Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * C *
          (hH.eigenvectorUnitary : Matrix m m ℂ)) p.2 p.1) := by
  let U := hH.eigenvectorUnitary; let Ct := star (U : Matrix m m ℂ) * C * (U : Matrix m m ℂ)
  have hCt_conj : Ctᴴ = star (U : Matrix m m ℂ) * Cᴴ * (U : Matrix m m ℂ) := by
    simp only [Ct, Matrix.conjTranspose_mul, star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  have hpoint : ∀ s : ℝ,
      (NormedSpace.exp (-((1 - s) • H)) * Cᴴ * NormedSpace.exp (-(s • H)) * C).trace.re =
        ∑ i, ∑ j, Real.exp (-((1 - s) * hH.eigenvalues i + s * hH.eigenvalues j)) *
          Complex.normSq (Ct j i) := fun s ↦ by
    let d₁ : m → ℂ := fun i ↦ (Real.exp (-(1 - s) * hH.eigenvalues i) : ℂ)
    let d₂ : m → ℂ := fun i ↦ (Real.exp (-s * hH.eigenvalues i) : ℂ)
    have htr : (NormedSpace.exp (-((1 - s) • H)) * Cᴴ * NormedSpace.exp (-(s • H)) * C).trace =
        (diagonal d₁ * Ctᴴ * diagonal d₂ * Ct).trace := by
      rw [← neg_smul, ← neg_smul, ← trace_conj_eigenvectorUnitary U,
        ← conj_eigenvectorUnitary_mul U, ← conj_eigenvectorUnitary_mul U,
        ← conj_eigenvectorUnitary_mul U, conj_eigenvectorUnitary_exp hH (-(1 - s)),
        conj_eigenvectorUnitary_exp hH (-s), hCt_conj]
    rw [htr, trace_diagonal_mul_conj_mul_diagonal_mul d₁ d₂ Ct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show d₁ i * d₂ j = (Real.exp (-((1 - s) * hH.eigenvalues i + s * hH.eigenvalues j)) : ℂ)
      by simp only [d₁, d₂, ← Complex.ofReal_mul, ← Real.exp_add]; ring_nf,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hpoint]; rw [intervalIntegral.integral_finsetSum fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 1]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_mul_const, duhamelKernel]
private lemma spectral_symm_trace_re {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    (NormedSpace.exp (-H) * (Aᴴ * A + A * Aᴴ)).trace.re =
      ∑ p : m × m, (Real.exp (-hH.eigenvalues p.1) + Real.exp (-hH.eigenvalues p.2)) *
        Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * A *
          (hH.eigenvectorUnitary : Matrix m m ℂ)) p.2 p.1) := by
  let U := hH.eigenvectorUnitary; let At := star (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)
  have hAt_conj : Atᴴ = star (U : Matrix m m ℂ) * Aᴴ * (U : Matrix m m ℂ) := by
    simp only [At, Matrix.conjTranspose_mul, star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  have hAA₁ : star (U : Matrix m m ℂ) * (Aᴴ * A) * (U : Matrix m m ℂ) = Atᴴ * At := by
    rw [← conj_eigenvectorUnitary_mul U, hAt_conj]
  have hAA₂ : star (U : Matrix m m ℂ) * (A * Aᴴ) * (U : Matrix m m ℂ) = At * Atᴴ := by
    rw [← conj_eigenvectorUnitary_mul U, hAt_conj]
  let d : m → ℂ := fun i ↦ (Real.exp (-hH.eigenvalues i) : ℂ)
  have hd_eq : (fun i ↦ (Real.exp ((-1 : ℝ) * hH.eigenvalues i) : ℂ)) = d :=
    funext fun i ↦ by simp [d]
  have hnegH : (-H : Matrix m m ℂ) = (-1 : ℝ) • H := (neg_one_smul ℝ H).symm
  have hd1 : diagonal (fun _ : m ↦ (1 : ℂ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have h1 : (NormedSpace.exp (-H) * (Aᴴ * A)).trace =
      (diagonal d * Atᴴ * diagonal (fun _ ↦ 1) * At).trace := by
    rw [hnegH, ← trace_conj_eigenvectorUnitary U, ← conj_eigenvectorUnitary_mul U,
      conj_eigenvectorUnitary_exp hH (-1), hAA₁, hd_eq, hd1, mul_one, mul_assoc]
  have h2 : (NormedSpace.exp (-H) * (A * Aᴴ)).trace =
      (diagonal (fun _ ↦ 1) * Atᴴ * diagonal d * At).trace := by
    rw [hnegH, ← trace_conj_eigenvectorUnitary U, ← conj_eigenvectorUnitary_mul U,
      conj_eigenvectorUnitary_exp hH (-1), hAA₂, hd_eq, hd1, one_mul,
      Matrix.trace_mul_comm (Atᴴ * diagonal d) At,
      Matrix.trace_mul_comm (diagonal d) (At * Atᴴ)]; simp_rw [mul_assoc]
  rw [mul_add, Matrix.trace_add, Complex.add_re, h1, h2,
    trace_diagonal_mul_conj_mul_diagonal_mul d (fun _ ↦ 1) At,
    trace_diagonal_mul_conj_mul_diagonal_mul (fun _ ↦ 1) d At]
  simp only [d, Complex.re_sum, mul_one, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma spectral_comm_trace_re {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    (NormedSpace.exp (-H) * (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).trace.re =
      ∑ p : m × m, (hH.eigenvalues p.1 - hH.eigenvalues p.2) *
        (Real.exp (-hH.eigenvalues p.2) - Real.exp (-hH.eigenvalues p.1)) *
        Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * A *
          (hH.eigenvectorUnitary : Matrix m m ℂ)) p.2 p.1) := by
  let U := hH.eigenvectorUnitary; let At := star (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ)
  let C := A * H - H * A
  have hid : Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ = C * Aᴴ - Aᴴ * C := by
    simp only [C]; noncomm_ring
  have hdu : gibbsExpectation H (C * Aᴴ - Aᴴ * C) = duhamelInner H C C := by
    rw [← duhamelInner_comm_eq_gibbs hH A C, ← duhamelInner_comm_left hH A C]
  have hZtr : (NormedSpace.exp (-H) * (C * Aᴴ - Aᴴ * C)).trace.re = ∫ s in (0 : ℝ)..1,
      (NormedSpace.exp (-((1 - s) • H)) * Cᴴ * NormedSpace.exp (-(s • H)) * C).trace.re := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_duhamel H C C)
    simp only [Complex.reCLM_apply] at hre
    by_cases hm : Nonempty m
    · have hZpos : 0 < gibbsPartition H := gibbsPartition_pos hH
      have hmul := congrArg (fun z : ℂ ↦ (gibbsPartition H : ℂ) * z) hdu
      simp only [gibbsExpectation_def, duhamelInner_def, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hZpos.ne'), one_mul] at hmul
      exact (congrArg Complex.re hmul).trans hre.symm
    · rw [not_nonempty_iff] at hm; simp [Matrix.trace]
  rw [hid, hZtr, spectral_duhamel_trace_re hH C]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hCt_entry : (star (U : Matrix m m ℂ) * C * (U : Matrix m m ℂ)) p.2 p.1 =
      ((hH.eigenvalues p.1 - hH.eigenvalues p.2 : ℝ) : ℂ) * At p.2 p.1 := by
    have hUHU : star (U : Matrix m m ℂ) * H * (U : Matrix m m ℂ) =
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      simpa using hH.conjStarAlgAut_star_eigenvectorUnitary
    have hCt_eq : star (U : Matrix m m ℂ) * C * (U : Matrix m m ℂ) =
        At * diagonal (RCLike.ofReal ∘ hH.eigenvalues) -
          diagonal (RCLike.ofReal ∘ hH.eigenvalues) * At := by
      dsimp only [C, At]
      rw [mul_sub, sub_mul, ← conj_eigenvectorUnitary_mul U, ← conj_eigenvectorUnitary_mul U, hUHU]
    rw [hCt_eq, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub]; ring
  rw [hCt_entry, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, ← mul_assoc,
    mul_comm (duhamelKernel _ _), sq_sub_mul_duhamelKernel]
private lemma eigen_weight_nonneg (x y : ℝ) : 0 ≤ (x - y) * (Real.exp (-y) - Real.exp (-x)) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy)
      (sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg hxy)))
  · exact mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hyx)))
private lemma eigen_weight_mul_phi {x y : ℝ} (hxy : x ≠ y) :
    (x - y) * (Real.exp (-y) - Real.exp (-x)) * falkBruchPhi (4 / (x - y) ^ 2) =
      2 * (Real.exp (-x) + Real.exp (-y)) := by
  set r := |x - y| / 2; have hr : 0 < r := div_pos (abs_pos.2 (sub_ne_zero.2 hxy)) two_pos
  have hs_pos : 0 < 4 / (x - y) ^ 2 := div_pos four_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hsqrt : Real.sqrt (4 / (x - y) ^ 2) = r⁻¹ := by
    rw [Real.sqrt_div (by norm_num), h4, Real.sqrt_sq_eq_abs]; simp [r, inv_div]
  rw [falkBruchPhi_of_pos hs_pos, hsqrt, one_div, inv_inv, Real.tanh_eq]
  set M := Real.exp (-(x + y) / 2); have hM_ne : M ≠ 0 := (Real.exp_pos _).ne'
  have hexp_sum : Real.exp (-x) + Real.exp (-y) = M * (Real.exp r + Real.exp (-r)) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [show r = (y - x) / 2 by simp [r, abs_of_neg (sub_neg.2 hlt), neg_sub],
        mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    · rw [show r = (x - y) / 2 by simp [r, abs_of_pos (sub_pos.2 hgt)],
        mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hnum_eq :
      (x - y) * (Real.exp (-y) - Real.exp (-x)) = 2 * r * M * (Real.exp r - Real.exp (-r)) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [show r = (y - x) / 2 by simp [r, abs_of_neg (sub_neg.2 hlt), neg_sub],
        show Real.exp (-y) - Real.exp (-x) =
          -M * (Real.exp ((y - x) / 2) - Real.exp (-((y - x) / 2))) by
            rw [neg_mul, mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf]; ring
    · rw [show r = (x - y) / 2 by simp [r, abs_of_pos (sub_pos.2 hgt)],
        show Real.exp (-y) - Real.exp (-x) =
          M * (Real.exp ((x - y) / 2) - Real.exp (-((x - y) / 2))) by
            rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf]; ring
  have hdiff_ne : Real.exp r - Real.exp (-r) ≠ 0 :=
    sub_ne_zero.2 (Real.exp_strictMono (by linarith)).ne'
  have hr_ne : r ≠ 0 := hr.ne'; rw [hnum_eq, hexp_sum]; field_simp
private lemma gibbsPartition_mul_expectation_re {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (X : Matrix m m ℂ) :
    gibbsPartition H * (gibbsExpectation H X).re = (NormedSpace.exp (-H) * X).trace.re := by
  have hZ := gibbsPartition_pos hH
  rw [gibbsExpectation_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← mul_assoc,
    mul_inv_cancel₀ hZ.ne', one_mul]
private lemma gibbsPartition_mul_duhamel {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    gibbsPartition H * (duhamelInner H A A).re = ∑ q : m × m,
      duhamelKernel (hH.eigenvalues q.1) (hH.eigenvalues q.2) *
        Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * A *
          (hH.eigenvectorUnitary : Matrix m m ℂ)) q.2 q.1) := by
  have hZ := gibbsPartition_pos hH
  have hre := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_duhamel H A A)
  simp only [Complex.reCLM_apply] at hre
  rw [duhamelInner_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← hre, ← mul_assoc,
    mul_inv_cancel₀ hZ.ne', one_mul]; exact spectral_duhamel_trace_re hH A
private lemma sum_filter_ne_eq_sum {m : Type*} [Fintype m] (f : m → ℝ) (w : m × m → ℝ)
    (h0 : ∀ q : m × m, f q.1 = f q.2 → w q = 0) :
    ∑ q ∈ Finset.univ.filter (fun q : m × m ↦ f q.1 ≠ f q.2), w q = ∑ q : m × m, w q := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : m × m ↦ f q.1 ≠ f q.2) w
  have hz : (∑ q ∈ Finset.univ.filter (fun q : m × m ↦ ¬(f q.1 ≠ f q.2)), w q) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq; exact h0 q hq
  linarith

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Falk–Bruch inequality** (Lemma 3.2): for a nonempty system with Hermitian Hamiltonian $H$
and $A \in M_m(\mathbb{C})$ satisfying $\omega_H(A^\dagger [H, A] - [H, A] A^\dagger) > 0$,
$$
\frac{2\,\omega_H(A^\dagger A + A A^\dagger)}{\omega_H(A^\dagger [H, A] - [H, A] A^\dagger)}
\le \Phi\!\left(\frac{4\,\langle A, A \rangle_H}{\omega_H(A^\dagger [H, A] - [H, A]
  A^\dagger)}\right).
$$ -/
theorem falkBruch_inequality [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A : Matrix m m ℂ) (hcomm :
      0 < (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re) :
    (2 * (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re) /
        (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re ≤ falkBruchPhi
        ((4 * (duhamelInner H A A).re) /
          (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re) := by
  set Z := gibbsPartition H; have hZ : 0 < Z := gibbsPartition_pos hH
  set a := (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re; set b := (duhamelInner H A A).re
  set c := (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re
  have hZc : 0 < Z * c := mul_pos hZ hcomm
  let p : m × m → ℝ := fun q ↦ Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * A *
    (hH.eigenvectorUnitary : Matrix m m ℂ)) q.2 q.1)
  let w : m × m → ℝ := fun q ↦ (hH.eigenvalues q.1 - hH.eigenvalues q.2) *
    (Real.exp (-hH.eigenvalues q.2) - Real.exp (-hH.eigenvalues q.1)) * p q
  have hZa : Z * a = ∑ q : m × m, (Real.exp (-hH.eigenvalues q.1) +
    Real.exp (-hH.eigenvalues q.2)) * p q :=
    (gibbsPartition_mul_expectation_re hH _).trans (spectral_symm_trace_re hH A)
  have hZb := gibbsPartition_mul_duhamel hH A
  have hZc_sum : Z * c = ∑ q : m × m, w q :=
    (gibbsPartition_mul_expectation_re hH _).trans (spectral_comm_trace_re hH A)
  set off : Finset (m × m) :=
    Finset.univ.filter fun q : m × m ↦ hH.eigenvalues q.1 ≠ hH.eigenvalues q.2
  have hw_nonneg : ∀ q, 0 ≤ w q :=
    fun q ↦ mul_nonneg (eigen_weight_nonneg _ _) (Complex.normSq_nonneg _)
  have hw_off_sum : ∑ q ∈ off, w q = Z * c :=
    (sum_filter_ne_eq_sum hH.eigenvalues w fun q hq ↦ by simp [w, hq]).trans hZc_sum.symm
  let s : m × m → ℝ := fun q ↦ 4 / (hH.eigenvalues q.1 - hH.eigenvalues q.2) ^ 2
  have hs_pos : ∀ q ∈ off, 0 < s q := fun q hq ↦
    div_pos four_pos (sq_pos_of_ne_zero (sub_ne_zero.2 (Finset.mem_filter.1 hq).2))
  have hws : ∀ q ∈ off,
      w q * s q = 4 * duhamelKernel (hH.eigenvalues q.1) (hH.eigenvalues q.2) * p q := fun q hq ↦ by
    have hne : hH.eigenvalues q.1 - hH.eigenvalues q.2 ≠ 0 :=
      sub_ne_zero.2 (Finset.mem_filter.1 hq).2
    dsimp only [w, s]; rw [← sub_mul_duhamelKernel]; field_simp
  have hwphi : ∀ q ∈ off, w q * falkBruchPhi (s q) =
      2 * (Real.exp (-hH.eigenvalues q.1) + Real.exp (-hH.eigenvalues q.2)) * p q := fun q hq ↦ by
    dsimp only [w, s]
    rw [mul_assoc _ (p q), mul_comm (p q), ← mul_assoc,
      eigen_weight_mul_phi (Finset.mem_filter.1 hq).2]
  have hjensen := concaveOn_falkBruchPhi.le_map_sum
    (t := off) (w := fun q ↦ w q / (Z * c)) (p := s) (fun q _ ↦ div_nonneg (hw_nonneg q) hZc.le)
    (by rw [← Finset.sum_div, hw_off_sum, div_self hZc.ne']) hs_pos
  simp only [smul_eq_mul] at hjensen
  set A_off :=
    ∑ q ∈ off, 2 * (Real.exp (-hH.eigenvalues q.1) + Real.exp (-hH.eigenvalues q.2)) * p q
  set B_off := ∑ q ∈ off, 4 * duhamelKernel (hH.eigenvalues q.1) (hH.eigenvalues q.2) * p q
  rw [show (∑ q ∈ off, (w q / (Z * c)) * falkBruchPhi (s q)) = A_off / (Z * c) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [div_mul_eq_mul_div, hwphi q hq],
    show (∑ q ∈ off, (w q / (Z * c)) * s q) = B_off / (Z * c) by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [div_mul_eq_mul_div, hws q hq]] at hjensen
  have hB_off_pos : 0 < B_off := by
    obtain ⟨q₀, hq₀, hwq₀⟩ : ∃ q ∈ off, 0 < w q := by
      by_contra hle; push Not at hle; linarith [Finset.sum_nonpos fun q hq ↦ hle q hq]
    have hle_sum : w q₀ * s q₀ ≤ ∑ q ∈ off, w q * s q :=
      Finset.single_le_sum (fun q hq ↦ mul_nonneg (hw_nonneg q) (hs_pos q hq).le) hq₀
    rw [Finset.sum_congr rfl hws] at hle_sum; linarith [mul_pos hwq₀ (hs_pos q₀ hq₀)]
  set diag := Finset.univ \ off
  set B_diag := ∑ q ∈ diag, 4 * duhamelKernel (hH.eigenvalues q.1) (hH.eigenvalues q.2) * p q
  have hdiag_eq : (∑ q ∈ diag, 2 * (Real.exp (-hH.eigenvalues q.1) +
      Real.exp (-hH.eigenvalues q.2)) * p q) = B_diag := Finset.sum_congr rfl fun q hq ↦ by
    simp only [diag, off, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_not] at hq; rw [hq, duhamelKernel_self]; ring
  have hB_diag_nonneg : 0 ≤ B_diag := Finset.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg four_pos.le (duhamelKernel_nonneg _ _)) (Complex.normSq_nonneg _)
  have hA_total : A_off + B_diag = 2 * (Z * a) := by
    rw [← hdiag_eq, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ off), hZa, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hB_total : B_off + B_diag = 4 * (Z * b) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ off), hZb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hZne : Z ≠ 0 := hZ.ne'; have hcne : c ≠ 0 := hcomm.ne'
  rw [show (2 * a) / c = A_off / (Z * c) + B_diag / (Z * c) by
      rw [show (2 * a) / c = (2 * (Z * a)) / (Z * c) by field_simp, ← hA_total, add_div],
    show (4 * b) / c = B_off / (Z * c) + B_diag / (Z * c) by
      rw [show (4 * b) / c = (4 * (Z * b)) / (Z * c) by field_simp, ← hB_total, add_div]]
  exact (add_le_add_left hjensen (B_diag / (Z * c))).trans
    (falkBruchPhi_add_le (div_pos hB_off_pos hZc) (div_nonneg hB_diag_nonneg hZc.le))

/-- **Linearized Falk–Bruch inequality** (Corollary 3.3): for a nonempty system with Hermitian
Hamiltonian $H$ and any $A \in M_m(\mathbb{C})$,
$$
\frac{1}{2}\,\omega_H(A^\dagger A + A A^\dagger)
\le \frac{1}{2} \sqrt{\langle A, A \rangle_H\,
  \omega_H(A^\dagger [H, A] - [H, A] A^\dagger)} + \langle A, A \rangle_H.
$$ -/
theorem falkBruch_linear_inequality [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (A : Matrix m m ℂ) : (1 / 2 : ℝ) * (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re ≤
      (1 / 2 : ℝ) * Real.sqrt ((duhamelInner H A A).re *
        (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re) +
        (duhamelInner H A A).re := by
  set a := (gibbsExpectation H (Aᴴ * A + A * Aᴴ)).re; set b := (duhamelInner H A A).re
  set c := (gibbsExpectation H (Aᴴ * (H * A - A * H) - (H * A - A * H) * Aᴴ)).re
  have hb : 0 ≤ b := duhamelInner_self_nonneg hH A
  rcases eq_or_lt_of_le (gibbsExpectation_doubleComm_nonneg hH A).1 with hc0 | hcpos
  · have hc_zero : c = 0 := hc0.symm; rw [hc_zero, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
    set Z := gibbsPartition H; have hZ : 0 < Z := gibbsPartition_pos hH
    have hZc_zero : (∑ q : m × m, (hH.eigenvalues q.1 - hH.eigenvalues q.2) *
          (Real.exp (-hH.eigenvalues q.2) - Real.exp (-hH.eigenvalues q.1)) *
          Complex.normSq ((star (hH.eigenvectorUnitary : Matrix m m ℂ) * A *
            (hH.eigenvectorUnitary : Matrix m m ℂ)) q.2 q.1)) = 0 := by
      rw [← spectral_comm_trace_re hH A, ← gibbsPartition_mul_expectation_re hH _]
      change Z * c = 0; rw [hc_zero, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
        mul_nonneg (eigen_weight_nonneg _ _) (Complex.normSq_nonneg _)] at hZc_zero
    have hZab : Z * a = 2 * (Z * b) := by
      rw [(gibbsPartition_mul_expectation_re hH _).trans (spectral_symm_trace_re hH A),
        gibbsPartition_mul_duhamel hH A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rcases mul_eq_zero.1 (hZc_zero q hq) with hdiff | hp0
      · have heq : hH.eigenvalues q.1 = hH.eigenvalues q.2 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [mul_pos_of_neg_of_neg (sub_neg.2 hlt)
              (sub_neg.2 (Real.exp_strictMono (neg_lt_neg hlt)))]
          · linarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 (Real.exp_strictMono (neg_lt_neg hgt)))]
        rw [heq, duhamelKernel_self]; ring
      · simp [hp0]
    linarith [mul_left_cancel₀ hZ.ne' (by linarith : Z * a = Z * (2 * b))]
  · have hcomb := (falkBruch_inequality hH A hcpos).trans
      (falkBruchPhi_le_sqrt_add (div_nonneg (mul_nonneg four_pos.le hb) hcpos.le))
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos hcpos four_pos).le
    have hcne : c ≠ 0 := hcpos.ne'
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [mul_add, show (c / 4) * ((2 * a) / c) = (1 / 2 : ℝ) * a by field_simp; ring,
      show (c / 4) * Real.sqrt ((4 * b) / c) = (1 / 2 : ℝ) * Real.sqrt (b * c) by
        rw [show c / 4 = Real.sqrt (c ^ 2 / 16) by
            rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hcpos.le, h16],
          ← Real.sqrt_mul (by positivity),
          show (c ^ 2 / 16) * ((4 * b) / c) = (1 / 4 : ℝ) * (b * c) by field_simp; ring,
          Real.sqrt_mul (by positivity), h4],
      show (c / 4) * ((4 * b) / c) = b by field_simp] at hmul
    exact hmul

end FalkBruch

end

end QuantumSpin
