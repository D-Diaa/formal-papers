module

public import PaperLib.Optimization.Control.ZeroOrderHold

import PaperLib.Optimization.Control.Controllability.Steering
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Van Loan Block-Triangular Matrix Exponentials and Sampled Process Noise Gramians

This module formalizes Van Loan's block upper-triangular matrix-exponential integral representation
(C. F. Van Loan, *IEEE Transactions on Automatic Control* 23(3), 395–404, 1978) and the
sampled-data process-noise covariance Gramian for continuous-time linear time-invariant stochastic
systems over $\mathbb{R}$:

1. **Van Loan generator, powers, and coupled block differential equations**:
   `PaperLib.Matrix.vanLoanGenerator` $G_{\mathrm{VL}}(A, S) = \begin{bmatrix} -A & S \\ 0 &
   A^\top \end{bmatrix} \in M_{n \oplus n}(\mathbb{R})$, explicit block upper-triangular matrix
   powers `PaperLib.Matrix.vanLoanGenerator_pow`, `PaperLib.Matrix.vanLoanExp`
   $\Phi_{\mathrm{VL}}(A, S, h) = \exp(h\,G_{\mathrm{VL}}(A, S))$, and the four coupled block
   ordinary differential equations `PaperLib.Matrix.hasDerivAt_vanLoanExp_toBlocks₁₁`,
   `PaperLib.Matrix.hasDerivAt_vanLoanExp_toBlocks₁₂`,
   `PaperLib.Matrix.hasDerivAt_vanLoanExp_toBlocks₂₁`, and
   `PaperLib.Matrix.hasDerivAt_vanLoanExp_toBlocks₂₂`.
2. **Van Loan's block-exponential integral theorem**: vanishing lower-left block
   `PaperLib.Matrix.vanLoanExp_toBlocks₂₁`, diagonal exponential blocks
   `PaperLib.Matrix.vanLoanExp_toBlocks₁₁` and `PaperLib.Matrix.vanLoanExp_toBlocks₂₂` (with
   `PaperLib.Matrix.transpose_vanLoanExp_toBlocks₂₂`), and the exact Bochner interval-integral
   identity `PaperLib.Matrix.transpose_vanLoanExp_toBlocks₂₂_mul_toBlocks₁₂` equating
   $\Phi_{22}(h)^\top \Phi_{12}(h)$ with $\int_0^h \exp(t A)\,S\,\exp(t A)^\top\,dt$.
3. **Sampled-data process-noise covariance Gramian**: `PaperLib.Dynamics.sampledProcessCov`
   $R_{ww}(A, B, h) = \int_0^h \exp(t A)\,B B^\top\,\exp(t A)^\top\,dt$, the Van Loan block
   formula `PaperLib.Dynamics.sampledProcessCov_eq_vanLoanExp`, step-size derivative
   `PaperLib.Dynamics.hasDerivAt_sampledProcessCov`, strict trace monotonicity
   `PaperLib.Dynamics.strictMono_trace_sampledProcessCov` and step-size injectivity for
   $B \neq 0$, unconditional symmetry `PaperLib.Dynamics.isSymm_sampledProcessCov`, positive
   semidefiniteness `PaperLib.Dynamics.posSemidef_sampledProcessCov` for $h \ge 0$, and the Kalman
   controllability characterization `PaperLib.Dynamics.posDef_sampledProcessCov_of_isControllable`
   and `PaperLib.Dynamics.isControllable_iff_posDef_sampledProcessCov` for $h > 0$.

## Main declarations

- `PaperLib.Matrix.vanLoanGenerator`, `PaperLib.Matrix.vanLoanGenerator_def`,
  `PaperLib.Matrix.vanLoanGenerator_pow`, `PaperLib.Matrix.vanLoanExp`,
  `PaperLib.Matrix.vanLoanExp_def`, `PaperLib.Matrix.vanLoanExp_zero`,
  `PaperLib.Matrix.hasDerivAt_vanLoanExp`.
- `PaperLib.Matrix.vanLoanExp_toBlocks₂₁`, `PaperLib.Matrix.vanLoanExp_toBlocks₁₁`,
  `PaperLib.Matrix.vanLoanExp_toBlocks₂₂`, `PaperLib.Matrix.transpose_vanLoanExp_toBlocks₂₂`,
  `PaperLib.Matrix.transpose_vanLoanExp_toBlocks₂₂_mul_toBlocks₁₂`,
  `PaperLib.Matrix.vanLoanExp_toBlocks₁₂`.
- `PaperLib.Dynamics.sampledProcessCov`, `PaperLib.Dynamics.sampledProcessCov_def`,
  `PaperLib.Dynamics.sampledProcessCov_zero`, `PaperLib.Dynamics.sampledProcessCov_zero_right`,
  `PaperLib.Dynamics.sampledProcessCov_eq_vanLoanExp`,
  `PaperLib.Dynamics.sampledProcessCov_eq_weightedControllabilityGramian`.
- `PaperLib.Dynamics.hasDerivAt_sampledProcessCov`,
  `PaperLib.Dynamics.strictMono_trace_sampledProcessCov`,
  `PaperLib.Dynamics.sampledProcessCov_ne_of_ne`,
  `PaperLib.Dynamics.vanLoanExp_one_ne_sampledProcessCov_of_ne_one`,
  `PaperLib.Dynamics.isSymm_sampledProcessCov`,
  `PaperLib.Dynamics.dotProduct_sampledProcessCov_mulVec`,
  `PaperLib.Dynamics.posSemidef_sampledProcessCov`,
  `PaperLib.Dynamics.posDef_sampledProcessCov_of_isControllable`,
  `PaperLib.Dynamics.isControllable_of_posDef_sampledProcessCov`,
  `PaperLib.Dynamics.isControllable_iff_posDef_sampledProcessCov`,
  `PaperLib.Dynamics.isUnit_sampledProcessCov_of_isControllable`.

## References

* C. F. Van Loan, "Computing integrals involving the matrix exponential," *IEEE Transactions on
  Automatic Control*, vol. 23, no. 3, pp. 395–404, 1978, doi:10.1109/TAC.1978.1101743.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.Matrix

/-! ### 1. Van Loan block upper-triangular generator and power structure -/

section VanLoanGenerator

variable {n : Type*}

/-- Block upper-triangular Van Loan generator matrix
$G_{\mathrm{VL}}(A, S) = \begin{bmatrix} -A & S \\ 0 & A^\top \end{bmatrix}
\in M_{n \oplus n}(\mathbb{R})$ associated with $A, S \in M_n(\mathbb{R})$. -/
def vanLoanGenerator (A S : _root_.Matrix n n ℝ) : _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  _root_.Matrix.fromBlocks (-A) S 0 Aᵀ

/-- Definitional block construction of `PaperLib.Matrix.vanLoanGenerator`. -/
theorem vanLoanGenerator_def (A S : _root_.Matrix n n ℝ) :
    vanLoanGenerator A S = _root_.Matrix.fromBlocks (-A) S 0 Aᵀ := by rfl

@[simp, grind =]
lemma vanLoanGenerator_toBlocks₁₁ (A S : _root_.Matrix n n ℝ) :
    (vanLoanGenerator A S).toBlocks₁₁ = -A := by rfl

@[simp, grind =]
lemma vanLoanGenerator_toBlocks₁₂ (A S : _root_.Matrix n n ℝ) :
    (vanLoanGenerator A S).toBlocks₁₂ = S := by rfl

@[simp, grind =]
lemma vanLoanGenerator_toBlocks₂₁ (A S : _root_.Matrix n n ℝ) :
    (vanLoanGenerator A S).toBlocks₂₁ = 0 := by rfl

@[simp, grind =]
lemma vanLoanGenerator_toBlocks₂₂ (A S : _root_.Matrix n n ℝ) :
    (vanLoanGenerator A S).toBlocks₂₂ = Aᵀ := by rfl

@[simp, grind =]
lemma vanLoanGenerator_zero :
    vanLoanGenerator (0 : _root_.Matrix n n ℝ) 0 = 0 := by
  ext (i | i) (j | j) <;> simp [vanLoanGenerator]

end VanLoanGenerator

section VanLoanPowers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Explicit block upper-triangular formula for the $k$-th matrix power of
`PaperLib.Matrix.vanLoanGenerator`:
$G_{\mathrm{VL}}(A, S)^k = \begin{bmatrix} (-A)^k & \sum_{j=0}^{k-1} (-A)^{k-1-j} S (A^\top)^j \\
0 & (A^\top)^k \end{bmatrix}$. -/
theorem vanLoanGenerator_pow (A S : _root_.Matrix n n ℝ) (k : ℕ) :
    vanLoanGenerator A S ^ k =
      _root_.Matrix.fromBlocks ((-A) ^ k)
        (∑ j ∈ Finset.range k, (-A) ^ (k - 1 - j) * S * (Aᵀ) ^ j)
        0 ((Aᵀ) ^ k) := by
  induction k with
  | zero =>
    simp [_root_.Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ', ih, vanLoanGenerator_def, _root_.Matrix.fromBlocks_multiply]
    simp only [_root_.Matrix.mul_zero, add_zero, _root_.Matrix.zero_mul, zero_add, ← pow_succ']
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, _root_.Matrix.one_mul,
      _root_.Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : k - j = k - 1 - j + 1 := by omega
    rw [hexp, pow_succ']
    simp only [_root_.Matrix.mul_assoc]

@[simp, grind =]
lemma vanLoanGenerator_pow_toBlocks₁₁ (A S : _root_.Matrix n n ℝ) (k : ℕ) :
    (vanLoanGenerator A S ^ k).toBlocks₁₁ = (-A) ^ k := by
  rw [vanLoanGenerator_pow, _root_.Matrix.toBlocks_fromBlocks₁₁]

@[simp, grind =]
lemma vanLoanGenerator_pow_toBlocks₁₂ (A S : _root_.Matrix n n ℝ) (k : ℕ) :
    (vanLoanGenerator A S ^ k).toBlocks₁₂ =
      ∑ j ∈ Finset.range k, (-A) ^ (k - 1 - j) * S * (Aᵀ) ^ j := by
  rw [vanLoanGenerator_pow, _root_.Matrix.toBlocks_fromBlocks₁₂]

@[simp, grind =]
lemma vanLoanGenerator_pow_toBlocks₂₁ (A S : _root_.Matrix n n ℝ) (k : ℕ) :
    (vanLoanGenerator A S ^ k).toBlocks₂₁ = 0 := by
  rw [vanLoanGenerator_pow, _root_.Matrix.toBlocks_fromBlocks₂₁]

@[simp, grind =]
lemma vanLoanGenerator_pow_toBlocks₂₂ (A S : _root_.Matrix n n ℝ) (k : ℕ) :
    (vanLoanGenerator A S ^ k).toBlocks₂₂ = (Aᵀ) ^ k := by
  rw [vanLoanGenerator_pow, _root_.Matrix.toBlocks_fromBlocks₂₂]

end VanLoanPowers

/-! ### 2. Van Loan block matrix exponential and Van Loan's integral theorem -/

section VanLoanExp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Van Loan block matrix exponential
$\Phi_{\mathrm{VL}}(A, S, h) = \exp\bigl(h\,G_{\mathrm{VL}}(A, S)\bigr)
\in M_{n \oplus n}(\mathbb{R})$. -/
noncomputable def vanLoanExp (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  NormedSpace.exp (h • vanLoanGenerator A S)

/-- Definitional matrix-exponential formula for `PaperLib.Matrix.vanLoanExp`. -/
theorem vanLoanExp_def (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    vanLoanExp A S h = NormedSpace.exp (h • vanLoanGenerator A S) := by rfl

/-- At step size $h = 0$, `PaperLib.Matrix.vanLoanExp A S 0` equals the identity matrix
$I_{n \oplus n}$. -/
@[simp, grind =]
lemma vanLoanExp_zero (A S : _root_.Matrix n n ℝ) :
    vanLoanExp A S 0 = 1 := by
  simp [vanLoanExp]

omit [DecidableEq n] in
private noncomputable def toBlocks₁₁CLM :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →L[ℝ] _root_.Matrix n n ℝ :=
  ({ toFun := _root_.Matrix.toBlocks₁₁
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] _root_.Matrix n n ℝ).toContinuousLinearMap

omit [DecidableEq n] in
private noncomputable def toBlocks₁₂CLM :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →L[ℝ] _root_.Matrix n n ℝ :=
  ({ toFun := _root_.Matrix.toBlocks₁₂
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] _root_.Matrix n n ℝ).toContinuousLinearMap

omit [DecidableEq n] in
private noncomputable def toBlocks₂₁CLM :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →L[ℝ] _root_.Matrix n n ℝ :=
  ({ toFun := _root_.Matrix.toBlocks₂₁
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] _root_.Matrix n n ℝ).toContinuousLinearMap

omit [DecidableEq n] in
private noncomputable def toBlocks₂₂CLM :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →L[ℝ] _root_.Matrix n n ℝ :=
  ({ toFun := _root_.Matrix.toBlocks₂₂
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] _root_.Matrix n n ℝ).toContinuousLinearMap

omit [DecidableEq n] in
private lemma vanLoanGenerator_mul_eq_fromBlocks (A S : _root_.Matrix n n ℝ)
    (M : _root_.Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    vanLoanGenerator A S * M =
      _root_.Matrix.fromBlocks
        (-A * M.toBlocks₁₁ + S * M.toBlocks₂₁)
        (-A * M.toBlocks₁₂ + S * M.toBlocks₂₂)
        (Aᵀ * M.toBlocks₂₁)
        (Aᵀ * M.toBlocks₂₂) := by
  conv_lhs => rw [← _root_.Matrix.fromBlocks_toBlocks M]
  rw [vanLoanGenerator_def, _root_.Matrix.fromBlocks_multiply]
  simp

/-- Matrix ordinary differential equation for `PaperLib.Matrix.vanLoanExp`:
$\frac{d}{dt} \Phi_{\mathrm{VL}}(A, S, t) = G_{\mathrm{VL}}(A, S)\,\Phi_{\mathrm{VL}}(A, S, t)$. -/
theorem hasDerivAt_vanLoanExp (A S : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (vanLoanExp A S) (vanLoanGenerator A S * vanLoanExp A S t) t := by
  let _ : NormedAlgebra ℚ (_root_.Matrix (n ⊕ n) (n ⊕ n) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' (vanLoanGenerator A S) t

/-- Differential equation for the upper-left $(1, 1)$ block of `PaperLib.Matrix.vanLoanExp`:
$\dot{\Phi}_{11}(t) = -A\,\Phi_{11}(t) + S\,\Phi_{21}(t)$. -/
theorem hasDerivAt_vanLoanExp_toBlocks₁₁ (A S : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₁₁)
      (-A * (vanLoanExp A S t).toBlocks₁₁ + S * (vanLoanExp A S t).toBlocks₂₁) t := by
  have hd := toBlocks₁₁CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vanLoanExp A S t)
  change HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₁₁)
    (vanLoanGenerator A S * vanLoanExp A S t).toBlocks₁₁ t at hd
  rwa [vanLoanGenerator_mul_eq_fromBlocks, _root_.Matrix.toBlocks_fromBlocks₁₁] at hd

/-- Differential equation for the upper-right $(1, 2)$ block of `PaperLib.Matrix.vanLoanExp`:
$\dot{\Phi}_{12}(t) = -A\,\Phi_{12}(t) + S\,\Phi_{22}(t)$. -/
theorem hasDerivAt_vanLoanExp_toBlocks₁₂ (A S : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₁₂)
      (-A * (vanLoanExp A S t).toBlocks₁₂ + S * (vanLoanExp A S t).toBlocks₂₂) t := by
  have hd := toBlocks₁₂CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vanLoanExp A S t)
  change HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₁₂)
    (vanLoanGenerator A S * vanLoanExp A S t).toBlocks₁₂ t at hd
  rwa [vanLoanGenerator_mul_eq_fromBlocks, _root_.Matrix.toBlocks_fromBlocks₁₂] at hd

/-- Differential equation for the lower-left $(2, 1)$ block of `PaperLib.Matrix.vanLoanExp`:
$\dot{\Phi}_{21}(t) = A^\top \Phi_{21}(t)$. -/
theorem hasDerivAt_vanLoanExp_toBlocks₂₁ (A S : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₂₁)
      (Aᵀ * (vanLoanExp A S t).toBlocks₂₁) t := by
  have hd := toBlocks₂₁CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vanLoanExp A S t)
  change HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₂₁)
    (vanLoanGenerator A S * vanLoanExp A S t).toBlocks₂₁ t at hd
  rwa [vanLoanGenerator_mul_eq_fromBlocks, _root_.Matrix.toBlocks_fromBlocks₂₁] at hd

/-- Differential equation for the lower-right $(2, 2)$ block of `PaperLib.Matrix.vanLoanExp`:
$\dot{\Phi}_{22}(t) = A^\top \Phi_{22}(t)$. -/
theorem hasDerivAt_vanLoanExp_toBlocks₂₂ (A S : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₂₂)
      (Aᵀ * (vanLoanExp A S t).toBlocks₂₂) t := by
  have hd := toBlocks₂₂CLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_vanLoanExp A S t)
  change HasDerivAt (fun s ↦ (vanLoanExp A S s).toBlocks₂₂)
    (vanLoanGenerator A S * vanLoanExp A S t).toBlocks₂₂ t at hd
  rwa [vanLoanGenerator_mul_eq_fromBlocks, _root_.Matrix.toBlocks_fromBlocks₂₂] at hd

private lemma hasDerivAt_exp_smul_right_aux (M : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M)) (NormedSpace.exp (t • M) * M) t := by
  let _ : NormedAlgebra ℚ (_root_.Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const M t

private lemma hasDerivAt_exp_neg_smul_right_aux (M : _root_.Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • M))
      (-(NormedSpace.exp ((-t) • M) * M)) t := by
  have hd := (hasDerivAt_exp_smul_right_aux M (-t)).scomp t (hasDerivAt_neg t)
  simpa only [Function.comp_def, neg_one_smul] using hd

private lemma exp_smul_mul_exp_neg_smul_aux (M : _root_.Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
  have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left t).smul_right (-t)
  rw [← _root_.Matrix.exp_add_of_commute (t • M) ((-t) • M) hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

omit [Fintype n] [DecidableEq n] in
private lemma eq_of_hasDerivAt_zero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (h : ℝ) :
    f h = f 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := h) (fun t _ ↦ hf t) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Lower-left block of `PaperLib.Matrix.vanLoanExp`: $\Phi_{21}(h) = 0$ for all
$h \in \mathbb{R}$. -/
@[simp, grind =]
theorem vanLoanExp_toBlocks₂₁ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₂₁ = 0 := by
  let F : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp ((-t) • Aᵀ) * (vanLoanExp A S t).toBlocks₂₁
  have hF0 : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hd := (hasDerivAt_exp_neg_smul_right_aux Aᵀ t).mul
      (hasDerivAt_vanLoanExp_toBlocks₂₁ A S t)
    refine hd.congr_deriv ?_
    rw [_root_.Matrix.neg_mul, _root_.Matrix.mul_assoc, neg_add_cancel]
  have hFh : F h = 0 := by
    rw [eq_of_hasDerivAt_zero_aux hF0 h]
    simp [F, ← _root_.Matrix.fromBlocks_one]
  calc
    (vanLoanExp A S h).toBlocks₂₁
        = 1 * (vanLoanExp A S h).toBlocks₂₁ := (_root_.Matrix.one_mul _).symm
    _ = (NormedSpace.exp (h • Aᵀ) * NormedSpace.exp ((-h) • Aᵀ)) *
          (vanLoanExp A S h).toBlocks₂₁ := by rw [exp_smul_mul_exp_neg_smul_aux]
    _ = NormedSpace.exp (h • Aᵀ) * F h := _root_.Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hFh, _root_.Matrix.mul_zero]

/-- Upper-left block of `PaperLib.Matrix.vanLoanExp`: $\Phi_{11}(h) = \exp(-h A)$ for all
$h \in \mathbb{R}$. -/
@[simp, grind =]
theorem vanLoanExp_toBlocks₁₁ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₁₁ = NormedSpace.exp ((-h) • A) := by
  let F : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * (vanLoanExp A S t).toBlocks₁₁
  have hF0 : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hd1 := hasDerivAt_vanLoanExp_toBlocks₁₁ A S t
    rw [vanLoanExp_toBlocks₂₁, _root_.Matrix.mul_zero, add_zero] at hd1
    have hd := (hasDerivAt_exp_smul_right_aux A t).mul hd1
    refine hd.congr_deriv ?_
    rw [_root_.Matrix.neg_mul, _root_.Matrix.mul_neg, _root_.Matrix.mul_assoc, add_neg_cancel]
  have hFh : F h = 1 := by
    rw [eq_of_hasDerivAt_zero_aux hF0 h]
    simp [F, ← _root_.Matrix.fromBlocks_one]
  calc
    (vanLoanExp A S h).toBlocks₁₁
        = 1 * (vanLoanExp A S h).toBlocks₁₁ := (_root_.Matrix.one_mul _).symm
    _ = (NormedSpace.exp ((-h) • A) * NormedSpace.exp (h • A)) *
          (vanLoanExp A S h).toBlocks₁₁ := by
          simpa using congrArg (· * (vanLoanExp A S h).toBlocks₁₁)
            (exp_smul_mul_exp_neg_smul_aux A (-h)).symm
    _ = NormedSpace.exp ((-h) • A) * F h := _root_.Matrix.mul_assoc _ _ _
    _ = NormedSpace.exp ((-h) • A) := by rw [hFh, _root_.Matrix.mul_one]

/-- Lower-right block of `PaperLib.Matrix.vanLoanExp`: $\Phi_{22}(h) = \exp(h A^\top)$ for all
$h \in \mathbb{R}$. -/
@[simp, grind =]
theorem vanLoanExp_toBlocks₂₂ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₂₂ = NormedSpace.exp (h • Aᵀ) := by
  let F : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp ((-t) • Aᵀ) * (vanLoanExp A S t).toBlocks₂₂
  have hF0 : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hd := (hasDerivAt_exp_neg_smul_right_aux Aᵀ t).mul
      (hasDerivAt_vanLoanExp_toBlocks₂₂ A S t)
    refine hd.congr_deriv ?_
    rw [_root_.Matrix.neg_mul, _root_.Matrix.mul_assoc, neg_add_cancel]
  have hFh : F h = 1 := by
    rw [eq_of_hasDerivAt_zero_aux hF0 h]
    simp [F, ← _root_.Matrix.fromBlocks_one]
  calc
    (vanLoanExp A S h).toBlocks₂₂
        = 1 * (vanLoanExp A S h).toBlocks₂₂ := (_root_.Matrix.one_mul _).symm
    _ = (NormedSpace.exp (h • Aᵀ) * NormedSpace.exp ((-h) • Aᵀ)) *
          (vanLoanExp A S h).toBlocks₂₂ := by rw [exp_smul_mul_exp_neg_smul_aux]
    _ = NormedSpace.exp (h • Aᵀ) * F h := _root_.Matrix.mul_assoc _ _ _
    _ = NormedSpace.exp (h • Aᵀ) := by rw [hFh, _root_.Matrix.mul_one]

/-- Transpose of the lower-right block of `PaperLib.Matrix.vanLoanExp`:
$\Phi_{22}(h)^\top = \exp(h A)$ for all $h \in \mathbb{R}$. -/
theorem transpose_vanLoanExp_toBlocks₂₂ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₂₂ᵀ = NormedSpace.exp (h • A) := by
  rw [vanLoanExp_toBlocks₂₂, ← _root_.Matrix.exp_transpose, _root_.Matrix.transpose_smul,
    _root_.Matrix.transpose_transpose]

/-- Connection between the upper-left block of `PaperLib.Matrix.vanLoanExp` and
`Dynamics.zohStateMat`: $\Phi_{11}(h) = \Phi_{\mathrm{ZOH}}(A, -h)$. -/
theorem vanLoanExp_toBlocks₁₁_eq_zohStateMat (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₁₁ = Dynamics.zohStateMat A (-h) := by
  rw [vanLoanExp_toBlocks₁₁, Dynamics.zohStateMat_def]

/-- Connection between $\Phi_{22}(h)^\top$ and `Dynamics.zohStateMat`:
$\Phi_{22}(h)^\top = \Phi_{\mathrm{ZOH}}(A, h)$. -/
theorem transpose_vanLoanExp_toBlocks₂₂_eq_zohStateMat (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₂₂ᵀ = Dynamics.zohStateMat A h := by
  rw [transpose_vanLoanExp_toBlocks₂₂, Dynamics.zohStateMat_def]

/-- **Van Loan's block-exponential integral theorem** (Van Loan, 1978): for all
$A, S \in M_n(\mathbb{R})$ and $h \in \mathbb{R}$,
$\Phi_{22}(h)^\top \Phi_{12}(h) = \int_0^h \exp(t A)\,S\,\exp(t A)^\top\,dt$. -/
theorem transpose_vanLoanExp_toBlocks₂₂_mul_toBlocks₁₂ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₂₂ᵀ * (vanLoanExp A S h).toBlocks₁₂ =
      ∫ t in (0 : ℝ)..h, NormedSpace.exp (t • A) * S * (NormedSpace.exp (t • A))ᵀ := by
  let F : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * (vanLoanExp A S t).toBlocks₁₂
  let g : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * S * (NormedSpace.exp (t • A))ᵀ
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g t) t := fun t ↦ by
    have hd := (hasDerivAt_exp_smul_right_aux A t).mul
      (hasDerivAt_vanLoanExp_toBlocks₁₂ A S t)
    refine hd.congr_deriv ?_
    dsimp only [g]
    rw [vanLoanExp_toBlocks₂₂, _root_.Matrix.mul_add, _root_.Matrix.neg_mul,
      _root_.Matrix.mul_neg, ← _root_.Matrix.mul_assoc (NormedSpace.exp (t • A)) A,
      add_neg_cancel_left, ← _root_.Matrix.mul_assoc, ← _root_.Matrix.transpose_smul,
      _root_.Matrix.exp_transpose]
  have hcont_exp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_right_aux A t).continuousAt
  have hcont_expT : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ := by
    have heq : (fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ) =
        fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) := by
      funext t
      rw [← _root_.Matrix.exp_transpose, _root_.Matrix.transpose_smul]
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_right_aux Aᵀ t).continuousAt
  have hg_int : IntervalIntegrable g volume 0 h :=
    ((hcont_exp.mul continuous_const).mul hcont_expT).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := h) (fun t _ ↦ hF_deriv t) hg_int
  have hF0 : F 0 = 0 := by simp [F, ← _root_.Matrix.fromBlocks_one]
  rw [hftc, hF0, sub_zero]
  dsimp only [F]
  rw [transpose_vanLoanExp_toBlocks₂₂]

/-- Explicit integral formula for the upper-right $(1, 2)$ block of `PaperLib.Matrix.vanLoanExp`:
$\Phi_{12}(h) = \exp(-h A) \int_0^h \exp(t A)\,S\,\exp(t A)^\top\,dt$. -/
theorem vanLoanExp_toBlocks₁₂ (A S : _root_.Matrix n n ℝ) (h : ℝ) :
    (vanLoanExp A S h).toBlocks₁₂ =
      NormedSpace.exp ((-h) • A) *
        ∫ t in (0 : ℝ)..h, NormedSpace.exp (t • A) * S * (NormedSpace.exp (t • A))ᵀ := by
  rw [← transpose_vanLoanExp_toBlocks₂₂_mul_toBlocks₁₂, transpose_vanLoanExp_toBlocks₂₂,
    ← _root_.Matrix.mul_assoc]
  have hinv : NormedSpace.exp ((-h) • A) * NormedSpace.exp (h • A) = 1 := by
    simpa using exp_smul_mul_exp_neg_smul_aux A (-h)
  rw [hinv, _root_.Matrix.one_mul]

end VanLoanExp

end PaperLib.Matrix

namespace PaperLib.Dynamics

/-! ### 3. Sampled-data process-noise covariance Gramian -/

section SampledProcessCov

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Sampled-data process-noise covariance Gramian
$R_{ww}(A, B, h) = \int_0^h \exp(t A)\,B B^\top\,\exp(t A)^\top\,dt \in M_n(\mathbb{R})$
for continuous-time state matrix $A \in M_n(\mathbb{R})$, noise-input matrix
$B \in M_{n \times m}(\mathbb{R})$, and sampling step $h \in \mathbb{R}$. -/
noncomputable def sampledProcessCov (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) (h : ℝ) :
    _root_.Matrix n n ℝ :=
  ∫ t in (0 : ℝ)..h, NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ

/-- Definitional Bochner interval-integral formula for `PaperLib.Dynamics.sampledProcessCov`. -/
theorem sampledProcessCov_def (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) (h : ℝ) :
    sampledProcessCov A B h =
      ∫ t in (0 : ℝ)..h, NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ := by
  rfl

/-- At sampling step $h = 0$, `PaperLib.Dynamics.sampledProcessCov` vanishes. -/
@[simp, grind =]
lemma sampledProcessCov_zero (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) :
    sampledProcessCov A B 0 = 0 := by
  simp [sampledProcessCov]

/-- Under zero noise-input matrix $B = 0$, `PaperLib.Dynamics.sampledProcessCov` vanishes. -/
@[simp, grind =]
lemma sampledProcessCov_zero_right (A : _root_.Matrix n n ℝ) (h : ℝ) :
    sampledProcessCov A (0 : _root_.Matrix n m ℝ) h = 0 := by
  simp [sampledProcessCov]

/-- **Van Loan matrix-exponential representation of `PaperLib.Dynamics.sampledProcessCov`**:
$R_{ww}(A, B, h) = \Phi_{22}(h)^\top \Phi_{12}(h)$ where
$\Phi_{\mathrm{VL}}(A, B B^\top, h) = \exp(h\,G_{\mathrm{VL}}(A, B B^\top))$. -/
theorem sampledProcessCov_eq_vanLoanExp (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ)
    (h : ℝ) :
    sampledProcessCov A B h =
      (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) h).toBlocks₂₂ᵀ *
        (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) h).toBlocks₁₂ :=
  (PaperLib.Matrix.transpose_vanLoanExp_toBlocks₂₂_mul_toBlocks₁₂ A (B * Bᵀ) h).symm

/-- Bridge equating `PaperLib.Dynamics.sampledProcessCov A B h` to the unit-weight continuous-time
controllability Gramian `Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) (-h) 0` via the
time-reversal substitution $t = -s$. -/
theorem sampledProcessCov_eq_weightedControllabilityGramian (A : _root_.Matrix n n ℝ)
    (B : _root_.Matrix n m ℝ) (h : ℝ) :
    sampledProcessCov A B h =
      _root_.Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) (-h) 0 := by
  rw [_root_.Matrix.weightedControllabilityGramian_def, sampledProcessCov_def]
  have hneg := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ)
    (a := -h) (b := 0)
  rw [neg_zero, neg_neg] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [one_smul, _root_.Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) B Bᵀ,
    ← _root_.Matrix.exp_transpose, _root_.Matrix.transpose_smul]

private lemma continuous_sampledProcessCovIntegrand (A : _root_.Matrix n n ℝ)
    (B : _root_.Matrix n m ℝ) :
    Continuous fun t : ℝ ↦
      NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ := by
  have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    (_root_.Dynamics.continuous_zohStateMat A).congr fun t ↦ _root_.Dynamics.zohStateMat_def A t
  have h2 : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ :=
    (_root_.Dynamics.continuous_zohStateMat Aᵀ).congr fun t ↦ by
      rw [_root_.Dynamics.zohStateMat_def, ← _root_.Matrix.exp_transpose,
        _root_.Matrix.transpose_smul]
  exact (h1.mul continuous_const).mul h2

/-- Step-size derivative of `PaperLib.Dynamics.sampledProcessCov`:
$\frac{d}{dh} R_{ww}(A, B, h) = \exp(h A)\,B B^\top\,\exp(h A)^\top$ for all $h \in \mathbb{R}$. -/
theorem hasDerivAt_sampledProcessCov (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ)
    (h : ℝ) :
    HasDerivAt (sampledProcessCov A B)
      (NormedSpace.exp (h • A) * (B * Bᵀ) * (NormedSpace.exp (h • A))ᵀ) h := by
  have hcont := continuous_sampledProcessCovIntegrand A B
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 h)
    (hcont.stronglyMeasurableAtFilter volume (nhds h)) hcont.continuousAt

/-- Whenever $B \neq 0$, the trace $h \mapsto \mathrm{tr}(R_{ww}(A, B, h))$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_trace_sampledProcessCov {A : _root_.Matrix n n ℝ} {B : _root_.Matrix n m ℝ}
    (hB : B ≠ 0) :
    StrictMono fun h : ℝ ↦ (sampledProcessCov A B h).trace := by
  let trCLM : _root_.Matrix n n ℝ →L[ℝ] ℝ :=
    (_root_.Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  let g : ℝ → _root_.Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ
  let φ : ℝ → ℝ := fun t ↦ (g t).trace
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (sampledProcessCov A B s).trace) (φ t) t :=
    fun t ↦ trCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sampledProcessCov A B t)
  have hφ_cont : Continuous φ := trCLM.continuous.comp (continuous_sampledProcessCovIntegrand A B)
  have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ by
    let M : _root_.Matrix n m ℝ := NormedSpace.exp (t • A) * B
    have hM_ne : M ≠ 0 := by
      intro hM0
      apply hB
      calc
        B = 1 * B := (_root_.Matrix.one_mul B).symm
        _ = (_root_.Dynamics.zohStateMat A (-t) * _root_.Dynamics.zohStateMat A t) * B := by
            rw [_root_.Dynamics.zohStateMat_neg_mul]
        _ = _root_.Dynamics.zohStateMat A (-t) * M := by
            rw [_root_.Matrix.mul_assoc, _root_.Dynamics.zohStateMat_def A t]
        _ = 0 := by rw [hM0, _root_.Matrix.mul_zero]
    have hex : ∃ (i : n) (j : m), M i j ≠ 0 := by
      by_contra! hall
      exact hM_ne (_root_.Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have htr_eq : φ t = ∑ i : n, ∑ j : m, (M i j) ^ 2 := by
      have hgM : g t = M * Mᵀ := by
        dsimp only [g, M]
        rw [_root_.Matrix.transpose_mul, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
          _root_.Matrix.mul_assoc]
      rw [show φ t = (g t).trace from rfl, hgM, _root_.Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [_root_.Matrix.diag_apply, _root_.Matrix.mul_apply,
        _root_.Matrix.transpose_apply, sq]
    rw [htr_eq]
    have hpos₀ : 0 < (M i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij₀
    have hle_j : (M i₀ j₀) ^ 2 ≤ ∑ j : m, (M i₀ j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i₀ j)) (Finset.mem_univ j₀)
    have hle_i : (∑ j : m, (M i₀ j) ^ 2) ≤ ∑ i : n, ∑ j : m, (M i j) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
        (Finset.mem_univ i₀)
    exact hpos₀.trans_le (hle_j.trans hle_i)
  intro h₁ h₂ hlt
  have hne_Icc : (Set.Icc h₁ h₂).Nonempty := ⟨h₁, le_refl h₁, hlt.le⟩
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hφ_cont.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := h₁) (b := h₂) (fun t _ ↦ hderiv t) (hφ_cont.intervalIntegrable h₁ h₂)
  have hmono : (∫ _ in h₁..h₂, φ t₀) ≤ ∫ t in h₁..h₂, φ t :=
    intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
      (hφ_cont.intervalIntegrable h₁ h₂) fun t ht ↦ hmin ht
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
  have hpos_prod : 0 < (h₂ - h₁) * φ t₀ := mul_pos (sub_pos.mpr hlt) (hφ_pos t₀)
  linarith

/-- Whenever $B \neq 0$, `PaperLib.Dynamics.sampledProcessCov A B` is injective in the step size
$h$: distinct step sizes $h_1 \neq h_2$ produce distinct covariance matrices. -/
theorem sampledProcessCov_ne_of_ne {A : _root_.Matrix n n ℝ} {B : _root_.Matrix n m ℝ}
    {h₁ h₂ : ℝ} (hB : B ≠ 0) (hne : h₁ ≠ h₂) :
    sampledProcessCov A B h₁ ≠ sampledProcessCov A B h₂ :=
  fun heq ↦ (strictMono_trace_sampledProcessCov hB).injective.ne hne
    (congrArg _root_.Matrix.trace heq)

/-- **Step-factor sharpness for the Van Loan formula**: for every $A \in M_n(\mathbb{R})$, nonzero
$B \in M_{n \times m}(\mathbb{R})$, and step size $h \neq 1$, evaluating the unscaled matrix
exponential $\Phi_{\mathrm{VL}}(A, B B^\top, 1) = \exp(G_{\mathrm{VL}}(A, B B^\top))$ fails to
equal `PaperLib.Dynamics.sampledProcessCov A B h`. -/
theorem vanLoanExp_one_ne_sampledProcessCov_of_ne_one {A : _root_.Matrix n n ℝ}
    {B : _root_.Matrix n m ℝ} {h : ℝ} (hB : B ≠ 0) (hh : h ≠ 1) :
    (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₂₂ᵀ *
        (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₁₂ ≠
      sampledProcessCov A B h := by
  rw [← sampledProcessCov_eq_vanLoanExp]
  exact sampledProcessCov_ne_of_ne hB hh.symm

/-- Transposing `PaperLib.Dynamics.sampledProcessCov A B h` leaves it unchanged for every
$h \in \mathbb{R}$. -/
@[simp]
lemma transpose_sampledProcessCov (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) (h : ℝ) :
    (sampledProcessCov A B h)ᵀ = sampledProcessCov A B h := by
  rw [sampledProcessCov_eq_weightedControllabilityGramian,
    _root_.Matrix.transpose_weightedControllabilityGramian]

/-- Unconditional symmetry of `PaperLib.Dynamics.sampledProcessCov A B h` for all
$h \in \mathbb{R}$. -/
theorem isSymm_sampledProcessCov (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) (h : ℝ) :
    (sampledProcessCov A B h).IsSymm :=
  transpose_sampledProcessCov A B h

/-- Quadratic-form integral identity for `PaperLib.Dynamics.sampledProcessCov`:
$x \cdot (R_{ww}(A, B, h) x) = \int_0^h \|B^\top \exp(t A)^\top x\|_2^2\,dt$. -/
theorem dotProduct_sampledProcessCov_mulVec (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ)
    (h : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (sampledProcessCov A B h *ᵥ x) =
      ∫ t in (0 : ℝ)..h,
        (Bᵀ *ᵥ ((NormedSpace.exp (t • A))ᵀ *ᵥ x)) ⬝ᵥ
          (Bᵀ *ᵥ ((NormedSpace.exp (t • A))ᵀ *ᵥ x)) := by
  let q : _root_.Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
       map_add' := fun M₁ M₂ ↦ by rw [_root_.Matrix.add_mulVec, dotProduct_add]
       map_smul' := fun c M ↦ by simp [_root_.Matrix.smul_mulVec, dotProduct_smul] } :
      _root_.Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hint : IntervalIntegrable _ volume 0 h :=
    (continuous_sampledProcessCovIntegrand A B).intervalIntegrable 0 h
  have hcomm := q.intervalIntegral_comp_comm hint
  change q (sampledProcessCov A B h) = _
  rw [sampledProcessCov_def, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change x ⬝ᵥ ((NormedSpace.exp (t • A) * (B * Bᵀ) * (NormedSpace.exp (t • A))ᵀ) *ᵥ x) = _
  rw [← _root_.Matrix.mul_assoc (NormedSpace.exp (t • A)) B Bᵀ,
    _root_.Matrix.mul_assoc (NormedSpace.exp (t • A) * B) Bᵀ,
    ← _root_.Matrix.mulVec_mulVec, ← _root_.Matrix.dotProduct_transpose_mulVec, dotProduct_comm,
    _root_.Matrix.transpose_mul, ← _root_.Matrix.mulVec_mulVec]

/-- Positive semidefiniteness of `PaperLib.Dynamics.sampledProcessCov A B h` for every nonnegative
step size $h \ge 0$. -/
theorem posSemidef_sampledProcessCov (A : _root_.Matrix n n ℝ) (B : _root_.Matrix n m ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    (sampledProcessCov A B h).PosSemidef := by
  rw [sampledProcessCov_eq_weightedControllabilityGramian]
  exact _root_.Matrix.posSemidef_weightedControllabilityGramian A B (neg_nonpos.mpr hh)
    continuousOn_const fun _ _ ↦ zero_le_one

/-- Under Kalman controllability of $(A, B)$ and strictly positive sampling step $h > 0$,
`PaperLib.Dynamics.sampledProcessCov A B h` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_sampledProcessCov_of_isControllable {A : _root_.Matrix n n ℝ}
    {B : _root_.Matrix n m ℝ} {h : ℝ} (hctrl : _root_.Matrix.IsControllable A B) (hh : 0 < h) :
    (sampledProcessCov A B h).PosDef := by
  rw [sampledProcessCov_eq_weightedControllabilityGramian]
  exact _root_.Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl
    (neg_lt_zero.mpr hh) continuousOn_const (fun _ _ ↦ zero_le_one)
    ⟨-h / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩

/-- Conversely, positive definiteness of `PaperLib.Dynamics.sampledProcessCov A B h` for $h \ge 0$
implies Kalman controllability of $(A, B)$. -/
theorem isControllable_of_posDef_sampledProcessCov {A : _root_.Matrix n n ℝ}
    {B : _root_.Matrix n m ℝ} {h : ℝ} (hh : 0 ≤ h) (hpos : (sampledProcessCov A B h).PosDef) :
    _root_.Matrix.IsControllable A B := by
  rw [sampledProcessCov_eq_weightedControllabilityGramian] at hpos
  exact _root_.Matrix.isControllable_of_posDef_weightedControllabilityGramian
    (neg_nonpos.mpr hh) continuousOn_const hpos

/-- Full sampled-data Kalman controllability criterion: for $h > 0$, $(A, B)$ is Kalman
controllable if and only if `PaperLib.Dynamics.sampledProcessCov A B h` is positive definite. -/
theorem isControllable_iff_posDef_sampledProcessCov {A : _root_.Matrix n n ℝ}
    {B : _root_.Matrix n m ℝ} {h : ℝ} (hh : 0 < h) :
    _root_.Matrix.IsControllable A B ↔ (sampledProcessCov A B h).PosDef :=
  ⟨fun hctrl ↦ posDef_sampledProcessCov_of_isControllable hctrl hh,
    isControllable_of_posDef_sampledProcessCov hh.le⟩

/-- Under Kalman controllability of $(A, B)$ and $h > 0$,
`PaperLib.Dynamics.sampledProcessCov A B h` is invertible (`IsUnit`). -/
theorem isUnit_sampledProcessCov_of_isControllable {A : _root_.Matrix n n ℝ}
    {B : _root_.Matrix n m ℝ} {h : ℝ} (hctrl : _root_.Matrix.IsControllable A B) (hh : 0 < h) :
    IsUnit (sampledProcessCov A B h) :=
  (posDef_sampledProcessCov_of_isControllable hctrl hh).isUnit

end SampledProcessCov

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

private theorem witness_posDef_sampledProcessCov_fin2 :
    ∃ (A : _root_.Matrix (Fin 2) (Fin 2) ℝ) (B : _root_.Matrix (Fin 2) (Fin 1) ℝ),
      A ≠ 0 ∧ _root_.Matrix.IsControllable A B ∧
        (sampledProcessCov A B 1).PosDef ∧
        sampledProcessCov A B 1 =
          (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₂₂ᵀ *
            (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₁₂ := by
  refine ⟨_root_.Matrix.shiftMatrixFinTwo, _root_.Matrix.singleInputFinTwo, ?_,
    _root_.Matrix.isControllable_shiftMatrixFinTwo,
    posDef_sampledProcessCov_of_isControllable _root_.Matrix.isControllable_shiftMatrixFinTwo
      zero_lt_one,
    sampledProcessCov_eq_vanLoanExp _root_.Matrix.shiftMatrixFinTwo _root_.Matrix.singleInputFinTwo
      1⟩
  intro hzero
  have h01 : _root_.Matrix.shiftMatrixFinTwo 0 1 = 0 := by rw [hzero]; rfl
  simp at h01

private theorem witness_vanLoanExp_one_ne_sampledProcessCov :
    ∃ (A : _root_.Matrix (Fin 2) (Fin 2) ℝ) (B : _root_.Matrix (Fin 2) (Fin 1) ℝ) (h : ℝ),
      0 < h ∧ _root_.Matrix.IsControllable A B ∧
        (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₂₂ᵀ *
            (PaperLib.Matrix.vanLoanExp A (B * Bᵀ) 1).toBlocks₁₂ ≠
          sampledProcessCov A B h := by
  refine ⟨_root_.Matrix.shiftMatrixFinTwo, _root_.Matrix.singleInputFinTwo, 2, by norm_num,
    _root_.Matrix.isControllable_shiftMatrixFinTwo, ?_⟩
  have hB : _root_.Matrix.singleInputFinTwo ≠ 0 := by
    intro hzero
    have h10 : _root_.Matrix.singleInputFinTwo 1 0 = 0 := by rw [hzero]; rfl
    simp at h10
  exact vanLoanExp_one_ne_sampledProcessCov_of_ne_one hB (by norm_num)

end Witnesses

end PaperLib.Dynamics
