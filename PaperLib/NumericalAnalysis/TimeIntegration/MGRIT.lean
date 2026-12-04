module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Level Multigrid Reduction in Time (F-MGRIT)

Scalar interlevel discrepancy and contraction theory for exponential-Euler and
implicit-Euler temporal propagators, together with normed-space three-level affine full
approximation scheme (FAS) multigrid reduction in time with F-relaxation (F-MGRIT), coupled error
recursions, fixed-point consistency, exact finite-step grid termination, strict lower-triangular
nilpotency of the error-propagation operator, and abstract scalar modal one-step contraction.

## Main declarations

- `NumericalAnalysis.MGRIT.expEulerFactor`, `NumericalAnalysis.MGRIT.implEulerFactor`,
  `NumericalAnalysis.MGRIT.alpha`, `NumericalAnalysis.MGRIT.theta`,
  `NumericalAnalysis.MGRIT.contractionFactor`, `NumericalAnalysis.MGRIT.universalRate`,
  `NumericalAnalysis.MGRIT.initConst`: scalar exponential-Euler / implicit-Euler modal propagation
  factors, normalized interlevel discrepancies, universal contraction constant
  $q_\ast = 2 e^{-1} + e^{-2} < 1$, and initialization constant $C_{\mathrm{init}} = 4$.
- `NumericalAnalysis.MGRIT.alpha_le_min`, `NumericalAnalysis.MGRIT.theta_le_min`,
  `NumericalAnalysis.MGRIT.theta_le_alpha`,
  `NumericalAnalysis.MGRIT.contractionFactor_le_universalRate`,
  `NumericalAnalysis.MGRIT.contractionFactor_le_universalRate_mul_min`,
  `NumericalAnalysis.MGRIT.min_mul_min_pow_le`,
  `NumericalAnalysis.MGRIT.mul_exp_neg_two_mul_le`,
  `NumericalAnalysis.MGRIT.div_one_add_mul_sq_le`,
  `NumericalAnalysis.MGRIT.initKernelSum_le`: sharp uniform and frequency-dependent interlevel
  factor bounds, coarsening-robust exponent interpolation, noise-integrability bounds, and
  deterministic initialization kernel sum bound.
- `NumericalAnalysis.MGRIT.fineStep`, `NumericalAnalysis.MGRIT.midStep`,
  `NumericalAnalysis.MGRIT.coarseStep`, `NumericalAnalysis.MGRIT.tau1`,
  `NumericalAnalysis.MGRIT.psi1`, `NumericalAnalysis.MGRIT.comp1`,
  `NumericalAnalysis.MGRIT.restrict`, `NumericalAnalysis.MGRIT.prolong`,
  `NumericalAnalysis.MGRIT.tau2`, `NumericalAnalysis.MGRIT.coarseSolve`,
  `NumericalAnalysis.MGRIT.fRelax`, `NumericalAnalysis.MGRIT.outerStep`,
  `NumericalAnalysis.MGRIT.initSeq`, `NumericalAnalysis.MGRIT.iterate`,
  `NumericalAnalysis.MGRIT.refSeq`, `NumericalAnalysis.MGRIT.error`,
  `NumericalAnalysis.MGRIT.auxIterate`, `NumericalAnalysis.MGRIT.auxError`,
  `NumericalAnalysis.MGRIT.coarseDev`: general normed-space three-level affine F-MGRIT operators,
  iterates, reference trajectory, and coupled error sequences.
- `NumericalAnalysis.MGRIT.eq_refSeq_of_outerStep_eq`,
  `NumericalAnalysis.MGRIT.auxError_succ`, `NumericalAnalysis.MGRIT.coarseDev_succ`,
  `NumericalAnalysis.MGRIT.error_succ_block`, `NumericalAnalysis.MGRIT.error_succ_cpoint`,
  `NumericalAnalysis.MGRIT.error_eq_zero_of_le`,
  `NumericalAnalysis.MGRIT.iterate_eq_refSeq_of_le`,
  `NumericalAnalysis.MGRIT.errorStepSeq`, `NumericalAnalysis.MGRIT.errorOp`,
  `NumericalAnalysis.MGRIT.errorOp_apply_errorVec`,
  `NumericalAnalysis.MGRIT.errorOp_strictLowerTriangular`,
  `NumericalAnalysis.MGRIT.errorOp_pow_eq_zero`,
  `NumericalAnalysis.MGRIT.norm_le_of_scalar_coupled_recursions`,
  `NumericalAnalysis.MGRIT.errorOp_real_witness_ne_zero`,
  `NumericalAnalysis.MGRIT.errorOp_real_witness_sq_eq_zero`: FAS fixed-point consistency, coupled
  error recursions, finite termination, strict lower-triangular nilpotency of `errorOp`, modal
  contraction, and nontrivial sharpness witnesses on `ℝ`.
-/

@[expose] public section

namespace NumericalAnalysis.MGRIT

/-! ### Part 1: Scalar Exponential-Euler / Implicit-Euler Discrepancy & Contraction Theory -/

section ScalarFactors

/-- Scalar exponential-Euler amplification factor $e^{-z}$. -/
noncomputable def expEulerFactor (z : ℝ) : ℝ := Real.exp (-z)
lemma expEulerFactor_def (z : ℝ) : expEulerFactor z = Real.exp (-z) := rfl
@[simp, grind =] lemma expEulerFactor_zero : expEulerFactor 0 = 1 := by simp [expEulerFactor_def]

/-- Scalar implicit-Euler amplification factor $(1 + z)^{-1}$. -/
noncomputable def implEulerFactor (z : ℝ) : ℝ := (1 + z)⁻¹
lemma implEulerFactor_def (z : ℝ) : implEulerFactor z = (1 + z)⁻¹ := rfl
@[simp, grind =] lemma implEulerFactor_zero : implEulerFactor 0 = 1 := by simp [implEulerFactor_def]

/-- Normalized fine-to-intermediate propagator discrepancy
$\alpha(z) = \frac{(1 + z)^{-1} - e^{-z}}{1 - (1 + z)^{-1}}$. -/
noncomputable def alpha (z : ℝ) : ℝ :=
  (implEulerFactor z - expEulerFactor z) / (1 - implEulerFactor z)
lemma alpha_def (z : ℝ) :
    alpha z = (implEulerFactor z - expEulerFactor z) / (1 - implEulerFactor z) := rfl

/-- Normalized intermediate-to-coarse propagator discrepancy
$\Theta_J(z) = \frac{(1 + J z)^{-1} - (1 + z)^{-J}}{1 - (1 + J z)^{-1}}$. -/
noncomputable def theta (J : ℕ) (z : ℝ) : ℝ :=
  (implEulerFactor ((J : ℝ) * z) - implEulerFactor z ^ J) /
    (1 - implEulerFactor ((J : ℝ) * z))
lemma theta_def (J : ℕ) (z : ℝ) :
    theta J z = (implEulerFactor ((J : ℝ) * z) - implEulerFactor z ^ J) /
      (1 - implEulerFactor ((J : ℝ) * z)) := rfl

/-- Three-level F-MGRIT modal one-step contraction factor
$\mathcal{K}_J(z) = \alpha(z) + (1 + \alpha(z)) \Theta_J(z)$. -/
noncomputable def contractionFactor (J : ℕ) (z : ℝ) : ℝ :=
  alpha z + (1 + alpha z) * theta J z
lemma contractionFactor_def (J : ℕ) (z : ℝ) :
    contractionFactor J z = alpha z + (1 + alpha z) * theta J z := rfl

/-- Universal modal contraction rate $q_\ast = 2 e^{-1} + e^{-2} \in (0, 1)$. -/
noncomputable def universalRate : ℝ := 2 * Real.exp (-1) + Real.exp (-2)
lemma universalRate_def : universalRate = 2 * Real.exp (-1) + Real.exp (-2) := rfl

/-- Universal deterministic initialization constant $C_{\mathrm{init}} = 4$. -/
def initConst : ℝ := 4
lemma initConst_def : initConst = 4 := rfl

/-- Positivity of `initConst`. -/
theorem initConst_pos : 0 < initConst := by rw [initConst_def]; norm_num

/-- Strict positivity of `expEulerFactor` at every real argument. -/
theorem expEulerFactor_pos (z : ℝ) : 0 < expEulerFactor z := Real.exp_pos (-z)

/-- Strict contractivity `expEulerFactor z < 1` for `0 < z`. -/
theorem expEulerFactor_lt_one {z : ℝ} (hz : 0 < z) : expEulerFactor z < 1 := by
  rw [expEulerFactor_def, Real.exp_lt_one_iff]; linarith

/-- Strict positivity of `implEulerFactor z` for `0 ≤ z`. -/
theorem implEulerFactor_pos {z : ℝ} (hz : 0 ≤ z) : 0 < implEulerFactor z := by
  rw [implEulerFactor_def]; exact inv_pos.mpr (by linarith)

/-- Strict contractivity `implEulerFactor z < 1` for `0 < z`. -/
theorem implEulerFactor_lt_one {z : ℝ} (hz : 0 < z) : implEulerFactor z < 1 := by
  rw [implEulerFactor_def]; exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Exponential Euler is dominated by implicit Euler for `0 ≤ z`: $e^{-z} \le (1 + z)^{-1}$. -/
theorem expEulerFactor_le_implEulerFactor {z : ℝ} (hz : 0 ≤ z) :
    expEulerFactor z ≤ implEulerFactor z := by
  rw [expEulerFactor_def, implEulerFactor_def, Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])

/-- Bernoulli comparison $(1 + z)^{-J} \le (1 + J z)^{-1}$ for `0 ≤ z`. -/
theorem implEulerFactor_pow_le_coarse {J : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    implEulerFactor z ^ J ≤ implEulerFactor ((J : ℝ) * z) := by
  rw [implEulerFactor_def, implEulerFactor_def, inv_pow]
  exact inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ z) J)

/-- Explicit rational-exponential formula $\alpha(z) = \frac{1 - (1 + z) e^{-z}}{z}$ for `0 < z`. -/
theorem alpha_eq_div {z : ℝ} (hz : 0 < z) :
    alpha z = (1 - (1 + z) * Real.exp (-z)) / z := by
  have h1z : 1 + z ≠ 0 := by linarith
  rw [alpha_def, implEulerFactor_def, expEulerFactor_def]; field_simp [h1z, hz.ne']; ring

/-- Non-negativity of `alpha z` for `0 < z`. -/
theorem alpha_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ alpha z :=
  div_nonneg (sub_nonneg.mpr (expEulerFactor_le_implEulerFactor hz.le))
    (sub_nonneg.mpr (implEulerFactor_lt_one hz).le)

/-- Linear small-$z$ bound $\alpha(z) \le z / 2$ for `0 < z`. -/
theorem alpha_le_half_mul {z : ℝ} (hz : 0 < z) : alpha z ≤ z / 2 := by
  rw [alpha_eq_div hz, div_le_iff₀ hz]
  suffices h : 0 ≤ z ^ 2 / 2 + (1 + z) * Real.exp (-z) - 1 by linarith
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ x ^ 2 / 2 + (1 + x) * Real.exp (-x) - 1)
      (s * (1 - Real.exp (-s))) s := fun s ↦ by
    have hd1 := ((hasDerivAt_pow 2 s).div_const 2)
    have hd2 := (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd3 := (hasDerivAt_id' s).neg.exp
    convert (hd1.add (hd2.mul hd3)).sub_const 1 using 1; simp only [Pi.neg_apply]; ring
  have hmono : MonotoneOn (fun x ↦ x ^ 2 / 2 + (1 + x) * Real.exp (-x) - 1) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx
        exact mul_nonneg hx0 (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)])
  simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz.le) hz.le

/-- Uniform bound $\alpha(z) \le e^{-1}$ for `0 < z`. -/
theorem alpha_le_exp_neg_one {z : ℝ} (hz : 0 < z) : alpha z ≤ Real.exp (-1) := by
  rw [alpha_eq_div hz, div_le_iff₀ hz]
  suffices h : 0 ≤ z * Real.exp (-1) + (1 + z) * Real.exp (-z) - 1 by linarith
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ x * Real.exp (-1) + (1 + x) * Real.exp (-x) - 1)
      (Real.exp (-1) - s * Real.exp (-s)) s := fun s ↦ by
    have hd1 := (hasDerivAt_id' s).mul_const (Real.exp (-1))
    have hd2 := (hasDerivAt_id' s).const_add (1 : ℝ)
    have hd3 := (hasDerivAt_id' s).neg.exp
    convert (hd1.add (hd2.mul hd3)).sub_const 1 using 1; simp only [Pi.neg_apply]; ring
  have hmono : MonotoneOn (fun x ↦ x * Real.exp (-1) + (1 + x) * Real.exp (-x) - 1) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun s _ ↦ by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (s - 1)] : s ≤ Real.exp (s - 1))
          (Real.exp_nonneg (-s))
        have hexp : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
          rw [← Real.exp_add]; ring_nf
        linarith
  simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz.le) hz.le

/-- Combined uniform and linear bound $\alpha(z) \le \min(z / 2, e^{-1})$ for `0 < z`. -/
theorem alpha_le_min {z : ℝ} (hz : 0 < z) : alpha z ≤ min (z / 2) (Real.exp (-1)) :=
  le_min (alpha_le_half_mul hz) (alpha_le_exp_neg_one hz)

/-- Pointwise discrepancy bound $|e^{-z} - (1 + z)^{-1}| \le \frac{1}{2} \min(1, z^2)$
for `0 < z`. -/
theorem abs_expEulerFactor_sub_implEulerFactor_le {z : ℝ} (hz : 0 < z) :
    |expEulerFactor z - implEulerFactor z| ≤ (1 / 2) * min 1 (z ^ 2) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (expEulerFactor_le_implEulerFactor hz.le))]
  have hlt := implEulerFactor_lt_one hz
  have hfac : implEulerFactor z - expEulerFactor z = (1 - implEulerFactor z) * alpha z := by
    rw [alpha_def, mul_div_cancel₀ _ (by linarith)]
  have h1b_le_z : 1 - implEulerFactor z ≤ z := by
    have h1z : 0 < 1 + z := by linarith
    rw [implEulerFactor_def, show 1 - (1 + z)⁻¹ = z / (1 + z) by field_simp [h1z.ne']; ring,
      div_le_iff₀ h1z]
    nlinarith
  rw [mul_min_of_nonneg _ _ (by norm_num), le_min_iff, hfac]
  exact ⟨(mul_le_mul (by linarith [implEulerFactor_pos hz.le])
      ((alpha_le_exp_neg_one hz).trans Real.exp_neg_one_lt_half.le)
      (alpha_nonneg hz) zero_le_one).trans_eq (by ring),
    (mul_le_mul h1b_le_z (alpha_le_half_mul hz) (alpha_nonneg hz) hz.le).trans_eq (by ring)⟩

/-- Rational formula $\Theta_J(z) = \frac{1 - (1 + J z) (1 + z)^{-J}}{J z}$ for `0 < z` and
`1 ≤ J`. -/
theorem theta_eq_div {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    theta J z = (1 - (1 + (J : ℝ) * z) * (1 + z)⁻¹ ^ J) / ((J : ℝ) * z) := by
  have hJz : 0 < (J : ℝ) * z := mul_pos (Nat.cast_pos.mpr hJ) hz
  have h1Jz : 1 + (J : ℝ) * z ≠ 0 := by linarith
  rw [theta_def, implEulerFactor_def, implEulerFactor_def]; field_simp [h1Jz, hJz.ne']; ring

/-- Non-negativity of `theta J z` for `0 < z` and `1 ≤ J`. -/
theorem theta_nonneg {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) : 0 ≤ theta J z :=
  div_nonneg (sub_nonneg.mpr (implEulerFactor_pow_le_coarse hz.le))
    (sub_nonneg.mpr (implEulerFactor_lt_one (mul_pos (Nat.cast_pos.mpr hJ) hz)).le)

private lemma pow_one_add_sub_linear_le {J : ℕ} {z : ℝ} (hz : 0 ≤ z) (hJ : 2 ≤ J) :
    (1 + z) ^ J - 1 - (J : ℝ) * z ≤
      (J : ℝ) * ((J : ℝ) - 1) / 2 * z ^ 2 * (1 + z) ^ (J - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 2 := Nat.exists_eq_add_of_le' hJ
  induction m with
  | zero => push_cast; ring_nf; linarith
  | succ m ih =>
    have hstep := ih (by omega)
    have hexp1 : (1 + z) ^ (m + 3) - 1 - ((m + 3 : ℕ) : ℝ) * z =
        (1 + z) * ((1 + z) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * z) +
          ((m + 2 : ℕ) : ℝ) * z ^ 2 := by push_cast; ring
    have hmul : (1 + z) * ((1 + z) ^ (m + 2) - 1 - ((m + 2 : ℕ) : ℝ) * z) ≤
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 * z ^ 2 * (1 + z) ^ (m + 1) := by
      simpa [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 1 + z)
    have hrem : ((m + 2 : ℕ) : ℝ) * z ^ 2 ≤
        ((m + 2 : ℕ) : ℝ) * z ^ 2 * (1 + z) ^ (m + 1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    rw [hexp1, show m + 3 - 2 = m + 1 by omega]
    exact (add_le_add hmul hrem).trans_eq (by push_cast; ring)

/-- Linear small-$z$ bound $\Theta_J(z) \le \frac{J - 1}{2} z$ for `0 < z` and `2 ≤ J`. -/
theorem theta_le_half_mul {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 2 ≤ J) :
    theta J z ≤ ((J : ℝ) - 1) / 2 * z := by
  have hJ1 : 1 ≤ J := by omega
  have hJz_pos : 0 < (J : ℝ) * z := mul_pos (Nat.cast_pos.mpr hJ1) hz
  have h1z_pos : 0 < 1 + z := by linarith
  rw [theta_eq_div hz hJ1, div_le_iff₀ hJz_pos]
  have hident : (1 - (1 + (J : ℝ) * z) * (1 + z)⁻¹ ^ J) * (1 + z) ^ J =
      (1 + z) ^ J - 1 - (J : ℝ) * z := by
    rw [sub_mul, one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ h1z_pos.ne', one_pow]; ring
  have hJge1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJm1 : 0 ≤ (J : ℝ) - 1 := by linarith
  have hquad : (1 + z) ^ J - 1 - (J : ℝ) * z ≤
      (((J : ℝ) - 1) / 2 * z * ((J : ℝ) * z)) * (1 + z) ^ J :=
    (pow_one_add_sub_linear_le hz.le hJ).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le J 2))
        (by positivity)).trans_eq (by ring)
  exact le_of_mul_le_mul_right (hident.trans_le hquad) (pow_pos h1z_pos J)

/-- Large-$z$ decay bound $\Theta_J(z) \le (J z)^{-1}$ for `0 < z` and `1 ≤ J`. -/
theorem theta_le_inv_mul {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    theta J z ≤ ((J : ℝ) * z)⁻¹ := by
  have hJz_pos : 0 < (J : ℝ) * z := mul_pos (Nat.cast_pos.mpr hJ) hz
  rw [theta_eq_div hz hJ, ← one_div ((J : ℝ) * z)]
  refine div_le_div_of_nonneg_right ?_ hJz_pos.le
  have hnonneg : 0 ≤ (1 + (J : ℝ) * z) * (1 + z)⁻¹ ^ J := by positivity
  linarith

/-- Combined linear and decay bound $\Theta_J(z) \le \min\bigl(\frac{J - 1}{2} z, (J z)^{-1}\bigr)$
for `0 < z` and `2 ≤ J`. -/
theorem theta_le_min {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 2 ≤ J) :
    theta J z ≤ min (((J : ℝ) - 1) / 2 * z) (((J : ℝ) * z)⁻¹) :=
  le_min (theta_le_half_mul hz hJ) (theta_le_inv_mul hz (by omega))

/-- Comparison $\Theta_J(z) \le \alpha(J z)$ for `0 < z` and `1 ≤ J`. -/
theorem theta_le_alpha {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    theta J z ≤ alpha ((J : ℝ) * z) := by
  have hJz_pos : 0 < (J : ℝ) * z := mul_pos (Nat.cast_pos.mpr hJ) hz
  rw [theta_eq_div hz hJ, alpha_eq_div hJz_pos]
  refine div_le_div_of_nonneg_right ?_ hJz_pos.le
  have hpow : Real.exp (-((J : ℝ) * z)) ≤ (1 + z)⁻¹ ^ J := by
    simpa [expEulerFactor_def, implEulerFactor_def, ← Real.exp_nat_mul, mul_neg] using
      pow_le_pow_left₀ (Real.exp_nonneg (-z)) (expEulerFactor_le_implEulerFactor hz.le) J
  linarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1 + (J : ℝ) * z)]

/-- Uniform coarsening-independent bound $\Theta_J(z) \le e^{-1}$ for `0 < z` and `1 ≤ J`. -/
theorem theta_le_exp_neg_one {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    theta J z ≤ Real.exp (-1) :=
  (theta_le_alpha hz hJ).trans (alpha_le_exp_neg_one (mul_pos (Nat.cast_pos.mpr hJ) hz))

/-- Pointwise interlevel implicit-Euler discrepancy bound
$|(1 + z)^{-J} - (1 + J z)^{-1}| \le \min(J (J - 1) z^2, 1)$ for `0 < z` and `2 ≤ J`. -/
theorem abs_implEulerFactor_pow_sub_coarse_le {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 2 ≤ J) :
    |implEulerFactor z ^ J - implEulerFactor ((J : ℝ) * z)| ≤
      min ((J : ℝ) * ((J : ℝ) - 1) * z ^ 2) 1 := by
  have hJ1 : 1 ≤ J := by omega
  have hJz_pos : 0 < (J : ℝ) * z := mul_pos (Nat.cast_pos.mpr hJ1) hz
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (implEulerFactor_pow_le_coarse hz.le)),
    le_min_iff]
  have hfac : implEulerFactor ((J : ℝ) * z) - implEulerFactor z ^ J =
      (1 - implEulerFactor ((J : ℝ) * z)) * theta J z := by
    rw [theta_def, mul_div_cancel₀ _ (by linarith [implEulerFactor_lt_one hJz_pos])]
  refine ⟨?_, by
    linarith [implEulerFactor_lt_one hJz_pos, pow_nonneg (implEulerFactor_pos hz.le).le J]⟩
  rw [hfac]
  have h1Jz : 0 < 1 + (J : ℝ) * z := by positivity
  have h1c_le : 1 - implEulerFactor ((J : ℝ) * z) ≤ (J : ℝ) * z := by
    rw [implEulerFactor_def,
      show 1 - (1 + (J : ℝ) * z)⁻¹ = ((J : ℝ) * z) / (1 + (J : ℝ) * z) by
        field_simp [h1Jz.ne']; ring,
      div_le_iff₀ h1Jz]
    nlinarith
  have hJge1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJm1 : 0 ≤ (J : ℝ) - 1 := by linarith
  have hnn : 0 ≤ (J : ℝ) * ((J : ℝ) - 1) * z ^ 2 := by positivity
  exact (mul_le_mul h1c_le (theta_le_half_mul hz hJ) (theta_nonneg hz hJ1) hJz_pos.le).trans
    (by linarith)

/-- Strict positivity of `universalRate`. -/
theorem universalRate_pos : 0 < universalRate := by rw [universalRate_def]; positivity

/-- Strict contractivity $q_\ast = 2 e^{-1} + e^{-2} < 1$. -/
theorem universalRate_lt_one : universalRate < 1 := by
  rw [universalRate_def]
  have h1 : Real.exp (-1) < 1 / 2.7182818283 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_nonneg (-1)]

/-- Non-negativity of `contractionFactor J z` for `0 < z` and `1 ≤ J`. -/
theorem contractionFactor_nonneg {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    0 ≤ contractionFactor J z := by
  rw [contractionFactor_def]; have := alpha_nonneg hz; have := theta_nonneg hz hJ; positivity

/-- Uniform modal contraction bound $\mathcal{K}_J(z) \le q_\ast$ for `0 < z` and `1 ≤ J`. -/
theorem contractionFactor_le_universalRate {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 1 ≤ J) :
    contractionFactor J z ≤ universalRate := by
  rw [contractionFactor_def, universalRate_def]
  have he2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  nlinarith [alpha_le_exp_neg_one hz, theta_le_exp_neg_one hz hJ, alpha_nonneg hz,
    theta_nonneg hz hJ, Real.exp_pos (-1)]

/-- Refined frequency-sensitive contraction bound
$\mathcal{K}_J(z) \le q_\ast \min(1, J z)$ for `0 < z` and `2 ≤ J`. -/
theorem contractionFactor_le_universalRate_mul_min {J : ℕ} {z : ℝ} (hz : 0 < z) (hJ : 2 ≤ J) :
    contractionFactor J z ≤ universalRate * min 1 ((J : ℝ) * z) := by
  rw [mul_min_of_nonneg _ _ universalRate_pos.le, mul_one, le_min_iff]
  refine ⟨contractionFactor_le_universalRate hz (by omega), ?_⟩
  rw [contractionFactor_def, universalRate_def]
  have h1 : (1 + alpha z) * theta J z ≤ (1 + Real.exp (-1)) * (((J : ℝ) - 1) / 2 * z) :=
    mul_le_mul (by linarith [alpha_le_exp_neg_one hz]) (theta_le_half_mul hz hJ)
      (theta_nonneg hz (by omega)) (by linarith [Real.exp_pos (-1)])
  have h2 : z / 2 + (1 + Real.exp (-1)) * (((J : ℝ) - 1) / 2 * z) ≤
      ((1 + Real.exp (-1)) / 2) * ((J : ℝ) * z) := by
    linarith [mul_nonneg (Real.exp_nonneg (-1)) hz.le]
  have h3 : (1 + Real.exp (-1)) / 2 ≤ 2 * Real.exp (-1) + Real.exp (-2) := by
    have he2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_neg_one_gt_d9]
  exact (add_le_add (alpha_le_half_mul hz) h1).trans
    (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))

/-- Coarsening-robust exponent interpolation
$\min(1, z) \min(1, J z)^k \le J^{\max(r - 1, 0)} z^r$ for `0 < z`, `1 ≤ J`, and
`0 < r ≤ k + 1`. -/
theorem min_mul_min_pow_le {J k : ℕ} {z r : ℝ} (hz : 0 < z) (hJ : 1 ≤ J)
    (hr0 : 0 < r) (hrk : r ≤ (k : ℝ) + 1) :
    min 1 z * (min 1 ((J : ℝ) * z)) ^ k ≤ (J : ℝ) ^ max (r - 1) 0 * z ^ r := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hJz_pos : 0 < (J : ℝ) * z := mul_pos hJpos hz
  have hmin1_nn : 0 ≤ min 1 z := le_min zero_le_one hz.le
  have hminJ_nn : 0 ≤ min 1 ((J : ℝ) * z) := le_min zero_le_one hJz_pos.le
  have hminJ_le1 : min 1 ((J : ℝ) * z) ≤ 1 := min_le_left _ _
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [max_eq_right (by linarith), Real.rpow_zero, one_mul]
    have hprod : min 1 z * (min 1 ((J : ℝ) * z)) ^ k ≤ min 1 z :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hminJ_nn hminJ_le1) hmin1_nn).trans (mul_one _).le
    refine hprod.trans ?_
    rcases le_or_gt z 1 with hz1 | hz1
    · exact (min_le_right 1 z).trans ((Real.rpow_one z).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge hz hz1 hr1))
    · exact (min_le_left 1 z).trans (Real.one_le_rpow hz1.le hr0.le)
  · have hrm1_pos : 0 < r - 1 := by linarith
    rw [max_eq_left hrm1_pos.le]
    have hpow_rpow : (min 1 ((J : ℝ) * z)) ^ k ≤ ((J : ℝ) * z) ^ (r - 1) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_ge (lt_min zero_lt_one hJz_pos) hminJ_le1
        (by linarith)).trans (Real.rpow_le_rpow hminJ_nn (min_le_right 1 _) hrm1_pos.le)
    calc min 1 z * (min 1 ((J : ℝ) * z)) ^ k
        ≤ z * ((J : ℝ) * z) ^ (r - 1) :=
          mul_le_mul (min_le_right 1 z) hpow_rpow (pow_nonneg hminJ_nn k) hz.le
      _ = (J : ℝ) ^ (r - 1) * (z ^ (1 : ℝ) * z ^ (r - 1)) := by
          rw [Real.mul_rpow hJpos.le hz.le, Real.rpow_one]; ring
      _ = (J : ℝ) ^ (r - 1) * z ^ r := by rw [← Real.rpow_add hz]; ring_nf

/-- Exponential noise-integrability bound $h e^{-2 \eta h} \le \frac{1}{2 e \eta}$ for `0 < η`. -/
theorem mul_exp_neg_two_mul_le (h : ℝ) {η : ℝ} (hη : 0 < η) :
    h * Real.exp (-2 * η * h) ≤ 1 / (2 * Real.exp 1 * η) := by
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (2 * η * h - 1)] : 2 * η * h ≤ Real.exp (2 * η * h - 1))
    (Real.exp_nonneg (-2 * η * h))
  rw [show Real.exp (2 * η * h - 1) * Real.exp (-2 * η * h) = Real.exp (-1) by
    rw [← Real.exp_add]; ring_nf] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg 1)
  rw [show Real.exp (-1) * Real.exp 1 = 1 by rw [← Real.exp_add]; simp] at hmul2
  linarith

/-- Implicit-Euler noise-integrability bound $\frac{h}{(1 + \eta h)^2} \le \frac{1}{4 \eta}$
for `0 < h` and `0 < η`. -/
theorem div_one_add_mul_sq_le {h η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    h / (1 + η * h) ^ 2 ≤ 1 / (4 * η) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - η * h)]

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [geom_sum_mul r n, pow_nonneg hr0 n]

private lemma sum_sq_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 * r ^ i ≤ (1 + r) / (1 - r) ^ 3 := by
  rw [le_div_iff₀ (pow_pos (by linarith) 3)]
  suffices h : (∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 * r ^ i) * (1 - r) ^ 3 =
      (1 + r) - r ^ n * (((n : ℝ) * (1 - r) + 1) ^ 2 + r) by
    have hrem : 0 ≤ r ^ n * (((n : ℝ) * (1 - r) + 1) ^ 2 + r) :=
      mul_nonneg (pow_nonneg hr0 n) (by positivity)
    linarith
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

private lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (m : ℕ) :
    b ^ m - a ^ m ≤ (b - a) * (m : ℝ) * b ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have h1 : b * (b ^ (j + 1) - a ^ (j + 1)) ≤
          b * ((b - a) * ((j + 1 : ℕ) : ℝ) * b ^ j) :=
        mul_le_mul_of_nonneg_left (by simpa using ih) hb
      have h2 : (b - a) * a ^ (j + 1) ≤ (b - a) * b ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (j + 1)) (sub_nonneg.mpr hab)
      rw [show b ^ (j + 2) - a ^ (j + 2) =
          b * (b ^ (j + 1) - a ^ (j + 1)) + (b - a) * a ^ (j + 1) by ring,
        show j + 2 - 1 = j + 1 by omega]
      exact (add_le_add h1 h2).trans_eq (by push_cast; ring)

/-- Deterministic initialization kernel sum bound across fine sub-steps `s < J₁` and Level-1
intervals `i < n`:
$\delta t_0 \sum_{i=0}^{n-1} \sum_{s=0}^{J_1 - 1} (b^{i+1} - f^i d^{s+1})^2
  \le \frac{C_{\mathrm{init}}^2}{\eta} \min(1, \eta \Delta T_1)^2$. -/
theorem initKernelSum_le {η ΔT₁ : ℝ} {J₁ : ℕ} (hη : 0 < η) (hΔT₁ : 0 < ΔT₁)
    (hJ₁ : 1 ≤ J₁) (n : ℕ) :
    (ΔT₁ / (J₁ : ℝ)) * ∑ i ∈ Finset.range n, ∑ s ∈ Finset.range J₁,
      (implEulerFactor (η * ΔT₁) ^ (i + 1) -
        expEulerFactor (η * ΔT₁) ^ i *
          expEulerFactor (η * (ΔT₁ / (J₁ : ℝ))) ^ (s + 1)) ^ 2 ≤
      (initConst ^ 2 / η) * (min 1 (η * ΔT₁)) ^ 2 := by
  set z : ℝ := η * ΔT₁; set δt₀ : ℝ := ΔT₁ / (J₁ : ℝ)
  set d : ℝ := expEulerFactor (η * δt₀); set f : ℝ := expEulerFactor z
  set b : ℝ := implEulerFactor z
  have hz : 0 < z := mul_pos hη hΔT₁
  have hJ1_pos : (0 : ℝ) < J₁ := Nat.cast_pos.mpr hJ₁
  have hδt₀_pos : 0 < δt₀ := div_pos hΔT₁ hJ1_pos
  have hJδ : (J₁ : ℝ) * δt₀ = ΔT₁ := mul_div_cancel₀ ΔT₁ hJ1_pos.ne'
  have hΔT₁_eq : ΔT₁ = z / η := by simp [z, mul_div_cancel_left₀ ΔT₁ hη.ne']
  have hf_pos : 0 < f := expEulerFactor_pos z; have hf_lt1 : f < 1 := expEulerFactor_lt_one hz
  have hb_pos : 0 < b := implEulerFactor_pos hz.le; have hb_lt1 : b < 1 := implEulerFactor_lt_one hz
  have hfb : f ≤ b := expEulerFactor_le_implEulerFactor hz.le
  have hf2_lt1 : f ^ 2 < 1 := pow_lt_one₀ hf_pos.le hf_lt1 (by norm_num)
  have hb2_lt1 : b ^ 2 < 1 := pow_lt_one₀ hb_pos.le hb_lt1 (by norm_num)
  have hpwise : ∀ i s : ℕ,
      (b ^ (i + 1) - f ^ i * d ^ (s + 1)) ^ 2 ≤
        2 * (b ^ (i + 1) - f ^ (i + 1)) ^ 2 + 2 * f ^ (2 * i) * (f - d ^ (s + 1)) ^ 2 := by
    intro i s
    have hdecomp : b ^ (i + 1) - f ^ i * d ^ (s + 1) =
        (b ^ (i + 1) - f ^ (i + 1)) + f ^ i * (f - d ^ (s + 1)) := by rw [pow_succ]; ring
    have hf2i : (f ^ i) ^ 2 = f ^ (2 * i) := by rw [← pow_mul, mul_comm]
    rw [hdecomp]
    nlinarith [sq_nonneg ((b ^ (i + 1) - f ^ (i + 1)) - f ^ i * (f - d ^ (s + 1))), hf2i]
  have hsum_split : δt₀ * ∑ i ∈ Finset.range n, ∑ s ∈ Finset.range J₁,
        (b ^ (i + 1) - f ^ i * d ^ (s + 1)) ^ 2 ≤
      2 * ΔT₁ * (∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2) +
        2 * (∑ i ∈ Finset.range n, f ^ (2 * i)) *
          (δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦
      Finset.sum_le_sum fun s (_ : s ∈ Finset.range J₁) ↦ hpwise i s
    refine (mul_le_mul_of_nonneg_left h1 hδt₀_pos.le).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hJδ]; ring
  have hf2_geom : ∑ i ∈ Finset.range n, f ^ (2 * i) ≤ 1 / (1 - f ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ pow_mul f 2 i]
    exact sum_geom_le (sq_nonneg f) hf2_lt1 n
  have hnonneg_s : 0 ≤ δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2 :=
    mul_nonneg hδt₀_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [initConst_def]
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [min_eq_right hz1]
    have hbf_le : b - f ≤ z ^ 2 / 2 := by
      have h := abs_expEulerFactor_sub_implEulerFactor_le hz
      rw [min_eq_right (by nlinarith), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfb)] at h
      linarith
    have h1mb2 : z / 2 ≤ 1 - b ^ 2 := by
      have h1z : 0 < 1 + z := by linarith
      rw [show 1 - b ^ 2 = (2 * z + z ^ 2) / (1 + z) ^ 2 by
        simp only [b, implEulerFactor_def]; field_simp [h1z.ne']; ring,
        le_div_iff₀ (sq_pos_of_pos h1z)]
      nlinarith [show z ^ 2 ≤ z by nlinarith, show z ^ 3 ≤ z ^ 2 by nlinarith]
    have hsum1 : ∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2 ≤ 4 * z := by
      have hs1 : ∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2 ≤
          (b - f) ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 * (b ^ 2) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hstep := pow_sub_pow_le_mul hf_pos.le hb_pos.le hfb (i + 1)
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hstep
        exact (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ hf_pos.le hfb (i + 1)))
          hstep 2).trans_eq (by rw [← pow_mul, mul_comm 2 i, pow_mul]; ring)
      have hfrac : (1 + b ^ 2) / (1 - b ^ 2) ^ 3 ≤ 2 / (z / 2) ^ 3 :=
        (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 3)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) h1mb2 3))
      calc ∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2
          ≤ (b - f) ^ 2 * ((1 + b ^ 2) / (1 - b ^ 2) ^ 3) :=
            hs1.trans (mul_le_mul_of_nonneg_left (sum_sq_mul_geom_le (sq_nonneg b) hb2_lt1 n)
              (sq_nonneg _))
        _ ≤ (z ^ 2 / 2) ^ 2 * (2 / (z / 2) ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hfb) hbf_le 2) hfrac
              (by positivity) (by positivity)
        _ = 4 * z := by field_simp [hz.ne']; ring
    have hsum_s : δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2 ≤ ΔT₁ * z ^ 2 := by
      have hfd_sq : ∀ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2 ≤ z ^ 2 := fun s hs ↦ by
        have hs_le : s + 1 ≤ J₁ := Finset.mem_range.mp hs
        have hd_pow : d ^ (s + 1) = Real.exp (-(η * δt₀ * ((s + 1 : ℕ) : ℝ))) := by
          simp only [d, expEulerFactor_def, ← Real.exp_nat_mul]; ring_nf
        have hexp_le : η * δt₀ * ((s + 1 : ℕ) : ℝ) ≤ z :=
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hs_le : ((s + 1 : ℕ) : ℝ) ≤ J₁)
            (by positivity)).trans_eq (by rw [mul_assoc, mul_comm δt₀, hJδ])
        have hf_le_d : f ≤ d ^ (s + 1) := by rw [hd_pow]; exact Real.exp_le_exp.mpr (by linarith)
        have hd_le_1 : d ^ (s + 1) ≤ 1 := by
          rw [hd_pow, Real.exp_le_one_iff]
          linarith [show 0 ≤ η * δt₀ * ((s + 1 : ℕ) : ℝ) by positivity]
        have hf_ge : 1 - z ≤ f := by
          simpa [f, expEulerFactor_def] using Real.one_sub_le_exp_neg z
        have habs : |f - d ^ (s + 1)| ≤ z := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf_le_d)]; linarith
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
      calc δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2
          ≤ δt₀ * ∑ _s ∈ Finset.range J₁, z ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfd_sq) hδt₀_pos.le
        _ = ΔT₁ * z ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← hJδ]; ring
    have hsum_f : ∑ i ∈ Finset.range n, f ^ (2 * i) ≤ 3 / (2 * z) := by
      have hf2_le : f ^ 2 ≤ (1 + 2 * z)⁻¹ := by
        simpa [f, expEulerFactor_def, implEulerFactor_def, ← Real.exp_nat_mul, mul_comm] using
          expEulerFactor_le_implEulerFactor (z := 2 * z) (by linarith)
      have h12z : 0 < 1 + 2 * z := by linarith
      have h1mf2 : 2 * z / 3 ≤ 1 - f ^ 2 := by
        have hrat : 2 * z / 3 ≤ 1 - (1 + 2 * z)⁻¹ := by
          rw [show 1 - (1 + 2 * z)⁻¹ = 2 * z / (1 + 2 * z) by field_simp [h12z.ne']; ring]
          exact div_le_div_of_nonneg_left (by positivity) h12z (by linarith)
        linarith
      exact hf2_geom.trans ((div_le_div_of_nonneg_left zero_le_one (by positivity) h1mf2).trans_eq
        (by field_simp [hz.ne']))
    have hterm1 : 2 * ΔT₁ * (∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2) ≤
        (8 / η) * z ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by rw [hΔT₁_eq]; ring)
    have hterm2 : 2 * (∑ i ∈ Finset.range n, f ^ (2 * i)) *
          (δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2) ≤ (3 / η) * z ^ 2 := by
      calc 2 * (∑ i ∈ Finset.range n, f ^ (2 * i)) *
            (δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2)
          ≤ 2 * ((3 / (2 * z)) * (ΔT₁ * z ^ 2)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hsum_f hsum_s hnonneg_s (by positivity)) (by norm_num)
        _ = (3 / η) * z ^ 2 := by rw [hΔT₁_eq]; field_simp [hz.ne', hη.ne']
    have h11 : (8 / η) * z ^ 2 + (3 / η) * z ^ 2 ≤ (4 ^ 2 / η) * z ^ 2 := by
      have hid : (4 ^ 2 / η) * z ^ 2 - ((8 / η) * z ^ 2 + (3 / η) * z ^ 2) = 5 * (z ^ 2 / η) := by
        ring
      linarith [show 0 ≤ z ^ 2 / η by positivity]
    exact hsum_split.trans ((add_le_add hterm1 hterm2).trans h11)
  · rw [min_eq_left hz1.le, one_pow, mul_one]
    have hsum1 : ∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2 ≤ 1 / z ^ 2 := by
      have hs1 : ∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2 ≤
          b ^ 2 * ∑ i ∈ Finset.range n, (b ^ 2) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hnn := sub_nonneg.mpr (pow_le_pow_left₀ hf_pos.le hfb (i + 1))
        have hle : b ^ (i + 1) - f ^ (i + 1) ≤ b ^ (i + 1) := by
          linarith [pow_nonneg hf_pos.le (i + 1)]
        exact (pow_le_pow_left₀ hnn hle 2).trans_eq
          (by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf)
      have h1z : 0 < 1 + z := by linarith
      have hden : 2 * z + z ^ 2 ≠ 0 := by positivity
      have hb_rat : b ^ 2 * (1 / (1 - b ^ 2)) = 1 / (2 * z + z ^ 2) := by
        have h1mb : 1 - ((1 + z)⁻¹) ^ 2 = (2 * z + z ^ 2) / (1 + z) ^ 2 := by
          field_simp [h1z.ne']; ring
        simp only [b, implEulerFactor_def]; rw [h1mb]; field_simp [h1z.ne', hden]
      exact (hs1.trans (mul_le_mul_of_nonneg_left (sum_geom_le (sq_nonneg b) hb2_lt1 n)
        (sq_nonneg b))).trans (hb_rat.trans_le
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
    have hterm1 : 2 * ΔT₁ * (∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2) ≤ 2 / η := by
      calc 2 * ΔT₁ * (∑ i ∈ Finset.range n, (b ^ (i + 1) - f ^ (i + 1)) ^ 2)
          ≤ 2 * (z / η) * (1 / z ^ 2) := by
            rw [← hΔT₁_eq]; exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
        _ = (2 / η) * (1 / z) := by field_simp [hz.ne', hη.ne']
        _ ≤ (2 / η) * 1 :=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hz1.le hz.le) (by positivity)
        _ = 2 / η := mul_one _
    have hsum_f : ∑ i ∈ Finset.range n, f ^ (2 * i) ≤ 2 := by
      have hf2_half : f ^ 2 ≤ 1 / 2 := by
        have hf_half : f ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith : -z ≤ -1)).trans Real.exp_neg_one_lt_half.le
        exact (pow_le_pow_left₀ hf_pos.le hf_half 2).trans (by norm_num)
      exact hf2_geom.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith : (1 / 2 : ℝ) ≤ 1 - f ^ 2)).trans_eq (by norm_num))
    have hsum_d : δt₀ * ∑ s ∈ Finset.range J₁, d ^ (2 * (s + 1)) ≤ 1 / (2 * η) := by
      have hd_pos : 0 < d := expEulerFactor_pos (η * δt₀)
      have hd2_lt1 : d ^ 2 < 1 :=
        pow_lt_one₀ hd_pos.le (expEulerFactor_lt_one (mul_pos hη hδt₀_pos)) (by norm_num)
      have hrew : ∑ s ∈ Finset.range J₁, d ^ (2 * (s + 1)) =
          d ^ 2 * ∑ s ∈ Finset.range J₁, (d ^ 2) ^ s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [← pow_mul, ← pow_add]; ring_nf
      have hexp_gt1 : 1 < Real.exp (2 * η * δt₀) := Real.one_lt_exp_iff.mpr (by positivity)
      have hd_inv : d ^ 2 * (1 / (1 - d ^ 2)) = 1 / (Real.exp (2 * η * δt₀) - 1) := by
        have hd2_eq : d ^ 2 = (Real.exp (2 * η * δt₀))⁻¹ := by
          simp only [d, expEulerFactor_def, ← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
        rw [hd2_eq]
        have hden1 : 1 - (Real.exp (2 * η * δt₀))⁻¹ ≠ 0 :=
          sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hexp_gt1).ne'
        field_simp [hden1, (sub_pos.mpr hexp_gt1).ne', (Real.exp_pos _).ne']
      calc δt₀ * ∑ s ∈ Finset.range J₁, d ^ (2 * (s + 1))
          ≤ δt₀ * (d ^ 2 * (1 / (1 - d ^ 2))) := by
            rw [hrew]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_geom_le (sq_nonneg d) hd2_lt1 J₁) (sq_nonneg d))
              hδt₀_pos.le
        _ ≤ δt₀ * (1 / (2 * η * δt₀)) := by
            rw [hd_inv]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
              (by linarith [Real.add_one_le_exp (2 * η * δt₀)])) hδt₀_pos.le
        _ = 1 / (2 * η) := by field_simp [hδt₀_pos.ne', hη.ne']
    have hΔf2 : ΔT₁ * f ^ 2 ≤ 1 / (2 * η) := by
      rw [show f ^ 2 = Real.exp (-2 * η * ΔT₁) by
        simp only [f, z, expEulerFactor_def, ← Real.exp_nat_mul]; ring_nf]
      exact (mul_exp_neg_two_mul_le ΔT₁ hη).trans
        ((div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [Real.one_le_exp zero_le_one] : 2 * 1 * η ≤ 2 * Real.exp 1 * η)).trans_eq
          (by ring))
    have hsum_s : δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2 ≤ 2 / η := by
      have hs1 : ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2 ≤
          ∑ s ∈ Finset.range J₁, (2 * f ^ 2 + 2 * d ^ (2 * (s + 1))) :=
        Finset.sum_le_sum fun s _ ↦ by
          have hd_p : (d ^ (s + 1)) ^ 2 = d ^ (2 * (s + 1)) := by rw [← pow_mul, mul_comm]
          nlinarith [sq_nonneg (f + d ^ (s + 1)), hd_p]
      calc δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2
          ≤ δt₀ * ∑ s ∈ Finset.range J₁, (2 * f ^ 2 + 2 * d ^ (2 * (s + 1))) :=
            mul_le_mul_of_nonneg_left hs1 hδt₀_pos.le
        _ = 2 * (ΔT₁ * f ^ 2) + 2 * (δt₀ * ∑ s ∈ Finset.range J₁, d ^ (2 * (s + 1))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            rw [show δt₀ * ((J₁ : ℝ) * (2 * f ^ 2) + 2 * ∑ x ∈ Finset.range J₁, d ^ (2 * (x + 1))) =
                2 * (((J₁ : ℝ) * δt₀) * f ^ 2) +
                  2 * (δt₀ * ∑ x ∈ Finset.range J₁, d ^ (2 * (x + 1))) by ring, hJδ]
        _ ≤ 2 * (1 / (2 * η)) + 2 * (1 / (2 * η)) := by linarith
        _ = 2 / η := by field_simp [hη.ne']; ring
    have hterm2 : 2 * (∑ i ∈ Finset.range n, f ^ (2 * i)) *
          (δt₀ * ∑ s ∈ Finset.range J₁, (f - d ^ (s + 1)) ^ 2) ≤ 8 / η := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hsum_f hsum_s hnonneg_s (by norm_num))
        (by norm_num)).trans_eq (by ring)
    exact hsum_split.trans ((add_le_add hterm1 hterm2).trans (by
      have hid : 4 ^ 2 / η - (2 / η + 8 / η) = 6 * (1 / η) := by ring
      linarith [show 0 ≤ 1 / η by positivity]))

end ScalarFactors

/-! ### Part 2: Normed-Space Three-Level Affine F-MGRIT, Coupled Recursions, & Nilpotency -/

section GridTransfers

/-- Injection restriction `(R V)_m = V (m * J₂)` from Level-1 to Level-2 C-points. -/
def restrict {α : Type*} (J₂ : ℕ) (V : ℕ → α) (m : ℕ) : α := V (m * J₂)
lemma restrict_def {α : Type*} (J₂ : ℕ) (V : ℕ → α) (m : ℕ) : restrict J₂ V m = V (m * J₂) := rfl
@[simp, grind =] lemma restrict_apply {α : Type*} (J₂ : ℕ) (V : ℕ → α) (m : ℕ) :
    restrict J₂ V m = V (m * J₂) := rfl

/-- Zero-fill injection prolongation `(P Z)_n = Z (n / J₂)` at C-points (`J₂ ∣ n`) and `0` at
F-points. -/
def prolong {α : Type*} [Zero α] (J₂ : ℕ) (Z : ℕ → α) (n : ℕ) : α :=
  if J₂ ∣ n then Z (n / J₂) else 0
lemma prolong_def {α : Type*} [Zero α] (J₂ : ℕ) (Z : ℕ → α) (n : ℕ) :
    prolong J₂ Z n = if J₂ ∣ n then Z (n / J₂) else 0 := rfl
@[simp, grind =] lemma prolong_cpoint {α : Type*} [Zero α] {J₂ : ℕ} (hJ₂ : 0 < J₂) (Z : ℕ → α)
    (m : ℕ) : prolong J₂ Z (m * J₂) = Z m := by
  have hdvd : J₂ ∣ m * J₂ := ⟨m, Nat.mul_comm m J₂⟩
  simp [prolong_def, hdvd, Nat.mul_div_cancel m hJ₂]
@[simp, grind =] lemma prolong_fpoint {α : Type*} [Zero α] {J₂ s : ℕ} (hs0 : 0 < s) (hs : s < J₂)
    (Z : ℕ → α) (m : ℕ) : prolong J₂ Z (m * J₂ + s) = 0 := by
  have hndvd : ¬ J₂ ∣ m * J₂ + s := fun hdvd ↦ by
    have hmod := Nat.mod_eq_zero_of_dvd hdvd; rw [Nat.mul_add_mod_of_lt hs] at hmod; omega
  simp [prolong_def, hndvd]

/-- Zero-extended finite grid vector `ℕ → α` supported on `{1, ..., M}`. -/
def extendZero {α : Type*} [Zero α] {M : ℕ} (v : Fin M → α) : ℕ → α
  | 0 => 0
  | r + 1 => if h : r < M then v ⟨r, h⟩ else 0
lemma extendZero_def {α : Type*} [Zero α] {M : ℕ} (v : Fin M → α) (n : ℕ) :
    extendZero v n = Nat.casesOn n 0 (fun r ↦ if h : r < M then v ⟨r, h⟩ else 0) := by
  cases n <;> rfl
@[simp, grind =] lemma extendZero_zero {α : Type*} [Zero α] {M : ℕ} (v : Fin M → α) :
    extendZero v 0 = 0 := rfl
@[simp, grind =] lemma extendZero_succ_of_lt {α : Type*} [Zero α] {M r : ℕ} (h : r < M)
    (v : Fin M → α) : extendZero v (r + 1) = v ⟨r, h⟩ := by simp [extendZero, h]

end GridTransfers

section AffineMGRIT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Level-0 reference one-step affine propagator $F_{0,n}(y) = F_0 y + w_0(n)$. -/
def fineStep (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) (n : ℕ) (y : X) : X := F₀ y + w₀ n
lemma fineStep_def (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) (n : ℕ) (y : X) :
    fineStep F₀ w₀ n y = F₀ y + w₀ n := rfl
@[simp, grind =] lemma fineStep_apply (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) (n : ℕ) (y : X) :
    fineStep F₀ w₀ n y = F₀ y + w₀ n := rfl

/-- Level-1 approximate one-step affine propagator $G_{1,n}(y) = S_1 y + w_1(n)$. -/
def midStep (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) (n : ℕ) (y : X) : X := S₁ y + w₁ n
lemma midStep_def (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) (n : ℕ) (y : X) :
    midStep S₁ w₁ n y = S₁ y + w₁ n := rfl
@[simp, grind =] lemma midStep_apply (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) (n : ℕ) (y : X) :
    midStep S₁ w₁ n y = S₁ y + w₁ n := rfl

/-- Level-2 coarse one-step affine propagator $G_{2,m}(y) = S_2 y + w_2(m)$. -/
def coarseStep (S₂ : X →L[ℝ] X) (w₂ : ℕ → X) (m : ℕ) (y : X) : X := S₂ y + w₂ m
lemma coarseStep_def (S₂ : X →L[ℝ] X) (w₂ : ℕ → X) (m : ℕ) (y : X) :
    coarseStep S₂ w₂ m y = S₂ y + w₂ m := rfl
@[simp, grind =] lemma coarseStep_apply (S₂ : X →L[ℝ] X) (w₂ : ℕ → X) (m : ℕ) (y : X) :
    coarseStep S₂ w₂ m y = S₂ y + w₂ m := rfl
lemma coarseStep_sub (S₂ : X →L[ℝ] X) (w₂ : ℕ → X) (m : ℕ) (y y' : X) :
    coarseStep S₂ w₂ m y - coarseStep S₂ w₂ m y' = S₂ (y - y') := by
  simp only [coarseStep_apply, map_sub]; abel

/-- Level-1 FAS defect $\tau_{1,n}(x) = F_{0,n}(x) - G_{1,n}(x)$. -/
def tau1 (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x : X) : X :=
  fineStep F₀ w₀ n x - midStep S₁ w₁ n x
lemma tau1_def (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x : X) :
    tau1 F₀ S₁ w₀ w₁ n x = fineStep F₀ w₀ n x - midStep S₁ w₁ n x := rfl
@[simp, grind =] lemma tau1_apply (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x : X) :
    tau1 F₀ S₁ w₀ w₁ n x = (F₀ - S₁) x + w₀ n - w₁ n := by
  simp only [tau1_def, fineStep_apply, midStep_apply, sub_apply]; abel

/-- Corrected Level-1 one-step FAS propagator $\Psi_{1,n}(x, y) = G_{1,n}(y) + \tau_{1,n}(x)$. -/
def psi1 (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x y : X) : X :=
  midStep S₁ w₁ n y + tau1 F₀ S₁ w₀ w₁ n x
lemma psi1_def (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x y : X) :
    psi1 F₀ S₁ w₀ w₁ n x y = midStep S₁ w₁ n y + tau1 F₀ S₁ w₀ w₁ n x := rfl
/-- Explicit affine decomposition $\Psi_{1,n}(x, y) = S_1 y + (F_0 - S_1) x + w_0(n)$. -/
@[simp, grind =] theorem psi1_apply (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x y : X) :
    psi1 F₀ S₁ w₀ w₁ n x y = S₁ y + (F₀ - S₁) x + w₀ n := by
  simp only [psi1_def, midStep_apply, tau1_apply]; abel
/-- FAS consistency identity $\Psi_{1,n}(x, x) = F_{0,n}(x)$. -/
theorem psi1_self (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x : X) :
    psi1 F₀ S₁ w₀ w₁ n x x = fineStep F₀ w₀ n x := by
  simp only [psi1_def, tau1_def, add_sub_cancel]
/-- Linear part identity $\Psi_{1,n}(x, y) - \Psi_{1,n}(x, y') = S_1 (y - y')$. -/
theorem psi1_sub (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (n : ℕ) (x y y' : X) :
    psi1 F₀ S₁ w₀ w₁ n x y - psi1 F₀ S₁ w₀ w₁ n x y' = S₁ (y - y') := by
  simp only [psi1_apply, map_sub]; abel

/-- Local F-relaxation sweep advancing `s` corrected Level-1 steps on coarse interval `m` starting
from `y₀` using iterate `X₁`. -/
def fRelax (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ) (y₀ : X) : ℕ → X
  | 0 => y₀
  | s + 1 => psi1 F₀ S₁ w₀ w₁ (m * J₂ + s) (X₁ (m * J₂ + s)) (fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y₀ s)
lemma fRelax_def (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ) (y₀ : X)
    (s : ℕ) : fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y₀ s =
      Nat.rec y₀ (fun r acc ↦ psi1 F₀ S₁ w₀ w₁ (m * J₂ + r) (X₁ (m * J₂ + r)) acc) s := by
  induction s with | zero => rfl | succ r ih => simp [fRelax, ih]
@[simp, grind =] lemma fRelax_zero (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X)
    (m : ℕ) (y₀ : X) : fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y₀ 0 = y₀ := rfl
@[simp, grind =] lemma fRelax_succ (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X)
    (m : ℕ) (y₀ : X) (s : ℕ) : fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y₀ (s + 1) =
      psi1 F₀ S₁ w₀ w₁ (m * J₂ + s) (X₁ (m * J₂ + s)) (fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y₀ s) := rfl
/-- Linear part identity for `s` steps of `fRelax`: difference propagates by `S₁ ^ s`. -/
theorem fRelax_sub (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ)
    (y y' : X) (s : ℕ) :
    fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y s - fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y' s = (S₁ ^ s) (y - y') := by
  induction s with
  | zero => simp
  | succ r ih => rw [fRelax_succ, fRelax_succ, psi1_sub, ih, pow_succ']; rfl

/-- Composite corrected Level-1 propagator $F_{1,m}$ advancing `J₂` steps across coarse interval
`[t_{m J₂}, t_{(m + 1) J₂}]`. -/
def comp1 (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ m : ℕ) (X₁ : ℕ → X) (y : X) : X :=
  fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y J₂
lemma comp1_def (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ m : ℕ) (X₁ : ℕ → X) (y : X) :
    comp1 F₀ S₁ w₀ w₁ J₂ m X₁ y = fRelax F₀ S₁ w₀ w₁ J₂ X₁ m y J₂ := rfl
/-- Linear part identity $F_{1,m}(y) - F_{1,m}(y') = S_1^{J_2} (y - y')$. -/
theorem comp1_sub (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ m : ℕ) (X₁ : ℕ → X) (y y' : X) :
    comp1 F₀ S₁ w₀ w₁ J₂ m X₁ y - comp1 F₀ S₁ w₀ w₁ J₂ m X₁ y' = (S₁ ^ J₂) (y - y') :=
  fRelax_sub F₀ S₁ w₀ w₁ J₂ X₁ m y y' J₂

/-- Level-2 FAS defect $\tau_{2,m}(X_1) = F_{1,m}(X_1(m J_2)) - G_{2,m}(X_1(m J_2))$. -/
def tau2 (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ) : X :=
  comp1 F₀ S₁ w₀ w₁ J₂ m X₁ (X₁ (m * J₂)) - coarseStep S₂ w₂ m (X₁ (m * J₂))
lemma tau2_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ) :
    tau2 F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m =
      comp1 F₀ S₁ w₀ w₁ J₂ m X₁ (X₁ (m * J₂)) - coarseStep S₂ w₂ m (X₁ (m * J₂)) := rfl

/-- Sequential Level-2 FAS solve starting from `0`. -/
def coarseSolve (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) : ℕ → X
  | 0 => 0
  | m + 1 => coarseStep S₂ w₂ m (coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m) +
      tau2 F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m
lemma coarseSolve_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m : ℕ) :
    coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m =
      Nat.rec 0 (fun r acc ↦ coarseStep S₂ w₂ r acc + tau2 F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ r) m := by
  induction m with | zero => rfl | succ r ih => simp [coarseSolve, ih]
@[simp, grind =] lemma coarseSolve_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ)
    (X₁ : ℕ → X) : coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ 0 = 0 := rfl
@[simp, grind =] lemma coarseSolve_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ)
    (X₁ : ℕ → X) (m : ℕ) :
    coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m + 1) =
      coarseStep S₂ w₂ m (coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m) +
        tau2 F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m := rfl

/-- One outer iteration of three-level F-MGRIT: coarse FAS solve injected at C-points followed by
concurrent F-relaxation sweeps within each coarse interval. -/
def outerStep (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (n : ℕ) : X :=
  fRelax F₀ S₁ w₀ w₁ J₂ X₁ (n / J₂) (coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (n / J₂)) (n % J₂)
lemma outerStep_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (n : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ n =
      fRelax F₀ S₁ w₀ w₁ J₂ X₁ (n / J₂)
        (coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (n / J₂)) (n % J₂) := rfl

/-- Decomposition of `outerStep` on any block `m * J₂ + s` with `s < J₂`. -/
theorem outerStep_block (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ s : ℕ} (hs : s < J₂)
    (X₁ : ℕ → X) (m : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂ + s) =
      fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m) s := by
  have hJ2 : 0 < J₂ := by omega
  have hdiv : (m * J₂ + s) / J₂ = m := by
    rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hJ2, Nat.div_eq_of_lt hs, zero_add]
  rw [outerStep_def, hdiv, Nat.mul_add_mod_of_lt hs]

/-- At C-points `m * J₂` (`0 < J₂`), `outerStep` coincides with `coarseSolve`. -/
@[simp, grind =] theorem outerStep_cpoint (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (X₁ : ℕ → X) (m : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂) = coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m := by
  simpa using outerStep_block F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ X₁ m

/-- Injection prolongation form of the C-point update. -/
theorem outerStep_cpoint_eq_prolong (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (X₁ : ℕ → X) (m : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂) =
      X₁ (m * J₂) +
        prolong J₂ (fun r ↦ coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ r - restrict J₂ X₁ r)
          (m * J₂) := by
  rw [outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ₂, prolong_cpoint hJ₂, restrict_apply, add_sub_cancel]

/-- Initial condition `outerStep ... X₁ 0 = 0` for `0 < J₂`. -/
@[simp, grind =] theorem outerStep_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (X₁ : ℕ → X) : outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ 0 = 0 := by
  simpa using outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ X₁ 0

/-- C-point two-level recursion for `outerStep`. -/
theorem outerStep_cpoint_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (X₁ : ℕ → X) (m : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ ((m + 1) * J₂) =
      coarseStep S₂ w₂ m (outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂)) +
        comp1 F₀ S₁ w₀ w₁ J₂ m X₁ (X₁ (m * J₂)) - coarseStep S₂ w₂ m (X₁ (m * J₂)) := by
  rw [outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ₂, outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ₂,
    coarseSolve_succ, tau2_def, add_sub_assoc]

/-- F-relaxation step recursion inside each coarse block (`s + 1 < J₂`). -/
theorem outerStep_fpoint_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ s : ℕ}
    (hs : s + 1 < J₂) (X₁ : ℕ → X) (m : ℕ) :
    outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂ + s + 1) =
      psi1 F₀ S₁ w₀ w₁ (m * J₂ + s) (X₁ (m * J₂ + s))
        (outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂ + s)) := by
  rw [Nat.add_assoc, outerStep_block F₀ S₁ S₂ w₀ w₁ w₂ hs,
    outerStep_block F₀ S₁ S₂ w₀ w₁ w₂ (Nat.lt_of_succ_lt hs), fRelax_succ]

/-- Sequential Level-1 initialization trajectory `initSeq`. -/
def initSeq (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => midStep S₁ w₁ n (initSeq S₁ w₁ n)
lemma initSeq_def (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) (n : ℕ) :
    initSeq S₁ w₁ n = Nat.rec 0 (fun r acc ↦ midStep S₁ w₁ r acc) n := by
  induction n with | zero => rfl | succ r ih => simp [initSeq, ih]
@[simp, grind =] lemma initSeq_zero (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) : initSeq S₁ w₁ 0 = 0 := rfl
@[simp, grind =] lemma initSeq_succ (S₁ : X →L[ℝ] X) (w₁ : ℕ → X) (n : ℕ) :
    initSeq S₁ w₁ (n + 1) = midStep S₁ w₁ n (initSeq S₁ w₁ n) := rfl

/-- Three-level F-MGRIT outer iteration sequence `iterate ... k n`. -/
def iterate (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ : ℕ) : ℕ → ℕ → X
  | 0 => initSeq S₁ w₁
  | k + 1 => outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k)
lemma iterate_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k : ℕ) :
    iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k =
      Nat.rec (initSeq S₁ w₁) (fun _ prev ↦ outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ prev) k := by
  induction k with | zero => rfl | succ r ih => simp [iterate, ih]
@[simp, grind =] lemma iterate_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ n : ℕ) :
    iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ 0 n = initSeq S₁ w₁ n := rfl
@[simp, grind =] lemma iterate_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) :
    iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) n =
      outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) n := rfl

/-- Level-0 reference trajectory `refSeq` restricted to Level-1 grid points. -/
def refSeq (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => fineStep F₀ w₀ n (refSeq F₀ w₀ n)
lemma refSeq_def (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) (n : ℕ) :
    refSeq F₀ w₀ n = Nat.rec 0 (fun r acc ↦ fineStep F₀ w₀ r acc) n := by
  induction n with | zero => rfl | succ r ih => simp [refSeq, ih]
@[simp, grind =] lemma refSeq_zero (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) : refSeq F₀ w₀ 0 = 0 := rfl
@[simp, grind =] lemma refSeq_succ (F₀ : X →L[ℝ] X) (w₀ : ℕ → X) (n : ℕ) :
    refSeq F₀ w₀ (n + 1) = fineStep F₀ w₀ n (refSeq F₀ w₀ n) := rfl

/-- Fixed-point consistency of three-level FAS F-MGRIT: any sequence `X₁` with `X₁ 0 = 0` fixed
by `outerStep` up to `N` coincides with the Level-0 reference trajectory `refSeq` up to `N`. -/
theorem eq_refSeq_of_outerStep_eq (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ N : ℕ}
    (hJ₂ : 2 ≤ J₂) {X₁ : ℕ → X} (h0 : X₁ 0 = 0)
    (hfix : ∀ n ≤ N, outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ n = X₁ n) :
    ∀ n ≤ N, X₁ n = refSeq F₀ w₀ n := by
  have hJ2_pos : 0 < J₂ := by omega
  have hstep : ∀ n, n + 1 ≤ N → X₁ (n + 1) = fineStep F₀ w₀ n (X₁ n) := by
    intro n hn
    have hdiv_mod : (n / J₂) * J₂ + n % J₂ = n := by rw [mul_comm]; exact Nat.div_add_mod n J₂
    set m := n / J₂; set s := n % J₂
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt (Nat.mod_lt n hJ2_pos)) with hs_f | hs_last
    · rw [show n + 1 = m * J₂ + s + 1 by omega, ← hfix _ (by omega),
        outerStep_fpoint_succ F₀ S₁ S₂ w₀ w₁ w₂ (by omega), hfix _ (by omega), psi1_self, hdiv_mod]
    · have hn1_eq : n + 1 = (m + 1) * J₂ := by rw [Nat.add_mul, one_mul]; omega
      have hf_c0 : outerStep F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ (m * J₂) = X₁ (m * J₂) := hfix _ (by omega)
      have hc_eq : X₁ ((m + 1) * J₂) = comp1 F₀ S₁ w₀ w₁ J₂ m X₁ (X₁ (m * J₂)) := by
        rw [← hfix _ (by omega), outerStep_cpoint_succ F₀ S₁ S₂ w₀ w₁ w₂ hJ2_pos, hf_c0]; abel
      have hfRelax_last :
          fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (X₁ (m * J₂)) (J₂ - 1) = X₁ (m * J₂ + (J₂ - 1)) := by
        have hcs : coarseSolve F₀ S₁ S₂ w₀ w₁ w₂ J₂ X₁ m = X₁ (m * J₂) := by
          rw [← outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ2_pos, hf_c0]
        rw [← hcs, ← outerStep_block F₀ S₁ S₂ w₀ w₁ w₂ (by omega), hfix _ (by omega)]
      have hcomp_eq : comp1 F₀ S₁ w₀ w₁ J₂ m X₁ (X₁ (m * J₂)) =
          psi1 F₀ S₁ w₀ w₁ (m * J₂ + (J₂ - 1)) (X₁ (m * J₂ + (J₂ - 1)))
            (fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (X₁ (m * J₂)) (J₂ - 1)) := by
        rw [comp1_def]
        conv_lhs => rw [show fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (X₁ (m * J₂)) J₂ =
          fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (X₁ (m * J₂)) ((J₂ - 1) + 1) by congr 1; omega]
        exact fRelax_succ F₀ S₁ w₀ w₁ J₂ X₁ m (X₁ (m * J₂)) (J₂ - 1)
      rw [hn1_eq, hc_eq, hcomp_eq, hfRelax_last, psi1_self, ← hs_last, hdiv_mod]
  intro n hn; induction n with
  | zero => rw [h0, refSeq_zero]
  | succ r ih => rw [hstep r hn, ih (by omega), refSeq_succ]

/-- Iteration error `error ... k n = iterate ... k n - refSeq F₀ w₀ n`. -/
def error (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) : X :=
  iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n - refSeq F₀ w₀ n
lemma error_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) :
    error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n = iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n - refSeq F₀ w₀ n := rfl

/-- Exact sequential Level-1 FAS auxiliary trajectory starting from `0` using iterate `X₁`. -/
def auxIterate (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (X₁ : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => psi1 F₀ S₁ w₀ w₁ n (X₁ n) (auxIterate F₀ S₁ w₀ w₁ X₁ n)
lemma auxIterate_def (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (X₁ : ℕ → X) (n : ℕ) :
    auxIterate F₀ S₁ w₀ w₁ X₁ n =
      Nat.rec 0 (fun r acc ↦ psi1 F₀ S₁ w₀ w₁ r (X₁ r) acc) n := by
  induction n with | zero => rfl | succ r ih => simp [auxIterate, ih]
@[simp, grind =] lemma auxIterate_zero (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (X₁ : ℕ → X) :
    auxIterate F₀ S₁ w₀ w₁ X₁ 0 = 0 := rfl
@[simp, grind =] lemma auxIterate_succ (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (X₁ : ℕ → X) (n : ℕ) :
    auxIterate F₀ S₁ w₀ w₁ X₁ (n + 1) =
      psi1 F₀ S₁ w₀ w₁ n (X₁ n) (auxIterate F₀ S₁ w₀ w₁ X₁ n) := rfl
lemma auxIterate_block (F₀ S₁ : X →L[ℝ] X) (w₀ w₁ : ℕ → X) (J₂ : ℕ) (X₁ : ℕ → X) (m s : ℕ) :
    auxIterate F₀ S₁ w₀ w₁ X₁ (m * J₂ + s) =
      fRelax F₀ S₁ w₀ w₁ J₂ X₁ m (auxIterate F₀ S₁ w₀ w₁ X₁ (m * J₂)) s := by
  induction s with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, auxIterate_succ, fRelax_succ, ih]

/-- Auxiliary Level-1 FAS error relative to `refSeq`. -/
def auxError (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) : X :=
  auxIterate F₀ S₁ w₀ w₁ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) n - refSeq F₀ w₀ n
lemma auxError_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) :
    auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n =
      auxIterate F₀ S₁ w₀ w₁ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) n - refSeq F₀ w₀ n := rfl

/-- Deviation at Level-2 C-points between `iterate (k + 1)` and `auxIterate (iterate k)`. -/
def coarseDev (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k m : ℕ) : X :=
  iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (m * J₂) -
    auxIterate F₀ S₁ w₀ w₁ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) (m * J₂)
lemma coarseDev_def (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k m : ℕ) :
    coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m =
      iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (m * J₂) -
        auxIterate F₀ S₁ w₀ w₁ (iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) (m * J₂) := rfl

/-- Zero initial error `error ... k 0 = 0` for `0 < J₂`. -/
@[simp, grind =] theorem error_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (k : ℕ) : error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k 0 = 0 := by
  cases k with
  | zero => simp [error_def]
  | succ r => simp [error_def, outerStep_zero F₀ S₁ S₂ w₀ w₁ w₂ hJ₂]

/-- Zero initial auxiliary error `auxError ... k 0 = 0`. -/
@[simp, grind =] theorem auxError_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k : ℕ) :
    auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k 0 = 0 := by simp [auxError_def]

/-- Coupled auxiliary Level-1 error recursion:
$\widetilde{e}_{1, n+1}^{(k+1)} = S_1 \widetilde{e}_{1, n}^{(k+1)} + (F_0 - S_1) e_{1, n}^{(k)}$. -/
theorem auxError_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) :
    auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (n + 1) =
      S₁ (auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n) + (F₀ - S₁) (error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n) := by
  simp only [auxError_def, error_def, auxIterate_succ, refSeq_succ, psi1_apply, fineStep_apply,
    map_sub, sub_apply]; abel

/-- Zero initial C-point deviation `coarseDev ... k 0 = 0` for `0 < J₂`. -/
@[simp, grind =] theorem coarseDev_zero (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (k : ℕ) : coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k 0 = 0 := by
  simp [coarseDev_def, outerStep_zero F₀ S₁ S₂ w₀ w₁ w₂ hJ₂]

/-- Coupled Level-2 C-point deviation recursion:
$h_{2, m+1}^{(k+1)} = S_2 h_{2, m}^{(k+1)} +
  (S_1^{J_2} - S_2) (e_{1, m J_2}^{(k)} - \widetilde{e}_{1, m J_2}^{(k+1)})$. -/
theorem coarseDev_succ (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ} (hJ₂ : 0 < J₂)
    (k m : ℕ) :
    coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m + 1) =
      S₂ (coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m) +
        (S₁ ^ J₂ - S₂)
          (error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂) -
            auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂)) := by
  let Xk := iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k
  let Xk1 := iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1)
  let Xaux := auxIterate F₀ S₁ w₀ w₁ Xk
  have hc1 : Xk1 ((m + 1) * J₂) =
      coarseStep S₂ w₂ m (Xk1 (m * J₂)) + comp1 F₀ S₁ w₀ w₁ J₂ m Xk (Xk (m * J₂)) -
        coarseStep S₂ w₂ m (Xk (m * J₂)) :=
    outerStep_cpoint_succ F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ Xk m
  have haux1 : Xaux ((m + 1) * J₂) = comp1 F₀ S₁ w₀ w₁ J₂ m Xk (Xaux (m * J₂)) := by
    change auxIterate F₀ S₁ w₀ w₁ Xk ((m + 1) * J₂) = _
    rw [show (m + 1) * J₂ = m * J₂ + J₂ by rw [Nat.add_mul, one_mul], auxIterate_block, comp1_def]
  have hdev_next : coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m + 1) =
      (coarseStep S₂ w₂ m (Xk1 (m * J₂)) - coarseStep S₂ w₂ m (Xk (m * J₂))) +
        (comp1 F₀ S₁ w₀ w₁ J₂ m Xk (Xk (m * J₂)) -
          comp1 F₀ S₁ w₀ w₁ J₂ m Xk (Xaux (m * J₂))) := by
    change Xk1 ((m + 1) * J₂) - Xaux ((m + 1) * J₂) = _; rw [hc1, haux1]; abel
  have herr_diff : error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂) -
        auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂) = Xk (m * J₂) - Xaux (m * J₂) := by
    simp only [error_def, auxError_def, Xk, Xaux]; abel
  rw [hdev_next, coarseStep_sub, comp1_sub, herr_diff, coarseDev_def, sub_apply]
  have hsplit : S₂ (Xk1 (m * J₂) - Xk (m * J₂)) =
      S₂ (Xk1 (m * J₂) - Xaux (m * J₂)) - S₂ (Xk (m * J₂) - Xaux (m * J₂)) := by
    rw [← map_sub]; congr 1; abel
  rw [hsplit]; abel

/-- Block error decomposition across F-relaxation (`s < J₂`):
$e_{1, m J_2 + s}^{(k+1)} = \widetilde{e}_{1, m J_2 + s}^{(k+1)} + S_1^s h_{2, m}^{(k+1)}$. -/
theorem error_succ_block (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ s : ℕ} (hs : s < J₂)
    (k m : ℕ) :
    error F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (m * J₂ + s) =
      auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂ + s) +
        (S₁ ^ s) (coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m) := by
  have hJ2 : 0 < J₂ := by omega
  set Xk := iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k
  have hdiff : iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (m * J₂ + s) -
        auxIterate F₀ S₁ w₀ w₁ Xk (m * J₂ + s) =
      (S₁ ^ s) (coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m) := by
    rw [iterate_succ, outerStep_block F₀ S₁ S₂ w₀ w₁ w₂ hs,
      ← outerStep_cpoint F₀ S₁ S₂ w₀ w₁ w₂ hJ2 Xk m, ← iterate_succ,
      auxIterate_block F₀ S₁ w₀ w₁ J₂ Xk m s, fRelax_sub, coarseDev_def]
  simp only [error_def, auxError_def]; rw [← hdiff]; abel

/-- C-point error decomposition (`s = 0` specialization, valid at all C-points including the
terminal point `N₂ * J₂`):
$e_{1, m J_2}^{(k+1)} = \widetilde{e}_{1, m J_2}^{(k+1)} + h_{2, m}^{(k+1)}$. -/
theorem error_succ_cpoint (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k m : ℕ) :
    error F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (m * J₂) =
      auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (m * J₂) + coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m := by
  simp only [error_def, auxError_def, coarseDev_def]; abel

/-- Causality and exact finite-step recovery: after `k` outer F-MGRIT iterations, the error
vanishes at all grid points `n ≤ k`. -/
theorem error_eq_zero_of_le (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 1 ≤ J₂) : ∀ {k n : ℕ}, n ≤ k → error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n = 0
  | 0, n, hn => by rw [Nat.eq_zero_of_le_zero hn]; exact error_zero F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ 0
  | k + 1, n, hn => by
      have haux_zero : ∀ r ≤ k + 1, auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k r = 0 := by
        intro r hr; induction r with
        | zero => exact auxError_zero F₀ S₁ S₂ w₀ w₁ w₂ J₂ k
        | succ q ih =>
          rw [auxError_succ, ih (by omega),
            error_eq_zero_of_le F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ (Nat.le_of_succ_le_succ hr),
            map_zero, map_zero, add_zero]
      have hdev_zero : ∀ m, m * J₂ ≤ k + 1 → coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m = 0 := by
        intro m hm; induction m with
        | zero => exact coarseDev_zero F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ k
        | succ q ih =>
          have hqJ : q * J₂ ≤ k := by rw [Nat.add_mul, one_mul] at hm; omega
          rw [coarseDev_succ F₀ S₁ S₂ w₀ w₁ w₂ hJ₂, ih (by omega),
            error_eq_zero_of_le F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ hqJ,
            haux_zero (q * J₂) (by omega), sub_zero, map_zero, map_zero, add_zero]
      have hdiv_mod : (n / J₂) * J₂ + n % J₂ = n := by rw [mul_comm]; exact Nat.div_add_mod n J₂
      rw [← hdiv_mod, error_succ_block F₀ S₁ S₂ w₀ w₁ w₂ (Nat.mod_lt n hJ₂), hdiv_mod,
        haux_zero n hn, hdev_zero (n / J₂) (by omega), map_zero, add_zero]

/-- Exact finite termination: for `n ≤ k`, the `k`-th F-MGRIT iterate coincides identically with
the Level-0 reference trajectory `refSeq`. -/
theorem iterate_eq_refSeq_of_le (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ k n : ℕ}
    (hJ₂ : 1 ≤ J₂) (hn : n ≤ k) :
    iterate F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n = refSeq F₀ w₀ n :=
  sub_eq_zero.mp (error_eq_zero_of_le F₀ S₁ S₂ w₀ w₁ w₂ hJ₂ hn)

/-- Homogeneous linear auxiliary Level-1 error recursion (independent of `w₀, w₁, w₂` and `k`). -/
def auxErrLin (F₀ S₁ : X →L[ℝ] X) (e : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => S₁ (auxErrLin F₀ S₁ e n) + (F₀ - S₁) (e n)
lemma auxErrLin_def (F₀ S₁ : X →L[ℝ] X) (e : ℕ → X) (n : ℕ) :
    auxErrLin F₀ S₁ e n = Nat.rec 0 (fun r acc ↦ S₁ acc + (F₀ - S₁) (e r)) n := by
  induction n with | zero => rfl | succ r ih => simp [auxErrLin, ih]
@[simp, grind =] lemma auxErrLin_zero (F₀ S₁ : X →L[ℝ] X) (e : ℕ → X) :
    auxErrLin F₀ S₁ e 0 = 0 := rfl
@[simp, grind =] lemma auxErrLin_succ (F₀ S₁ : X →L[ℝ] X) (e : ℕ → X) (n : ℕ) :
    auxErrLin F₀ S₁ e (n + 1) = S₁ (auxErrLin F₀ S₁ e n) + (F₀ - S₁) (e n) := rfl

/-- Homogeneous linear Level-2 C-point deviation recursion. -/
def coarseDevLin (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) : ℕ → X
  | 0 => 0
  | m + 1 => S₂ (coarseDevLin F₀ S₁ S₂ J₂ e m) +
      (S₁ ^ J₂ - S₂) (e (m * J₂) - auxErrLin F₀ S₁ e (m * J₂))
lemma coarseDevLin_def (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) (m : ℕ) :
    coarseDevLin F₀ S₁ S₂ J₂ e m =
      Nat.rec 0
        (fun r acc ↦ S₂ acc + (S₁ ^ J₂ - S₂) (e (r * J₂) - auxErrLin F₀ S₁ e (r * J₂))) m := by
  induction m with | zero => rfl | succ r ih => simp [coarseDevLin, ih]
@[simp, grind =] lemma coarseDevLin_zero (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) :
    coarseDevLin F₀ S₁ S₂ J₂ e 0 = 0 := rfl
@[simp, grind =] lemma coarseDevLin_succ (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) (m : ℕ) :
    coarseDevLin F₀ S₁ S₂ J₂ e (m + 1) =
      S₂ (coarseDevLin F₀ S₁ S₂ J₂ e m) +
        (S₁ ^ J₂ - S₂) (e (m * J₂) - auxErrLin F₀ S₁ e (m * J₂)) := rfl

/-- Homogeneous linear one-step error propagation sequence `errorStepSeq` on `ℕ → X`. -/
def errorStepSeq (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) (n : ℕ) : X :=
  auxErrLin F₀ S₁ e n + (S₁ ^ (n % J₂)) (coarseDevLin F₀ S₁ S₂ J₂ e (n / J₂))
lemma errorStepSeq_def (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ : ℕ) (e : ℕ → X) (n : ℕ) :
    errorStepSeq F₀ S₁ S₂ J₂ e n =
      auxErrLin F₀ S₁ e n + (S₁ ^ (n % J₂)) (coarseDevLin F₀ S₁ S₂ J₂ e (n / J₂)) := rfl

private lemma auxErrLin_eq_auxError (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) (J₂ k n : ℕ) :
    auxErrLin F₀ S₁ (error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) n = auxError F₀ S₁ S₂ w₀ w₁ w₂ J₂ k n := by
  induction n with | zero => simp | succ r ih => rw [auxErrLin_succ, auxError_succ, ih]

private lemma coarseDevLin_eq_coarseDev (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (k m : ℕ) :
    coarseDevLin F₀ S₁ S₂ J₂ (error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) m =
      coarseDev F₀ S₁ S₂ w₀ w₁ w₂ J₂ k m := by
  induction m with
  | zero => simp [coarseDev_zero F₀ S₁ S₂ w₀ w₁ w₂ hJ₂]
  | succ r ih =>
    rw [coarseDevLin_succ, coarseDev_succ F₀ S₁ S₂ w₀ w₁ w₂ hJ₂, ih, auxErrLin_eq_auxError]

/-- `errorStepSeq` reproduces the exact iteration error update `error (k + 1)` from `error k` at
every grid point `n` (`0 < J₂`). -/
theorem error_succ_eq_errorStepSeq (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 0 < J₂) (k n : ℕ) :
    error F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) n =
      errorStepSeq F₀ S₁ S₂ J₂ (error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k) n := by
  have hdiv_mod : (n / J₂) * J₂ + n % J₂ = n := by rw [mul_comm]; exact Nat.div_add_mod n J₂
  conv_lhs => rw [← hdiv_mod]
  rw [error_succ_block F₀ S₁ S₂ w₀ w₁ w₂ (Nat.mod_lt n hJ₂), hdiv_mod, errorStepSeq_def,
    auxErrLin_eq_auxError, coarseDevLin_eq_coarseDev F₀ S₁ S₂ w₀ w₁ w₂ hJ₂]

/-- Continuous linear map lifting `Fin M → X` to its `n`-th zero-extended coordinate. -/
def extendZeroCLM (M : ℕ) : ℕ → ((Fin M → X) →L[ℝ] X)
  | 0 => 0
  | r + 1 => if h : r < M then ContinuousLinearMap.proj (R := ℝ) (⟨r, h⟩ : Fin M) else 0
lemma extendZeroCLM_def (M n : ℕ) :
    extendZeroCLM (X := X) M n =
      Nat.casesOn n 0 (fun r ↦
        if h : r < M then ContinuousLinearMap.proj (R := ℝ) (⟨r, h⟩ : Fin M) else 0) := by
  cases n <;> rfl
@[simp, grind =] lemma extendZeroCLM_apply {M : ℕ} (n : ℕ) (v : Fin M → X) :
    extendZeroCLM M n v = extendZero v n := by
  cases n with | zero => rfl | succ r => dsimp [extendZeroCLM, extendZero]; split_ifs with h <;> rfl

/-- Continuous linear map computing `auxErrLin` at step `n` from `Fin M → X`. -/
def auxErrCLM (F₀ S₁ : X →L[ℝ] X) (M : ℕ) : ℕ → ((Fin M → X) →L[ℝ] X)
  | 0 => 0
  | n + 1 => S₁.comp (auxErrCLM F₀ S₁ M n) + (F₀ - S₁).comp (extendZeroCLM M n)
lemma auxErrCLM_def (F₀ S₁ : X →L[ℝ] X) (M n : ℕ) :
    auxErrCLM F₀ S₁ M n =
      Nat.rec 0 (fun r acc ↦ S₁.comp acc + (F₀ - S₁).comp (extendZeroCLM M r)) n := by
  induction n with | zero => rfl | succ r ih => simp [auxErrCLM, ih]
@[simp, grind =] lemma auxErrCLM_apply {M : ℕ} (F₀ S₁ : X →L[ℝ] X) (n : ℕ) (v : Fin M → X) :
    auxErrCLM F₀ S₁ M n v = auxErrLin F₀ S₁ (extendZero v) n := by
  induction n with | zero => rfl | succ r ih => simp [auxErrCLM, ih]

/-- Continuous linear map computing `coarseDevLin` at C-point `m` from `Fin M → X`. -/
def coarseDevCLM (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ M : ℕ) : ℕ → ((Fin M → X) →L[ℝ] X)
  | 0 => 0
  | m + 1 => S₂.comp (coarseDevCLM F₀ S₁ S₂ J₂ M m) +
      (S₁ ^ J₂ - S₂).comp (extendZeroCLM M (m * J₂) - auxErrCLM F₀ S₁ M (m * J₂))
lemma coarseDevCLM_def (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ M m : ℕ) :
    coarseDevCLM F₀ S₁ S₂ J₂ M m =
      Nat.rec 0
        (fun r acc ↦ S₂.comp acc +
          (S₁ ^ J₂ - S₂).comp (extendZeroCLM M (r * J₂) - auxErrCLM F₀ S₁ M (r * J₂))) m := by
  induction m with | zero => rfl | succ r ih => simp [coarseDevCLM, ih]
@[simp, grind =] lemma coarseDevCLM_apply {M : ℕ} (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ m : ℕ)
    (v : Fin M → X) :
    coarseDevCLM F₀ S₁ S₂ J₂ M m v = coarseDevLin F₀ S₁ S₂ J₂ (extendZero v) m := by
  induction m with | zero => rfl | succ r ih => simp [coarseDevCLM, ih]; abel

/-- Continuous linear error-propagation operator $\mathcal{E}_{\mathrm{it}}$ on the non-initial
Level-1 grid points `Fin (J₂ * N₂) → X` (`n = 1, ..., J₂ * N₂`). -/
def errorOp (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ N₂ : ℕ) :
    (Fin (J₂ * N₂) → X) →L[ℝ] (Fin (J₂ * N₂) → X) :=
  ContinuousLinearMap.pi fun i : Fin (J₂ * N₂) ↦
    auxErrCLM F₀ S₁ (J₂ * N₂) (i.val + 1) +
      (S₁ ^ ((i.val + 1) % J₂)).comp (coarseDevCLM F₀ S₁ S₂ J₂ (J₂ * N₂) ((i.val + 1) / J₂))
lemma errorOp_def (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ N₂ : ℕ) :
    errorOp F₀ S₁ S₂ J₂ N₂ = ContinuousLinearMap.pi fun i : Fin (J₂ * N₂) ↦
      auxErrCLM F₀ S₁ (J₂ * N₂) (i.val + 1) +
        (S₁ ^ ((i.val + 1) % J₂)).comp (coarseDevCLM F₀ S₁ S₂ J₂ (J₂ * N₂) ((i.val + 1) / J₂)) :=
  rfl

/-- Evaluation of `errorOp` via `errorStepSeq` on the zero-extended vector. -/
@[simp, grind =] theorem errorOp_apply (F₀ S₁ S₂ : X →L[ℝ] X) (J₂ N₂ : ℕ)
    (v : Fin (J₂ * N₂) → X) (i : Fin (J₂ * N₂)) :
    errorOp F₀ S₁ S₂ J₂ N₂ v i = errorStepSeq F₀ S₁ S₂ J₂ (extendZero v) (i.val + 1) := by
  simp only [errorOp_def, ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
    auxErrCLM_apply, coarseDevCLM_apply, errorStepSeq_def]

private lemma auxErrLin_congr (F₀ S₁ : X →L[ℝ] X) {e₁ e₂ : ℕ → X} :
    ∀ {n : ℕ}, (∀ r < n, e₁ r = e₂ r) → auxErrLin F₀ S₁ e₁ n = auxErrLin F₀ S₁ e₂ n
  | 0, _ => rfl
  | r + 1, h => by
    rw [auxErrLin_succ, auxErrLin_succ, auxErrLin_congr F₀ S₁ (fun q hq ↦ h q (by omega)),
      h r (Nat.lt_succ_self r)]

private lemma coarseDevLin_congr (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ : ℕ} (hJ₂ : 1 ≤ J₂)
    {e₁ e₂ : ℕ → X} :
    ∀ {m : ℕ}, (∀ r, r ≤ (m - 1) * J₂ → m ≠ 0 → e₁ r = e₂ r) →
      coarseDevLin F₀ S₁ S₂ J₂ e₁ m = coarseDevLin F₀ S₁ S₂ J₂ e₂ m
  | 0, _ => rfl
  | q + 1, h => by
    have ih := coarseDevLin_congr F₀ S₁ S₂ hJ₂ (m := q) fun r hr _ ↦
      h r (hr.trans (Nat.mul_le_mul_right J₂ (Nat.sub_le q 1))) (Nat.succ_ne_zero q)
    rw [coarseDevLin_succ, coarseDevLin_succ, ih,
      h (q * J₂) (by simp) (Nat.succ_ne_zero q),
      auxErrLin_congr F₀ S₁ fun r hr ↦ h r (by simp [hr.le]) (Nat.succ_ne_zero q)]

private lemma errorStepSeq_congr (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ : ℕ} (hJ₂ : 1 ≤ J₂)
    {e₁ e₂ : ℕ → X} {n : ℕ} (h : ∀ r < n, e₁ r = e₂ r) :
    errorStepSeq F₀ S₁ S₂ J₂ e₁ n = errorStepSeq F₀ S₁ S₂ J₂ e₂ n := by
  rw [errorStepSeq_def, errorStepSeq_def, auxErrLin_congr F₀ S₁ h]
  congr 2
  refine coarseDevLin_congr F₀ S₁ S₂ hJ₂ fun r hr hm0 ↦ h r ?_
  have hm_pos : 1 ≤ n / J₂ := Nat.pos_of_ne_zero hm0
  have hmul_le : (n / J₂) * J₂ ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n J₂
  have hsub : (n / J₂ - 1) * J₂ + J₂ = (n / J₂) * J₂ := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos]
  omega

/-- `errorOp` governs the exact iteration error vector `(n ↦ error k (n + 1))` on
`Fin (J₂ * N₂) → X` (`2 ≤ J₂`). -/
theorem errorOp_apply_errorVec (F₀ S₁ S₂ : X →L[ℝ] X) (w₀ w₁ w₂ : ℕ → X) {J₂ : ℕ}
    (hJ₂ : 2 ≤ J₂) (N₂ k : ℕ) (i : Fin (J₂ * N₂)) :
    error F₀ S₁ S₂ w₀ w₁ w₂ J₂ (k + 1) (i.val + 1) =
      errorOp F₀ S₁ S₂ J₂ N₂ (fun j ↦ error F₀ S₁ S₂ w₀ w₁ w₂ J₂ k (j.val + 1)) i := by
  rw [error_succ_eq_errorStepSeq F₀ S₁ S₂ w₀ w₁ w₂ (by omega), errorOp_apply]
  refine errorStepSeq_congr F₀ S₁ S₂ (by omega) fun r hr ↦ ?_
  cases r with
  | zero => exact error_zero F₀ S₁ S₂ w₀ w₁ w₂ (by omega) k
  | succ q => rw [extendZero_succ_of_lt (by omega : q < J₂ * N₂)]

/-- Strict lower-triangularity of `errorOp`: the `i`-th output coordinate depends only on input
coordinates `j < i`. -/
theorem errorOp_strictLowerTriangular (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ : ℕ} (hJ₂ : 2 ≤ J₂) (N₂ : ℕ)
    (i : Fin (J₂ * N₂)) (v w : Fin (J₂ * N₂) → X) (hvw : ∀ j < i, v j = w j) :
    errorOp F₀ S₁ S₂ J₂ N₂ v i = errorOp F₀ S₁ S₂ J₂ N₂ w i := by
  rw [errorOp_apply, errorOp_apply]
  refine errorStepSeq_congr F₀ S₁ S₂ (by omega) fun r hr ↦ ?_
  cases r with
  | zero => rfl
  | succ q =>
    have hq_lt_M : q < J₂ * N₂ := (by omega : q < i.val).trans i.isLt
    rw [extendZero_succ_of_lt hq_lt_M, extendZero_succ_of_lt hq_lt_M]
    exact hvw ⟨q, hq_lt_M⟩ (show q < i.val by omega)

/-- First coordinate (`n = 1`) of `errorOp` vanishes identically for `2 ≤ J₂`. -/
theorem errorOp_apply_zero_coord (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ N₂ : ℕ} (hJ₂ : 2 ≤ J₂)
    (h0 : 0 < J₂ * N₂) (v : Fin (J₂ * N₂) → X) :
    errorOp F₀ S₁ S₂ J₂ N₂ v ⟨0, h0⟩ = 0 := by
  rw [errorOp_strictLowerTriangular F₀ S₁ S₂ hJ₂ N₂ ⟨0, h0⟩ v 0
    (fun j hj ↦ absurd hj (Nat.not_lt_zero j.val)), map_zero, Pi.zero_apply]

/-- Iterated strict lower-triangular annihilation: `(errorOp ^ k) v i = 0` whenever `i.val < k`
(`2 ≤ J₂`). -/
theorem errorOp_pow_apply_eq_zero_of_lt (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ : ℕ} (hJ₂ : 2 ≤ J₂) (N₂ : ℕ) :
    ∀ (k : ℕ) (i : Fin (J₂ * N₂)) (v : Fin (J₂ * N₂) → X),
      i.val < k → (errorOp F₀ S₁ S₂ J₂ N₂ ^ k) v i = 0
  | 0, i, _, hi => absurd hi (Nat.not_lt_zero i.val)
  | k + 1, i, v, hi => by
    rw [pow_succ', mul_apply_eq_comp,
      errorOp_strictLowerTriangular F₀ S₁ S₂ hJ₂ N₂ i ((errorOp F₀ S₁ S₂ J₂ N₂ ^ k) v) 0
        (fun j hj ↦ errorOp_pow_apply_eq_zero_of_lt F₀ S₁ S₂ hJ₂ N₂ k j v
          (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))),
      map_zero, Pi.zero_apply]

/-- Nilpotency of the three-level F-MGRIT error-propagation operator:
$\mathcal{E}_{\mathrm{it}}^{J_2 N_2} = 0$ for `2 ≤ J₂`. -/
theorem errorOp_pow_eq_zero (F₀ S₁ S₂ : X →L[ℝ] X) {J₂ : ℕ} (hJ₂ : 2 ≤ J₂) (N₂ : ℕ) :
    errorOp F₀ S₁ S₂ J₂ N₂ ^ (J₂ * N₂) = 0 := by
  ext v i
  exact errorOp_pow_apply_eq_zero_of_lt F₀ S₁ S₂ hJ₂ N₂ (J₂ * N₂) i v i.isLt

end AffineMGRIT

/-! ### Abstract Scalar Modal One-Step Contraction & Nontrivial Sharpness Witnesses -/

section ModalContraction

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Abstract modal one-step contraction lemma for any coupled scalar-multiplied error system in a
seminormed space `V` (covering both deterministic modes on `ℝ` and mean-square modal projections in
`L²(Ω; ℝ)`). -/
theorem norm_le_of_scalar_coupled_recursions {f b c M : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) {J₂ N₂ : ℕ} (hJ₂ : 2 ≤ J₂)
    {e eNext eTilde h : ℕ → V}
    (heT0 : eTilde 0 = 0)
    (heT_succ : ∀ n < J₂ * N₂, eTilde (n + 1) = b • eTilde n + (f - b) • e n)
    (hh0 : h 0 = 0)
    (hh_succ : ∀ m < N₂,
      h (m + 1) = c • h m + (b ^ J₂ - c) • (e (m * J₂) - eTilde (m * J₂)))
    (heNext_block : ∀ m < N₂, ∀ s < J₂, eNext (m * J₂ + s) = eTilde (m * J₂ + s) + (b ^ s) • h m)
    (heNext_end : eNext (J₂ * N₂) = eTilde (J₂ * N₂) + h N₂)
    (hM0 : 0 ≤ M) (he_le : ∀ n ≤ J₂ * N₂, ‖e n‖ ≤ M) :
    ∀ n ≤ J₂ * N₂,
      ‖eNext n‖ ≤
        (|f - b| / (1 - b) + (1 + |f - b| / (1 - b)) * (|b ^ J₂ - c| / (1 - c))) * M := by
  set αM : ℝ := |f - b| / (1 - b); set θM : ℝ := |b ^ J₂ - c| / (1 - c)
  have h1mb : 0 < 1 - b := by linarith
  have h1mc : 0 < 1 - c := by linarith
  have hα_nn : 0 ≤ αM := div_nonneg (abs_nonneg _) h1mb.le
  have hθ_nn : 0 ≤ θM := div_nonneg (abs_nonneg _) h1mc.le
  have heT_bound : ∀ n ≤ J₂ * N₂, ‖eTilde n‖ ≤ αM * M := by
    intro n hn; induction n with
    | zero => rw [heT0, norm_zero]; positivity
    | succ r ih =>
      have hr_lt : r < J₂ * N₂ := Nat.lt_of_succ_le hn
      rw [heT_succ r hr_lt]
      calc ‖b • eTilde r + (f - b) • e r‖
          ≤ b * ‖eTilde r‖ + |f - b| * ‖e r‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_eq_abs]
        _ ≤ b * (αM * M) + |f - b| * M :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hr_lt.le) hb0)
              (mul_le_mul_of_nonneg_left (he_le r hr_lt.le) (abs_nonneg _))
        _ = αM * M := by
            rw [show |f - b| = (1 - b) * αM by dsimp [αM]; rw [mul_div_cancel₀ _ h1mb.ne']]; ring
  have hh_bound : ∀ m ≤ N₂, ‖h m‖ ≤ (1 + αM) * θM * M := by
    intro m hm; induction m with
    | zero => rw [hh0, norm_zero]; positivity
    | succ q ih =>
      have hq_lt : q < N₂ := Nat.lt_of_succ_le hm
      have hqJ_le : q * J₂ ≤ J₂ * N₂ := by
        rw [mul_comm J₂ N₂]; exact Nat.mul_le_mul_right J₂ hq_lt.le
      have hdiff_norm : ‖e (q * J₂) - eTilde (q * J₂)‖ ≤ (1 + αM) * M :=
        (norm_sub_le _ _).trans
          ((add_le_add (he_le _ hqJ_le) (heT_bound _ hqJ_le)).trans_eq (by ring))
      rw [hh_succ q hq_lt]
      calc ‖c • h q + (b ^ J₂ - c) • (e (q * J₂) - eTilde (q * J₂))‖
          ≤ c * ‖h q‖ + |b ^ J₂ - c| * ‖e (q * J₂) - eTilde (q * J₂)‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_eq_abs]
        _ ≤ c * ((1 + αM) * θM * M) + |b ^ J₂ - c| * ((1 + αM) * M) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hq_lt.le) hc0)
              (mul_le_mul_of_nonneg_left hdiff_norm (abs_nonneg _))
        _ = (1 + αM) * θM * M := by
            rw [show |b ^ J₂ - c| = (1 - c) * θM by dsimp [θM]; rw [mul_div_cancel₀ _ h1mc.ne']]
            ring
  intro n hn; rcases lt_or_eq_of_le hn with hn_lt | rfl
  · have hJ2_pos : 0 < J₂ := by omega
    have hdiv_mod : (n / J₂) * J₂ + n % J₂ = n := by rw [mul_comm]; exact Nat.div_add_mod n J₂
    have hm_lt : n / J₂ < N₂ := by rw [Nat.div_lt_iff_lt_mul hJ2_pos, mul_comm]; exact hn_lt
    rw [← hdiv_mod, heNext_block (n / J₂) hm_lt (n % J₂) (Nat.mod_lt n hJ2_pos), hdiv_mod]
    calc ‖eTilde n + (b ^ (n % J₂)) • h (n / J₂)‖
        ≤ ‖eTilde n‖ + b ^ (n % J₂) * ‖h (n / J₂)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb0 _)]
      _ ≤ ‖eTilde n‖ + 1 * ‖h (n / J₂)‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 hb1.le) (norm_nonneg _)) _
      _ ≤ αM * M + 1 * ((1 + αM) * θM * M) :=
          add_le_add (heT_bound n hn) (by simp [hh_bound (n / J₂) hm_lt.le])
      _ = (αM + (1 + αM) * θM) * M := by ring
  · rw [heNext_end]
    exact (norm_add_le _ _).trans
      ((add_le_add (heT_bound _ le_rfl) (hh_bound _ le_rfl)).trans_eq (by ring))

end ModalContraction

section RealWitnesses

/-- Nontrivial sharpness witness on `X = ℝ` at `J₂ = 2`, `N₂ = 1` (`z = 1`, so
`F₀ = e⁻¹`, `S₁ = 1/2`, `S₂ = 1/3`): the error-propagation operator `errorOp` is strictly nonzero
(requiring the full `N₁ = 2` steps to annihilate arbitrary initial errors). -/
theorem errorOp_real_witness_ne_zero :
    errorOp (Real.exp (-1) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 2 1 ≠ 0 := by
  intro hzero
  set F₀ : ℝ →L[ℝ] ℝ := Real.exp (-1) • ContinuousLinearMap.id ℝ ℝ
  set S₁ : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set S₂ : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let v : Fin (2 * 1) → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  have hv1 : errorOp F₀ S₁ S₂ 2 1 v ⟨1, by omega⟩ = 0 := by rw [hzero]; rfl
  have hcd : coarseDevLin F₀ S₁ S₂ 2 (extendZero v) 1 = 0 := by
    simp [coarseDevLin_succ, coarseDevLin_zero]
  have haux : auxErrLin F₀ S₁ (extendZero v) 2 = Real.exp (-1) - 1 / 2 := by
    have hv_ext1 : extendZero v 1 = 1 := by
      rw [extendZero_succ_of_lt (by omega : 0 < 2 * 1)]; rfl
    simp only [auxErrLin_succ, auxErrLin_zero, extendZero_zero, hv_ext1, map_zero, zero_add,
      F₀, S₁, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  rw [errorOp_apply, errorStepSeq_def] at hv1
  simp only [Nat.reduceAdd, Nat.mod_self, pow_zero, Nat.div_self zero_lt_two,
    hcd, haux, map_zero, add_zero] at hv1
  linarith [Real.exp_neg_one_lt_half]

/-- Nilpotency at exact index `2` for the concrete `ℝ` witness: `errorOp ^ 2 = 0` while
`errorOp ≠ 0`. -/
theorem errorOp_real_witness_sq_eq_zero :
    errorOp (Real.exp (-1) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 2 1 ^ 2 = 0 :=
  errorOp_pow_eq_zero _ _ _ (by omega) 1

end RealWitnesses

end NumericalAnalysis.MGRIT
