module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fortescue Symmetrical Components for Three-Phase Power Systems

Reusable mathematical infrastructure for Fortescue symmetrical-component analysis in
three-phase power systems and optimal power flow: the primitive cube root of unity
`a = exp (i * 2π / 3)` (`fortescuePhaseShift`), the Fortescue transformation matrix
`fortescueMatrix` (`A`) and its explicit inverse `fortescueInvMatrix` (`A⁻¹`), sequence-to-phase
and phase-to-sequence impedance transformations (`phaseImpedanceOfSeq`, `seqImpedanceOfPhase`),
sequence extraction maps (`zeroSeq`, `posSeq`, `negSeq`, `seqVector`), balanced
positive-sequence voltage phasors (`balancedPosSeq`), and the voltage unbalance factor
(`vufSqRatio`, `IsVufBounded`).

## Main definitions

- `PaperLib.Optimization.ThreePhasePowerFlow.fortescuePhaseShift`: primitive cube root of unity
  `a = exp (i * 2π / 3)`.
- `PaperLib.Optimization.ThreePhasePowerFlow.fortescueMatrix`,
  `PaperLib.Optimization.ThreePhasePowerFlow.fortescueInvMatrix`: the `3 × 3` Fortescue
  transformation matrix `A` and its explicit inverse `A⁻¹`.
- `PaperLib.Optimization.ThreePhasePowerFlow.phaseImpedanceOfSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.seqImpedanceOfPhase`: sequence-to-phase and
  phase-to-sequence similarity transforms on `3 × 3` complex matrices.
- `PaperLib.Optimization.ThreePhasePowerFlow.zeroSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.posSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.negSeq`,
  `PaperLib.Optimization.ThreePhasePowerFlow.seqVector`: zero-, positive-, and negative-sequence
  extraction maps and assembled sequence vector.
- `PaperLib.Optimization.ThreePhasePowerFlow.balancedPosSeq`: balanced positive-sequence
  three-phase phasor `![u, u * a ^ 2, u * a]`.
- `PaperLib.Optimization.ThreePhasePowerFlow.vufSqRatio`,
  `PaperLib.Optimization.ThreePhasePowerFlow.IsVufBounded`: squared voltage unbalance factor and
  guarded VUF constraint (`posSeq v ≠ 0 ∧ vufSqRatio v ≤ vufMax ^ 2`).

## Main results

- **Fortescue phase-shift operator**:
  `PaperLib.Optimization.ThreePhasePowerFlow.fortescuePhaseShift_re`, `fortescuePhaseShift_im`,
  `fortescuePhaseShift_sq_re`, `fortescuePhaseShift_sq_im`, `fortescuePhaseShift_cube`,
  `fortescuePhaseShift_sum_eq_zero`, `fortescuePhaseShift_ne_zero`, `norm_fortescuePhaseShift`,
  `normSq_fortescuePhaseShift`, `fortescuePhaseShift_conj`, `fortescuePhaseShift_sq_conj`,
  `fortescuePhaseShift_inv`, `fortescuePhaseShift_sq_eq_exp_neg`.
- **Fortescue transformation and inverse**:
  `PaperLib.Optimization.ThreePhasePowerFlow.fortescueMatrix_transpose`,
  `fortescueInvMatrix_eq_third_conjTranspose`, `fortescueMatrix_mul_inv`,
  `fortescueInvMatrix_mul`, `isUnit_fortescueMatrix`, `fortescueMatrix_inv_eq`.
- **Sequence impedance transformations and decoupling**:
  `PaperLib.Optimization.ThreePhasePowerFlow.phaseImpedanceOfSeq_diagonal`,
  `phaseImpedanceOfSeq_diagonal_of_eq`, `isSymm_phaseImpedanceOfSeq_diagonal_iff`,
  `seqImpedanceOfPhase_of_balanced_phase`.
- **Sequence components and balanced phasors**:
  `PaperLib.Optimization.ThreePhasePowerFlow.fortescueInvMatrix_mulVec_eq_seqVector`,
  `fortescueMatrix_mulVec_seqVector`, `balancedPosSeq_one_eq_exp_neg`,
  `balancedPosSeq_two_eq_exp_pos`, `norm_balancedPosSeq`, `normSq_balancedPosSeq`,
  `zeroSeq_balancedPosSeq`, `posSeq_balancedPosSeq`, `negSeq_balancedPosSeq`,
  `phaseImpedanceOfSeq_diagonal_mulVec_balancedPosSeq`.
- **Voltage unbalance factor**:
  `PaperLib.Optimization.ThreePhasePowerFlow.vufSqRatio_eq_div_seq`, `isVufBounded_iff_norm_le`,
  `vufSqRatio_balancedPosSeq`, `isVufBounded_balancedPosSeq`, `exists_unbalanced_isVufBounded`,
  `not_isVufBounded_negSeq_only` (an unbalanced witness identity is verified as a `private`
  theorem).

## References

- Steven H. Low, *Convex Relaxation of Optimal Power Flow: Part I: Formulations and Equivalence*,
  IEEE Trans. Control Netw. Syst. **1** (2014), 15–27. DOI `10.1109/tcns.2014.2309732`.
- Steven H. Low, *Convex relaxation of optimal power flow: A tutorial*, in *2013 IREP Symposium
  Bulk Power System Dynamics and Control - IX*, IEEE (2013), 1–15.
  DOI `10.1109/irep.2013.6629391`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press
  (2004). ISBN `978-0-521-83378-3`.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press
  (2012). ISBN `978-0-521-54823-6`.
-/

public section

open scoped Matrix ComplexConjugate

namespace PaperLib.Optimization.ThreePhasePowerFlow

/-! ### Fortescue phase-shift operator `a` -/

/-- The Fortescue `120°` phase-shift operator `a = exp (i * 2π / 3) : ℂ`. -/
@[expose] noncomputable def fortescuePhaseShift : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / 3))

/-- Unfolding identity for `fortescuePhaseShift`. -/
lemma fortescuePhaseShift_def :
    fortescuePhaseShift = Complex.exp (Complex.I * (2 * Real.pi / 3)) := rfl

private lemma fortescuePhaseShift_eq_cos_add_sin :
    fortescuePhaseShift =
      ((Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
  rw [fortescuePhaseShift_def, mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.exp_ofReal_mul_I]

/-- The real part of `fortescuePhaseShift` equals `-(1 / 2)`. -/
theorem fortescuePhaseShift_re : fortescuePhaseShift.re = -(1 / 2) := by
  rw [fortescuePhaseShift_eq_cos_add_sin]
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  simp [h, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The imaginary part of `fortescuePhaseShift` equals `Real.sqrt 3 / 2`. -/
theorem fortescuePhaseShift_im : fortescuePhaseShift.im = Real.sqrt 3 / 2 := by
  rw [fortescuePhaseShift_eq_cos_add_sin]
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  simp [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- The real part of `fortescuePhaseShift ^ 2` equals `-(1 / 2)`. -/
theorem fortescuePhaseShift_sq_re : (fortescuePhaseShift ^ 2).re = -(1 / 2) := by
  rw [sq, Complex.mul_re, fortescuePhaseShift_re, fortescuePhaseShift_im]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The imaginary part of `fortescuePhaseShift ^ 2` equals `-(Real.sqrt 3 / 2)`. -/
theorem fortescuePhaseShift_sq_im : (fortescuePhaseShift ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [sq, Complex.mul_im, fortescuePhaseShift_re, fortescuePhaseShift_im]; ring

/-- The Fortescue operator satisfies `a ^ 3 = 1`. -/
@[simp] theorem fortescuePhaseShift_cube : fortescuePhaseShift ^ 3 = 1 := by
  apply Complex.ext_iff.2
  have hre : (fortescuePhaseShift ^ 3).re = 1 := by
    rw [pow_succ, Complex.mul_re, fortescuePhaseShift_sq_re, fortescuePhaseShift_sq_im,
      fortescuePhaseShift_re, fortescuePhaseShift_im]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have him : (fortescuePhaseShift ^ 3).im = 0 := by
    rw [pow_succ, Complex.mul_im, fortescuePhaseShift_sq_re, fortescuePhaseShift_sq_im,
      fortescuePhaseShift_re, fortescuePhaseShift_im]; ring
  simp [hre, him]

/-- The three cube roots of unity sum to zero: `1 + a + a ^ 2 = 0`. -/
@[simp] theorem fortescuePhaseShift_sum_eq_zero :
    1 + fortescuePhaseShift + fortescuePhaseShift ^ 2 = 0 := by
  apply Complex.ext_iff.2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, fortescuePhaseShift_re, fortescuePhaseShift_im, fortescuePhaseShift_sq_re,
    fortescuePhaseShift_sq_im]
  norm_num

/-- The Fortescue phase-shift operator is nonzero. -/
@[simp] lemma fortescuePhaseShift_ne_zero : fortescuePhaseShift ≠ 0 :=
  Complex.exp_ne_zero _

/-- The Fortescue phase-shift operator lies on the unit circle (`‖a‖ = 1`). -/
@[simp] theorem norm_fortescuePhaseShift : ‖fortescuePhaseShift‖ = 1 := by
  rw [fortescuePhaseShift_def, mul_comm, ← Complex.ofReal_ofNat, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared modulus of `fortescuePhaseShift` equals `1`. -/
@[simp] theorem normSq_fortescuePhaseShift : Complex.normSq fortescuePhaseShift = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_fortescuePhaseShift, one_pow]

/-- Complex conjugation sends `a` to `a ^ 2`: `star a = a ^ 2`. -/
theorem fortescuePhaseShift_conj : star fortescuePhaseShift = fortescuePhaseShift ^ 2 := by
  apply Complex.ext_iff.2
  simp [fortescuePhaseShift_re, fortescuePhaseShift_im,
    fortescuePhaseShift_sq_re, fortescuePhaseShift_sq_im]

/-- Complex conjugation sends `a ^ 2` back to `a`: `star (a ^ 2) = a`. -/
theorem fortescuePhaseShift_sq_conj : star (fortescuePhaseShift ^ 2) = fortescuePhaseShift := by
  rw [← fortescuePhaseShift_conj, star_star]

/-- The multiplicative inverse of `a` is `a ^ 2`. -/
@[simp] theorem fortescuePhaseShift_inv : fortescuePhaseShift⁻¹ = fortescuePhaseShift ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', fortescuePhaseShift_cube])

/-- The multiplicative inverse of `a ^ 2` is `a`. -/
theorem fortescuePhaseShift_sq_inv : (fortescuePhaseShift ^ 2)⁻¹ = fortescuePhaseShift :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ, fortescuePhaseShift_cube])

/-- `a ^ 2` equals the `-120°` exponential `Complex.exp (-Complex.I * (2 * Real.pi / 3))`. -/
theorem fortescuePhaseShift_sq_eq_exp_neg :
    fortescuePhaseShift ^ 2 = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
  rw [← fortescuePhaseShift_inv, fortescuePhaseShift_def, ← Complex.exp_neg]
  congr 1; ring

private lemma fortescuePhaseShift_sub_sq_ne_zero :
    fortescuePhaseShift - fortescuePhaseShift ^ 2 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.zero_im, fortescuePhaseShift_im,
    fortescuePhaseShift_sq_im] at him
  have hsqrt : Real.sqrt 3 = 0 := by linarith
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Fortescue transformation matrix and inverse -/

/-- The `3 × 3` Fortescue symmetrical-component transformation matrix `A`, mapping sequence
quantities `(V₀, V₁, V₂)` to phase quantities `(V_a, V_b, V_c)`. -/
@[expose] noncomputable def fortescueMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 1 => fortescuePhaseShift ^ 2
    | 1, 2 => fortescuePhaseShift
    | 2, 1 => fortescuePhaseShift
    | 2, 2 => fortescuePhaseShift ^ 2
    | _, _ => 1

/-- Unfolding identity for `fortescueMatrix`. -/
lemma fortescueMatrix_def :
    fortescueMatrix = Matrix.of fun i j ↦
      match i.val, j.val with
      | 1, 1 => fortescuePhaseShift ^ 2
      | 1, 2 => fortescuePhaseShift
      | 2, 1 => fortescuePhaseShift
      | 2, 2 => fortescuePhaseShift ^ 2
      | _, _ => 1 := rfl

/-- The explicit inverse Fortescue transformation matrix `A⁻¹`, mapping phase quantities
`(V_a, V_b, V_c)` to sequence quantities `(V₀, V₁, V₂)`. -/
@[expose] noncomputable def fortescueInvMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 : ℂ)⁻¹ • Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 1 => fortescuePhaseShift
    | 1, 2 => fortescuePhaseShift ^ 2
    | 2, 1 => fortescuePhaseShift ^ 2
    | 2, 2 => fortescuePhaseShift
    | _, _ => 1

/-- Unfolding identity for `fortescueInvMatrix`. -/
lemma fortescueInvMatrix_def :
    fortescueInvMatrix = (3 : ℂ)⁻¹ • Matrix.of fun i j ↦
      match i.val, j.val with
      | 1, 1 => fortescuePhaseShift
      | 1, 2 => fortescuePhaseShift ^ 2
      | 2, 1 => fortescuePhaseShift ^ 2
      | 2, 2 => fortescuePhaseShift
      | _, _ => 1 := rfl

@[simp] lemma fortescueMatrix_zero_row (j : Fin 3) : fortescueMatrix 0 j = 1 := by
  fin_cases j <;> rfl

@[simp] lemma fortescueMatrix_zero_col (i : Fin 3) : fortescueMatrix i 0 = 1 := by
  fin_cases i <;> rfl

@[simp] lemma fortescueMatrix_one_one : fortescueMatrix 1 1 = fortescuePhaseShift ^ 2 := rfl

@[simp] lemma fortescueMatrix_one_two : fortescueMatrix 1 2 = fortescuePhaseShift := rfl

@[simp] lemma fortescueMatrix_two_one : fortescueMatrix 2 1 = fortescuePhaseShift := rfl

@[simp] lemma fortescueMatrix_two_two : fortescueMatrix 2 2 = fortescuePhaseShift ^ 2 := rfl

@[simp] lemma fortescueInvMatrix_zero_row (j : Fin 3) : fortescueInvMatrix 0 j = (3 : ℂ)⁻¹ := by
  fin_cases j <;> simp [fortescueInvMatrix]

@[simp] lemma fortescueInvMatrix_zero_col (i : Fin 3) : fortescueInvMatrix i 0 = (3 : ℂ)⁻¹ := by
  fin_cases i <;> simp [fortescueInvMatrix]

@[simp] lemma fortescueInvMatrix_one_one :
    fortescueInvMatrix 1 1 = (3 : ℂ)⁻¹ * fortescuePhaseShift := by simp [fortescueInvMatrix]

@[simp] lemma fortescueInvMatrix_one_two :
    fortescueInvMatrix 1 2 = (3 : ℂ)⁻¹ * fortescuePhaseShift ^ 2 := by simp [fortescueInvMatrix]

@[simp] lemma fortescueInvMatrix_two_one :
    fortescueInvMatrix 2 1 = (3 : ℂ)⁻¹ * fortescuePhaseShift ^ 2 := by simp [fortescueInvMatrix]

@[simp] lemma fortescueInvMatrix_two_two :
    fortescueInvMatrix 2 2 = (3 : ℂ)⁻¹ * fortescuePhaseShift := by simp [fortescueInvMatrix]

/-- The Fortescue matrix is symmetric: `Aᵀ = A`. -/
@[simp] theorem fortescueMatrix_transpose : fortescueMatrixᵀ = fortescueMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The inverse Fortescue matrix is symmetric: `(A⁻¹)ᵀ = A⁻¹`. -/
@[simp] theorem fortescueInvMatrix_transpose : fortescueInvMatrixᵀ = fortescueInvMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The inverse Fortescue matrix equals one third of the conjugate transpose of `A`:
`fortescueInvMatrix = (3 : ℂ)⁻¹ • fortescueMatrixᴴ`. -/
theorem fortescueInvMatrix_eq_third_conjTranspose :
    fortescueInvMatrix = (3 : ℂ)⁻¹ • fortescueMatrixᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      fortescueInvMatrix_zero_row, fortescueInvMatrix_zero_col,
      fortescueInvMatrix_one_one, fortescueInvMatrix_one_two,
      fortescueInvMatrix_two_one, fortescueInvMatrix_two_two,
      fortescueMatrix_zero_row, fortescueMatrix_zero_col,
      fortescueMatrix_one_one, fortescueMatrix_one_two,
      fortescueMatrix_two_one, fortescueMatrix_two_two,
      star_one, mul_one, fortescuePhaseShift_conj, fortescuePhaseShift_sq_conj]

private lemma fortescue_pow_four : fortescuePhaseShift ^ 4 = fortescuePhaseShift := by
  calc
    fortescuePhaseShift ^ 4 = fortescuePhaseShift ^ 3 * fortescuePhaseShift := by ring
    _ = fortescuePhaseShift := by rw [fortescuePhaseShift_cube, one_mul]

/-- Right-inverse identity for the Fortescue matrix: `fortescueMatrix * fortescueInvMatrix = 1`. -/
@[simp]
theorem fortescueMatrix_mul_inv : fortescueMatrix * fortescueInvMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.reduceEq, ↓reduceIte,
      fortescueMatrix_zero_row, fortescueMatrix_zero_col, fortescueMatrix_one_one,
      fortescueMatrix_one_two, fortescueMatrix_two_one, fortescueMatrix_two_two,
      fortescueInvMatrix_zero_row, fortescueInvMatrix_zero_col, fortescueInvMatrix_one_one,
      fortescueInvMatrix_one_two, fortescueInvMatrix_two_one, fortescueInvMatrix_two_two]
  all_goals
    first
    | ring1
    | linear_combination (2 / 3 : ℂ) * fortescuePhaseShift_cube
    | linear_combination (1 / 3 : ℂ) * fortescuePhaseShift_sum_eq_zero
    | linear_combination (1 / 3 : ℂ) * fortescue_pow_four +
        (1 / 3 : ℂ) * fortescuePhaseShift_sum_eq_zero

/-- Left-inverse identity for the Fortescue matrix: `fortescueInvMatrix * fortescueMatrix = 1`. -/
@[simp]
theorem fortescueInvMatrix_mul : fortescueInvMatrix * fortescueMatrix = 1 := by
  rw [_root_.mul_eq_one_comm]
  exact fortescueMatrix_mul_inv

/-- The Fortescue matrix is invertible (`IsUnit fortescueMatrix`). -/
theorem isUnit_fortescueMatrix : IsUnit fortescueMatrix :=
  isUnit_iff_exists_inv.mpr ⟨fortescueInvMatrix, fortescueMatrix_mul_inv⟩

/-- The inverse Fortescue matrix is invertible (`IsUnit fortescueInvMatrix`). -/
theorem isUnit_fortescueInvMatrix : IsUnit fortescueInvMatrix :=
  isUnit_iff_exists_inv.mpr ⟨fortescueMatrix, fortescueInvMatrix_mul⟩

/-- Matrix inversion identifies `fortescueMatrix⁻¹` with `fortescueInvMatrix`. -/
@[simp]
theorem fortescueMatrix_inv_eq : fortescueMatrix⁻¹ = fortescueInvMatrix :=
  Matrix.inv_eq_right_inv fortescueMatrix_mul_inv

/-- Matrix inversion identifies `fortescueInvMatrix⁻¹` with `fortescueMatrix`. -/
@[simp]
theorem fortescueInvMatrix_inv_eq : fortescueInvMatrix⁻¹ = fortescueMatrix :=
  Matrix.inv_eq_right_inv fortescueInvMatrix_mul

/-! ### Sequence and phase impedance similarity transforms -/

/-- Phase-domain impedance matrix `Z_abc = A * Z_012 * A⁻¹` corresponding to sequence impedance
matrix `Z_012`. -/
@[expose] noncomputable def phaseImpedanceOfSeq (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fortescueMatrix * Z * fortescueInvMatrix

/-- Sequence-domain impedance matrix `Z_012 = A⁻¹ * Z_abc * A` corresponding to phase impedance
matrix `Z_abc`. -/
@[expose] noncomputable def seqImpedanceOfPhase (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fortescueInvMatrix * Z * fortescueMatrix

/-- Unfolding identity for `phaseImpedanceOfSeq`. -/
lemma phaseImpedanceOfSeq_def (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq Z = fortescueMatrix * Z * fortescueInvMatrix := rfl

/-- Unfolding identity for `seqImpedanceOfPhase`. -/
lemma seqImpedanceOfPhase_def (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase Z = fortescueInvMatrix * Z * fortescueMatrix := rfl

/-- `phaseImpedanceOfSeq` expressed using `fortescueMatrix⁻¹`. -/
lemma phaseImpedanceOfSeq_eq_mul_inv (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq Z = fortescueMatrix * Z * fortescueMatrix⁻¹ := by
  rw [phaseImpedanceOfSeq_def, fortescueMatrix_inv_eq]

/-- `seqImpedanceOfPhase` expressed using `fortescueMatrix⁻¹`. -/
lemma seqImpedanceOfPhase_eq_inv_mul (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase Z = fortescueMatrix⁻¹ * Z * fortescueMatrix := by
  rw [seqImpedanceOfPhase_def, fortescueMatrix_inv_eq]

/-- Converting sequence impedance to phase impedance and back recovers the original matrix. -/
@[simp] theorem seqImpedanceOfPhase_phaseImpedanceOfSeq (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (phaseImpedanceOfSeq Z) = Z := by
  rw [seqImpedanceOfPhase_def, phaseImpedanceOfSeq_def]
  calc
    fortescueInvMatrix * (fortescueMatrix * Z * fortescueInvMatrix) * fortescueMatrix =
        (fortescueInvMatrix * fortescueMatrix) * Z * (fortescueInvMatrix * fortescueMatrix) := by
          simp only [Matrix.mul_assoc]
    _ = Z := by simp

/-- Converting phase impedance to sequence impedance and back recovers the original matrix. -/
@[simp] theorem phaseImpedanceOfSeq_seqImpedanceOfPhase (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (seqImpedanceOfPhase Z) = Z := by
  rw [phaseImpedanceOfSeq_def, seqImpedanceOfPhase_def]
  calc
    fortescueMatrix * (fortescueInvMatrix * Z * fortescueMatrix) * fortescueInvMatrix =
        (fortescueMatrix * fortescueInvMatrix) * Z * (fortescueMatrix * fortescueInvMatrix) := by
          simp only [Matrix.mul_assoc]
    _ = Z := by simp

@[simp] lemma phaseImpedanceOfSeq_zero : phaseImpedanceOfSeq 0 = 0 := by
  simp [phaseImpedanceOfSeq_def]

@[simp] lemma seqImpedanceOfPhase_zero : seqImpedanceOfPhase 0 = 0 := by
  simp [seqImpedanceOfPhase_def]

@[simp] lemma phaseImpedanceOfSeq_one : phaseImpedanceOfSeq 1 = 1 := by
  simp [phaseImpedanceOfSeq_def]

@[simp] lemma seqImpedanceOfPhase_one : seqImpedanceOfPhase 1 = 1 := by
  simp [seqImpedanceOfPhase_def]

@[simp] lemma phaseImpedanceOfSeq_add (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (Z₁ + Z₂) = phaseImpedanceOfSeq Z₁ + phaseImpedanceOfSeq Z₂ := by
  simp [phaseImpedanceOfSeq_def, Matrix.mul_add, Matrix.add_mul]

@[simp] lemma seqImpedanceOfPhase_add (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (Z₁ + Z₂) = seqImpedanceOfPhase Z₁ + seqImpedanceOfPhase Z₂ := by
  simp [seqImpedanceOfPhase_def, Matrix.mul_add, Matrix.add_mul]

@[simp] lemma phaseImpedanceOfSeq_neg (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (-Z) = -phaseImpedanceOfSeq Z := by simp [phaseImpedanceOfSeq_def]

@[simp] lemma seqImpedanceOfPhase_neg (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (-Z) = -seqImpedanceOfPhase Z := by simp [seqImpedanceOfPhase_def]

@[simp] lemma phaseImpedanceOfSeq_sub (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (Z₁ - Z₂) = phaseImpedanceOfSeq Z₁ - phaseImpedanceOfSeq Z₂ := by
  simp [phaseImpedanceOfSeq_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp] lemma seqImpedanceOfPhase_sub (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (Z₁ - Z₂) = seqImpedanceOfPhase Z₁ - seqImpedanceOfPhase Z₂ := by
  simp [seqImpedanceOfPhase_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp] lemma phaseImpedanceOfSeq_smul (c : ℂ) (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (c • Z) = c • phaseImpedanceOfSeq Z := by simp [phaseImpedanceOfSeq_def]

@[simp] lemma seqImpedanceOfPhase_smul (c : ℂ) (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (c • Z) = c • seqImpedanceOfPhase Z := by simp [seqImpedanceOfPhase_def]

@[simp] lemma phaseImpedanceOfSeq_mul (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq (Z₁ * Z₂) = phaseImpedanceOfSeq Z₁ * phaseImpedanceOfSeq Z₂ := by
  rw [phaseImpedanceOfSeq_def, phaseImpedanceOfSeq_def, phaseImpedanceOfSeq_def]
  calc
    fortescueMatrix * (Z₁ * Z₂) * fortescueInvMatrix =
        fortescueMatrix * Z₁ * (fortescueInvMatrix * fortescueMatrix) * Z₂ *
          fortescueInvMatrix := by
          simp only [fortescueInvMatrix_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = (fortescueMatrix * Z₁ * fortescueInvMatrix) *
          (fortescueMatrix * Z₂ * fortescueInvMatrix) := by simp only [Matrix.mul_assoc]

@[simp] lemma seqImpedanceOfPhase_mul (Z₁ Z₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase (Z₁ * Z₂) = seqImpedanceOfPhase Z₁ * seqImpedanceOfPhase Z₂ := by
  rw [seqImpedanceOfPhase_def, seqImpedanceOfPhase_def, seqImpedanceOfPhase_def]
  calc
    fortescueInvMatrix * (Z₁ * Z₂) * fortescueMatrix =
        fortescueInvMatrix * Z₁ * (fortescueMatrix * fortescueInvMatrix) * Z₂ *
          fortescueMatrix := by
          simp only [fortescueMatrix_mul_inv, Matrix.mul_one, Matrix.mul_assoc]
    _ = (fortescueInvMatrix * Z₁ * fortescueMatrix) *
          (fortescueInvMatrix * Z₂ * fortescueMatrix) := by simp only [Matrix.mul_assoc]

@[simp] lemma phaseImpedanceOfSeq_pow (Z : Matrix (Fin 3) (Fin 3) ℂ) (n : ℕ) :
    phaseImpedanceOfSeq (Z ^ n) = phaseImpedanceOfSeq Z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma seqImpedanceOfPhase_pow (Z : Matrix (Fin 3) (Fin 3) ℂ) (n : ℕ) :
    seqImpedanceOfPhase (Z ^ n) = seqImpedanceOfPhase Z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] lemma det_phaseImpedanceOfSeq (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    (phaseImpedanceOfSeq Z).det = Z.det := by
  rw [phaseImpedanceOfSeq_def, Matrix.det_mul, Matrix.det_mul]
  have hdet : fortescueMatrix.det * fortescueInvMatrix.det = 1 := by
    rw [← Matrix.det_mul, fortescueMatrix_mul_inv, Matrix.det_one]
  calc
    fortescueMatrix.det * Z.det * fortescueInvMatrix.det =
        (fortescueMatrix.det * fortescueInvMatrix.det) * Z.det := by ring
    _ = Z.det := by rw [hdet, one_mul]

@[simp] lemma det_seqImpedanceOfPhase (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    (seqImpedanceOfPhase Z).det = Z.det := by
  conv_rhs => rw [← phaseImpedanceOfSeq_seqImpedanceOfPhase Z, det_phaseImpedanceOfSeq]

lemma isUnit_phaseImpedanceOfSeq_iff (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    IsUnit (phaseImpedanceOfSeq Z) ↔ IsUnit Z := by simp [Matrix.isUnit_iff_isUnit_det]

lemma isUnit_seqImpedanceOfPhase_iff (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    IsUnit (seqImpedanceOfPhase Z) ↔ IsUnit Z := by simp [Matrix.isUnit_iff_isUnit_det]

/-- `phaseImpedanceOfSeq` commutes with matrix inversion (including the singular totalized case). -/
@[simp]
theorem phaseImpedanceOfSeq_inv (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq Z⁻¹ = (phaseImpedanceOfSeq Z)⁻¹ := by
  by_cases h : IsUnit Z.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← phaseImpedanceOfSeq_mul, Matrix.mul_nonsing_inv Z h, phaseImpedanceOfSeq_one]
  · have h' : ¬ IsUnit (phaseImpedanceOfSeq Z).det := by simpa using h
    rw [Matrix.nonsing_inv_apply_not_isUnit Z h, phaseImpedanceOfSeq_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ h']

/-- `seqImpedanceOfPhase` commutes with matrix inversion (including the singular totalized case). -/
@[simp]
theorem seqImpedanceOfPhase_inv (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    seqImpedanceOfPhase Z⁻¹ = (seqImpedanceOfPhase Z)⁻¹ := by
  by_cases h : IsUnit Z.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← seqImpedanceOfPhase_mul, Matrix.mul_nonsing_inv Z h, seqImpedanceOfPhase_one]
  · have h' : ¬ IsUnit (seqImpedanceOfPhase Z).det := by simpa using h
    rw [Matrix.nonsing_inv_apply_not_isUnit Z h, seqImpedanceOfPhase_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ h']

/-- `phaseImpedanceOfSeq` is injective on `3 × 3` complex matrices. -/
theorem phaseImpedanceOfSeq_injective : Function.Injective phaseImpedanceOfSeq :=
  Function.LeftInverse.injective seqImpedanceOfPhase_phaseImpedanceOfSeq

/-- `seqImpedanceOfPhase` is injective on `3 × 3` complex matrices. -/
theorem seqImpedanceOfPhase_injective : Function.Injective seqImpedanceOfPhase :=
  Function.LeftInverse.injective phaseImpedanceOfSeq_seqImpedanceOfPhase

/-- Equivalence between `phaseImpedanceOfSeq Z012 = Zabc` and `Z012 = seqImpedanceOfPhase Zabc`. -/
lemma phaseImpedanceOfSeq_eq_iff (Z012 Zabc : Matrix (Fin 3) (Fin 3) ℂ) :
    phaseImpedanceOfSeq Z012 = Zabc ↔ Z012 = seqImpedanceOfPhase Zabc :=
  ⟨fun h ↦ by rw [← h, seqImpedanceOfPhase_phaseImpedanceOfSeq],
   fun h ↦ by rw [h, phaseImpedanceOfSeq_seqImpedanceOfPhase]⟩

/-- Explicit circulant formula for the phase-domain impedance matrix `A * diagonal d * A⁻¹`
associated with a diagonal sequence impedance matrix `diagonal d`. -/
theorem phaseImpedanceOfSeq_diagonal (d : Fin 3 → ℂ) :
    phaseImpedanceOfSeq (Matrix.diagonal d) =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => (3 : ℂ)⁻¹ * (d 0 + d 1 + d 2)
        | 0, 1 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift * d 1 + fortescuePhaseShift ^ 2 * d 2)
        | 0, 2 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift ^ 2 * d 1 + fortescuePhaseShift * d 2)
        | 1, 0 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift ^ 2 * d 1 + fortescuePhaseShift * d 2)
        | 1, 1 => (3 : ℂ)⁻¹ * (d 0 + d 1 + d 2)
        | 1, 2 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift * d 1 + fortescuePhaseShift ^ 2 * d 2)
        | 2, 0 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift * d 1 + fortescuePhaseShift ^ 2 * d 2)
        | 2, 1 => (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift ^ 2 * d 1 + fortescuePhaseShift * d 2)
        | 2, 2 => (3 : ℂ)⁻¹ * (d 0 + d 1 + d 2)
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      phaseImpedanceOfSeq_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.of_apply, fortescueMatrix_zero_row, fortescueMatrix_zero_col,
      fortescueMatrix_one_one, fortescueMatrix_one_two, fortescueMatrix_two_one,
      fortescueMatrix_two_two, fortescueInvMatrix_zero_row, fortescueInvMatrix_zero_col,
      fortescueInvMatrix_one_one, fortescueInvMatrix_one_two, fortescueInvMatrix_two_one,
      fortescueInvMatrix_two_two, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]
  all_goals
    first
    | ring1
    | linear_combination (1 / 3 : ℂ) * (d 1 + d 2) * fortescuePhaseShift_cube
    | linear_combination (1 / 3 : ℂ) * d 1 * fortescue_pow_four
    | linear_combination (1 / 3 : ℂ) * d 2 * fortescue_pow_four

/-- When positive- and negative-sequence impedances coincide (`d 1 = d 2`), the phase impedance
matrix `phaseImpedanceOfSeq (diagonal d)` is symmetric with equal diagonal entries
`(3 : ℂ)⁻¹ * (d 0 + 2 * d 1)` and equal off-diagonal entries `(3 : ℂ)⁻¹ * (d 0 - d 1)`. -/
theorem phaseImpedanceOfSeq_diagonal_of_eq {d : Fin 3 → ℂ} (h : d 1 = d 2) :
    phaseImpedanceOfSeq (Matrix.diagonal d) =
      Matrix.of fun i j ↦
        if i = j then (3 : ℂ)⁻¹ * (d 0 + 2 * d 1) else (3 : ℂ)⁻¹ * (d 0 - d 1) := by
  rw [phaseImpedanceOfSeq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, ← h]
  all_goals
    first
    | ring1
    | linear_combination (1 / 3 : ℂ) * d 1 * fortescuePhaseShift_sum_eq_zero

/-- For a diagonal sequence impedance matrix `diagonal d`, the transformed phase impedance matrix
`phaseImpedanceOfSeq (diagonal d)` is symmetric if and only if `d 1 = d 2`. -/
theorem isSymm_phaseImpedanceOfSeq_diagonal_iff (d : Fin 3 → ℂ) :
    (phaseImpedanceOfSeq (Matrix.diagonal d)).IsSymm ↔ d 1 = d 2 := by
  constructor
  · intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    simp only [Matrix.transpose_apply, phaseImpedanceOfSeq_diagonal, Matrix.of_apply] at h01
    change (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift ^ 2 * d 1 + fortescuePhaseShift * d 2) =
      (3 : ℂ)⁻¹ * (d 0 + fortescuePhaseShift * d 1 + fortescuePhaseShift ^ 2 * d 2) at h01
    have hmul : (fortescuePhaseShift - fortescuePhaseShift ^ 2) * (d 1 - d 2) = 0 := by
      linear_combination -(3 : ℂ) * h01
    rcases mul_eq_zero.mp hmul with h0 | h12
    · exact absurd h0 fortescuePhaseShift_sub_sq_ne_zero
    · exact sub_eq_zero.mp h12
  · intro h
    rw [phaseImpedanceOfSeq_diagonal_of_eq h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Sequence decoupling theorem: every balanced symmetric three-phase impedance matrix with diagonal
`zs` and off-diagonal `zm` transforms via `seqImpedanceOfPhase` to the diagonal matrix
`Matrix.diagonal ![zs + 2 * zm, zs - zm, zs - zm]`. -/
theorem seqImpedanceOfPhase_of_balanced_phase (zs zm : ℂ) :
    seqImpedanceOfPhase (Matrix.of fun i j : Fin 3 ↦ if i = j then zs else zm) =
      Matrix.diagonal ![zs + 2 * zm, zs - zm, zs - zm] := by
  symm
  rw [← phaseImpedanceOfSeq_eq_iff]
  have h12 : (![zs + 2 * zm, zs - zm, zs - zm] : Fin 3 → ℂ) 1 =
      (![zs + 2 * zm, zs - zm, zs - zm] : Fin 3 → ℂ) 2 := rfl
  rw [phaseImpedanceOfSeq_diagonal_of_eq h12]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-! ### Sequence extraction maps on three-phase phasors -/

/-- Zero-sequence component `V₀ = (1 / 3) * (v₀ + v₁ + v₂)` of a three-phase vector `v`. -/
@[expose] noncomputable def zeroSeq (v : Fin 3 → ℂ) : ℂ :=
  (3 : ℂ)⁻¹ * (v 0 + v 1 + v 2)

/-- Positive-sequence component `V₁ = (1 / 3) * (v₀ + a * v₁ + a² * v₂)` of a three-phase
vector `v`. -/
@[expose] noncomputable def posSeq (v : Fin 3 → ℂ) : ℂ :=
  (3 : ℂ)⁻¹ * (v 0 + fortescuePhaseShift * v 1 + fortescuePhaseShift ^ 2 * v 2)

/-- Negative-sequence component `V₂ = (1 / 3) * (v₀ + a² * v₁ + a * v₂)` of a three-phase
vector `v`. -/
@[expose] noncomputable def negSeq (v : Fin 3 → ℂ) : ℂ :=
  (3 : ℂ)⁻¹ * (v 0 + fortescuePhaseShift ^ 2 * v 1 + fortescuePhaseShift * v 2)

/-- The sequence-component vector `![zeroSeq v, posSeq v, negSeq v]` of a three-phase vector
`v : Fin 3 → ℂ`. -/
@[expose] noncomputable def seqVector (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![zeroSeq v, posSeq v, negSeq v]

lemma zeroSeq_def (v : Fin 3 → ℂ) : zeroSeq v = (3 : ℂ)⁻¹ * (v 0 + v 1 + v 2) := rfl

lemma posSeq_def (v : Fin 3 → ℂ) :
    posSeq v = (3 : ℂ)⁻¹ * (v 0 + fortescuePhaseShift * v 1 + fortescuePhaseShift ^ 2 * v 2) := rfl

lemma negSeq_def (v : Fin 3 → ℂ) :
    negSeq v = (3 : ℂ)⁻¹ * (v 0 + fortescuePhaseShift ^ 2 * v 1 + fortescuePhaseShift * v 2) := rfl

lemma seqVector_def (v : Fin 3 → ℂ) : seqVector v = ![zeroSeq v, posSeq v, negSeq v] := rfl

@[simp] lemma seqVector_zero (v : Fin 3 → ℂ) : seqVector v 0 = zeroSeq v := rfl

@[simp] lemma seqVector_one (v : Fin 3 → ℂ) : seqVector v 1 = posSeq v := rfl

@[simp] lemma seqVector_two (v : Fin 3 → ℂ) : seqVector v 2 = negSeq v := rfl

@[simp] lemma zeroSeq_map_zero : zeroSeq 0 = 0 := by simp [zeroSeq_def]

@[simp] lemma zeroSeq_add (u v : Fin 3 → ℂ) : zeroSeq (u + v) = zeroSeq u + zeroSeq v := by
  simp only [zeroSeq_def, Pi.add_apply]; ring

@[simp] lemma zeroSeq_neg (v : Fin 3 → ℂ) : zeroSeq (-v) = -zeroSeq v := by
  simp only [zeroSeq_def, Pi.neg_apply]; ring

@[simp] lemma zeroSeq_sub (u v : Fin 3 → ℂ) : zeroSeq (u - v) = zeroSeq u - zeroSeq v := by
  simp only [zeroSeq_def, Pi.sub_apply]; ring

@[simp] lemma zeroSeq_smul (c : ℂ) (v : Fin 3 → ℂ) : zeroSeq (c • v) = c * zeroSeq v := by
  simp only [zeroSeq_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma posSeq_map_zero : posSeq 0 = 0 := by simp [posSeq_def]

@[simp] lemma posSeq_add (u v : Fin 3 → ℂ) : posSeq (u + v) = posSeq u + posSeq v := by
  simp only [posSeq_def, Pi.add_apply]; ring

@[simp] lemma posSeq_neg (v : Fin 3 → ℂ) : posSeq (-v) = -posSeq v := by
  simp only [posSeq_def, Pi.neg_apply]; ring

@[simp] lemma posSeq_sub (u v : Fin 3 → ℂ) : posSeq (u - v) = posSeq u - posSeq v := by
  simp only [posSeq_def, Pi.sub_apply]; ring

@[simp] lemma posSeq_smul (c : ℂ) (v : Fin 3 → ℂ) : posSeq (c • v) = c * posSeq v := by
  simp only [posSeq_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma negSeq_map_zero : negSeq 0 = 0 := by simp [negSeq_def]

@[simp] lemma negSeq_add (u v : Fin 3 → ℂ) : negSeq (u + v) = negSeq u + negSeq v := by
  simp only [negSeq_def, Pi.add_apply]; ring

@[simp] lemma negSeq_neg (v : Fin 3 → ℂ) : negSeq (-v) = -negSeq v := by
  simp only [negSeq_def, Pi.neg_apply]; ring

@[simp] lemma negSeq_sub (u v : Fin 3 → ℂ) : negSeq (u - v) = negSeq u - negSeq v := by
  simp only [negSeq_def, Pi.sub_apply]; ring

@[simp] lemma negSeq_smul (c : ℂ) (v : Fin 3 → ℂ) : negSeq (c • v) = c * negSeq v := by
  simp only [negSeq_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma seqVector_map_zero : seqVector 0 = 0 := by ext i; fin_cases i <;> simp

@[simp] lemma seqVector_add (u v : Fin 3 → ℂ) : seqVector (u + v) = seqVector u + seqVector v := by
  ext i; fin_cases i <;> simp

@[simp] lemma seqVector_neg (v : Fin 3 → ℂ) : seqVector (-v) = -seqVector v := by
  ext i; fin_cases i <;> simp

@[simp] lemma seqVector_sub (u v : Fin 3 → ℂ) : seqVector (u - v) = seqVector u - seqVector v := by
  ext i; fin_cases i <;> simp

@[simp] lemma seqVector_smul (c : ℂ) (v : Fin 3 → ℂ) : seqVector (c • v) = c • seqVector v := by
  ext i; fin_cases i <;> simp

/-- Multiplying a phase vector `v` by `fortescueInvMatrix` yields its sequence vector
`seqVector v`. -/
@[simp]
theorem fortescueInvMatrix_mulVec_eq_seqVector (v : Fin 3 → ℂ) :
    fortescueInvMatrix *ᵥ v = seqVector v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      fortescueInvMatrix_zero_row, fortescueInvMatrix_zero_col, fortescueInvMatrix_one_one,
      fortescueInvMatrix_one_two, fortescueInvMatrix_two_one, fortescueInvMatrix_two_two,
      seqVector_zero, seqVector_one, seqVector_two, zeroSeq_def, posSeq_def, negSeq_def] <;>
    ring

/-- Multiplying `seqVector v` by `fortescueMatrix` reconstructs the phase vector `v`. -/
@[simp]
theorem fortescueMatrix_mulVec_seqVector (v : Fin 3 → ℂ) :
    fortescueMatrix *ᵥ seqVector v = v := by
  rw [← fortescueInvMatrix_mulVec_eq_seqVector, Matrix.mulVec_mulVec, fortescueMatrix_mul_inv,
    Matrix.one_mulVec]

/-- Applying `seqVector` to `fortescueMatrix *ᵥ v` recovers `v`. -/
@[simp]
theorem seqVector_fortescueMatrix_mulVec (v : Fin 3 → ℂ) :
    seqVector (fortescueMatrix *ᵥ v) = v := by
  rw [← fortescueInvMatrix_mulVec_eq_seqVector, Matrix.mulVec_mulVec, fortescueInvMatrix_mul,
    Matrix.one_mulVec]

/-- `seqVector` is injective on `Fin 3 → ℂ`. -/
theorem seqVector_injective : Function.Injective seqVector :=
  Function.LeftInverse.injective fortescueMatrix_mulVec_seqVector

/-- Phase-domain action of `phaseImpedanceOfSeq Z` expressed in sequence coordinates. -/
theorem phaseImpedanceOfSeq_mulVec (Z : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    phaseImpedanceOfSeq Z *ᵥ v = fortescueMatrix *ᵥ (Z *ᵥ seqVector v) := by
  rw [phaseImpedanceOfSeq_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    fortescueInvMatrix_mulVec_eq_seqVector]

/-- Sequence-domain action of `seqImpedanceOfPhase Z` on `seqVector v`. -/
theorem seqImpedanceOfPhase_mulVec_seqVector (Z : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    seqImpedanceOfPhase Z *ᵥ seqVector v = seqVector (Z *ᵥ v) := by
  rw [seqImpedanceOfPhase_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    fortescueMatrix_mulVec_seqVector, ← fortescueInvMatrix_mulVec_eq_seqVector]

/-! ### Balanced positive-sequence three-phase vectors -/

/-- The balanced positive-sequence three-phase phasor `![u, u * a ^ 2, u * a]` with phase-`a`
value `u : ℂ`, `120°` lag on phase `b`, and `120°` lead on phase `c`. -/
@[expose] noncomputable def balancedPosSeq (u : ℂ) : Fin 3 → ℂ :=
  ![u, u * fortescuePhaseShift ^ 2, u * fortescuePhaseShift]

lemma balancedPosSeq_def (u : ℂ) :
    balancedPosSeq u = ![u, u * fortescuePhaseShift ^ 2, u * fortescuePhaseShift] := rfl

@[simp] lemma balancedPosSeq_zero (u : ℂ) : balancedPosSeq u 0 = u := rfl

@[simp] lemma balancedPosSeq_one (u : ℂ) : balancedPosSeq u 1 = u * fortescuePhaseShift ^ 2 := rfl

@[simp] lemma balancedPosSeq_two (u : ℂ) : balancedPosSeq u 2 = u * fortescuePhaseShift := rfl

@[simp] lemma balancedPosSeq_map_zero : balancedPosSeq 0 = 0 := by ext i; fin_cases i <;> simp

@[simp]
lemma balancedPosSeq_add (u₁ u₂ : ℂ) :
    balancedPosSeq (u₁ + u₂) = balancedPosSeq u₁ + balancedPosSeq u₂ := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
      balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two] <;>
    ring

@[simp]
lemma balancedPosSeq_neg (u : ℂ) : balancedPosSeq (-u) = -balancedPosSeq u := by
  ext i; fin_cases i <;> simp

@[simp]
lemma balancedPosSeq_sub (u₁ u₂ : ℂ) :
    balancedPosSeq (u₁ - u₂) = balancedPosSeq u₁ - balancedPosSeq u₂ := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
      balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two] <;>
    ring

@[simp]
lemma balancedPosSeq_smul (c u : ℂ) : balancedPosSeq (c * u) = c • balancedPosSeq u := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.smul_apply,
      smul_eq_mul, balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two] <;>
    ring

/-- Phase `b` (`1`) of `balancedPosSeq u` equals `u * exp (-i * 2π / 3)`. -/
theorem balancedPosSeq_one_eq_exp_neg (u : ℂ) :
    balancedPosSeq u 1 = u * Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by
  rw [balancedPosSeq_one, fortescuePhaseShift_sq_eq_exp_neg]

/-- Phase `c` (`2`) of `balancedPosSeq u` equals `u * exp (i * 2π / 3)`. -/
theorem balancedPosSeq_two_eq_exp_pos (u : ℂ) :
    balancedPosSeq u 2 = u * Complex.exp (Complex.I * (2 * Real.pi / 3)) := by
  rw [balancedPosSeq_two, fortescuePhaseShift_def]

/-- Every phase entry of `balancedPosSeq u` has the same norm `‖u‖`. -/
@[simp]
theorem norm_balancedPosSeq_apply (u : ℂ) (i : Fin 3) : ‖balancedPosSeq u i‖ = ‖u‖ := by
  fin_cases i <;> simp

/-- The sup-norm of `balancedPosSeq u` on `Fin 3 → ℂ` equals `‖u‖`. -/
@[simp]
theorem norm_balancedPosSeq (u : ℂ) : ‖balancedPosSeq u‖ = ‖u‖ := by
  rw [Pi.norm_def]
  have hnn : ∀ i : Fin 3, ‖balancedPosSeq u i‖₊ = ‖u‖₊ := fun i ↦ by
    rw [← NNReal.coe_inj]
    exact norm_balancedPosSeq_apply u i
  simp only [hnn]
  rw [Finset.sup_const Finset.univ_nonempty]
  rfl

/-- Every phase entry of `balancedPosSeq u` has squared modulus `Complex.normSq u`. -/
@[simp]
theorem normSq_balancedPosSeq (u : ℂ) (i : Fin 3) :
    Complex.normSq (balancedPosSeq u i) = Complex.normSq u := by
  fin_cases i <;> simp [Complex.normSq_mul]

/-- The zero-sequence component of a balanced positive-sequence vector vanishes. -/
@[simp]
theorem zeroSeq_balancedPosSeq (u : ℂ) : zeroSeq (balancedPosSeq u) = 0 := by
  rw [zeroSeq_def, balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two]
  linear_combination (3 : ℂ)⁻¹ * u * fortescuePhaseShift_sum_eq_zero

/-- The positive-sequence component of `balancedPosSeq u` equals `u`. -/
@[simp]
theorem posSeq_balancedPosSeq (u : ℂ) : posSeq (balancedPosSeq u) = u := by
  rw [posSeq_def, balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two]
  calc
    (3 : ℂ)⁻¹ * (u + fortescuePhaseShift * (u * fortescuePhaseShift ^ 2) +
        fortescuePhaseShift ^ 2 * (u * fortescuePhaseShift)) =
        (3 : ℂ)⁻¹ * (u * (1 + fortescuePhaseShift ^ 3 + fortescuePhaseShift ^ 3)) := by ring
    _ = u := by rw [fortescuePhaseShift_cube]; ring

/-- The negative-sequence component of a balanced positive-sequence vector vanishes. -/
@[simp]
theorem negSeq_balancedPosSeq (u : ℂ) : negSeq (balancedPosSeq u) = 0 := by
  rw [negSeq_def, balancedPosSeq_zero, balancedPosSeq_one, balancedPosSeq_two]
  calc
    (3 : ℂ)⁻¹ * (u + fortescuePhaseShift ^ 2 * (u * fortescuePhaseShift ^ 2) +
        fortescuePhaseShift * (u * fortescuePhaseShift)) =
        (3 : ℂ)⁻¹ * (u * (1 + fortescuePhaseShift ^ 4 + fortescuePhaseShift ^ 2)) := by ring
    _ = (3 : ℂ)⁻¹ * (u * (1 + fortescuePhaseShift + fortescuePhaseShift ^ 2)) := by
        rw [fortescue_pow_four]
    _ = 0 := by simp

@[simp]
lemma seqVector_balancedPosSeq (u : ℂ) : seqVector (balancedPosSeq u) = ![0, u, 0] := by
  ext i; fin_cases i <;> simp

@[simp]
lemma fortescueMatrix_mulVec_posUnit (u : ℂ) :
    fortescueMatrix *ᵥ ![0, u, 0] = balancedPosSeq u := by
  rw [← seqVector_balancedPosSeq u, fortescueMatrix_mulVec_seqVector]

/-- `balancedPosSeq u` is an eigenvector of `phaseImpedanceOfSeq (Matrix.diagonal d)` with
eigenvalue `d 1`. -/
theorem phaseImpedanceOfSeq_diagonal_mulVec_balancedPosSeq (d : Fin 3 → ℂ) (u : ℂ) :
    phaseImpedanceOfSeq (Matrix.diagonal d) *ᵥ balancedPosSeq u = d 1 • balancedPosSeq u := by
  rw [phaseImpedanceOfSeq_mulVec, seqVector_balancedPosSeq]
  have hdiag : Matrix.diagonal d *ᵥ ![0, u, 0] = d 1 • ![0, u, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_smul, fortescueMatrix_mulVec_posUnit]

/-! ### Voltage unbalance factor (VUF) -/

/-- Squared voltage unbalance factor `|V_a + a² V_b + a V_c|² / |V_a + a V_b + a² V_c|²`
for a three-phase nodal voltage vector `v : Fin 3 → ℂ`. -/
@[expose] noncomputable def vufSqRatio (v : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (v 0 + fortescuePhaseShift ^ 2 * v 1 + fortescuePhaseShift * v 2) /
    Complex.normSq (v 0 + fortescuePhaseShift * v 1 + fortescuePhaseShift ^ 2 * v 2)

/-- Unfolding identity for `vufSqRatio`. -/
lemma vufSqRatio_def (v : Fin 3 → ℂ) :
    vufSqRatio v =
      Complex.normSq (v 0 + fortescuePhaseShift ^ 2 * v 1 + fortescuePhaseShift * v 2) /
        Complex.normSq (v 0 + fortescuePhaseShift * v 1 + fortescuePhaseShift ^ 2 * v 2) := rfl

/-- Guarded VUF constraint requiring a nonzero positive-sequence voltage component `posSeq v ≠ 0`
(preventing vacuous satisfaction under totalized zero division) together with
`vufSqRatio v ≤ vufMax ^ 2`. -/
@[expose] def IsVufBounded (vufMax : ℝ) (v : Fin 3 → ℂ) : Prop :=
  posSeq v ≠ 0 ∧ vufSqRatio v ≤ vufMax ^ 2

/-- Unfolding identity for `IsVufBounded`. -/
lemma isVufBounded_def (vufMax : ℝ) (v : Fin 3 → ℂ) :
    IsVufBounded vufMax v = (posSeq v ≠ 0 ∧ vufSqRatio v ≤ vufMax ^ 2) := rfl

/-- Characterization of `IsVufBounded`. -/
@[grind =] lemma isVufBounded_iff (vufMax : ℝ) (v : Fin 3 → ℂ) :
    IsVufBounded vufMax v ↔ posSeq v ≠ 0 ∧ vufSqRatio v ≤ vufMax ^ 2 := Iff.rfl

/-- `vufSqRatio v` is always nonnegative. -/
theorem vufSqRatio_nonneg (v : Fin 3 → ℂ) : 0 ≤ vufSqRatio v :=
  div_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- `vufSqRatio v` equals the ratio of squared norms of the negative- and positive-sequence
components: `Complex.normSq (negSeq v) / Complex.normSq (posSeq v)`. -/
theorem vufSqRatio_eq_div_seq (v : Fin 3 → ℂ) :
    vufSqRatio v = Complex.normSq (negSeq v) / Complex.normSq (posSeq v) := by
  have hneg : v 0 + fortescuePhaseShift ^ 2 * v 1 + fortescuePhaseShift * v 2 = 3 * negSeq v := by
    rw [negSeq_def]; ring
  have hpos : v 0 + fortescuePhaseShift * v 1 + fortescuePhaseShift ^ 2 * v 2 = 3 * posSeq v := by
    rw [posSeq_def]; ring
  rw [vufSqRatio_def, hneg, hpos, Complex.normSq_mul, Complex.normSq_mul]
  have h3 : Complex.normSq (3 : ℂ) = 9 := by
    rw [← Complex.ofReal_ofNat, Complex.normSq_ofReal]; norm_num
  rw [h3]
  field_simp

/-- `vufSqRatio v` expressed in terms of Euclidean norms `‖negSeq v‖ ^ 2 / ‖posSeq v‖ ^ 2`. -/
theorem vufSqRatio_eq_norm_sq_div (v : Fin 3 → ℂ) :
    vufSqRatio v = ‖negSeq v‖ ^ 2 / ‖posSeq v‖ ^ 2 := by
  rw [vufSqRatio_eq_div_seq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- `vufSqRatio` is invariant under nonzero complex scaling. -/
theorem vufSqRatio_smul {c : ℂ} (hc : c ≠ 0) (v : Fin 3 → ℂ) :
    vufSqRatio (c • v) = vufSqRatio v := by
  rw [vufSqRatio_eq_div_seq, vufSqRatio_eq_div_seq, negSeq_smul, posSeq_smul,
    Complex.normSq_mul, Complex.normSq_mul]
  have hc0 : Complex.normSq c ≠ 0 := Complex.normSq_pos.mpr hc |>.ne'
  field_simp [hc0]

/-- When `0 ≤ vufMax`, `IsVufBounded vufMax v` holds if and only if `posSeq v ≠ 0` and
`‖negSeq v‖ ≤ vufMax * ‖posSeq v‖`. -/
theorem isVufBounded_iff_norm_le {vufMax : ℝ} (hvuf : 0 ≤ vufMax) (v : Fin 3 → ℂ) :
    IsVufBounded vufMax v ↔ posSeq v ≠ 0 ∧ ‖negSeq v‖ ≤ vufMax * ‖posSeq v‖ := by
  rw [isVufBounded_iff, vufSqRatio_eq_norm_sq_div]
  constructor
  · rintro ⟨hpos, hle⟩
    refine ⟨hpos, ?_⟩
    have hpos_norm : 0 < ‖posSeq v‖ := norm_pos_iff.mpr hpos
    have hsq : ‖negSeq v‖ ^ 2 ≤ (vufMax * ‖posSeq v‖) ^ 2 := by
      rw [mul_pow]
      exact (div_le_iff₀ (sq_pos_of_pos hpos_norm)).mp hle
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hvuf hpos_norm.le)).mp hsq
  · rintro ⟨hpos, hle⟩
    refine ⟨hpos, ?_⟩
    have hpos_norm : 0 < ‖posSeq v‖ := norm_pos_iff.mpr hpos
    have hsq : ‖negSeq v‖ ^ 2 ≤ vufMax ^ 2 * ‖posSeq v‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hvuf hpos_norm.le)).mpr hle
    exact (div_le_iff₀ (sq_pos_of_pos hpos_norm)).mpr hsq

/-- Any balanced positive-sequence vector has `vufSqRatio = 0`. -/
@[simp]
theorem vufSqRatio_balancedPosSeq (u : ℂ) : vufSqRatio (balancedPosSeq u) = 0 := by
  simp [vufSqRatio_eq_div_seq]

/-- Every nonzero balanced positive-sequence vector satisfies `IsVufBounded vufMax` for any
threshold `vufMax : ℝ`. -/
theorem isVufBounded_balancedPosSeq {vufMax : ℝ} (u : ℂ) (hu : u ≠ 0) :
    IsVufBounded vufMax (balancedPosSeq u) :=
  ⟨by simpa using hu, by simp [sq_nonneg]⟩

/-- A balanced positive-sequence vector `balancedPosSeq u` satisfies `IsVufBounded vufMax`
if and only if `u ≠ 0`. -/
theorem isVufBounded_balancedPosSeq_iff (vufMax : ℝ) (u : ℂ) :
    IsVufBounded vufMax (balancedPosSeq u) ↔ u ≠ 0 := by
  simp [isVufBounded_iff, sq_nonneg]

/-- Monotonicity of `IsVufBounded` in nonnegative VUF thresholds. -/
theorem isVufBounded_mono {vufMax₁ vufMax₂ : ℝ} (h₀ : 0 ≤ vufMax₁) (hle : vufMax₁ ≤ vufMax₂)
    {v : Fin 3 → ℂ} (hv : IsVufBounded vufMax₁ v) : IsVufBounded vufMax₂ v :=
  ⟨hv.1, hv.2.trans (sq_le_sq₀ h₀ (h₀.trans hle) |>.mpr hle)⟩

/-- Concrete unbalanced three-phase phasor `A *ᵥ ![0, 10, 1]` with `vufSqRatio = 1 / 100`. -/
private theorem vufSqRatio_unbalanced_witness :
    vufSqRatio (fortescueMatrix *ᵥ ![0, (10 : ℂ), 1]) = 1 / 100 := by
  rw [vufSqRatio_eq_div_seq]
  have hseq := seqVector_fortescueMatrix_mulVec ![0, (10 : ℂ), 1]
  have hpos : posSeq (fortescueMatrix *ᵥ ![0, (10 : ℂ), 1]) = 10 := by
    simpa using congrFun hseq 1
  have hneg : negSeq (fortescueMatrix *ᵥ ![0, (10 : ℂ), 1]) = 1 := by
    simpa using congrFun hseq 2
  rw [hpos, hneg]
  norm_num

/-- Non-vacuity witness: there exists a genuinely unbalanced three-phase phasor satisfying both
`0 < vufSqRatio v` and `IsVufBounded (1 / 10) v`. -/
theorem exists_unbalanced_isVufBounded :
    ∃ v : Fin 3 → ℂ, 0 < vufSqRatio v ∧ IsVufBounded (1 / 10) v := by
  refine ⟨fortescueMatrix *ᵥ ![0, (10 : ℂ), 1], ?_, ?_⟩
  · rw [vufSqRatio_unbalanced_witness]
    norm_num
  · have hseq := seqVector_fortescueMatrix_mulVec ![0, (10 : ℂ), 1]
    have hpos : posSeq (fortescueMatrix *ᵥ ![0, (10 : ℂ), 1]) = 10 := by
      simpa using congrFun hseq 1
    refine ⟨by rw [hpos]; norm_num, ?_⟩
    rw [vufSqRatio_unbalanced_witness]
    norm_num

/-- Guard check: a purely negative-sequence vector has `posSeq v = 0` and therefore fails
`IsVufBounded vufMax` despite `vufSqRatio v = 0` from totalized division. -/
theorem not_isVufBounded_negSeq_only (vufMax : ℝ) :
    ¬ IsVufBounded vufMax (fortescueMatrix *ᵥ ![0, 0, (1 : ℂ)]) := by
  have hseq := seqVector_fortescueMatrix_mulVec ![0, 0, (1 : ℂ)]
  have hpos : posSeq (fortescueMatrix *ᵥ ![0, 0, (1 : ℂ)]) = 0 := by
    simpa using congrFun hseq 1
  simp [isVufBounded_iff, hpos]

end PaperLib.Optimization.ThreePhasePowerFlow
