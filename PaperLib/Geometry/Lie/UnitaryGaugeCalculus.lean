module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Unitary Gauge Calculus, Pauli Lie Algebra `u(2)`, and Electroweak Mixing

This module develops foundational finite-dimensional Lie-algebraic and differential calculus
machinery for unitary gauge fields on Euclidean space (using the elementwise matrix norm
`Matrix.Norms.Elementwise` for differential calculus on `Matrix (Fin m) (Fin m) ℂ`):

1. **Lie algebra `u(2) = su(2) ⊕ u(1)` Pauli basis and Frobenius inner product**:
   `UnitaryGauge.pauliBasis` extends `TauCeti.pauli` by the `2 × 2` identity matrix to a basis
   of Hermitian `2 × 2` matrices, and `UnitaryGauge.u2Gen` rescales it by `-i / 2` to a
   skew-adjoint orthonormal basis of `u(2)` with respect to the Ad-invariant Frobenius inner
   product `UnitaryGauge.u2Inner` and squared norm `UnitaryGauge.u2NormSq`. Orthogonal splitting
   of traceless `su(2)` and central `u(1)` components and the unbroken `U(1)` stabilizer of a
   lower-component doublet are proved directly.
2. **Matrix `U(m)` covariant derivatives, curvature, and gauge transformations**:
   `UnitaryGauge.coordPartial` defines coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)`
   with matrix-product and matrix-vector Leibniz rules and Schwarz symmetry for `C²` maps.
   `UnitaryGauge.covDerivVec`, `UnitaryGauge.covDerivMat`, `UnitaryGauge.curvatureComp`, and
   `UnitaryGauge.curvatureHalfComp` formalize covariant derivatives and field-strength components
   for matrix-valued `1`-forms, together with gauge covariance of covariant derivatives,
   curvature transformation `F' = g F gᴴ`, and gauge invariance of `tr(F)`.
3. **Algebraic `U(2)` electroweak rotation**:
   `UnitaryGauge.electroweakMix` and `UnitaryGauge.electroweakUnmix` define the orthogonal
   rotation between `(V³, X⁰)` and `(Z, A)`, while `UnitaryGauge.chargedBoson` packages the
   complex combination `(V¹ - i V²) / √2`, yielding the exact `2 × 2` matrix representation and
   the Higgs-doublet covariant action identity.

All results are proved under standard Lean axioms.

## Main declarations

* `UnitaryGauge.pauliBasis`, `UnitaryGauge.u2Gen`, `UnitaryGauge.u2Inner`,
  `UnitaryGauge.u2NormSq`, `UnitaryGauge.u2Inner_u2Gen`, `UnitaryGauge.u2Inner_conj_unitary`,
  `UnitaryGauge.u2Inner_su2_u1_eq_zero`, `UnitaryGauge.u2NormSq_su2_add_u1`,
  `UnitaryGauge.pauli0_add_pauli3_mulVec_lower`
* `UnitaryGauge.coordPartial`, `UnitaryGauge.coordPartial_matrix_mul`,
  `UnitaryGauge.coordPartial_comm`, `UnitaryGauge.covDerivVec`, `UnitaryGauge.covDerivMat`,
  `UnitaryGauge.curvatureComp`, `UnitaryGauge.curvatureHalfComp`,
  `UnitaryGauge.gaugeTransformVec`, `UnitaryGauge.gaugeTransformConn`,
  `UnitaryGauge.unitary_mul_coordPartial_conjTranspose`,
  `UnitaryGauge.covDerivVec_gaugeTransform`, `UnitaryGauge.curvatureComp_gaugeTransform`,
  `UnitaryGauge.trace_curvatureComp_gaugeTransform`
* `UnitaryGauge.electroweakMix`, `UnitaryGauge.electroweakUnmix`,
  `UnitaryGauge.electroweakMix_norm_sq`, `UnitaryGauge.chargedBoson`,
  `UnitaryGauge.pauli_linComb_eq_chargedBoson`, `UnitaryGauge.higgsAction_electroweak`
-/

public section

open Complex Matrix
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

noncomputable section

namespace UnitaryGauge

/-! ### 1. Lie Algebra `u(2) = su(2) ⊕ u(1)` Pauli Basis and Frobenius Inner Product -/

/-- The four-element Hermitian Pauli basis of `2 × 2` complex matrices:
`pauliBasis 0 = 1`, and `pauliBasis (i + 1) = TauCeti.pauli (Pi.single i 1)` for `i : Fin 3`. -/
@[expose] def pauliBasis (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.cases (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun i ↦ TauCeti.pauli (Pi.single i 1)) a

/-- Definitional formula for `pauliBasis`. -/
theorem pauliBasis_def :
    pauliBasis = fun a : Fin 4 ↦
      Fin.cases (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun i ↦ TauCeti.pauli (Pi.single i 1)) a :=
  rfl

/-- Evaluation of `pauliBasis` at index `0`. -/
@[simp] theorem pauliBasis_zero : pauliBasis 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Evaluation of `pauliBasis` on successor indices `i.succ` via `TauCeti.pauli`. -/
theorem pauliBasis_succ (i : Fin 3) :
    pauliBasis i.succ = TauCeti.pauli (Pi.single i 1) := rfl

/-- Explicit matrix entries of the first Pauli matrix `pauliBasis 1`. -/
@[simp] theorem pauliBasis_one :
    pauliBasis 1 = !![(0 : ℂ), 1; 1, 0] := by
  change TauCeti.pauli (Pi.single (0 : Fin 3) 1) = _
  rw [TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of the second Pauli matrix `pauliBasis 2`. -/
@[simp] theorem pauliBasis_two :
    pauliBasis 2 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  change TauCeti.pauli (Pi.single (1 : Fin 3) 1) = _
  rw [TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of the third Pauli matrix `pauliBasis 3`. -/
@[simp] theorem pauliBasis_three :
    pauliBasis 3 = !![(1 : ℂ), 0; 0, -1] := by
  change TauCeti.pauli (Pi.single (2 : Fin 3) 1) = _
  rw [TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every Pauli basis matrix is Hermitian. -/
theorem isHermitian_pauliBasis (a : Fin 4) : (pauliBasis a).IsHermitian := by
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp
  · exact TauCeti.isHermitian_pauli (Pi.single i 1)

/-- Conjugate transpose leaves every Pauli basis matrix invariant. -/
@[simp] theorem pauliBasis_conjTranspose (a : Fin 4) : (pauliBasis a)ᴴ = pauliBasis a :=
  (isHermitian_pauliBasis a).eq

/-- The trace of `pauliBasis 0` is `2`. -/
theorem trace_pauliBasis_zero : (pauliBasis 0).trace = 2 := by
  simp [Matrix.trace]

/-- Each spatial Pauli matrix `pauliBasis i.succ` is traceless. -/
@[simp] theorem trace_pauliBasis_succ (i : Fin 3) : (pauliBasis i.succ).trace = 0 :=
  TauCeti.trace_pauli (Pi.single i 1)

/-- Each Pauli basis matrix squares to the identity matrix. -/
@[simp] theorem pauliBasis_mul_self (a : Fin 4) : pauliBasis a * pauliBasis a = 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp
  · rw [pauliBasis_succ, TauCeti.pauli_mul_self]
    have hdot : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    simp [hdot]

/-- Trace orthogonality of the four Pauli basis matrices. -/
theorem trace_pauliBasis_mul (a b : Fin 4) :
    (pauliBasis a * pauliBasis b).trace = if a = b then 2 else 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [Matrix.trace]
  · simp [pauliBasis_succ, TauCeti.trace_pauli, (Fin.succ_ne_zero j).symm]
  · simp [pauliBasis_succ, TauCeti.trace_pauli, Fin.succ_ne_zero i]
  · rw [pauliBasis_succ, pauliBasis_succ, TauCeti.trace_pauli_mul_pauli]
    have hdot : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
      fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
    rw [hdot]
    simp only [Fin.succ_inj]
    split_ifs <;> norm_num

/-- Skew-adjoint Lie algebra generators `T_a = (-i / 2) σ_a` of `u(2) = su(2) ⊕ u(1)`. -/
@[expose] def u2Gen (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(Complex.I / 2)) • pauliBasis a

/-- Definitional formula for `u2Gen`. -/
theorem u2Gen_def :
    u2Gen = fun a : Fin 4 ↦ (-(Complex.I / 2)) • pauliBasis a :=
  rfl

/-- Applied formula for `u2Gen`. -/
theorem u2Gen_apply (a : Fin 4) :
    u2Gen a = (-(Complex.I / 2)) • pauliBasis a :=
  rfl

/-- Every generator `u2Gen a` is skew-adjoint: `(u2Gen a)ᴴ = -u2Gen a`. -/
@[simp] theorem u2Gen_conjTranspose (a : Fin 4) : (u2Gen a)ᴴ = -(u2Gen a) := by
  simp [u2Gen_apply, Matrix.conjTranspose_smul, neg_div]

/-- Every generator `u2Gen a` belongs to `skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem u2Gen_mem_skewAdjoint (a : Fin 4) :
    u2Gen a ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  exact u2Gen_conjTranspose a

/-- The trace of the central `u(1)` generator `u2Gen 0` is `-i`. -/
@[simp] theorem trace_u2Gen_zero : (u2Gen 0).trace = -Complex.I := by
  rw [u2Gen_apply, Matrix.trace_smul, trace_pauliBasis_zero]
  simp only [smul_eq_mul]
  ring

/-- Each `su(2)` generator `u2Gen i.succ` is traceless. -/
@[simp] theorem trace_u2Gen_succ (i : Fin 3) : (u2Gen i.succ).trace = 0 := by
  rw [u2Gen_apply, Matrix.trace_smul, trace_pauliBasis_succ, smul_zero]

/-- The central generator `u2Gen 0` commutes with every `2 × 2` complex matrix. -/
theorem u2Gen_zero_mul (A : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Gen 0 * A = A * u2Gen 0 := by
  simp [u2Gen_apply]

/-- Centrality of `u2Gen 0` expressed via `Commute`. -/
theorem commute_u2Gen_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (u2Gen 0) A :=
  u2Gen_zero_mul A

/-- The rescaled Frobenius Hermitian pairing `⟪A, B⟫ = 2 tr(Aᴴ B)` on `2 × 2` complex matrices,
normalized so that `{u2Gen a}` is orthonormal. -/
@[expose] def u2Inner (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  2 * (Aᴴ * B).trace

/-- Definitional formula for `u2Inner`. -/
theorem u2Inner_def :
    u2Inner = fun A B : Matrix (Fin 2) (Fin 2) ℂ ↦ 2 * (Aᴴ * B).trace :=
  rfl

/-- Applied formula for `u2Inner`. -/
theorem u2Inner_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner A B = 2 * (Aᴴ * B).trace :=
  rfl

/-- The squared Frobenius norm `‖A‖² = 2 Re(tr(Aᴴ A))` associated with `u2Inner`. -/
@[expose] def u2NormSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * ((Aᴴ * A).trace).re

/-- Definitional formula for `u2NormSq`. -/
theorem u2NormSq_def :
    u2NormSq = fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ 2 * ((Aᴴ * A).trace).re :=
  rfl

/-- Applied formula for `u2NormSq`. -/
theorem u2NormSq_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    u2NormSq A = 2 * ((Aᴴ * A).trace).re :=
  rfl

/-- Left additivity of `u2Inner`. -/
@[simp] theorem u2Inner_add_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner (A + B) C = u2Inner A C + u2Inner B C := by
  simp [u2Inner_apply, add_mul, mul_add]

/-- Right additivity of `u2Inner`. -/
@[simp] theorem u2Inner_add_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner A (B + C) = u2Inner A B + u2Inner A C := by
  simp [u2Inner_apply, mul_add]

/-- Conjugate-linearity of `u2Inner` in the first argument. -/
@[simp] theorem u2Inner_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner (c • A) B = star c * u2Inner A B := by
  simp [u2Inner_apply, Matrix.conjTranspose_smul]
  ring

/-- Complex-linearity of `u2Inner` in the second argument. -/
@[simp] theorem u2Inner_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner A (c • B) = c * u2Inner A B := by
  simp [u2Inner_apply]
  ring

/-- Hermitian symmetry of `u2Inner`. -/
theorem u2Inner_conj_symm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    star (u2Inner A B) = u2Inner B A := by
  rw [u2Inner_apply, u2Inner_apply, star_mul', star_ofNat, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Explicit entry-wise formula for `u2NormSq` as twice the sum of squared moduli. -/
theorem u2NormSq_eq_sum (A : Matrix (Fin 2) (Fin 2) ℂ) :
    u2NormSq A = 2 * ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (A i j) := by
  rw [u2NormSq_apply]
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-- `u2NormSq A` is non-negative. -/
theorem u2NormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ u2NormSq A := by
  rw [u2NormSq_eq_sum]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)

/-- `u2Inner A A` equals `(u2NormSq A : ℂ)`. -/
theorem u2Inner_self_eq_u2NormSq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner A A = (u2NormSq A : ℂ) := by
  rw [u2Inner_apply, u2NormSq_apply]
  have him : ((Aᴴ * A).trace).im = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  apply Complex.ext
  · simp
  · simp [him]

/-- For a skew-adjoint matrix `A`, `u2Inner A B = -2 * (A * B).trace`. -/
theorem u2Inner_skewAdjoint {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner A B = -2 * (A * B).trace := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] at hA
  rw [u2Inner_apply, hA, neg_mul, Matrix.trace_neg]
  ring

/-- Orthonormality of the Lie algebra generators `{u2Gen a}` under `u2Inner`. -/
theorem u2Inner_u2Gen (a b : Fin 4) :
    u2Inner (u2Gen a) (u2Gen b) = if a = b then 1 else 0 := by
  rw [u2Inner_skewAdjoint (u2Gen_mem_skewAdjoint a), u2Gen_apply, u2Gen_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_pauliBasis_mul]
  simp only [smul_eq_mul]
  split_ifs
  · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -hI
  · ring

/-- Each generator `u2Gen a` has unit squared Frobenius norm. -/
@[simp] theorem u2NormSq_u2Gen (a : Fin 4) : u2NormSq (u2Gen a) = 1 := by
  have h := u2Inner_self_eq_u2NormSq (u2Gen a)
  simp only [u2Inner_u2Gen, ↓reduceIte] at h
  exact_mod_cast h.symm

/-- Ad-invariance of `u2Inner` under conjugation by any `g ∈ U(2)`. -/
theorem u2Inner_conj_unitary {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    u2Inner (g * A * gᴴ) (g * B * gᴴ) = u2Inner A B := by
  have hg1 : gᴴ * g = 1 := Matrix.mem_unitaryGroup_iff'.mp hg
  rw [u2Inner_apply, u2Inner_apply]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    (g * (Aᴴ * gᴴ) * (g * B * gᴴ)).trace
      = (g * (Aᴴ * (gᴴ * g) * B) * gᴴ).trace := by noncomm_ring
    _ = (g * (Aᴴ * B) * gᴴ).trace := by rw [hg1, mul_one]
    _ = (gᴴ * (g * (Aᴴ * B))).trace := by rw [Matrix.trace_mul_comm]
    _ = (gᴴ * g * (Aᴴ * B)).trace := by rw [Matrix.mul_assoc]
    _ = (Aᴴ * B).trace := by rw [hg1, one_mul]

/-- Ad-invariance of `u2NormSq` under conjugation by any `g ∈ U(2)`. -/
theorem u2NormSq_conj_unitary {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    u2NormSq (g * A * gᴴ) = u2NormSq A := by
  have h := u2Inner_conj_unitary hg A A
  rw [u2Inner_self_eq_u2NormSq, u2Inner_self_eq_u2NormSq] at h
  exact_mod_cast h

/-- Orthogonal splitting of `su(2)` and `u(1)`: any traceless matrix is orthogonal under `u2Inner`
to any scalar multiple of the identity matrix. -/
theorem u2Inner_su2_u1_eq_zero {V X : Matrix (Fin 2) (Fin 2) ℂ} (hV : V.trace = 0)
    {c : ℂ} (hX : X = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    u2Inner V X = 0 := by
  rw [u2Inner_apply, hX, Matrix.mul_smul, mul_one, Matrix.trace_smul,
    Matrix.trace_conjTranspose, hV, star_zero, smul_zero, mul_zero]

/-- Pythagorean decomposition of `u2NormSq` for `V + X` with `V` traceless and `X = c • 1`. -/
theorem u2NormSq_su2_add_u1 {V X : Matrix (Fin 2) (Fin 2) ℂ} (hV : V.trace = 0)
    {c : ℂ} (hX : X = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    u2NormSq (V + X) = u2NormSq V + u2NormSq X := by
  have horth : u2Inner V X = 0 := u2Inner_su2_u1_eq_zero hV hX
  have horth' : u2Inner X V = 0 := by
    rw [← u2Inner_conj_symm, horth, star_zero]
  have h : (u2NormSq (V + X) : ℂ) = (u2NormSq V : ℂ) + (u2NormSq X : ℂ) := by
    rw [← u2Inner_self_eq_u2NormSq, ← u2Inner_self_eq_u2NormSq, ← u2Inner_self_eq_u2NormSq,
      u2Inner_add_left, u2Inner_add_right, u2Inner_add_right, horth, horth']
    ring
  exact_mod_cast h

/-- Expansion of `u2NormSq` on real linear combinations of the orthonormal basis `{u2Gen a}`. -/
theorem u2NormSq_sum_u2Gen (r : Fin 4 → ℝ) :
    u2NormSq (∑ a : Fin 4, (r a : ℂ) • u2Gen a) = ∑ a : Fin 4, (r a) ^ 2 := by
  have h : (u2NormSq (∑ a : Fin 4, (r a : ℂ) • u2Gen a) : ℂ) =
      ∑ a : Fin 4, ((r a) ^ 2 : ℂ) := by
    rw [← u2Inner_self_eq_u2NormSq]
    have hsumL : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (B),
        u2Inner (∑ a ∈ s, f a) B = ∑ a ∈ s, u2Inner (f a) B := by
      intro s f B
      induction s using Finset.induction_on with
      | empty => simp [u2Inner_apply]
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hsumR : ∀ (s : Finset (Fin 4)) (A) (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
        u2Inner A (∑ b ∈ s, f b) = ∑ b ∈ s, u2Inner A (f b) := by
      intro s A f
      induction s using Finset.induction_on with
      | empty => simp [u2Inner_apply]
      | insert b s hb ih => simp [Finset.sum_insert hb, ih]
    rw [hsumL]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsumR]
    simp only [u2Inner_smul_left, u2Inner_smul_right, u2Inner_u2Gen, Complex.star_def,
      Complex.conj_ofReal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  exact_mod_cast h

/-- Unbroken `U(1)` stabilizer of a lower-component doublet `![0, φ]`:
`(σ₃ + σ₀) · ![0, φ] = 0`. -/
theorem pauli0_add_pauli3_mulVec_lower (φ : ℂ) :
    (pauliBasis 3 + pauliBasis 0).mulVec ![0, φ] = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Equivalent Lie-algebra stabilizer identity `(T₃ + T₀) · ![0, φ] = 0`. -/
theorem u2Gen0_add_u2Gen3_mulVec_lower (φ : ℂ) :
    (u2Gen 3 + u2Gen 0).mulVec ![0, φ] = 0 := by
  rw [u2Gen_apply, u2Gen_apply, ← smul_add, Matrix.smul_mulVec,
    pauli0_add_pauli3_mulVec_lower, smul_zero]

/-! ### 2. Matrix `U(m)` Covariant Derivatives, Curvature, and Gauge Transformations -/

/-- Coordinate partial derivative `∂_j f(x)` along the `j`-th standard basis vector
`EuclideanSpace.single j 1` of `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def coordPartial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Definitional formula for `coordPartial`. -/
theorem coordPartial_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    @coordPartial d E _ _ = fun j f x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) :=
  rfl

/-- Applied formula for `coordPartial`. -/
theorem coordPartial_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j f x = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  rfl

/-- Coordinate partial derivative of a constant map vanishes. -/
@[simp] theorem coordPartial_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (c : E) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j (fun _ ↦ c) x = 0 := by
  simp [coordPartial_apply]

/-- Additivity of `coordPartial` at a point of differentiability. -/
theorem coordPartial_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial j (fun y ↦ f y + g y) x = coordPartial j f x + coordPartial j g x := by
  simp only [coordPartial_apply]
  rw [fderiv_fun_add hf hg, _root_.add_apply]

/-- Subtraction rule for `coordPartial` at a point of differentiability. -/
theorem coordPartial_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial j (fun y ↦ f y - g y) x = coordPartial j f x - coordPartial j g x := by
  simp only [coordPartial_apply]
  rw [fderiv_fun_sub hf hg, _root_.sub_apply]

/-- Negation rule for `coordPartial`. -/
theorem coordPartial_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial j (fun y ↦ -f y) x = -coordPartial j f x := by
  simp only [coordPartial_apply]
  rw [fderiv_fun_neg, _root_.neg_apply]

/-- Constant scalar multiplication rule for `coordPartial`. -/
theorem coordPartial_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    (j : Fin d) (c : R) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordPartial j (fun y ↦ c • f y) x = c • coordPartial j f x := by
  simp only [coordPartial_apply]
  rw [fderiv_fun_const_smul hf, _root_.smul_apply]

/-- Entrywise evaluation of `coordPartial` for vector-valued functions
`EuclideanSpace ℝ (Fin d) → (ι → E)`. -/
private theorem coordPartial_pi_apply {d : ℕ} {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ι → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (r : ι) :
    coordPartial j f x r = coordPartial j (fun y ↦ f y r) x := by
  simp only [coordPartial_apply]
  have h : HasFDerivAt (fun y ↦ f y r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) r).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) r).hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Matrix entry projection `A ↦ A r s` as a continuous `ℝ`-linear map. -/
private def matrixEntryCLM (m : ℕ) (r s : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A r s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_norm A)

/-- Constructing a matrix from its entry function as a continuous `ℝ`-linear map. -/
private def matrixOfCLM (m : ℕ) : (Fin m → Fin m → ℂ) →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Matrix.of f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg f)]
      intro i j
      exact (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i))

/-- Entrywise evaluation of `coordPartial` for matrix-valued functions. -/
private theorem coordPartial_matrix_apply {d m : ℕ} (j : Fin d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A x) (r s : Fin m) :
    coordPartial j A x r s = coordPartial j (fun y ↦ A y r s) x := by
  simp only [coordPartial_apply]
  have h : HasFDerivAt (fun y ↦ A y r s) ((matrixEntryCLM m r s).comp (fderiv ℝ A x)) x :=
    (matrixEntryCLM m r s).hasFDerivAt.comp x hA.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Entrywise differentiability of a matrix-valued map. -/
private theorem differentiableAt_matrix_entry {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A x) (r s : Fin m) :
    DifferentiableAt ℝ (fun y ↦ A y r s) x :=
  (matrixEntryCLM m r s).differentiableAt.comp x hA

/-- Matrix conjugation `A ↦ Aᴴ` as a continuous `ℝ`-linear map. -/
private def conjTransposeCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Aᴴ
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply] }
    1
    (fun A ↦ by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg A)]
      intro i j
      simpa [Matrix.conjTranspose_apply] using
        Matrix.norm_apply_le_norm A (i := j) (j := i))

/-- Differentiability of `y ↦ (A y)ᴴ` from differentiability of `A`. -/
theorem differentiableAt_conjTranspose {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y ↦ (A y)ᴴ) x :=
  (conjTransposeCLM m).differentiableAt.comp x hA

/-- `C^n`-regularity of `y ↦ (A y)ᴴ` from `C^n`-regularity of `A`. -/
theorem contDiffAt_conjTranspose {d m : ℕ} {n : WithTop ℕ∞}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y ↦ (A y)ᴴ) x :=
  (conjTransposeCLM m).contDiff.contDiffAt.comp x hA

/-- Coordinate partial derivative commutes with conjugate transpose. -/
theorem coordPartial_conjTranspose {d m : ℕ} (j : Fin d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : DifferentiableAt ℝ A x) :
    coordPartial j (fun y ↦ (A y)ᴴ) x = (coordPartial j A x)ᴴ := by
  simp only [coordPartial_apply]
  have h : HasFDerivAt (fun y ↦ (A y)ᴴ) ((conjTransposeCLM m).comp (fderiv ℝ A x)) x :=
    (conjTransposeCLM m).hasFDerivAt.comp x hA.hasFDerivAt
  exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h.fderiv

/-- Differentiability of the pointwise matrix product `y ↦ A y * B y`. -/
theorem differentiableAt_matrix_mul {d m : ℕ}
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y ↦ A y * B y) x := by
  have hf : DifferentiableAt ℝ (fun y r s ↦ (A y * B y) r s) x := by
    rw [differentiableAt_pi]
    intro r
    rw [differentiableAt_pi]
    intro s
    have h : (fun y ↦ (A y * B y) r s) = fun y ↦ ∑ k : Fin m, A y r k * B y k s := by
      ext y
      simp only [Matrix.mul_apply]
    rw [h]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_matrix_entry hA r k).fun_mul (differentiableAt_matrix_entry hB k s)
  exact (matrixOfCLM m).differentiableAt.comp x hf

/-- Differentiability of the pointwise matrix-vector product `y ↦ (A y).mulVec (Φ y)`. -/
theorem differentiableAt_mulVec {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (hΦ : DifferentiableAt ℝ Φ x) :
    DifferentiableAt ℝ (fun y ↦ (A y).mulVec (Φ y)) x := by
  rw [differentiableAt_pi]
  intro r
  have h : (fun y ↦ (A y).mulVec (Φ y) r) = fun y ↦ ∑ k : Fin m, A y r k * Φ y k := by
    ext y
    simp [Matrix.mulVec, dotProduct]
  rw [h]
  exact DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_matrix_entry hA r k).fun_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ) k).differentiableAt.comp x hΦ)

/-- Product (Leibniz) rule for coordinate partial derivatives of matrix-valued maps. -/
theorem coordPartial_matrix_mul {d m : ℕ} (j : Fin d)
    {A B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    coordPartial j (fun y ↦ A y * B y) x =
      coordPartial j A x * B x + A x * coordPartial j B x := by
  ext r s
  rw [coordPartial_matrix_apply j (differentiableAt_matrix_mul hA hB) r s]
  have heq : (fun y ↦ (A y * B y) r s) = fun y ↦ ∑ k : Fin m, A y r k * B y k s := by
    ext y
    simp only [Matrix.mul_apply]
  rw [heq, coordPartial_apply,
    fderiv_fun_sum (fun k _ ↦
      (differentiableAt_matrix_entry hA r k).fun_mul (differentiableAt_matrix_entry hB k s)),
    _root_.sum_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_fun_mul (differentiableAt_matrix_entry hA r k) (differentiableAt_matrix_entry hB k s)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    coordPartial_matrix_apply j hA r k, coordPartial_matrix_apply j hB k s, coordPartial_apply]
  ring

/-- Product (Leibniz) rule for coordinate partial derivatives of `y ↦ (A y).mulVec (Φ y)`. -/
theorem coordPartial_mulVec {d m : ℕ} (j : Fin d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    {Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hA : DifferentiableAt ℝ A x) (hΦ : DifferentiableAt ℝ Φ x) :
    coordPartial j (fun y ↦ (A y).mulVec (Φ y)) x =
      (coordPartial j A x).mulVec (Φ x) + (A x).mulVec (coordPartial j Φ x) := by
  ext r
  rw [coordPartial_pi_apply j (differentiableAt_mulVec hA hΦ) r]
  have heq : (fun y ↦ (A y).mulVec (Φ y) r) = fun y ↦ ∑ k : Fin m, A y r k * Φ y k := by
    ext y
    simp [Matrix.mulVec, dotProduct]
  have hΦk : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ Φ y k) x := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ) k).differentiableAt.comp x hΦ
  rw [heq, coordPartial_apply,
    fderiv_fun_sum (fun k _ ↦ (differentiableAt_matrix_entry hA r k).fun_mul (hΦk k)),
    _root_.sum_apply]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_fun_mul (differentiableAt_matrix_entry hA r k) (hΦk k)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    coordPartial_matrix_apply j hA r k, coordPartial_pi_apply j hΦ k, coordPartial_apply]
  ring

/-- Differentiability of `coordPartial j f` at `x` for a `C²` function `f`. -/
theorem differentiableAt_coordPartial {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (coordPartial j f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).differentiableAt.comp x hfd

/-- Schwarz symmetry: coordinate partial derivatives commute for `C²` maps. -/
theorem coordPartial_comm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin d) {f : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    coordPartial i (coordPartial j f) x = coordPartial j (coordPartial i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heval : ∀ (a b : Fin d),
      coordPartial a (coordPartial b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have h := (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)).hasFDerivAt.comp x
      hfd.hasFDerivAt
    have heq : coordPartial b f =
        (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single b 1)) ∘ fderiv ℝ f := rfl
    rw [coordPartial_apply, heq, h.fderiv]
    simp
  rw [heval i j, heval j i]
  exact hf.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Covariant derivative `D_j Φ = ∂_j Φ + A_j Φ` of a `ℂ^m`-valued field along direction `j`. -/
@[expose] def covDerivVec {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℂ :=
  coordPartial j Φ x + (A x j).mulVec (Φ x)

/-- Definitional formula for `covDerivVec`. -/
theorem covDerivVec_def {d m : ℕ} :
    @covDerivVec d m = fun A j Φ x ↦ coordPartial j Φ x + (A x j).mulVec (Φ x) :=
  rfl

/-- Applied formula for `covDerivVec`. -/
theorem covDerivVec_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    covDerivVec A j Φ x = coordPartial j Φ x + (A x j).mulVec (Φ x) :=
  rfl

/-- Adjoint covariant derivative `D_j B = ∂_j B + [A_j, B]` of a matrix-valued field. -/
@[expose] def covDerivMat {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℂ :=
  coordPartial j B x + (A x j * B x - B x * A x j)

/-- Definitional formula for `covDerivMat`. -/
theorem covDerivMat_def {d m : ℕ} :
    @covDerivMat d m = fun A j B x ↦ coordPartial j B x + (A x j * B x - B x * A x j) :=
  rfl

/-- Applied formula for `covDerivMat`. -/
theorem covDerivMat_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    covDerivMat A j B x = coordPartial j B x + (A x j * B x - B x * A x j) :=
  rfl

/-- Curvature (field strength) component `F_{ij} = ∂_i A_j - ∂_j A_i + [A_i, A_j]` of a
matrix-valued connection `A`. -/
@[expose] def curvatureComp {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℂ :=
  coordPartial i (fun y ↦ A y j) x - coordPartial j (fun y ↦ A y i) x +
    (A x i * A x j - A x j * A x i)

/-- Definitional formula for `curvatureComp`. -/
theorem curvatureComp_def {d m : ℕ} :
    @curvatureComp d m = fun A i j x ↦
      coordPartial i (fun y ↦ A y j) x - coordPartial j (fun y ↦ A y i) x +
        (A x i * A x j - A x j * A x i) :=
  rfl

/-- Applied formula for `curvatureComp`. -/
theorem curvatureComp_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureComp A i j x =
      coordPartial i (fun y ↦ A y j) x - coordPartial j (fun y ↦ A y i) x +
        (A x i * A x j - A x j * A x i) :=
  rfl

/-- Half-curvature component `(1 / 2) F_{ij}` (matching the convention `F = dA + A ∧ A` in
`2`-form coordinates). -/
@[expose] def curvatureHalfComp {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℂ :=
  (1 / 2 : ℂ) • curvatureComp A i j x

/-- Definitional formula for `curvatureHalfComp`. -/
theorem curvatureHalfComp_def {d m : ℕ} :
    @curvatureHalfComp d m = fun A i j x ↦ (1 / 2 : ℂ) • curvatureComp A i j x :=
  rfl

/-- Applied formula for `curvatureHalfComp`. -/
theorem curvatureHalfComp_apply {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureHalfComp A i j x = (1 / 2 : ℂ) • curvatureComp A i j x :=
  rfl

/-- Antisymmetry of curvature components: `F_{ji} = -F_{ij}`. -/
theorem curvatureComp_antisymm {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureComp A j i x = -curvatureComp A i j x := by
  simp only [curvatureComp_apply]
  abel

/-- Diagonal curvature components vanish: `F_{ii} = 0`. -/
@[simp] theorem curvatureComp_self {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureComp A i i x = 0 := by
  simp [curvatureComp_apply]

/-- Antisymmetry of half-curvature components. -/
theorem curvatureHalfComp_antisymm {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureHalfComp A j i x = -curvatureHalfComp A i j x := by
  rw [curvatureHalfComp_apply, curvatureHalfComp_apply, curvatureComp_antisymm, smul_neg]

/-- Diagonal half-curvature components vanish. -/
@[simp] theorem curvatureHalfComp_self {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    curvatureHalfComp A i i x = 0 := by
  simp [curvatureHalfComp_apply]

/-- Ricci identity: the commutator of covariant derivatives equals the action of curvature. -/
theorem covDerivVec_comm {d m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin d))
    (hΦ : ContDiffAt ℝ 2 Φ x)
    (hAi : DifferentiableAt ℝ (fun y ↦ A y i) x)
    (hAj : DifferentiableAt ℝ (fun y ↦ A y j) x) :
    covDerivVec A i (covDerivVec A j Φ) x - covDerivVec A j (covDerivVec A i Φ) x =
      (curvatureComp A i j x).mulVec (Φ x) := by
  have hΦ1 : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  have hdi : DifferentiableAt ℝ (coordPartial i Φ) x := differentiableAt_coordPartial i hΦ
  have hdj : DifferentiableAt ℝ (coordPartial j Φ) x := differentiableAt_coordPartial j hΦ
  have hcov : ∀ k : Fin d,
      covDerivVec A k Φ = fun y ↦ coordPartial k Φ y + (A y k).mulVec (Φ y) :=
    fun _ ↦ rfl
  rw [hcov j, hcov i, covDerivVec_apply, covDerivVec_apply, curvatureComp_apply]
  rw [coordPartial_add i hdj (differentiableAt_mulVec hAj hΦ1),
    coordPartial_add j hdi (differentiableAt_mulVec hAi hΦ1),
    coordPartial_mulVec i hAj hΦ1, coordPartial_mulVec j hAi hΦ1,
    coordPartial_comm i j hΦ]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Fundamental-representation gauge transformation `(g · Φ)(x) = g(x) Φ(x)`. -/
@[expose] def gaugeTransformVec {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℂ :=
  (g x).mulVec (Φ x)

/-- Definitional formula for `gaugeTransformVec`. -/
theorem gaugeTransformVec_def {d m : ℕ} :
    @gaugeTransformVec d m = fun g Φ x ↦ (g x).mulVec (Φ x) :=
  rfl

/-- Applied formula for `gaugeTransformVec`. -/
theorem gaugeTransformVec_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaugeTransformVec g Φ x = (g x).mulVec (Φ x) :=
  rfl

/-- Adjoint-representation gauge transformation `(g · B)(x) = g(x) B(x) g(x)ᴴ`. -/
@[expose] def gaugeTransformMat {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℂ :=
  g x * B x * (g x)ᴴ

/-- Definitional formula for `gaugeTransformMat`. -/
theorem gaugeTransformMat_def {d m : ℕ} :
    @gaugeTransformMat d m = fun g B x ↦ g x * B x * (g x)ᴴ :=
  rfl

/-- Applied formula for `gaugeTransformMat`. -/
theorem gaugeTransformMat_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaugeTransformMat g B x = g x * B x * (g x)ᴴ :=
  rfl

/-- Gauge transformation of a matrix connection:
`A'^g_j(x) = g(x) A_j(x) g(x)ᴴ + g(x) ∂_j(gᴴ)(x)`. -/
@[expose] def gaugeTransformConn {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : Matrix (Fin m) (Fin m) ℂ :=
  g x * A x j * (g x)ᴴ + g x * coordPartial j (fun y ↦ (g y)ᴴ) x

/-- Definitional formula for `gaugeTransformConn`. -/
theorem gaugeTransformConn_def {d m : ℕ} :
    @gaugeTransformConn d m = fun g A x j ↦
      g x * A x j * (g x)ᴴ + g x * coordPartial j (fun y ↦ (g y)ᴴ) x :=
  rfl

/-- Applied formula for `gaugeTransformConn`. -/
theorem gaugeTransformConn_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gaugeTransformConn g A x j =
      g x * A x j * (g x)ᴴ + g x * coordPartial j (fun y ↦ (g y)ᴴ) x :=
  rfl

/-- Differentiating `g(y) g(y)ᴴ = 1` gives `g(x) ∂_j(gᴴ)(x) = -(∂_j g)(x) g(x)ᴴ`. -/
theorem unitary_mul_coordPartial_conjTranspose {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hg_diff : DifferentiableAt ℝ g x) (j : Fin d) :
    g x * coordPartial j (fun y ↦ (g y)ᴴ) x = -(coordPartial j g x) * (g x)ᴴ := by
  have hprod : (fun y ↦ g y * (g y)ᴴ) = fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext y r s
    exact congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hg_unit y)) r) s
  have h0 : coordPartial j (fun y ↦ g y * (g y)ᴴ) x = 0 := by
    rw [hprod, coordPartial_const]
  rw [coordPartial_matrix_mul j hg_diff (differentiableAt_conjTranspose hg_diff)] at h0
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right h0

/-- Equivalent form of the gauge-transformed connection:
`A'^g_j(x) = g(x) A_j(x) g(x)ᴴ - (∂_j g)(x) g(x)ᴴ`. -/
theorem gaugeTransformConn_eq_sub {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hg_diff : DifferentiableAt ℝ g x) (j : Fin d) :
    gaugeTransformConn g A x j =
      g x * A x j * (g x)ᴴ - coordPartial j g x * (g x)ᴴ := by
  rw [gaugeTransformConn_apply, unitary_mul_coordPartial_conjTranspose hg_unit hg_diff j,
    neg_mul, sub_eq_add_neg]

/-- A unitary gauge transformation preserves skew-adjointness of connection components. -/
theorem gaugeTransformConn_mem_skewAdjoint {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hg_diff : DifferentiableAt ℝ g x) (j : Fin d)
    (hA : A x j ∈ skewAdjoint (Matrix (Fin m) (Fin m) ℂ)) :
    gaugeTransformConn g A x j ∈ skewAdjoint (Matrix (Fin m) (Fin m) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  rw [gaugeTransformConn_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA, unitary_mul_coordPartial_conjTranspose hg_unit hg_diff j,
    coordPartial_conjTranspose j hg_diff, Matrix.conjTranspose_conjTranspose]
  noncomm_ring

/-- Gauge covariance of the vector covariant derivative:
`D'_j (g · Φ) = g · (D_j Φ)`. -/
theorem covDerivVec_gaugeTransform {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → Fin m → ℂ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_diff : DifferentiableAt ℝ g x) (hΦ_diff : DifferentiableAt ℝ Φ x) :
    covDerivVec (gaugeTransformConn g A) j (gaugeTransformVec g Φ) x =
      (g x).mulVec (covDerivVec A j Φ x) := by
  have hg1 : (g x)ᴴ * g x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hg_unit x)
  rw [covDerivVec_apply, covDerivVec_apply, gaugeTransformVec_def,
    coordPartial_mulVec j hg_diff hΦ_diff,
    gaugeTransformConn_eq_sub hg_unit A hg_diff j,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (g x * A x j), hg1, mul_one,
    Matrix.mul_assoc (coordPartial j g x), hg1, mul_one,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- Gauge covariance of the adjoint covariant derivative:
`D'_j (g B gᴴ) = g (D_j B) gᴴ`. -/
theorem covDerivMat_gaugeTransform {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (j : Fin d) (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hg_diff : DifferentiableAt ℝ g x) (hB_diff : DifferentiableAt ℝ B x) :
    covDerivMat (gaugeTransformConn g A) j (gaugeTransformMat g B) x =
      g x * covDerivMat A j B x * (g x)ᴴ := by
  have hg1 : (g x)ᴴ * g x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hg_unit x)
  have hgd : DifferentiableAt ℝ (fun y ↦ (g y)ᴴ) x := differentiableAt_conjTranspose hg_diff
  rw [covDerivMat_apply, covDerivMat_apply, gaugeTransformMat_def,
    coordPartial_matrix_mul j (differentiableAt_matrix_mul hg_diff hB_diff) hgd,
    coordPartial_matrix_mul j hg_diff hB_diff]
  have hL : gaugeTransformConn g A x j * (g x * B x * (g x)ᴴ) =
      g x * A x j * B x * (g x)ᴴ - coordPartial j g x * B x * (g x)ᴴ := by
    rw [gaugeTransformConn_eq_sub hg_unit A hg_diff j]
    calc
      (g x * A x j * (g x)ᴴ - coordPartial j g x * (g x)ᴴ) * (g x * B x * (g x)ᴴ)
        = g x * A x j * ((g x)ᴴ * g x) * B x * (g x)ᴴ -
            coordPartial j g x * ((g x)ᴴ * g x) * B x * (g x)ᴴ := by noncomm_ring
      _ = g x * A x j * B x * (g x)ᴴ - coordPartial j g x * B x * (g x)ᴴ := by
            rw [hg1]; noncomm_ring
  have hR : (g x * B x * (g x)ᴴ) * gaugeTransformConn g A x j =
      g x * B x * A x j * (g x)ᴴ + g x * B x * coordPartial j (fun y ↦ (g y)ᴴ) x := by
    rw [gaugeTransformConn_apply]
    calc
      (g x * B x * (g x)ᴴ) * (g x * A x j * (g x)ᴴ + g x * coordPartial j (fun y ↦ (g y)ᴴ) x)
        = g x * B x * ((g x)ᴴ * g x) * A x j * (g x)ᴴ +
            g x * B x * ((g x)ᴴ * g x) * coordPartial j (fun y ↦ (g y)ᴴ) x := by noncomm_ring
      _ = g x * B x * A x j * (g x)ᴴ + g x * B x * coordPartial j (fun y ↦ (g y)ᴴ) x := by
            rw [hg1]; noncomm_ring
  rw [hL, hR]
  noncomm_ring

/-- Gauge covariance of curvature: `F'_{ij}(x) = g(x) F_{ij}(x) g(x)ᴴ`. -/
theorem curvatureComp_gaugeTransform {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hg_c2 : ContDiffAt ℝ 2 g x)
    (hAi : DifferentiableAt ℝ (fun y ↦ A y i) x)
    (hAj : DifferentiableAt ℝ (fun y ↦ A y j) x) :
    curvatureComp (gaugeTransformConn g A) i j x =
      g x * curvatureComp A i j x * (g x)ᴴ := by
  have hg_diff : DifferentiableAt ℝ g x := hg_c2.differentiableAt (by norm_num)
  have hgd_c2 : ContDiffAt ℝ 2 (fun y ↦ (g y)ᴴ) x := contDiffAt_conjTranspose hg_c2
  have hgd_diff : DifferentiableAt ℝ (fun y ↦ (g y)ᴴ) x := differentiableAt_conjTranspose hg_diff
  have hg1 : (g x)ᴴ * g x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hg_unit x)
  have hdg : ∀ k : Fin d, DifferentiableAt ℝ (coordPartial k (fun y ↦ (g y)ᴴ)) x :=
    fun k ↦ differentiableAt_coordPartial k hgd_c2
  have hpart : ∀ (a b : Fin d), DifferentiableAt ℝ (fun y ↦ A y b) x →
      coordPartial a (fun y ↦ gaugeTransformConn g A y b) x +
        gaugeTransformConn g A x a * gaugeTransformConn g A x b =
      g x * (coordPartial a (fun y ↦ A y b) x + A x a * A x b) * (g x)ᴴ +
        g x * (A x b * coordPartial a (fun y ↦ (g y)ᴴ) x +
          A x a * coordPartial b (fun y ↦ (g y)ᴴ) x) +
        g x * coordPartial a (coordPartial b (fun y ↦ (g y)ᴴ)) x := by
    intro a b hAb
    have hdiff1 : DifferentiableAt ℝ (fun y ↦ g y * A y b * (g y)ᴴ) x :=
      differentiableAt_matrix_mul (differentiableAt_matrix_mul hg_diff hAb) hgd_diff
    have hdiff2 : DifferentiableAt ℝ (fun y ↦ g y * coordPartial b (fun z ↦ (g z)ᴴ) y) x :=
      differentiableAt_matrix_mul hg_diff (hdg b)
    have hd : coordPartial a (fun y ↦ gaugeTransformConn g A y b) x =
        (coordPartial a g x * A x b + g x * coordPartial a (fun y ↦ A y b) x) * (g x)ᴴ +
          g x * A x b * coordPartial a (fun y ↦ (g y)ᴴ) x +
          (coordPartial a g x * coordPartial b (fun y ↦ (g y)ᴴ) x +
            g x * coordPartial a (coordPartial b (fun y ↦ (g y)ᴴ)) x) := by
      simp only [gaugeTransformConn_apply]
      rw [coordPartial_add a hdiff1 hdiff2,
        coordPartial_matrix_mul a (differentiableAt_matrix_mul hg_diff hAb) hgd_diff,
        coordPartial_matrix_mul a hg_diff hAb,
        coordPartial_matrix_mul a hg_diff (hdg b)]
    have hmul : gaugeTransformConn g A x a * gaugeTransformConn g A x b =
        g x * A x a * A x b * (g x)ᴴ + g x * A x a * coordPartial b (fun y ↦ (g y)ᴴ) x -
          coordPartial a g x * A x b * (g x)ᴴ -
          coordPartial a g x * coordPartial b (fun y ↦ (g y)ᴴ) x := by
      rw [gaugeTransformConn_eq_sub hg_unit A hg_diff a, gaugeTransformConn_apply]
      calc
        (g x * A x a * (g x)ᴴ - coordPartial a g x * (g x)ᴴ) *
            (g x * A x b * (g x)ᴴ + g x * coordPartial b (fun y ↦ (g y)ᴴ) x)
          = g x * A x a * ((g x)ᴴ * g x) * A x b * (g x)ᴴ +
              g x * A x a * ((g x)ᴴ * g x) * coordPartial b (fun y ↦ (g y)ᴴ) x -
              coordPartial a g x * ((g x)ᴴ * g x) * A x b * (g x)ᴴ -
              coordPartial a g x * ((g x)ᴴ * g x) * coordPartial b (fun y ↦ (g y)ᴴ) x := by
            noncomm_ring
        _ = g x * A x a * A x b * (g x)ᴴ + g x * A x a * coordPartial b (fun y ↦ (g y)ᴴ) x -
              coordPartial a g x * A x b * (g x)ᴴ -
              coordPartial a g x * coordPartial b (fun y ↦ (g y)ᴴ) x := by
            rw [hg1]; noncomm_ring
    rw [hd, hmul]
    noncomm_ring
  have h1 := hpart i j hAj
  have h2 := hpart j i hAi
  have hschwarz : coordPartial i (coordPartial j (fun y ↦ (g y)ᴴ)) x =
      coordPartial j (coordPartial i (fun y ↦ (g y)ᴴ)) x :=
    coordPartial_comm i j hgd_c2
  have hdiff : curvatureComp (gaugeTransformConn g A) i j x =
      (coordPartial i (fun y ↦ gaugeTransformConn g A y j) x +
        gaugeTransformConn g A x i * gaugeTransformConn g A x j) -
      (coordPartial j (fun y ↦ gaugeTransformConn g A y i) x +
        gaugeTransformConn g A x j * gaugeTransformConn g A x i) := by
    simp only [curvatureComp_apply]
    abel
  rw [hdiff, h1, h2, hschwarz, curvatureComp_apply]
  noncomm_ring

/-- Gauge invariance of the trace of curvature components:
`tr(F'_{ij}(x)) = tr(F_{ij}(x))`. -/
theorem trace_curvatureComp_gaugeTransform {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℂ}
    (hg_unit : ∀ y, g y ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (A : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hg_c2 : ContDiffAt ℝ 2 g x)
    (hAi : DifferentiableAt ℝ (fun y ↦ A y i) x)
    (hAj : DifferentiableAt ℝ (fun y ↦ A y j) x) :
    (curvatureComp (gaugeTransformConn g A) i j x).trace =
      (curvatureComp A i j x).trace := by
  have hg1 : (g x)ᴴ * g x = 1 := Matrix.mem_unitaryGroup_iff'.mp (hg_unit x)
  rw [curvatureComp_gaugeTransform hg_unit A i j hg_c2 hAi hAj,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hg1, one_mul]

/-! ### 3. Algebraic `U(2)` Electroweak Rotation -/

/-- Orthogonal Weinberg-angle rotation mapping `(V³, X⁰)` to `(Z, A)`:
`Z = V³ cos θ - X⁰ sin θ`, `A = V³ sin θ + X⁰ cos θ`. -/
@[expose] def electroweakMix (θ : ℝ) (v3 x0 : ℝ) : ℝ × ℝ :=
  (v3 * Real.cos θ - x0 * Real.sin θ, v3 * Real.sin θ + x0 * Real.cos θ)

/-- Definitional formula for `electroweakMix`. -/
theorem electroweakMix_def :
    electroweakMix = fun θ v3 x0 ↦
      (v3 * Real.cos θ - x0 * Real.sin θ, v3 * Real.sin θ + x0 * Real.cos θ) :=
  rfl

/-- Applied formula for `electroweakMix`. -/
theorem electroweakMix_apply (θ v3 x0 : ℝ) :
    electroweakMix θ v3 x0 =
      (v3 * Real.cos θ - x0 * Real.sin θ, v3 * Real.sin θ + x0 * Real.cos θ) :=
  rfl

/-- Inverse orthogonal rotation mapping `(Z, A)` back to `(V³, X⁰)`:
`V³ = Z cos θ + A sin θ`, `X⁰ = -Z sin θ + A cos θ`. -/
@[expose] def electroweakUnmix (θ : ℝ) (z a : ℝ) : ℝ × ℝ :=
  (z * Real.cos θ + a * Real.sin θ, -z * Real.sin θ + a * Real.cos θ)

/-- Definitional formula for `electroweakUnmix`. -/
theorem electroweakUnmix_def :
    electroweakUnmix = fun θ z a ↦
      (z * Real.cos θ + a * Real.sin θ, -z * Real.sin θ + a * Real.cos θ) :=
  rfl

/-- Applied formula for `electroweakUnmix`. -/
theorem electroweakUnmix_apply (θ z a : ℝ) :
    electroweakUnmix θ z a =
      (z * Real.cos θ + a * Real.sin θ, -z * Real.sin θ + a * Real.cos θ) :=
  rfl

/-- `electroweakUnmix θ` is a left inverse to `electroweakMix θ`. -/
@[simp] theorem electroweakUnmix_electroweakMix (θ v3 x0 : ℝ) :
    electroweakUnmix θ (electroweakMix θ v3 x0).1 (electroweakMix θ v3 x0).2 = (v3, x0) := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [electroweakMix_apply, electroweakUnmix_apply, Prod.mk.injEq]
  constructor
  · linear_combination v3 * htrig
  · linear_combination x0 * htrig

/-- `electroweakUnmix θ` is a right inverse to `electroweakMix θ`. -/
@[simp] theorem electroweakMix_electroweakUnmix (θ z a : ℝ) :
    electroweakMix θ (electroweakUnmix θ z a).1 (electroweakUnmix θ z a).2 = (z, a) := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [electroweakMix_apply, electroweakUnmix_apply, Prod.mk.injEq]
  constructor
  · linear_combination z * htrig
  · linear_combination a * htrig

/-- Orthogonality of `electroweakMix`: `Z² + A² = (V³)² + (X⁰)²`. -/
theorem electroweakMix_norm_sq (θ v3 x0 : ℝ) :
    (electroweakMix θ v3 x0).1 ^ 2 + (electroweakMix θ v3 x0).2 ^ 2 = v3 ^ 2 + x0 ^ 2 := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [electroweakMix_apply]
  linear_combination (v3 ^ 2 + x0 ^ 2) * htrig

/-- Orthogonality of `electroweakUnmix`: `(V³)² + (X⁰)² = Z² + A²`. -/
theorem electroweakUnmix_norm_sq (θ z a : ℝ) :
    (electroweakUnmix θ z a).1 ^ 2 + (electroweakUnmix θ z a).2 ^ 2 = z ^ 2 + a ^ 2 := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [electroweakUnmix_apply]
  linear_combination (z ^ 2 + a ^ 2) * htrig

/-- Complex charged gauge field combination `W = (V¹ - i V²) / √2`. -/
@[expose] def chargedBoson (v1 v2 : ℝ) : ℂ :=
  ((v1 : ℂ) - Complex.I * (v2 : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Definitional formula for `chargedBoson`. -/
theorem chargedBoson_def :
    chargedBoson = fun v1 v2 : ℝ ↦ ((v1 : ℂ) - Complex.I * (v2 : ℂ)) / (Real.sqrt 2 : ℂ) :=
  rfl

/-- Applied formula for `chargedBoson`. -/
theorem chargedBoson_apply (v1 v2 : ℝ) :
    chargedBoson v1 v2 = ((v1 : ℂ) - Complex.I * (v2 : ℂ)) / (Real.sqrt 2 : ℂ) :=
  rfl

/-- Squared modulus identity `2 |W|² = (V¹)² + (V²)²`. -/
theorem two_mul_normSq_chargedBoson (v1 v2 : ℝ) :
    2 * Complex.normSq (chargedBoson v1 v2) = v1 ^ 2 + v2 ^ 2 := by
  rw [chargedBoson_apply, map_div₀, Complex.normSq_ofReal]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnum : Complex.normSq ((v1 : ℂ) - Complex.I * (v2 : ℂ)) = v1 ^ 2 + v2 ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [hnum, h2]
  ring

/-- Exact `2 × 2` Hermitian matrix identity expressing `v₁ σ₁ + v₂ σ₂ + v₃ σ₃` in terms of
`chargedBoson v₁ v₂`. -/
theorem pauli_linComb_eq_chargedBoson (v1 v2 v3 : ℝ) :
    v1 • pauliBasis 1 + v2 • pauliBasis 2 + v3 • pauliBasis 3 =
      !![(v3 : ℂ), (Real.sqrt 2 : ℂ) * chargedBoson v1 v2;
         (Real.sqrt 2 : ℂ) * star (chargedBoson v1 v2), -(v3 : ℂ)] := by
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.real_smul]
  · simp [Complex.real_smul, chargedBoson_apply]
    field_simp [hsq_ne]
    ring
  · simp [Complex.real_smul, chargedBoson_apply]
    field_simp [hsq_ne]
  · simp [Complex.real_smul]

/-- Exact Higgs-doublet action identity: under `g' = g tan θ` (`cos θ ≠ 0`) and
`z = V³ cos θ - X⁰ sin θ`, the `u(2)` gauge connection acts on `![0, φ]` via the charged boson
`W = (V¹ - i V²) / √2` and neutral boson `Z`, decoupling the photon `A`. -/
theorem higgsAction_electroweak {g g' θ v1 v2 v3 x0 : ℝ} {φ : ℂ}
    (hcos : Real.cos θ ≠ 0) (hg' : g' = g * Real.tan θ) :
    ((-(Complex.I / 2)) •
      (g • (v1 • pauliBasis 1 + v2 • pauliBasis 2 + v3 • pauliBasis 3) +
        g' • (x0 • pauliBasis 0))).mulVec ![0, φ] =
      ![-(Complex.I * (g : ℂ) / (Real.sqrt 2 : ℂ)) * chargedBoson v1 v2 * φ,
        (Complex.I * (g : ℂ) / (2 * (Real.cos θ : ℂ))) *
          ((electroweakMix θ v3 x0).1 : ℂ) * φ] := by
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  rw [pauli_linComb_eq_chargedBoson]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, pauliBasis_zero, Matrix.one_apply_ne,
      ne_eq, Fin.zero_ne_one, not_false_eq_true, add_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, zero_add, Complex.real_smul]
    rw [← hsq]
    field_simp [hsq_ne]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, pauliBasis_zero, Matrix.one_apply_eq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, zero_add, Complex.real_smul, electroweakMix_apply, hg',
      Real.tan_eq_sin_div_cos, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hcos_c]
    ring

end UnitaryGauge
