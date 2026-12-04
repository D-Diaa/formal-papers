module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumCircuit.Gates

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Test Circuits, Basis-Overlap Extraction, and Ancilla Entanglement

This module develops the real and imaginary Hadamard test circuits on
`EuclideanSpace ℂ (Fin 2 × ι)` over `PaperLib.QuantumCircuit` gates, ancilla measurement
probabilities, basis-overlap extraction via unpreparation and basis permutation (`basisSwapOp`),
and the target-basis ancilla-entangling operator $\mathcal{K}_k$ (`entangleBasisOp`). All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.QuantumCircuit.ancillaProb`: ancilla measurement probability
  $\sum_i \|v_{(b, i)}\|^2$ on `EuclideanSpace ℂ (Fin 2 × ι)`, with nonnegativity and normalization
  `ancillaProb_zero_add_one`.
- `PaperLib.QuantumCircuit.hadamardTestRealOp`, `PaperLib.QuantumCircuit.hadamardTestImagOp`:
  real and imaginary Hadamard test circuits, exact output states
  `hadamardTestRealOp_tensorState_zero` and `hadamardTestImagOp_tensorState_zero`, and exact
  probability formulas recovering $\mathrm{Re}\langle \psi, U\psi\rangle$ and
  $\mathrm{Im}\langle \psi, U\psi\rangle$ via $1 - 2 P(|1\rangle) = 2 P(|0\rangle) - 1$.
- `PaperLib.QuantumCircuit.basisSwapOp`, `PaperLib.QuantumCircuit.basisOverlapUnitary_apply`: basis
  permutation and unpreparation circuit recovering $\mathrm{Re}(\psi_k)$ and $\mathrm{Im}(\psi_k)$.
- `PaperLib.QuantumCircuit.entangleBasisOp`, `PaperLib.QuantumCircuit.entangleHadamardAncillaOp`:
  target-basis ancilla-entangling operator $\mathcal{K}_k$ and composition with Hadamard test
  circuits.
- `PaperLib.QuantumCircuit.not_two_mul_ancillaProb_one_sub_one_eq_re_inner`,
  `PaperLib.QuantumCircuit.exists_hadamardTestImagOp_fin_two_counterexample`: separation and sign
  witnesses on `Fin 2`.

## References

- R. Cleve, A. Ekert, C. Macchiavello, and M. Mosca, *Quantum algorithms revisited*, Proceedings of
  the Royal Society of London. Series A: Mathematical, Physical and Engineering Sciences (1998),
  doi:10.1098/rspa.1998.0164.
- D. Aharonov, V. Jones, and Z. Landau, *A Polynomial Quantum Algorithm for Approximating the
  Jones Polynomial*, Algorithmica (2008), doi:10.1007/s00453-008-9168-0.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace PaperLib.QuantumCircuit

/-! ### Tensor-state bilinearity helpers -/

section TensorStateHelpers

/-- Right additivity of `tensorState`. -/
@[simp] lemma tensorState_add_right {ι₁ ι₂ : Type*} (u : EuclideanSpace ℂ ι₁)
    (v₁ v₂ : EuclideanSpace ℂ ι₂) :
    tensorState u (v₁ + v₂) = tensorState u v₁ + tensorState u v₂ := by
  ext ⟨i₁, i₂⟩; simp [tensorState_apply, mul_add]

/-- Left subtraction of `tensorState`. -/
@[simp] lemma tensorState_sub_left {ι₁ ι₂ : Type*} (u₁ u₂ : EuclideanSpace ℂ ι₁)
    (v : EuclideanSpace ℂ ι₂) :
    tensorState (u₁ - u₂) v = tensorState u₁ v - tensorState u₂ v := by
  ext ⟨i₁, i₂⟩; simp [tensorState_apply, sub_mul]

/-- Right subtraction of `tensorState`. -/
@[simp] lemma tensorState_sub_right {ι₁ ι₂ : Type*} (u : EuclideanSpace ℂ ι₁)
    (v₁ v₂ : EuclideanSpace ℂ ι₂) :
    tensorState u (v₁ - v₂) = tensorState u v₁ - tensorState u v₂ := by
  ext ⟨i₁, i₂⟩; simp [tensorState_apply, mul_sub]

/-- Right scalar multiplication of `tensorState`. -/
@[simp] lemma tensorState_smul_right {ι₁ ι₂ : Type*} (u : EuclideanSpace ℂ ι₁)
    (c : ℂ) (v : EuclideanSpace ℂ ι₂) :
    tensorState u (c • v) = c • tensorState u v := by
  ext ⟨i₁, i₂⟩; simp [tensorState_apply]; ring

end TensorStateHelpers

/-! ### Ancilla measurement probabilities -/

section AncillaProb

/-- Probability weight of ancilla outcome $b \in \mathrm{Fin}\,2$ for
$v \in \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2 \times \iota)$. -/
noncomputable def ancillaProb {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) : ℝ :=
  ∑ i : ι, ‖v.ofLp (b, i)‖ ^ 2

/-- Definitional expansion of `ancillaProb`. -/
lemma ancillaProb_def {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) :
    ancillaProb v b = ∑ i : ι, ‖v.ofLp (b, i)‖ ^ 2 := by rfl

/-- Ancilla probabilities are nonnegative. -/
lemma ancillaProb_nonneg {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) : 0 ≤ ancillaProb v b := by
  dsimp only [ancillaProb]
  positivity

/-- Total ancilla probability equals the squared norm $\|v\|^2$. -/
theorem ancillaProb_zero_add_one {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (Fin 2 × ι)) :
    ancillaProb v 0 + ancillaProb v 1 = ‖v‖ ^ 2 := by
  rw [ancillaProb_def, ancillaProb_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Ancilla probability is bounded above by $\|v\|^2$. -/
lemma ancillaProb_le_norm_sq {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) :
    ancillaProb v b ≤ ‖v‖ ^ 2 := by
  rw [← ancillaProb_zero_add_one v]
  fin_cases b
  · dsimp; linarith [ancillaProb_nonneg v 1]
  · dsimp; linarith [ancillaProb_nonneg v 0]

/-- Scaling behavior of `ancillaProb` under scalar multiplication. -/
@[simp] lemma ancillaProb_smul {ι : Type*} [Fintype ι]
    (c : ℂ) (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) :
    ancillaProb (c • v) b = ‖c‖ ^ 2 * ancillaProb v b := by
  simp only [ancillaProb_def, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum]

/-- Ancilla probability of a product state $u \otimes \psi$. -/
@[simp] theorem ancillaProb_tensorState {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℂ (Fin 2)) (ψ : EuclideanSpace ℂ ι) (b : Fin 2) :
    ancillaProb (tensorState u ψ) b = ‖u.ofLp b‖ ^ 2 * ‖ψ‖ ^ 2 := by
  simp only [ancillaProb_def, tensorState_apply, norm_mul, mul_pow, ← Finset.mul_sum,
    EuclideanSpace.norm_sq_eq]

/-- Ancilla probability $P(|0\rangle)$ on a superposition
$|0\rangle \otimes w_0 + |1\rangle \otimes w_1$. -/
lemma ancillaProb_tensorState_zero_add_one_zero {ι : Type*} [Fintype ι]
    (w₀ w₁ : EuclideanSpace ℂ ι) :
    ancillaProb (tensorState (EuclideanSpace.single 0 1) w₀ +
      tensorState (EuclideanSpace.single 1 1) w₁) 0 = ‖w₀‖ ^ 2 := by
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [ancillaProb_def, PiLp.add_apply, tensorState_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, h01, one_mul, zero_mul, add_zero,
    EuclideanSpace.norm_sq_eq]

/-- Ancilla probability $P(|1\rangle)$ on a superposition
$|0\rangle \otimes w_0 + |1\rangle \otimes w_1$. -/
lemma ancillaProb_tensorState_zero_add_one_one {ι : Type*} [Fintype ι]
    (w₀ w₁ : EuclideanSpace ℂ ι) :
    ancillaProb (tensorState (EuclideanSpace.single 0 1) w₀ +
      tensorState (EuclideanSpace.single 1 1) w₁) 1 = ‖w₁‖ ^ 2 := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [ancillaProb_def, PiLp.add_apply, tensorState_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, h10, ↓reduceIte, zero_mul, one_mul, zero_add,
    EuclideanSpace.norm_sq_eq]

end AncillaProb

/-! ### Real and imaginary Hadamard test circuits -/

section HadamardTestOps

/-- Real Hadamard test circuit $(H \otimes I)\,\mathrm{ctrl}(U)\,(H \otimes I)$ on
`EuclideanSpace ℂ (Fin 2 × ι)`. -/
noncomputable def hadamardTestRealOp {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × ι) :=
  ((tensorLeftOp hadamardEquiv).trans (controlledOp U)).trans (tensorLeftOp hadamardEquiv)

/-- Definitional expansion of `hadamardTestRealOp`. -/
lemma hadamardTestRealOp_def {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    hadamardTestRealOp U =
      ((tensorLeftOp hadamardEquiv).trans (controlledOp U)).trans (tensorLeftOp hadamardEquiv) := by
  rfl

/-- Evaluation of `hadamardTestRealOp U`. -/
@[grind =] lemma hadamardTestRealOp_apply {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ (Fin 2 × ι)) :
    hadamardTestRealOp U v =
      tensorLeftOp hadamardEquiv (controlledOp U (tensorLeftOp hadamardEquiv v)) := by
  rfl

/-- Imaginary Hadamard test circuit $(H \otimes I)\,\mathrm{ctrl}(U)\,((S^\dagger H) \otimes I)$
on `EuclideanSpace ℂ (Fin 2 × ι)`. -/
noncomputable def hadamardTestImagOp {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × ι) :=
  ((tensorLeftOp (hadamardEquiv.trans phaseSDagEquiv)).trans (controlledOp U)).trans
    (tensorLeftOp hadamardEquiv)

/-- Definitional expansion of `hadamardTestImagOp`. -/
lemma hadamardTestImagOp_def {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    hadamardTestImagOp U =
      ((tensorLeftOp (hadamardEquiv.trans phaseSDagEquiv)).trans (controlledOp U)).trans
        (tensorLeftOp hadamardEquiv) := by
  rfl

/-- Evaluation of `hadamardTestImagOp U`. -/
@[grind =] lemma hadamardTestImagOp_apply {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ (Fin 2 × ι)) :
    hadamardTestImagOp U v =
      tensorLeftOp hadamardEquiv
        (controlledOp U (tensorLeftOp (hadamardEquiv.trans phaseSDagEquiv) v)) := by
  rfl

private lemma inv_sqrt2_mul_self :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Exact output state of `hadamardTestRealOp U` on $|0\rangle \otimes \psi$. -/
@[simp] theorem hadamardTestRealOp_tensorState_zero {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ) =
      (1 / 2 : ℂ) • (tensorState (EuclideanSpace.single 0 1) (ψ + U ψ) +
        tensorState (EuclideanSpace.single 1 1) (ψ - U ψ)) := by
  rw [hadamardTestRealOp_apply, tensorLeftOp_tensorState, hadamardEquiv_zero,
    tensorState_smul_left, tensorState_add_left, map_smul, map_add,
    controlledOp_tensorState_zero, controlledOp_tensorState_one, map_smul, map_add,
    tensorLeftOp_tensorState, tensorLeftOp_tensorState, hadamardEquiv_zero, hadamardEquiv_one,
    tensorState_smul_left, tensorState_smul_left, ← smul_add, smul_smul, inv_sqrt2_mul_self]
  congr 1
  simp only [tensorState_add_left, tensorState_sub_left, tensorState_add_right,
    tensorState_sub_right]
  abel

/-- Exact output state of `hadamardTestImagOp U` on $|0\rangle \otimes \psi$. -/
@[simp] theorem hadamardTestImagOp_tensorState_zero {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ) =
      (1 / 2 : ℂ) • (tensorState (EuclideanSpace.single 0 1) (ψ - Complex.I • U ψ) +
        tensorState (EuclideanSpace.single 1 1) (ψ + Complex.I • U ψ)) := by
  rw [hadamardTestImagOp_apply, tensorLeftOp_tensorState, LinearIsometryEquiv.trans_apply,
    hadamardEquiv_zero, map_smul, map_add, phaseSDagEquiv_zero, phaseSDagEquiv_one,
    tensorState_smul_left, tensorState_add_left, tensorState_smul_left]
  simp only [map_smul, map_add, controlledOp_tensorState_zero, controlledOp_tensorState_one,
    tensorLeftOp_tensorState, hadamardEquiv_zero, hadamardEquiv_one, tensorState_smul_left]
  rw [smul_add]
  simp only [smul_smul]
  rw [inv_sqrt2_mul_self, mul_left_comm, inv_sqrt2_mul_self, ← smul_smul]
  simp only [tensorState_add_left, tensorState_sub_left, tensorState_add_right,
    tensorState_sub_right, tensorState_smul_right, smul_add, smul_sub]
  module

private lemma norm_sq_add_sub_helpers {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    ‖ψ + U ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 + 2 * (inner ℂ ψ (U ψ)).re ∧
    ‖ψ - U ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 - 2 * (inner ℂ ψ (U ψ)).re ∧
    ‖ψ - Complex.I • U ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 + 2 * (inner ℂ ψ (U ψ)).im ∧
    ‖ψ + Complex.I • U ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 - 2 * (inner ℂ ψ (U ψ)).im := by
  have hU_norm : ‖U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [U.norm_map]
  have hre : ∀ x y : EuclideanSpace ℂ ι, ‖x + y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (inner ℂ x y).re := fun x y ↦ by
    have h := norm_add_sq (𝕜 := ℂ) x y
    simp only [RCLike.re_to_complex] at h; linarith
  have hre_sub : ∀ x y : EuclideanSpace ℂ ι, ‖x - y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (inner ℂ x y).re := fun x y ↦ by
    have h := norm_sub_sq (𝕜 := ℂ) x y
    simp only [RCLike.re_to_complex] at h; linarith
  have hI_norm : ‖Complex.I • U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_smul, Complex.norm_I, one_mul, hU_norm]
  have him_inner : (inner ℂ ψ (Complex.I • U ψ)).re = -(inner ℂ ψ (U ψ)).im := by
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre ψ (U ψ), hU_norm]; ring
  · rw [hre_sub ψ (U ψ), hU_norm]; ring
  · rw [hre_sub ψ (Complex.I • U ψ), hI_norm, him_inner]; ring
  · rw [hre ψ (Complex.I • U ψ), hI_norm, him_inner]; ring

/-- General-norm formula for $P(|0\rangle)$ in the real Hadamard test. -/
theorem ancillaProb_hadamardTestRealOp_zero_eq {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      (‖ψ‖ ^ 2 + (inner ℂ ψ (U ψ)).re) / 2 := by
  rw [hadamardTestRealOp_tensorState_zero, ancillaProb_smul,
    ancillaProb_tensorState_zero_add_one_zero, (norm_sq_add_sub_helpers U ψ).1]
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hnorm]; ring

/-- General-norm formula for $P(|1\rangle)$ in the real Hadamard test. -/
theorem ancillaProb_hadamardTestRealOp_one_eq {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      (‖ψ‖ ^ 2 - (inner ℂ ψ (U ψ)).re) / 2 := by
  rw [hadamardTestRealOp_tensorState_zero, ancillaProb_smul,
    ancillaProb_tensorState_zero_add_one_one, (norm_sq_add_sub_helpers U ψ).2.1]
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hnorm]; ring

/-- General-norm formula for $P(|0\rangle)$ in the imaginary Hadamard test. -/
theorem ancillaProb_hadamardTestImagOp_zero_eq {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      (‖ψ‖ ^ 2 + (inner ℂ ψ (U ψ)).im) / 2 := by
  rw [hadamardTestImagOp_tensorState_zero, ancillaProb_smul,
    ancillaProb_tensorState_zero_add_one_zero, (norm_sq_add_sub_helpers U ψ).2.2.1]
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hnorm]; ring

/-- General-norm formula for $P(|1\rangle)$ in the imaginary Hadamard test. -/
theorem ancillaProb_hadamardTestImagOp_one_eq {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      (‖ψ‖ ^ 2 - (inner ℂ ψ (U ψ)).im) / 2 := by
  rw [hadamardTestImagOp_tensorState_zero, ancillaProb_smul,
    ancillaProb_tensorState_zero_add_one_one, (norm_sq_add_sub_helpers U ψ).2.2.2]
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hnorm]; ring

/-- Exact probability $P(|0\rangle) = \frac{1 + \mathrm{Re}\langle\psi, U\psi\rangle}{2}$ in the
real Hadamard test for unit vector $\psi$. -/
theorem ancillaProb_hadamardTestRealOp_zero {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      (1 + (inner ℂ ψ (U ψ)).re) / 2 := by
  rw [ancillaProb_hadamardTestRealOp_zero_eq, hψ, one_pow]

/-- Exact probability $P(|1\rangle) = \frac{1 - \mathrm{Re}\langle\psi, U\psi\rangle}{2}$ in the
real Hadamard test for unit vector $\psi$. -/
theorem ancillaProb_hadamardTestRealOp_one {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      (1 - (inner ℂ ψ (U ψ)).re) / 2 := by
  rw [ancillaProb_hadamardTestRealOp_one_eq, hψ, one_pow]

/-- Exact recovery $\mathrm{Re}\langle\psi, U\psi\rangle = 1 - 2 P(|1\rangle)$ from the real
Hadamard test. -/
theorem re_inner_eq_one_sub_two_mul_ancillaProb_hadamardTestRealOp {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ (U ψ)).re =
      1 - 2 * ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 := by
  rw [ancillaProb_hadamardTestRealOp_one U hψ]; ring

/-- Exact recovery $\mathrm{Re}\langle\psi, U\psi\rangle = 2 P(|0\rangle) - 1$ from the real
Hadamard test. -/
theorem re_inner_eq_two_mul_ancillaProb_hadamardTestRealOp_zero_sub_one {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ (U ψ)).re =
      2 * ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 - 1 := by
  rw [ancillaProb_hadamardTestRealOp_zero U hψ]; ring

/-- Exact probability $P(|0\rangle) = \frac{1 + \mathrm{Im}\langle\psi, U\psi\rangle}{2}$ in the
imaginary Hadamard test for unit vector $\psi$. -/
theorem ancillaProb_hadamardTestImagOp_zero {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      (1 + (inner ℂ ψ (U ψ)).im) / 2 := by
  rw [ancillaProb_hadamardTestImagOp_zero_eq, hψ, one_pow]

/-- Exact probability $P(|1\rangle) = \frac{1 - \mathrm{Im}\langle\psi, U\psi\rangle}{2}$ in the
imaginary Hadamard test for unit vector $\psi$. -/
theorem ancillaProb_hadamardTestImagOp_one {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      (1 - (inner ℂ ψ (U ψ)).im) / 2 := by
  rw [ancillaProb_hadamardTestImagOp_one_eq, hψ, one_pow]

/-- Exact recovery $\mathrm{Im}\langle\psi, U\psi\rangle = 1 - 2 P(|1\rangle)$ from the
imaginary Hadamard test. -/
theorem im_inner_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ (U ψ)).im =
      1 - 2 * ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 := by
  rw [ancillaProb_hadamardTestImagOp_one U hψ]; ring

/-- Exact recovery $\mathrm{Im}\langle\psi, U\psi\rangle = 2 P(|0\rangle) - 1$ from the
imaginary Hadamard test. -/
theorem im_inner_eq_two_mul_ancillaProb_hadamardTestImagOp_zero_sub_one {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ (U ψ)).im =
      2 * ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 - 1 := by
  rw [ancillaProb_hadamardTestImagOp_zero U hψ]; ring

end HadamardTestOps

/-! ### Basis-overlap Hadamard test via unpreparation and basis permutation -/

section BasisOverlapHadamardTest

/-- Unitary permutation swapping computational basis vectors $|a\rangle$ and $|b\rangle$ on
`EuclideanSpace ℂ ι`. -/
noncomputable def basisSwapOp {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap a b)

/-- Definitional expansion of `basisSwapOp`. -/
lemma basisSwapOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    basisSwapOp a b = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap a b) := by rfl

/-- Coordinate evaluation of `basisSwapOp a b`. -/
@[simp, grind =] lemma basisSwapOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (v : EuclideanSpace ℂ ι) (i : ι) :
    (basisSwapOp a b v).ofLp i = v.ofLp (Equiv.swap a b i) := by rfl

/-- `basisSwapOp a b` is self-inverse. -/
@[simp] theorem basisSwapOp_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    (basisSwapOp a b).symm = basisSwapOp a b := by
  ext v i
  rw [basisSwapOp_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  exact (basisSwapOp_apply a b v i).symm

/-- Action of `basisSwapOp a b` on an arbitrary computational basis vector $|c\rangle$. -/
@[simp] theorem basisSwapOp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι) :
    basisSwapOp a b (EuclideanSpace.single c 1) =
      EuclideanSpace.single (Equiv.swap a b c) 1 := by
  ext i
  rw [basisSwapOp_apply, EuclideanSpace.single, EuclideanSpace.single]
  simp [Equiv.swap_apply_eq_iff]

/-- Action of `basisSwapOp a b` on $|a\rangle$, yielding $|b\rangle$. -/
theorem basisSwapOp_single_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    basisSwapOp a b (EuclideanSpace.single a 1) = EuclideanSpace.single b 1 := by
  simp

/-- Action of `basisSwapOp a b` on $|b\rangle$, yielding $|a\rangle$. -/
theorem basisSwapOp_single_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    basisSwapOp a b (EuclideanSpace.single b 1) = EuclideanSpace.single a 1 := by
  simp

/-- Unpreparation followed by `basisSwapOp z₀ k` maps $\psi = I_\psi |z_0\rangle$ to $|k\rangle$. -/
theorem basisOverlapUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    (I_ψ.symm.trans (basisSwapOp z₀ k)) ψ = EuclideanSpace.single k 1 := by
  rw [LinearIsometryEquiv.trans_apply, ← hψ, LinearIsometryEquiv.symm_apply_apply,
    basisSwapOp_single_left]

/-- Basis-overlap inner product $\langle \psi, (U_{0 \to k} I_\psi^\dagger) \psi \rangle =
\overline{\psi_k}$. -/
theorem inner_basisOverlapUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    inner ℂ ψ ((I_ψ.symm.trans (basisSwapOp z₀ k)) ψ) = star (ψ.ofLp k) := by
  rw [basisOverlapUnitary_apply I_ψ z₀ k hψ, EuclideanSpace.inner_single_right, one_mul]; rfl

/-- Real part of the basis-overlap inner product equals $\mathrm{Re}(\psi_k)$. -/
theorem re_inner_basisOverlapUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    (inner ℂ ψ ((I_ψ.symm.trans (basisSwapOp z₀ k)) ψ)).re = (ψ.ofLp k).re := by
  rw [inner_basisOverlapUnitary I_ψ z₀ k hψ, Complex.star_def, Complex.conj_re]

/-- Imaginary part of the basis-overlap inner product equals $-\mathrm{Im}(\psi_k)$. -/
theorem im_inner_basisOverlapUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    (inner ℂ ψ ((I_ψ.symm.trans (basisSwapOp z₀ k)) ψ)).im = -(ψ.ofLp k).im := by
  rw [inner_basisOverlapUnitary I_ψ z₀ k hψ, Complex.star_def, Complex.conj_im]

/-- Composition of state preparation $(I \otimes I_\psi)$ on $|0, z_0\rangle$ with the real
Hadamard basis-overlap circuit. -/
theorem hadamardTestRealOp_comp_statePrep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    ((tensorRightOp I_ψ).trans (hadamardTestRealOp (I_ψ.symm.trans (basisSwapOp z₀ k))))
        (EuclideanSpace.single (0, z₀) 1) =
      hadamardTestRealOp (I_ψ.symm.trans (basisSwapOp z₀ k))
        (tensorState (EuclideanSpace.single 0 1) ψ) := by
  rw [LinearIsometryEquiv.trans_apply, ← tensorState_single, tensorRightOp_tensorState, hψ]

/-- Composition of state preparation $(I \otimes I_\psi)$ on $|0, z_0\rangle$ with the imaginary
Hadamard basis-overlap circuit. -/
theorem hadamardTestImagOp_comp_statePrep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    ((tensorRightOp I_ψ).trans (hadamardTestImagOp (I_ψ.symm.trans (basisSwapOp z₀ k))))
        (EuclideanSpace.single (0, z₀) 1) =
      hadamardTestImagOp (I_ψ.symm.trans (basisSwapOp z₀ k))
        (tensorState (EuclideanSpace.single 0 1) ψ) := by
  rw [LinearIsometryEquiv.trans_apply, ← tensorState_single, tensorRightOp_tensorState, hψ]

private lemma norm_eq_one_of_map_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) : ‖ψ‖ = 1 := by
  rw [← hψ, I_ψ.norm_map, PiLp.norm_single, norm_one]

/-- Exact recovery of $\mathrm{Re}(\psi_k) = 1 - 2 P(|1\rangle)$ from the composed state-prep and
real Hadamard test circuit on $|0, z_0\rangle$. -/
theorem re_coord_eq_one_sub_two_mul_ancillaProb_hadamardTestRealOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    (ψ.ofLp k).re = 1 - 2 * ancillaProb
      (((tensorRightOp I_ψ).trans (hadamardTestRealOp (I_ψ.symm.trans (basisSwapOp z₀ k))))
        (EuclideanSpace.single (0, z₀) 1)) 1 := by
  rw [hadamardTestRealOp_comp_statePrep I_ψ z₀ k hψ,
    ← re_inner_eq_one_sub_two_mul_ancillaProb_hadamardTestRealOp
      (I_ψ.symm.trans (basisSwapOp z₀ k)) (norm_eq_one_of_map_single I_ψ z₀ hψ),
    re_inner_basisOverlapUnitary I_ψ z₀ k hψ]

/-- Exact recovery of $-\mathrm{Im}(\psi_k) = 1 - 2 P(|1\rangle)$ from the composed state-prep
and imaginary Hadamard test circuit on $|0, z_0\rangle$. -/
theorem neg_im_coord_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    -(ψ.ofLp k).im = 1 - 2 * ancillaProb
      (((tensorRightOp I_ψ).trans (hadamardTestImagOp (I_ψ.symm.trans (basisSwapOp z₀ k))))
        (EuclideanSpace.single (0, z₀) 1)) 1 := by
  rw [hadamardTestImagOp_comp_statePrep I_ψ z₀ k hψ,
    ← im_inner_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp
      (I_ψ.symm.trans (basisSwapOp z₀ k)) (norm_eq_one_of_map_single I_ψ z₀ hψ),
    im_inner_basisOverlapUnitary I_ψ z₀ k hψ]

/-- Exact recovery of $\mathrm{Im}(\psi_k) = 2 P(|1\rangle) - 1$ from the composed state-prep and
imaginary Hadamard test circuit on $|0, z_0\rangle$. -/
theorem im_coord_eq_two_mul_ancillaProb_hadamardTestImagOp_sub_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I_ψ : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ k : ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : I_ψ (EuclideanSpace.single z₀ 1) = ψ) :
    (ψ.ofLp k).im = 2 * ancillaProb
      (((tensorRightOp I_ψ).trans (hadamardTestImagOp (I_ψ.symm.trans (basisSwapOp z₀ k))))
        (EuclideanSpace.single (0, z₀) 1)) 1 - 1 := by
  linarith [neg_im_coord_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp I_ψ z₀ k hψ]

/-- Specialization of real-part basis-overlap recovery to `statePrepUnitary`. -/
theorem re_coord_statePrepUnitary {n : ℕ} (hn : 0 < n) (ψ : EuclideanSpace ℂ (Fin n))
    (hψ : ‖ψ‖ = 1) (k : Fin n) :
    (ψ.ofLp k).re = 1 - 2 * ancillaProb
      (((tensorRightOp (statePrepUnitary hn ψ hψ)).trans
        (hadamardTestRealOp ((statePrepUnitary hn ψ hψ).symm.trans
          (basisSwapOp ⟨0, hn⟩ k)))) (EuclideanSpace.single (0, ⟨0, hn⟩) 1)) 1 :=
  re_coord_eq_one_sub_two_mul_ancillaProb_hadamardTestRealOp
    (statePrepUnitary hn ψ hψ) ⟨0, hn⟩ k (statePrepUnitary_zero hn ψ hψ)

/-- Specialization of imaginary-part basis-overlap recovery to `statePrepUnitary`. -/
theorem neg_im_coord_statePrepUnitary {n : ℕ} (hn : 0 < n) (ψ : EuclideanSpace ℂ (Fin n))
    (hψ : ‖ψ‖ = 1) (k : Fin n) :
    -(ψ.ofLp k).im = 1 - 2 * ancillaProb
      (((tensorRightOp (statePrepUnitary hn ψ hψ)).trans
        (hadamardTestImagOp ((statePrepUnitary hn ψ hψ).symm.trans
          (basisSwapOp ⟨0, hn⟩ k)))) (EuclideanSpace.single (0, ⟨0, hn⟩) 1)) 1 :=
  neg_im_coord_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp
    (statePrepUnitary hn ψ hψ) ⟨0, hn⟩ k (statePrepUnitary_zero hn ψ hψ)

end BasisOverlapHadamardTest

/-! ### Target-basis ancilla-entangling operator $\mathcal{K}_k$ -/

section EntangleBasisOp

/-- Target-basis ancilla-entangling operator $\mathcal{K}_k$ on `EuclideanSpace ℂ (Fin 2 × ι)`,
swapping $(0, k) \leftrightarrow (1, k)$ and fixing $(b, j)$ for $j \ne k$. -/
noncomputable def entangleBasisOp {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    EuclideanSpace ℂ (Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap ((0 : Fin 2), k) ((1 : Fin 2), k))

/-- Definitional expansion of `entangleBasisOp`. -/
lemma entangleBasisOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    entangleBasisOp k = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.swap ((0 : Fin 2), k) ((1 : Fin 2), k)) := by rfl

/-- Coordinate evaluation of `entangleBasisOp k`. -/
@[simp, grind =] lemma entangleBasisOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) (j : ι) :
    (entangleBasisOp k v).ofLp (b, j) =
      v.ofLp (Equiv.swap ((0 : Fin 2), k) ((1 : Fin 2), k) (b, j)) := by rfl

/-- Piecewise evaluation of `entangleBasisOp k`: flips the ancilla bit when $j = k$. -/
lemma entangleBasisOp_apply_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) (j : ι) :
    (entangleBasisOp k v).ofLp (b, j) =
      if j = k then v.ofLp (1 - b, k) else v.ofLp (b, j) := by
  rw [entangleBasisOp_apply]
  by_cases hjk : j = k
  · subst hjk; fin_cases b <;> simp [Equiv.swap_apply_def]
  · have h0 : (b, j) ≠ ((0 : Fin 2), k) := fun h ↦ hjk (congrArg Prod.snd h)
    have h1 : (b, j) ≠ ((1 : Fin 2), k) := fun h ↦ hjk (congrArg Prod.snd h)
    simp [hjk, Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- Equivalence of `entangleBasisOp k` with target-controlled Pauli-$X$ on the ancilla fiber
over $k$. -/
theorem entangleBasisOp_eq_controlledOnTargetX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) (j : ι) :
    (entangleBasisOp k v).ofLp (b, j) = if j = k then
      (pauliXEquiv (WithLp.toLp 2 fun a : Fin 2 ↦ v.ofLp (a, k))).ofLp b else v.ofLp (b, j) := by
  rw [entangleBasisOp_apply_ite]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, pauliXEquiv_apply, WithLp.ofLp_toLp]
    fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [hjk]

/-- `entangleBasisOp k` is self-inverse. -/
@[simp] theorem entangleBasisOp_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) :
    (entangleBasisOp k).symm = entangleBasisOp k := by
  ext v ⟨b, j⟩
  rw [entangleBasisOp_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  exact (entangleBasisOp_apply k v b j).symm

/-- Exact state decomposition under $\mathcal{K}_k(|0\rangle \otimes \psi)$:
$|1\rangle \otimes \psi_k |k\rangle + |0\rangle \otimes \sum_{l \ne k} \psi_l |l\rangle$. -/
theorem entangleBasisOp_tensorState_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (ψ : EuclideanSpace ℂ ι) :
    entangleBasisOp k (tensorState (EuclideanSpace.single 0 1) ψ) =
      tensorState (EuclideanSpace.single 1 1) (ψ.ofLp k • EuclideanSpace.single k 1) +
      tensorState (EuclideanSpace.single 0 1)
        (∑ l ∈ Finset.univ.erase k, ψ.ofLp l • EuclideanSpace.single l 1) := by
  ext ⟨b, j⟩
  rw [entangleBasisOp_apply_ite, PiLp.add_apply]
  simp only [tensorState_apply]
  have hsum : (∑ l ∈ Finset.univ.erase k, ψ.ofLp l •
      (EuclideanSpace.single l (1 : ℂ))).ofLp j = if j = k then 0 else ψ.ofLp j := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    split_ifs with hjk
    · subst hjk
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlk : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [hlk.symm]
    · rw [← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_zero, add_zero]
      intro l hl
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [hlj.symm]
  fin_cases b
  · dsimp
    rw [hsum]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  · dsimp
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, EuclideanSpace.single]

/-- Measurement probability $P(|1\rangle) = \|\psi_k\|^2$ after applying $\mathcal{K}_k$ to
$|0\rangle \otimes \psi$. -/
theorem ancillaProb_entangleBasisOp_tensorState_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (entangleBasisOp k (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      ‖ψ.ofLp k‖ ^ 2 := by
  rw [entangleBasisOp_tensorState_zero, add_comm, ancillaProb_tensorState_zero_add_one_one,
    norm_smul, PiLp.norm_single, norm_one, mul_one]

/-- Measurement probability $P(|0\rangle) = \sum_{l \ne k} \|\psi_l\|^2$ after applying
$\mathcal{K}_k$ to $|0\rangle \otimes \psi$. -/
theorem ancillaProb_entangleBasisOp_tensorState_zero_zero_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k : ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (entangleBasisOp k (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      ∑ l ∈ Finset.univ.erase k, ‖ψ.ofLp l‖ ^ 2 := by
  rw [ancillaProb_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hk0 : ‖(entangleBasisOp k (tensorState (EuclideanSpace.single 0 1) ψ)).ofLp (0, k)‖ ^ 2 =
      0 := by
    rw [entangleBasisOp_apply_ite]
    split_ifs with hk
    swap
    · exact absurd rfl hk
    rw [tensorState_apply]
    have h01 : ((1 : Fin 2) - 0) = 1 := by decide
    have hs : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 1 = 0 := by
      simp [EuclideanSpace.single]
    rw [h01, hs, zero_mul, norm_zero, zero_pow (by norm_num)]
  rw [hk0, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  rw [entangleBasisOp_apply_ite]
  split_ifs with heq
  · exact absurd heq hjk
  · rw [tensorState_apply]
    have hs : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [hs, one_mul]

/-- Measurement probability $P(|0\rangle) = \|\psi\|^2 - \|\psi_k\|^2$ after applying
$\mathcal{K}_k$ to $|0\rangle \otimes \psi$. -/
theorem ancillaProb_entangleBasisOp_tensorState_zero_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (ψ : EuclideanSpace ℂ ι) :
    ancillaProb (entangleBasisOp k (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      ‖ψ‖ ^ 2 - ‖ψ.ofLp k‖ ^ 2 := by
  rw [ancillaProb_entangleBasisOp_tensorState_zero_zero_sum, EuclideanSpace.norm_sq_eq]
  have h := Finset.add_sum_erase Finset.univ (fun l : ι ↦ ‖ψ.ofLp l‖ ^ 2) (Finset.mem_univ k)
  linarith

/-- Isometric reassociation `EuclideanSpace ℂ (α × β × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((α × β) × γ)`. -/
noncomputable def prodAssocOp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] :
    EuclideanSpace ℂ (α × β × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((α × β) × γ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc α β γ).symm

/-- Coordinate evaluation of `prodAssocOp`. -/
@[simp, grind =] lemma prodAssocOp_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (v : EuclideanSpace ℂ (α × β × γ)) (a : α) (b : β) (c : γ) :
    (prodAssocOp v).ofLp ((a, b), c) = v.ofLp (a, (b, c)) := by
  dsimp only [prodAssocOp]
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]; rfl

/-- Coordinate evaluation of `prodAssocOp.symm`. -/
@[simp, grind =] lemma prodAssocOp_symm_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (v : EuclideanSpace ℂ ((α × β) × γ)) (a : α) (b : β) (c : γ) :
    (prodAssocOp.symm v).ofLp (a, (b, c)) = v.ofLp ((a, b), c) := by
  dsimp only [prodAssocOp]
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl

/-- Action of `entangleBasisOp (1 : Fin 2)` on the MLQAE–Hadamard ancilla pair
`Fin 2 × (Fin 2 × ι)`, implementing $\mathcal{K}_1 \otimes I_\iota$. -/
noncomputable def entangleHadamardAncillaOp {ι : Type*} [Fintype ι] :
    EuclideanSpace ℂ (Fin 2 × Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2 × ι) :=
  (prodAssocOp.trans (tensorLeftOp (entangleBasisOp (1 : Fin 2)))).trans prodAssocOp.symm

/-- Action of `entangleHadamardAncillaOp` on $|0\rangle \otimes \varphi$ splits along the inner
Hadamard ancilla bit into $|1\rangle \otimes |1\rangle \otimes \varphi_1$ and
$|0\rangle \otimes |0\rangle \otimes \varphi_0$. -/
theorem entangleHadamardAncillaOp_tensorState_zero {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℂ (Fin 2 × ι)) :
    ancillaProb (entangleHadamardAncillaOp (tensorState (EuclideanSpace.single 0 1) φ)) 1 =
      ancillaProb φ 1 := by
  dsimp only [ancillaProb, entangleHadamardAncillaOp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hterm : ∀ (b' : Fin 2) (i : ι),
      ‖(prodAssocOp.symm (tensorLeftOp (entangleBasisOp (1 : Fin 2))
        (prodAssocOp (tensorState (EuclideanSpace.single (0 : Fin 2) 1) φ)))).ofLp
        (1, (b', i))‖ ^ 2 = if b' = 1 then ‖φ.ofLp (1, i)‖ ^ 2 else 0 := fun b' i ↦ by
    rw [prodAssocOp_symm_apply, tensorLeftOp_apply]
    have hslice : WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦
        (prodAssocOp (tensorState (EuclideanSpace.single (0 : Fin 2) 1) φ)).ofLp (p, i)) =
        tensorState (EuclideanSpace.single 0 1) (WithLp.toLp 2 fun b : Fin 2 ↦ φ.ofLp (b, i)) := by
      ext ⟨a, b⟩; simp [prodAssocOp_apply, tensorState_apply]
    rw [hslice, entangleBasisOp_apply_ite]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    fin_cases b' <;> simp [EuclideanSpace.single, h01]
  have hterm0 : ∀ i : ι,
      ‖(prodAssocOp.symm (tensorLeftOp (entangleBasisOp (1 : Fin 2))
        (prodAssocOp (tensorState (EuclideanSpace.single (0 : Fin 2) 1) φ)))).ofLp
        (1, (0, i))‖ ^ 2 = 0 := fun i ↦ by
    rw [hterm 0 i]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01]
  have hterm1 : ∀ i : ι,
      ‖(prodAssocOp.symm (tensorLeftOp (entangleBasisOp (1 : Fin 2))
        (prodAssocOp (tensorState (EuclideanSpace.single (0 : Fin 2) 1) φ)))).ofLp
        (1, (1, i))‖ ^ 2 = ‖φ.ofLp (1, i)‖ ^ 2 := fun i ↦ by
    rw [hterm 1 i]; simp
  simp only [LinearIsometryEquiv.trans_apply]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm0 i), Finset.sum_congr rfl (fun i _ ↦ hterm1 i),
    Finset.sum_const_zero, zero_add]

/-- Full amplitude-estimation preparation circuit $\mathcal{K}_1 \mathcal{H}_{\mathbb{R}}(U)$
acting on $|0\rangle \otimes (|0\rangle \otimes \psi)$ yields outer ancilla probability
$\frac{1 - \mathrm{Re}\langle \psi, U\psi \rangle}{2}$. -/
theorem ancillaProb_entangleHadamardAncillaOp_real {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (((tensorRightOp (hadamardTestRealOp U)).trans entangleHadamardAncillaOp)
        (tensorState (EuclideanSpace.single 0 1) (tensorState (EuclideanSpace.single 0 1) ψ))) 1 =
      (1 - (inner ℂ ψ (U ψ)).re) / 2 := by
  rw [LinearIsometryEquiv.trans_apply, tensorRightOp_tensorState,
    entangleHadamardAncillaOp_tensorState_zero, ancillaProb_hadamardTestRealOp_one U hψ]

/-- Full amplitude-estimation preparation circuit $\mathcal{K}_1 \mathcal{H}_{i\mathbb{R}}(U)$
acting on $|0\rangle \otimes (|0\rangle \otimes \psi)$ yields outer ancilla probability
$\frac{1 - \mathrm{Im}\langle \psi, U\psi \rangle}{2}$. -/
theorem ancillaProb_entangleHadamardAncillaOp_imag {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ancillaProb (((tensorRightOp (hadamardTestImagOp U)).trans entangleHadamardAncillaOp)
        (tensorState (EuclideanSpace.single 0 1) (tensorState (EuclideanSpace.single 0 1) ψ))) 1 =
      (1 - (inner ℂ ψ (U ψ)).im) / 2 := by
  rw [LinearIsometryEquiv.trans_apply, tensorRightOp_tensorState,
    entangleHadamardAncillaOp_tensorState_zero, ancillaProb_hadamardTestImagOp_one U hψ]

end EntangleBasisOp

/-! ### Concrete witnesses and sign counterexample on `Fin 2` -/

section Witnesses

/-- Counterexample showing $2 P(|1\rangle) - 1 \ne \mathrm{Re}\langle \psi, U\psi \rangle$ for the
standard real Hadamard test: taking $\psi = |0\rangle$ and $U = I$ on $\mathbb{C}^2$ gives
$P(|1\rangle) = 0$, hence $2 P(|1\rangle) - 1 = -1 \ne 1 = \mathrm{Re}\langle 0, I 0 \rangle$. -/
theorem not_two_mul_ancillaProb_one_sub_one_eq_re_inner :
    let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))
    2 * ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 - 1 ≠
      (inner ℂ ψ (U ψ)).re := by
  intro ψ U
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have hinner : (inner ℂ ψ (U ψ)).re = 1 := by
    simp [ψ, U, inner_self_eq_norm_sq_to_K, hψ]
  rw [ancillaProb_hadamardTestRealOp_one U hψ, hinner]
  norm_num

/-- Non-degenerate real Hadamard test witness on `Fin 2` with $U = U_1(\pi/2)$ on
$\psi = H|0\rangle$ (giving $\mathrm{Re}\langle \psi, U\psi \rangle = 1/2$, $P(|0\rangle) = 3/4$,
and $P(|1\rangle) = 1/4$). -/
private theorem exists_hadamardTestRealOp_fin_two_witness :
    ∃ (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)),
      ‖ψ‖ = 1 ∧
      ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 = 3 / 4 ∧
      ancillaProb (hadamardTestRealOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 = 1 / 4 ∧
      (inner ℂ ψ (U ψ)).re = 1 / 2 := by
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := u1Equiv (Real.pi / 2)
  let ψ : EuclideanSpace ℂ (Fin 2) := hadamardEquiv (EuclideanSpace.single 0 1)
  have hψ : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    rw [hadamardEquiv.norm_map, PiLp.norm_single, norm_one]
  have hUψ : U ψ = (1 / (Real.sqrt 2 : ℂ)) •
      (EuclideanSpace.single 0 1 + Complex.I • EuclideanSpace.single 1 1) := by
    dsimp only [U, ψ]
    rw [hadamardEquiv_zero, map_smul, map_add, u1Equiv_zero, u1Equiv_one]
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm, Complex.exp_pi_div_two_mul_I]
    rw [hexp]
  have hinner : inner ℂ ψ (U ψ) = (1 + Complex.I) / 2 := by
    rw [hUψ]
    dsimp only [ψ]
    rw [hadamardEquiv_zero, inner_smul_left, inner_smul_right]
    simp only [inner_add_left, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    have h01 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 0 = 0 := by
      simp [EuclideanSpace.single]
    have h10 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 1 = 0 := by
      simp [EuclideanSpace.single]
    have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 1 = 1 := by
      simp [EuclideanSpace.single]
    rw [h00, h01, h10, h11]
    simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add, one_div,
      Complex.conj_ofReal, Complex.conj_inv]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num; ring
  have hre : (inner ℂ ψ (U ψ)).re = 1 / 2 := by
    rw [hinner]; norm_num
  refine ⟨U, ψ, hψ, ?_, ?_, hre⟩
  · rw [ancillaProb_hadamardTestRealOp_zero U hψ, hre]; norm_num
  · rw [ancillaProb_hadamardTestRealOp_one U hψ, hre]; norm_num

/-- Imaginary Hadamard test separation witness on `Fin 2`: for $\psi = |0\rangle$ and
$U = i I$, $\mathrm{Im}\langle \psi, U\psi \rangle = 1$, $P(|0\rangle) = 1$, $P(|1\rangle) = 0$,
and $2 P(|1\rangle) - 1 = -1 \ne 1$. -/
theorem exists_hadamardTestImagOp_fin_two_counterexample :
    ∃ (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)),
      ‖ψ‖ = 1 ∧
      ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 0 = 1 ∧
      ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 = 0 ∧
      1 - 2 * ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
        (inner ℂ ψ (U ψ)).im ∧
      2 * ancillaProb (hadamardTestImagOp U (tensorState (EuclideanSpace.single 0 1) ψ)) 1 - 1 ≠
        (inner ℂ ψ (U ψ)).im := by
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    globalPhaseOp Complex.I (by simp)
  let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have him : (inner ℂ ψ (U ψ)).im = 1 := by
    simp [ψ, U, globalPhaseOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  refine ⟨U, ψ, hψ, ?_, ?_, ?_, ?_⟩
  · rw [ancillaProb_hadamardTestImagOp_zero U hψ, him]; norm_num
  · rw [ancillaProb_hadamardTestImagOp_one U hψ, him]; norm_num
  · exact (im_inner_eq_one_sub_two_mul_ancillaProb_hadamardTestImagOp U hψ).symm
  · rw [ancillaProb_hadamardTestImagOp_one U hψ, him]; norm_num

/-- Non-degenerate `entangleBasisOp` witness on `Fin 2`: applying $\mathcal{K}_1$ to
$|0\rangle \otimes (H|0\rangle)$ yields $P(|1\rangle) = 1/2$ and $P(|0\rangle) = 1/2$. -/
private theorem exists_entangleBasisOp_fin_two_witness :
    let ψ : EuclideanSpace ℂ (Fin 2) := hadamardEquiv (EuclideanSpace.single 0 1)
    ‖ψ‖ = 1 ∧
    ancillaProb (entangleBasisOp (1 : Fin 2) (tensorState (EuclideanSpace.single 0 1) ψ)) 1 =
      1 / 2 ∧
    ancillaProb (entangleBasisOp (1 : Fin 2) (tensorState (EuclideanSpace.single 0 1) ψ)) 0 =
      1 / 2 := by
  let ψ : EuclideanSpace ℂ (Fin 2) := hadamardEquiv (EuclideanSpace.single 0 1)
  have hψ : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    rw [hadamardEquiv.norm_map, PiLp.norm_single, norm_one]
  have hcoord : ‖ψ.ofLp 1‖ ^ 2 = 1 / 2 := by
    dsimp only [ψ]
    rw [hadamardEquiv_zero, PiLp.smul_apply, PiLp.add_apply]
    have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 1 = 0 := by
      simp [EuclideanSpace.single]
    have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 1 = 1 := by
      simp [EuclideanSpace.single]
    rw [h0, h1, zero_add, smul_eq_mul, mul_one, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hψ, ?_, ?_⟩
  · rw [ancillaProb_entangleBasisOp_tensorState_zero_one, hcoord]
  · rw [ancillaProb_entangleBasisOp_tensorState_zero_zero, hψ, one_pow, hcoord]; norm_num

end Witnesses

end PaperLib.QuantumCircuit
