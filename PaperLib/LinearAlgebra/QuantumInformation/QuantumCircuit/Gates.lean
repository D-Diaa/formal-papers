module

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Quantum Gates, Controlled Operators, Multi-Qubit Circuits, and State Preparation

Reusable quantum-circuit gate library on `PaperLib.LinearAlgebra.QuantumInformation` and
`PaperLib.Computability.QuantumQuery`: single-qubit matrices (`phaseSDagMat`, `u1Mat`, `rxMat`,
`ryMat`, `rzMat`), unitary lifting (`unitaryOfMatrix`, `hadamardEquiv`, `phaseSDagEquiv`, `u1Equiv`,
`pauliXEquiv`, `rxEquiv`, `ryEquiv`, `rzEquiv`), tensor/controlled operators (`tensorState`,
`tensorLeftOp`, `tensorRightOp`, `controlledOp`, `controlledMat`, `bellStateOp`), multi-qubit gates
(`qubitGateOp`, `qubitControlledOp`, `qubitSwapOp`, `bellCircuitQubit`), complex state preparation
(`globalPhaseOp`, `statePrepUnitary`), and separation witnesses. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.QuantumCircuit.phaseSDagMat`, `PaperLib.QuantumCircuit.u1Mat`,
  `PaperLib.QuantumCircuit.rxMat`, `PaperLib.QuantumCircuit.ryMat`,
  `PaperLib.QuantumCircuit.rzMat`: elementary $2 \times 2$ single-qubit unitary matrices with
  additive composition laws (`u1Mat_add`, `rxMat_add`, `ryMat_add`, `rzMat_add`) and
  $\mathrm{U}(2)$ membership proofs.
- `PaperLib.QuantumCircuit.unitaryOfMatrix`, `PaperLib.QuantumCircuit.hadamardEquiv`,
  `PaperLib.QuantumCircuit.phaseSDagEquiv`, `PaperLib.QuantumCircuit.u1Equiv`,
  `PaperLib.QuantumCircuit.pauliXEquiv`, `PaperLib.QuantumCircuit.rxEquiv`,
  `PaperLib.QuantumCircuit.ryEquiv`, `PaperLib.QuantumCircuit.rzEquiv`: unitary lifting to
  `EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι`, basis evaluations, and bridges to
  `QuantumInformation.pauliXLinearIsometryEquiv` and `QuantumQuery.planeRotation`.
- `PaperLib.QuantumCircuit.tensorState`, `PaperLib.QuantumCircuit.tensorLeftOp`,
  `PaperLib.QuantumCircuit.tensorRightOp`, `PaperLib.QuantumCircuit.controlledOp`,
  `PaperLib.QuantumCircuit.controlledMat`, `PaperLib.QuantumCircuit.bellStateOp`: tensor
  extensions, block-diagonal controlled unitaries (`controlledMat_eq_fromBlocks`,
  `unitaryOfMatrix_controlledMat`), and the two-qubit Bell entangler.
- `PaperLib.QuantumCircuit.qubitSplitEquiv`, `PaperLib.QuantumCircuit.qubitSplitTwoEquiv`,
  `PaperLib.QuantumCircuit.qubitGateOp`, `PaperLib.QuantumCircuit.qubitControlledOp`,
  `PaperLib.QuantumCircuit.qubitSwapOp`, `PaperLib.QuantumCircuit.bellCircuitQubit`: sitewise and
  controlled multi-qubit gates on `QuantumInformation.QubitSpace n` and the three-CNOT
  decomposition `qubitSwapOp_eq_three_cnots`.
- `PaperLib.QuantumCircuit.globalPhaseOp`, `PaperLib.QuantumCircuit.phaseFactor`,
  `PaperLib.QuantumCircuit.statePrepUnitary`: global-phase normalization and arbitrary complex
  state preparation extending `QuantumQuery.unitaryFromZeroReal`, plus non-commutativity and
  entanglement separation witnesses.

## References

- A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. A. Smolin, and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A **52**
  (1995), 3457–3467, doi:10.1103/physreva.52.3457.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
-/
public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace PaperLib.QuantumCircuit
/-! ### Single-qubit unitary gate matrices -/
section SingleQubitMatrices

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.ext fun i j ↦ ?_; revert i j; rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> exact ⟨‹_›, ‹_›⟩

private lemma conj_cos_half (θ : ℝ) :
    starRingEnd ℂ (Complex.cos ((θ : ℂ) / 2)) = Complex.cos ((θ : ℂ) / 2) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, Complex.conj_ofReal]

private lemma conj_sin_half (θ : ℝ) :
    starRingEnd ℂ (Complex.sin ((θ : ℂ) / 2)) = Complex.sin ((θ : ℂ) / 2) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin, Complex.conj_ofReal]

private lemma conj_exp_I_half (s θ : ℝ) :
    starRingEnd ℂ (Complex.exp (s * Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp ((-s) * Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal]; simp

/-- Left-inverse unitarity of `QuantumInformation.hadamardMat`: $H^\dagger H = I_2$. -/
theorem hadamardMat_conjTranspose_mul_self :
    QuantumInformation.hadamardMatᴴ * QuantumInformation.hadamardMat = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp QuantumInformation.hadamardMat_mem_unitaryGroup

/-- Right-inverse unitarity of `QuantumInformation.hadamardMat`: $H H^\dagger = I_2$. -/
theorem hadamardMat_mul_conjTranspose :
    QuantumInformation.hadamardMat * QuantumInformation.hadamardMatᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp QuantumInformation.hadamardMat_mem_unitaryGroup

/-- Complexified Pauli-$X$ satisfies $X_{\mathbb{C}} X_{\mathbb{C}} = I_2$. -/
@[simp] theorem pauliXMat_map_mul_self :
    QuantumInformation.pauliXMat.map Complex.ofReal *
        QuantumInformation.pauliXMat.map Complex.ofReal = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-inverse unitarity of complexified Pauli-$X$. -/
theorem pauliXMat_map_conjTranspose_mul_self :
    (QuantumInformation.pauliXMat.map Complex.ofReal)ᴴ *
        QuantumInformation.pauliXMat.map Complex.ofReal = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp QuantumInformation.pauliXMat_map_mem_unitaryGroup

/-- Adjoint phase gate matrix $S^\dagger = \mathrm{diag}(1, -i)$. -/
noncomputable def phaseSDagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -Complex.I

/-- Entrywise evaluation of `phaseSDagMat`. -/
@[simp, grind =] lemma phaseSDagMat_apply (i j : Fin 2) :
    phaseSDagMat i j = if i = j then (if i = 0 then 1 else -Complex.I) else 0 := by
  dsimp only [phaseSDagMat]; rw [Matrix.diagonal_apply]

/-- Left-inverse unitarity of `phaseSDagMat`: $(S^\dagger)^\dagger S^\dagger = I_2$. -/
@[simp] theorem phaseSDagMat_conjTranspose_mul_self : phaseSDagMatᴴ * phaseSDagMat = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply]

/-- Right-inverse unitarity of `phaseSDagMat`: $S^\dagger (S^\dagger)^\dagger = I_2$. -/
@[simp] theorem phaseSDagMat_mul_conjTranspose : phaseSDagMat * phaseSDagMatᴴ = 1 := by
  apply mat2_ext <;> simp [Matrix.mul_apply]

/-- `phaseSDagMat` belongs to $\mathrm{U}(2)$. -/
theorem phaseSDagMat_mem_unitaryGroup : phaseSDagMat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr phaseSDagMat_mul_conjTranspose

/-- Single-qubit phase gate matrix $U_1(\lambda) = \mathrm{diag}(1, e^{i\lambda})$. -/
noncomputable def u1Mat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else Complex.exp (Complex.I * (lam : ℂ))

/-- Entrywise evaluation of `u1Mat`. -/
@[simp, grind =] lemma u1Mat_apply (lam : ℝ) (i j : Fin 2) : u1Mat lam i j =
    if i = j then (if i = 0 then 1 else Complex.exp (Complex.I * (lam : ℂ))) else 0 := by
  dsimp only [u1Mat]; rw [Matrix.diagonal_apply]

/-- At angle $0$, `u1Mat 0 = 1`. -/
@[simp] theorem u1Mat_zero : u1Mat 0 = 1 := by apply mat2_ext <;> simp

/-- Additive composition law $U_1(\lambda_1 + \lambda_2) = U_1(\lambda_1) U_1(\lambda_2)$. -/
theorem u1Mat_add (lam₁ lam₂ : ℝ) : u1Mat (lam₁ + lam₂) = u1Mat lam₁ * u1Mat lam₂ := by
  apply mat2_ext <;> simp [Matrix.mul_apply, ← Complex.exp_add, mul_add]

/-- Conjugate transpose of `u1Mat lam` equals `u1Mat (-lam)`. -/
lemma u1Mat_conjTranspose (lam : ℝ) : (u1Mat lam)ᴴ = u1Mat (-lam) := by
  apply mat2_ext <;> simp [← Complex.exp_conj]

/-- Left-inverse unitarity of `u1Mat lam`. -/
@[simp] theorem u1Mat_conjTranspose_mul_self (lam : ℝ) : (u1Mat lam)ᴴ * u1Mat lam = 1 := by
  rw [u1Mat_conjTranspose, ← u1Mat_add, neg_add_cancel, u1Mat_zero]

/-- Right-inverse unitarity of `u1Mat lam`. -/
@[simp] theorem u1Mat_mul_conjTranspose (lam : ℝ) : u1Mat lam * (u1Mat lam)ᴴ = 1 := by
  rw [u1Mat_conjTranspose, ← u1Mat_add, add_neg_cancel, u1Mat_zero]

/-- For every $\lambda \in \mathbb{R}$, `u1Mat lam` belongs to $\mathrm{U}(2)$. -/
theorem u1Mat_mem_unitaryGroup (lam : ℝ) : u1Mat lam ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (u1Mat_mul_conjTranspose lam)

/-- Single-qubit $X$-rotation matrix $R_x(\theta)$. -/
noncomputable def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (Real.cos (θ / 2) : ℂ) else -(Complex.I * (Real.sin (θ / 2) : ℂ))

/-- Entrywise evaluation of `rxMat`. -/
@[simp, grind =] lemma rxMat_apply (θ : ℝ) (i j : Fin 2) : rxMat θ i j =
    if i = j then (Real.cos (θ / 2) : ℂ) else -(Complex.I * (Real.sin (θ / 2) : ℂ)) := by rfl

/-- At angle $0$, `rxMat 0 = 1`. -/
@[simp] theorem rxMat_zero : rxMat 0 = 1 := by apply mat2_ext <;> simp

/-- Conjugate transpose of `rxMat θ` equals `rxMat (-θ)`. -/
lemma rxMat_conjTranspose (θ : ℝ) : (rxMat θ)ᴴ = rxMat (-θ) := by
  apply mat2_ext <;> simp [neg_div, conj_cos_half, conj_sin_half]

/-- Additive composition law $R_x(\theta_1 + \theta_2) = R_x(\theta_1) R_x(\theta_2)$. -/
theorem rxMat_add (θ₁ θ₂ : ℝ) : rxMat (θ₁ + θ₂) = rxMat θ₁ * rxMat θ₂ := by
  apply mat2_ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Complex.cos_add, Complex.sin_add]
  · ring_nf; simp [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; simp [Complex.I_sq]; ring

/-- Left-inverse unitarity of `rxMat θ`. -/
@[simp] theorem rxMat_conjTranspose_mul_self (θ : ℝ) : (rxMat θ)ᴴ * rxMat θ = 1 := by
  rw [rxMat_conjTranspose, ← rxMat_add, neg_add_cancel, rxMat_zero]

/-- Right-inverse unitarity of `rxMat θ`. -/
@[simp] theorem rxMat_mul_conjTranspose (θ : ℝ) : rxMat θ * (rxMat θ)ᴴ = 1 := by
  rw [rxMat_conjTranspose, ← rxMat_add, add_neg_cancel, rxMat_zero]

/-- For every $\theta \in \mathbb{R}$, `rxMat θ` belongs to $\mathrm{U}(2)$. -/
theorem rxMat_mem_unitaryGroup (θ : ℝ) : rxMat θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (rxMat_mul_conjTranspose θ)

/-- Single-qubit $Y$-rotation matrix $R_y(\theta)$. -/
noncomputable def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (Real.cos (θ / 2) : ℂ)
    else if i = 0 then -(Real.sin (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ)

/-- Entrywise evaluation of `ryMat`. -/
@[simp, grind =] lemma ryMat_apply (θ : ℝ) (i j : Fin 2) : ryMat θ i j =
    if i = j then (Real.cos (θ / 2) : ℂ)
    else if i = 0 then -(Real.sin (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ) := by rfl

/-- At angle $0$, `ryMat 0 = 1`. -/
@[simp] theorem ryMat_zero : ryMat 0 = 1 := by apply mat2_ext <;> simp

/-- Conjugate transpose of `ryMat θ` equals `ryMat (-θ)`. -/
lemma ryMat_conjTranspose (θ : ℝ) : (ryMat θ)ᴴ = ryMat (-θ) := by
  apply mat2_ext <;> simp [neg_div, conj_cos_half, conj_sin_half]

/-- Additive composition law $R_y(\theta_1 + \theta_2) = R_y(\theta_1) R_y(\theta_2)$. -/
theorem ryMat_add (θ₁ θ₂ : ℝ) : ryMat (θ₁ + θ₂) = ryMat θ₁ * ryMat θ₂ := by
  apply mat2_ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_div, Complex.cos_add, Complex.sin_add] <;> ring

/-- Left-inverse unitarity of `ryMat θ`. -/
@[simp] theorem ryMat_conjTranspose_mul_self (θ : ℝ) : (ryMat θ)ᴴ * ryMat θ = 1 := by
  rw [ryMat_conjTranspose, ← ryMat_add, neg_add_cancel, ryMat_zero]

/-- Right-inverse unitarity of `ryMat θ`. -/
@[simp] theorem ryMat_mul_conjTranspose (θ : ℝ) : ryMat θ * (ryMat θ)ᴴ = 1 := by
  rw [ryMat_conjTranspose, ← ryMat_add, add_neg_cancel, ryMat_zero]

/-- For every $\theta \in \mathbb{R}$, `ryMat θ` belongs to $\mathrm{U}(2)$. -/
theorem ryMat_mem_unitaryGroup (θ : ℝ) : ryMat θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (ryMat_mul_conjTranspose θ)

/-- Single-qubit $Z$-rotation matrix $R_z(\theta) = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$.
-/
noncomputable def rzMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0
    then Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
    else Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))

/-- Entrywise evaluation of `rzMat`. -/
@[simp, grind =] lemma rzMat_apply (θ : ℝ) (i j : Fin 2) : rzMat θ i j =
    if i = j then (if i = 0 then Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
      else Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) else 0 := by
  dsimp only [rzMat]; rw [Matrix.diagonal_apply]

/-- At angle $0$, `rzMat 0 = 1`. -/
@[simp] theorem rzMat_zero : rzMat 0 = 1 := by apply mat2_ext <;> simp

/-- Additive composition law $R_z(\theta_1 + \theta_2) = R_z(\theta_1) R_z(\theta_2)$. -/
theorem rzMat_add (θ₁ θ₂ : ℝ) : rzMat (θ₁ + θ₂) = rzMat θ₁ * rzMat θ₂ := by
  apply mat2_ext <;> simp [Matrix.mul_apply, ← Complex.exp_add, add_div] <;> congr 1 <;> ring

/-- Conjugate transpose of `rzMat θ` equals `rzMat (-θ)`. -/
lemma rzMat_conjTranspose (θ : ℝ) : (rzMat θ)ᴴ = rzMat (-θ) := by
  apply mat2_ext <;> simp [neg_div]
  · simpa [neg_div] using conj_exp_I_half (-1) θ
  · simpa [neg_div] using conj_exp_I_half 1 θ

/-- Left-inverse unitarity of `rzMat θ`. -/
@[simp] theorem rzMat_conjTranspose_mul_self (θ : ℝ) : (rzMat θ)ᴴ * rzMat θ = 1 := by
  rw [rzMat_conjTranspose, ← rzMat_add, neg_add_cancel, rzMat_zero]

/-- Right-inverse unitarity of `rzMat θ`. -/
@[simp] theorem rzMat_mul_conjTranspose (θ : ℝ) : rzMat θ * (rzMat θ)ᴴ = 1 := by
  rw [rzMat_conjTranspose, ← rzMat_add, add_neg_cancel, rzMat_zero]

/-- For every $\theta \in \mathbb{R}$, `rzMat θ` belongs to $\mathrm{U}(2)$. -/
theorem rzMat_mem_unitaryGroup (θ : ℝ) : rzMat θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (rzMat_mul_conjTranspose θ)

end SingleQubitMatrices

/-! ### Lifting unitary matrices to Hilbert-space equivalences -/

section UnitaryOfMatrix

/-- Lift any unitary matrix $U$ with $U^\dagger U = I$ to `EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] _`. -/
noncomputable def unitaryOfMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (U *ᵥ x.ofLp); invFun x := WithLp.toLp 2 (Uᴴ *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by ext i; simp [Matrix.mulVec_mulVec, hU]
  right_inv x := by ext i; simp [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hid : ∀ v : ι → ℂ, ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v ↦ by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; rfl
    apply Complex.ofReal_injective; change ((∑ i : ι, ‖(U *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : ι, ‖x.ofLp i‖ ^ 2 : ℝ) : ℂ)
    rw [hid, hid, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]

/-- Vector evaluation of `unitaryOfMatrix U hU`. -/
@[simp, grind =] lemma unitaryOfMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ ι) :
    unitaryOfMatrix U hU x = WithLp.toLp 2 (U *ᵥ x.ofLp) := by rfl

/-- Inverse of `unitaryOfMatrix U hU` is `unitaryOfMatrix Uᴴ _`. -/
lemma unitaryOfMatrix_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : (unitaryOfMatrix U hU).symm =
      unitaryOfMatrix Uᴴ (by simpa using mul_eq_one_comm.mp hU) := by ext x i; rfl

private lemma fin2_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (j : Fin 2) :
    unitaryOfMatrix U hU (EuclideanSpace.single j 1) =
      U 0 j • EuclideanSpace.single 0 1 + U 1 j • EuclideanSpace.single 1 1 := by
  ext i; revert i; rw [Fin.forall_fin_two]; constructor <;> simp [EuclideanSpace.single]

/-- Single-qubit Hadamard gate on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hadamardEquiv : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix QuantumInformation.hadamardMat hadamardMat_conjTranspose_mul_self

/-- Evaluation of `hadamardEquiv`. -/
@[grind =] lemma hadamardEquiv_apply (x : EuclideanSpace ℂ (Fin 2)) :
    hadamardEquiv x = WithLp.toLp 2 (QuantumInformation.hadamardMat *ᵥ x.ofLp) := by rfl

/-- Action of `hadamardEquiv` on $|0\rangle$. -/
@[simp] theorem hadamardEquiv_zero : hadamardEquiv (EuclideanSpace.single 0 1) =
    (1 / (Real.sqrt 2 : ℂ)) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) := by
  dsimp only [hadamardEquiv]; rw [fin2_eval]; simp [one_div, smul_add]

/-- Action of `hadamardEquiv` on $|1\rangle$. -/
@[simp] theorem hadamardEquiv_one : hadamardEquiv (EuclideanSpace.single 1 1) =
    (1 / (Real.sqrt 2 : ℂ)) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) := by
  dsimp only [hadamardEquiv]; rw [fin2_eval]; simp [one_div, sub_eq_add_neg]

/-- `hadamardEquiv` is self-inverse. -/
@[simp] theorem hadamardEquiv_symm : hadamardEquiv.symm = hadamardEquiv := by
  dsimp only [hadamardEquiv]; rw [unitaryOfMatrix_symm]; ext x i
  simp [QuantumInformation.hadamardMat_isHermitian.eq]

/-- Single-qubit $S^\dagger$ gate on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def phaseSDagEquiv : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix phaseSDagMat phaseSDagMat_conjTranspose_mul_self

/-- Evaluation of `phaseSDagEquiv`. -/
@[grind =] lemma phaseSDagEquiv_apply (x : EuclideanSpace ℂ (Fin 2)) :
    phaseSDagEquiv x = WithLp.toLp 2 (phaseSDagMat *ᵥ x.ofLp) := by rfl

/-- Action of `phaseSDagEquiv` on $|0\rangle$. -/
@[simp] theorem phaseSDagEquiv_zero :
    phaseSDagEquiv (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  dsimp only [phaseSDagEquiv]; rw [fin2_eval]; simp

/-- Action of `phaseSDagEquiv` on $|1\rangle$. -/
@[simp] theorem phaseSDagEquiv_one :
    phaseSDagEquiv (EuclideanSpace.single 1 1) = (-Complex.I) • EuclideanSpace.single 1 1 := by
  dsimp only [phaseSDagEquiv]; rw [fin2_eval]; simp

/-- Single-qubit phase gate $U_1(\lambda)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def u1Equiv (lam : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix (u1Mat lam) (u1Mat_conjTranspose_mul_self lam)

/-- Evaluation of `u1Equiv`. -/
@[grind =] lemma u1Equiv_apply (lam : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    u1Equiv lam x = WithLp.toLp 2 (u1Mat lam *ᵥ x.ofLp) := by rfl

/-- Action of `u1Equiv lam` on $|0\rangle$. -/
@[simp] theorem u1Equiv_zero (lam : ℝ) :
    u1Equiv lam (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  dsimp only [u1Equiv]; rw [fin2_eval]; simp

/-- Action of `u1Equiv lam` on $|1\rangle$. -/
@[simp] theorem u1Equiv_one (lam : ℝ) : u1Equiv lam (EuclideanSpace.single 1 1) =
    Complex.exp (Complex.I * (lam : ℂ)) • EuclideanSpace.single 1 1 := by
  dsimp only [u1Equiv]; rw [fin2_eval]; simp

/-- Single-qubit Pauli-$X$ gate on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def pauliXEquiv : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix (QuantumInformation.pauliXMat.map Complex.ofReal)
    pauliXMat_map_conjTranspose_mul_self

/-- Evaluation of `pauliXEquiv`. -/
@[grind =] lemma pauliXEquiv_apply (x : EuclideanSpace ℂ (Fin 2)) :
    pauliXEquiv x =
      WithLp.toLp 2 (QuantumInformation.pauliXMat.map Complex.ofReal *ᵥ x.ofLp) := by rfl

/-- Action of `pauliXEquiv` on $|0\rangle$. -/
@[simp] theorem pauliXEquiv_zero :
    pauliXEquiv (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  dsimp only [pauliXEquiv]; rw [fin2_eval]; simp

/-- Action of `pauliXEquiv` on $|1\rangle$. -/
@[simp] theorem pauliXEquiv_one :
    pauliXEquiv (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  dsimp only [pauliXEquiv]; rw [fin2_eval]; simp

/-- `pauliXEquiv` is self-inverse. -/
@[simp] theorem pauliXEquiv_symm : pauliXEquiv.symm = pauliXEquiv := by
  dsimp only [pauliXEquiv]; rw [unitaryOfMatrix_symm]; ext x i; revert i; rw [Fin.forall_fin_two]
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bridge identifying `pauliXEquiv` with `QuantumInformation.pauliXLinearIsometryEquiv 0`. -/
theorem pauliXEquiv_eq_conj_singleQubitSpaceEquiv :
    (QuantumInformation.singleQubitSpaceEquiv.symm.trans
        (QuantumInformation.pauliXLinearIsometryEquiv (0 : Fin 1))).trans
      QuantumInformation.singleQubitSpaceEquiv = pauliXEquiv := by
  ext x i; revert i; rw [Fin.forall_fin_two]; constructor <;>
    simp [LinearIsometryEquiv.trans_apply, QuantumInformation.bitFlip_apply, pauliXEquiv_apply,
      finTwoEquiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Single-qubit $X$-rotation gate $R_x(\theta)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def rxEquiv (θ : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix (rxMat θ) (rxMat_conjTranspose_mul_self θ)

/-- Evaluation of `rxEquiv`. -/
@[grind =] lemma rxEquiv_apply (θ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    rxEquiv θ x = WithLp.toLp 2 (rxMat θ *ᵥ x.ofLp) := by rfl

/-- Action of `rxEquiv θ` on $|0\rangle$. -/
@[simp] theorem rxEquiv_zero (θ : ℝ) : rxEquiv θ (EuclideanSpace.single 0 1) =
    (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 0 1 -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • EuclideanSpace.single 1 1 := by
  dsimp only [rxEquiv]; rw [fin2_eval]; simp [sub_eq_add_neg]

/-- Action of `rxEquiv θ` on $|1\rangle$. -/
@[simp] theorem rxEquiv_one (θ : ℝ) : rxEquiv θ (EuclideanSpace.single 1 1) =
    -(Complex.I * (Real.sin (θ / 2) : ℂ)) • EuclideanSpace.single 0 1 +
      (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 1 1 := by
  dsimp only [rxEquiv]; rw [fin2_eval]; simp

/-- Single-qubit $Y$-rotation gate $R_y(\theta)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def ryEquiv (θ : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix (ryMat θ) (ryMat_conjTranspose_mul_self θ)

/-- Evaluation of `ryEquiv`. -/
@[grind =] lemma ryEquiv_apply (θ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ryEquiv θ x = WithLp.toLp 2 (ryMat θ *ᵥ x.ofLp) := by rfl

/-- Action of `ryEquiv θ` on $|0\rangle$. -/
@[simp] theorem ryEquiv_zero (θ : ℝ) : ryEquiv θ (EuclideanSpace.single 0 1) =
    (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 0 1 +
      (Real.sin (θ / 2) : ℂ) • EuclideanSpace.single 1 1 := by
  dsimp only [ryEquiv]; rw [fin2_eval]; simp

/-- Action of `ryEquiv θ` on $|1\rangle$. -/
@[simp] theorem ryEquiv_one (θ : ℝ) : ryEquiv θ (EuclideanSpace.single 1 1) =
    -(Real.sin (θ / 2) : ℂ) • EuclideanSpace.single 0 1 +
      (Real.cos (θ / 2) : ℂ) • EuclideanSpace.single 1 1 := by
  dsimp only [ryEquiv]; rw [fin2_eval]; simp

/-- On $|0\rangle$, `ryEquiv θ` agrees with `QuantumQuery.planeRotation (θ / 2)`. -/
theorem ryEquiv_single_zero_eq_planeRotation (θ : ℝ) : ryEquiv θ (EuclideanSpace.single 0 1) =
    QuantumQuery.planeRotation (θ / 2) (EuclideanSpace.single 0 1) := by
  rw [ryEquiv_zero, QuantumQuery.planeRotation_single_zero]

/-- Single-qubit $Z$-rotation gate $R_z(\theta)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def rzEquiv (θ : ℝ) : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  unitaryOfMatrix (rzMat θ) (rzMat_conjTranspose_mul_self θ)

/-- Evaluation of `rzEquiv`. -/
@[grind =] lemma rzEquiv_apply (θ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    rzEquiv θ x = WithLp.toLp 2 (rzMat θ *ᵥ x.ofLp) := by rfl

/-- Action of `rzEquiv θ` on $|0\rangle$. -/
@[simp] theorem rzEquiv_zero (θ : ℝ) : rzEquiv θ (EuclideanSpace.single 0 1) =
    Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • EuclideanSpace.single 0 1 := by
  dsimp only [rzEquiv]; rw [fin2_eval]; simp

/-- Action of `rzEquiv θ` on $|1\rangle$. -/
@[simp] theorem rzEquiv_one (θ : ℝ) : rzEquiv θ (EuclideanSpace.single 1 1) =
    Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • EuclideanSpace.single 1 1 := by
  dsimp only [rzEquiv]; rw [fin2_eval]; simp

end UnitaryOfMatrix

/-! ### Tensor products, controlled unitaries, and Bell state -/

section TensorAndControlled

/-- Tensor-product vector $u \otimes v$ in `EuclideanSpace ℂ (ι₁ × ι₂)`. -/
noncomputable def tensorState {ι₁ ι₂ : Type*}
    (u : EuclideanSpace ℂ ι₁) (v : EuclideanSpace ℂ ι₂) : EuclideanSpace ℂ (ι₁ × ι₂) :=
  WithLp.toLp 2 fun p ↦ u.ofLp p.1 * v.ofLp p.2

/-- Coordinate evaluation of `tensorState`. -/
@[simp, grind =] lemma tensorState_apply {ι₁ ι₂ : Type*} (u : EuclideanSpace ℂ ι₁)
    (v : EuclideanSpace ℂ ι₂) (i₁ : ι₁) (i₂ : ι₂) :
    (tensorState u v).ofLp (i₁, i₂) = u.ofLp i₁ * v.ofLp i₂ := by rfl

@[simp] lemma tensorState_add_left {ι₁ ι₂ : Type*} (u₁ u₂ : EuclideanSpace ℂ ι₁)
    (v : EuclideanSpace ℂ ι₂) : tensorState (u₁ + u₂) v = tensorState u₁ v + tensorState u₂ v := by
  ext ⟨i₁, i₂⟩; simp [add_mul]

@[simp] lemma tensorState_smul_left {ι₁ ι₂ : Type*} (c : ℂ) (u : EuclideanSpace ℂ ι₁)
    (v : EuclideanSpace ℂ ι₂) : tensorState (c • u) v = c • tensorState u v := by
  ext ⟨i₁, i₂⟩; simp [mul_assoc]

/-- Tensor product of standard basis vectors equals the product basis vector. -/
@[simp] theorem tensorState_single {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (i₁ : ι₁) (i₂ : ι₂) : tensorState (EuclideanSpace.single i₁ (1 : ℂ))
      (EuclideanSpace.single i₂ (1 : ℂ)) = EuclideanSpace.single (i₁, i₂) 1 := by
  ext ⟨j₁, j₂⟩; by_cases h₁ : j₁ = i₁ <;> by_cases h₂ : j₂ = i₂ <;>
    simp [EuclideanSpace.single, h₁, h₂]

/-- Left tensor extension $U \otimes I$ on `EuclideanSpace ℂ (ι₁ × ι₂)`. -/
noncomputable def tensorLeftOp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁) :
    EuclideanSpace ℂ (ι₁ × ι₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂) := QuantumQuery.tensorRight U

/-- Coordinate evaluation of `tensorLeftOp U`. -/
@[simp, grind =] lemma tensorLeftOp_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁)
    (v : EuclideanSpace ℂ (ι₁ × ι₂)) (a : ι₁) (b : ι₂) :
    (tensorLeftOp U v).ofLp (a, b) = (U (WithLp.toLp 2 fun a' ↦ v.ofLp (a', b))).ofLp a := by
  dsimp only [tensorLeftOp]; simpa using
    congrArg (fun w : EuclideanSpace ℂ ι₁ ↦ w.ofLp a) (QuantumQuery.tensorRight_slice U v b)

/-- Action of `tensorLeftOp U` on a product state $u \otimes w$. -/
@[simp] theorem tensorLeftOp_tensorState {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁)
    (u : EuclideanSpace ℂ ι₁) (w : EuclideanSpace ℂ ι₂) :
    tensorLeftOp U (tensorState u w) = tensorState (U u) w := by
  ext ⟨a, b⟩; rw [tensorLeftOp_apply,
    (by ext a'; simp [mul_comm] :
      WithLp.toLp 2 (fun a' ↦ (tensorState u w).ofLp (a', b)) = w.ofLp b • u),
    map_smul, PiLp.smul_apply, smul_eq_mul, tensorState_apply, mul_comm]

/-- Action of `tensorLeftOp U` on $|i_1, i_2\rangle$. -/
@[simp] theorem tensorLeftOp_single {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁) (i₁ : ι₁) (i₂ : ι₂) :
    tensorLeftOp U (EuclideanSpace.single (i₁, i₂) 1) =
      tensorState (U (EuclideanSpace.single i₁ 1)) (EuclideanSpace.single i₂ 1) := by
  rw [← tensorState_single, tensorLeftOp_tensorState]

/-- Inverse of `tensorLeftOp U` is `tensorLeftOp U.symm`. -/
@[simp] theorem tensorLeftOp_symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁) :
    (tensorLeftOp (ι₂ := ι₂) U).symm = tensorLeftOp U.symm := by
  ext v ⟨a, b⟩
  have hw := QuantumQuery.tensorRight_slice U ((QuantumQuery.tensorRight U).symm v) b
  rw [LinearIsometryEquiv.apply_symm_apply] at hw
  have hw' := congrArg (fun z ↦ (U.symm z).ofLp a) hw
  rw [LinearIsometryEquiv.symm_apply_apply] at hw'
  rw [tensorLeftOp_apply]; exact hw'.symm

/-- Right tensor extension $I \otimes U$ on `EuclideanSpace ℂ (ι₁ × ι₂)`. -/
noncomputable def tensorRightOp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂) :
    EuclideanSpace ℂ (ι₁ × ι₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι₁ × ι₂) :=
  let swap := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm ι₁ ι₂)
  (swap.trans (tensorLeftOp U)).trans swap.symm

/-- Coordinate evaluation of `tensorRightOp U`. -/
@[simp, grind =] lemma tensorRightOp_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂)
    (v : EuclideanSpace ℂ (ι₁ × ι₂)) (a : ι₁) (b : ι₂) :
    (tensorRightOp U v).ofLp (a, b) = (U (WithLp.toLp 2 fun b' ↦ v.ofLp (a, b'))).ofLp b := by
  dsimp only [tensorRightOp]; rw [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  exact tensorLeftOp_apply U _ b a

/-- Action of `tensorRightOp U` on a product state $w \otimes u$. -/
@[simp] theorem tensorRightOp_tensorState {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (U : EuclideanSpace ℂ ι₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂)
    (w : EuclideanSpace ℂ ι₁) (u : EuclideanSpace ℂ ι₂) :
    tensorRightOp U (tensorState w u) = tensorState w (U u) := by
  ext ⟨a, b⟩; rw [tensorRightOp_apply,
    (by ext b'; simp : WithLp.toLp 2 (fun b' ↦ (tensorState w u).ofLp (a, b')) = w.ofLp a • u),
    map_smul, PiLp.smul_apply, smul_eq_mul, tensorState_apply]

/-- Controlled unitary $\mathrm{diag}(I, U)$ on `EuclideanSpace ℂ (Fin 2 × ι)`. -/
noncomputable def controlledOp {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × ι) where
  toFun v := WithLp.toLp 2 fun p ↦
    if p.1 = 0 then v.ofLp (0, p.2) else (U (WithLp.toLp 2 fun i ↦ v.ofLp (1, i))).ofLp p.2
  invFun v := WithLp.toLp 2 fun p ↦
    if p.1 = 0 then v.ofLp (0, p.2) else (U.symm (WithLp.toLp 2 fun i ↦ v.ofLp (1, i))).ofLp p.2
  map_add' v w := by
    ext ⟨b, i⟩; fin_cases b <;> [simp; exact congrArg (fun z : EuclideanSpace ℂ ι ↦ z.ofLp i)
      (map_add U (WithLp.toLp 2 fun j ↦ v.ofLp (1, j)) (WithLp.toLp 2 fun j ↦ w.ofLp (1, j)))]
  map_smul' c v := by ext ⟨b, i⟩; fin_cases b <;> [simp; exact congrArg (fun z :
    EuclideanSpace ℂ ι ↦ z.ofLp i) (map_smul U c (WithLp.toLp 2 fun j ↦ v.ofLp (1, j)))]
  left_inv v := by ext ⟨b, i⟩; fin_cases b <;> [simp; exact congrArg (fun z :
    EuclideanSpace ℂ ι ↦ z.ofLp i) (U.symm_apply_apply (WithLp.toLp 2 fun k ↦ v.ofLp (1, k)))]
  right_inv v := by ext ⟨b, i⟩; fin_cases b <;> [simp; exact congrArg (fun z :
    EuclideanSpace ℂ ι ↦ z.ofLp i) (U.apply_symm_apply (WithLp.toLp 2 fun k ↦ v.ofLp (1, k)))]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two]; congr 1
    have hU := EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 fun i ↦ v.ofLp (1, i)))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at hU; simpa using hU.symm

/-- Definitional expansion of `controlledOp`. -/
lemma controlledOp_def {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ (Fin 2 × ι)) :
    controlledOp U v = WithLp.toLp 2 fun p ↦ if p.1 = 0 then v.ofLp (0, p.2) else
      (U (WithLp.toLp 2 fun i ↦ v.ofLp (1, i))).ofLp p.2 := by rfl

/-- Coordinate evaluation of `controlledOp U`. -/
@[simp, grind =] lemma controlledOp_apply {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) (i : ι) : (controlledOp U v).ofLp (b, i) =
      if b = 0 then v.ofLp (0, i) else (U (WithLp.toLp 2 fun j ↦ v.ofLp (1, j))).ofLp i := by rfl

/-- Action of `controlledOp U` when control is `0` ($|0\rangle \otimes w$). -/
@[simp] theorem controlledOp_tensorState_zero {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ ι) :
    controlledOp U (tensorState (EuclideanSpace.single 0 1) w) =
      tensorState (EuclideanSpace.single 0 1) w := by
  ext ⟨b, i⟩; revert b; rw [Fin.forall_fin_two]; refine ⟨by simp, ?_⟩
  simp only [controlledOp_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [(by ext j; simp [EuclideanSpace.single] : WithLp.toLp 2 (fun j ↦
      (tensorState (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) w).ofLp (1, j)) = 0),
    map_zero, PiLp.zero_apply]; simp [EuclideanSpace.single]

/-- Action of `controlledOp U` when control is `1` ($|1\rangle \otimes w$). -/
@[simp] theorem controlledOp_tensorState_one {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ ι) :
    controlledOp U (tensorState (EuclideanSpace.single 1 1) w) =
      tensorState (EuclideanSpace.single 1 1) (U w) := by
  ext ⟨b, i⟩; revert b; rw [Fin.forall_fin_two]; refine ⟨by simp [EuclideanSpace.single], ?_⟩
  simp only [controlledOp_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [(by ext j; simp [EuclideanSpace.single] : WithLp.toLp 2 (fun j ↦
    (tensorState (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) w).ofLp (1, j)) = w)]
  simp [EuclideanSpace.single]

/-- Inverse of `controlledOp U` is `controlledOp U.symm`. -/
@[simp] theorem controlledOp_symm {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    (controlledOp U).symm = controlledOp U.symm := by rfl

private lemma prodFin2_mat_ext {m : ℕ} {A B : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ}
    (h00 : ∀ i j, A (0, i) (0, j) = B (0, i) (0, j))
    (h01 : ∀ i j, A (0, i) (1, j) = B (0, i) (1, j))
    (h10 : ∀ i j, A (1, i) (0, j) = B (1, i) (0, j))
    (h11 : ∀ i j, A (1, i) (1, j) = B (1, i) (1, j)) : A = B := by
  refine Matrix.ext fun ⟨b₁, i⟩ ⟨b₂, j⟩ ↦ ?_; revert b₁; rw [Fin.forall_fin_two]; constructor
  · revert b₂; rw [Fin.forall_fin_two]; exact ⟨h00 i j, h01 i j⟩
  · revert b₂; rw [Fin.forall_fin_two]; exact ⟨h10 i j, h11 i j⟩

/-- Controlled unitary matrix $\mathrm{diag}(I_m, U)$ on `Fin 2 × Fin m`. -/
def controlledMat {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ := Matrix.of fun p q ↦
  if p.1 = q.1 then (if p.1 = 0 then (1 : Matrix (Fin m) (Fin m) ℂ) else U) p.2 q.2 else 0

/-- Entrywise evaluation of `controlledMat U`. -/
@[simp, grind =] lemma controlledMat_apply {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (p q : Fin 2 × Fin m) : controlledMat U p q =
    if p.1 = q.1 then (if p.1 = 0 then (1 : Matrix (Fin m) (Fin m) ℂ) else U) p.2 q.2 else 0 := by
      rfl

/-- Block-matrix identification: `controlledMat U` is `Matrix.fromBlocks 1 0 0 U`. -/
theorem controlledMat_eq_fromBlocks {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    let e : Fin 2 × Fin m ≃ Fin m ⊕ Fin m :=
      ⟨fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2,
       Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)),
       fun ⟨b, i⟩ ↦ by fin_cases b <;> rfl, fun s ↦ by cases s <;> rfl⟩
    controlledMat U = (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 U).submatrix e e := by
  intro e; apply prodFin2_mat_ext <;> intro i j <;> simp [e]

/-- Conjugate transpose commutes with `controlledMat`. -/
@[simp] lemma controlledMat_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    (controlledMat U)ᴴ = controlledMat Uᴴ := by
  apply prodFin2_mat_ext <;> intro i j <;> simp [Matrix.one_apply, eq_comm]

/-- Multiplicativity of `controlledMat`. -/
@[simp] theorem controlledMat_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) :
    controlledMat U * controlledMat V = controlledMat (U * V) := by
  apply prodFin2_mat_ext <;> intro i j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Controlled identity matrix equals the identity matrix. -/
@[simp] theorem controlledMat_one {m : ℕ} : controlledMat (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  apply prodFin2_mat_ext <;> intro i j <;> simp [Matrix.one_apply, Prod.mk.injEq]

/-- Left-inverse unitarity of `controlledMat U`. -/
theorem controlledMat_conjTranspose_mul_self {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : Uᴴ * U = 1) : (controlledMat U)ᴴ * controlledMat U = 1 := by
  rw [controlledMat_conjTranspose, controlledMat_mul, hU, controlledMat_one]

/-- Right-inverse unitarity of `controlledMat U`. -/
theorem controlledMat_mul_conjTranspose {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U * Uᴴ = 1) : controlledMat U * (controlledMat U)ᴴ = 1 := by
  rw [controlledMat_conjTranspose, controlledMat_mul, hU, controlledMat_one]

/-- If $U \in \mathrm{U}(m)$, then `controlledMat U` is unitary. -/
theorem controlledMat_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    controlledMat U ∈ Matrix.unitaryGroup (Fin 2 × Fin m) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (controlledMat_mul_conjTranspose (Matrix.mem_unitaryGroup_iff.mp hU))

/-- Bridge identifying `unitaryOfMatrix (controlledMat U)` with `controlledOp`. -/
theorem unitaryOfMatrix_controlledMat {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : Uᴴ * U = 1) :
    unitaryOfMatrix (controlledMat U) (controlledMat_conjTranspose_mul_self hU) =
      controlledOp (unitaryOfMatrix U hU) := by
  ext v ⟨b, i⟩; revert b; rw [Fin.forall_fin_two]; constructor <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Two-qubit Bell state circuit $(H \otimes I)$ followed by $\mathrm{CNOT}$. -/
noncomputable def bellStateOp :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  (tensorLeftOp hadamardEquiv).trans (controlledOp pauliXEquiv)

/-- Evaluation of `bellStateOp`. -/
@[grind =] lemma bellStateOp_apply (v : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    bellStateOp v = controlledOp pauliXEquiv (tensorLeftOp hadamardEquiv v) := by rfl

/-- `bellStateOp` maps $|0,0\rangle$ to $\frac{1}{\sqrt{2}}(|0,0\rangle + |1,1\rangle)$. -/
@[simp] theorem bellStateOp_zero_zero : bellStateOp (EuclideanSpace.single (0, 0) 1) =
    (1 / (Real.sqrt 2 : ℂ)) •
      (EuclideanSpace.single (0, 0) 1 + EuclideanSpace.single (1, 1) 1) := by
  rw [bellStateOp_apply, tensorLeftOp_single, hadamardEquiv_zero, tensorState_smul_left,
    tensorState_add_left, map_smul, map_add, controlledOp_tensorState_zero,
    controlledOp_tensorState_one, pauliXEquiv_zero, tensorState_single, tensorState_single]

/-- The Bell state produced by `bellStateOp` on $|0,0\rangle$ is normalized. -/
theorem isNormalizedState_bellStateOp :
    QuantumInformation.IsNormalizedState (bellStateOp (EuclideanSpace.single (0, 0) 1)) := by
  rw [QuantumInformation.isNormalizedState_iff, LinearIsometryEquiv.norm_map]; simp

end TensorAndControlled

/-! ### Multi-qubit circuit operators on `QuantumInformation.QubitSpace n` -/

section MultiQubitGates

/-- Equivalence splitting bitstrings at site `q`. -/
def qubitSplitEquiv {n : ℕ} (q : Fin n) :
    (Fin n → Bool) ≃ Fin 2 × ({j : Fin n // j ≠ q} → Bool) where
  toFun x := (finTwoEquiv.symm (x q), fun j ↦ x j.1)
  invFun p j := if h : j = q then finTwoEquiv p.1 else p.2 ⟨j, h⟩
  left_inv x := by ext j; by_cases h : j = q <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

/-- Equivalence splitting bitstrings at distinct control `c` and target `t`. -/
def qubitSplitTwoEquiv {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (Fin n → Bool) ≃ Fin 2 × (Fin 2 × ({j : Fin n // j ≠ c ∧ j ≠ t} → Bool)) where
  toFun x := (finTwoEquiv.symm (x c), (finTwoEquiv.symm (x t), fun j ↦ x j.1))
  invFun p j := if hc : j = c then finTwoEquiv p.1
    else if ht : j = t then finTwoEquiv p.2.1 else p.2.2 ⟨j, hc, ht⟩
  left_inv x := by
    ext j; by_cases hc : j = c
    · subst hc; simp
    · by_cases ht : j = t
      · subst ht; simp [hct.symm]
      · simp [hc, ht]
  right_inv p := by rcases p with ⟨bc, bt, r⟩; exact Prod.ext (by simp) (Prod.ext
    (by simp [hct.symm]) (funext fun ⟨j, hj⟩ ↦ by simp [hj.1, hj.2]))

private lemma qubitSplitEquiv_symm_eq {n : ℕ} {q : Fin n} (x : Fin n → Bool) (b : Fin 2) :
    (qubitSplitEquiv q).symm (b, fun j ↦ x j.1) = Function.update x q (finTwoEquiv b) := by
  ext j; simp only [qubitSplitEquiv, Equiv.coe_fn_symm_mk]; by_cases hj : j = q <;> simp [hj]

private lemma qubitSplitTwoEquiv_symm_eq {n : ℕ} {c t : Fin n} (hct : c ≠ t) (x : Fin n → Bool)
    (b : Fin 2) : (qubitSplitTwoEquiv c t hct).symm (finTwoEquiv.symm (x c), (b, fun j ↦ x j.1)) =
      Function.update x t (finTwoEquiv b) := by
  ext j; simp only [qubitSplitTwoEquiv, Equiv.coe_fn_symm_mk]
  by_cases hjc : j = c <;> by_cases hjt : j = t <;> simp [hjc, hjt, hct, hct.symm]

/-- Single-qubit gate $U$ applied to site $q \in \mathrm{Fin}\,n$ of `QubitSpace n`. -/
noncomputable def qubitGateOp (n : ℕ) (q : Fin n)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSplitEquiv q)
  (Φ.trans (tensorLeftOp U)).trans Φ.symm

/-- Definitional expansion of `qubitGateOp`. -/
lemma qubitGateOp_def (n : ℕ) (q : Fin n)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) : qubitGateOp n q U =
    let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSplitEquiv q)
    (Φ.trans (tensorLeftOp U)).trans Φ.symm := by rfl

/-- Coordinate evaluation of `qubitGateOp n q U`. -/
@[simp, grind =] lemma qubitGateOp_apply (n : ℕ) (q : Fin n)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) : (qubitGateOp n q U ψ).ofLp x =
      (U (WithLp.toLp 2 fun b : Fin 2 ↦
        ψ.ofLp (Function.update x q (finTwoEquiv b)))).ofLp (finTwoEquiv.symm (x q)) := by
  rw [qubitGateOp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (tensorLeftOp U _).ofLp (finTwoEquiv.symm (x q), fun j : {j // j ≠ q} ↦ x j.1) = _
  rw [tensorLeftOp_apply]; exact congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦
    w.ofLp (finTwoEquiv.symm (x q))) (congrArg U (by ext b; rw [WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      qubitSplitEquiv_symm_eq]))

private lemma ket_update_slice_eq {n : ℕ} {q : Fin n} {x y : Fin n → Bool}
    (hrest : ∀ j ≠ q, y j = x j) : WithLp.toLp 2 (fun b : Fin 2 ↦
      (QuantumInformation.ket x).ofLp (Function.update y q (finTwoEquiv b))) =
      EuclideanSpace.single (finTwoEquiv.symm (x q)) 1 := by
  ext b; rw [WithLp.ofLp_toLp, QuantumInformation.ket_apply]
  have heq : Function.update y q (finTwoEquiv b) = x ↔ b = finTwoEquiv.symm (x q) :=
    ⟨fun h ↦ (finTwoEquiv.symm_apply_eq.mpr ((congrFun h q).symm.trans (by simp))).symm,
      fun hb ↦ by ext j; by_cases hj : j = q <;> simp [hj, hb, hrest]⟩
  have hup : Function.update y q (x q) = x := by ext j; by_cases hj : j = q <;> simp [hj, hrest]
  by_cases hb : b = finTwoEquiv.symm (x q) <;> simp [heq, hb, hup, EuclideanSpace.single]

private lemma ket_update_slice_zero {n : ℕ} {q : Fin n} {x y : Fin n → Bool} {j₀ : Fin n}
    (hj₀q : j₀ ≠ q) (hj₀ne : y j₀ ≠ x j₀) : WithLp.toLp 2 (fun b : Fin 2 ↦
      (QuantumInformation.ket x).ofLp (Function.update y q (finTwoEquiv b))) = 0 := by
  ext b; have hne : Function.update y q (finTwoEquiv b) ≠ x := fun heq ↦
    hj₀ne (by simpa [hj₀q] using congrFun heq j₀)
  simp [QuantumInformation.ket_apply, hne]

/-- Action of `qubitGateOp n q U` on a computational basis ket $|x\rangle$. -/
theorem qubitGateOp_ket (n : ℕ) (q : Fin n)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) (x : Fin n → Bool) :
    qubitGateOp n q U (QuantumInformation.ket x) =
      (U (EuclideanSpace.single (finTwoEquiv.symm (x q)) 1)).ofLp 0 •
        QuantumInformation.ket (Function.update x q false) +
      (U (EuclideanSpace.single (finTwoEquiv.symm (x q)) 1)).ofLp 1 •
        QuantumInformation.ket (Function.update x q true) := by
  ext y; rw [qubitGateOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  by_cases hrest : ∀ j ≠ q, y j = x j
  · have hxy : ∀ c : Bool, y = Function.update x q c ↔ y q = c := fun c ↦
      ⟨by rintro rfl; simp, fun hyq ↦ by ext j; by_cases hj : j = q <;> simp [hj, hyq, hrest]⟩
    rw [ket_update_slice_eq hrest]; cases hyq : y q <;> simp [hxy, hyq, finTwoEquiv]
  · push Not at hrest; obtain ⟨j₀, hj₀q, hj₀ne⟩ := hrest
    rw [ket_update_slice_zero hj₀q hj₀ne, map_zero, PiLp.zero_apply]
    have hneu : ∀ b, y ≠ Function.update x q b := fun b heq ↦
      hj₀ne (by simpa [hj₀q] using congrFun heq j₀)
    simp [hneu false, hneu true]

/-- Single-site `pauliXEquiv` agrees with `QuantumInformation.pauliXLinearIsometryEquiv`. -/
theorem qubitGateOp_pauliXEquiv (n : ℕ) (q : Fin n) :
    qubitGateOp n q pauliXEquiv = QuantumInformation.pauliXLinearIsometryEquiv q := by
  ext ψ x; rw [qubitGateOp_apply, QuantumInformation.pauliXLinearIsometryEquiv_apply,
    QuantumInformation.pauliXOp_apply, pauliXEquiv_apply, WithLp.ofLp_toLp]
  cases hx : x q <;> simp [hx, finTwoEquiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    QuantumInformation.bitFlip_apply]

/-- Inverse of `qubitGateOp n q U` is `qubitGateOp n q U.symm`. -/
@[simp] theorem qubitGateOp_symm (n : ℕ) (q : Fin n)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (qubitGateOp n q U).symm = qubitGateOp n q U.symm := by
  rw [qubitGateOp_def, qubitGateOp_def]; ext ψ x
  simp [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]

/-- Controlled single-qubit gate $C_c(U_t)$ on `QuantumInformation.QubitSpace n`. -/
noncomputable def qubitControlledOp (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  let Ψ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSplitTwoEquiv c t hct)
  (Ψ.trans (controlledOp (tensorLeftOp U))).trans Ψ.symm

/-- Definitional expansion of `qubitControlledOp`. -/
lemma qubitControlledOp_def (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) : qubitControlledOp n c t hct U =
    let Ψ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSplitTwoEquiv c t hct)
    (Ψ.trans (controlledOp (tensorLeftOp U))).trans Ψ.symm := by rfl

/-- Coordinate evaluation of `qubitControlledOp n c t hct U`. -/
@[simp, grind =] lemma qubitControlledOp_apply (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (qubitControlledOp n c t hct U ψ).ofLp x =
      if x c then (qubitGateOp n t U ψ).ofLp x else ψ.ofLp x := by
  rw [qubitControlledOp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (controlledOp (tensorLeftOp U) _).ofLp
    (finTwoEquiv.symm (x c), (finTwoEquiv.symm (x t), fun j : {j // j ≠ c ∧ j ≠ t} ↦ x j.1)) = _
  rw [controlledOp_apply]; have h0f : finTwoEquiv.symm false = 0 := by decide
  have h1t : finTwoEquiv.symm true = 1 := by decide
  cases hc : x c
  · simp only [h0f, ↓reduceIte, Bool.false_eq_true, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, (by rw [hc, h0f] : (0 : Fin 2) = finTwoEquiv.symm (x c))]
    exact congrArg ψ.ofLp ((qubitSplitTwoEquiv c t hct).left_inv x)
  · simp only [h1t, one_ne_zero, ↓reduceIte]
    change (tensorLeftOp U _).ofLp (finTwoEquiv.symm (x t), fun k : {j // j ≠ c ∧ j ≠ t} ↦ x k.1)
      = _
    rw [tensorLeftOp_apply, qubitGateOp_apply]
    exact congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp (finTwoEquiv.symm (x t)))
      (congrArg U (by
        ext b; rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, LinearIsometryEquiv.piLpCongrLeft_apply,
          Equiv.piCongrLeft'_apply, (by rw [hc, h1t] : (1 : Fin 2) = finTwoEquiv.symm (x c))]
        exact congrArg ψ.ofLp (qubitSplitTwoEquiv_symm_eq hct x b)))

/-- Action of `qubitControlledOp` on $|x\rangle$ when $x_c = \mathrm{false}$. -/
@[simp] theorem qubitControlledOp_ket_false (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) {x : Fin n → Bool}
    (hc : x c = false) :
    qubitControlledOp n c t hct U (QuantumInformation.ket x) = QuantumInformation.ket x := by
  ext y; rw [qubitControlledOp_apply]; cases hyc : y c
  · simp
  · have hyx : y ≠ x := fun heq ↦ by rw [heq, hc] at hyc; exact Bool.noConfusion hyc
    have hslice := ket_update_slice_zero (q := t) hct (y := y) (x := x) (by simp [hyc, hc])
    simp only [↓reduceIte, qubitGateOp_apply]
    rw [hslice, map_zero, PiLp.zero_apply, QuantumInformation.ket_apply, ite_eq_right hyx]

/-- Action of `qubitControlledOp` on $|x\rangle$ when $x_c = \mathrm{true}$. -/
@[simp] theorem qubitControlledOp_ket_true (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) {x : Fin n → Bool}
    (hc : x c = true) :
    qubitControlledOp n c t hct U (QuantumInformation.ket x) =
      qubitGateOp n t U (QuantumInformation.ket x) := by
  ext y; rw [qubitControlledOp_apply]; cases hyc : y c
  · have hne : y ≠ x := fun heq ↦ by rw [heq, hc] at hyc; exact Bool.noConfusion hyc
    have hneu : ∀ b, y ≠ Function.update x t b := fun b heq ↦ by
      have h' := congrFun heq c; rw [Function.update_of_ne hct, hc, hyc] at h'
      exact Bool.noConfusion h'
    simp [QuantumInformation.ket_apply, hne, qubitGateOp_ket, hneu false, hneu true]
  · simp

/-- Action of `qubitControlledOp` on an arbitrary ket $|x\rangle$. -/
theorem qubitControlledOp_ket (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) (x : Fin n → Bool) :
    qubitControlledOp n c t hct U (QuantumInformation.ket x) =
      if x c then qubitGateOp n t U (QuantumInformation.ket x) else QuantumInformation.ket x := by
  cases hc : x c <;> simp [hc]

/-- Inverse of `qubitControlledOp n c t hct U` is `qubitControlledOp n c t hct U.symm`. -/
@[simp] theorem qubitControlledOp_symm (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (qubitControlledOp n c t hct U).symm = qubitControlledOp n c t hct U.symm := by
  rw [qubitControlledOp_def, qubitControlledOp_def]; ext ψ x
  simp [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]

/-- Swap gate exchanging qubits $q_1$ and $q_2$ in `QuantumInformation.QubitSpace n`. -/
noncomputable def qubitSwapOp (n : ℕ) (q₁ q₂ : Fin n) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.piCongrLeft' (fun _ : Fin n ↦ Bool) (Equiv.swap q₁ q₂))

/-- Definitional expansion of `qubitSwapOp`. -/
lemma qubitSwapOp_def (n : ℕ) (q₁ q₂ : Fin n) : qubitSwapOp n q₁ q₂ =
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.piCongrLeft' (fun _ : Fin n ↦ Bool) (Equiv.swap q₁ q₂)) := by rfl

/-- Coordinate evaluation of `qubitSwapOp n q₁ q₂`. -/
@[simp, grind =] lemma qubitSwapOp_apply (n : ℕ) (q₁ q₂ : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (qubitSwapOp n q₁ q₂ ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap q₁ q₂) := by
  rw [qubitSwapOp_def, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.piCongrLeft'_symm]; simp [Equiv.symm_swap]; rfl

/-- Action of `qubitSwapOp n q₁ q₂` on $|x\rangle$. -/
@[simp] theorem qubitSwapOp_ket (n : ℕ) (q₁ q₂ : Fin n) (x : Fin n → Bool) :
    qubitSwapOp n q₁ q₂ (QuantumInformation.ket x) =
      QuantumInformation.ket (x ∘ Equiv.swap q₁ q₂) := by
  ext y; rw [qubitSwapOp_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  simp [(⟨by rintro rfl; ext j; simp, by rintro rfl; ext j; simp⟩ :
    y ∘ Equiv.swap q₁ q₂ = x ↔ y = x ∘ Equiv.swap q₁ q₂)]

/-- `qubitSwapOp` is self-inverse. -/
@[simp] theorem qubitSwapOp_symm (n : ℕ) (q₁ q₂ : Fin n) :
    (qubitSwapOp n q₁ q₂).symm = qubitSwapOp n q₁ q₂ := by
  ext ψ x; rw [qubitSwapOp_def, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  exact (qubitSwapOp_apply n q₁ q₂ ψ x).symm

/-- Three-CNOT decomposition of `qubitSwapOp` for $q_1 \ne q_2$. -/
theorem qubitSwapOp_eq_three_cnots (n : ℕ) (q₁ q₂ : Fin n) (h : q₁ ≠ q₂) :
    ((qubitControlledOp n q₁ q₂ h pauliXEquiv).trans
        (qubitControlledOp n q₂ q₁ h.symm pauliXEquiv)).trans
      (qubitControlledOp n q₁ q₂ h pauliXEquiv) = qubitSwapOp n q₁ q₂ := by
  ext ψ x; simp only [LinearIsometryEquiv.trans_apply, qubitControlledOp_apply,
    qubitGateOp_pauliXEquiv, QuantumInformation.pauliXLinearIsometryEquiv_apply,
    QuantumInformation.pauliXOp_apply, qubitSwapOp_apply]
  cases h₁ : x q₁ <;> cases h₂ : x q₂ <;>
    simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, QuantumInformation.bitFlip_same,
      QuantumInformation.bitFlip_ne _ h, Bool.not_false, Bool.not_true] <;>
    exact congrArg ψ.ofLp (by ext j; by_cases hj₁ : j = q₁ <;> by_cases hj₂ : j = q₂ <;>
      simp [hj₁, hj₂, h, h.symm, h₁, h₂, QuantumInformation.bitFlip_apply, Equiv.swap_apply_def])

/-- Two-qubit Bell circuit on `QuantumInformation.QubitSpace 2`. -/
noncomputable def bellCircuitQubit :
    QuantumInformation.QubitSpace 2 ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace 2 :=
  (qubitGateOp 2 0 hadamardEquiv).trans (qubitControlledOp 2 0 1 (by decide) pauliXEquiv)

/-- Evaluation of `bellCircuitQubit`. -/
@[grind =] lemma bellCircuitQubit_apply (ψ : QuantumInformation.QubitSpace 2) :
    bellCircuitQubit ψ =
      qubitControlledOp 2 0 1 (by decide) pauliXEquiv (qubitGateOp 2 0 hadamardEquiv ψ) := by rfl

/-- `bellCircuitQubit` maps $|00\rangle$ to $\frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$. -/
@[simp] theorem bellCircuitQubit_ket_zero :
    bellCircuitQubit (QuantumInformation.ket ![false, false]) =
      (1 / (Real.sqrt 2 : ℂ)) •
        (QuantumInformation.ket ![false, false] + QuantumInformation.ket ![true, true]) := by
  have h1 : Function.update (![false, false] : Fin 2 → Bool) 0 false = ![false, false] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update (![false, false] : Fin 2 → Bool) 0 true = ![true, false] := by
    ext i; fin_cases i <;> rfl
  have h3 : QuantumInformation.bitFlip 1 (![true, false] : Fin 2 → Bool) = ![true, true] := by
    ext i; fin_cases i <;> simp [QuantumInformation.bitFlip_apply]
  rw [bellCircuitQubit_apply, qubitGateOp_ket,
    (by decide : finTwoEquiv.symm (![false, false] 0) = 0)]
  simp only [hadamardEquiv_zero, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.single,
    PiLp.single_apply, smul_eq_mul, Fin.isValue, h1, h2]
  norm_num; rw [qubitControlledOp_ket_false _ _ _ _ _ (rfl : _ = false),
    qubitControlledOp_ket_true _ _ _ _ _ (rfl : _ = true), qubitGateOp_pauliXEquiv,
    QuantumInformation.pauliXLinearIsometryEquiv_apply, QuantumInformation.pauliXOp_ket, h3]

/-- The output state of `bellCircuitQubit` on $|00\rangle$ is normalized. -/
theorem isNormalizedState_bellCircuitQubit : QuantumInformation.IsNormalizedState
    (bellCircuitQubit (QuantumInformation.ket ![false, false])) := by
  rw [QuantumInformation.isNormalizedState_iff, LinearIsometryEquiv.norm_map,
    QuantumInformation.norm_ket]

end MultiQubitGates

/-! ### Complex state-preparation unitary -/

section StatePreparation

/-- Global phase multiplication unitary $x \mapsto \omega \cdot x$ ($\|\omega\| = 1$). -/
noncomputable def globalPhaseOp (ω : ℂ) (hω : ‖ω‖ = 1) {ι : Type*} [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun x := ω • x; invFun x := ω⁻¹ • x; map_add' := smul_add ω; map_smul' := smul_comm ω
  left_inv x := by
    have hne : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hω; exact one_ne_zero hω.symm
    change ω⁻¹ • (ω • x) = x; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv x := by
    have hne : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hω; exact one_ne_zero hω.symm
    change ω • (ω⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  norm_map' x := by change ‖ω • x‖ = ‖x‖; rw [norm_smul, hω, one_mul]

/-- Evaluation of `globalPhaseOp`. -/
@[simp, grind =] lemma globalPhaseOp_apply (ω : ℂ) (hω : ‖ω‖ = 1) {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℂ ι) : globalPhaseOp ω hω x = ω • x := by rfl

/-- Phase normalization factor `z ↦ z / ‖z‖` (or `1` if `z = 0`). -/
noncomputable def phaseFactor (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

lemma norm_phaseFactor (z : ℂ) : ‖phaseFactor z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [phaseFactor, hz]

lemma phaseFactor_inv_mul (z : ℂ) : (phaseFactor z)⁻¹ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [phaseFactor, hz, inv_div]

/-- Unitary preparing an arbitrary unit vector $v \in \mathbb{C}^n$ from $|0\rangle$, extending
`QuantumQuery.unitaryFromZeroReal` to arbitrary complex phase at index $0$. -/
noncomputable def statePrepUnitary {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  let idx0 : Fin n := ⟨0, hn⟩; let ω := phaseFactor (v.ofLp idx0)
  let hω := norm_phaseFactor (v.ofLp idx0)
  have hw : ‖ω⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, hω, inv_one, one_mul, hv]
  have hw0 : ∃ r : ℝ, 0 ≤ r ∧ (ω⁻¹ • v).ofLp idx0 = (r : ℂ) :=
    ⟨‖v.ofLp idx0‖, norm_nonneg _, phaseFactor_inv_mul (v.ofLp idx0)⟩
  (QuantumQuery.unitaryFromZeroReal hn (ω⁻¹ • v) hw hw0).trans (globalPhaseOp ω hω)

/-- `statePrepUnitary hn v hv` maps $|0\rangle$ to $v$. -/
@[simp] theorem statePrepUnitary_zero {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) : statePrepUnitary hn v hv (EuclideanSpace.single ⟨0, hn⟩ 1) = v := by
  dsimp only [statePrepUnitary]; rw [LinearIsometryEquiv.trans_apply,
    QuantumQuery.unitaryFromZeroReal_zero, globalPhaseOp_apply, smul_smul]
  have hne : phaseFactor (v.ofLp ⟨0, hn⟩) ≠ 0 := fun h0 ↦ by
    have hn' := norm_phaseFactor (v.ofLp ⟨0, hn⟩); rw [h0, norm_zero] at hn'
    exact one_ne_zero hn'.symm
  rw [mul_inv_cancel₀ hne, one_smul]

/-- `statePrepUnitary` preserves and reflects normalized states. -/
theorem isNormalizedState_statePrepUnitary_iff {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) (x : EuclideanSpace ℂ (Fin n)) : QuantumInformation.IsNormalizedState
      (statePrepUnitary hn v hv x) ↔ QuantumInformation.IsNormalizedState x := by
  simp only [QuantumInformation.isNormalizedState_iff, LinearIsometryEquiv.norm_map]

/-- When $v_0 \in \mathbb{R}_{\ge 0}$, `statePrepUnitary` equals `QuantumQuery.unitaryFromZeroReal`.
-/
theorem statePrepUnitary_eq_unitaryFromZeroReal {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℂ (Fin n))
    (hv : ‖v‖ = 1) (hv0 : ∃ r : ℝ, 0 ≤ r ∧ v.ofLp ⟨0, hn⟩ = (r : ℂ)) :
    statePrepUnitary hn v hv = QuantumQuery.unitaryFromZeroReal hn v hv hv0 := by
  rcases hv0 with ⟨r, hr0, hvr⟩
  have hω1 : phaseFactor (v.ofLp ⟨0, hn⟩) = 1 := by
    rw [hvr]; by_cases hr : r = 0
    · simp [phaseFactor, hr]
    · simp [phaseFactor, Complex.ofReal_ne_zero.mpr hr, Complex.norm_real,
        abs_of_pos (lt_of_le_of_ne hr0 (Ne.symm hr))]
  have hcong : ∀ (u : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ = 1) (hu0 : ∃ s : ℝ, 0 ≤ s ∧
      u.ofLp ⟨0, hn⟩ = (s : ℂ)), u = v → QuantumQuery.unitaryFromZeroReal hn u hu hu0 =
      QuantumQuery.unitaryFromZeroReal hn v hv ⟨r, hr0, hvr⟩ := by rintro _ _ _ rfl; rfl
  dsimp only [statePrepUnitary]; rw [hcong _ _ _ (by simp [hω1])]
  ext x i; rw [LinearIsometryEquiv.trans_apply, globalPhaseOp_apply, hω1, one_smul]

end StatePreparation

/-! ### Concrete positive and negative witnesses on `Fin 2` and `Fin 2 × Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2 × Fin 2`: `CNOT` matrix is unitary. -/
theorem controlledMat_pauliX_mem_unitaryGroup : controlledMat
    (QuantumInformation.pauliXMat.map Complex.ofReal) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  controlledMat_mem_unitaryGroup QuantumInformation.pauliXMat_map_mem_unitaryGroup

/-- Negative unitarity witness on `Fin 2`: `pauliZProjector.map Complex.ofReal` is not unitary. -/
theorem pauliZProjector_map_not_mem_unitaryGroup :
    QuantumInformation.pauliZProjector.map Complex.ofReal ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro hU; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (Matrix.mem_unitaryGroup_iff.mp hU); simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Negative unitarity witness on `Fin 2 × Fin 2`: controlling a projector is non-unitary. -/
theorem controlledMat_pauliZProjector_not_mem_unitaryGroup :
    controlledMat (QuantumInformation.pauliZProjector.map Complex.ofReal) ∉
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  intro hU; have h10 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
    M (1, 0) (1, 0)) (Matrix.mem_unitaryGroup_iff.mp hU)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h10

/-- Non-commutativity witness on `Fin 2`: `hadamardEquiv` and `phaseSDagEquiv` do not commute. -/
theorem hadamardEquiv_trans_phaseSDagEquiv_ne :
    hadamardEquiv.trans phaseSDagEquiv ≠ phaseSDagEquiv.trans hadamardEquiv := by
  intro heq; have h0 := congrArg (fun U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Fin 2) ↦ (U (EuclideanSpace.single 1 1)).ofLp 0) heq
  simp only [LinearIsometryEquiv.trans_apply, hadamardEquiv_one, phaseSDagEquiv_one, map_smul,
    map_sub, phaseSDagEquiv_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    EuclideanSpace.single, one_div, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    mul_one, mul_zero, sub_zero] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.inv_im, Complex.ofReal_im, neg_zero, zero_div, Complex.mul_im,
    Complex.neg_im, Complex.I_im, Complex.inv_re, Complex.ofReal_re, mul_zero] at him
  norm_num [Complex.normSq] at him

/-- Entanglement witness on `Fin 2 × Fin 2`: `bellStateOp |0,0⟩` is not a product state. -/
theorem not_exists_tensorState_bellStateOp : ¬ ∃ u v : EuclideanSpace ℂ (Fin 2),
    bellStateOp (EuclideanSpace.single (0, 0) 1) = tensorState u v := by
  rintro ⟨u, v, huv⟩
  have ev (p : Fin 2 × Fin 2) := congrArg (fun w : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ w.ofLp p) huv
  have h00 := ev (0, 0); have h11 := ev (1, 1); have h01 := ev (0, 1); have h10 := ev (1, 0)
  have h01' : ((0 : Fin 2) = 1) = False := by decide
  have h10' : ((1 : Fin 2) = 0) = False := by decide
  simp only [bellStateOp_zero_zero, PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, Prod.mk.injEq, h01', h10', and_true, and_false, ↓reduceIte,
    add_zero, zero_add, smul_eq_mul, mul_one, mul_zero, tensorState_apply] at h00 h11 h01 h10
  have hp : (u.ofLp 0 * v.ofLp 0) * (u.ofLp 1 * v.ofLp 1) =
      (u.ofLp 0 * v.ofLp 1) * (u.ofLp 1 * v.ofLp 0) := by ring
  rw [← h00, ← h11, ← h01, ← h10, zero_mul, one_div_mul_one_div, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat] at hp; norm_num at hp

/-- Complex-phase state-preparation witness on `Fin 2`. -/
theorem exists_statePrepUnitary_not_real_zero :
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1),
      statePrepUnitary (by decide : 0 < 2) v hv (EuclideanSpace.single ⟨0, by decide⟩ 1) = v ∧
      ¬ ∃ r : ℝ, 0 ≤ r ∧ v.ofLp ⟨0, by decide⟩ = (r : ℂ) := by
  let v : EuclideanSpace ℂ (Fin 2) := Complex.I • EuclideanSpace.single (0 : Fin 2) 1
  have hv : ‖v‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, PiLp.norm_single]; simp
  refine ⟨v, hv, statePrepUnitary_zero (by decide) v hv, ?_⟩; rintro ⟨r, -, hr⟩
  have him := congrArg Complex.im hr
  simp only [v, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Fin.isValue,
    smul_eq_mul, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_im] at him
  norm_num at him
end Witnesses
end PaperLib.QuantumCircuit
