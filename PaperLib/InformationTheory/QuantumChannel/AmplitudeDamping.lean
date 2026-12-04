module

public import PaperLib.InformationTheory.QuantumEntropy.KrausRepresentation
public import PaperLib.InformationTheory.QuantumEntropy.BlochSphere
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Single-Qubit Amplitude Damping Quantum Channel

This module formalizes the single-qubit amplitude damping channel `Matrix.amplitudeDampingChannel`
on `2 × 2` complex matrices for a damping parameter `γ : ℝ` under standard Lean axioms:

1. **Kraus operators and channel definition** (`Matrix.ampDampK0`, `Matrix.ampDampK1`,
   `Matrix.ampDampKraus`, `Matrix.amplitudeDampingChannel`): the two-element Kraus representation
   `K₀(γ) = diag(1, √(1 - γ))` and `K₁(γ) = |0⟩⟨1| √γ`, together with definitional and entrywise
   simplification lemmas (`ampDampK0_def`, `ampDampK0_apply`, `ampDampK1_def`, `ampDampK1_apply`,
   `ampDampKraus_def`, `ampDampKraus_apply`, `amplitudeDampingChannel_def`,
   `amplitudeDampingChannel_apply`).
2. **Channel properties** (`Matrix.ampDampKraus_sum`,
   `Matrix.isQuantumChannel_amplitudeDampingChannel`, `Matrix.trace_amplitudeDampingChannel`,
   `Matrix.IsDensityMatrix.amplitudeDampingChannel`, `Matrix.amplitudeDampingChannel_zero`):
   Kraus completeness `∑ r, K_r(γ)ᴴ K_r(γ) = 1` for `0 ≤ γ ≤ 1`, complete positivity and trace
   preservation (`IsQuantumChannel`), preservation of density matrices, and reduction to the
   identity map at `γ = 0`.
3. **Bloch-ball affine contraction** (`Matrix.amplitudeDampingChannel_blochState`): explicit
   action on `QuantumInformation.blochState r`, sending
   `(r₀, r₁, r₂) ↦ (√(1 - γ) r₀, √(1 - γ) r₁, γ + (1 - γ) r₂)`.
-/

public section

noncomputable section

namespace Matrix

/-- The first Kraus operator `diag(1, √(1 - γ))` of the single-qubit amplitude damping channel
with damping parameter `γ : ℝ`. -/
def ampDampK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, ((Real.sqrt (1 - γ) : ℝ) : ℂ)]

/-- Definitional expansion of `Matrix.ampDampK0`. -/
theorem ampDampK0_def (γ : ℝ) :
    ampDampK0 γ = Matrix.diagonal ![1, ((Real.sqrt (1 - γ) : ℝ) : ℂ)] := by
  rfl

/-- Entrywise evaluation of `Matrix.ampDampK0`. -/
@[simp]
theorem ampDampK0_apply (γ : ℝ) (i j : Fin 2) :
    ampDampK0 γ i j =
      if i = j then (![1, ((Real.sqrt (1 - γ) : ℝ) : ℂ)] : Fin 2 → ℂ) i else 0 := by
  simp [ampDampK0, Matrix.diagonal]

/-- The second Kraus operator `Matrix.single 0 1 √γ` of the single-qubit amplitude damping
channel with damping parameter `γ : ℝ`. -/
def ampDampK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 ((Real.sqrt γ : ℝ) : ℂ)

/-- Definitional expansion of `Matrix.ampDampK1`. -/
theorem ampDampK1_def (γ : ℝ) :
    ampDampK1 γ = Matrix.single 0 1 ((Real.sqrt γ : ℝ) : ℂ) := by
  rfl

/-- Entrywise evaluation of `Matrix.ampDampK1`. -/
@[simp]
theorem ampDampK1_apply (γ : ℝ) (i j : Fin 2) :
    ampDampK1 γ i j = if i = 0 ∧ j = 1 then ((Real.sqrt γ : ℝ) : ℂ) else 0 := by
  simp [ampDampK1, Matrix.single, eq_comm]

/-- The two-operator Kraus family `![ampDampK0 γ, ampDampK1 γ]` for the single-qubit amplitude
damping channel. -/
def ampDampKraus (γ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![ampDampK0 γ, ampDampK1 γ]

/-- Definitional expansion of `Matrix.ampDampKraus`. -/
theorem ampDampKraus_def (γ : ℝ) :
    ampDampKraus γ = ![ampDampK0 γ, ampDampK1 γ] := by
  rfl

/-- Component evaluation of `Matrix.ampDampKraus`. -/
@[simp]
theorem ampDampKraus_apply (γ : ℝ) (r : Fin 2) :
    ampDampKraus γ r = ![ampDampK0 γ, ampDampK1 γ] r := by
  rfl

/-- The single-qubit amplitude damping channel with damping parameter `γ : ℝ`. -/
def amplitudeDampingChannel (γ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel (ampDampKraus γ)

/-- Definitional expansion of `Matrix.amplitudeDampingChannel`. -/
theorem amplitudeDampingChannel_def (γ : ℝ) :
    amplitudeDampingChannel γ = Matrix.krausChannel (ampDampKraus γ) := by
  rfl

/-- Explicit two-term Kraus operator-sum expansion of `Matrix.amplitudeDampingChannel`. -/
@[simp]
theorem amplitudeDampingChannel_apply (γ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    amplitudeDampingChannel γ X =
      ampDampK0 γ * X * (ampDampK0 γ)ᴴ + ampDampK1 γ * X * (ampDampK1 γ)ᴴ := by
  simp [amplitudeDampingChannel, ampDampKraus, Fin.sum_univ_two]

private theorem ofReal_sqrt_one_sub_mul_self {γ : ℝ} (hγ₁ : γ ≤ 1) :
    ((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ) = 1 - (γ : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ₁), Complex.ofReal_sub,
    Complex.ofReal_one]

private theorem ofReal_sqrt_mul_self {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ₀]

/-- For `0 ≤ γ ≤ 1`, the amplitude damping Kraus operators satisfy the completeness relation
`∑ r : Fin 2, (ampDampKraus γ r)ᴴ * ampDampKraus γ r = 1`. -/
theorem ampDampKraus_sum {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∑ r : Fin 2, (ampDampKraus γ r)ᴴ * ampDampKraus γ r = 1 := by
  have hsqrt0 := ofReal_sqrt_one_sub_mul_self hγ₁
  have hsqrt1 := ofReal_sqrt_mul_self hγ₀
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hsqrt0, hsqrt1]

/-- For `0 ≤ γ ≤ 1`, `Matrix.amplitudeDampingChannel γ` is a quantum channel. -/
theorem isQuantumChannel_amplitudeDampingChannel {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsQuantumChannel (amplitudeDampingChannel γ) := by
  rw [amplitudeDampingChannel_def]
  exact isQuantumChannel_krausChannel (ampDampKraus_sum hγ₀ hγ₁)

/-- For `0 ≤ γ ≤ 1`, the amplitude damping channel preserves matrix traces. -/
theorem trace_amplitudeDampingChannel {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (amplitudeDampingChannel γ X).trace = X.trace :=
  (isQuantumChannel_amplitudeDampingChannel hγ₀ hγ₁).isTracePreservingMap X

/-- For `0 ≤ γ ≤ 1`, the amplitude damping channel maps density matrices to density matrices.
-/
theorem IsDensityMatrix.amplitudeDampingChannel {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (amplitudeDampingChannel γ ρ).IsDensityMatrix :=
  (isQuantumChannel_amplitudeDampingChannel hγ₀ hγ₁).isDensityMatrix hρ

/-- Action of `Matrix.amplitudeDampingChannel γ` on a qubit Bloch state for `0 ≤ γ ≤ 1`:
`(r₀, r₁, r₂) ↦ (√(1 - γ) r₀, √(1 - γ) r₁, γ + (1 - γ) r₂)`. -/
theorem amplitudeDampingChannel_blochState {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (r : Fin 3 → ℝ) :
    amplitudeDampingChannel γ (QuantumInformation.blochState r) =
      QuantumInformation.blochState
        ![Real.sqrt (1 - γ) * r 0, Real.sqrt (1 - γ) * r 1, γ + (1 - γ) * r 2] := by
  have hsqrt0 := ofReal_sqrt_one_sub_mul_self hγ₁
  have hsqrt1 := ofReal_sqrt_mul_self hγ₀
  rw [QuantumInformation.blochState_def, QuantumInformation.blochState_def,
    QuantumInformation.blochMatrix_apply, QuantumInformation.blochMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_one]
  · linear_combination ((1 - (r 2 : ℂ)) / 2) * hsqrt1
  · ring
  · ring
  · linear_combination ((1 - (r 2 : ℂ)) / 2) * hsqrt0

/-- At `γ = 0`, the amplitude damping channel reduces to the identity linear map. -/
@[simp]
theorem amplitudeDampingChannel_zero :
    amplitudeDampingChannel 0 = LinearMap.id := by
  ext X i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

end Matrix

end

end
