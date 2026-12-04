module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum States, Observables, Operator Commutators, and Multi-Qubit Pauli Hamiltonians

This module formalizes the foundational definitions of Hilbert-space quantum mechanics and
multi-qubit quantum computation:
1. Normalized quantum state vectors (`IsNormalizedState`), complex expectation values
   (`complexExpectation`), real quantum expectation values (`expectationValue`), shifted deviation
   operators (`deviationOp`), and quantum observable variance (`variance`) and standard deviation
   (`stdDev`).
2. Linear operator commutators (`commutatorOp`), anticommutators (`anticommutatorOp`), Lie-bracket
   identification (`commutatorOp_eq_lie`), and symmetrized quantum observable covariance
   (`covariance`).
3. Single-qubit Pauli-$Z$, Pauli-$X$, and Pauli-$Y$ matrices (`pauliZMat`, `pauliXMat`,
   `pauliYMat`) and the binary Ising projector (`pauliZProjector`).
4. Multi-qubit Hilbert spaces $\mathcal{H}_n = \ell^2(\mathrm{Fin}\,n \to \mathrm{Bool},
   \mathbb{C})$ (`QubitSpace`), computational basis kets $|x\rangle$ (`ket`), Boolean spin
   eigenvalues (`bitSpin`), diagonal Ising Hamiltonians (`diagBasisOp`), coordinate bit-flip
   involutions and permutations (`bitFlip`, `bitFlipEquiv`), and multi-qubit Pauli operators $Z_i$,
   $X_i$, and $Y_i$ (`pauliZOp`, `pauliXOp`, `pauliYOp`).

## Main declarations

- `QuantumInformation.IsNormalizedState`: predicate asserting that a state vector $\psi \in H$ has
  unit norm $\|\psi\| = 1$.
- `QuantumInformation.isNormalizedState_iff_mem_sphere`,
  `QuantumInformation.exists_isNormalizedState_fin_two`,
  `QuantumInformation.exists_not_isNormalizedState_fin_two`: characterization of `IsNormalizedState`
  as membership in the unit sphere `Metric.sphere (0 : H) 1`, together with positive and negative
  separation witnesses on the nontrivial space `EuclideanSpace ℂ (Fin 2)`.
- `QuantumInformation.complexExpectation`: complex inner product expectation
  $\langle \psi, A\psi \rangle_{\mathbb{C}}$.
- `QuantumInformation.expectationValue`: real quantum expectation value
  $\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}}$.
- `QuantumInformation.deviationOp`: shifted deviation operator
  $\Delta_\psi A = A - \langle A \rangle_\psi \mathrm{id}_H$.
- `QuantumInformation.variance`: quantum observable variance
  $\mathrm{Var}_\psi(A) = \|\Delta_\psi A\,\psi\|^2$.
- `QuantumInformation.stdDev`: quantum observable standard deviation
  $\sigma_\psi(A) = \|\Delta_\psi A\,\psi\|$.
- `QuantumInformation.commutatorOp`: linear operator commutator $[A, B] = A \circ B - B \circ A$.
- `QuantumInformation.commutatorOp_eq_lie`: bridge identifying `commutatorOp A B` with the
  associative-ring Lie bracket `⁅A, B⁆`.
- `QuantumInformation.anticommutatorOp`: linear operator anticommutator
  $\{A, B\} = A \circ B + B \circ A$.
- `QuantumInformation.covariance`: symmetrized quantum observable covariance
  $\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
  \langle A \rangle_\psi \langle B \rangle_\psi$.
- `QuantumInformation.pauliZMat`, `QuantumInformation.pauliXMat`, `QuantumInformation.pauliYMat`,
  `QuantumInformation.pauliZProjector`: single-qubit Pauli-$Z$, Pauli-$X$, Pauli-$Y$, and binary
  Ising projector matrices.
- `QuantumInformation.QubitSpace`, `QuantumInformation.ket`, `QuantumInformation.bitSpin`,
  `QuantumInformation.diagBasisOp`, `QuantumInformation.pauliZOp`, `QuantumInformation.bitFlip`,
  `QuantumInformation.bitFlipEquiv`, `QuantumInformation.pauliXOp`, `QuantumInformation.pauliYOp`:
  multi-qubit state space, computational basis states, spin encoding, diagonal Ising Hamiltonians,
  coordinate bit-flip involutions and permutations, and sitewise Pauli-$Z_i$, Pauli-$X_i$, and
  Pauli-$Y_i$ operators.
-/

@[expose] public section

section NormalizedStates

open scoped InnerProductSpace

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Let $H$ be a seminormed additive commutative group. A vector $\psi \in H$ is a normalized state
if its norm equals $1$. -/
def IsNormalizedState (ψ : H) : Prop :=
  ‖ψ‖ = 1

/-- Unfolding characterization of `IsNormalizedState`: $\|\psi\| = 1$. -/
@[simp, grind =]
lemma isNormalizedState_iff (ψ : H) : IsNormalizedState ψ ↔ ‖ψ‖ = 1 :=
  Iff.rfl

/-- A vector in a seminormed additive commutative group is a normalized state if and only if
it lies on the unit sphere `Metric.sphere (0 : H) 1`. -/
lemma isNormalizedState_iff_mem_sphere (ψ : H) :
    IsNormalizedState ψ ↔ ψ ∈ Metric.sphere (0 : H) 1 := by
  simp

/-- In any seminormed additive commutative group $H$, the zero vector $0 \in H$ is not a normalized
state. -/
lemma not_isNormalizedState_zero : ¬ IsNormalizedState (0 : H) := by
  simp

/-- Concrete non-tautology witness: in any seminormed additive commutative group $H$, there exists
a vector that is not a normalized state. -/
lemma exists_not_isNormalizedState : ∃ ψ : H, ¬ IsNormalizedState ψ :=
  ⟨0, not_isNormalizedState_zero⟩

/-- In any seminormed ring $R$ with $\|1\| = 1$, the multiplicative identity $1 \in R$ is a
normalized state. -/
theorem isNormalizedState_one {R : Type*} [SeminormedRing R] [NormOneClass R] :
    IsNormalizedState (1 : R) := by
  rw [isNormalizedState_iff, norm_one]

/-- In any seminormed ring $R$ with $\|1\| = 1$, there exists a normalized state in $R$. -/
theorem exists_isNormalizedState (R : Type*) [SeminormedRing R] [NormOneClass R] :
    ∃ ψ : R, IsNormalizedState ψ :=
  ⟨1, isNormalizedState_one⟩

/-- The first standard basis vector in `EuclideanSpace ℂ (Fin 2)` is a normalized state. -/
lemma isNormalizedState_single_one_fin_two :
    IsNormalizedState (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  simp

/-- Concrete positive witness of a normalized state in `EuclideanSpace ℂ (Fin 2)`. -/
lemma exists_isNormalizedState_fin_two :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), IsNormalizedState ψ :=
  ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℂ), isNormalizedState_single_one_fin_two⟩

/-- Concrete negative witness in the nontrivial space `EuclideanSpace ℂ (Fin 2)`. -/
lemma exists_not_isNormalizedState_fin_two :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ¬ IsNormalizedState ψ :=
  exists_not_isNormalizedState

variable [InnerProductSpace ℂ H]

/-- The complex expectation value $\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{C}$ of a
$\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def complexExpectation (A : H →ₗ[ℂ] H) (ψ : H) : ℂ :=
  ⟪ψ, A ψ⟫_ℂ

/-- Evaluation lemma for `complexExpectation`. -/
@[simp, grind =]
lemma complexExpectation_apply (A : H →ₗ[ℂ] H) (ψ : H) :
    complexExpectation A ψ = ⟪ψ, A ψ⟫_ℂ :=
  rfl

/-- The complex expectation value of the zero operator in any state $\psi \in H$ equals $0$. -/
lemma complexExpectation_zero (ψ : H) :
    complexExpectation (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- The complex expectation value of any operator $A$ in the zero vector $0 \in H$ equals $0$. -/
lemma complexExpectation_zero_right (A : H →ₗ[ℂ] H) :
    complexExpectation A (0 : H) = 0 := by
  simp

/-- The real quantum expectation value
$\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{R}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re

/-- Evaluation lemma for `expectationValue`. -/
@[simp, grind =]
lemma expectationValue_apply (A : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue A ψ = (⟪ψ, A ψ⟫_ℂ).re :=
  rfl

/-- The real expectation value is the real part of `complexExpectation`. -/
lemma expectationValue_eq_re_complexExpectation (A : H →ₗ[ℂ] H) (ψ : H) :
    expectationValue A ψ = (complexExpectation A ψ).re :=
  rfl

/-- The real expectation value of the zero operator in any state $\psi \in H$ equals $0$. -/
lemma expectationValue_zero (ψ : H) :
    expectationValue (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- The real expectation value of any operator $A$ in the zero vector $0 \in H$ equals $0$. -/
lemma expectationValue_zero_right (A : H →ₗ[ℂ] H) :
    expectationValue A (0 : H) = 0 := by
  simp

/-- The shifted deviation operator
$\Delta_\psi A = A - \langle A \rangle_\psi \, \mathrm{id}_H : H \to_{\mathbb{C}} H$ of an
observable $A$ relative to a state $\psi \in H$. -/
def deviationOp (A : H →ₗ[ℂ] H) (ψ : H) : H →ₗ[ℂ] H :=
  A - (expectationValue A ψ : ℂ) • LinearMap.id

/-- Operator-level definitional expansion of `deviationOp`:
$\Delta_\psi A = A - \langle A \rangle_\psi \, \mathrm{id}_H$. -/
lemma deviationOp_def (A : H →ₗ[ℂ] H) (ψ : H) :
    deviationOp A ψ = A - (expectationValue A ψ : ℂ) • LinearMap.id :=
  rfl

/-- Evaluating `deviationOp A ψ` on a vector $\varphi \in H$ gives
$A\varphi - \langle A \rangle_\psi \varphi$. -/
@[simp, grind =]
lemma deviationOp_apply (A : H →ₗ[ℂ] H) (ψ φ : H) :
    deviationOp A ψ φ = A φ - (expectationValue A ψ : ℂ) • φ :=
  rfl

/-- The deviation operator of the zero operator relative to any state $\psi \in H$ is $0$. -/
@[simp]
lemma deviationOp_zero (ψ : H) :
    deviationOp (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp [deviationOp_def]

/-- The deviation operator of $A$ relative to the zero vector $0 \in H$ equals $A$. -/
@[simp]
lemma deviationOp_zero_right (A : H →ₗ[ℂ] H) :
    deviationOp A (0 : H) = A := by
  simp [deviationOp_def]

/-- The quantum observable variance
$\mathrm{Var}_\psi(A) = \|(A - \langle A \rangle_\psi \mathrm{id}_H)\psi\|^2$ of an operator
$A$ in a state $\psi \in H$. -/
noncomputable def variance (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  ‖deviationOp A ψ ψ‖ ^ 2

/-- Evaluation lemma for `variance`. -/
@[simp, grind =]
lemma variance_apply (A : H →ₗ[ℂ] H) (ψ : H) :
    variance A ψ = ‖deviationOp A ψ ψ‖ ^ 2 :=
  rfl

/-- The variance of the zero operator in any state $\psi \in H$ equals $0$. -/
lemma variance_zero (ψ : H) :
    variance (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- The variance of any operator $A$ in the zero vector $0 \in H$ equals $0$. -/
lemma variance_zero_right (A : H →ₗ[ℂ] H) :
    variance A (0 : H) = 0 := by
  simp

/-- The quantum observable standard deviation (uncertainty)
$\sigma_\psi(A) = \|(A - \langle A \rangle_\psi \mathrm{id}_H)\psi\|$ of an operator $A$ in a state
$\psi \in H$. -/
noncomputable def stdDev (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  ‖deviationOp A ψ ψ‖

/-- Evaluation lemma for `stdDev`. -/
@[simp, grind =]
lemma stdDev_apply (A : H →ₗ[ℂ] H) (ψ : H) :
    stdDev A ψ = ‖deviationOp A ψ ψ‖ :=
  rfl

/-- The standard deviation of the zero operator in any state $\psi \in H$ equals $0$. -/
lemma stdDev_zero (ψ : H) :
    stdDev (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- The standard deviation of any operator $A$ in the zero vector $0 \in H$ equals $0$. -/
lemma stdDev_zero_right (A : H →ₗ[ℂ] H) :
    stdDev A (0 : H) = 0 := by
  simp

end QuantumInformation

end NormalizedStates

section OperatorCommutators

namespace QuantumInformation

variable {R V : Type*}

/-- Let $R$ be a ring and $V$ an $R$-module. The commutator $[A, B] = A \circ B - B \circ A$ of
two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A

/-- Definitional expansion of `commutatorOp` in terms of linear map composition:
$[A, B] = A \circ B - B \circ A$. -/
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl

/-- Evaluating `commutatorOp A B` on a vector $v \in V$ gives $A(B(v)) - B(A(v))$. -/
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl

/-- On module endomorphisms `Module.End R V`, `commutatorOp A B` coincides with $A * B - B * A$. -/
lemma commutatorOp_eq_mul_sub_mul [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A * B - B * A :=
  rfl

/-- On module endomorphisms `Module.End R V`, `commutatorOp A B` coincides with the associative-ring
Lie bracket `⁅A, B⁆`. -/
lemma commutatorOp_eq_lie [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = ⁅A, B⁆ :=
  rfl

/-- The commutator with the zero operator on the left vanishes: $[0, B] = 0$. -/
@[simp]
lemma commutatorOp_zero_left [Ring R] [AddCommGroup V] [Module R V]
    (B : V →ₗ[R] V) :
    commutatorOp (0 : V →ₗ[R] V) B = 0 := by
  simp [commutatorOp_def]

/-- The commutator with the zero operator on the right vanishes: $[A, 0] = 0$. -/
@[simp]
lemma commutatorOp_zero_right [Ring R] [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] V) :
    commutatorOp A (0 : V →ₗ[R] V) = 0 := by
  simp [commutatorOp_def]

/-- Let $R$ be a semiring and $V$ an $R$-module. The anticommutator
$\{A, B\} = A \circ B + B \circ A$ of two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A

/-- Definitional expansion of `anticommutatorOp` in terms of linear map composition:
$\{A, B\} = A \circ B + B \circ A$. -/
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl

/-- Evaluating `anticommutatorOp A B` on a vector $v \in V$ gives $A(B(v)) + B(A(v))$. -/
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl

/-- On module endomorphisms `Module.End R V`, `anticommutatorOp A B` coincides with
$A * B + B * A$. -/
lemma anticommutatorOp_eq_mul_add_mul [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A * B + B * A :=
  rfl

/-- The anticommutator with the zero operator on the left vanishes: $\{0, B\} = 0$. -/
@[simp]
lemma anticommutatorOp_zero_left [Semiring R] [AddCommMonoid V] [Module R V]
    (B : V →ₗ[R] V) :
    anticommutatorOp (0 : V →ₗ[R] V) B = 0 := by
  simp [anticommutatorOp_def]

/-- The anticommutator with the zero operator on the right vanishes: $\{A, 0\} = 0$. -/
@[simp]
lemma anticommutatorOp_zero_right [Semiring R] [AddCommMonoid V] [Module R V]
    (A : V →ₗ[R] V) :
    anticommutatorOp A (0 : V →ₗ[R] V) = 0 := by
  simp [anticommutatorOp_def]

end QuantumInformation

end OperatorCommutators

section QuantumCovarianceDefs

namespace QuantumInformation

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The symmetrized quantum observable covariance
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
\langle A \rangle_\psi \langle B \rangle_\psi$ of two linear operators $A, B : H \to_{\mathbb{C}} H$
in a state $\psi \in H$. -/
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ

/-- Evaluation lemma for `covariance`. -/
@[simp, grind =]
lemma covariance_apply (A B : H →ₗ[ℂ] H) (ψ : H) :
    covariance A B ψ =
      (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
        expectationValue A ψ * expectationValue B ψ :=
  rfl

/-- The quantum covariance with the zero operator in the first argument vanishes. -/
lemma covariance_zero_left (B : H →ₗ[ℂ] H) (ψ : H) :
    covariance (0 : H →ₗ[ℂ] H) B ψ = 0 := by
  simp

/-- The quantum covariance with the zero operator in the second argument vanishes. -/
lemma covariance_zero_right (A : H →ₗ[ℂ] H) (ψ : H) :
    covariance A (0 : H →ₗ[ℂ] H) ψ = 0 := by
  simp

/-- The quantum covariance of any two operators $A$ and $B$ in the zero vector $0 \in H$
vanishes. -/
lemma covariance_zero_state (A B : H →ₗ[ℂ] H) :
    covariance A B (0 : H) = 0 := by
  simp

end QuantumInformation

end QuantumCovarianceDefs

section PauliOperators

open scoped InnerProductSpace

namespace QuantumInformation

/-- The single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- The single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- The single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0

/-- The binary Ising projector matrix $\Pi_1 = \frac{1}{2}(I_2 - Z)$. -/
noncomputable def pauliZProjector : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 - pauliZMat)

/-- Definitional expansion of the binary Ising projector matrix:
$\Pi_1 = \frac{1}{2}(I_2 - Z)$. -/
lemma pauliZProjector_def : pauliZProjector = (1 / 2 : ℝ) • (1 - pauliZMat) :=
  rfl

/-- The $(0, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl

/-- The $(0, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl

/-- The $(1, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl

/-- The $(1, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl

/-- The $(0, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl

/-- The $(0, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl

/-- The $(1, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl

/-- The $(1, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl

/-- The $(0, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl

/-- The $(0, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $-i$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl

/-- The $(1, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $i$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl

/-- The $(1, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl

/-- The $(0, 0)$ entry of the binary Ising projector $\frac{1}{2}(I_2 - Z)$ equals $0$. -/
@[simp, grind =]
lemma pauliZProjector_apply_zero_zero : pauliZProjector 0 0 = 0 := by
  simp [pauliZProjector_def]

/-- The $(0, 1)$ entry of the binary Ising projector $\frac{1}{2}(I_2 - Z)$ equals $0$. -/
@[simp, grind =]
lemma pauliZProjector_apply_zero_one : pauliZProjector 0 1 = 0 := by
  simp [pauliZProjector_def]

/-- The $(1, 0)$ entry of the binary Ising projector $\frac{1}{2}(I_2 - Z)$ equals $0$. -/
@[simp, grind =]
lemma pauliZProjector_apply_one_zero : pauliZProjector 1 0 = 0 := by
  simp [pauliZProjector_def]

/-- The $(1, 1)$ entry of the binary Ising projector $\frac{1}{2}(I_2 - Z)$ equals $1$. -/
@[simp, grind =]
lemma pauliZProjector_apply_one_one : pauliZProjector 1 1 = 1 := by
  norm_num [pauliZProjector_def, Matrix.sub_apply]

/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Bool}, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)

/-- The computational basis state $|x\rangle \in \mathrm{QubitSpace}(n)$ associated with a bitstring
$x : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def ket {n : ℕ} (x : Fin n → Bool) : QubitSpace n :=
  EuclideanSpace.single x 1

/-- Definitional representation of the computational basis ket $|x\rangle$ as
`EuclideanSpace.single x 1`. -/
lemma ket_def {n : ℕ} (x : Fin n → Bool) :
    ket x = EuclideanSpace.single x 1 :=
  rfl

/-- Coordinate evaluation of a computational basis state $|x\rangle$. -/
@[simp, grind =]
lemma ket_apply {n : ℕ} (x y : Fin n → Bool) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket_def]

/-- Taking the inner product with a computational basis ket $|x\rangle$ on the left extracts the
$x$-th coordinate amplitude $\psi(x)$. -/
lemma inner_ket_left {n : ℕ} (x : Fin n → Bool) (ψ : QubitSpace n) :
    ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [ket_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Taking the inner product with a computational basis ket $|x\rangle$ on the right extracts the
complex conjugate $\overline{\psi(x)}$ of the $x$-th coordinate amplitude. -/
lemma inner_ket_right {n : ℕ} (ψ : QubitSpace n) (x : Fin n → Bool) :
    ⟪ψ, ket x⟫_ℂ = starRingEnd ℂ (ψ.ofLp x) := by
  rw [ket_def, EuclideanSpace.inner_single_right, one_mul]

/-- The spin eigenvalue $\pm 1 \in \mathbb{R}$ associated with a Boolean bit $b \in \mathrm{Bool}$,
sending $\mathrm{false} \mapsto 1$ and $\mathrm{true} \mapsto -1$. -/
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Definitional piecewise expansion of `bitSpin`. -/
lemma bitSpin_def (b : Bool) : bitSpin b = if b then -1 else 1 :=
  rfl

/-- The spin eigenvalue of `false` equals $+1$. -/
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl

/-- The spin eigenvalue of `true` equals $-1$. -/
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl

/-- The $(0, 0)$ diagonal entry of `pauliZMat` equals `bitSpin false` ($+1$). -/
lemma pauliZMat_zero_zero_eq_bitSpin_false : pauliZMat 0 0 = bitSpin false := by
  simp

/-- The $(1, 1)$ diagonal entry of `pauliZMat` equals `bitSpin true` ($-1$). -/
lemma pauliZMat_one_one_eq_bitSpin_true : pauliZMat 1 1 = bitSpin true := by
  simp

/-- The diagonal computational-basis linear operator on $\mathrm{QubitSpace}(n)$ associated with a
real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, acting on $\psi$ by
pointwise multiplication $(\mathrm{diagBasisOp}(f)\psi)(x) = f(x)\psi(x)$. -/
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Definitional action of `diagBasisOp f` on a vector $\psi$. -/
lemma diagBasisOp_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    diagBasisOp f ψ = WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x) :=
  rfl

/-- Coordinate evaluation of `diagBasisOp f`. -/
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl

/-- The diagonal computational-basis operator associated with the zero function is the zero
operator. -/
@[simp]
lemma diagBasisOp_zero {n : ℕ} :
    diagBasisOp (0 : (Fin n → Bool) → ℝ) = 0 := by
  ext ψ x
  simp

/-- The multi-qubit Pauli-$Z_i$ linear operator on $\mathrm{QubitSpace}(n)$ acting diagonally in
the computational basis by $(\mathrm{pauliZOp}(i)\psi)(x) = \mathrm{bitSpin}(x_i)\psi(x)$. -/
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))

/-- Coordinate evaluation of `pauliZOp i`. -/
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl

/-- Representation of `pauliZOp i` as a diagonal computational-basis operator. -/
lemma pauliZOp_eq_diagBasisOp {n : ℕ} (i : Fin n) :
    pauliZOp i = diagBasisOp (fun x ↦ bitSpin (x i)) :=
  rfl

/-- Coordinate bit-flip map $\tau_i(x)$ flipping the $i$-th Boolean coordinate of an $n$-bit
string. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Evaluating `bitFlip i x` unfolds to `Function.update x i (!x i)`. -/
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl

/-- Coordinate evaluation of `bitFlip i x` at an arbitrary index $j$: negates $x_i$ when $j = i$
and leaves $x_j$ unchanged otherwise. -/
lemma bitFlip_eval {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin n) :
    bitFlip i x j = if j = i then !x i else x j := by
  rw [bitFlip_apply, Function.update_apply]

/-- Flipping bit $i$ negates the $i$-th coordinate. -/
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]

/-- Flipping bit $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]

/-- Applying `bitFlip i` twice returns the original bitstring. -/
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]

/-- The coordinate bit-flip map `bitFlip i` is an involution on `Fin n → Bool`. -/
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i

/-- The coordinate bit-flip involution `bitFlip i` bundled as a permutation
`Equiv.Perm (Fin n → Bool)`. -/
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm

/-- Evaluating `bitFlipEquiv i` on $x$ yields `bitFlip i x`. -/
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]

/-- The inverse of `bitFlipEquiv i` is `bitFlipEquiv i` itself. -/
@[simp, grind =]
lemma bitFlipEquiv_symm {n : ℕ} (i : Fin n) :
    (bitFlipEquiv i).symm = bitFlipEquiv i :=
  Function.Involutive.toPerm_symm (bitFlip_involutive i)

/-- The multi-qubit Pauli-$X_i$ linear operator on $\mathrm{QubitSpace}(n)$ flipping the $i$-th bit
of the computational basis coordinate. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional action of `pauliXOp i` on a vector $\psi$. -/
lemma pauliXOp_def {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    pauliXOp i ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x)) :=
  rfl

/-- Coordinate evaluation of `pauliXOp i`. -/
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl

/-- The multi-qubit Pauli-$Y_i$ linear operator on $\mathrm{QubitSpace}(n)$, acting in the
computational basis by $(Y_i\psi)(x) = -i\,\mathrm{bitSpin}(x_i)\,\psi(\tau_i(x))$. -/
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Definitional action of `pauliYOp i` on a vector $\psi$. -/
lemma pauliYOp_def {n : ℕ} (i : Fin n) (ψ : QubitSpace n) :
    pauliYOp i ψ =
      WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x)) :=
  rfl

/-- Coordinate evaluation of `pauliYOp i`. -/
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl

/-- Concrete non-commutativity witness on `QubitSpace 2`: $[Z_0, X_0]|00\rangle \ne 0$. -/
theorem commutatorOp_pauliZOp_pauliXOp_ket_ne_zero :
    commutatorOp (pauliZOp (0 : Fin 2)) (pauliXOp (0 : Fin 2))
      (ket (fun _ : Fin 2 ↦ false)) ≠ 0 := by
  intro h
  have hval :=
    congr_arg (fun ψ : QubitSpace 2 ↦ ψ.ofLp (bitFlip 0 (fun _ : Fin 2 ↦ false))) h
  simp only [commutatorOp_apply, pauliZOp_apply, pauliXOp_apply, ket_apply, bitFlip_bitFlip,
    bitFlip_same, Bool.not_false, bitSpin_true, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply] at hval
  norm_num at hval

end QuantumInformation

end PauliOperators
