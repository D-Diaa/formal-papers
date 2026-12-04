module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Canonical One-Dimensional Dirac Differential Systems

Foundational algebraic, operator-norm, and Carathéodory ODE theory for canonical one-dimensional
Dirac differential systems
$$B y'(x) + \Omega(x) y(x) = \lambda y(x), \qquad
  B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}, \quad
  \Omega(x) = \begin{pmatrix} p(x) & q(x) \\ q(x) & -p(x) \end{pmatrix}$$
with locally integrable complex potentials $p, q$:

1. **Canonical Pauli matrices, symplectic generator $B$, and Clifford block algebra**:
   the Gasymov–Levitan–Marchenko Pauli matrices $\sigma_1, \sigma_2, \sigma_3 \in M_2(\mathbb{C})$,
   their Hermitian involution and anticommutation laws, the symplectic matrix $B = -i\sigma_1$,
   characterization of the $B$-anticommutant and $B$-commutant, canonical decomposition
   $M = M_A + M_C$, and the five Hermitian $4 \times 4$ Dirac matrices $\alpha_0, \dots, \alpha_4$.
2. **Operator norm bounds and free propagator**: continuous linear action `matCLM` on
   `DiracVec = EuclideanSpace ℂ (Fin 2)`, sharp operator norm bounds
   $\lVert a\sigma_2 + b\sigma_3 \rVert \le \lvert a\rvert + \lvert b\rvert$ and
   $\lVert a I + b B \rVert \le \lvert a\rvert + \lvert b\rvert$, exact Euclidean norm of real
   canonical potentials, entrywise norm equivalence, and the free fundamental matrix
   $\Phi_0(x, \lambda) = \cos(\lambda x) I - \sin(\lambda x) B$.
3. **Carathéodory solutions, Volterra integral equivalence, existence, uniqueness, Wronskian, and
   Green–Lagrange identities**: equivalence between a.e. canonical Dirac solutions and Volterra
   integral equations on $[a, b]$, global forward and backward Carathéodory existence and
   uniqueness (homogeneous and inhomogeneous) for $p, q \in L^1(a, b)$, bilinear Wronskian
   variation and constancy, and the sesquilinear Green–Lagrange boundary identity.

## Main declarations

* `DiracSystem.DiracVec`, `DiracSystem.mkVec`, `DiracSystem.matCLM`: spinor state space and
  $2 \times 2$ matrix operator action.
* `DiracSystem.canonicalPauli1`, `DiracSystem.canonicalPauli2`, `DiracSystem.canonicalPauli3`,
  `DiracSystem.canonicalPauli`, `DiracSystem.symplecticB`, `DiracSystem.potentialMatrix`,
  `DiracSystem.systemMatrix`, `DiracSystem.anticommPart`, `DiracSystem.commPart`,
  `DiracSystem.diracAlpha`: Pauli, symplectic, potential, normal-system, and $4 \times 4$ Dirac
  matrices.
* `DiracSystem.norm_matCLM_pauliCombo_le`, `DiracSystem.norm_matCLM_symplecticCombo_le`,
  `DiracSystem.norm_matCLM_potentialMatrix_real`, `DiracSystem.entry_norm_le_norm_matCLM`,
  `DiracSystem.norm_matCLM_le_sum_entry_norm`: Euclidean operator norm bounds and equivalence.
* `DiracSystem.freePropagator`, `DiracSystem.initialSpinor`, `DiracSystem.boundaryLinearForm`:
  free fundamental matrix and separated boundary vectors/forms.
* `DiracSystem.IsInhomDiracSolOn`, `DiracSystem.IsDiracSolOn`,
  `DiracSystem.isInhomDiracSolOn_iff_integral_eq`, `DiracSystem.isDiracSolOn_iff_integral_eq`,
  `DiracSystem.existsUnique_forward_isInhomDiracSolOn`,
  `DiracSystem.existsUnique_forward_isDiracSolOn`,
  `DiracSystem.existsUnique_backward_isDiracSolOn`: Carathéodory Dirac system equivalence and
  global Cauchy well-posedness.
* `DiracSystem.wronskian`, `DiracSystem.wronskian_sub_eq_integral`,
  `DiracSystem.wronskian_const_of_isDiracSolOn`, `DiracSystem.lagrangeBracket`,
  `DiracSystem.green_lagrange_identity`: Wronskian and Green–Lagrange identities.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix Topology ENNReal NNReal

namespace DiracSystem

/-! ### 1. Spinor State Space and $2 \times 2$ Matrix Action -/

/-- Two-component complex spinor space $\mathbb{C}^2$ equipped with the standard Euclidean $L^2$
norm $\lVert v \rVert = (\lvert v_0 \rvert^2 + \lvert v_1 \rvert^2)^{1/2}$. -/
abbrev DiracVec : Type := EuclideanSpace ℂ (Fin 2)

/-- Constructs a two-component spinor $(v_0, v_1)^{\mathsf{T}} \in \mathrm{DiracVec}$. -/
def mkVec (v₀ v₁ : ℂ) : DiracVec :=
  WithLp.toLp 2 ![v₀, v₁]

theorem mkVec_def (v₀ v₁ : ℂ) : mkVec v₀ v₁ = WithLp.toLp 2 ![v₀, v₁] := by rfl

@[simp, grind =]
theorem mkVec_zero_apply (v₀ v₁ : ℂ) : mkVec v₀ v₁ 0 = v₀ := by rfl

@[simp, grind =]
theorem mkVec_one_apply (v₀ v₁ : ℂ) : mkVec v₀ v₁ 1 = v₁ := by rfl

@[simp]
theorem mkVec_zero_zero : mkVec 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem mkVec_add (a₀ a₁ b₀ b₁ : ℂ) :
    mkVec (a₀ + b₀) (a₁ + b₁) = mkVec a₀ a₁ + mkVec b₀ b₁ := by
  ext i; fin_cases i <;> rfl

theorem mkVec_sub (a₀ a₁ b₀ b₁ : ℂ) :
    mkVec (a₀ - b₀) (a₁ - b₁) = mkVec a₀ a₁ - mkVec b₀ b₁ := by
  ext i; fin_cases i <;> rfl

theorem mkVec_smul (c v₀ v₁ : ℂ) :
    mkVec (c * v₀) (c * v₁) = c • mkVec v₀ v₁ := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem mkVec_eta (v : DiracVec) : mkVec (v 0) (v 1) = v := by
  ext i; fin_cases i <;> rfl

/-- Extensionality of two-component spinors via their two coordinates. -/
theorem diracVec_ext {u v : DiracVec} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Squared Euclidean norm of a two-component spinor:
$\lVert v \rVert^2 = \lVert v_0 \rVert^2 + \lVert v_1 \rVert^2$. -/
theorem norm_sq_diracVec (v : DiracVec) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Inner product expansion on `DiracVec` (conjugate-linear in the first slot):
$\langle u, v \rangle_{\mathbb{C}} = \overline{u_0}\, v_0 + \overline{u_1}\, v_1$. -/
theorem inner_diracVec (u v : DiracVec) :
    ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Continuous $\mathbb{C}$-linear operator on `DiracVec` induced by a $2 \times 2$ complex
matrix. -/
def matCLM (M : Matrix (Fin 2) (Fin 2) ℂ) : DiracVec →L[ℂ] DiracVec :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

@[simp, grind =]
theorem matCLM_apply_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (v : DiracVec) :
    matCLM M v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  change (M *ᵥ v.ofLp) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem matCLM_apply_one (M : Matrix (Fin 2) (Fin 2) ℂ) (v : DiracVec) :
    matCLM M v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  change (M *ᵥ v.ofLp) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matCLM_mkVec (M : Matrix (Fin 2) (Fin 2) ℂ) (v₀ v₁ : ℂ) :
    matCLM M (mkVec v₀ v₁) =
      mkVec (M 0 0 * v₀ + M 0 1 * v₁) (M 1 0 * v₀ + M 1 1 * v₁) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem matCLM_zero : matCLM 0 = 0 := by
  ext v i; fin_cases i <;> simp

@[simp]
theorem matCLM_one : matCLM 1 = ContinuousLinearMap.id ℂ DiracVec := by
  ext v i; fin_cases i <;> simp

theorem matCLM_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (M + N) = matCLM M + matCLM N := by
  ext v i; fin_cases i <;> simp <;> ring

theorem matCLM_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (M - N) = matCLM M - matCLM N := by
  ext v i; fin_cases i <;> simp <;> ring

theorem matCLM_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (-M) = -matCLM M := by
  ext v i; fin_cases i <;> simp <;> ring

theorem matCLM_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (c • M) = c • matCLM M := by
  ext v i; fin_cases i <;> simp <;> ring

theorem matCLM_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    matCLM (M * N) = (matCLM M).comp (matCLM N) := by
  ext v i; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Adjoint identity $\langle u, M v \rangle_{\mathbb{C}} = \langle M^{\mathsf{H}} u, v
\rangle_{\mathbb{C}}$ on `DiracVec`. -/
theorem inner_matCLM_right (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : DiracVec) :
    ⟪u, matCLM M v⟫_ℂ = ⟪matCLM Mᴴ u, v⟫_ℂ := by
  rw [inner_diracVec, inner_diracVec]
  simp only [matCLM_apply_zero, matCLM_apply_one, Matrix.conjTranspose_apply, Complex.star_def,
    map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-! ### 2. Canonical Pauli Matrices, Symplectic Matrix $B$, and Clifford Block Algebra -/

/-- First canonical Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$ in the
Gasymov–Levitan–Marchenko spectral-theory convention. -/
def canonicalPauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, Complex.I], ![-Complex.I, 0]]

/-- Second canonical Pauli matrix $\sigma_2 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ in the
Gasymov–Levitan–Marchenko spectral-theory convention. -/
def canonicalPauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- Third canonical Pauli matrix $\sigma_3 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in the
Gasymov–Levitan–Marchenko spectral-theory convention. -/
def canonicalPauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Canonical symplectic matrix $B = -i\sigma_1 =
\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def symplecticB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Indexed family $\sigma \colon \mathrm{Fin}\,3 \to M_2(\mathbb{C})$ of the three canonical Pauli
matrices $(\sigma_1, \sigma_2, \sigma_3)$. -/
def canonicalPauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => canonicalPauli1
  | 1 => canonicalPauli2
  | 2 => canonicalPauli3

@[simp]
theorem canonicalPauli_zero : canonicalPauli 0 = canonicalPauli1 := by rfl

@[simp]
theorem canonicalPauli_one : canonicalPauli 1 = canonicalPauli2 := by rfl

@[simp]
theorem canonicalPauli_two : canonicalPauli 2 = canonicalPauli3 := by rfl

/-- Relation $B = (-i)\sigma_1 = \frac{1}{i}\sigma_1$. -/
theorem symplecticB_eq_neg_I_smul : symplecticB = (-Complex.I) • canonicalPauli1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticB, canonicalPauli1]

theorem symplecticB_eq_inv_I_smul : symplecticB = Complex.I⁻¹ • canonicalPauli1 := by
  rw [Complex.inv_I, symplecticB_eq_neg_I_smul]

/-- Self-adjointness $\sigma_k^{\mathsf{H}} = \sigma_k$ for $k = 1, 2, 3$. -/
@[simp]
theorem canonicalPauli_conjTranspose (k : Fin 3) : (canonicalPauli k)ᴴ = canonicalPauli k := by
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [canonicalPauli, canonicalPauli1, canonicalPauli2, canonicalPauli3])

/-- Involution $\sigma_k^2 = I_2$ for $k = 1, 2, 3$. -/
@[simp]
theorem canonicalPauli_mul_self (k : Fin 3) : canonicalPauli k * canonicalPauli k = 1 := by
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [canonicalPauli, canonicalPauli1, canonicalPauli2, canonicalPauli3,
      Matrix.mul_apply, Fin.sum_univ_two])

@[simp]
theorem canonicalPauli_sq (k : Fin 3) : canonicalPauli k ^ 2 = 1 := by
  rw [sq, canonicalPauli_mul_self]

/-- Anticommutativity $\sigma_k \sigma_j = -\sigma_j \sigma_k$ for distinct $k \neq j$. -/
theorem canonicalPauli_anticomm {k j : Fin 3} (hkj : k ≠ j) :
    canonicalPauli k * canonicalPauli j = -(canonicalPauli j * canonicalPauli k) := by
  fin_cases k <;> fin_cases j <;> first
    | exact absurd rfl hkj
    | (ext r s; fin_cases r <;> fin_cases s <;>
        simp [canonicalPauli, canonicalPauli1, canonicalPauli2, canonicalPauli3,
          Matrix.mul_apply, Fin.sum_univ_two])

@[simp]
theorem symplecticB_conjTranspose : symplecticBᴴ = -symplecticB := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticB]

@[simp]
theorem symplecticB_mul_self : symplecticB * symplecticB = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symplecticB, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem symplecticB_sq : symplecticB ^ 2 = -1 := by
  rw [sq, symplecticB_mul_self]

/-- Even power law $B^{2k} = (-1)^k I_2$. -/
theorem symplecticB_pow_two_mul (k : ℕ) :
    symplecticB ^ (2 * k) = ((-1 : ℂ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, ih, symplecticB_sq, smul_mul_assoc, one_mul, pow_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Odd power law $B^{2k+1} = (-1)^k B$. -/
theorem symplecticB_pow_two_mul_add_one (k : ℕ) :
    symplecticB ^ (2 * k + 1) = ((-1 : ℂ) ^ k) • symplecticB := by
  rw [pow_add, pow_one, symplecticB_pow_two_mul, smul_mul_assoc, one_mul]

/-- Canonical $2 \times 2$ Dirac potential matrix $\Omega(p, q) = p\sigma_2 + q\sigma_3 =
\begin{pmatrix} p & q \\ q & -p \end{pmatrix}$. -/
def potentialMatrix (p q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  p • canonicalPauli2 + q • canonicalPauli3

theorem potentialMatrix_def (p q : ℂ) :
    potentialMatrix p q = p • canonicalPauli2 + q • canonicalPauli3 := by rfl

theorem potentialMatrix_eq_of (p q : ℂ) :
    potentialMatrix p q = Matrix.of ![![p, q], ![q, -p]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [potentialMatrix, canonicalPauli2, canonicalPauli3]

@[simp, grind =]
theorem potentialMatrix_zero_zero_entry (p q : ℂ) : potentialMatrix p q 0 0 = p := by
  simp [potentialMatrix_eq_of]

@[simp, grind =]
theorem potentialMatrix_zero_one_entry (p q : ℂ) : potentialMatrix p q 0 1 = q := by
  simp [potentialMatrix_eq_of]

@[simp, grind =]
theorem potentialMatrix_one_zero_entry (p q : ℂ) : potentialMatrix p q 1 0 = q := by
  simp [potentialMatrix_eq_of]

@[simp, grind =]
theorem potentialMatrix_one_one_entry (p q : ℂ) : potentialMatrix p q 1 1 = -p := by
  simp [potentialMatrix_eq_of]

@[simp]
theorem potentialMatrix_zero : potentialMatrix 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose of $\Omega(p, q)$ is $\Omega(\overline{p}, \overline{q})$; in particular
$\Omega(p, q)$ is Hermitian whenever $p, q \in \mathbb{R}$. -/
theorem potentialMatrix_conjTranspose (p q : ℂ) :
    (potentialMatrix p q)ᴴ = potentialMatrix (star p) (star q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [potentialMatrix_eq_of]

/-- Every canonical potential matrix $\Omega(p, q)$ anticommutes with $B$:
$B\Omega + \Omega B = 0$. -/
@[simp]
theorem symplecticB_mul_potentialMatrix_add (p q : ℂ) :
    symplecticB * potentialMatrix p q + potentialMatrix p q * symplecticB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symplecticB, potentialMatrix_eq_of]

/-- **Marchenko's anticommutant characterization**: a $2 \times 2$ complex matrix $M$ satisfies
$B M + M B = 0$ if and only if $M = \Omega(M_{00}, M_{01}) = M_{00}\sigma_2 + M_{01}\sigma_3$. -/
theorem anticommuting_symplecticB_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticB * M + M * symplecticB = 0 ↔ M = potentialMatrix (M 0 0) (M 0 1) := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, symplecticB,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h00 h01
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination h00
    · linear_combination h01
  · intro hM
    rw [hM]
    exact symplecticB_mul_potentialMatrix_add _ _

/-- **Commutant characterization**: a $2 \times 2$ complex matrix $M$ commutes with $B$ if and
only if $M = M_{00} I_2 + M_{01} B$. -/
theorem commuting_symplecticB_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticB * M = M * symplecticB ↔
      M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + M 0 1 • symplecticB := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, symplecticB,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticB]
    · linear_combination h00
    · linear_combination h01
  · intro hM
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [symplecticB, Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommuting part $M_A = \frac{1}{2}(M + B M B)$ of a $2 \times 2$ complex matrix $M$ with
respect to $B$. -/
def anticommPart (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (M + symplecticB * M * symplecticB)

/-- Commuting part $M_C = \frac{1}{2}(M - B M B)$ of a $2 \times 2$ complex matrix $M$ with
respect to $B$. -/
def commPart (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (M - symplecticB * M * symplecticB)

/-- Canonical decomposition $M = M_A + M_C$. -/
@[simp]
theorem anticommPart_add_commPart (M : Matrix (Fin 2) (Fin 2) ℂ) :
    anticommPart M + commPart M = M := by
  ext i j
  simp only [anticommPart, commPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- `anticommPart M` anticommutes with `symplecticB`: $B M_A + M_A B = 0$. -/
@[simp]
theorem symplecticB_mul_anticommPart_add (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticB * anticommPart M + anticommPart M * symplecticB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, anticommPart, symplecticB, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, smul_eq_mul]; ring)

/-- `commPart M` commutes with `symplecticB`: $B M_C = M_C B$. -/
theorem symplecticB_mul_commPart (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticB * commPart M = commPart M * symplecticB := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, commPart, symplecticB, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring)

private def liftBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

private lemma liftBlocks_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    liftBlocks A₁ B₁ C₁ D₁ * liftBlocks A₂ B₂ C₂ D₂ =
      liftBlocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  dsimp [liftBlocks]
  simp only [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

private lemma liftBlocks_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftBlocks A B C D)ᴴ = liftBlocks Aᴴ Cᴴ Bᴴ Dᴴ := by
  dsimp [liftBlocks]
  simp only [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]

private lemma liftBlocks_neg (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    -liftBlocks A B C D = liftBlocks (-A) (-B) (-C) (-D) := by
  dsimp [liftBlocks]
  rw [← Matrix.fromBlocks_neg]
  rfl

private lemma liftBlocks_one : liftBlocks 1 0 0 1 = 1 := by
  dsimp [liftBlocks]
  rw [Matrix.fromBlocks_one]
  ext i j; simp [Matrix.one_apply]

/-- Five Hermitian $4 \times 4$ Dirac Clifford matrices $(\alpha_0, \dots, \alpha_4)$ built as
$2 \times 2$ block matrices over $(I_2, \sigma_1, \sigma_2, \sigma_3)$:
$\alpha_0 = \mathrm{diag}(I_2, -I_2)$, $\alpha_k = \begin{pmatrix} 0 & i\sigma_k \\
-i\sigma_k & 0 \end{pmatrix}$ ($k = 1, 2, 3$), and $\alpha_4 = \begin{pmatrix} 0 & I_2 \\
I_2 & 0 \end{pmatrix}$. -/
def diracAlpha : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => liftBlocks 1 0 0 (-1)
  | 1 => liftBlocks 0 (Complex.I • canonicalPauli1) ((-Complex.I) • canonicalPauli1) 0
  | 2 => liftBlocks 0 (Complex.I • canonicalPauli2) ((-Complex.I) • canonicalPauli2) 0
  | 3 => liftBlocks 0 (Complex.I • canonicalPauli3) ((-Complex.I) • canonicalPauli3) 0
  | 4 => liftBlocks 0 1 1 0

/-- Self-adjointness $\alpha_m^{\mathsf{H}} = \alpha_m$ for all $m \in \{0, 1, 2, 3, 4\}$. -/
@[simp]
theorem diracAlpha_conjTranspose (m : Fin 5) : (diracAlpha m)ᴴ = diracAlpha m := by
  have hp1 : (canonicalPauli1)ᴴ = canonicalPauli1 := canonicalPauli_conjTranspose 0
  have hp2 : (canonicalPauli2)ᴴ = canonicalPauli2 := canonicalPauli_conjTranspose 1
  have hp3 : (canonicalPauli3)ᴴ = canonicalPauli3 := canonicalPauli_conjTranspose 2
  fin_cases m <;>
    simp [diracAlpha, liftBlocks_conjTranspose, Matrix.conjTranspose_smul, hp1, hp2, hp3]

/-- Involution $\alpha_m^2 = I_4$ for all $m \in \{0, 1, 2, 3, 4\}$. -/
@[simp]
theorem diracAlpha_mul_self (m : Fin 5) : diracAlpha m * diracAlpha m = 1 := by
  have hp1 : canonicalPauli1 * canonicalPauli1 = 1 := canonicalPauli_mul_self 0
  have hp2 : canonicalPauli2 * canonicalPauli2 = 1 := canonicalPauli_mul_self 1
  have hp3 : canonicalPauli3 * canonicalPauli3 = 1 := canonicalPauli_mul_self 2
  have hII : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, -(Complex.I • (Complex.I • X)) = X := fun X ↦ by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  fin_cases m <;>
    simp [diracAlpha, liftBlocks_mul, hp1, hp2, hp3, hII, liftBlocks_one]

/-- Anticommutativity $\alpha_m \alpha_n = -\alpha_n \alpha_m$ for all $m \neq n$ in
$\mathrm{Fin}\,5$. -/
theorem diracAlpha_anticomm {m n : Fin 5} (hmn : m ≠ n) :
    diracAlpha m * diracAlpha n = -(diracAlpha n * diracAlpha m) := by
  have ha01 := canonicalPauli_anticomm (k := 0) (j := 1) (by decide)
  have ha02 := canonicalPauli_anticomm (k := 0) (j := 2) (by decide)
  have ha12 := canonicalPauli_anticomm (k := 1) (j := 2) (by decide)
  simp only [canonicalPauli_zero, canonicalPauli_one, canonicalPauli_two] at ha01 ha02 ha12
  fin_cases m <;> fin_cases n <;> first
    | exact absurd rfl hmn
    | simp [diracAlpha, liftBlocks_mul, liftBlocks_neg, ha01, ha02, ha12]

/-! ### 3. Operator Norm Bounds, Normal ODE Matrix, and Free Propagator -/

private lemma isometry_matCLM_canonicalPauli (k : Fin 3) (v : DiracVec) :
    ‖matCLM (canonicalPauli k) v‖ = ‖v‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [norm_sq_diracVec, norm_sq_diracVec]
  fin_cases k <;>
    simp [canonicalPauli, canonicalPauli1, canonicalPauli2, canonicalPauli3] <;> ring

private lemma isometry_matCLM_symplecticB (v : DiracVec) :
    ‖matCLM symplecticB v‖ = ‖v‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [norm_sq_diracVec, norm_sq_diracVec]
  simp [symplecticB]
  ring

theorem norm_matCLM_canonicalPauli_le_one (k : Fin 3) :
    ‖matCLM (canonicalPauli k)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, isometry_matCLM_canonicalPauli]

theorem norm_matCLM_symplecticB_le_one : ‖matCLM symplecticB‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, isometry_matCLM_symplecticB]

/-- Exact Euclidean operator norm $\lVert \sigma_k \rVert = 1$ for $k \in \mathrm{Fin}\,3$. -/
theorem norm_matCLM_canonicalPauli (k : Fin 3) :
    ‖matCLM (canonicalPauli k)‖ = 1 := by
  refine le_antisymm (norm_matCLM_canonicalPauli_le_one k) ?_
  let e₀ : DiracVec := mkVec 1 0
  have he₀ : ‖e₀‖ = 1 := sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
    (by rw [norm_sq_diracVec]; simp [e₀])
  have hle := ContinuousLinearMap.le_opNorm (matCLM (canonicalPauli k)) e₀
  simpa [isometry_matCLM_canonicalPauli k e₀, he₀] using hle

/-- Exact Euclidean operator norm $\lVert B \rVert = 1$ of the symplectic matrix. -/
theorem norm_matCLM_symplecticB : ‖matCLM symplecticB‖ = 1 := by
  refine le_antisymm norm_matCLM_symplecticB_le_one ?_
  let e₀ : DiracVec := mkVec 1 0
  have he₀ : ‖e₀‖ = 1 := sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
    (by rw [norm_sq_diracVec]; simp [e₀])
  have hle := ContinuousLinearMap.le_opNorm (matCLM symplecticB) e₀
  simpa [isometry_matCLM_symplecticB e₀, he₀] using hle

/-- Sharp Euclidean operator norm bound $\lVert a\sigma_2 + b\sigma_3 \rVert \le \lvert a\rvert +
\lvert b\rvert$ for arbitrary $a, b \in \mathbb{C}$. -/
theorem norm_matCLM_pauliCombo_le (a b : ℂ) :
    ‖matCLM (a • canonicalPauli2 + b • canonicalPauli3)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [matCLM_add, matCLM_smul, matCLM_smul]
  calc ‖a • matCLM canonicalPauli2 + b • matCLM canonicalPauli3‖
      ≤ ‖a • matCLM canonicalPauli2‖ + ‖b • matCLM canonicalPauli3‖ := norm_add_le _ _
    _ = ‖a‖ * ‖matCLM canonicalPauli2‖ + ‖b‖ * ‖matCLM canonicalPauli3‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (norm_matCLM_canonicalPauli_le_one 1) (norm_nonneg a))
        (mul_le_mul_of_nonneg_left (norm_matCLM_canonicalPauli_le_one 2) (norm_nonneg b))
    _ = ‖a‖ + ‖b‖ := by ring

/-- Operator norm bound $\lVert \Omega(p, q) \rVert \le \lvert p\rvert + \lvert q\rvert$ for
arbitrary $p, q \in \mathbb{C}$. -/
theorem norm_matCLM_potentialMatrix_le (p q : ℂ) :
    ‖matCLM (potentialMatrix p q)‖ ≤ ‖p‖ + ‖q‖ :=
  norm_matCLM_pauliCombo_le p q

/-- Sharp Euclidean operator norm bound $\lVert a I_2 + b B \rVert \le \lvert a\rvert +
\lvert b\rvert$ for arbitrary $a, b \in \mathbb{C}$. -/
theorem norm_matCLM_symplecticCombo_le (a b : ℂ) :
    ‖matCLM (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • symplecticB)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [matCLM_add, matCLM_smul, matCLM_smul, matCLM_one]
  have hid : ‖ContinuousLinearMap.id ℂ DiracVec‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  calc ‖a • ContinuousLinearMap.id ℂ DiracVec + b • matCLM symplecticB‖
      ≤ ‖a • ContinuousLinearMap.id ℂ DiracVec‖ + ‖b • matCLM symplecticB‖ := norm_add_le _ _
    _ = ‖a‖ * ‖ContinuousLinearMap.id ℂ DiracVec‖ + ‖b‖ * ‖matCLM symplecticB‖ := by
        rw [norm_smul, norm_smul]
    _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hid (norm_nonneg a))
        (mul_le_mul_of_nonneg_left norm_matCLM_symplecticB_le_one (norm_nonneg b))
    _ = ‖a‖ + ‖b‖ := by ring

/-- Exact Euclidean operator norm $\lVert \Omega(p, q) \rVert = \sqrt{p^2 + q^2}$ for real
coefficients $p, q \in \mathbb{R}$. -/
theorem norm_matCLM_potentialMatrix_real (p q : ℝ) :
    ‖matCLM (potentialMatrix (p : ℂ) (q : ℂ))‖ = Real.sqrt (p ^ 2 + q ^ 2) := by
  have hvec : ∀ v : DiracVec,
      ‖matCLM (potentialMatrix (p : ℂ) (q : ℂ)) v‖ = Real.sqrt (p ^ 2 + q ^ 2) * ‖v‖ := by
    intro v
    refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_diracVec, norm_sq_diracVec]
    simp only [matCLM_apply_zero, matCLM_apply_one, potentialMatrix_zero_zero_entry,
      potentialMatrix_zero_one_entry, potentialMatrix_one_zero_entry,
      potentialMatrix_one_one_entry, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ (hvec v).le) ?_
  let e₀ : DiracVec := mkVec 1 0
  have he₀ : ‖e₀‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [norm_sq_diracVec]; simp [e₀]
  have hle := ContinuousLinearMap.le_opNorm (matCLM (potentialMatrix (p : ℂ) (q : ℂ))) e₀
  simpa [hvec e₀, he₀] using hle

/-- Every matrix entry is bounded by the Euclidean operator norm:
$\lVert M_{i j} \rVert \le \lVert \mathrm{matCLM}\,M \rVert$. -/
theorem entry_norm_le_norm_matCLM (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖matCLM M‖ := by
  let ej : DiracVec := if j = 0 then mkVec 1 0 else mkVec 0 1
  have hej_norm : ‖ej‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [norm_sq_diracVec]
    fin_cases j <;> simp [ej]
  have hcoord : ‖(matCLM M ej) i‖ = ‖M i j‖ := by
    fin_cases i <;> fin_cases j <;> simp [ej]
  have hcoord_le : ‖(matCLM M ej) i‖ ≤ ‖matCLM M ej‖ := by
    refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_sq_diracVec]
    fin_cases i
    · change ‖matCLM M ej 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖(matCLM M ej) 1‖]
    · change ‖matCLM M ej 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖(matCLM M ej) 0‖]
  calc ‖M i j‖ = ‖(matCLM M ej) i‖ := hcoord.symm
    _ ≤ ‖matCLM M ej‖ := hcoord_le
    _ ≤ ‖matCLM M‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖matCLM M‖ := by rw [hej_norm, mul_one]

/-- The Euclidean operator norm is bounded by the $\ell^1$ sum of matrix entries:
$\lVert \mathrm{matCLM}\,M \rVert \le \sum_{i, j} \lVert M_{i j} \rVert$. -/
theorem norm_matCLM_le_sum_entry_norm (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖matCLM M‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ := by
  simp only [Fin.sum_univ_two]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : ‖v 0‖ ≤ ‖v‖ := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    (by rw [norm_sq_diracVec]; linarith [sq_nonneg ‖v 1‖])
  have hv1 : ‖v 1‖ ≤ ‖v‖ := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    (by rw [norm_sq_diracVec]; linarith [sq_nonneg ‖v 0‖])
  have hc0 : ‖matCLM M v 0‖ ≤ (‖M 0 0‖ + ‖M 0 1‖) * ‖v‖ := by
    rw [matCLM_apply_zero]
    calc ‖M 0 0 * v 0 + M 0 1 * v 1‖
        ≤ ‖M 0 0‖ * ‖v 0‖ + ‖M 0 1‖ * ‖v 1‖ := by
          simpa only [norm_mul] using norm_add_le (M 0 0 * v 0) (M 0 1 * v 1)
      _ ≤ ‖M 0 0‖ * ‖v‖ + ‖M 0 1‖ * ‖v‖ := add_le_add
          (mul_le_mul_of_nonneg_left hv0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))
      _ = (‖M 0 0‖ + ‖M 0 1‖) * ‖v‖ := by ring
  have hc1 : ‖matCLM M v 1‖ ≤ (‖M 1 0‖ + ‖M 1 1‖) * ‖v‖ := by
    rw [matCLM_apply_one]
    calc ‖M 1 0 * v 0 + M 1 1 * v 1‖
        ≤ ‖M 1 0‖ * ‖v 0‖ + ‖M 1 1‖ * ‖v 1‖ := by
          simpa only [norm_mul] using norm_add_le (M 1 0 * v 0) (M 1 1 * v 1)
      _ ≤ ‖M 1 0‖ * ‖v‖ + ‖M 1 1‖ * ‖v‖ := add_le_add
          (mul_le_mul_of_nonneg_left hv0 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (norm_nonneg _))
      _ = (‖M 1 0‖ + ‖M 1 1‖) * ‖v‖ := by ring
  refine sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
  rw [norm_sq_diracVec]
  have hs0 : ‖matCLM M v 0‖ ^ 2 ≤ ((‖M 0 0‖ + ‖M 0 1‖) * ‖v‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hc0
  have hs1 : ‖matCLM M v 1‖ ^ 2 ≤ ((‖M 1 0‖ + ‖M 1 1‖) * ‖v‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hc1
  have hcross : 0 ≤ 2 * ((‖M 0 0‖ + ‖M 0 1‖) * ‖v‖) * ((‖M 1 0‖ + ‖M 1 1‖) * ‖v‖) := by positivity
  have hexpand : ((‖M 0 0‖ + ‖M 0 1‖ + (‖M 1 0‖ + ‖M 1 1‖)) * ‖v‖) ^ 2 =
      ((‖M 0 0‖ + ‖M 0 1‖) * ‖v‖) ^ 2 + ((‖M 1 0‖ + ‖M 1 1‖) * ‖v‖) ^ 2 +
        2 * ((‖M 0 0‖ + ‖M 0 1‖) * ‖v‖) * ((‖M 1 0‖ + ‖M 1 1‖) * ‖v‖) := by ring
  linarith

/-- Normal first-order ODE matrix $A(p, q, \lambda) = B\Omega(p, q) - \lambda B =
\begin{pmatrix} q & -p - \lambda \\ \lambda - p & -q \end{pmatrix}$. -/
def systemMatrix (p q lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  symplecticB * potentialMatrix p q - lam • symplecticB

theorem systemMatrix_eq_of (p q lam : ℂ) :
    systemMatrix p q lam = Matrix.of ![![q, -p - lam], ![lam - p, -q]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [systemMatrix, symplecticB, potentialMatrix_eq_of]; ring

@[simp, grind =]
theorem systemMatrix_zero_zero (p q lam : ℂ) : systemMatrix p q lam 0 0 = q := by
  simp [systemMatrix_eq_of]

@[simp, grind =]
theorem systemMatrix_zero_one (p q lam : ℂ) : systemMatrix p q lam 0 1 = -p - lam := by
  simp [systemMatrix_eq_of]

@[simp, grind =]
theorem systemMatrix_one_zero (p q lam : ℂ) : systemMatrix p q lam 1 0 = lam - p := by
  simp [systemMatrix_eq_of]

@[simp, grind =]
theorem systemMatrix_one_one (p q lam : ℂ) : systemMatrix p q lam 1 1 = -q := by
  simp [systemMatrix_eq_of]

/-- Tracelessness $\mathrm{tr}\,A(p, q, \lambda) = 0$, responsible for Wronskian invariance. -/
@[simp]
theorem trace_systemMatrix (p q lam : ℂ) : (systemMatrix p q lam).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Operator norm bound $\lVert A(p, q, \lambda) \rVert \le \lvert p\rvert + \lvert q\rvert +
\lvert\lambda\rvert$. -/
theorem norm_matCLM_systemMatrix_le (p q lam : ℂ) :
    ‖matCLM (systemMatrix p q lam)‖ ≤ ‖p‖ + ‖q‖ + ‖lam‖ := by
  dsimp [systemMatrix]
  rw [matCLM_sub, matCLM_mul, matCLM_smul]
  calc ‖(matCLM symplecticB).comp (matCLM (potentialMatrix p q)) - lam • matCLM symplecticB‖
      ≤ ‖(matCLM symplecticB).comp (matCLM (potentialMatrix p q))‖ +
          ‖lam • matCLM symplecticB‖ := norm_sub_le _ _
    _ ≤ ‖matCLM symplecticB‖ * ‖matCLM (potentialMatrix p q)‖ +
          ‖lam‖ * ‖matCLM symplecticB‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (norm_smul _ _).le
    _ ≤ 1 * (‖p‖ + ‖q‖) + ‖lam‖ * 1 := add_le_add
        (mul_le_mul norm_matCLM_symplecticB_le_one (norm_matCLM_potentialMatrix_le p q)
          (norm_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left norm_matCLM_symplecticB_le_one (norm_nonneg lam))
    _ = ‖p‖ + ‖q‖ + ‖lam‖ := by ring

/-- Free Dirac propagator matrix $\Phi_0(z) = \cos(z) I_2 - \sin(z) B =
\begin{pmatrix} \cos z & -\sin z \\ \sin z & \cos z \end{pmatrix}$. -/
def freePropagator (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.cos z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.sin z • symplecticB

theorem freePropagator_eq_of (z : ℂ) :
    freePropagator z = Matrix.of ![![Complex.cos z, -Complex.sin z],
      ![Complex.sin z, Complex.cos z]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [freePropagator, symplecticB]

@[simp]
theorem freePropagator_zero : freePropagator 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [freePropagator_eq_of]

/-- Addition law $\Phi_0(z_1 + z_2) = \Phi_0(z_1) \Phi_0(z_2)$. -/
theorem freePropagator_add (z₁ z₂ : ℂ) :
    freePropagator (z₁ + z₂) = freePropagator z₁ * freePropagator z₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [freePropagator_eq_of, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.cos_add, Complex.sin_add] <;> ring

/-- Unit determinant $\det \Phi_0(z) = 1$. -/
@[simp]
theorem det_freePropagator (z : ℂ) : (freePropagator z).det = 1 := by
  rw [freePropagator_eq_of, Matrix.det_fin_two_of]
  linear_combination Complex.cos_sq_add_sin_sq z

/-- Initial spinor $(\sin\alpha, -\cos\alpha)^{\mathsf{T}}$ satisfying the separated boundary
condition $y_0 \cos\alpha + y_1 \sin\alpha = 0$. -/
def initialSpinor (α : ℂ) : DiracVec :=
  mkVec (Complex.sin α) (-Complex.cos α)

@[simp, grind =]
theorem initialSpinor_zero_apply (α : ℂ) : initialSpinor α 0 = Complex.sin α := by rfl

@[simp, grind =]
theorem initialSpinor_one_apply (α : ℂ) : initialSpinor α 1 = -Complex.cos α := by rfl

/-- Separated boundary linear functional $y_0 \cos\gamma + y_1 \sin\gamma$. -/
def boundaryLinearForm (γ : ℂ) (v : DiracVec) : ℂ :=
  v 0 * Complex.cos γ + v 1 * Complex.sin γ

theorem boundaryLinearForm_apply (γ : ℂ) (v : DiracVec) :
    boundaryLinearForm γ v = v 0 * Complex.cos γ + v 1 * Complex.sin γ := by rfl

@[simp]
theorem boundaryLinearForm_initialSpinor (α : ℂ) :
    boundaryLinearForm α (initialSpinor α) = 0 := by
  simp [boundaryLinearForm]
  ring

theorem boundaryLinearForm_sub_sin (α β : ℂ) :
    boundaryLinearForm β (initialSpinor α) = Complex.sin (α - β) := by
  simp [boundaryLinearForm, Complex.sin_sub]
  ring

/-- Action of the free propagator on `initialSpinor α`:
$\Phi_0(\lambda x)(\sin\alpha, -\cos\alpha)^{\mathsf{T}} =
(\sin(\lambda x + \alpha), -\cos(\lambda x + \alpha))^{\mathsf{T}}$. -/
theorem matCLM_freePropagator_initialSpinor (z α : ℂ) :
    matCLM (freePropagator z) (initialSpinor α) = initialSpinor (z + α) := by
  ext i; fin_cases i <;>
    simp [freePropagator_eq_of, initialSpinor, Complex.sin_add, Complex.cos_add] <;> ring

/-! ### 4. Carathéodory Dirac Solutions, Volterra Equivalence, and Global Well-Posedness -/

/-- Formal canonical Dirac differential expression
$(\ell y)(x) = B y'(x) + \Omega(p(x), q(x)) y(x)$. -/
def diracExpr (p q : ℝ → ℂ) (y : ℝ → DiracVec) (x : ℝ) : DiracVec :=
  matCLM symplecticB (deriv y x) + matCLM (potentialMatrix (p x) (q x)) (y x)

theorem diracExpr_def (p q : ℝ → ℂ) (y : ℝ → DiracVec) (x : ℝ) :
    diracExpr p q y x =
      matCLM symplecticB (deriv y x) + matCLM (potentialMatrix (p x) (q x)) (y x) := by rfl

/-- Carathéodory solution predicate on $[a, b]$ for the inhomogeneous canonical Dirac system
$B y'(x) + \Omega(x) y(x) = \lambda y(x) + f(x)$. -/
def IsInhomDiracSolOn (p q : ℝ → ℂ) (lam : ℂ) (f y : ℝ → DiracVec) (a b : ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn p (Ioo a b) volume ∧ IntegrableOn q (Ioo a b) volume ∧
    IntegrableOn f (Ioo a b) volume ∧ AbsolutelyContinuousOnInterval y a b ∧
    ∀ᵐ x ∂volume.restrict (Ioo a b), diracExpr p q y x = lam • y x + f x

/-- Carathéodory solution predicate on $[a, b]$ for the homogeneous canonical Dirac system
$B y'(x) + \Omega(x) y(x) = \lambda y(x)$. -/
def IsDiracSolOn (p q : ℝ → ℂ) (lam : ℂ) (y : ℝ → DiracVec) (a b : ℝ) : Prop :=
  IsInhomDiracSolOn p q lam 0 y a b

theorem isDiracSolOn_iff_inhom (p q : ℝ → ℂ) (lam : ℂ) (y : ℝ → DiracVec) (a b : ℝ) :
    IsDiracSolOn p q lam y a b ↔ IsInhomDiracSolOn p q lam 0 y a b := Iff.rfl

@[simp, grind =]
theorem isDiracSolOn_iff (p q : ℝ → ℂ) (lam : ℂ) (y : ℝ → DiracVec) (a b : ℝ) :
    IsDiracSolOn p q lam y a b ↔
      a ≤ b ∧ IntegrableOn p (Ioo a b) volume ∧ IntegrableOn q (Ioo a b) volume ∧
        AbsolutelyContinuousOnInterval y a b ∧
        ∀ᵐ x ∂volume.restrict (Ioo a b), diracExpr p q y x = lam • y x := by
  simp only [IsDiracSolOn, IsInhomDiracSolOn, Pi.zero_apply, add_zero]
  exact ⟨fun ⟨h1, h2, h3, _, h5, h6⟩ ↦ ⟨h1, h2, h3, h5, h6⟩,
    fun ⟨h1, h2, h3, h5, h6⟩ ↦ ⟨h1, h2, h3, integrableOn_zero, h5, h6⟩⟩

private lemma algebra_dirac_to_normal {p q lam : ℂ} {dy y f : DiracVec} :
    matCLM symplecticB dy + matCLM (potentialMatrix p q) y = lam • y + f ↔
      dy = matCLM (systemMatrix p q lam) y - matCLM symplecticB f := by
  constructor
  · intro h
    have h0 := congrArg (fun w : DiracVec ↦ w 0) h
    have h1 := congrArg (fun w : DiracVec ↦ w 1) h
    simp [symplecticB, potentialMatrix_eq_of] at h0 h1
    ext i; fin_cases i
    · simp [systemMatrix_eq_of, symplecticB]
      linear_combination -h1
    · simp [systemMatrix_eq_of, symplecticB]
      linear_combination h0
  · intro h
    rw [h]
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        matCLM_apply_zero, matCLM_apply_one, systemMatrix_zero_zero, systemMatrix_zero_one,
        systemMatrix_one_zero, systemMatrix_one_one, symplecticB, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, potentialMatrix_zero_zero_entry,
        potentialMatrix_zero_one_entry, potentialMatrix_one_zero_entry,
        potentialMatrix_one_one_entry, smul_eq_mul]; ring)

private lemma aestronglyMeasurable_systemCLM {p q : ℝ → ℂ} {lam : ℂ} {a b : ℝ}
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume) :
    AEStronglyMeasurable
      (fun t ↦ (matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ)
      (volume.restrict (Icc a b)) := by
  have hp_icc : IntegrableOn p (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hp
  have hq_icc : IntegrableOn q (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hq
  have hsum : (fun t ↦ (matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ) =
      fun t ↦ (p t).re • (matCLM (symplecticB * canonicalPauli2)).restrictScalars ℝ +
        (p t).im • (matCLM (Complex.I • (symplecticB * canonicalPauli2))).restrictScalars ℝ +
        (q t).re • (matCLM (symplecticB * canonicalPauli3)).restrictScalars ℝ +
        (q t).im • (matCLM (Complex.I • (symplecticB * canonicalPauli3))).restrictScalars ℝ -
        (matCLM (lam • symplecticB)).restrictScalars ℝ := by
    ext t v i
    have hp_eq : p t = ((p t).re : ℂ) + ((p t).im : ℂ) * Complex.I :=
      (Complex.re_add_im (p t)).symm
    have hq_eq : q t = ((q t).re : ℂ) + ((q t).im : ℂ) * Complex.I :=
      (Complex.re_add_im (q t)).symm
    fin_cases i
    · simp [systemMatrix_eq_of, symplecticB, canonicalPauli2, canonicalPauli3, Complex.real_smul]
      linear_combination (v 0) * hq_eq - (v 1) * hp_eq
    · simp [systemMatrix_eq_of, symplecticB, canonicalPauli2, canonicalPauli3, Complex.real_smul]
      linear_combination -(v 0) * hp_eq - (v 1) * hq_eq
  rw [hsum]
  have hre_p := Complex.continuous_re.comp_aestronglyMeasurable hp_icc.aestronglyMeasurable
  have him_p := Complex.continuous_im.comp_aestronglyMeasurable hp_icc.aestronglyMeasurable
  have hre_q := Complex.continuous_re.comp_aestronglyMeasurable hq_icc.aestronglyMeasurable
  have him_q := Complex.continuous_im.comp_aestronglyMeasurable hq_icc.aestronglyMeasurable
  exact ((((hre_p.smul_const _).add (him_p.smul_const _)).add
    (hre_q.smul_const _)).add (him_q.smul_const _)).sub aestronglyMeasurable_const

private lemma integrableOn_norm_systemCLM {p q : ℝ → ℂ} {lam : ℂ} {a b : ℝ}
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume) :
    IntegrableOn
      (fun t ↦ ‖(matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ‖)
      (Icc a b) volume := by
  have hp_icc : IntegrableOn p (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hp
  have hq_icc : IntegrableOn q (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hq
  have hdom : IntegrableOn (fun t ↦ ‖p t‖ + ‖q t‖ + ‖lam‖) (Icc a b) volume :=
    (hp_icc.norm.add hq_icc.norm).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine hdom.mono' (aestronglyMeasurable_systemCLM hp hq).norm ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖(matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ‖ ≤
      ‖matCLM (systemMatrix (p t) (q t) lam)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
      ContinuousLinearMap.le_opNorm _ v
  exact hle.trans (norm_matCLM_systemMatrix_le (p t) (q t) lam)

private lemma isCaratheodoryLipschitzOn_dirac {p q : ℝ → ℂ} {lam : ℂ} {f : ℝ → DiracVec}
    {a b : ℝ} (hab : a ≤ b)
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume)
    (hf : IntegrableOn f (Ioo a b) volume) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ matCLM (systemMatrix (p t) (q t) lam) y - matCLM symplecticB (f t)) a b
      (fun t ↦ ‖(matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ‖) := by
  have hf_icc : IntegrableOn f (Icc a b) volume := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hf
  have hg_icc : IntegrableOn (fun t ↦ -matCLM symplecticB (f t)) (Icc a b) volume := by
    have hcomp := ((matCLM (-symplecticB)).restrictScalars ℝ).integrable_comp hf_icc
    have heq : (fun t ↦ ((matCLM (-symplecticB)).restrictScalars ℝ) (f t)) =
        fun t ↦ -matCLM symplecticB (f t) := funext fun t ↦ by rw [matCLM_neg]; rfl
    rwa [heq] at hcomp
  convert ODE.isCaratheodoryLipschitzOn_linear hab (aestronglyMeasurable_systemCLM hp hq)
    (integrableOn_norm_systemCLM hp hq) hg_icc using 2
  ext t y
  simp [sub_eq_add_neg]

private lemma ac_coord (j : Fin 2) {y : ℝ → DiracVec} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ y x j) a b := by
  have hlip : LipschitzOnWith 1 (fun v : DiracVec ↦ v j) univ := by
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub_j : u j - v j = (u - v) j := rfl
    rw [hsub_j]
    refine sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_sq_diracVec]
    fin_cases j
    · change ‖(u - v) 0‖ ^ 2 ≤ _; linarith [sq_nonneg ‖(u - v) 1‖]
    · change ‖(u - v) 1‖ ^ 2 ≤ _; linarith [sq_nonneg ‖(u - v) 0‖]
  exact hlip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hy

private lemma hasDerivAt_coord_of_hasDerivAt {y : ℝ → DiracVec} {dy : DiracVec} {x : ℝ}
    (h : HasDerivAt y dy x) (j : Fin 2) :
    HasDerivAt (fun t ↦ y t j) (dy j) x :=
  (((EuclideanSpace.proj j : DiracVec →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt x h

private lemma ae_differentiableAt_diracVec {y : ℝ → DiracVec} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) :
    ∀ᵐ x ∂volume, x ∈ uIcc a b → DifferentiableAt ℝ y x := by
  have hd0 := (ac_coord 0 hy).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hd1 := (ac_coord 1 hy).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hd0, hd1] with x hx0 hx1 hmem
  have hsum := (((hx0 hmem).hasDerivAt).smul_const (mkVec 1 0)).add
    (((hx1 hmem).hasDerivAt).smul_const (mkVec 0 1))
  have heq : ((fun t : ℝ ↦ y t 0 • mkVec 1 0) + fun t : ℝ ↦ y t 1 • mkVec 0 1) = y := by
    ext t j; fin_cases j <;> simp
  rw [heq] at hsum
  exact hsum.differentiableAt

/-- **Equivalence between inhomogeneous canonical Dirac solutions and Volterra integral equations**
on $[a, b]$ anchored at any $x_0 \in [a, b]$. -/
theorem isInhomDiracSolOn_iff_integral_eq {p q : ℝ → ℂ} {lam : ℂ} {f y : ℝ → DiracVec}
    {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    IsInhomDiracSolOn p q lam f y a b ↔
      a ≤ b ∧ IntegrableOn p (Ioo a b) volume ∧ IntegrableOn q (Ioo a b) volume ∧
        IntegrableOn f (Ioo a b) volume ∧ ContinuousOn y (Icc a b) ∧
        ∀ x ∈ Icc a b, y x = y x₀ +
          ∫ s in x₀..x, (matCLM (systemMatrix (p s) (q s) lam) (y s) -
            matCLM symplecticB (f s)) := by
  constructor
  · rintro ⟨hab, hp, hq, hf, hac, hae⟩
    have hcara := isCaratheodoryLipschitzOn_dirac (lam := lam) hab hp hq hf
    have hy_cont : ContinuousOn y (Icc a b) := by
      simpa [uIcc_of_le hab] using hac.continuousOn
    have hae_diff : ∀ᵐ x ∂volume, x ∈ Ioo a b → DifferentiableAt ℝ y x := by
      filter_upwards [ae_differentiableAt_diracVec hac] with x hx hx_ioo
      exact hx (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx_ioo)
    have hae_ioo := (ae_restrict_iff' measurableSet_Ioo).mp hae
    have hae_hasDeriv : ∀ᵐ s ∂volume, s ∈ Icc a b →
        HasDerivAt y (matCLM (systemMatrix (p s) (q s) lam) (y s) -
          matCLM symplecticB (f s)) s := by
      have hends : ∀ᵐ s ∂volume, s ≠ a ∧ s ≠ b :=
        (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ a).and
          (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ b)
      filter_upwards [hae_diff, hae_ioo, hends] with s hds hsys hne hs_icc
      have hs_ioo : s ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hs_icc.1 hne.1.symm, lt_of_le_of_ne hs_icc.2 hne.2⟩
      have hnorm_eq := algebra_dirac_to_normal.mp (hsys hs_ioo)
      rw [← hnorm_eq]
      exact (hds hs_ioo).hasDerivAt
    refine ⟨hab, hp, hq, hf, hy_cont, fun x hx ↦ ?_⟩
    rcases le_total x₀ x with hx₀x | hxx₀
    · have hsub : uIcc x₀ x ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
      have hac_sub := hac.mono hsub
      have hder_sub : ∀ᵐ s, s ∈ uIoc x₀ x →
          HasDerivAt y (matCLM (systemMatrix (p s) (q s) lam) (y s) -
            matCLM symplecticB (f s)) s := by
        filter_upwards [hae_hasDeriv] with s hs hmem
        exact hs ⟨hx₀.1.trans (by rwa [uIoc_of_le hx₀x] at hmem : s ∈ Ioc x₀ x).1.le,
          (by rwa [uIoc_of_le hx₀x] at hmem : s ∈ Ioc x₀ x).2.trans hx.2⟩
      have hint := hac_sub.integral_eq_sub_of_ae_hasDerivAt hder_sub
      rw [hint, add_sub_cancel]
    · have hsub : uIcc x x₀ ⊆ uIcc a b :=
        uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
      have hac_sub := hac.mono hsub
      have hder_sub : ∀ᵐ s, s ∈ uIoc x x₀ →
          HasDerivAt y (matCLM (systemMatrix (p s) (q s) lam) (y s) -
            matCLM symplecticB (f s)) s := by
        filter_upwards [hae_hasDeriv] with s hs hmem
        exact hs ⟨hx.1.trans (by rwa [uIoc_of_le hxx₀] at hmem : s ∈ Ioc x x₀).1.le,
          (by rwa [uIoc_of_le hxx₀] at hmem : s ∈ Ioc x x₀).2.trans hx₀.2⟩
      have hint := hac_sub.integral_eq_sub_of_ae_hasDerivAt hder_sub
      rw [intervalIntegral.integral_symm, hint]
      abel
  · rintro ⟨hab, hp, hq, hf, hy_cont, hint_eq⟩
    have hcara := isCaratheodoryLipschitzOn_dirac (lam := lam) hab hp hq hf
    have hrhs_int := hcara.integrableOn_comp hy_cont
    have hint_from_a : ∀ x ∈ Icc a b, y x = y a +
        ∫ s in a..x, (matCLM (systemMatrix (p s) (q s) lam) (y s) -
          matCLM symplecticB (f s)) := by
      intro x hx
      have hxa := hint_eq a (left_mem_Icc.mpr hab)
      have hxx := hint_eq x hx
      have hint1 : IntervalIntegrable
          (fun s ↦ matCLM (systemMatrix (p s) (q s) lam) (y s) - matCLM symplecticB (f s))
          volume x₀ a :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx₀.1).mpr
          (hrhs_int.mono_set (Icc_subset_Icc_right hx₀.2))).symm
      have hint2 : IntervalIntegrable
          (fun s ↦ matCLM (systemMatrix (p s) (q s) lam) (y s) - matCLM symplecticB (f s))
          volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hrhs_int.mono_set (Icc_subset_Icc_right hx.2))
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [hxx, hxa, add_assoc, hadj]
    obtain ⟨hac, hae_der⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hab hrhs_int).mpr hint_from_a
    refine ⟨hab, hp, hq, hf, hac, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hae_icc := (ae_restrict_iff' measurableSet_Icc).mp hae_der
    filter_upwards [hae_icc] with x hx hx_ioo
    have hd := (hx (Ioo_subset_Icc_self hx_ioo)).deriv
    exact algebra_dirac_to_normal.mpr hd

/-- **Equivalence between homogeneous canonical Dirac solutions and Volterra integral equations**
$y(x) = y(x_0) + \int_{x_0}^x A(s, \lambda) y(s)\,\mathrm{d}s$ on $[a, b]$. -/
theorem isDiracSolOn_iff_integral_eq {p q : ℝ → ℂ} {lam : ℂ} {y : ℝ → DiracVec}
    {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    IsDiracSolOn p q lam y a b ↔
      a ≤ b ∧ IntegrableOn p (Ioo a b) volume ∧ IntegrableOn q (Ioo a b) volume ∧
        ContinuousOn y (Icc a b) ∧
        ∀ x ∈ Icc a b, y x = y x₀ + ∫ s in x₀..x, matCLM (systemMatrix (p s) (q s) lam) (y s) := by
  rw [isDiracSolOn_iff_inhom, isInhomDiracSolOn_iff_integral_eq hx₀]
  simp only [Pi.zero_apply, map_zero, sub_zero]
  exact ⟨fun ⟨h1, h2, h3, _, h5, h6⟩ ↦ ⟨h1, h2, h3, h5, h6⟩,
    fun ⟨h1, h2, h3, h5, h6⟩ ↦ ⟨h1, h2, h3, integrableOn_zero, h5, h6⟩⟩

/-- **Global forward Cauchy existence and uniqueness** for the inhomogeneous canonical Dirac system
$B y' + \Omega y = \lambda y + f$ on $[a, b]$ with initial value $y(a) = y_0$. -/
theorem existsUnique_forward_isInhomDiracSolOn {p q : ℝ → ℂ} {lam : ℂ} {f : ℝ → DiracVec}
    {a b : ℝ} (hab : a ≤ b)
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume)
    (hf : IntegrableOn f (Ioo a b) volume) (y₀ : DiracVec) :
    ∃ y : ℝ → DiracVec, IsInhomDiracSolOn p q lam f y a b ∧ y a = y₀ ∧
      ∀ z : ℝ → DiracVec, IsInhomDiracSolOn p q lam f z a b → z a = y₀ → EqOn z y (Icc a b) := by
  have hcara := isCaratheodoryLipschitzOn_dirac (lam := lam) hab hp hq hf
  let y := hcara.forwardSol y₀
  have hy_init : y a = y₀ := hcara.forwardSol_initial y₀
  have hy_sol : IsInhomDiracSolOn p q lam f y a b := by
    rw [isInhomDiracSolOn_iff_integral_eq (left_mem_Icc.mpr hab)]
    refine ⟨hab, hp, hq, hf, hcara.continuousOn_forwardSol y₀, fun x hx ↦ ?_⟩
    rw [hy_init]
    exact hcara.forwardSol_eq_add_intervalIntegral y₀ x hx
  refine ⟨y, hy_sol, hy_init, fun z hz hza ↦ ?_⟩
  obtain ⟨-, -, -, -, hz_cont, hz_int⟩ :=
    (isInhomDiracSolOn_iff_integral_eq (left_mem_Icc.mpr hab)).mp hz
  exact hcara.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont fun x hx ↦ by
    rw [← hza]; exact hz_int x hx

/-- **Global forward Cauchy existence and uniqueness** for the homogeneous canonical Dirac system
$B y' + \Omega y = \lambda y$ on $[a, b]$ with initial value $y(a) = y_0$. -/
theorem existsUnique_forward_isDiracSolOn {p q : ℝ → ℂ} {lam : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume)
    (y₀ : DiracVec) :
    ∃ y : ℝ → DiracVec, IsDiracSolOn p q lam y a b ∧ y a = y₀ ∧
      ∀ z : ℝ → DiracVec, IsDiracSolOn p q lam z a b → z a = y₀ → EqOn z y (Icc a b) :=
  existsUnique_forward_isInhomDiracSolOn hab hp hq integrableOn_zero y₀

/-- **Global backward Cauchy existence and uniqueness** for the homogeneous canonical Dirac system
$B y' + \Omega y = \lambda y$ on $[a, b]$ with terminal value $y(b) = y_b$. -/
theorem existsUnique_backward_isDiracSolOn {p q : ℝ → ℂ} {lam : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume)
    (y_b : DiracVec) :
    ∃ y : ℝ → DiracVec, IsDiracSolOn p q lam y a b ∧ y b = y_b ∧
      ∀ z : ℝ → DiracVec, IsDiracSolOn p q lam z a b → z b = y_b → EqOn z y (Icc a b) := by
  have hcara : ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ matCLM (systemMatrix (p t) (q t) lam) y) a b
      (fun t ↦ ‖(matCLM (systemMatrix (p t) (q t) lam)).restrictScalars ℝ‖) := by
    simpa only [add_zero, ContinuousLinearMap.coe_restrictScalars'] using
      ODE.isCaratheodoryLipschitzOn_linear hab (aestronglyMeasurable_systemCLM hp hq)
        (integrableOn_norm_systemCLM hp hq) integrableOn_zero
  let y := hcara.backwardSol y_b
  have hy_term : y b = y_b := hcara.backwardSol_terminal y_b
  have hy_sol : IsDiracSolOn p q lam y a b := by
    rw [isDiracSolOn_iff_integral_eq (right_mem_Icc.mpr hab)]
    refine ⟨hab, hp, hq, hcara.continuousOn_backwardSol y_b, fun x hx ↦ ?_⟩
    rw [hy_term, intervalIntegral.integral_symm x b, ← sub_eq_add_neg]
    exact hcara.backwardSol_eq_sub_intervalIntegral y_b x hx
  refine ⟨y, hy_sol, hy_term, fun z hz hzb ↦ ?_⟩
  obtain ⟨-, -, -, hz_cont, hz_int⟩ :=
    (isDiracSolOn_iff_integral_eq (right_mem_Icc.mpr hab)).mp hz
  exact hcara.eqOn_backwardSol_of_eq_sub_intervalIntegral hz_cont fun x hx ↦ by
    rw [← hzb, hz_int x hx, intervalIntegral.integral_symm x b]
    abel

/-! ### 5. Bilinear Wronskian Variation and Sesquilinear Green–Lagrange Identity -/

/-- Symplectic bilinear Wronskian $W(u, v) = u_0 v_1 - u_1 v_0$ of two spinors. -/
def wronskian (u v : DiracVec) : ℂ :=
  u 0 * v 1 - u 1 * v 0

@[simp, grind =]
theorem wronskian_apply (u v : DiracVec) :
    wronskian u v = u 0 * v 1 - u 1 * v 0 := by rfl

private lemma ac_complex_mul {f g : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ f x * g x) a b := by
  have hre_lip : LipschitzOnWith 1 Complex.re univ :=
    LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm (z - w)
  have him_lip : LipschitzOnWith 1 Complex.im univ :=
    LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
      exact Complex.abs_im_le_norm (z - w)
  have hofReal_lip : LipschitzOnWith 1 (fun r : ℝ ↦ (r : ℂ)) univ :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
  have hmul_re : AbsolutelyContinuousOnInterval (fun x ↦ (f x * g x).re) a b := by
    have heq : (fun x ↦ (f x * g x).re) =
        fun x ↦ (f x).re * (g x).re - (f x).im * (g x).im :=
      funext fun x ↦ Complex.mul_re (f x) (g x)
    rw [heq]
    exact ((hre_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hf).mul
      (hre_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hg)).sub
      ((him_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hf).mul
        (him_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hg))
  have hmul_im : AbsolutelyContinuousOnInterval (fun x ↦ (f x * g x).im) a b := by
    have heq : (fun x ↦ (f x * g x).im) =
        fun x ↦ (f x).re * (g x).im + (f x).im * (g x).re :=
      funext fun x ↦ Complex.mul_im (f x) (g x)
    rw [heq]
    exact ((hre_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hf).mul
      (him_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hg)).add
      ((him_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hf).mul
        (hre_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hg))
  have hI_lip : LipschitzOnWith 1 (fun z : ℂ ↦ z * Complex.I) univ :=
    LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul,
        Complex.norm_I, mul_one]
  have hsum := (hofReal_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hmul_re).add
    (hI_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
      (hofReal_lip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hmul_im))
  exact hsum.congr fun x _ ↦ by
    simp only [Pi.add_apply, Function.comp_apply]
    exact Complex.re_add_im (f x * g x)

private lemma ac_complex_star {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ star (f x)) a b := by
  have hlip : LipschitzOnWith 1 (star : ℂ → ℂ) univ :=
    LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← star_sub, norm_star]
  exact hlip.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hf

/-- **Bilinear Wronskian variation identity**: if $y_1, y_2$ solve the canonical Dirac system on
$[a, b]$ with spectral parameters $\lambda_1, \lambda_2$, then for all $c, d \in [a, b]$,
$W(y_1(d), y_2(d)) - W(y_1(c), y_2(c)) = (\lambda_2 - \lambda_1) \int_c^d (y_{1,0} y_{2,0} +
y_{1,1} y_{2,1})$. -/
theorem wronskian_sub_eq_integral {p q : ℝ → ℂ} {lam₁ lam₂ : ℂ} {y₁ y₂ : ℝ → DiracVec}
    {a b c d : ℝ} (h₁ : IsDiracSolOn p q lam₁ y₁ a b) (h₂ : IsDiracSolOn p q lam₂ y₂ a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    wronskian (y₁ d) (y₂ d) - wronskian (y₁ c) (y₂ c) =
      (lam₂ - lam₁) * ∫ x in c..d, (y₁ x 0 * y₂ x 0 + y₁ x 1 * y₂ x 1) := by
  obtain ⟨hab, -, -, hac₁, hae₁⟩ := isDiracSolOn_iff p q lam₁ y₁ a b |>.mp h₁
  obtain ⟨-, -, -, hac₂, hae₂⟩ := isDiracSolOn_iff p q lam₂ y₂ a b |>.mp h₂
  have hacW : AbsolutelyContinuousOnInterval (fun x ↦ wronskian (y₁ x) (y₂ x)) a b :=
    (ac_complex_mul (ac_coord 0 hac₁) (ac_coord 1 hac₂)).sub
      (ac_complex_mul (ac_coord 1 hac₁) (ac_coord 0 hac₂))
  have hae_diff₁ := ae_differentiableAt_diracVec hac₁
  have hae_diff₂ := ae_differentiableAt_diracVec hac₂
  have hae₁_ioo := (ae_restrict_iff' measurableSet_Ioo).mp hae₁
  have hae₂_ioo := (ae_restrict_iff' measurableSet_Ioo).mp hae₂
  have hends : ∀ᵐ s ∂volume, s ≠ a ∧ s ≠ b :=
    (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ a).and
      (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ b)
  have hae_derW : ∀ᵐ x ∂volume, x ∈ Icc a b →
      HasDerivAt (fun t ↦ wronskian (y₁ t) (y₂ t))
        ((lam₂ - lam₁) * (y₁ x 0 * y₂ x 0 + y₁ x 1 * y₂ x 1)) x := by
    filter_upwards [hae_diff₁, hae_diff₂, hae₁_ioo, hae₂_ioo, hends] with
      x hd1 hd2 heq1 heq2 hne hx_icc
    have hx_ioo : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hx_icc.1 hne.1.symm, lt_of_le_of_ne hx_icc.2 hne.2⟩
    have hx_uicc : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact hx_icc
    have hy1_der := (hd1 hx_uicc).hasDerivAt
    have hy2_der := (hd2 hx_uicc).hasDerivAt
    have hsys1 : matCLM symplecticB (deriv y₁ x) +
        matCLM (potentialMatrix (p x) (q x)) (y₁ x) = lam₁ • y₁ x + 0 := by
      rw [add_zero]; exact heq1 hx_ioo
    have hsys2 : matCLM symplecticB (deriv y₂ x) +
        matCLM (potentialMatrix (p x) (q x)) (y₂ x) = lam₂ • y₂ x + 0 := by
      rw [add_zero]; exact heq2 hx_ioo
    have hn1 := algebra_dirac_to_normal.mp hsys1
    have hn2 := algebra_dirac_to_normal.mp hsys2
    simp only [map_zero, sub_zero] at hn1 hn2
    have h10 := hasDerivAt_coord_of_hasDerivAt (hn1 ▸ hy1_der) 0
    have h11 := hasDerivAt_coord_of_hasDerivAt (hn1 ▸ hy1_der) 1
    have h20 := hasDerivAt_coord_of_hasDerivAt (hn2 ▸ hy2_der) 0
    have h21 := hasDerivAt_coord_of_hasDerivAt (hn2 ▸ hy2_der) 1
    have hprod := (h10.mul h21).sub (h11.mul h20)
    have hfn : (((fun t ↦ y₁ t 0) * fun t ↦ y₂ t 1) -
        (fun t ↦ y₁ t 1) * fun t ↦ y₂ t 0) = fun t ↦ wronskian (y₁ t) (y₂ t) := rfl
    rw [hfn] at hprod
    have hder_eq : (lam₂ - lam₁) * (y₁ x 0 * y₂ x 0 + y₁ x 1 * y₂ x 1) =
        matCLM (systemMatrix (p x) (q x) lam₁) (y₁ x) 0 * y₂ x 1 +
          y₁ x 0 * matCLM (systemMatrix (p x) (q x) lam₂) (y₂ x) 1 -
          (matCLM (systemMatrix (p x) (q x) lam₁) (y₁ x) 1 * y₂ x 0 +
            y₁ x 1 * matCLM (systemMatrix (p x) (q x) lam₂) (y₂ x) 0) := by
      simp only [matCLM_apply_zero, matCLM_apply_one, systemMatrix_zero_zero,
        systemMatrix_zero_one, systemMatrix_one_zero, systemMatrix_one_one]
      ring
    rw [hder_eq]
    exact hprod
  rcases le_total c d with hcd | hdc
  · have hsub : uIcc c d ⊆ uIcc a b :=
      uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    have hint := (hacW.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [hae_derW] with x hx hmem
      exact hx ⟨hc.1.trans (by rwa [uIoc_of_le hcd] at hmem : x ∈ Ioc c d).1.le,
        (by rwa [uIoc_of_le hcd] at hmem : x ∈ Ioc c d).2.trans hd.2⟩)
    rw [← hint, intervalIntegral.integral_const_mul]
  · have hsub : uIcc d c ⊆ uIcc a b :=
      uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    have hint := (hacW.mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [hae_derW] with x hx hmem
      exact hx ⟨hd.1.trans (by rwa [uIoc_of_le hdc] at hmem : x ∈ Ioc d c).1.le,
        (by rwa [uIoc_of_le hdc] at hmem : x ∈ Ioc d c).2.trans hc.2⟩)
    rw [intervalIntegral.integral_symm, mul_neg, ← intervalIntegral.integral_const_mul, hint]
    ring

/-- **Constancy of the Wronskian**: any two solutions of the canonical Dirac system on $[a, b]$
at the same spectral parameter $\lambda$ have constant Wronskian on $[a, b]$. -/
theorem wronskian_const_of_isDiracSolOn {p q : ℝ → ℂ} {lam : ℂ} {y₁ y₂ : ℝ → DiracVec}
    {a b c d : ℝ} (h₁ : IsDiracSolOn p q lam y₁ a b) (h₂ : IsDiracSolOn p q lam y₂ a b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    wronskian (y₁ d) (y₂ d) = wronskian (y₁ c) (y₂ c) := by
  have h := wronskian_sub_eq_integral h₁ h₂ hc hd
  rw [sub_self, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Sesquilinear Lagrange boundary bracket $[u, v] = u_1 \overline{v_0} - u_0 \overline{v_1}$. -/
def lagrangeBracket (u v : DiracVec) : ℂ :=
  u 1 * star (v 0) - u 0 * star (v 1)

@[simp, grind =]
theorem lagrangeBracket_apply (u v : DiracVec) :
    lagrangeBracket u v = u 1 * star (v 0) - u 0 * star (v 1) := by rfl

/-- Vanishing of the Lagrange bracket under a real separated boundary condition
$u_0 \cos\gamma + u_1 \sin\gamma = 0$, $v_0 \cos\gamma + v_1 \sin\gamma = 0$ ($\gamma \in
\mathbb{R}$). -/
theorem lagrangeBracket_eq_zero_of_real_bc {γ : ℝ} {u v : DiracVec}
    (hu : boundaryLinearForm (γ : ℂ) u = 0) (hv : boundaryLinearForm (γ : ℂ) v = 0) :
    lagrangeBracket u v = 0 := by
  simp only [boundaryLinearForm_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hu hv
  have hv_star := congrArg star hv
  simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, map_zero] at hv_star
  have hcs : ((Real.cos γ : ℂ) ^ 2 + (Real.sin γ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq γ
  dsimp [lagrangeBracket]
  calc u 1 * (starRingEnd ℂ) (v 0) - u 0 * (starRingEnd ℂ) (v 1)
      = (u 1 * (starRingEnd ℂ) (v 0) - u 0 * (starRingEnd ℂ) (v 1)) *
          ((Real.cos γ : ℂ) ^ 2 + (Real.sin γ : ℂ) ^ 2) := by rw [hcs, mul_one]
    _ = 0 := by
        linear_combination (u 1 * (Real.cos γ : ℂ) - u 0 * (Real.sin γ : ℂ)) * hv_star +
          ((starRingEnd ℂ) (v 0) * (Real.sin γ : ℂ) -
            (starRingEnd ℂ) (v 1) * (Real.cos γ : ℂ)) * hu

/-- **Sesquilinear Green–Lagrange identity** on $[a, b]$ ($a \le b$) for real-valued potentials
$p, q \in L^1(a, b)$ and absolutely continuous spinors $u, v$:
$\int_a^b \langle v(x), (\ell u)(x) \rangle_{\mathbb{C}}\,\mathrm{d}x -
 \int_a^b \langle (\ell v)(x), u(x) \rangle_{\mathbb{C}}\,\mathrm{d}x =
 [u(b), v(b)] - [u(a), v(a)]$. -/
theorem green_lagrange_identity {p q : ℝ → ℂ} {u v : ℝ → DiracVec} {a b : ℝ}
    (hab : a ≤ b) (hp : IntegrableOn p (Ioo a b) volume) (hq : IntegrableOn q (Ioo a b) volume)
    (hp_real : ∀ᵐ x ∂volume.restrict (Ioo a b), star (p x) = p x)
    (hq_real : ∀ᵐ x ∂volume.restrict (Ioo a b), star (q x) = q x)
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b) :
    (∫ x in a..b, ⟪v x, diracExpr p q u x⟫_ℂ) -
        (∫ x in a..b, ⟪diracExpr p q v x, u x⟫_ℂ) =
      lagrangeBracket (u b) (v b) - lagrangeBracket (u a) (v a) := by
  have hacL : AbsolutelyContinuousOnInterval (fun x ↦ lagrangeBracket (u x) (v x)) a b :=
    (ac_complex_mul (ac_coord 1 hu) (ac_complex_star (ac_coord 0 hv))).sub
      (ac_complex_mul (ac_coord 0 hu) (ac_complex_star (ac_coord 1 hv)))
  have hae_du := ae_differentiableAt_diracVec hu
  have hae_dv := ae_differentiableAt_diracVec hv
  have hp_ioo := (ae_restrict_iff' measurableSet_Ioo).mp hp_real
  have hq_ioo := (ae_restrict_iff' measurableSet_Ioo).mp hq_real
  have hends : ∀ᵐ s ∂volume, s ≠ a ∧ s ≠ b :=
    (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ a).and
      (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ b)
  have hae_derL : ∀ᵐ x ∂volume, x ∈ uIoc a b →
      HasDerivAt (fun t ↦ lagrangeBracket (u t) (v t))
        (⟪v x, diracExpr p q u x⟫_ℂ - ⟪diracExpr p q v x, u x⟫_ℂ) x := by
    filter_upwards [hae_du, hae_dv, hp_ioo, hq_ioo, hends] with
      x hdu hdv hpx hqx hne hx_u
    have hx_ioc : x ∈ Ioc a b := by rwa [uIoc_of_le hab] at hx_u
    have hx_ioo : x ∈ Ioo a b := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hne.2⟩
    have hx_uicc : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx_ioo
    have hu_der := (hdu hx_uicc).hasDerivAt
    have hv_der := (hdv hx_uicc).hasDerivAt
    have hu0 := hasDerivAt_coord_of_hasDerivAt hu_der 0
    have hu1 := hasDerivAt_coord_of_hasDerivAt hu_der 1
    have hv0_star : HasDerivAt (fun t ↦ star (v t 0)) (star (deriv v x 0)) x :=
      ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_coord_of_hasDerivAt hv_der 0)
    have hv1_star : HasDerivAt (fun t ↦ star (v t 1)) (star (deriv v x 1)) x :=
      ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_coord_of_hasDerivAt hv_der 1)
    have hprod := (hu1.mul hv0_star).sub (hu0.mul hv1_star)
    have hfn : (((fun t ↦ u t 1) * fun t ↦ star (v t 0)) -
        (fun t ↦ u t 0) * fun t ↦ star (v t 1)) = fun t ↦ lagrangeBracket (u t) (v t) := rfl
    rw [hfn] at hprod
    have hpx' : (starRingEnd ℂ) (p x) = p x := hpx hx_ioo
    have hqx' : (starRingEnd ℂ) (q x) = q x := hqx hx_ioo
    have hder_eq : ⟪v x, diracExpr p q u x⟫_ℂ - ⟪diracExpr p q v x, u x⟫_ℂ =
        deriv u x 1 * star (v x 0) + u x 1 * star (deriv v x 0) -
          (deriv u x 0 * star (v x 1) + u x 0 * star (deriv v x 1)) := by
      simp only [diracExpr, inner_diracVec, PiLp.add_apply, matCLM_apply_zero, matCLM_apply_one,
        symplecticB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        potentialMatrix_zero_zero_entry, potentialMatrix_zero_one_entry,
        potentialMatrix_one_zero_entry, potentialMatrix_one_one_entry,
        Complex.star_def, map_add, map_mul, map_neg, map_zero, map_one, hpx', hqx']
      ring
    rw [hder_eq]
    exact hprod
  have hint := hacL.integral_eq_sub_of_ae_hasDerivAt hae_derL
  -- Split the interval integral of the difference into the difference of integrals
  have hu_cont : ContinuousOn u (Icc a b) := by simpa [uIcc_of_le hab] using hu.continuousOn
  have hv_cont : ContinuousOn v (Icc a b) := by simpa [uIcc_of_le hab] using hv.continuousOn
  have hdu_int : IntegrableOn (deriv u) (Ioc a b) volume := hu.integrableOn_deriv_Ioc
  have hdv_int : IntegrableOn (deriv v) (Ioc a b) volume := hv.integrableOn_deriv_Ioc
  have hint_expr : ∀ {w z : ℝ → DiracVec},
      ContinuousOn w (Icc a b) → IntegrableOn (deriv w) (Ioc a b) volume →
      ContinuousOn z (Icc a b) →
      IntervalIntegrable (fun x ↦ ⟪z x, diracExpr p q w x⟫_ℂ) volume a b := by
    intro w z hw hdw hz
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    have hp_ioc : IntegrableOn p (Ioc a b) volume := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hp
    have hq_ioc : IntegrableOn q (Ioc a b) volume := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hq
    have hdirac_int : IntegrableOn (diracExpr p q w) (Ioc a b) volume := by
      have hb1 : IntegrableOn (fun x ↦ matCLM symplecticB (deriv w x)) (Ioc a b) volume :=
        ((matCLM symplecticB).restrictScalars ℝ).integrable_comp hdw
      have hb2 : IntegrableOn (fun x ↦ matCLM (potentialMatrix (p x) (q x)) (w x))
          (Ioc a b) volume := by
        have hsum : (fun x ↦ matCLM (potentialMatrix (p x) (q x)) (w x)) =
            fun x ↦ p x • matCLM canonicalPauli2 (w x) + q x • matCLM canonicalPauli3 (w x) := by
          ext x i; fin_cases i <;>
            (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
              matCLM_apply_zero, matCLM_apply_one, potentialMatrix_zero_zero_entry,
              potentialMatrix_zero_one_entry, potentialMatrix_one_zero_entry,
              potentialMatrix_one_one_entry, canonicalPauli2, canonicalPauli3,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring)
        rw [hsum]
        have hsmul_int : ∀ {r : ℝ → ℂ} (M : Matrix (Fin 2) (Fin 2) ℂ),
            IntegrableOn r (Ioc a b) volume →
            IntegrableOn (fun x ↦ r x • matCLM M (w x)) (Ioc a b) volume := by
          intro r M hr
          refine (hr.norm.mul_const (‖matCLM M‖ * max Mw 0)).mono'
            (hr.aestronglyMeasurable.smul
              (((matCLM M).continuous.comp_continuousOn hw).aestronglyMeasurable
                measurableSet_Icc |>.mono_set Ioc_subset_Icc_self)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left
                ((hMw x (Ioc_subset_Icc_self hx)).trans (le_max_left Mw 0)) (norm_nonneg _)))
            (norm_nonneg _)
        exact (hsmul_int canonicalPauli2 hp_ioc).add (hsmul_int canonicalPauli3 hq_ioc)
      exact hb1.add hb2
    have hz0 : AEStronglyMeasurable (fun x ↦ star (z x 0)) (volume.restrict (Ioc a b)) :=
      (((continuous_star.comp
        ((EuclideanSpace.proj 0 : DiracVec →L[ℂ] ℂ).continuous)).comp_continuousOn
        hz).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    have hz1 : AEStronglyMeasurable (fun x ↦ star (z x 1)) (volume.restrict (Ioc a b)) :=
      (((continuous_star.comp
        ((EuclideanSpace.proj 1 : DiracVec →L[ℂ] ℂ).continuous)).comp_continuousOn
        hz).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    have hd0 : AEStronglyMeasurable (fun x ↦ diracExpr p q w x 0) (volume.restrict (Ioc a b)) :=
      (((EuclideanSpace.proj 0 : DiracVec →L[ℂ] ℂ).restrictScalars ℝ).continuous
        |>.comp_aestronglyMeasurable hdirac_int.aestronglyMeasurable)
    have hd1 : AEStronglyMeasurable (fun x ↦ diracExpr p q w x 1) (volume.restrict (Ioc a b)) :=
      (((EuclideanSpace.proj 1 : DiracVec →L[ℂ] ℂ).restrictScalars ℝ).continuous
        |>.comp_aestronglyMeasurable hdirac_int.aestronglyMeasurable)
    have hmeas_in : AEStronglyMeasurable (fun x ↦ ⟪z x, diracExpr p q w x⟫_ℂ)
        (volume.restrict (Ioc a b)) := by
      have heq : (fun x ↦ ⟪z x, diracExpr p q w x⟫_ℂ) =
          fun x ↦ star (z x 0) * diracExpr p q w x 0 + star (z x 1) * diracExpr p q w x 1 :=
        funext fun x ↦ inner_diracVec _ _
      rw [heq]
      exact (hz0.mul hd0).add (hz1.mul hd1)
    refine (hdirac_int.norm.const_mul (max Mz 0)).mono' hmeas_in ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    calc ‖⟪z x, diracExpr p q w x⟫_ℂ‖ ≤ ‖z x‖ * ‖diracExpr p q w x‖ := norm_inner_le_norm _ _
      _ ≤ max Mz 0 * ‖diracExpr p q w x‖ :=
          mul_le_mul_of_nonneg_right
            ((hMz x (Ioc_subset_Icc_self hx)).trans (le_max_left Mz 0)) (norm_nonneg _)
      _ = max Mz 0 * ‖diracExpr p q w x‖ := rfl
  have hi1 := hint_expr hu_cont hdu_int hv_cont
  have hi2_raw := hint_expr hv_cont hdv_int hu_cont
  have hi2 : IntervalIntegrable (fun x ↦ ⟪diracExpr p q v x, u x⟫_ℂ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hi2_raw ⊢
    have hcomp := Complex.conjCLE.toContinuousLinearMap.integrable_comp hi2_raw
    have heq : (fun x ↦ Complex.conjCLE.toContinuousLinearMap ⟪u x, diracExpr p q v x⟫_ℂ) =
        fun x ↦ ⟪diracExpr p q v x, u x⟫_ℂ :=
      funext fun x ↦ inner_conj_symm _ _
    rwa [heq] at hcomp
  rw [← intervalIntegral.integral_sub hi1 hi2, hint]

end DiracSystem

end
