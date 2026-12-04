module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Mertens–Hadamard Trigonometric Kernel and Higher-Rank Unitary Matrix Lifts

This module formalizes the classical Mertens–Hadamard–de la Vallée Poussin trigonometric kernel
identity
$$3 + 4 \cos \theta + \cos(2 \theta) = 2 (1 + \cos \theta)^2 \ge 0,$$
its sharp extremal coefficient characterizations, complex unit-phase representations, and
higher-rank matrix lifts to arbitrary finite-dimensional matrix algebras $M_\iota(\mathbb{C})$
and self-Rankin Kronecker conjugate algebras $M_{\iota \times \iota}(\mathbb{C})$.

## Mathematical overview

1. **Scalar kernel and extremal sharpness**: exact Fejér cosine-square factorization, global
   nonnegativity, upper bound $8$, symmetry, $2\pi$-periodicity, vanishing locus $\cos \theta = -1$,
   and necessary-and-sufficient extremal bounds $|c| \le 4$ for $3 + c \cos \theta + \cos(2\theta)
   \ge 0$ and $c \ge 3$ for $c + 4 \cos \theta + \cos(2\theta) \ge 0$.
2. **Diagonal Satake and general unitary matrix trace bounds**: unitarity and power laws for
   diagonal Satake matrices $\mathrm{diag}(e^{i \phi_j})_{j \in \iota}$, arbitrary-rank Satake
   eigenphase sums, twisted squared-trace norm identities, and the dimension-general power-trace
   bound $\|\mathrm{Tr}(U^m)\| \le |\iota|$ for any unitary matrix $U^* U = I_\iota$.
3. **Self-Rankin Kronecker arrays and higher-rank witnesses**: unitarity preservation, power
   commutation, and exact trace identity $\mathrm{Tr}((A \otimes \overline{A})^m) =
   \|\mathrm{Tr}(A^m)\|^2$ for the self-Rankin Kronecker conjugate matrix $A \otimes \overline{A}$,
   weighted Gram-array Mertens–Hadamard positivity, and explicit rank-$2$ and non-diagonal rank-$3$
   unitary witnesses.

## Main declarations

- `NumberTheory.LFunctions.mertensKernel`, `NumberTheory.LFunctions.fejerCosSq`,
  `NumberTheory.LFunctions.mertensKernel_eq_fejerCosSq`,
  `NumberTheory.LFunctions.mertensKernel_nonneg`,
  `NumberTheory.LFunctions.mertensKernel_eq_zero_iff`.
- `NumberTheory.LFunctions.generalCosKernel`,
  `NumberTheory.LFunctions.forall_generalCosKernel_three_one_nonneg_iff`,
  `NumberTheory.LFunctions.forall_generalCosKernel_four_one_nonneg_iff`.
- `NumberTheory.LFunctions.diagonalUnitary`,
  `NumberTheory.LFunctions.re_trace_diagonalUnitary_mertens_eq`,
  `NumberTheory.LFunctions.twisted_trace_norm_sq_three_four_one_eq`,
  `NumberTheory.LFunctions.norm_trace_pow_le_card_of_unitary`.
- `NumberTheory.LFunctions.selfRankinKronecker`,
  `NumberTheory.LFunctions.selfRankinKronecker_conjTranspose_mul_self`,
  `NumberTheory.LFunctions.trace_selfRankinKronecker_pow_eq_norm_sq`,
  `NumberTheory.LFunctions.re_selfRankinKronecker_gram_mertens_nonneg`.
- `NumberTheory.LFunctions.satakeFlipUnitaryFin2`,
  `NumberTheory.LFunctions.cyclicShiftUnitaryFin3`.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate Kronecker Matrix

namespace NumberTheory.LFunctions

/-! ### 1. The Scalar Mertens–Hadamard Trigonometric Kernel and Extremal Sharpness -/

/-- The classical Mertens–Hadamard trigonometric kernel
`K(θ) = 3 + 4 * cos θ + cos (2 * θ)`. -/
noncomputable def mertensKernel (θ : ℝ) : ℝ :=
  3 + 4 * Real.cos θ + Real.cos (2 * θ)

/-- The Fejér cosine-square kernel `Q(θ) = 2 * (1 + cos θ) ^ 2`. -/
noncomputable def fejerCosSq (θ : ℝ) : ℝ :=
  2 * (1 + Real.cos θ) ^ 2

/-- **Fejér square factorization**: `3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ) ^ 2`
for every real angle `θ`. -/
theorem mertensKernel_eq_fejerCosSq (θ : ℝ) :
    mertensKernel θ = fejerCosSq θ := by
  dsimp only [mertensKernel, fejerCosSq]
  rw [Real.cos_two_mul]
  ring

/-- Global nonnegativity of the Mertens–Hadamard trigonometric kernel:
`0 ≤ 3 + 4 * cos θ + cos (2 * θ)` for all `θ : ℝ`. -/
theorem mertensKernel_nonneg (θ : ℝ) :
    0 ≤ mertensKernel θ := by
  rw [mertensKernel_eq_fejerCosSq, fejerCosSq]
  positivity

/-- Sharp upper bound `mertensKernel θ ≤ 8` for every `θ : ℝ`. -/
theorem mertensKernel_le_eight (θ : ℝ) :
    mertensKernel θ ≤ 8 := by
  rw [mertensKernel_eq_fejerCosSq, fejerCosSq]
  have hlo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hhi : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsq : (1 + Real.cos θ) ^ 2 ≤ 2 ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- At `θ = 0`, `mertensKernel 0 = 8`. -/
@[scoped simp]
theorem mertensKernel_zero :
    mertensKernel 0 = 8 := by
  dsimp only [mertensKernel]
  rw [mul_zero, Real.cos_zero]
  norm_num

/-- At `θ = π`, `mertensKernel π = 0`, witnessing sharpness of `0 ≤ mertensKernel θ`. -/
@[scoped simp]
theorem mertensKernel_pi :
    mertensKernel Real.pi = 0 := by
  rw [mertensKernel_eq_fejerCosSq, fejerCosSq, Real.cos_pi]
  ring

/-- Even symmetry `mertensKernel (-θ) = mertensKernel θ`. -/
@[scoped simp]
theorem mertensKernel_neg (θ : ℝ) :
    mertensKernel (-θ) = mertensKernel θ := by
  dsimp only [mertensKernel]
  rw [Real.cos_neg, mul_neg, Real.cos_neg]

/-- `2π`-periodicity `mertensKernel (θ + 2 * π) = mertensKernel θ`. -/
theorem mertensKernel_add_two_pi (θ : ℝ) :
    mertensKernel (θ + 2 * Real.pi) = mertensKernel θ := by
  dsimp only [mertensKernel]
  have htwo : 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
  rw [Real.cos_add_two_pi, htwo, Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Exact vanishing characterization: `mertensKernel θ = 0` if and only if `Real.cos θ = -1`. -/
theorem mertensKernel_eq_zero_iff (θ : ℝ) :
    mertensKernel θ = 0 ↔ Real.cos θ = -1 := by
  rw [mertensKernel_eq_fejerCosSq, fejerCosSq]
  constructor
  · intro hzero
    have hsq : (1 + Real.cos θ) ^ 2 = 0 := by linarith
    have hlin : 1 + Real.cos θ = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hcos
    rw [hcos]
    ring

/-- Strict positivity criterion: `0 < mertensKernel θ` if and only if `Real.cos θ ≠ -1`. -/
theorem mertensKernel_pos_iff (θ : ℝ) :
    0 < mertensKernel θ ↔ Real.cos θ ≠ -1 := by
  have hnn : 0 ≤ mertensKernel θ := mertensKernel_nonneg θ
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ hcos
    exact hne ((mertensKernel_eq_zero_iff θ).mpr hcos).symm
  · intro hcos
    refine ⟨hnn, ?_⟩
    intro heq
    exact hcos ((mertensKernel_eq_zero_iff θ).mp heq.symm)

/-- The general second-order cosine polynomial
`P_{w₀, w₁, w₂}(θ) = w₀ + w₁ * cos θ + w₂ * cos (2 * θ)`. -/
noncomputable def generalCosKernel (w₀ w₁ w₂ θ : ℝ) : ℝ :=
  w₀ + w₁ * Real.cos θ + w₂ * Real.cos (2 * θ)

/-- Parametric Fejér cosine-square expansion
`2 * (a + b * cos θ) ^ 2 = (2 * a ^ 2 + b ^ 2) + 4 * a * b * cos θ + b ^ 2 * cos (2 * θ)`. -/
theorem two_mul_sq_add_cos_eq_generalCosKernel (a b θ : ℝ) :
    2 * (a + b * Real.cos θ) ^ 2 =
      generalCosKernel (2 * a ^ 2 + b ^ 2) (4 * a * b) (b ^ 2) θ := by
  dsimp only [generalCosKernel]
  rw [Real.cos_two_mul]
  ring

/-- **Extremal sharpness of the middle coefficient `4`**: `3 + c * cos θ + cos (2 * θ) ≥ 0`
holds for every `θ : ℝ` if and only if `|c| ≤ 4`. -/
theorem forall_generalCosKernel_three_one_nonneg_iff (c : ℝ) :
    (∀ θ : ℝ, 0 ≤ generalCosKernel 3 c 1 θ) ↔ |c| ≤ 4 := by
  constructor
  · intro hall
    have h0 : 0 ≤ generalCosKernel 3 c 1 0 := hall 0
    have hpi : 0 ≤ generalCosKernel 3 c 1 Real.pi := hall Real.pi
    dsimp only [generalCosKernel] at h0 hpi
    rw [mul_zero, Real.cos_zero] at h0
    have h2pi : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
    rw [Real.cos_pi, h2pi] at hpi
    rw [abs_le]
    constructor
    · linarith
    · linarith
  · intro habs θ
    rw [abs_le] at habs
    dsimp only [generalCosKernel]
    rw [Real.cos_two_mul]
    set x : ℝ := Real.cos θ
    rcases le_or_gt 0 x with hx | hx
    · have hcx : -4 * x ≤ c * x := mul_le_mul_of_nonneg_right habs.1 hx
      have hsq : 0 ≤ 2 * (x - 1) ^ 2 := by positivity
      linarith
    · have hcx : c * x ≥ 4 * x := mul_le_mul_of_nonpos_right habs.2 hx.le
      have hsq : 0 ≤ 2 * (x + 1) ^ 2 := by positivity
      linarith

/-- **Extremal sharpness of the constant term `3`**: `c + 4 * cos θ + cos (2 * θ) ≥ 0`
holds for every `θ : ℝ` if and only if `3 ≤ c`. -/
theorem forall_generalCosKernel_four_one_nonneg_iff (c : ℝ) :
    (∀ θ : ℝ, 0 ≤ generalCosKernel c 4 1 θ) ↔ 3 ≤ c := by
  have hshift : ∀ θ : ℝ, generalCosKernel c 4 1 θ = (c - 3) + mertensKernel θ := by
    intro θ
    dsimp only [generalCosKernel, mertensKernel]
    ring
  constructor
  · intro hall
    have hpi : 0 ≤ generalCosKernel c 4 1 Real.pi := hall Real.pi
    rw [hshift Real.pi, mertensKernel_pi, add_zero] at hpi
    linarith
  · intro hc θ
    rw [hshift θ]
    have hnn : 0 ≤ mertensKernel θ := mertensKernel_nonneg θ
    linarith

/-! ### 2. Complex Unit-Phase Identities and Diagonal Unitary Satake Lifts -/

/-- For any unit-modulus complex number `z` (`‖z‖ = 1`),
`Re(3 + 4 * z + z ^ 2) = 2 * (1 + Re z) ^ 2`. -/
theorem re_unit_phase_three_four_one_eq {z : ℂ} (hz : ‖z‖ = 1) :
    (3 + 4 * z + z ^ 2).re = 2 * (1 + z.re) ^ 2 := by
  have hnsq : z.re * z.re + z.im * z.im = 1 := by
    have h1 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    rwa [Complex.normSq_apply] at h1
  have hre_sq : (z ^ 2).re = z.re * z.re - z.im * z.im := by
    rw [sq, Complex.mul_re]
  have hre : (3 + 4 * z + z ^ 2).re = 3 + 4 * z.re + (z ^ 2).re := by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
      sub_zero]
  rw [hre, hre_sq]
  linarith [sq (1 + z.re)]

private lemma exp_neg_mul_I_re (α : ℝ) :
    (Complex.exp (-(Complex.I * (α : ℂ)))).re = Real.cos α := by
  have harg : -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Real.cos_neg]

private lemma exp_mul_I_re (α : ℝ) :
    (Complex.exp ((α : ℂ) * Complex.I)).re = Real.cos α := by
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

private lemma norm_exp_neg_mul_I (α : ℝ) :
    ‖Complex.exp (-(Complex.I * (α : ℂ)))‖ = 1 := by
  have harg : -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unit exponential phase representation:
`Re(3 + 4 * exp(-i θ) + exp(-2 i θ)) = mertensKernel θ`. -/
theorem re_exp_neg_mul_I_three_four_one_eq (θ : ℝ) :
    (3 + 4 * Complex.exp (-(Complex.I * (θ : ℂ))) +
      Complex.exp (-(2 * Complex.I * (θ : ℂ)))).re = mertensKernel θ := by
  have htwo : -(2 * Complex.I * (θ : ℂ)) = -(Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [htwo]
  have hre : (3 + 4 * Complex.exp (-(Complex.I * (θ : ℂ))) +
      Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ)))).re =
      3 + 4 * (Complex.exp (-(Complex.I * (θ : ℂ)))).re +
        (Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ)))).re := by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
      sub_zero]
  rw [hre, exp_neg_mul_I_re θ, exp_neg_mul_I_re (2 * θ)]
  rfl

/-- Diagonal unitary Satake matrix `U(φ) = diag(exp(i φ_j))_{j ∈ ι}` in `M_ι(ℂ)`. -/
noncomputable def diagonalUnitary {ι : Type*} [DecidableEq ι] (φ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun j ↦ Complex.exp (Complex.I * (φ j : ℂ))

/-- Unitarity of `diagonalUnitary φ`: `U(φ)ᴴ * U(φ) = 1` for every finite index type `ι` and
phase tuple `φ : ι → ℝ`. -/
theorem diagonalUnitary_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) :
    (diagonalUnitary φ)ᴴ * diagonalUnitary φ = 1 := by
  dsimp only [diagonalUnitary]
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Pi.star_apply]
  suffices hfun : (fun j : ι ↦ star (Complex.exp (Complex.I * (φ j : ℂ))) *
      Complex.exp (Complex.I * (φ j : ℂ))) = fun _ : ι ↦ (1 : ℂ) by
    rw [hfun, Matrix.diagonal_one]
  funext j
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj : conj (Complex.I * (φ j : ℂ)) = -(Complex.I * (φ j : ℂ)) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Power law for diagonal Satake matrices: `diagonalUnitary φ ^ m = diagonalUnitary (m * φ)`. -/
theorem diagonalUnitary_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (m : ℕ) :
    diagonalUnitary φ ^ m = diagonalUnitary (fun j ↦ (m : ℝ) * φ j) := by
  dsimp only [diagonalUnitary]
  rw [Matrix.diagonal_pow]
  congr 1
  funext j
  rw [Pi.pow_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Higher-rank diagonal Satake eigenvalue Mertens–Hadamard identity**: for any finite index
type `ι`, Satake angles `φ : ι → ℝ`, power `m : ℕ`, and real frequency `θ : ℝ`, the twisted
`3-4-1` matrix trace combination equals `∑ j, mertensKernel (m * (φ j - θ))`. -/
theorem re_trace_diagonalUnitary_mertens_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (m : ℕ) (θ : ℝ) :
    (3 * Matrix.trace (1 : Matrix ι ι ℂ) +
      4 * Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) *
        Matrix.trace (diagonalUnitary φ ^ m) +
      Complex.exp (-(2 * (m : ℂ) * Complex.I * (θ : ℂ))) *
        Matrix.trace (diagonalUnitary φ ^ (2 * m))).re =
      ∑ j : ι, mertensKernel ((m : ℝ) * (φ j - θ)) := by
  rw [diagonalUnitary_pow φ m, diagonalUnitary_pow φ (2 * m)]
  have htr1 : Matrix.trace (1 : Matrix ι ι ℂ) = ∑ _j : ι, (1 : ℂ) := by
    simp only [Matrix.trace_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have htrm : Matrix.trace (diagonalUnitary (fun j : ι ↦ (m : ℝ) * φ j)) =
      ∑ j : ι, Complex.exp (Complex.I * (((m : ℝ) * φ j : ℝ) : ℂ)) := by
    simp only [diagonalUnitary, Matrix.trace_diagonal]
  have htr2m : Matrix.trace (diagonalUnitary (fun j : ι ↦ ((2 * m : ℕ) : ℝ) * φ j)) =
      ∑ j : ι, Complex.exp (Complex.I * ((((2 * m : ℕ) : ℝ) * φ j : ℝ) : ℂ)) := by
    simp only [diagonalUnitary, Matrix.trace_diagonal]
  rw [htr1, htrm, htr2m, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_one, mul_assoc 4, ← Complex.exp_add, ← Complex.exp_add]
  have hexp1 : -((m : ℂ) * Complex.I * (θ : ℂ)) +
      Complex.I * (((m : ℝ) * φ j : ℝ) : ℂ) =
      (((m : ℝ) * (φ j - θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hexp2 : -(2 * (m : ℂ) * Complex.I * (θ : ℂ)) +
      Complex.I * ((((2 * m : ℕ) : ℝ) * φ j : ℝ) : ℂ) =
      ((2 * ((m : ℝ) * (φ j - θ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp1, hexp2]
  have hre : ((3 : ℂ) + 4 * Complex.exp ((((m : ℝ) * (φ j - θ) : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((2 * ((m : ℝ) * (φ j - θ)) : ℝ) : ℂ) * Complex.I)).re =
      3 + 4 * (Complex.exp ((((m : ℝ) * (φ j - θ) : ℝ) : ℂ) * Complex.I)).re +
        (Complex.exp (((2 * ((m : ℝ) * (φ j - θ)) : ℝ) : ℂ) * Complex.I)).re := by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
      sub_zero]
  rw [hre, exp_mul_I_re, exp_mul_I_re]
  rfl

/-- Positivity of the higher-rank diagonal Satake `3-4-1` trace combination for every finite
index type `ι`, phase tuple `φ : ι → ℝ`, power `m : ℕ`, and angle `θ : ℝ`. -/
theorem re_trace_diagonalUnitary_mertens_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (m : ℕ) (θ : ℝ) :
    0 ≤ (3 * Matrix.trace (1 : Matrix ι ι ℂ) +
      4 * Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) *
        Matrix.trace (diagonalUnitary φ ^ m) +
      Complex.exp (-(2 * (m : ℂ) * Complex.I * (θ : ℂ))) *
        Matrix.trace (diagonalUnitary φ ^ (2 * m))).re := by
  rw [re_trace_diagonalUnitary_mertens_eq]
  exact Finset.sum_nonneg fun j _ ↦ mertensKernel_nonneg ((m : ℝ) * (φ j - θ))

/-! ### 3. Twisted Squared-Trace Norms and Unitary Power-Trace Bounds -/

/-- **Twisted squared-trace norm identity** on `M_ι(ℂ)`: for every matrix `U : Matrix ι ι ℂ`
and angle `θ : ℝ`,
`3 * ‖Tr(U)‖ ^ 2 + 4 * ‖Tr(e^{-i θ} • U)‖ ^ 2 + ‖Tr(e^{-2 i θ} • U)‖ ^ 2 = 8 * ‖Tr(U)‖ ^ 2`. -/
theorem twisted_trace_norm_sq_three_four_one_eq {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (θ : ℝ) :
    3 * ‖Matrix.trace U‖ ^ 2 +
      4 * ‖Matrix.trace (Complex.exp (-(Complex.I * (θ : ℂ))) • U)‖ ^ 2 +
      ‖Matrix.trace (Complex.exp (-(2 * Complex.I * (θ : ℂ))) • U)‖ ^ 2 =
      8 * ‖Matrix.trace U‖ ^ 2 := by
  have htwo : -(2 * Complex.I * (θ : ℂ)) = -(Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    norm_exp_neg_mul_I θ, htwo, norm_exp_neg_mul_I (2 * θ), one_mul]
  ring

private lemma conjTranspose_pow_mul_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (m : ℕ) :
    (U ^ m)ᴴ * U ^ m = 1 := by
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ', Matrix.conjTranspose_mul]
    calc
      (U ^ k)ᴴ * Uᴴ * (U * U ^ k) = (U ^ k)ᴴ * (Uᴴ * U) * U ^ k := by
        simp only [Matrix.mul_assoc]
      _ = (U ^ k)ᴴ * U ^ k := by
        rw [hU, Matrix.mul_one]
      _ = 1 := ih

private lemma norm_diag_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (j : ι) :
    ‖V j j‖ ≤ 1 := by
  have hjj : (Vᴴ * V) j j = 1 := by
    rw [hV, Matrix.one_apply_eq]
  have hre : ((Vᴴ * V) j j).re = 1 := by
    rw [hjj, Complex.one_re]
  have hexp : ((Vᴴ * V) j j).re = ∑ k : ι, ‖V k j‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle_sq : ‖V j j‖ ^ 2 ≤ 1 := by
    rw [← hre, hexp]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖V k j‖) (Finset.mem_univ j)
  have habs : |‖V j j‖| ≤ 1 := by
    rwa [← sq_le_one_iff_abs_le_one]
  exact (le_abs_self ‖V j j‖).trans habs

/-- **Power-trace norm bound for arbitrary-rank unitary matrices**: if `U ∈ M_ι(ℂ)` satisfies
`Uᴴ * U = 1`, then `‖Matrix.trace (U ^ m)‖ ≤ Fintype.card ι` for every `m : ℕ`. -/
theorem norm_trace_pow_le_card_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (m : ℕ) :
    ‖Matrix.trace (U ^ m)‖ ≤ Fintype.card ι := by
  have hUm : (U ^ m)ᴴ * U ^ m = 1 := conjTranspose_pow_mul_pow_eq_one hU m
  calc
    ‖Matrix.trace (U ^ m)‖ = ‖∑ j : ι, (U ^ m) j j‖ := rfl
    _ ≤ ∑ j : ι, ‖(U ^ m) j j‖ := norm_sum_le Finset.univ (fun j : ι ↦ (U ^ m) j j)
    _ ≤ ∑ _j : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ norm_diag_le_one_of_unitary hUm j
    _ = Fintype.card ι := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! ### 4. Self-Rankin Kronecker Conjugate Matrices and Weighted Gram Arrays -/

/-- The self-Rankin Kronecker conjugate matrix `A ⊗ₖ A.map conj` in `M_{ι × ι}(ℂ)`. -/
def selfRankinKronecker {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  A ⊗ₖ A.map conj

private lemma map_conj_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map conj = A.map conj * B.map conj := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma map_conj_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map conj = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.one_apply_eq, map_one]
  · simp only [Matrix.map_apply, Matrix.one_apply_ne hij, map_zero]

private lemma conjTranspose_map_conj {ι : Type*} (A : Matrix ι ι ℂ) :
    (A.map conj)ᴴ = Aᴴ.map conj := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def]

/-- **Unitarity preservation**: if `U ∈ M_ι(ℂ)` satisfies `Uᴴ * U = 1`, then its self-Rankin
Kronecker conjugate `selfRankinKronecker U ∈ M_{ι × ι}(ℂ)` also satisfies
`(selfRankinKronecker U)ᴴ * selfRankinKronecker U = 1`. -/
theorem selfRankinKronecker_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) :
    (selfRankinKronecker U)ᴴ * selfRankinKronecker U = 1 := by
  dsimp only [selfRankinKronecker]
  rw [Matrix.conjTranspose_kronecker, conjTranspose_map_conj, ← Matrix.mul_kronecker_mul,
    ← map_conj_mul, hU, map_conj_one, Matrix.one_kronecker_one]

/-- Power commutation `(A ⊗ₖ A.map conj) ^ m = A ^ m ⊗ₖ (A ^ m).map conj` for all `m : ℕ`. -/
theorem selfRankinKronecker_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (m : ℕ) :
    selfRankinKronecker A ^ m = selfRankinKronecker (A ^ m) := by
  induction m with
  | zero =>
    dsimp only [selfRankinKronecker]
    rw [pow_zero, pow_zero, map_conj_one, Matrix.one_kronecker_one]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    dsimp only [selfRankinKronecker]
    rw [← Matrix.mul_kronecker_mul, ← map_conj_mul]

/-- **Self-Rankin Kronecker power-trace identity**: for every `A ∈ M_ι(ℂ)` and `m : ℕ`,
`Matrix.trace (selfRankinKronecker A ^ m) = ‖Matrix.trace (A ^ m)‖ ^ 2`. -/
theorem trace_selfRankinKronecker_pow_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (m : ℕ) :
    Matrix.trace (selfRankinKronecker A ^ m) = ((‖Matrix.trace (A ^ m)‖ ^ 2 : ℝ) : ℂ) := by
  rw [selfRankinKronecker_pow]
  dsimp only [selfRankinKronecker]
  rw [Matrix.trace_kronecker]
  have htr_conj : Matrix.trace ((A ^ m).map conj) = conj (Matrix.trace (A ^ m)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  rw [htr_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Weighted self-Rankin Gram-array Mertens–Hadamard identity**: for any finite family
`A : κ → Matrix ι ι ℂ`, real weights `w : κ → ℝ`, power `m : ℕ`, and angle `θ : ℝ`, the real
part of the weighted `3-4-1` Kronecker trace sum equals
`(∑ r, w r * ‖Matrix.trace (A r ^ m)‖ ^ 2) * mertensKernel (m * θ)`. -/
theorem re_selfRankinKronecker_gram_mertens_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (w : κ → ℝ) (A : κ → Matrix ι ι ℂ) (m : ℕ) (θ : ℝ) :
    (∑ r : κ, (w r : ℂ) *
      (3 * Matrix.trace (selfRankinKronecker (A r) ^ m) +
        4 * Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) *
          Matrix.trace (selfRankinKronecker (A r) ^ m) +
        Complex.exp (-(2 * (m : ℂ) * Complex.I * (θ : ℂ))) *
          Matrix.trace (selfRankinKronecker (A r) ^ m))).re =
      (∑ r : κ, w r * ‖Matrix.trace (A r ^ m)‖ ^ 2) * mertensKernel ((m : ℝ) * θ) := by
  rw [Complex.re_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [trace_selfRankinKronecker_pow_eq_norm_sq (A r) m]
  have hfac : (w r : ℂ) *
      (3 * ((‖Matrix.trace (A r ^ m)‖ ^ 2 : ℝ) : ℂ) +
        4 * Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) *
          ((‖Matrix.trace (A r ^ m)‖ ^ 2 : ℝ) : ℂ) +
        Complex.exp (-(2 * (m : ℂ) * Complex.I * (θ : ℂ))) *
          ((‖Matrix.trace (A r ^ m)‖ ^ 2 : ℝ) : ℂ)) =
      (((w r * ‖Matrix.trace (A r ^ m)‖ ^ 2 : ℝ) : ℂ) *
        (3 + 4 * Complex.exp (-(Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))) +
          Complex.exp (-(2 * Complex.I * (((m : ℝ) * θ : ℝ) : ℂ))))) := by
    have ha1 : -((m : ℂ) * Complex.I * (θ : ℂ)) = -(Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
      push_cast
      ring
    have ha2 : -(2 * (m : ℂ) * Complex.I * (θ : ℂ)) =
        -(2 * Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [ha1, ha2]
    push_cast
    ring
  rw [hfac, Complex.re_ofReal_mul, re_exp_neg_mul_I_three_four_one_eq]

/-- **Positivity for nonnegatively weighted self-Rankin Gram arrays**: whenever `0 ≤ w r` for all
`r : κ`, the weighted `3-4-1` Kronecker trace combination is nonnegative for all `m : ℕ` and
`θ : ℝ`. -/
theorem re_selfRankinKronecker_gram_mertens_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {w : κ → ℝ} (hw : ∀ r : κ, 0 ≤ w r) (A : κ → Matrix ι ι ℂ) (m : ℕ) (θ : ℝ) :
    0 ≤ (∑ r : κ, (w r : ℂ) *
      (3 * Matrix.trace (selfRankinKronecker (A r) ^ m) +
        4 * Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) *
          Matrix.trace (selfRankinKronecker (A r) ^ m) +
        Complex.exp (-(2 * (m : ℂ) * Complex.I * (θ : ℂ))) *
          Matrix.trace (selfRankinKronecker (A r) ^ m))).re := by
  rw [re_selfRankinKronecker_gram_mertens_eq]
  refine mul_nonneg ?_ (mertensKernel_nonneg ((m : ℝ) * θ))
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (sq_nonneg _)

/-! ### 5. Higher-Rank (`Fin 2` and Non-Diagonal `Fin 3`) Ground Unitary Witnesses -/

/-- Concrete rank-`2` balanced Satake phase-flip unitary matrix `diag(1, -1) ∈ M_2(ℂ)`. -/
noncomputable def satakeFlipUnitaryFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalUnitary ![0, Real.pi]

/-- Unitarity and self-Rankin power traces of `satakeFlipUnitaryFin2`, demonstrating in rank `2`
that the first self-Rankin trace can vanish (`0`) while the second power trace equals `4`. -/
theorem satakeFlipUnitaryFin2_traces :
    satakeFlipUnitaryFin2ᴴ * satakeFlipUnitaryFin2 = 1 ∧
      Matrix.trace (selfRankinKronecker satakeFlipUnitaryFin2 ^ 1) = 0 ∧
      Matrix.trace (selfRankinKronecker satakeFlipUnitaryFin2 ^ 2) = 4 := by
  refine ⟨diagonalUnitary_conjTranspose_mul_self ![0, Real.pi], ?_, ?_⟩
  · rw [trace_selfRankinKronecker_pow_eq_norm_sq, pow_one]
    have htr : Matrix.trace satakeFlipUnitaryFin2 = 0 := by
      dsimp only [satakeFlipUnitaryFin2, diagonalUnitary]
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      have h0 : (![0, Real.pi] : Fin 2 → ℝ) 0 = 0 := rfl
      have h1 : (![0, Real.pi] : Fin 2 → ℝ) 1 = Real.pi := rfl
      rw [h0, h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      ring
    rw [htr, norm_zero]
    norm_num
  · rw [trace_selfRankinKronecker_pow_eq_norm_sq]
    dsimp only [satakeFlipUnitaryFin2]
    rw [diagonalUnitary_pow]
    have htr2 : Matrix.trace (diagonalUnitary fun j : Fin 2 ↦ ((2 : ℕ) : ℝ) * ![0, Real.pi] j) =
        2 := by
      dsimp only [diagonalUnitary]
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      have h0 : (![0, Real.pi] : Fin 2 → ℝ) 0 = 0 := rfl
      have h1 : (![0, Real.pi] : Fin 2 → ℝ) 1 = Real.pi := rfl
      rw [h0, h1]
      have hexp0 : Complex.I * ((((2 : ℕ) : ℝ) * 0 : ℝ) : ℂ) = 0 := by
        push_cast
        ring
      have hexp1 : Complex.I * ((((2 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) =
          2 * Real.pi * Complex.I := by
        push_cast
        ring
      rw [hexp0, hexp1, Complex.exp_zero, Complex.exp_two_pi_mul_I]
      norm_num
    rw [htr2, Complex.norm_ofNat]
    norm_num

/-- Non-diagonal rank-`3` cyclic shift permutation matrix `P₃ ∈ M_3(ℂ)` with `(P₃)_{i, j} = 1`
for `j = i + 1` in `Fin 3` and `0` otherwise. -/
def cyclicShiftUnitaryFin3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0

/-- Unitarity and self-Rankin power traces of the non-diagonal rank-`3` witness
`cyclicShiftUnitaryFin3`: `P₃ᴴ * P₃ = 1`, its first two self-Rankin power traces vanish, and its
third self-Rankin power trace equals `9`. -/
theorem cyclicShiftUnitaryFin3_traces :
    cyclicShiftUnitaryFin3ᴴ * cyclicShiftUnitaryFin3 = 1 ∧
      Matrix.trace (selfRankinKronecker cyclicShiftUnitaryFin3 ^ 1) = 0 ∧
      Matrix.trace (selfRankinKronecker cyclicShiftUnitaryFin3 ^ 2) = 0 ∧
      Matrix.trace (selfRankinKronecker cyclicShiftUnitaryFin3 ^ 3) = 9 := by
  have hunit : cyclicShiftUnitaryFin3ᴴ * cyclicShiftUnitaryFin3 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · fin_cases j
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
    · fin_cases j
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
    · fin_cases j
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
      · simp [cyclicShiftUnitaryFin3]
  have htr1 : Matrix.trace (cyclicShiftUnitaryFin3 ^ 1) = 0 := by
    rw [pow_one, Matrix.trace, Fin.sum_univ_three]
    simp [cyclicShiftUnitaryFin3]
  have htr2 : Matrix.trace (cyclicShiftUnitaryFin3 ^ 2) = 0 := by
    rw [sq, Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
  have htr3 : Matrix.trace (cyclicShiftUnitaryFin3 ^ 3) = 3 := by
    have hpow3 : cyclicShiftUnitaryFin3 ^ 3 = 1 := by
      ext i j
      rw [pow_succ, sq, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
      · fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
        · simp [Matrix.mul_apply, Fin.sum_univ_three, cyclicShiftUnitaryFin3]
    rw [hpow3, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨hunit, ?_, ?_, ?_⟩
  · rw [trace_selfRankinKronecker_pow_eq_norm_sq, htr1, norm_zero]
    norm_num
  · rw [trace_selfRankinKronecker_pow_eq_norm_sq, htr2, norm_zero]
    norm_num
  · rw [trace_selfRankinKronecker_pow_eq_norm_sq, htr3, Complex.norm_ofNat]
    norm_num

end NumberTheory.LFunctions
