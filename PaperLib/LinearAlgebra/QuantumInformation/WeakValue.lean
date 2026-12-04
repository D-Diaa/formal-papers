/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Matrix.Hermitian
import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Quantum Weak Values and Two-Level Bloch Sphere Geometry

This module develops two-state quantum weak values on general complex inner product spaces and the
Bloch-sphere geometry of single-qubit Pauli and projector weak values, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. For $A : H \to_{\mathbb{C}} H$ and $\psi_{\mathrm{out}}, \psi_{\mathrm{in}} \in H$, the quantum
   weak value $A_w(\psi_{\mathrm{out}}, \psi_{\mathrm{in}}) =
   \langle \psi_{\mathrm{out}}, A\psi_{\mathrm{in}} \rangle_{\mathbb{C}} /
   \langle \psi_{\mathrm{out}}, \psi_{\mathrm{in}} \rangle_{\mathbb{C}}$ (`weakValue`), its
   operator linearity, projective ray invariance, diagonal reduction to `complexExpectation` on
   normalized states, conjugate symmetry for symmetric operators, and unitary invariance.
2. Unconditional orthonormal-basis transition-weight completeness identities expressing
   `complexExpectation A ψ` as the Born-weighted sum of postselected or preselected weak values,
   Parseval transition-weight normalization, and two-state superposition identities for
   `expectationValue A (ψ₁ ± ψ₂)`.
3. Unnormalized and unit Bloch vectors (`blochVec`, `blochUnitVec`) and pure-state Bloch projectors
   (`blochProjector`) on `EuclideanSpace ℂ (Fin 2)` via `TauCeti.pauli`, spinor coordinate and
   overlap identities, the Bloch-sphere formula for Pauli and general two-level weak values, the
   arctangent geometric-phase formula for `(weakValue (blochProjector r) ξOut ξIn).arg`, and
   concrete non-real and super-spectral single-qubit witnesses.

## Main definitions

- `QuantumInformation.weakValue`: two-state quantum weak value
  $\langle \psi_{\mathrm{out}}, A\psi_{\mathrm{in}} \rangle_{\mathbb{C}} /
  \langle \psi_{\mathrm{out}}, \psi_{\mathrm{in}} \rangle_{\mathbb{C}}$.
- `QuantumInformation.blochVec`, `QuantumInformation.blochUnitVec`: unnormalized and normalized
  Bloch vectors on `EuclideanSpace ℂ (Fin 2)`.
- `QuantumInformation.blochProjector`: pure-state Bloch projector
  $\Pi_r = \frac{1}{2}(\mathrm{id} + \sigma_r)$.

## Main results

- `QuantumInformation.weakValue_def`, `QuantumInformation.weakValue_apply`,
  `QuantumInformation.weakValue_zero`, `QuantumInformation.weakValue_id`,
  `QuantumInformation.weakValue_add`, `QuantumInformation.weakValue_smul_op`,
  `QuantumInformation.weakValue_smul_left`, `QuantumInformation.weakValue_smul_right`,
  `QuantumInformation.weakValue_self_eq_complexExpectation`,
  `QuantumInformation.weakValue_comm_of_isSymmetric`,
  `QuantumInformation.weakValue_conj_linearIsometryEquiv`.
- `QuantumInformation.weakValue_mul_inner`,
  `QuantumInformation.weakValue_mul_norm_inner_sq_left`,
  `QuantumInformation.weakValue_mul_norm_inner_sq_right`,
  `QuantumInformation.sum_weakValue_mul_norm_inner_sq_left`,
  `QuantumInformation.sum_weakValue_mul_norm_inner_sq_right`,
  `QuantumInformation.sum_norm_inner_sq_orthonormalBasis`,
  `QuantumInformation.expectationValue_add_state_eq_weakValue`,
  `QuantumInformation.expectationValue_sub_state_eq_weakValue`.
- `QuantumInformation.blochVec_smul`, `QuantumInformation.blochVec_apply_zero`,
  `QuantumInformation.blochVec_apply_zero'`, `QuantumInformation.blochVec_apply_one`,
  `QuantumInformation.blochVec_apply_one'`, `QuantumInformation.blochVec_apply_two`,
  `QuantumInformation.inner_toEuclideanLin_pauli_self`, `QuantumInformation.blochVec_dotProduct`,
  `QuantumInformation.blochVec_dotProduct_self`, `QuantumInformation.blochUnitVec_smul`,
  `QuantumInformation.IsNormalizedState.blochUnitVec_eq_blochVec`,
  `QuantumInformation.blochUnitVec_dotProduct_self`,
  `QuantumInformation.two_mul_norm_inner_sq_eq_blochVec`,
  `QuantumInformation.norm_inner_sq_eq_blochUnitVec`,
  `QuantumInformation.one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero`,
  `QuantumInformation.inner_ne_zero_iff_one_add_blochUnitVec_dotProduct_ne_zero`,
  `QuantumInformation.inner_ne_zero_iff_one_add_blochUnitVec_dotProduct_pos`,
  `QuantumInformation.isSymmetric_blochProjector`, `QuantumInformation.blochProjector_comp_self`.
- `QuantumInformation.weakValue_pauli`, `QuantumInformation.re_weakValue_pauli`,
  `QuantumInformation.im_weakValue_pauli`, `QuantumInformation.weakValue_two_level_observable`,
  `QuantumInformation.weakValue_blochProjector`, `QuantumInformation.arg_weakValue_blochProjector`.
- `QuantumInformation.weakValue_pauliX_nonreal_witness`,
  `QuantumInformation.im_weakValue_pauliX_nonreal_witness_ne_zero`,
  `QuantumInformation.weakValue_pauliZ_anomalous_witness`: concrete single-qubit witnesses.

## References

- Y. Aharonov, D. Z. Albert, and L. Vaidman, *How the result of a measurement of a component of
  the spin of a spin-$1/2$ particle can turn out to be 100*, Phys. Rev. Lett. **60** (1988),
  no. 14, 1351–1354.
- A. G. Kofman, S. Ashhab, and F. Nori, *Nonperturbative theory of weak pre- and post-selected
  measurements*, Phys. Rep. **520** (2012), no. 2, 43–133.
- J. Dressel, M. Malik, F. M. Miatto, A. N. Jordan, and R. W. Boyd, *Colloquium: Understanding
  quantum weak values: Basics and applications*, Rev. Mod. Phys. **86** (2014), no. 1, 307–316,
  `doi:10.1103/revmodphys.86.307`.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN 978-1-107-00217-3.

## Tags

quantum mechanics, weak value, postselection, Bloch sphere, Pauli operators, geometric phase
-/

public section

open scoped InnerProductSpace Matrix

namespace QuantumInformation

/-! ### 1. General Hilbert-space two-state quantum weak values -/

section GeneralWeakValue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The two-state quantum weak value
$A_w(\psi_{\mathrm{out}}, \psi_{\mathrm{in}}) =
\langle \psi_{\mathrm{out}}, A\psi_{\mathrm{in}} \rangle_{\mathbb{C}} /
\langle \psi_{\mathrm{out}}, \psi_{\mathrm{in}} \rangle_{\mathbb{C}} \in \mathbb{C}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ between $\psi_{\mathrm{in}} \in H$
and $\psi_{\mathrm{out}} \in H$. -/
@[expose] noncomputable def weakValue (A : H →ₗ[ℂ] H) (ψOut ψIn : H) : ℂ :=
  ⟪ψOut, A ψIn⟫_ℂ / ⟪ψOut, ψIn⟫_ℂ

/-- Unapplied definitional expansion of `weakValue`. -/
theorem weakValue_def :
    weakValue (H := H) = fun A ψOut ψIn ↦ ⟪ψOut, A ψIn⟫_ℂ / ⟪ψOut, ψIn⟫_ℂ := by rfl

/-- Evaluation of `weakValue A ψOut ψIn` as the ratio of transition amplitudes. -/
@[simp, grind =]
theorem weakValue_apply (A : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue A ψOut ψIn = ⟪ψOut, A ψIn⟫_ℂ / ⟪ψOut, ψIn⟫_ℂ := by rfl

/-- The weak value of the zero operator vanishes for all states. -/
theorem weakValue_zero (ψOut ψIn : H) :
    weakValue (0 : H →ₗ[ℂ] H) ψOut ψIn = 0 := by simp

/-- For non-orthogonal states, the weak value of the identity operator equals $1$. -/
theorem weakValue_id {ψOut ψIn : H} (h : ⟪ψOut, ψIn⟫_ℂ ≠ 0) :
    weakValue (LinearMap.id : H →ₗ[ℂ] H) ψOut ψIn = 1 := by simp [div_self h]

/-- Operator additivity of the quantum weak value. -/
theorem weakValue_add (A B : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue (A + B) ψOut ψIn = weakValue A ψOut ψIn + weakValue B ψOut ψIn := by
  simp [inner_add_right, add_div]

/-- Complex scalar homogeneity of `weakValue` in the operator slot. -/
theorem weakValue_smul_op (c : ℂ) (A : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue (c • A) ψOut ψIn = c * weakValue A ψOut ψIn := by
  simp [inner_smul_right, mul_div_assoc]

/-- Nonzero complex ray invariance of `weakValue` in the postselected state. -/
theorem weakValue_smul_left {c : ℂ} (hc : c ≠ 0) (A : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue A (c • ψOut) ψIn = weakValue A ψOut ψIn := by
  have hstar : starRingEnd ℂ c ≠ 0 := star_ne_zero.mpr hc
  rw [weakValue_apply, weakValue_apply, inner_smul_left, inner_smul_left,
    mul_div_mul_left _ _ hstar]

/-- Nonzero complex ray invariance of `weakValue` in the preselected state. -/
theorem weakValue_smul_right {c : ℂ} (hc : c ≠ 0) (A : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue A ψOut (c • ψIn) = weakValue A ψOut ψIn := by
  simp [map_smul, inner_smul_right, mul_div_mul_left _ _ hc]

/-- For a normalized state $\psi$, `weakValue A ψ ψ` reduces to `complexExpectation A ψ`. -/
theorem weakValue_self_eq_complexExpectation (A : H →ₗ[ℂ] H) {ψ : H}
    (hψ : IsNormalizedState ψ) :
    weakValue A ψ ψ = complexExpectation A ψ := by
  rw [weakValue_apply, complexExpectation_apply, hψ.inner_self_eq_one, div_one]

/-- For a symmetric operator $A$, swapping the state arguments conjugates `weakValue`. -/
theorem weakValue_comm_of_isSymmetric {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψOut ψIn : H) :
    weakValue A ψIn ψOut = star (weakValue A ψOut ψIn) := by
  rw [weakValue_apply, weakValue_apply, ← hA ψIn ψOut, star_div₀]
  simp [inner_conj_symm]

/-- Unitary invariance of `weakValue` under a $\mathbb{C}$-linear isometric equivalence. -/
theorem weakValue_conj_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ[ℂ] H) (ψOut ψIn : H) :
    weakValue (U.toLinearEquiv.conj A) (U ψOut) (U ψIn) = weakValue A ψOut ψIn := by
  simp [LinearEquiv.conj_apply]

/-- For non-orthogonal states, multiplying `weakValue` by the overlap recovers the matrix
element $\langle \psi_{\mathrm{out}}, A\psi_{\mathrm{in}} \rangle_{\mathbb{C}}$. -/
theorem weakValue_mul_inner (A : H →ₗ[ℂ] H) {ψOut ψIn : H} (h : ⟪ψOut, ψIn⟫_ℂ ≠ 0) :
    weakValue A ψOut ψIn * ⟪ψOut, ψIn⟫_ℂ = ⟪ψOut, A ψIn⟫_ℂ :=
  div_mul_cancel₀ _ h

/-- Unconditional postselected transition-weight identity: even when $\langle v, \psi \rangle = 0$,
`weakValue A v ψ * ‖⟪v, ψ⟫_ℂ‖^2 = ⟪ψ, v⟫_ℂ * ⟪v, A ψ⟫_ℂ`. -/
theorem weakValue_mul_norm_inner_sq_left (A : H →ₗ[ℂ] H) (v ψ : H) :
    weakValue A v ψ * ((‖⟪v, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, v⟫_ℂ * ⟪v, A ψ⟫_ℂ := by
  rw [weakValue_apply, Complex.ofReal_pow, ← Complex.mul_conj', inner_conj_symm]
  by_cases hv : ⟪v, ψ⟫_ℂ = 0
  · simp [hv, ← inner_eq_zero_symm]
  · rw [← mul_assoc, div_mul_cancel₀ _ hv, mul_comm]

/-- Unconditional preselected transition-weight identity: even when $\langle \psi, v \rangle = 0$,
`weakValue A ψ v * ‖⟪ψ, v⟫_ℂ‖^2 = ⟪ψ, A v⟫_ℂ * ⟪v, ψ⟫_ℂ`. -/
theorem weakValue_mul_norm_inner_sq_right (A : H →ₗ[ℂ] H) (ψ v : H) :
    weakValue A ψ v * ((‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, A v⟫_ℂ * ⟪v, ψ⟫_ℂ := by
  rw [weakValue_apply, Complex.ofReal_pow, ← Complex.mul_conj', inner_conj_symm]
  by_cases hv : ⟪ψ, v⟫_ℂ = 0
  · simp [hv, ← inner_eq_zero_symm]
  · rw [← mul_assoc, div_mul_cancel₀ _ hv]

/-- Postselection completeness identity over any finite orthonormal basis $b$ of $H$. -/
theorem sum_weakValue_mul_norm_inner_sq_left {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) (ψ : H) :
    ∑ i, weakValue A (b i) ψ * ((‖⟪b i, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = complexExpectation A ψ := by
  simp_rw [weakValue_mul_norm_inner_sq_left]
  rw [b.sum_inner_mul_inner ψ (A ψ), complexExpectation_apply]

/-- Preselection completeness identity over any finite orthonormal basis $b$ of $H$. -/
theorem sum_weakValue_mul_norm_inner_sq_right {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →ₗ[ℂ] H) (ψ : H) :
    ∑ i, weakValue A ψ (b i) * ((‖⟪ψ, b i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = complexExpectation A ψ := by
  simp_rw [weakValue_mul_norm_inner_sq_right]
  have hexp : ∑ i, ⟪ψ, A (b i)⟫_ℂ * ⟪b i, ψ⟫_ℂ = ⟪ψ, A (∑ i, ⟪b i, ψ⟫_ℂ • b i)⟫_ℂ := by
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  have hrepr : (∑ i, ⟪b i, ψ⟫_ℂ • b i) = ψ := by
    simpa [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using
      b.sum_repr ψ
  rw [hexp, hrepr, complexExpectation_apply]

/-- Parseval transition-weight normalization over a finite orthonormal basis $b$. -/
theorem sum_norm_inner_sq_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (ψ : H) :
    ∑ i, ‖⟪b i, ψ⟫_ℂ‖ ^ 2 = ‖ψ‖ ^ 2 :=
  b.sum_sq_norm_inner_right ψ

/-- Two-state quantum superposition identity (additive interference) for symmetric $A$. -/
theorem expectationValue_add_state_eq_weakValue {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {ψ₁ ψ₂ : H} (h12 : ⟪ψ₁, ψ₂⟫_ℂ ≠ 0) :
    expectationValue A (ψ₁ + ψ₂) =
      expectationValue A ψ₁ + expectationValue A ψ₂ +
        2 * (weakValue A ψ₁ ψ₂ * ⟪ψ₁, ψ₂⟫_ℂ).re := by
  have hsym : (⟪ψ₂, A ψ₁⟫_ℂ).re = (⟪ψ₁, A ψ₂⟫_ℂ).re := by
    rw [← hA ψ₂ ψ₁, ← inner_conj_symm, Complex.conj_re]
  rw [weakValue_mul_inner A h12]
  simp only [expectationValue_apply, map_add, inner_add_left, inner_add_right, Complex.add_re,
    hsym]
  ring

/-- Two-state quantum superposition identity (subtractive interference) for symmetric $A$. -/
theorem expectationValue_sub_state_eq_weakValue {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {ψ₁ ψ₂ : H} (h12 : ⟪ψ₁, ψ₂⟫_ℂ ≠ 0) :
    expectationValue A (ψ₁ - ψ₂) =
      expectationValue A ψ₁ + expectationValue A ψ₂ -
        2 * (weakValue A ψ₁ ψ₂ * ⟪ψ₁, ψ₂⟫_ℂ).re := by
  have h12' : ⟪ψ₁, -ψ₂⟫_ℂ ≠ 0 := by simp [inner_neg_right, h12]
  have hadd := expectationValue_add_state_eq_weakValue hA h12'
  have hneg_exp : expectationValue A (-ψ₂) = expectationValue A ψ₂ := by
    simp [expectationValue_apply]
  have hneg_wv : weakValue A ψ₁ (-ψ₂) * ⟪ψ₁, -ψ₂⟫_ℂ = -(weakValue A ψ₁ ψ₂ * ⟪ψ₁, ψ₂⟫_ℂ) := by
    rw [weakValue_mul_inner A h12', weakValue_mul_inner A h12, map_neg, inner_neg_right]
  rw [sub_eq_add_neg, hadd, hneg_exp, hneg_wv, Complex.neg_re]
  ring

end GeneralWeakValue

/-! ### 2. Single-qubit Bloch vectors, overlap geometry, and pure-state projectors -/

section TwoLevelBloch

private lemma euclidean_fin_two_norm_sq (ξ : EuclideanSpace ℂ (Fin 2)) :
    ‖ξ‖ ^ 2 = ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma euclidean_fin_two_inner (ξOut ξIn : EuclideanSpace ℂ (Fin 2)) :
    ⟪ξOut, ξIn⟫_ℂ = star (ξOut 0) * ξIn 0 + star (ξOut 1) * ξIn 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma inner_toEuclideanLin_pauli_expand (ξOut ξIn : EuclideanSpace ℂ (Fin 2))
    (r : Fin 3 → ℝ) :
    ⟪ξOut, Matrix.toEuclideanLin (TauCeti.pauli r) ξIn⟫_ℂ =
      star (ξOut 0) * ((r 2 : ℂ) * ξIn 0 + ((r 0 : ℂ) - (r 1 : ℂ) * Complex.I) * ξIn 1) +
        star (ξOut 1) * (((r 0 : ℂ) + (r 1 : ℂ) * Complex.I) * ξIn 0 - (r 2 : ℂ) * ξIn 1) := by
  rw [euclidean_fin_two_inner]
  have h0 : Matrix.toEuclideanLin (TauCeti.pauli r) ξIn 0 =
      (r 2 : ℂ) * ξIn 0 + ((r 0 : ℂ) - (r 1 : ℂ) * Complex.I) * ξIn 1 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
  have h1 : Matrix.toEuclideanLin (TauCeti.pauli r) ξIn 1 =
      ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I) * ξIn 0 - (r 2 : ℂ) * ξIn 1 := by
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]; ring
  rw [h0, h1]

/-- The unnormalized Bloch vector $\vec{b}(\xi) \in \mathbb{R}^3$ of a two-level spinor
$\xi \in \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$. -/
@[expose] noncomputable def blochVec (ξ : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℝ :=
  fun k ↦ (⟪ξ, Matrix.toEuclideanLin (TauCeti.pauli (Pi.single k 1)) ξ⟫_ℂ).re

/-- Definitional expansion of `blochVec`. -/
theorem blochVec_def (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ =
      fun k ↦ (⟪ξ, Matrix.toEuclideanLin (TauCeti.pauli (Pi.single k 1)) ξ⟫_ℂ).re := by rfl

/-- Coordinate evaluation of `blochVec`. -/
@[simp, grind =]
theorem blochVec_apply (ξ : EuclideanSpace ℂ (Fin 2)) (k : Fin 3) :
    blochVec ξ k = (⟪ξ, Matrix.toEuclideanLin (TauCeti.pauli (Pi.single k 1)) ξ⟫_ℂ).re := by rfl

/-- Scaling a spinor $\xi$ by $c \in \mathbb{C}$ scales `blochVec ξ` by $\|c\|^2$. -/
theorem blochVec_smul (c : ℂ) (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec (c • ξ) = (‖c‖ ^ 2) • blochVec ξ := by
  ext k
  simp only [blochVec_apply, map_smul, inner_smul_left, inner_smul_right, Pi.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- First coordinate of `blochVec`: $b_0(\xi) = 2\,\mathrm{Re}(\overline{\xi_0}\,\xi_1)$. -/
theorem blochVec_apply_zero (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ 0 = 2 * (star (ξ 0) * ξ 1).re := by
  rw [blochVec_apply, inner_toEuclideanLin_pauli_expand]; simp; ring

/-- Conjugate-ordered form of $b_0(\xi)$: $2\,\mathrm{Re}(\xi_0\,\overline{\xi_1})$. -/
theorem blochVec_apply_zero' (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ 0 = 2 * (ξ 0 * star (ξ 1)).re := by
  rw [blochVec_apply_zero]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Second coordinate of `blochVec`: $b_1(\xi) = 2\,\mathrm{Im}(\overline{\xi_0}\,\xi_1)$. -/
theorem blochVec_apply_one (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ 1 = 2 * (star (ξ 0) * ξ 1).im := by
  rw [blochVec_apply, inner_toEuclideanLin_pauli_expand]; simp; ring

/-- Conjugate-ordered form of $b_1(\xi)$: $-2\,\mathrm{Im}(\xi_0\,\overline{\xi_1})$. -/
theorem blochVec_apply_one' (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ 1 = -2 * (ξ 0 * star (ξ 1)).im := by
  rw [blochVec_apply_one]
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Third coordinate of `blochVec`: $b_2(\xi) = \|\xi_0\|^2 - \|\xi_1\|^2$. -/
theorem blochVec_apply_two (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ 2 = ‖ξ 0‖ ^ 2 - ‖ξ 1‖ ^ 2 := by
  rw [blochVec_apply, inner_toEuclideanLin_pauli_expand, complex_norm_sq_re_im (ξ 0),
    complex_norm_sq_re_im (ξ 1)]; simp; ring

/-- Complex expectation $\langle \xi, \sigma_r \xi \rangle_{\mathbb{C}} = \vec{b}(\xi) \cdot r$. -/
theorem inner_toEuclideanLin_pauli_self (ξ : EuclideanSpace ℂ (Fin 2)) (r : Fin 3 → ℝ) :
    ⟪ξ, Matrix.toEuclideanLin (TauCeti.pauli r) ξ⟫_ℂ = ((blochVec ξ ⬝ᵥ r : ℝ) : ℂ) := by
  rw [inner_toEuclideanLin_pauli_expand]
  apply Complex.ext
  · simp only [Complex.ofReal_re, dotProduct, Fin.sum_univ_three, blochVec_apply_zero,
      blochVec_apply_one, blochVec_apply_two, complex_norm_sq_re_im (ξ 0),
      complex_norm_sq_re_im (ξ 1)]
    simp; ring
  · simp; ring

/-- Euclidean dot product $\vec{b}(\xi) \cdot r = \mathrm{Re}\langle \xi, \sigma_r \xi \rangle$. -/
theorem blochVec_dotProduct (ξ : EuclideanSpace ℂ (Fin 2)) (r : Fin 3 → ℝ) :
    blochVec ξ ⬝ᵥ r = (⟪ξ, Matrix.toEuclideanLin (TauCeti.pauli r) ξ⟫_ℂ).re := by
  rw [inner_toEuclideanLin_pauli_self, Complex.ofReal_re]

/-- Norm-fourth identity for `blochVec`: $\vec{b}(\xi) \cdot \vec{b}(\xi) = \|\xi\|^4$. -/
theorem blochVec_dotProduct_self (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochVec ξ ⬝ᵥ blochVec ξ = ‖ξ‖ ^ 4 := by
  have hsq : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 := by ring
  rw [hsq, euclidean_fin_two_norm_sq, dotProduct, Fin.sum_univ_three, blochVec_apply_zero,
    blochVec_apply_one, blochVec_apply_two, complex_norm_sq_re_im (ξ 0),
    complex_norm_sq_re_im (ξ 1)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The normalized Bloch vector $\hat{b}(\xi) = \|\xi\|^{-2}\vec{b}(\xi) \in \mathbb{R}^3$. -/
@[expose] noncomputable def blochUnitVec (ξ : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℝ :=
  (‖ξ‖ ^ 2)⁻¹ • blochVec ξ

/-- Definitional expansion of `blochUnitVec`. -/
theorem blochUnitVec_def (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochUnitVec ξ = (‖ξ‖ ^ 2)⁻¹ • blochVec ξ := by rfl

/-- Coordinate evaluation of `blochUnitVec`. -/
@[simp, grind =]
theorem blochUnitVec_apply (ξ : EuclideanSpace ℂ (Fin 2)) (k : Fin 3) :
    blochUnitVec ξ k = (‖ξ‖ ^ 2)⁻¹ * blochVec ξ k := by rfl

/-- Projective ray invariance of `blochUnitVec` under nonzero complex scaling. -/
theorem blochUnitVec_smul {c : ℂ} (hc : c ≠ 0) (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochUnitVec (c • ξ) = blochUnitVec ξ := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  ext k
  simp only [blochUnitVec_apply, norm_smul, mul_pow, mul_inv, blochVec_smul, Pi.smul_apply,
    smul_eq_mul]
  calc
    ((‖c‖ ^ 2)⁻¹ * (‖ξ‖ ^ 2)⁻¹) * (‖c‖ ^ 2 * blochVec ξ k) =
        ((‖c‖ ^ 2)⁻¹ * ‖c‖ ^ 2) * ((‖ξ‖ ^ 2)⁻¹ * blochVec ξ k) := by ring
    _ = (‖ξ‖ ^ 2)⁻¹ * blochVec ξ k := by rw [inv_mul_cancel₀ hc2, one_mul]

/-- For a normalized spinor $\|\xi\| = 1$, `blochUnitVec ξ` coincides with `blochVec ξ`. -/
theorem IsNormalizedState.blochUnitVec_eq_blochVec {ξ : EuclideanSpace ℂ (Fin 2)}
    (hξ : IsNormalizedState ξ) :
    blochUnitVec ξ = blochVec ξ := by
  rw [blochUnitVec_def, hξ.norm_sq_eq_one, inv_one, one_smul]

/-- For any nonzero spinor $\xi \ne 0$, `blochUnitVec ξ` lies on the unit sphere $S^2$. -/
theorem blochUnitVec_dotProduct_self {ξ : EuclideanSpace ℂ (Fin 2)} (hξ : ξ ≠ 0) :
    blochUnitVec ξ ⬝ᵥ blochUnitVec ξ = 1 := by
  have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [blochUnitVec_def, smul_dotProduct, dotProduct_smul, blochVec_dotProduct_self, smul_eq_mul,
    smul_eq_mul]
  have hpow : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) * (‖ξ‖ ^ 2) := by ring
  rw [hpow]; field_simp [hnorm]

/-- Unnormalized spinor overlap-squared identity in terms of `blochVec`. -/
theorem two_mul_norm_inner_sq_eq_blochVec (ξOut ξIn : EuclideanSpace ℂ (Fin 2)) :
    2 * ‖⟪ξOut, ξIn⟫_ℂ‖ ^ 2 =
      ‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 + blochVec ξOut ⬝ᵥ blochVec ξIn := by
  rw [euclidean_fin_two_inner, complex_norm_sq_re_im, euclidean_fin_two_norm_sq ξOut,
    euclidean_fin_two_norm_sq ξIn, dotProduct, Fin.sum_univ_three, blochVec_apply_zero,
    blochVec_apply_one, blochVec_apply_two, blochVec_apply_zero, blochVec_apply_one,
    blochVec_apply_two, complex_norm_sq_re_im (ξOut 0), complex_norm_sq_re_im (ξOut 1),
    complex_norm_sq_re_im (ξIn 0), complex_norm_sq_re_im (ξIn 1)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Normalized Bloch-sphere overlap-squared identity for nonzero spinors. -/
theorem norm_inner_sq_eq_blochUnitVec {ξOut ξIn : EuclideanSpace ℂ (Fin 2)}
    (hOut : ξOut ≠ 0) (hIn : ξIn ≠ 0) :
    ‖⟪ξOut, ξIn⟫_ℂ‖ ^ 2 =
      ‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 * ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn) / 2) := by
  have hOut2 : ‖ξOut‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hOut)
  have hIn2 : ‖ξIn‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hIn)
  have hdot : blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn =
      (‖ξOut‖ ^ 2)⁻¹ * (‖ξIn‖ ^ 2)⁻¹ * (blochVec ξOut ⬝ᵥ blochVec ξIn) := by
    rw [blochUnitVec_def, blochUnitVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]; ring
  rw [hdot]
  have hbase := two_mul_norm_inner_sq_eq_blochVec ξOut ξIn
  field_simp [hOut2, hIn2]; linarith

/-- When $\langle \xi_{\mathrm{out}}, \xi_{\mathrm{in}} \rangle_{\mathbb{C}} \ne 0$, the Bloch
denominator $1 + \hat{b}(\xi_{\mathrm{out}}) \cdot \hat{b}(\xi_{\mathrm{in}})$ is positive. -/
theorem one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero
    {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0) :
    0 < 1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn := by
  have hOut : ξOut ≠ 0 := by rintro rfl; exact h (by simp)
  have hIn : ξIn ≠ 0 := by rintro rfl; exact h (by simp)
  have hprod : 0 < ‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hOut) 2) (pow_pos (norm_pos_iff.mpr hIn) 2)
  have hlhs : 0 < ‖⟪ξOut, ξIn⟫_ℂ‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) 2
  rw [norm_inner_sq_eq_blochUnitVec hOut hIn] at hlhs
  linarith [pos_of_mul_pos_right hlhs hprod.le]

/-- For nonzero spinors, non-orthogonality is equivalent to non-antipodality on $S^2$. -/
theorem inner_ne_zero_iff_one_add_blochUnitVec_dotProduct_ne_zero
    {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (hOut : ξOut ≠ 0) (hIn : ξIn ≠ 0) :
    ⟪ξOut, ξIn⟫_ℂ ≠ 0 ↔ 1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn ≠ 0 := by
  refine ⟨fun h ↦ (one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero h).ne', fun h hzero ↦ ?_⟩
  have hsq := norm_inner_sq_eq_blochUnitVec hOut hIn
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
  rcases mul_eq_zero.mp hsq.symm with hnorm | hdiv
  · rcases mul_eq_zero.mp hnorm with h1 | h2
    · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hOut) h1
    · exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hIn) h2
  · exact h (by linarith)

/-- For nonzero spinors, non-orthogonality is equivalent to
$0 < 1 + \hat{b}(\xi_{\mathrm{out}}) \cdot \hat{b}(\xi_{\mathrm{in}})$. -/
theorem inner_ne_zero_iff_one_add_blochUnitVec_dotProduct_pos
    {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (hOut : ξOut ≠ 0) (hIn : ξIn ≠ 0) :
    ⟪ξOut, ξIn⟫_ℂ ≠ 0 ↔ 0 < 1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn :=
  ⟨one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero, fun h ↦
    (inner_ne_zero_iff_one_add_blochUnitVec_dotProduct_ne_zero hOut hIn).mpr h.ne'⟩

/-- The two-level Bloch projector operator $\Pi_r = \frac{1}{2}(\mathrm{id} + \sigma_r)$. -/
@[expose] noncomputable def blochProjector (r : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 2 : ℂ) • (LinearMap.id + Matrix.toEuclideanLin (TauCeti.pauli r))

/-- Definitional expansion of `blochProjector`. -/
theorem blochProjector_def (r : Fin 3 → ℝ) :
    blochProjector r =
      (1 / 2 : ℂ) • (LinearMap.id + Matrix.toEuclideanLin (TauCeti.pauli r)) := by rfl

/-- Action of `blochProjector r` on a spinor $\xi$. -/
@[simp, grind =]
theorem blochProjector_apply (r : Fin 3 → ℝ) (ξ : EuclideanSpace ℂ (Fin 2)) :
    blochProjector r ξ =
      (1 / 2 : ℂ) • (ξ + Matrix.toEuclideanLin (TauCeti.pauli r) ξ) := by
  simp [blochProjector_def]

/-- For every $r \in \mathbb{R}^3$, `blochProjector r` is a symmetric operator. -/
theorem isSymmetric_blochProjector (r : Fin 3 → ℝ) :
    (blochProjector r).IsSymmetric := by
  have hsum : (LinearMap.id + Matrix.toEuclideanLin (TauCeti.pauli r)).IsSymmetric :=
    LinearMap.IsSymmetric.id.add
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_pauli r))
  intro x y
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [blochProjector_def, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, hhalf, Complex.conj_ofReal, hsum x y]

/-- When $r \cdot r = 1$, `blochProjector r` is idempotent: $\Pi_r \circ \Pi_r = \Pi_r$. -/
theorem blochProjector_comp_self {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) :
    blochProjector r ∘ₗ blochProjector r = blochProjector r := by
  have hsq : Matrix.toEuclideanLin (TauCeti.pauli r) ∘ₗ
      Matrix.toEuclideanLin (TauCeti.pauli r) = LinearMap.id := by
    ext ξ j
    have hm := congrArg (fun M ↦ Matrix.toEuclideanLin M ξ j) (TauCeti.pauli_mul_self r)
    rw [hr, Complex.ofReal_one, one_smul] at hm
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hm
  ext ξ j
  have hsq_ξ := congrArg (fun L ↦ L ξ j) hsq
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsq_ξ
  simp only [LinearMap.comp_apply, blochProjector_apply, map_smul, map_add, PiLp.smul_apply,
    PiLp.add_apply, hsq_ξ, smul_eq_mul]
  ring

/-! ### 3. Pauli weak-value theorem, projector geometric phase, and single-qubit witnesses -/

private lemma two_mul_inner_pauli_mul_inner (ξOut ξIn : EuclideanSpace ℂ (Fin 2))
    (r : Fin 3 → ℝ) :
    2 * ⟪ξOut, Matrix.toEuclideanLin (TauCeti.pauli r) ξIn⟫_ℂ * ⟪ξIn, ξOut⟫_ℂ =
      ((‖ξIn‖ ^ 2 * (blochVec ξOut ⬝ᵥ r) + ‖ξOut‖ ^ 2 * (r ⬝ᵥ blochVec ξIn) : ℝ) : ℂ) +
        Complex.I * ((blochVec ξOut ⬝ᵥ (r ⨯₃ blochVec ξIn) : ℝ) : ℂ) := by
  rw [inner_toEuclideanLin_pauli_expand, euclidean_fin_two_inner ξIn ξOut]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero, euclidean_fin_two_norm_sq ξIn,
      euclidean_fin_two_norm_sq ξOut, dotProduct, Fin.sum_univ_three, blochVec_apply_zero,
      blochVec_apply_one, blochVec_apply_two, complex_norm_sq_re_im (ξOut 0),
      complex_norm_sq_re_im (ξOut 1), complex_norm_sq_re_im (ξIn 0),
      complex_norm_sq_re_im (ξIn 1)]
    simp; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, blochVec_apply_zero, blochVec_apply_one, blochVec_apply_two,
      complex_norm_sq_re_im (ξOut 0), complex_norm_sq_re_im (ξOut 1),
      complex_norm_sq_re_im (ξIn 0), complex_norm_sq_re_im (ξIn 1)]
    simp; ring

/-- **Pauli Operator Weak Value Theorem**: Bloch-sphere formula for the weak value of
$\sigma_r = \mathrm{toEuclideanLin}(\mathrm{pauli}\,r)$ between non-orthogonal spinors. -/
theorem weakValue_pauli {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0)
    (r : Fin 3 → ℝ) :
    weakValue (Matrix.toEuclideanLin (TauCeti.pauli r)) ξOut ξIn =
      (((blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) +
        Complex.I * ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn) : ℝ) : ℂ)) /
        ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) := by
  have hOut : ξOut ≠ 0 := by rintro rfl; exact h (by simp)
  have hIn : ξIn ≠ 0 := by rintro rfl; exact h (by simp)
  have hOut2 : (‖ξOut‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hOut)
  have hIn2 : (‖ξIn‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hIn)
  have hconj : ⟪ξIn, ξOut⟫_ℂ ≠ 0 := by rw [← inner_conj_symm]; exact star_ne_zero.mpr h
  have h2conj : (2 : ℂ) * ⟪ξIn, ξOut⟫_ℂ ≠ 0 := mul_ne_zero two_ne_zero hconj
  rw [weakValue_apply]
  have hmul : ⟪ξOut, Matrix.toEuclideanLin (TauCeti.pauli r) ξIn⟫_ℂ / ⟪ξOut, ξIn⟫_ℂ =
      (2 * ⟪ξOut, Matrix.toEuclideanLin (TauCeti.pauli r) ξIn⟫_ℂ * ⟪ξIn, ξOut⟫_ℂ) /
        (2 * (⟪ξOut, ξIn⟫_ℂ * ⟪ξIn, ξOut⟫_ℂ)) := by
    rw [← mul_div_mul_right _ _ h2conj]; ring_nf
  have hnorm_den : 2 * (⟪ξOut, ξIn⟫_ℂ * ⟪ξIn, ξOut⟫_ℂ) =
      ((‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 : ℝ) : ℂ) *
        ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) := by
    rw [← inner_conj_symm ξIn ξOut, Complex.mul_conj', ← Complex.ofReal_pow,
      norm_inner_sq_eq_blochUnitVec hOut hIn]
    push_cast; ring
  have hf_dot : blochVec ξOut ⬝ᵥ r = ‖ξOut‖ ^ 2 * (blochUnitVec ξOut ⬝ᵥ r) := by
    rw [blochUnitVec_def, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hOut2,
      one_mul]
  have hi_dot : r ⬝ᵥ blochVec ξIn = ‖ξIn‖ ^ 2 * (r ⬝ᵥ blochUnitVec ξIn) := by
    rw [blochUnitVec_def, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hIn2,
      one_mul]
  have hcross : blochVec ξOut ⬝ᵥ (r ⨯₃ blochVec ξIn) =
      ‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 * (blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn)) := by
    have hbOut : blochVec ξOut = (‖ξOut‖ ^ 2) • blochUnitVec ξOut := by
      rw [blochUnitVec_def, smul_smul, mul_inv_cancel₀ hOut2, one_smul]
    have hbIn : blochVec ξIn = (‖ξIn‖ ^ 2) • blochUnitVec ξIn := by
      rw [blochUnitVec_def, smul_smul, mul_inv_cancel₀ hIn2, one_smul]
    calc
      blochVec ξOut ⬝ᵥ (r ⨯₃ blochVec ξIn)
          = ((‖ξOut‖ ^ 2) • blochUnitVec ξOut) ⬝ᵥ (r ⨯₃ ((‖ξIn‖ ^ 2) • blochUnitVec ξIn)) := by
        rw [← hbOut, ← hbIn]
      _ = ‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 * (blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn)) := by
        rw [LinearMap.map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hmul, two_mul_inner_pauli_mul_inner, hnorm_den, hf_dot, hi_dot, hcross]
  have hprod_c : ((‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hOut2 hIn2)
  have hnum_fac : ((‖ξIn‖ ^ 2 * (‖ξOut‖ ^ 2 * (blochUnitVec ξOut ⬝ᵥ r)) +
        ‖ξOut‖ ^ 2 * (‖ξIn‖ ^ 2 * (r ⬝ᵥ blochUnitVec ξIn)) : ℝ) : ℂ) +
      Complex.I * ((‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 *
        (blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn)) : ℝ) : ℂ) =
      ((‖ξOut‖ ^ 2 * ‖ξIn‖ ^ 2 : ℝ) : ℂ) *
        (((blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) +
          Complex.I * ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hnum_fac, mul_div_mul_left _ _ hprod_c]

private lemma re_ofReal_add_I_mul_ofReal_div_ofReal (a b d : ℝ) :
    ((((a : ℂ) + Complex.I * (b : ℂ)) / (d : ℂ))).re = a / d := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
  simp [div_eq_mul_inv, mul_comm]

private lemma im_ofReal_add_I_mul_ofReal_div_ofReal (a b d : ℝ) :
    ((((a : ℂ) + Complex.I * (b : ℂ)) / (d : ℂ))).im = b / d := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
  simp [div_eq_mul_inv, mul_comm]

/-- Real part of the Pauli weak value. -/
theorem re_weakValue_pauli {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0)
    (r : Fin 3 → ℝ) :
    (weakValue (Matrix.toEuclideanLin (TauCeti.pauli r)) ξOut ξIn).re =
      (blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn) /
        (1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn) := by
  rw [weakValue_pauli h r, re_ofReal_add_I_mul_ofReal_div_ofReal]

/-- Imaginary part of the Pauli weak value. -/
theorem im_weakValue_pauli {ξOut ξIn : EuclideanSpace ℂ (Fin 2)} (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0)
    (r : Fin 3 → ℝ) :
    (weakValue (Matrix.toEuclideanLin (TauCeti.pauli r)) ξOut ξIn).im =
      (blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn)) /
        (1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn) := by
  rw [weakValue_pauli h r, im_ofReal_add_I_mul_ofReal_div_ofReal]

/-- Weak value of a general two-level linear operator $a_I \mathrm{id} + a_L \sigma_r$. -/
theorem weakValue_two_level_observable {ξOut ξIn : EuclideanSpace ℂ (Fin 2)}
    (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0) (aI aL : ℂ) (r : Fin 3 → ℝ) :
    weakValue (aI • LinearMap.id + aL • Matrix.toEuclideanLin (TauCeti.pauli r)) ξOut ξIn =
      aI + aL * ((((blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) +
        Complex.I * ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn) : ℝ) : ℂ)) /
        ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ)) := by
  rw [weakValue_add, weakValue_smul_op, weakValue_id h, mul_one, weakValue_smul_op,
    weakValue_pauli h r]

/-- **Pure-State Bloch Projector Weak Value Formula** for $\Pi_r = \frac{1}{2}(\mathrm{id} +
\sigma_r)$. -/
theorem weakValue_blochProjector {ξOut ξIn : EuclideanSpace ℂ (Fin 2)}
    (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0) (r : Fin 3 → ℝ) :
    weakValue (blochProjector r) ξOut ξIn =
      (((1 + blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn +
          blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) +
        Complex.I * ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn) : ℝ) : ℂ)) /
        (2 * ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ)) := by
  have hden : ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero h).ne'
  have hproj : blochProjector r =
      (1 / 2 : ℂ) • LinearMap.id + (1 / 2 : ℂ) • Matrix.toEuclideanLin (TauCeti.pauli r) := by
    rw [blochProjector_def, smul_add]
  rw [hproj, weakValue_two_level_observable h (1 / 2) (1 / 2) r]
  field_simp [hden]; push_cast; ring

private lemma complex_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have habs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg z, Real.arctan_tan habs.1 habs.2]

/-- **Projector Weak-Value Argument (Geometric Phase) Formula** when
$0 < 1 + f \cdot r + r \cdot i + f \cdot i$. -/
theorem arg_weakValue_blochProjector {ξOut ξIn : EuclideanSpace ℂ (Fin 2)}
    (h : ⟪ξOut, ξIn⟫_ℂ ≠ 0) (r : Fin 3 → ℝ)
    (hpos : 0 < 1 + blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn +
      blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn) :
    (weakValue (blochProjector r) ξOut ξIn).arg =
      Real.arctan ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn)) /
        (1 + blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn +
          blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn)) := by
  have hinv_pos : 0 < (2 * (1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn))⁻¹ :=
    inv_pos.mpr (mul_pos two_pos (one_add_blochUnitVec_dotProduct_pos_of_inner_ne_zero h))
  rw [weakValue_blochProjector h r]
  set num : ℂ := ((1 + blochUnitVec ξOut ⬝ᵥ r + r ⬝ᵥ blochUnitVec ξIn +
      blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ) +
    Complex.I * ((blochUnitVec ξOut ⬝ᵥ (r ⨯₃ blochUnitVec ξIn) : ℝ) : ℂ)
  have hscale : num / (2 * ((1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn : ℝ) : ℂ)) =
      (((2 * (1 + blochUnitVec ξOut ⬝ᵥ blochUnitVec ξIn))⁻¹ : ℝ) : ℂ) * num := by
    push_cast; ring
  rw [hscale, Complex.arg_real_mul num hinv_pos,
    complex_arg_eq_arctan_of_re_pos (by simpa [num] using hpos)]
  simp [num]

/-- Concrete single-qubit witness: $(\sigma_x)_w((1, i), (1, 0)) = -i \notin \{-1, 1\}$. -/
theorem weakValue_pauliX_nonreal_witness :
    weakValue (Matrix.toEuclideanLin (TauCeti.pauli ![1, 0, 0]))
      (WithLp.toLp 2 ![1, Complex.I]) (WithLp.toLp 2 ![1, 0]) = -Complex.I := by
  rw [weakValue_apply, inner_toEuclideanLin_pauli_expand, euclidean_fin_two_inner]; simp

/-- Nonvanishing imaginary part of the Pauli-$X$ weak value between $(1, 0)$ and $(1, i)$. -/
theorem im_weakValue_pauliX_nonreal_witness_ne_zero :
    (weakValue (Matrix.toEuclideanLin (TauCeti.pauli ![1, 0, 0]))
      (WithLp.toLp 2 ![1, Complex.I]) (WithLp.toLp 2 ![1, 0])).im ≠ 0 := by
  rw [weakValue_pauliX_nonreal_witness]; simp

/-- Concrete single-qubit amplification witness: $(\sigma_z)_w((1, -1), (2, 1)) = 3 > 1$. -/
theorem weakValue_pauliZ_anomalous_witness :
    weakValue (Matrix.toEuclideanLin (TauCeti.pauli ![0, 0, 1]))
      (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![2, 1]) = 3 := by
  rw [weakValue_apply, inner_toEuclideanLin_pauli_expand, euclidean_fin_two_inner]
  norm_num [Complex.star_def]

end TwoLevelBloch

end QuantumInformation
