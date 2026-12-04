/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Spectral.AdiabaticIBP.IntegrationByParts
public import PaperLib.Analysis.Spectral.AdiabaticIBP.KatoTransport
public import PaperLib.Analysis.Spectral.AdiabaticIBP.RieszSmoothness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantitative Finite-Gap Ground-State Quantum Adiabatic Theorem

Quantitative ground-state adiabatic tracking and fidelity bounds for `C²` self-adjoint operator
families on complex Hilbert spaces with a uniform spectral gap, proved under standard Lean axioms.

Building on the Banach-space adiabatic integration-by-parts theorem (`IntegrationByParts`), Kato
parallel transport (`KatoTransport`), and contour smoothness of gapped Riesz projectors
(`RieszSmoothness`), this module establishes:
- algebraic and differential formulas for the ground-state eigenprojection `P₀`, ground eigenvalue
  `lam₀`, and reduced resolvent `S`, yielding quantitative `C¹`/`C²` norm bounds in terms of the
  spectral gap `Δ_min` and derivative bounds `h_max`,
- explicit construction and norm estimates for the commutator inverse
  `R_j(s) = i (S(s) B_j(s) P₀(s) - P₀(s) B_j(s) S(s))`
  solving `[-i A(s), R_j(s)] = [[K, P_j], P_j]`,
- Hilbert-space unitarity of skew-adjoint Dyson propagators, the universal gap bound
  `Δ_min ≤ 2 ‖A(s)‖`, and the Reichardt / Jansen–Ruskai–Seiler adiabatic leakage bound
  `‖(1 - P₀(1)) (X(1, 0) ψ₀)‖ ≤ 576 * h_max ^ 2 / (τ * Δ_min ^ 3)` and ground-state fidelity
  bound `1 - ε ^ 2 ≤ ‖⟪ψ₁, X(1, 0) ψ₀⟫_ℂ‖ ^ 2`,
- linear-interpolation specialization `A(s) = (1 - s) • A₀ + s • A₁`.

## Main declarations

* `ContinuousLinearMap.IsReducedResolvent`, `ContinuousLinearMap.groundAdiabaticCommutatorInv`.
* `ContinuousLinearMap.norm_sq_eq_add_norm_sq_sub_of_idem_isSelfAdjoint`,
  `ContinuousLinearMap.norm_le_one_of_idem_isSelfAdjoint`,
  `ContinuousLinearMap.gap_le_two_mul_norm_of_isReducedResolvent`.
* `ContinuousLinearMap.derivWithin_groundProj_eq`,
  `ContinuousLinearMap.derivWithin_groundEigenvalue_mul_proj`,
  `ContinuousLinearMap.abs_derivWithin_groundEigenvalue_le`,
  `ContinuousLinearMap.derivWithin_reducedResolvent_eq`,
  `ContinuousLinearMap.norm_derivWithin_groundProj_le`,
  `ContinuousLinearMap.norm_katoGenerator_binaryPartition_le`,
  `ContinuousLinearMap.norm_derivWithin_reducedResolvent_le`,
  `ContinuousLinearMap.norm_derivWithin_derivWithin_groundProj_le`.
* `ContinuousLinearMap.mul_groundAdiabaticCommutatorInv_sub`,
  `ContinuousLinearMap.contDiffOn_groundAdiabaticCommutatorInv_kato`,
  `ContinuousLinearMap.norm_groundAdiabaticCommutatorInv_kato_bounds`.
* `ContinuousLinearMap.linearPropagator_mem_unitary`,
  `ContinuousLinearMap.norm_linearPropagator_le_one_of_skewAdjoint`,
  `ContinuousLinearMap.norm_sub_proj_adiabaticPropagator_le`,
  `ContinuousLinearMap.one_sub_sq_le_adiabatic_fidelity`,
  `ContinuousLinearMap.one_sub_sq_le_adiabatic_fidelity_linearInterp`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix
open Set TauCeti

namespace ContinuousLinearMap

/-! ### Reduced Resolvent, Orthogonal Projections, and Commutator Inverse -/

section HilbertAlgebra

/-- Explicit commutator inverse `i • (S * B * P₀ - P₀ * B * S)` for the skew-adjoint generator
`-i • A` with respect to the binary spectral splitting `(P₀, 1 - P₀)`. -/
def groundAdiabaticCommutatorInv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₀ S B : H →L[ℂ] H) : H →L[ℂ] H :=
  Complex.I • (S * B * P₀ - P₀ * B * S)

/-- Unfolding lemma for `ContinuousLinearMap.groundAdiabaticCommutatorInv`. -/
theorem groundAdiabaticCommutatorInv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₀ S B : H →L[ℂ] H) :
    groundAdiabaticCommutatorInv P₀ S B = Complex.I • (S * B * P₀ - P₀ * B * S) := by
  unfold groundAdiabaticCommutatorInv; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `S : H →L[ℂ] H` is a **reduced resolvent** of `A` at eigenvalue `lam₀` with respect
to projection `P₀` if `(A - lam₀ • 1) * S = S * (A - lam₀ • 1) = 1 - P₀`, `P₀ * S = S * P₀ = 0`,
and `S` is self-adjoint. -/
structure IsReducedResolvent (A P₀ S : H →L[ℂ] H) (lam₀ : ℝ) : Prop where
  /-- Left reduced-resolvent identity `(A - lam₀ • 1) * S = 1 - P₀`. -/
  mul_left : (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) * S = 1 - P₀
  /-- Right reduced-resolvent identity `S * (A - lam₀ • 1) = 1 - P₀`. -/
  mul_right : S * (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) = 1 - P₀
  /-- Left annihilation `P₀ * S = 0`. -/
  proj_mul : P₀ * S = 0
  /-- Right annihilation `S * P₀ = 0`. -/
  mul_proj : S * P₀ = 0
  /-- Self-adjointness of `S`. -/
  isSelfAdjoint : IsSelfAdjoint S

/-- Unfolding characterization of `ContinuousLinearMap.IsReducedResolvent`. -/
@[simp, grind =]
theorem isReducedResolvent_iff {A P₀ S : H →L[ℂ] H} {lam₀ : ℝ} :
    IsReducedResolvent A P₀ S lam₀ ↔
      (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) * S = 1 - P₀ ∧
      S * (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) = 1 - P₀ ∧
      P₀ * S = 0 ∧ S * P₀ = 0 ∧ IsSelfAdjoint S :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Definition lemma for `ContinuousLinearMap.IsReducedResolvent`. -/
theorem IsReducedResolvent.def {A P₀ S : H →L[ℂ] H} {lam₀ : ℝ} :
    IsReducedResolvent A P₀ S lam₀ ↔
      (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) * S = 1 - P₀ ∧
      S * (A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) = 1 - P₀ ∧
      P₀ * S = 0 ∧ S * P₀ = 0 ∧ IsSelfAdjoint S :=
  isReducedResolvent_iff

/-- Pythagorean identity `‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2` for an orthogonal
projection `P`. -/
theorem norm_sq_eq_add_norm_sq_sub_of_idem_isSelfAdjoint {P : H →L[ℂ] H}
    (hP : P * P = P) (hP_sa : IsSelfAdjoint P) (v : H) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
  have horth : ⟪P v, (1 - P) v⟫_ℂ = 0 := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa
    change ⟪P.toLinearMap v, (1 - P) v⟫_ℂ = 0
    rw [hsym v ((1 - P) v)]
    have h0 : P ((1 - P) v) = 0 := by
      have hm : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
      simpa using DFunLike.congr_fun hm v
    change ⟪v, P ((1 - P) v)⟫_ℂ = 0
    rw [h0, inner_zero_right]
  have hsum : P v + (1 - P) v = v := by simp
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) ((1 - P) v) horth
  rw [hsum] at hsq
  simpa [pow_two] using hsq

/-- Every orthogonal projection satisfies `‖P‖ ≤ 1`. -/
theorem norm_le_one_of_idem_isSelfAdjoint {P : H →L[ℂ] H}
    (hP : P * P = P) (hP_sa : IsSelfAdjoint P) : ‖P‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [norm_sq_eq_add_norm_sq_sub_of_idem_isSelfAdjoint hP hP_sa v,
      sq_nonneg ‖(1 - P) v‖]
  nlinarith [norm_nonneg (P v), norm_nonneg v]

/-- If `A` and `P₀` are self-adjoint and `A * P₀ = lam₀ • P₀`, then `P₀ * A = lam₀ • P₀`. -/
private lemma proj_mul_eq_smul {A P₀ : H →L[ℂ] H} {lam₀ : ℝ}
    (hA_sa : IsSelfAdjoint A) (hP_sa : IsSelfAdjoint P₀) (hAP : A * P₀ = (lam₀ : ℂ) • P₀) :
    P₀ * A = (lam₀ : ℂ) • P₀ := by
  have hst := congrArg star hAP
  simp only [star_mul, hA_sa.star_eq, hP_sa.star_eq, star_smul, Complex.star_def,
    Complex.conj_ofReal] at hst
  exact hst

/-- Commutator equation `[-i A, groundAdiabaticCommutatorInv P₀ S B] = B` for any operator `B`
off-diagonal with respect to `(P₀, 1 - P₀)`. -/
theorem mul_groundAdiabaticCommutatorInv_sub {A P₀ S B : H →L[ℂ] H} {lam₀ : ℝ}
    (hA_sa : IsSelfAdjoint A) (hP_sa : IsSelfAdjoint P₀)
    (hAP : A * P₀ = (lam₀ : ℂ) • P₀) (hS : IsReducedResolvent A P₀ S lam₀)
    (hB0 : P₀ * B * P₀ = 0) (hB1 : (1 - P₀) * B * (1 - P₀) = 0) :
    let G : H →L[ℂ] H := (-Complex.I) • A
    let R : H →L[ℂ] H := groundAdiabaticCommutatorInv P₀ S B
    G * R - R * G = B := by
  intro G R
  have hPA : P₀ * A = (lam₀ : ℂ) • P₀ := proj_mul_eq_smul hA_sa hP_sa hAP
  have hAS : A * S = 1 - P₀ + (lam₀ : ℂ) • S := by
    have h := hS.mul_left
    rw [sub_mul, smul_mul_assoc, one_mul] at h
    exact eq_add_of_sub_eq h
  have hSA : S * A = 1 - P₀ + (lam₀ : ℂ) • S := by
    have h := hS.mul_right
    rw [mul_sub, mul_smul_comm, mul_one] at h
    exact eq_add_of_sub_eq h
  have hGR : G * R - R * G = A * (S * B * P₀ - P₀ * B * S) - (S * B * P₀ - P₀ * B * S) * A := by
    dsimp only [G, R]
    rw [groundAdiabaticCommutatorInv_def, smul_mul_smul_comm, smul_mul_smul_comm]
    have hII : (-Complex.I) * Complex.I = 1 := by simp
    have hII' : Complex.I * (-Complex.I) = 1 := by simp
    rw [hII, hII', one_smul, one_smul]
  have hcomm : A * (S * B * P₀ - P₀ * B * S) - (S * B * P₀ - P₀ * B * S) * A =
      (1 - P₀) * B * P₀ + P₀ * B * (1 - P₀) := by
    calc A * (S * B * P₀ - P₀ * B * S) - (S * B * P₀ - P₀ * B * S) * A
        = ((A * S) * B * P₀ - (A * P₀) * B * S) -
            (S * B * (P₀ * A) - P₀ * B * (S * A)) := by
              simp only [mul_sub, sub_mul, mul_assoc]
      _ = ((1 - P₀ + (lam₀ : ℂ) • S) * B * P₀ - ((lam₀ : ℂ) • P₀) * B * S) -
            (S * B * ((lam₀ : ℂ) • P₀) - P₀ * B * (1 - P₀ + (lam₀ : ℂ) • S)) := by
              rw [hAS, hAP, hPA, hSA]
      _ = (1 - P₀) * B * P₀ + P₀ * B * (1 - P₀) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
  have hB_decomp : (1 - P₀) * B * P₀ + P₀ * B * (1 - P₀) = B := by
    have h1 : B = (P₀ + (1 - P₀)) * B * (P₀ + (1 - P₀)) := by
      rw [add_sub_cancel, one_mul, mul_one]
    calc (1 - P₀) * B * P₀ + P₀ * B * (1 - P₀)
        = P₀ * B * P₀ + (1 - P₀) * B * P₀ +
            (P₀ * B * (1 - P₀) + (1 - P₀) * B * (1 - P₀)) := by
            rw [hB0, hB1]; abel
      _ = (P₀ + (1 - P₀)) * B * (P₀ + (1 - P₀)) := by
            simp only [add_mul, mul_add, mul_assoc]
      _ = B := h1.symm
  rw [hGR, hcomm, hB_decomp]

/-- Universal spectral-gap bound `Δ ≤ 2 ‖A‖` whenever `P₀` is an idempotent eigenprojection with
`P₀ ≠ 0`, `1 - P₀ ≠ 0`, and `‖S‖ ≤ Δ⁻¹` for a reduced resolvent `S` of `A` at `lam₀`. -/
theorem gap_le_two_mul_norm_of_isReducedResolvent {A P₀ S : H →L[ℂ] H} {lam₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hP_idem : P₀ * P₀ = P₀) (hP_ne : P₀ ≠ 0) (hQ_ne : 1 - P₀ ≠ 0)
    (hAP : A * P₀ = (lam₀ : ℂ) • P₀) (hS : IsReducedResolvent A P₀ S lam₀)
    (hS_norm : ‖S‖ ≤ Δ⁻¹) : Δ ≤ 2 * ‖A‖ := by
  have hlam_le : |lam₀| ≤ ‖A‖ := by
    have hpos : 0 < ‖P₀‖ := norm_pos_iff.mpr hP_ne
    have h1 : |lam₀| * ‖P₀‖ = ‖(lam₀ : ℂ) • P₀‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖A * P₀‖ ≤ ‖A‖ * ‖P₀‖ := norm_mul_le A P₀
    rw [hAP, ← h1] at h2
    exact le_of_mul_le_mul_right h2 hpos
  have hQ_pos : 0 < ‖1 - P₀‖ := norm_pos_iff.mpr hQ_ne
  have hQ_idem : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hP_idem]; abel
  have hQ_ge : 1 ≤ ‖1 - P₀‖ := by
    have hsq : ‖1 - P₀‖ ≤ ‖1 - P₀‖ * ‖1 - P₀‖ := by
      simpa only [hQ_idem] using norm_mul_le (1 - P₀) (1 - P₀)
    nlinarith
  have h1 : ‖1 - P₀‖ ≤ (‖A‖ + |lam₀|) * ‖S‖ := by
    have hmul : ‖(A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)) * S‖ ≤
        ‖A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)‖ * ‖S‖ := norm_mul_le _ _
    rw [hS.mul_left] at hmul
    have hsub : ‖A - (lam₀ : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + |lam₀| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
      nlinarith [abs_nonneg lam₀]
    exact hmul.trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg S))
  have h2 : 1 ≤ (2 * ‖A‖) * Δ⁻¹ := by
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
    have hbound1 : (‖A‖ + |lam₀|) * ‖S‖ ≤ (2 * ‖A‖) * Δ⁻¹ := by
      calc (‖A‖ + |lam₀|) * ‖S‖ ≤ (2 * ‖A‖) * ‖S‖ := by nlinarith [norm_nonneg S]
        _ ≤ (2 * ‖A‖) * Δ⁻¹ := mul_le_mul_of_nonneg_left hS_norm (by linarith)
    exact hQ_ge.trans (h1.trans hbound1)
  have h3 := mul_le_mul_of_nonneg_right h2 hΔ.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hΔ.ne', mul_one] at h3
  exact h3

end HilbertAlgebra

/-! ### Differential Formulas and Quantitative Derivative Bounds -/

section DerivativeBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Differentiating `(A s - lam₀ s • 1) * P₀ s = 0` gives
`P₀'(s) = -(S s * A'(s) * P₀ s + P₀ s * A'(s) * S s)`. -/
theorem derivWithin_groundProj_eq {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s) :
    derivWithin P₀ (Icc a b) s =
      -(S s * derivWithin A (Icc a b) s * P₀ s + P₀ s * derivWithin A (Icc a b) s * S s) := by
  have hu := uniqueDiffOn_Icc hab s hs
  let D : ℝ → H →L[ℂ] H := fun r ↦ A r - (lam₀ r : ℂ) • (1 : H →L[ℂ] H)
  have hD_diff : HasDerivWithinAt D
      (derivWithin A (Icc a b) s -
        (((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • (1 : H →L[ℂ] H))) (Icc a b) s := by
    have hlamc : HasDerivWithinAt (fun r ↦ (lam₀ r : ℂ))
        ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) (Icc a b) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hlam_diff.hasDerivWithinAt
    have hsm := hlamc.smul_const (1 : H →L[ℂ] H)
    exact hA_diff.hasDerivWithinAt.sub hsm
  have hDP0 : ∀ r ∈ Icc a b, D r * P₀ r = 0 := fun r hr ↦ by
    dsimp only [D]
    rw [sub_mul, smul_mul_assoc, one_mul, hAP r hr, sub_self]
  have hd0 : (derivWithin A (Icc a b) s - ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1) * P₀ s +
      D s * derivWithin P₀ (Icc a b) s = 0 := by
    have h1 := (hD_diff.mul hP_diff.hasDerivWithinAt).derivWithin hu
    have h2 : HasDerivWithinAt (fun r ↦ D r * P₀ r) 0 (Icc a b) s :=
      (hasDerivWithinAt_const s (Icc a b) (0 : H →L[ℂ] H)).congr
        (fun r hr ↦ hDP0 r hr) (hDP0 s hs)
    exact h1.symm.trans (h2.derivWithin hu)
  have hleft : (1 - P₀ s) * derivWithin P₀ (Icc a b) s =
      -(S s * derivWithin A (Icc a b) s * P₀ s) := by
    have hm := congrArg (S s * ·) hd0
    rw [mul_zero, mul_add, ← mul_assoc (S s) (D s), (hS s hs).mul_right, sub_mul, mul_sub,
      smul_mul_assoc, one_mul, mul_smul_comm, (hS s hs).mul_proj, smul_zero, sub_zero,
      ← mul_assoc] at hm
    exact eq_neg_of_add_eq_zero_right hm
  have hP'_sa : IsSelfAdjoint (derivWithin P₀ (Icc a b) s) := by
    have hst : HasDerivWithinAt P₀ (star (derivWithin P₀ (Icc a b) s)) (Icc a b) s :=
      hP_diff.hasDerivWithinAt.star.congr (fun r hr ↦ (hP_sa r hr).star_eq.symm)
        (hP_sa s hs).star_eq.symm
    exact (hst.derivWithin hu).symm
  have hA'_sa : IsSelfAdjoint (derivWithin A (Icc a b) s) := by
    have hst : HasDerivWithinAt A (star (derivWithin A (Icc a b) s)) (Icc a b) s :=
      hA_diff.hasDerivWithinAt.star.congr (fun r hr ↦ (hA_sa r hr).star_eq.symm)
        (hA_sa s hs).star_eq.symm
    exact (hst.derivWithin hu).symm
  have hleib := hasDerivWithinAt_idem_eq hu hP_idem hs hP_diff.hasDerivWithinAt
  have hP'P : derivWithin P₀ (Icc a b) s * P₀ s = -(S s * derivWithin A (Icc a b) s * P₀ s) := by
    have hsub : (1 - P₀ s) * derivWithin P₀ (Icc a b) s = derivWithin P₀ (Icc a b) s * P₀ s := by
      rw [sub_mul, one_mul]; nth_rw 1 [hleib]; abel
    rw [← hsub, hleft]
  have hPP' : P₀ s * derivWithin P₀ (Icc a b) s = -(P₀ s * derivWithin A (Icc a b) s * S s) := by
    have hst := congrArg star hP'P
    rw [star_mul, star_neg, star_mul, star_mul, (hP_sa s hs).star_eq, hP'_sa.star_eq,
      hA'_sa.star_eq, (hS s hs).isSelfAdjoint.star_eq] at hst
    rwa [← mul_assoc (P₀ s) (derivWithin A (Icc a b) s) (S s)] at hst
  calc derivWithin P₀ (Icc a b) s
      = derivWithin P₀ (Icc a b) s * P₀ s + P₀ s * derivWithin P₀ (Icc a b) s := hleib
    _ = -(S s * derivWithin A (Icc a b) s * P₀ s) +
          -(P₀ s * derivWithin A (Icc a b) s * S s) := by rw [hP'P, hPP']
    _ = -(S s * derivWithin A (Icc a b) s * P₀ s + P₀ s * derivWithin A (Icc a b) s * S s) := by
          abel

/-- Hellmann–Feynman derivative identity `lam₀'(s) • P₀ s = P₀ s * A'(s) * P₀ s`. -/
theorem derivWithin_groundEigenvalue_mul_proj {A P₀ : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s) :
    ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • P₀ s = P₀ s * derivWithin A (Icc a b) s * P₀ s := by
  have hu := uniqueDiffOn_Icc hab s hs
  have h1 : HasDerivWithinAt (fun r ↦ A r * P₀ r)
      (derivWithin A (Icc a b) s * P₀ s + A s * derivWithin P₀ (Icc a b) s) (Icc a b) s :=
    hA_diff.hasDerivWithinAt.mul hP_diff.hasDerivWithinAt
  have hlamc : HasDerivWithinAt (fun r ↦ (lam₀ r : ℂ))
      ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) (Icc a b) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hlam_diff.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun r ↦ (lam₀ r : ℂ) • P₀ r)
      ((lam₀ s : ℂ) • derivWithin P₀ (Icc a b) s +
        ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • P₀ s)
      (Icc a b) s :=
    hlamc.smul hP_diff.hasDerivWithinAt
  have heq : derivWithin A (Icc a b) s * P₀ s + A s * derivWithin P₀ (Icc a b) s =
      (lam₀ s : ℂ) • derivWithin P₀ (Icc a b) s +
        ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • P₀ s :=
    (h1.derivWithin hu).symm.trans <|
      ((h2.congr (fun r hr ↦ hAP r hr) (hAP s hs)).derivWithin hu)
  have hm := congrArg (P₀ s * ·) heq
  have hPA : P₀ s * A s = (lam₀ s : ℂ) • P₀ s :=
    proj_mul_eq_smul (hA_sa s hs) (hP_sa s hs) (hAP s hs)
  rw [mul_add, mul_add, ← mul_assoc (P₀ s) (A s), hPA, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, hP_idem s hs, ← mul_assoc] at hm
  rw [add_comm] at hm
  exact (add_left_cancel hm).symm

/-- Hellmann–Feynman bound `|lam₀'(s)| ≤ ‖A'(s)‖` whenever `P₀ s ≠ 0`. -/
theorem abs_derivWithin_groundEigenvalue_le {A P₀ : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s)
    (hP_ne : P₀ s ≠ 0) :
    |derivWithin lam₀ (Icc a b) s| ≤ ‖derivWithin A (Icc a b) s‖ := by
  have heq := derivWithin_groundEigenvalue_mul_proj hab hs hA_sa hP_idem hP_sa hAP
    hA_diff hP_diff hlam_diff
  have hpos : 0 < ‖P₀ s‖ := norm_pos_iff.mpr hP_ne
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have h1 : |derivWithin lam₀ (Icc a b) s| * ‖P₀ s‖ =
      ‖((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • P₀ s‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖P₀ s * derivWithin A (Icc a b) s * P₀ s‖ ≤
      ‖derivWithin A (Icc a b) s‖ * ‖P₀ s‖ := by
    calc ‖P₀ s * derivWithin A (Icc a b) s * P₀ s‖
        ≤ ‖P₀ s * derivWithin A (Icc a b) s‖ * ‖P₀ s‖ := norm_mul_le _ _
      _ ≤ (‖P₀ s‖ * ‖derivWithin A (Icc a b) s‖) * ‖P₀ s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖derivWithin A (Icc a b) s‖) * ‖P₀ s‖ := by
            gcongr
      _ = ‖derivWithin A (Icc a b) s‖ * ‖P₀ s‖ := by rw [one_mul]
  rw [← heq, ← h1] at h2
  exact le_of_mul_le_mul_right h2 hpos

/-- Norm bound `‖P₀'(s)‖ ≤ 2 * ‖A'(s)‖ / Δ` for the ground-state eigenprojection derivative. -/
theorem norm_derivWithin_groundProj_le {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s Δ : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (_hΔ : 0 < Δ)
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hS_norm : ‖S s‖ ≤ Δ⁻¹)
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s) :
    ‖derivWithin P₀ (Icc a b) s‖ ≤ 2 * ‖derivWithin A (Icc a b) s‖ / Δ := by
  rw [derivWithin_groundProj_eq hab hs hA_sa hP_idem hP_sa hAP hS hA_diff hP_diff hlam_diff,
    norm_neg]
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have h1 : ‖S s * derivWithin A (Icc a b) s * P₀ s‖ ≤ Δ⁻¹ * ‖derivWithin A (Icc a b) s‖ := by
    calc ‖S s * derivWithin A (Icc a b) s * P₀ s‖
        ≤ ‖S s * derivWithin A (Icc a b) s‖ * ‖P₀ s‖ := norm_mul_le _ _
      _ ≤ (‖S s‖ * ‖derivWithin A (Icc a b) s‖) * 1 := by
            gcongr; exact norm_mul_le _ _
      _ ≤ (Δ⁻¹ * ‖derivWithin A (Icc a b) s‖) * 1 := by gcongr
      _ = Δ⁻¹ * ‖derivWithin A (Icc a b) s‖ := mul_one _
  have h2 : ‖P₀ s * derivWithin A (Icc a b) s * S s‖ ≤ Δ⁻¹ * ‖derivWithin A (Icc a b) s‖ := by
    calc ‖P₀ s * derivWithin A (Icc a b) s * S s‖
        ≤ ‖P₀ s * derivWithin A (Icc a b) s‖ * ‖S s‖ := norm_mul_le _ _
      _ ≤ (1 * ‖derivWithin A (Icc a b) s‖) * Δ⁻¹ := by
            gcongr; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hP_le (norm_nonneg _))
      _ = Δ⁻¹ * ‖derivWithin A (Icc a b) s‖ := by ring
  exact (norm_add_le _ _).trans (by rw [div_eq_mul_inv]; linarith)

/-- Norm bound `‖K(s)‖ ≤ 2 * ‖P₀'(s)‖` for the binary Kato generator of an orthogonal projection. -/
theorem norm_katoGenerator_binaryPartition_le {P₀ : ℝ → H →L[ℂ] H} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s) :
    ‖katoGenerator (fun j r ↦ binaryPartition (P₀ r) j) a b s‖ ≤
      2 * ‖derivWithin P₀ (Icc a b) s‖ := by
  rw [katoGenerator_binaryPartition hab hP_idem hs hP_diff]
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have h1 : ‖derivWithin P₀ (Icc a b) s * P₀ s‖ ≤ ‖derivWithin P₀ (Icc a b) s‖ :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (derivWithin P₀ (Icc a b) s)])
  have h2 : ‖P₀ s * derivWithin P₀ (Icc a b) s‖ ≤ ‖derivWithin P₀ (Icc a b) s‖ :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (derivWithin P₀ (Icc a b) s)])
  exact (norm_sub_le _ _).trans (by linarith)

/-- Explicit derivative identity for the reduced resolvent `S`:
`S'(s) = -S s * (A'(s) - lam₀'(s) • 1) * S s - S s * P₀'(s) * P₀ s - P₀ s * P₀'(s) * S s`. -/
theorem derivWithin_reducedResolvent_eq {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hS_diff : DifferentiableWithinAt ℝ S (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s) :
    derivWithin S (Icc a b) s =
      -S s * (derivWithin A (Icc a b) s - ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1) * S s -
        S s * derivWithin P₀ (Icc a b) s * P₀ s -
        P₀ s * derivWithin P₀ (Icc a b) s * S s := by
  have hu := uniqueDiffOn_Icc hab s hs
  let D : ℝ → H →L[ℂ] H := fun r ↦ A r - (lam₀ r : ℂ) • (1 : H →L[ℂ] H)
  let D' : H →L[ℂ] H :=
    derivWithin A (Icc a b) s - ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1
  have hD_diff : HasDerivWithinAt D D' (Icc a b) s := by
    have hlamc : HasDerivWithinAt (fun r ↦ (lam₀ r : ℂ))
        ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) (Icc a b) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s hlam_diff.hasDerivWithinAt
    exact hA_diff.hasDerivWithinAt.sub (hlamc.smul_const (1 : H →L[ℂ] H))
  have hDS_eq : D' * S s + D s * derivWithin S (Icc a b) s = -derivWithin P₀ (Icc a b) s := by
    have h1 := (hD_diff.mul hS_diff.hasDerivWithinAt).derivWithin hu
    have h2 : HasDerivWithinAt (fun r ↦ D r * S r) (-derivWithin P₀ (Icc a b) s) (Icc a b) s :=
      (hP_diff.hasDerivWithinAt.const_sub 1).congr
        (fun r hr ↦ (hS r hr).mul_left) (hS s hs).mul_left
    exact h1.symm.trans (h2.derivWithin hu)
  have hPS_eq : derivWithin P₀ (Icc a b) s * S s + P₀ s * derivWithin S (Icc a b) s = 0 := by
    have h1 := (hP_diff.hasDerivWithinAt.mul hS_diff.hasDerivWithinAt).derivWithin hu
    have h2 : HasDerivWithinAt (fun r ↦ P₀ r * S r) 0 (Icc a b) s :=
      (hasDerivWithinAt_const s (Icc a b) (0 : H →L[ℂ] H)).congr
        (fun r hr ↦ (hS r hr).proj_mul) (hS s hs).proj_mul
    exact h1.symm.trans (h2.derivWithin hu)
  have hPS' : P₀ s * derivWithin S (Icc a b) s = -(P₀ s * derivWithin P₀ (Icc a b) s * S s) := by
    have h0 : P₀ s * derivWithin S (Icc a b) s = -(derivWithin P₀ (Icc a b) s * S s) :=
      eq_neg_of_add_eq_zero_right hPS_eq
    have hleib := hasDerivWithinAt_idem_eq hu hP_idem hs hP_diff.hasDerivWithinAt
    have h1 : derivWithin P₀ (Icc a b) s * S s = P₀ s * derivWithin P₀ (Icc a b) s * S s := by
      nth_rw 1 [hleib]
      rw [add_mul, mul_assoc (derivWithin P₀ (Icc a b) s), (hS s hs).proj_mul, mul_zero, zero_add]
    rw [h0, h1]
  have hQS' : (1 - P₀ s) * derivWithin S (Icc a b) s =
      -S s * D' * S s - S s * derivWithin P₀ (Icc a b) s * P₀ s := by
    have hm := congrArg (S s * ·) hDS_eq
    rw [mul_add, ← mul_assoc (S s) (D s), (hS s hs).mul_right, mul_neg] at hm
    have h1 : (1 - P₀ s) * derivWithin S (Icc a b) s =
        -(S s * D' * S s) - S s * derivWithin P₀ (Icc a b) s := by
      have := eq_sub_of_add_eq' hm
      simpa [mul_assoc, sub_eq_add_neg, add_comm] using this
    have hleib := hasDerivWithinAt_idem_eq hu hP_idem hs hP_diff.hasDerivWithinAt
    have h2 : S s * derivWithin P₀ (Icc a b) s = S s * derivWithin P₀ (Icc a b) s * P₀ s := by
      nth_rw 1 [hleib]
      rw [mul_add, ← mul_assoc (S s) (P₀ s), (hS s hs).mul_proj, zero_mul, add_zero, mul_assoc]
    rw [h1]; nth_rw 1 [h2]; rw [neg_mul, neg_mul]
  calc derivWithin S (Icc a b) s
      = P₀ s * derivWithin S (Icc a b) s + (1 - P₀ s) * derivWithin S (Icc a b) s := by
          rw [sub_mul, one_mul]; abel
    _ = -(P₀ s * derivWithin P₀ (Icc a b) s * S s) +
          (-S s * D' * S s - S s * derivWithin P₀ (Icc a b) s * P₀ s) := by rw [hPS', hQS']
    _ = -S s * D' * S s - S s * derivWithin P₀ (Icc a b) s * P₀ s -
          P₀ s * derivWithin P₀ (Icc a b) s * S s := by abel

/-- Norm bound `‖S'(s)‖ ≤ 6 * ‖A'(s)‖ / Δ ^ 2` when `P₀ s ≠ 0`. -/
theorem norm_derivWithin_reducedResolvent_le {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {a b s Δ : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b) (hΔ : 0 < Δ)
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hS_norm : ‖S s‖ ≤ Δ⁻¹) (hP_ne : P₀ s ≠ 0)
    (hA_diff : DifferentiableWithinAt ℝ A (Icc a b) s)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s)
    (hS_diff : DifferentiableWithinAt ℝ S (Icc a b) s)
    (hlam_diff : DifferentiableWithinAt ℝ lam₀ (Icc a b) s) :
    ‖derivWithin S (Icc a b) s‖ ≤ 6 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by
  rw [derivWithin_reducedResolvent_eq hab hs hP_idem hS hA_diff hP_diff hS_diff hlam_diff]
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have hlam'_le : |derivWithin lam₀ (Icc a b) s| ≤ ‖derivWithin A (Icc a b) s‖ :=
    abs_derivWithin_groundEigenvalue_le hab hs hA_sa hP_idem hP_sa hAP
      hA_diff hP_diff hlam_diff hP_ne
  have hP'_le : ‖derivWithin P₀ (Icc a b) s‖ ≤ 2 * ‖derivWithin A (Icc a b) s‖ / Δ :=
    norm_derivWithin_groundProj_le hab hs hΔ hA_sa hP_idem hP_sa hAP hS hS_norm
      hA_diff hP_diff hlam_diff
  have hD'_le : ‖derivWithin A (Icc a b) s - ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) •
      (1 : H →L[ℂ] H)‖ ≤ 2 * ‖derivWithin A (Icc a b) s‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
    nlinarith [abs_nonneg (derivWithin lam₀ (Icc a b) s)]
  have h1 :
      ‖-S s * (derivWithin A (Icc a b) s - ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1) * S s‖ ≤
        2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by
    calc ‖-S s * (derivWithin A (Icc a b) s -
            ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1) * S s‖
        ≤ ‖-S s * (derivWithin A (Icc a b) s -
            ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1)‖ * ‖S s‖ := norm_mul_le _ _
      _ ≤ (‖S s‖ * ‖derivWithin A (Icc a b) s -
            ((derivWithin lam₀ (Icc a b) s : ℝ) : ℂ) • 1‖) * ‖S s‖ := by
            gcongr; simpa only [norm_neg] using norm_mul_le (-S s) _
      _ ≤ (Δ⁻¹ * (2 * ‖derivWithin A (Icc a b) s‖)) * Δ⁻¹ := by gcongr
      _ = 2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by ring
  have h2 : ‖S s * derivWithin P₀ (Icc a b) s * P₀ s‖ ≤
      2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by
    calc ‖S s * derivWithin P₀ (Icc a b) s * P₀ s‖
        ≤ ‖S s * derivWithin P₀ (Icc a b) s‖ * ‖P₀ s‖ := norm_mul_le _ _
      _ ≤ (‖S s‖ * ‖derivWithin P₀ (Icc a b) s‖) * 1 := by
            gcongr; exact norm_mul_le _ _
      _ ≤ (Δ⁻¹ * (2 * ‖derivWithin A (Icc a b) s‖ / Δ)) * 1 := by gcongr
      _ = 2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by ring
  have h3 : ‖P₀ s * derivWithin P₀ (Icc a b) s * S s‖ ≤
      2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by
    calc ‖P₀ s * derivWithin P₀ (Icc a b) s * S s‖
        ≤ ‖P₀ s * derivWithin P₀ (Icc a b) s‖ * ‖S s‖ := norm_mul_le _ _
      _ ≤ (‖P₀ s‖ * ‖derivWithin P₀ (Icc a b) s‖) * ‖S s‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * (2 * ‖derivWithin A (Icc a b) s‖ / Δ)) * Δ⁻¹ := by gcongr
      _ = 2 * ‖derivWithin A (Icc a b) s‖ / Δ ^ 2 := by ring
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3).trans
    (by ring_nf; rfl))

/-- Second-derivative norm bound
`‖P₀''(s)‖ ≤ 2 * ‖A''(s)‖ / Δ + 16 * ‖A'(s)‖ ^ 2 / Δ ^ 2`. -/
theorem norm_derivWithin_derivWithin_groundProj_le {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ}
    {a b s Δ : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hΔ : 0 < Δ)
    (hA_reg : ContDiffOn ℝ 2 A (Icc a b)) (hP_reg : ContDiffOn ℝ 2 P₀ (Icc a b))
    (hS_reg : ContDiffOn ℝ 1 S (Icc a b)) (hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc a b))
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hS_norm : ‖S s‖ ≤ Δ⁻¹) (hP_ne : P₀ s ≠ 0) :
    ‖derivWithin (derivWithin P₀ (Icc a b)) (Icc a b) s‖ ≤
      2 * ‖derivWithin (derivWithin A (Icc a b)) (Icc a b) s‖ / Δ +
        16 * ‖derivWithin A (Icc a b) s‖ ^ 2 / Δ ^ 2 := by
  have hu := uniqueDiffOn_Icc hab s hs
  have hA'_reg : ContDiffOn ℝ 1 (derivWithin A (Icc a b)) (Icc a b) :=
    hA_reg.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hA_d : DifferentiableWithinAt ℝ A (Icc a b) s :=
    hA_reg.differentiableOn (by norm_num) s hs
  have hA'_d : DifferentiableWithinAt ℝ (derivWithin A (Icc a b)) (Icc a b) s :=
    hA'_reg.differentiableOn one_ne_zero s hs
  have hP_d : DifferentiableWithinAt ℝ P₀ (Icc a b) s :=
    hP_reg.differentiableOn (by norm_num) s hs
  have hS_d : DifferentiableWithinAt ℝ S (Icc a b) s :=
    hS_reg.differentiableOn one_ne_zero s hs
  have hlam_d : DifferentiableWithinAt ℝ lam₀ (Icc a b) s :=
    hlam_reg.differentiableOn one_ne_zero s hs
  have hEq : EqOn (derivWithin P₀ (Icc a b))
      (fun r ↦ -(S r * derivWithin A (Icc a b) r * P₀ r +
        P₀ r * derivWithin A (Icc a b) r * S r)) (Icc a b) := fun r hr ↦
    derivWithin_groundProj_eq hab hr hA_sa hP_idem hP_sa hAP hS
      (hA_reg.differentiableOn (by norm_num) r hr)
      (hP_reg.differentiableOn (by norm_num) r hr)
      (hlam_reg.differentiableOn one_ne_zero r hr)
  set A1 := derivWithin A (Icc a b) s
  set A2 := derivWithin (derivWithin A (Icc a b)) (Icc a b) s
  set P1 := derivWithin P₀ (Icc a b) s
  set S1 := derivWithin S (Icc a b) s
  have hd1 := ((hS_d.hasDerivWithinAt.mul hA'_d.hasDerivWithinAt).mul hP_d.hasDerivWithinAt)
  have hd2 := ((hP_d.hasDerivWithinAt.mul hA'_d.hasDerivWithinAt).mul hS_d.hasDerivWithinAt)
  have hd := (hd1.add hd2).neg
  dsimp only [Pi.mul_apply] at hd
  change HasDerivWithinAt
    (fun r ↦ -(S r * derivWithin A (Icc a b) r * P₀ r + P₀ r * derivWithin A (Icc a b) r * S r))
    (-((S1 * A1 + S s * A2) * P₀ s + S s * A1 * P1 +
      ((P1 * A1 + P₀ s * A2) * S s + P₀ s * A1 * S1)))
    (Icc a b) s at hd
  rw [derivWithin_congr hEq (hEq hs), hd.derivWithin hu, norm_neg]
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have hP'_le : ‖P1‖ ≤ 2 * ‖A1‖ / Δ :=
    norm_derivWithin_groundProj_le hab hs hΔ hA_sa hP_idem hP_sa hAP hS hS_norm hA_d hP_d hlam_d
  have hS'_le : ‖S1‖ ≤ 6 * ‖A1‖ / Δ ^ 2 :=
    norm_derivWithin_reducedResolvent_le hab hs hΔ hA_sa hP_idem hP_sa hAP hS hS_norm hP_ne
      hA_d hP_d hS_d hlam_d
  have hterm : ∀ X Y Z : H →L[ℂ] H, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hb1 : ‖(S1 * A1 + S s * A2) * P₀ s + S s * A1 * P1‖ ≤
      ‖A2‖ / Δ + 8 * ‖A1‖ ^ 2 / Δ ^ 2 := by
    have h1a : ‖S1 * A1 * P₀ s‖ ≤ 6 * ‖A1‖ ^ 2 / Δ ^ 2 := by
      calc ‖S1 * A1 * P₀ s‖ ≤ ‖S1‖ * ‖A1‖ * ‖P₀ s‖ := hterm _ _ _
        _ ≤ (6 * ‖A1‖ / Δ ^ 2) * ‖A1‖ * 1 := by gcongr
        _ = 6 * ‖A1‖ ^ 2 / Δ ^ 2 := by ring
    have h1b : ‖S s * A2 * P₀ s‖ ≤ ‖A2‖ / Δ := by
      calc ‖S s * A2 * P₀ s‖ ≤ ‖S s‖ * ‖A2‖ * ‖P₀ s‖ := hterm _ _ _
        _ ≤ Δ⁻¹ * ‖A2‖ * 1 := by gcongr
        _ = ‖A2‖ / Δ := by ring
    have h1c : ‖S s * A1 * P1‖ ≤ 2 * ‖A1‖ ^ 2 / Δ ^ 2 := by
      have h0 : 0 ≤ ‖S s‖ * ‖A1‖ := by positivity
      calc ‖S s * A1 * P1‖ ≤ ‖S s‖ * ‖A1‖ * ‖P1‖ := hterm _ _ _
        _ ≤ Δ⁻¹ * ‖A1‖ * (2 * ‖A1‖ / Δ) := by gcongr
        _ = 2 * ‖A1‖ ^ 2 / Δ ^ 2 := by ring
    rw [add_mul]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1a h1b))
      h1c)).trans_eq (by ring)
  have hb2 : ‖(P1 * A1 + P₀ s * A2) * S s + P₀ s * A1 * S1‖ ≤
      ‖A2‖ / Δ + 8 * ‖A1‖ ^ 2 / Δ ^ 2 := by
    have h2a : ‖P1 * A1 * S s‖ ≤ 2 * ‖A1‖ ^ 2 / Δ ^ 2 := by
      have h0 : 0 ≤ 2 * ‖A1‖ / Δ * ‖A1‖ := by positivity
      calc ‖P1 * A1 * S s‖ ≤ ‖P1‖ * ‖A1‖ * ‖S s‖ := hterm _ _ _
        _ ≤ (2 * ‖A1‖ / Δ) * ‖A1‖ * Δ⁻¹ := by gcongr
        _ = 2 * ‖A1‖ ^ 2 / Δ ^ 2 := by ring
    have h2b : ‖P₀ s * A2 * S s‖ ≤ ‖A2‖ / Δ := by
      calc ‖P₀ s * A2 * S s‖ ≤ ‖P₀ s‖ * ‖A2‖ * ‖S s‖ := hterm _ _ _
        _ ≤ 1 * ‖A2‖ * Δ⁻¹ := by gcongr
        _ = ‖A2‖ / Δ := by ring
    have h2c : ‖P₀ s * A1 * S1‖ ≤ 6 * ‖A1‖ ^ 2 / Δ ^ 2 := by
      calc ‖P₀ s * A1 * S1‖ ≤ ‖P₀ s‖ * ‖A1‖ * ‖S1‖ := hterm _ _ _
        _ ≤ 1 * ‖A1‖ * (6 * ‖A1‖ / Δ ^ 2) := by gcongr
        _ = 6 * ‖A1‖ ^ 2 / Δ ^ 2 := by ring
    rw [add_mul]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h2a h2b))
      h2c)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)

/-- For the binary partition `P = binaryPartition ∘ P₀` and Kato generator `K`, the double
commutator `[[K, P_j], P_j]` equals `K` for both `j = 0` and `j = 1`, and is off-diagonal with
respect to `(P₀, 1 - P₀)`. -/
private lemma doubleComm_kato_binaryPartition_eq {P₀ : ℝ → H →L[ℂ] H} {a b s : ℝ}
    (hab : a < b) (hs : s ∈ Icc a b)
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_diff : DifferentiableWithinAt ℝ P₀ (Icc a b) s) (j : Fin 2) :
    let P : Fin 2 → ℝ → H →L[ℂ] H := fun k r ↦ binaryPartition (P₀ r) k
    let K : H →L[ℂ] H := katoGenerator P a b s
    ((K * P j s - P j s * K) * P j s - P j s * (K * P j s - P j s * K) = K) ∧
      (P₀ s * K * P₀ s = 0 ∧ (1 - P₀ s) * K * (1 - P₀ s) = 0) := by
  intro P K
  let _ := ‹CompleteSpace H›
  have hpart : ∀ r ∈ Icc a b, IsProjectionPartition (fun k ↦ P k r) := fun r hr ↦
    isProjectionPartition_binaryPartition (hP_idem r hr)
  have hdiff : ∀ k, DifferentiableWithinAt ℝ (P k) (Icc a b) s := fun k ↦ by
    fin_cases k
    · simpa [P, binaryPartition_zero] using hP_diff
    · simpa [P, binaryPartition_one] using hP_diff.const_sub 1
  have hKoff : IsOffDiagonal (fun k ↦ P k s) K :=
    isOffDiagonal_katoGenerator hab hpart hs hdiff
  rw [isOffDiagonal_def] at hKoff
  have h0 : P₀ s * K * P₀ s = 0 := by simpa [P, binaryPartition_zero] using hKoff 0
  have h1 : (1 - P₀ s) * K * (1 - P₀ s) = 0 := by simpa [P, binaryPartition_one] using hKoff 1
  refine ⟨?_, h0, h1⟩
  have hPj2 : P j s * P j s = P j s := (hpart s hs).mul_self j
  have hPjK : P j s * K * P j s = 0 := hKoff j
  have hK_eq : K = K * P j s + P j s * K := by
    have hsum : P 0 s + P 1 s = 1 := by
      have := (hpart s hs).sum_eq_one
      rwa [Fin.sum_univ_two] at this
    have hKdecomp : K = P 0 s * K * P 1 s + P 1 s * K * P 0 s := by
      calc K = (P 0 s + P 1 s) * K * (P 0 s + P 1 s) := by rw [hsum, one_mul, mul_one]
        _ = P 0 s * K * P 0 s + P 0 s * K * P 1 s +
              (P 1 s * K * P 0 s + P 1 s * K * P 1 s) := by
                simp only [add_mul, mul_add, mul_assoc]; abel
        _ = P 0 s * K * P 1 s + P 1 s * K * P 0 s := by rw [hKoff 0, hKoff 1]; abel
    have hP0_mul_K : P 0 s * K = P 0 s * K * P 1 s := by
      calc P 0 s * K = P 0 s * (P 0 s * K * P 1 s + P 1 s * K * P 0 s) := by
              conv_lhs => rw [hKdecomp]
        _ = (P 0 s * P 0 s) * K * P 1 s + (P 0 s * P 1 s) * K * P 0 s := by
              simp only [mul_add, mul_assoc]
        _ = P 0 s * K * P 1 s := by
              rw [(hpart s hs).mul_self 0,
                (hpart s hs).mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1),
                zero_mul, zero_mul, add_zero]
    have hK_mul_P0 : K * P 0 s = P 1 s * K * P 0 s := by
      calc K * P 0 s = (P 0 s * K * P 1 s + P 1 s * K * P 0 s) * P 0 s := by
              conv_lhs => rw [hKdecomp]
        _ = P 0 s * K * (P 1 s * P 0 s) + P 1 s * K * (P 0 s * P 0 s) := by
              simp only [add_mul, mul_assoc]
        _ = P 1 s * K * P 0 s := by
              rw [(hpart s hs).mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero,
                zero_add, (hpart s hs).mul_self 0]
    have hP1_mul_K : P 1 s * K = P 1 s * K * P 0 s := by
      calc P 1 s * K = P 1 s * (P 0 s * K * P 1 s + P 1 s * K * P 0 s) := by
              conv_lhs => rw [hKdecomp]
        _ = (P 1 s * P 0 s) * K * P 1 s + (P 1 s * P 1 s) * K * P 0 s := by
              simp only [mul_add, mul_assoc]
        _ = P 1 s * K * P 0 s := by
              rw [(hpart s hs).mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0),
                zero_mul, zero_mul, zero_add, (hpart s hs).mul_self 1]
    have hK_mul_P1 : K * P 1 s = P 0 s * K * P 1 s := by
      calc K * P 1 s = (P 0 s * K * P 1 s + P 1 s * K * P 0 s) * P 1 s := by
              conv_lhs => rw [hKdecomp]
        _ = P 0 s * K * (P 1 s * P 1 s) + P 1 s * K * (P 0 s * P 1 s) := by
              simp only [add_mul, mul_assoc]
        _ = P 0 s * K * P 1 s := by
              rw [(hpart s hs).mul_self 1,
                (hpart s hs).mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1),
                mul_zero, add_zero]
    fin_cases j
    · change K = K * P 0 s + P 0 s * K
      conv_lhs => rw [hKdecomp]
      conv_rhs => rw [hK_mul_P0, hP0_mul_K, add_comm]
    · change K = K * P 1 s + P 1 s * K
      conv_lhs => rw [hKdecomp]
      conv_rhs => rw [hK_mul_P1, hP1_mul_K]
  calc (K * P j s - P j s * K) * P j s - P j s * (K * P j s - P j s * K)
      = K * (P j s * P j s) - P j s * K * P j s - (P j s * K * P j s - (P j s * P j s) * K) := by
          simp only [sub_mul, mul_sub, mul_assoc]
    _ = K * P j s + P j s * K := by rw [hPj2, hPjK]; abel
    _ = K := hK_eq.symm

/-- `C¹` regularity of the explicit ground-state commutator inverse `s ↦ R(s)` on `[a, b]`. -/
theorem contDiffOn_groundAdiabaticCommutatorInv_kato {P₀ S : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hab : a < b) (hP_reg : ContDiffOn ℝ 2 P₀ (Icc a b)) (hS_reg : ContDiffOn ℝ 1 S (Icc a b)) :
    let P : Fin 2 → ℝ → H →L[ℂ] H := fun j r ↦ binaryPartition (P₀ r) j
    ContDiffOn ℝ 1
      (fun r ↦ groundAdiabaticCommutatorInv (P₀ r) (S r) (katoGenerator P a b r)) (Icc a b) := by
  intro P
  have hP_part_reg : ∀ j : Fin 2, ContDiffOn ℝ 2 (P j) (Icc a b) := fun j ↦ by
    fin_cases j
    · simpa [P, binaryPartition_zero] using hP_reg
    · simpa [P, binaryPartition_one] using contDiffOn_const.sub hP_reg
  have hK_reg : ContDiffOn ℝ 1 (katoGenerator P a b) (Icc a b) :=
    contDiffOn_katoGenerator hab (m := 1) (fun j ↦ by
      simpa [one_add_one_eq_two] using hP_part_reg j)
  have hP1 : ContDiffOn ℝ 1 P₀ (Icc a b) := hP_reg.of_le (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun r ↦ S r * katoGenerator P a b r * P₀ r) (Icc a b) :=
    (hS_reg.mul hK_reg).mul hP1
  have h2 : ContDiffOn ℝ 1 (fun r ↦ P₀ r * katoGenerator P a b r * S r) (Icc a b) :=
    (hP1.mul hK_reg).mul hS_reg
  exact (h1.sub h2).const_smul Complex.I

/-- Explicit norm bounds on `R(s)`, `K(s) * R(s)`, and `R'(s)` for the ground-state commutator
inverse `R(s) = groundAdiabaticCommutatorInv (P₀ s) (S s) (K s)`. -/
theorem norm_groundAdiabaticCommutatorInv_kato_bounds {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ}
    {a b s Δ hmax : ℝ} (hab : a < b) (hs : s ∈ Icc a b) (hΔ : 0 < Δ) (hh : 0 ≤ hmax)
    (hA_reg : ContDiffOn ℝ 2 A (Icc a b)) (hP_reg : ContDiffOn ℝ 2 P₀ (Icc a b))
    (hS_reg : ContDiffOn ℝ 1 S (Icc a b)) (hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc a b))
    (hA_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (A r))
    (hP_idem : ∀ r ∈ Icc a b, P₀ r * P₀ r = P₀ r)
    (hP_sa : ∀ r ∈ Icc a b, IsSelfAdjoint (P₀ r))
    (hAP : ∀ r ∈ Icc a b, A r * P₀ r = (lam₀ r : ℂ) • P₀ r)
    (hS : ∀ r ∈ Icc a b, IsReducedResolvent (A r) (P₀ r) (S r) (lam₀ r))
    (hS_norm : ‖S s‖ ≤ Δ⁻¹) (hP_ne : P₀ s ≠ 0)
    (hA1 : ‖derivWithin A (Icc a b) s‖ ≤ hmax)
    (hA2 : ‖derivWithin (derivWithin A (Icc a b)) (Icc a b) s‖ ≤ hmax) :
    let P : Fin 2 → ℝ → H →L[ℂ] H := fun j r ↦ binaryPartition (P₀ r) j
    let K : ℝ → H →L[ℂ] H := katoGenerator P a b
    let R : ℝ → H →L[ℂ] H := fun r ↦ groundAdiabaticCommutatorInv (P₀ r) (S r) (K r)
    ‖R s‖ ≤ 8 * hmax / Δ ^ 2 ∧
      ‖K s * R s‖ ≤ 32 * hmax ^ 2 / Δ ^ 3 ∧
      ‖derivWithin R (Icc a b) s‖ ≤ 8 * hmax / Δ ^ 2 + 128 * hmax ^ 2 / Δ ^ 3 := by
  intro P K R
  have hu := uniqueDiffOn_Icc hab s hs
  have hP_le : ‖P₀ s‖ ≤ 1 := norm_le_one_of_idem_isSelfAdjoint (hP_idem s hs) (hP_sa s hs)
  have hA_d : DifferentiableWithinAt ℝ A (Icc a b) s :=
    hA_reg.differentiableOn (by norm_num) s hs
  have hP_d : DifferentiableWithinAt ℝ P₀ (Icc a b) s :=
    hP_reg.differentiableOn (by norm_num) s hs
  have hS_d : DifferentiableWithinAt ℝ S (Icc a b) s :=
    hS_reg.differentiableOn one_ne_zero s hs
  have hlam_d : DifferentiableWithinAt ℝ lam₀ (Icc a b) s :=
    hlam_reg.differentiableOn one_ne_zero s hs
  have hP'_le : ‖derivWithin P₀ (Icc a b) s‖ ≤ 2 * hmax / Δ :=
    (norm_derivWithin_groundProj_le hab hs hΔ hA_sa hP_idem hP_sa hAP hS hS_norm
      hA_d hP_d hlam_d).trans (by gcongr)
  have hK_le : ‖K s‖ ≤ 4 * hmax / Δ := by
    have h4 : 2 * (2 * hmax / Δ) = 4 * hmax / Δ := by ring
    exact (norm_katoGenerator_binaryPartition_le hab hs hP_idem hP_sa hP_d).trans (by linarith)
  have hS'_le : ‖derivWithin S (Icc a b) s‖ ≤ 6 * hmax / Δ ^ 2 :=
    (norm_derivWithin_reducedResolvent_le hab hs hΔ hA_sa hP_idem hP_sa hAP hS hS_norm hP_ne
      hA_d hP_d hS_d hlam_d).trans (by gcongr)
  have hP''_le : ‖derivWithin (derivWithin P₀ (Icc a b)) (Icc a b) s‖ ≤
      2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2 :=
    (norm_derivWithin_derivWithin_groundProj_le hab hs hΔ hA_reg hP_reg hS_reg hlam_reg hA_sa
      hP_idem hP_sa hAP hS hS_norm hP_ne).trans (by gcongr)
  have hterm : ∀ X Y Z : H →L[ℂ] H, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hR_le : ‖R s‖ ≤ 8 * hmax / Δ ^ 2 := by
    dsimp only [R]
    rw [groundAdiabaticCommutatorInv_def, norm_smul, Complex.norm_I, one_mul]
    have h1 : ‖S s * K s * P₀ s‖ ≤ 4 * hmax / Δ ^ 2 := by
      calc ‖S s * K s * P₀ s‖ ≤ ‖S s‖ * ‖K s‖ * ‖P₀ s‖ := hterm _ _ _
        _ ≤ Δ⁻¹ * (4 * hmax / Δ) * 1 := by gcongr
        _ = 4 * hmax / Δ ^ 2 := by ring
    have h2 : ‖P₀ s * K s * S s‖ ≤ 4 * hmax / Δ ^ 2 := by
      calc ‖P₀ s * K s * S s‖ ≤ ‖P₀ s‖ * ‖K s‖ * ‖S s‖ := hterm _ _ _
        _ ≤ 1 * (4 * hmax / Δ) * Δ⁻¹ := by gcongr
        _ = 4 * hmax / Δ ^ 2 := by ring
    have hsum8 : 4 * hmax / Δ ^ 2 + 4 * hmax / Δ ^ 2 = 8 * hmax / Δ ^ 2 := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hKR_le : ‖K s * R s‖ ≤ 32 * hmax ^ 2 / Δ ^ 3 := by
    calc ‖K s * R s‖ ≤ ‖K s‖ * ‖R s‖ := norm_mul_le _ _
      _ ≤ (4 * hmax / Δ) * (8 * hmax / Δ ^ 2) := by gcongr
      _ = 32 * hmax ^ 2 / Δ ^ 3 := by ring
  have hK'_le : ‖derivWithin K (Icc a b) s‖ ≤ 4 * hmax / Δ + 32 * hmax ^ 2 / Δ ^ 2 := by
    have hK_eq : EqOn K
        (fun r ↦ derivWithin P₀ (Icc a b) r * P₀ r - P₀ r * derivWithin P₀ (Icc a b) r)
        (Icc a b) := fun r hr ↦
      katoGenerator_binaryPartition hab hP_idem hr (hP_reg.differentiableOn (by norm_num) r hr)
    have hP'_reg : ContDiffOn ℝ 1 (derivWithin P₀ (Icc a b)) (Icc a b) :=
      hP_reg.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    have hP'_d : DifferentiableWithinAt ℝ (derivWithin P₀ (Icc a b)) (Icc a b) s :=
      hP'_reg.differentiableOn one_ne_zero s hs
    have hdK := (hP'_d.hasDerivWithinAt.mul hP_d.hasDerivWithinAt).sub
      (hP_d.hasDerivWithinAt.mul hP'_d.hasDerivWithinAt)
    change HasDerivWithinAt
      (fun r ↦ derivWithin P₀ (Icc a b) r * P₀ r - P₀ r * derivWithin P₀ (Icc a b) r)
      _ (Icc a b) s at hdK
    rw [derivWithin_congr hK_eq (hK_eq hs), hdK.derivWithin hu]
    set P1 := derivWithin P₀ (Icc a b) s
    set P2 := derivWithin (derivWithin P₀ (Icc a b)) (Icc a b) s
    have hcancel : (P2 * P₀ s + P1 * P1) - (P1 * P1 + P₀ s * P2) = P2 * P₀ s - P₀ s * P2 := by
      abel
    rw [hcancel]
    have ha1 : ‖P2 * P₀ s‖ ≤ 2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2 :=
      (norm_mul_le _ _).trans (by
        calc ‖P2‖ * ‖P₀ s‖ ≤ (2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2) * 1 := by gcongr
          _ = 2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2 := mul_one _)
    have ha2 : ‖P₀ s * P2‖ ≤ 2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2 :=
      (norm_mul_le _ _).trans (by
        calc ‖P₀ s‖ * ‖P2‖ ≤ 1 * (2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2) := by gcongr
          _ = 2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2 := one_mul _)
    have hsum4 : (2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2) +
        (2 * hmax / Δ + 16 * hmax ^ 2 / Δ ^ 2) = 4 * hmax / Δ + 32 * hmax ^ 2 / Δ ^ 2 := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hP_part_reg : ∀ j : Fin 2, ContDiffOn ℝ 2 (P j) (Icc a b) := fun j ↦ by
    fin_cases j
    · simpa [P, binaryPartition_zero] using hP_reg
    · simpa [P, binaryPartition_one] using contDiffOn_const.sub hP_reg
  have hK_d : DifferentiableWithinAt ℝ K (Icc a b) s :=
    (contDiffOn_katoGenerator hab (m := 1) (fun j ↦ by
      simpa [one_add_one_eq_two] using hP_part_reg j)).differentiableOn one_ne_zero s hs
  have hR'_le : ‖derivWithin R (Icc a b) s‖ ≤ 8 * hmax / Δ ^ 2 + 128 * hmax ^ 2 / Δ ^ 3 := by
    have hd1 := (hS_d.hasDerivWithinAt.mul hK_d.hasDerivWithinAt).mul hP_d.hasDerivWithinAt
    have hd2 := (hP_d.hasDerivWithinAt.mul hK_d.hasDerivWithinAt).mul hS_d.hasDerivWithinAt
    have hdR : HasDerivWithinAt R
        (Complex.I • (((derivWithin S (Icc a b) s * K s + S s * derivWithin K (Icc a b) s) * P₀ s +
            S s * K s * derivWithin P₀ (Icc a b) s) -
          ((derivWithin P₀ (Icc a b) s * K s + P₀ s * derivWithin K (Icc a b) s) * S s +
            P₀ s * K s * derivWithin S (Icc a b) s))) (Icc a b) s :=
      (hd1.sub hd2).const_smul Complex.I
    rw [hdR.derivWithin hu, norm_smul, Complex.norm_I, one_mul]
    set S1 := derivWithin S (Icc a b) s
    set K1 := derivWithin K (Icc a b) s
    set P1 := derivWithin P₀ (Icc a b) s
    have h1a : ‖S1 * K s * P₀ s‖ ≤ 24 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖S1 * K s * P₀ s‖ ≤ ‖S1‖ * ‖K s‖ * ‖P₀ s‖ := hterm _ _ _
        _ ≤ (6 * hmax / Δ ^ 2) * (4 * hmax / Δ) * 1 := by gcongr
        _ = 24 * hmax ^ 2 / Δ ^ 3 := by ring
    have h1b : ‖S s * K1 * P₀ s‖ ≤ 4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖S s * K1 * P₀ s‖ ≤ ‖S s‖ * ‖K1‖ * ‖P₀ s‖ := hterm _ _ _
        _ ≤ Δ⁻¹ * (4 * hmax / Δ + 32 * hmax ^ 2 / Δ ^ 2) * 1 := by gcongr
        _ = 4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3 := by ring
    have h1c : ‖S s * K s * P1‖ ≤ 8 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖S s * K s * P1‖ ≤ ‖S s‖ * ‖K s‖ * ‖P1‖ := hterm _ _ _
        _ ≤ Δ⁻¹ * (4 * hmax / Δ) * (2 * hmax / Δ) := by gcongr
        _ = 8 * hmax ^ 2 / Δ ^ 3 := by ring
    have h2a : ‖P1 * K s * S s‖ ≤ 8 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖P1 * K s * S s‖ ≤ ‖P1‖ * ‖K s‖ * ‖S s‖ := hterm _ _ _
        _ ≤ (2 * hmax / Δ) * (4 * hmax / Δ) * Δ⁻¹ := by gcongr
        _ = 8 * hmax ^ 2 / Δ ^ 3 := by ring
    have h2b : ‖P₀ s * K1 * S s‖ ≤ 4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖P₀ s * K1 * S s‖ ≤ ‖P₀ s‖ * ‖K1‖ * ‖S s‖ := hterm _ _ _
        _ ≤ 1 * (4 * hmax / Δ + 32 * hmax ^ 2 / Δ ^ 2) * Δ⁻¹ := by gcongr
        _ = 4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3 := by ring
    have h2c : ‖P₀ s * K s * S1‖ ≤ 24 * hmax ^ 2 / Δ ^ 3 := by
      calc ‖P₀ s * K s * S1‖ ≤ ‖P₀ s‖ * ‖K s‖ * ‖S1‖ := hterm _ _ _
        _ ≤ 1 * (4 * hmax / Δ) * (6 * hmax / Δ ^ 2) := by gcongr
        _ = 24 * hmax ^ 2 / Δ ^ 3 := by ring
    rw [add_mul, add_mul]
    have hsum1 : 24 * hmax ^ 2 / Δ ^ 3 + (4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3) +
        8 * hmax ^ 2 / Δ ^ 3 = 4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3 := by ring
    have hb1 : ‖S1 * K s * P₀ s + S s * K1 * P₀ s + S s * K s * P1‖ ≤
        4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3 :=
      ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1a h1b)) h1c)).trans_eq hsum1
    have hsum2 : 8 * hmax ^ 2 / Δ ^ 3 + (4 * hmax / Δ ^ 2 + 32 * hmax ^ 2 / Δ ^ 3) +
        24 * hmax ^ 2 / Δ ^ 3 = 4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3 := by ring
    have hb2 : ‖P1 * K s * S s + P₀ s * K1 * S s + P₀ s * K s * S1‖ ≤
        4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3 :=
      ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h2a h2b)) h2c)).trans_eq hsum2
    have htot : (4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3) +
        (4 * hmax / Δ ^ 2 + 64 * hmax ^ 2 / Δ ^ 3) =
        8 * hmax / Δ ^ 2 + 128 * hmax ^ 2 / Δ ^ 3 := by ring
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq htot)
  exact ⟨hR_le, hKR_le, hR'_le⟩

end DerivativeBounds

/-! ### Unitarity and Quantitative Ground-State Adiabatic Theorem -/

section AdiabaticTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unitarity of skew-adjoint linear propagators.** If `p : ℝ → H →L[ℂ] H` is continuous and
skew-adjoint (`star (p r) = -p r`) for all `r`, then `linearPropagator p t s` lies in
`unitary (H →L[ℂ] H)`. -/
theorem linearPropagator_mem_unitary {p : ℝ → H →L[ℂ] H}
    (hp : Continuous p) (hskew : ∀ r, star (p r) = -p r) (t s : ℝ) :
    linearPropagator p t s ∈ unitary (H →L[ℂ] H) := by
  have hright : dysonSeries (-p) s ∈ unitary (H →L[ℂ] H) :=
    dysonSeries_mem_unitary hp.neg (fun r ↦ by simp [hskew r]) s
  have hleft : dysonSeriesLeft p t ∈ unitary (H →L[ℂ] H) := by
    have hmem_t : dysonSeries (-p) t ∈ unitary (H →L[ℂ] H) :=
      dysonSeries_mem_unitary hp.neg (fun r ↦ by simp [hskew r]) t
    have hstar_eq : star (dysonSeries (-p) t) = dysonSeriesLeft p t := by
      calc star (dysonSeries (-p) t)
          = star (dysonSeries (-p) t) * (dysonSeries (-p) t * dysonSeriesLeft p t) := by
              rw [dysonSeries_neg_mul_dysonSeriesLeft hp t, mul_one]
        _ = (star (dysonSeries (-p) t) * dysonSeries (-p) t) * dysonSeriesLeft p t := by
              rw [mul_assoc]
        _ = dysonSeriesLeft p t := by rw [Unitary.star_mul_self_of_mem hmem_t, one_mul]
    exact hstar_eq ▸ Unitary.star_mem hmem_t
  rw [linearPropagator_def]
  exact Submonoid.mul_mem _ hleft hright

/-- Operator-norm bound `‖linearPropagator p t s‖ ≤ 1` for continuous skew-adjoint generators. -/
theorem norm_linearPropagator_le_one_of_skewAdjoint {p : ℝ → H →L[ℂ] H}
    (hp : Continuous p) (hskew : ∀ r, star (p r) = -p r) (t s : ℝ) :
    ‖linearPropagator p t s‖ ≤ 1 := by
  have hu := linearPropagator_mem_unitary hp hskew t s
  exact opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_map_of_mem_unitary hu x]

/-- **Quantitative ground-state adiabatic leakage bound (Hilbert space).** For a `C²` self-adjoint
Hamiltonian family `A : ℝ → H →L[ℂ] H` on `[0, 1]` with `C²` orthogonal ground-state projection
`P₀`, `C¹` eigenvalue `lam₀`, `C¹` reduced resolvent `S` with `‖S s‖ ≤ Δ_min⁻¹`, and derivative
bounds `‖A s‖, ‖A'(s)‖, ‖A''(s)‖ ≤ h_max`, the Schrödinger propagator `X(1, 0)` of `-i τ A(s)`
maps any unit ground state `ψ₀` of `A(0)` into the ground subspace of `A(1)` up to leakage
`‖(1 - P₀ 1) (X 1 0 ψ₀)‖ ≤ 576 * h_max ^ 2 / (τ * Δ_min ^ 3)`. -/
theorem norm_sub_proj_adiabaticPropagator_le {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ}
    {Δ_min h_max τ : ℝ} (hΔ : 0 < Δ_min) (hτ : 0 < τ)
    (hA_reg : ContDiffOn ℝ 2 A (Icc 0 1)) (hP_reg : ContDiffOn ℝ 2 P₀ (Icc 0 1))
    (hS_reg : ContDiffOn ℝ 1 S (Icc 0 1)) (hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc 0 1))
    (hA_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (A s))
    (hP_idem : ∀ s ∈ Icc 0 1, P₀ s * P₀ s = P₀ s)
    (hP_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (P₀ s))
    (hP_ne : ∀ s ∈ Icc 0 1, P₀ s ≠ 0) (hQ0_ne : 1 - P₀ 0 ≠ 0)
    (hAP : ∀ s ∈ Icc 0 1, A s * P₀ s = (lam₀ s : ℂ) • P₀ s)
    (hS : ∀ s ∈ Icc 0 1, IsReducedResolvent (A s) (P₀ s) (S s) (lam₀ s))
    (hS_norm : ∀ s ∈ Icc 0 1, ‖S s‖ ≤ Δ_min⁻¹)
    (hA0 : ∀ s ∈ Icc 0 1, ‖A s‖ ≤ h_max)
    (hA1 : ∀ s ∈ Icc 0 1, ‖derivWithin A (Icc 0 1) s‖ ≤ h_max)
    (hA2 : ∀ s ∈ Icc 0 1, ‖derivWithin (derivWithin A (Icc 0 1)) (Icc 0 1) s‖ ≤ h_max)
    {ψ₀ : H} (hψ₀_proj : P₀ 0 ψ₀ = ψ₀) (hψ₀_norm : ‖ψ₀‖ = 1) :
    let X := linearPropagator (extendIcc 0 1 zero_le_one (fun s ↦ (-Complex.I * (τ : ℂ)) • A s))
    ‖(1 - P₀ 1) (X 1 0 ψ₀)‖ ≤ 576 * h_max ^ 2 / (τ * Δ_min ^ 3) := by
  intro X
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hh_nonneg : 0 ≤ h_max := (norm_nonneg (A 0)).trans (hA0 0 h0)
  have hΔ_le : Δ_min ≤ 2 * h_max :=
    (gap_le_two_mul_norm_of_isReducedResolvent hΔ (hP_idem 0 h0) (hP_ne 0 h0) hQ0_ne
      (hAP 0 h0) (hS 0 h0) (hS_norm 0 h0)).trans (by linarith [hA0 0 h0])
  let G : ℝ → H →L[ℂ] H := fun s ↦ (-Complex.I) • A s
  let P : Fin 2 → ℝ → H →L[ℂ] H := fun j s ↦ binaryPartition (P₀ s) j
  let K : ℝ → H →L[ℂ] H := katoGenerator P 0 1
  let R : Fin 2 → ℝ → H →L[ℂ] H := fun _ s ↦ groundAdiabaticCommutatorInv (P₀ s) (S s) (K s)
  have hP_part : ∀ s ∈ Icc 0 1, IsProjectionPartition (fun j ↦ P j s) := fun s hs ↦
    isProjectionPartition_binaryPartition (hP_idem s hs)
  have hP_part_reg : ∀ j : Fin 2, ContDiffOn ℝ 2 (P j) (Icc 0 1) := fun j ↦ by
    fin_cases j
    · simpa [P, binaryPartition_zero] using hP_reg
    · simpa [P, binaryPartition_one] using contDiffOn_const.sub hP_reg
  have hP_part_reg1 : ∀ j : Fin 2, ContDiffOn ℝ 1 (P j) (Icc 0 1) := fun j ↦
    (hP_part_reg j).of_le (by norm_num)
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    hA_reg.continuousOn.const_smul (-Complex.I)
  have hK_cont : ContinuousOn K (Icc 0 1) := continuousOn_katoGenerator h01 hP_part_reg1
  have hK_off : ∀ s ∈ Icc 0 1, IsOffDiagonal (fun j ↦ P j s) (K s) := fun s hs ↦
    isOffDiagonal_katoGenerator h01 hP_part hs fun j ↦
      (hP_part_reg1 j).differentiableOn one_ne_zero s hs
  have hR_reg : ∀ j : Fin 2, ContDiffOn ℝ 1 (R j) (Icc 0 1) := fun _ ↦
    contDiffOn_groundAdiabaticCommutatorInv_kato h01 hP_reg hS_reg
  have hR_comm : ∀ s ∈ Icc 0 1, ∀ j : Fin 2, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s) := fun s hs j ↦ by
    have hdc := doubleComm_kato_binaryPartition_eq h01 hs hP_idem
      (hP_reg.differentiableOn (by norm_num) s hs) j
    rw [hdc.1]
    exact mul_groundAdiabaticCommutatorInv_sub (hA_sa s hs) (hP_sa s hs) (hAP s hs) (hS s hs)
      hdc.2.1 hdc.2.2
  have hG_skew : ∀ s ∈ Icc 0 1, star (G s) = -G s := fun s hs ↦ by
    dsimp only [G]
    rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, (hA_sa s hs).star_eq,
      neg_smul, neg_neg]
  have hK_skew : ∀ s ∈ Icc 0 1, star (K s) = -K s := fun s hs ↦
    star_katoGenerator_eq_neg h01 hP_part (fun r hr j ↦ by
      have h1_sa : IsSelfAdjoint (1 : H →L[ℂ] H) := by rw [IsSelfAdjoint, star_one]
      fin_cases j
      · simpa [P, binaryPartition_zero] using hP_sa r hr
      · simpa [P, binaryPartition_one] using h1_sa.sub (hP_sa r hr)) hs
      (fun j ↦ (hP_part_reg1 j).differentiableOn one_ne_zero s hs)
  have hGX_eq : (fun s ↦ (τ⁻¹)⁻¹ • G s) = fun s ↦ (-Complex.I * (τ : ℂ)) • A s := by
    funext s
    rw [inv_inv]; dsimp only [G]
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  have hX_norm : ∀ u v, 0 ≤ v → v ≤ u → u ≤ 1 →
      ‖linearPropagator (extendIcc 0 1 zero_le_one (fun w ↦ (τ⁻¹)⁻¹ • G w)) u v‖ ≤ 1 :=
    fun u v _ _ _ ↦ norm_linearPropagator_le_one_of_skewAdjoint
      (continuous_extendIcc_of_continuousOn zero_le_one (hG_cont.const_smul (τ⁻¹)⁻¹))
      (fun r ↦ by
        rw [extendIcc_apply]
        have hr := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
        simp only [Pi.smul_apply]
        rw [star_smul, star_trivial, hG_skew _ hr, smul_neg]) u v
  have hY_norm : ∀ u v, 0 ≤ v → v ≤ u → u ≤ 1 →
      ‖linearPropagator (extendIcc 0 1 zero_le_one (fun w ↦ (τ⁻¹)⁻¹ • G w + K w)) u v‖ ≤ 1 :=
    fun u v _ _ _ ↦ norm_linearPropagator_le_one_of_skewAdjoint
      (continuous_extendIcc_of_continuousOn zero_le_one ((hG_cont.const_smul (τ⁻¹)⁻¹).add hK_cont))
      (fun r ↦ by
        rw [extendIcc_apply]
        have hr := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [star_add, star_smul, star_trivial, hG_skew _ hr, hK_skew _ hr, smul_neg, neg_add]) u v
  let C₀ : ℝ := 144 * h_max ^ 2 / Δ_min ^ 3
  have hscale : 8 * h_max / Δ_min ^ 2 ≤ 16 * h_max ^ 2 / Δ_min ^ 3 := by
    have hmul : h_max * Δ_min ≤ h_max * (2 * h_max) :=
      mul_le_mul_of_nonneg_left hΔ_le hh_nonneg
    have hpos3 : 0 < Δ_min ^ 3 := pow_pos hΔ 3
    rw [div_le_div_iff₀ (pow_pos hΔ 2) hpos3]
    nlinarith
  have hR_sum : ∀ s ∈ Icc 0 1, ∑ j : Fin 2, ‖R j s‖ ≤ 2 * C₀ := fun s hs ↦ by
    have hb := (norm_groundAdiabaticCommutatorInv_kato_bounds h01 hs hΔ hh_nonneg hA_reg hP_reg
      hS_reg hlam_reg hA_sa hP_idem hP_sa hAP hS (hS_norm s hs) (hP_ne s hs)
      (hA1 s hs) (hA2 s hs)).1
    have hle : 8 * h_max / Δ_min ^ 2 ≤ C₀ := by
      have hnn : 0 ≤ h_max ^ 2 / Δ_min ^ 3 := by positivity
      have hdiff : 144 * h_max ^ 2 / Δ_min ^ 3 - 16 * h_max ^ 2 / Δ_min ^ 3 =
          128 * (h_max ^ 2 / Δ_min ^ 3) := by ring
      dsimp only [C₀]; linarith
    rw [Fin.sum_univ_two]
    linarith [hb.trans hle]
  have hKR_sum : ∀ s ∈ Icc 0 1, ∑ j : Fin 2, ‖K s * R j s‖ ≤ 2 * C₀ := fun s hs ↦ by
    have hb := (norm_groundAdiabaticCommutatorInv_kato_bounds h01 hs hΔ hh_nonneg hA_reg hP_reg
      hS_reg hlam_reg hA_sa hP_idem hP_sa hAP hS (hS_norm s hs) (hP_ne s hs)
      (hA1 s hs) (hA2 s hs)).2.1
    have hle : 32 * h_max ^ 2 / Δ_min ^ 3 ≤ C₀ := by
      have hnn : 0 ≤ h_max ^ 2 / Δ_min ^ 3 := by positivity
      have hdiff : 144 * h_max ^ 2 / Δ_min ^ 3 - 32 * h_max ^ 2 / Δ_min ^ 3 =
          112 * (h_max ^ 2 / Δ_min ^ 3) := by ring
      dsimp only [C₀]; linarith
    rw [Fin.sum_univ_two]
    linarith [hb.trans hle]
  have hR'_sum : ∀ s ∈ Icc 0 1, ∑ j : Fin 2, ‖derivWithin (R j) (Icc 0 1) s‖ ≤ 2 * C₀ :=
    fun s hs ↦ by
      have hb := (norm_groundAdiabaticCommutatorInv_kato_bounds h01 hs hΔ hh_nonneg hA_reg hP_reg
        hS_reg hlam_reg hA_sa hP_idem hP_sa hAP hS (hS_norm s hs) (hP_ne s hs)
        (hA1 s hs) (hA2 s hs)).2.2
      have hle : 8 * h_max / Δ_min ^ 2 + 128 * h_max ^ 2 / Δ_min ^ 3 ≤ C₀ := by
        have hsum_eq : 16 * h_max ^ 2 / Δ_min ^ 3 + 128 * h_max ^ 2 / Δ_min ^ 3 =
            144 * h_max ^ 2 / Δ_min ^ 3 := by ring
        dsimp only [C₀]; linarith
      rw [Fin.sum_univ_two]
      linarith [hb.trans hle]
  let Y := linearPropagator (extendIcc 0 1 zero_le_one (fun s ↦ (τ⁻¹)⁻¹ • G s + K s))
  have hibp : ‖X 1 0 - Y 1 0‖ ≤ C₀ * (1 + 1 + 2 * (1 - 0) * 1 * 1) * τ⁻¹ := by
    have h := norm_adiabatic_ibp_le h01 le_rfl zero_le_one le_rfl (inv_pos.mpr hτ)
      hG_cont hK_cont hP_part hK_off hR_reg hR_comm hR_sum hKR_sum hR'_sum hX_norm hY_norm
    simpa only [X, Y, hGX_eq] using h
  have hG_comm : ∀ r ∈ Icc 0 1, ∀ k : Fin 2, G r * P k r = P k r * G r := fun r hr k ↦ by
    have hPA : P₀ r * A r = (lam₀ r : ℂ) • P₀ r :=
      proj_mul_eq_smul (hA_sa r hr) (hP_sa r hr) (hAP r hr)
    have hcomm0 : A r * P₀ r = P₀ r * A r := (hAP r hr).trans hPA.symm
    fin_cases k
    · simpa [P, binaryPartition_zero, G] using
        (smul_mul_assoc (-Complex.I) (A r) (P₀ r)).trans <|
          (congrArg ((-Complex.I) • ·) hcomm0).trans (mul_smul_comm (-Complex.I) (P₀ r) (A r)).symm
    · have hcomm1 : A r * (1 - P₀ r) = (1 - P₀ r) * A r := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hcomm0]
      simpa [P, binaryPartition_one, G] using
        (smul_mul_assoc (-Complex.I) (A r) (1 - P₀ r)).trans <|
          (congrArg ((-Complex.I) • ·) hcomm1).trans
            (mul_smul_comm (-Complex.I) (1 - P₀ r) (A r)).symm
  have hY_inter : Y 1 0 * P₀ 0 = P₀ 1 * Y 1 0 := by
    have h := (adiabaticPropagator_eq_katoPropagator_mul h01 hP_part hP_part_reg1 hG_cont
      hG_comm ((τ⁻¹)⁻¹ : ℝ) h1 h0 0).2.2
    have hYeq : (fun r ↦ (((τ⁻¹)⁻¹ : ℝ) : ℂ) • G r + katoGenerator P 0 1 r) =
        (fun r ↦ (τ⁻¹)⁻¹ • G r + K r) := by
      funext r; rw [Complex.coe_smul]
    simpa only [Y, P, binaryPartition_zero, hYeq] using h
  have hQY0 : (1 - P₀ 1) (Y 1 0 ψ₀) = 0 := by
    have hmul : (1 - P₀ 1) * Y 1 0 * P₀ 0 = 0 := by
      rw [mul_assoc, hY_inter, ← mul_assoc, sub_mul, one_mul, hP_idem 1 h1, sub_self, zero_mul]
    have h0' := DFunLike.congr_fun hmul ψ₀
    change (1 - P₀ 1) (Y 1 0 (P₀ 0 ψ₀)) = 0 at h0'
    rw [hψ₀_proj] at h0'
    exact h0'
  have hQ_norm : ‖1 - P₀ 1‖ ≤ 1 := by
    have h1_sa : IsSelfAdjoint (1 : H →L[ℂ] H) := by rw [IsSelfAdjoint, star_one]
    exact norm_le_one_of_idem_isSelfAdjoint
      (by rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hP_idem 1 h1]; abel)
      (h1_sa.sub (hP_sa 1 h1))
  calc ‖(1 - P₀ 1) (X 1 0 ψ₀)‖
      = ‖(1 - P₀ 1) ((X 1 0 - Y 1 0) ψ₀)‖ := by
          rw [sub_apply (X 1 0) (Y 1 0), map_sub, hQY0, sub_zero]
    _ ≤ ‖1 - P₀ 1‖ * ‖(X 1 0 - Y 1 0) ψ₀‖ := le_opNorm _ _
    _ ≤ 1 * (‖X 1 0 - Y 1 0‖ * ‖ψ₀‖) := by gcongr; exact le_opNorm _ _
    _ = ‖X 1 0 - Y 1 0‖ := by rw [hψ₀_norm, mul_one, one_mul]
    _ ≤ C₀ * (1 + 1 + 2 * (1 - 0) * 1 * 1) * τ⁻¹ := hibp
    _ = 576 * h_max ^ 2 / (τ * Δ_min ^ 3) := by dsimp only [C₀]; ring

/-- **Quantitative ground-state adiabatic fidelity bound (Hilbert space).** Under the hypotheses of
`norm_sub_proj_adiabaticPropagator_le`, if `0 < ε`, `τ ≥ 576 * h_max ^ 2 / (ε * Δ_min ^ 3)`, and
`ψ₁` is a unit vector spanning `range (P₀ 1)` (`P₀ 1 v = ⟪ψ₁, v⟫_ℂ • ψ₁`), then the evolved state
`φ₁ = X 1 0 ψ₀` satisfies `1 - ε ^ 2 ≤ ‖⟪ψ₁, φ₁⟫_ℂ‖ ^ 2`. -/
theorem one_sub_sq_le_adiabatic_fidelity {A P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ}
    {Δ_min h_max τ ε : ℝ} (hΔ : 0 < Δ_min) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 576 * h_max ^ 2 / (ε * Δ_min ^ 3) ≤ τ)
    (hA_reg : ContDiffOn ℝ 2 A (Icc 0 1)) (hP_reg : ContDiffOn ℝ 2 P₀ (Icc 0 1))
    (hS_reg : ContDiffOn ℝ 1 S (Icc 0 1)) (hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc 0 1))
    (hA_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (A s))
    (hP_idem : ∀ s ∈ Icc 0 1, P₀ s * P₀ s = P₀ s)
    (hP_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (P₀ s))
    (hP_ne : ∀ s ∈ Icc 0 1, P₀ s ≠ 0) (hQ0_ne : 1 - P₀ 0 ≠ 0)
    (hAP : ∀ s ∈ Icc 0 1, A s * P₀ s = (lam₀ s : ℂ) • P₀ s)
    (hS : ∀ s ∈ Icc 0 1, IsReducedResolvent (A s) (P₀ s) (S s) (lam₀ s))
    (hS_norm : ∀ s ∈ Icc 0 1, ‖S s‖ ≤ Δ_min⁻¹)
    (hA0 : ∀ s ∈ Icc 0 1, ‖A s‖ ≤ h_max)
    (hA1 : ∀ s ∈ Icc 0 1, ‖derivWithin A (Icc 0 1) s‖ ≤ h_max)
    (hA2 : ∀ s ∈ Icc 0 1, ‖derivWithin (derivWithin A (Icc 0 1)) (Icc 0 1) s‖ ≤ h_max)
    {ψ₀ ψ₁ : H} (hψ₀_proj : P₀ 0 ψ₀ = ψ₀) (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₁_norm : ‖ψ₁‖ = 1) (hP1_rank1 : ∀ v : H, P₀ 1 v = ⟪ψ₁, v⟫_ℂ • ψ₁) :
    let X := linearPropagator (extendIcc 0 1 zero_le_one (fun s ↦ (-Complex.I * (τ : ℂ)) • A s))
    1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  intro X
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hleak := norm_sub_proj_adiabaticPropagator_le hΔ hτ_pos hA_reg hP_reg hS_reg hlam_reg
    hA_sa hP_idem hP_sa hP_ne hQ0_ne hAP hS hS_norm hA0 hA1 hA2 hψ₀_proj hψ₀_norm
  have hleak_ε : ‖(1 - P₀ 1) (X 1 0 ψ₀)‖ ≤ ε := by
    refine hleak.trans ?_
    have hmul : 576 * h_max ^ 2 / Δ_min ^ 3 ≤ ε * τ := by
      have h1' := mul_le_mul_of_nonneg_left hτ hε.le
      have hne : ε ≠ 0 := hε.ne'
      have hne3 : Δ_min ^ 3 ≠ 0 := (pow_pos hΔ 3).ne'
      have heq : ε * (576 * h_max ^ 2 / (ε * Δ_min ^ 3)) = 576 * h_max ^ 2 / Δ_min ^ 3 := by
        field_simp
      linarith
    rw [div_le_iff₀ (mul_pos hτ_pos (pow_pos hΔ 3))]
    have h2' := mul_le_mul_of_nonneg_right hmul (pow_pos hΔ 3).le
    rw [div_mul_cancel₀ _ (pow_pos hΔ 3).ne'] at h2'
    linarith
  have hX_unit : X 1 0 ∈ unitary (H →L[ℂ] H) :=
    linearPropagator_mem_unitary
      (continuous_extendIcc_of_continuousOn zero_le_one
        (hA_reg.continuousOn.const_smul (-Complex.I * (τ : ℂ))))
      (fun r ↦ by
        rw [extendIcc_apply]
        have hr := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
        simp only [Pi.smul_apply]
        rw [star_smul, (hA_sa _ hr).star_eq]
        ext v; simp [mul_comm]) 1 0
  have hφ_norm : ‖X 1 0 ψ₀‖ = 1 := by
    rw [norm_map_of_mem_unitary hX_unit ψ₀, hψ₀_norm]
  have hpyth := norm_sq_eq_add_norm_sq_sub_of_idem_isSelfAdjoint
    (hP_idem 1 h1) (hP_sa 1 h1) (X 1 0 ψ₀)
  have hP1_norm : ‖P₀ 1 (X 1 0 ψ₀)‖ = ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ := by
    rw [hP1_rank1, norm_smul, hψ₁_norm, mul_one]
  rw [hφ_norm, one_pow, hP1_norm] at hpyth
  have hsq : ‖(1 - P₀ 1) (X 1 0 ψ₀)‖ ^ 2 ≤ ε ^ 2 := by
    nlinarith [norm_nonneg ((1 - P₀ 1) (X 1 0 ψ₀))]
  linarith

/-- **Linear-interpolation specialization** `A(s) = (1 - s) • A₀ + s • A₁`, where `A''(s) = 0`
and `h_max = ‖A₀‖ + ‖A₁‖` automatically bounds `‖A(s)‖`, `‖A'(s)‖`, and `‖A''(s)‖` on `[0, 1]`. -/
theorem one_sub_sq_le_adiabatic_fidelity_linearInterp {A₀ A₁ : H →L[ℂ] H}
    {P₀ S : ℝ → H →L[ℂ] H} {lam₀ : ℝ → ℝ} {Δ_min τ ε : ℝ}
    (hΔ : 0 < Δ_min) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 576 * (‖A₀‖ + ‖A₁‖) ^ 2 / (ε * Δ_min ^ 3) ≤ τ)
    (hA₀_sa : IsSelfAdjoint A₀) (hA₁_sa : IsSelfAdjoint A₁)
    (hP_reg : ContDiffOn ℝ 2 P₀ (Icc 0 1))
    (hS_reg : ContDiffOn ℝ 1 S (Icc 0 1)) (hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc 0 1))
    (hP_idem : ∀ s ∈ Icc 0 1, P₀ s * P₀ s = P₀ s)
    (hP_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (P₀ s))
    (hP_ne : ∀ s ∈ Icc 0 1, P₀ s ≠ 0) (hQ0_ne : 1 - P₀ 0 ≠ 0)
    (hAP : ∀ s ∈ Icc 0 1, ((1 - s) • A₀ + s • A₁) * P₀ s = (lam₀ s : ℂ) • P₀ s)
    (hS : ∀ s ∈ Icc 0 1, IsReducedResolvent ((1 - s) • A₀ + s • A₁) (P₀ s) (S s) (lam₀ s))
    (hS_norm : ∀ s ∈ Icc 0 1, ‖S s‖ ≤ Δ_min⁻¹)
    {ψ₀ ψ₁ : H} (hψ₀_proj : P₀ 0 ψ₀ = ψ₀) (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₁_norm : ‖ψ₁‖ = 1) (hP1_rank1 : ∀ v : H, P₀ 1 v = ⟪ψ₁, v⟫_ℂ • ψ₁) :
    let A : ℝ → H →L[ℂ] H := fun s ↦ (1 - s) • A₀ + s • A₁
    let X := linearPropagator (extendIcc 0 1 zero_le_one (fun s ↦ (-Complex.I * (τ : ℂ)) • A s))
    1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  intro A X
  have hA_reg : ContDiffOn ℝ 2 A (Icc 0 1) :=
    (((contDiffOn_const (c := (1 : ℝ))).sub contDiffOn_id).smul
      (contDiffOn_const (c := A₀))).add
      (contDiffOn_id.smul (contDiffOn_const (c := A₁)))
  have hA_sa : ∀ s ∈ Icc 0 1, IsSelfAdjoint (A s) := fun s _ ↦ by
    dsimp only [A]
    simp only [IsSelfAdjoint, star_add, star_smul, star_trivial, hA₀_sa.star_eq, hA₁_sa.star_eq]
  have hA_deriv : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin A (Icc 0 1) s = A₁ - A₀ := fun s hs ↦ by
    have hd : HasDerivWithinAt A ((-1 : ℝ) • A₀ + (1 : ℝ) • A₁) (Icc 0 1) s :=
      (((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1).smul_const A₀).add
        ((hasDerivWithinAt_id s (Icc 0 1)).smul_const A₁)
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    simp [sub_eq_add_neg, add_comm]
  have hA0 : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ ‖A₀‖ + ‖A₁‖ := fun s hs ↦ by
    dsimp only [A]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
      Real.norm_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, norm_nonneg A₀, norm_nonneg A₁]
  have hA1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖derivWithin A (Icc 0 1) s‖ ≤ ‖A₀‖ + ‖A₁‖ := fun s hs ↦ by
    rw [hA_deriv s hs]
    exact (norm_sub_le _ _).trans (by linarith)
  have hA2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (derivWithin A (Icc 0 1)) (Icc 0 1) s‖ ≤ ‖A₀‖ + ‖A₁‖ := fun s hs ↦ by
    rw [derivWithin_congr hA_deriv (hA_deriv s hs),
      (hasDerivWithinAt_const s (Icc 0 1) (A₁ - A₀)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs), norm_zero]
    positivity
  exact one_sub_sq_le_adiabatic_fidelity hΔ hε hτ_pos hτ hA_reg hP_reg hS_reg hlam_reg
    hA_sa hP_idem hP_sa hP_ne hQ0_ne hAP hS hS_norm hA0 hA1 hA2 hψ₀_proj hψ₀_norm
    hψ₁_norm hP1_rank1

end AdiabaticTheorem

end ContinuousLinearMap
