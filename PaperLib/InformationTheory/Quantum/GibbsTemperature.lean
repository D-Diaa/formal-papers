/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Temperature Derivatives of Quantum Gibbs States and von Neumann Entropy

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`) and any
Hermitian Hamiltonian `H : Matrix m m 𝕜`, this module establishes the exact inverse-temperature
(`β : ℝ`) thermodynamic differentiation formulas for the Gibbs state `Matrix.gibbsDensity H β⁻¹`,
energy expectation, energy variance, and von Neumann entropy, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantum observable variance inequality**: for every density matrix `ρ` and Hermitian
   observable `A`, `(re Tr (ρ * A))^2 ≤ re Tr (ρ * A^2)` holds for arbitrary (possibly
   non-commuting) `ρ` and `A`, via `((A - μ • 1) * ρ * (A - μ • 1)ᴴ) ≥ 0`.
2. **Gibbs expectation, variance, and spectral formulas**: for `H` Hermitian and `β : ℝ`, defines
   `Matrix.gibbsExpectation H β A` and `Matrix.gibbsVariance H β A`, proves nonnegativity and
   spectral representations via `hH.eigenvalues` and `Real.exp (-β * hH.eigenvalues i)`, and
   characterizes strict positivity of `gibbsVariance H β H` by non-constancy of the spectrum.
3. **Thermodynamic entropy derivative**: proves the unconditional identity
   `S(gibbsDensity H β⁻¹) = β * gibbsExpectation H β H + log (re Tr (exp (-β • H)))` for all
   `β : ℝ`, differentiates the log-partition function and Gibbs energy expectation with respect to
   `β`, and proves `HasDerivAt (fun b ↦ (gibbsDensity H b⁻¹).vonNeumannEntropy) (-β * Var_β(H)) β`
   for every `β : ℝ` (strictly negative for `β > 0`, zero at `β = 0`, and strictly positive for
   `β < 0` whenever `H` has at least two distinct eigenvalues).

## Main definitions

* `Matrix.gibbsExpectation`: quantum expectation value `re Tr (gibbsDensity H β⁻¹ * A)` of an
  observable `A` in the Gibbs state of `H` at inverse temperature `β`.
* `Matrix.gibbsVariance`: quantum variance `⟨A ^ 2⟩_β - ⟨A⟩_β ^ 2` of an observable `A` in the
  Gibbs state of `H` at inverse temperature `β`.

## Main results

* `Matrix.IsDensityMatrix.re_trace_mul_sq_sub_sq_nonneg`,
  `Matrix.IsDensityMatrix.gibbsVariance_nonneg_general`,
  `Matrix.IsHermitian.gibbsVariance_nonneg`: quantum variance inequalities without commutativity.
* `Matrix.gibbsExpectation_def`, `Matrix.gibbsVariance_def`: definitional unfolding identities.
* `Matrix.IsHermitian.re_trace_gibbsDensity_mul_cfc`,
  `Matrix.IsHermitian.gibbsExpectation_self_eq_div`,
  `Matrix.IsHermitian.gibbsExpectation_sq_self_eq_div`,
  `Matrix.IsHermitian.gibbsVariance_self_eq_sum_pairs`,
  `Matrix.IsHermitian.gibbsVariance_self_pos_of_ne_eigenvalues`,
  `Matrix.IsHermitian.vonNeumannEntropy_gibbsDensity_inv`: spectral formulas and strict positivity
  for non-scalar Hamiltonians.
* `Matrix.IsHermitian.hasDerivAt_re_trace_exp_neg_smul`,
  `Matrix.IsHermitian.hasDerivAt_log_re_trace_exp_neg_smul`,
  `Matrix.IsHermitian.hasDerivAt_gibbsExpectation_self`,
  `Matrix.IsHermitian.hasDerivAt_vonNeumannEntropy_gibbsDensity`: exact inverse-temperature
  thermodynamic derivatives.
* `Matrix.exists_pauliZ_gibbsEntropy_deriv_sign_flip`: two-level Pauli-Z sign-flip witness.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  doi:10.1017/9781316848142, ISBN 978-1-107-18056-7.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  doi:10.1007/978-1-4612-0653-8.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411.
* E. H. Lieb, "Convex trace functions and the Wigner-Yanase-Dyson conjecture,"
  *Advances in Mathematics* 11(3):267–288, 1973, doi:10.1016/0001-8708(73)90011-x.

## Tags

quantum statistical mechanics, Gibbs state, von Neumann entropy, quantum variance,
fluctuation-dissipation, matrix functional calculus
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Matrix

section QuantumVariance

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Quantum variance inequality** for arbitrary (not necessarily commuting) density matrices `ρ`
and Hermitian observables `A`: `(re Tr (ρ * A)) ^ 2 ≤ re Tr (ρ * A ^ 2)`. -/
theorem IsDensityMatrix.re_trace_mul_sq_sub_sq_nonneg {ρ A : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hA : A.IsHermitian) :
    (RCLike.re (ρ * A).trace) ^ 2 ≤ RCLike.re (ρ * A ^ 2).trace := by
  set μ : ℝ := RCLike.re (ρ * A).trace
  set B : Matrix m m 𝕜 := A - μ • (1 : Matrix m m 𝕜)
  have hB_herm : B.IsHermitian := hA.sub (isHermitian_one.smul (IsSelfAdjoint.all μ))
  have hBρB : (B * ρ * Bᴴ).PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same B
  have htr_nonneg : 0 ≤ RCLike.re (B * ρ * Bᴴ).trace := by
    by_cases h0 : B * ρ * Bᴴ = 0
    · simp [h0]
    · exact (hBρB.re_trace_pos_of_ne_zero h0).le
  have htr_id : (B * ρ * Bᴴ).trace =
      (ρ * A ^ 2).trace - (2 * μ) • (ρ * A).trace + (μ ^ 2) • ρ.trace := by
    have hBB : Bᴴ * B = A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : Matrix m m 𝕜) := by
      rw [hB_herm.eq]
      dsimp only [B]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_mul_assoc, one_mul, smul_smul, ← sq, ← sq]
      module
    calc (B * ρ * Bᴴ).trace = (ρ * (Bᴴ * B)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm B, Matrix.mul_assoc]
      _ = (ρ * (A ^ 2 - (2 * μ) • A + (μ ^ 2) • (1 : Matrix m m 𝕜))).trace := by rw [hBB]
      _ = (ρ * A ^ 2).trace - (2 * μ) • (ρ * A).trace + (μ ^ 2) • ρ.trace := by
          simp only [mul_add, mul_sub, trace_add, trace_sub, mul_smul_comm, trace_smul,
            mul_one]
  have hre_id : RCLike.re (B * ρ * Bᴴ).trace = RCLike.re (ρ * A ^ 2).trace - μ ^ 2 := by
    rw [htr_id, map_add, map_sub, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, hρ.re_trace]
    change RCLike.re (ρ * A ^ 2).trace - 2 * μ * μ + μ ^ 2 * 1 =
      RCLike.re (ρ * A ^ 2).trace - μ ^ 2
    ring
  linarith

/-- Quantum expectation value `re Tr (gibbsDensity H β⁻¹ * A)` of an observable `A` in the
Gibbs state of `H` at inverse temperature `β : ℝ`. -/
@[expose] def gibbsExpectation (H : Matrix m m 𝕜) (β : ℝ) (A : Matrix m m 𝕜) : ℝ :=
  RCLike.re (gibbsDensity H β⁻¹ * A).trace

/-- Unfolding lemma for `Matrix.gibbsExpectation`. -/
theorem gibbsExpectation_def (H : Matrix m m 𝕜) (β : ℝ) (A : Matrix m m 𝕜) :
    gibbsExpectation H β A = RCLike.re (gibbsDensity H β⁻¹ * A).trace := by rfl

/-- Quantum variance `⟨A^2⟩_β - ⟨A⟩_β^2` of an observable `A` in the Gibbs state of `H` at
inverse temperature `β : ℝ`. -/
@[expose] def gibbsVariance (H : Matrix m m 𝕜) (β : ℝ) (A : Matrix m m 𝕜) : ℝ :=
  gibbsExpectation H β (A ^ 2) - (gibbsExpectation H β A) ^ 2

/-- Unfolding lemma for `Matrix.gibbsVariance`. -/
theorem gibbsVariance_def (H : Matrix m m 𝕜) (β : ℝ) (A : Matrix m m 𝕜) :
    gibbsVariance H β A = gibbsExpectation H β (A ^ 2) - (gibbsExpectation H β A) ^ 2 := by rfl

/-- Density-matrix variance nonnegativity for any Hermitian observable `A`. -/
theorem IsDensityMatrix.gibbsVariance_nonneg_general {ρ A : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hA : A.IsHermitian) :
    0 ≤ RCLike.re (ρ * A ^ 2).trace - (RCLike.re (ρ * A).trace) ^ 2 :=
  sub_nonneg.mpr (hρ.re_trace_mul_sq_sub_sq_nonneg hA)

/-- Nonnegativity of `Matrix.gibbsVariance` for every Hermitian Hamiltonian `H` and Hermitian
observable `A`. -/
theorem IsHermitian.gibbsVariance_nonneg [Nonempty m] {H A : Matrix m m 𝕜}
    (hH : H.IsHermitian) (hA : A.IsHermitian) (β : ℝ) :
    0 ≤ gibbsVariance H β A := by
  rw [gibbsVariance_def, gibbsExpectation_def, gibbsExpectation_def]
  exact (hH.isDensityMatrix_gibbsDensity β⁻¹).gibbsVariance_nonneg_general hA

end QuantumVariance

section SpectralAndDeriv

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma exp_neg_smul_eq_cfc {H : Matrix m m 𝕜} (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp (-(β • H)) = cfc (fun x : ℝ ↦ Real.exp (-β * x)) H := by
  have hK : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  rw [← hK.cfc_exp, ← neg_smul]
  exact (cfc_comp_const_mul (-β) Real.exp H Real.continuous_exp.continuousOn
    hH.isSelfAdjoint).symm

private lemma cfc_gibbsDensity {H : Matrix m m 𝕜} (hH : H.IsHermitian) (β : ℝ) :
    gibbsDensity H β⁻¹ =
      cfc (fun x ↦ (RCLike.re (NormedSpace.exp (-(β • H))).trace)⁻¹ *
        Real.exp (-β * x)) H := by
  rw [gibbsDensity_def, inv_inv, exp_neg_smul_eq_cfc hH β,
    ← cfc_const_mul _ (fun x : ℝ ↦ Real.exp (-β * x)) H
      (H.finite_real_spectrum.continuousOn _)]

/-- Expectation of any functional-calculus observable `cfc f H` in the Gibbs state
`gibbsDensity H β⁻¹` equals the weighted spectral average over `hH.eigenvalues`. -/
theorem IsHermitian.re_trace_gibbsDensity_mul_cfc {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (β : ℝ) (f : ℝ → ℝ) :
    RCLike.re (gibbsDensity H β⁻¹ * cfc f H).trace =
      (∑ i, f (hH.eigenvalues i) * Real.exp (-β * hH.eigenvalues i)) /
        (∑ i, Real.exp (-β * hH.eigenvalues i)) := by
  have hZ_eq : RCLike.re (NormedSpace.exp (-(β • H))).trace =
      ∑ i, Real.exp (-β * hH.eigenvalues i) := by
    rw [exp_neg_smul_eq_cfc hH β, hH.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  rw [cfc_gibbsDensity hH β,
    ← _root_.cfc_mul _ f H (H.finite_real_spectrum.continuousOn _)
      (H.finite_real_spectrum.continuousOn _),
    hH.trace_cfc, map_sum, hZ_eq]
  simp only [RCLike.ofReal_re, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Spectral ratio formula for the Gibbs internal energy `gibbsExpectation H β H`. -/
theorem IsHermitian.gibbsExpectation_self_eq_div {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (β : ℝ) :
    gibbsExpectation H β H =
      (∑ i, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i)) /
        (∑ i, Real.exp (-β * hH.eigenvalues i)) := by
  have hid : gibbsDensity H β⁻¹ * H = gibbsDensity H β⁻¹ * cfc (fun x : ℝ ↦ x) H := by
    rw [cfc_id' ℝ H hH.isSelfAdjoint]
  rw [gibbsExpectation_def, hid]
  exact hH.re_trace_gibbsDensity_mul_cfc β (fun x ↦ x)

/-- Spectral ratio formula for `gibbsExpectation H β (H ^ 2)`. -/
theorem IsHermitian.gibbsExpectation_sq_self_eq_div {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (β : ℝ) :
    gibbsExpectation H β (H ^ 2) =
      (∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i)) /
        (∑ i, Real.exp (-β * hH.eigenvalues i)) := by
  have hsq : gibbsDensity H β⁻¹ * H ^ 2 =
      gibbsDensity H β⁻¹ * cfc (fun x : ℝ ↦ x ^ 2) H := by
    rw [cfc_pow_id H 2 hH.isSelfAdjoint]
  rw [gibbsExpectation_def, hsq]
  exact hH.re_trace_gibbsDensity_mul_cfc β (fun x ↦ x ^ 2)

/-- Pairwise nonnegativity formula for the Hamiltonian energy variance at inverse temperature `β`:
`2 * Z(β)^2 * Var_β(H) = ∑ i, ∑ j, (λᵢ - λⱼ)^2 * exp(-β(λᵢ + λⱼ))`. -/
theorem IsHermitian.gibbsVariance_self_eq_sum_pairs [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (β : ℝ) :
    gibbsVariance H β H =
      (∑ i, ∑ j, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
          Real.exp (-β * (hH.eigenvalues i + hH.eigenvalues j))) /
        (2 * (∑ i, Real.exp (-β * hH.eigenvalues i)) ^ 2) := by
  set Z : ℝ := ∑ i, Real.exp (-β * hH.eigenvalues i)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [gibbsVariance_def, hH.gibbsExpectation_sq_self_eq_div, hH.gibbsExpectation_self_eq_div]
  change (∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i)) / Z -
      ((∑ i, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i)) / Z) ^ 2 =
    (∑ i, ∑ j, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
        Real.exp (-β * (hH.eigenvalues i + hH.eigenvalues j))) / (2 * Z ^ 2)
  have hsum : ∑ i, ∑ j, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
        Real.exp (-β * (hH.eigenvalues i + hH.eigenvalues j)) =
      2 * (Z * ∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i) -
        (∑ i, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i)) ^ 2) := by
    have hexp : ∀ i j : m, Real.exp (-β * (hH.eigenvalues i + hH.eigenvalues j)) =
        Real.exp (-β * hH.eigenvalues i) * Real.exp (-β * hH.eigenvalues j) := fun i j ↦ by
      rw [mul_add, Real.exp_add]
    simp_rw [hexp]
    have hsplit : ∑ i, ∑ j, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
          (Real.exp (-β * hH.eigenvalues i) * Real.exp (-β * hH.eigenvalues j)) =
        (∑ i, ∑ j, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i) *
            Real.exp (-β * hH.eigenvalues j)) +
        (∑ i, ∑ j, Real.exp (-β * hH.eigenvalues i) *
            (hH.eigenvalues j ^ 2 * Real.exp (-β * hH.eigenvalues j))) -
        2 * (∑ i, ∑ j, (hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i)) *
            (hH.eigenvalues j * Real.exp (-β * hH.eigenvalues j))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    dsimp only [Z]; ring
  rw [hsum]
  field_simp [hZ.ne']
  simp_rw [mul_comm (hH.eigenvalues _) β]
  ring

/-- Whenever `H` has at least two distinct eigenvalues, `gibbsVariance H β H` is strictly positive
for every inverse temperature `β : ℝ`. -/
theorem IsHermitian.gibbsVariance_self_pos_of_ne_eigenvalues [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (hne : ∃ i j : m, hH.eigenvalues i ≠ hH.eigenvalues j) (β : ℝ) :
    0 < gibbsVariance H β H := by
  rw [hH.gibbsVariance_self_eq_sum_pairs]
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hterm : 0 < (hH.eigenvalues i₀ - hH.eigenvalues j₀) ^ 2 *
      Real.exp (-β * (hH.eigenvalues i₀ + hH.eigenvalues j₀)) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)) (Real.exp_pos _)
  have hnum : 0 < ∑ i, ∑ j, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 *
      Real.exp (-β * (hH.eigenvalues i + hH.eigenvalues j)) :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ⟨j₀, Finset.mem_univ j₀, hterm⟩⟩
  positivity

/-- Exact thermodynamic identity relating the von Neumann entropy of `gibbsDensity H β⁻¹` to the
internal energy and log-partition function for **every** `β : ℝ`:
`S(gibbsDensity H β⁻¹) = β * gibbsExpectation H β H + log (re Tr (exp (-β • H)))`. -/
theorem IsHermitian.vonNeumannEntropy_gibbsDensity_inv [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (β : ℝ) :
    (gibbsDensity H β⁻¹).vonNeumannEntropy =
      β * gibbsExpectation H β H + Real.log (RCLike.re (NormedSpace.exp (-(β • H))).trace) := by
  set ρ := gibbsDensity H β⁻¹
  have hρ : ρ.IsDensityMatrix := hH.isDensityMatrix_gibbsDensity β⁻¹
  have hker : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := le_rfl
  have hrel := hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker
  rw [relativeEntropy_self, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hrel
  have hlog := hH.cfc_log_gibbsDensity β⁻¹
  rw [inv_inv] at hlog
  rw [hlog] at hrel
  simp only [mul_sub, mul_neg, mul_smul_comm, mul_one, trace_sub, trace_neg, trace_smul,
    trace_mul_comm ρ H, map_sub, map_neg, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    hρ.re_trace] at hrel
  have hexp_mul : RCLike.re (H * ρ).trace = gibbsExpectation H β H := by
    rw [gibbsExpectation_def, trace_mul_comm]
  rw [hexp_mul] at hrel
  linarith

private lemma hasDerivAt_exp_neg_mul (r β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ Real.exp (-b * r)) (-r * Real.exp (-β * r)) β := by
  have hlin : HasDerivAt (fun b : ℝ ↦ -b * r) (-r) β := by
    simpa using (hasDerivAt_id' β).neg.mul_const r
  simpa [mul_comm] using hlin.exp

private lemma hasDerivAt_sum_exp_neg_mul {H : Matrix m m 𝕜} (hH : H.IsHermitian) (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ ∑ i, Real.exp (-b * hH.eigenvalues i))
      (-(∑ i, hH.eigenvalues i * Real.exp (-β * hH.eigenvalues i))) β := by
  have hd : HasDerivAt (fun b : ℝ ↦ ∑ i, Real.exp (-b * hH.eigenvalues i))
      (∑ i, (-hH.eigenvalues i) * Real.exp (-β * hH.eigenvalues i)) β :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_exp_neg_mul (hH.eigenvalues i) β
  exact hd.congr_deriv (by simp [Finset.sum_neg_distrib])

/-- Derivative of the partition function `β ↦ re Tr (exp (-β • H))` is
`-re Tr (H * exp (-β • H))`. -/
theorem IsHermitian.hasDerivAt_re_trace_exp_neg_smul {H : Matrix m m 𝕜} (hH : H.IsHermitian)
    (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ RCLike.re (NormedSpace.exp (-(b • H))).trace)
      (-RCLike.re (H * NormedSpace.exp (-(β • H))).trace) β := by
  have hfun : (fun b : ℝ ↦ RCLike.re (NormedSpace.exp (-(b • H))).trace) =
      fun b : ℝ ↦ ∑ i, Real.exp (-b * hH.eigenvalues i) := by
    ext b
    rw [exp_neg_smul_eq_cfc hH b, hH.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  rw [hfun]
  refine (hasDerivAt_sum_exp_neg_mul hH β).congr_deriv ?_
  rw [exp_neg_smul_eq_cfc hH β, hH.mul_cfc, hH.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]

/-- Derivative of `β ↦ log (re Tr (exp (-β • H)))` is `-gibbsExpectation H β H`. -/
theorem IsHermitian.hasDerivAt_log_re_trace_exp_neg_smul [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ Real.log (RCLike.re (NormedSpace.exp (-(b • H))).trace))
      (-gibbsExpectation H β H) β := by
  have hKβ : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hZpos : 0 < RCLike.re (NormedSpace.exp (-(β • H))).trace := hKβ.re_trace_exp_pos
  refine (hH.hasDerivAt_re_trace_exp_neg_smul β).log hZpos.ne' |>.congr_deriv ?_
  rw [gibbsExpectation_def, gibbsDensity_def, inv_inv, smul_mul_assoc, trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, trace_mul_comm]
  ring

/-- Derivative of the Gibbs internal energy expectation `β ↦ gibbsExpectation H β H` is
`-gibbsVariance H β H`. -/
theorem IsHermitian.hasDerivAt_gibbsExpectation_self [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ gibbsExpectation H b H) (-gibbsVariance H β H) β := by
  have hfun : (fun b : ℝ ↦ gibbsExpectation H b H) = fun b : ℝ ↦
      (∑ i, hH.eigenvalues i * Real.exp (-b * hH.eigenvalues i)) /
        (∑ i, Real.exp (-b * hH.eigenvalues i)) :=
    funext fun b ↦ hH.gibbsExpectation_self_eq_div b
  set Z := fun b : ℝ ↦ ∑ i, Real.exp (-b * hH.eigenvalues i)
  set N := fun b : ℝ ↦ ∑ i, hH.eigenvalues i * Real.exp (-b * hH.eigenvalues i)
  have hZ_pos : 0 < Z β := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ_deriv : HasDerivAt Z (-N β) β := hasDerivAt_sum_exp_neg_mul hH β
  have hN_deriv : HasDerivAt N (-(∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i)))
      β := by
    have hd : HasDerivAt N
        (∑ i, hH.eigenvalues i * ((-hH.eigenvalues i) * Real.exp (-β * hH.eigenvalues i))) β :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_exp_neg_mul (hH.eigenvalues i) β).const_mul (hH.eigenvalues i)
    refine hd.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  refine (hN_deriv.div hZ_deriv hZ_pos.ne').congr_deriv ?_
  rw [gibbsVariance_def, hH.gibbsExpectation_sq_self_eq_div, hH.gibbsExpectation_self_eq_div]
  change (-(∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i)) * Z β -
      N β * -N β) / Z β ^ 2 =
    -((∑ i, hH.eigenvalues i ^ 2 * Real.exp (-β * hH.eigenvalues i)) / Z β - (N β / Z β) ^ 2)
  field_simp [hZ_pos.ne']
  simp_rw [mul_comm (hH.eigenvalues _) β]
  ring

/-- **Thermodynamic `g`-theorem entropy derivative** for finite-dimensional Gibbs states:
at every inverse temperature `β : ℝ`,
`d/dβ S(gibbsDensity H β⁻¹) = -β * gibbsVariance H β H`.
Consequently, `dS/dβ ≤ 0` for `β ≥ 0` (strictly `< 0` for `β > 0` whenever `H` is non-scalar),
`dS/dβ = 0` at `β = 0`, and `dS/dβ > 0` for `β < 0` whenever `H` is non-scalar. -/
theorem IsHermitian.hasDerivAt_vonNeumannEntropy_gibbsDensity [Nonempty m] {H : Matrix m m 𝕜}
    (hH : H.IsHermitian) (β : ℝ) :
    HasDerivAt (fun b : ℝ ↦ (gibbsDensity H b⁻¹).vonNeumannEntropy)
      (-β * gibbsVariance H β H) β := by
  have hfun : (fun b : ℝ ↦ (gibbsDensity H b⁻¹).vonNeumannEntropy) = fun b : ℝ ↦
      b * gibbsExpectation H b H + Real.log (RCLike.re (NormedSpace.exp (-(b • H))).trace) :=
    funext fun b ↦ hH.vonNeumannEntropy_gibbsDensity_inv b
  rw [hfun]
  have hid := (hasDerivAt_id' β).mul (hH.hasDerivAt_gibbsExpectation_self β)
  have hlog := hH.hasDerivAt_log_re_trace_exp_neg_smul β
  refine (hid.add hlog).congr_deriv ?_
  simp only [one_mul]
  ring

/-- Non-vacuity and sharpness witness on `Fin 2` (`Pauli-Z` Hamiltonian `diag(1, -1)`):
`dS/dβ < 0` for `β = 1 > 0` and `dS/dβ > 0` for `β = -1 < 0`. -/
theorem exists_pauliZ_gibbsEntropy_deriv_sign_flip :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧
      0 < gibbsVariance H 1 H ∧
      deriv (fun b : ℝ ↦ (gibbsDensity H b⁻¹).vonNeumannEntropy) 1 < 0 ∧
      0 < deriv (fun b : ℝ ↦ (gibbsDensity H b⁻¹).vonNeumannEntropy) (-1) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hne : ∃ i j : Fin 2, hH.eigenvalues i ≠ hH.eigenvalues j := by
    by_contra hall
    push Not at hall
    have hdiag : ∀ i : Fin 2, H i i = (hH.eigenvalues 0 : ℂ) := by
      intro i
      have hev : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
          (hH.eigenvalues 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · simp [hall a 0]
        · simp [hab]
      have hspec := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i i) hH.spectral_theorem
      rw [hev, map_smul, map_one] at hspec
      simpa using hspec
    have h01 := (hdiag 0).trans (hdiag 1).symm
    simp [H] at h01
    norm_num at h01
  have hv1 : 0 < gibbsVariance H 1 H := hH.gibbsVariance_self_pos_of_ne_eigenvalues hne 1
  have hvm1 : 0 < gibbsVariance H (-1) H := hH.gibbsVariance_self_pos_of_ne_eigenvalues hne (-1)
  refine ⟨H, hH, hv1, ?_, ?_⟩
  · rw [(hH.hasDerivAt_vonNeumannEntropy_gibbsDensity 1).deriv]
    linarith
  · rw [(hH.hasDerivAt_vonNeumannEntropy_gibbsDensity (-1)).deriv]
    linarith

end SpectralAndDeriv

end Matrix

end
