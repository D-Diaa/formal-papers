/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Fisher Information, Symmetric Logarithmic Derivative, and Convex-Roof Optimality

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the matrix algebraic and variational theory of quantum Fisher information:
- pure-state rank-one projectors `Matrix.pureState`, state expectations `Matrix.stateExpectation`,
  and pure-state energy variances `Matrix.pureEnergyVariance`;
- the symmetric logarithmic derivative / state observable `Matrix.stateObservable`, characterized on
  the positive semidefinite cone by `1 / 2 • (X * ρ + ρ * X) = CFC.sqrt ρ * H * CFC.sqrt ρ` and
  `ker ρ ≤ ker X`, agreeing with `Matrix.lyapunovSolve` when `ρ.PosDef`;
- the quantum Fisher information `Matrix.quantumFisherInfo`, its spectral-sum formula,
  nonnegativity, vanishing iff `Commute ρ H`, unitary invariance, scaling, pure-state evaluation,
  and variance bound;
- the Tóth–Petz / Yu convex-roof variational theorem and uniqueness are developed in
  `PaperLib.InformationTheory.QuantumEntropy.QuantumFisherRoof`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.pureState` through `Matrix.pureEnergyVariance_unitaryConj`.
- `Matrix.stateObservable` through `Matrix.stateObservable_pureState`.
- `Matrix.quantumFisherInfo` through `Matrix.quantumFisherInfo_le_four_mul_variance`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Pure States, Expectation Value, and Pure-State Energy Variance -/

section PureStates

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- The rank-one pure-state matrix `ψ ψᴴ = vecMulVec ψ (star ψ)` of a vector `ψ : n → 𝕜`. -/
def pureState (ψ : n → 𝕜) : Matrix n n 𝕜 := Matrix.vecMulVec ψ (star ψ)

/-- Definitional expansion of `Matrix.pureState`. -/
theorem pureState_def (ψ : n → 𝕜) : pureState ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Entrywise formula for `Matrix.pureState`. -/
@[simp, grind =]
theorem pureState_apply (ψ : n → 𝕜) (i j : n) : pureState ψ i j = ψ i * star (ψ j) := by rfl

/-- Scaling a vector scales its pure-state matrix by `c * star c`. -/
theorem pureState_smul (c : 𝕜) (ψ : n → 𝕜) :
    pureState (c • ψ) = (c * star c) • pureState ψ := by
  ext i j
  simp only [pureState_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  ring

private lemma pureState_smul_norm_eq_one {c : 𝕜} (hc : ‖c‖ = 1) (ψ : n → 𝕜) :
    pureState (c • ψ) = pureState ψ := by
  have hc2 : c * star c = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, hc]; norm_num
  rw [pureState_smul, hc2, one_smul]

/-- Every pure-state matrix `pureState ψ` is positive semidefinite. -/
theorem pureState_posSemidef (ψ : n → 𝕜) : (pureState ψ).PosSemidef := by
  rw [pureState_def]; exact posSemidef_vecMulVec_self_star ψ

/-- Every pure-state matrix `pureState ψ` is Hermitian. -/
theorem pureState_isHermitian (ψ : n → 𝕜) : (pureState ψ).IsHermitian :=
  (pureState_posSemidef ψ).isHermitian

variable [Fintype n]

/-- Matrix-vector action `(pureState ψ) *ᵥ v = (star ψ ⬝ᵥ v) • ψ`. -/
theorem pureState_mulVec (ψ v : n → 𝕜) : pureState ψ *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  ext i; simp [mulVec, dotProduct, pureState_apply, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma trace_pureState_mul (ψ : n → 𝕜) (A : Matrix n n 𝕜) :
    (pureState ψ * A).trace = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [trace, diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec, Finset.mul_sum,
    Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The trace of `pureState ψ` is `star ψ ⬝ᵥ ψ`. -/
theorem pureState_trace (ψ : n → 𝕜) : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [trace, diag, pureState_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `pureState ψ` is a density matrix if and only if `star ψ ⬝ᵥ ψ = 1`. -/
theorem pureState_isDensityMatrix_iff {ψ : n → 𝕜} :
    (pureState ψ).IsDensityMatrix ↔ star ψ ⬝ᵥ ψ = 1 := by
  rw [isDensityMatrix_iff, pureState_trace]
  exact and_iff_right (pureState_posSemidef ψ)

/-- For a normalized vector `ψ` (`star ψ ⬝ᵥ ψ = 1`), `pureState ψ` is idempotent. -/
theorem pureState_mul_self {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply]
  have h1 : ∑ k : n, ψ i * star (ψ k) * (ψ k * star (ψ j)) =
      ψ i * (star ψ ⬝ᵥ ψ) * star (ψ j) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hψ, mul_one]

private lemma mul_pureState_mul_conjTranspose (A : Matrix n n 𝕜) (ψ : n → 𝕜) :
    A * pureState ψ * Aᴴ = pureState (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ x : n, (∑ y : n, A i y * (ψ y * star (ψ x))) * star (A j x)
      = ∑ x : n, ∑ y : n, A i y * ψ y * (star (A j x) * star (ψ x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : n, ∑ x : n, A i y * ψ y * (star (A j x) * star (ψ x)) := Finset.sum_comm
    _ = (∑ y : n, A i y * ψ y) * ∑ x : n, star (A j x) * star (ψ x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]

/-- Unit vectors determine the same pure-state density matrix iff they differ by a unit-modulus
scalar factor. -/
theorem pureState_eq_iff_collinear {ψ₁ ψ₂ : n → 𝕜}
    (h₁ : star ψ₁ ⬝ᵥ ψ₁ = 1) (h₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) :
    pureState ψ₁ = pureState ψ₂ ↔ ∃ c : 𝕜, ‖c‖ = 1 ∧ ψ₁ = c • ψ₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc, h⟩ ↦ by rw [h, pureState_smul_norm_eq_one hc]⟩
  let c : 𝕜 := star ψ₂ ⬝ᵥ ψ₁
  have hcol : ψ₁ = c • ψ₂ := by
    calc ψ₁ = (star ψ₁ ⬝ᵥ ψ₁) • ψ₁ := by rw [h₁, one_smul]
      _ = pureState ψ₁ *ᵥ ψ₁ := (pureState_mulVec ψ₁ ψ₁).symm
      _ = c • ψ₂ := by rw [heq, pureState_mulVec]
  have hsq : ‖c‖ ^ 2 = 1 := by
    have hdot : star (c • ψ₂) ⬝ᵥ (c • ψ₂) = 1 := hcol ▸ h₁
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h₂, mul_one,
      mul_comm, RCLike.star_def, RCLike.mul_conj] at hdot
    simpa [RCLike.ofReal_re, RCLike.one_re] using congrArg RCLike.re hdot
  exact ⟨c, by nlinarith [norm_nonneg c], hcol⟩

/-- The real expectation value `RCLike.re (ρ * H).trace` of observable `H` in state `ρ`. -/
def stateExpectation (ρ H : Matrix n n 𝕜) : ℝ := RCLike.re (ρ * H).trace

/-- Definitional expansion of `Matrix.stateExpectation`. -/
theorem stateExpectation_def (ρ H : Matrix n n 𝕜) :
    stateExpectation ρ H = RCLike.re (ρ * H).trace := by rfl

/-- Expectation of `H` in `pureState ψ` equals `RCLike.re (star ψ ⬝ᵥ (H *ᵥ ψ))`. -/
theorem pureState_stateExpectation (H : Matrix n n 𝕜) (ψ : n → 𝕜) :
    stateExpectation (pureState ψ) H = RCLike.re (star ψ ⬝ᵥ (H *ᵥ ψ)) := by
  rw [stateExpectation_def, trace_pureState_mul]

private lemma re_star_dotProduct_self_eq_sum_norm_sq (w : n → 𝕜) :
    RCLike.re (star w ⬝ᵥ w) = ∑ i : n, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma star_dotProduct_mulVec_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (ψ : n → 𝕜) : star ψ ⬝ᵥ (A *ᵥ ψ) = ((RCLike.re (star ψ ⬝ᵥ (A *ᵥ ψ)) : ℝ) : 𝕜) := by
  have hsa : starRingEnd 𝕜 (star ψ ⬝ᵥ (A *ᵥ ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    simp only [← RCLike.star_def, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (A j i) = A i j := congrFun (congrFun hA.eq i) j
    rw [hij]; ring
  exact (RCLike.conj_eq_iff_re.mp hsa).symm

variable [DecidableEq n]

private lemma sub_real_smul_one_sq (A : Matrix n n 𝕜) (e : ℝ) :
    (A - (e : 𝕜) • (1 : Matrix n n 𝕜)) ^ 2 =
      A ^ 2 - (2 * e : 𝕜) • A + (e ^ 2 : 𝕜) • (1 : Matrix n n 𝕜) := by
  rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.one_mul,
    ← sq A, ← sq (e : 𝕜)]
  have h2 : (2 * e : 𝕜) • A = (e : 𝕜) • A + (e : 𝕜) • A := by
    rw [← add_smul, ← two_mul]
  rw [h2]; abel

private lemma re_trace_mul_sub_sq {ρ A : Matrix n n 𝕜} {e : ℝ} (hρtr : ρ.trace = 1) :
    RCLike.re (ρ * (A - (e : 𝕜) • (1 : Matrix n n 𝕜)) ^ 2).trace =
      RCLike.re (ρ * A ^ 2).trace - 2 * e * RCLike.re (ρ * A).trace + e ^ 2 := by
  rw [sub_real_smul_one_sq, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Matrix.mul_smul,
    Matrix.mul_smul, trace_smul, trace_smul, Matrix.mul_one, smul_eq_mul, smul_eq_mul, map_add,
    map_sub]
  have ht1 : RCLike.re ((2 * e : 𝕜) * (ρ * A).trace) = 2 * e * RCLike.re (ρ * A).trace := by
    rw [show (2 * e : 𝕜) = RCLike.ofReal (2 * e) by push_cast; rfl, RCLike.re_ofReal_mul]
  have ht2 : RCLike.re ((e ^ 2 : 𝕜) * ρ.trace) = e ^ 2 := by
    rw [show (e ^ 2 : 𝕜) = RCLike.ofReal (e ^ 2) by push_cast; rfl, hρtr, mul_one,
      RCLike.ofReal_re]
  rw [ht1, ht2]

private lemma conj_mul_conj_of_conjTranspose_mul {U : Matrix n n 𝕜} (hUU : Uᴴ * U = 1)
    (A B : Matrix n n 𝕜) : (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_sq_of_conjTranspose_mul {U : Matrix n n 𝕜} (hUU : Uᴴ * U = 1)
    (A : Matrix n n 𝕜) : (U * A * Uᴴ) ^ 2 = U * A ^ 2 * Uᴴ := by
  rw [sq, conj_mul_conj_of_conjTranspose_mul hUU, ← sq]

private lemma trace_conj_mul_of_conjTranspose_mul {U : Matrix n n 𝕜} (hUU : Uᴴ * U = 1)
    (A B : Matrix n n 𝕜) : (U * A * Uᴴ * (U * B * Uᴴ)).trace = (A * B).trace := by
  rw [conj_mul_conj_of_conjTranspose_mul hUU, trace_conj_of_conjTranspose_mul_self hUU]

/-- The pure-state energy variance
`RCLike.re (pureState ψ * H ^ 2).trace - (stateExpectation (pureState ψ) H) ^ 2`. -/
def pureEnergyVariance (H : Matrix n n 𝕜) (ψ : n → 𝕜) : ℝ :=
  RCLike.re (pureState ψ * H ^ 2).trace - (stateExpectation (pureState ψ) H) ^ 2

/-- Definitional expansion of `Matrix.pureEnergyVariance`. -/
theorem pureEnergyVariance_def (H : Matrix n n 𝕜) (ψ : n → 𝕜) :
    pureEnergyVariance H ψ =
      RCLike.re (pureState ψ * H ^ 2).trace - (stateExpectation (pureState ψ) H) ^ 2 := by rfl

/-- Exact sum-of-squares formula for `pureEnergyVariance H ψ` on unit vectors and Hermitian `H`. -/
theorem pureEnergyVariance_eq_sum_norm_sq {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureEnergyVariance H ψ =
      ∑ i : n, ‖((H - (stateExpectation (pureState ψ) H : 𝕜) •
        (1 : Matrix n n 𝕜)) *ᵥ ψ) i‖ ^ 2 := by
  let e : ℝ := stateExpectation (pureState ψ) H
  let B : Matrix n n 𝕜 := H - (e : 𝕜) • (1 : Matrix n n 𝕜)
  have hB : B.IsHermitian := by
    refine hH.sub ?_
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact isHermitian_one.smul (IsSelfAdjoint.all e)
  have hB_tr : (pureState ψ * B ^ 2).trace = star (B *ᵥ ψ) ⬝ᵥ (B *ᵥ ψ) := by
    rw [trace_pureState_mul, sq, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec, hB.eq]
  have htr := re_trace_mul_sub_sq (A := H) (e := e) (by rw [pureState_trace, hψ])
  rw [← re_star_dotProduct_self_eq_sum_norm_sq, ← hB_tr, htr, pureEnergyVariance_def,
    stateExpectation_def]
  dsimp only [e]; rw [stateExpectation_def]; ring

/-- The pure-state energy variance of a Hermitian observable on a unit vector is nonnegative. -/
theorem pureEnergyVariance_nonneg {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) : 0 ≤ pureEnergyVariance H ψ := by
  rw [pureEnergyVariance_eq_sum_norm_sq hH hψ]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Unitary invariance of `Matrix.pureEnergyVariance`. -/
theorem pureEnergyVariance_unitaryConj (U : Matrix.unitaryGroup n 𝕜)
    (H : Matrix n n 𝕜) (ψ : n → 𝕜) :
    pureEnergyVariance ((U : Matrix n n 𝕜) * H * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) *ᵥ ψ) = pureEnergyVariance H ψ := by
  let Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hUU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  have hp : pureState (Um *ᵥ ψ) = Um * pureState ψ * Umᴴ :=
    (mul_pureState_mul_conjTranspose Um ψ).symm
  rw [pureEnergyVariance_def, pureEnergyVariance_def, stateExpectation_def, stateExpectation_def,
    hp, conj_sq_of_conjTranspose_mul hUU H, trace_conj_mul_of_conjTranspose_mul hUU (pureState ψ),
    trace_conj_mul_of_conjTranspose_mul hUU (pureState ψ)]

end PureStates

/-! ### 2. The State Observable / Symmetric Logarithmic Derivative Operator -/

section StateObservable

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_sqrt_eq_cfc {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ = cfc Real.sqrt ρ := by
  have hpsd : (cfc Real.sqrt ρ).PosSemidef := by
    rw [hρ.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    exact (PosSemidef.diagonal fun i ↦ by
      simp [Real.sqrt_nonneg]).mul_mul_conjTranspose_same _
  refine CFC.sqrt_unique ?_ hpsd.nonneg
  rw [← cfc_mul Real.sqrt Real.sqrt ρ
    (ρ.finite_real_spectrum.continuousOn _) (ρ.finite_real_spectrum.continuousOn _)]
  have hsq : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) ρ = cfc (fun x : ℝ ↦ x) ρ := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
  rw [hsq, cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint]

private lemma cfc_sqrt_eq_spectral {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ (Real.sqrt (hρ.isHermitian.eigenvalues i) : 𝕜)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [cfc_sqrt_eq_cfc hρ, hρ.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private lemma spectral_eq_of_posSemidef {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    ρ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : 𝕜)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Function.comp_def] using hρ.isHermitian.spectral_theorem

/-- The **state observable** (symmetric logarithmic derivative operator) `stateObservable ρ H`
associated with a positive semidefinite matrix `ρ` and Hermitian `H`, defined in the eigenbasis
of `ρ` by `M_{ij} = (2 √(λ_i λ_j) / (λ_i + λ_j)) (Uᴴ H U)_{ij}` (and `0` otherwise). -/
def stateObservable (ρ H : Matrix n n 𝕜) : Matrix n n 𝕜 := by
  classical
  exact if h : ρ.PosSemidef ∧ H.IsHermitian then
    let U : Matrix n n 𝕜 := (h.1.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    let ev : n → ℝ := h.1.isHermitian.eigenvalues
    let H' : Matrix n n 𝕜 := Uᴴ * H * U
    let M : Matrix n n 𝕜 := Matrix.of fun i j ↦
      (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j
    U * M * Uᴴ
  else 0

/-- Definitional expansion of `Matrix.stateObservable`. -/
theorem stateObservable_def (ρ H : Matrix n n 𝕜) :
    stateObservable ρ H = by
      classical
      exact if h : ρ.PosSemidef ∧ H.IsHermitian then
        let U : Matrix n n 𝕜 := (h.1.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
        let ev : n → ℝ := h.1.isHermitian.eigenvalues
        let H' : Matrix n n 𝕜 := Uᴴ * H * U
        let M : Matrix n n 𝕜 := Matrix.of fun i j ↦
          (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j
        U * M * Uᴴ
      else 0 := by rfl

private lemma stateObservable_eq_of_posSemidef {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    stateObservable ρ H =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
        (Matrix.of fun i j ↦
          (((2 * Real.sqrt (hρ.isHermitian.eigenvalues i * hρ.isHermitian.eigenvalues j)) /
            (hρ.isHermitian.eigenvalues i + hρ.isHermitian.eigenvalues j) : ℝ) : 𝕜) *
            ((hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * H *
              (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)) i j) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  classical
  rw [stateObservable_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hρ, hH⟩).elim

/-- `Matrix.stateObservable ρ H` is unconditionally Hermitian. -/
theorem isHermitian_stateObservable (ρ H : Matrix n n 𝕜) : (stateObservable ρ H).IsHermitian := by
  classical
  rw [stateObservable_def]
  split_ifs with h
  · rcases h with ⟨hρ, hH⟩
    let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    let ev : n → ℝ := hρ.isHermitian.eigenvalues
    let H' : Matrix n n 𝕜 := Uᴴ * H * U
    have hH' : H'.IsHermitian := isHermitian_conjTranspose_mul_mul U hH
    let M : Matrix n n 𝕜 := Matrix.of fun i j ↦
      (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j
    have hM : M.IsHermitian := by
      ext i j
      simp only [M, conjTranspose_apply, Matrix.of_apply, star_mul', RCLike.star_def,
        RCLike.conj_ofReal, mul_comm (ev j) (ev i), add_comm (ev j) (ev i)]
      have hij : starRingEnd 𝕜 (H' j i) = H' i j := congrFun (congrFun hH'.eq i) j
      rw [hij, mul_comm]
    exact isHermitian_mul_mul_conjTranspose U hM
  · exact isHermitian_zero

/-- Anticommutator Lyapunov identity for `Matrix.stateObservable`:
`1 / 2 • (L * ρ + ρ * L) = CFC.sqrt ρ * H * CFC.sqrt ρ`. -/
theorem anticomm_stateObservable {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    (1 / 2 : 𝕜) • (stateObservable ρ H * ρ + ρ * stateObservable ρ H) =
      CFC.sqrt ρ * H * CFC.sqrt ρ := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  let H' : Matrix n n 𝕜 := Uᴴ * H * U
  let M : Matrix n n 𝕜 := Matrix.of fun i j ↦
    (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hL : stateObservable ρ H = U * M * Uᴴ := stateObservable_eq_of_posSemidef hρ hH
  have hρs : ρ = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := spectral_eq_of_posSemidef hρ
  have hsqrt : CFC.sqrt ρ = U * diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) * Uᴴ :=
    cfc_sqrt_eq_spectral hρ
  have hM_mid : (1 / 2 : 𝕜) • (M * diagonal (fun i ↦ (ev i : 𝕜)) +
      diagonal (fun i ↦ (ev i : 𝕜)) * M) =
      diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) * H' *
        diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul, M, Matrix.of_apply]
    have ha := hρ.eigenvalues_nonneg i
    by_cases hsum : ev i + ev j = 0
    · have hai : ev i = 0 := by linarith [hρ.eigenvalues_nonneg j]
      have hbj : ev j = 0 := by linarith [hρ.eigenvalues_nonneg j]
      simp [hai, hbj]
    · have hreal : (1 / 2 : ℝ) * (ev j + ev i) * (2 * Real.sqrt (ev i * ev j) / (ev i + ev j)) =
          Real.sqrt (ev i) * Real.sqrt (ev j) := by
        rw [Real.sqrt_mul ha]; field_simp [hsum]; ring
      have hcast := congrArg (fun r : ℝ ↦ (r : 𝕜) * H' i j) hreal
      push_cast at hcast
      calc (1 / 2 : 𝕜) * (↑(2 * Real.sqrt (ev i * ev j) / (ev i + ev j)) * H' i j * ↑(ev j) +
            ↑(ev i) * (↑(2 * Real.sqrt (ev i * ev j) / (ev i + ev j)) * H' i j))
          = (1 / 2 : 𝕜) * (↑(ev j) + ↑(ev i)) *
              (2 * ↑(Real.sqrt (ev i * ev j)) / (↑(ev i) + ↑(ev j))) * H' i j := by
                push_cast; ring
        _ = ↑(Real.sqrt (ev i)) * H' i j * ↑(Real.sqrt (ev j)) := by
              rw [hcast]; ring
  have hlhs : stateObservable ρ H * ρ + ρ * stateObservable ρ H =
      U * (M * diagonal (fun i ↦ (ev i : 𝕜)) + diagonal (fun i ↦ (ev i : 𝕜)) * M) * Uᴴ := by
    rw [hL, hρs, conj_mul_conj_of_conjTranspose_mul hUU, conj_mul_conj_of_conjTranspose_mul hUU,
      ← Matrix.add_mul, ← Matrix.mul_add]
  have hrhs : CFC.sqrt ρ * H * CFC.sqrt ρ =
      U * (diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) * H' *
        diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜))) * Uᴴ := by
    rw [hsqrt]
    simp only [H', Matrix.mul_assoc]
  rw [hlhs, hrhs, ← hM_mid, Matrix.mul_smul, Matrix.smul_mul]

/-- The kernel of `ρ` is contained in the kernel of `stateObservable ρ H`. -/
theorem mulVec_stateObservable_eq_zero_of_mulVec_eq_zero {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) {v : n → 𝕜} (hv : ρ *ᵥ v = 0) :
    stateObservable ρ H *ᵥ v = 0 := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  let H' : Matrix n n 𝕜 := Uᴴ * H * U
  let w : n → 𝕜 := Uᴴ *ᵥ v
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hρs : ρ = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := spectral_eq_of_posSemidef hρ
  have hdiag : diagonal (fun i ↦ (ev i : 𝕜)) *ᵥ w = 0 := by
    have h1 : Uᴴ *ᵥ (ρ *ᵥ v) = 0 := by rw [hv, mulVec_zero]
    rw [hρs] at h1
    calc diagonal (fun i ↦ (ev i : 𝕜)) *ᵥ w
        = ((Uᴴ * U) * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) *ᵥ v := by
            rw [hUU, Matrix.one_mul]; simp only [w, mulVec_mulVec]
      _ = Uᴴ *ᵥ ((U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) *ᵥ v) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := h1
  have hMw : (Matrix.of fun i j ↦
      (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j) *ᵥ w = 0 := by
    ext i; simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congrFun hdiag j
    simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hj
    rcases hj with hj0 | hwj
    · simp [RCLike.ofReal_eq_zero.mp hj0]
    · simp [hwj]
  rw [stateObservable_eq_of_posSemidef hρ hH, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (congrArg (U *ᵥ ·) hMw).trans (mulVec_zero U)

/-- **General uniqueness on the positive semidefinite cone**: any `X` solving
`1 / 2 • (X * ρ + ρ * X) = CFC.sqrt ρ * H * CFC.sqrt ρ` with `ker ρ ≤ ker X` equals
`stateObservable ρ H`. -/
theorem stateObservable_eq_of_anticomm_ker {ρ H X : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian)
    (hanti : (1 / 2 : 𝕜) • (X * ρ + ρ * X) = CFC.sqrt ρ * H * CFC.sqrt ρ)
    (hker : ∀ v : n → 𝕜, ρ *ᵥ v = 0 → X *ᵥ v = 0) :
    X = stateObservable ρ H := by
  let Δ : Matrix n n 𝕜 := X - stateObservable ρ H
  have hΔ_anti : Δ * ρ + ρ * Δ = 0 := by
    have hsub : (1 / 2 : 𝕜) • (Δ * ρ + ρ * Δ) = 0 := by
      have h1 : Δ * ρ + ρ * Δ = (X * ρ + ρ * X) -
          (stateObservable ρ H * ρ + ρ * stateObservable ρ H) := by
        dsimp only [Δ]; rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [h1, smul_sub, hanti, anticomm_stateObservable hρ hH, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (one_div_ne_zero two_ne_zero)
  have hΔ_ker : ∀ v : n → 𝕜, ρ *ᵥ v = 0 → Δ *ᵥ v = 0 := fun v hv ↦ by
    simp only [Δ, sub_mulVec, hker v hv, mulVec_stateObservable_eq_zero_of_mulVec_eq_zero hρ hH hv,
      sub_zero]
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hρs : ρ = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := spectral_eq_of_posSemidef hρ
  let Δ' : Matrix n n 𝕜 := Uᴴ * Δ * U
  have hΔ'_eq : Δ' * diagonal (fun i ↦ (ev i : 𝕜)) + diagonal (fun i ↦ (ev i : 𝕜)) * Δ' = 0 := by
    have h0 : Uᴴ * (Δ * ρ + ρ * Δ) * U = 0 := by rw [hΔ_anti, Matrix.mul_zero, Matrix.zero_mul]
    rw [hρs] at h0
    have hD1 : Δ' * diagonal (fun i ↦ (ev i : 𝕜)) =
        Uᴴ * (Δ * (U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ)) * U := by
      calc (Uᴴ * Δ * U) * diagonal (fun i ↦ (ev i : 𝕜))
          = Uᴴ * Δ * U * (diagonal (fun i ↦ (ev i : 𝕜)) * (Uᴴ * U)) := by
              rw [hUU, Matrix.mul_one]
        _ = Uᴴ * (Δ * (U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ)) * U := by
              simp only [Matrix.mul_assoc]
    have hD2 : diagonal (fun i ↦ (ev i : 𝕜)) * Δ' =
        Uᴴ * ((U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) * Δ) * U := by
      calc diagonal (fun i ↦ (ev i : 𝕜)) * (Uᴴ * Δ * U)
          = ((Uᴴ * U) * diagonal (fun i ↦ (ev i : 𝕜))) * (Uᴴ * Δ * U) := by
              rw [hUU, Matrix.one_mul]
        _ = Uᴴ * ((U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) * Δ) * U := by
              simp only [Matrix.mul_assoc]
    rw [hD1, hD2, ← Matrix.add_mul, ← Matrix.mul_add]
    exact h0
  have hΔ'_zero : Δ' = 0 := by
    ext i j
    by_cases hsum : ev i + ev j = 0
    · have hbj : ev j = 0 := by linarith [hρ.eigenvalues_nonneg i, hρ.eigenvalues_nonneg j]
      have hρb : ρ *ᵥ ⇑(hρ.isHermitian.eigenvectorBasis j) = 0 := by
        rw [hρ.isHermitian.mulVec_eigenvectorBasis]; dsimp only [ev] at hbj; rw [hbj, zero_smul]
      have hcol : Δ' *ᵥ Pi.single j (1 : 𝕜) = 0 := by
        have h1 : U *ᵥ Pi.single j (1 : 𝕜) = ⇑(hρ.isHermitian.eigenvectorBasis j) :=
          hρ.isHermitian.eigenvectorUnitary_mulVec j
        rw [show Δ' *ᵥ Pi.single j (1 : 𝕜) = Uᴴ *ᵥ (Δ *ᵥ (U *ᵥ Pi.single j 1)) by
            simp only [Δ', mulVec_mulVec, Matrix.mul_assoc], h1, hΔ_ker _ hρb, mulVec_zero]
      simpa [mulVec_single_one] using congrFun hcol i
    · have hij := congrFun (congrFun hΔ'_eq i) j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.zero_apply] at hij
      have hfac : ((ev i + ev j : ℝ) : 𝕜) * Δ' i j = 0 := by push_cast; linear_combination hij
      exact (mul_eq_zero.mp hfac).resolve_left (RCLike.ofReal_ne_zero.mpr hsum)
  have hΔ_zero : Δ = 0 := by
    calc Δ = (U * Uᴴ) * Δ * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * Δ' * Uᴴ := by simp only [Δ', Matrix.mul_assoc]
      _ = 0 := by rw [hΔ'_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hΔ_zero

/-- For positive definite `ρ`, `stateObservable ρ H` coincides with
`lyapunovSolve ((1 / 2 : 𝕜) • ρ) (CFC.sqrt ρ * H * CFC.sqrt ρ)`. -/
theorem stateObservable_eq_lyapunovSolve {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (hH : H.IsHermitian) :
    stateObservable ρ H = lyapunovSolve ((1 / 2 : 𝕜) • ρ) (CFC.sqrt ρ * H * CFC.sqrt ρ) := by
  have hS : ((1 / 2 : 𝕜) • ρ).PosDef := by
    rw [show (1 / 2 : 𝕜) • ρ = (1 / 2 : ℝ) • ρ by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]; push_cast; rfl]
    exact hρ.smul (by norm_num)
  symm
  refine hS.lyapunovSolve_eq_of_eq ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, add_comm,
    anticomm_stateObservable hρ.posSemidef hH]

/-- For positive definite `ρ`, any solution `X` of the anticommutator Lyapunov equation equals
`stateObservable ρ H`. -/
theorem stateObservable_eq_of_anticomm {ρ H X : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (hH : H.IsHermitian)
    (hanti : (1 / 2 : 𝕜) • (X * ρ + ρ * X) = CFC.sqrt ρ * H * CFC.sqrt ρ) :
    X = stateObservable ρ H :=
  stateObservable_eq_of_anticomm_ker hρ.posSemidef hH hanti fun v hv ↦ by
    have hv0 : v = 0 := by
      by_contra hne
      have hpos := hρ.re_dotProduct_pos hne
      rw [hv, dotProduct_zero, map_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hv0, mulVec_zero]

/-- If `ρ` is positive definite and commutes with Hermitian `H`, then `stateObservable ρ H = H`. -/
theorem stateObservable_eq_self_of_commute {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (hH : H.IsHermitian) (hcomm : Commute ρ H) :
    stateObservable ρ H = H := by
  symm
  refine stateObservable_eq_of_anticomm hρ hH ?_
  have hcomm_sqrt : Commute (CFC.sqrt ρ) H := by
    rw [cfc_sqrt_eq_cfc hρ.posSemidef]
    exact hρ.isHermitian.cfc_mul_eq_mul_cfc hρ.isHermitian hcomm.eq Real.sqrt
  calc (1 / 2 : 𝕜) • (H * ρ + ρ * H) = (1 / 2 : 𝕜) • ((2 : 𝕜) • (H * ρ)) := by
        rw [hcomm.eq, two_smul]
    _ = H * (CFC.sqrt ρ * CFC.sqrt ρ) := by
        rw [smul_smul]; norm_num; rw [CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
    _ = CFC.sqrt ρ * H * CFC.sqrt ρ := by
        rw [← Matrix.mul_assoc, hcomm_sqrt.eq, Matrix.mul_assoc]

/-- Expectation compatibility: `RCLike.re (ρ * stateObservable ρ H).trace = RCLike.re (ρ * H).trace`
for positive semidefinite `ρ` and Hermitian `H`. -/
theorem trace_mul_stateObservable {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    RCLike.re (ρ * stateObservable ρ H).trace = RCLike.re (ρ * H).trace := by
  have h1 : ((1 / 2 : 𝕜) • (stateObservable ρ H * ρ + ρ * stateObservable ρ H)).trace =
      (ρ * stateObservable ρ H).trace := by
    rw [trace_smul, trace_add, trace_mul_comm (stateObservable ρ H) ρ, ← two_smul 𝕜, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    norm_num
  rw [anticomm_stateObservable hρ hH, hρ.trace_sqrt_mul_mul_sqrt H, trace_mul_comm] at h1
  rw [h1]

/-- Unitary covariance of `Matrix.stateObservable`. -/
theorem stateObservable_unitaryConj (U : Matrix.unitaryGroup n 𝕜) (ρ H : Matrix n n 𝕜) :
    stateObservable ((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) * H * (U : Matrix n n 𝕜)ᴴ) =
      (U : Matrix n n 𝕜) * stateObservable ρ H * (U : Matrix n n 𝕜)ᴴ := by
  let Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hUU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  have hpsd_iff : (Um * ρ * Umᴴ).PosSemidef ↔ ρ.PosSemidef :=
    posSemidef_conj_iff_of_conjTranspose_mul_self hUU
  have hherm_iff : (Um * H * Umᴴ).IsHermitian ↔ H.IsHermitian :=
    isHermitian_conj_iff_of_conjTranspose_mul_self hUU
  by_cases h : ρ.PosSemidef ∧ H.IsHermitian
  · rcases h with ⟨hρ, hH⟩
    have hρU : (Um * ρ * Umᴴ).PosSemidef := hpsd_iff.mpr hρ
    have hHU : (Um * H * Umᴴ).IsHermitian := hherm_iff.mpr hH
    have hsqrtU : CFC.sqrt (Um * ρ * Umᴴ) = Um * CFC.sqrt ρ * Umᴴ := by
      rw [cfc_sqrt_eq_cfc hρU, cfc_sqrt_eq_cfc hρ]
      exact cfc_conj_of_conjTranspose_mul_self hUU Real.sqrt_zero ρ
    symm
    refine stateObservable_eq_of_anticomm_ker hρU hHU ?_ ?_
    · rw [hsqrtU, conj_mul_conj_of_conjTranspose_mul hUU, conj_mul_conj_of_conjTranspose_mul hUU,
        conj_mul_conj_of_conjTranspose_mul hUU, conj_mul_conj_of_conjTranspose_mul hUU,
        ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
        anticomm_stateObservable hρ hH]
    · intro v hv
      have hv' : ρ *ᵥ (Umᴴ *ᵥ v) = 0 := by
        have h1 : Umᴴ *ᵥ ((Um * ρ * Umᴴ) *ᵥ v) = 0 := by rw [hv, mulVec_zero]
        rw [mulVec_mulVec] at h1
        simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUU, Matrix.one_mul,
          ← mulVec_mulVec] using h1
      rw [← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_stateObservable_eq_zero_of_mulVec_eq_zero hρ hH hv', mulVec_zero]
  · have hnot : ¬((Um * ρ * Umᴴ).PosSemidef ∧ (Um * H * Umᴴ).IsHermitian) :=
      fun ⟨h1, h2⟩ ↦ h ⟨hpsd_iff.mp h1, hherm_iff.mp h2⟩
    have hL : stateObservable (Um * ρ * Umᴴ) (Um * H * Umᴴ) = 0 := by
      classical
      rw [stateObservable_def]
      split_ifs
      rfl
    have hR : stateObservable ρ H = 0 := by
      classical
      rw [stateObservable_def]
      split_ifs
      rfl
    rw [hL, hR, Matrix.mul_zero, Matrix.zero_mul]

/-- Positive-scalar invariance of `Matrix.stateObservable`: for `0 < c`,
`stateObservable (c • ρ) H = stateObservable ρ H`. -/
theorem stateObservable_smul {c : ℝ} (hc : 0 < c) (ρ H : Matrix n n 𝕜) :
    stateObservable (c • ρ) H = stateObservable ρ H := by
  have hpsd_iff : (c • ρ).PosSemidef ↔ ρ.PosSemidef :=
    ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul (inv_pos.mpr hc).le,
      fun h ↦ h.smul hc.le⟩
  by_cases h : ρ.PosSemidef ∧ H.IsHermitian
  · rcases h with ⟨hρ, hH⟩
    have hsqrt_c : CFC.sqrt (c • ρ) = Real.sqrt c • CFC.sqrt ρ := by
      refine CFC.sqrt_unique ?_ ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).smul
        (Real.sqrt_nonneg c)).nonneg
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
        CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
    symm
    refine stateObservable_eq_of_anticomm_ker (hpsd_iff.mpr hρ) hH ?_ ?_
    · simp only [hsqrt_c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
        ← smul_add]
      rw [smul_comm (1 / 2 : 𝕜) c, anticomm_stateObservable hρ hH]
    · intro v hv
      rw [Matrix.smul_mulVec] at hv
      have hv' : ρ *ᵥ v = 0 := (smul_eq_zero.mp hv).resolve_left hc.ne'
      exact mulVec_stateObservable_eq_zero_of_mulVec_eq_zero hρ hH hv'
  · have hnot : ¬((c • ρ).PosSemidef ∧ H.IsHermitian) := fun ⟨h1, h2⟩ ↦ h ⟨hpsd_iff.mp h1, h2⟩
    have hL : stateObservable (c • ρ) H = 0 := by
      classical
      rw [stateObservable_def]
      split_ifs
      rfl
    have hR : stateObservable ρ H = 0 := by
      classical
      rw [stateObservable_def]
      split_ifs
      rfl
    rw [hL, hR]

/-- On a pure state `pureState ψ` (`star ψ ⬝ᵥ ψ = 1`),
`stateObservable (pureState ψ) H = (stateExpectation (pureState ψ) H : 𝕜) • pureState ψ`. -/
theorem stateObservable_pureState {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    stateObservable (pureState ψ) H = (stateExpectation (pureState ψ) H : 𝕜) • pureState ψ := by
  let P : Matrix n n 𝕜 := pureState ψ
  have hP_psd : P.PosSemidef := pureState_posSemidef ψ
  have hP_mul : P * P = P := pureState_mul_self hψ
  have hsqrtP : CFC.sqrt P = P := CFC.sqrt_unique hP_mul hP_psd.nonneg
  have hPHP : P * H * P = (stateExpectation P H : 𝕜) • P := by
    ext i j
    simp only [P, Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ k : n, (∑ l : n, ψ i * star (ψ l) * H l k) * (ψ k * star (ψ j)) =
        (star ψ ⬝ᵥ (H *ᵥ ψ)) * (ψ i * star (ψ j)) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, star_dotProduct_mulVec_of_isHermitian hH ψ, ← pureState_stateExpectation H ψ]
  symm
  refine stateObservable_eq_of_anticomm_ker hP_psd hH ?_ (fun v hv ↦ by
    rw [Matrix.smul_mulVec, hv, smul_zero])
  rw [hsqrtP, hPHP]
  change (1 / 2 : 𝕜) • (((stateExpectation P H : 𝕜) • P) * P +
      P * ((stateExpectation P H : 𝕜) • P)) = (stateExpectation P H : 𝕜) • P
  rw [Matrix.smul_mul, Matrix.mul_smul, hP_mul, ← two_smul 𝕜, smul_smul]
  norm_num

end StateObservable

/-! ### 3. Quantum Fisher Information -/

section QuantumFisherInfo

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **quantum Fisher information** `F_Q(ρ, H)` of a state `ρ` with respect to an observable `H`:
`4 * (re Tr(ρ H²) - re Tr(ρ L²))` when `ρ.PosSemidef` and `H.IsHermitian`, and `0` otherwise. -/
def quantumFisherInfo (ρ H : Matrix n n 𝕜) : ℝ := by
  classical
  exact if ρ.PosSemidef ∧ H.IsHermitian then
    4 * (RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * stateObservable ρ H ^ 2).trace)
  else 0

/-- Definitional expansion of `Matrix.quantumFisherInfo`. -/
theorem quantumFisherInfo_def (ρ H : Matrix n n 𝕜) :
    quantumFisherInfo ρ H = by
      classical
      exact if ρ.PosSemidef ∧ H.IsHermitian then
        4 * (RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * stateObservable ρ H ^ 2).trace)
      else 0 := by rfl

/-- Evaluation of `Matrix.quantumFisherInfo` when `ρ.PosSemidef` and `H.IsHermitian`. -/
theorem quantumFisherInfo_eq_of_posSemidef {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    quantumFisherInfo ρ H =
      4 * (RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * stateObservable ρ H ^ 2).trace) := by
  classical
  rw [quantumFisherInfo_def]
  split_ifs with h
  · rfl
  · exact (h ⟨hρ, hH⟩).elim

private lemma eigenvectorUnitary_conj_apply {A H : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    ((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * H *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)) i j =
      ⟪hA.eigenvectorBasis i, H.toEuclideanLin (hA.eigenvectorBasis j)⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, Matrix.mul_apply,
    conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply, dotProduct, mulVec,
    Finset.sum_mul, RCLike.star_def, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma re_trace_diag_mul_herm_sq {ev : n → ℝ} {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (diagonal (fun i ↦ (ev i : 𝕜)) * A ^ 2).trace =
      ∑ i : n, ∑ j : n, ev i * ‖A i j‖ ^ 2 := by
  rw [sq, trace, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = star (A i j) := (congrFun (congrFun hA.eq j) i).symm
  rw [hji, mul_comm (A i j) (star (A i j)), RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

omit [DecidableEq n] in
private lemma sum_swap_add_eq {f : n → ℝ} {g : n → n → ℝ} (hg : ∀ i j, g j i = g i j) :
    2 * ∑ i : n, ∑ j : n, f i * g i j = ∑ i : n, ∑ j : n, (f i + f j) * g i j := by
  have hswap : ∑ i : n, ∑ j : n, f i * g i j = ∑ i : n, ∑ j : n, f j * g i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hg j i]
  calc 2 * ∑ i : n, ∑ j : n, f i * g i j
      = (∑ i : n, ∑ j : n, f i * g i j) + (∑ i : n, ∑ j : n, f j * g i j) := by
          conv_rhs => rw [← hswap]
          ring
    _ = ∑ i : n, ∑ j : n, (f i + f j) * g i j := by simp_rw [← Finset.sum_add_distrib, add_mul]

/-- **Spectral-sum formula for Quantum Fisher Information**. -/
theorem quantumFisherInfo_eq_spectral_sum {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    quantumFisherInfo ρ H =
      2 * ∑ i : n, ∑ j : n,
        ((hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j) ^ 2 /
          (hρ.isHermitian.eigenvalues i + hρ.isHermitian.eigenvalues j)) *
          ‖⟪hρ.isHermitian.eigenvectorBasis i,
            H.toEuclideanLin (hρ.isHermitian.eigenvectorBasis j)⟫_𝕜‖ ^ 2 := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  let H' : Matrix n n 𝕜 := Uᴴ * H * U
  let M : Matrix n n 𝕜 := Matrix.of fun i j ↦
    (((2 * Real.sqrt (ev i * ev j)) / (ev i + ev j) : ℝ) : 𝕜) * H' i j
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hH' : H'.IsHermitian := isHermitian_conjTranspose_mul_mul U hH
  have hL : stateObservable ρ H = U * M * Uᴴ := stateObservable_eq_of_posSemidef hρ hH
  have hρs : ρ = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := spectral_eq_of_posSemidef hρ
  have hM : M.IsHermitian := by
    have h := isHermitian_conjTranspose_mul_mul U (isHermitian_stateObservable ρ H)
    rw [hL] at h
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
      ← Matrix.mul_assoc _ Uᴴ U, Matrix.mul_one] using h
  have hH2 : Uᴴ * H ^ 2 * U = H' ^ 2 := by
    calc Uᴴ * H ^ 2 * U = Uᴴ * H * (U * Uᴴ) * H * U := by
          rw [hUU', Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
      _ = H' ^ 2 := by simp only [H', sq, Matrix.mul_assoc]
  have htrH : RCLike.re (ρ * H ^ 2).trace = ∑ i : n, ∑ j : n, ev i * ‖H' i j‖ ^ 2 := by
    have hconj : (ρ * H ^ 2).trace = (diagonal (fun i ↦ (ev i : 𝕜)) * H' ^ 2).trace := by
      have heq : ρ * H ^ 2 = U * (diagonal (fun i ↦ (ev i : 𝕜)) * (Uᴴ * H ^ 2 * U)) * Uᴴ := by
        rw [hρs]
        calc U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ * H ^ 2
            = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ * H ^ 2 * (U * Uᴴ) := by
                rw [hUU', Matrix.mul_one]
          _ = U * (diagonal (fun i ↦ (ev i : 𝕜)) * (Uᴴ * H ^ 2 * U)) * Uᴴ := by
                simp only [Matrix.mul_assoc]
      rw [heq, trace_conj_of_conjTranspose_mul_self hUU, hH2]
    rw [hconj, re_trace_diag_mul_herm_sq hH']
  have htrL : RCLike.re (ρ * stateObservable ρ H ^ 2).trace =
      ∑ i : n, ∑ j : n, ev i * ‖M i j‖ ^ 2 := by
    have hconj : (ρ * stateObservable ρ H ^ 2).trace =
        (diagonal (fun i ↦ (ev i : 𝕜)) * M ^ 2).trace := by
      have heq : ρ * stateObservable ρ H ^ 2 =
          (U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) * (U * M ^ 2 * Uᴴ) := by
        rw [← hρs, hL, conj_sq_of_conjTranspose_mul hUU M]
      rw [heq, trace_conj_mul_of_conjTranspose_mul hUU]
    rw [hconj, re_trace_diag_mul_herm_sq hM]
  have h2H := sum_swap_add_eq (f := ev) (g := fun i j ↦ ‖H' i j‖ ^ 2) (fun i j ↦ by
    have hji : H' j i = star (H' i j) := (congrFun (congrFun hH'.eq j) i).symm
    rw [hji, norm_star])
  have h2M := sum_swap_add_eq (f := ev) (g := fun i j ↦ ‖M i j‖ ^ 2) (fun i j ↦ by
    have hji : M j i = star (M i j) := (congrFun (congrFun hM.eq j) i).symm
    rw [hji, norm_star])
  rw [quantumFisherInfo_eq_of_posSemidef hρ hH]
  calc 4 * (RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * stateObservable ρ H ^ 2).trace)
      = 2 * (∑ i : n, ∑ j : n, (ev i + ev j) * ‖H' i j‖ ^ 2 -
          ∑ i : n, ∑ j : n, (ev i + ev j) * ‖M i j‖ ^ 2) := by
            rw [htrH, htrL]; linarith [h2H, h2M]
    _ = 2 * ∑ i : n, ∑ j : n, ((ev i - ev j) ^ 2 / (ev i + ev j)) * ‖H' i j‖ ^ 2 := by
          congr 1; simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hMij : ‖M i j‖ ^ 2 =
              (2 * Real.sqrt (ev i * ev j) / (ev i + ev j)) ^ 2 * ‖H' i j‖ ^ 2 := by
            simp only [M, Matrix.of_apply, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
          rw [hMij]
          by_cases hsum : ev i + ev j = 0
          · simp [hsum]
          · have hsq : Real.sqrt (ev i * ev j) ^ 2 = ev i * ev j :=
              Real.sq_sqrt (mul_nonneg (hρ.eigenvalues_nonneg i) (hρ.eigenvalues_nonneg j))
            field_simp [hsum]; rw [hsq]; ring
    _ = 2 * ∑ i : n, ∑ j : n, ((ev i - ev j) ^ 2 / (ev i + ev j)) *
          ‖⟪hρ.isHermitian.eigenvectorBasis i,
            H.toEuclideanLin (hρ.isHermitian.eigenvectorBasis j)⟫_𝕜‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [H']
          rw [eigenvectorUnitary_conj_apply hρ.isHermitian i j]

/-- Quantum Fisher information is unconditionally nonnegative. -/
theorem quantumFisherInfo_nonneg (ρ H : Matrix n n 𝕜) : 0 ≤ quantumFisherInfo ρ H := by
  by_cases h : ρ.PosSemidef ∧ H.IsHermitian
  · rw [quantumFisherInfo_eq_spectral_sum h.1 h.2]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _)
        (add_nonneg (h.1.eigenvalues_nonneg i) (h.1.eigenvalues_nonneg j))) (sq_nonneg _))
  · classical
    rw [quantumFisherInfo_def]
    split_ifs
    exact le_rfl

/-- For positive semidefinite `ρ` and Hermitian `H`, `quantumFisherInfo ρ H = 0 ↔ Commute ρ H`. -/
theorem quantumFisherInfo_eq_zero_iff_commute {ρ H : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hH : H.IsHermitian) :
    quantumFisherInfo ρ H = 0 ↔ Commute ρ H := by
  let U : Matrix n n 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  let H' : Matrix n n 𝕜 := Uᴴ * H * U
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hρs : ρ = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := spectral_eq_of_posSemidef hρ
  have hterm_nn (i j : n) : 0 ≤ ((ev i - ev j) ^ 2 / (ev i + ev j)) * ‖H' i j‖ ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (hρ.eigenvalues_nonneg i)
      (hρ.eigenvalues_nonneg j))) (sq_nonneg _)
  rw [quantumFisherInfo_eq_spectral_sum hρ hH]
  simp_rw [← eigenvectorUnitary_conj_apply hρ.isHermitian]
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j]
  have hall : (∀ i ∈ Finset.univ, ∑ j : n, ((ev i - ev j) ^ 2 / (ev i + ev j)) *
        ‖H' i j‖ ^ 2 = 0) ↔ ∀ i j : n, ev i ≠ ev j → H' i j = 0 := by
    simp only [Finset.mem_univ, forall_true_left,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn _ j, mul_eq_zero]
    refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
    · have hsum_pos : 0 < ev i + ev j := by
        rcases (hρ.eigenvalues_nonneg i).eq_or_lt with hi0 | hi_pos
        · have hj_pos : 0 < ev j :=
            lt_of_le_of_ne (hρ.eigenvalues_nonneg j)
              (fun h0 ↦ hij (by dsimp only [ev] at hi0 h0; linarith))
          linarith
        · linarith [hρ.eigenvalues_nonneg j]
      have hpos : 0 < (ev i - ev j) ^ 2 / (ev i + ev j) :=
        div_pos (sq_pos_iff.mpr (sub_ne_zero.mpr hij)) hsum_pos
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((h i j).resolve_left hpos.ne'))
    · by_cases hij : ev i = ev j
      · left; simp [hij]
      · right; simp [h i j hij]
  have hcomm_iff : (∀ i j : n, ev i ≠ ev j → H' i j = 0) ↔
      diagonal (fun i ↦ (ev i : 𝕜)) * H' = H' * diagonal (fun i ↦ (ev i : 𝕜)) := by
    refine ⟨fun h ↦ ?_, fun h i j hij ↦ ?_⟩
    · ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : ev i = ev j
      · rw [hij, mul_comm]
      · simp [h i j hij]
    · have hij' := congrFun (congrFun h i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij'
      have hfac : ((ev i - ev j : ℝ) : 𝕜) * H' i j = 0 := by push_cast; linear_combination hij'
      exact (mul_eq_zero.mp hfac).resolve_left (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hij))
  rw [hall, hcomm_iff, commute_iff_eq]
  have hmul1 : ρ * H = U * (diagonal (fun i ↦ (ev i : 𝕜)) * H') * Uᴴ := by
    rw [hρs]
    calc (U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ) * H
        = U * (diagonal (fun i ↦ (ev i : 𝕜)) * (Uᴴ * H * (U * Uᴴ))) := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (ev i : 𝕜)) * H') * Uᴴ := by
            simp only [H', Matrix.mul_assoc]
  have hmul2 : H * ρ = U * (H' * diagonal (fun i ↦ (ev i : 𝕜))) * Uᴴ := by
    rw [hρs]
    calc H * (U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ)
        = ((U * Uᴴ) * H * U) * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := by
            rw [hUU', Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * (H' * diagonal (fun i ↦ (ev i : 𝕜))) * Uᴴ := by
            simp only [H', Matrix.mul_assoc]
  refine ⟨fun h ↦ by rw [hmul1, hmul2, h], fun h ↦ ?_⟩
  have h0 := congrArg (fun M ↦ Uᴴ * M * U) h
  rw [hmul1, hmul2] at h0
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
    ← Matrix.mul_assoc _ Uᴴ U, Matrix.mul_one] using h0

/-- On a normalized pure state, `quantumFisherInfo (pureState ψ) H = 4 * pureEnergyVariance H ψ`. -/
theorem quantumFisherInfo_pureState {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    {ψ : n → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    quantumFisherInfo (pureState ψ) H = 4 * pureEnergyVariance H ψ := by
  let P : Matrix n n 𝕜 := pureState ψ
  have hP_mul : P * P = P := pureState_mul_self hψ
  have hL2 : (P * stateObservable P H ^ 2).trace = ((stateExpectation P H) ^ 2 : 𝕜) := by
    rw [stateObservable_pureState hH hψ, smul_pow, sq P, hP_mul, Matrix.mul_smul, hP_mul,
      trace_smul, pureState_trace, hψ, smul_eq_mul, mul_one]
  rw [quantumFisherInfo_eq_of_posSemidef (pureState_posSemidef ψ) hH, hL2, pureEnergyVariance_def]
  have hre : RCLike.re ((stateExpectation P H : 𝕜) ^ 2) = (stateExpectation P H) ^ 2 := by
    rw [show ((stateExpectation P H : 𝕜) ^ 2) = RCLike.ofReal ((stateExpectation P H) ^ 2) by
      push_cast; rfl, RCLike.ofReal_re]
  rw [hre]

/-- Unitary invariance of `Matrix.quantumFisherInfo`. -/
theorem quantumFisherInfo_unitaryConj (U : Matrix.unitaryGroup n 𝕜) (ρ H : Matrix n n 𝕜) :
    quantumFisherInfo ((U : Matrix n n 𝕜) * ρ * (U : Matrix n n 𝕜)ᴴ)
      ((U : Matrix n n 𝕜) * H * (U : Matrix n n 𝕜)ᴴ) = quantumFisherInfo ρ H := by
  let Um : Matrix n n 𝕜 := (U : Matrix n n 𝕜)
  have hUU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  have hpsd_iff : (Um * ρ * Umᴴ).PosSemidef ↔ ρ.PosSemidef :=
    posSemidef_conj_iff_of_conjTranspose_mul_self hUU
  have hherm_iff : (Um * H * Umᴴ).IsHermitian ↔ H.IsHermitian :=
    isHermitian_conj_iff_of_conjTranspose_mul_self hUU
  by_cases h : ρ.PosSemidef ∧ H.IsHermitian
  · rcases h with ⟨hρ, hH⟩
    rw [quantumFisherInfo_eq_of_posSemidef (hpsd_iff.mpr hρ) (hherm_iff.mpr hH),
      quantumFisherInfo_eq_of_posSemidef hρ hH, stateObservable_unitaryConj,
      conj_sq_of_conjTranspose_mul hUU H, conj_sq_of_conjTranspose_mul hUU (stateObservable ρ H),
      trace_conj_mul_of_conjTranspose_mul hUU, trace_conj_mul_of_conjTranspose_mul hUU]
  · have hnot : ¬((Um * ρ * Umᴴ).PosSemidef ∧ (Um * H * Umᴴ).IsHermitian) :=
      fun ⟨h1, h2⟩ ↦ h ⟨hpsd_iff.mp h1, hherm_iff.mp h2⟩
    have hL : quantumFisherInfo (Um * ρ * Umᴴ) (Um * H * Umᴴ) = 0 := by
      classical
      rw [quantumFisherInfo_def]
      split_ifs
      rfl
    have hR : quantumFisherInfo ρ H = 0 := by
      classical
      rw [quantumFisherInfo_def]
      split_ifs
      rfl
    rw [hL, hR]

/-- Nonnegative homogeneity of `Matrix.quantumFisherInfo` in `ρ`. -/
theorem quantumFisherInfo_smul {c : ℝ} (hc : 0 ≤ c) (ρ H : Matrix n n 𝕜) :
    quantumFisherInfo (c • ρ) H = c * quantumFisherInfo ρ H := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · by_cases hH : H.IsHermitian
    · rw [zero_smul, quantumFisherInfo_eq_of_posSemidef PosSemidef.zero hH]; simp
    · have hnot0 : ¬((0 : Matrix n n 𝕜).PosSemidef ∧ H.IsHermitian) := fun h ↦ hH h.2
      have hnot : ¬(ρ.PosSemidef ∧ H.IsHermitian) := fun h ↦ hH h.2
      have hL : quantumFisherInfo ((0 : ℝ) • ρ) H = 0 := by
        classical
        rw [zero_smul, quantumFisherInfo_def]
        split_ifs
        rfl
      have hR : quantumFisherInfo ρ H = 0 := by
        classical
        rw [quantumFisherInfo_def]
        split_ifs
        rfl
      rw [hL, hR, mul_zero]
  · have hpsd_iff : (c • ρ).PosSemidef ↔ ρ.PosSemidef :=
      ⟨fun h ↦ by
        simpa [smul_smul, inv_mul_cancel₀ hc_pos.ne'] using h.smul (inv_pos.mpr hc_pos).le,
        fun h ↦ h.smul hc_pos.le⟩
    by_cases h : ρ.PosSemidef ∧ H.IsHermitian
    · rw [quantumFisherInfo_eq_of_posSemidef (hpsd_iff.mpr h.1) h.2,
        quantumFisherInfo_eq_of_posSemidef h.1 h.2, stateObservable_smul hc_pos ρ H,
        Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
        RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
      ring
    · have hnot : ¬((c • ρ).PosSemidef ∧ H.IsHermitian) := fun ⟨h1, h2⟩ ↦ h ⟨hpsd_iff.mp h1, h2⟩
      have hL : quantumFisherInfo (c • ρ) H = 0 := by
        classical
        rw [quantumFisherInfo_def]
        split_ifs
        rfl
      have hR : quantumFisherInfo ρ H = 0 := by
        classical
        rw [quantumFisherInfo_def]
        split_ifs
        rfl
      rw [hL, hR, mul_zero]

/-- **Quantum Fisher information is bounded by four times the variance**. -/
theorem quantumFisherInfo_le_four_mul_variance {ρ H : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hH : H.IsHermitian) :
    quantumFisherInfo ρ H ≤
      4 * (RCLike.re (ρ * H ^ 2).trace - (stateExpectation ρ H) ^ 2) := by
  let L : Matrix n n 𝕜 := stateObservable ρ H
  let e : ℝ := stateExpectation ρ H
  let B : Matrix n n 𝕜 := L - (e : 𝕜) • (1 : Matrix n n 𝕜)
  have hB_herm : B.IsHermitian := by
    refine (isHermitian_stateObservable ρ H).sub ?_
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact isHermitian_one.smul (IsSelfAdjoint.all e)
  have hpsd_sand : (CFC.sqrt ρ * B ^ 2 * CFC.sqrt ρ).PosSemidef := by
    have heq : CFC.sqrt ρ * B ^ 2 * CFC.sqrt ρ = (B * CFC.sqrt ρ)ᴴ * (B * CFC.sqrt ρ) := by
      have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
      rw [conjTranspose_mul, hsq_herm.eq, hB_herm.eq, sq B]
      simp only [Matrix.mul_assoc]
    rw [heq]; exact posSemidef_conjTranspose_mul_self _
  have htr_nn : 0 ≤ RCLike.re (ρ * B ^ 2).trace := by
    rw [trace_mul_comm ρ (B ^ 2), ← hρ.posSemidef.trace_sqrt_mul_mul_sqrt (B ^ 2)]
    exact (RCLike.nonneg_iff.mp hpsd_sand.trace_nonneg).1
  have htr := re_trace_mul_sub_sq (A := L) (e := e) hρ.trace
  rw [trace_mul_stateObservable hρ.posSemidef hH, ← stateExpectation_def ρ H] at htr
  rw [quantumFisherInfo_eq_of_posSemidef hρ.posSemidef hH]
  change 4 * (RCLike.re (ρ * H ^ 2).trace - RCLike.re (ρ * L ^ 2).trace) ≤
    4 * (RCLike.re (ρ * H ^ 2).trace - e ^ 2)
  linarith [htr_nn, htr]

end QuantumFisherInfo

end Matrix
