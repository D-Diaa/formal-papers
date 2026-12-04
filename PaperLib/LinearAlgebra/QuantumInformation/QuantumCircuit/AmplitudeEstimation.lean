module

public import PaperLib.Computability.QuantumQuery.AmplitudeEstimation
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumCircuit.Gates

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Grover Amplitude Amplification, MLQAE Fisher Information, and Normalized DFT Scaling

This module formalizes circuit-level Grover amplitude amplification for general target subspaces,
concrete state-amplitude amplification on `Fin 2 × Fin N`, exact Fisher information and Cramér–Rao
variance lower bounds for Suzuki et al. (2020) Maximum-Likelihood Quantum Amplitude Estimation
(MLQAE) across exponential and consecutive schedules, unconditional Brassard–Høyer–Mosca–Tapp (2000)
amplitude-estimation error bounds for normalized quantum states, normalized DFT scaling, and the
$n = 1$ Hadamard/Bell sensitivity-maximum witness.

## Main declarations

- `PaperLib.QuantumCircuit.grover_amplitude_amplification_pow`,
  `PaperLib.QuantumCircuit.grover_amplitude_amplification_phased_pow`,
  `PaperLib.QuantumCircuit.grover_amplitude_amplification_cos_flipped_pow`,
  `PaperLib.QuantumCircuit.grover_amplitude_amplification_flag_pow`: exact $m$-iterate Grover
  amplitude amplification formulas and target measurement probabilities across both `sin`/`cos` and
  Dirac phase conventions.
- `PaperLib.QuantumCircuit.amplitudeState`, `PaperLib.QuantumCircuit.amplitudePrepUnitary`,
  `PaperLib.QuantumCircuit.stateReflectionOp`, `PaperLib.QuantumCircuit.targetOracleKeepOp`,
  `PaperLib.QuantumCircuit.targetOracleFlipOp`, `PaperLib.QuantumCircuit.groverAmplitudeOp`,
  `PaperLib.QuantumCircuit.groverAmplitudeFlipOp`,
  `PaperLib.QuantumCircuit.grover_amplitude_state_pow`,
  `PaperLib.QuantumCircuit.grover_amplitude_state_sin_pow`,
  `PaperLib.QuantumCircuit.grover_amplitude_state_flip_cos_pow`: concrete instantiation on
  `Fin 2 × Fin N` for normalized amplitude vectors `(x : Fin N → ℂ)` with `‖x k‖ = cos θ_k` or
  `sin θ_k`.
- `PaperLib.QuantumCircuit.mlqaeSingleLevelMeasure`,
  `PaperLib.QuantumCircuit.mlqaeScheduleMeasure`,
  `PaperLib.QuantumCircuit.fisherInfo_mlqaeSingleLevelMeasure`,
  `PaperLib.QuantumCircuit.fisherInfo_mlqaeScheduleMeasure`,
  `PaperLib.QuantumCircuit.fisherInfo_mlqaeScheduleMeasure_amplitude`,
  `PaperLib.QuantumCircuit.variance_ge_mlqaeScheduleMeasure`: exact MLQAE Bernoulli Fisher
  information in $\theta$ and amplitude $a = \sin^2 \theta$ and the Cramér–Rao variance lower
  bound.
- `PaperLib.QuantumCircuit.expSchedule`, `PaperLib.QuantumCircuit.consecSchedule`,
  `PaperLib.QuantumCircuit.fisherInfo_mlqae_expSchedule_ge`,
  `PaperLib.QuantumCircuit.variance_ge_mlqae_expSchedule`,
  `PaperLib.QuantumCircuit.fisherInfo_mlqae_consecSchedule_ge`,
  `PaperLib.QuantumCircuit.variance_ge_mlqae_consecSchedule`: specializations to exponential and
  consecutive Grover schedules.
- `PaperLib.QuantumCircuit.amplitudeEstimation_normalizedState`,
  `PaperLib.QuantumCircuit.amplitudeEstimation_coord_sqrt`, `PaperLib.QuantumCircuit.dftCoeff`,
  `PaperLib.QuantumCircuit.dftCoeff_approx_error_le`,
  `PaperLib.QuantumCircuit.bellMaxSensitivity_le`,
  `PaperLib.QuantumCircuit.bellState_max_amplitude_sensitivity`: unconditional QAE wrapper,
  normalized DFT error scaling, and the $n = 1$ Bell/Hadamard witness.

## References

- G. Brassard, P. Høyer, M. Mosca, and A. Tapp, *Quantum amplitude amplification and estimation*,
  Contemp. Math. **305** (2002), 53–74, doi:10.1090/conm/305/05215.
- L. K. Grover, *Quantum mechanics helps in searching for a needle in a haystack*, Phys. Rev. Lett.
  **79** (1997), 325–328, doi:10.1103/physrevlett.79.325.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
- Y. Suzuki, S. Uno, R. Raymond, T. Tanaka, T. Onodera, and N. Yamamoto, *Amplitude estimation
  without phase estimation*, Quantum Inf. Process. **19** (2020), 75,
  doi:10.1007/s11128-019-2565-2.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.QuantumCircuit

/-! ### Grover Amplitude Amplification for General Target Subspaces -/

section GroverAmplitudeAmplification

private lemma norm_smul_exp_I (φ : ℝ) {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (ψ : H) (hψ : ‖ψ‖ = 1) : ‖Complex.exp (Complex.I * (φ : ℂ)) • ψ‖ = 1 := by
  rw [norm_smul, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I, hψ, one_mul]

private lemma norm_sq_lincomb_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ₀ ψ₁ : H} (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1)
    (h01 : inner ℂ ψ₀ ψ₁ = 0) (c₀ c₁ : ℂ) :
    ‖c₀ • ψ₀ + c₁ • ψ₁‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
  have h10 : inner ℂ ψ₁ ψ₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h1 : (inner ℂ (c₀ • ψ₀ + c₁ • ψ₁) (c₀ • ψ₀ + c₁ • ψ₁) : ℂ) =
      ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h00, h11, h01, h10]
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.conj_mul', Complex.conj_mul']; push_cast; ring
  have hre := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- Unit-norm identity for a real cosine–sine combination of orthonormal vectors. -/
lemma norm_cos_smul_add_sin_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ₀ ψ₁ : H} (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1)
    (h01 : inner ℂ ψ₀ ψ₁ = 0) (θ : ℝ) :
    ‖(Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁‖ = 1 := by
  have hsq : ‖(Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁‖ ^ 2 = 1 := by
    rw [norm_sq_lincomb_orthonormal h00 h11 h01, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg ((Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁)]

/-- Unit-norm identity for a Dirac-phased cosine–sine combination of orthonormal vectors. -/
lemma norm_phased_cos_smul_add_sin_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ₀ ψ₁ : H} (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1)
    (h01 : inner ℂ ψ₀ ψ₁ = 0) (θ φ₀ φ₁ : ℝ) :
    ‖(Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.cos θ : ℂ)) • ψ₀ +
      (Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.sin θ : ℂ)) • ψ₁‖ = 1 := by
  have hsq : ‖(Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.cos θ : ℂ)) • ψ₀ +
      (Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.sin θ : ℂ)) • ψ₁‖ ^ 2 = 1 := by
    rw [norm_sq_lincomb_orthonormal h00 h11 h01, norm_mul, norm_mul,
      mul_comm Complex.I (φ₀ : ℂ), mul_comm Complex.I (φ₁ : ℂ),
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg ((Complex.exp (Complex.I * (φ₀ : ℂ)) * (Real.cos θ : ℂ)) • ψ₀ +
    (Complex.exp (Complex.I * (φ₁ : ℂ)) * (Real.sin θ : ℂ)) • ψ₁)]

private lemma inner_orthonormal_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ₀ ψ₁ : H} (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1) (h01 : inner ℂ ψ₀ ψ₁ = 0) (c₀ c₁ : ℂ) :
    inner ℂ ψ₀ (c₀ • ψ₀ + c₁ • ψ₁) = c₀ ∧ inner ℂ ψ₁ (c₀ • ψ₀ + c₁ • ψ₁) = c₁ := by
  have h10 : inner ℂ ψ₁ ψ₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  constructor
  · rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h00, h01]
    simp
  · rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h11, h10]
    simp

private noncomputable def negLinearIsometryEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) : H ≃ₗᵢ[ℂ] H where
  toFun v := -(U v)
  invFun v := U.symm (-v)
  map_add' v w := by rw [map_add, neg_add]
  map_smul' c v := by rw [map_smul, smul_neg, RingHom.id_apply]
  left_inv v := by dsimp only; rw [neg_neg, LinearIsometryEquiv.symm_apply_apply]
  right_inv v := by dsimp only; rw [LinearIsometryEquiv.apply_symm_apply, neg_neg]
  norm_map' v := by change ‖-(U v)‖ = ‖v‖; rw [norm_neg, LinearIsometryEquiv.norm_map]

private lemma negLinearIsometryEquiv_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (m : ℕ) (v : H) :
    ((negLinearIsometryEquiv U) ^ m) v = ((-1 : ℂ) ^ m) • ((U ^ m) v) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : ((negLinearIsometryEquiv U) ^ (k + 1)) v =
        negLinearIsometryEquiv U (((negLinearIsometryEquiv U) ^ k) v) := by rw [pow_succ']; rfl
    have h2 : (U ^ (k + 1)) v = U ((U ^ k) v) := by rw [pow_succ']; rfl
    rw [h1, ih, h2]; change -(U (((-1 : ℂ) ^ k) • (U ^ k) v)) = _
    rw [map_smul, ← neg_one_smul ℂ, smul_smul, pow_succ', neg_one_mul]

/-- General Hilbert-space Grover amplitude amplification: for orthonormal `ψ₀ ⊥ ψ₁`, state
$a_0 = \cos \theta\,\psi_0 + \sin \theta\,\psi_1$, reflection oracle `Sχ` fixing `ψ₀` and negating
`ψ₁`, and Grover iterate $Q = (2|a_0\rangle\langle a_0| - I) S_\chi$, $Q^m a_0$ equals
$\cos((2m+1)\theta)\,\psi_0 + \sin((2m+1)\theta)\,\psi_1$, with squared overlaps
$\sin^2((2m+1)\theta)$ on `ψ₁` and $\cos^2((2m+1)\theta)$ on `ψ₀`. -/
theorem grover_amplitude_amplification_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ₀ ψ₁ : H) (θ : ℝ) (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1)
    (h01 : inner ℂ ψ₀ ψ₁ = 0) (Sχ : H ≃ₗᵢ[ℂ] H) (hS0 : Sχ ψ₀ = ψ₀) (hS1 : Sχ ψ₁ = -ψ₁) :
    let a₀ : H := (Real.cos θ : ℂ) • ψ₀ + (Real.sin θ : ℂ) • ψ₁
    have ha₀ : ‖a₀‖ = 1 := norm_cos_smul_add_sin_smul h00 h11 h01 θ
    let Q : H ≃ₗᵢ[ℂ] H := Sχ.trans (QuantumQuery.reflectUnitVec a₀ ha₀)
    ∀ m : ℕ,
      (Q ^ m) a₀ = (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ) • ψ₀ +
        (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ) • ψ₁ ∧
      ‖inner ℂ ψ₁ ((Q ^ m) a₀)‖ ^ 2 = Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∧
      ‖inner ℂ ψ₀ ((Q ^ m) a₀)‖ ^ 2 = Real.cos ((2 * (m : ℝ) + 1) * θ) ^ 2 := by
  intro a₀ ha₀ Q m
  have hpow := QuantumQuery.grover_iterate_pow ψ₀ ψ₁ θ h00 h11 h01 Sχ hS0 hS1 m
  change (Q ^ m) a₀ = _ at hpow
  refine ⟨hpow, ?_, ?_⟩
  · rw [hpow, (inner_orthonormal_left h00 h11 h01 _ _).2, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · rw [hpow, (inner_orthonormal_left h00 h11 h01 _ _).1, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]

/-- Dirac-phased Grover amplitude amplification with arbitrary complex phases $e^{i\varphi_0}$ and
$e^{i\varphi_1}$: $a_0 = e^{i\varphi_0}\cos\theta\,\psi_0 + e^{i\varphi_1}\sin\theta\,\psi_1$
rotates to $e^{i\varphi_0}\cos((2m+1)\theta)\,\psi_0 + e^{i\varphi_1}\sin((2m+1)\theta)\,\psi_1$,
leaving the measurement probabilities $\sin^2((2m+1)\theta)$ and $\cos^2((2m+1)\theta)$ invariant.
-/
theorem grover_amplitude_amplification_phased_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ₀ ψ₁ : H) (θ φ₀ φ₁ : ℝ) (h00 : ‖ψ₀‖ = 1) (h11 : ‖ψ₁‖ = 1)
    (h01 : inner ℂ ψ₀ ψ₁ = 0) (Sχ : H ≃ₗᵢ[ℂ] H) (hS0 : Sχ ψ₀ = ψ₀) (hS1 : Sχ ψ₁ = -ψ₁) :
    let e₀ := Complex.exp (Complex.I * (φ₀ : ℂ))
    let e₁ := Complex.exp (Complex.I * (φ₁ : ℂ))
    let a₀ : H := (e₀ * (Real.cos θ : ℂ)) • ψ₀ + (e₁ * (Real.sin θ : ℂ)) • ψ₁
    have ha₀ : ‖a₀‖ = 1 := norm_phased_cos_smul_add_sin_smul h00 h11 h01 θ φ₀ φ₁
    let Q : H ≃ₗᵢ[ℂ] H := Sχ.trans (QuantumQuery.reflectUnitVec a₀ ha₀)
    ∀ m : ℕ,
      (Q ^ m) a₀ = (e₀ * (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ₀ +
        (e₁ * (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ₁ ∧
      ‖inner ℂ ψ₁ ((Q ^ m) a₀)‖ ^ 2 = Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∧
      ‖inner ℂ ψ₀ ((Q ^ m) a₀)‖ ^ 2 = Real.cos ((2 * (m : ℝ) + 1) * θ) ^ 2 := by
  intro e₀ e₁ a₀ ha₀ Q m
  let ψ₀' : H := e₀ • ψ₀; let ψ₁' : H := e₁ • ψ₁
  have h00' : ‖ψ₀'‖ = 1 := norm_smul_exp_I φ₀ ψ₀ h00
  have h11' : ‖ψ₁'‖ = 1 := norm_smul_exp_I φ₁ ψ₁ h11
  have h01' : inner ℂ ψ₀' ψ₁' = 0 := by
    dsimp only [ψ₀', ψ₁']; rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
  have hS0' : Sχ ψ₀' = ψ₀' := by dsimp only [ψ₀']; rw [map_smul, hS0]
  have hS1' : Sχ ψ₁' = -ψ₁' := by dsimp only [ψ₁']; rw [map_smul, hS1, smul_neg]
  have ha₀' : a₀ = (Real.cos θ : ℂ) • ψ₀' + (Real.sin θ : ℂ) • ψ₁' := by
    dsimp only [a₀, ψ₀', ψ₁']; rw [smul_smul, smul_smul, mul_comm e₀, mul_comm e₁]
  have hamp := grover_amplitude_amplification_pow ψ₀' ψ₁' θ h00' h11' h01' Sχ hS0' hS1' m
  have hQ_eq : Q = Sχ.trans (QuantumQuery.reflectUnitVec
      ((Real.cos θ : ℂ) • ψ₀' + (Real.sin θ : ℂ) • ψ₁')
      (norm_cos_smul_add_sin_smul h00' h11' h01' θ)) := by
    dsimp only [Q]; congr 1; ext v; simp [QuantumQuery.reflectUnitVec_apply, ha₀']
  have hpow_eq : (Q ^ m) a₀ = (e₀ * (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ₀ +
      (e₁ * (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ₁ := by
    rw [hQ_eq, ha₀', hamp.1]; dsimp only [ψ₀', ψ₁']; rw [smul_smul, smul_smul, mul_comm _ e₀,
      mul_comm _ e₁]
  refine ⟨hpow_eq, ?_, ?_⟩
  · rw [hpow_eq, (inner_orthonormal_left h00 h11 h01 _ _).2]; dsimp only [e₁]
    rw [norm_mul, mul_comm Complex.I (φ₁ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [hpow_eq, (inner_orthonormal_left h00 h11 h01 _ _).1]; dsimp only [e₀]
    rw [norm_mul, mul_comm Complex.I (φ₀ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Dual oracle sign convention for cosine amplitudes: when
$a_0 = e^{i\varphi_0}\cos\theta\,\psi_{\mathrm{good}} +
e^{i\varphi_1}\sin\theta\,\psi_{\mathrm{bad}}$ and `Sχ` flips the good state (`Sχ ψ_good = -ψ_good`,
`Sχ ψ_bad = ψ_bad`), $Q = (2|a_0\rangle\langle a_0| - I) S_\chi$ picks up only the global phase
$(-1)^m$ while keeping `‖⟨ψ_good, Q^m a_0⟩‖² = cos²((2m+1)θ)`. -/
theorem grover_amplitude_amplification_cos_flipped_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ_good ψ_bad : H) (θ φ₀ φ₁ : ℝ)
    (hg : ‖ψ_good‖ = 1) (hb : ‖ψ_bad‖ = 1) (hgb : inner ℂ ψ_good ψ_bad = 0)
    (Sχ : H ≃ₗᵢ[ℂ] H) (hSg : Sχ ψ_good = -ψ_good) (hSb : Sχ ψ_bad = ψ_bad) :
    let e₀ := Complex.exp (Complex.I * (φ₀ : ℂ))
    let e₁ := Complex.exp (Complex.I * (φ₁ : ℂ))
    let a₀ : H := (e₀ * (Real.cos θ : ℂ)) • ψ_good + (e₁ * (Real.sin θ : ℂ)) • ψ_bad
    have ha₀ : ‖a₀‖ = 1 := norm_phased_cos_smul_add_sin_smul hg hb hgb θ φ₀ φ₁
    let Q : H ≃ₗᵢ[ℂ] H := Sχ.trans (QuantumQuery.reflectUnitVec a₀ ha₀)
    ∀ m : ℕ,
      (Q ^ m) a₀ = ((-1 : ℂ) ^ m) •
        ((e₀ * (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ_good +
          (e₁ * (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ_bad) ∧
      ‖inner ℂ ψ_good ((Q ^ m) a₀)‖ ^ 2 = Real.cos ((2 * (m : ℝ) + 1) * θ) ^ 2 := by
  intro e₀ e₁ a₀ ha₀ Q m
  let Sχ' : H ≃ₗᵢ[ℂ] H := negLinearIsometryEquiv Sχ
  have hSg' : Sχ' ψ_good = ψ_good := by change -(Sχ ψ_good) = ψ_good; rw [hSg, neg_neg]
  have hSb' : Sχ' ψ_bad = -ψ_bad := by change -(Sχ ψ_bad) = -ψ_bad; rw [hSb]
  let Q' : H ≃ₗᵢ[ℂ] H := Sχ'.trans (QuantumQuery.reflectUnitVec a₀ ha₀)
  have hQ_eq : Q = negLinearIsometryEquiv Q' := by
    ext v; dsimp only [Q, Q', Sχ', negLinearIsometryEquiv]
    change QuantumQuery.reflectUnitVec a₀ ha₀ (Sχ v) =
      -(QuantumQuery.reflectUnitVec a₀ ha₀ (-(Sχ v)))
    rw [map_neg, neg_neg]
  have hamp := grover_amplitude_amplification_phased_pow ψ_good ψ_bad θ φ₀ φ₁ hg hb hgb Sχ'
    hSg' hSb' m
  have hpow : (Q ^ m) a₀ = ((-1 : ℂ) ^ m) •
      ((e₀ * (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ_good +
        (e₁ * (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ)) • ψ_bad) := by
    rw [hQ_eq, negLinearIsometryEquiv_pow]; exact congrArg (((-1 : ℂ) ^ m) • ·) hamp.1
  refine ⟨hpow, ?_⟩
  rw [hpow, inner_smul_right, (inner_orthonormal_left hg hb hgb _ _).1]; dsimp only [e₀]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    mul_comm Complex.I (φ₀ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Orthogonality of flag-`0` and flag-`1` states in `EuclideanSpace ℂ (Fin 2 × ι)`. -/
lemma inner_flag_orth {ι : Type*} [Fintype ι] (ψ_bad ψ_good : EuclideanSpace ℂ (Fin 2 × ι))
    (hsupp_bad : ∀ i : ι, ψ_bad.ofLp (1, i) = 0)
    (hsupp_good : ∀ i : ι, ψ_good.ofLp (0, i) = 0) : inner ℂ ψ_bad ψ_good = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [hsupp_bad, hsupp_good]

private lemma flag_slice_sum_sq {ι : Type*} [Fintype ι]
    (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin 2 × ι)) (b : Fin 2) (c₀ c₁ : ℝ)
    (hψ₁ : ‖ψ₁‖ = 1) (h0 : ∀ i : ι, ψ₀.ofLp (b, i) = 0) (h1 : ∀ i : ι, ψ₁.ofLp (1 - b, i) = 0) :
    (∑ i : ι, ‖((c₀ : ℂ) • ψ₀ + (c₁ : ℂ) • ψ₁).ofLp (b, i)‖ ^ 2) = c₁ ^ 2 := by
  have hunit : ∑ i : ι, ‖ψ₁.ofLp (b, i)‖ ^ 2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq ψ₁
    rw [hψ₁, one_pow, Fintype.sum_prod_type, Fin.sum_univ_two] at hn
    fin_cases b
    · have h10 : ∀ i : ι, ψ₁.ofLp (1, i) = 0 := fun i ↦ by simpa using h1 i
      simpa [h10] using hn.symm
    · have h01 : ∀ i : ι, ψ₁.ofLp (0, i) = 0 := fun i ↦ by simpa using h1 i
      simpa [h01] using hn.symm
  calc ∑ i : ι, ‖((c₀ : ℂ) • ψ₀ + (c₁ : ℂ) • ψ₁).ofLp (b, i)‖ ^ 2
      = c₁ ^ 2 * ∑ i : ι, ‖ψ₁.ofLp (b, i)‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h0 i, smul_zero, zero_add,
          smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = c₁ ^ 2 := by rw [hunit, mul_one]

/-- Specialization of Grover amplitude amplification to a flag-indexed register `Fin 2 × ι`:
for unit states `ψ_bad` supported on `{0} × ι` and `ψ_good` supported on `{1} × ι`, the
coordinate oracle `phaseFlip (fun p ↦ p.1 = 1)` automatically satisfies `Sχ ψ_bad = ψ_bad` and
`Sχ ψ_good = -ψ_good`, yielding total good-flag probability $\sin^2((2m+1)\theta)$. -/
theorem grover_amplitude_amplification_flag_pow {ι : Type*} [Fintype ι]
    (ψ_bad ψ_good : EuclideanSpace ℂ (Fin 2 × ι)) (θ : ℝ)
    (hbad : ‖ψ_bad‖ = 1) (hgood : ‖ψ_good‖ = 1)
    (hsupp_bad : ∀ i : ι, ψ_bad.ofLp (1, i) = 0)
    (hsupp_good : ∀ i : ι, ψ_good.ofLp (0, i) = 0) :
    let a₀ := (Real.cos θ : ℂ) • ψ_bad + (Real.sin θ : ℂ) • ψ_good
    have ha₀ : ‖a₀‖ = 1 :=
      norm_cos_smul_add_sin_smul hbad hgood (inner_flag_orth ψ_bad ψ_good hsupp_bad hsupp_good) θ
    let Sχ : EuclideanSpace ℂ (Fin 2 × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × ι) :=
      QuantumQuery.phaseFlip (fun p : Fin 2 × ι ↦ p.1 = 1)
    let Q := Sχ.trans (QuantumQuery.reflectUnitVec a₀ ha₀)
    ∀ m : ℕ,
      (Q ^ m) a₀ = (Real.cos ((2 * (m : ℝ) + 1) * θ) : ℂ) • ψ_bad +
        (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ) • ψ_good ∧
      (∑ i : ι, ‖((Q ^ m) a₀).ofLp (1, i)‖ ^ 2) = Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∧
      (∑ i : ι, ‖((Q ^ m) a₀).ofLp (0, i)‖ ^ 2) = Real.cos ((2 * (m : ℝ) + 1) * θ) ^ 2 := by
  intro a₀ ha₀ Sχ Q m
  have horth := inner_flag_orth ψ_bad ψ_good hsupp_bad hsupp_good
  have hSbad : Sχ ψ_bad = ψ_bad := by ext ⟨b, i⟩; fin_cases b <;> simp [Sχ, hsupp_bad i]
  have hSgood : Sχ ψ_good = -ψ_good := by ext ⟨b, i⟩; fin_cases b <;> simp [Sχ, hsupp_good i]
  have hamp := grover_amplitude_amplification_pow ψ_bad ψ_good θ hbad hgood horth Sχ hSbad hSgood m
  refine ⟨hamp.1, ?_, ?_⟩
  · rw [hamp.1]; exact flag_slice_sum_sq ψ_bad ψ_good 1 _ _ hgood hsupp_bad hsupp_good
  · rw [hamp.1, add_comm]
    exact flag_slice_sum_sq ψ_good ψ_bad 0 _ _ hbad hsupp_good hsupp_bad

/-! ### Concrete `Fin 2 × Fin N` Instantiation for Complex Amplitude Vectors -/

/-- Embed `x : Fin N → ℂ` as the flag-`0` vector $|0\rangle \otimes x$ in
`EuclideanSpace ℂ (Fin 2 × Fin N)`. -/
noncomputable def amplitudeState {N : ℕ} (x : Fin N → ℂ) : EuclideanSpace ℂ (Fin 2 × Fin N) :=
  WithLp.toLp 2 fun p ↦ if p.1 = 0 then x p.2 else 0

/-- Definitional unfolding of `amplitudeState`. -/
lemma amplitudeState_def {N : ℕ} (x : Fin N → ℂ) :
    amplitudeState x = WithLp.toLp 2 fun p ↦ if p.1 = 0 then x p.2 else 0 := by rfl

/-- Coordinate evaluation of `amplitudeState`. -/
@[simp, grind =] lemma amplitudeState_apply {N : ℕ} (x : Fin N → ℂ) (b : Fin 2) (j : Fin N) :
    (amplitudeState x).ofLp (b, j) = if b = 0 then x j else 0 := by rfl

/-- Normalization of `amplitudeState x` when `∑ j, ‖x j‖ ^ 2 = 1`. -/
theorem norm_amplitudeState {N : ℕ} {x : Fin N → ℂ} (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    ‖amplitudeState x‖ = 1 := by
  have hsq : ‖amplitudeState x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    simpa [amplitudeState_apply] using hx
  nlinarith [norm_nonneg (amplitudeState x)]

/-- `amplitudeState x` is a `QuantumInformation.IsNormalizedState` when `∑ j, ‖x j‖ ^ 2 = 1`. -/
theorem isNormalizedState_amplitudeState {N : ℕ} {x : Fin N → ℂ}
    (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    QuantumInformation.IsNormalizedState (amplitudeState x) :=
  (QuantumInformation.isNormalizedState_iff _).mpr (norm_amplitudeState hx)

/-- Circuit state-preparation unitary $\mathcal{A}$ on `EuclideanSpace ℂ (Fin 2 × Fin N)` mapping
$|(0, 0)\rangle$ to `amplitudeState x`, lifted from `PaperLib.QuantumCircuit.statePrepUnitary`.
-/
noncomputable def amplitudePrepUnitary {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ)
    (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finProdFinEquiv (m := 2) (n := N))
  have h2N : 0 < 2 * N := Nat.mul_pos (by norm_num) hN
  have hnorm : ‖Φ (amplitudeState x)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_amplitudeState hx]
  (Φ.trans (statePrepUnitary h2N (Φ (amplitudeState x)) hnorm)).trans Φ.symm

/-- `amplitudePrepUnitary` prepares `amplitudeState x` from $|(0, 0)\rangle$. -/
@[simp] theorem amplitudePrepUnitary_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ)
    (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    amplitudePrepUnitary hN x hx (EuclideanSpace.single ((0 : Fin 2), ⟨0, hN⟩) (1 : ℂ)) =
      amplitudeState x := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finProdFinEquiv (m := 2) (n := N))
  have h2N : 0 < 2 * N := Nat.mul_pos (by norm_num) hN
  have h0 : Φ (EuclideanSpace.single ((0 : Fin 2), ⟨0, hN⟩) (1 : ℂ)) =
      EuclideanSpace.single ⟨0, h2N⟩ (1 : ℂ) := by
    dsimp only [Φ]; rw [EuclideanSpace.piLpCongrLeft_single]; congr 1
  dsimp only [amplitudePrepUnitary]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h0, statePrepUnitary_zero,
    LinearIsometryEquiv.symm_apply_apply]

/-- Reflection unitary $S_0 = 2 |a_0\rangle\langle a_0| - I$ about `amplitudeState x`. -/
noncomputable def stateReflectionOp {N : ℕ} {x : Fin N → ℂ} (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  QuantumQuery.reflectUnitVec (amplitudeState x) (norm_amplitudeState hx)

/-- Definitional unfolding of `stateReflectionOp`. -/
lemma stateReflectionOp_def {N : ℕ} {x : Fin N → ℂ} (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    stateReflectionOp hx =
      QuantumQuery.reflectUnitVec (amplitudeState x) (norm_amplitudeState hx) := by rfl

private lemma reflectUnitVec_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (h : u₁ = u₂) :
    QuantumQuery.reflectUnitVec u₁ hu₁ = QuantumQuery.reflectUnitVec u₂ hu₂ := by
  subst h; rfl

/-- Circuit realization $S_0 = \mathcal{A}\,(2|(0,0)\rangle\langle(0,0)| - I)\,\mathcal{A}^\dagger$
via `amplitudePrepUnitary` and `QuantumQuery.phaseFlip`. -/
theorem stateReflectionOp_eq_conj_phaseFlip {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ)
    (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) :
    let A := amplitudePrepUnitary hN x hx
    stateReflectionOp hx =
      (A.symm.trans (QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p ≠ (0, ⟨0, hN⟩)))).trans
        A := by
  intro A
  let e₀ : EuclideanSpace ℂ (Fin 2 × Fin N) := EuclideanSpace.single ((0 : Fin 2), ⟨0, hN⟩) (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have href : QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p ≠ (0, ⟨0, hN⟩)) =
      QuantumQuery.reflectUnitVec e₀ he₀ := by
    ext v p; rw [QuantumQuery.phaseFlip_apply, QuantumQuery.reflectUnitVec_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hin : inner ℂ e₀ v = v.ofLp ((0 : Fin 2), ⟨0, hN⟩) := by
      dsimp only [e₀]; simp [EuclideanSpace.inner_single_left]
    rw [hin]
    by_cases hp : p = (0, ⟨0, hN⟩)
    · subst hp; simp [e₀, EuclideanSpace.single]; ring
    · simp [hp, e₀, EuclideanSpace.single]
  rw [stateReflectionOp_def, href, QuantumQuery.reflectUnitVec_conj]
  exact (reflectUnitVec_eq_of_eq _ _ (amplitudePrepUnitary_zero hN x hx)).symm

/-- Target oracle $S_k$ fixing `(0, k)` and negating all orthogonal computational basis states
(for the cosine amplitude convention `‖x k‖ = cos θ_k`). -/
noncomputable def targetOracleKeepOp (N : ℕ) (k : Fin N) :
    EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p ≠ (0, k))

/-- Standard phase-flip oracle $S_k^{\mathrm{flip}} = I - 2|(0, k)\rangle\langle(0, k)|$ negating
`(0, k)` and fixing all orthogonal basis states. -/
noncomputable def targetOracleFlipOp (N : ℕ) (k : Fin N) :
    EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p = (0, k))

/-- Grover amplitude-amplification iterate $Q_k = S_0 \circ S_k$ in the cosine-amplitude
convention (`targetOracleKeepOp`). -/
noncomputable def groverAmplitudeOp {N : ℕ} (x : Fin N → ℂ) (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1)
    (k : Fin N) : EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  (targetOracleKeepOp N k).trans (stateReflectionOp hx)

/-- Grover amplitude-amplification iterate $Q_k^{\mathrm{flip}} = S_0 \circ S_k^{\mathrm{flip}}$
with standard target-flipping oracle (`targetOracleFlipOp`). -/
noncomputable def groverAmplitudeFlipOp {N : ℕ} (x : Fin N → ℂ) (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1)
    (k : Fin N) : EuclideanSpace ℂ (Fin 2 × Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin N) :=
  (targetOracleFlipOp N k).trans (stateReflectionOp hx)

private noncomputable def amplitudeBadUnitVec {N : ℕ} (x : Fin N → ℂ) (k : Fin N) (s : ℝ) :
    EuclideanSpace ℂ (Fin 2 × Fin N) :=
  let v_rest := amplitudeState x - x k • EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
  if s = 0 then EuclideanSpace.single ((1 : Fin 2), k) (1 : ℂ) else ((s⁻¹ : ℝ) : ℂ) • v_rest

private lemma amplitude_state_decomp {N : ℕ} (x : Fin N → ℂ) (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1)
    (k : Fin N) {c s : ℝ} (hc : ‖x k‖ = c) (hs2 : 1 - c ^ 2 = s ^ 2) :
    let ω := phaseFactor (x k)
    let ψ_good : EuclideanSpace ℂ (Fin 2 × Fin N) :=
      ω • EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
    let ψ_bad : EuclideanSpace ℂ (Fin 2 × Fin N) := amplitudeBadUnitVec x k s
    ‖ψ_good‖ = 1 ∧ ‖ψ_bad‖ = 1 ∧ inner ℂ ψ_good ψ_bad = 0 ∧
      ψ_bad.ofLp ((0 : Fin 2), k) = 0 ∧ ‖ψ_good.ofLp ((0 : Fin 2), k)‖ = 1 ∧
      amplitudeState x = (c : ℂ) • ψ_good + (s : ℂ) • ψ_bad ∧
      targetOracleKeepOp N k ψ_good = ψ_good ∧ targetOracleKeepOp N k ψ_bad = -ψ_bad ∧
      targetOracleFlipOp N k ψ_good = -ψ_good ∧ targetOracleFlipOp N k ψ_bad = ψ_bad := by
  intro ω ψ_good ψ_bad
  have hω : ‖ω‖ = 1 := norm_phaseFactor (x k)
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hω; exact one_ne_zero hω.symm
  set v_k : EuclideanSpace ℂ (Fin 2 × Fin N) := x k • EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
  set v_rest : EuclideanSpace ℂ (Fin 2 × Fin N) := amplitudeState x - v_k
  have hrest0 : v_rest.ofLp ((0 : Fin 2), k) = 0 := by
    simp [v_rest, v_k, amplitudeState_apply, EuclideanSpace.single]
  have hrest_sq : ‖v_rest‖ ^ 2 = s ^ 2 := by
    have hsum : ∑ j : Fin N, ‖x j‖ ^ 2 = ‖x k‖ ^ 2 + ∑ j ∈ Finset.univ.erase k, ‖x j‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ ‖x j‖ ^ 2) (Finset.mem_univ k)).symm
    have h1 : ∑ j : Fin N, ‖v_rest.ofLp (1, j)‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [v_rest, v_k, amplitudeState_apply, EuclideanSpace.single]
    have h0 : ∑ j : Fin N, ‖v_rest.ofLp (0, j)‖ ^ 2 = ∑ j ∈ Finset.univ.erase k, ‖x j‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖v_rest.ofLp (0, j)‖ ^ 2) (Finset.mem_univ k),
        show v_rest.ofLp (0, k) = 0 from hrest0, norm_zero, zero_pow two_ne_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [v_rest, v_k, amplitudeState_apply, EuclideanSpace.single, Finset.ne_of_mem_erase hj]
    have hns : ‖v_rest‖ ^ 2 = ∑ j : Fin N, ‖v_rest.ofLp (0, j)‖ ^ 2 +
        ∑ j : Fin N, ‖v_rest.ofLp (1, j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hck : ‖x k‖ ^ 2 = c ^ 2 := by rw [hc]
    rw [hns, h1, add_zero, h0]; linarith [hck, hs2, hx, hsum]
  have hrest_norm : ‖v_rest‖ = |s| := by
    rw [← Real.sqrt_sq (norm_nonneg v_rest), hrest_sq, Real.sqrt_sq_eq_abs]
  have hg : ‖ψ_good‖ = 1 := by
    dsimp only [ψ_good]; rw [norm_smul, hω, one_mul, PiLp.norm_single]; simp
  have hb : ‖ψ_bad‖ = 1 := by
    dsimp only [ψ_bad, amplitudeBadUnitVec]; split_ifs with hs0
    · rw [PiLp.norm_single]; simp
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, hrest_norm,
        inv_mul_cancel₀ (abs_ne_zero.mpr hs0)]
  have hbad0 : ψ_bad.ofLp ((0 : Fin 2), k) = 0 := by
    dsimp only [ψ_bad, amplitudeBadUnitVec]; split_ifs with hs0
    · simp [EuclideanSpace.single]
    · rw [PiLp.smul_apply, smul_eq_mul, hrest0, mul_zero]
  have hgb : inner ℂ ψ_good ψ_bad = 0 := by
    simp [ψ_good, inner_smul_left, EuclideanSpace.inner_single_left, hbad0]
  have hgood0 : ‖ψ_good.ofLp ((0 : Fin 2), k)‖ = 1 := by
    dsimp only [ψ_good]; simp [PiLp.smul_apply, hω]
  have hsmul_bad : (s : ℂ) • ψ_bad = v_rest := by
    dsimp only [ψ_bad, amplitudeBadUnitVec]; split_ifs with hs0
    · have hv0 : ‖v_rest‖ = 0 := by rw [hrest_norm, hs0, abs_zero]
      rw [hs0, Complex.ofReal_zero, zero_smul, (norm_eq_zero.mp hv0).symm]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one, one_smul]
  have hxk_eq : x k = ω * (c : ℂ) := by
    have hinv := congrArg (ω * ·) (phaseFactor_inv_mul (x k))
    change ω * (ω⁻¹ * x k) = ω * (‖x k‖ : ℂ) at hinv
    rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul, hc] at hinv; exact hinv
  have ha_eq : amplitudeState x = (c : ℂ) • ψ_good + (s : ℂ) • ψ_bad := by
    have h1 : (c : ℂ) • ψ_good = v_k := by
      dsimp only [ψ_good, v_k]; rw [smul_smul, mul_comm (c : ℂ) ω, ← hxk_eq]
    rw [h1, hsmul_bad, add_sub_cancel]
  refine ⟨hg, hb, hgb, hbad0, hgood0, ha_eq, ?_, ?_, ?_, ?_⟩ <;>
    · ext p; by_cases hp : p = ((0 : Fin 2), k)
      · subst hp
        simp [targetOracleKeepOp, targetOracleFlipOp, ψ_good, EuclideanSpace.single, hbad0]
      · simp [targetOracleKeepOp, targetOracleFlipOp, ψ_good, EuclideanSpace.single, hp]

/-- Concrete `Fin 2 × Fin N` state-amplitude amplification for `x : Fin N → ℂ` with
`‖x k‖ = Real.cos θ_k`: `groverAmplitudeOp x hx k` rotates `amplitudeState x` by `2 θ_k` per step,
yielding exact `(0, k)` measurement probability $\cos^2((2m+1)\theta_k)$. -/
theorem grover_amplitude_state_pow {N : ℕ} (x : Fin N → ℂ) (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1)
    (k : Fin N) (θ_k : ℝ) (hk : ‖x k‖ = Real.cos θ_k) :
    ∃ (ψ_good ψ_bad : EuclideanSpace ℂ (Fin 2 × Fin N)),
      ‖ψ_good‖ = 1 ∧ ‖ψ_bad‖ = 1 ∧ inner ℂ ψ_good ψ_bad = 0 ∧
      ∀ m : ℕ,
        (groverAmplitudeOp x hx k ^ m) (amplitudeState x) =
          (Real.cos ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_good +
            (Real.sin ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_bad ∧
        ‖((groverAmplitudeOp x hx k ^ m) (amplitudeState x)).ofLp (0, k)‖ ^ 2 =
          Real.cos ((2 * (m : ℝ) + 1) * θ_k) ^ 2 := by
  have hs2 : 1 - Real.cos θ_k ^ 2 = Real.sin θ_k ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ_k]
  obtain ⟨hg, hb, hgb, hbad0, hgood0, ha₀, hSg, hSb, -, -⟩ :=
    amplitude_state_decomp x hx k hk hs2
  let ψ_good := phaseFactor (x k) • EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
  let ψ_bad := amplitudeBadUnitVec x k (Real.sin θ_k)
  have hamp := grover_amplitude_amplification_pow ψ_good ψ_bad θ_k hg hb hgb
    (targetOracleKeepOp N k) hSg hSb
  have hQ : groverAmplitudeOp x hx k =
      (targetOracleKeepOp N k).trans (QuantumQuery.reflectUnitVec
        ((Real.cos θ_k : ℂ) • ψ_good + (Real.sin θ_k : ℂ) • ψ_bad)
        (norm_cos_smul_add_sin_smul hg hb hgb θ_k)) := by
    dsimp only [groverAmplitudeOp, stateReflectionOp]; congr 1
    exact reflectUnitVec_eq_of_eq _ _ ha₀
  refine ⟨ψ_good, ψ_bad, hg, hb, hgb, fun m ↦ ?_⟩
  have hm := hamp m; rw [← hQ, ← ha₀] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.1, PiLp.add_apply,
    show ((Real.sin ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_bad).ofLp (0, k) = 0 by
      rw [PiLp.smul_apply, smul_eq_mul, hbad0, mul_zero],
    add_zero, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, hgood0, one_pow, mul_one]

/-- Concrete `Fin 2 × Fin N` state-amplitude amplification for `x : Fin N → ℂ` with
`‖x k‖ = Real.sin θ_k` using the standard target-flipping oracle `targetOracleFlipOp N k`. -/
theorem grover_amplitude_state_sin_pow {N : ℕ} (x : Fin N → ℂ) (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1)
    (k : Fin N) (θ_k : ℝ) (hk : ‖x k‖ = Real.sin θ_k) :
    ∃ (ψ_bad ψ_good : EuclideanSpace ℂ (Fin 2 × Fin N)),
      ‖ψ_bad‖ = 1 ∧ ‖ψ_good‖ = 1 ∧ inner ℂ ψ_bad ψ_good = 0 ∧
      ∀ m : ℕ,
        (groverAmplitudeFlipOp x hx k ^ m) (amplitudeState x) =
          (Real.cos ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_bad +
            (Real.sin ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_good ∧
        ‖((groverAmplitudeFlipOp x hx k ^ m) (amplitudeState x)).ofLp (0, k)‖ ^ 2 =
          Real.sin ((2 * (m : ℝ) + 1) * θ_k) ^ 2 := by
  have hs2 : 1 - Real.sin θ_k ^ 2 = Real.cos θ_k ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ_k]
  obtain ⟨hg, hb, hgb, hbad0, hgood0, ha₀, -, -, hSf_g, hSf_b⟩ :=
    amplitude_state_decomp x hx k hk hs2
  let ψ_good := phaseFactor (x k) • EuclideanSpace.single ((0 : Fin 2), k) (1 : ℂ)
  let ψ_bad := amplitudeBadUnitVec x k (Real.cos θ_k)
  have hbg : inner ℂ ψ_bad ψ_good = 0 := by rw [← inner_conj_symm, hgb, map_zero]
  have ha₀' : amplitudeState x = (Real.cos θ_k : ℂ) • ψ_bad + (Real.sin θ_k : ℂ) • ψ_good := by
    rw [ha₀, add_comm]
  have hamp := grover_amplitude_amplification_pow ψ_bad ψ_good θ_k hb hg hbg
    (targetOracleFlipOp N k) hSf_b hSf_g
  have hQ : groverAmplitudeFlipOp x hx k =
      (targetOracleFlipOp N k).trans (QuantumQuery.reflectUnitVec
        ((Real.cos θ_k : ℂ) • ψ_bad + (Real.sin θ_k : ℂ) • ψ_good)
        (norm_cos_smul_add_sin_smul hb hg hbg θ_k)) := by
    dsimp only [groverAmplitudeFlipOp, stateReflectionOp]; congr 1
    exact reflectUnitVec_eq_of_eq _ _ ha₀'
  refine ⟨ψ_bad, ψ_good, hb, hg, hbg, fun m ↦ ?_⟩
  have hm := hamp m; rw [← hQ, ← ha₀'] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.1, PiLp.add_apply,
    show ((Real.cos ((2 * (m : ℝ) + 1) * θ_k) : ℂ) • ψ_bad).ofLp (0, k) = 0 by
      rw [PiLp.smul_apply, smul_eq_mul, hbad0, mul_zero],
    zero_add, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, hgood0, one_pow, mul_one]

/-- Cosine-amplitude formula for the standard target-flipping iterate `groverAmplitudeFlipOp`:
even when `‖x k‖ = Real.cos θ_k`, the measurement probability on `(0, k)` equals
$\cos^2((2m+1)\theta_k)$ (with state phase `(-1)^m`). -/
theorem grover_amplitude_state_flip_cos_pow {N : ℕ} (x : Fin N → ℂ)
    (hx : ∑ j : Fin N, ‖x j‖ ^ 2 = 1) (k : Fin N) (θ_k : ℝ) (hk : ‖x k‖ = Real.cos θ_k)
    (m : ℕ) :
    ‖((groverAmplitudeFlipOp x hx k ^ m) (amplitudeState x)).ofLp (0, k)‖ ^ 2 =
      Real.cos ((2 * (m : ℝ) + 1) * θ_k) ^ 2 := by
  have hneg : groverAmplitudeFlipOp x hx k = negLinearIsometryEquiv (groverAmplitudeOp x hx k) := by
    ext v ⟨b, j⟩
    dsimp only [groverAmplitudeFlipOp, groverAmplitudeOp, negLinearIsometryEquiv,
      targetOracleFlipOp, targetOracleKeepOp]
    have hflip : QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p = (0, k)) v =
        -(QuantumQuery.phaseFlip (fun p : Fin 2 × Fin N ↦ p ≠ (0, k)) v) := by
      ext p; by_cases hp : p = (0, k) <;> simp [hp]
    change (stateReflectionOp hx (QuantumQuery.phaseFlip _ v)).ofLp (b, j) =
      (-(stateReflectionOp hx (QuantumQuery.phaseFlip _ v))).ofLp (b, j)
    rw [hflip, map_neg]
  rw [hneg, negLinearIsometryEquiv_pow, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨_, _, _, _, _, hm⟩ := grover_amplitude_state_pow x hx k θ_k hk
  exact (hm m).2

end GroverAmplitudeAmplification

/-! ### MLQAE Bernoulli Fisher Information and Cramér–Rao Lower Bounds -/

section MLQAEFisherInformation

/-- $S$ i.i.d. Bernoulli shots at Grover amplification depth $m$ and angle $\theta$:
`Measure.pi` over `Fin S` of `bernoulliParamMeasure (sin ((2m + 1)θ) ^ 2)`. -/
noncomputable def mlqaeSingleLevelMeasure (m S : ℕ) (θ : ℝ) : Measure (Fin S → Bool) :=
  Measure.pi fun _ : Fin S ↦
    InformationTheory.bernoulliParamMeasure (Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2)

/-- Definitional unfolding of `mlqaeSingleLevelMeasure`. -/
lemma mlqaeSingleLevelMeasure_def (m S : ℕ) (θ : ℝ) :
    mlqaeSingleLevelMeasure m S θ = Measure.pi fun _ : Fin S ↦
      InformationTheory.bernoulliParamMeasure (Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2) := by rfl

/-- Multi-level MLQAE product measure across a schedule `sched : Fin K → ℕ` with $S$ shots per
level. -/
noncomputable def mlqaeScheduleMeasure {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) (θ : ℝ) :
    Measure (∀ _ : Fin K, Fin S → Bool) :=
  Measure.pi fun r : Fin K ↦ mlqaeSingleLevelMeasure (sched r) S θ

/-- Definitional unfolding of `mlqaeScheduleMeasure`. -/
lemma mlqaeScheduleMeasure_def {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) (θ : ℝ) :
    mlqaeScheduleMeasure sched S θ =
      Measure.pi fun r : Fin K ↦ mlqaeSingleLevelMeasure (sched r) S θ := by rfl

/-- Exponential incremental Grover schedule: $m_0 = 0$ and $m_r = 2^{r-1}$ for $r \ge 1$. -/
def expSchedule (K : ℕ) (r : Fin K) : ℕ := if r.val = 0 then 0 else 2 ^ (r.val - 1)

/-- Definitional unfolding of `expSchedule`. -/
lemma expSchedule_def (K : ℕ) (r : Fin K) :
    expSchedule K r = if r.val = 0 then 0 else 2 ^ (r.val - 1) := by rfl

@[simp] lemma expSchedule_zero (M : ℕ) : expSchedule (M + 1) 0 = 0 := by rfl

lemma expSchedule_succ {M : ℕ} (r : Fin M) : expSchedule (M + 1) r.succ = 2 ^ r.val := by
  simp [expSchedule_def]

/-- Consecutive linear Grover schedule: $m_r = r$ for $r \in \{0, \dots, L - 1\}$. -/
def consecSchedule (L : ℕ) (r : Fin L) : ℕ := r.val

/-- Definitional unfolding of `consecSchedule`. -/
lemma consecSchedule_def (L : ℕ) (r : Fin L) : consecSchedule L r = r.val := by rfl

@[simp, grind =] lemma consecSchedule_apply (L : ℕ) (r : Fin L) :
    consecSchedule L r = r.val := by rfl

private lemma hasDerivAt_sin_sq_grover (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * t) ^ 2)
      (2 * Real.sin ((2 * (m : ℝ) + 1) * θ) * Real.cos ((2 * (m : ℝ) + 1) * θ) *
        (2 * (m : ℝ) + 1)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * (m : ℝ) + 1) * t) (2 * (m : ℝ) + 1) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * (m : ℝ) + 1)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * t))
      (Real.cos ((2 * (m : ℝ) + 1) * θ) * (2 * (m : ℝ) + 1)) θ :=
    (Real.hasDerivAt_sin ((2 * (m : ℝ) + 1) * θ)).comp θ hlin
  convert hsin.pow 2 using 1; ring

/-- Exact single-shot MLQAE Fisher information in $\theta$: the trigonometric dependence cancels
identically whenever $\sin^2((2m+1)\theta) \in (0, 1)$, leaving $4(2m+1)^2$. -/
theorem fisherInfo_mlqaeSingleShot {m : ℕ} {θ : ℝ}
    (hθ : Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1) :
    InformationTheory.fisherInfo
        (fun t ↦ InformationTheory.bernoulliParamMeasure (Real.sin ((2 * (m : ℝ) + 1) * t) ^ 2))
        θ =
      ENNReal.ofReal (4 * (2 * (m : ℝ) + 1) ^ 2) := by
  have hB := InformationTheory.hasScoreAt_bernoulliParamMeasure hθ
  have hderiv := hasDerivAt_sin_sq_grover m θ
  rw [hB.fisherInfo_comp_hasDerivAt (φ := fun t : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * t) ^ 2) hderiv,
    InformationTheory.fisherInfo_bernoulliParamMeasure hθ, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  set s := Real.sin ((2 * (m : ℝ) + 1) * θ)
  set c := Real.cos ((2 * (m : ℝ) + 1) * θ)
  have h1s : 1 - s ^ 2 = c ^ 2 := by linarith [Real.sin_sq_add_cos_sq ((2 * (m : ℝ) + 1) * θ)]
  have hs0 : s ^ 2 ≠ 0 := hθ.1.ne'
  have hc0 : c ^ 2 ≠ 0 := by rw [← h1s]; exact (sub_pos.mpr hθ.2).ne'
  have hs' : s ≠ 0 := fun h0 ↦ hs0 (by rw [h0, zero_pow two_ne_zero])
  have hc' : c ≠ 0 := fun h0 ↦ hc0 (by rw [h0, zero_pow two_ne_zero])
  rw [h1s]; field_simp [hs', hc']; norm_num

/-- Score existence for the $S$-shot MLQAE single-level measure `mlqaeSingleLevelMeasure m S`. -/
theorem hasScoreAt_mlqaeSingleLevelMeasure (m S : ℕ) {θ : ℝ}
    (hθ : Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1) :
    ∃ u : Lp ℝ 2 (mlqaeSingleLevelMeasure m S θ),
      InformationTheory.HasScoreAt (mlqaeSingleLevelMeasure m S) θ u :=
  ⟨_, ((InformationTheory.hasScoreAt_bernoulliParamMeasure hθ).comp_hasDerivAt
    (φ := fun t : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * t) ^ 2)
    (hasDerivAt_sin_sq_grover m θ)).pi (ι := Fin S)⟩

/-- Exact $S$-shot MLQAE Fisher information in $\theta$:
$I(\theta) = 4 S (2m + 1)^2$ whenever $\sin^2((2m+1)\theta) \in (0, 1)$. -/
theorem fisherInfo_mlqaeSingleLevelMeasure (m S : ℕ) {θ : ℝ}
    (hθ : Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1) :
    InformationTheory.fisherInfo (mlqaeSingleLevelMeasure m S) θ =
      ENNReal.ofReal (4 * (S : ℝ) * (2 * (m : ℝ) + 1) ^ 2) := by
  have h1 := ((InformationTheory.hasScoreAt_bernoulliParamMeasure hθ).comp_hasDerivAt
    (φ := fun t : ℝ ↦ Real.sin ((2 * (m : ℝ) + 1) * t) ^ 2)
    (hasDerivAt_sin_sq_grover m θ)).fisherInfo_pi (ι := Fin S)
  change InformationTheory.fisherInfo (mlqaeSingleLevelMeasure m S) θ = _ at h1
  rw [h1, Fintype.card_fin, fisherInfo_mlqaeSingleShot hθ,
    ← ENNReal.ofReal_natCast S, ← ENNReal.ofReal_mul (Nat.cast_nonneg S)]
  congr 1; ring

private lemma hasScoreAt_map_measurableEquiv_local {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    ∃ (w : Lp ℝ 2 ((P θ).map e)),
      InformationTheory.HasScoreAt (fun t ↦ (P t).map e) θ w ∧ ‖w‖ = ‖u‖ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hmp_symm : MeasurePreserving e.symm ((P θ).map e) (P θ) :=
    ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w : Lp ℝ 2 ((P θ).map e) := Lp.compMeasurePreserving e.symm hmp_symm u
  have hw_ae : (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] fun y ↦ u (e.symm y) :=
    Lp.coeFn_compMeasurePreserving u hmp_symm
  refine ⟨w, InformationTheory.hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩,
    Lp.norm_compMeasurePreserving u hmp_symm⟩
  · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht; exact inferInstance
  · refine hP.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    let Q := P (θ + t); let μ := P θ + Q
    have hmap_add : (P θ).map e + Q.map e = μ.map e := (Measure.map_add (P θ) Q e.measurable).symm
    have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
          √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
      (hmap_add ▸ MeasureTheory.integrable_dqmIntegrand ((P θ).map e) (Q.map e) t
        w).aestronglyMeasurable
    congr 1; rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
      ∫ y, (√(((Q.map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
        √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
          (t / 2) * w y * √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal)) ^ 2
            ∂((P θ).map e + Q.map e)
    rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
    have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
      filter_upwards [(ae_map_iff e.measurable.aemeasurable
        (measurableSet_eq_fun w.1.measurable
          (u.1.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
      simpa using hx
    refine integral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
      e.measurableEmbedding.rnDeriv_map Q μ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
    rw [hPx, hQx]; by_cases h0 : (P θ).rnDeriv μ x = 0 <;> [simp [h0]; rw [hwx h0]]

private lemma hasScoreAt_measure_pi_fin {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {K : ℕ} (P : Fin K → ℝ → Measure Ω) {θ : ℝ} (u : ∀ r : Fin K, Lp ℝ 2 (P r θ)),
      (∀ r : Fin K, InformationTheory.HasScoreAt (P r) θ (u r)) →
      ∃ w : Lp ℝ 2 (Measure.pi fun r ↦ P r θ),
        InformationTheory.HasScoreAt (fun t ↦ Measure.pi fun r ↦ P r t) θ w ∧
        InformationTheory.fisherInfo (fun t ↦ Measure.pi fun r ↦ P r t) θ =
          ∑ r : Fin K, InformationTheory.fisherInfo (P r) θ
  | 0, P, θ, _u, _hP => by
    have h_fam : (fun _ : ℝ ↦ Measure.dirac (Fin.elim0 : Fin 0 → Ω)) =ᶠ[𝓝 θ]
        fun t ↦ Measure.pi fun r : Fin 0 ↦ P r t :=
      Eventually.of_forall fun t ↦ (Measure.pi_of_empty (fun r : Fin 0 ↦ P r t) Fin.elim0).symm
    have hθ_eq : Measure.dirac (Fin.elim0 : Fin 0 → Ω) = Measure.pi fun r : Fin 0 ↦ P r θ :=
      h_fam.self_of_nhds
    refine ⟨hθ_eq ▸ 0,
      ((InformationTheory.hasScoreAt_congr_nhds h_fam hθ_eq 0).mp
        (InformationTheory.HasScoreAt.const (Measure.dirac (Fin.elim0 : Fin 0 → Ω)) θ)), ?_⟩
    rw [← InformationTheory.fisherInfo_congr_nhds h_fam, InformationTheory.fisherInfo_const]
    simp
  | K + 1, P, θ, u, hP => by
    obtain ⟨w_tail, htail_score, htail_fi⟩ :=
      hasScoreAt_measure_pi_fin (fun j : Fin K ↦ P j.succ) (fun j ↦ u j.succ) fun j ↦ hP j.succ
    have hprod_score := (hP 0).prod htail_score
    let e : (Fin (K + 1) → Ω) ≃ᵐ Ω × (Fin K → Ω) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Ω) 0
    obtain ⟨w_eq, heq_score, heq_norm⟩ := hasScoreAt_map_measurableEquiv_local hprod_score e.symm
    have hall_prob : ∀ᶠ t in 𝓝 θ, ∀ r : Fin (K + 1), IsProbabilityMeasure (P r t) :=
      Filter.eventually_all.mpr fun r ↦ (hP r).eventually_nhds_isProbabilityMeasure
    have h_fam : (fun t ↦ ((P 0 t).prod (Measure.pi fun j : Fin K ↦ P j.succ t)).map e.symm)
        =ᶠ[𝓝 θ] fun t ↦ Measure.pi fun r : Fin (K + 1) ↦ P r t := by
      filter_upwards [hall_prob] with t ht
      have := ht
      exact (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun r : Fin (K + 1) ↦ P r t) (0 : Fin (K + 1))).symm.map_eq
    have hθ_eq : ((P 0 θ).prod (Measure.pi fun j : Fin K ↦ P j.succ θ)).map e.symm =
        Measure.pi fun r : Fin (K + 1) ↦ P r θ := h_fam.self_of_nhds
    refine ⟨hθ_eq ▸ w_eq, (InformationTheory.hasScoreAt_congr_nhds h_fam hθ_eq w_eq).mp heq_score,
      ?_⟩
    rw [← InformationTheory.fisherInfo_congr_nhds h_fam, heq_score.fisherInfo_eq, heq_norm,
      ← hprod_score.fisherInfo_eq, (hP 0).fisherInfo_prod htail_score, htail_fi,
      Fin.sum_univ_succ]

/-- Score existence for the multi-level MLQAE schedule measure `mlqaeScheduleMeasure sched S`. -/
theorem hasScoreAt_mlqaeScheduleMeasure {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) {θ : ℝ}
    (hθ : ∀ r : Fin K, Real.sin ((2 * (sched r : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1) :
    ∃ u : Lp ℝ 2 (mlqaeScheduleMeasure sched S θ),
      InformationTheory.HasScoreAt (mlqaeScheduleMeasure sched S) θ u := by
  choose u hu using fun r : Fin K ↦ hasScoreAt_mlqaeSingleLevelMeasure (sched r) S (hθ r)
  obtain ⟨w, hw, -⟩ :=
    hasScoreAt_measure_pi_fin (fun r : Fin K ↦ mlqaeSingleLevelMeasure (sched r) S) u hu
  exact ⟨w, hw⟩

/-- Exact multi-level MLQAE Fisher information in $\theta$:
$I(\theta) = 4 S \sum_{r=0}^{K-1} (2 m_r + 1)^2$. -/
theorem fisherInfo_mlqaeScheduleMeasure {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) {θ : ℝ}
    (hθ : ∀ r : Fin K, Real.sin ((2 * (sched r : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1) :
    InformationTheory.fisherInfo (mlqaeScheduleMeasure sched S) θ =
      ENNReal.ofReal (4 * (S : ℝ) * ∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) := by
  choose u hu using fun r : Fin K ↦ hasScoreAt_mlqaeSingleLevelMeasure (sched r) S (hθ r)
  obtain ⟨_, _, hfi⟩ :=
    hasScoreAt_measure_pi_fin (fun r : Fin K ↦ mlqaeSingleLevelMeasure (sched r) S) u hu
  change InformationTheory.fisherInfo (mlqaeScheduleMeasure sched S) θ = _ at hfi
  rw [hfi]
  simp_rw [fun r ↦ fisherInfo_mlqaeSingleLevelMeasure (sched r) S (hθ r)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]

private lemma hasDerivAt_arcsin_sqrt {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ Real.arcsin (Real.sqrt t))
      (1 / (2 * Real.sqrt (a * (1 - a)))) a := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := Real.hasDerivAt_sqrt ha.1.ne'
  have hs1 : Real.sqrt a ≠ -1 := ne_of_gt (lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg a))
  have hs2 : Real.sqrt a ≠ 1 := ((Real.sqrt_lt' (by norm_num)).mpr (by linarith [ha.2])).ne
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arcsin (Real.sqrt t))
      (1 / Real.sqrt (1 - Real.sqrt a ^ 2) * (1 / (2 * Real.sqrt a))) a :=
    (Real.hasDerivAt_arcsin hs1 hs2).comp a hsq
  convert harc using 1
  have ha0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha.1
  have h1a0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (sub_pos.mpr ha.2)
  rw [Real.sq_sqrt ha.1.le, Real.sqrt_mul ha.1.le]; field_simp [ha0.ne', h1a0.ne']

/-- Score existence for the amplitude-reparametrized MLQAE schedule measure
$a \mapsto \mathrm{mlqaeScheduleMeasure}(\mathrm{sched}, S, \arcsin\sqrt{a})$. -/
theorem hasScoreAt_mlqaeScheduleMeasure_amplitude {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin K,
      Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1) :
    ∃ u : Lp ℝ 2 (mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt a))),
      InformationTheory.HasScoreAt
        (fun t ↦ mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))) a u := by
  obtain ⟨u, hu⟩ := hasScoreAt_mlqaeScheduleMeasure sched S hθ
  exact ⟨_, hu.comp_hasDerivAt (φ := fun t : ℝ ↦ Real.arcsin (Real.sqrt t))
    (hasDerivAt_arcsin_sqrt ha)⟩

/-- Exact amplitude-reparametrized MLQAE Fisher information (Suzuki et al. 2020):
$I(a) = \frac{S \sum_{r=0}^{K-1} (2 m_r + 1)^2}{a(1 - a)}$ for $a = \sin^2\theta \in (0, 1)$. -/
theorem fisherInfo_mlqaeScheduleMeasure_amplitude {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin K,
      Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1) :
    InformationTheory.fisherInfo
        (fun t ↦ mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))) a =
      ENNReal.ofReal ((S : ℝ) * (∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) / (a * (1 - a))) := by
  obtain ⟨u, hu⟩ := hasScoreAt_mlqaeScheduleMeasure sched S hθ
  have hd := hasDerivAt_arcsin_sqrt ha
  rw [hu.fisherInfo_comp_hasDerivAt (φ := fun t : ℝ ↦ Real.arcsin (Real.sqrt t)) hd,
    fisherInfo_mlqaeScheduleMeasure sched S hθ, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hpos : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']; ring

private lemma continuousAt_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    have hc : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hc]; exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_prod_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    have hc : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      ext t; exact Finset.prod_insert hi
    rw [hc]; exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_integral_sq_mlqae {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) (a : ℝ)
    (T : (∀ _ : Fin K, Fin S → Bool) → ℝ) :
    ContinuousAt (fun t ↦ ∫ ω, T ω ^ 2 ∂(mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))))
      a := by
  classical
  have hpm_b : ∀ t : ℝ, ∀ r : Fin K, IsProbabilityMeasure (InformationTheory.bernoulliParamMeasure
      (Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2)) :=
    fun _ _ ↦ InformationTheory.isProbabilityMeasure_bernoulliParamMeasure
      ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hpm_l : ∀ t : ℝ, ∀ r : Fin K,
      IsProbabilityMeasure (mlqaeSingleLevelMeasure (sched r) S (Real.arcsin (Real.sqrt t))) :=
    fun t r ↦ by have := hpm_b t r; dsimp only [mlqaeSingleLevelMeasure]; exact inferInstance
  have hpm_s : ∀ t : ℝ,
      IsProbabilityMeasure (mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))) :=
    fun t ↦ by have := hpm_l t; dsimp only [mlqaeScheduleMeasure]; exact inferInstance
  have hint_eq : ∀ t : ℝ,
      (∫ ω, T ω ^ 2 ∂(mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t)))) =
        ∑ ω : ∀ _ : Fin K, Fin S → Bool, T ω ^ 2 *
          ∏ r : Fin K, ∏ s : Fin S,
            if ω r s then Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2
            else 1 - Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2 := by
    intro t; have := hpm_s t; have := hpm_l t; rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [smul_eq_mul, mul_comm, Measure.real, mlqaeScheduleMeasure_def, Measure.pi_singleton,
      ENNReal.toReal_prod]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    have := hpm_b t r
    rw [mlqaeSingleLevelMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    cases ω r s
    · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.sin_sq_le_one _))]
    · simp [ENNReal.toReal_ofReal (sq_nonneg _)]
  simp_rw [hint_eq]
  refine continuousAt_finset_sum_local _ _ a fun ω _ ↦ ContinuousAt.mul continuousAt_const ?_
  refine continuousAt_finset_prod_local _ _ a fun r _ ↦
    continuousAt_finset_prod_local _ _ a fun s _ ↦ ?_
  have hcont_p : ContinuousAt (fun t : ℝ ↦
      Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2) a := by fun_prop
  have h1sub :
      (fun t : ℝ ↦ 1 - Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2) =
      (fun _ ↦ 1) - (fun t : ℝ ↦
        Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt t)) ^ 2) := rfl
  cases ω r s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [h1sub]; exact continuousAt_const.sub hcont_p
  · exact hcont_p

/-- Exact Cramér–Rao variance lower bound for Maximum-Likelihood Quantum Amplitude Estimation:
for any locally unbiased estimator $T$ of the amplitude $a \in (0, 1)$,
$\mathrm{Var}_a(T) \ge \frac{a(1 - a)}{S \sum_{r=0}^{K-1} (2 m_r + 1)^2}$. -/
theorem variance_ge_mlqaeScheduleMeasure {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin K,
      Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1)
    (T : (∀ _ : Fin K, Fin S → Bool) → ℝ)
    (hunb : ∀ᶠ a' in 𝓝 a,
      ∫ ω, T ω ∂(mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt a'))) = a') :
    a * (1 - a) / ((S : ℝ) * ∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) ≤
      ProbabilityTheory.variance T (mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt a))) := by
  let P : ℝ → Measure (∀ _ : Fin K, Fin S → Bool) :=
    fun t ↦ mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))
  obtain ⟨u, hu⟩ := hasScoreAt_mlqaeScheduleMeasure_amplitude sched S ha hθ
  have hP_ev : ∀ᶠ t in 𝓝 a, IsFiniteMeasure (P t) := by
    filter_upwards [hu.eventually_nhds_isProbabilityMeasure] with t ht
    have := ht; infer_instance
  have hT_lp : ∀ᶠ t in 𝓝 a, MemLp T 2 (P t) :=
    hP_ev.mono fun t ht ↦ by have := ht; exact MemLp.of_discrete
  have hcr := hu.inv_fisherInfo_le_variance_of_unbiased (Measurable.of_discrete) hT_lp
    (continuousAt_integral_sq_mlqae sched S a T) hunb
  have hfi := fisherInfo_mlqaeScheduleMeasure_amplitude sched S ha hθ
  have hpos : 0 ≤ (S : ℝ) * (∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) / (a * (1 - a)) := by
    have : 0 < a * (1 - a) := mul_pos ha.1 (sub_pos.mpr ha.2)
    positivity
  rw [hfi, ENNReal.toReal_ofReal hpos, one_div_div] at hcr
  exact hcr

/-! ### Exponential and Consecutive Schedule Specializations -/

/-- Closed-form sum of amplification counts under the exponential schedule:
$\sum_{r=0}^M m_r = 2^M - 1$. -/
theorem sum_expSchedule_eq (M : ℕ) :
    ∑ r : Fin (M + 1), expSchedule (M + 1) r = 2 ^ M - 1 := by
  induction M with
  | zero => simp [expSchedule]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ r : Fin (k + 1), expSchedule (k + 2) r.castSucc = expSchedule (k + 1) r :=
      fun r ↦ by simp [expSchedule]
    simp_rw [hcast, ih]
    have hlast : expSchedule (k + 2) (Fin.last (k + 1)) = 2 ^ k := by simp [expSchedule]
    rw [hlast]; have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- Quadratic lower bound on the Fisher sum for the exponential schedule ($M \ge 1$):
$\sum_{r=0}^M (2 m_r + 1)^2 \ge 4 \cdot (2^{M-1})^2$. -/
theorem sum_sq_expSchedule_ge {M : ℕ} (hM : 1 ≤ M) :
    4 * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 ≤
      ∑ r : Fin (M + 1), (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2 := by
  let rM : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
  have hterm : (2 * (expSchedule (M + 1) rM : ℝ) + 1) ^ 2 ≤
      ∑ r : Fin (M + 1), (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin (M + 1) ↦ (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ rM)
  have hrM_val : expSchedule (M + 1) rM = 2 ^ (M - 1) := by
    have hM0 : M ≠ 0 := by omega
    simp [expSchedule, rM, hM0]
  rw [hrM_val] at hterm; nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (M - 1))]

/-- Tight quadratic upper bound on the Fisher sum for the exponential schedule ($M \ge 1$):
$\sum_{r=0}^M (2 m_r + 1)^2 \le 16 \cdot (2^{M-1})^2$. -/
theorem sum_sq_expSchedule_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ r : Fin (M + 1), (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2 ≤
      16 * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 := by
  have hind : ∀ k : ℕ, 1 ≤ k →
      ∑ r : Fin (k + 1), (2 * (expSchedule (k + 1) r : ℝ) + 1) ^ 2 =
        (16 / 3 : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) ^ 2 +
          4 * ((2 ^ k : ℕ) : ℝ) + (k : ℝ) - 13 / 3 := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [expSchedule, Fin.sum_univ_two]; norm_num
      · have hm1 : 1 ≤ m := by omega
        have ihm := ih hm1
        rw [Fin.sum_univ_castSucc]
        have hcast : ∀ r : Fin (m + 1), expSchedule (m + 2) r.castSucc = expSchedule (m + 1) r :=
          fun r ↦ by simp [expSchedule]
        simp_rw [hcast]
        have hlast : expSchedule (m + 2) (Fin.last (m + 1)) = 2 ^ m := by simp [expSchedule]
        rw [hlast]
        have hpow1 : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
          have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
          exact_mod_cast this
        have hpow2 : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by push_cast; ring
        have hsq : (2 * ((2 ^ m : ℕ) : ℝ) + 1) ^ 2 =
            16 * ((2 ^ (m - 1) : ℕ) : ℝ) ^ 2 + 4 * ((2 ^ m : ℕ) : ℝ) + 1 := by
          rw [hpow1]; ring
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; linarith
  have hk := hind M hM
  have h1 : ((2 ^ M : ℕ) : ℝ) = 2 * ((2 ^ (M - 1) : ℕ) : ℝ) := by
    have : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM]
    exact_mod_cast this
  have h2 : (M : ℝ) ≤ 2 * ((2 ^ (M - 1) : ℕ) : ℝ) := by
    have hlt := Nat.lt_two_pow_self (n := M - 1)
    exact_mod_cast (show M ≤ 2 * 2 ^ (M - 1) by omega)
  have hx1 : (1 : ℝ) ≤ ((2 ^ (M - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (M - 1))
  nlinarith [sq_nonneg (((2 ^ (M - 1) : ℕ) : ℝ) - 1)]

/-- Lower bound on the Fisher sum for the consecutive schedule $\{0, 1, \dots, 2^{M-1}\}$:
$\sum_{r=0}^{2^{M-1}} (2r + 1)^2 \ge 4 \cdot (2^{M-1})^2$. -/
theorem sum_sq_consecSchedule_ge (M : ℕ) :
    4 * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 ≤
      ∑ r : Fin (2 ^ (M - 1) + 1), (2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) ^ 2 := by
  let L := 2 ^ (M - 1)
  let rL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have hterm : (2 * (consecSchedule (L + 1) rL : ℝ) + 1) ^ 2 ≤
      ∑ r : Fin (L + 1), (2 * (consecSchedule (L + 1) r : ℝ) + 1) ^ 2 :=
    Finset.single_le_sum (f := fun r : Fin (L + 1) ↦ (2 * (consecSchedule (L + 1) r : ℝ) + 1) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ rL)
  have hrL : consecSchedule (L + 1) rL = L := rfl
  rw [hrL] at hterm; nlinarith [Nat.cast_nonneg (α := ℝ) L]

private lemma sum_sq_consec_formula (L : ℕ) :
    3 * ∑ r : Fin (L + 1), (2 * (r : ℝ) + 1) ^ 2 =
      ((L : ℝ) + 1) * (4 * (L : ℝ) ^ 2 + 8 * (L : ℝ) + 3) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]; push_cast; ring

/-- Cubic lower bound on the Fisher sum for the consecutive schedule $\{0, 1, \dots, 2^{M-1}\}$:
$\sum_{r=0}^{2^{M-1}} (2r + 1)^2 \ge \frac{4}{3} \cdot (2^{M-1})^3$. -/
theorem sum_sq_consecSchedule_cube_ge (M : ℕ) :
    (4 / 3 : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 3 ≤
      ∑ r : Fin (2 ^ (M - 1) + 1), (2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) ^ 2 := by
  have hf := sum_sq_consec_formula (2 ^ (M - 1))
  simp_rw [consecSchedule_apply]; nlinarith [sq_nonneg ((2 ^ (M - 1) : ℕ) : ℝ)]

/-- Cubic upper bound on the Fisher sum for the consecutive schedule $\{0, 1, \dots, 2^{M-1}\}$:
$\sum_{r=0}^{2^{M-1}} (2r + 1)^2 \le 10 \cdot (2^{M-1})^3$. -/
theorem sum_sq_consecSchedule_le (M : ℕ) :
    ∑ r : Fin (2 ^ (M - 1) + 1), (2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) ^ 2 ≤
      10 * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 3 := by
  have hf := sum_sq_consec_formula (2 ^ (M - 1))
  have hge1 : (1 : ℝ) ≤ (2 ^ (M - 1) : ℕ) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (M - 1))
  simp_rw [consecSchedule_apply]; nlinarith [sq_nonneg (((2 ^ (M - 1) : ℕ) : ℝ) - 1)]

/-- Exponential-schedule Fisher information lower bound (Suzuki et al. 2020):
for $M \ge 1$, $I(a) \ge \frac{4 S (2^{M-1})^2}{a(1 - a)}$. -/
theorem fisherInfo_mlqae_expSchedule_ge {M : ℕ} (hM : 1 ≤ M) (S : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin (M + 1),
      Real.sin ((2 * (expSchedule (M + 1) r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∈
        Set.Ioo 0 1) :
    ENNReal.ofReal (4 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 / (a * (1 - a))) ≤
      InformationTheory.fisherInfo
        (fun t ↦ mlqaeScheduleMeasure (expSchedule (M + 1)) S (Real.arcsin (Real.sqrt t))) a := by
  rw [fisherInfo_mlqaeScheduleMeasure_amplitude (expSchedule (M + 1)) S ha hθ]
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (mul_pos ha.1 (sub_pos.mpr ha.2)).le
  linarith [mul_le_mul_of_nonneg_left (sum_sq_expSchedule_ge hM) (Nat.cast_nonneg S)]

/-- Exponential-schedule Cramér–Rao variance lower bound:
for any locally unbiased estimator $T$ and $M \ge 1$,
$\mathrm{Var}_a(T) \ge \frac{a(1 - a)}{16 S (2^{M-1})^2}$. -/
theorem variance_ge_mlqae_expSchedule {M : ℕ} (hM : 1 ≤ M) (S : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin (M + 1),
      Real.sin ((2 * (expSchedule (M + 1) r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 ∈
        Set.Ioo 0 1)
    (T : (∀ _ : Fin (M + 1), Fin S → Bool) → ℝ)
    (hunb : ∀ᶠ a' in 𝓝 a,
      ∫ ω, T ω ∂(mlqaeScheduleMeasure (expSchedule (M + 1)) S (Real.arcsin (Real.sqrt a'))) =
        a') :
    a * (1 - a) / (16 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2) ≤
      ProbabilityTheory.variance T
        (mlqaeScheduleMeasure (expSchedule (M + 1)) S (Real.arcsin (Real.sqrt a))) := by
  have hcr := variance_ge_mlqaeScheduleMeasure (expSchedule (M + 1)) S ha hθ T hunb
  by_cases hS0 : S = 0
  · subst hS0; simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]; exact variance_nonneg _ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hsum_pos : 0 < ∑ r : Fin (M + 1), (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2 :=
    lt_of_lt_of_le (by positivity) (sum_sq_expSchedule_ge hM)
  have hle : (S : ℝ) * ∑ r : Fin (M + 1), (2 * (expSchedule (M + 1) r : ℝ) + 1) ^ 2 ≤
      16 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (sum_sq_expSchedule_le hM) hS_pos.le]
  have ha1 : 0 ≤ a * (1 - a) := (mul_pos ha.1 (sub_pos.mpr ha.2)).le
  exact (div_le_div_of_nonneg_left ha1 (mul_pos hS_pos hsum_pos) hle).trans hcr

/-- Consecutive-schedule Fisher information lower bound matching the quadratic-rate ceiling
$I(a) \ge \frac{4 S (2^{M-1})^2}{a(1 - a)}$. -/
theorem fisherInfo_mlqae_consecSchedule_ge (M S : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin (2 ^ (M - 1) + 1),
      Real.sin ((2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) *
        Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (4 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 2 / (a * (1 - a))) ≤
      InformationTheory.fisherInfo
        (fun t ↦ mlqaeScheduleMeasure (consecSchedule (2 ^ (M - 1) + 1)) S
          (Real.arcsin (Real.sqrt t))) a := by
  rw [fisherInfo_mlqaeScheduleMeasure_amplitude (consecSchedule (2 ^ (M - 1) + 1)) S ha hθ]
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (mul_pos ha.1 (sub_pos.mpr ha.2)).le
  linarith [mul_le_mul_of_nonneg_left (sum_sq_consecSchedule_ge M) (Nat.cast_nonneg S)]

/-- Sharper cubic consecutive-schedule Fisher information lower bound
$I(a) \ge \frac{(4/3) S (2^{M-1})^3}{a(1 - a)}$. -/
theorem fisherInfo_mlqae_consecSchedule_cube_ge (M S : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin (2 ^ (M - 1) + 1),
      Real.sin ((2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) *
        Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1) :
    ENNReal.ofReal ((4 / 3 : ℝ) * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 3 / (a * (1 - a))) ≤
      InformationTheory.fisherInfo
        (fun t ↦ mlqaeScheduleMeasure (consecSchedule (2 ^ (M - 1) + 1)) S
          (Real.arcsin (Real.sqrt t))) a := by
  rw [fisherInfo_mlqaeScheduleMeasure_amplitude (consecSchedule (2 ^ (M - 1) + 1)) S ha hθ]
  apply ENNReal.ofReal_le_ofReal
  refine div_le_div_of_nonneg_right ?_ (mul_pos ha.1 (sub_pos.mpr ha.2)).le
  linarith [mul_le_mul_of_nonneg_left (sum_sq_consecSchedule_cube_ge M) (Nat.cast_nonneg S)]

/-- Consecutive-schedule Cramér–Rao variance lower bound:
$\mathrm{Var}_a(T) \ge \frac{a(1 - a)}{10 S (2^{M-1})^3}$. -/
theorem variance_ge_mlqae_consecSchedule (M S : ℕ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hθ : ∀ r : Fin (2 ^ (M - 1) + 1),
      Real.sin ((2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) *
        Real.arcsin (Real.sqrt a)) ^ 2 ∈ Set.Ioo 0 1)
    (T : (∀ _ : Fin (2 ^ (M - 1) + 1), Fin S → Bool) → ℝ)
    (hunb : ∀ᶠ a' in 𝓝 a,
      ∫ ω, T ω ∂(mlqaeScheduleMeasure (consecSchedule (2 ^ (M - 1) + 1)) S
        (Real.arcsin (Real.sqrt a'))) = a') :
    a * (1 - a) / (10 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 3) ≤
      ProbabilityTheory.variance T
        (mlqaeScheduleMeasure (consecSchedule (2 ^ (M - 1) + 1)) S
          (Real.arcsin (Real.sqrt a))) := by
  have hcr := variance_ge_mlqaeScheduleMeasure (consecSchedule (2 ^ (M - 1) + 1)) S ha hθ T hunb
  by_cases hS0 : S = 0
  · subst hS0; simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]; exact variance_nonneg _ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hsum_pos : 0 < ∑ r : Fin (2 ^ (M - 1) + 1),
      (2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) ^ 2 :=
    lt_of_lt_of_le (by positivity) (sum_sq_consecSchedule_ge M)
  have hle : (S : ℝ) * ∑ r : Fin (2 ^ (M - 1) + 1),
        (2 * (consecSchedule (2 ^ (M - 1) + 1) r : ℝ) + 1) ^ 2 ≤
      10 * (S : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (sum_sq_consecSchedule_le M) hS_pos.le]
  have ha1 : 0 ≤ a * (1 - a) := (mul_pos ha.1 (sub_pos.mpr ha.2)).le
  exact (div_le_div_of_nonneg_left ha1 (mul_pos hS_pos hsum_pos) hle).trans hcr

/-- Sufficient angular regularity condition: if $0 < \theta$ and $(2m + 1)\theta < \pi / 2$, then
$\sin^2((2m+1)\theta) \in (0, 1)$. -/
theorem sin_sq_mem_Ioo_of_lt_pi_div_two {m : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : (2 * (m : ℝ) + 1) * θ < Real.pi / 2) :
    Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 ∈ Set.Ioo 0 1 := by
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have harg0 : 0 < (2 * (m : ℝ) + 1) * θ := mul_pos hm hθ0
  have hs0 : 0 < Real.sin ((2 * (m : ℝ) + 1) * θ) :=
    Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith [Real.pi_pos])
  have hc0 : 0 < Real.cos ((2 * (m : ℝ) + 1) * θ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  refine ⟨sq_pos_of_pos hs0, ?_⟩
  linarith [Real.sin_sq_add_cos_sq ((2 * (m : ℝ) + 1) * θ), sq_pos_of_pos hc0]

/-- Exact quarter-turn identity at amplitude $a = 1 / 2$ ($\theta = \pi / 4$):
for every $m \in \mathbb{N}$, $\sin^2((2m + 1)\arcsin\sqrt{1/2}) = 1 / 2 \in (0, 1)$. -/
theorem sin_sq_odd_arcsin_half (m : ℕ) :
    Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt (1 / 2))) ^ 2 = 1 / 2 := by
  have hsqrt : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
  have harc : Real.arcsin (Real.sqrt (1 / 2)) = Real.pi / 4 := by
    rw [hsqrt, ← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [harc, show (2 * (m : ℝ) + 1) * (Real.pi / 4) = Real.pi / 4 + (m : ℝ) * (Real.pi / 2) by ring]
  clear hsqrt harc
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, Real.sin_pi_div_four, div_pow]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  | succ k ih =>
    have hk : Real.pi / 4 + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        (Real.pi / 4 + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [hk, Real.sin_add_pi_div_two]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 4 + (k : ℝ) * (Real.pi / 2))]

end MLQAEFisherInformation

/-! ### Unconditional QAE Error, Normalized DFT Scaling, and Bell-State Witness -/

section UnconditionalQAEAndDFTScaling

/-- Unconditional Brassard–Høyer–Mosca–Tapp (2000) amplitude-estimation wrapper for normalized
quantum states: for any `M ≥ 1` and precision `m_star`, there exists a `(4 * M - 2)`-query
`QuantumQuery.QuantumAlgorithm Unit ℝ ℝ` estimating the subset probability
$p_S(\psi) = \sum_{x \in S} |\psi_x|^2$ of any normalized state $\psi \in \ell^2(\iota)$ within
$2\pi\sqrt{p_S(\psi)} / M + \pi^2 / M^2 + 2^{-m^*}$ with probability at least $8 / \pi^2$. -/
theorem amplitudeEstimation_normalizedState (M : ℕ) (hM : 1 ≤ M) (m_star : ℕ) :
    ∃ (A : QuantumQuery.QuantumAlgorithm Unit ℝ ℝ),
      A.numQueries = 4 * M - 2 ∧
      ∀ {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι),
        QuantumInformation.IsNormalizedState ψ → ∀ (S : Finset ι),
          let p : ℝ := ∑ x ∈ S, ‖ψ.ofLp x‖ ^ 2
          8 / Real.pi ^ 2 ≤ A.prob (fun _ ↦ p) (Metric.closedBall p
            (2 * Real.pi * Real.sqrt p / M + Real.pi ^ 2 / (M : ℝ) ^ 2 +
              (2 : ℝ) ^ (-(m_star : ℝ)))) := by
  obtain ⟨A, hnum, hprob⟩ := QuantumQuery.amplitudeEstimation_unitInterval (ι := Unit) M hM m_star
  refine ⟨A, hnum, fun {ι} _ ψ hψ S ↦ ?_⟩
  let p : ℝ := ∑ x ∈ S, ‖ψ.ofLp x‖ ^ 2
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
      _ = ‖ψ‖ ^ 2 := (EuclideanSpace.norm_sq_eq ψ).symm
      _ = 1 := by rw [(QuantumInformation.isNormalizedState_iff ψ).mp hψ, one_pow]
  have hmean : QuantumQuery.meanSum (fun _ : Unit ↦ p) = p := QuantumQuery.meanSum_const p
  simpa only [hmean] using hprob (fun _ : Unit ↦ p) (fun _ ↦ ⟨hp0, hp1⟩)

private lemma sqrt_max_sub_abs_le {x y δ η : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hxy : |y - x ^ 2| ≤ 2 * δ * x + δ ^ 2 + η) :
    |Real.sqrt (max 0 y) - x| ≤ 3 * δ + Real.sqrt η := by
  have hup : Real.sqrt (max 0 y) ≤ x + (3 * δ + Real.sqrt η) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith [Real.sqrt_nonneg η], max_le (by positivity) ?_⟩
    have hy1 : y ≤ x ^ 2 + 2 * δ * x + δ ^ 2 + η := by linarith [(abs_le.mp hxy).2]
    have hsq : (x + 3 * δ + Real.sqrt η) ^ 2 = x ^ 2 + 6 * δ * x + 9 * δ ^ 2 +
        2 * (x + 3 * δ) * Real.sqrt η + Real.sqrt η ^ 2 := by ring
    rw [Real.sq_sqrt hη] at hsq
    have h2 : 0 ≤ 2 * (x + 3 * δ) * Real.sqrt η := by positivity
    nlinarith [sq_nonneg δ]
  have hlo : x - (3 * δ + Real.sqrt η) ≤ Real.sqrt (max 0 y) := by
    by_cases hx_small : x ≤ 3 * δ + Real.sqrt η
    · linarith [Real.sqrt_nonneg (max 0 y)]
    · push Not at hx_small
      have hy_ge : x ^ 2 - (2 * δ * x + δ ^ 2 + η) ≤ max 0 y :=
        le_trans (by linarith [(abs_le.mp hxy).1]) (le_max_right 0 y)
      rw [← Real.sqrt_sq (by linarith : 0 ≤ x - (3 * δ + Real.sqrt η))]
      refine Real.sqrt_le_sqrt (le_trans ?_ hy_ge)
      have hsq : (x - (3 * δ + Real.sqrt η)) ^ 2 = x ^ 2 - 6 * δ * x - 2 * x * Real.sqrt η +
          9 * δ ^ 2 + 6 * δ * Real.sqrt η + Real.sqrt η ^ 2 := by ring
      rw [hsq, Real.sq_sqrt hη]
      have h4 : 0 ≤ 4 * δ * x - 10 * δ ^ 2 := by
        have h3 : 3 * δ ≤ x := by linarith [Real.sqrt_nonneg η]
        nlinarith [sq_nonneg δ]
      have h2x : 0 ≤ 2 * x * Real.sqrt η - 6 * δ * Real.sqrt η - 2 * η := by
        have hpos : 0 ≤ 2 * (x - 3 * δ - Real.sqrt η) * Real.sqrt η := by
          have : 0 ≤ x - 3 * δ - Real.sqrt η := by linarith
          positivity
        rw [show 2 * (x - 3 * δ - Real.sqrt η) * Real.sqrt η =
          2 * x * Real.sqrt η - 6 * δ * Real.sqrt η - 2 * Real.sqrt η ^ 2 by ring,
          Real.sq_sqrt hη] at hpos
        exact hpos
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinate amplitude root error bound from unconditional BHMT QAE:
postcomposing with $y \mapsto \sqrt{\max(0, y)}$ estimates $|\psi_k|$ within
$3\pi / M + 2^{-m^*/2}$ with probability at least $8 / \pi^2$. -/
theorem amplitudeEstimation_coord_sqrt (M : ℕ) (hM : 1 ≤ M) (m_star : ℕ) :
    ∃ (A : QuantumQuery.QuantumAlgorithm Unit ℝ ℝ),
      A.numQueries = 4 * M - 2 ∧
      ∀ {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι),
        QuantumInformation.IsNormalizedState ψ → ∀ k : ι,
          8 / Real.pi ^ 2 ≤ A.prob (fun _ ↦ ‖ψ.ofLp k‖ ^ 2)
            (Metric.closedBall ‖ψ.ofLp k‖
              (3 * Real.pi / M + (2 : ℝ) ^ (-(m_star : ℝ) / 2))) := by
  obtain ⟨A₀, hnum, hprob⟩ := amplitudeEstimation_normalizedState M hM m_star
  refine ⟨A₀.mapOutput (fun y ↦ Real.sqrt (max 0 y)), hnum, fun {ι} _ ψ hψ k ↦ ?_⟩
  rw [A₀.prob_postcomp]
  have hk := hprob ψ hψ {k}
  simp only [Finset.sum_singleton] at hk
  refine hk.trans (A₀.prob_mono _ fun y hy ↦ ?_)
  simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hy ⊢
  rw [Real.sqrt_sq (norm_nonneg _)] at hy
  have hsub := sqrt_max_sub_abs_le (norm_nonneg (ψ.ofLp k))
    (div_nonneg Real.pi_pos.le (Nat.cast_nonneg M))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m_star : ℝ)))
    (by
      rw [show 2 * (Real.pi / M) * ‖ψ.ofLp k‖ + (Real.pi / M) ^ 2 + (2 : ℝ) ^ (-(m_star : ℝ)) =
        2 * Real.pi * ‖ψ.ofLp k‖ / M + Real.pi ^ 2 / (M : ℝ) ^ 2 + (2 : ℝ) ^ (-(m_star : ℝ)) by
        ring]
      exact hy)
  have hhalf : Real.sqrt ((2 : ℝ) ^ (-(m_star : ℝ))) = (2 : ℝ) ^ (-(m_star : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [hhalf, show 3 * (Real.pi / (M : ℝ)) = 3 * Real.pi / M by ring] at hsub; exact hsub

/-- Unnormalized discrete Fourier transform coefficient
$\hat{f}_k = \sum_{j=0}^{N-1} e^{2\pi i j k / N} f_j$ of $f \in \mathbb{C}^N$. -/
noncomputable def dftCoeff {N : ℕ} (f : EuclideanSpace ℂ (Fin N)) (k : Fin N) : ℂ :=
  ∑ j : Fin N, QuantumQuery.qftPhase N j.val k.val * f.ofLp j

/-- Definitional unfolding of `dftCoeff`. -/
lemma dftCoeff_def {N : ℕ} (f : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    dftCoeff f k = ∑ j : Fin N, QuantumQuery.qftPhase N j.val k.val * f.ofLp j := by rfl

/-- Normalization identity connecting `dftCoeff f k` to the unitary `QuantumQuery.qftUnitary`
applied to the normalized state $f / \|f\|$:
$\hat{f}_k = \sqrt{N}\,\|f\|\,(\mathrm{QFT}_N(f / \|f\|))_k$ for $N \ge 1$ and $f \ne 0$. -/
theorem dftCoeff_eq_sqrt_mul_norm_mul_qftUnitary {N : ℕ} (hN : 1 ≤ N)
    {f : EuclideanSpace ℂ (Fin N)} (hf : f ≠ 0) (k : Fin N) :
    dftCoeff f k = ((Real.sqrt N * ‖f‖ : ℝ) : ℂ) *
      (QuantumQuery.qftUnitary hN ((‖f‖⁻¹ : ℂ) • f)).ofLp k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  rw [dftCoeff_def, QuantumQuery.qftUnitary_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin N, QuantumQuery.qftPhase N j.val k.val * ((‖f‖ : ℂ)⁻¹ * f.ofLp j)) =
      (‖f‖ : ℂ)⁻¹ * ∑ j : Fin N, QuantumQuery.qftPhase N j.val k.val * f.ofLp j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, Complex.ofReal_mul, ← mul_assoc, ← mul_assoc]
  have hcancel : ((Real.sqrt N : ℝ) : ℂ) * ((‖f‖ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
      ((‖f‖ : ℝ) : ℂ)⁻¹ = 1 := by
    rw [Complex.ofReal_inv]
    have hs : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN_pos).ne'
    have hn : ((‖f‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
    field_simp [hs, hn]
  rw [hcancel, one_mul]

/-- Complex component error bound: if $|\mathrm{Re}(\tilde{c} - c)| \le \varepsilon$ and
$|\mathrm{Im}(\tilde{c} - c)| \le \varepsilon$, then $\|\tilde{c} - c\| \le \sqrt{2}\,\varepsilon$.
-/
theorem norm_complex_sub_le_sqrt_two {c_tilde c : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hre : |c_tilde.re - c.re| ≤ ε) (him : |c_tilde.im - c.im| ≤ ε) :
    ‖c_tilde - c‖ ≤ Real.sqrt 2 * ε := by
  have h1 : (c_tilde.re - c.re) ^ 2 ≤ ε ^ 2 :=
    sq_le_sq' (by linarith [abs_le.mp hre]) (by linarith [abs_le.mp hre])
  have h2 : (c_tilde.im - c.im) ^ 2 ≤ ε ^ 2 :=
    sq_le_sq' (by linarith [abs_le.mp him]) (by linarith [abs_le.mp him])
  have hsq : ‖c_tilde - c‖ ^ 2 ≤ (Real.sqrt 2 * ε) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq, mul_pow,
      Real.sq_sqrt (by norm_num)]
    linarith
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hε)] at hle

/-- Hadamard-test probability error to real/imaginary expectation error: estimating
$p = (1 - x) / 2$ within $\varepsilon / 2$ yields $|(1 - 2\hat{p}) - x| \le \varepsilon$. -/
theorem abs_hadamard_recover_sub_le {p_hat x ε : ℝ} (hp : |p_hat - (1 - x) / 2| ≤ ε / 2) :
    |(1 - 2 * p_hat) - x| ≤ ε := by
  have heq : (1 - 2 * p_hat) - x = -(2 * (p_hat - (1 - x) / 2)) := by ring
  rw [heq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- Normalized DFT coefficient error scaling: if `c_k` is the normalized QFT amplitude of `f`
(so `dftCoeff f k = √N * ‖f‖ * c_k`, with `c_k = 0` when `f = 0`) and `c_tilde` approximates
both real and imaginary parts of `c_k` within `ε ≥ 0`, then rescaling by `√N * ‖f‖` gives
coefficient error at most `√2 * √N * ‖f‖ * ε`. -/
theorem dftCoeff_approx_error_le {N : ℕ} (hN : 1 ≤ N) (f : EuclideanSpace ℂ (Fin N))
    (k : Fin N) {c_tilde : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hre : |c_tilde.re - (if _ : f = 0 then (0 : ℂ)
      else (QuantumQuery.qftUnitary hN ((‖f‖⁻¹ : ℂ) • f)).ofLp k).re| ≤ ε)
    (him : |c_tilde.im - (if _ : f = 0 then (0 : ℂ)
      else (QuantumQuery.qftUnitary hN ((‖f‖⁻¹ : ℂ) • f)).ofLp k).im| ≤ ε) :
    ‖((Real.sqrt N * ‖f‖ : ℝ) : ℂ) * c_tilde - dftCoeff f k‖ ≤
      Real.sqrt 2 * Real.sqrt N * ‖f‖ * ε := by
  by_cases hf : f = 0
  · subst hf; simp [dftCoeff_def]
  · simp only [hf, ↓reduceDIte] at hre him
    rw [dftCoeff_eq_sqrt_mul_norm_mul_qftUnitary hN hf k, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg f))]
    have hc := norm_complex_sub_le_sqrt_two hε hre him
    calc Real.sqrt N * ‖f‖ * ‖c_tilde - (QuantumQuery.qftUnitary hN ((‖f‖⁻¹ : ℂ) • f)).ofLp k‖
        ≤ Real.sqrt N * ‖f‖ * (Real.sqrt 2 * ε) :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg f))
      _ = Real.sqrt 2 * Real.sqrt N * ‖f‖ * ε := by ring

/-- Suzuki et al. amplitude-sensitivity envelope $s(a) = \sqrt{a(1 - a)}$ is globally maximized at
$a = 1 / 2$ with maximum value $1 / 2$. -/
theorem bellMaxSensitivity_le (a : ℝ) :
    a * (1 - a) ≤ 1 / 4 ∧ Real.sqrt (a * (1 - a)) ≤ 1 / 2 ∧
      (a ∈ Set.Icc 0 1 → (Real.sqrt (a * (1 - a)) = 1 / 2 ↔ a = 1 / 2)) := by
  have hle : a * (1 - a) ≤ 1 / 4 := by linarith [sq_nonneg (a - 1 / 2)]
  have hhalf_sq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsle : Real.sqrt (a * (1 - a)) ≤ 1 / 2 := by
    calc Real.sqrt (a * (1 - a)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hle
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hle, hsle, fun ha ↦ ⟨fun hsq ↦ ?_, fun ha_half ↦ ?_⟩⟩
  · have hprod : a * (1 - a) = 1 / 4 := by
      have ha_nn : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
      calc a * (1 - a) = Real.sqrt (a * (1 - a)) ^ 2 := (Real.sq_sqrt ha_nn).symm
        _ = (1 / 2) ^ 2 := by rw [hsq]
        _ = 1 / 4 := by norm_num
    linarith [sq_eq_zero_iff.mp (by linarith : (a - 1 / 2) ^ 2 = 0)]
  · rw [ha_half]; exact hhalf_sq

/-- Concrete $n = 1$ Hadamard and Bell-state witness: `f = (1/√2, 1/√2)` is normalized, has exact
outcome probabilities $a = 1 / 2$ maximizing $s(a) = \sqrt{a(1-a)} = 1/2$, and satisfies the exact
MLQAE Fisher information and Cramér–Rao variance floor at $a = 1 / 2$ for every schedule. -/
theorem bellState_max_amplitude_sensitivity {K : ℕ} (sched : Fin K → ℕ) (S : ℕ) :
    let f : EuclideanSpace ℂ (Fin 2) := hadamardEquiv (EuclideanSpace.single 0 1)
    let bell : EuclideanSpace ℂ (Fin 2 × Fin 2) := bellStateOp (EuclideanSpace.single (0, 0) 1)
    QuantumInformation.IsNormalizedState f ∧
    f.ofLp 0 = 1 / (Real.sqrt 2 : ℂ) ∧ f.ofLp 1 = 1 / (Real.sqrt 2 : ℂ) ∧
    ‖f.ofLp 0‖ ^ 2 = (1 / 2 : ℝ) ∧ ‖bell.ofLp (0, 0)‖ ^ 2 = (1 / 2 : ℝ) ∧
    Real.sqrt (‖f.ofLp 0‖ ^ 2 * (1 - ‖f.ofLp 0‖ ^ 2)) = 1 / 2 ∧
    (∀ a : ℝ, Real.sqrt (a * (1 - a)) ≤ Real.sqrt (‖f.ofLp 0‖ ^ 2 * (1 - ‖f.ofLp 0‖ ^ 2))) ∧
    InformationTheory.fisherInfo
        (fun t ↦ mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt t))) (1 / 2) =
      ENNReal.ofReal (4 * (S : ℝ) * ∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) ∧
    (∀ (T : (∀ _ : Fin K, Fin S → Bool) → ℝ),
      (∀ᶠ a' in 𝓝 (1 / 2 : ℝ),
        ∫ ω, T ω ∂(mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt a'))) = a') →
      1 / (4 * (S : ℝ) * ∑ r : Fin K, (2 * (sched r : ℝ) + 1) ^ 2) ≤
        ProbabilityTheory.variance T
          (mlqaeScheduleMeasure sched S (Real.arcsin (Real.sqrt (1 / 2))))) := by
  intro f bell
  have hf_norm : QuantumInformation.IsNormalizedState f := by
    rw [QuantumInformation.isNormalizedState_iff, LinearIsometryEquiv.norm_map]; simp
  have hf0 : f.ofLp 0 = 1 / (Real.sqrt 2 : ℂ) := by
    dsimp only [f]; rw [hadamardEquiv_zero]; simp [EuclideanSpace.single]
  have hf1 : f.ofLp 1 = 1 / (Real.sqrt 2 : ℂ) := by
    dsimp only [f]; rw [hadamardEquiv_zero]; simp [EuclideanSpace.single]
  have hp0 : ‖f.ofLp 0‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hf0, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hbell0 : ‖bell.ofLp (0, 0)‖ ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [bell]; rw [bellStateOp_zero_zero]; simp [EuclideanSpace.single]
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hθ : ∀ r : Fin K,
      Real.sin ((2 * (sched r : ℝ) + 1) * Real.arcsin (Real.sqrt (1 / 2))) ^ 2 ∈ Set.Ioo 0 1 :=
    fun r ↦ by rw [sin_sq_odd_arcsin_half (sched r)]; exact hmem
  have hhalf_sq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hf_norm, hf0, hf1, hp0, hbell0, ?_, ?_, ?_, fun T hunb ↦ ?_⟩
  · rw [hp0]; exact hhalf_sq
  · intro a; rw [hp0, hhalf_sq]; exact (bellMaxSensitivity_le a).2.1
  · rw [fisherInfo_mlqaeScheduleMeasure_amplitude sched S hmem hθ]
    congr 1; norm_num; ring
  · have hcr := variance_ge_mlqaeScheduleMeasure sched S hmem hθ T hunb
    convert hcr using 1; ring

end UnconditionalQAEAndDFTScaling

end PaperLib.QuantumCircuit
