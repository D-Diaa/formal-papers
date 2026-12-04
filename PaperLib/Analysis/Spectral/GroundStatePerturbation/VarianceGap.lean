module

public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Variance–Spectral-Gap Tradeoff and Double-Commutator Bounds

For unbounded partial linear operators `O : H →ₗ.[ℂ] H` and bounded linear operators
`O : H →L[ℂ] H` on a complex Hilbert space `H`, this module defines:

- `LinearPMap.stateExpectation` and `LinearPMap.stateVariance`: expectation value
  `⟪ψ, O ψ⟫_ℂ` and variance `‖O ψ - ⟪ψ, O ψ⟫_ℂ • ψ‖ ^ 2` for `ψ ∈ O.domain`.
- `LinearPMap.clmStateExpectation` and `LinearPMap.clmStateVariance`: expectation value and
  variance for bounded operators `O : H →L[ℂ] H` and arbitrary `ψ : H`.

## Main results

- `LinearPMap.stateVariance_nonneg`, `LinearPMap.stateVariance_eq_sub_norm_sq`, and
  `LinearPMap.re_stateExpectation_of_isFormalAdjoint`.
- `LinearPMap.variance_mul_gap_le_doubleCommutator`: for a self-adjoint Hamiltonian
  `H : H_sp →ₗ.[ℂ] H_sp` with simple ground state `Ω` at energy `e₀` and spectral gap `Δ > 0`,
  and a formally symmetric observable `O : H_sp →ₗ.[ℂ] H_sp` preserving the relevant operator
  domains, the ground-state double commutator `[O, [H, O]] Ω = 2 O H O Ω - H O² Ω - O² H Ω`
  satisfies
  1. `⟪Ω, [O, [H, O]] Ω⟫_ℂ = 2 * ⟪φ, (H - e₀) φ⟫_ℂ` where `φ = O Ω - ⟨O⟩_Ω Ω`,
  2. `stateVariance O Ω * Δ ≤ (1 / 2) * (⟪Ω, [O, [H, O]] Ω⟫_ℂ).re`,
  3. `stateVariance O Ω * Δ ≤ (1 / 2) * ‖⟪Ω, [O, [H, O]] Ω⟫_ℂ‖`.
- `LinearPMap.clm_variance_mul_gap_le_doubleCommutator`: bounded-operator corollary for
  self-adjoint `O : H_sp →L[ℂ] H_sp`.
- `LinearPMap.IsSimpleGroundState.variance_mul_gap_le_doubleCommutator`: version stated directly
  in terms of `H.IsSimpleGroundState Ω`.
- Concrete zero-axiom witnesses on `EuclideanSpace ℂ (Fin 2)` for `H = diag(0, Δ)` (`Δ > 0`),
  including exact equality `1 * Δ = (1 / 2) * (2 * Δ)` for `O = Pauli X` and zero variance for
  `O = id`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section VarianceDefinitions

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Quantum expectation value `⟪ψ, O ψ⟫_ℂ` of a partial linear operator `O : H →ₗ.[ℂ] H`
in a state `ψ : O.domain`. -/
def stateExpectation (O : H →ₗ.[ℂ] H) (ψ : O.domain) : ℂ :=
  ⟪(ψ : H), O ψ⟫_ℂ

/-- Unapplied definitional equation for `LinearPMap.stateExpectation`. -/
theorem stateExpectation_def (O : H →ₗ.[ℂ] H) :
    stateExpectation O = fun ψ : O.domain ↦ ⟪(ψ : H), O ψ⟫_ℂ :=
  (rfl)

/-- Pointwise evaluation of `LinearPMap.stateExpectation`. -/
@[simp]
theorem stateExpectation_apply (O : H →ₗ.[ℂ] H) (ψ : O.domain) :
    stateExpectation O ψ = ⟪(ψ : H), O ψ⟫_ℂ :=
  (rfl)

/-- Quantum variance `‖O ψ - ⟪ψ, O ψ⟫_ℂ • ψ‖ ^ 2` of a partial linear operator `O : H →ₗ.[ℂ] H`
in a state `ψ : O.domain`. -/
def stateVariance (O : H →ₗ.[ℂ] H) (ψ : O.domain) : ℝ :=
  ‖O ψ - stateExpectation O ψ • (ψ : H)‖ ^ 2

/-- Unapplied definitional equation for `LinearPMap.stateVariance`. -/
theorem stateVariance_def (O : H →ₗ.[ℂ] H) :
    stateVariance O = fun ψ : O.domain ↦ ‖O ψ - stateExpectation O ψ • (ψ : H)‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `LinearPMap.stateVariance`. -/
@[simp]
theorem stateVariance_apply (O : H →ₗ.[ℂ] H) (ψ : O.domain) :
    stateVariance O ψ = ‖O ψ - stateExpectation O ψ • (ψ : H)‖ ^ 2 :=
  (rfl)

/-- Quantum expectation value `⟪ψ, O ψ⟫_ℂ` of a bounded operator `O : H →L[ℂ] H`
in a state `ψ : H`. -/
def clmStateExpectation (O : H →L[ℂ] H) (ψ : H) : ℂ :=
  ⟪ψ, O ψ⟫_ℂ

/-- Unapplied definitional equation for `LinearPMap.clmStateExpectation`. -/
theorem clmStateExpectation_def (O : H →L[ℂ] H) :
    clmStateExpectation O = fun ψ ↦ ⟪ψ, O ψ⟫_ℂ :=
  (rfl)

/-- Pointwise evaluation of `LinearPMap.clmStateExpectation`. -/
@[simp]
theorem clmStateExpectation_apply (O : H →L[ℂ] H) (ψ : H) :
    clmStateExpectation O ψ = ⟪ψ, O ψ⟫_ℂ :=
  (rfl)

/-- Quantum variance `‖O ψ - ⟪ψ, O ψ⟫_ℂ • ψ‖ ^ 2` of a bounded operator `O : H →L[ℂ] H`
in a state `ψ : H`. -/
def clmStateVariance (O : H →L[ℂ] H) (ψ : H) : ℝ :=
  ‖O ψ - clmStateExpectation O ψ • ψ‖ ^ 2

/-- Unapplied definitional equation for `LinearPMap.clmStateVariance`. -/
theorem clmStateVariance_def (O : H →L[ℂ] H) :
    clmStateVariance O = fun ψ ↦ ‖O ψ - clmStateExpectation O ψ • ψ‖ ^ 2 :=
  (rfl)

/-- Pointwise evaluation of `LinearPMap.clmStateVariance`. -/
@[simp]
theorem clmStateVariance_apply (O : H →L[ℂ] H) (ψ : H) :
    clmStateVariance O ψ = ‖O ψ - clmStateExpectation O ψ • ψ‖ ^ 2 :=
  (rfl)

/-- The quantum variance of a partial linear operator is nonnegative. -/
theorem stateVariance_nonneg (O : H →ₗ.[ℂ] H) (ψ : O.domain) :
    0 ≤ stateVariance O ψ :=
  sq_nonneg _

/-- The quantum variance of a bounded linear operator is nonnegative. -/
theorem clmStateVariance_nonneg (O : H →L[ℂ] H) (ψ : H) :
    0 ≤ clmStateVariance O ψ :=
  sq_nonneg _

/-- On a unit vector `‖ψ‖ = 1`, `stateVariance O ψ = ‖O ψ‖ ^ 2 - ‖stateExpectation O ψ‖ ^ 2`. -/
theorem stateVariance_eq_sub_norm_sq {O : H →ₗ.[ℂ] H} {ψ : O.domain}
    (hψ : ‖(ψ : H)‖ = 1) :
    stateVariance O ψ = ‖O ψ‖ ^ 2 - ‖stateExpectation O ψ‖ ^ 2 := by
  rw [stateVariance_apply, @norm_sub_sq ℂ, stateExpectation_apply, inner_smul_right,
    ← inner_conj_symm (ψ : H) (O ψ), RCLike.conj_mul, norm_smul, norm_conj, hψ, mul_one]
  norm_cast
  ring

/-- On a unit vector `‖ψ‖ = 1`,
`clmStateVariance O ψ = ‖O ψ‖ ^ 2 - ‖clmStateExpectation O ψ‖ ^ 2`. -/
theorem clmStateVariance_eq_sub_norm_sq {O : H →L[ℂ] H} {ψ : H}
    (hψ : ‖ψ‖ = 1) :
    clmStateVariance O ψ = ‖O ψ‖ ^ 2 - ‖clmStateExpectation O ψ‖ ^ 2 := by
  rw [clmStateVariance_apply, @norm_sub_sq ℂ, clmStateExpectation_apply, inner_smul_right,
    ← inner_conj_symm ψ (O ψ), RCLike.conj_mul, norm_smul, norm_conj, hψ, mul_one]
  norm_cast
  ring

/-- For a formally symmetric operator `O`, `stateExpectation O ψ` has zero imaginary part. -/
theorem im_stateExpectation_of_isFormalAdjoint {O : H →ₗ.[ℂ] H}
    (hO : O.IsFormalAdjoint O) (ψ : O.domain) :
    (stateExpectation O ψ).im = 0 :=
  hO.im_inner_self_apply ψ

/-- For a formally symmetric operator `O`, `stateExpectation O ψ` is real:
`((stateExpectation O ψ).re : ℂ) = stateExpectation O ψ`. -/
theorem re_stateExpectation_of_isFormalAdjoint {O : H →ₗ.[ℂ] H}
    (hO : O.IsFormalAdjoint O) (ψ : O.domain) :
    ((stateExpectation O ψ).re : ℂ) = stateExpectation O ψ :=
  Complex.ext rfl (im_stateExpectation_of_isFormalAdjoint hO ψ).symm

/-- For a self-adjoint bounded operator `O`, `clmStateExpectation O ψ` is real:
`((clmStateExpectation O ψ).re : ℂ) = clmStateExpectation O ψ`. -/
theorem re_clmStateExpectation_of_isSelfAdjoint [CompleteSpace H] {O : H →L[ℂ] H}
    (hO : IsSelfAdjoint O) (ψ : H) :
    ((clmStateExpectation O ψ).re : ℂ) = clmStateExpectation O ψ :=
  Complex.conj_eq_iff_re.mp (by simpa [clmStateExpectation_apply] using hO.isSymmetric ψ ψ)

end VarianceDefinitions

section SpectralGapVariance

universe u

variable {H_sp : Type u} [NormedAddCommGroup H_sp] [InnerProductSpace ℂ H_sp] [CompleteSpace H_sp]

omit [CompleteSpace H_sp] in
/-- If `H Ω = e₀ • (Ω : H_sp)` and `(Ω : H_sp) ∈ O.domain`, then `(H Ω : H_sp) ∈ O.domain`. -/
theorem mem_domain_of_apply_eq_smul {H O : H_sp →ₗ.[ℂ] H_sp} {Ω : H.domain} {e₀ : ℂ}
    (hΩ_eig : H Ω = e₀ • (Ω : H_sp)) (hΩO : (Ω : H_sp) ∈ O.domain) :
    (H Ω : H_sp) ∈ O.domain :=
  hΩ_eig ▸ O.domain.smul_mem e₀ hΩO

omit [CompleteSpace H_sp] in
/-- If `H Ω = e₀ • (Ω : H_sp)` and `(Ω : H_sp), O ⟨Ω, hΩO⟩ ∈ O.domain`, then
`O (H Ω) ∈ O.domain`. -/
theorem apply_mem_domain_of_apply_eq_smul {H O : H_sp →ₗ.[ℂ] H_sp} {Ω : H.domain} {e₀ : ℂ}
    (hΩ_eig : H Ω = e₀ • (Ω : H_sp)) (hΩO : (Ω : H_sp) ∈ O.domain)
    (hOΩO : O ⟨Ω, hΩO⟩ ∈ O.domain) :
    O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩ ∈ O.domain := by
  have hsub : (⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩ : O.domain) =
      e₀ • ⟨Ω, hΩO⟩ := Subtype.ext hΩ_eig
  rw [hsub, O.map_smul]
  exact O.domain.smul_mem e₀ hOΩO

/-- **Spectral-gap variance tradeoff (unbounded operators).**
Let `H : H_sp →ₗ.[ℂ] H_sp` be self-adjoint with a simple unit ground state `Ω` at eigenvalue `e₀`
and spectral gap `Δ > 0` above `e₀`, and let `O : H_sp →ₗ.[ℂ] H_sp` be formally symmetric with the
iterated domain memberships `hΩO, hOΩH, hHOΩO, hOΩO, hO2ΩH`. For the double-commutator vector
`doubleComm = [O, [H, O]] Ω = 2 O(H(O Ω)) - H(O² Ω) - O²(H Ω)` and fluctuation vector
`φ = O Ω - stateExpectation O Ω • Ω`:
1. `⟪Ω, doubleComm⟫_ℂ = 2 * ⟪φ, (H - e₀) φ⟫_ℂ`,
2. `stateVariance O Ω * Δ ≤ (1 / 2) * (⟪Ω, doubleComm⟫_ℂ).re`,
3. `stateVariance O Ω * Δ ≤ (1 / 2) * ‖⟪Ω, doubleComm⟫_ℂ‖`. -/
theorem variance_mul_gap_le_doubleCommutator
    {H : H_sp →ₗ.[ℂ] H_sp} (hH : IsSelfAdjoint H)
    (Ω : H.domain) (hΩ_norm : ‖(Ω : H_sp)‖ = 1) {e₀ Δ : ℝ}
    (hΩ_eig : H Ω = (e₀ : ℂ) • (Ω : H_sp))
    (hSimple : ∀ x : H_sp,
      (H.spectralPVM hH).proj {e₀} (measurableSet_singleton e₀) x =
        ⟪(Ω : H_sp), x⟫_ℂ • (Ω : H_sp))
    (hΔ : 0 < Δ) (hgap : H.HasSpectralGapAt hH e₀ Δ)
    {O : H_sp →ₗ.[ℂ] H_sp} (hO : O.IsFormalAdjoint O)
    (hΩO : (Ω : H_sp) ∈ O.domain)
    (hOΩH : O ⟨Ω, hΩO⟩ ∈ H.domain)
    (hHOΩO : H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ ∈ O.domain)
    (hOΩO : O ⟨Ω, hΩO⟩ ∈ O.domain)
    (hO2ΩH : O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩ ∈ H.domain) :
    let doubleComm : H_sp :=
      (2 : ℂ) • O ⟨H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩, hHOΩO⟩ -
        H ⟨O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩, hO2ΩH⟩ -
        O ⟨O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩,
          apply_mem_domain_of_apply_eq_smul hΩ_eig hΩO hOΩO⟩
    let φ : H_sp := O ⟨Ω, hΩO⟩ - stateExpectation O ⟨Ω, hΩO⟩ • (Ω : H_sp)
    let hφ : φ ∈ H.domain :=
      H.domain.sub_mem hOΩH (H.domain.smul_mem (stateExpectation O ⟨Ω, hΩO⟩) Ω.2)
    ⟪(Ω : H_sp), doubleComm⟫_ℂ =
        2 * ⟪φ, H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ⟫_ℂ ∧
      stateVariance O ⟨Ω, hΩO⟩ * Δ ≤ (1 / 2 : ℝ) * (⟪(Ω : H_sp), doubleComm⟫_ℂ).re ∧
      stateVariance O ⟨Ω, hΩO⟩ * Δ ≤ (1 / 2 : ℝ) * ‖⟪(Ω : H_sp), doubleComm⟫_ℂ‖ := by
  intro doubleComm φ hφ
  set μ : ℂ := stateExpectation O ⟨Ω, hΩO⟩
  have hH_sym := hH.isFormalAdjoint
  have hterm1 : ⟪(Ω : H_sp), O ⟨H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩, hHOΩO⟩⟫_ℂ =
      ⟪O ⟨Ω, hΩO⟩, H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩⟫_ℂ :=
    (hO ⟨Ω, hΩO⟩ ⟨H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩, hHOΩO⟩).symm
  have hterm2 : ⟪(Ω : H_sp), H ⟨O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩, hO2ΩH⟩⟫_ℂ =
      (e₀ : ℂ) * ⟪O ⟨Ω, hΩO⟩, O ⟨Ω, hΩO⟩⟫_ℂ := by
    rw [← hH_sym Ω ⟨O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩, hO2ΩH⟩, hΩ_eig, inner_smul_left,
      Complex.conj_ofReal, ← hO ⟨Ω, hΩO⟩ ⟨O ⟨Ω, hΩO⟩, hOΩO⟩]
  have hO2HΩ : O ⟨O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩,
      apply_mem_domain_of_apply_eq_smul hΩ_eig hΩO hOΩO⟩ =
      (e₀ : ℂ) • O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩ := by
    have h1 : O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩ =
        (e₀ : ℂ) • O ⟨Ω, hΩO⟩ := by
      have hsub : (⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩ : O.domain) =
          (e₀ : ℂ) • ⟨Ω, hΩO⟩ := Subtype.ext hΩ_eig
      rw [hsub, O.map_smul]
    have h2 : (⟨O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩,
        apply_mem_domain_of_apply_eq_smul hΩ_eig hΩO hOΩO⟩ : O.domain) =
        (e₀ : ℂ) • ⟨O ⟨Ω, hΩO⟩, hOΩO⟩ := Subtype.ext h1
    rw [h2, O.map_smul]
  have hterm3 : ⟪(Ω : H_sp),
      O ⟨O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ_eig hΩO⟩,
        apply_mem_domain_of_apply_eq_smul hΩ_eig hΩO hOΩO⟩⟫_ℂ =
      (e₀ : ℂ) * ⟪O ⟨Ω, hΩO⟩, O ⟨Ω, hΩO⟩⟫_ℂ := by
    rw [hO2HΩ, inner_smul_right, ← hO ⟨Ω, hΩO⟩ ⟨O ⟨Ω, hΩO⟩, hOΩO⟩]
  have hdouble_eq : ⟪(Ω : H_sp), doubleComm⟫_ℂ =
      2 * (⟪O ⟨Ω, hΩO⟩, H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩⟫_ℂ -
        (e₀ : ℂ) * ⟪O ⟨Ω, hΩO⟩, O ⟨Ω, hΩO⟩⟫_ℂ) := by
    simp only [doubleComm, inner_sub_right, inner_smul_right, hterm1, hterm2, hterm3]
    ring
  have hHφ : H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ =
      H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ - (e₀ : ℂ) • O ⟨Ω, hΩO⟩ := by
    have hsub : (⟨φ, hφ⟩ : H.domain) = ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ - μ • Ω := Subtype.ext rfl
    rw [hsub, H.map_sub, H.map_smul, hΩ_eig]
    simp only [φ, μ, smul_sub, smul_smul, mul_comm (e₀ : ℂ)]
    abel
  have horth_Ω : ⟪(Ω : H_sp), H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ - (e₀ : ℂ) • O ⟨Ω, hΩO⟩⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, ← hH_sym Ω ⟨O ⟨Ω, hΩO⟩, hOΩH⟩,
      hΩ_eig, inner_smul_left, Complex.conj_ofReal, sub_self]
  have hfluct_eq : ⟪φ, H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ⟫_ℂ =
      ⟪O ⟨Ω, hΩO⟩, H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩⟫_ℂ -
        (e₀ : ℂ) * ⟪O ⟨Ω, hΩO⟩, O ⟨Ω, hΩO⟩⟫_ℂ := by
    rw [hHφ]
    change ⟪O ⟨Ω, hΩO⟩ - μ • (Ω : H_sp),
      H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ - (e₀ : ℂ) • O ⟨Ω, hΩO⟩⟫_ℂ = _
    rw [inner_sub_left, inner_smul_left, horth_Ω, mul_zero, sub_zero,
      inner_sub_right, inner_smul_right]
  have hid1 : ⟪(Ω : H_sp), doubleComm⟫_ℂ = 2 * ⟪φ, H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ⟫_ℂ :=
    hdouble_eq.trans (congrArg (2 * ·) hfluct_eq.symm)
  have hproj_φ :
      (H.spectralPVM hH).proj {e₀} (measurableSet_singleton e₀) φ = 0 := by
    rw [hSimple φ]
    have hinner0 : ⟪(Ω : H_sp), φ⟫_ℂ = 0 := by
      simp [φ, inner_self_eq_norm_sq_to_K, hΩ_norm]
    simp [hinner0]
  have hray := (hasSpectralGapAt_iff_rayleigh hH hΔ).mp hgap |>.2 ⟨φ, hφ⟩ hproj_φ
  have hre_fluct : (e₀ + Δ) * ‖φ‖ ^ 2 ≤ (⟪φ, H ⟨φ, hφ⟩⟫_ℂ).re := hray
  have hre_shift : stateVariance O ⟨Ω, hΩO⟩ * Δ ≤
      (⟪φ, H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ⟫_ℂ).re := by
    have hvar : stateVariance O ⟨Ω, hΩO⟩ = ‖φ‖ ^ 2 := rfl
    have hnorm_sq : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
      rw [← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner]
    rw [hvar, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hnorm_sq]
    linarith
  have hre_bound : stateVariance O ⟨Ω, hΩO⟩ * Δ ≤
      (1 / 2 : ℝ) * (⟪(Ω : H_sp), doubleComm⟫_ℂ).re := by
    rw [hid1, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul]
    linarith
  have hnorm_bound : stateVariance O ⟨Ω, hΩO⟩ * Δ ≤
      (1 / 2 : ℝ) * ‖⟪(Ω : H_sp), doubleComm⟫_ℂ‖ :=
    hre_bound.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))
  exact ⟨hid1, hre_bound, hnorm_bound⟩

/-- **Spectral-gap variance tradeoff (bounded observable corollary).**
For a self-adjoint bounded observable `O : H_sp →L[ℂ] H_sp` satisfying
`O (Ω : H_sp) ∈ H.domain` and `O (O (Ω : H_sp)) ∈ H.domain`:
1. `⟪Ω, (2 • O(H(O Ω)) - H(O² Ω) - O²(H Ω))⟫_ℂ = 2 * ⟪φ, (H - e₀) φ⟫_ℂ`,
2. `clmStateVariance O Ω * Δ ≤ (1 / 2) * (⟪Ω, 2 • O(H(O Ω)) - H(O² Ω) - O²(H Ω)⟫_ℂ).re`,
3. `clmStateVariance O Ω * Δ ≤ (1 / 2) * ‖⟪Ω, 2 • O(H(O Ω)) - H(O² Ω) - O²(H Ω)⟫_ℂ‖`. -/
theorem clm_variance_mul_gap_le_doubleCommutator
    {H : H_sp →ₗ.[ℂ] H_sp} (hH : IsSelfAdjoint H)
    (Ω : H.domain) (hΩ_norm : ‖(Ω : H_sp)‖ = 1) {e₀ Δ : ℝ}
    (hΩ_eig : H Ω = (e₀ : ℂ) • (Ω : H_sp))
    (hSimple : ∀ x : H_sp,
      (H.spectralPVM hH).proj {e₀} (measurableSet_singleton e₀) x =
        ⟪(Ω : H_sp), x⟫_ℂ • (Ω : H_sp))
    (hΔ : 0 < Δ) (hgap : H.HasSpectralGapAt hH e₀ Δ)
    {O : H_sp →L[ℂ] H_sp} (hO : IsSelfAdjoint O)
    (hOΩH : O (Ω : H_sp) ∈ H.domain)
    (hO2ΩH : O (O (Ω : H_sp)) ∈ H.domain) :
    let doubleComm : H_sp :=
      (2 : ℂ) • O (H ⟨O (Ω : H_sp), hOΩH⟩) -
        H ⟨O (O (Ω : H_sp)), hO2ΩH⟩ - O (O (H Ω))
    let φ : H_sp := O (Ω : H_sp) - clmStateExpectation O (Ω : H_sp) • (Ω : H_sp)
    let hφ : φ ∈ H.domain :=
      H.domain.sub_mem hOΩH (H.domain.smul_mem (clmStateExpectation O (Ω : H_sp)) Ω.2)
    ⟪(Ω : H_sp), doubleComm⟫_ℂ =
        2 * ⟪φ, H ⟨φ, hφ⟩ - (e₀ : ℂ) • φ⟫_ℂ ∧
      clmStateVariance O (Ω : H_sp) * Δ ≤
        (1 / 2 : ℝ) * (⟪(Ω : H_sp), doubleComm⟫_ℂ).re ∧
      clmStateVariance O (Ω : H_sp) * Δ ≤
        (1 / 2 : ℝ) * ‖⟪(Ω : H_sp), doubleComm⟫_ℂ‖ := by
  let O_pmap : H_sp →ₗ.[ℂ] H_sp := (O : H_sp →ₗ[ℂ] H_sp).toPMap ⊤
  have hO_fa : O_pmap.IsFormalAdjoint O_pmap := fun x y ↦ by
    change ⟪O (x : H_sp), (y : H_sp)⟫_ℂ = ⟪(x : H_sp), O (y : H_sp)⟫_ℂ
    exact hO.isSymmetric (x : H_sp) (y : H_sp)
  have hΩO : (Ω : H_sp) ∈ O_pmap.domain := Submodule.mem_top
  have hOΩO : O_pmap ⟨Ω, hΩO⟩ ∈ O_pmap.domain := Submodule.mem_top
  have hHOΩO : H ⟨O_pmap ⟨Ω, hΩO⟩, hOΩH⟩ ∈ O_pmap.domain := Submodule.mem_top
  exact variance_mul_gap_le_doubleCommutator hH Ω hΩ_norm hΩ_eig hSimple hΔ hgap
    hO_fa hΩO hOΩH hHOΩO hOΩO hO2ΩH

/-- **Spectral-gap variance tradeoff for `LinearPMap.IsSimpleGroundState`.**
Direct formulation taking `hΩ : H.IsSimpleGroundState Ω` and
`hgap : H.HasSpectralGapAt hH H.groundEnergy Δ`. -/
theorem IsSimpleGroundState.variance_mul_gap_le_doubleCommutator
    {H : H_sp →ₗ.[ℂ] H_sp} (hH : IsSelfAdjoint H)
    {Ω : H.domain} (hΩ : H.IsSimpleGroundState Ω)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : H.HasSpectralGapAt hH H.groundEnergy Δ)
    {O : H_sp →ₗ.[ℂ] H_sp} (hO : O.IsFormalAdjoint O)
    (hΩO : (Ω : H_sp) ∈ O.domain)
    (hOΩH : O ⟨Ω, hΩO⟩ ∈ H.domain)
    (hHOΩO : H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩ ∈ O.domain)
    (hOΩO : O ⟨Ω, hΩO⟩ ∈ O.domain)
    (hO2ΩH : O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩ ∈ H.domain) :
    let doubleComm : H_sp :=
      (2 : ℂ) • O ⟨H ⟨O ⟨Ω, hΩO⟩, hOΩH⟩, hHOΩO⟩ -
        H ⟨O ⟨O ⟨Ω, hΩO⟩, hOΩO⟩, hO2ΩH⟩ -
        O ⟨O ⟨(H Ω : H_sp), mem_domain_of_apply_eq_smul hΩ.apply_eq hΩO⟩,
          apply_mem_domain_of_apply_eq_smul hΩ.apply_eq hΩO hOΩO⟩
    let φ : H_sp := O ⟨Ω, hΩO⟩ - stateExpectation O ⟨Ω, hΩO⟩ • (Ω : H_sp)
    let hφ : φ ∈ H.domain :=
      H.domain.sub_mem hOΩH (H.domain.smul_mem (stateExpectation O ⟨Ω, hΩO⟩) Ω.2)
    ⟪(Ω : H_sp), doubleComm⟫_ℂ =
        2 * ⟪φ, H ⟨φ, hφ⟩ - (H.groundEnergy : ℂ) • φ⟫_ℂ ∧
      stateVariance O ⟨Ω, hΩO⟩ * Δ ≤ (1 / 2 : ℝ) * (⟪(Ω : H_sp), doubleComm⟫_ℂ).re ∧
      stateVariance O ⟨Ω, hΩO⟩ * Δ ≤ (1 / 2 : ℝ) * ‖⟪(Ω : H_sp), doubleComm⟫_ℂ‖ := by
  obtain ⟨hΩ_norm, hSimple⟩ := (isSimpleGroundState_iff_proj_singleton hH Ω).mp hΩ
  exact LinearPMap.variance_mul_gap_le_doubleCommutator hH Ω hΩ_norm hΩ.apply_eq
    hSimple hΔ hgap hO hΩO hOΩH hHOΩO hOΩO hO2ΩH

end SpectralGapVariance

section Witnesses

/-- **Exact-equality witness on `EuclideanSpace ℂ (Fin 2)`.**
For `H = diag(0, Δ)` (`Δ > 0`), ground state `Ω = e₀`, and `O = Pauli X` (`|e₀⟩⟨e₁| + |e₁⟩⟨e₀|`):
- `H` is self-adjoint with simple ground state `e₀` at `e₀_val = 0` and spectral gap `Δ`;
- `clmStateExpectation O e₀ = 0` and `clmStateVariance O e₀ = 1`;
- `doubleComm = (2 * Δ : ℂ) • e₀`, attaining exact equality
  `clmStateVariance O e₀ * Δ = (1 / 2) * (⟪e₀, doubleComm⟫_ℂ).re = Δ`. -/
theorem exists_pauliX_variance_gap_equality_witness {Δ : ℝ} (hΔ : 0 < Δ) :
    let E := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let H₀ : E →L[ℂ] E := (Δ : ℂ) • InnerProductSpace.rankOne ℂ (e 1) (e 1)
    let H : E →ₗ.[ℂ] E := (H₀ : E →ₗ[ℂ] E).toPMap ⊤
    let O : E →L[ℂ] E :=
      InnerProductSpace.rankOne ℂ (e 0) (e 1) + InnerProductSpace.rankOne ℂ (e 1) (e 0)
    ∃ (hH : IsSelfAdjoint H) (Ω : H.domain),
      (Ω : E) = e 0 ∧ ‖(Ω : E)‖ = 1 ∧ H Ω = (0 : ℝ) • (Ω : E) ∧
      H.HasSpectralGapAt hH 0 Δ ∧ IsSelfAdjoint O ∧
      clmStateExpectation O (Ω : E) = 0 ∧
      clmStateVariance O (Ω : E) = 1 ∧
      let doubleComm : E :=
        (2 : ℂ) • O (H ⟨O (Ω : E), Submodule.mem_top⟩) -
          H ⟨O (O (Ω : E)), Submodule.mem_top⟩ - O (O (H Ω))
      ⟪(Ω : E), doubleComm⟫_ℂ = (2 * Δ : ℂ) ∧
      clmStateVariance O (Ω : E) * Δ =
        (1 / 2 : ℝ) * (⟪(Ω : E), doubleComm⟫_ℂ).re := by
  intro E e H₀ H O
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e 1, e 0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  have hH₀_sa : IsSelfAdjoint H₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [H₀, _root_.smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [inner_conj_symm y (e 1)]
    ring
  have hH : IsSelfAdjoint H := LinearPMap.isSelfAdjoint_toPMap_top hH₀_sa
  have hO_sa : IsSelfAdjoint O := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [O, _root_.add_apply, InnerProductSpace.rankOne_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    rw [inner_conj_symm y (e 0), inner_conj_symm y (e 1)]
    ring
  have hH₀_e0 : H₀ (e 0) = 0 := by
    simp [H₀, InnerProductSpace.rankOne_apply, he10]
  have hH₀_e1 : H₀ (e 1) = (Δ : ℂ) • e 1 := by
    simp [H₀, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he1]
  have hO_e0 : O (e 0) = e 1 := by
    simp [O, InnerProductSpace.rankOne_apply, he10, inner_self_eq_norm_sq_to_K, he0]
  have hO_e1 : O (e 1) = e 0 := by
    simp [O, InnerProductSpace.rankOne_apply, he01, inner_self_eq_norm_sq_to_K, he1]
  let Ω : H.domain := ⟨e 0, Submodule.mem_top⟩
  have hΩ_eig : H Ω = ((0 : ℝ) : ℂ) • (Ω : E) := by
    simp [H, Ω, hH₀_e0]
  have hSimple : ∀ x : E,
      (H.spectralPVM hH).proj {0} (measurableSet_singleton 0) x =
        ⟪(Ω : E), x⟫_ℂ • (Ω : E) := by
    set P₀ := (H.spectralPVM hH).proj {0} (measurableSet_singleton 0)
    have hP₀_e0 : P₀ (e 0) = e 0 :=
      (spectralPVM_proj_singleton_eq_self_iff hH 0 (e 0)).mpr
        ⟨Submodule.mem_top, by simpa [Ω] using hΩ_eig⟩
    have hP₀_e1 : P₀ (e 1) = 0 := by
      obtain ⟨hdom, hTP⟩ :=
        (spectralPVM_proj_singleton_eq_self_iff hH 0 (P₀ (e 1))).mp
          ((H.spectralPVM hH).proj_apply_proj _ _ (e 1))
      have hrepr := (e.sum_repr' (P₀ (e 1))).symm
      rw [Fin.sum_univ_two] at hrepr
      have hc0 : ⟪e 0, P₀ (e 1)⟫_ℂ = 0 := by
        have hsym :=
          ((H.spectralPVM hH).isSelfAdjoint_proj {0} (measurableSet_singleton 0)).isSymmetric
            (e 0) (e 1)
        change ⟪P₀ (e 0), e 1⟫_ℂ = ⟪e 0, P₀ (e 1)⟫_ℂ at hsym
        rw [← hsym, hP₀_e0, he01]
      have hHP : H ⟨P₀ (e 1), hdom⟩ = (Δ : ℂ) • (⟪e 1, P₀ (e 1)⟫_ℂ • e 1) := by
        calc
          H ⟨P₀ (e 1), hdom⟩ = H₀ (P₀ (e 1)) := rfl
          _ = H₀ (⟪e 0, P₀ (e 1)⟫_ℂ • e 0 + ⟪e 1, P₀ (e 1)⟫_ℂ • e 1) := congrArg H₀ hrepr
          _ = (Δ : ℂ) • (⟪e 1, P₀ (e 1)⟫_ℂ • e 1) := by
            simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
              hH₀_e0, hH₀_e1, smul_zero, zero_add]
            rw [smul_comm]
      rw [Complex.ofReal_zero, zero_smul] at hTP
      rw [hHP] at hTP
      have hmul0 : ((Δ : ℂ) * ⟪e 1, P₀ (e 1)⟫_ℂ) • e 1 = 0 := by
        simpa [smul_smul] using hTP
      have hc1 : ⟪e 1, P₀ (e 1)⟫_ℂ = 0 := by
        rcases smul_eq_zero.mp hmul0 with hmul | he1_zero
        · exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hΔ.ne')
        · exact False.elim (e.orthonormal.ne_zero 1 he1_zero)
      rw [hrepr, hc0, hc1, zero_smul, zero_smul, add_zero]
    intro x
    have hx := (e.sum_repr' x).symm
    rw [Fin.sum_univ_two] at hx
    calc
      P₀ x = P₀ (⟪e 0, x⟫_ℂ • e 0 + ⟪e 1, x⟫_ℂ • e 1) := congrArg P₀ hx
      _ = ⟪(Ω : E), x⟫_ℂ • (Ω : E) := by simp [Ω, hP₀_e0, hP₀_e1]
  have hlb : H.HasLowerBound 0 := by
    intro u
    have hu := (e.sum_repr' (u : E)).symm
    rw [Fin.sum_univ_two] at hu
    have hinner :
        ⟪(u : E), H u⟫_ℂ = (Δ : ℂ) * (⟪e 1, (u : E)⟫_ℂ * starRingEnd ℂ ⟪e 1, (u : E)⟫_ℂ) := by
      change ⟪(u : E), H₀ (u : E)⟫_ℂ = _
      conv_lhs => rw [hu]
      simp [hH₀_e0, hH₀_e1, he01, inner_self_eq_norm_sq_to_K, he1]
      ring
    rw [RCLike.re_to_complex, hinner, Complex.mul_conj, Complex.re_ofReal_mul]
    simpa using mul_nonneg hΔ.le (Complex.normSq_nonneg _)
  have hgap : H.HasSpectralGapAt hH 0 Δ := by
    rw [hasSpectralGapAt_iff_rayleigh hH hΔ]
    refine ⟨hlb, fun u hu0 ↦ ?_⟩
    rw [hSimple (u : E)] at hu0
    have hc0 : ⟪e 0, (u : E)⟫_ℂ = 0 := (smul_eq_zero.mp hu0).resolve_right (e.orthonormal.ne_zero 0)
    have hu := (e.sum_repr' (u : E)).symm
    rw [Fin.sum_univ_two, hc0, zero_smul, zero_add] at hu
    have hnorm_u : ‖(u : E)‖ ^ 2 = Complex.normSq ⟪e 1, (u : E)⟫_ℂ := by
      conv_lhs => rw [hu]
      rw [norm_smul, he1, mul_one, Complex.sq_norm]
    have hinner :
        ⟪(u : E), H u⟫_ℂ = (Δ : ℂ) * (⟪e 1, (u : E)⟫_ℂ * starRingEnd ℂ ⟪e 1, (u : E)⟫_ℂ) := by
      change ⟪(u : E), H₀ (u : E)⟫_ℂ = _
      conv_lhs => rw [hu]
      simp [hH₀_e1, inner_self_eq_norm_sq_to_K, he1]
      ring
    have hre_inner : (⟪(u : E), H u⟫_ℂ).re = Δ * Complex.normSq ⟪e 1, (u : E)⟫_ℂ := by
      rw [hinner, Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hre_inner, hnorm_u, zero_add]
  have hexp : clmStateExpectation O (Ω : E) = 0 := by
    simp [Ω, hO_e0, he01]
  have hvar : clmStateVariance O (Ω : E) = 1 := by
    simp [Ω, hO_e0, he1]
  refine ⟨hH, Ω, rfl, he0, hΩ_eig, hgap, hO_sa, hexp, hvar, ?_⟩
  intro doubleComm
  have hdc : doubleComm = (2 * Δ : ℂ) • e 0 := by
    have h1 : H ⟨O (Ω : E), Submodule.mem_top⟩ = (Δ : ℂ) • e 1 := by
      simp [H, Ω, hO_e0, hH₀_e1]
    have h2 : H ⟨O (O (Ω : E)), Submodule.mem_top⟩ = 0 := by
      simp [H, Ω, hO_e0, hO_e1, hH₀_e0]
    have h3 : H Ω = 0 := by
      simp [H, Ω, hH₀_e0]
    dsimp [doubleComm]
    rw [h1, h2, h3, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_zero,
      ContinuousLinearMap.map_zero, hO_e1, sub_zero, sub_zero, smul_smul, mul_comm (2 : ℂ) (Δ : ℂ)]
  have hinner_dc : ⟪(Ω : E), doubleComm⟫_ℂ = (2 * Δ : ℂ) := by
    rw [hdc]
    simp [Ω, inner_self_eq_norm_sq_to_K, he0]
  refine ⟨hinner_dc, ?_⟩
  rw [hinner_dc, hvar, one_mul]
  have hre : ((2 * Δ : ℂ)).re = 2 * Δ := by
    rw [show (2 * Δ : ℂ) = ((2 * Δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hre]
  ring

/-- **Zero-variance witness for the identity observable on `EuclideanSpace ℂ (Fin 2)`.**
On `Ω = e₀`, `O = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))` is self-adjoint with
`clmStateExpectation O Ω = 1` and `clmStateVariance O Ω = 0`. -/
theorem exists_id_zero_variance_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let Ω : E := e 0
    let O : E →L[ℂ] E := ContinuousLinearMap.id ℂ E
    ‖Ω‖ = 1 ∧ IsSelfAdjoint O ∧
      clmStateExpectation O Ω = 1 ∧ clmStateVariance O Ω = 0 := by
  intro E e Ω O
  have he0 : ‖Ω‖ = 1 := e.orthonormal.1 0
  have hexp : clmStateExpectation O Ω = 1 := by
    simp [O, inner_self_eq_norm_sq_to_K, he0]
  have hvar : clmStateVariance O Ω = 0 := by
    simp [O, he0]
  exact ⟨he0, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id, hexp, hvar⟩

end Witnesses

end LinearPMap

end
