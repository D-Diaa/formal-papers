module

public import PaperLib.LinearAlgebra.QuantumInformation.KrausChannel
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNorm
public import PaperLib.LinearAlgebra.QuantumInformation.TraceDistance
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom

import PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop.KrausChoiBridge
import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNormSDP
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Diamond Norm, Trace Distance, Helstrom Discrimination, and Fuchs–van de Graaf Bridges

This module establishes finite-dimensional cross-stack interoperability bridges between
`PaperLib.QuantumChannel.diamondNorm`, `Matrix.traceNorm`, `Matrix.schattenNorm`,
`Matrix.traceDist`, `QuantumInformation.traceDistance`, `Matrix.helstromProjector`,
`Matrix.rootFidelity`, and `Matrix.quantumFidelity` under standard Lean axioms:

1. **Cross-stack Schatten-1, Kronecker, and Hilbert-space trace-distance bridges**:
   `schattenNorm_one_eq_traceNorm`, `traceDist_eq_half_traceNorm_sub`, `schattenNorm_one_kronecker`,
   `traceNorm_kronecker`, `traceNorm_mul_le_opNorm_mul`, `traceNorm_mul_le_mul_opNorm`, and
   `traceDistance_eq_traceDist_toMatrix`.
2. **Helstrom optimal two-state POVM discrimination**:
   `helstromSuccessProb`, `bddAbove_helstromSuccessProb_set`,
   `helstromSuccessProb_le_half_add_half_traceDist`, `helstromSuccessProb_helstromProjector`, and
   `traceDistance_helstrom_variational_eq`.
3. **CPTP trace-distance contractivity and Heisenberg Russo–Dye operator-norm contraction**:
   `traceNorm_map_le_of_isCPTP`, `cptp_contracts_traceDistance`,
   `isQuantumChannel_contracts_traceDist`, `krausApply_contracts_traceDistance`, and
   `opNorm_adjointMap_le_of_isCPTP`.
4. **General ancilla stabilization, composition submultiplicativity, and tensor multiplicativity**:
   `traceNorm_tensorId_le_diamondNorm_mul_general`, `traceDist_tensorId_le_diamondNorm_mul`,
   `diamondNorm_comp_le_mul`, `channelTensor`, `isCompletelyPositive_channelTensor`,
   `isTracePreserving_channelTensor`, `isCPTP_channelTensor`,
   `diamondNorm_submultiplicative_tensor`, and `diamondNorm_channelTensor_eq_mul`.
5. **Fuchs–van de Graaf fidelity–trace-distance sandwich and qubit sharpness witnesses**:
   `fuchsVanDeGraaf_fidelity_traceDist_sandwich`, `fuchsVanDeGraaf_rootFidelity_bounds`, and
   `traceDist_tensorId_cptp_le`.

## Main declarations

- `PaperLib.InformationTheory.Quantum.ChannelInterop.schattenNorm_one_eq_traceNorm`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.traceNorm_kronecker`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.traceDistance_eq_traceDist_toMatrix`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.helstromSuccessProb`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.bddAbove_helstromSuccessProb_set`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.traceDistance_helstrom_variational_eq`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.cptp_contracts_traceDistance`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.krausApply_contracts_traceDistance`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.opNorm_adjointMap_le_of_isCPTP`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.traceNorm_tensorId_le_diamondNorm_mul_general`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.diamondNorm_comp_le_mul`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.channelTensor`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.diamondNorm_submultiplicative_tensor`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.diamondNorm_channelTensor_eq_mul`
- `PaperLib.InformationTheory.Quantum.ChannelInterop.fuchsVanDeGraaf_fidelity_traceDist_sandwich`

## References

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
  doi:10.1017/9781316848142, isbn:978-1-107-18056-7.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), isbn:978-0-521-63503-5.
- C. W. Helstrom, *Quantum detection and estimation theory*, J. Statist. Phys. **1** (1969),
  231–252, doi:10.1007/bf01007479.
- A. Yu. Kitaev, *Quantum computations: algorithms and error correction*, Russian Math. Surveys
  **52** (1997), 1191–1249, doi:10.1070/rm1997v052n06abeh002155.
- C. A. Fuchs and J. van de Graaf, *Cryptographic distinguishability measures for
  quantum-mechanical states*, IEEE Trans. Inform. Theory **45** (1999), 1216–1227,
  doi:10.1109/18.761271.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator

namespace PaperLib.InformationTheory.Quantum.ChannelInterop

open PaperLib.LinearAlgebra.QuantumInformation.CPTPInterop

/-! ### Section 1: Cross-Stack Schatten-1, Kronecker, and Hilbert-Space Trace-Distance Bridges -/

section SchattenAndTraceDist

/-- `Matrix.schattenNorm 1` agrees identically with `Matrix.traceNorm` on all rectangular matrices
over any `RCLike` scalar field. -/
theorem schattenNorm_one_eq_traceNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    Matrix.schattenNorm 1 A = A.traceNorm := by
  rw [Matrix.schattenNorm_one, Matrix.traceNorm_eq_sum_singularValues]

/-- `Matrix.traceDist ρ σ` equals half the matrix trace norm `(1 / 2) * (ρ - σ).traceNorm`. -/
theorem traceDist_eq_half_traceNorm_sub {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (ρ σ : Matrix m m 𝕜) :
    Matrix.traceDist ρ σ = (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  rw [Matrix.traceDist_def, schattenNorm_one_eq_traceNorm, div_eq_mul_inv, mul_comm]
  norm_num

private lemma trace_eq_ofReal_re_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.trace = (RCLike.re A.trace : 𝕜) := by
  have hconj : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

/-- Multiplicativity of the Schatten-1 norm under the Kronecker product of rectangular matrices. -/
theorem schattenNorm_one_kronecker {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    Matrix.schattenNorm 1 (A ⊗ₖ B) = Matrix.schattenNorm 1 A * Matrix.schattenNorm 1 B := by
  let S₁ : Matrix n₁ n₁ 𝕜 := CFC.sqrt (Aᴴ * A)
  let S₂ : Matrix n₂ n₂ 𝕜 := CFC.sqrt (Bᴴ * B)
  have hS₁ : S₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hS₂ : S₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))
  have hgram : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  have hsqrt : CFC.sqrt ((Aᴴ * A) ⊗ₖ (Bᴴ * B)) = S₁ ⊗ₖ S₂ := by
    refine CFC.sqrt_unique ?_ (hS₁.kronecker hS₂).nonneg
    calc (S₁ ⊗ₖ S₂) * (S₁ ⊗ₖ S₂)
        = (S₁ * S₁) ⊗ₖ (S₂ * S₂) := (Matrix.mul_kronecker_mul S₁ S₁ S₂ S₂).symm
      _ = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
          dsimp only [S₁, S₂]
          rw [CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
            CFC.sqrt_mul_sqrt_self (Bᴴ * B) (Matrix.posSemidef_conjTranspose_mul_self B).nonneg]
  rw [Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul,
    Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul,
    Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hgram, hsqrt,
    Matrix.trace_kronecker, trace_eq_ofReal_re_of_isHermitian hS₁.isHermitian,
    trace_eq_ofReal_re_of_isHermitian hS₂.isHermitian, ← RCLike.ofReal_mul, RCLike.ofReal_re,
    RCLike.ofReal_re, RCLike.ofReal_re]

/-- Multiplicativity of `Matrix.traceNorm` under the Kronecker product of rectangular matrices. -/
theorem traceNorm_kronecker {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  classical
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm,
    ← schattenNorm_one_eq_traceNorm, schattenNorm_one_kronecker]

/-- Left operator-norm contraction for `Matrix.traceNorm`: `‖A * B‖₁ ≤ ‖A‖ * ‖B‖₁`. -/
theorem traceNorm_mul_le_opNorm_mul {𝕜 m l n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype l] [DecidableEq l] [Fintype n]
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    (A * B).traceNorm ≤ ‖A‖ * B.traceNorm := by
  classical
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm]
  exact Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one A B

/-- Right operator-norm contraction for `Matrix.traceNorm`: `‖A * B‖₁ ≤ ‖A‖₁ * ‖B‖`. -/
theorem traceNorm_mul_le_mul_opNorm {𝕜 m l n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype l] [Fintype n] [DecidableEq n]
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    (A * B).traceNorm ≤ A.traceNorm * ‖B‖ := by
  classical
  rw [← schattenNorm_one_eq_traceNorm, ← schattenNorm_one_eq_traceNorm]
  exact Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one A B

/-- Representing operators on a finite-dimensional complex Hilbert space `H` in any orthonormal
basis `b : OrthonormalBasis n ℂ H` identifies `QuantumInformation.traceDistance` with
`Matrix.traceDist`. -/
theorem traceDistance_eq_traceDist_toMatrix {H n : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n ℂ H) (ρ σ : H →ₗ[ℂ] H) :
    QuantumInformation.traceDistance ρ σ =
      Matrix.traceDist (LinearMap.toMatrix b.toBasis b.toBasis ρ)
        (LinearMap.toMatrix b.toBasis b.toBasis σ) := by
  rw [QuantumInformation.traceDistance_def, traceDist_eq_half_traceNorm_sub, ← map_sub,
    Matrix.traceNorm_def]
  congr 1
  set Δ : H →ₗ[ℂ] H := ρ - σ
  let M : Matrix n n ℂ := LinearMap.toMatrix b.toBasis b.toBasis Δ
  have hfinH : Module.finrank ℂ (LinearMap.range Δ) ≤ Fintype.card n := by
    calc Module.finrank ℂ (LinearMap.range Δ)
        ≤ Module.finrank ℂ H := Submodule.finrank_le _
      _ = Module.finrank ℂ (EuclideanSpace ℂ n) := b.repr.toLinearEquiv.finrank_eq
      _ = Fintype.card n := finrank_euclideanSpace
  rw [← Δ.kyFanSum_eq_nuclear hfinH]
  have hrepr (v : H) : M.toEuclideanLin (b.repr v) = b.repr (Δ v) := by
    ext i
    have hv : v = ∑ j : n, (b.repr v).ofLp j • b j := (b.sum_repr v).symm
    have h1 : (M.toEuclideanLin (b.repr v)).ofLp i = (M *ᵥ (b.repr v).ofLp) i := rfl
    rw [h1, Matrix.mulVec, dotProduct]
    conv_rhs => rw [hv]
    rw [map_sum, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, M,
      LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, smul_eq_mul, mul_comm]
  refine le_antisymm ?_ ?_
  · rw [LinearMap.kyFanSum_le_iff]
    intro m hm u v hu hv
    have hu' : Orthonormal ℂ (fun k ↦ b.repr (u k)) :=
      b.repr.toLinearIsometry.orthonormal_comp_iff.mpr hu
    have hv' : Orthonormal ℂ (fun k ↦ b.repr (v k)) :=
      b.repr.toLinearIsometry.orthonormal_comp_iff.mpr hv
    have hinner : (∑ k : Fin m, ⟪u k, Δ (v k)⟫_ℂ) =
        ∑ k : Fin m, ⟪b.repr (u k), M.toEuclideanLin (b.repr (v k))⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hrepr (v k), b.repr.inner_map_map]
    have hky := M.toEuclideanLin.norm_sum_inner_le_kyFanSum hu' hv'
    rw [Fintype.card_fin] at hky
    rw [hinner]
    exact hky.trans (M.toEuclideanLin.kyFanSum_mono hm)
  · rw [LinearMap.kyFanSum_le_iff]
    intro m hm u v hu hv
    have hu' : Orthonormal ℂ (fun k ↦ b.repr.symm (u k)) :=
      b.repr.symm.toLinearIsometry.orthonormal_comp_iff.mpr hu
    have hv' : Orthonormal ℂ (fun k ↦ b.repr.symm (v k)) :=
      b.repr.symm.toLinearIsometry.orthonormal_comp_iff.mpr hv
    have hinner : (∑ k : Fin m, ⟪u k, M.toEuclideanLin (v k)⟫_ℂ) =
        ∑ k : Fin m, ⟪b.repr.symm (u k), Δ (b.repr.symm (v k))⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← b.repr.inner_map_map (b.repr.symm (u k)) (Δ (b.repr.symm (v k))),
        b.repr.apply_symm_apply, ← hrepr (b.repr.symm (v k)), b.repr.apply_symm_apply]
    have hky := Δ.norm_sum_inner_le_kyFanSum hu' hv'
    rw [Fintype.card_fin] at hky
    rw [hinner]
    exact hky.trans (Δ.kyFanSum_mono hm)

end SchattenAndTraceDist

/-! ### Section 2: Helstrom Optimal Two-State POVM Discrimination -/

section HelstromDiscrimination

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Equal-prior two-state POVM success probability
$p_{\mathrm{succ}}(\rho, \sigma; E) = \frac{1}{2} \mathrm{Re}\,\mathrm{Tr}(E \rho + (I - E)\sigma)$
for distinguishing $\rho$ (`outcome 1` via effect $E$) from $\sigma$ (`outcome 2` via $I - E$). -/
def helstromSuccessProb (ρ σ E : Matrix m m 𝕜) : ℝ :=
  (1 / 2 : ℝ) * RCLike.re (E * ρ + (1 - E) * σ).trace

/-- Definitional unfolding of `helstromSuccessProb`. -/
theorem helstromSuccessProb_def (ρ σ E : Matrix m m 𝕜) :
    helstromSuccessProb ρ σ E = (1 / 2 : ℝ) * RCLike.re (E * ρ + (1 - E) * σ).trace := by
  rfl

/-- Algebraic bias decomposition of `helstromSuccessProb` into background trace plus
$\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}(E(\rho - \sigma))$. -/
theorem helstromSuccessProb_eq_add_sub (ρ σ E : Matrix m m 𝕜) :
    helstromSuccessProb ρ σ E =
      (1 / 2 : ℝ) * RCLike.re σ.trace + (1 / 2 : ℝ) * RCLike.re (E * (ρ - σ)).trace := by
  have halg : E * ρ + (1 - E) * σ = σ + E * (ρ - σ) := by noncomm_ring
  rw [helstromSuccessProb_def, halg, Matrix.trace_add, map_add, mul_add]

/-- For any state $\sigma$ of unit real trace (in particular any density matrix),
`helstromSuccessProb ρ σ E = 1 / 2 + (1 / 2) * re Tr(E * (ρ - σ))`. -/
theorem helstromSuccessProb_isDensityMatrix_eq {ρ σ : Matrix m m 𝕜} (hσ : σ.IsDensityMatrix)
    (E : Matrix m m 𝕜) :
    helstromSuccessProb ρ σ E = 1 / 2 + (1 / 2 : ℝ) * RCLike.re (E * (ρ - σ)).trace := by
  rw [helstromSuccessProb_eq_add_sub, hσ.re_trace, mul_one]

/-- The set of achievable equal-prior success probabilities over all quantum effects
$0 \le E \le I$ is bounded above. -/
theorem bddAbove_helstromSuccessProb_set {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    BddAbove {p : ℝ | ∃ E : Matrix m m 𝕜, E.IsEffect ∧ p = helstromSuccessProb ρ σ E} := by
  refine ⟨1 / 2 + (1 / 2 : ℝ) * Matrix.traceDist ρ σ, ?_⟩
  rintro p ⟨E, hE, rfl⟩
  rw [helstromSuccessProb_isDensityMatrix_eq hσ]
  have hle := hρ.re_trace_mul_sub_le_traceDist hσ hE
  linarith

/-- Pointwise Helstrom upper bound: for any two density matrices $\rho, \sigma$ and any quantum
effect $E$, `helstromSuccessProb ρ σ E ≤ 1 / 2 + (1 / 2) * Matrix.traceDist ρ σ`. -/
theorem helstromSuccessProb_le_half_add_half_traceDist {ρ σ E : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hE : E.IsEffect) :
    helstromSuccessProb ρ σ E ≤ 1 / 2 + (1 / 2 : ℝ) * Matrix.traceDist ρ σ := by
  rw [helstromSuccessProb_isDensityMatrix_eq hσ]
  have hle := hρ.re_trace_mul_sub_le_traceDist hσ hE
  linarith

/-- The spectral Helstrom projector `Matrix.helstromProjector ρ σ` achieves the optimal equal-prior
success probability $\frac{1}{2} + \frac{1}{2} T(\rho, \sigma)$. -/
theorem helstromSuccessProb_helstromProjector {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    helstromSuccessProb ρ σ (Matrix.helstromProjector ρ σ) =
      1 / 2 + (1 / 2 : ℝ) * Matrix.traceDist ρ σ := by
  rw [helstromSuccessProb_isDensityMatrix_eq hσ, hρ.re_trace_helstromProjector_mul_sub hσ]

/-- **Helstrom two-state POVM discrimination theorem**: for any two density matrices
$\rho, \sigma \in \mathcal{D}(m)$, the supremum of the equal-prior two-outcome POVM success
probability over all effects $0 \le E \le I$ equals $\frac{1}{2} + \frac{1}{2} T(\rho, \sigma)$ and
is attained by the orthogonal projection `Matrix.helstromProjector ρ σ`. -/
theorem traceDistance_helstrom_variational_eq {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    sSup {p : ℝ | ∃ E : Matrix m m 𝕜, E.IsEffect ∧ p = helstromSuccessProb ρ σ E} =
      1 / 2 + (1 / 2 : ℝ) * Matrix.traceDist ρ σ ∧
    (Matrix.helstromProjector ρ σ).IsEffect ∧
    helstromSuccessProb ρ σ (Matrix.helstromProjector ρ σ) =
      1 / 2 + (1 / 2 : ℝ) * Matrix.traceDist ρ σ := by
  have hproj_eff : (Matrix.helstromProjector ρ σ).IsEffect := Matrix.isEffect_helstromProjector ρ σ
  have hproj_eq := helstromSuccessProb_helstromProjector hρ hσ
  refine ⟨le_antisymm ?_ ?_, hproj_eff, hproj_eq⟩
  · refine csSup_le ⟨_, 0, Matrix.isEffect_zero, rfl⟩ ?_
    rintro p ⟨E, hE, rfl⟩
    exact helstromSuccessProb_le_half_add_half_traceDist hρ hσ hE
  · exact hproj_eq ▸ le_csSup (bddAbove_helstromSuccessProb_set hρ hσ) ⟨_, hproj_eff, rfl⟩

end HelstromDiscrimination

/-! ### Section 3: CPTP Trace-Distance Contractivity and Heisenberg Russo–Dye Contraction -/

section ContractivityAndRussoDye

/-- Every CPTP linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is a Schatten-1 contraction
(`‖Φ(X)‖₁ ≤ ‖X‖₁`) on all matrices $X \in M_A(\mathbb{C})$. -/
theorem traceNorm_map_le_of_isCPTP {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : PaperLib.QuantumChannel.IsCPTP Φ)
    (X : Matrix A A ℂ) :
    (Φ X).traceNorm ≤ X.traceNorm := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [Subsingleton.elim X 0, map_zero, Matrix.traceNorm_zero, Matrix.traceNorm_zero]
  · calc (Φ X).traceNorm
        ≤ PaperLib.QuantumChannel.diamondNorm Φ * X.traceNorm :=
          PaperLib.QuantumChannel.traceNorm_apply_le_diamondNorm_mul Φ X
      _ = 1 * X.traceNorm := by rw [hΦ.diamondNorm_eq_one]
      _ = X.traceNorm := one_mul _

/-- **CPTP trace-distance contractivity (Ruskai's theorem)**: every completely positive
trace-preserving superoperator $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ contracts
`Matrix.traceDist` on all pairs of matrices $\rho, \sigma \in M_A(\mathbb{C})$. -/
theorem cptp_contracts_traceDistance {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (ρ σ : Matrix A A ℂ) :
    Matrix.traceDist (Φ ρ) (Φ σ) ≤ Matrix.traceDist ρ σ := by
  rw [traceDist_eq_half_traceNorm_sub, traceDist_eq_half_traceNorm_sub, ← map_sub]
  exact mul_le_mul_of_nonneg_left (traceNorm_map_le_of_isCPTP hΦ (ρ - σ)) (by norm_num)

/-- Trace-distance contractivity phrased via `Matrix.IsQuantumChannel`. -/
theorem isQuantumChannel_contracts_traceDist {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (ρ σ : Matrix A A ℂ) :
    Matrix.traceDist (Φ ρ) (Φ σ) ≤ Matrix.traceDist ρ σ :=
  cptp_contracts_traceDistance ((isCPTP_iff_isQuantumChannel Φ).mpr hΦ) ρ σ

/-- Hilbert-space CPTP Kraus channels (`QuantumInformation.IsTracePreservingKraus K`) contract
`QuantumInformation.traceDistance` on any finite-dimensional complex inner product space. -/
theorem krausApply_contracts_traceDistance {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    {K : ι → (H →ₗ[ℂ] H)} (hK : QuantumInformation.IsTracePreservingKraus K)
    (ρ σ : H →ₗ[ℂ] H) :
    QuantumInformation.traceDistance (QuantumInformation.krausApply K ρ)
      (QuantumInformation.krausApply K σ) ≤ QuantumInformation.traceDistance ρ σ := by
  let b := stdOrthonormalBasis ℂ H
  rw [traceDistance_eq_traceDist_toMatrix b, traceDistance_eq_traceDist_toMatrix b,
    toMatrix_krausApply b K ρ, toMatrix_krausApply b K σ]
  have hsum : ∑ i : ι, (LinearMap.toMatrix b.toBasis b.toBasis (K i))ᴴ *
      LinearMap.toMatrix b.toBasis b.toBasis (K i) = 1 :=
    (isTracePreservingKraus_iff_sum_toMatrix_eq_one b K).mp hK
  exact isQuantumChannel_contracts_traceDist (Matrix.isQuantumChannel_krausChannel hsum) _ _

private lemma l2_opNorm_mul_le_rect {m l n : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  simp only [LinearEquiv.trans_apply]
  have hcomp : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x
    change Matrix.toLpLin 2 2 (A * B) x = (Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 B) x
    rw [Matrix.toLpLin_mul_same]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **Heisenberg Russo–Dye / Stinespring operator-norm contraction**: for every CPTP channel
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, its unital completely positive Heisenberg dual
`Matrix.adjointMap Φ` contracts the Euclidean (`L2Operator`) operator norm on all matrices
$X \in M_B(\mathbb{C})$: `‖Matrix.adjointMap Φ X‖ ≤ ‖X‖`. -/
theorem opNorm_adjointMap_le_of_isCPTP {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : PaperLib.QuantumChannel.IsCPTP Φ) (X : Matrix B B ℂ) :
    ‖Matrix.adjointMap Φ X‖ ≤ ‖X‖ := by
  obtain ⟨K, hK_sum, rfl⟩ :=
    (krausChannel_iff_choiPosSemidef_partialTraceOne Φ).mpr
      ((PaperLib.QuantumChannel.isCPTP_iff_choiMatrix Φ).mp hΦ)
  rw [adjointMap_krausChannel]
  let E := A × B
  let V : Matrix (E × B) A ℂ := Matrix.of fun p a ↦ K p.1 p.2 a
  have hVV : Vᴴ * V = 1 := by
    ext a₁ a₂
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congr_fun₂ hK_sum a₁ a₂
  have hcomp : Matrix.krausChannel (fun s : E ↦ (K s)ᴴ) X =
      Vᴴ * ((1 : Matrix E E ℂ) ⊗ₖ X) * V := by
    ext a₁ a₂
    rw [Matrix.krausChannel_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, V, Matrix.of_apply, Fintype.sum_prod_type, star_star]
    symm
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      exact Finset.sum_eq_zero fun b₁ _ ↦ by simp [hs']
    · intro h; exact absurd (Finset.mem_univ s) h
  have hV_sq : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hVV]
    exact Matrix.l2_opNorm_one_le
  have hV_norm : ‖V‖ ≤ 1 := by nlinarith [norm_nonneg V]
  have hVh_norm : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hkron_norm : ‖(1 : Matrix E E ℂ) ⊗ₖ X‖ ≤ ‖X‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun y ↦ ?_
    have hsq : ‖((1 : Matrix E E ℂ) ⊗ₖ X).toEuclideanLin y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖y‖ ^ 2 := by
      have h1 : ‖((1 : Matrix E E ℂ) ⊗ₖ X).toEuclideanLin y‖ ^ 2 =
          ∑ s : E, ∑ b : B, ‖(((1 : Matrix E E ℂ) ⊗ₖ X).toEuclideanLin y).ofLp (s, b)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h2 : ‖y‖ ^ 2 = ∑ s : E, ∑ b : B, ‖y.ofLp (s, b)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      let ys : EuclideanSpace ℂ B := WithLp.toLp 2 (fun b ↦ y.ofLp (s, b))
      have hslice (b : B) : (((1 : Matrix E E ℂ) ⊗ₖ X).toEuclideanLin y).ofLp (s, b) =
          (X.toEuclideanLin ys).ofLp b := by
        change (((1 : Matrix E E ℂ) ⊗ₖ X) *ᵥ y.ofLp) (s, b) = (X *ᵥ ys.ofLp) b
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, ys]
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hs'.symm]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hs1 : ∑ b : B, ‖(((1 : Matrix E E ℂ) ⊗ₖ X).toEuclideanLin y).ofLp (s, b)‖ ^ 2 =
          ‖X.toEuclideanLin ys‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hslice b]
      have hs2 : ∑ b : B, ‖y.ofLp (s, b)‖ ^ 2 = ‖ys‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hs1, hs2]
      have hbound : ‖X.toEuclideanLin ys‖ ≤ ‖X‖ * ‖ys‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap X.toEuclideanLin) ys
      calc ‖X.toEuclideanLin ys‖ ^ 2
          ≤ (‖X‖ * ‖ys‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖X‖ ^ 2 * ‖ys‖ ^ 2 := mul_pow _ _ 2
    have hprod_nn : 0 ≤ ‖X‖ * ‖y‖ := mul_nonneg (norm_nonneg X) (norm_nonneg y)
    exact (sq_le_sq₀ (norm_nonneg _) hprod_nn).mp (hsq.trans_eq (mul_pow ‖X‖ ‖y‖ 2).symm)
  rw [hcomp]
  calc ‖Vᴴ * ((1 : Matrix E E ℂ) ⊗ₖ X) * V‖
      ≤ ‖Vᴴ * ((1 : Matrix E E ℂ) ⊗ₖ X)‖ * ‖V‖ := l2_opNorm_mul_le_rect _ _
    _ ≤ (‖Vᴴ‖ * ‖(1 : Matrix E E ℂ) ⊗ₖ X‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul_le_rect _ _) (norm_nonneg V)
    _ ≤ (1 * ‖X‖) * 1 :=
        mul_le_mul (mul_le_mul hVh_norm hkron_norm (norm_nonneg _) zero_le_one)
          hV_norm (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg X))
    _ = ‖X‖ := by ring

end ContractivityAndRussoDye

/-! ### Section 4: General Ancilla Stabilization, Composition, and Tensor Multiplicativity -/

section DiamondAncillaAndTensor

private lemma traceNorm_vecMulVec_of_norm_sq_eq_one {n : Type*} [Fintype n]
    {u v : n → ℂ} (hu : ∑ i : n, ‖u i‖ ^ 2 = 1) (hv : ∑ i : n, ‖v i‖ ^ 2 = 1) :
    (Matrix.vecMulVec u (star v)).traceNorm = 1 := by
  classical
  have hgram : (Matrix.vecMulVec u (star v))ᴴ * Matrix.vecMulVec u (star v) =
      Matrix.vecMulVec v (star v) := by
    have hconj : (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have hdot : star u ⬝ᵥ u = (1 : ℂ) := by
      have hsum : star u ⬝ᵥ u = ((∑ i : n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
        rfl
      rw [hsum, hu, Complex.ofReal_one]
    rw [hconj, Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [Matrix.vecMulVec_apply, hdot]
  have hdv := Matrix.isDensityMatrix_vecMulVec_of_norm_sq hv
  rw [← schattenNorm_one_eq_traceNorm, Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul,
    hgram, Matrix.sqrt_vecMulVec_self hv, hdv.re_trace]

private lemma opNorm_kronecker_one_le_one {C A B : Type*} [Fintype C] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {W : Matrix C A ℂ} {d : A → ℝ}
    (hd0 : ∀ a, 0 ≤ d a) (hd1 : ∀ a, d a ≤ 1)
    (hWW : Wᴴ * W = Matrix.diagonal fun a : A ↦ (d a : ℂ)) :
    ‖W ⊗ₖ (1 : Matrix B B ℂ)‖ ≤ 1 := by
  have hgram : (W ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (W ⊗ₖ (1 : Matrix B B ℂ)) =
      Matrix.diagonal (fun p : A × B ↦ (d p.1 : ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hWW]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hsq : ‖W ⊗ₖ (1 : Matrix B B ℂ)‖ * ‖W ⊗ₖ (1 : Matrix B B ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hgram, Matrix.l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun p ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hd0 p.1)]
    exact hd1 p.1
  nlinarith [norm_nonneg (W ⊗ₖ (1 : Matrix B B ℂ))]

private def ancillaCompressionMatrix {C A r : Type*} [Fintype C] [Fintype r] [DecidableEq A]
    {S : Submodule ℂ (EuclideanSpace ℂ C)} (emb : r → A) (b : OrthonormalBasis r ℂ ↥S) :
    Matrix C A ℂ :=
  Matrix.of fun c a ↦
    ∑ k : r, if emb k = a then ((b k : S) : EuclideanSpace ℂ C).ofLp c else 0

private lemma re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    RCLike.re (Mᴴ * M).trace = ∑ p : m × n, ‖M p.1 p.2‖ ^ 2 := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Column-space partial-isometry compression of a bipartite state vector `u : C × A → ℂ` into the
canonical reference ancilla `A`, preserving the Euclidean norm and producing a `{0, 1}` diagonal
Gram matrix. -/
private lemma exists_ancilla_compression {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A]
    (u : C × A → ℂ) :
    ∃ (W : Matrix C A ℂ) (d : A → ℝ) (u₀ : A × A → ℂ),
      (∀ a, 0 ≤ d a) ∧ (∀ a, d a ≤ 1) ∧
      (Wᴴ * W = Matrix.diagonal fun a : A ↦ (d a : ℂ)) ∧
      (∑ p : A × A, ‖u₀ p‖ ^ 2 = ∑ p : C × A, ‖u p‖ ^ 2) ∧
      (∀ c : C, ∀ a : A, (∑ a' : A, W c a' * u₀ (a', a)) = u (c, a)) := by
  let U : Matrix C A ℂ := Matrix.of fun c a ↦ u (c, a)
  let S : Submodule ℂ (EuclideanSpace ℂ C) := LinearMap.range U.toEuclideanLin
  let r : ℕ := Module.finrank ℂ S
  have hr : r ≤ Fintype.card A :=
    (LinearMap.finrank_range_le U.toEuclideanLin).trans_eq finrank_euclideanSpace
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin r) ℂ S) := ⟨stdOrthonormalBasis ℂ S⟩
  obtain ⟨eA⟩ : Nonempty (Fin (Fintype.card A) ≃ A) := ⟨(Fintype.equivFin A).symm⟩
  let emb : Fin r → A := fun k ↦ eA (Fin.castLE hr k)
  have hemb : Function.Injective emb := eA.injective.comp (Fin.castLE_injective hr)
  let W : Matrix C A ℂ := ancillaCompressionMatrix emb b
  let d : A → ℝ := fun a ↦ if ∃ k : Fin r, emb k = a then 1 else 0
  let u₀ : A × A → ℂ := fun p ↦ (Wᴴ * U) p.1 p.2
  have hcol_emb (k : Fin r) (c : C) :
      W c (emb k) = ((b k : S) : EuclideanSpace ℂ C).ofLp c := by
    simp only [W, ancillaCompressionMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hemb.ne hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hcol_zero (a : A) (ha : ¬ ∃ k : Fin r, emb k = a) (c : C) : W c a = 0 := by
    simp only [W, ancillaCompressionMatrix, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : emb k ≠ a := fun hk ↦ ha ⟨k, hk⟩
    simp [hne]
  have hWW : Wᴴ * W = Matrix.diagonal fun a : A ↦ (d a : ℂ) := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases h1 : ∃ k₁ : Fin r, emb k₁ = a₁
    · obtain ⟨k₁, rfl⟩ := h1
      by_cases h2 : ∃ k₂ : Fin r, emb k₂ = a₂
      · obtain ⟨k₂, rfl⟩ := h2
        have hinner : ∑ c : C, star (W c (emb k₁)) * W c (emb k₂) = ⟪b k₁, b k₂⟫_ℂ := by
          simp only [hcol_emb]
          have h_iso : ⟪(b k₁ : EuclideanSpace ℂ C), (b k₂ : EuclideanSpace ℂ C)⟫_ℂ =
              ⟪b k₁, b k₂⟫_ℂ := (S.coe_inner (b k₁) (b k₂)).symm
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h_iso
          exact (Finset.sum_congr rfl fun c _ ↦ mul_comm _ _).trans h_iso
        have hd_eq : d (emb k₁) = 1 := by
          simp [d]
        simp only [Matrix.conjTranspose_apply, hinner, orthonormal_iff_ite.mp b.orthonormal k₁ k₂,
          hemb.eq_iff, hd_eq, Complex.ofReal_one]
      · have hne : emb k₁ ≠ a₂ := fun hk ↦ h2 ⟨k₁, hk⟩
        simp [hcol_zero a₂ h2, hne]
    · by_cases ha : a₁ = a₂
      · subst ha
        have hd0 : d a₁ = 0 := by simp [d, h1]
        simp [hcol_zero a₁ h1, hd0]
      · simp [hcol_zero a₁ h1, ha]
  have hWU : W * (Wᴴ * U) = U := by
    ext c a
    let ya : EuclideanSpace ℂ C := U.toEuclideanLin (EuclideanSpace.basisFun A ℂ a)
    have hya_apply (c' : C) : ya.ofLp c' = U c' a := by
      change (U *ᵥ (EuclideanSpace.basisFun A ℂ a).ofLp) c' = U c' a
      rw [EuclideanSpace.basisFun_apply]
      simp [Matrix.mulVec, dotProduct]
    have hya_mem : ya ∈ S := ⟨EuclideanSpace.basisFun A ℂ a, rfl⟩
    have hcoeff (k : Fin r) : (Wᴴ * U) (emb k) a = ⟪b k, (⟨ya, hya_mem⟩ : S)⟫_ℂ := by
      have h_iso : ⟪(b k : EuclideanSpace ℂ C), ((⟨ya, hya_mem⟩ : S) : EuclideanSpace ℂ C)⟫_ℂ =
          ⟪b k, (⟨ya, hya_mem⟩ : S)⟫_ℂ := (S.coe_inner (b k) ⟨ya, hya_mem⟩).symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h_iso
      rw [Matrix.mul_apply]
      refine (Finset.sum_congr rfl fun c' _ ↦ ?_).trans h_iso
      rw [Matrix.conjTranspose_apply, hcol_emb k c', ← hya_apply c', mul_comm]; rfl
    have hrepr := congr_arg (fun z : S ↦ (z : EuclideanSpace ℂ C).ofLp c) (b.sum_repr ⟨ya, hya_mem⟩)
    simp only [b.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hya_apply c] at hrepr
    rw [← hrepr, Matrix.mul_apply]
    trans ∑ a' : A, ∑ k : Fin r,
        (if emb k = a' then ((b k : S) : EuclideanSpace ℂ C).ofLp c * (Wᴴ * U) a' a else 0)
    · refine Finset.sum_congr rfl fun a' _ ↦ ?_
      simp only [W, ancillaCompressionMatrix, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_ite_eq]
      simp [hcoeff k, mul_comm]
  have hnorm_u₀ : ∑ p : A × A, ‖u₀ p‖ ^ 2 = ∑ p : C × A, ‖u p‖ ^ 2 := by
    have hgram_eq : (Wᴴ * U)ᴴ * (Wᴴ * U) = Uᴴ * U := by
      calc (Wᴴ * U)ᴴ * (Wᴴ * U)
          = Uᴴ * (W * (Wᴴ * U)) := by simp only [Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * U := by rw [hWU]
    calc ∑ p : A × A, ‖u₀ p‖ ^ 2
        = RCLike.re ((Wᴴ * U)ᴴ * (Wᴴ * U)).trace := (re_trace_conjTranspose_mul_self (Wᴴ * U)).symm
      _ = RCLike.re (Uᴴ * U).trace := by rw [hgram_eq]
      _ = ∑ p : C × A, ‖U p.1 p.2‖ ^ 2 := re_trace_conjTranspose_mul_self U
      _ = ∑ p : C × A, ‖u p‖ ^ 2 := Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl
  have hu_rec (c : C) (a : A) : (∑ a' : A, W c a' * u₀ (a', a)) = u (c, a) := by
    change (W * (Wᴴ * U)) c a = U c a
    rw [hWU]
  exact ⟨W, d, u₀, fun a ↦ by dsimp only [d]; split_ifs <;> norm_num,
    fun a ↦ by dsimp only [d]; split_ifs <;> norm_num, hWW, hnorm_u₀, hu_rec⟩

private lemma kron_one_conj_apply {C A B : Type*} [Fintype A]
    [Fintype B] [DecidableEq B]
    (W₁ W₂ : Matrix C A ℂ) (Z : Matrix (A × B) (A × B) ℂ) (c₁ c₂ : C) (b₁ b₂ : B) :
    ((W₁ ⊗ₖ (1 : Matrix B B ℂ)) * Z * (W₂ ⊗ₖ (1 : Matrix B B ℂ))ᴴ) (c₁, b₁) (c₂, b₂) =
      ∑ x₁ : A, ∑ x₂ : A, W₁ c₁ x₁ * Z (x₁, b₁) (x₂, b₂) * star (W₂ c₂ x₂) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  trans ∑ x₂ : A, (∑ x₁ : A, W₁ c₁ x₁ * Z (x₁, b₁) (x₂, b₂)) * star (W₂ c₂ x₂)
  · refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro y₁ _ hy₁
        simp [hy₁.symm]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · intro y₂ _ hy₂
      simp [hy₂.symm]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [Finset.sum_mul]

private lemma tensorId_ancilla_conj {C A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (W₁ W₂ : Matrix C A ℂ) (Y : Matrix (A × A) (A × A) ℂ) :
    PaperLib.QuantumChannel.tensorId C Φ
        ((W₁ ⊗ₖ (1 : Matrix A A ℂ)) * Y * (W₂ ⊗ₖ (1 : Matrix A A ℂ))ᴴ) =
      (W₁ ⊗ₖ (1 : Matrix B B ℂ)) * PaperLib.QuantumChannel.tensorId A Φ Y *
        (W₂ ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  rw [PaperLib.QuantumChannel.tensorId_apply, kron_one_conj_apply]
  have hblock : Matrix.of (fun a₁ a₂ : A ↦
      ((W₁ ⊗ₖ (1 : Matrix A A ℂ)) * Y * (W₂ ⊗ₖ (1 : Matrix A A ℂ))ᴴ) (c₁, a₁) (c₂, a₂)) =
      ∑ x₁ : A, ∑ x₂ : A, (W₁ c₁ x₁ * star (W₂ c₂ x₂)) •
        Matrix.of (fun a₁ a₂ : A ↦ Y (x₁, a₁) (x₂, a₂)) := by
    ext a₁ a₂
    rw [Matrix.of_apply, kron_one_conj_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
  rw [hblock, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    PaperLib.QuantumChannel.tensorId_apply]
  exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- **Unconditional ancilla stabilization of the diamond norm**: for *every* linear superoperator
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ (without assuming Hermitian preservation or
nonemptiness), *every* finite ancilla type $C$, and *every* operator
$X \in M_{C \times A}(\mathbb{C})$,
`‖(id_C ⊗ Φ)(X)‖₁ ≤ diamondNorm Φ * ‖X‖₁`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul_general {C A B : Type*}
    [Fintype C] [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix (C × A) (C × A) ℂ) :
    (PaperLib.QuantumChannel.tensorId C Φ X).traceNorm ≤
      PaperLib.QuantumChannel.diamondNorm Φ * X.traceNorm := by
  classical
  have hrankOne {u v : C × A → ℂ} (hu : ∑ p : C × A, ‖u p‖ ^ 2 = 1)
      (hv : ∑ p : C × A, ‖v p‖ ^ 2 = 1) :
      (PaperLib.QuantumChannel.tensorId C Φ (Matrix.vecMulVec u (star v))).traceNorm ≤
        PaperLib.QuantumChannel.diamondNorm Φ := by
    obtain ⟨W₁, d₁, u₀, hd₁0, hd₁1, hWW₁, hu₀_sq, hu_eq⟩ := exists_ancilla_compression u
    obtain ⟨W₂, d₂, v₀, hd₂0, hd₂1, hWW₂, hv₀_sq, hv_eq⟩ := exists_ancilla_compression v
    have hfac : Matrix.vecMulVec u (star v) =
        (W₁ ⊗ₖ (1 : Matrix A A ℂ)) * Matrix.vecMulVec u₀ (star v₀) *
          (W₂ ⊗ₖ (1 : Matrix A A ℂ))ᴴ := by
      ext ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
      rw [kron_one_conj_apply, Matrix.vecMulVec_apply, Pi.star_apply, ← hu_eq c₁ a₁,
        ← hv_eq c₂ a₂, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
      ring
    have htn₀ : (Matrix.vecMulVec u₀ (star v₀)).traceNorm ≤ 1 :=
      (traceNorm_vecMulVec_of_norm_sq_eq_one (hu₀_sq.trans hu) (hv₀_sq.trans hv)).le
    have hW₁B : ‖W₁ ⊗ₖ (1 : Matrix B B ℂ)‖ ≤ 1 := opNorm_kronecker_one_le_one hd₁0 hd₁1 hWW₁
    have hW₂B : ‖(W₂ ⊗ₖ (1 : Matrix B B ℂ))ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact opNorm_kronecker_one_le_one hd₂0 hd₂1 hWW₂
    let Z : Matrix (A × B) (A × B) ℂ :=
      PaperLib.QuantumChannel.tensorId A Φ (Matrix.vecMulVec u₀ (star v₀))
    rw [hfac, tensorId_ancilla_conj]
    calc ((W₁ ⊗ₖ (1 : Matrix B B ℂ)) * Z * (W₂ ⊗ₖ (1 : Matrix B B ℂ))ᴴ).traceNorm
        ≤ ((W₁ ⊗ₖ (1 : Matrix B B ℂ)) * Z).traceNorm * ‖(W₂ ⊗ₖ (1 : Matrix B B ℂ))ᴴ‖ :=
          traceNorm_mul_le_mul_opNorm _ _
      _ ≤ (‖W₁ ⊗ₖ (1 : Matrix B B ℂ)‖ * Z.traceNorm) * 1 :=
          mul_le_mul (traceNorm_mul_le_opNorm_mul _ _) hW₂B (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) Z.traceNorm_nonneg)
      _ ≤ (1 * Z.traceNorm) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hW₁B Z.traceNorm_nonneg) zero_le_one
      _ = Z.traceNorm := by ring
      _ ≤ PaperLib.QuantumChannel.diamondNorm Φ :=
          PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ htn₀
  obtain ⟨U, hU_mem, hUX_psd⟩ := Matrix.exists_unitary_mul_posSemidef X
  let P : Matrix (C × A) (C × A) ℂ := U * X
  have hP : P.PosSemidef := hUX_psd
  have hPh : P.IsHermitian := hP.isHermitian
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hX_eq : X = Uᴴ * P := by
    calc X = 1 * X := (Matrix.one_mul X).symm
      _ = (Uᴴ * U) * X := by rw [hUU]
      _ = Uᴴ * P := Matrix.mul_assoc Uᴴ U X
  let V : Matrix (C × A) (C × A) ℂ := hPh.eigenvectorUnitary
  let ev : C × A → ℝ := hPh.eigenvalues
  have hP_spec : P = ∑ i : C × A, (ev i : ℂ) •
      Matrix.vecMulVec (fun p ↦ V p i) (star fun p ↦ V p i) := by
    have hsp := hPh.spectral_theorem
    ext p q
    conv_lhs => rw [hsp]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, V, ev,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      change V p j * (ev j : ℂ) * star (V q j) = (ev j : ℂ) * (V p j * star (V q j))
      ring
    · intro i _ hij
      simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hX_decomp : X = ∑ i : C × A, (ev i : ℂ) •
      Matrix.vecMulVec (Uᴴ *ᵥ fun p ↦ V p i) (star fun p ↦ V p i) := by
    rw [hX_eq, hP_spec, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul]
    congr 1
    ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Finset.sum_mul, mul_assoc]
  have hV_unit : Vᴴ * V = 1 := Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  have hU_unit_left : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hv_norm (i : C × A) : ∑ p : C × A, ‖V p i‖ ^ 2 = 1 := by
    have h1 := congr_arg RCLike.re (congr_fun₂ hV_unit i i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      map_sum, RCLike.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hu_norm (i : C × A) : ∑ p : C × A, ‖(Uᴴ *ᵥ fun q ↦ V q i) p‖ ^ 2 = 1 := by
    let w : C × A → ℂ := Uᴴ *ᵥ fun q ↦ V q i
    have hw : star w ⬝ᵥ w = star (fun q ↦ V q i) ⬝ᵥ (fun q ↦ V q i) := by
      have h1 : star w ⬝ᵥ w = star (fun q ↦ V q i) ⬝ᵥ ((U * Uᴴ) *ᵥ fun q ↦ V q i) := by
        simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [h1, hU_unit_left, Matrix.one_mulVec]
    have hsum_eq (z : C × A → ℂ) : RCLike.re (star z ⬝ᵥ z) = ∑ p : C × A, ‖z p‖ ^ 2 := by
      rw [dotProduct, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [← hsum_eq w, hw, hsum_eq, hv_norm i]
  have hsum_ev : ∑ i : C × A, ev i = X.traceNorm := by
    have htrP : RCLike.re P.trace = ∑ i : C × A, ev i := by
      rw [hPh.trace_eq_sum_eigenvalues, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
    rw [← htrP, ← hP.traceNorm_eq_re_trace]
    exact Matrix.traceNorm_unitary_mul ⟨U, hU_mem⟩ X
  have htn_sum : ∀ s : Finset (C × A),
      (∑ i ∈ s, (ev i : ℂ) • PaperLib.QuantumChannel.tensorId C Φ
        (Matrix.vecMulVec (Uᴴ *ᵥ fun p ↦ V p i) (star fun p ↦ V p i))).traceNorm ≤
      ∑ i ∈ s, ev i * PaperLib.QuantumChannel.diamondNorm Φ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left (hrankOne (hu_norm i) (hv_norm i)) (hP.eigenvalues_nonneg i)
  calc (PaperLib.QuantumChannel.tensorId C Φ X).traceNorm
      = (∑ i : C × A, (ev i : ℂ) • PaperLib.QuantumChannel.tensorId C Φ
          (Matrix.vecMulVec (Uᴴ *ᵥ fun p ↦ V p i) (star fun p ↦ V p i))).traceNorm := by
        conv_lhs => rw [hX_decomp]
        rw [map_sum]
        simp_rw [map_smul]
    _ ≤ ∑ i : C × A, ev i * PaperLib.QuantumChannel.diamondNorm Φ := htn_sum Finset.univ
    _ = (∑ i : C × A, ev i) * PaperLib.QuantumChannel.diamondNorm Φ := (Finset.sum_mul _ _ _).symm
    _ = PaperLib.QuantumChannel.diamondNorm Φ * X.traceNorm := by rw [hsum_ev, mul_comm]

/-- Stabilized trace-distance Lipschitz bound under ancilla-amplified superoperators:
`traceDist ((id_C ⊗ Φ)(ρ)) ((id_C ⊗ Φ)(σ)) ≤ diamondNorm Φ * traceDist ρ σ`. -/
theorem traceDist_tensorId_le_diamondNorm_mul {C A B : Type*}
    [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ σ : Matrix (C × A) (C × A) ℂ) :
    Matrix.traceDist (PaperLib.QuantumChannel.tensorId C Φ ρ)
      (PaperLib.QuantumChannel.tensorId C Φ σ) ≤
      PaperLib.QuantumChannel.diamondNorm Φ * Matrix.traceDist ρ σ := by
  rw [traceDist_eq_half_traceNorm_sub, traceDist_eq_half_traceNorm_sub, ← map_sub]
  have h := traceNorm_tensorId_le_diamondNorm_mul_general Φ (ρ - σ)
  linarith

/-- **Full composition submultiplicativity of the diamond norm** across arbitrary finite systems
$A \to B \to D$: `diamondNorm (Ψ.comp Φ) ≤ diamondNorm Ψ * diamondNorm Φ`. -/
theorem diamondNorm_comp_le_mul {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    PaperLib.QuantumChannel.diamondNorm (Ψ.comp Φ) ≤
      PaperLib.QuantumChannel.diamondNorm Ψ * PaperLib.QuantumChannel.diamondNorm Φ := by
  classical
  rw [PaperLib.QuantumChannel.diamondNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  rw [PaperLib.QuantumChannel.tensorId_comp, LinearMap.comp_apply]
  calc (PaperLib.QuantumChannel.tensorId A Ψ (PaperLib.QuantumChannel.tensorId A Φ X)).traceNorm
      ≤ PaperLib.QuantumChannel.diamondNorm Ψ *
          (PaperLib.QuantumChannel.tensorId A Φ X).traceNorm :=
        traceNorm_tensorId_le_diamondNorm_mul_general Ψ _
    _ ≤ PaperLib.QuantumChannel.diamondNorm Ψ * PaperLib.QuantumChannel.diamondNorm Φ :=
        mul_le_mul_of_nonneg_left
          (PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one Φ hX)
          (PaperLib.QuantumChannel.diamondNorm_nonneg Ψ)

private def swapSubmatrixEquiv (α β : Type*) :
    Matrix (α × β) (α × β) ℂ ≃ₗ[ℂ] Matrix (β × α) (β × α) ℂ where
  toFun M := M.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)
  map_add' M N := rfl
  map_smul' c M := rfl
  invFun M := M.submatrix (Equiv.prodComm α β) (Equiv.prodComm α β)
  left_inv M := by ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  right_inv M := by ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; rfl

/-- The **tensor product of linear superoperators**
$\Phi_1 \otimes \Phi_2 : M_{A_1 \times A_2}(\mathbb{C}) \to M_{B_1 \times B_2}(\mathbb{C})$,
constructed as the composition
$(\mathrm{id}_{B_1} \otimes \Phi_2) \circ (\Phi_1 \otimes \mathrm{id}_{A_2})$. -/
def channelTensor {A₁ B₁ A₂ B₂ : Type*}
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    Matrix (A₁ × A₂) (A₁ × A₂) ℂ →ₗ[ℂ] Matrix (B₁ × B₂) (B₁ × B₂) ℂ :=
  (PaperLib.QuantumChannel.tensorId B₁ Φ₂).comp
    ((swapSubmatrixEquiv A₂ B₁).toLinearMap.comp
      ((PaperLib.QuantumChannel.tensorId A₂ Φ₁).comp (swapSubmatrixEquiv A₁ A₂).toLinearMap))

/-- Blockwise evaluation formula for `channelTensor Φ₁ Φ₂`. -/
theorem channelTensor_apply {A₁ B₁ A₂ B₂ : Type*}
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ)
    (M : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) (p q : B₁ × B₂) :
    channelTensor Φ₁ Φ₂ M p q =
      Φ₂ (Matrix.of fun a₂ a₂' ↦
        Φ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂')) p.1 q.1) p.2 q.2 := by
  rfl

/-- `channelTensor Φ₁ Φ₂` maps Kronecker products `M₁ ⊗ₖ M₂` to `Φ₁ M₁ ⊗ₖ Φ₂ M₂`. -/
@[simp, grind =]
theorem channelTensor_kronecker {A₁ B₁ A₂ B₂ : Type*}
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ)
    (M₁ : Matrix A₁ A₁ ℂ) (M₂ : Matrix A₂ A₂ ℂ) :
    channelTensor Φ₁ Φ₂ (M₁ ⊗ₖ M₂) = Φ₁ M₁ ⊗ₖ Φ₂ M₂ := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  rw [channelTensor_apply]
  dsimp only
  have hinner (a₂ a₂' : A₂) :
      Matrix.of (fun a₁ a₁' ↦ (M₁ ⊗ₖ M₂) (a₁, a₂) (a₁', a₂')) = M₂ a₂ a₂' • M₁ := by
    ext a₁ a₁'; simp [mul_comm]
  have houter : (Matrix.of fun a₂ a₂' ↦
      Φ₁ (Matrix.of fun a₁ a₁' ↦ (M₁ ⊗ₖ M₂) (a₁, a₂) (a₁', a₂')) b₁ b₁') =
      Φ₁ M₁ b₁ b₁' • M₂ := by
    ext a₂ a₂'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hinner a₂ a₂', map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [houter, map_smul, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply]

/-- Complete positivity is preserved under `channelTensor`. -/
theorem isCompletelyPositive_channelTensor {A₁ B₁ A₂ B₂ : Type*}
    [Finite A₁] [Finite B₁] [Finite A₂] [Finite B₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : PaperLib.QuantumChannel.IsCompletelyPositive Φ₁)
    (hΦ₂ : PaperLib.QuantumChannel.IsCompletelyPositive Φ₂) :
    PaperLib.QuantumChannel.IsCompletelyPositive (channelTensor Φ₁ Φ₂) := by
  classical
  rw [PaperLib.QuantumChannel.isCompletelyPositive_iff]
  intro k M hM
  let eIn : (Fin k × A₂) × A₁ ≃ Fin k × (A₁ × A₂) :=
    ((Equiv.prodAssoc (Fin k) A₂ A₁).trans (Equiv.prodCongrRight fun _ ↦ Equiv.prodComm A₂ A₁))
  let eMid : (Fin k × B₁) × A₂ ≃ (Fin k × A₂) × B₁ :=
    (Equiv.prodAssoc (Fin k) B₁ A₂).trans
      ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm B₁ A₂).trans
        (Equiv.prodAssoc (Fin k) A₂ B₁).symm)
  let eOut : Fin k × (B₁ × B₂) ≃ (Fin k × B₁) × B₂ :=
    (Equiv.prodAssoc (Fin k) B₁ B₂).symm
  have hfact : PaperLib.QuantumChannel.tensorId (Fin k) (channelTensor Φ₁ Φ₂) M =
      (PaperLib.QuantumChannel.tensorId (Fin k × B₁) Φ₂
        ((PaperLib.QuantumChannel.tensorId (Fin k × A₂) Φ₁
          (M.submatrix eIn eIn)).submatrix eMid eMid)).submatrix eOut eOut := by
    ext ⟨i, b₁, b₂⟩ ⟨j, b₁', b₂'⟩
    rfl
  rw [hfact]
  have h1 : (M.submatrix eIn eIn).PosSemidef := hM.submatrix eIn
  have h2 := (hΦ₁.tensorId (Fin k × A₂)).posSemidef h1
  have h3 := h2.submatrix eMid
  have h4 := (hΦ₂.tensorId (Fin k × B₁)).posSemidef h3
  exact h4.submatrix eOut

/-- Trace preservation is preserved under `channelTensor`. -/
theorem isTracePreserving_channelTensor {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : PaperLib.QuantumChannel.IsTracePreserving Φ₁)
    (hΦ₂ : PaperLib.QuantumChannel.IsTracePreserving Φ₂) :
    PaperLib.QuantumChannel.IsTracePreserving (channelTensor Φ₁ Φ₂) := by
  intro M
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, channelTensor_apply]
  have h1 (b₁ : B₁) : (∑ b₂ : B₂,
      Φ₂ (Matrix.of fun a₂ a₂' ↦
        Φ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂')) b₁ b₁) b₂ b₂) =
      ∑ a₂ : A₂, Φ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂)) b₁ b₁ :=
    hΦ₂ (Matrix.of fun a₂ a₂' ↦ Φ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂')) b₁ b₁)
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 (a₂ : A₂) : (∑ b₁ : B₁, Φ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂)) b₁ b₁) =
      ∑ a₁ : A₁, M (a₁, a₂) (a₁, a₂) :=
    hΦ₁ (Matrix.of fun a₁ a₁' ↦ M (a₁, a₂) (a₁', a₂))
  simp_rw [h2]
  exact Finset.sum_comm

/-- `PaperLib.QuantumChannel.IsCPTP` is preserved under `channelTensor`. -/
theorem isCPTP_channelTensor {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    {Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ₁ : PaperLib.QuantumChannel.IsCPTP Φ₁) (hΦ₂ : PaperLib.QuantumChannel.IsCPTP Φ₂) :
    PaperLib.QuantumChannel.IsCPTP (channelTensor Φ₁ Φ₂) :=
  ⟨isCompletelyPositive_channelTensor hΦ₁.1 hΦ₂.1, isTracePreserving_channelTensor hΦ₁.2 hΦ₂.2⟩

/-- **Tensor submultiplicativity of the diamond norm**: for all linear superoperators
$\Phi_1 : M_{A_1}(\mathbb{C}) \to M_{B_1}(\mathbb{C})$ and
$\Phi_2 : M_{A_2}(\mathbb{C}) \to M_{B_2}(\mathbb{C})$,
`diamondNorm (channelTensor Φ₁ Φ₂) ≤ diamondNorm Φ₁ * diamondNorm Φ₂`. -/
theorem diamondNorm_submultiplicative_tensor {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    PaperLib.QuantumChannel.diamondNorm (channelTensor Φ₁ Φ₂) ≤
      PaperLib.QuantumChannel.diamondNorm Φ₁ * PaperLib.QuantumChannel.diamondNorm Φ₂ := by
  classical
  rw [PaperLib.QuantumChannel.diamondNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  let C := A₁ × A₂
  let eIn : (C × A₂) × A₁ ≃ C × (A₁ × A₂) :=
    (Equiv.prodAssoc C A₂ A₁).trans (Equiv.prodCongrRight fun _ ↦ Equiv.prodComm A₂ A₁)
  let eMid : (C × B₁) × A₂ ≃ (C × A₂) × B₁ :=
    (Equiv.prodAssoc C B₁ A₂).trans
      ((Equiv.prodCongrRight fun _ ↦ Equiv.prodComm B₁ A₂).trans
        (Equiv.prodAssoc C A₂ B₁).symm)
  let eOut : C × (B₁ × B₂) ≃ (C × B₁) × B₂ :=
    (Equiv.prodAssoc C B₁ B₂).symm
  have hfact : PaperLib.QuantumChannel.tensorId C (channelTensor Φ₁ Φ₂) X =
      (PaperLib.QuantumChannel.tensorId (C × B₁) Φ₂
        ((PaperLib.QuantumChannel.tensorId (C × A₂) Φ₁
          (X.submatrix eIn eIn)).submatrix eMid eMid)).submatrix eOut eOut := by
    ext ⟨c, b₁, b₂⟩ ⟨c', b₁', b₂'⟩
    rfl
  rw [hfact, Matrix.traceNorm_submatrix_equiv eOut eOut]
  calc (PaperLib.QuantumChannel.tensorId (C × B₁) Φ₂
          ((PaperLib.QuantumChannel.tensorId (C × A₂) Φ₁
            (X.submatrix eIn eIn)).submatrix eMid eMid)).traceNorm
      ≤ PaperLib.QuantumChannel.diamondNorm Φ₂ *
          ((PaperLib.QuantumChannel.tensorId (C × A₂) Φ₁
            (X.submatrix eIn eIn)).submatrix eMid eMid).traceNorm :=
        traceNorm_tensorId_le_diamondNorm_mul_general Φ₂ _
    _ = PaperLib.QuantumChannel.diamondNorm Φ₂ *
          (PaperLib.QuantumChannel.tensorId (C × A₂) Φ₁ (X.submatrix eIn eIn)).traceNorm := by
        rw [Matrix.traceNorm_submatrix_equiv eMid eMid]
    _ ≤ PaperLib.QuantumChannel.diamondNorm Φ₂ *
          (PaperLib.QuantumChannel.diamondNorm Φ₁ * (X.submatrix eIn eIn).traceNorm) :=
        mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul_general Φ₁ _)
          (PaperLib.QuantumChannel.diamondNorm_nonneg Φ₂)
    _ = PaperLib.QuantumChannel.diamondNorm Φ₂ *
          (PaperLib.QuantumChannel.diamondNorm Φ₁ * X.traceNorm) := by
        rw [Matrix.traceNorm_submatrix_equiv eIn eIn]
    _ ≤ PaperLib.QuantumChannel.diamondNorm Φ₂ * (PaperLib.QuantumChannel.diamondNorm Φ₁ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hX (PaperLib.QuantumChannel.diamondNorm_nonneg Φ₁))
          (PaperLib.QuantumChannel.diamondNorm_nonneg Φ₂)
    _ = PaperLib.QuantumChannel.diamondNorm Φ₁ * PaperLib.QuantumChannel.diamondNorm Φ₂ := by ring

/-- **Exact tensor multiplicativity (stability) of the diamond norm**:
`diamondNorm (channelTensor Φ₁ Φ₂) = diamondNorm Φ₁ * diamondNorm Φ₂`. -/
theorem diamondNorm_channelTensor_eq_mul {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Φ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    PaperLib.QuantumChannel.diamondNorm (channelTensor Φ₁ Φ₂) =
      PaperLib.QuantumChannel.diamondNorm Φ₁ * PaperLib.QuantumChannel.diamondNorm Φ₂ := by
  classical
  refine le_antisymm (diamondNorm_submultiplicative_tensor Φ₁ Φ₂) ?_
  obtain ⟨X₁, hX₁, hmax₁⟩ := PaperLib.QuantumChannel.exists_traceNorm_le_one_diamondNorm_eq Φ₁
  obtain ⟨X₂, hX₂, hmax₂⟩ := PaperLib.QuantumChannel.exists_traceNorm_le_one_diamondNorm_eq Φ₂
  let eIn : (A₁ × A₂) × (A₁ × A₂) ≃ (A₁ × A₁) × (A₂ × A₂) := Equiv.prodProdProdComm A₁ A₂ A₁ A₂
  let eOut : (A₁ × A₂) × (B₁ × B₂) ≃ (A₁ × B₁) × (A₂ × B₂) := Equiv.prodProdProdComm A₁ A₂ B₁ B₂
  let X : Matrix ((A₁ × A₂) × (A₁ × A₂)) ((A₁ × A₂) × (A₁ × A₂)) ℂ :=
    (X₁ ⊗ₖ X₂).submatrix eIn eIn
  have hX_norm : X.traceNorm ≤ 1 := by
    dsimp only [X]
    rw [Matrix.traceNorm_submatrix_equiv eIn eIn, traceNorm_kronecker]
    calc X₁.traceNorm * X₂.traceNorm
        ≤ 1 * 1 := mul_le_mul hX₁ hX₂ (Matrix.traceNorm_nonneg X₂) zero_le_one
      _ = 1 := one_mul 1
  have hout : PaperLib.QuantumChannel.tensorId (A₁ × A₂) (channelTensor Φ₁ Φ₂) X =
      (PaperLib.QuantumChannel.tensorId A₁ Φ₁ X₁ ⊗ₖ
        PaperLib.QuantumChannel.tensorId A₂ Φ₂ X₂).submatrix eOut eOut := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
    rw [PaperLib.QuantumChannel.tensorId_apply, channelTensor_apply]
    dsimp only [Matrix.of_apply]
    have hinner (y₂ y₂' : A₂) :
        (Matrix.of fun y₁ y₁' : A₁ ↦
          X ((a₁, a₂), (y₁, y₂)) ((a₁', a₂'), (y₁', y₂'))) =
        X₂ (a₂, y₂) (a₂', y₂') • Matrix.of (fun y₁ y₁' : A₁ ↦ X₁ (a₁, y₁) (a₁', y₁')) := by
      ext y₁ y₁'
      simp [X, eIn, Equiv.prodProdProdComm, mul_comm]
    have houter : (Matrix.of fun y₂ y₂' : A₂ ↦
        Φ₁ (Matrix.of fun y₁ y₁' : A₁ ↦
          X ((a₁, a₂), (y₁, y₂)) ((a₁', a₂'), (y₁', y₂'))) b₁ b₁') =
        PaperLib.QuantumChannel.tensorId A₁ Φ₁ X₁ (a₁, b₁) (a₁', b₁') •
          Matrix.of (fun y₂ y₂' : A₂ ↦ X₂ (a₂, y₂) (a₂', y₂')) := by
      ext y₂ y₂'
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hinner y₂ y₂', map_smul, Matrix.smul_apply, smul_eq_mul,
        PaperLib.QuantumChannel.tensorId_apply, mul_comm]
    rw [houter, map_smul, Matrix.smul_apply, smul_eq_mul]
    simp [eOut, Equiv.prodProdProdComm, PaperLib.QuantumChannel.tensorId_apply]
  have htn_out :
      (PaperLib.QuantumChannel.tensorId (A₁ × A₂) (channelTensor Φ₁ Φ₂) X).traceNorm =
      PaperLib.QuantumChannel.diamondNorm Φ₁ * PaperLib.QuantumChannel.diamondNorm Φ₂ := by
    rw [hout, Matrix.traceNorm_submatrix_equiv eOut eOut, traceNorm_kronecker, hmax₁, hmax₂]
  rw [← htn_out]
  exact PaperLib.QuantumChannel.traceNorm_tensorId_le_diamondNorm_of_traceNorm_le_one
    (channelTensor Φ₁ Φ₂) hX_norm

end DiamondAncillaAndTensor

/-! ### Section 5: Fuchs–van de Graaf Sandwich and Concrete Qubit Witnesses -/

section FuchsVanDeGraafAndWitnesses

/-- **Fuchs–van de Graaf two-sided fidelity–trace-distance sandwich**: for any two density matrices
$\rho, \sigma \in \mathcal{D}(m)$ over `[RCLike 𝕜]`,
`1 - √(quantumFidelity ρ σ) ≤ traceDist ρ σ ≤ √(1 - quantumFidelity ρ σ)`. -/
theorem fuchsVanDeGraaf_fidelity_traceDist_sandwich {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    1 - Real.sqrt (Matrix.quantumFidelity ρ σ) ≤ Matrix.traceDist ρ σ ∧
      Matrix.traceDist ρ σ ≤ Real.sqrt (1 - Matrix.quantumFidelity ρ σ) := by
  rw [Matrix.sqrt_quantumFidelity]
  exact ⟨hρ.one_sub_rootFidelity_le_traceDist hσ,
    hρ.traceDist_le_sqrt_one_sub_quantumFidelity hσ⟩

/-- Equivalent Fuchs–van de Graaf root-fidelity bounds
`(1 - traceDist ρ σ)^2 ≤ quantumFidelity ρ σ ≤ 1 - traceDist ρ σ ^ 2`. -/
theorem fuchsVanDeGraaf_rootFidelity_bounds {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (1 - Matrix.traceDist ρ σ) ^ 2 ≤ Matrix.quantumFidelity ρ σ ∧
      Matrix.quantumFidelity ρ σ ≤ 1 - Matrix.traceDist ρ σ ^ 2 := by
  have h1 := hρ.one_sub_rootFidelity_le_traceDist hσ
  have h2 := hρ.traceDist_le_sqrt_one_sub_quantumFidelity hσ
  have htd_le_one : Matrix.traceDist ρ σ ≤ 1 := hρ.traceDist_le_one hσ
  have htd_nn : 0 ≤ Matrix.traceDist ρ σ := Matrix.traceDist_nonneg ρ σ
  have hqf_le_one : Matrix.quantumFidelity ρ σ ≤ 1 := hρ.quantumFidelity_le_one hσ
  refine ⟨?_, ?_⟩
  · rw [Matrix.quantumFidelity_def]
    exact pow_le_pow_left₀ (sub_nonneg.mpr htd_le_one) (by linarith) 2
  · have hsq : Matrix.traceDist ρ σ ^ 2 ≤ 1 - Matrix.quantumFidelity ρ σ := by
      calc Matrix.traceDist ρ σ ^ 2
          ≤ Real.sqrt (1 - Matrix.quantumFidelity ρ σ) ^ 2 := pow_le_pow_left₀ htd_nn h2 2
        _ = 1 - Matrix.quantumFidelity ρ σ := Real.sq_sqrt (sub_nonneg.mpr hqf_le_one)
    linarith

/-- Operational channel distinguishability bound: for any two CPTP maps
$\Phi, \Psi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, any finite ancilla $C$, and any bipartite
density matrix $\rho \in \mathcal{D}(C \times A)$,
`traceDist ((id_C ⊗ Φ)(ρ)) ((id_C ⊗ Ψ)(ρ)) ≤ (1 / 2) * diamondNorm (Φ - Ψ)`. -/
theorem traceDist_tensorId_cptp_le {C A B : Type*} [Fintype C] [DecidableEq C]
    [Fintype A] [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {ρ : Matrix (C × A) (C × A) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.traceDist (PaperLib.QuantumChannel.tensorId C Φ ρ)
      (PaperLib.QuantumChannel.tensorId C Ψ ρ) ≤
      (1 / 2 : ℝ) * PaperLib.QuantumChannel.diamondNorm (Φ - Ψ) := by
  classical
  have hsub : PaperLib.QuantumChannel.tensorId C Φ ρ - PaperLib.QuantumChannel.tensorId C Ψ ρ =
      PaperLib.QuantumChannel.tensorId C (Φ - Ψ) ρ := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩; simp [PaperLib.QuantumChannel.tensorId_apply]
  have htn_ρ : ρ.traceNorm = 1 := by
    rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]
  rw [traceDist_eq_half_traceNorm_sub, hsub]
  have h := traceNorm_tensorId_le_diamondNorm_mul_general (Φ - Ψ) ρ
  rw [htn_ρ, mul_one] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Concrete `Fin 2` qubit witness simultaneously certifying:
1. two pure states saturating the upper Fuchs–van de Graaf bound and Helstrom probability
   $\frac{1}{2} + \frac{\sqrt{2}}{4}$;
2. two mixed/pure states with strict two-sided Fuchs–van de Graaf inequalities; and
3. exact tensor multiplicativity
   `diamondNorm (channelTensor (transposeMap (Fin 2)) (transposeMap (Fin 2))) = 4`. -/
private theorem exists_qubit_diamond_helstrom_fuchs_witness :
    (∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        Matrix.traceDist ρ σ = Real.sqrt (1 - Matrix.quantumFidelity ρ σ) ∧
        helstromSuccessProb ρ σ (Matrix.helstromProjector ρ σ) = 1 / 2 + Real.sqrt 2 / 4) ∧
    (∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        1 - Real.sqrt (Matrix.quantumFidelity ρ σ) < Matrix.traceDist ρ σ ∧
        Matrix.traceDist ρ σ < Real.sqrt (1 - Matrix.quantumFidelity ρ σ)) ∧
    PaperLib.QuantumChannel.diamondNorm
        (channelTensor (PaperLib.QuantumChannel.transposeMap (Fin 2))
          (PaperLib.QuantumChannel.transposeMap (Fin 2))) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ρ, σ, hρ, hσ, _, htd, heq⟩ :=
      Matrix.exists_pure_traceDist_eq_sqrt_one_sub_quantumFidelity_fin_two
    refine ⟨ρ, σ, hρ, hσ, heq, ?_⟩
    rw [helstromSuccessProb_helstromProjector hρ hσ, htd]
    ring
  · obtain ⟨ρ, σ, hρ, hσ, _, _, _, hlt₁, hlt₂⟩ := Matrix.exists_strict_fuchs_van_de_graaf_fin_two
    refine ⟨ρ, σ, hρ, hσ, ?_, hlt₂⟩
    rwa [Matrix.sqrt_quantumFidelity]
  · rw [diamondNorm_channelTensor_eq_mul, PaperLib.QuantumChannel.diamondNorm_transposeMap_fin_two]
    norm_num

end FuchsVanDeGraafAndWitnesses

end PaperLib.InformationTheory.Quantum.ChannelInterop
