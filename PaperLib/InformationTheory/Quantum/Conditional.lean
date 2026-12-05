module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basis

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Conditional Quantum Entropy, Tripartite Marginals, and Classical-Quantum Bounds

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops diagonal and Kronecker-product von Neumann entropy identities, conditional von Neumann
entropy `S(A | B)_ρ`, tripartite reduced states and conditional quantum mutual information
`I(A : B | C)_ρ`, the Umegaki relative-entropy representation `D(ρ ‖ ρ_A ⊗ₖ ρ_B) = I(A : B)_ρ`,
classical-quantum ensembles (Holevo's χ identity, conditional mutual information decomposition,
and the register dimension bound), and the classical diagonal bridge to Fano's inequality.

## Main declarations

- **Diagonal & Kronecker**: `isDensityMatrix_diagonal_ofReal_iff`,
  `vonNeumannEntropy_diagonal_ofReal`, `IsHermitian.vonNeumannEntropy_kronecker`,
  `IsDensityMatrix.vonNeumannEntropy_kronecker`, `IsDensityMatrix.quantumMutualInfo_kronecker`.
- **Conditional entropy**: `condVonNeumannEntropy`, `condVonNeumannEntropyTwo`,
  `condVonNeumannEntropy_kronecker`, `quantumMutualInfo_eq_sub_condVonNeumannEntropy`,
  `IsDensityMatrix.condVonNeumannEntropy_le_left`,
  `IsDensityMatrix.condVonNeumannEntropyTwo_le_logb_card`.
- **Tripartite marginals & CMI**: `marginalAB`, `marginalAC`, `marginalBC`, `marginalA`,
  `marginalB`, `marginalC`, `condQuantumMutualInfo`, `condQuantumMutualInfoTwo`,
  `PosSemidef.condQuantumMutualInfo_nonneg`, `quantumMutualInfo_eq_add_condQuantumMutualInfo`,
  `quantumMutualInfo_prod_left_eq_add_condQuantumMutualInfo`, `condQuantumMutualInfo_comm`,
  `condQuantumMutualInfo_eq_condVonNeumannEntropy_sub`.
- **Relative entropy**: `PosSemidef.ker_kronecker_partialTrace_le`,
  `PosSemidef.relativeEntropy_eq_quantumMutualInfo`,
  `IsDensityMatrix.quantumMutualInfo_eq_toReal_relativeEntropy`.
- **Classical-quantum & Fano**: `classicalQuantumState`, `classicalTripartiteState`,
  `vonNeumannEntropy_classicalQuantumState`, `quantumMutualInfo_classicalQuantumState`,
  `condVonNeumannEntropy_classicalQuantumState`, `condQuantumMutualInfo_classicalQuantumState`,
  `IsDensityMatrix.condQuantumMutualInfoTwo_le_logb_card_of_classical`,
  `condVonNeumannEntropy_diagonal`, `condVonNeumannEntropyTwo_diagonal_le_fano`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix

namespace Matrix

/-! ### Section 1: Diagonal Matrices and Kronecker-Product Entropy -/

section DiagonalAndKronecker

variable {𝕜 α β : Type*} [RCLike 𝕜]

/-- A real diagonal matrix `diagonal fun i ↦ (d i : 𝕜)` is a density matrix iff every entry
`d i` is nonnegative and `∑ i, d i = 1`. -/
theorem isDensityMatrix_diagonal_ofReal_iff [Fintype α] [DecidableEq α] (d : α → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsDensityMatrix ↔ (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 1 := by
  rw [isDensityMatrix_iff, posSemidef_diagonal_iff, trace_diagonal]
  simp only [RCLike.ofReal_nonneg, ← RCLike.ofReal_sum]
  exact and_congr_right fun _ ↦ by rw [← RCLike.ofReal_one (K := 𝕜), RCLike.ofReal_inj]

/-- Von Neumann entropy of a real diagonal matrix equals `∑ i, Real.negMulLog (d i)`. -/
theorem vonNeumannEntropy_diagonal_ofReal [Fintype α] [DecidableEq α] (d : α → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  have hD : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hD.vonNeumannEntropy_eq_sum_negMulLog]
  have hroots : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)] at h1
    exact Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜)) (by
      simpa [Multiset.map_map, Function.comp_def] using h1.symm)
  simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using
    congrArg (fun s : Multiset ℝ ↦ (s.map Real.negMulLog).sum) hroots

/-- Base-2 von Neumann entropy of a real diagonal matrix. -/
theorem vonNeumannEntropyTwo_diagonal [Fintype α] [DecidableEq α] (d : α → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).vonNeumannEntropyTwo =
      (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  rw [vonNeumannEntropyTwo_def, vonNeumannEntropy_diagonal_ofReal]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Kronecker entropy identity for Hermitian matrices**:
`S(A ⊗ₖ B) = (re Tr A) * S(B) + S(A) * (re Tr B)`. -/
theorem IsHermitian.vonNeumannEntropy_kronecker {A : Matrix α α 𝕜} {B : Matrix β β 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).vonNeumannEntropy =
      RCLike.re A.trace * B.vonNeumannEntropy + A.vonNeumannEntropy * RCLike.re B.trace := by
  let U : Matrix α α 𝕜 := hA.eigenvectorUnitary
  let V : Matrix β β 𝕜 := hB.eigenvectorUnitary
  let DA : Matrix α α 𝕜 := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let DB : Matrix β β 𝕜 := diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV1 : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUV1 : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU1, hV1, one_kronecker_one]
  have hspec : A ⊗ₖ B = (U ⊗ₖ V) * (DA ⊗ₖ DB) * (U ⊗ₖ V)ᴴ := by
    have hA_eq : A = U * DA * Uᴴ := by
      simpa [U, DA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA.spectral_theorem
    have hB_eq : B = V * DB * Vᴴ := by
      simpa [V, DB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hB.spectral_theorem
    conv_lhs => rw [hA_eq, hB_eq]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have hdiag : DA ⊗ₖ DB =
      diagonal fun p : α × β ↦ ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : 𝕜) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [DA, DB, ha, hb, Prod.ext_iff, RCLike.ofReal_mul]
  rw [hspec, vonNeumannEntropy_conj_of_conjTranspose_mul_self hUV1, hdiag,
    vonNeumannEntropy_diagonal_ofReal]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib]
  have hsumA : ∑ a : α, hA.eigenvalues a = RCLike.re A.trace := by
    simp [hA.trace_eq_sum_eigenvalues]
  have hsumB : ∑ b : β, hB.eigenvalues b = RCLike.re B.trace := by
    simp [hB.trace_eq_sum_eigenvalues]
  have hS1 : ∑ p : α × β, hB.eigenvalues p.2 * Real.negMulLog (hA.eigenvalues p.1) =
      A.vonNeumannEntropy * RCLike.re B.trace := by
    simp only [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum, hsumB, ← hA.vonNeumannEntropy_eq_sum_negMulLog, mul_comm]
  have hS2 : ∑ p : α × β, hA.eigenvalues p.1 * Real.negMulLog (hB.eigenvalues p.2) =
      RCLike.re A.trace * B.vonNeumannEntropy := by
    simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum, hsumA, ← hB.vonNeumannEntropy_eq_sum_negMulLog]
  rw [hS1, hS2, add_comm]

/-- **Kronecker entropy identity for positive semidefinite matrices**. -/
private theorem PosSemidef.vonNeumannEntropy_kronecker {A : Matrix α α 𝕜} {B : Matrix β β 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).vonNeumannEntropy =
      RCLike.re A.trace * B.vonNeumannEntropy + A.vonNeumannEntropy * RCLike.re B.trace :=
  hA.isHermitian.vonNeumannEntropy_kronecker hB.isHermitian

/-- **Additivity of von Neumann entropy on product states**: `S(ρ ⊗ₖ σ) = S(ρ) + S(σ)`. -/
private theorem IsDensityMatrix.vonNeumannEntropy_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropy = ρ.vonNeumannEntropy + σ.vonNeumannEntropy := by
  rw [hρ.posSemidef.vonNeumannEntropy_kronecker hσ.posSemidef, hρ.re_trace, hσ.re_trace,
    one_mul, mul_one, add_comm]

/-- **Additivity of base-2 von Neumann entropy on product states**: `S₂(ρ ⊗ₖ σ) = S₂(ρ) + S₂(σ)`.
-/
theorem IsDensityMatrix.vonNeumannEntropyTwo_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).vonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo + σ.vonNeumannEntropyTwo := by
  simp only [vonNeumannEntropyTwo_def, hρ.vonNeumannEntropy_kronecker hσ, add_div]

/-- A product density matrix `ρ ⊗ₖ σ` has zero quantum mutual information. -/
theorem IsDensityMatrix.quantumMutualInfo_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : (ρ ⊗ₖ σ).quantumMutualInfo = 0 := by
  rw [quantumMutualInfo_def, partialTraceRight_kronecker, partialTraceLeft_kronecker,
    hρ.trace, hσ.trace, one_smul, one_smul, hρ.vonNeumannEntropy_kronecker hσ]; ring

/-- A product density matrix `ρ ⊗ₖ σ` has zero base-2 quantum mutual information. -/
theorem IsDensityMatrix.quantumMutualInfoTwo_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) : (ρ ⊗ₖ σ).quantumMutualInfoTwo = 0 := by
  rw [quantumMutualInfoTwo_eq_div_log_two, hρ.quantumMutualInfo_kronecker hσ, zero_div]

end DiagonalAndKronecker

/-! ### Section 2: Conditional von Neumann Entropy -/

section CondVonNeumannEntropy

variable {𝕜 α β α' β' : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The *conditional von Neumann entropy* `S(A | B)_ρ = S(AB)_ρ - S(B)_ρ` (in nats). -/
def condVonNeumannEntropy (ρ : Matrix (α × β) (α × β) 𝕜) : ℝ :=
  ρ.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy

/-- Definitional expansion of `Matrix.condVonNeumannEntropy`. -/
theorem condVonNeumannEntropy_def (ρ : Matrix (α × β) (α × β) 𝕜) :
    ρ.condVonNeumannEntropy = ρ.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy := by rfl

/-- The *base-2 conditional von Neumann entropy* `S₂(A | B)_ρ = S(A | B)_ρ / log 2` (in bits). -/
def condVonNeumannEntropyTwo (ρ : Matrix (α × β) (α × β) 𝕜) : ℝ :=
  ρ.condVonNeumannEntropy / Real.log 2

/-- Definitional expansion of `Matrix.condVonNeumannEntropyTwo`. -/
theorem condVonNeumannEntropyTwo_def (ρ : Matrix (α × β) (α × β) 𝕜) :
    ρ.condVonNeumannEntropyTwo = ρ.condVonNeumannEntropy / Real.log 2 := by rfl

/-- Base-2 conditional von Neumann entropy equals `S₂(AB)_ρ - S₂(B)_ρ`. -/
theorem condVonNeumannEntropyTwo_eq_sub (ρ : Matrix (α × β) (α × β) 𝕜) :
    ρ.condVonNeumannEntropyTwo =
      ρ.vonNeumannEntropyTwo - ρ.partialTraceLeft.vonNeumannEntropyTwo := by
  simp only [condVonNeumannEntropyTwo_def, condVonNeumannEntropy_def, vonNeumannEntropyTwo_def]
  ring

/-- Conditional von Neumann entropy of the zero matrix vanishes. -/
@[simp] theorem condVonNeumannEntropy_zero :
    (0 : Matrix (α × β) (α × β) 𝕜).condVonNeumannEntropy = 0 := by
  simp [condVonNeumannEntropy_def]

/-- Base-2 conditional von Neumann entropy of the zero matrix vanishes. -/
@[simp] theorem condVonNeumannEntropyTwo_zero :
    (0 : Matrix (α × β) (α × β) 𝕜).condVonNeumannEntropyTwo = 0 := by
  simp [condVonNeumannEntropyTwo_def]

/-- Reindexing both factors preserves conditional von Neumann entropy. -/
@[grind =] theorem condVonNeumannEntropy_submatrix_equiv [Fintype α'] [DecidableEq α']
    [Fintype β'] [DecidableEq β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β)
    (ρ : Matrix (α × β) (α × β) 𝕜) :
    (ρ.submatrix (e₁.prodCongr e₂) (e₁.prodCongr e₂)).condVonNeumannEntropy =
      ρ.condVonNeumannEntropy := by
  have hL : (ρ.submatrix (e₁.prodCongr e₂) (e₁.prodCongr e₂)).partialTraceLeft =
      ρ.partialTraceLeft.submatrix e₂ e₂ := by
    ext b₁ b₂; simp only [partialTraceLeft_apply, submatrix_apply, Equiv.prodCongr_apply]
    exact Equiv.sum_comp e₁ fun a ↦ ρ (a, e₂ b₁) (a, e₂ b₂)
  rw [condVonNeumannEntropy_def, condVonNeumannEntropy_def, hL,
    vonNeumannEntropy_submatrix_equiv, vonNeumannEntropy_submatrix_equiv]

/-- Reindexing both factors preserves base-2 conditional von Neumann entropy. -/
@[grind =] theorem condVonNeumannEntropyTwo_submatrix_equiv [Fintype α'] [DecidableEq α']
    [Fintype β'] [DecidableEq β'] (e₁ : α' ≃ α) (e₂ : β' ≃ β)
    (ρ : Matrix (α × β) (α × β) 𝕜) :
    (ρ.submatrix (e₁.prodCongr e₂) (e₁.prodCongr e₂)).condVonNeumannEntropyTwo =
      ρ.condVonNeumannEntropyTwo := by
  rw [condVonNeumannEntropyTwo_def, condVonNeumannEntropyTwo_def,
    condVonNeumannEntropy_submatrix_equiv]

/-- Conditional von Neumann entropy of a product state `ρ ⊗ₖ σ` equals `S(ρ)`. -/
theorem condVonNeumannEntropy_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).condVonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [condVonNeumannEntropy_def, hρ.vonNeumannEntropy_kronecker hσ, partialTraceLeft_kronecker,
    hρ.trace, one_smul, add_sub_cancel_right]

/-- Base-2 conditional von Neumann entropy of a product state `ρ ⊗ₖ σ` equals `S₂(ρ)`. -/
theorem condVonNeumannEntropyTwo_kronecker {ρ : Matrix α α 𝕜} {σ : Matrix β β 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).condVonNeumannEntropyTwo = ρ.vonNeumannEntropyTwo := by
  rw [condVonNeumannEntropyTwo_def, condVonNeumannEntropy_kronecker hρ hσ,
    vonNeumannEntropyTwo_def]

/-- Bipartite quantum mutual information identity `I(A : B)_ρ = S(A)_ρ - S(A | B)_ρ`. -/
theorem quantumMutualInfo_eq_sub_condVonNeumannEntropy (ρ : Matrix (α × β) (α × β) 𝕜) :
    ρ.quantumMutualInfo = ρ.partialTraceRight.vonNeumannEntropy - ρ.condVonNeumannEntropy := by
  rw [quantumMutualInfo_def, condVonNeumannEntropy_def]; ring

/-- Base-2 bipartite quantum mutual information identity `I₂(A : B)_ρ = S₂(A)_ρ - S₂(A | B)_ρ`. -/
theorem quantumMutualInfoTwo_eq_sub_condVonNeumannEntropyTwo (ρ : Matrix (α × β) (α × β) 𝕜) :
    ρ.quantumMutualInfoTwo =
      ρ.partialTraceRight.vonNeumannEntropyTwo - ρ.condVonNeumannEntropyTwo := by
  rw [quantumMutualInfoTwo_def, condVonNeumannEntropyTwo_eq_sub]; ring

/-- Conditioning reduces von Neumann entropy: `S(A | B)_ρ ≤ S(A)_ρ` for density matrices. -/
theorem IsDensityMatrix.condVonNeumannEntropy_le_left {ρ : Matrix (α × β) (α × β) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.condVonNeumannEntropy ≤ ρ.partialTraceRight.vonNeumannEntropy := by
  linarith [hρ.quantumMutualInfo_nonneg, quantumMutualInfo_eq_sub_condVonNeumannEntropy ρ]

/-- Conditional von Neumann entropy is bounded above by `log |A|`. -/
theorem IsDensityMatrix.condVonNeumannEntropy_le_log_card {ρ : Matrix (α × β) (α × β) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.condVonNeumannEntropy ≤ Real.log (Fintype.card α) :=
  hρ.condVonNeumannEntropy_le_left.trans hρ.partialTraceRight.vonNeumannEntropy_le_log_card

/-- Base-2 conditional von Neumann entropy is bounded above by `log₂ |A|`. -/
theorem IsDensityMatrix.condVonNeumannEntropyTwo_le_logb_card {ρ : Matrix (α × β) (α × β) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.condVonNeumannEntropyTwo ≤ Real.logb 2 (Fintype.card α) := by
  rw [condVonNeumannEntropyTwo_def, Real.logb]
  exact div_le_div_of_nonneg_right
    hρ.condVonNeumannEntropy_le_log_card (Real.log_pos one_lt_two).le

end CondVonNeumannEntropy

/-! ### Section 3: Tripartite Marginals and Conditional Quantum Mutual Information -/

section TripartiteMarginals

variable {R 𝕜 α β γ : Type*}

section MarginalDefs

variable [AddCommMonoid R]

/-- The `AB` reduced operator `Tr_C(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalAB [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix (α × β) (α × β) R :=
  (ρ.submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)).partialTraceRight

/-- Definitional expansion of `Matrix.marginalAB`. -/
theorem marginalAB_def [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalAB =
      (ρ.submatrix (Equiv.prodAssoc α β γ) (Equiv.prodAssoc α β γ)).partialTraceRight := by rfl

/-- Entrywise evaluation of `Matrix.marginalAB`. -/
@[simp, grind =] theorem marginalAB_apply [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (p q : α × β) :
    ρ.marginalAB p q = ∑ c : γ, ρ (p.1, p.2, c) (q.1, q.2, c) := by simp [marginalAB_def]

/-- The `AC` reduced operator `Tr_B(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalAC [Fintype β] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix (α × γ) (α × γ) R :=
  (ρ.submatrix
    ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
    ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
    ).partialTraceRight

/-- Definitional expansion of `Matrix.marginalAC`. -/
theorem marginalAC_def [Fintype β] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalAC =
      (ρ.submatrix
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ((Equiv.prodAssoc α γ β).trans ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)))
        ).partialTraceRight := by rfl

/-- Entrywise evaluation of `Matrix.marginalAC`. -/
@[simp, grind =] theorem marginalAC_apply [Fintype β]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (p q : α × γ) :
    ρ.marginalAC p q = ∑ b : β, ρ (p.1, b, p.2) (q.1, b, q.2) := by simp [marginalAC_def]

/-- The `BC` reduced operator `Tr_A(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalBC [Fintype α] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix (β × γ) (β × γ) R :=
  ρ.partialTraceLeft

/-- Definitional expansion of `Matrix.marginalBC`. -/
theorem marginalBC_def [Fintype α] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalBC = ρ.partialTraceLeft := by rfl

/-- Entrywise evaluation of `Matrix.marginalBC`. -/
@[simp, grind =] theorem marginalBC_apply [Fintype α]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (p q : β × γ) :
    ρ.marginalBC p q = ∑ a : α, ρ (a, p.1, p.2) (a, q.1, q.2) := by simp [marginalBC_def]

/-- The `A` reduced operator `Tr_{BC}(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalA [Fintype β] [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix α α R :=
  ρ.partialTraceRight

/-- Definitional expansion of `Matrix.marginalA`. -/
theorem marginalA_def [Fintype β] [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalA = ρ.partialTraceRight := by rfl

/-- Entrywise evaluation of `Matrix.marginalA`. -/
@[simp, grind =] theorem marginalA_apply [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (a₁ a₂ : α) :
    ρ.marginalA a₁ a₂ = ∑ b : β, ∑ c : γ, ρ (a₁, b, c) (a₂, b, c) := by
  simp [marginalA_def, Fintype.sum_prod_type]

/-- The `B` reduced operator `Tr_{AC}(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalB [Fintype α] [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix β β R :=
  ρ.partialTraceLeft.partialTraceRight

/-- Definitional expansion of `Matrix.marginalB`. -/
theorem marginalB_def [Fintype α] [Fintype γ] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalB = ρ.partialTraceLeft.partialTraceRight := by rfl

/-- Entrywise evaluation of `Matrix.marginalB`. -/
@[simp, grind =] theorem marginalB_apply [Fintype α] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (b₁ b₂ : β) :
    ρ.marginalB b₁ b₂ = ∑ a : α, ∑ c : γ, ρ (a, b₁, c) (a, b₂, c) := by
  simp only [marginalB_def, partialTraceRight_apply, partialTraceLeft_apply]
  exact Finset.sum_comm

/-- The `C` reduced operator `Tr_{AB}(ρ)` of a tripartite matrix `ρ` indexed by `α × β × γ`. -/
def marginalC [Fintype α] [Fintype β] (ρ : Matrix (α × β × γ) (α × β × γ) R) : Matrix γ γ R :=
  ρ.partialTraceLeft.partialTraceLeft

/-- Definitional expansion of `Matrix.marginalC`. -/
theorem marginalC_def [Fintype α] [Fintype β] (ρ : Matrix (α × β × γ) (α × β × γ) R) :
    ρ.marginalC = ρ.partialTraceLeft.partialTraceLeft := by rfl

/-- Entrywise evaluation of `Matrix.marginalC`. -/
@[simp, grind =] theorem marginalC_apply [Fintype α] [Fintype β]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) (c₁ c₂ : γ) :
    ρ.marginalC c₁ c₂ = ∑ a : α, ∑ b : β, ρ (a, b, c₁) (a, b, c₂) := by
  simp only [marginalC_def, partialTraceLeft_apply]; exact Finset.sum_comm

end MarginalDefs

section MarginalProps

variable [AddCommMonoid R]

@[simp] theorem trace_marginalAB [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAB.trace = ρ.trace := by
  rw [marginalAB_def, trace_partialTraceRight]; simp only [trace, diag_apply, submatrix_apply]
  exact (Equiv.prodAssoc α β γ).sum_comp fun p ↦ ρ p p

@[simp] theorem trace_marginalAC [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAC.trace = ρ.trace := by
  rw [marginalAC_def, trace_partialTraceRight]; simp only [trace, diag_apply, submatrix_apply]
  exact ((Equiv.prodAssoc α γ β).trans
    ((Equiv.refl α).prodCongr (Equiv.prodComm γ β))).sum_comp fun p ↦ ρ p p

@[simp] theorem trace_marginalBC [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalBC.trace = ρ.trace := by
  rw [marginalBC_def, trace_partialTraceLeft]

@[simp] theorem trace_marginalA [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalA.trace = ρ.trace := by
  rw [marginalA_def, trace_partialTraceRight]

@[simp] theorem trace_marginalB [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalB.trace = ρ.trace := by
  rw [marginalB_def, trace_partialTraceRight, trace_partialTraceLeft]

@[simp] theorem trace_marginalC [Fintype α] [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalC.trace = ρ.trace := by
  rw [marginalC_def, trace_partialTraceLeft, trace_partialTraceLeft]

theorem partialTraceRight_marginalAB [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAB.partialTraceRight = ρ.marginalA := by
  ext a₁ a₂; simp

theorem partialTraceLeft_marginalAB [Fintype α] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAB.partialTraceLeft = ρ.marginalB := by
  ext b₁ b₂; simp

theorem partialTraceRight_marginalAC [Fintype β] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAC.partialTraceRight = ρ.marginalA := by
  ext a₁ a₂; simp only [partialTraceRight_apply, marginalAC_apply, marginalA_apply]
  exact Finset.sum_comm

theorem partialTraceLeft_marginalAC [Fintype α] [Fintype β]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalAC.partialTraceLeft = ρ.marginalC := by
  ext c₁ c₂; simp

theorem partialTraceRight_marginalBC [Fintype α] [Fintype γ]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalBC.partialTraceRight = ρ.marginalB := by
  ext b₁ b₂; simp only [partialTraceRight_apply, marginalBC_apply, marginalB_apply]
  exact Finset.sum_comm

theorem partialTraceLeft_marginalBC [Fintype α] [Fintype β]
    (ρ : Matrix (α × β × γ) (α × β × γ) R) : ρ.marginalBC.partialTraceLeft = ρ.marginalC := by
  ext c₁ c₂; simp only [partialTraceLeft_apply, marginalBC_apply, marginalC_apply]
  exact Finset.sum_comm

theorem IsHermitian.marginalAB [StarAddMonoid R] [Fintype γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalAB.IsHermitian := by
  rw [IsHermitian, marginalAB_def, ← partialTraceRight_conjTranspose, conjTranspose_submatrix,
    hρ.eq]

theorem IsHermitian.marginalAC [StarAddMonoid R] [Fintype β]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalAC.IsHermitian := by
  rw [IsHermitian, marginalAC_def, ← partialTraceRight_conjTranspose, conjTranspose_submatrix,
    hρ.eq]

theorem IsHermitian.marginalBC [StarAddMonoid R] [Fintype α]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalBC.IsHermitian := by
  rw [IsHermitian, marginalBC_def, ← partialTraceLeft_conjTranspose, hρ.eq]

theorem IsHermitian.marginalA [StarAddMonoid R] [Fintype β] [Fintype γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalA.IsHermitian := by
  rw [IsHermitian, marginalA_def, ← partialTraceRight_conjTranspose, hρ.eq]

theorem IsHermitian.marginalB [StarAddMonoid R] [Fintype α] [Fintype γ]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalB.IsHermitian := by
  rw [IsHermitian, marginalB_def, ← partialTraceRight_conjTranspose,
    ← partialTraceLeft_conjTranspose, hρ.eq]

theorem IsHermitian.marginalC [StarAddMonoid R] [Fintype α] [Fintype β]
    {ρ : Matrix (α × β × γ) (α × β × γ) R} (hρ : ρ.IsHermitian) : ρ.marginalC.IsHermitian := by
  rw [IsHermitian, marginalC_def, ← partialTraceLeft_conjTranspose,
    ← partialTraceLeft_conjTranspose, hρ.eq]

end MarginalProps

section MarginalPositivity

variable [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

theorem PosSemidef.marginalAB [Fintype γ] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalAB.PosSemidef := (hρ.submatrix _).partialTraceRight

theorem PosSemidef.marginalAC [Fintype β] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalAC.PosSemidef := (hρ.submatrix _).partialTraceRight

theorem PosSemidef.marginalBC [Fintype α] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalBC.PosSemidef := hρ.partialTraceLeft

theorem PosSemidef.marginalA [Fintype β] [Fintype γ] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalA.PosSemidef := hρ.partialTraceRight

theorem PosSemidef.marginalB [Fintype α] [Fintype γ] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalB.PosSemidef := hρ.partialTraceLeft.partialTraceRight

theorem PosSemidef.marginalC [Fintype α] [Fintype β] {ρ : Matrix (α × β × γ) (α × β × γ) R}
    (hρ : ρ.PosSemidef) : ρ.marginalC.PosSemidef := hρ.partialTraceLeft.partialTraceLeft

end MarginalPositivity

section MarginalDensity

variable [RCLike 𝕜] [Fintype α] [Fintype β] [Fintype γ]

theorem IsDensityMatrix.marginalAB {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalAB.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalAB, (trace_marginalAB ρ).trans hρ.trace⟩

theorem IsDensityMatrix.marginalAC {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalAC.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalAC, (trace_marginalAC ρ).trans hρ.trace⟩

theorem IsDensityMatrix.marginalBC {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalBC.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalBC, (trace_marginalBC ρ).trans hρ.trace⟩

theorem IsDensityMatrix.marginalA {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalA.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalA, (trace_marginalA ρ).trans hρ.trace⟩

theorem IsDensityMatrix.marginalB {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalB.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalB, (trace_marginalB ρ).trans hρ.trace⟩

theorem IsDensityMatrix.marginalC {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.marginalC.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.marginalC, (trace_marginalC ρ).trans hρ.trace⟩

end MarginalDensity

section CondQuantumMutualInfo

variable [RCLike 𝕜] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- The *conditional quantum mutual information*
`I(A : B | C)_ρ = S(AC)_ρ + S(BC)_ρ - S(C)_ρ - S(ABC)_ρ` (in nats). -/
def condQuantumMutualInfo (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) : ℝ :=
  ρ.marginalAC.vonNeumannEntropy + ρ.marginalBC.vonNeumannEntropy -
    ρ.marginalC.vonNeumannEntropy - ρ.vonNeumannEntropy

/-- Definitional expansion of `Matrix.condQuantumMutualInfo`. -/
theorem condQuantumMutualInfo_def (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.condQuantumMutualInfo =
      ρ.marginalAC.vonNeumannEntropy + ρ.marginalBC.vonNeumannEntropy -
        ρ.marginalC.vonNeumannEntropy - ρ.vonNeumannEntropy := by rfl

/-- The *base-2 conditional quantum mutual information* `I₂(A : B | C)_ρ` (in bits). -/
def condQuantumMutualInfoTwo (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) : ℝ :=
  ρ.condQuantumMutualInfo / Real.log 2

/-- Definitional expansion of `Matrix.condQuantumMutualInfoTwo`. -/
theorem condQuantumMutualInfoTwo_def (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.condQuantumMutualInfoTwo = ρ.condQuantumMutualInfo / Real.log 2 := by rfl

/-- Base-2 conditional quantum mutual information in terms of `vonNeumannEntropyTwo`. -/
theorem condQuantumMutualInfoTwo_eq_sub (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.condQuantumMutualInfoTwo =
      ρ.marginalAC.vonNeumannEntropyTwo + ρ.marginalBC.vonNeumannEntropyTwo -
        ρ.marginalC.vonNeumannEntropyTwo - ρ.vonNeumannEntropyTwo := by
  simp only [condQuantumMutualInfoTwo_def, condQuantumMutualInfo_def, vonNeumannEntropyTwo_def]
  ring

/-- Conditional quantum mutual information of the zero matrix vanishes. -/
@[simp] theorem condQuantumMutualInfo_zero :
    (0 : Matrix (α × β × γ) (α × β × γ) 𝕜).condQuantumMutualInfo = 0 := by
  simp [condQuantumMutualInfo_def, marginalAC_def, marginalBC_def, marginalC_def]

/-- **Nonnegativity of conditional quantum mutual information** (strong subadditivity):
for every positive semidefinite tripartite matrix `ρ`, `0 ≤ I(A : B | C)_ρ`. -/
theorem PosSemidef.condQuantumMutualInfo_nonneg {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.PosSemidef) : 0 ≤ ρ.condQuantumMutualInfo := by
  let e : α × γ × β ≃ α × β × γ := (Equiv.refl α).prodCongr (Equiv.prodComm γ β)
  have hssa := (hρ.submatrix e).strongSubadditivity
  have hS_ABC : (ρ.submatrix e e).vonNeumannEntropy = ρ.vonNeumannEntropy :=
    vonNeumannEntropy_submatrix_equiv e ρ
  have hB_eq : (ρ.submatrix e e).partialTraceLeft.partialTraceRight = ρ.marginalC := by
    ext c₁ c₂; simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, e,
      marginalC_apply]; exact Finset.sum_comm
  have hAC_eq : ((ρ.submatrix e e).submatrix (Equiv.prodAssoc α γ β)
      (Equiv.prodAssoc α γ β)).partialTraceRight = ρ.marginalAC := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩; simp [e]
  have hCB_eq : (ρ.submatrix e e).partialTraceLeft =
      ρ.marginalBC.submatrix (Equiv.prodComm γ β) (Equiv.prodComm γ β) := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩; simp [e]
  rw [hS_ABC, hB_eq, hAC_eq, hCB_eq, vonNeumannEntropy_submatrix_equiv] at hssa
  rw [condQuantumMutualInfo_def]; linarith

/-- **Nonnegativity of conditional quantum mutual information** for density matrices. -/
theorem IsDensityMatrix.condQuantumMutualInfo_nonneg {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : 0 ≤ ρ.condQuantumMutualInfo :=
  hρ.posSemidef.condQuantumMutualInfo_nonneg

/-- **Nonnegativity of base-2 conditional quantum mutual information** for density matrices. -/
theorem IsDensityMatrix.condQuantumMutualInfoTwo_nonneg {ρ : Matrix (α × β × γ) (α × β × γ) 𝕜}
    (hρ : ρ.IsDensityMatrix) : 0 ≤ ρ.condQuantumMutualInfoTwo := by
  rw [condQuantumMutualInfoTwo_def]
  exact div_nonneg hρ.condQuantumMutualInfo_nonneg (Real.log_pos one_lt_two).le

/-- Chain rule for quantum mutual information: `I(A : BC)_ρ = I(A : C)_ρ + I(A : B | C)_ρ`. -/
theorem quantumMutualInfo_eq_add_condQuantumMutualInfo (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.quantumMutualInfo = ρ.marginalAC.quantumMutualInfo + ρ.condQuantumMutualInfo := by
  rw [quantumMutualInfo_def, quantumMutualInfo_def, condQuantumMutualInfo_def,
    partialTraceRight_marginalAC, partialTraceLeft_marginalAC, marginalA_def,
    marginalBC_def]; ring

/-- Base-2 chain rule: `I₂(A : BC)_ρ = I₂(A : C)_ρ + I₂(A : B | C)_ρ`. -/
theorem quantumMutualInfoTwo_eq_add_condQuantumMutualInfoTwo
    (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.quantumMutualInfoTwo = ρ.marginalAC.quantumMutualInfoTwo + ρ.condQuantumMutualInfoTwo := by
  simp only [quantumMutualInfoTwo_eq_div_log_two, condQuantumMutualInfoTwo_def,
    quantumMutualInfo_eq_add_condQuantumMutualInfo, add_div]

/-- Chain rule for a `((α × β) × γ)` state: `I(AB : C)_σ = I(B : C)_σ + I(A : C | B)_σ`. -/
theorem quantumMutualInfo_prod_left_eq_add_condQuantumMutualInfo
    (σ : Matrix ((α × β) × γ) ((α × β) × γ) 𝕜) :
    let e : α × γ × β ≃ (α × β) × γ :=
      ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)).trans (Equiv.prodAssoc α β γ).symm
    σ.quantumMutualInfo = (σ.submatrix e e).marginalBC.quantumMutualInfo +
      (σ.submatrix e e).condQuantumMutualInfo := by
  intro e
  have hS : (σ.submatrix e e).vonNeumannEntropy = σ.vonNeumannEntropy :=
    vonNeumannEntropy_submatrix_equiv e σ
  have hAB : (σ.submatrix e e).marginalAC = σ.partialTraceRight := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [e]
  have hC : (σ.submatrix e e).marginalBC.partialTraceRight = σ.partialTraceLeft := by
    ext c₁ c₂
    simp only [partialTraceRight_apply, marginalBC_apply, submatrix_apply, e,
      partialTraceLeft_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [quantumMutualInfo_def, quantumMutualInfo_def, condQuantumMutualInfo_def, hS, hAB,
    partialTraceLeft_marginalBC, hC]; ring

/-- Base-2 chain rule for a `((α × β) × γ)` state. -/
theorem quantumMutualInfoTwo_prod_left_eq_add_condQuantumMutualInfoTwo
    (σ : Matrix ((α × β) × γ) ((α × β) × γ) 𝕜) :
    let e : α × γ × β ≃ (α × β) × γ :=
      ((Equiv.refl α).prodCongr (Equiv.prodComm γ β)).trans (Equiv.prodAssoc α β γ).symm
    σ.quantumMutualInfoTwo =
      (σ.submatrix e e).marginalBC.quantumMutualInfoTwo +
        (σ.submatrix e e).condQuantumMutualInfoTwo := by
  intro e
  have h := quantumMutualInfo_prod_left_eq_add_condQuantumMutualInfo σ
  dsimp only at h
  simp only [quantumMutualInfoTwo_eq_div_log_two, condQuantumMutualInfoTwo_def]
  dsimp only [e]; rw [h, add_div]

/-- Symmetry of conditional quantum mutual information in its first two arguments. -/
theorem condQuantumMutualInfo_comm (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    let e : β × α × γ ≃ α × β × γ :=
      (Equiv.prodAssoc β α γ).symm.trans
        (((Equiv.prodComm β α).prodCongr (Equiv.refl γ)).trans (Equiv.prodAssoc α β γ))
    (ρ.submatrix e e).condQuantumMutualInfo = ρ.condQuantumMutualInfo := by
  intro e
  have hAC : (ρ.submatrix e e).marginalAC = ρ.marginalBC := by ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [e]
  have hBC : (ρ.submatrix e e).marginalBC = ρ.marginalAC := by ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩; simp [e]
  have hC : (ρ.submatrix e e).marginalC = ρ.marginalC := by
    ext c₁ c₂; simp only [marginalC_apply, submatrix_apply, e]; exact Finset.sum_comm
  rw [condQuantumMutualInfo_def, condQuantumMutualInfo_def, hAC, hBC, hC,
    vonNeumannEntropy_submatrix_equiv]; ring

/-- Conditional mutual information as `S(A | C)_ρ - S(A | BC)_ρ`. -/
theorem condQuantumMutualInfo_eq_condVonNeumannEntropy_sub
    (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    ρ.condQuantumMutualInfo = ρ.marginalAC.condVonNeumannEntropy - ρ.condVonNeumannEntropy := by
  rw [condQuantumMutualInfo_def, condVonNeumannEntropy_def, condVonNeumannEntropy_def,
    partialTraceLeft_marginalAC, marginalBC_def]; ring

/-- Swapped conditional-entropy difference form: `I(A : B | C)_ρ = S(B | C)_ρ - S(B | AC)_ρ`. -/
theorem condQuantumMutualInfo_eq_condVonNeumannEntropy_sub_swap
    (ρ : Matrix (α × β × γ) (α × β × γ) 𝕜) :
    let e : β × α × γ ≃ α × β × γ :=
      (Equiv.prodAssoc β α γ).symm.trans
        (((Equiv.prodComm β α).prodCongr (Equiv.refl γ)).trans (Equiv.prodAssoc α β γ))
    ρ.condQuantumMutualInfo =
      ρ.marginalBC.condVonNeumannEntropy - (ρ.submatrix e e).condVonNeumannEntropy := by
  intro e
  rw [← condQuantumMutualInfo_comm ρ, condQuantumMutualInfo_eq_condVonNeumannEntropy_sub]
  have hAC : (ρ.submatrix e e).marginalAC = ρ.marginalBC := by ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [e]
  rw [hAC]

end CondQuantumMutualInfo

end TripartiteMarginals

/-! ### Section 4: Relative-Entropy Representation of Quantum Mutual Information -/

section RelativeEntropyMutualInfo

variable {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]

private lemma unitary_row_sum {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) (x₁ x₂ : m) :
    ∑ i : m, (U : Matrix m m 𝕜) x₁ i * star ((U : Matrix m m 𝕜) x₂ i) =
      if x₁ = x₂ then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ (Unitary.coe_mul_star_self U) x₁ x₂

private lemma unitary_col_sum {m : Type*} [Fintype m] [DecidableEq m]
    (U : unitaryGroup m 𝕜) (i₁ i₂ : m) :
    ∑ x : m, star ((U : Matrix m m 𝕜) x i₁) * (U : Matrix m m 𝕜) x i₂ =
      if i₁ = i₂ then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ (Unitary.coe_star_mul_self U) i₁ i₂

private lemma isHermitian_star_dotProduct_mulVec {m : Type*} [Fintype m]
    {M : Matrix m m 𝕜} (hM : M.IsHermitian) (u v : m → 𝕜) :
    star u ⬝ᵥ (M *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : star (M j i) = M i j := by simpa [conjTranspose_apply] using congr_fun₂ hM.eq i j
  rw [hji]; ring

private lemma posSemidef_re_dotProduct_eq_zero_iff {m : Type*} [Fintype m]
    {M : Matrix m m 𝕜} (hM : M.PosSemidef) (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ (M *ᵥ v)) = 0 ↔ M *ᵥ v = 0 := by
  refine ⟨fun hre ↦ ?_, fun hv ↦ by simp [hv]⟩
  exact hM.dotProduct_mulVec_zero_iff.mp (RCLike.ext (by simpa using hre)
    (by simpa using hM.isHermitian.im_star_dotProduct_mulVec_self v))

private def tensorEig [DecidableEq α] [DecidableEq β] {A : Matrix α α 𝕜} {B : Matrix β β 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : α) (j : β) (p : α × β) : 𝕜 :=
  (hA.eigenvectorUnitary : Matrix α α 𝕜) p.1 i * (hB.eigenvectorUnitary : Matrix β β 𝕜) p.2 j

private lemma kronecker_eigenvectorUnitary_mul_conj [DecidableEq α] [DecidableEq β]
    {A : Matrix α α 𝕜} {B : Matrix β β 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let W := (hA.eigenvectorUnitary : Matrix α α 𝕜) ⊗ₖ (hB.eigenvectorUnitary : Matrix β β 𝕜)
    W * Wᴴ = 1 := by
  have hU : (hA.eigenvectorUnitary : Matrix α α 𝕜) *
      (hA.eigenvectorUnitary : Matrix α α 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hV : (hB.eigenvectorUnitary : Matrix β β 𝕜) *
      (hB.eigenvectorUnitary : Matrix β β 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hB.eigenvectorUnitary
  intro W; dsimp only [W]
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

private lemma sum_prod_swap_mul {ι γ : Type*} [Fintype ι] [Fintype γ]
    (f : γ → γ → 𝕜) (g : ι → γ → γ → 𝕜) :
    (∑ k : ι, ∑ p : γ, ∑ q : γ, f p q * g k p q) =
      ∑ p : γ, ∑ q : γ, f p q * ∑ k : ι, g k p q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm

private lemma tensorEig_sum_re_dotProduct_left [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.PosSemidef) (i : α) :
    ∑ j : β, RCLike.re (star (tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i j) ⬝ᵥ
      (ρ *ᵥ tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i j)) =
      hρ.partialTraceRight.isHermitian.eigenvalues i := by
  let hρA := hρ.partialTraceRight.isHermitian
  let hρB := hρ.partialTraceLeft.isHermitian
  let U : Matrix α α 𝕜 := hρA.eigenvectorUnitary
  let V : Matrix β β 𝕜 := hρB.eigenvectorUnitary
  have hsumK : ∑ j : β, star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) =
      (hρA.eigenvalues i : 𝕜) := by
    have h1 : ∀ j : β, star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) =
        ∑ p : α × β, ∑ q : α × β,
          (star (U p.1 i) * ρ p q * U q.1 i) * (V q.2 j * star (V p.2 j)) := by
      intro j; simp only [tensorEig, dotProduct, mulVec, Pi.star_apply, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [h1]; rw [sum_prod_swap_mul (ι := β) (γ := α × β)]
    dsimp only [V]; simp_rw [unitary_row_sum hρB.eigenvectorUnitary, Fintype.sum_prod_type]
    have h3 : (∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          (star (U a₁ i) * ρ (a₁, b₁) (a₂, b₂) * U a₂ i) * (if b₂ = b₁ then 1 else 0)) =
        ∑ a₁ : α, star (U a₁ i) * ∑ a₂ : α, ρ.partialTraceRight a₁ a₂ * U a₂ i := by
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]; simp only [partialTraceRight_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ by ring
    rw [h3]
    change star (⇑(hρA.eigenvectorBasis i)) ⬝ᵥ
        (ρ.partialTraceRight *ᵥ ⇑(hρA.eigenvectorBasis i)) = _
    rw [hρA.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := 𝕜), dotProduct_smul,
      smul_eq_mul, mul_comm,
      show star (⇑(hρA.eigenvectorBasis i)) ⬝ᵥ ⇑(hρA.eigenvectorBasis i) = 1 by
        simpa [dotProduct, U] using unitary_col_sum hρA.eigenvectorUnitary i i, one_mul]
  rw [← map_sum RCLike.re, hsumK, RCLike.ofReal_re]

private lemma tensorEig_sum_re_dotProduct_right [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.PosSemidef) (j : β) :
    ∑ i : α, RCLike.re (star (tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i j) ⬝ᵥ
      (ρ *ᵥ tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i j)) =
      hρ.partialTraceLeft.isHermitian.eigenvalues j := by
  let hρA := hρ.partialTraceRight.isHermitian
  let hρB := hρ.partialTraceLeft.isHermitian
  let U : Matrix α α 𝕜 := hρA.eigenvectorUnitary
  let V : Matrix β β 𝕜 := hρB.eigenvectorUnitary
  have hsumK : ∑ i : α, star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) =
      (hρB.eigenvalues j : 𝕜) := by
    have h1 : ∀ i : α, star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) =
        ∑ p : α × β, ∑ q : α × β,
          (star (V p.2 j) * ρ p q * V q.2 j) * (U q.1 i * star (U p.1 i)) := by
      intro i; simp only [tensorEig, dotProduct, mulVec, Pi.star_apply, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [h1]; rw [sum_prod_swap_mul (ι := α) (γ := α × β)]
    dsimp only [U]; simp_rw [unitary_row_sum hρA.eigenvectorUnitary, Fintype.sum_prod_type]
    have h3 : (∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          (star (V b₁ j) * ρ (a₁, b₁) (a₂, b₂) * V b₂ j) * (if a₂ = a₁ then 1 else 0)) =
        ∑ b₁ : β, star (V b₁ j) * ∑ b₂ : β, ρ.partialTraceLeft b₁ b₂ * V b₂ j := by
      have hcol (a₁ : α) (b₁ : β) :
          (∑ a₂ : α, ∑ b₂ : β,
            (star (V b₁ j) * ρ (a₁, b₁) (a₂, b₂) * V b₂ j) * (if a₂ = a₁ then 1 else 0)) =
            ∑ b₂ : β, star (V b₁ j) * ρ (a₁, b₁) (a₁, b₂) * V b₂ j := by
        rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
      simp_rw [hcol]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_comm]; simp only [partialTraceLeft_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ by ring
    rw [h3]
    change star (⇑(hρB.eigenvectorBasis j)) ⬝ᵥ
        (ρ.partialTraceLeft *ᵥ ⇑(hρB.eigenvectorBasis j)) = _
    rw [hρB.mulVec_eigenvectorBasis j, RCLike.real_smul_eq_coe_smul (K := 𝕜), dotProduct_smul,
      smul_eq_mul, mul_comm,
      show star (⇑(hρB.eigenvectorBasis j)) ⬝ᵥ ⇑(hρB.eigenvectorBasis j) = 1 by
        simpa [dotProduct, V] using unitary_col_sum hρB.eigenvectorUnitary j j, one_mul]
  rw [← map_sum RCLike.re, hsumK, RCLike.ofReal_re]

private lemma tensorEig_mulVec_eq_zero_of_eig_eq_zero [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.PosSemidef) {i : α} {j : β}
    (h0 : hρ.partialTraceRight.isHermitian.eigenvalues i = 0 ∨
      hρ.partialTraceLeft.isHermitian.eigenvalues j = 0) :
    ρ *ᵥ tensorEig hρ.partialTraceRight.isHermitian hρ.partialTraceLeft.isHermitian i j = 0 := by
  have hnn (i' : α) (j' : β) :
      0 ≤ RCLike.re (star (tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i' j') ⬝ᵥ
      (ρ *ᵥ tensorEig hρ.partialTraceRight.isHermitian
        hρ.partialTraceLeft.isHermitian i' j')) := hρ.re_dotProduct_nonneg _
  rw [← posSemidef_re_dotProduct_eq_zero_iff hρ]
  rcases h0 with hi | hj
  · have hsum := tensorEig_sum_re_dotProduct_left hρ i; rw [hi] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnn i j').mp hsum j (Finset.mem_univ j)
  · have hsum := tensorEig_sum_re_dotProduct_right hρ j; rw [hj] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hnn i' j).mp hsum i (Finset.mem_univ i)

private lemma tensorEig_mulVec_kronecker [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.PosSemidef) (i : α) (j : β) :
    (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) *ᵥ
        tensorEig hρ.partialTraceRight.isHermitian hρ.partialTraceLeft.isHermitian i j =
      ((hρ.partialTraceRight.isHermitian.eigenvalues i *
          hρ.partialTraceLeft.isHermitian.eigenvalues j : ℝ) : 𝕜) •
        tensorEig hρ.partialTraceRight.isHermitian hρ.partialTraceLeft.isHermitian i j := by
  let hρA := hρ.partialTraceRight.isHermitian
  let hρB := hρ.partialTraceLeft.isHermitian
  have hU_eq :
      (fun a ↦ (hρA.eigenvectorUnitary : Matrix α α 𝕜) a i) = ⇑(hρA.eigenvectorBasis i) :=
    funext fun a ↦ hρA.eigenvectorUnitary_apply a i
  have hV_eq :
      (fun b ↦ (hρB.eigenvectorUnitary : Matrix β β 𝕜) b j) = ⇑(hρB.eigenvectorBasis j) :=
    funext fun b ↦ hρB.eigenvectorUnitary_apply b j
  have h1 : ρ.partialTraceRight *ᵥ (fun a ↦ (hρA.eigenvectorUnitary : Matrix α α 𝕜) a i) =
      (hρA.eigenvalues i : 𝕜) • fun a ↦ (hρA.eigenvectorUnitary : Matrix α α 𝕜) a i := by
    have hev := hρA.mulVec_eigenvectorBasis i
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← hU_eq] at hev; exact hev
  have h2 : ρ.partialTraceLeft *ᵥ (fun b ↦ (hρB.eigenvectorUnitary : Matrix β β 𝕜) b j) =
      (hρB.eigenvalues j : 𝕜) • fun b ↦ (hρB.eigenvectorUnitary : Matrix β β 𝕜) b j := by
    have hev := hρB.mulVec_eigenvectorBasis j
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← hV_eq] at hev; exact hev
  have hk := kronecker_mulVec_mul_of_mulVec_eq_smul h1 h2
  rw [← RCLike.ofReal_mul] at hk; exact hk

/-- **Kernel inclusion for bipartite product marginals**: `ker (ρ_A ⊗ₖ ρ_B) ≤ ker ρ`. -/
private theorem PosSemidef.ker_kronecker_partialTrace_le {ρ : Matrix (α × β) (α × β) 𝕜}
    (hρ : ρ.PosSemidef) :
    LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
  classical
  intro w hw; simp only [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
  let hρA := hρ.partialTraceRight.isHermitian
  let hρB := hρ.partialTraceLeft.isHermitian
  let U : Matrix α α 𝕜 := hρA.eigenvectorUnitary
  let V : Matrix β β 𝕜 := hρB.eigenvectorUnitary
  let W : Matrix (α × β) (α × β) 𝕜 := U ⊗ₖ V
  have hWW : W * Wᴴ = 1 := kronecker_eigenvectorUnitary_mul_conj hρA hρB
  let c : α → β → 𝕜 := fun i j ↦ star (tensorEig hρA hρB i j) ⬝ᵥ w
  have hrepr : w = ∑ i : α, ∑ j : β, c i j • tensorEig hρA hρB i j := by
    calc w = (1 : Matrix (α × β) (α × β) 𝕜) *ᵥ w := (one_mulVec w).symm
      _ = W *ᵥ (Wᴴ *ᵥ w) := by rw [← hWW, mulVec_mulVec]
      _ = ∑ i : α, ∑ j : β, c i j • tensorEig hρA hρB i j := by
          ext q; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hWp (p : α × β) : Wᴴ (i, j) p = star (U p.1 i) * star (V p.2 j) := by
            simp [W, conjTranspose_apply, kroneckerMap_apply, star_mul, mul_comm]
          rw [show W q (i, j) = U q.1 i * V q.2 j from rfl]
          simp only [c, tensorEig, dotProduct, Pi.star_apply, star_mul, hWp, Finset.mul_sum,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hterm (i : α) (j : β) : c i j • (ρ *ᵥ tensorEig hρA hρB i j) = 0 := by
    have hdot : star (tensorEig hρA hρB i j) ⬝ᵥ
        ((ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) *ᵥ w) = 0 := by rw [hw, dotProduct_zero]
    rw [isHermitian_star_dotProduct_mulVec (hρA.kronecker hρB),
      tensorEig_mulVec_kronecker hρ i j, star_smul, smul_dotProduct, smul_eq_mul,
      RCLike.star_def, RCLike.conj_ofReal] at hdot
    rcases mul_eq_zero.mp hdot with hlam | hcij
    · rw [tensorEig_mulVec_eq_zero_of_eig_eq_zero hρ
        (mul_eq_zero.mp (RCLike.ofReal_eq_zero.mp hlam)), smul_zero]
    · dsimp only [c]; rw [hcij, zero_smul]
  rw [hrepr]; simp only [mulVec_sum, mulVec_smul, hterm, Finset.sum_const_zero]

/-- **Umegaki relative-entropy form of quantum mutual information**:
`D(ρ ‖ ρ_A ⊗ₖ ρ_B) = I(A : B)_ρ`. -/
theorem PosSemidef.relativeEntropy_eq_quantumMutualInfo [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      (ρ.quantumMutualInfo : EReal) := by
  let hρA := hρ.partialTraceRight.isHermitian
  let hρB := hρ.partialTraceLeft.isHermitian
  let U : Matrix α α 𝕜 := hρA.eigenvectorUnitary
  let V : Matrix β β 𝕜 := hρB.eigenvectorUnitary
  let W : Matrix (α × β) (α × β) 𝕜 := U ⊗ₖ V
  let σ : Matrix (α × β) (α × β) 𝕜 := ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft
  have hσH : σ.IsHermitian := hρA.kronecker hρB
  have hcfc (i : α) (j : β) :
      cfc Real.log σ *ᵥ tensorEig hρA hρB i j =
        (Real.log (hρA.eigenvalues i * hρB.eigenvalues j) : 𝕜) • tensorEig hρA hρB i j := by
    have hlin := hσH.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log
      (x := WithLp.toLp 2 (tensorEig hρA hρB i j)) (μ := hρA.eigenvalues i * hρB.eigenvalues j)
    have heig : σ.toEuclideanLin (WithLp.toLp 2 (tensorEig hρA hρB i j)) =
        ((hρA.eigenvalues i * hρB.eigenvalues j : ℝ) : 𝕜) •
          WithLp.toLp 2 (tensorEig hρA hρB i j) := by
      ext p; simpa [toLpLin_apply] using congrFun (tensorEig_mulVec_kronecker hρ i j) p
    ext p; simpa [toLpLin_apply, RCLike.real_smul_eq_coe_mul] using
      congrFun (congrArg WithLp.ofLp (hlin heig)) p
  have hWW : W * Wᴴ = 1 := kronecker_eigenvectorUnitary_mul_conj hρA hρB
  have htrace (M : Matrix (α × β) (α × β) 𝕜) :
      M.trace = ∑ i : α, ∑ j : β,
        star (tensorEig hρA hρB i j) ⬝ᵥ (M *ᵥ tensorEig hρA hρB i j) := by
    have htr : M.trace = (Wᴴ * M * W).trace := by
      rw [Matrix.trace_mul_comm (Wᴴ * M) W, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [htr, trace]; simp only [diag_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, W, kroneckerMap_apply,
      tensorEig, Pi.star_apply, star_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hlog : RCLike.re (ρ * cfc Real.log σ).trace =
      -ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy := by
    rw [htrace (ρ * cfc Real.log σ), map_sum]
    simp_rw [map_sum, ← mulVec_mulVec, hcfc, mulVec_smul, dotProduct_smul, smul_eq_mul,
      RCLike.re_ofReal_mul]
    have hsplit (i : α) (j : β) :
        Real.log (hρA.eigenvalues i * hρB.eigenvalues j) *
            RCLike.re (star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j)) =
          (Real.log (hρA.eigenvalues i) + Real.log (hρB.eigenvalues j)) *
            RCLike.re (star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j)) := by
      by_cases ha : hρA.eigenvalues i = 0
      · simp [show star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) = 0 by
          simpa using congrArg (star (tensorEig hρA hρB i j) ⬝ᵥ ·)
            (tensorEig_mulVec_eq_zero_of_eig_eq_zero hρ (Or.inl ha))]
      · by_cases hb : hρB.eigenvalues j = 0
        · simp [show star (tensorEig hρA hρB i j) ⬝ᵥ (ρ *ᵥ tensorEig hρA hρB i j) = 0 by
            simpa using congrArg (star (tensorEig hρA hρB i j) ⬝ᵥ ·)
              (tensorEig_mulVec_eq_zero_of_eig_eq_zero hρ (Or.inr hb))]
        · rw [Real.log_mul ha hb]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      tensorEig_sum_re_dotProduct_left hρ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, tensorEig_sum_re_dotProduct_right hρ]
    rw [hρA.vonNeumannEntropy_eq_sum_negMulLog, hρB.vonNeumannEntropy_eq_sum_negMulLog]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    simp_rw [mul_comm (Real.log _)]; ring
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
    hρ.ker_kronecker_partialTrace_le, hlog, quantumMutualInfo_def]; congr 1; ring

/-- **Umegaki relative-entropy form of quantum mutual information** for density matrices. -/
theorem IsDensityMatrix.relativeEntropy_eq_quantumMutualInfo [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      (ρ.quantumMutualInfo : EReal) :=
  hρ.posSemidef.relativeEntropy_eq_quantumMutualInfo

/-- Quantum mutual information equals Umegaki relative entropy against product marginals. -/
theorem IsDensityMatrix.quantumMutualInfo_eq_relativeEntropy [DecidableEq α] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (ρ.quantumMutualInfo : EReal) =
      relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) :=
  hρ.relativeEntropy_eq_quantumMutualInfo.symm

/-- Real-valued equality `I(A : B)_ρ = (D(ρ ‖ ρ_A ⊗ₖ ρ_B)).toReal` for density matrices. -/
theorem IsDensityMatrix.quantumMutualInfo_eq_toReal_relativeEntropy
    [DecidableEq α] [DecidableEq β] {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.quantumMutualInfo =
      (relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft)).toReal := by
  rw [hρ.relativeEntropy_eq_quantumMutualInfo, EReal.toReal_coe]

/-- Base-2 quantum mutual information via Umegaki relative entropy. -/
theorem IsDensityMatrix.quantumMutualInfoTwo_eq_relativeEntropy_div
    [DecidableEq α] [DecidableEq β] {ρ : Matrix (α × β) (α × β) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.quantumMutualInfoTwo =
      (relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft)).toReal / Real.log 2 := by
  rw [quantumMutualInfoTwo_eq_div_log_two, hρ.quantumMutualInfo_eq_toReal_relativeEntropy]

end RelativeEntropyMutualInfo

/-! ### Section 5: Classical-Quantum Ensembles, Holevo Identity, and Dimension Bounds -/

section ClassicalQuantum

variable {𝕜 α β γ : Type*} [RCLike 𝕜]

/-- A *classical-quantum state* `∑ x, p x • (|x⟩⟨x| ⊗ₖ ρ x)` on `α × β`. -/
def classicalQuantumState [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) : Matrix (α × β) (α × β) 𝕜 :=
  ∑ x : α, (p x : 𝕜) • (Matrix.single x x 1 ⊗ₖ ρ x)

/-- Definitional expansion of `Matrix.classicalQuantumState`. -/
theorem classicalQuantumState_def [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) :
    classicalQuantumState p ρ = ∑ x : α, (p x : 𝕜) • (Matrix.single x x 1 ⊗ₖ ρ x) := by rfl

/-- Entrywise evaluation of `Matrix.classicalQuantumState`. -/
@[simp, grind =] theorem classicalQuantumState_apply [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) (u v : α × β) :
    classicalQuantumState p ρ u v = if u.1 = v.1 then (p u.1 : 𝕜) * ρ u.1 u.2 v.2 else 0 := by
  simp only [classicalQuantumState_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with huv
  · rw [Finset.sum_eq_single u.1]
    · simp [huv]
    · intro x _ hxu; simp [hxu]
    · simp
  · exact Finset.sum_eq_zero fun x _ ↦ by by_cases h1 : x = u.1 <;> simp [h1, huv]

/-- Hermiticity of `classicalQuantumState`. -/
theorem IsHermitian.classicalQuantumState [Fintype α] [DecidableEq α]
    {p : α → ℝ} {ρ : α → Matrix β β 𝕜} (hρ : ∀ x, (ρ x).IsHermitian) :
    (classicalQuantumState p ρ).IsHermitian := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp only [conjTranspose_apply, classicalQuantumState_apply]
  by_cases h : x₁ = x₂
  · subst h; have hij := congr_fun₂ (hρ x₁).eq y₁ y₂; simp only [conjTranspose_apply] at hij
    simp [star_mul, hij, mul_comm]
  · simp [h, Ne.symm h]

/-- Positive semidefiniteness of `classicalQuantumState`. -/
theorem PosSemidef.classicalQuantumState [Fintype α] [DecidableEq α] [Finite β]
    {p : α → ℝ} {ρ : α → Matrix β β 𝕜} (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) :
    (classicalQuantumState p ρ).PosSemidef := by
  rw [classicalQuantumState_def]; refine posSemidef_sum Finset.univ fun x _ ↦ ?_
  have hs : (Matrix.single x x (1 : 𝕜)).PosSemidef :=
    (show (Matrix.single x x (1 : 𝕜))ᴴ * Matrix.single x x 1 = Matrix.single x x 1 by
      rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]) ▸
      posSemidef_conjTranspose_mul_self _
  rw [← RCLike.real_smul_eq_coe_smul]; exact (hs.kronecker (hρ x)).smul (hp x)

/-- Trace of `classicalQuantumState p ρ` equals `∑ x, (p x : 𝕜) * (ρ x).trace`. -/
@[simp] theorem trace_classicalQuantumState [Fintype α] [DecidableEq α] [Fintype β]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) :
    (classicalQuantumState p ρ).trace = ∑ x : α, (p x : 𝕜) * (ρ x).trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, classicalQuantumState_apply, ↓reduceIte,
    ← Finset.mul_sum]

/-- `classicalQuantumState p ρ` is a density matrix for a probability distribution `p` and density
matrices `ρ x`. -/
theorem isDensityMatrix_classicalQuantumState [Fintype α] [DecidableEq α] [Fintype β]
    {p : α → ℝ} {ρ : α → Matrix β β 𝕜} (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : (classicalQuantumState p ρ).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr
    ⟨PosSemidef.classicalQuantumState hp fun x ↦ (hρ x).posSemidef, ?_⟩
  simp [trace_classicalQuantumState, (hρ _).trace, ← RCLike.ofReal_sum, hp₁]

/-- Right partial trace of `classicalQuantumState p ρ`. -/
theorem partialTraceRight_classicalQuantumState [Fintype α] [DecidableEq α] [Fintype β]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) :
    (classicalQuantumState p ρ).partialTraceRight = diagonal fun x ↦ (p x : 𝕜) * (ρ x).trace := by
  ext x₁ x₂; simp only [partialTraceRight_apply, classicalQuantumState_apply, diagonal_apply]
  by_cases hx : x₁ = x₂
  · subst hx; simp [trace, Finset.mul_sum]
  · simp [hx]

/-- Left partial trace of `classicalQuantumState p ρ` is the ensemble average `∑ x, p x • ρ x`. -/
theorem partialTraceLeft_classicalQuantumState [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Matrix β β 𝕜) :
    (classicalQuantumState p ρ).partialTraceLeft = ∑ x : α, p x • ρ x := by
  ext y₁ y₂; simp [partialTraceLeft_apply, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul]

private lemma vonNeumannEntropy_blockDiag [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : α → Matrix β β 𝕜) (hA : ∀ x, (A x).IsHermitian) :
    (∑ x : α, Matrix.single x x (1 : 𝕜) ⊗ₖ A x).vonNeumannEntropy =
      ∑ x : α, (A x).vonNeumannEntropy := by
  let M : Matrix (α × β) (α × β) 𝕜 := ∑ x : α, Matrix.single x x (1 : 𝕜) ⊗ₖ A x
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [conjTranspose_kronecker, (hA x).eq, conjTranspose_single, star_one]
  let W : α → Matrix (α × β) β 𝕜 := fun x ↦ Matrix.of fun p k ↦
    if p.1 = x ∧ p.2 = k then 1 else 0
  have hW_iso (x : α) : (W x)ᴴ * W x = 1 := by
    ext k₁ k₂; simp only [Matrix.mul_apply, conjTranspose_apply, W, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun a _ ha ↦ by simp [ha]) (by simp),
      Finset.sum_eq_single k₁ (fun b _ hb ↦ by simp [hb]) (by simp)]
    by_cases hk : k₁ = k₂ <;> simp [hk]
  have hM_mul_W (x : α) : M * W x = W x * A x := by
    ext ⟨a, b⟩ k; rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [M, Matrix.sum_apply, kronecker_apply, Matrix.single_apply, W, Matrix.of_apply]
    by_cases ha : a = x
    · subst ha
      rw [Finset.sum_eq_single a
          (fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [ha']) (by simp),
        Finset.sum_eq_single k (fun b' _ hb' ↦ by simp [hb']) (by simp),
        Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy]) (by simp),
        Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
    · rw [Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_,
        Finset.sum_eq_zero fun j _ ↦ by simp [ha]]
      by_cases ha' : a' = x
      · subst ha'; rw [Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
        by_cases hy : y = a <;> simp [hy, ha]
      · simp [ha']
  have hsum_WW : ∑ x : α, W x * (W x)ᴴ = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W,
      Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    rw [Finset.sum_eq_single a₁ (fun x _ hx ↦ by simp [hx.symm]) (by simp),
      Finset.sum_eq_single b₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, eq_comm]
  have hcfc_M : cfc Real.negMulLog M = ∑ x : α, W x * cfc Real.negMulLog (A x) * (W x)ᴴ := by
    calc cfc Real.negMulLog M = cfc Real.negMulLog M * ∑ x : α, W x * (W x)ᴴ := by
          rw [hsum_WW, Matrix.mul_one]
      _ = ∑ x : α, (cfc Real.negMulLog M * W x) * (W x)ᴴ := by
          simp only [Matrix.mul_sum, Matrix.mul_assoc]
      _ = _ := Finset.sum_congr rfl fun x _ ↦ by
          rw [hM.cfc_mul_eq_mul_cfc (hA x) (hM_mul_W x) Real.negMulLog]
  rw [vonNeumannEntropy_def, hcfc_M, trace_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [trace_conj_of_conjTranspose_mul_self (hW_iso x), ← vonNeumannEntropy_def]

/-- **Joint entropy of a classical-quantum state**:
`S(∑ x, p x • |x⟩⟨x| ⊗ ρ x) = H(p) + ∑ x, p x * S(ρ x)`. -/
theorem vonNeumannEntropy_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : α → ℝ) {ρ : α → Matrix β β 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (classicalQuantumState p ρ).vonNeumannEntropy =
      (∑ x : α, Real.negMulLog (p x)) + ∑ x : α, p x * (ρ x).vonNeumannEntropy := by
  have hsum_eq : classicalQuantumState p ρ =
      ∑ x : α, Matrix.single x x (1 : 𝕜) ⊗ₖ (p x • ρ x) := by
    rw [classicalQuantumState_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← RCLike.real_smul_eq_coe_smul, kronecker_smul]
  have hHerm (x : α) : (p x • ρ x).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (hρ x).isHermitian.eq]
  rw [hsum_eq, vonNeumannEntropy_blockDiag _ hHerm]
  simp_rw [(hρ _).isHermitian.vonNeumannEntropy_smul, (hρ _).re_trace, mul_one,
    Finset.sum_add_distrib, add_comm]

/-- **Holevo's χ identity** for classical-quantum states. -/
theorem quantumMutualInfo_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : α → ℝ) {ρ : α → Matrix β β 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (classicalQuantumState p ρ).quantumMutualInfo =
      (∑ x : α, p x • ρ x).vonNeumannEntropy - ∑ x : α, p x * (ρ x).vonNeumannEntropy := by
  rw [quantumMutualInfo_def, partialTraceRight_classicalQuantumState,
    partialTraceLeft_classicalQuantumState,
    show (diagonal fun x ↦ (p x : 𝕜) * (ρ x).trace) = diagonal fun x ↦ (p x : 𝕜) by
      ext i j; by_cases h : i = j <;> simp [h, (hρ _).trace],
    vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_classicalQuantumState p hρ]; ring

/-- **Base-2 Holevo's χ identity** for classical-quantum states. -/
theorem quantumMutualInfoTwo_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : α → ℝ) {ρ : α → Matrix β β 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (classicalQuantumState p ρ).quantumMutualInfoTwo =
      (∑ x : α, p x • ρ x).vonNeumannEntropyTwo - ∑ x : α, p x * (ρ x).vonNeumannEntropyTwo := by
  rw [quantumMutualInfoTwo_eq_div_log_two, quantumMutualInfo_classicalQuantumState p hρ,
    vonNeumannEntropyTwo_def, sub_div, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [vonNeumannEntropyTwo_def, mul_div_assoc]

/-- Conditional entropy `S(B | A)_{cq}` equals `∑ x, p x * S(ρ x)`. -/
theorem condVonNeumannEntropy_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (p : α → ℝ) {ρ : α → Matrix β β 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    ((classicalQuantumState p ρ).submatrix (Equiv.prodComm β α)
      (Equiv.prodComm β α)).condVonNeumannEntropy =
      ∑ x : α, p x * (ρ x).vonNeumannEntropy := by
  have hL : ((classicalQuantumState p ρ).submatrix (Equiv.prodComm β α)
      (Equiv.prodComm β α)).partialTraceLeft = diagonal fun x ↦ (p x : 𝕜) := by
    ext x₁ x₂; simp only [partialTraceLeft_apply, submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, classicalQuantumState_apply, diagonal_apply]
    by_cases hx : x₁ = x₂
    · subst hx; have htr : ∑ b : β, ρ x₁ b b = 1 := (hρ x₁).trace; simp [← Finset.mul_sum, htr]
    · simp [hx]
  rw [condVonNeumannEntropy_def, vonNeumannEntropy_submatrix_equiv, hL,
    vonNeumannEntropy_classicalQuantumState p hρ, vonNeumannEntropy_diagonal_ofReal]; ring

/-- Helper placing the classical conditioning register `γ` third in a tripartite state. -/
def classicalTripartiteState [Fintype γ] [DecidableEq γ]
    (p : γ → ℝ) (τ : γ → Matrix (α × β) (α × β) 𝕜) : Matrix (α × β × γ) (α × β × γ) 𝕜 :=
  (classicalQuantumState p τ).submatrix
    ((Equiv.prodAssoc α β γ).symm.trans (Equiv.prodComm (α × β) γ))
    ((Equiv.prodAssoc α β γ).symm.trans (Equiv.prodComm (α × β) γ))

/-- Definitional expansion of `Matrix.classicalTripartiteState`. -/
theorem classicalTripartiteState_def [Fintype γ] [DecidableEq γ]
    (p : γ → ℝ) (τ : γ → Matrix (α × β) (α × β) 𝕜) :
    classicalTripartiteState p τ =
      (classicalQuantumState p τ).submatrix
        ((Equiv.prodAssoc α β γ).symm.trans (Equiv.prodComm (α × β) γ))
        ((Equiv.prodAssoc α β γ).symm.trans (Equiv.prodComm (α × β) γ)) := by rfl

/-- Entrywise evaluation of `Matrix.classicalTripartiteState`. -/
@[simp, grind =] theorem classicalTripartiteState_apply [Fintype γ] [DecidableEq γ]
    (p : γ → ℝ) (τ : γ → Matrix (α × β) (α × β) 𝕜) (u v : α × β × γ) :
    classicalTripartiteState p τ u v =
      if u.2.2 = v.2.2 then (p u.2.2 : 𝕜) * τ u.2.2 (u.1, u.2.1) (v.1, v.2.1) else 0 := by
  simp [classicalTripartiteState_def]

/-- `classicalTripartiteState p τ` is a density matrix. -/
theorem isDensityMatrix_classicalTripartiteState [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {p : γ → ℝ} {τ : γ → Matrix (α × β) (α × β) 𝕜}
    (hp : ∀ z, 0 ≤ p z) (hp₁ : ∑ z, p z = 1) (hτ : ∀ z, (τ z).IsDensityMatrix) :
    (classicalTripartiteState p τ).IsDensityMatrix := by
  rw [classicalTripartiteState_def, isDensityMatrix_submatrix_equiv]
  exact isDensityMatrix_classicalQuantumState hp hp₁ hτ

/-- Conditional quantum mutual information given a classical register `γ` decomposes as
`I(A : B | C) = ∑ z, p z * I(A : B)_{τ z}`. -/
theorem condQuantumMutualInfo_classicalTripartiteState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : γ → ℝ) {τ : γ → Matrix (α × β) (α × β) 𝕜} (hτ : ∀ z, (τ z).IsDensityMatrix) :
    (classicalTripartiteState p τ).condQuantumMutualInfo =
      ∑ z : γ, p z * (τ z).quantumMutualInfo := by
  have hAC : (classicalTripartiteState p τ).marginalAC =
      (classicalQuantumState p fun z ↦ (τ z).partialTraceRight).submatrix
        (Equiv.prodComm α γ) (Equiv.prodComm α γ) := by
    ext ⟨a₁, z₁⟩ ⟨a₂, z₂⟩; by_cases hz : z₁ = z₂ <;> simp [hz, Finset.mul_sum]
  have hBC : (classicalTripartiteState p τ).marginalBC =
      (classicalQuantumState p fun z ↦ (τ z).partialTraceLeft).submatrix
        (Equiv.prodComm β γ) (Equiv.prodComm β γ) := by
    ext ⟨b₁, z₁⟩ ⟨b₂, z₂⟩; by_cases hz : z₁ = z₂ <;> simp [hz, Finset.mul_sum]
  have hC : (classicalTripartiteState p τ).marginalC = diagonal fun z ↦ (p z : 𝕜) := by
    ext z₁ z₂; by_cases hz : z₁ = z₂
    · subst hz; have htr : ∑ a : α, ∑ b : β, τ z₁ (a, b) (a, b) = 1 := by
        simpa [trace, Fintype.sum_prod_type] using (hτ z₁).trace
      simp [← Finset.mul_sum, htr]
    · simp [hz]
  rw [condQuantumMutualInfo_def, hAC, hBC, hC, vonNeumannEntropy_submatrix_equiv,
    vonNeumannEntropy_submatrix_equiv, classicalTripartiteState_def,
    vonNeumannEntropy_submatrix_equiv,
    vonNeumannEntropy_classicalQuantumState p fun z ↦ (hτ z).partialTraceRight,
    vonNeumannEntropy_classicalQuantumState p fun z ↦ (hτ z).partialTraceLeft,
    vonNeumannEntropy_diagonal_ofReal, vonNeumannEntropy_classicalQuantumState p hτ]
  simp_rw [quantumMutualInfo_def, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- Conditional quantum mutual information `I(B : C | X)` of `classicalQuantumState p τ`. -/
theorem condQuantumMutualInfo_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : α → ℝ) {τ : α → Matrix (β × γ) (β × γ) 𝕜} (hτ : ∀ x, (τ x).IsDensityMatrix) :
    ((classicalQuantumState p τ).submatrix
      ((Equiv.prodAssoc β γ α).symm.trans (Equiv.prodComm (β × γ) α))
      ((Equiv.prodAssoc β γ α).symm.trans (Equiv.prodComm (β × γ) α))).condQuantumMutualInfo =
      ∑ x : α, p x * (τ x).quantumMutualInfo :=
  condQuantumMutualInfo_classicalTripartiteState p hτ

/-- Base-2 conditional quantum mutual information `I₂(B : C | X)` of `classicalQuantumState p τ`
expressed both as `∑ x, p x * I₂(B : C)_{τ x}` and in Umegaki relative-entropy form. -/
theorem condQuantumMutualInfoTwo_classicalQuantumState [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : α → ℝ) {τ : α → Matrix (β × γ) (β × γ) 𝕜} (hτ : ∀ x, (τ x).IsDensityMatrix) :
    let e : β × γ × α ≃ α × β × γ :=
      (Equiv.prodAssoc β γ α).symm.trans (Equiv.prodComm (β × γ) α)
    ((classicalQuantumState p τ).submatrix e e).condQuantumMutualInfoTwo =
        ∑ x : α, p x * (τ x).quantumMutualInfoTwo ∧
      ((classicalQuantumState p τ).submatrix e e).condQuantumMutualInfoTwo =
        (∑ x : α, p x *
          (relativeEntropy (τ x) ((τ x).partialTraceRight ⊗ₖ (τ x).partialTraceLeft)).toReal) /
          Real.log 2 := by
  intro e
  have h1 : ((classicalQuantumState p τ).submatrix e e).condQuantumMutualInfoTwo =
      ∑ x : α, p x * (τ x).quantumMutualInfoTwo := by
    rw [condQuantumMutualInfoTwo_def, condQuantumMutualInfo_classicalQuantumState p hτ,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [quantumMutualInfoTwo_eq_div_log_two, mul_div_assoc]
  refine ⟨h1, ?_⟩; rw [h1]
  simp_rw [(hτ _).quantumMutualInfoTwo_eq_relativeEntropy_div, ← mul_div_assoc, ← Finset.sum_div]

/-- **Classical register dimension bound (Fact 4)**: if a tripartite density matrix
`ρ : Matrix (α × χ × β) (α × χ × β) 𝕜` is classical (block-diagonal) on the second factor `χ`,
then `I₂(A : X | B)_ρ ≤ log₂ |χ|`. -/
theorem IsDensityMatrix.condQuantumMutualInfoTwo_le_logb_card_of_classical
    {χ : Type*} [Fintype α] [DecidableEq α] [Fintype χ] [DecidableEq χ]
    [Fintype β] [DecidableEq β] {ρ : Matrix (α × χ × β) (α × χ × β) 𝕜}
    (hρ : ρ.IsDensityMatrix)
    (hclass : ∀ (a₁ a₂ : α) (x₁ x₂ : χ) (b₁ b₂ : β),
      x₁ ≠ x₂ → ρ (a₁, x₁, b₁) (a₂, x₂, b₂) = 0) :
    ρ.condQuantumMutualInfoTwo ≤ Real.logb 2 (Fintype.card χ) := by
  let e₁ : α × χ × β ≃ (α × β) × χ :=
    ((Equiv.refl α).prodCongr (Equiv.prodComm χ β)).trans (Equiv.prodAssoc α β χ).symm
  let σ : Matrix ((α × β) × χ) ((α × β) × χ) 𝕜 := ρ.submatrix e₁.symm e₁.symm
  have hσ_dm : σ.IsDensityMatrix := (isDensityMatrix_submatrix_equiv e₁.symm).mpr hρ
  have hsub : σ.submatrix e₁ e₁ = ρ := by ext p q; simp [σ]
  have hchain := quantumMutualInfo_prod_left_eq_add_condQuantumMutualInfo σ
  dsimp only at hchain; rw [hsub] at hchain
  have hmarg_nn : 0 ≤ ρ.marginalBC.quantumMutualInfo := hρ.marginalBC.quantumMutualInfo_nonneg
  have hcmi_le : ρ.condQuantumMutualInfo ≤ σ.quantumMutualInfo := by linarith
  let e₂ : χ × (α × β) ≃ (α × β) × χ := Equiv.prodComm χ (α × β)
  let σ' : Matrix (χ × (α × β)) (χ × (α × β)) 𝕜 := σ.submatrix e₂ e₂
  let M : χ → Matrix (α × β) (α × β) 𝕜 := fun x ↦
    ρ.submatrix (fun p : α × β ↦ (p.1, x, p.2)) (fun p : α × β ↦ (p.1, x, p.2))
  have hM_psd (x : χ) : (M x).PosSemidef := hρ.posSemidef.submatrix _
  have hσ'_eq : σ' = ∑ x : χ, Matrix.single x x (1 : 𝕜) ⊗ₖ M x := by
    ext ⟨x₁, ⟨a₁, b₁⟩⟩ ⟨x₂, ⟨a₂, b₂⟩⟩
    change ρ (a₁, x₁, b₁) (a₂, x₂, b₂) = _
    simp only [Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · subst hx; rw [Finset.sum_eq_single x₁ (fun x _ hxx ↦ by simp [hxx]) (by simp)]; simp [M]
    · rw [hclass a₁ a₂ x₁ x₂ b₁ b₂ hx]; symm
      exact Finset.sum_eq_zero fun x _ ↦ by by_cases h1 : x = x₁ <;> simp [h1, hx]
  let p : χ → ℝ := fun x ↦ RCLike.re (M x).trace
  have hM_tr (x : χ) : (M x).trace = (p x : 𝕜) := by
    have hHerm : (M x).trace = star (M x).trace := by
      rw [← trace_conjTranspose, (hM_psd x).isHermitian.eq]
    exact (RCLike.conj_eq_iff_re.mp hHerm.symm).symm
  have hM_diag (x : χ) : (∑ k : α × β, M x k k) = (p x : 𝕜) := by rw [← hM_tr x]; rfl
  have hp_diag : σ'.partialTraceRight = diagonal fun x ↦ (p x : 𝕜) := by
    rw [hσ'_eq]; ext x₁ x₂
    simp only [partialTraceRight_apply, Matrix.sum_apply, kronecker_apply, Matrix.single_apply,
      diagonal_apply]; rw [Finset.sum_comm]
    by_cases hx : x₁ = x₂
    · subst hx
      rw [Finset.sum_eq_single x₁ (fun c _ hc ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hc])
        (by simp)]
      simp only [↓reduceIte, true_and, one_mul]; exact hM_diag x₁
    · simp only [hx, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        by_cases h1 : c = x₁ <;> simp [h1, hx]
  have hp_dm : (diagonal fun x ↦ (p x : 𝕜)).IsDensityMatrix := by
    rw [← hp_diag]; exact ((isDensityMatrix_submatrix_equiv e₂).mpr hσ_dm).partialTraceRight
  have hσ'_L : σ'.partialTraceLeft = ∑ x : χ, M x := by
    rw [hσ'_eq]; ext u v
    simp only [partialTraceLeft_apply, Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
  have hσ_mi : σ.quantumMutualInfo = σ'.quantumMutualInfo := by
    have hR : σ'.partialTraceRight = σ.partialTraceLeft := by ext x₁ x₂; simp [σ', e₂]
    have hL : σ'.partialTraceLeft = σ.partialTraceRight := by ext u₁ u₂; simp [σ', e₂]
    rw [quantumMutualInfo_def, quantumMutualInfo_def, hR, hL,
      vonNeumannEntropy_submatrix_equiv e₂ σ]; ring
  have hS_σ' : σ'.vonNeumannEntropy = ∑ x : χ, (M x).vonNeumannEntropy := by
    rw [hσ'_eq]; exact vonNeumannEntropy_blockDiag M fun x ↦ (hM_psd x).isHermitian
  have hsum_le : (∑ x : χ, M x).vonNeumannEntropy ≤ ∑ x : χ, (M x).vonNeumannEntropy :=
    vonNeumannEntropy_sum_le Finset.univ fun x _ ↦ hM_psd x
  have hmi_le : σ.quantumMutualInfo ≤ Real.log (Fintype.card χ) := by
    rw [hσ_mi, quantumMutualInfo_def, hp_diag, hσ'_L, hS_σ']
    linarith [hp_dm.vonNeumannEntropy_le_log_card]
  rw [condQuantumMutualInfoTwo_def, Real.logb]
  exact div_le_div_of_nonneg_right (hcmi_le.trans hmi_le) (Real.log_pos one_lt_two).le

/-- **Classical register dimension bound** for `classicalQuantumState` reindexed to place `χ` in
the middle factor: `I₂(A : X | B)_{cq} ≤ log₂ |χ|`. -/
theorem condQuantumMutualInfoTwo_le_logb_card_of_classicalQuantumState
    {χ : Type*} [Fintype α] [DecidableEq α] [Fintype χ] [DecidableEq χ]
    [Fintype β] [DecidableEq β] {p : χ → ℝ} {τ : χ → Matrix (α × β) (α × β) 𝕜}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1) (hτ : ∀ x, (τ x).IsDensityMatrix) :
    let e : α × χ × β ≃ χ × (α × β) :=
      (Equiv.prodAssoc α χ β).symm.trans
        ((Equiv.prodComm α χ).prodCongr (Equiv.refl β) |>.trans (Equiv.prodAssoc χ α β))
    ((classicalQuantumState p τ).submatrix e e).condQuantumMutualInfoTwo ≤
      Real.logb 2 (Fintype.card χ) := by
  intro e
  refine IsDensityMatrix.condQuantumMutualInfoTwo_le_logb_card_of_classical
    ((isDensityMatrix_submatrix_equiv e).mpr (isDensityMatrix_classicalQuantumState hp hp₁ hτ)) ?_
  intro a₁ a₂ x₁ x₂ b₁ b₂ hx; simp [e, hx]

end ClassicalQuantum

/-! ### Section 6: Classical Diagonal Bridge and Fano's Inequality -/

section ClassicalDiagonalFano

variable {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Conditional von Neumann entropy of a real bipartite diagonal matrix. -/
theorem condVonNeumannEntropy_diagonal (w : α × β → ℝ) :
    (diagonal fun p : α × β ↦ (w p : 𝕜)).condVonNeumannEntropy =
      (∑ p : α × β, Real.negMulLog (w p)) - ∑ b : β, Real.negMulLog (∑ a : α, w (a, b)) := by
  have hL : (diagonal fun p : α × β ↦ (w p : 𝕜)).partialTraceLeft =
      diagonal fun b : β ↦ ((∑ a : α, w (a, b) : ℝ) : 𝕜) := by
    ext b₁ b₂; simp only [partialTraceLeft_apply, diagonal_apply]
    by_cases hb : b₁ = b₂ <;> simp [hb, Prod.ext_iff]
  rw [condVonNeumannEntropy_def, hL, vonNeumannEntropy_diagonal_ofReal,
    vonNeumannEntropy_diagonal_ofReal]

/-- **Quantum Fano inequality for diagonal bipartite states (Fact 6)**: for a diagonal density
matrix `diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)` on `α × α`,
`S₂(A | A') ≤ 1 + (∑ a, ∑ a', if a ≠ a' then p a a' else 0) * Real.logb 2 (Fintype.card α)`. -/
theorem condVonNeumannEntropyTwo_diagonal_le_fano (p : α → α → ℝ)
    (hdm : (diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)).IsDensityMatrix) :
    (diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)).condVonNeumannEntropyTwo ≤
      1 + (∑ a : α, ∑ a' : α, if a ≠ a' then p a a' else 0) * Real.logb 2 (Fintype.card α) := by
  have hp := (isDensityMatrix_diagonal_ofReal_iff (𝕜 := 𝕜) fun q : α × α ↦ p q.1 q.2).mp hdm
  have : Nonempty (α × α) := hdm.nonempty
  have hne : Nonempty α := ⟨(Classical.arbitrary (α × α)).1⟩
  rcases lt_or_ge (Fintype.card α) 2 with hcard1 | hcard2
  · have hle1 : Fintype.card α = 1 := by have := Fintype.card_pos (α := α); omega
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hle1.le
    have hbound := hdm.condVonNeumannEntropyTwo_le_logb_card
    have herr0 : ∑ a : α, ∑ a' : α, (if a ≠ a' then p a a' else 0) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ by simp [Subsingleton.elim a a']
    rw [herr0, zero_mul, add_zero]; rw [hle1] at hbound
    simp only [Nat.cast_one, Real.logb_one] at hbound; linarith
  · let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    have hsum_enn : ∑ q : α × α, ENNReal.ofReal (p q.1 q.2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hp.1 q, hp.2, ENNReal.ofReal_one]
    let P : MeasureTheory.Measure (α × α) :=
      (PMF.ofFintype (fun q : α × α ↦ ENNReal.ofReal (p q.1 q.2)) hsum_enn).toMeasure
    have hP_sing (a a' : α) : P.real {(a, a')} = p a a' := by
      rw [MeasureTheory.Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 (a, a'))]
    have hP_snd (a' : α) : P.snd.real {a'} = ∑ a : α, p a a' := by
      rw [MeasureTheory.Measure.real,
        MeasureTheory.Measure.snd_apply (measurableSet_singleton a')]
      have hpre : Prod.snd ⁻¹' ({a'} : Set α) =
          ((Finset.univ.map ⟨fun a : α ↦ (a, a'), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ :
            Finset (α × α)) : Set (α × α)) := by
        ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
          Finset.mem_map, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h ↦ ⟨x, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
      rw [hpre, ← MeasureTheory.sum_measure_singleton]
      simp only [Finset.sum_map, ENNReal.toReal_sum (fun _ _ ↦ MeasureTheory.measure_ne_top P _)]
      exact Finset.sum_congr rfl fun a _ ↦ hP_sing a a'
    have hsh_eq : (diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)).condVonNeumannEntropy =
        InformationTheory.condEntropyRVReal Prod.fst Prod.snd P := by
      rw [condVonNeumannEntropy_diagonal, InformationTheory.condEntropyRVReal_def,
        show P.map (fun q : α × α ↦ (q.1, q.2)) = P from MeasureTheory.Measure.map_id,
        show InformationTheory.condEntropyReal P =
          InformationTheory.shannonEntropyReal P - InformationTheory.shannonEntropyReal P.snd by
          linarith [InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal P],
        InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def]
      congr 1
      · exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ ↦ by rw [hP_sing a a']
      · exact Finset.sum_congr rfl fun a' _ ↦ by rw [hP_snd a']
    have hfano := InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hcard2
      (U := Prod.fst) (V := Prod.snd) (P := P) measurable_fst.aemeasurable
      measurable_snd.aemeasurable (gHat := id) measurable_id
    have herr_eq : P.real {q : α × α | id q.2 ≠ q.1} =
        ∑ a : α, ∑ a' : α, if a ≠ a' then p a a' else 0 := by
      have hset : ({q : α × α | id q.2 ≠ q.1} : Set (α × α)) =
          ((Finset.univ.filter fun q : α × α ↦ q.1 ≠ q.2 : Finset (α × α)) : Set (α × α)) := by
        ext ⟨a, a'⟩; simp [ne_comm]
      rw [MeasureTheory.Measure.real, hset, ← MeasureTheory.sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ MeasureTheory.measure_ne_top P _), Finset.sum_filter,
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ by
        split_ifs with ha <;> [exact hP_sing a a'; rfl]
    have hlog_le : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α) := by
      have hc2 : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard2
      exact Real.log_le_log (by linarith) (by linarith)
    have hnat_le : (diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)).condVonNeumannEntropy ≤
        Real.log 2 + (∑ a : α, ∑ a' : α, if a ≠ a' then p a a' else 0) *
          Real.log (Fintype.card α) := by
      rw [hsh_eq]
      calc InformationTheory.condEntropyRVReal Prod.fst Prod.snd P
          ≤ Real.binEntropy (P.real {q : α × α | id q.2 ≠ q.1}) +
              P.real {q : α × α | id q.2 ≠ q.1} * Real.log ((Fintype.card α : ℝ) - 1) := hfano
        _ ≤ Real.log 2 + P.real {q : α × α | id q.2 ≠ q.1} * Real.log (Fintype.card α) :=
            add_le_add Real.binEntropy_le_log_two
              (mul_le_mul_of_nonneg_left hlog_le MeasureTheory.measureReal_nonneg)
        _ = _ := by rw [herr_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [condVonNeumannEntropyTwo_def, Real.logb]
    calc (diagonal fun q : α × α ↦ (p q.1 q.2 : 𝕜)).condVonNeumannEntropy / Real.log 2
        ≤ (Real.log 2 + (∑ a : α, ∑ a' : α, if a ≠ a' then p a a' else 0) *
            Real.log (Fintype.card α)) / Real.log 2 := div_le_div_of_nonneg_right hnat_le hlog2.le
      _ = _ := by rw [add_div, div_self hlog2.ne', mul_div_assoc]

end ClassicalDiagonalFano

end Matrix

end

end
