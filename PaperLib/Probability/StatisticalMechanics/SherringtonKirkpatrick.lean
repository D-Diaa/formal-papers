module

public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sherrington–Kirkpatrick Spin-Glass Model with Symmetric Matrix Couplings

Finite-volume Sherrington–Kirkpatrick (SK) spin-glass Hamiltonians, Boltzmann weights, partition
functions, Gibbs probability measures, local cavity fields, single-spin update energy differences,
and Gaussian Orthogonal Ensemble (GOE) coupling covariances on symmetric matrix couplings:

1. **Normalized GOE coupling matrix** (`ProbabilityTheory.skCouplingMatrix`): $J = n^{-1/2} G$,
   preserving symmetry (`IsHermitian`), continuity, and measurability.
2. **Matrix-coupled SK Hamiltonians** (`ProbabilityTheory.skMatrixHamiltonian` on Boolean spin
   configurations `V → Bool` and `ProbabilityTheory.skHamiltonianVec` on real vectors `V → ℝ`),
   bridging directly to the negated zero-field Ising Hamiltonian `-isingHamiltonian J 0 ω`.
   (The `skMatrix*` names avoid colliding with `ProbabilityTheory.skHamiltonian` and
   `ProbabilityTheory.skPartition` for i.i.d. array couplings in
   `PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional`.)
3. **SK Boltzmann weights, partition functions, and Gibbs measures**
   (`ProbabilityTheory.skBoltzmannWeight`, `ProbabilityTheory.skMatrixPartition`,
   `ProbabilityTheory.skGibbsMeasure`), matching `isingBoltzmannWeight β J 0`,
   `isingPartition β J 0`, and `isingGibbsMeasure β J 0`, together with $\mathbb{Z}_2$ spin-flip
   invariance.
4. **Local cavity fields and spin-flip energy increments** (`ProbabilityTheory.skLocalField`,
   `ProbabilityTheory.skHamiltonianVec_update_sub`, `ProbabilityTheory.skHamiltonianVec_flip_sub`,
   `ProbabilityTheory.skMatrixHamiltonian_flip_single_sub`).
5. **GOE and SK entry covariances and Hamiltonian laws** (`ProbabilityTheory.integrable_mul_goe`,
   `ProbabilityTheory.integral_mul_goe`, `ProbabilityTheory.integrable_skCouplingMatrix_mul`,
   `ProbabilityTheory.integral_skCouplingMatrix_mul`,
   `ProbabilityTheory.hasLaw_skHamiltonianVec_skCouplingMatrix`,
   `ProbabilityTheory.hasLaw_skMatrixHamiltonian_skCouplingMatrix`,
   `ProbabilityTheory.integral_skMatrixHamiltonian_mul_skCouplingMatrix`).
6. **Nontrivial two-spin witness** (`ProbabilityTheory.exists_nontrivial_skCouplingMatrix_goe`)
   under `goeMatrixMeasure 2` and explicit non-zero couplings on `Fin 2`.

## Main declarations

- `ProbabilityTheory.skCouplingMatrix`, `ProbabilityTheory.isHermitian_skCouplingMatrix`,
  `ProbabilityTheory.continuous_skCouplingMatrix`,
  `ProbabilityTheory.measurable_skCouplingMatrix`.
- `ProbabilityTheory.skMatrixHamiltonian`,
  `ProbabilityTheory.skMatrixHamiltonian_eq_neg_isingHamiltonian`,
  `ProbabilityTheory.skHamiltonianVec`,
  `ProbabilityTheory.skMatrixHamiltonian_eq_skHamiltonianVec`.
- `ProbabilityTheory.skBoltzmannWeight`, `ProbabilityTheory.skMatrixPartition`,
  `ProbabilityTheory.skGibbsMeasure`, `ProbabilityTheory.skBoltzmannWeight_eq_isingBoltzmannWeight`,
  `ProbabilityTheory.skMatrixPartition_eq_isingPartition`,
  `ProbabilityTheory.skGibbsMeasure_eq_isingGibbsMeasure`,
  `ProbabilityTheory.map_flipConfig_skGibbsMeasure`.
- `ProbabilityTheory.skLocalField`, `ProbabilityTheory.skHamiltonianVec_update_sub`,
  `ProbabilityTheory.skHamiltonianVec_flip_sub`,
  `ProbabilityTheory.skMatrixHamiltonian_flip_single_sub`.
- `ProbabilityTheory.integrable_mul_goe`, `ProbabilityTheory.integral_mul_goe`,
  `ProbabilityTheory.integrable_skCouplingMatrix_mul`,
  `ProbabilityTheory.integral_skCouplingMatrix_mul`,
  `ProbabilityTheory.hasLaw_skHamiltonianVec_skCouplingMatrix`,
  `ProbabilityTheory.hasLaw_skMatrixHamiltonian_skCouplingMatrix`,
  `ProbabilityTheory.integral_skMatrixHamiltonian_mul_skCouplingMatrix`.
- `ProbabilityTheory.exists_nontrivial_skCouplingMatrix_goe`.
-/

public section

namespace ProbabilityTheory

open Finset Matrix MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

section CouplingMatrix

/-- Normalized Sherrington–Kirkpatrick coupling matrix $J = n^{-1/2} G$ associated to an
$n \times n$ real coupling matrix $G$. -/
noncomputable def skCouplingMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt (n : ℝ)) • G

/-- Definitional unfolding of `skCouplingMatrix`. -/
theorem skCouplingMatrix_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    skCouplingMatrix G = (1 / Real.sqrt (n : ℝ)) • G := by rfl

/-- Entrywise evaluation of `skCouplingMatrix`. -/
@[simp, grind =]
theorem skCouplingMatrix_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    skCouplingMatrix G i j = (1 / Real.sqrt (n : ℝ)) * G i j := by rfl

/-- Scaling the zero matrix yields the zero coupling matrix. -/
@[simp, grind =]
theorem skCouplingMatrix_zero (n : ℕ) :
    skCouplingMatrix (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Transposition commutes with `skCouplingMatrix`. -/
theorem skCouplingMatrix_transpose {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    (skCouplingMatrix G)ᵀ = skCouplingMatrix Gᵀ := by
  ext i j; simp

/-- Symmetry (`IsHermitian` over `ℝ`) is preserved by `skCouplingMatrix`. -/
theorem isHermitian_skCouplingMatrix {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsHermitian) : (skCouplingMatrix G).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [star_trivial, skCouplingMatrix_apply]
  congr 1
  simpa only [star_trivial] using hG.apply i j

/-- Continuity of `skCouplingMatrix` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem continuous_skCouplingMatrix {n : ℕ} : Continuous (skCouplingMatrix (n := n)) := by
  have hfn : (skCouplingMatrix (n := n)) =
      fun G : Matrix (Fin n) (Fin n) ℝ ↦ (1 / Real.sqrt (n : ℝ)) • G :=
    funext skCouplingMatrix_def
  rw [hfn]
  exact (continuous_id : Continuous fun G : Matrix (Fin n) (Fin n) ℝ ↦ G).const_smul
    (1 / Real.sqrt (n : ℝ))

/-- Measurability of `skCouplingMatrix` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_skCouplingMatrix {n : ℕ} : Measurable (skCouplingMatrix (n := n)) :=
  continuous_skCouplingMatrix.measurable

end CouplingMatrix

section Hamiltonians

/-- Matrix-coupled Sherrington–Kirkpatrick Hamiltonian on Boolean spin configurations
`ω : V → Bool`:
$H_J(\omega) = \frac{1}{2} \sum_{i, j \in V} J_{i, j} s(\omega_i) s(\omega_j)$,
matching the negated zero-field Ising Hamiltonian `-isingHamiltonian J 0 ω`. -/
noncomputable def skMatrixHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (ω : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j))

/-- Definitional unfolding of `skMatrixHamiltonian`. -/
theorem skMatrixHamiltonian_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (ω : V → Bool) :
    skMatrixHamiltonian J ω =
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) := by rfl

/-- The matrix-coupled SK Hamiltonian vanishes under zero coupling matrix `J = 0`. -/
@[simp, grind =]
theorem skMatrixHamiltonian_zero {V : Type*} [Fintype V] (ω : V → Bool) :
    skMatrixHamiltonian (0 : Matrix V V ℝ) ω = 0 := by
  simp [skMatrixHamiltonian_def]

/-- Vector-form Sherrington–Kirkpatrick Hamiltonian on `σ : V → ℝ`:
$H_J(\sigma) = \frac{1}{2} \langle \sigma, J \sigma \rangle$. -/
noncomputable def skHamiltonianVec {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σ ⬝ᵥ (J *ᵥ σ))

/-- Definitional unfolding of `skHamiltonianVec`. -/
theorem skHamiltonianVec_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) :
    skHamiltonianVec J σ = (1 / 2 : ℝ) * (σ ⬝ᵥ (J *ᵥ σ)) := by rfl

/-- The vector-form SK Hamiltonian vanishes when `J = 0`. -/
@[simp, grind =]
theorem skHamiltonianVec_zero_matrix {V : Type*} [Fintype V] (σ : V → ℝ) :
    skHamiltonianVec (0 : Matrix V V ℝ) σ = 0 := by
  simp [skHamiltonianVec_def]

/-- The vector-form SK Hamiltonian vanishes at `σ = 0`. -/
@[simp, grind =]
theorem skHamiltonianVec_zero_vec {V : Type*} [Fintype V] (J : Matrix V V ℝ) :
    skHamiltonianVec J 0 = 0 := by
  simp [skHamiltonianVec_def]

/-- The vector-form SK Hamiltonian is invariant under global sign flip `σ ↦ -σ`. -/
@[simp, grind =]
theorem skHamiltonianVec_neg {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) :
    skHamiltonianVec J (-σ) = skHamiltonianVec J σ := by
  rw [skHamiltonianVec_def, skHamiltonianVec_def, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- Scalar homogeneity of `skHamiltonianVec` in the coupling matrix `J`. -/
theorem skHamiltonianVec_smul {V : Type*} [Fintype V] (c : ℝ) (J : Matrix V V ℝ) (σ : V → ℝ) :
    skHamiltonianVec (c • J) σ = c * skHamiltonianVec J σ := by
  rw [skHamiltonianVec_def, skHamiltonianVec_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Additivity of `skHamiltonianVec` in the coupling matrix `J`. -/
theorem skHamiltonianVec_add {V : Type*} [Fintype V] (J₁ J₂ : Matrix V V ℝ) (σ : V → ℝ) :
    skHamiltonianVec (J₁ + J₂) σ = skHamiltonianVec J₁ σ + skHamiltonianVec J₂ σ := by
  rw [skHamiltonianVec_def, skHamiltonianVec_def, skHamiltonianVec_def, Matrix.add_mulVec,
    dotProduct_add, mul_add]

/-- Continuity of `σ ↦ skHamiltonianVec J σ` for a fixed coupling matrix `J`. -/
@[fun_prop]
theorem continuous_skHamiltonianVec {V : Type*} [Fintype V] (J : Matrix V V ℝ) :
    Continuous (skHamiltonianVec J) := by
  have hfn : skHamiltonianVec J =
      fun σ : V → ℝ ↦ (1 / 2 : ℝ) * ∑ i : V, σ i * ∑ j : V, J i j * σ j := by
    funext σ
    simp only [skHamiltonianVec_def, dotProduct, Matrix.mulVec]
  rw [hfn]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_apply i).mul
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))

/-- Sign-reversal bridge between `skMatrixHamiltonian` and the zero-field `isingHamiltonian`:
`skMatrixHamiltonian J ω = -isingHamiltonian J 0 ω`. -/
theorem skMatrixHamiltonian_eq_neg_isingHamiltonian {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω : V → Bool) :
    skMatrixHamiltonian J ω = -isingHamiltonian J 0 ω := by
  rw [skMatrixHamiltonian_def, isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, neg_mul, neg_neg]

/-- Equivalence between Boolean-spin `skMatrixHamiltonian` and real-vector `skHamiltonianVec`
evaluated at `fun i ↦ isingSpin (ω i)`. -/
theorem skMatrixHamiltonian_eq_skHamiltonianVec {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω : V → Bool) :
    skMatrixHamiltonian J ω = skHamiltonianVec J (fun i ↦ isingSpin (ω i)) := by
  rw [skMatrixHamiltonian_def, skHamiltonianVec_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Global $\mathbb{Z}_2$ spin-flip invariance of `skMatrixHamiltonian`. -/
@[simp, grind =]
theorem skMatrixHamiltonian_flipConfig {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω : V → Bool) :
    skMatrixHamiltonian J (flipConfig ω) = skMatrixHamiltonian J ω := by
  rw [skMatrixHamiltonian_eq_neg_isingHamiltonian, isingHamiltonian_zero_flipConfig,
    ← skMatrixHamiltonian_eq_neg_isingHamiltonian]

end Hamiltonians

section GibbsMeasure

/-- Unnormalized Sherrington–Kirkpatrick Boltzmann weight
$w_{\beta, J}^{\mathrm{SK}}(\omega) = \exp(\beta H_J(\omega))$. -/
noncomputable def skBoltzmannWeight {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) : ℝ :=
  Real.exp (β * skMatrixHamiltonian J ω)

/-- Definitional unfolding of `skBoltzmannWeight`. -/
theorem skBoltzmannWeight_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    skBoltzmannWeight β J ω = Real.exp (β * skMatrixHamiltonian J ω) := by rfl

/-- Exact bridge between `skBoltzmannWeight β J ω` and `isingBoltzmannWeight β J 0 ω`. -/
theorem skBoltzmannWeight_eq_isingBoltzmannWeight {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (ω : V → Bool) :
    skBoltzmannWeight β J ω = isingBoltzmannWeight β J 0 ω := by
  rw [skBoltzmannWeight_def, isingBoltzmannWeight_def,
    skMatrixHamiltonian_eq_neg_isingHamiltonian, mul_neg, neg_mul]

/-- Every SK Boltzmann weight is strictly positive. -/
theorem skBoltzmannWeight_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) : 0 < skBoltzmannWeight β J ω :=
  Real.exp_pos _

/-- At inverse temperature `β = 0`, every SK Boltzmann weight equals `1`. -/
@[simp, grind =]
theorem skBoltzmannWeight_zero_beta {V : Type*} [Fintype V] (J : Matrix V V ℝ)
    (ω : V → Bool) : skBoltzmannWeight 0 J ω = 1 := by
  simp [skBoltzmannWeight_def]

/-- Under zero coupling matrix `J = 0`, every SK Boltzmann weight equals `1`. -/
@[simp, grind =]
theorem skBoltzmannWeight_zero_matrix {V : Type*} [Fintype V] (β : ℝ) (ω : V → Bool) :
    skBoltzmannWeight β (0 : Matrix V V ℝ) ω = 1 := by
  simp [skBoltzmannWeight_def]

/-- Spin-flip invariance of the SK Boltzmann weight. -/
@[simp, grind =]
theorem skBoltzmannWeight_flipConfig {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    skBoltzmannWeight β J (flipConfig ω) = skBoltzmannWeight β J ω := by
  simp [skBoltzmannWeight_def]

/-- Finite-volume matrix-coupled Sherrington–Kirkpatrick partition function
$Z_V^{\mathrm{SK}}(\beta, J) = \sum_{\omega \in \{0,1\}^V} \exp(\beta H_J(\omega))$. -/
noncomputable def skMatrixPartition {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (skBoltzmannWeight β J)

/-- Definitional unfolding of `skMatrixPartition`. -/
theorem skMatrixPartition_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    skMatrixPartition β J =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
        (skBoltzmannWeight β J) := by rfl

/-- Exact bridge between `skMatrixPartition β J` and `isingPartition β J 0`. -/
theorem skMatrixPartition_eq_isingPartition {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) : skMatrixPartition β J = isingPartition β J 0 := by
  rw [skMatrixPartition_def, isingPartition_def]
  exact Finset.sum_congr rfl fun ω _ ↦ skBoltzmannWeight_eq_isingBoltzmannWeight β J ω

/-- Representation of `skMatrixPartition` as an unconditional `tsum` over `V → Bool`. -/
theorem skMatrixPartition_eq_tsum {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    skMatrixPartition β J = ∑' ω : V → Bool, skBoltzmannWeight β J ω := by
  rw [skMatrixPartition_eq_isingPartition, isingPartition_eq_tsum]
  congr 1
  funext ω
  exact (skBoltzmannWeight_eq_isingBoltzmannWeight β J ω).symm

/-- The finite-volume matrix-coupled SK partition function is strictly positive. -/
theorem skMatrixPartition_pos {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    0 < skMatrixPartition β J := by
  rw [skMatrixPartition_eq_isingPartition]
  exact isingPartition_pos β J 0

/-- At inverse temperature `β = 0`, `skMatrixPartition 0 J` equals `2 ^ Fintype.card V`. -/
@[simp, grind =]
theorem skMatrixPartition_zero_beta {V : Type*} [Fintype V] (J : Matrix V V ℝ) :
    skMatrixPartition 0 J = (2 : ℝ) ^ Fintype.card V := by
  classical
  let inst : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [skMatrixPartition_def]
  simp only [skBoltzmannWeight_zero_beta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hcard : @Fintype.card (V → Bool) inst = @Fintype.card (V → Bool) Pi.instFintype :=
    @Fintype.card_congr (V → Bool) (V → Bool) inst Pi.instFintype (Equiv.refl (V → Bool))
  rw [hcard, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rfl

/-- Finite-volume Sherrington–Kirkpatrick Gibbs probability measure on `V → Bool`. -/
noncomputable def skGibbsMeasure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ (skBoltzmannWeight β J)

/-- Definitional unfolding of `skGibbsMeasure`. -/
theorem skGibbsMeasure_def {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    skGibbsMeasure β J =
      @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _
        (skBoltzmannWeight β J) := by rfl

/-- Exact equality between `skGibbsMeasure β J` and the zero-field `isingGibbsMeasure β J 0`. -/
theorem skGibbsMeasure_eq_isingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) : skGibbsMeasure β J = isingGibbsMeasure β J 0 := by
  rw [skGibbsMeasure_def, isingGibbsMeasure_def]
  congr 1
  funext ω
  exact skBoltzmannWeight_eq_isingBoltzmannWeight β J ω

/-- `skGibbsMeasure β J` is a probability measure for every `β` and `J`. -/
instance instIsProbabilityMeasureSkGibbsMeasure {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) : IsProbabilityMeasure (skGibbsMeasure β J) := by
  rw [skGibbsMeasure_eq_isingGibbsMeasure]
  infer_instance

/-- Real singleton probability mass under `skGibbsMeasure β J`. -/
@[simp, grind =]
theorem skGibbsMeasure_real_singleton {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    (skGibbsMeasure β J).real {ω} = skBoltzmannWeight β J ω / skMatrixPartition β J := by
  rw [skGibbsMeasure_eq_isingGibbsMeasure, isingGibbsMeasure_real_singleton,
    skBoltzmannWeight_eq_isingBoltzmannWeight, skMatrixPartition_eq_isingPartition]

/-- `ℝ≥0∞`-valued singleton probability mass under `skGibbsMeasure β J`. -/
@[simp, grind =]
theorem skGibbsMeasure_singleton {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (ω : V → Bool) :
    skGibbsMeasure β J {ω} =
      ENNReal.ofReal (skBoltzmannWeight β J ω / skMatrixPartition β J) := by
  rw [skGibbsMeasure_eq_isingGibbsMeasure, isingGibbsMeasure_singleton,
    skBoltzmannWeight_eq_isingBoltzmannWeight, skMatrixPartition_eq_isingPartition]

/-- Global $\mathbb{Z}_2$ spin-flip invariance of `skGibbsMeasure β J`. -/
theorem map_flipConfig_skGibbsMeasure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) :
    (skGibbsMeasure β J).map flipConfig = skGibbsMeasure β J := by
  rw [skGibbsMeasure_eq_isingGibbsMeasure, map_flipConfig_isingGibbsMeasure_zero]

end GibbsMeasure

section LocalFieldAndUpdate

/-- Local cavity field $(J \sigma)_i = \sum_{j \in V} J_{i, j} \sigma_j$ acting on site $i \in V$.
-/
def skLocalField {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) (i : V) : ℝ :=
  (J *ᵥ σ) i

/-- Definitional unfolding of `skLocalField` as a vector-valued map. -/
theorem skLocalField_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) :
    skLocalField J σ = J *ᵥ σ := by rfl

/-- Coordinate evaluation of `skLocalField`. -/
@[simp, grind =]
theorem skLocalField_apply {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) (i : V) :
    skLocalField J σ i = (J *ᵥ σ) i := by rfl

/-- The local cavity field vanishes under `J = 0`. -/
@[simp, grind =]
theorem skLocalField_zero_matrix {V : Type*} [Fintype V] (σ : V → ℝ) :
    skLocalField (0 : Matrix V V ℝ) σ = 0 := by
  ext i; simp

/-- The local cavity field vanishes at `σ = 0`. -/
@[simp, grind =]
theorem skLocalField_zero_vec {V : Type*} [Fintype V] (J : Matrix V V ℝ) :
    skLocalField J 0 = 0 := by
  ext i; simp

/-- Negation equivariance of `skLocalField` in `σ`. -/
theorem skLocalField_neg {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) (i : V) :
    skLocalField J (-σ) i = -skLocalField J σ i := by
  simp [skLocalField_apply, Matrix.mulVec_neg]

/-- Scalar homogeneity of `skLocalField` in `J`. -/
theorem skLocalField_smul {V : Type*} [Fintype V] (c : ℝ) (J : Matrix V V ℝ) (σ : V → ℝ)
    (i : V) : skLocalField (c • J) σ i = c * skLocalField J σ i := by
  simp [skLocalField_apply, Matrix.smul_mulVec]

/-- Exact single-coordinate update energy difference for `skHamiltonianVec` when `J` is symmetric
(`J.IsHermitian`):
$H_J(\sigma[i \mapsto a]) - H_J(\sigma) = (a - \sigma_i) (J\sigma)_i +
\frac{1}{2} (a - \sigma_i)^2 J_{i, i}$. -/
theorem skHamiltonianVec_update_sub {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (σ : V → ℝ) (i : V) (a : ℝ) :
    skHamiltonianVec J (Function.update σ i a) - skHamiltonianVec J σ =
      (a - σ i) * skLocalField J σ i + (1 / 2 : ℝ) * (a - σ i) ^ 2 * J i i := by
  let d : V → ℝ := Function.update 0 i (a - σ i)
  have hupd : Function.update σ i a = σ + d := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [d]
    · simp [d, hj]
  have hbilin : (σ + d) ⬝ᵥ (J *ᵥ (σ + d)) - σ ⬝ᵥ (J *ᵥ σ) =
      σ ⬝ᵥ (J *ᵥ d) + d ⬝ᵥ (J *ᵥ σ) + d ⬝ᵥ (J *ᵥ d) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    ring
  have hd_left : d ⬝ᵥ (J *ᵥ σ) = (a - σ i) * (J *ᵥ σ) i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hj; simp [d, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hd_right : σ ⬝ᵥ (J *ᵥ d) = (a - σ i) * (J *ᵥ σ) i := by
    simp only [dotProduct, Matrix.mulVec]
    have hcol : ∀ j : V, (∑ k : V, J j k * d k) = J j i * (a - σ i) := by
      intro j
      rw [Finset.sum_eq_single i]
      · simp [d]
      · intro k _ hk; simp [d, hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hcol]
    rw [show (∑ j : V, σ j * (J j i * (a - σ i))) =
        (a - σ i) * ∑ j : V, J i j * σ j by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : J j i = J i j := by simpa only [star_trivial] using hJ.apply i j
      rw [hij]
      ring]
  have hd_diag : d ⬝ᵥ (J *ᵥ d) = (a - σ i) ^ 2 * J i i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rw [show d i = a - σ i by simp [d], Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · rw [show d i = a - σ i by simp [d]]; ring
      · intro k _ hk; simp [d, hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hj; simp [d, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [skHamiltonianVec_def, skHamiltonianVec_def, skLocalField_apply, hupd, ← mul_sub,
    hbilin, hd_left, hd_right, hd_diag]
  ring

/-- Single-coordinate sign-flip energy difference for `skHamiltonianVec` when `J` is symmetric:
$H_J(\sigma[i \mapsto -\sigma_i]) - H_J(\sigma) =
-2 \sigma_i (J\sigma)_i + 2 \sigma_i^2 J_{i, i}$. -/
theorem skHamiltonianVec_flip_sub {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (σ : V → ℝ) (i : V) :
    skHamiltonianVec J (Function.update σ i (-σ i)) - skHamiltonianVec J σ =
      -2 * σ i * skLocalField J σ i + 2 * σ i ^ 2 * J i i := by
  rw [skHamiltonianVec_update_sub hJ σ i (-σ i)]
  ring

/-- Single-spin Boolean flip energy difference for `skMatrixHamiltonian` when `J` is symmetric:
$H_J(\omega[i \mapsto \neg \omega_i]) - H_J(\omega) =
-2 s(\omega_i) (J s(\omega))_i + 2 J_{i, i}$. -/
theorem skMatrixHamiltonian_flip_single_sub {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (ω : V → Bool) (i : V) :
    skMatrixHamiltonian J (Function.update ω i (!ω i)) - skMatrixHamiltonian J ω =
      -2 * isingSpin (ω i) * skLocalField J (fun j ↦ isingSpin (ω j)) i + 2 * J i i := by
  have hvec : (fun j ↦ isingSpin (Function.update ω i (!ω i) j)) =
      Function.update (fun j ↦ isingSpin (ω j)) i (-isingSpin (ω i)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [skMatrixHamiltonian_eq_skHamiltonianVec, skMatrixHamiltonian_eq_skHamiltonianVec, hvec,
    skHamiltonianVec_flip_sub hJ, isingSpin_sq]
  ring

end LocalFieldAndUpdate

section GOECovariance

private lemma ae_eq_upper_goe {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j : Fin n) : (fun ω ↦ G ω i j) =ᵐ[P] fun ω ↦ G ω (min i j) (max i j) := by
  rcases le_total i j with hij | hij
  · exact Filter.Eventually.of_forall fun ω ↦ by simp [min_eq_left hij, max_eq_right hij]
  · exact (hG.ae_apply_symm j i).mono fun ω hω ↦ by
      simp [min_eq_right hij, max_eq_left hij, hω]

private lemma integrable_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P := by
  have hmem_gauss : MemLp id (2 : ℝ≥0) (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hmem_map : MemLp id (2 : ℝ≥0∞) (P.map X) := by
    rw [hX.map_eq]
    exact hmem_gauss
  have hmem_X : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp hmem_map
  exact (memLp_two_iff_integrable_sq hX.aemeasurable.aestronglyMeasurable).mp hmem_X

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 2 ∂P = (v : ℝ) := by
  have hint : ∫ ω, X ω ^ 2 ∂P = ∫ x, x ^ 2 ∂P.map X :=
    (integral_map hX.aemeasurable
      (continuous_id.pow 2).measurable.aestronglyMeasurable).symm
  rw [hint, hX.map_eq, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]

private lemma goeEntryVariance_eq_indicators {n : ℕ} {i j k l : Fin n}
    (hmin : min i j = min k l) (hmax : max i j = max k l) :
    (goeEntryVariance (min i j) (max i j) : ℝ) =
      (if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then 1 else 0) := by
  rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl
  · simp only [min_eq_left hij, max_eq_right hij, min_eq_left hkl, max_eq_right hkl] at hmin hmax
    subst hmin hmax
    by_cases heq : i = j
    · subst heq; simp; norm_num
    · simp [heq, Ne.symm heq]
  · simp only [min_eq_left hij, max_eq_right hij, min_eq_right hkl, max_eq_left hkl] at hmin hmax
    subst hmin hmax
    by_cases heq : i = j
    · subst heq; simp; norm_num
    · simp [heq, Ne.symm heq]
  · simp only [min_eq_right hij, max_eq_left hij, min_eq_left hkl, max_eq_right hkl] at hmin hmax
    subst hmin hmax
    by_cases heq : j = i
    · subst heq; simp; norm_num
    · simp [heq, Ne.symm heq]
  · simp only [min_eq_right hij, max_eq_left hij, min_eq_right hkl, max_eq_left hkl] at hmin hmax
    subst hmin hmax
    by_cases heq : j = i
    · subst heq; simp; norm_num
    · simp [heq, Ne.symm heq]

/-- Integrability of any product `G ω i j * G ω k l` of entries of a real GOE matrix. -/
theorem integrable_mul_goe {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j k l : Fin n) : Integrable (fun ω ↦ G ω i j * G ω k l) P := by
  let u : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min i j, max i j), min_le_max⟩
  let v : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min k l, max k l), min_le_max⟩
  have hae : (fun ω ↦ G ω i j * G ω k l) =ᵐ[P]
      fun ω ↦ G ω u.1.1 u.1.2 * G ω v.1.1 v.1.2 := by
    filter_upwards [ae_eq_upper_goe hG i j, ae_eq_upper_goe hG k l] with ω h1 h2
    exact congrArg₂ (· * ·) h1 h2
  by_cases huv : u = v
  · have hmin : min i j = min k l := congrArg (fun w : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ w.1.1)
      huv
    have hmax : max i j = max k l := congrArg (fun w : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ w.1.2)
      huv
    have hae_sq : (fun ω ↦ G ω i j * G ω k l) =ᵐ[P] fun ω ↦ G ω u.1.1 u.1.2 ^ 2 := by
      filter_upwards [ae_eq_upper_goe hG i j, ae_eq_upper_goe hG k l] with ω h1 h2
      have h1' : G ω i j = G ω u.1.1 u.1.2 := h1
      have h2' : G ω k l = G ω u.1.1 u.1.2 := h2.trans (by rw [← hmin, ← hmax])
      rw [h1', h2', sq]
    exact (integrable_sq_of_hasLaw_gaussianReal (hG.hasLaw_apply u.1.1 u.1.2)).congr hae_sq.symm
  · have hind := hG.iIndepFun_upper.indepFun huv
    have hint := hind.integrable_mul (hG.integrable_apply u.1.1 u.1.2)
      (hG.integrable_apply v.1.1 v.1.2)
    exact hint.congr hae.symm

/-- Exact GOE entry covariance identity:
$\mathbb{E}[G_{i, j} G_{k, l}] = \mathbf{1}_{i = k,\, j = l} + \mathbf{1}_{i = l,\, j = k}$. -/
theorem integral_mul_goe {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j k l : Fin n) :
    ∫ ω, G ω i j * G ω k l ∂P =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  let u : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min i j, max i j), min_le_max⟩
  let v : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(min k l, max k l), min_le_max⟩
  have hae : (fun ω ↦ G ω i j * G ω k l) =ᵐ[P]
      fun ω ↦ G ω u.1.1 u.1.2 * G ω v.1.1 v.1.2 := by
    filter_upwards [ae_eq_upper_goe hG i j, ae_eq_upper_goe hG k l] with ω h1 h2
    exact congrArg₂ (· * ·) h1 h2
  by_cases huv : u = v
  · have hmin : min i j = min k l := congrArg (fun w : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ w.1.1)
      huv
    have hmax : max i j = max k l := congrArg (fun w : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ w.1.2)
      huv
    have hae_sq : (fun ω ↦ G ω i j * G ω k l) =ᵐ[P] fun ω ↦ G ω u.1.1 u.1.2 ^ 2 := by
      filter_upwards [ae_eq_upper_goe hG i j, ae_eq_upper_goe hG k l] with ω h1 h2
      have h1' : G ω i j = G ω u.1.1 u.1.2 := h1
      have h2' : G ω k l = G ω u.1.1 u.1.2 := h2.trans (by rw [← hmin, ← hmax])
      rw [h1', h2', sq]
    rw [integral_congr_ae hae_sq,
      integral_sq_of_hasLaw_gaussianReal (hG.hasLaw_apply u.1.1 u.1.2),
      goeEntryVariance_eq_indicators hmin hmax]
  · have hind := hG.iIndepFun_upper.indepFun huv
    have hint := integral_congr_ae hae
    rw [hint, hind.integral_fun_mul_eq_mul_integral
        (hG.aemeasurable_apply u.1.1 u.1.2).aestronglyMeasurable
        (hG.aemeasurable_apply v.1.1 v.1.2).aestronglyMeasurable,
      hG.integral_apply u.1.1 u.1.2, hG.integral_apply v.1.1 v.1.2, mul_zero]
    have hne1 : ¬ (i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact huv rfl
    have hne2 : ¬ (i = l ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      apply huv
      ext <;> simp [u, v, min_comm, max_comm]
    simp [hne1, hne2]

/-- A GOE-coupled SK matrix `skCouplingMatrix (G ω)` is `P`-almost surely symmetric
(`IsHermitian`). -/
theorem isHermitian_ae_skCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) :
    ∀ᵐ ω ∂P, (skCouplingMatrix (G ω)).IsHermitian :=
  hG.ae_isHermitian.mono fun _ hω ↦ isHermitian_skCouplingMatrix hω

/-- Every entry `(i, j)` of a GOE-coupled SK matrix `skCouplingMatrix (G ω)` is `P`-integrable. -/
theorem integrable_skCouplingMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) (i j : Fin n) :
    Integrable (fun ω ↦ skCouplingMatrix (G ω) i j) P := by
  simpa only [skCouplingMatrix_apply] using (hG.integrable_apply i j).const_mul _

/-- Every entry `(i, j)` of a GOE-coupled SK matrix `skCouplingMatrix (G ω)` has mean `0`. -/
theorem integral_skCouplingMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) (i j : Fin n) :
    ∫ ω, skCouplingMatrix (G ω) i j ∂P = 0 := by
  simp only [skCouplingMatrix_apply, integral_const_mul, hG.integral_apply, mul_zero]

private lemma skCouplingMatrix_mul_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    skCouplingMatrix G i j * skCouplingMatrix G k l = (1 / (n : ℝ)) * (G i j * G k l) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [skCouplingMatrix_apply, skCouplingMatrix_apply]
  have hsq : (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = 1 / (n : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
  calc
    (1 / Real.sqrt (n : ℝ)) * G i j * ((1 / Real.sqrt (n : ℝ)) * G k l) =
        ((1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ))) * (G i j * G k l) := by ring
    _ = (1 / (n : ℝ)) * (G i j * G k l) := by rw [hsq]

/-- Integrability of any entry product
`skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l` for a real GOE matrix `G`. -/
theorem integrable_skCouplingMatrix_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j k l : Fin n) :
    Integrable (fun ω ↦ skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l) P := by
  simp_rw [skCouplingMatrix_mul_eq]
  exact (integrable_mul_goe hG i j k l).const_mul (1 / (n : ℝ))

/-- Exact SK normalized GOE entry covariance:
$\mathbb{E}[J_{i, j} J_{k, l}] = \frac{1}{n}(\mathbf{1}_{i = k,\, j = l} +
\mathbf{1}_{i = l,\, j = k})$. -/
theorem integral_skCouplingMatrix_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (i j k l : Fin n) :
    ∫ ω, skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l ∂P =
      ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / (n : ℝ) := by
  simp_rw [skCouplingMatrix_mul_eq, integral_const_mul, integral_mul_goe hG i j k l]
  rw [one_div, inv_mul_eq_div]

/-- Exact Gaussian law of `skHamiltonianVec (skCouplingMatrix (G ω)) σ` for `0 < n`: centered
normal with variance $\|\sigma\|_2^4 / (2n)$. -/
theorem hasLaw_skHamiltonianVec_skCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (σ : Fin n → ℝ) :
    HasLaw (fun ω ↦ skHamiltonianVec (skCouplingMatrix (G ω)) σ)
      (gaussianReal 0 (NNReal.mk ((σ ⬝ᵥ σ) ^ 2 / (2 * (n : ℝ))) (by positivity))) P := by
  have hfn : (fun ω ↦ skHamiltonianVec (skCouplingMatrix (G ω)) σ) =
      fun ω ↦ (1 / (2 * Real.sqrt (n : ℝ))) * (σ ⬝ᵥ (G ω *ᵥ σ)) := by
    funext ω
    rw [skHamiltonianVec_def, skCouplingMatrix_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  have hmul := gaussianReal_const_mul (hG.hasLaw_quadForm σ) (1 / (2 * Real.sqrt (n : ℝ)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar :
      NNReal.mk ((1 / (2 * Real.sqrt (n : ℝ))) ^ 2) (sq_nonneg _) *
          NNReal.mk (2 * (σ ⬝ᵥ σ) ^ 2) (by positivity) =
        NNReal.mk ((σ ⬝ᵥ σ) ^ 2 / (2 * (n : ℝ))) (by positivity) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, div_pow, one_pow, mul_pow,
      Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  rw [mul_zero, hvar] at hmul
  rwa [hfn]

/-- Exact Gaussian law of `skMatrixHamiltonian (skCouplingMatrix (G ω)) b` for `0 < n` and any
Boolean spin configuration `b : Fin n → Bool`: centered normal with variance `n / 2`. -/
theorem hasLaw_skMatrixHamiltonian_skCouplingMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (b : Fin n → Bool) :
    HasLaw (fun ω ↦ skMatrixHamiltonian (skCouplingMatrix (G ω)) b)
      (gaussianReal 0 (NNReal.mk ((n : ℝ) / 2) (by positivity))) P := by
  let σ : Fin n → ℝ := fun i ↦ isingSpin (b i)
  have hdot : σ ⬝ᵥ σ = (n : ℝ) := by
    simp [dotProduct, σ, ← sq, isingSpin_sq]
  have hfn : (fun ω ↦ skMatrixHamiltonian (skCouplingMatrix (G ω)) b) =
      fun ω ↦ skHamiltonianVec (skCouplingMatrix (G ω)) σ :=
    funext fun ω ↦ skMatrixHamiltonian_eq_skHamiltonianVec _ b
  have hlaw := hasLaw_skHamiltonianVec_skCouplingMatrix hn hG σ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar : NNReal.mk ((σ ⬝ᵥ σ) ^ 2 / (2 * (n : ℝ))) (by positivity) =
      NNReal.mk ((n : ℝ) / 2) (by positivity) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, hdot]
    field_simp [hn_pos.ne']
  rw [hvar] at hlaw
  rwa [hfn]

/-- Exact SK Hamiltonian disorder covariance under `skCouplingMatrix (G ω)`:
$\mathbb{E}[H_J(\omega_1) H_J(\omega_2)] =
\frac{1}{2n} \bigl(\sum_{i=0}^{n-1} s(\omega_{1,i}) s(\omega_{2,i})\bigr)^2$. -/
theorem integral_skMatrixHamiltonian_mul_skCouplingMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hG : IsGOEMatrix G P) (b₁ b₂ : Fin n → Bool) :
    ∫ ω, skMatrixHamiltonian (skCouplingMatrix (G ω)) b₁ *
        skMatrixHamiltonian (skCouplingMatrix (G ω)) b₂ ∂P =
      (∑ i : Fin n, isingSpin (b₁ i) * isingSpin (b₂ i)) ^ 2 / (2 * (n : ℝ)) := by
  let s₁ : Fin n → ℝ := fun i ↦ isingSpin (b₁ i)
  let s₂ : Fin n → ℝ := fun i ↦ isingSpin (b₂ i)
  have hprod (ω : Ω) :
      skMatrixHamiltonian (skCouplingMatrix (G ω)) b₁ *
          skMatrixHamiltonian (skCouplingMatrix (G ω)) b₂ =
        (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (s₁ i * s₁ j * s₂ k * s₂ l) *
            (skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l) := by
    simp only [skMatrixHamiltonian_def, s₁, s₂]
    rw [show (1 / 2 : ℝ) * (∑ i, ∑ j, skCouplingMatrix (G ω) i j * isingSpin (b₁ i) *
          isingSpin (b₁ j)) *
        ((1 / 2 : ℝ) * (∑ k, ∑ l, skCouplingMatrix (G ω) k l * isingSpin (b₂ k) *
          isingSpin (b₂ l))) =
        (1 / 4 : ℝ) * ((∑ i, ∑ j, skCouplingMatrix (G ω) i j * isingSpin (b₁ i) *
          isingSpin (b₁ j)) *
        (∑ k, ∑ l, skCouplingMatrix (G ω) k l * isingSpin (b₂ k) * isingSpin (b₂ l))) by ring]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hint_term : ∀ i j k l : Fin n,
      Integrable (fun ω ↦ (s₁ i * s₁ j * s₂ k * s₂ l) *
        (skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l)) P :=
    fun i j k l ↦ (integrable_skCouplingMatrix_mul hG i j k l).const_mul _
  simp_rw [hprod, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint_term i j k l]
  have hsum_step :
      (∑ i : Fin n, ∫ ω, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (s₁ i * s₁ j * s₂ k * s₂ l) *
            (skCouplingMatrix (G ω) i j * skCouplingMatrix (G ω) k l) ∂P) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (s₁ i * s₁ j * s₂ k * s₂ l) *
            (((if i = k ∧ j = l then 1 else 0) +
              (if i = l ∧ j = k then 1 else 0)) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint_term i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_term i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_term i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_skCouplingMatrix_mul hG i j k l]
  rw [hsum_step]
  have hsplit_term (i j k l : Fin n) :
      (s₁ i * s₁ j * s₂ k * s₂ l) *
          (((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) / (n : ℝ)) =
        (1 / (n : ℝ)) *
          ((if i = k ∧ j = l then s₁ i * s₁ j * s₂ k * s₂ l else 0) +
            (if i = l ∧ j = k then s₁ i * s₁ j * s₂ k * s₂ l else 0)) := by
    split_ifs <;> ring
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (s₁ i * s₁ j * s₂ k * s₂ l) *
            (((if i = k ∧ j = l then 1 else 0) +
              (if i = l ∧ j = k then 1 else 0)) / (n : ℝ))) =
        (1 / (n : ℝ)) *
          ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              if i = k ∧ j = l then s₁ i * s₁ j * s₂ k * s₂ l else 0) +
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              if i = l ∧ j = k then s₁ i * s₁ j * s₂ k * s₂ l else 0)) := by
    simp_rw [hsplit_term, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i = k ∧ j = l then s₁ i * s₁ j * s₂ k * s₂ l else 0) =
        (∑ i : Fin n, s₁ i * s₂ i) ^ 2 := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
            if i = k ∧ j = l then s₁ i * s₁ j * s₂ k * s₂ l else 0) =
          (s₁ i * s₂ i) * (s₁ j * s₂ j) := by
      intro i j
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp only [true_and, ↓reduceIte]; ring
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hs2 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          if i = l ∧ j = k then s₁ i * s₁ j * s₂ k * s₂ l else 0) =
        (∑ i : Fin n, s₁ i * s₂ i) ^ 2 := by
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ l : Fin n,
            if i = l ∧ j = k then s₁ i * s₁ j * s₂ k * s₂ l else 0) =
          (s₁ i * s₂ i) * (s₁ j * s₂ j) := by
      intro i j
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp only [and_self, ↓reduceIte]; ring
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hsplit, hs1, hs2]
  field_simp [hn_pos.ne']
  ring

end GOECovariance

section Witnesses

/-- Positive and negative two-spin (`Fin 2`) witnesses for the SK coupling matrix, Hamiltonian sign
convention, Gibbs probability weights, and GOE covariance laws under `goeMatrixMeasure 2`. -/
theorem exists_nontrivial_skCouplingMatrix_goe :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      J.IsHermitian ∧ J 0 1 ≠ 0 ∧ ¬ (skCouplingMatrix A).IsHermitian ∧
      skMatrixHamiltonian J (fun _ ↦ true) = 1 ∧
      isingHamiltonian J 0 (fun _ ↦ true) = -1 ∧
      (skGibbsMeasure 1 J).real {fun _ ↦ true} ≠
        (skGibbsMeasure 1 J).real {fun i ↦ decide (i = 0)} ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 0 * skCouplingMatrix M 0 0 ∂goeMatrixMeasure 2) = 1 ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 1 * skCouplingMatrix M 0 1 ∂goeMatrixMeasure 2) = 1 / 2 ∧
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 0 * skCouplingMatrix M 0 1 ∂goeMatrixMeasure 2) = 0 ∧
      HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          skMatrixHamiltonian (skCouplingMatrix M) (fun _ ↦ true))
        (gaussianReal 0 1) (goeMatrixMeasure 2) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hJ_herm : J.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [J, Matrix.of_apply, star_trivial, eq_comm]
  have hJ01 : J 0 1 ≠ 0 := by norm_num [J]
  have hA_not : ¬ (skCouplingMatrix A).IsHermitian := by
    intro h
    have h01 : skCouplingMatrix A 0 1 = skCouplingMatrix A 1 0 := by
      simpa only [star_trivial] using (h.apply 0 1).symm
    simp only [skCouplingMatrix_apply, A, Matrix.of_apply] at h01
    norm_num at h01
  have hH_sk : skMatrixHamiltonian J (fun _ ↦ true) = 1 := by
    simp [skMatrixHamiltonian_def, J, Fin.sum_univ_two]
    norm_num
  have hH_ising : isingHamiltonian J 0 (fun _ ↦ true) = -1 := by
    rw [← neg_neg (isingHamiltonian J 0 (fun _ ↦ true)),
      ← skMatrixHamiltonian_eq_neg_isingHamiltonian, hH_sk]
  have hgibbs_ne :
      (skGibbsMeasure 1 J).real {fun _ ↦ true} ≠
        (skGibbsMeasure 1 J).real {fun i ↦ decide (i = 0)} := by
    simp only [skGibbsMeasure_real_singleton, ne_eq,
      div_left_inj₀ (skMatrixPartition_pos 1 J).ne']
    have hH2 : skMatrixHamiltonian J (fun i ↦ decide (i = 0)) = -1 := by
      simp [skMatrixHamiltonian_def, J, Fin.sum_univ_two]
      norm_num
    rw [skBoltzmannWeight_def, skBoltzmannWeight_def, hH_sk, hH2, one_mul, one_mul,
      Real.exp_eq_exp]
    norm_num
  have hgoe := isGOEMatrix_id_goeMatrixMeasure 2
  have hcov00 :
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 0 * skCouplingMatrix M 0 0 ∂goeMatrixMeasure 2) = 1 := by
    simpa [id_eq] using integral_skCouplingMatrix_mul hgoe 0 0 0 0 |>.trans (by norm_num)
  have hcov01 :
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 1 * skCouplingMatrix M 0 1 ∂goeMatrixMeasure 2) = 1 / 2 := by
    simpa [id_eq] using integral_skCouplingMatrix_mul hgoe 0 1 0 1 |>.trans (by norm_num)
  have hcov_off :
      (∫ M : Matrix (Fin 2) (Fin 2) ℝ,
        skCouplingMatrix M 0 0 * skCouplingMatrix M 0 1 ∂goeMatrixMeasure 2) = 0 := by
    simpa [id_eq] using integral_skCouplingMatrix_mul hgoe 0 0 0 1 |>.trans (by norm_num)
  have hlaw :
      HasLaw (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          skMatrixHamiltonian (skCouplingMatrix M) (fun _ ↦ true))
        (gaussianReal 0 1) (goeMatrixMeasure 2) := by
    have h := hasLaw_skMatrixHamiltonian_skCouplingMatrix (by decide) hgoe (fun _ ↦ true)
    have hv : NNReal.mk (((2 : ℕ) : ℝ) / 2) (by positivity) = 1 := by
      apply NNReal.coe_injective
      norm_num
    rw [hv] at h
    simpa only [id_eq] using h
  exact ⟨J, A, hJ_herm, hJ01, hA_not, hH_sk, hH_ising, hgibbs_ne, hcov00, hcov01, hcov_off, hlaw⟩

end Witnesses

end ProbabilityTheory
