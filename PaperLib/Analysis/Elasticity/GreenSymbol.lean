module

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Space Isotropic Elastostatic Green Tensor Symbol and Walpole Decomposition

Fourier-space elastostatic Green tensor symbol $\hat{\Gamma}_0(\xi)$ for a $d$-dimensional
isotropic reference medium with bulk modulus $\kappa_0$ and shear modulus $\mu_0$:
1. Explicit symbol construction (`Elasticity.greenSymbol`) via `psiVec` and `psiBasis`, minor/major
   symmetries, $0$-homogeneity, and evenness.
2. Complexified Fourier-space elastostatic algebraic solver (`Elasticity.fourierDisplacement`,
   `Elasticity.fourierSymGrad`), verifying the momentum equilibrium equation, divergence identity,
   uniqueness, and strain–polarization identity
   $\widehat{\nabla_s u} = -\hat{\Gamma}_0(\xi) : \hat{\tau}$.
3. Orthogonal Walpole decomposition (`Elasticity.greenIso`, `Elasticity.greenPerp`) with
   $\xi$-independent projections `lambdaJ` and `lambdaK`, exact eigenspace spectrum, positive
   semidefiniteness, and uniform real/complex Frobenius operator norm bounds.
4. Eshelby spherical inclusion tensor (`Elasticity.eshelbyTensorSphere`) and its exact compliance
   coincidence $\mathcal{S}_B : \mathcal{L}_0^{-1} = \Gamma_0^{\mathrm{iso}}$, plus nontrivial
   `Fin 2` witnesses.

## Main declarations

- `Elasticity.greenAlpha0`, `Elasticity.greenBeta0`, `Elasticity.psiVec`, `Elasticity.psiBasis`,
  `Elasticity.greenSymbol`, `Elasticity.hasMinorSymm_greenSymbol`,
  `Elasticity.hasMajorSymm_greenSymbol`, `Elasticity.greenSymbol_smul`,
  `Elasticity.greenSymbol_neg`.
- `Elasticity.applyMatrixComplex`, `Elasticity.fourierDisplacement`, `Elasticity.fourierSymGrad`,
  `Elasticity.fourierDisplacement_dot_eq`, `Elasticity.fourierDisplacement_equilibrium`,
  `Elasticity.fourierDisplacement_unique`,
  `Elasticity.fourierSymGrad_fourierDisplacement_eq_neg_greenSymbol`.
- `Elasticity.lambdaJ`, `Elasticity.lambdaK`, `Elasticity.greenIso`, `Elasticity.greenPerp`,
  `Elasticity.quadContract_greenSymbol_sphericalProjector`,
  `Elasticity.quadContract_greenSymbol_deviatoricProjector`,
  `Elasticity.greenSymbol_eq_greenIso_add_greenPerp`,
  `Elasticity.quadContract_greenPerp_sphericalProjector`,
  `Elasticity.quadContract_greenPerp_deviatoricProjector`.
- `Elasticity.applyMatrix_greenSymbol_psiVec`, `Elasticity.applyMatrix_greenSymbol_shear`,
  `Elasticity.applyMatrix_greenSymbol_eq_zero_of_mulVec_eq_zero`,
  `Elasticity.frobenius_inner_applyMatrix_greenSymbol_nonneg`,
  `Elasticity.frobenius_norm_applyMatrix_greenSymbol_le`,
  `Elasticity.frobenius_norm_applyMatrixComplex_greenSymbol_le`.
- `Elasticity.eshelbySphereBulk`, `Elasticity.eshelbySphereShear`, `Elasticity.eshelbyTheta0`,
  `Elasticity.eshelbyTensorSphere`,
  `Elasticity.tensorComp_eshelbyTensorSphere_compliance_eq_greenIso`,
  `Elasticity.greenSymbol_ne_zero_fin_two`, `Elasticity.greenPerp_ne_zero_fin_two`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma dotProduct_self_pos {d : ℕ} {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    0 < dotProduct ξ ξ := by
  rcases Function.ne_iff.mp hξ with ⟨i, hi⟩
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j)) (Finset.mem_univ i))

private lemma dotProduct_self_ne_zero {d : ℕ} {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    dotProduct ξ ξ ≠ 0 := (dotProduct_self_pos hξ).ne'

private lemma sum_sq_eq_dotProduct {d : ℕ} (ξ : Fin d → ℝ) :
    ∑ i : Fin d, ξ i ^ 2 = dotProduct ξ ξ := by simp only [dotProduct, sq]

private lemma frobenius_inner_smul_right_real {d : ℕ} (r : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

/-! ### Green Tensor Symbol Construction and Symmetries -/

section SymbolDefinition

/-- Coefficient `α₀ = (4 μ₀)⁻¹` in the Fourier-space Green tensor symbol. -/
noncomputable def greenAlpha0 (μ₀ : ℝ) : ℝ := (4 * μ₀)⁻¹

theorem greenAlpha0_def (μ₀ : ℝ) : greenAlpha0 μ₀ = (4 * μ₀)⁻¹ := by rfl

/-- Coefficient `β₀ = -μ₀⁻¹ (d κ₀ + (d - 2) μ₀) / (d κ₀ + 2 (d - 1) μ₀)` in the Green symbol. -/
noncomputable def greenBeta0 (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  -μ₀⁻¹ * (((d : ℝ) * κ₀ + ((d : ℝ) - 2) * μ₀) / ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀))

theorem greenBeta0_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    greenBeta0 d κ₀ μ₀ =
      -μ₀⁻¹ * (((d : ℝ) * κ₀ + ((d : ℝ) - 2) * μ₀) /
        ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)) := by rfl

/-- Rank-one symmetric wavevector tensor `ψ(ξ) = ξ ⊗ ξ`. -/
def psiVec {d : ℕ} (ξ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ξ i * ξ j

theorem psiVec_def {d : ℕ} (ξ : Fin d → ℝ) : psiVec ξ = Matrix.of fun i j ↦ ξ i * ξ j := by rfl

@[simp, grind =] theorem psiVec_apply {d : ℕ} (ξ : Fin d → ℝ) (i j : Fin d) :
    psiVec ξ i j = ξ i * ξ j := by rfl

/-- Symmetric wavevector basis tensor `ψ_k(ξ) = ξ ⊗ e_k + e_k ⊗ ξ`. -/
def psiBasis {d : ℕ} (ξ : Fin d → ℝ) (k : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k j + (1 : Matrix (Fin d) (Fin d) ℝ) k i * ξ j

theorem psiBasis_def {d : ℕ} (ξ : Fin d → ℝ) (k : Fin d) :
    psiBasis ξ k = Matrix.of fun i j ↦
      ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k j + (1 : Matrix (Fin d) (Fin d) ℝ) k i * ξ j := by rfl

@[simp, grind =] theorem psiBasis_apply {d : ℕ} (ξ : Fin d → ℝ) (k i j : Fin d) :
    psiBasis ξ k i j =
      ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k j + (1 : Matrix (Fin d) (Fin d) ℝ) k i * ξ j := by rfl

theorem isSymm_psiVec {d : ℕ} (ξ : Fin d → ℝ) : (psiVec ξ).IsSymm := by
  ext i j; simp only [transpose_apply, psiVec_apply, mul_comm]

theorem isSymm_psiBasis {d : ℕ} (ξ : Fin d → ℝ) (k : Fin d) : (psiBasis ξ k).IsSymm := by
  ext i j; simp only [transpose_apply, psiBasis_apply]; ring

@[simp, grind =] theorem psiVec_zero {d : ℕ} : psiVec (0 : Fin d → ℝ) = 0 := by ext i j; simp

@[simp, grind =] theorem psiBasis_zero {d : ℕ} (k : Fin d) : psiBasis (0 : Fin d → ℝ) k = 0 := by
  ext i j; simp

theorem psiVec_smul {d : ℕ} (t : ℝ) (ξ : Fin d → ℝ) : psiVec (t • ξ) = (t ^ 2) • psiVec ξ := by
  ext i j; simp only [psiVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

theorem psiBasis_smul {d : ℕ} (t : ℝ) (ξ : Fin d → ℝ) (k : Fin d) :
    psiBasis (t • ξ) k = t • psiBasis ξ k := by
  ext i j; simp only [psiBasis_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring

@[simp, grind =] theorem trace_psiVec {d : ℕ} (ξ : Fin d → ℝ) :
    (psiVec ξ).trace = dotProduct ξ ξ := by
  simp only [Matrix.trace, diag_apply, psiVec_apply, dotProduct]

@[simp, grind =] theorem trace_psiBasis {d : ℕ} (ξ : Fin d → ℝ) (k : Fin d) :
    (psiBasis ξ k).trace = 2 * ξ k := by
  simp only [Matrix.trace, diag_apply, psiBasis_apply]
  rw [Finset.sum_eq_single k]
  · simp; ring
  · intro i _ hik; simp [Ne.symm hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem frobenius_norm_sq_psiVec {d : ℕ} (ξ : Fin d → ℝ) :
    ‖psiVec ξ‖ ^ 2 = (dotProduct ξ ξ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, dotProduct, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [psiVec_apply]; ring

theorem frobenius_norm_sq_psiBasis {d : ℕ} (ξ : Fin d → ℝ) (k : Fin d) :
    ‖psiBasis ξ k‖ ^ 2 = 2 * (dotProduct ξ ξ + ξ k ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have hexp : ∀ i j : Fin d, psiBasis ξ k i j * psiBasis ξ k i j =
      ξ i ^ 2 * ((1 : Matrix (Fin d) (Fin d) ℝ) k j * (1 : Matrix (Fin d) (Fin d) ℝ) k j) +
      2 * (ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k i) *
        (ξ j * (1 : Matrix (Fin d) (Fin d) ℝ) k j) +
      ((1 : Matrix (Fin d) (Fin d) ℝ) k i * (1 : Matrix (Fin d) (Fin d) ℝ) k i) * ξ j ^ 2 := by
    intro i j; simp only [psiBasis_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin d, ∑ j : Fin d,
      ξ i ^ 2 * ((1 : Matrix (Fin d) (Fin d) ℝ) k j * (1 : Matrix (Fin d) (Fin d) ℝ) k j) =
      dotProduct ξ ξ := by
    rw [← sum_sq_eq_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : ∑ i : Fin d, ∑ j : Fin d,
      2 * (ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k i) *
        (ξ j * (1 : Matrix (Fin d) (Fin d) ℝ) k j) = 2 * ξ k ^ 2 := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp; ring
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h3 : ∑ i : Fin d, ∑ j : Fin d,
      ((1 : Matrix (Fin d) (Fin d) ℝ) k i * (1 : Matrix (Fin d) (Fin d) ℝ) k i) * ξ j ^ 2 =
      dotProduct ξ ξ := by
    rw [Finset.sum_eq_single k]
    · simp [sum_sq_eq_dotProduct]
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [h1, h2, h3]; ring

/-- Fourier-space isotropic elastostatic Green tensor symbol `Γ̂₀(ξ)` (vanishing at `ξ = 0`). -/
noncomputable def greenSymbol {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) : FourthOrderTensor (Fin d) :=
  (greenAlpha0 μ₀ / dotProduct ξ ξ) • (∑ k : Fin d, outerProd (psiBasis ξ k) (psiBasis ξ k)) +
    (greenBeta0 d κ₀ μ₀ / (dotProduct ξ ξ) ^ 2) • outerProd (psiVec ξ) (psiVec ξ)

theorem greenSymbol_def {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    greenSymbol κ₀ μ₀ ξ =
      (greenAlpha0 μ₀ / dotProduct ξ ξ) • (∑ k : Fin d, outerProd (psiBasis ξ k) (psiBasis ξ k)) +
        (greenBeta0 d κ₀ μ₀ / (dotProduct ξ ξ) ^ 2) • outerProd (psiVec ξ) (psiVec ξ) := by rfl

@[simp, grind =]
theorem greenSymbol_zero {d : ℕ} (κ₀ μ₀ : ℝ) : greenSymbol κ₀ μ₀ (0 : Fin d → ℝ) = 0 := by
  funext i j k l; simp [greenSymbol_def]

theorem hasMinorSymm_greenSymbol {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    HasMinorSymm (greenSymbol κ₀ μ₀ ξ) := by
  rw [greenSymbol_def]
  exact hasMinorSymm_add
    (hasMinorSymm_smul _ (hasMinorSymm_sum _ fun k _ ↦
      hasMinorSymm_outerProd (isSymm_psiBasis ξ k) (isSymm_psiBasis ξ k)))
    (hasMinorSymm_smul _ (hasMinorSymm_outerProd (isSymm_psiVec ξ) (isSymm_psiVec ξ)))

theorem hasMajorSymm_greenSymbol {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    HasMajorSymm (greenSymbol κ₀ μ₀ ξ) := by
  rw [greenSymbol_def]
  exact hasMajorSymm_add
    (hasMajorSymm_smul _ (hasMajorSymm_sum _ fun k _ ↦ hasMajorSymm_outerProd_self _))
    (hasMajorSymm_smul _ (hasMajorSymm_outerProd_self _))

/-- Zero-homogeneity `Γ̂₀(t • ξ) = Γ̂₀(ξ)` for nonzero real scalars `t ≠ 0`. -/
theorem greenSymbol_smul {d : ℕ} (κ₀ μ₀ : ℝ) {t : ℝ} (ht : t ≠ 0) (ξ : Fin d → ℝ) :
    greenSymbol κ₀ μ₀ (t • ξ) = greenSymbol κ₀ μ₀ ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hr : dotProduct ξ ξ ≠ 0 := dotProduct_self_ne_zero hξ
  have hdot : dotProduct (t • ξ) (t • ξ) = t ^ 2 * dotProduct ξ ξ := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  funext i j k l
  simp only [greenSymbol_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    outerProd_apply, psiBasis_smul, psiVec_smul, Matrix.smul_apply, hdot]
  have hsum : ∑ r : Fin d, t * psiBasis ξ r i j * (t * psiBasis ξ r k l) =
      t ^ 2 * ∑ r : Fin d, psiBasis ξ r i j * psiBasis ξ r k l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]; field_simp [ht, hr]

/-- Evenness `Γ̂₀(-ξ) = Γ̂₀(ξ)`. -/
theorem greenSymbol_neg {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    greenSymbol κ₀ μ₀ (-ξ) = greenSymbol κ₀ μ₀ ξ := by
  have h : -ξ = (-1 : ℝ) • ξ := by ext i; simp
  rw [h, greenSymbol_smul κ₀ μ₀ (by norm_num)]

end SymbolDefinition

/-! ### Complexified Fourier-Space Elastostatic Solver -/

section FourierElastostatics

/-- Complex double contraction `C : A` of a real fourth-order tensor `C` with a complex matrix. -/
def applyMatrixComplex {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∑ k : ι, ∑ l : ι, (C i j k l : ℂ) * A k l

theorem applyMatrixComplex_def {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (A : Matrix ι ι ℂ) :
    applyMatrixComplex C A = Matrix.of fun i j ↦ ∑ k : ι, ∑ l : ι, (C i j k l : ℂ) * A k l := by
  rfl

@[simp, grind =] theorem applyMatrixComplex_apply {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (A : Matrix ι ι ℂ) (i j : ι) :
    applyMatrixComplex C A i j = ∑ k : ι, ∑ l : ι, (C i j k l : ℂ) * A k l := by rfl

/-- Fourier-space displacement mode `û(ξ)` solving the isotropic reference elastostatic problem
for polarization `τ̂`. -/
noncomputable def fourierDisplacement {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ)
    (τHat : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℂ :=
  let ξC : Fin d → ℂ := fun i ↦ (ξ i : ℂ)
  let r2 : ℂ := ((dotProduct ξ ξ : ℝ) : ℂ)
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  fun i ↦ c * ((-(μ₀ : ℂ)⁻¹ / r2) * τHat.mulVec ξC i -
    ((greenBeta0 d κ₀ μ₀ : ℂ) / r2 ^ 2) * dotProduct ξC (τHat.mulVec ξC) * ξC i)

theorem fourierDisplacement_def {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ)
    (τHat : Matrix (Fin d) (Fin d) ℂ) :
    fourierDisplacement κ₀ μ₀ ξ τHat =
      let ξC : Fin d → ℂ := fun i ↦ (ξ i : ℂ)
      let r2 : ℂ := ((dotProduct ξ ξ : ℝ) : ℂ)
      let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
      fun i ↦ c * ((-(μ₀ : ℂ)⁻¹ / r2) * τHat.mulVec ξC i -
        ((greenBeta0 d κ₀ μ₀ : ℂ) / r2 ^ 2) * dotProduct ξC (τHat.mulVec ξC) * ξC i) := by rfl

/-- Fourier-space symmetric gradient `π i (û ⊗ ξ + ξ ⊗ û)`. -/
noncomputable def fourierSymGrad {d : ℕ} (ξ : Fin d → ℝ) (uHat : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ (Real.pi : ℂ) * Complex.I * (uHat i * (ξ j : ℂ) + uHat j * (ξ i : ℂ))

theorem fourierSymGrad_def {d : ℕ} (ξ : Fin d → ℝ) (uHat : Fin d → ℂ) :
    fourierSymGrad ξ uHat =
      Matrix.of fun i j ↦
        (Real.pi : ℂ) * Complex.I * (uHat i * (ξ j : ℂ) + uHat j * (ξ i : ℂ)) := by rfl

@[simp, grind =] theorem fourierSymGrad_apply {d : ℕ} (ξ : Fin d → ℝ) (uHat : Fin d → ℂ)
    (i j : Fin d) :
    fourierSymGrad ξ uHat i j =
      (Real.pi : ℂ) * Complex.I * (uHat i * (ξ j : ℂ) + uHat j * (ξ i : ℂ)) := by rfl

private lemma dotProduct_ofReal {d : ℕ} (ξ : Fin d → ℝ) :
    dotProduct (fun i ↦ (ξ i : ℂ)) (fun i ↦ (ξ i : ℂ)) = ((dotProduct ξ ξ : ℝ) : ℂ) := by
  simp [dotProduct]

private lemma two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Fourier-space divergence identity `û · ξ = -(2πi |ξ|²)⁻¹ d (ξ · τ̂ · ξ) / (d κ₀ + 2(d-1)μ₀)`. -/
theorem fourierDisplacement_dot_eq {d : ℕ} {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    (τHat : Matrix (Fin d) (Fin d) ℂ) :
    dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) (fun i ↦ (ξ i : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((dotProduct ξ ξ : ℝ) : ℂ))⁻¹ *
        ((d : ℂ) * dotProduct (fun i ↦ (ξ i : ℂ)) (τHat.mulVec (fun i ↦ (ξ i : ℂ))) /
          (((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ : ℝ) : ℂ)) := by
  have hrC : ((dotProduct ξ ξ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dotProduct_self_ne_zero hξ)
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := two_pi_I_ne_zero
  let ξC : Fin d → ℂ := fun i ↦ (ξ i : ℂ)
  have hdot : dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) ξC =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((-(μ₀ : ℂ)⁻¹ / ((dotProduct ξ ξ : ℝ) : ℂ)) * dotProduct (τHat.mulVec ξC) ξC -
          ((greenBeta0 d κ₀ μ₀ : ℂ) / ((dotProduct ξ ξ : ℝ) : ℂ) ^ 2) *
            dotProduct ξC (τHat.mulVec ξC) * dotProduct ξC ξC) := by
    let a : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    let b : ℂ := -(μ₀ : ℂ)⁻¹ / ((dotProduct ξ ξ : ℝ) : ℂ)
    let c : ℂ := ((greenBeta0 d κ₀ μ₀ : ℂ) / ((dotProduct ξ ξ : ℝ) : ℂ) ^ 2) *
      dotProduct ξC (τHat.mulVec ξC)
    change ∑ i : Fin d, a * (b * (τHat.mulVec ξC) i - c * ξC i) * ξC i =
      a * (b * (∑ i : Fin d, (τHat.mulVec ξC) i * ξC i) - c * (∑ i : Fin d, ξC i * ξC i))
    have hexp : ∀ i : Fin d, a * (b * (τHat.mulVec ξC) i - c * ξC i) * ξC i =
        (a * b) * ((τHat.mulVec ξC) i * ξC i) - (a * c) * (ξC i * ξC i) := fun i ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  set D : ℂ := (((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ : ℝ) : ℂ)
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hD_eq : D = (d : ℂ) * (κ₀ : ℂ) + 2 * ((d : ℂ) - 1) * (μ₀ : ℂ) := by
    dsimp only [D]; push_cast; rfl
  have hβ : ((greenBeta0 d κ₀ μ₀ : ℝ) : ℂ) =
      -(μ₀ : ℂ)⁻¹ * (((d : ℂ) * (κ₀ : ℂ) + ((d : ℂ) - 2) * (μ₀ : ℂ)) / D) := by
    rw [greenBeta0_def]; dsimp only [D]; push_cast; rfl
  change dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) ξC =
    -(2 * (Real.pi : ℂ) * Complex.I * ((dotProduct ξ ξ : ℝ) : ℂ))⁻¹ *
      ((d : ℂ) * dotProduct ξC (τHat.mulVec ξC) / D)
  rw [hdot, dotProduct_comm (τHat.mulVec ξC) ξC, dotProduct_ofReal, hβ]
  field_simp [h2piI, hrC, hμC, hD]
  rw [hD_eq]; ring

/-- `fourierDisplacement` satisfies the Fourier-space elastostatic equilibrium equation. -/
theorem fourierDisplacement_equilibrium {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    (τHat : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) *
        dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) (fun j ↦ (ξ j : ℂ)) * (ξ i : ℂ) +
      (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * fourierDisplacement κ₀ μ₀ ξ τHat i =
      -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * τHat.mulVec (fun j ↦ (ξ j : ℂ)) i := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hrC : ((dotProduct ξ ξ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dotProduct_self_ne_zero hξ)
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := two_pi_I_ne_zero
  rw [fourierDisplacement_dot_eq hμ hden hξ τHat]
  set D : ℂ := (((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ : ℝ) : ℂ)
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hβ : ((greenBeta0 d κ₀ μ₀ : ℝ) : ℂ) =
      -(μ₀ : ℂ)⁻¹ * (((d : ℂ) * (κ₀ : ℂ) + ((d : ℂ) - 2) * (μ₀ : ℂ)) / D) := by
    rw [greenBeta0_def]; simp only [D]; push_cast; rfl
  simp only [fourierDisplacement_def, hβ]
  push_cast
  field_simp [hdC, hrC, hμC, hD, h2piI]
  ring

/-- Uniqueness of the solution to the Fourier-space elastostatic equilibrium equation
for `ξ ≠ 0`. -/
theorem fourierDisplacement_unique {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    (τHat : Matrix (Fin d) (Fin d) ℂ) {uHat : Fin d → ℂ}
    (hu : ∀ i : Fin d,
      ((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) *
          dotProduct uHat (fun j ↦ (ξ j : ℂ)) * (ξ i : ℂ) +
        (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * uHat i =
        -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * τHat.mulVec (fun j ↦ (ξ j : ℂ)) i) :
    uHat = fourierDisplacement κ₀ μ₀ ξ τHat := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hrC : ((dotProduct ξ ξ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dotProduct_self_ne_zero hξ)
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hdenC : (((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden
  let ξC : Fin d → ℂ := fun j ↦ (ξ j : ℂ)
  have hdotEq : dotProduct uHat ξC = dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) ξC := by
    have hdiff : ∑ i : Fin d,
        (((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) * dotProduct uHat ξC * ξC i +
          (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * uHat i) * ξC i =
        ∑ i : Fin d,
        (((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) *
            dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) ξC * ξC i +
          (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * fourierDisplacement κ₀ μ₀ ξ τHat i) * ξC i :=
      (Finset.sum_congr rfl fun i _ ↦ congrArg (· * ξC i) (hu i)).trans
        (Finset.sum_congr rfl fun i _ ↦
          congrArg (· * ξC i) (fourierDisplacement_equilibrium hd hμ hden hξ τHat i)).symm
    have hlin : ∀ v : Fin d → ℂ,
        ∑ i : Fin d, (((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) * dotProduct v ξC * ξC i +
          (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * v i) * ξC i =
        (((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ : ℝ) : ℂ) / (d : ℂ) *
          ((dotProduct ξ ξ : ℝ) : ℂ) * dotProduct v ξC := by
      intro v
      have hexp : ∀ i : Fin d,
          (((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) * dotProduct v ξC * ξC i +
            (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * v i) * ξC i =
          ((κ₀ + ((d : ℝ) - 2) / (d : ℝ) * μ₀ : ℝ) : ℂ) * dotProduct v ξC * (ξC i * ξC i) +
            (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) * (v i * ξC i) := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsq : ∑ i : Fin d, ξC i * ξC i = ((dotProduct ξ ξ : ℝ) : ℂ) := dotProduct_ofReal ξ
      have hv : ∑ i : Fin d, v i * ξC i = dotProduct v ξC := rfl
      rw [hsq, hv]; push_cast; field_simp [hdC]; ring
    rw [hlin, hlin] at hdiff
    exact mul_left_cancel₀ (mul_ne_zero (div_ne_zero hdenC hdC) hrC) hdiff
  funext i
  have h1 := hu i
  have h2 := fourierDisplacement_equilibrium hd hμ hden hξ τHat i
  have hsub : (μ₀ : ℂ) * ((dotProduct ξ ξ : ℝ) : ℂ) *
      (uHat i - fourierDisplacement κ₀ μ₀ ξ τHat i) = 0 := by
    have hdot' : dotProduct uHat (fun j ↦ (ξ j : ℂ)) =
        dotProduct (fourierDisplacement κ₀ μ₀ ξ τHat) (fun j ↦ (ξ j : ℂ)) := hdotEq
    rw [hdot'] at h1; linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hμC hrC))

/-- Exact Fourier-space strain–Green identity `∇_s^ û = -Γ̂₀(ξ) : τ̂` for symmetric `τ̂`. -/
theorem fourierSymGrad_fourierDisplacement_eq_neg_greenSymbol {d : ℕ} {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {τHat : Matrix (Fin d) (Fin d) ℂ} (hτ : τHat.IsSymm) :
    fourierSymGrad ξ (fourierDisplacement κ₀ μ₀ ξ τHat) =
      -applyMatrixComplex (greenSymbol κ₀ μ₀ ξ) τHat := by
  have hrC : ((dotProduct ξ ξ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dotProduct_self_ne_zero hξ)
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := two_pi_I_ne_zero
  let ξC : Fin d → ℂ := fun i ↦ (ξ i : ℂ)
  have hpsiB : ∀ r : Fin d, ∑ k : Fin d, ∑ l : Fin d, (psiBasis ξ r k l : ℂ) * τHat k l =
      2 * τHat.mulVec ξC r := by
    intro r
    have hsplit : ∀ k l : Fin d, (psiBasis ξ r k l : ℂ) * τHat k l =
        (ξ k : ℂ) * ((1 : Matrix (Fin d) (Fin d) ℝ) r l : ℂ) * τHat k l +
          ((1 : Matrix (Fin d) (Fin d) ℝ) r k : ℂ) * (ξ l : ℂ) * τHat k l := fun k l ↦ by
      simp only [psiBasis_apply]; push_cast; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin d, ∑ l : Fin d,
        (ξ k : ℂ) * ((1 : Matrix (Fin d) (Fin d) ℝ) r l : ℂ) * τHat k l = τHat.mulVec ξC r := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp [hτ.apply r k, ξC]; ring
      · intro l _ hlr; simp [Ne.symm hlr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have h2 : ∑ k : Fin d, ∑ l : Fin d,
        ((1 : Matrix (Fin d) (Fin d) ℝ) r k : ℂ) * (ξ l : ℂ) * τHat k l = τHat.mulVec ξC r := by
      rw [Finset.sum_eq_single r]
      · simp only [mulVec, dotProduct]; exact Finset.sum_congr rfl fun l _ ↦ by simp [ξC]; ring
      · intro k _ hkr; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [h1, h2]; ring
  have hpsiV : ∑ k : Fin d, ∑ l : Fin d, (psiVec ξ k l : ℂ) * τHat k l =
      dotProduct ξC (τHat.mulVec ξC) := by
    simp only [psiVec_apply, dotProduct, mulVec, Finset.mul_sum, ξC]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
  ext i j
  simp only [Matrix.neg_apply, applyMatrixComplex_apply, greenSymbol_def, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, outerProd_apply]
  have hG : ∑ k : Fin d, ∑ l : Fin d,
      ((greenAlpha0 μ₀ / dotProduct ξ ξ * ∑ r : Fin d, psiBasis ξ r i j * psiBasis ξ r k l +
        greenBeta0 d κ₀ μ₀ / dotProduct ξ ξ ^ 2 * (psiVec ξ i j * psiVec ξ k l) : ℝ) : ℂ) *
        τHat k l =
      ((greenAlpha0 μ₀ / dotProduct ξ ξ : ℝ) : ℂ) *
          (∑ r : Fin d, (psiBasis ξ r i j : ℂ) * (2 * τHat.mulVec ξC r)) +
        ((greenBeta0 d κ₀ μ₀ / dotProduct ξ ξ ^ 2 : ℝ) : ℂ) * (psiVec ξ i j : ℂ) *
          dotProduct ξC (τHat.mulVec ξC) := by
    have hexp : ∀ k l : Fin d,
        ((greenAlpha0 μ₀ / dotProduct ξ ξ * ∑ r : Fin d, psiBasis ξ r i j * psiBasis ξ r k l +
          greenBeta0 d κ₀ μ₀ / dotProduct ξ ξ ^ 2 * (psiVec ξ i j * psiVec ξ k l) : ℝ) : ℂ) *
          τHat k l =
        ((greenAlpha0 μ₀ / dotProduct ξ ξ : ℝ) : ℂ) *
            (∑ r : Fin d, (psiBasis ξ r i j : ℂ) * ((psiBasis ξ r k l : ℂ) * τHat k l)) +
          ((greenBeta0 d κ₀ μ₀ / dotProduct ξ ξ ^ 2 : ℝ) : ℂ) * (psiVec ξ i j : ℂ) *
            ((psiVec ξ k l : ℂ) * τHat k l) := fun k l ↦ by
      push_cast
      rw [add_mul]
      congr 1
      · rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      · ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      have hcomm : ∑ k : Fin d, ∑ l : Fin d,
          ∑ r : Fin d, (psiBasis ξ r i j : ℂ) * ((psiBasis ξ r k l : ℂ) * τHat k l) =
          ∑ r : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (psiBasis ξ r i j : ℂ) * ((psiBasis ξ r k l : ℂ) * τHat k l) := by
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      rw [hpsiB r]
    · rw [hpsiV]
  rw [hG]
  have hsumB : ∑ r : Fin d, (psiBasis ξ r i j : ℂ) * (2 * τHat.mulVec ξC r) =
      2 * (ξC i * τHat.mulVec ξC j + ξC j * τHat.mulVec ξC i) := by
    have hs : ∀ r : Fin d, (psiBasis ξ r i j : ℂ) * (2 * τHat.mulVec ξC r) =
        2 * ξC i * (((1 : Matrix (Fin d) (Fin d) ℝ) r j : ℂ) * τHat.mulVec ξC r) +
          2 * ξC j * (((1 : Matrix (Fin d) (Fin d) ℝ) r i : ℂ) * τHat.mulVec ξC r) := fun r ↦ by
      simp only [psiBasis_apply, ξC]; push_cast; ring
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hidx : ∀ t : Fin d,
        ∑ r : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) r t : ℂ) * τHat.mulVec ξC r =
          τHat.mulVec ξC t := fun t ↦ by
      rw [Finset.sum_eq_single t]
      · simp
      · intro r _ hrt; simp [hrt]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [hidx j, hidx i]; ring
  rw [hsumB]
  simp only [fourierSymGrad_apply, fourierDisplacement_def, greenAlpha0_def, psiVec_apply]
  push_cast
  field_simp [h2piI, hrC, hμC]
  simp only [ξC]; ring

end FourierElastostatics

/-! ### Orthogonal Walpole Decomposition of the Green Tensor Symbol -/

section WalpoleDecomposition

/-- Spherical Walpole projection scalar `λ_J = (d κ₀ + 2 (d - 1) μ₀)⁻¹`. -/
noncomputable def lambdaJ (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)⁻¹

theorem lambdaJ_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    lambdaJ d κ₀ μ₀ = ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)⁻¹ := by rfl

/-- Deviatoric Walpole projection scalar
`λ_K = d (d - 1) (κ₀ + 2 μ₀) / (2 μ₀ (d κ₀ + 2 (d - 1) μ₀))`. -/
noncomputable def lambdaK (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  ((d : ℝ) * ((d : ℝ) - 1) * (κ₀ + 2 * μ₀)) /
    (2 * μ₀ * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀))

theorem lambdaK_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    lambdaK d κ₀ μ₀ = ((d : ℝ) * ((d : ℝ) - 1) * (κ₀ + 2 * μ₀)) /
      (2 * μ₀ * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)) := by rfl

/-- Relation `λ_J = d⁻¹ (4 α₀ + β₀)`. -/
theorem lambdaJ_eq_alpha_beta {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) :
    (d : ℝ)⁻¹ * (4 * greenAlpha0 μ₀ + greenBeta0 d κ₀ μ₀) = lambdaJ d κ₀ μ₀ := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [greenAlpha0_def, greenBeta0_def, lambdaJ_def]
  set D : ℝ := (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀
  field_simp [hdR, hμ, hden]
  dsimp only [D]; ring

/-- Relation `λ_K = d⁻¹ ((2 d (d + 1) - 4) α₀ + (d - 1) β₀)`. -/
theorem lambdaK_eq_alpha_beta {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) :
    (d : ℝ)⁻¹ * ((2 * (d : ℝ) * ((d : ℝ) + 1) - 4) * greenAlpha0 μ₀ +
        ((d : ℝ) - 1) * greenBeta0 d κ₀ μ₀) = lambdaK d κ₀ μ₀ := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [greenAlpha0_def, greenBeta0_def, lambdaK_def]
  set D : ℝ := (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀
  field_simp [hdR, hμ, hden]
  dsimp only [D]; ring

/-- Spherical Walpole projection `Γ̂₀(ξ) :: J = λ_J`, independent of nonzero `ξ`. -/
theorem quadContract_greenSymbol_sphericalProjector {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    quadContract (greenSymbol κ₀ μ₀ ξ) sphericalProjector = lambdaJ d κ₀ μ₀ := by
  have hr : dotProduct ξ ξ ≠ 0 := dotProduct_self_ne_zero hξ
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have houter : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      quadContract (outerProd A A) sphericalProjector = (d : ℝ)⁻¹ * A.trace ^ 2 := fun A ↦ by
    have h := hydrostaticStrain_sq_eq A
    rw [hydrostaticStrain_def, Fintype.card_fin] at h
    rw [quadContract_comm]
    have hmul := congrArg ((d : ℝ) * ·) h
    have h1 : (d : ℝ) * ((d : ℝ)⁻¹ * A.trace) ^ 2 = (d : ℝ)⁻¹ * A.trace ^ 2 := by field_simp [hdR]
    have h2 : (d : ℝ) * ((d : ℝ)⁻¹ * quadContract sphericalProjector (outerProd A A)) =
        quadContract sphericalProjector (outerProd A A) := by field_simp [hdR]
    linarith
  rw [greenSymbol_def, quadContract_add_left, quadContract_smul_left, quadContract_smul_left,
    quadContract_sum_left]
  simp_rw [houter, trace_psiBasis, trace_psiVec]
  have hsum : ∑ k : Fin d, (d : ℝ)⁻¹ * (2 * ξ k) ^ 2 = (d : ℝ)⁻¹ * (4 * dotProduct ξ ξ) := by
    rw [← sum_sq_eq_dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← lambdaJ_eq_alpha_beta hd hμ hden]
  field_simp [hdR, hr]

/-- Deviatoric Walpole projection `Γ̂₀(ξ) :: K = λ_K`, independent of nonzero `ξ`. -/
theorem quadContract_greenSymbol_deviatoricProjector {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    quadContract (greenSymbol κ₀ μ₀ ξ) deviatoricProjector = lambdaK d κ₀ μ₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hr : dotProduct ξ ξ ≠ 0 := dotProduct_self_ne_zero hξ
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have houter : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
      quadContract (outerProd A A) deviatoricProjector = ‖A‖ ^ 2 - (d : ℝ)⁻¹ * A.trace ^ 2 := by
    intro A hA
    rw [quadContract_outerProd_left, applyMatrix_deviatoricProjector_of_isSymm hA,
      frobenius_inner_deviatoric_right, real_inner_self_eq_norm_sq]
    have hpyth := frobenius_norm_sq_eq_trace_add_deviatoric A
    simp only [Fintype.card_fin] at hpyth; linarith
  rw [greenSymbol_def, quadContract_add_left, quadContract_smul_left, quadContract_smul_left,
    quadContract_sum_left]
  have hterm : ∀ k : Fin d,
      quadContract (outerProd (psiBasis ξ k) (psiBasis ξ k)) deviatoricProjector =
        2 * (dotProduct ξ ξ + ξ k ^ 2) - (d : ℝ)⁻¹ * (2 * ξ k) ^ 2 := fun k ↦ by
    rw [houter _ (isSymm_psiBasis ξ k), frobenius_norm_sq_psiBasis, trace_psiBasis]
  simp_rw [hterm]
  rw [houter _ (isSymm_psiVec ξ), frobenius_norm_sq_psiVec, trace_psiVec]
  have hsum : ∑ k : Fin d, (2 * (dotProduct ξ ξ + ξ k ^ 2) - (d : ℝ)⁻¹ * (2 * ξ k) ^ 2) =
      (d : ℝ)⁻¹ * ((2 * (d : ℝ) * ((d : ℝ) + 1) - 4) * dotProduct ξ ξ) := by
    have hsplit : ∀ k : Fin d,
        2 * (dotProduct ξ ξ + ξ k ^ 2) - (d : ℝ)⁻¹ * (2 * ξ k) ^ 2 =
          2 * dotProduct ξ ξ + (2 - 4 * (d : ℝ)⁻¹) * ξ k ^ 2 := fun k ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_sq_eq_dotProduct]
    field_simp [hdR]; ring
  rw [hsum, ← lambdaK_eq_alpha_beta hd hμ hden]
  field_simp [hdR, hr]

/-- Isotropic (local) component `Γ₀^{iso} = (λ_J / n_J) J + (λ_K / n_K) K` of the Green tensor. -/
noncomputable def greenIso {d : ℕ} (κ₀ μ₀ : ℝ) : FourthOrderTensor (Fin d) :=
  isotropicTensor (lambdaJ d κ₀ μ₀ / (dimSpherical d : ℝ))
    (lambdaK d κ₀ μ₀ / (dimDeviatoric d : ℝ))

theorem greenIso_def {d : ℕ} (κ₀ μ₀ : ℝ) :
    (greenIso κ₀ μ₀ : FourthOrderTensor (Fin d)) =
      isotropicTensor (lambdaJ d κ₀ μ₀ / (dimSpherical d : ℝ))
        (lambdaK d κ₀ μ₀ / (dimDeviatoric d : ℝ)) := by rfl

/-- Orthogonal (non-local) component `Γ̂₀^⊥(ξ) = Γ̂₀(ξ) - Γ₀^{iso}` of the Green tensor symbol. -/
noncomputable def greenPerp {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) : FourthOrderTensor (Fin d) :=
  greenSymbol κ₀ μ₀ ξ - greenIso κ₀ μ₀

theorem greenPerp_def {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    greenPerp κ₀ μ₀ ξ = greenSymbol κ₀ μ₀ ξ - greenIso κ₀ μ₀ := by rfl

/-- Orthogonal Walpole decomposition `Γ̂₀(ξ) = Γ₀^{iso} + Γ̂₀^⊥(ξ)`. -/
theorem greenSymbol_eq_greenIso_add_greenPerp {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ) :
    greenSymbol κ₀ μ₀ ξ = greenIso κ₀ μ₀ + greenPerp κ₀ μ₀ ξ := by
  rw [greenPerp_def, add_sub_cancel]

/-- Orthogonality `Γ̂₀^⊥(ξ) :: J = 0`. -/
theorem quadContract_greenPerp_sphericalProjector {d : ℕ} (hd : d ≠ 0) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    quadContract (greenPerp κ₀ μ₀ ξ) sphericalProjector = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  rw [greenPerp_def, quadContract_sub_left,
    quadContract_greenSymbol_sphericalProjector hd hμ hden hξ, greenIso_def,
    quadContract_isotropicTensor_sphericalProjector, dimSpherical_of_ne_zero hd, Nat.cast_one,
    div_one, sub_self]

/-- Orthogonality `Γ̂₀^⊥(ξ) :: K = 0` for `2 ≤ d`. -/
theorem quadContract_greenPerp_deviatoricProjector {d : ℕ} (hd : 2 ≤ d) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    quadContract (greenPerp κ₀ μ₀ ξ) deviatoricProjector = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hK : (dimDeviatoric d : ℝ) ≠ 0 := (dimDeviatoric_pos hd).ne'
  rw [greenPerp_def, quadContract_sub_left,
    quadContract_greenSymbol_deviatoricProjector (by omega) hμ hden hξ, greenIso_def,
    quadContract_isotropicTensor_deviatoricProjector, Fintype.card_fin]
  field_simp [hK]; ring

end WalpoleDecomposition

/-! ### Spectral Decomposition, Positive Semidefiniteness, and Uniform Operator Norm Bounds -/

section SpectralAndNormBounds

private lemma inner_psiBasis_of_isSymm {d : ℕ} (ξ : Fin d → ℝ) {τ : Matrix (Fin d) (Fin d) ℝ}
    (hτ : τ.IsSymm) (k : Fin d) : ⟪psiBasis ξ k, τ⟫_ℝ = 2 * τ.mulVec ξ k := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hsplit : ∀ i j : Fin d, psiBasis ξ k i j * τ i j =
      ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k j * τ i j +
        (1 : Matrix (Fin d) (Fin d) ℝ) k i * ξ j * τ i j := fun i j ↦ by
    simp only [psiBasis_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin d, ∑ j : Fin d, ξ i * (1 : Matrix (Fin d) (Fin d) ℝ) k j * τ i j =
      τ.mulVec ξ k := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [hτ.apply k i]; ring
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) k i * ξ j * τ i j =
      τ.mulVec ξ k := by
    rw [Finset.sum_eq_single k]
    · simp only [mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [h1, h2]; ring

private lemma inner_psiVec {d : ℕ} (ξ : Fin d → ℝ) (τ : Matrix (Fin d) (Fin d) ℝ) :
    ⟪psiVec ξ, τ⟫_ℝ = dotProduct ξ (τ.mulVec ξ) := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [psiVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit action of `greenSymbol κ₀ μ₀ ξ` on a symmetric matrix `τ`. -/
theorem applyMatrix_greenSymbol_of_isSymm {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ)
    {τ : Matrix (Fin d) (Fin d) ℝ} (hτ : τ.IsSymm) (i j : Fin d) :
    applyMatrix (greenSymbol κ₀ μ₀ ξ) τ i j =
      (2 * greenAlpha0 μ₀ / dotProduct ξ ξ) * (ξ i * τ.mulVec ξ j + ξ j * τ.mulVec ξ i) +
        (greenBeta0 d κ₀ μ₀ / dotProduct ξ ξ ^ 2) * dotProduct ξ (τ.mulVec ξ) * (ξ i * ξ j) := by
  rw [greenSymbol_def, applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left,
    applyMatrix_sum_left, applyMatrix_outerProd, inner_psiVec]
  simp_rw [applyMatrix_outerProd, inner_psiBasis_of_isSymm ξ hτ]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, psiVec_apply]
  have hsum : ∑ k : Fin d, 2 * τ.mulVec ξ k * psiBasis ξ k i j =
      2 * (ξ i * τ.mulVec ξ j + ξ j * τ.mulVec ξ i) := by
    have hs : ∀ k : Fin d, 2 * τ.mulVec ξ k * psiBasis ξ k i j =
        2 * ξ i * ((1 : Matrix (Fin d) (Fin d) ℝ) k j * τ.mulVec ξ k) +
          2 * ξ j * ((1 : Matrix (Fin d) (Fin d) ℝ) k i * τ.mulVec ξ k) := fun k ↦ by
      simp only [psiBasis_apply]; ring
    simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hidx : ∀ t : Fin d,
        ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) k t * τ.mulVec ξ k = τ.mulVec ξ t := fun t ↦ by
      rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hkt; simp [hkt]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [hidx j, hidx i]; ring
  rw [hsum]; ring

/-- Longitudinal eigenvalue of `Γ̂₀(ξ)`: `Γ̂₀(ξ) : (ξ ⊗ ξ) = (d λ_J) • (ξ ⊗ ξ)`. -/
theorem applyMatrix_greenSymbol_psiVec {d : ℕ} {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    applyMatrix (greenSymbol κ₀ μ₀ ξ) (psiVec ξ) = ((d : ℝ) * lambdaJ d κ₀ μ₀) • psiVec ξ := by
  have hr : dotProduct ξ ξ ≠ 0 := dotProduct_self_ne_zero hξ
  have hmv : ∀ i : Fin d, (psiVec ξ).mulVec ξ i = dotProduct ξ ξ * ξ i := fun i ↦ by
    simp only [mulVec, dotProduct, psiVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : dotProduct ξ ((psiVec ξ).mulVec ξ) = dotProduct ξ ξ ^ 2 := by
    simp only [dotProduct, hmv, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  ext i j
  rw [applyMatrix_greenSymbol_of_isSymm κ₀ μ₀ ξ (isSymm_psiVec ξ) i j, hmv i, hmv j, hdot]
  simp only [Matrix.smul_apply, smul_eq_mul, psiVec_apply, greenAlpha0_def, greenBeta0_def,
    lambdaJ_def]
  set D : ℝ := (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀
  field_simp [hr, hμ, hden]
  dsimp only [D]; ring

/-- Transverse shear eigenvalue of `Γ̂₀(ξ)`: for `w ⊥ ξ`,
`Γ̂₀(ξ) : (w ⊗ ξ + ξ ⊗ w) = (2 μ₀)⁻¹ • (w ⊗ ξ + ξ ⊗ w)`. -/
theorem applyMatrix_greenSymbol_shear {d : ℕ} {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0) {ξ w : Fin d → ℝ}
    (hξ : ξ ≠ 0) (hw : dotProduct w ξ = 0) :
    applyMatrix (greenSymbol κ₀ μ₀ ξ) (Matrix.of fun i j ↦ w i * ξ j + ξ i * w j) =
      (2 * μ₀)⁻¹ • Matrix.of fun i j ↦ w i * ξ j + ξ i * w j := by
  have hr : dotProduct ξ ξ ≠ 0 := dotProduct_self_ne_zero hξ
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ w i * ξ j + ξ i * w j
  have hS : S.IsSymm := by ext i j; simp only [transpose_apply, Matrix.of_apply, S]; ring
  have hmv : ∀ i : Fin d, S.mulVec ξ i = dotProduct ξ ξ * w i := fun i ↦ by
    simp only [mulVec, dotProduct, Matrix.of_apply, S, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin d, w i * ξ j * ξ j = (∑ j : Fin d, ξ j * ξ j) * w i := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin d, ξ i * w j * ξ j = 0 := by
      have : ∑ j : Fin d, ξ i * w j * ξ j = ξ i * dotProduct w ξ := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hw, mul_zero]
    rw [h1, h2, add_zero]
  have hdot : dotProduct ξ (S.mulVec ξ) = 0 := by
    simp_rw [dotProduct, hmv]
    have : ∑ i : Fin d, ξ i * (dotProduct ξ ξ * w i) = dotProduct ξ ξ * dotProduct w ξ := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, hw, mul_zero]
  ext i j
  rw [applyMatrix_greenSymbol_of_isSymm κ₀ μ₀ ξ hS i j, hmv i, hmv j, hdot]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, greenAlpha0_def]
  field_simp [hr, hμ]; ring

/-- Kernel of `Γ̂₀(ξ)`: any symmetric matrix `τ` with `τ · ξ = 0` satisfies `Γ̂₀(ξ) : τ = 0`. -/
theorem applyMatrix_greenSymbol_eq_zero_of_mulVec_eq_zero {d : ℕ} (κ₀ μ₀ : ℝ) (ξ : Fin d → ℝ)
    {τ : Matrix (Fin d) (Fin d) ℝ} (hτ : τ.IsSymm) (hker : τ.mulVec ξ = 0) :
    applyMatrix (greenSymbol κ₀ μ₀ ξ) τ = 0 := by
  ext i j; rw [applyMatrix_greenSymbol_of_isSymm κ₀ μ₀ ξ hτ i j, hker]; simp

private lemma greenSymbol_orthogonal_split {d : ℕ} (hd : 1 ≤ d) {κ₀ μ₀ : ℝ} (hκ : 0 < κ₀)
    (hμ : 0 < μ₀) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {τ : Matrix (Fin d) (Fin d) ℝ} (hτ : τ.IsSymm) :
    ∃ vPar vPerpSq : ℝ, 0 ≤ vPerpSq ∧
      ⟪τ, applyMatrix (greenSymbol κ₀ μ₀ ξ) τ⟫_ℝ =
        μ₀⁻¹ * vPerpSq + ((d : ℝ) * lambdaJ d κ₀ μ₀) * vPar ^ 2 ∧
      ‖applyMatrix (greenSymbol κ₀ μ₀ ξ) τ‖ ^ 2 =
        (2 * μ₀)⁻¹ ^ 2 * (2 * vPerpSq) + ((d : ℝ) * lambdaJ d κ₀ μ₀) ^ 2 * vPar ^ 2 ∧
      vPar ^ 2 + 2 * vPerpSq ≤ ‖τ‖ ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ := by nlinarith
  have hr : 0 < dotProduct ξ ξ := dotProduct_self_pos hξ
  have hsr : 0 < Real.sqrt (dotProduct ξ ξ) := Real.sqrt_pos.mpr hr
  have hsr2 : Real.sqrt (dotProduct ξ ξ) ^ 2 = dotProduct ξ ξ := Real.sq_sqrt hr.le
  set r2 : ℝ := dotProduct ξ ξ
  set sr : ℝ := Real.sqrt r2
  set ξh : Fin d → ℝ := fun i ↦ ξ i / sr
  set v : Fin d → ℝ := τ.mulVec ξh
  set vPar : ℝ := dotProduct ξh v
  set vPerp : Fin d → ℝ := fun i ↦ v i - vPar * ξh i
  have hξh_norm : dotProduct ξh ξh = 1 := by
    rw [dotProduct]
    have h1 : ∑ i : Fin d, ξh i * ξh i = (∑ i : Fin d, ξ i ^ 2) / sr ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [ξh]; ring
    rw [h1, sum_sq_eq_dotProduct, hsr2, div_self hr.ne']
  have hv_eq : ∀ i, v i = τ.mulVec ξ i / sr := fun i ↦ by
    simp only [v, mulVec, dotProduct, ξh]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvPar_eq : vPar = dotProduct ξ (τ.mulVec ξ) / r2 := by
    simp only [vPar, dotProduct, ξh, hv_eq]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_mul_div_comm, ← sq, hsr2]
  have hvPerp_orth : dotProduct vPerp ξh = 0 := by
    simp only [vPerp, dotProduct, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin d, v i * ξh i = vPar := by
      simp only [vPar, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : ∑ i : Fin d, vPar * ξh i * ξh i = vPar * dotProduct ξh ξh := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, hξh_norm, mul_one, sub_self]
  let EPar : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ξh i * ξh j
  let EPerp : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ vPerp i * ξh j + ξh i * vPerp j
  have hG_decomp : applyMatrix (greenSymbol κ₀ μ₀ ξ) τ =
      (2 * μ₀)⁻¹ • EPerp + ((d : ℝ) * lambdaJ d κ₀ μ₀ * vPar) • EPar := by
    ext i j
    rw [applyMatrix_greenSymbol_of_isSymm κ₀ μ₀ ξ hτ i j]
    have hmul_i : τ.mulVec ξ i = sr * (vPerp i + vPar * ξh i) := by
      simp only [vPerp, hv_eq]; field_simp [hsr.ne']; ring
    have hmul_j : τ.mulVec ξ j = sr * (vPerp j + vPar * ξh j) := by
      simp only [vPerp, hv_eq]; field_simp [hsr.ne']; ring
    have hξ_i : ξ i = sr * ξh i := by simp only [ξh]; field_simp [hsr.ne']
    have hξ_j : ξ j = sr * ξh j := by simp only [ξh]; field_simp [hsr.ne']
    have hdot_eq : dotProduct ξ (τ.mulVec ξ) = sr ^ 2 * vPar := by
      rw [hsr2, hvPar_eq]; field_simp [hr.ne']
    have hr2_eq : dotProduct ξ ξ = sr ^ 2 := hsr2.symm
    rw [hmul_i, hmul_j, hξ_i, hξ_j, hdot_eq, hr2_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, EPerp, EPar,
      greenAlpha0_def, greenBeta0_def, lambdaJ_def]
    set D : ℝ := (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀
    field_simp [hμ.ne', hden.ne', hsr.ne']
    dsimp only [D]; ring
  have hEPar_norm : ⟪EPar, EPar⟫_ℝ = 1 := by
    rw [frobenius_real_inner_eq_sum_mul]
    have h : ∑ i : Fin d, ∑ j : Fin d, EPar i j * EPar i j =
        dotProduct ξh ξh * dotProduct ξh ξh := by
      simp only [EPar, Matrix.of_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h, hξh_norm, mul_one]
  have hEPerp_norm : ⟪EPerp, EPerp⟫_ℝ = 2 * dotProduct vPerp vPerp := by
    rw [frobenius_real_inner_eq_sum_mul]
    have hs : ∀ i j : Fin d, EPerp i j * EPerp i j =
        vPerp i * vPerp i * (ξh j * ξh j) + ξh i * ξh i * (vPerp j * vPerp j) +
          2 * (vPerp i * ξh i * (vPerp j * ξh j)) := fun i j ↦ by
      simp only [EPerp, Matrix.of_apply]; ring
    simp_rw [hs, Finset.sum_add_distrib]
    have hfac : ∀ f g : Fin d → ℝ,
        ∑ i : Fin d, ∑ j : Fin d, f i * g j = (∑ i : Fin d, f i) * (∑ j : Fin d, g j) :=
      fun f g ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have h1 := hfac (fun i ↦ vPerp i * vPerp i) (fun j ↦ ξh j * ξh j)
    have h2 := hfac (fun i ↦ ξh i * ξh i) (fun j ↦ vPerp j * vPerp j)
    have h3 : ∑ i : Fin d, ∑ j : Fin d, 2 * (vPerp i * ξh i * (vPerp j * ξh j)) =
        2 * (dotProduct vPerp ξh * dotProduct vPerp ξh) := by
      have h3' := congrArg (2 * ·) (hfac (fun i ↦ vPerp i * ξh i) (fun j ↦ vPerp j * ξh j))
      simpa only [Finset.mul_sum, mul_assoc, dotProduct] using h3'
    change (∑ i, ∑ j, vPerp i * vPerp i * (ξh j * ξh j)) +
        (∑ i, ∑ j, ξh i * ξh i * (vPerp j * vPerp j)) +
        (∑ i, ∑ j, 2 * (vPerp i * ξh i * (vPerp j * ξh j))) = _
    rw [h1, h2, h3]
    change dotProduct vPerp vPerp * dotProduct ξh ξh +
        dotProduct ξh ξh * dotProduct vPerp vPerp +
        2 * (dotProduct vPerp ξh * dotProduct vPerp ξh) = _
    rw [hξh_norm, hvPerp_orth]; ring
  have hE_orth : ⟪EPerp, EPar⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_sum_mul]
    have hs : ∀ i j : Fin d, EPerp i j * EPar i j =
        vPerp i * ξh i * (ξh j * ξh j) + ξh i * ξh i * (vPerp j * ξh j) := fun i j ↦ by
      simp only [EPerp, EPar, Matrix.of_apply]; ring
    simp_rw [hs, Finset.sum_add_distrib]
    have hfac : ∀ f g : Fin d → ℝ,
        ∑ i : Fin d, ∑ j : Fin d, f i * g j = (∑ i : Fin d, f i) * (∑ j : Fin d, g j) :=
      fun f g ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfac (fun i ↦ vPerp i * ξh i) (fun j ↦ ξh j * ξh j),
      hfac (fun i ↦ ξh i * ξh i) (fun j ↦ vPerp j * ξh j)]
    change dotProduct vPerp ξh * dotProduct ξh ξh + dotProduct ξh ξh * dotProduct vPerp ξh = 0
    rw [hvPerp_orth]; ring
  have hτ_EPar : ⟪τ, EPar⟫_ℝ = vPar := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [EPar, Matrix.of_apply, vPar, v, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hτ_EPerp : ⟪τ, EPerp⟫_ℝ = 2 * dotProduct vPerp vPerp := by
    rw [frobenius_real_inner_eq_sum_mul]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, τ i j * EPerp i j = 2 * dotProduct vPerp v := by
      simp only [EPerp, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      have ha : ∑ i : Fin d, ∑ j : Fin d, τ i j * (vPerp i * ξh j) = dotProduct vPerp v := by
        simp only [dotProduct, v, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hb : ∑ i : Fin d, ∑ j : Fin d, τ i j * (ξh i * vPerp j) = dotProduct vPerp v := by
        rw [Finset.sum_comm]
        simp only [dotProduct, v, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [hτ.apply j i]; ring
      rw [ha, hb]; ring
    have h2 : dotProduct vPerp v = dotProduct vPerp vPerp := by
      have hv_split : v = fun i ↦ vPerp i + vPar * ξh i := by funext i; simp only [vPerp]; ring
      conv_lhs => rw [hv_split]
      simp only [dotProduct, mul_add, Finset.sum_add_distrib]
      have h0 : ∑ i : Fin d, vPerp i * (vPar * ξh i) = vPar * dotProduct vPerp ξh := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h0, hvPerp_orth, mul_zero, add_zero]
    rw [h1, h2]
  refine ⟨vPar, dotProduct vPerp vPerp, Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _, ?_, ?_, ?_⟩
  · rw [hG_decomp, inner_add_right, frobenius_inner_smul_right_real,
      frobenius_inner_smul_right_real, hτ_EPerp, hτ_EPar]
    field_simp [hμ.ne']
  · rw [hG_decomp, norm_add_sq_real, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_smul_right_real, hE_orth, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← real_inner_self_eq_norm_sq EPerp,
      ← real_inner_self_eq_norm_sq EPar, hEPerp_norm, hEPar_norm]
    ring
  · have hnn : 0 ≤ ‖τ - (vPar • EPar + EPerp)‖ ^ 2 := sq_nonneg _
    have hE_orth' : ⟪EPar, EPerp⟫_ℝ = 0 := by rw [real_inner_comm, hE_orth]
    rw [norm_sub_sq_real, inner_add_right, frobenius_inner_smul_right_real, norm_add_sq_real,
      frobenius_inner_smul_left, RCLike.conj_to_real, hE_orth', norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← real_inner_self_eq_norm_sq EPar, ← real_inner_self_eq_norm_sq EPerp,
      hτ_EPar, hτ_EPerp, hEPar_norm, hEPerp_norm] at hnn
    linarith

/-- Positive semidefiniteness of `Γ̂₀(ξ)` for `1 ≤ d`, `κ₀ > 0`, `μ₀ > 0`. -/
theorem frobenius_inner_applyMatrix_greenSymbol_nonneg {d : ℕ} (hd : 1 ≤ d) {κ₀ μ₀ : ℝ}
    (hκ : 0 < κ₀) (hμ : 0 < μ₀) (ξ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ ⟪A, applyMatrix (greenSymbol κ₀ μ₀ ξ) A⟫_ℝ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have h1 := applyMatrix_infinitesimalStrain_of_hasMinorSymm (hasMinorSymm_greenSymbol κ₀ μ₀ ξ) A
  have hsym : ⟪A, applyMatrix (greenSymbol κ₀ μ₀ ξ) A⟫_ℝ =
      ⟪Matrix.infinitesimalStrain A,
        applyMatrix (greenSymbol κ₀ μ₀ ξ) (Matrix.infinitesimalStrain A)⟫_ℝ := calc
    ⟪A, applyMatrix (greenSymbol κ₀ μ₀ ξ) A⟫_ℝ
        = ⟪applyMatrix (greenSymbol κ₀ μ₀ ξ) A, A⟫_ℝ :=
          frobenius_inner_applyMatrix_of_hasMajorSymm (hasMajorSymm_greenSymbol κ₀ μ₀ ξ) A A
    _ = ⟪applyMatrix (greenSymbol κ₀ μ₀ ξ) (Matrix.infinitesimalStrain A), A⟫_ℝ := by rw [h1]
    _ = ⟪Matrix.infinitesimalStrain A, applyMatrix (greenSymbol κ₀ μ₀ ξ) A⟫_ℝ :=
          (frobenius_inner_applyMatrix_of_hasMajorSymm (hasMajorSymm_greenSymbol κ₀ μ₀ ξ) _ _).symm
    _ = ⟪Matrix.infinitesimalStrain A,
          applyMatrix (greenSymbol κ₀ μ₀ ξ) (Matrix.infinitesimalStrain A)⟫_ℝ := by rw [h1]
  rw [hsym]
  rcases greenSymbol_orthogonal_split hd hκ hμ hξ (Matrix.isSymm_infinitesimalStrain A) with
    ⟨vPar, vPerpSq, hvnn, hquad, _, _⟩
  rw [hquad]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 < (d : ℝ) * lambdaJ d κ₀ μ₀ := by
    rw [lambdaJ_def]; exact mul_pos (by linarith) (inv_pos.mpr (by nlinarith))
  positivity

/-- Sharp uniform real Frobenius operator norm bound on `Γ̂₀(ξ)` for `1 ≤ d`, `κ₀ > 0`, `μ₀ > 0`. -/
theorem frobenius_norm_applyMatrix_greenSymbol_le {d : ℕ} (hd : 1 ≤ d) {κ₀ μ₀ : ℝ}
    (hκ : 0 < κ₀) (hμ : 0 < μ₀) (ξ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖applyMatrix (greenSymbol κ₀ μ₀ ξ) A‖ ≤
      max (2 * μ₀)⁻¹ ((d : ℝ) * lambdaJ d κ₀ μ₀) * ‖A‖ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set C : ℝ := max (2 * μ₀)⁻¹ ((d : ℝ) * lambdaJ d κ₀ μ₀)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  by_cases hξ : ξ = 0
  · subst hξ; simp [mul_nonneg hC0 (norm_nonneg A)]
  have hminor :=
    applyMatrix_infinitesimalStrain_of_hasMinorSymm (hasMinorSymm_greenSymbol κ₀ μ₀ ξ) A
  rcases greenSymbol_orthogonal_split hd hκ hμ hξ (Matrix.isSymm_infinitesimalStrain A) with
    ⟨vPar, vPerpSq, hvnn, _, hnormG, hBessel⟩
  have hle1 : (2 * μ₀)⁻¹ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
  have hlam0 : 0 ≤ (d : ℝ) * lambdaJ d κ₀ μ₀ := by
    rw [lambdaJ_def]; exact mul_nonneg (by linarith) (inv_nonneg.mpr (by nlinarith))
  have hle2 : ((d : ℝ) * lambdaJ d κ₀ μ₀) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ hlam0 (le_max_right _ _) 2
  have hstrain : ‖Matrix.infinitesimalStrain A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hp := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation A
    linarith [sq_nonneg ‖Matrix.infinitesimalRotation A‖]
  have hsq : ‖applyMatrix (greenSymbol κ₀ μ₀ ξ) A‖ ^ 2 ≤ (C * ‖A‖) ^ 2 := by
    rw [← hminor, hnormG]
    calc (2 * μ₀)⁻¹ ^ 2 * (2 * vPerpSq) + ((d : ℝ) * lambdaJ d κ₀ μ₀) ^ 2 * vPar ^ 2
        ≤ C ^ 2 * (2 * vPerpSq) + C ^ 2 * vPar ^ 2 := by gcongr
      _ = C ^ 2 * (vPar ^ 2 + 2 * vPerpSq) := by ring
      _ ≤ C ^ 2 * ‖Matrix.infinitesimalStrain A‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hBessel (sq_nonneg C)
      _ ≤ C ^ 2 * ‖A‖ ^ 2 := mul_le_mul_of_nonneg_left hstrain (sq_nonneg C)
      _ = (C * ‖A‖) ^ 2 := (mul_pow C ‖A‖ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg A))).mp hsq

/-- Sharp uniform complex Frobenius operator norm bound on `Γ̂₀(ξ)` for `1 ≤ d`, `κ₀ > 0`,
`μ₀ > 0` (direct input to Fourier $L^2$ boundedness of the periodic Green operator). -/
theorem frobenius_norm_applyMatrixComplex_greenSymbol_le {d : ℕ} (hd : 1 ≤ d) {κ₀ μ₀ : ℝ}
    (hκ : 0 < κ₀) (hμ : 0 < μ₀) (ξ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖applyMatrixComplex (greenSymbol κ₀ μ₀ ξ) A‖ ≤
      max (2 * μ₀)⁻¹ ((d : ℝ) * lambdaJ d κ₀ μ₀) * ‖A‖ := by
  set C : ℝ := max (2 * μ₀)⁻¹ ((d : ℝ) * lambdaJ d κ₀ μ₀)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  let Are : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (A i j).re
  let Aim : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (A i j).im
  have hnormA : ‖A‖ ^ 2 = ‖Are‖ ^ 2 + ‖Aim‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← real_inner_self_eq_norm_sq Are,
      ← real_inner_self_eq_norm_sq Aim, frobenius_real_inner_eq_sum_mul,
      frobenius_real_inner_eq_sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Complex.normSq_apply, Are, Aim, Matrix.of_apply]
  have hnormG : ‖applyMatrixComplex (greenSymbol κ₀ μ₀ ξ) A‖ ^ 2 =
      ‖applyMatrix (greenSymbol κ₀ μ₀ ξ) Are‖ ^ 2 +
        ‖applyMatrix (greenSymbol κ₀ μ₀ ξ) Aim‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      frobenius_real_inner_eq_sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hre : (applyMatrixComplex (greenSymbol κ₀ μ₀ ξ) A i j).re =
        applyMatrix (greenSymbol κ₀ μ₀ ξ) Are i j := by
      simp [applyMatrixComplex_apply, applyMatrix_apply, Are]
    have him : (applyMatrixComplex (greenSymbol κ₀ μ₀ ξ) A i j).im =
        applyMatrix (greenSymbol κ₀ μ₀ ξ) Aim i j := by
      simp [applyMatrixComplex_apply, applyMatrix_apply, Aim]
    rw [Complex.normSq_apply, hre, him]
  have hre_le := pow_le_pow_left₀ (norm_nonneg _)
    (frobenius_norm_applyMatrix_greenSymbol_le hd hκ hμ ξ Are) 2
  have him_le := pow_le_pow_left₀ (norm_nonneg _)
    (frobenius_norm_applyMatrix_greenSymbol_le hd hκ hμ ξ Aim) 2
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg A))).mp ?_
  rw [hnormG, mul_pow, hnormA, mul_add]
  rw [mul_pow] at hre_le him_le
  linarith

end SpectralAndNormBounds

/-! ### Eshelby Spherical Inclusion Tensor and Nontrivial `Fin 2` Witnesses -/

section EshelbyAndWitnesses

/-- Bulk Walpole coefficient `d κ₀ / (d κ₀ + 2 (d - 1) μ₀)` of the spherical Eshelby tensor. -/
noncomputable def eshelbySphereBulk (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  ((d : ℝ) * κ₀) / ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)

theorem eshelbySphereBulk_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    eshelbySphereBulk d κ₀ μ₀ = ((d : ℝ) * κ₀) / ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀) := by rfl

/-- Shear Walpole coefficient `2 d (κ₀ + 2 μ₀) / ((d + 2) (d κ₀ + 2 (d - 1) μ₀))` of the spherical
Eshelby tensor. -/
noncomputable def eshelbySphereShear (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) / (((d : ℝ) + 2) * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀))

theorem eshelbySphereShear_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    eshelbySphereShear d κ₀ μ₀ =
      (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) /
        (((d : ℝ) + 2) * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀)) := by rfl

/-- Auxiliary shear stiffness parameter `θ₀ = μ₀ (d² κ₀ + 2(d+1)(d-2)μ₀) / (2 d (κ₀ + 2 μ₀))`
entering the Eshelby spherical inclusion and Hashin–Shtrikman formulas. -/
noncomputable def eshelbyTheta0 (d : ℕ) (κ₀ μ₀ : ℝ) : ℝ :=
  μ₀ * ((d : ℝ) ^ 2 * κ₀ + 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2) * μ₀) /
    (2 * (d : ℝ) * (κ₀ + 2 * μ₀))

theorem eshelbyTheta0_def (d : ℕ) (κ₀ μ₀ : ℝ) :
    eshelbyTheta0 d κ₀ μ₀ =
      μ₀ * ((d : ℝ) ^ 2 * κ₀ + 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2) * μ₀) /
        (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) := by rfl

/-- The `d`-dimensional Eshelby tensor `S_B` for a spherical inclusion in an isotropic medium. -/
noncomputable def eshelbyTensorSphere {d : ℕ} (κ₀ μ₀ : ℝ) : FourthOrderTensor (Fin d) :=
  isotropicTensor (eshelbySphereBulk d κ₀ μ₀) (eshelbySphereShear d κ₀ μ₀)

theorem eshelbyTensorSphere_def {d : ℕ} (κ₀ μ₀ : ℝ) :
    (eshelbyTensorSphere κ₀ μ₀ : FourthOrderTensor (Fin d)) =
      isotropicTensor (eshelbySphereBulk d κ₀ μ₀) (eshelbySphereShear d κ₀ μ₀) := by rfl

/-- Spherical Eshelby–compliance coincidence: `S_B : L₀⁻¹ = Γ₀^{iso}` for `2 ≤ d`. -/
theorem tensorComp_eshelbyTensorSphere_compliance_eq_greenIso {d : ℕ} (hd : 2 ≤ d)
    {κ₀ μ₀ : ℝ} (hκ : κ₀ ≠ 0) (hμ : μ₀ ≠ 0)
    (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) :
    tensorComp (eshelbyTensorSphere (d := d) κ₀ μ₀)
        (isotropicTensor (((d : ℝ) * κ₀)⁻¹) ((2 * μ₀)⁻¹)) =
      greenIso (d := d) κ₀ μ₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [eshelbyTensorSphere_def, greenIso_def, tensorComp_isotropicTensor]
  congr 1
  · rw [eshelbySphereBulk_def, lambdaJ_def, dimSpherical_of_ne_zero (by omega), Nat.cast_one,
      div_one]
    field_simp [hdR, hκ, hden]
  · rw [eshelbySphereShear_def, lambdaK_def, dimDeviatoric_cast_real_factor (by omega)]
    field_simp [hdR, hd1, hd2, hμ, hden]

/-- Relation between `eshelbyTheta0` and the deviatoric local Green coefficient `λ_K / n_K`. -/
theorem mu_add_eshelbyTheta0_eq {d : ℕ} (hd : 2 ≤ d) {κ₀ μ₀ : ℝ} (hμ : μ₀ ≠ 0)
    (hsum : κ₀ + 2 * μ₀ ≠ 0) (hden : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0) :
    (2 * (μ₀ + eshelbyTheta0 d κ₀ μ₀))⁻¹ = lambdaK d κ₀ μ₀ / (dimDeviatoric d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [eshelbyTheta0_def, lambdaK_def, dimDeviatoric_cast_real_factor (by omega)]
  have hnum : μ₀ + μ₀ * ((d : ℝ) ^ 2 * κ₀ + 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2) * μ₀) /
      (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) =
      μ₀ * ((d : ℝ) + 2) * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀) /
        (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) := by
    set S : ℝ := κ₀ + 2 * μ₀
    field_simp [hdR, hsum]
    dsimp only [S]; ring
  rw [hnum]
  set D : ℝ := (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀
  have hD : D ≠ 0 := hden
  field_simp [hdR, hd1, hd2, hμ, hsum, hD]

/-- Positive witness in `d = 2`: `greenSymbol 1 1 e₁ ≠ 0`. -/
theorem greenSymbol_ne_zero_fin_two :
    greenSymbol (d := 2) 1 1 (fun i : Fin 2 ↦ if i = 0 then 1 else 0) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  simp only [greenSymbol_def, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two, smul_eq_mul,
    outerProd_apply, psiBasis_apply, psiVec_apply, greenAlpha0_def, greenBeta0_def, dotProduct,
    Pi.zero_apply] at h0
  norm_num at h0

/-- Nontriviality witness in `d = 2`: the non-local part `greenPerp 1 1 e₁` is nonzero. -/
theorem greenPerp_ne_zero_fin_two :
    greenPerp (d := 2) 1 1 (fun i : Fin 2 ↦ if i = 0 then 1 else 0) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  simp only [greenPerp_def, greenSymbol_def, greenIso_def, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Fin.sum_univ_two, smul_eq_mul, outerProd_apply, psiBasis_apply, psiVec_apply,
    greenAlpha0_def, greenBeta0_def, isotropicTensor_apply, deviatoricProjector_apply,
    symmIdentity_apply, sphericalProjector_apply, lambdaJ_def, lambdaK_def, dimSpherical_def,
    dimDeviatoric_def, dimSymm_def, dotProduct, Pi.zero_apply] at h0
  norm_num at h0

end EshelbyAndWitnesses

end Elasticity
