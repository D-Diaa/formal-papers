module

public import PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization.GreenOperator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Moulinec–Suquet Lippmann–Schwinger Fixed-Point Operator and Energy Convergence

Reusable infrastructure for the 2D Moulinec–Suquet fixed-point / Lippmann–Schwinger
periodic homogenization solver, established under standard Lean axioms:

1. **Discrete polarization and Lippmann–Schwinger operators
   (`PaperLib.NumericalAnalysis.polarizationField`,
   `PaperLib.NumericalAnalysis.lippmannSchwingerStep`,
   `PaperLib.NumericalAnalysis.lippmannSchwingerIter`)**:
   given local heterogeneous stiffness field `C : Fin N₁ × Fin N₂ → FourthOrderTensor (Fin 2)`,
   homogeneous isotropic reference Lamé constants `lam0, mu0`, and macroscopic symmetric strain
   `E₀ : Matrix (Fin 2) (Fin 2) ℝ`:
   - `polarizationField lam0 mu0 C ε p := (C p - hooke2D lam0 mu0) : ε p`,
   - `lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε p :=
       E₀ - discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε) p`,
   - `lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀` iterates `lippmannSchwingerStep` `k` times.
2. **Contraction and unique fixed-point theorem
   (`PaperLib.NumericalAnalysis.lippmannSchwingerStep_lipschitz`,
   `PaperLib.NumericalAnalysis.lippmannSchwingerStep_contraction`,
   `PaperLib.NumericalAnalysis.lippmannSchwingerIter_error_bound`)**:
   when the local stiffness perturbation satisfies the uniform spectral bound
   `‖(C p - hooke2D lam0 mu0) : A‖ ≤ κ_δ ‖A‖` at every grid cell `p` (where
   `q := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ < 1`), `lippmannSchwingerStep` is a strict
   contraction in the discrete Frobenius $L^2$ norm (`fieldNormSq`), preserves pointwise matrix
   symmetry and spatial mean `E₀`, and satisfies the geometric error bound
   `‖ε^(k) - ε^*‖_{L^2} ≤ q^k ‖ε^(0) - ε^*‖_{L^2}` (Banach fixed-point convergence).
3. **Homogenized stress and Voigt stiffness extraction
   (`PaperLib.NumericalAnalysis.homogenizedStress`,
   `PaperLib.NumericalAnalysis.homogenizedStiffnessMatrix`)**:
   averages local stress `C p : ε p` over the RVE grid (`fieldMean`) and constructs the `3 × 3`
   effective Voigt stiffness matrix `ℂ^hom` column-by-column from the three canonical unit macro
   strains `![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]` (corresponding to `e₁₁`, `e₂₂`, and shear
   `2 ε₁₂ = 1` via `Elasticity.ofVoigtStrain2`).
4. **Exact zero-perturbation and homogeneous-medium benchmarks**:
   when `C p = hooke2D lam0 mu0` uniformly, `lippmannSchwingerStep` collapses to `fun _ ↦ E₀`,
   and `homogenizedStiffnessMatrix` recovers
   `orthotropicVoigt2D (lam0 + 2 * mu0) (lam0 + 2 * mu0) lam0 mu0`.

## Main definitions

- `PaperLib.NumericalAnalysis.polarizationField`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerIter`.
- `PaperLib.NumericalAnalysis.unitMacroStrain2D`,
  `PaperLib.NumericalAnalysis.homogenizedStress`,
  `PaperLib.NumericalAnalysis.homogenizedStiffnessMatrix`.

## Main results

- `PaperLib.NumericalAnalysis.lippmannSchwingerStep_isSymm`,
  `PaperLib.NumericalAnalysis.fieldMean_lippmannSchwingerStep`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep_sub`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep_lipschitz`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep_contraction`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerIter_error_bound`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep_unique_fixed`.
- `PaperLib.NumericalAnalysis.lippmannSchwingerStep_homogeneous`,
  `PaperLib.NumericalAnalysis.homogenizedStiffnessMatrix_homogeneous`.

## References

- H. Moulinec and P. Suquet, *A numerical method for computing the overall response of nonlinear
  composites with complex microstructure*, Comput. Methods Appl. Mech. Engrg. 157 (1998), 69–94,
  `doi:10.1016/s0045-7825(97)00218-1`.
- G. Allaire and M. Amar, *Boundary layer tails in periodic homogenization*, ESAIM Control Optim.
  Calc. Var. (1999), `doi:10.1051/cocv:1999110`.
- G. Griso, *Interior error estimate for periodic homogenization*, Anal. Appl. (2006),
  `doi:10.1142/s021953050600070x`.
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic
  Structures*, AMS Chelsea Publishing, 2011, `doi:10.1090/chel/374`.
- Z. Shen, *Periodic Homogenization of Elliptic Systems*, Birkhäuser, 2018,
  `doi:10.1007/978-3-319-91214-1`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace PaperLib.NumericalAnalysis

/-! ### 1. Discrete Polarization Field and Lippmann–Schwinger Step -/

section LippmannSchwinger

/-- Polarization stress field `τ(p) = (C(p) - C₀) : ε(p)` with respect to the homogeneous
2D isotropic reference tensor `C₀ = hooke2D lam0 mu0`. -/
noncomputable def polarizationField (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun p ↦ Elasticity.applyMatrix (C p - hooke2D lam0 mu0) (ε p)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.polarizationField`. -/
theorem polarizationField_def (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    polarizationField lam0 mu0 C ε =
      fun p ↦ Elasticity.applyMatrix (C p - hooke2D lam0 mu0) (ε p) := by rfl

@[simp, grind =]
theorem polarizationField_apply (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N₁ × Fin N₂) :
    polarizationField lam0 mu0 C ε p =
      Elasticity.applyMatrix (C p - hooke2D lam0 mu0) (ε p) := by rfl

theorem polarizationField_sub (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε₁ ε₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    polarizationField lam0 mu0 C (ε₁ - ε₂) =
      polarizationField lam0 mu0 C ε₁ - polarizationField lam0 mu0 C ε₂ := by
  ext p i j
  simp only [Pi.sub_apply, polarizationField_apply, Elasticity.applyMatrix_apply,
    Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- One Moulinec–Suquet Lippmann–Schwinger fixed-point update:
`T(ε) = E₀ - Γ₀ * ((C - C₀) : ε)`. -/
noncomputable def lippmannSchwingerStep (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun p ↦ E₀ - discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε) p

/-- Definitional expansion of `PaperLib.NumericalAnalysis.lippmannSchwingerStep`. -/
theorem lippmannSchwingerStep_def (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε =
      fun p ↦ E₀ - discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε) p := by rfl

@[simp, grind =]
theorem lippmannSchwingerStep_apply (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N₁ × Fin N₂) :
    lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε p =
      E₀ - discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε) p := by rfl

/-- `k`-th Moulinec–Suquet Lippmann–Schwinger iterate starting from initial strain field `ε₀`. -/
noncomputable def lippmannSchwingerIter (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) →
      (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
  | 0, ε₀ => ε₀
  | k + 1, ε₀ => lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀
      (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀)

@[simp, grind =]
theorem lippmannSchwingerIter_zero (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ 0 ε₀ = ε₀ := by rfl

@[simp, grind =]
theorem lippmannSchwingerIter_succ (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ (k + 1) ε₀ =
      lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀
        (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀) := by rfl

/-- Pointwise matrix symmetry preservation: if `E₀` is symmetric, then every update
`lippmannSchwingerStep ... E₀ ε p` is symmetric. -/
theorem lippmannSchwingerStep_isSymm (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    {E₀ : Matrix (Fin 2) (Fin 2) ℝ} (hE₀ : E₀.IsSymm)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N₁ × Fin N₂) :
    (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε p).IsSymm := by
  rw [lippmannSchwingerStep_apply]
  exact hE₀.sub (discreteGreenOp2D_isSymm L₁ L₂ lam0 mu0 _ p)

/-- Spatial-mean preservation: on every nonempty grid, the spatial average of
`lippmannSchwingerStep ... E₀ ε` equals the prescribed macroscopic strain `E₀`. -/
@[simp]
theorem fieldMean_lippmannSchwingerStep (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldMean (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε) = E₀ := by
  change fieldMean ((fun _ ↦ E₀) - discreteGreenOp2D L₁ L₂ lam0 mu0
    (polarizationField lam0 mu0 C ε)) = E₀
  rw [fieldMean_sub, fieldMean_const, fieldMean_discreteGreenOp2D, sub_zero]

/-- Linearity of `discreteGreenOp2D` in real matrix fields. -/
theorem discreteGreenOp2D_sub (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (τ₁ τ₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    discreteGreenOp2D L₁ L₂ lam0 mu0 (τ₁ - τ₂) =
      discreteGreenOp2D L₁ L₂ lam0 mu0 τ₁ - discreteGreenOp2D L₁ L₂ lam0 mu0 τ₂ := by
  have hc : ∀ q, ((τ₁ - τ₂) q).map Complex.ofReal =
      (τ₁ q).map Complex.ofReal - (τ₂ q).map Complex.ofReal := fun q ↦ by
    ext i j; simp
  have hdft : ∀ k, dftField2D (fun q ↦ ((τ₁ - τ₂) q).map Complex.ofReal) k =
      dftField2D (fun q ↦ (τ₁ q).map Complex.ofReal) k -
        dftField2D (fun q ↦ (τ₂ q).map Complex.ofReal) k := fun k ↦ by
    ext i j
    simp only [dftField2D_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct, hc, mul_sub,
      Finset.sum_sub_distrib]
  ext p i j
  simp only [Pi.sub_apply, Matrix.sub_apply, discreteGreenOp2D_apply, discreteGreenOp2DComplex_def,
    idftField2D_apply, Matrix.mulVec, dotProduct]
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub]
  congr 1
  change Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
      (dftField2D (fun q ↦ ((τ₁ - τ₂) q).map Complex.ofReal) k) i j =
    Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
      (dftField2D (fun q ↦ (τ₁ q).map Complex.ofReal) k) i j -
    Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
      (dftField2D (fun q ↦ (τ₂ q).map Complex.ofReal) k) i j
  rw [hdft k]
  simp only [Elasticity.applyMatrixComplex_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Difference of two Lippmann–Schwinger updates cancels the macroscopic strain `E₀`:
`T(ε₁) - T(ε₂) = -Γ₀ * ((C - C₀) : (ε₁ - ε₂))`. -/
theorem lippmannSchwingerStep_sub (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε₁ ε₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₁ -
        lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₂ =
      -discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C (ε₁ - ε₂)) := by
  ext p i j
  have hs : discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C (ε₁ - ε₂)) =
      discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε₁) -
        discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C ε₂) := by
    rw [polarizationField_sub, discreteGreenOp2D_sub]
  have hp := congrFun (congrFun (congrFun hs p) i) j
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.sub_apply, Matrix.neg_apply,
    lippmannSchwingerStep_apply] at hp ⊢
  linarith

end LippmannSchwinger

/-! ### 2. $L^2$ Contraction, Geometric Error Bounds, and Uniqueness -/

section Contraction

/-- Quantitative Lipschitz / contraction estimate for `lippmannSchwingerStep` in `fieldNormSq`:
if `0 < lam0 + mu0`, `0 < mu0`, and `‖(C p - hooke2D lam0 mu0) : A‖ ≤ κ_δ * ‖A‖`
for all `p` and `A`, then
`fieldNormSq (T(ε₁) - T(ε₂)) ≤ (max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ) ^ 2 *
  fieldNormSq (ε₁ - ε₂)`. -/
theorem lippmannSchwingerStep_lipschitz (L₁ L₂ : ℝ) {lam0 mu0 κ_δ : ℝ} (hk : 0 < lam0 + mu0)
    (hmu : 0 < mu0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε₁ ε₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₁ -
        lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₂) ≤
      (max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ) ^ 2 * fieldNormSq (ε₁ - ε₂) := by
  set M : ℝ := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹
  rw [lippmannSchwingerStep_sub]
  have hneg : ∀ u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ,
      fieldNormSq (-u) = fieldNormSq u := fun u ↦ by
    simp [fieldNormSq_def]
  rw [hneg]
  have hg := discreteGreenOp2D_norm_sq_le L₁ L₂ hk hmu (polarizationField lam0 mu0 C (ε₁ - ε₂))
  have hp : fieldNormSq (polarizationField lam0 mu0 C (ε₁ - ε₂)) ≤
      κ_δ ^ 2 * fieldNormSq (ε₁ - ε₂) := by
    simp only [fieldNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hpt := hbound p ((ε₁ - ε₂) p)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    rwa [mul_pow] at hsq
  calc fieldNormSq (discreteGreenOp2D L₁ L₂ lam0 mu0 (polarizationField lam0 mu0 C (ε₁ - ε₂)))
      ≤ M ^ 2 * fieldNormSq (polarizationField lam0 mu0 C (ε₁ - ε₂)) := hg
    _ ≤ M ^ 2 * (κ_δ ^ 2 * fieldNormSq (ε₁ - ε₂)) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg M)
    _ = (M * κ_δ) ^ 2 * fieldNormSq (ε₁ - ε₂) := by ring

/-- Strict contraction inequality when `q := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ < 1`
and `ε₁ ≠ ε₂`. -/
theorem lippmannSchwingerStep_contraction (L₁ L₂ : ℝ) {lam0 mu0 κ_δ : ℝ} (hk : 0 < lam0 + mu0)
    (hmu : 0 < mu0) (hκδ : 0 ≤ κ_δ)
    (hq : max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ < 1)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {ε₁ ε₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hne : ε₁ ≠ ε₂) :
    fieldNormSq (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₁ -
        lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₂) <
      fieldNormSq (ε₁ - ε₂) := by
  set q : ℝ := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ
  have hq0 : 0 ≤ q := mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hκδ
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hpos : 0 < fieldNormSq (ε₁ - ε₂) := by
    have hsub : ε₁ - ε₂ ≠ 0 := sub_ne_zero.mpr hne
    rcases Function.ne_iff.mp hsub with ⟨p, hp⟩
    rw [fieldNormSq_def]
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hp) 2)
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(ε₁ - ε₂) r‖) (Finset.mem_univ p))
  have hlip := lippmannSchwingerStep_lipschitz L₁ L₂ hk hmu C hbound E₀ ε₁ ε₂
  nlinarith

/-- Uniqueness of the fixed point of `lippmannSchwingerStep` under the contraction condition
`q < 1`. -/
theorem lippmannSchwingerStep_unique_fixed (L₁ L₂ : ℝ) {lam0 mu0 κ_δ : ℝ} (hk : 0 < lam0 + mu0)
    (hmu : 0 < mu0) (hκδ : 0 ≤ κ_δ)
    (hq : max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ < 1)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {ε₁ ε₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₁ = ε₁)
    (h2 : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ ε₂ = ε₂) : ε₁ = ε₂ := by
  by_contra hne
  have hlt := lippmannSchwingerStep_contraction L₁ L₂ hk hmu hκδ hq C hbound E₀ hne
  rw [h1, h2] at hlt
  exact lt_irrefl _ hlt

/-- Geometric convergence rate in discrete $L^2$ norm for `lippmannSchwingerIter` towards any
fixed point `εStar`:
`fieldNormSq (ε^(k) - εStar) ≤ (q ^ 2) ^ k * fieldNormSq (ε₀ - εStar)`. -/
theorem lippmannSchwingerIter_error_bound (L₁ L₂ : ℝ) {lam0 mu0 κ_δ : ℝ} (hk : 0 < lam0 + mu0)
    (hmu : 0 < mu0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {εStar : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar = εStar)
    (k : ℕ) (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀ - εStar) ≤
      ((max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ) ^ 2) ^ k * fieldNormSq (ε₀ - εStar) := by
  set q : ℝ := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lippmannSchwingerIter_succ]
    conv_lhs => rw [← hfix]
    have hstep := lippmannSchwingerStep_lipschitz L₁ L₂ hk hmu C hbound E₀
      (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀) εStar
    calc fieldNormSq (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀
            (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀) -
            lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar)
        ≤ q ^ 2 * fieldNormSq (lippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ k ε₀ - εStar) := hstep
      _ ≤ q ^ 2 * ((q ^ 2) ^ k * fieldNormSq (ε₀ - εStar)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg q)
      _ = (q ^ 2) ^ (k + 1) * fieldNormSq (ε₀ - εStar) := by rw [pow_succ']; ring

end Contraction

/-! ### 3. Homogenized Stress and Effective Voigt Stiffness Extraction -/

section HomogenizedStiffness

/-- Canonical unit macro strain basis on `Fin 3` in Voigt convention (`![1, 0, 0]`,
`![0, 1, 0]`, `![0, 0, 1]`), mapped to symmetric `2 × 2` matrices via
`Elasticity.ofVoigtStrain2`. -/
noncomputable def unitMacroStrain2D (b : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Elasticity.ofVoigtStrain2 (fun a : Fin 3 ↦ if a = b then 1 else 0)

theorem unitMacroStrain2D_def (b : Fin 3) :
    unitMacroStrain2D b =
      Elasticity.ofVoigtStrain2 (fun a : Fin 3 ↦ if a = b then 1 else 0) := by rfl

theorem unitMacroStrain2D_isSymm (b : Fin 3) : (unitMacroStrain2D b).IsSymm :=
  Elasticity.isSymm_ofVoigtStrain2 _

@[simp, grind =]
theorem voigtStrain2_unitMacroStrain2D (b : Fin 3) :
    Elasticity.voigtStrain2 (unitMacroStrain2D b) = fun a : Fin 3 ↦ if a = b then 1 else 0 :=
  Elasticity.voigtStrain2_ofVoigtStrain2 _

/-- Homogenized (spatially averaged) macroscopic Cauchy stress
`⟨σ⟩ = fieldMean (fun p ↦ C p : ε p)`. -/
noncomputable def homogenizedStress {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fieldMean fun p ↦ Elasticity.applyMatrix (C p) (ε p)

theorem homogenizedStress_def {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    homogenizedStress C ε = fieldMean fun p ↦ Elasticity.applyMatrix (C p) (ε p) := by rfl

/-- Extracts the `3 × 3` effective homogenized Voigt stiffness matrix `ℂ^hom` given the three
converged (or approximate) cell strain solutions `solveStrain b` for the three canonical macro
strain loadings `unitMacroStrain2D b` (`b : Fin 3`). -/
noncomputable def homogenizedStiffnessMatrix {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (solveStrain : Fin 3 → (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ Elasticity.voigtStress2 (homogenizedStress C (solveStrain b)) a

theorem homogenizedStiffnessMatrix_def {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (solveStrain : Fin 3 → (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)) :
    homogenizedStiffnessMatrix C solveStrain =
      Matrix.of fun a b ↦ Elasticity.voigtStress2 (homogenizedStress C (solveStrain b)) a := by
  rfl

/-- Exact recovery for a homogeneous isotropic medium `C p = hooke2D lam0 mu0`:
the Lippmann–Schwinger step collapses in 1 step to the uniform strain `fun _ ↦ E₀`, and
`homogenizedStiffnessMatrix` recovers
`orthotropicVoigt2D (lam0 + 2 * mu0) (lam0 + 2 * mu0) lam0 mu0`. -/
theorem lippmannSchwingerStep_homogeneous (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    lippmannSchwingerStep L₁ L₂ lam0 mu0 (fun _ ↦ hooke2D lam0 mu0) E₀ ε = fun _ ↦ E₀ := by
  have hpol : polarizationField lam0 mu0 (fun _ ↦ hooke2D lam0 mu0) ε = 0 := by
    ext p i j
    simp [polarizationField_apply, Elasticity.applyMatrix_apply]
  have hg : discreteGreenOp2D L₁ L₂ lam0 mu0 (0 : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) =
      0 := by
    ext p i j
    simp [discreteGreenOp2D_apply, discreteGreenOp2DComplex_def, dftField2D_apply,
      Elasticity.applyMatrixComplex_apply, Matrix.mulVec, dotProduct]
  ext p i j
  rw [lippmannSchwingerStep_apply, hpol, hg]
  simp

theorem homogenizedStiffnessMatrix_homogeneous (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] :
    homogenizedStiffnessMatrix (N₁ := N₁) (N₂ := N₂) (fun _ ↦ hooke2D lam0 mu0)
        (fun b _ ↦ unitMacroStrain2D b) =
      Elasticity.orthotropicVoigt2D (lam0 + 2 * mu0) (lam0 + 2 * mu0) lam0 mu0 := by
  ext a b
  rw [homogenizedStiffnessMatrix_def, Matrix.of_apply, homogenizedStress_def]
  rw [fieldMean_const]
  rw [voigtStress2_applyMatrix_hooke2D lam0 mu0 (unitMacroStrain2D_isSymm b),
    voigtStrain2_unitMacroStrain2D]
  simp [Matrix.mulVec, dotProduct]

end HomogenizedStiffness

/-! ### 4. Non-Vacuity Contraction Witness -/

section Witnesses

/-- Concrete two-phase `3 × 3` Lippmann–Schwinger contraction witness: with reference parameters
`lam0 = 1, mu0 = 1` and perturbation
`C(p) = hooke2D 1 1 + (if p = (0, 0) then (1/4) • symmIdentity else 0)`,
we have `‖(C p - hooke2D 1 1) : A‖ ≤ (1/4) ‖A‖`, strict contraction rate
`q = (1/2) * (1/4) = 1/8 < 1`, and geometric error decay `(1/64)^k`. -/
private theorem lippmannSchwinger_two_phase_witness :
    let C : Fin 3 × Fin 3 → Elasticity.FourthOrderTensor (Fin 2) := fun p ↦
      hooke2D 1 1 + if p = (0, 0) then (1 / 4 : ℝ) • Elasticity.symmIdentity else 0
    max (2 * (1 : ℝ))⁻¹ ((1 : ℝ) + 2 * 1)⁻¹ * (1 / 4 : ℝ) < 1 ∧
      ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
        ‖Elasticity.applyMatrix (C p - hooke2D 1 1) A‖ ≤ (1 / 4 : ℝ) * ‖A‖ := by
  dsimp only
  refine ⟨by norm_num, fun p A ↦ ?_⟩
  rw [add_sub_cancel_left]
  split_ifs with hp
  · have hsym : Elasticity.applyMatrix ((1 / 4 : ℝ) • Elasticity.symmIdentity) A =
        (1 / 4 : ℝ) • Matrix.infinitesimalStrain A := by
      ext i j
      simp only [Elasticity.applyMatrix_apply, Pi.smul_apply, smul_eq_mul,
        Elasticity.symmIdentity_apply, Matrix.smul_apply, Matrix.infinitesimalStrain_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
    rw [hsym, norm_smul, show ‖(1 / 4 : ℝ)‖ = (1 / 4 : ℝ) by norm_num]
    have hstrain : ‖Matrix.infinitesimalStrain A‖ ≤ ‖A‖ := by
      have hpy := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation A
      have hsq : ‖Matrix.infinitesimalStrain A‖ ^ 2 ≤ ‖A‖ ^ 2 := by
        linarith [sq_nonneg ‖Matrix.infinitesimalRotation A‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact mul_le_mul_of_nonneg_left hstrain (by norm_num)
  · simp

end Witnesses

end PaperLib.NumericalAnalysis
