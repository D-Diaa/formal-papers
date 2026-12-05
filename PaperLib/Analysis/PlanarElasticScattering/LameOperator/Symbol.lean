module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential

/-!
# Kelvin–Christoffel Principal Symbol and Legendre–Hadamard Strong Ellipticity

Symbolic and spectral foundations for the planar isotropic Lamé–Navier operator `-L_{λ,μ}` on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`:
- Counterclockwise orthogonal covector rotation (`Elasticity.orthogVec`);
- Real `2 × 2` Kelvin–Christoffel principal symbol matrix (`Elasticity.kelvinChristoffelSymbol`)
  and its complexified vector action (`Elasticity.kelvinChristoffelAction`);
- Exact trace, determinant, longitudinal and transverse eigenvector identities, explicit rank-one
  inverse formula (`Elasticity.kelvinChristoffelSymbolInv`), and sharp **iff** uniform
  invertibility (`Elasticity.isUnit_kelvinChristoffelSymbol_forall_ne_zero_iff`);
- Longitudinal–transverse diagonalization of the Hermitian quadratic form, sharp two-sided
  Gårding–Legendre–Hadamard bounds, and sharp **iff** Legendre–Hadamard strong ellipticity
  (`Elasticity.legendreHadamard_pos_forall_iff`).

## Main declarations

- `Elasticity.orthogVec`: counterclockwise `90°` orthogonal vector `ξ^⊥ = (-ξ_1, ξ_0)`.
- `Elasticity.kelvinChristoffelSymbol`, `Elasticity.kelvinChristoffelAction`,
  `Elasticity.kelvinChristoffelSymbolInv`: Kelvin–Christoffel principal symbol, complexified action,
  and explicit rank-one inverse formula.
- `Elasticity.trace_kelvinChristoffelSymbol`, `Elasticity.det_kelvinChristoffelSymbol`,
  `Elasticity.kelvinChristoffelSymbol_mul_self_vec`,
  `Elasticity.kelvinChristoffelSymbol_mul_orthogVec`, `Elasticity.kelvinChristoffelSymbol_inv_eq`,
  `Elasticity.isUnit_kelvinChristoffelSymbol_forall_ne_zero_iff`: spectral identities, explicit
  symbol inversion, and sharp iff uniform invertibility.
- `Elasticity.inner_kelvinChristoffelAction_eq`, `Elasticity.re_inner_kelvinChristoffelAction_eq`,
  `Elasticity.min_mul_le_re_inner_kelvinChristoffelAction`,
  `Elasticity.re_inner_kelvinChristoffelAction_le_max_mul`,
  `Elasticity.legendreHadamard_pos_forall_iff`: Hermitian quadratic-form diagonalization, sharp
  Gårding–Legendre–Hadamard inequalities, and sharp iff strong ellipticity.
-/

@[expose] public section

namespace Elasticity

open InnerProductSpace Matrix

/-! ### Kelvin–Christoffel Principal Symbol and Legendre–Hadamard Strong Ellipticity -/

section KelvinChristoffelSymbol

/-- Counterclockwise `90°` orthogonal vector `ξ^⊥ = (-ξ_1, ξ_0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def orthogVec (xi : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (-xi 1) (xi 0)

/-- Definitional unfolding of `orthogVec`. -/
lemma orthogVec_def (xi : EuclideanSpace ℝ (Fin 2)) :
    orthogVec xi = planarRealVecMk (-xi 1) (xi 0) := rfl

/-- First coordinate `(orthogVec xi) 0 = -xi 1` of the rotated vector `ξ^⊥`. -/
@[simp, grind =] lemma orthogVec_zero_apply (xi : EuclideanSpace ℝ (Fin 2)) :
    orthogVec xi 0 = -xi 1 := rfl

/-- Second coordinate `(orthogVec xi) 1 = xi 0` of the rotated vector `ξ^⊥`. -/
@[simp, grind =] lemma orthogVec_one_apply (xi : EuclideanSpace ℝ (Fin 2)) :
    orthogVec xi 1 = xi 0 := rfl

/-- Rotating the zero vector yields zero: `orthogVec 0 = 0`. -/
@[simp, grind =] lemma orthogVec_zero : orthogVec 0 = 0 :=
  euclideanRealFinTwo_ext (by simp) (by simp)

/-- Applying `orthogVec` twice negates the vector: `orthogVec (orthogVec xi) = -xi`. -/
@[simp, grind =] lemma orthogVec_orthogVec (xi : EuclideanSpace ℝ (Fin 2)) :
    orthogVec (orthogVec xi) = -xi := euclideanRealFinTwo_ext (by simp) (by simp)

/-- Orthogonality `⟪xi, orthogVec xi⟫_ℝ = 0` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] lemma inner_self_orthogVec (xi : EuclideanSpace ℝ (Fin 2)) :
    ⟪xi, orthogVec xi⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- The squared Euclidean norm is preserved by `orthogVec`: `‖orthogVec xi‖ ^ 2 = ‖xi‖ ^ 2`. -/
@[grind =] lemma norm_sq_orthogVec (xi : EuclideanSpace ℝ (Fin 2)) :
    ‖orthogVec xi‖ ^ 2 = ‖xi‖ ^ 2 := by
  rw [orthogVec_def, norm_sq_planarRealVecMk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- The Euclidean norm is preserved by `orthogVec`: `‖orthogVec xi‖ = ‖xi‖`. -/
@[simp, grind =] lemma norm_orthogVec (xi : EuclideanSpace ℝ (Fin 2)) : ‖orthogVec xi‖ = ‖xi‖ := by
  nlinarith [norm_sq_orthogVec xi, norm_nonneg (orthogVec xi), norm_nonneg xi]

/-- `orthogVec xi = 0` if and only if `xi = 0`. -/
@[simp, grind =] lemma orthogVec_eq_zero_iff (xi : EuclideanSpace ℝ (Fin 2)) :
    orthogVec xi = 0 ↔ xi = 0 := by rw [← norm_eq_zero, norm_orthogVec, norm_eq_zero]

/-- `2 × 2` real Kelvin–Christoffel principal symbol matrix
`(A_{λ,μ}(ξ))_{ij} = μ ‖ξ‖^2 δ_{ij} + (λ + μ) ξ_i ξ_j` of `-L_{λ,μ}`. -/
noncomputable def kelvinChristoffelSymbol (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ mu * ‖xi‖ ^ 2 * (if i = j then 1 else 0) + (lam + mu) * xi i * xi j

/-- Definitional unfolding of `kelvinChristoffelSymbol`. -/
lemma kelvinChristoffelSymbol_def (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    kelvinChristoffelSymbol lam mu xi =
      Matrix.of fun i j ↦ mu * ‖xi‖ ^ 2 * (if i = j then 1 else 0) + (lam + mu) * xi i * xi j := rfl

/-- Entrywise evaluation of `kelvinChristoffelSymbol lam mu xi`. -/
@[simp, grind =] lemma kelvinChristoffelSymbol_apply (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kelvinChristoffelSymbol lam mu xi i j =
      mu * ‖xi‖ ^ 2 * (if i = j then 1 else 0) + (lam + mu) * xi i * xi j := rfl

/-- The Kelvin–Christoffel symbol vanishes at covector `ξ = 0`. -/
@[simp, grind =] lemma kelvinChristoffelSymbol_zero (lam mu : ℝ) :
    kelvinChristoffelSymbol lam mu 0 = 0 := by ext i j; simp

/-- Complexified vector action `η ↦ A_{λ,μ}(ξ) η` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def kelvinChristoffelAction (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2))
    (eta : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (∑ j : Fin 2, (kelvinChristoffelSymbol lam mu xi 0 j : ℂ) * eta j)
    (∑ j : Fin 2, (kelvinChristoffelSymbol lam mu xi 1 j : ℂ) * eta j)

/-- Definitional unfolding of `kelvinChristoffelAction`. -/
lemma kelvinChristoffelAction_def (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2))
    (eta : EuclideanSpace ℂ (Fin 2)) :
    kelvinChristoffelAction lam mu xi eta =
      planarVecMk (∑ j : Fin 2, (kelvinChristoffelSymbol lam mu xi 0 j : ℂ) * eta j)
        (∑ j : Fin 2, (kelvinChristoffelSymbol lam mu xi 1 j : ℂ) * eta j) := rfl

/-- Coordinate evaluation of `kelvinChristoffelAction lam mu xi eta`. -/
@[simp, grind =] lemma kelvinChristoffelAction_apply (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (eta : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    kelvinChristoffelAction lam mu xi eta i =
      ∑ j : Fin 2, (kelvinChristoffelSymbol lam mu xi i j : ℂ) * eta j := by fin_cases i <;> rfl

/-- The Kelvin–Christoffel principal symbol matrix `A_{λ,μ}(ξ)` is real symmetric. -/
@[simp] theorem isSymm_kelvinChristoffelSymbol (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    (kelvinChristoffelSymbol lam mu xi).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kelvinChristoffelSymbol_apply] <;> ring

/-- Transpose symmetry `(kelvinChristoffelSymbol lam mu xi)ᵀ = kelvinChristoffelSymbol`. -/
@[simp, grind =] lemma transpose_kelvinChristoffelSymbol (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    (kelvinChristoffelSymbol lam mu xi).transpose = kelvinChristoffelSymbol lam mu xi :=
  isSymm_kelvinChristoffelSymbol lam mu xi

/-- Exact trace `tr A_{λ,μ}(ξ) = (λ + 3 μ) ‖ξ‖^2`. -/
@[simp, grind =] theorem trace_kelvinChristoffelSymbol (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    (kelvinChristoffelSymbol lam mu xi).trace = (lam + 3 * mu) * ‖xi‖ ^ 2 := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [Matrix.trace_fin_two]
  simp only [kelvinChristoffelSymbol_apply, ↓reduceIte, mul_one, hnorm]; ring

/-- Exact determinant `det A_{λ,μ}(ξ) = μ (λ + 2 μ) ‖ξ‖^4`. -/
@[simp, grind =] theorem det_kelvinChristoffelSymbol (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    (kelvinChristoffelSymbol lam mu xi).det = mu * (lam + 2 * mu) * ‖xi‖ ^ 4 := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnorm4 : ‖xi‖ ^ 4 = (xi 0 ^ 2 + xi 1 ^ 2) ^ 2 := by
    calc ‖xi‖ ^ 4 = (‖xi‖ ^ 2) ^ 2 := by ring
      _ = (xi 0 ^ 2 + xi 1 ^ 2) ^ 2 := by rw [hnorm]
  rw [Matrix.det_fin_two]
  simp only [kelvinChristoffelSymbol_apply, ↓reduceIte,
    (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
    mul_one, mul_zero, zero_add, hnorm, hnorm4]
  ring

/-- Longitudinal eigenvector identity on `EuclideanSpace ℝ (Fin 2)`:
`A_{λ,μ}(ξ) ξ = (λ + 2 μ) ‖ξ‖^2 ξ`. -/
theorem kelvinChristoffelSymbol_mul_self_vec (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    planarRealVecMk (∑ j : Fin 2, kelvinChristoffelSymbol lam mu xi 0 j * xi j)
      (∑ j : Fin 2, kelvinChristoffelSymbol lam mu xi 1 j * xi j) =
      ((lam + 2 * mu) * ‖xi‖ ^ 2) • xi := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply euclideanRealFinTwo_ext <;>
    simp [Fin.sum_univ_two, kelvinChristoffelSymbol_apply, hnorm] <;> ring

/-- Transverse eigenvector identity on `EuclideanSpace ℝ (Fin 2)`:
`A_{λ,μ}(ξ) ξ^⊥ = μ ‖ξ‖^2 ξ^⊥`. -/
theorem kelvinChristoffelSymbol_mul_orthogVec (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    planarRealVecMk (∑ j : Fin 2, kelvinChristoffelSymbol lam mu xi 0 j * orthogVec xi j)
      (∑ j : Fin 2, kelvinChristoffelSymbol lam mu xi 1 j * orthogVec xi j) =
      (mu * ‖xi‖ ^ 2) • orthogVec xi := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply euclideanRealFinTwo_ext <;>
    simp [Fin.sum_univ_two, kelvinChristoffelSymbol_apply, hnorm] <;> ring

/-- Longitudinal eigenvector identity for `kelvinChristoffelAction`:
`A_{λ,μ}(ξ) ξ = (λ + 2 μ) ‖ξ‖^2 ξ` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem kelvinChristoffelAction_self (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    kelvinChristoffelAction lam mu xi (planarVecMk (xi 0) (xi 1)) =
      (((lam + 2 * mu) * ‖xi‖ ^ 2 : ℝ) : ℂ) • planarVecMk (xi 0) (xi 1) := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply euclideanFinTwo_ext <;>
    simp [kelvinChristoffelAction_apply, Fin.sum_univ_two, kelvinChristoffelSymbol_apply,
      hnorm] <;> ring

/-- Transverse eigenvector identity for `kelvinChristoffelAction`:
`A_{λ,μ}(ξ) ξ^⊥ = μ ‖ξ‖^2 ξ^⊥` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem kelvinChristoffelAction_orthogVec (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    kelvinChristoffelAction lam mu xi (planarVecMk (orthogVec xi 0) (orthogVec xi 1)) =
      ((mu * ‖xi‖ ^ 2 : ℝ) : ℂ) • planarVecMk (orthogVec xi 0) (orthogVec xi 1) := by
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  apply euclideanFinTwo_ext <;>
    simp [kelvinChristoffelAction_apply, Fin.sum_univ_two, kelvinChristoffelSymbol_apply,
      hnorm] <;> ring

/-- Explicit `2 × 2` inverse formula
`(μ ‖ξ‖^2)⁻¹ I_2 - ((λ + μ) / (μ (λ + 2 μ) ‖ξ‖^4)) ξ ⊗ ξ` for `A_{λ,μ}(ξ)`. -/
noncomputable def kelvinChristoffelSymbolInv (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    (mu * ‖xi‖ ^ 2)⁻¹ * (if i = j then 1 else 0) -
      (lam + mu) / (mu * (lam + 2 * mu) * ‖xi‖ ^ 4) * xi i * xi j

/-- Definitional unfolding of `kelvinChristoffelSymbolInv`. -/
lemma kelvinChristoffelSymbolInv_def (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2)) :
    kelvinChristoffelSymbolInv lam mu xi =
      Matrix.of fun i j ↦
        (mu * ‖xi‖ ^ 2)⁻¹ * (if i = j then 1 else 0) -
          (lam + mu) / (mu * (lam + 2 * mu) * ‖xi‖ ^ 4) * xi i * xi j := rfl

/-- Entrywise evaluation of `kelvinChristoffelSymbolInv lam mu xi`. -/
@[simp, grind =] lemma kelvinChristoffelSymbolInv_apply (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kelvinChristoffelSymbolInv lam mu xi i j =
      (mu * ‖xi‖ ^ 2)⁻¹ * (if i = j then 1 else 0) -
        (lam + mu) / (mu * (lam + 2 * mu) * ‖xi‖ ^ 4) * xi i * xi j := rfl

/-- Right matrix inversion `A_{λ,μ}(ξ) * kelvinChristoffelSymbolInv ξ = 1` for `ξ ≠ 0` and
`μ (λ + 2 μ) ≠ 0`. -/
theorem kelvinChristoffelSymbol_mul_inv {lam mu : ℝ} {xi : EuclideanSpace ℝ (Fin 2)}
    (hxi : xi ≠ 0) (hmod : mu * (lam + 2 * mu) ≠ 0) :
    kelvinChristoffelSymbol lam mu xi * kelvinChristoffelSymbolInv lam mu xi = 1 := by
  have hmu : mu ≠ 0 := left_ne_zero_of_mul hmod
  have hp : lam + 2 * mu ≠ 0 := right_ne_zero_of_mul hmod
  have hp1 : mu * 2 + lam ≠ 0 := fun h ↦ hp (by linarith)
  have hp2 : lam + mu * 2 ≠ 0 := fun h ↦ hp (by linarith)
  have hnorm_ne : ‖xi‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hxi)
  have hnorm : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsum_ne : xi 0 ^ 2 + xi 1 ^ 2 ≠ 0 := hnorm ▸ hnorm_ne
  have hnorm4 : ‖xi‖ ^ 4 = (xi 0 ^ 2 + xi 1 ^ 2) ^ 2 := by
    calc ‖xi‖ ^ 4 = (‖xi‖ ^ 2) ^ 2 := by ring
      _ = (xi 0 ^ 2 + xi 1 ^ 2) ^ 2 := by rw [hnorm]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    (rw [Fin.sum_univ_two];
     simp [kelvinChristoffelSymbol_apply, kelvinChristoffelSymbolInv_apply, hnorm, hnorm4];
     field_simp [hmu, hp, hp1, hp2, hsum_ne]; ring)

/-- Left matrix inversion `kelvinChristoffelSymbolInv ξ * A_{λ,μ}(ξ) = 1` for `ξ ≠ 0` and
`μ (λ + 2 μ) ≠ 0`. -/
theorem inv_mul_kelvinChristoffelSymbol {lam mu : ℝ} {xi : EuclideanSpace ℝ (Fin 2)}
    (hxi : xi ≠ 0) (hmod : mu * (lam + 2 * mu) ≠ 0) :
    kelvinChristoffelSymbolInv lam mu xi * kelvinChristoffelSymbol lam mu xi = 1 := by
  have hsymInv : (kelvinChristoffelSymbolInv lam mu xi).transpose =
      kelvinChristoffelSymbolInv lam mu xi := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kelvinChristoffelSymbolInv_apply] <;> ring
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, transpose_kelvinChristoffelSymbol, hsymInv,
    Matrix.transpose_one]
  exact kelvinChristoffelSymbol_mul_inv hxi hmod

/-- Identification of Mathlib's nonsingular inverse `(kelvinChristoffelSymbol lam mu xi)⁻¹` with
the explicit rank-one update formula `kelvinChristoffelSymbolInv lam mu xi`. -/
theorem kelvinChristoffelSymbol_inv_eq {lam mu : ℝ} {xi : EuclideanSpace ℝ (Fin 2)}
    (hxi : xi ≠ 0) (hmod : mu * (lam + 2 * mu) ≠ 0) :
    (kelvinChristoffelSymbol lam mu xi)⁻¹ = kelvinChristoffelSymbolInv lam mu xi := by
  have hdet : IsUnit (kelvinChristoffelSymbol lam mu xi).det := by
    rw [det_kelvinChristoffelSymbol]
    exact IsUnit.mul hmod.isUnit (pow_ne_zero 4 (norm_ne_zero_iff.mpr hxi)).isUnit
  calc
    (kelvinChristoffelSymbol lam mu xi)⁻¹
        = (kelvinChristoffelSymbol lam mu xi)⁻¹ *
            (kelvinChristoffelSymbol lam mu xi * kelvinChristoffelSymbolInv lam mu xi) := by
          rw [kelvinChristoffelSymbol_mul_inv hxi hmod, Matrix.mul_one]
    _ = ((kelvinChristoffelSymbol lam mu xi)⁻¹ * kelvinChristoffelSymbol lam mu xi) *
          kelvinChristoffelSymbolInv lam mu xi := by rw [Matrix.mul_assoc]
    _ = kelvinChristoffelSymbolInv lam mu xi := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Sharp **iff** characterization of uniform principal-symbol invertibility:
`A_{λ,μ}(ξ)` is a unit in `M_2(ℝ)` for every `ξ ≠ 0` if and only if `μ (λ + 2 μ) ≠ 0`. -/
theorem isUnit_kelvinChristoffelSymbol_forall_ne_zero_iff (lam mu : ℝ) :
    (∀ xi : EuclideanSpace ℝ (Fin 2), xi ≠ 0 → IsUnit (kelvinChristoffelSymbol lam mu xi)) ↔
      mu * (lam + 2 * mu) ≠ 0 := by
  constructor
  · intro hunit
    have he0 : planarBasis 0 ≠ 0 := by
      intro h0
      have h00 : planarBasis 0 0 = 0 := by rw [h0]; rfl
      simp at h00
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hunit (planarBasis 0) he0)
    rw [det_kelvinChristoffelSymbol] at hu
    have hnorm1 : ‖planarBasis 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hnorm4 : ‖planarBasis 0‖ ^ 4 = 1 := by
      calc ‖planarBasis 0‖ ^ 4 = (‖planarBasis 0‖ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hnorm1]; norm_num
    rw [hnorm4, mul_one] at hu
    exact hu.ne_zero
  · intro hmod xi hxi
    rw [Matrix.isUnit_iff_isUnit_det, det_kelvinChristoffelSymbol]
    exact IsUnit.mul hmod.isUnit (pow_ne_zero 4 (norm_ne_zero_iff.mpr hxi)).isUnit

/-- Parseval decomposition of `‖ξ‖^2 ‖η‖^2` along `ξ` and `ξ^⊥`. -/
lemma norm_sq_mul_norm_sq_eq_longitudinal_add_transverse
    (xi : EuclideanSpace ℝ (Fin 2)) (eta : EuclideanSpace ℂ (Fin 2)) :
    ‖xi‖ ^ 2 * ‖eta‖ ^ 2 =
      ‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 +
        ‖-(xi 1 : ℂ) * eta 0 + (xi 0 : ℂ) * eta 1‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- Exact Hermitian quadratic-form formula for the Kelvin–Christoffel principal symbol:
`⟪η, A_{λ,μ}(ξ) η⟫_ℂ` is real and equals
`μ ‖ξ‖^2 ‖η‖^2 + (λ + μ) ‖ξ_0 η_0 + ξ_1 η_1‖^2`. -/
theorem inner_kelvinChristoffelAction_eq (lam mu : ℝ) (xi : EuclideanSpace ℝ (Fin 2))
    (eta : EuclideanSpace ℂ (Fin 2)) :
    ⟪eta, kelvinChristoffelAction lam mu xi eta⟫_ℂ =
      ((mu * ‖xi‖ ^ 2 * ‖eta‖ ^ 2 +
        (lam + mu) * ‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 : ℝ) : ℂ) := by
  have hz : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' z
  have hnorm_eta : ((‖eta‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (eta 0) * eta 0 + (starRingEnd ℂ) (eta 1) * eta 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.ofReal_add, ← hz, ← hz]
  have hdot : ((‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) ((xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1) *
        ((xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1) := (hz _).symm
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [kelvinChristoffelAction_apply, Fin.sum_univ_two, kelvinChristoffelSymbol_apply,
    ↓reduceIte, (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
    RCLike.inner_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_zero, hnorm_eta, hdot, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Orthogonal longitudinal–transverse diagonalization of `Re ⟪η, A_{λ,μ}(ξ) η⟫_ℂ`:
`Re ⟪η, A_{λ,μ}(ξ) η⟫_ℂ = (λ + 2 μ) ‖ξ_0 η_0 + ξ_1 η_1‖^2 + μ ‖-ξ_1 η_0 + ξ_0 η_1‖^2`. -/
theorem re_inner_kelvinChristoffelAction_eq (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (eta : EuclideanSpace ℂ (Fin 2)) :
    (⟪eta, kelvinChristoffelAction lam mu xi eta⟫_ℂ).re =
      (lam + 2 * mu) * ‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 +
        mu * ‖-(xi 1 : ℂ) * eta 0 + (xi 0 : ℂ) * eta 1‖ ^ 2 := by
  rw [inner_kelvinChristoffelAction_eq, Complex.ofReal_re]
  linear_combination mu * norm_sq_mul_norm_sq_eq_longitudinal_add_transverse xi eta

/-- Sharp lower Gårding–Legendre–Hadamard inequality: for all `λ, μ ∈ ℝ`, `ξ ∈ ℝ^2`, and
`η ∈ ℂ^2`, `min μ (λ + 2 μ) * ‖ξ‖^2 * ‖η‖^2 ≤ Re ⟪η, A_{λ,μ}(ξ) η⟫_ℂ`. -/
theorem min_mul_le_re_inner_kelvinChristoffelAction (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (eta : EuclideanSpace ℂ (Fin 2)) :
    min mu (lam + 2 * mu) * ‖xi‖ ^ 2 * ‖eta‖ ^ 2 ≤
      (⟪eta, kelvinChristoffelAction lam mu xi eta⟫_ℂ).re := by
  have h1 : min mu (lam + 2 * mu) ≤ lam + 2 * mu := min_le_right _ _
  have h2 : min mu (lam + 2 * mu) ≤ mu := min_le_left _ _
  have hL : 0 ≤ ‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 := sq_nonneg _
  have hT : 0 ≤ ‖-(xi 1 : ℂ) * eta 0 + (xi 0 : ℂ) * eta 1‖ ^ 2 := sq_nonneg _
  rw [re_inner_kelvinChristoffelAction_eq, mul_assoc,
    norm_sq_mul_norm_sq_eq_longitudinal_add_transverse xi eta]
  nlinarith

/-- Sharp upper Gårding–Legendre–Hadamard inequality: for all `λ, μ ∈ ℝ`, `ξ ∈ ℝ^2`, and
`η ∈ ℂ^2`, `Re ⟪η, A_{λ,μ}(ξ) η⟫_ℂ ≤ max μ (λ + 2 μ) * ‖ξ‖^2 * ‖η‖^2`. -/
theorem re_inner_kelvinChristoffelAction_le_max_mul (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) (eta : EuclideanSpace ℂ (Fin 2)) :
    (⟪eta, kelvinChristoffelAction lam mu xi eta⟫_ℂ).re ≤
      max mu (lam + 2 * mu) * ‖xi‖ ^ 2 * ‖eta‖ ^ 2 := by
  have h1 : lam + 2 * mu ≤ max mu (lam + 2 * mu) := le_max_right _ _
  have h2 : mu ≤ max mu (lam + 2 * mu) := le_max_left _ _
  have hL : 0 ≤ ‖(xi 0 : ℂ) * eta 0 + (xi 1 : ℂ) * eta 1‖ ^ 2 := sq_nonneg _
  have hT : 0 ≤ ‖-(xi 1 : ℂ) * eta 0 + (xi 0 : ℂ) * eta 1‖ ^ 2 := sq_nonneg _
  rw [re_inner_kelvinChristoffelAction_eq, mul_assoc,
    norm_sq_mul_norm_sq_eq_longitudinal_add_transverse xi eta]
  nlinarith

/-- Sharp **iff** characterization of Legendre–Hadamard Hermitian positivity of the
Kelvin–Christoffel principal symbol: `Re ⟪η, A_{λ,μ}(ξ) η⟫_ℂ > 0` for all `ξ ≠ 0` and `η ≠ 0`
if and only if `IsPlanarStronglyElliptic lam mu` (`0 < μ` and `0 < λ + 2 μ`). -/
theorem legendreHadamard_pos_forall_iff (lam mu : ℝ) :
    (∀ xi : EuclideanSpace ℝ (Fin 2), xi ≠ 0 →
      ∀ eta : EuclideanSpace ℂ (Fin 2), eta ≠ 0 →
        0 < (⟪eta, kelvinChristoffelAction lam mu xi eta⟫_ℂ).re) ↔
      IsPlanarStronglyElliptic lam mu := by
  constructor
  · intro hpos
    have hxi : planarBasis 0 ≠ 0 := by
      intro h0
      have h00 : planarBasis 0 0 = 0 := by rw [h0]; rfl
      simp at h00
    have hxi_norm : ‖planarBasis 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have heta0 : planarVecMk 1 0 ≠ 0 := by
      intro h0
      have h00 : planarVecMk 1 0 0 = 0 := by rw [h0]; rfl
      norm_num at h00
    have heta1 : planarVecMk 0 1 ≠ 0 := by
      intro h0
      have h01 : planarVecMk 0 1 1 = 0 := by rw [h0]; rfl
      norm_num at h01
    have hp := hpos (planarBasis 0) hxi (planarVecMk 1 0) heta0
    rw [inner_kelvinChristoffelAction_eq, Complex.ofReal_re, hxi_norm, norm_sq_planarVecMk] at hp
    simp at hp
    have hs := hpos (planarBasis 0) hxi (planarVecMk 0 1) heta1
    rw [inner_kelvinChristoffelAction_eq, Complex.ofReal_re, hxi_norm, norm_sq_planarVecMk] at hs
    simp at hs
    exact ⟨by linarith, by linarith⟩
  · intro hell xi hxi eta heta
    exact lt_of_lt_of_le
      (mul_pos (mul_pos (lt_min hell.1 hell.2) (sq_pos_of_pos (norm_pos_iff.mpr hxi)))
        (sq_pos_of_pos (norm_pos_iff.mpr heta)))
      (min_mul_le_re_inner_kelvinChristoffelAction lam mu xi eta)

end KelvinChristoffelSymbol

end Elasticity
