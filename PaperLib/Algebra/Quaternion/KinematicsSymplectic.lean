module

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quaternion Attitude Kinematics Matrix and Canonical Darboux Symplectic Structure

This module develops the skew-symmetric $4 \times 4$ quaternion attitude kinematics matrix
$\mathbf{\Omega}(\boldsymbol{\omega})$ on $\mathbb{R}^4 \cong \mathbb{H}[\mathbb{R}]$, its
identification with right multiplication by pure imaginary quaternions via
`Quaternion.finFourLinearEquiv` and `Quaternion.pureOfVec`, and its canonical Darboux symplectic
embedding into $\mathfrak{sp}_4(\mathbb{R})$ and $\mathrm{Sp}_4(\mathbb{R})$:

1. **Angular velocity matrix $\mathbf{\Omega}(\boldsymbol{\omega})$** (`Quaternion.omegaMat`,
   `Quaternion.omegaNormSq`, `Quaternion.omegaNorm`, `Quaternion.unitOmegaMat`):
   skew-symmetry $\mathbf{\Omega}(\boldsymbol{\omega})^T = -\mathbf{\Omega}(\boldsymbol{\omega})$,
   quadratic identity $\mathbf{\Omega}(\boldsymbol{\omega})^2 = -\|\boldsymbol{\omega}\|^2 I_4$,
   unconditional invertibility of $I_4 - s \mathbf{\Omega}(\boldsymbol{\omega})$, and identification
   of $\frac{1}{2}\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}$ with
   $\mathfrak{q} \cdot (\frac{1}{2}\mathrm{pure}(\boldsymbol{\omega}))$ and with
   `Quaternion.kinematicMatrix`.
2. **Darboux phase-space reindexing and linear Hamiltonian structure** (`Quaternion.darbouxEquiv`,
   `Quaternion.toDarbouxMatrix`): the coordinate permutation
   $(p_1, p_2, q_1, q_2) \leftrightarrow (e_0, e_2, e_1, e_3)$ under which
   $\mathbf{J}_2 \tilde{\mathbf{\Omega}}(\boldsymbol{\omega}) =
   \tilde{\mathbf{\Omega}}(\boldsymbol{\omega}) \mathbf{J}_2$,
   $\mathbf{F} = \frac{1}{2}\tilde{\mathbf{\Omega}}(\boldsymbol{\omega})$ is infinitesimally
   symplectic ($\mathbf{J}_2 \mathbf{F} + \mathbf{F}^T \mathbf{J}_2 = 0$) with symmetric
   Hamiltonian form $\mathbf{F} = \mathbf{J}_2^{-1}\mathbf{C}$ ($\mathbf{C}^T = \mathbf{C}$), and
   every Cayley-affine combination $a I_4 + b \mathbf{\Omega}(\boldsymbol{\omega})$ with
   $a^2 + b^2 \|\boldsymbol{\omega}\|^2 = 1$ lies in $\mathrm{O}(4)$ and Darboux-embeds into
   `Matrix.symplecticGroup (Fin 2) ℝ`.
3. **Canonical Darboux symplectic bilinear form** (`Quaternion.darbouxSympForm`): pullback of
   `canonicalSymplecticForm 2` to $\mathbb{R}^4$, skew-symmetry, nondegeneracy, invariance under
   matrices whose Darboux representation belongs to `Matrix.symplecticGroup (Fin 2) ℝ`, and
   Euclidean norm preservation (`Quaternion.orthogonal_mulVec_norm_eq`).
4. **Non-degenerate positive and negative witnesses**: concrete verification on
   $\boldsymbol{\omega} = (1, 2, -2)$ and sharpness counterexample showing failure of
   symplecticity and orthogonality when $a^2 + b^2 \|\boldsymbol{\omega}\|^2 \neq 1$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Quaternion.omegaMat`, `Quaternion.omegaNormSq`, `Quaternion.omegaNorm`,
  `Quaternion.unitOmegaMat`: the $4 \times 4$ skew-symmetric angular velocity matrix, Euclidean
  squared norm and norm on $\mathbb{R}^3$, and unit normalized angular velocity matrix.
* `Quaternion.omegaMat_transpose`, `Quaternion.omegaMat_sq`,
  `Quaternion.isUnit_det_one_sub_smul_omegaMat`: skew-symmetry, quadratic scalar identity, and
  unconditional invertibility of $I_4 - s \mathbf{\Omega}(\boldsymbol{\omega})$.
* `Quaternion.finFourLinearEquiv_omegaMat_mulVec`,
  `Quaternion.finFourLinearEquiv_half_omegaMat_mulVec`,
  `Quaternion.omegaMat_mulVec_eq_kinematicMatrix_mulVec`: equivalence between
  $\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}$, quaternion multiplication
  $\mathfrak{q}\,\mathrm{pure}(\boldsymbol{\omega})$, and `Quaternion.kinematicMatrix`.
* `Quaternion.darbouxEquiv`, `Quaternion.toDarbouxMatrix`,
  `Quaternion.toDarbouxMatrix_omegaMat_infinitesimal_symplectic`,
  `Quaternion.toDarbouxMatrix_omegaMat_hamiltonian_symm`,
  `Quaternion.toDarbouxMatrix_affine_omega_mem_symplecticGroup`: canonical Darboux reindexing,
  infinitesimal symplecticity, symmetric linear Hamiltonian factorization, and symplectic group
  membership on the Cayley circle $a^2 + b^2 \|\boldsymbol{\omega}\|^2 = 1$.
* `Quaternion.darbouxSympForm`, `Quaternion.darbouxSympForm_skew`,
  `Quaternion.darbouxSympForm_mulVec`, `Quaternion.darbouxSympForm_nondegenerate`,
  `Quaternion.orthogonal_mulVec_norm_eq`: induced canonical symplectic form, invariance,
  nondegeneracy, and orthogonal norm conservation.
* `Quaternion.witness_darboux_symplectic_omega`,
  `Quaternion.witness_nonunit_affine_omega_not_mem_symplecticGroup`: non-degenerate positive and
  negative witnesses.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Quaternion

/-! ### 1. Angular Velocity Skew-Symmetric Matrix and Norm -/

section OmegaMatrix

/-- The $4 \times 4$ skew-symmetric angular velocity matrix $\mathbf{\Omega}(\boldsymbol{\omega})$
for $\boldsymbol{\omega} = (\omega_0, \omega_1, \omega_2) \in \mathbb{R}^3$. -/
def omegaMat (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, -ω 0, -ω 1, -ω 2],
      ![ω 0, 0, ω 2, -ω 1],
      ![ω 1, -ω 2, 0, ω 0],
      ![ω 2, ω 1, -ω 0, 0]]

/-- Definitional unfolding of `omegaMat`. -/
theorem omegaMat_def (ω : Fin 3 → ℝ) :
    omegaMat ω =
      Matrix.of
        ![![0, -ω 0, -ω 1, -ω 2],
          ![ω 0, 0, ω 2, -ω 1],
          ![ω 1, -ω 2, 0, ω 0],
          ![ω 2, ω 1, -ω 0, 0]] := rfl

@[simp, grind =] theorem omegaMat_zero_zero (ω : Fin 3 → ℝ) : omegaMat ω 0 0 = 0 := rfl

@[simp, grind =] theorem omegaMat_zero_one (ω : Fin 3 → ℝ) : omegaMat ω 0 1 = -ω 0 := rfl

@[simp, grind =] theorem omegaMat_zero_two (ω : Fin 3 → ℝ) : omegaMat ω 0 2 = -ω 1 := rfl

@[simp, grind =] theorem omegaMat_zero_three (ω : Fin 3 → ℝ) : omegaMat ω 0 3 = -ω 2 := rfl

@[simp, grind =] theorem omegaMat_one_zero (ω : Fin 3 → ℝ) : omegaMat ω 1 0 = ω 0 := rfl

@[simp, grind =] theorem omegaMat_one_one (ω : Fin 3 → ℝ) : omegaMat ω 1 1 = 0 := rfl

@[simp, grind =] theorem omegaMat_one_two (ω : Fin 3 → ℝ) : omegaMat ω 1 2 = ω 2 := rfl

@[simp, grind =] theorem omegaMat_one_three (ω : Fin 3 → ℝ) : omegaMat ω 1 3 = -ω 1 := rfl

@[simp, grind =] theorem omegaMat_two_zero (ω : Fin 3 → ℝ) : omegaMat ω 2 0 = ω 1 := rfl

@[simp, grind =] theorem omegaMat_two_one (ω : Fin 3 → ℝ) : omegaMat ω 2 1 = -ω 2 := rfl

@[simp, grind =] theorem omegaMat_two_two (ω : Fin 3 → ℝ) : omegaMat ω 2 2 = 0 := rfl

@[simp, grind =] theorem omegaMat_two_three (ω : Fin 3 → ℝ) : omegaMat ω 2 3 = ω 0 := rfl

@[simp, grind =] theorem omegaMat_three_zero (ω : Fin 3 → ℝ) : omegaMat ω 3 0 = ω 2 := rfl

@[simp, grind =] theorem omegaMat_three_one (ω : Fin 3 → ℝ) : omegaMat ω 3 1 = ω 1 := rfl

@[simp, grind =] theorem omegaMat_three_two (ω : Fin 3 → ℝ) : omegaMat ω 3 2 = -ω 0 := rfl

@[simp, grind =] theorem omegaMat_three_three (ω : Fin 3 → ℝ) : omegaMat ω 3 3 = 0 := rfl

/-- Squared Euclidean norm $\|\boldsymbol{\omega}\|^2 = \omega_0^2 + \omega_1^2 + \omega_2^2$. -/
def omegaNormSq (ω : Fin 3 → ℝ) : ℝ :=
  ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2

/-- Definitional unfolding of `omegaNormSq`. -/
theorem omegaNormSq_def (ω : Fin 3 → ℝ) :
    omegaNormSq ω = ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 := rfl

/-- Euclidean norm $\|\boldsymbol{\omega}\| = \sqrt{\omega_0^2 + \omega_1^2 + \omega_2^2}$. -/
noncomputable def omegaNorm (ω : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (omegaNormSq ω)

/-- Definitional unfolding of `omegaNorm`. -/
theorem omegaNorm_def (ω : Fin 3 → ℝ) :
    omegaNorm ω = Real.sqrt (omegaNormSq ω) := rfl

/-- Normalized skew-symmetric matrix
$\hat{\mathbf{\Omega}}(\boldsymbol{\omega}) = \|\boldsymbol{\omega}\|^{-1}
\mathbf{\Omega}(\boldsymbol{\omega})$. -/
noncomputable def unitOmegaMat (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (omegaNorm ω)⁻¹ • omegaMat ω

/-- Definitional unfolding of `unitOmegaMat`. -/
theorem unitOmegaMat_def (ω : Fin 3 → ℝ) :
    unitOmegaMat ω = (omegaNorm ω)⁻¹ • omegaMat ω := rfl

/-- Nonnegativity of `omegaNormSq ω`. -/
theorem omegaNormSq_nonneg (ω : Fin 3 → ℝ) : 0 ≤ omegaNormSq ω := by
  rw [omegaNormSq_def]
  positivity

/-- The squared angular velocity norm equals the dot product `ω ⬝ᵥ ω`. -/
theorem omegaNormSq_eq_dotProduct (ω : Fin 3 → ℝ) : omegaNormSq ω = dotProduct ω ω := by
  rw [omegaNormSq_def, dotProduct, Fin.sum_univ_three]
  ring

@[simp, grind =] theorem omegaNormSq_zero : omegaNormSq 0 = 0 := by
  simp [omegaNormSq_def]

/-- Nonnegativity of `omegaNorm ω`. -/
theorem omegaNorm_nonneg (ω : Fin 3 → ℝ) : 0 ≤ omegaNorm ω :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem omegaNorm_zero : omegaNorm 0 = 0 := by
  simp [omegaNorm_def]

/-- Squaring `omegaNorm ω` recovers `omegaNormSq ω`. -/
@[simp, grind =] theorem omegaNorm_sq (ω : Fin 3 → ℝ) : omegaNorm ω ^ 2 = omegaNormSq ω :=
  Real.sq_sqrt (omegaNormSq_nonneg ω)

/-- Characterization `omegaNormSq ω = 0 ↔ ω = 0`. -/
theorem omegaNormSq_eq_zero_iff {ω : Fin 3 → ℝ} : omegaNormSq ω = 0 ↔ ω = 0 := by
  constructor
  · intro h
    rw [omegaNormSq_def] at h
    ext i
    fin_cases i
    · have : ω 0 ^ 2 ≤ 0 := by linarith [sq_nonneg (ω 1), sq_nonneg (ω 2)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    · have : ω 1 ^ 2 ≤ 0 := by linarith [sq_nonneg (ω 0), sq_nonneg (ω 2)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    · have : ω 2 ^ 2 ≤ 0 := by linarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  · rintro rfl
    exact omegaNormSq_zero

/-- Characterization `omegaNorm ω = 0 ↔ ω = 0`. -/
theorem omegaNorm_eq_zero_iff {ω : Fin 3 → ℝ} : omegaNorm ω = 0 ↔ ω = 0 := by
  rw [omegaNorm_def, Real.sqrt_eq_zero (omegaNormSq_nonneg ω), omegaNormSq_eq_zero_iff]

/-- Positivity `0 < omegaNorm ω ↔ ω ≠ 0`. -/
theorem omegaNorm_pos_iff {ω : Fin 3 → ℝ} : 0 < omegaNorm ω ↔ ω ≠ 0 := by
  rw [omegaNorm_def, Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right (omegaNormSq_nonneg ω),
    ne_comm, ne_eq, omegaNormSq_eq_zero_iff]

@[simp, grind =] theorem omegaMat_zero : omegaMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem omegaMat_neg (ω : Fin 3 → ℝ) : omegaMat (-ω) = -omegaMat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem omegaMat_add (ω₁ ω₂ : Fin 3 → ℝ) :
    omegaMat (ω₁ + ω₂) = omegaMat ω₁ + omegaMat ω₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] theorem omegaMat_smul (c : ℝ) (ω : Fin 3 → ℝ) :
    omegaMat (c • ω) = c • omegaMat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry $\mathbf{\Omega}(\boldsymbol{\omega})^T = -\mathbf{\Omega}(\boldsymbol{\omega})$.
-/
theorem omegaMat_transpose (ω : Fin 3 → ℝ) : (omegaMat ω)ᵀ = -omegaMat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Fundamental quadratic identity
$\mathbf{\Omega}(\boldsymbol{\omega})^2 = -\|\boldsymbol{\omega}\|^2 I_4$. -/
theorem omegaMat_sq (ω : Fin 3 → ℝ) :
    omegaMat ω ^ 2 = -(omegaNormSq ω) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four, omegaNormSq_def] <;>
    ring

/-- Skew-symmetry of the normalized angular velocity matrix. -/
theorem unitOmegaMat_transpose (ω : Fin 3 → ℝ) : (unitOmegaMat ω)ᵀ = -unitOmegaMat ω := by
  rw [unitOmegaMat_def, Matrix.transpose_smul, omegaMat_transpose, smul_neg]

/-- For nonzero $\boldsymbol{\omega}$, the normalized matrix satisfies
$\hat{\mathbf{\Omega}}(\boldsymbol{\omega})^2 = -I_4$. -/
theorem unitOmegaMat_sq {ω : Fin 3 → ℝ} (hω : ω ≠ 0) : unitOmegaMat ω ^ 2 = -1 := by
  have hnorm_ne : omegaNorm ω ≠ 0 := (omegaNorm_pos_iff.mpr hω).ne'
  rw [unitOmegaMat_def, smul_pow, omegaMat_sq, ← omegaNorm_sq, neg_smul, smul_neg, smul_smul,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_ne), one_smul]

/-- Unconditional invertibility of $I_4 - s \mathbf{\Omega}(\boldsymbol{\omega})$ for all
$s \in \mathbb{R}$ and $\boldsymbol{\omega} \in \mathbb{R}^3$. -/
theorem isUnit_det_one_sub_smul_omegaMat (s : ℝ) (ω : Fin 3 → ℝ) :
    IsUnit (1 - s • omegaMat ω).det := by
  have hden_pos : 0 < 1 + s ^ 2 * omegaNormSq ω := by
    have := omegaNormSq_nonneg ω
    positivity
  have hprod :
      (1 - s • omegaMat ω) *
        ((1 + s ^ 2 * omegaNormSq ω)⁻¹ • (1 + s • omegaMat ω)) = 1 := by
    rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, ← sq, omegaMat_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul]
    field_simp [hden_pos.ne']
    ring
  have hprod' :
      ((1 + s ^ 2 * omegaNormSq ω)⁻¹ • (1 + s • omegaMat ω)) *
        (1 - s • omegaMat ω) = 1 := by
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, ← sq, omegaMat_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul]
    field_simp [hden_pos.ne']
    ring
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨1 - s • omegaMat ω,
      (1 + s ^ 2 * omegaNormSq ω)⁻¹ • (1 + s • omegaMat ω), hprod, hprod'⟩, rfl⟩

/-- Identification of $\mathbf{\Omega}(\boldsymbol{\omega}) \mathfrak{q}$ with right
quaternion multiplication $\mathfrak{q} \cdot \mathrm{pure}(\boldsymbol{\omega})$ via the canonical
carriers `Quaternion.finFourLinearEquiv` and `Quaternion.pureOfVec`. -/
theorem finFourLinearEquiv_omegaMat_mulVec (ω : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    finFourLinearEquiv (omegaMat ω *ᵥ q) = finFourLinearEquiv q * pureOfVec ω := by
  rw [finFourLinearEquiv_apply, finFourLinearEquiv_apply, pureOfVec_def]
  ext <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Identification of the quaternion kinematics right-hand side
$\frac{1}{2}\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}$ with right multiplication
$\mathfrak{q} \cdot \bigl(\frac{1}{2}\mathrm{pure}(\boldsymbol{\omega})\bigr)$. -/
theorem finFourLinearEquiv_half_omegaMat_mulVec (ω : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    finFourLinearEquiv (((1 / 2 : ℝ) • omegaMat ω) *ᵥ q) =
      finFourLinearEquiv q * ((1 / 2 : ℝ) • pureOfVec ω) := by
  rw [Matrix.smul_mulVec, map_smul, finFourLinearEquiv_omegaMat_mulVec, Algebra.mul_smul_comm]

/-- Compatibility with `Quaternion.kinematicMatrix`:
$\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q} = W(\mathfrak{q})\boldsymbol{\omega}$. -/
theorem omegaMat_mulVec_eq_kinematicMatrix_mulVec (ω : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    omegaMat ω *ᵥ q = kinematicMatrix (finFourLinearEquiv q) *ᵥ ω := by
  apply finFourLinearEquiv.injective
  rw [finFourLinearEquiv_omegaMat_mulVec, finFourLinearEquiv_kinematicMatrix_mulVec]

/-- Every velocity vector $\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}$ is Euclidean
orthogonal to $\mathfrak{q}$. -/
theorem dotProduct_self_omegaMat_mulVec (ω : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    dotProduct q (omegaMat ω *ᵥ q) = 0 := by
  rw [omegaMat_mulVec_eq_kinematicMatrix_mulVec]
  simpa [dotProduct, Fin.sum_univ_four, add_assoc] using
    dotProduct_self_kinematicMatrix_mulVec (finFourLinearEquiv q) ω

/-- Norm preservation along continuous-time attitude kinematics
$\dot{\mathfrak{q}}(t) = \frac{1}{2}\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}(t)$. -/
theorem hasDerivAt_dotProduct_self_of_omegaMat {q : ℝ → Fin 4 → ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (((1 / 2 : ℝ) • omegaMat ω) *ᵥ q t) t) :
    HasDerivAt (fun s ↦ dotProduct (q s) (q s)) 0 t := by
  apply hasDerivAt_dotProduct_self_of_kinematics
  simpa only [Matrix.smul_mulVec, omegaMat_mulVec_eq_kinematicMatrix_mulVec] using hq

/-- Unconditional $\mathrm{SO}(3)$ matrix kinematics along
$\dot{\mathfrak{q}}(t) = \frac{1}{2}\mathbf{\Omega}(\boldsymbol{\omega})\mathfrak{q}(t)$. -/
theorem hasDerivAt_rotMatrix_of_omegaMat {q : ℝ → Fin 4 → ℝ} {ω : Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (((1 / 2 : ℝ) • omegaMat ω) *ᵥ q t) t) :
    HasDerivAt (fun s ↦ rotMatrix (finFourLinearEquiv (q s)))
      (rotMatrix (finFourLinearEquiv (q t)) * TauCeti.crossProductMatrix ℝ ω) t := by
  apply hasDerivAt_rotMatrix_of_kinematics
  simpa only [Matrix.smul_mulVec, omegaMat_mulVec_eq_kinematicMatrix_mulVec] using hq

end OmegaMatrix

/-! ### 2. Canonical Darboux Coordinates and Symplectic Embedding -/

section DarbouxSymplectic

/-- Canonical Darboux coordinate bijection
$(p_1, p_2, q_1, q_2) \leftrightarrow (e_0, e_2, e_1, e_3)$
identifying $\mathbb{R}^4$ with the $4$-dimensional symplectic phase space
$\mathbb{R}^{2 \oplus 2}$. -/
def darbouxEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | .inl 0 => 0
    | .inl 1 => 2
    | .inr 0 => 1
    | .inr 1 => 3
  invFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem darbouxEquiv_inl_zero : darbouxEquiv (.inl 0) = 0 := rfl

@[simp, grind =] theorem darbouxEquiv_inl_one : darbouxEquiv (.inl 1) = 2 := rfl

@[simp, grind =] theorem darbouxEquiv_inr_zero : darbouxEquiv (.inr 0) = 1 := rfl

@[simp, grind =] theorem darbouxEquiv_inr_one : darbouxEquiv (.inr 1) = 3 := rfl

@[simp, grind =] theorem darbouxEquiv_symm_zero : darbouxEquiv.symm 0 = .inl 0 := rfl

@[simp, grind =] theorem darbouxEquiv_symm_one : darbouxEquiv.symm 1 = .inr 0 := rfl

@[simp, grind =] theorem darbouxEquiv_symm_two : darbouxEquiv.symm 2 = .inl 1 := rfl

@[simp, grind =] theorem darbouxEquiv_symm_three : darbouxEquiv.symm 3 = .inr 1 := rfl

/-- Reindex a $4 \times 4$ matrix in quaternion coordinates $[e_0, e_1, e_2, e_3]^T$ into
canonical Darboux phase-space coordinates $[p_1, p_2, q_1, q_2]^T = [e_0, e_2, e_1, e_3]^T$. -/
def toDarbouxMatrix {α : Type*} (A : Matrix (Fin 4) (Fin 4) α) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) α :=
  A.submatrix darbouxEquiv darbouxEquiv

/-- Definitional unfolding of `toDarbouxMatrix`. -/
theorem toDarbouxMatrix_def {α : Type*} (A : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix A = A.submatrix darbouxEquiv darbouxEquiv := rfl

@[simp, grind =] theorem toDarbouxMatrix_apply {α : Type*} (A : Matrix (Fin 4) (Fin 4) α)
    (i j : Fin 2 ⊕ Fin 2) :
    toDarbouxMatrix A i j = A (darbouxEquiv i) (darbouxEquiv j) := rfl

@[simp, grind =] theorem toDarbouxMatrix_zero {α : Type*} [Zero α] :
    toDarbouxMatrix (0 : Matrix (Fin 4) (Fin 4) α) = 0 := rfl

@[simp, grind =] theorem toDarbouxMatrix_one {α : Type*} [Zero α] [One α] :
    toDarbouxMatrix (1 : Matrix (Fin 4) (Fin 4) α) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp, grind =] theorem toDarbouxMatrix_neg {α : Type*} [Neg α] (A : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix (-A) = -toDarbouxMatrix A := rfl

@[simp, grind =] theorem toDarbouxMatrix_add {α : Type*} [Add α]
    (A B : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix (A + B) = toDarbouxMatrix A + toDarbouxMatrix B := rfl

@[simp, grind =] theorem toDarbouxMatrix_sub {α : Type*} [Sub α]
    (A B : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix (A - B) = toDarbouxMatrix A - toDarbouxMatrix B := rfl

@[simp, grind =] theorem toDarbouxMatrix_smul {R α : Type*} [SMul R α] (c : R)
    (A : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix (c • A) = c • toDarbouxMatrix A := rfl

@[simp, grind =] theorem toDarbouxMatrix_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (A B : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix (A * B) = toDarbouxMatrix A * toDarbouxMatrix B := by
  ext i j
  simp only [toDarbouxMatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp darbouxEquiv fun k ↦ A (darbouxEquiv i) k * B k (darbouxEquiv j)).symm

@[simp, grind =] theorem toDarbouxMatrix_transpose {α : Type*} (A : Matrix (Fin 4) (Fin 4) α) :
    toDarbouxMatrix Aᵀ = (toDarbouxMatrix A)ᵀ := rfl

/-- Injectivity of Darboux matrix reindexing `toDarbouxMatrix`. -/
theorem toDarbouxMatrix_injective {α : Type*} :
    Function.Injective (toDarbouxMatrix : Matrix (Fin 4) (Fin 4) α → _) := by
  intro A B h
  ext i j
  have hij := congrArg (fun M ↦ M (darbouxEquiv.symm i) (darbouxEquiv.symm j)) h
  simpa only [toDarbouxMatrix_apply, Equiv.apply_symm_apply] using hij

/-- `toDarbouxMatrix` preserves determinants. -/
theorem toDarbouxMatrix_det {α : Type*} [CommRing α] (A : Matrix (Fin 4) (Fin 4) α) :
    (toDarbouxMatrix A).det = A.det :=
  Matrix.det_submatrix_equiv_self darbouxEquiv A

/-- `toDarbouxMatrix` preserves membership in the orthogonal group. -/
theorem toDarbouxMatrix_mem_orthogonalGroup_iff {G : Matrix (Fin 4) (Fin 4) ℝ} :
    toDarbouxMatrix G ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ ↔
      G ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff',
    ← toDarbouxMatrix_transpose, ← toDarbouxMatrix_mul, ← toDarbouxMatrix_one]
  exact toDarbouxMatrix_injective.eq_iff

/-- In Darboux coordinates, $\tilde{\mathbf{\Omega}}(\boldsymbol{\omega})$ commutes with the
canonical symplectic matrix `Matrix.J (Fin 2) ℝ`. -/
theorem J_mul_toDarbouxMatrix_omegaMat (ω : Fin 3 → ℝ) :
    Matrix.J (Fin 2) ℝ * toDarbouxMatrix (omegaMat ω) =
      toDarbouxMatrix (omegaMat ω) * Matrix.J (Fin 2) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The QKDE coefficient matrix $\frac{1}{2}\mathbf{\Omega}(\boldsymbol{\omega})$ is
infinitesimally symplectic with respect to `Matrix.J (Fin 2) ℝ`:
$J F + F^T J = 0$. -/
theorem toDarbouxMatrix_omegaMat_infinitesimal_symplectic (ω : Fin 3 → ℝ) :
    Matrix.J (Fin 2) ℝ * toDarbouxMatrix ((1 / 2 : ℝ) • omegaMat ω) +
      (toDarbouxMatrix ((1 / 2 : ℝ) • omegaMat ω))ᵀ * Matrix.J (Fin 2) ℝ = 0 := by
  rw [← toDarbouxMatrix_transpose, Matrix.transpose_smul, omegaMat_transpose, smul_neg,
    toDarbouxMatrix_neg, toDarbouxMatrix_smul, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul,
    J_mul_toDarbouxMatrix_omegaMat, add_neg_cancel]

/-- In Darboux coordinates, $F = \frac{1}{2}\tilde{\mathbf{\Omega}}(\boldsymbol{\omega})$ takes
the linear Hamiltonian form $F = J^{-1} C$ with symmetric matrix $C = J F$ ($C^T = C$). -/
theorem toDarbouxMatrix_omegaMat_hamiltonian_symm (ω : Fin 3 → ℝ) :
    let F := toDarbouxMatrix ((1 / 2 : ℝ) • omegaMat ω)
    let C := Matrix.J (Fin 2) ℝ * F
    Cᵀ = C ∧ F = (Matrix.J (Fin 2) ℝ)⁻¹ * C := by
  intro F C
  have hinf := toDarbouxMatrix_omegaMat_infinitesimal_symplectic ω
  have hFTJ : Fᵀ * Matrix.J (Fin 2) ℝ = -C :=
    eq_neg_of_add_eq_zero_right hinf
  have hC : Cᵀ = C := by
    calc
      Cᵀ = (Matrix.J (Fin 2) ℝ * F)ᵀ := rfl
      _ = Fᵀ * (Matrix.J (Fin 2) ℝ)ᵀ := Matrix.transpose_mul _ _
      _ = Fᵀ * -Matrix.J (Fin 2) ℝ := by rw [Matrix.J_transpose]
      _ = -(Fᵀ * Matrix.J (Fin 2) ℝ) := Matrix.mul_neg _ _
      _ = C := by rw [hFTJ, neg_neg]
  refine ⟨hC, ?_⟩
  dsimp [C]
  rw [← Matrix.mul_assoc, Matrix.J_inv, Matrix.neg_mul, Matrix.J_squared]
  simp

/-- Every affine combination $a I_4 + b \mathbf{\Omega}(\boldsymbol{\omega})$ with
$a^2 + b^2 \|\boldsymbol{\omega}\|^2 = 1$ lies in `Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem affine_omega_mem_orthogonalGroup (ω : Fin 3 → ℝ) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 * omegaNormSq ω = 1) :
    a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω ∈
      Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  calc
    (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω)ᵀ *
        (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω)
        = (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) - b • omegaMat ω) *
            (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω) := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
            Matrix.transpose_smul, omegaMat_transpose, smul_neg, sub_eq_add_neg]
    _ = a ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) - b ^ 2 • omegaMat ω ^ 2 := by
          rw [sub_mul, mul_add, mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
          rw [← sq a, ← sq b, ← sq (omegaMat ω), mul_comm b a]
          abel
    _ = (a ^ 2 + b ^ 2 * omegaNormSq ω) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [omegaMat_sq, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
    _ = 1 := by rw [hab, one_smul]

/-- Every affine combination $a I_4 + b \mathbf{\Omega}(\boldsymbol{\omega})$ with
$a^2 + b^2 \|\boldsymbol{\omega}\|^2 = 1$ lies in `Matrix.symplecticGroup (Fin 2) ℝ` in Darboux
coordinates. -/
theorem toDarbouxMatrix_affine_omega_mem_symplecticGroup (ω : Fin 3 → ℝ) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 * omegaNormSq ω = 1) :
    toDarbouxMatrix (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω) ∈
      Matrix.symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff']
  set M := toDarbouxMatrix (a • (1 : Matrix (Fin 4) (Fin 4) ℝ) + b • omegaMat ω)
  have hJM : Matrix.J (Fin 2) ℝ * M = M * Matrix.J (Fin 2) ℝ := by
    dsimp [M]
    simp only [toDarbouxMatrix_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, J_mul_toDarbouxMatrix_omegaMat]
  have hMTM : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2 ⊕ Fin 2) ℝ).mp
      (toDarbouxMatrix_mem_orthogonalGroup_iff.mpr
        (affine_omega_mem_orthogonalGroup ω hab))
  calc
    Mᵀ * Matrix.J (Fin 2) ℝ * M = Mᵀ * (Matrix.J (Fin 2) ℝ * M) := Matrix.mul_assoc _ _ _
    _ = Mᵀ * (M * Matrix.J (Fin 2) ℝ) := by rw [hJM]
    _ = (Mᵀ * M) * Matrix.J (Fin 2) ℝ := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.J (Fin 2) ℝ := by rw [hMTM, Matrix.one_mul]

/-- Canonical symplectic bilinear form on quaternion phase space $\mathbb{R}^4$, defined by pulling
back `canonicalSymplecticForm 2` along `darbouxEquiv`:
$\omega_J(u, v) = (u \circ \sigma)^T J (v \circ \sigma)$. -/
noncomputable def darbouxSympForm (u v : Fin 4 → ℝ) : ℝ :=
  canonicalSymplecticForm 2 (u ∘ darbouxEquiv) (v ∘ darbouxEquiv)

/-- Definitional unfolding of `darbouxSympForm` in terms of `canonicalSymplecticForm 2`. -/
theorem darbouxSympForm_def (u v : Fin 4 → ℝ) :
    darbouxSympForm u v =
      canonicalSymplecticForm 2 (u ∘ darbouxEquiv) (v ∘ darbouxEquiv) := rfl

/-- Explicit alias equating `darbouxSympForm` with `canonicalSymplecticForm 2`. -/
theorem darbouxSympForm_eq_canonicalSymplecticForm (u v : Fin 4 → ℝ) :
    darbouxSympForm u v =
      canonicalSymplecticForm 2 (u ∘ darbouxEquiv) (v ∘ darbouxEquiv) := rfl

/-- Evaluation formula $\omega_J(u, v) = (u \circ \sigma) \cdot (J_2 (v \circ \sigma))$. -/
@[simp, grind =] theorem darbouxSympForm_apply (u v : Fin 4 → ℝ) :
    darbouxSympForm u v =
      dotProduct (u ∘ darbouxEquiv) (Matrix.J (Fin 2) ℝ *ᵥ (v ∘ darbouxEquiv)) :=
  canonicalSymplecticForm_apply 2 (u ∘ darbouxEquiv) (v ∘ darbouxEquiv)

/-- Coordinate expansion of `darbouxSympForm u v` in quaternion coordinates
$(e_0, e_1, e_2, e_3)$. -/
theorem darbouxSympForm_eq_coords (u v : Fin 4 → ℝ) :
    darbouxSympForm u v = u 1 * v 0 + u 3 * v 2 - u 0 * v 1 - u 2 * v 3 := by
  rw [darbouxSympForm_apply]
  simp [Matrix.J, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

/-- Skew-symmetry `darbouxSympForm u v = -darbouxSympForm v u`. -/
theorem darbouxSympForm_skew (u v : Fin 4 → ℝ) :
    darbouxSympForm u v = -darbouxSympForm v u :=
  canonicalSymplecticForm_skew 2 (u ∘ darbouxEquiv) (v ∘ darbouxEquiv)

/-- Nondegeneracy of `darbouxSympForm`: if `darbouxSympForm u v = 0` for all `v`, then `u = 0`. -/
theorem darbouxSympForm_nondegenerate {u : Fin 4 → ℝ}
    (hu : ∀ v : Fin 4 → ℝ, darbouxSympForm u v = 0) : u = 0 := by
  ext i
  fin_cases i
  · have h := hu ![0, 1, 0, 0]
    rw [darbouxSympForm_eq_coords] at h
    norm_num at h
    exact h
  · have h := hu ![1, 0, 0, 0]
    rw [darbouxSympForm_eq_coords] at h
    norm_num at h
    exact h
  · have h := hu ![0, 0, 0, 1]
    rw [darbouxSympForm_eq_coords] at h
    norm_num at h
    exact h
  · have h := hu ![0, 0, 1, 0]
    rw [darbouxSympForm_eq_coords] at h
    norm_num at h
    exact h

/-- Every matrix whose Darboux representation belongs to `Matrix.symplecticGroup (Fin 2) ℝ`
preserves `darbouxSympForm`. -/
theorem darbouxSympForm_mulVec {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : toDarbouxMatrix G ∈ Matrix.symplecticGroup (Fin 2) ℝ) (u v : Fin 4 → ℝ) :
    darbouxSympForm (G *ᵥ u) (G *ᵥ v) = darbouxSympForm u v := by
  have hM : (toDarbouxMatrix G)ᵀ * Matrix.J (Fin 2) ℝ * toDarbouxMatrix G =
      Matrix.J (Fin 2) ℝ := (SymplecticGroup.mem_iff').mp hG
  have hmul (w : Fin 4 → ℝ) :
      (G *ᵥ w) ∘ darbouxEquiv = toDarbouxMatrix G *ᵥ (w ∘ darbouxEquiv) := by
    ext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, toDarbouxMatrix_apply]
    exact (Equiv.sum_comp darbouxEquiv fun k ↦ G (darbouxEquiv i) k * w k).symm
  simp only [darbouxSympForm_apply, hmul]
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

/-- Every Cayley-affine matrix $a I_4 + b \mathbf{\Omega}(\boldsymbol{\omega})$ with
$a^2 + b^2 \|\boldsymbol{\omega}\|^2 = 1$ preserves `darbouxSympForm`. -/
theorem darbouxSympForm_affine_omega_mulVec (ω : Fin 3 → ℝ) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 * omegaNormSq ω = 1) (u v : Fin 4 → ℝ) :
    darbouxSympForm ((a • 1 + b • omegaMat ω) *ᵥ u) ((a • 1 + b • omegaMat ω) *ᵥ v) =
      darbouxSympForm u v :=
  darbouxSympForm_mulVec (toDarbouxMatrix_affine_omega_mem_symplecticGroup ω hab) u v

/-- Every orthogonal matrix preserves the Euclidean dot product. -/
theorem orthogonal_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G ∈ Matrix.orthogonalGroup ι ℝ) (u v : ι → ℝ) :
    dotProduct (G *ᵥ u) (G *ᵥ v) = dotProduct u v := by
  have hGTG : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hG
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hGTG,
    Matrix.one_mulVec]

/-- Every orthogonal matrix preserves the Euclidean norm on `EuclideanSpace ℝ ι`. -/
theorem orthogonal_mulVec_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G ∈ Matrix.orthogonalGroup ι ℝ) (q : ι → ℝ) :
    ‖WithLp.toLp 2 (G *ᵥ q)‖ = ‖WithLp.toLp 2 q‖ := by
  have hsq : ‖WithLp.toLp 2 (G *ᵥ q)‖ ^ 2 = ‖WithLp.toLp 2 q‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simpa only [sq, dotProduct] using orthogonal_dotProduct_mulVec hG q q
  have h1 : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ q)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖WithLp.toLp 2 q‖ := norm_nonneg _
  nlinarith

end DarbouxSymplectic

/-! ### 3. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Non-degenerate positive witness on $\boldsymbol{\omega} = (1, 2, -2)$:
$\|\boldsymbol{\omega}\|^2 = 9$, $\|\boldsymbol{\omega}\| = 3$, the Cayley-affine matrix
$M = \frac{4}{5} I_4 + \frac{1}{5} \mathbf{\Omega}(\boldsymbol{\omega})$ is distinct from $I_4$,
orthogonal, and Darboux-symplectic, and it preserves a nonzero evaluation of `darbouxSympForm` as
well as the Hamiltonian symmetric factorization $F = J_2^{-1} C$. -/
theorem witness_darboux_symplectic_omega :
    let ω : Fin 3 → ℝ := ![1, 2, -2]
    let M : Matrix (Fin 4) (Fin 4) ℝ := (4 / 5 : ℝ) • 1 + (1 / 5 : ℝ) • omegaMat ω
    let F := toDarbouxMatrix ((1 / 2 : ℝ) • omegaMat ω)
    let C := Matrix.J (Fin 2) ℝ * F
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let v : Fin 4 → ℝ := ![0, 1, 0, 0]
    omegaMat ω ≠ 0 ∧
      omegaNorm ω = 3 ∧
      unitOmegaMat ω ^ 2 = -1 ∧
      Cᵀ = C ∧
      F = (Matrix.J (Fin 2) ℝ)⁻¹ * C ∧
      M ≠ 1 ∧
      M ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      toDarbouxMatrix M ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧
      darbouxSympForm u v ≠ 0 ∧
      darbouxSympForm (M *ᵥ u) (M *ᵥ v) = darbouxSympForm u v := by
  intro ω M F C u v
  have hω_ne : ω ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [ω] at h0
  have hnormSq : omegaNormSq ω = 9 := by
    rw [omegaNormSq_def]
    norm_num [ω]
  have hnorm : omegaNorm ω = 3 := by
    rw [omegaNorm_def, hnormSq, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hab : (4 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2 * omegaNormSq ω = 1 := by
    rw [hnormSq]
    norm_num
  have hham := toDarbouxMatrix_omegaMat_hamiltonian_symm ω
  refine ⟨?_, hnorm, unitOmegaMat_sq hω_ne, hham.1, hham.2, ?_,
    affine_omega_mem_orthogonalGroup ω hab,
    toDarbouxMatrix_affine_omega_mem_symplecticGroup ω hab, ?_,
    darbouxSympForm_affine_omega_mulVec ω hab u v⟩
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [ω] at h10
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [M, ω] at h10
  · rw [darbouxSympForm_eq_coords]
    norm_num [u, v]

/-- Sharpness (negative) witness: when $a^2 + b^2 \|\boldsymbol{\omega}\|^2 \neq 1$ (here
$\boldsymbol{\omega} = (1, 2, -2)$ and $a = b = 1$), the matrix
$I_4 + \mathbf{\Omega}(\boldsymbol{\omega})$ fails to be orthogonal and its Darboux form fails
to belong to `Matrix.symplecticGroup (Fin 2) ℝ` or preserve `darbouxSympForm`. -/
theorem witness_nonunit_affine_omega_not_mem_symplecticGroup :
    let ω : Fin 3 → ℝ := ![1, 2, -2]
    let M : Matrix (Fin 4) (Fin 4) ℝ := (1 : ℝ) • 1 + (1 : ℝ) • omegaMat ω
    let u : Fin 4 → ℝ := ![1, 0, 0, 0]
    let v : Fin 4 → ℝ := ![0, 1, 0, 0]
    M ∉ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      toDarbouxMatrix M ∉ Matrix.symplecticGroup (Fin 2) ℝ ∧
      darbouxSympForm (M *ᵥ u) (M *ᵥ v) ≠ darbouxSympForm u v := by
  intro ω M u v
  have hform : darbouxSympForm (M *ᵥ u) (M *ᵥ v) ≠ darbouxSympForm u v := by
    have h1 : darbouxSympForm u v = -1 := by
      rw [darbouxSympForm_eq_coords]
      norm_num [u, v]
    have h2 : darbouxSympForm (M *ᵥ u) (M *ᵥ v) = -10 := by
      rw [darbouxSympForm_eq_coords]
      simp [M, ω, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      norm_num [u, v]
    rw [h1, h2]
    norm_num
  refine ⟨?_, fun hsymp ↦ hform (darbouxSympForm_mulVec hsymp u v), hform⟩
  intro horth
  have h00 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp horth) 0) 0
  simp [M, ω, Matrix.mul_apply, Fin.sum_univ_four] at h00
  norm_num at h00

end Witnesses

end Quaternion
