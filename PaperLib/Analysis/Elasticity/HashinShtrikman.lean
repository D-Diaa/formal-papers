module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.GreenSymbol
public import PaperLib.Analysis.Elasticity.Orthotropic

/-!
# Isotropic Engineering Moduli, Plane-Stress Reduction, and Hashin–Shtrikman / Mori–Tanaka Bounds

1. **3D isotropic engineering moduli bijection**: `isotropicBulkModulus`,
   `youngModulusOfBulkShear`, `poissonRatioOfBulkShear`, Lamé/Walpole compatibility with
   `lameFirstParam`, `shearModulus`, and `hookeStress`, and thermodynamic bijections on
   `0 < E ∧ -1 < ν ∧ ν < 1 / 2` and `0 < κ ∧ 0 < μ`.
2. **Plane-stress stiffness and 3D Schur-complement reduction**: `planeVoigtVec`,
   `planeStressMatrix` (determinant and Sylvester `PosDef` criterion `0 < E ∧ -1 < ν ∧ ν < 1`),
   `embed3DStrain`, traction-free equilibrium, and 3D-to-2D quadratic energy minimization.
3. **General $d$-dimensional Voigt, Reuss, Hashin–Shtrikman, and Mori–Tanaka bounds**:
   `voigtBound`, `reussBound`, `walpoleBulkShift`, `shiftedHarmonicBound`, `hashinShtrikmanBulk`,
   `hashinShtrikmanShear`, `moriTanakaBulk`, `moriTanakaShear`, Mori–Tanaka = Hashin–Shtrikman
   coincidence (`2 ≤ d`), strict Reuss–HS⁻–HS⁺–Voigt chains, and porous bounds
   (`porousMoriTanakaBulk`, `porousMoriTanakaShear`) with closed forms and strict convexity.

## Main declarations

- `Elasticity.isotropicBulkModulus`, `Elasticity.youngModulusOfBulkShear`,
  `Elasticity.poissonRatioOfBulkShear`,
  `Elasticity.isotropicBulkModulus_pos_and_shearModulus_pos_iff`,
  `Elasticity.isotropicModuli_of_young_poisson`, `Elasticity.isotropicModuli_of_bulk_shear`.
- `Elasticity.planeVoigtVec`, `Elasticity.planeStressMatrix`,
  `Elasticity.posDef_planeStressMatrix_iff`, `Elasticity.embed3DStrain`,
  `Elasticity.planeStress_tractionFree_iff`, `Elasticity.hookeStoredEnergy_embed3DStrain_eq`,
  `Elasticity.hookeStoredEnergy_embed3DStrain_eq_min_iff`.
- `Elasticity.voigtBound`, `Elasticity.reussBound`, `Elasticity.walpoleBulkShift`,
  `Elasticity.shiftedHarmonicBound`, `Elasticity.hashinShtrikmanBulk`,
  `Elasticity.hashinShtrikmanShear`, `Elasticity.moriTanakaBulk`, `Elasticity.moriTanakaShear`,
  `Elasticity.moriTanakaBulk_eq_hashinShtrikmanBulk`,
  `Elasticity.moriTanakaShear_eq_hashinShtrikmanShear`,
  `Elasticity.hashinShtrikmanBulk_bounds_chain`, `Elasticity.hashinShtrikmanShear_bounds_chain`,
  `Elasticity.porousMoriTanakaBulk`, `Elasticity.porousMoriTanakaShear`,
  `Elasticity.strictConvexOn_porousMoriTanakaBulk`,
  `Elasticity.strictConvexOn_porousMoriTanakaShear`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Three-Dimensional Isotropic Engineering Moduli Bijection -/

section EngineeringModuli

/-- Three-dimensional isotropic bulk modulus $\kappa = E / (3 (1 - 2 \nu))$. -/
noncomputable def isotropicBulkModulus (E ν : ℝ) : ℝ := E / (3 * (1 - 2 * ν))

theorem isotropicBulkModulus_def (E ν : ℝ) :
    isotropicBulkModulus E ν = E / (3 * (1 - 2 * ν)) := by rfl

@[simp, grind =] theorem isotropicBulkModulus_zero_left (ν : ℝ) :
    isotropicBulkModulus 0 ν = 0 := by
  rw [isotropicBulkModulus_def, zero_div]

/-- Positivity of `isotropicBulkModulus E ν` when `0 < E` and `ν < 1 / 2`. -/
theorem isotropicBulkModulus_pos {E ν : ℝ} (hE : 0 < E) (hν : ν < 1 / 2) :
    0 < isotropicBulkModulus E ν := by
  rw [isotropicBulkModulus_def]; exact div_pos hE (by linarith)

/-- Lamé relation $\kappa(E, \nu) = \lambda(E, \nu) + \frac{2}{3} \mu_s(E, \nu)$. -/
theorem isotropicBulkModulus_eq_lameFirstParam_add {E ν : ℝ} (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) :
    isotropicBulkModulus E ν = lameFirstParam E ν + 2 / 3 * shearModulus E ν := by
  rw [isotropicBulkModulus_def, lameFirstParam_def, shearModulus_def]; field_simp; ring

/-- On symmetric `3 × 3` matrices, `isotropicElasticity` with `isotropicBulkModulus E ν` and
`shearModulus E ν` agrees with `hookeStress`. -/
theorem applyMatrix_isotropicElasticity_fin3 {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    applyMatrix (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν)) A =
      hookeStress (lameFirstParam E ν) (shearModulus E ν) A := by
  rw [isotropicElasticity_def, applyMatrix_isotropicTensor_of_isSymm _ _ hA, Fintype.card_fin,
    Nat.cast_ofNat, deviatoric_def, Fintype.card_fin, Nat.cast_ofNat,
    isotropicBulkModulus_eq_lameFirstParam_add h1 h2, hookeStress_def]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Young's modulus $E_{\mathrm{BS}}(\kappa, \mu) = 9 \kappa \mu / (3 \kappa + \mu)$. -/
noncomputable def youngModulusOfBulkShear (κ μ : ℝ) : ℝ := 9 * κ * μ / (3 * κ + μ)

theorem youngModulusOfBulkShear_def (κ μ : ℝ) :
    youngModulusOfBulkShear κ μ = 9 * κ * μ / (3 * κ + μ) := by rfl

@[simp, grind =] theorem youngModulusOfBulkShear_zero_left (μ : ℝ) :
    youngModulusOfBulkShear 0 μ = 0 := by rw [youngModulusOfBulkShear_def]; norm_num

@[simp, grind =] theorem youngModulusOfBulkShear_zero_right (κ : ℝ) :
    youngModulusOfBulkShear κ 0 = 0 := by rw [youngModulusOfBulkShear_def]; norm_num

/-- Poisson's ratio $\nu_{\mathrm{BS}}(\kappa, \mu) = (3 \kappa - 2 \mu) / (2 (3 \kappa + \mu))$. -/
noncomputable def poissonRatioOfBulkShear (κ μ : ℝ) : ℝ := (3 * κ - 2 * μ) / (2 * (3 * κ + μ))

theorem poissonRatioOfBulkShear_def (κ μ : ℝ) :
    poissonRatioOfBulkShear κ μ = (3 * κ - 2 * μ) / (2 * (3 * κ + μ)) := by rfl

/-- Thermodynamic stability equivalence between `(κ, μ) > 0` and `0 < E ∧ -1 < ν ∧ ν < 1 / 2`. -/
theorem isotropicBulkModulus_pos_and_shearModulus_pos_iff {E ν : ℝ} :
    0 < isotropicBulkModulus E ν ∧ 0 < shearModulus E ν ↔ 0 < E ∧ -1 < ν ∧ ν < 1 / 2 := by
  refine ⟨fun ⟨hκ, hμ⟩ ↦ ?_,
    fun ⟨hE, hν₁, hν₂⟩ ↦ ⟨isotropicBulkModulus_pos hE hν₂, shearModulus_pos hE hν₁⟩⟩
  rw [isotropicBulkModulus_def] at hκ; rw [shearModulus_def] at hμ
  rcases lt_trichotomy E 0 with hEneg | rfl | hEpos
  · have h1 : 3 * (1 - 2 * ν) < 0 := by
      by_contra hge; push Not at hge; linarith [div_nonpos_of_nonpos_of_nonneg hEneg.le hge]
    have h2 : 2 * (1 + ν) < 0 := by
      by_contra hge; push Not at hge; linarith [div_nonpos_of_nonpos_of_nonneg hEneg.le hge]
    linarith
  · simp at hκ
  · have h1 : 0 < 3 * (1 - 2 * ν) := by
      by_contra hle; push Not at hle; linarith [div_nonpos_of_nonneg_of_nonpos hEpos.le hle]
    have h2 : 0 < 2 * (1 + ν) := by
      by_contra hle; push Not at hle; linarith [div_nonpos_of_nonneg_of_nonpos hEpos.le hle]
    exact ⟨hEpos, by linarith, by linarith⟩

private lemma three_mul_isotropicBulkModulus_add_shearModulus {E ν : ℝ} (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) :
    3 * isotropicBulkModulus E ν + shearModulus E ν = 3 * E / (2 * (1 + ν) * (1 - 2 * ν)) := by
  rw [isotropicBulkModulus_def, shearModulus_def]; field_simp; ring

/-- Recovering Young's modulus from `isotropicBulkModulus E ν` and `shearModulus E ν`. -/
theorem youngModulusOfBulkShear_isotropicBulkModulus_shearModulus {E ν : ℝ} (h1 : 1 + ν ≠ 0)
    (h2 : 1 - 2 * ν ≠ 0) :
    youngModulusOfBulkShear (isotropicBulkModulus E ν) (shearModulus E ν) = E := by
  by_cases hE : E = 0
  · subst hE; simp
  · rw [youngModulusOfBulkShear_def, three_mul_isotropicBulkModulus_add_shearModulus h1 h2,
      isotropicBulkModulus_def, shearModulus_def]; field_simp; ring

/-- Recovering Poisson's ratio from `isotropicBulkModulus E ν` and `shearModulus E ν`. -/
theorem poissonRatioOfBulkShear_isotropicBulkModulus_shearModulus {E ν : ℝ} (hE : E ≠ 0)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    poissonRatioOfBulkShear (isotropicBulkModulus E ν) (shearModulus E ν) = ν := by
  rw [poissonRatioOfBulkShear_def, three_mul_isotropicBulkModulus_add_shearModulus h1 h2,
    isotropicBulkModulus_def, shearModulus_def]; field_simp; ring

/-- Forward thermodynamic stability and round-trip inversion on `0 < E ∧ -1 < ν ∧ ν < 1 / 2`. -/
theorem isotropicModuli_of_young_poisson {E ν : ℝ} (h : 0 < E ∧ -1 < ν ∧ ν < 1 / 2) :
    (0 < isotropicBulkModulus E ν ∧ 0 < shearModulus E ν) ∧
      youngModulusOfBulkShear (isotropicBulkModulus E ν) (shearModulus E ν) = E ∧
      poissonRatioOfBulkShear (isotropicBulkModulus E ν) (shearModulus E ν) = ν := by
  rcases h with ⟨hE, hν₁, hν₂⟩
  exact ⟨⟨isotropicBulkModulus_pos hE hν₂, shearModulus_pos hE hν₁⟩,
    youngModulusOfBulkShear_isotropicBulkModulus_shearModulus (by linarith) (by linarith),
    poissonRatioOfBulkShear_isotropicBulkModulus_shearModulus hE.ne' (by linarith) (by linarith)⟩

/-- Positivity of `youngModulusOfBulkShear κ μ` for `0 < κ` and `0 < μ`. -/
theorem youngModulusOfBulkShear_pos {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    0 < youngModulusOfBulkShear κ μ := by rw [youngModulusOfBulkShear_def]; positivity

/-- Lower bound `-1 < poissonRatioOfBulkShear κ μ` for `0 < κ` and `0 < μ`. -/
theorem neg_one_lt_poissonRatioOfBulkShear {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    -1 < poissonRatioOfBulkShear κ μ := by
  rw [poissonRatioOfBulkShear_def,
    lt_div_iff₀ (mul_pos (by norm_num) (add_pos (mul_pos (by norm_num) hκ) hμ))]; linarith

/-- Upper bound `poissonRatioOfBulkShear κ μ < 1 / 2` for `0 < κ` and `0 < μ`. -/
theorem poissonRatioOfBulkShear_lt_half {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    poissonRatioOfBulkShear κ μ < 1 / 2 := by
  rw [poissonRatioOfBulkShear_def,
    div_lt_iff₀ (mul_pos (by norm_num) (add_pos (mul_pos (by norm_num) hκ) hμ))]; linarith

/-- Recovering `κ` from `youngModulusOfBulkShear κ μ` and `poissonRatioOfBulkShear κ μ`. -/
theorem isotropicBulkModulus_youngModulusOfBulkShear {κ μ : ℝ} (hμ : μ ≠ 0)
    (hden : 3 * κ + μ ≠ 0) :
    isotropicBulkModulus (youngModulusOfBulkShear κ μ) (poissonRatioOfBulkShear κ μ) = κ := by
  rw [isotropicBulkModulus_def, youngModulusOfBulkShear_def, poissonRatioOfBulkShear_def]
  have h1 : 1 - 2 * ((3 * κ - 2 * μ) / (2 * (3 * κ + μ))) = 3 * μ / (3 * κ + μ) := by
    field_simp; ring
  rw [h1, div_eq_iff (mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero (by norm_num) hμ) hden))]
  ring

/-- Recovering `μ` from `youngModulusOfBulkShear κ μ` and `poissonRatioOfBulkShear κ μ`. -/
theorem shearModulus_youngModulusOfBulkShear {κ μ : ℝ} (hκ : κ ≠ 0) (hden : 3 * κ + μ ≠ 0) :
    shearModulus (youngModulusOfBulkShear κ μ) (poissonRatioOfBulkShear κ μ) = μ := by
  rw [shearModulus_def, youngModulusOfBulkShear_def, poissonRatioOfBulkShear_def]
  have h1 : 1 + (3 * κ - 2 * μ) / (2 * (3 * κ + μ)) = 9 * κ / (2 * (3 * κ + μ)) := by
    field_simp; ring
  have h2 : 2 * (9 * κ / (2 * (3 * κ + μ))) = 9 * κ / (3 * κ + μ) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  rw [h1, h2, div_eq_iff (div_ne_zero (mul_ne_zero (by norm_num) hκ) hden)]; ring

/-- Inverse thermodynamic stability and round-trip bijection on `0 < κ ∧ 0 < μ`. -/
theorem isotropicModuli_of_bulk_shear {κ μ : ℝ} (h : 0 < κ ∧ 0 < μ) :
    (0 < youngModulusOfBulkShear κ μ ∧ -1 < poissonRatioOfBulkShear κ μ ∧
        poissonRatioOfBulkShear κ μ < 1 / 2) ∧
      isotropicBulkModulus (youngModulusOfBulkShear κ μ) (poissonRatioOfBulkShear κ μ) = κ ∧
      shearModulus (youngModulusOfBulkShear κ μ) (poissonRatioOfBulkShear κ μ) = μ := by
  rcases h with ⟨hκ, hμ⟩
  exact ⟨⟨youngModulusOfBulkShear_pos hκ hμ, neg_one_lt_poissonRatioOfBulkShear hκ hμ,
      poissonRatioOfBulkShear_lt_half hκ hμ⟩,
    isotropicBulkModulus_youngModulusOfBulkShear hμ.ne' (by linarith),
    shearModulus_youngModulusOfBulkShear hκ.ne' (by linarith)⟩

end EngineeringModuli

/-! ### 2. Engineering Plane-Stress Stiffness and 3D Schur-Complement Variational Reduction -/

section PlaneStressReduction

/-- Engineering plane Voigt strain vector `![ε 0 0, ε 1 1, 2 * ε 0 1]`. -/
def planeVoigtVec (ε : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ := ![ε 0 0, ε 1 1, 2 * ε 0 1]

theorem planeVoigtVec_def (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeVoigtVec ε = ![ε 0 0, ε 1 1, 2 * ε 0 1] := by rfl

@[simp, grind =] theorem planeVoigtVec_apply_zero (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeVoigtVec ε 0 = ε 0 0 := by rfl

@[simp, grind =] theorem planeVoigtVec_apply_one (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeVoigtVec ε 1 = ε 1 1 := by rfl

@[simp, grind =] theorem planeVoigtVec_apply_two (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeVoigtVec ε 2 = 2 * ε 0 1 := by rfl

@[simp, grind =] theorem planeVoigtVec_zero : planeVoigtVec (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i; fin_cases i <;> simp

/-- Engineering `3 × 3` isotropic plane-stress stiffness matrix. -/
noncomputable def planeStressMatrix (E ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (E / (1 - ν ^ 2)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ν | 0, 2 => 0 | 1, 0 => ν | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => (1 - ν) / 2

theorem planeStressMatrix_def (E ν : ℝ) :
    planeStressMatrix E ν = (E / (1 - ν ^ 2)) • Matrix.of fun (i j : Fin 3) ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => ν | 0, 2 => 0 | 1, 0 => ν | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => (1 - ν) / 2 := by rfl

@[simp, grind =] theorem planeStressMatrix_00 (E ν : ℝ) :
    planeStressMatrix E ν 0 0 = E / (1 - ν ^ 2) := by simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_01 (E ν : ℝ) :
    planeStressMatrix E ν 0 1 = E / (1 - ν ^ 2) * ν := by simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_02 (E ν : ℝ) : planeStressMatrix E ν 0 2 = 0 := by
  simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_10 (E ν : ℝ) :
    planeStressMatrix E ν 1 0 = E / (1 - ν ^ 2) * ν := by simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_11 (E ν : ℝ) :
    planeStressMatrix E ν 1 1 = E / (1 - ν ^ 2) := by simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_12 (E ν : ℝ) : planeStressMatrix E ν 1 2 = 0 := by
  simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_20 (E ν : ℝ) : planeStressMatrix E ν 2 0 = 0 := by
  simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_21 (E ν : ℝ) : planeStressMatrix E ν 2 1 = 0 := by
  simp [planeStressMatrix_def]

@[simp, grind =] theorem planeStressMatrix_22 (E ν : ℝ) :
    planeStressMatrix E ν 2 2 = E / (1 - ν ^ 2) * ((1 - ν) / 2) := by simp [planeStressMatrix_def]

/-- Symmetry of the isotropic plane-stress stiffness matrix `planeStressMatrix E ν`. -/
theorem isSymm_planeStressMatrix (E ν : ℝ) : (planeStressMatrix E ν).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planeStressMatrix_def]

/-- Determinant `det (planeStressMatrix E ν) = E ^ 3 / (2 * (1 - ν) * (1 + ν) ^ 2)`. -/
theorem det_planeStressMatrix {E ν : ℝ} (hν : 1 - ν ^ 2 ≠ 0) :
    (planeStressMatrix E ν).det = E ^ 3 / (2 * (1 - ν) * (1 + ν) ^ 2) := by
  have h1 : 1 - ν ≠ 0 := fun h ↦ hν (by linear_combination (1 + ν) * h)
  have h2 : 1 + ν ≠ 0 := fun h ↦ hν (by linear_combination (1 - ν) * h)
  rw [Matrix.det_fin_three]
  simp only [planeStressMatrix_00, planeStressMatrix_01, planeStressMatrix_02, planeStressMatrix_10,
    planeStressMatrix_11, planeStressMatrix_12, planeStressMatrix_20, planeStressMatrix_21,
    planeStressMatrix_22, show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]; field_simp; ring

/-- Sylvester criterion: `(planeStressMatrix E ν).PosDef ↔ 0 < E ∧ -1 < ν ∧ ν < 1`. -/
theorem posDef_planeStressMatrix_iff {E ν : ℝ} :
    (planeStressMatrix E ν).PosDef ↔ 0 < E ∧ -1 < ν ∧ ν < 1 := by
  rw [posDef_iff_isSylvesterPosDef3, isSylvesterPosDef3_iff]
  constructor
  · rintro ⟨_, h1, h2, _⟩
    rw [planeStressMatrix_00] at h1
    rw [planeStressMatrix_00, planeStressMatrix_11, planeStressMatrix_01,
      planeStressMatrix_10] at h2
    have hden_ne : 1 - ν ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h1; exact lt_irrefl 0 h1
    have hE_ne : E ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at h1; exact lt_irrefl 0 h1
    have h2_eq : E / (1 - ν ^ 2) * (E / (1 - ν ^ 2)) -
        E / (1 - ν ^ 2) * ν * (E / (1 - ν ^ 2) * ν) = E ^ 2 / (1 - ν ^ 2) := by field_simp
    rw [h2_eq] at h2
    have hden_pos : 0 < 1 - ν ^ 2 := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonneg_of_nonpos (sq_pos_of_ne_zero hE_ne).le hle]
    have hE_pos : 0 < E := by have := mul_pos h1 hden_pos; rwa [div_mul_cancel₀ _ hden_ne] at this
    exact ⟨hE_pos, by nlinarith, by nlinarith⟩
  · rintro ⟨hE, hν₁, hν₂⟩
    have h1m : 0 < 1 - ν := by linarith
    have h1p : 0 < 1 + ν := by linarith
    have hden : 0 < 1 - ν ^ 2 := by nlinarith
    have hden_ne : 1 - ν ^ 2 ≠ 0 := hden.ne'
    refine ⟨isSymm_planeStressMatrix E ν, by rw [planeStressMatrix_00]; exact div_pos hE hden, ?_,
      by rw [det_planeStressMatrix hden_ne]; positivity⟩
    rw [planeStressMatrix_00, planeStressMatrix_11, planeStressMatrix_01, planeStressMatrix_10]
    have h2_eq : E / (1 - ν ^ 2) * (E / (1 - ν ^ 2)) -
        E / (1 - ν ^ 2) * ν * (E / (1 - ν ^ 2) * ν) = E ^ 2 / (1 - ν ^ 2) := by field_simp
    rw [h2_eq]; positivity

/-- Embeds in-plane strain `ε₂`, transverse shears `(γ₁₃, γ₂₃)`, and `ε₃₃` into `3 × 3` strain. -/
noncomputable def embed3DStrain (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => ε₂ 0 0 | 0, 1 => ε₂ 0 1 | 0, 2 => γ₁₃ / 2
    | 1, 0 => ε₂ 1 0 | 1, 1 => ε₂ 1 1 | 1, 2 => γ₂₃ / 2
    | 2, 0 => γ₁₃ / 2 | 2, 1 => γ₂₃ / 2 | 2, 2 => ε₃₃

theorem embed3DStrain_def (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃ = Matrix.of fun (i j : Fin 3) ↦ match i, j with
      | 0, 0 => ε₂ 0 0 | 0, 1 => ε₂ 0 1 | 0, 2 => γ₁₃ / 2
      | 1, 0 => ε₂ 1 0 | 1, 1 => ε₂ 1 1 | 1, 2 => γ₂₃ / 2
      | 2, 0 => γ₁₃ / 2 | 2, 1 => γ₂₃ / 2 | 2, 2 => ε₃₃ := by rfl

/-- `embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃` is symmetric whenever `ε₂` is symmetric. -/
theorem isSymm_embed3DStrain {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm)
    (γ₁₃ γ₂₃ ε₃₃ : ℝ) : (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [transpose_apply, embed3DStrain_def, Matrix.of_apply]
  · exact hε₂.apply 0 1
  · exact hε₂.apply 1 0

@[simp, grind =] theorem trace_embed3DStrain (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃).trace = ε₂ 0 0 + ε₂ 1 1 + ε₃₃ := by
  simp [Matrix.trace, Fin.sum_univ_three, embed3DStrain_def]

/-- Optimal plane-stress out-of-plane normal strain `-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1)`. -/
noncomputable def planeStressOutOfPlaneStrain (ν : ℝ) (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1)

theorem planeStressOutOfPlaneStrain_def (ν : ℝ) (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressOutOfPlaneStrain ν ε₂ = -(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1) := by rfl

/-- Traction-free equilibrium `σ 0 2 = 0 ∧ σ 1 2 = 0 ∧ σ 2 2 = 0` holds iff `γ₁₃ = γ₂₃ = 0` and
`ε₃₃ = -(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1)`. -/
theorem planeStress_tractionFree_iff {E ν : ℝ} (hE : 0 < E) (hν₁ : -1 < ν) (hν₂ : ν < 1 / 2)
    {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    (let σ := applyMatrix (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν))
        (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃);
      σ 0 2 = 0 ∧ σ 1 2 = 0 ∧ σ 2 2 = 0) ↔
      γ₁₃ = 0 ∧ γ₂₃ = 0 ∧ ε₃₃ = -(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1) := by
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - 2 * ν ≠ 0 := by linarith
  have h1m : 1 - ν ≠ 0 := by linarith
  have hμ : 0 < shearModulus E ν := shearModulus_pos hE hν₁
  dsimp only; rw [applyMatrix_isotropicElasticity_fin3 h1 h2 (isSymm_embed3DStrain hε₂ γ₁₃ γ₂₃ ε₃₃)]
  have h02 : hookeStress (lameFirstParam E ν) (shearModulus E ν)
      (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) 0 2 = shearModulus E ν * γ₁₃ := by
    rw [hookeStress_apply, embed3DStrain_def]
    simp only [Matrix.of_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), mul_zero]; ring
  have h12 : hookeStress (lameFirstParam E ν) (shearModulus E ν)
      (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) 1 2 = shearModulus E ν * γ₂₃ := by
    rw [hookeStress_apply, embed3DStrain_def]
    simp only [Matrix.of_apply, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero]; ring
  have h22 : hookeStress (lameFirstParam E ν) (shearModulus E ν)
      (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) 2 2 =
      E * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) * (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) := by
    rw [hookeStress_apply, trace_embed3DStrain]
    simp only [embed3DStrain_def, Matrix.of_apply, Matrix.one_apply_eq, mul_one,
      shearModulus_def, lameFirstParam_def]; field_simp; ring
  have hc : E * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) ≠ 0 :=
    (div_pos (mul_pos hE (by linarith)) (mul_pos (by linarith) (by linarith))).ne'
  rw [h02, h12, h22, mul_eq_zero_iff_left hμ.ne', mul_eq_zero_iff_left hμ.ne',
    mul_eq_zero_iff_left hc, sub_eq_zero]

/-- Exact 3D Schur-complement quadratic decomposition of Hooke stored energy on `embed3DStrain`. -/
theorem hookeStoredEnergy_embed3DStrain_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h1m : 1 - ν ≠ 0) {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν))
        (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) =
      (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
          ((planeStressMatrix E ν).mulVec (planeVoigtVec ε₂)) +
        (shearModulus E ν / 2) * (γ₁₃ ^ 2 + γ₂₃ ^ 2) +
        (E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν))) *
          (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) ^ 2 := by
  rw [hookeStoredEnergy_def, applyMatrix_isotropicElasticity_fin3 h1 h2
    (isSymm_embed3DStrain hε₂ γ₁₃ γ₂₃ ε₃₃), frobenius_inner_hookeStress_self,
    ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, trace_embed3DStrain]
  simp only [Fin.sum_univ_three, embed3DStrain_def, Matrix.of_apply, hε₂.apply 0 1, dotProduct,
    mulVec, planeVoigtVec_apply_zero, planeVoigtVec_apply_one, planeVoigtVec_apply_two,
    planeStressMatrix_00, planeStressMatrix_01, planeStressMatrix_02, planeStressMatrix_10,
    planeStressMatrix_11, planeStressMatrix_12, planeStressMatrix_20, planeStressMatrix_21,
    planeStressMatrix_22, shearModulus_def, lameFirstParam_def,
    show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]; field_simp; ring

/-- At `γ₁₃ = γ₂₃ = 0` and optimal `ε₃₃`, 3D stored energy equals the 2D plane-stress energy. -/
theorem hookeStoredEnergy_embed3DStrain_min_eq {E ν : ℝ} (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0)
    (h1m : 1 - ν ≠ 0) {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm) :
    hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν))
        (embed3DStrain ε₂ 0 0 (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) =
      (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
        ((planeStressMatrix E ν).mulVec (planeVoigtVec ε₂)) := by
  rw [hookeStoredEnergy_embed3DStrain_eq h1 h2 h1m hε₂]; ring

/-- Variational plane-stress lower bound for `0 < E`, `-1 < ν`, `ν < 1 / 2`. -/
theorem planeStress_le_hookeStoredEnergy_embed3DStrain {E ν : ℝ} (hE : 0 < E) (hν₁ : -1 < ν)
    (hν₂ : ν < 1 / 2) {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
        ((planeStressMatrix E ν).mulVec (planeVoigtVec ε₂)) ≤
      hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν))
        (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) := by
  rw [hookeStoredEnergy_embed3DStrain_eq (by linarith) (by linarith) (by linarith) hε₂]
  have hμ : 0 < shearModulus E ν := shearModulus_pos hE hν₁
  have hc : 0 < E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν)) :=
    div_pos (mul_pos hE (by linarith)) (mul_pos (by linarith) (by linarith))
  linarith [show 0 ≤ (shearModulus E ν / 2) * (γ₁₃ ^ 2 + γ₂₃ ^ 2) by positivity,
    show 0 ≤ (E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν))) *
      (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) ^ 2 by positivity]

/-- Unique minimizer characterization for the 3D-to-2D plane-stress Schur-complement reduction. -/
theorem hookeStoredEnergy_embed3DStrain_eq_min_iff {E ν : ℝ} (hE : 0 < E) (hν₁ : -1 < ν)
    (hν₂ : ν < 1 / 2) {ε₂ : Matrix (Fin 2) (Fin 2) ℝ} (hε₂ : ε₂.IsSymm) (γ₁₃ γ₂₃ ε₃₃ : ℝ) :
    hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus E ν) (shearModulus E ν))
        (embed3DStrain ε₂ γ₁₃ γ₂₃ ε₃₃) =
      (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
        ((planeStressMatrix E ν).mulVec (planeVoigtVec ε₂)) ↔
      γ₁₃ = 0 ∧ γ₂₃ = 0 ∧ ε₃₃ = -(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1) := by
  rw [hookeStoredEnergy_embed3DStrain_eq (by linarith) (by linarith) (by linarith) hε₂]
  have hμ : 0 < shearModulus E ν / 2 := half_pos (shearModulus_pos hE hν₁)
  have hc : 0 < E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν)) :=
    div_pos (mul_pos hE (by linarith)) (mul_pos (by linarith) (by linarith))
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; ring⟩
  have hnn1 : 0 ≤ (shearModulus E ν / 2) * (γ₁₃ ^ 2 + γ₂₃ ^ 2) := by positivity
  have hnn2 : 0 ≤ (E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν))) *
      (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) ^ 2 := by positivity
  have hz1 : γ₁₃ ^ 2 + γ₂₃ ^ 2 = 0 := (mul_eq_zero.mp (by linarith :
    (shearModulus E ν / 2) * (γ₁₃ ^ 2 + γ₂₃ ^ 2) = 0)).resolve_left hμ.ne'
  have hz2 : (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (E * (1 - ν) / (2 * (1 + ν) * (1 - 2 * ν))) *
      (ε₃₃ - (-(ν / (1 - ν)) * (ε₂ 0 0 + ε₂ 1 1))) ^ 2 = 0)).resolve_left hc.ne'
  exact ⟨sq_eq_zero_iff.mp (by nlinarith), sq_eq_zero_iff.mp (by nlinarith),
    sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)⟩

end PlaneStressReduction

/-! ### 3. General `d`-Dimensional Voigt, Reuss, Hashin–Shtrikman, and Mori–Tanaka Bounds -/

section HomogenizationBounds

/-- Two-phase Voigt arithmetic upper bound `c₁ * M₁ + c₂ * M₂`. -/
def voigtBound (c₁ c₂ M₁ M₂ : ℝ) : ℝ := c₁ * M₁ + c₂ * M₂

theorem voigtBound_def (c₁ c₂ M₁ M₂ : ℝ) : voigtBound c₁ c₂ M₁ M₂ = c₁ * M₁ + c₂ * M₂ := by rfl

/-- Two-phase Reuss harmonic lower bound `(c₁ / M₁ + c₂ / M₂)⁻¹`. -/
noncomputable def reussBound (c₁ c₂ M₁ M₂ : ℝ) : ℝ := (c₁ / M₁ + c₂ / M₂)⁻¹

theorem reussBound_def (c₁ c₂ M₁ M₂ : ℝ) : reussBound c₁ c₂ M₁ M₂ = (c₁ / M₁ + c₂ / M₂)⁻¹ := by rfl

/-- Rational form `M₁ * M₂ / (c₁ * M₂ + c₂ * M₁)` of `reussBound` when `M₁ ≠ 0` and `M₂ ≠ 0`. -/
theorem reussBound_eq_div {c₁ c₂ M₁ M₂ : ℝ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    reussBound c₁ c₂ M₁ M₂ = M₁ * M₂ / (c₁ * M₂ + c₂ * M₁) := by
  rw [reussBound_def, div_add_div _ _ hM₁ hM₂, inv_div, mul_comm M₁ c₂]

/-- Dimension-dependent Walpole bulk reference shift `2 * (d - 1) / d * μ₀`. -/
noncomputable def walpoleBulkShift (d : ℕ) (μ₀ : ℝ) : ℝ := 2 * ((d : ℝ) - 1) / (d : ℝ) * μ₀

theorem walpoleBulkShift_def (d : ℕ) (μ₀ : ℝ) :
    walpoleBulkShift d μ₀ = 2 * ((d : ℝ) - 1) / (d : ℝ) * μ₀ := by rfl

@[simp, grind =] theorem walpoleBulkShift_zero_right (d : ℕ) : walpoleBulkShift d 0 = 0 := by
  rw [walpoleBulkShift_def, mul_zero]

@[simp, grind =] theorem walpoleBulkShift_two (μ₀ : ℝ) : walpoleBulkShift 2 μ₀ = μ₀ := by
  rw [walpoleBulkShift_def]; norm_num

@[simp, grind =] theorem walpoleBulkShift_three (μ₀ : ℝ) : walpoleBulkShift 3 μ₀ = 4 / 3 * μ₀ := by
  rw [walpoleBulkShift_def]; norm_num

/-- Positivity of `walpoleBulkShift d μ₀` for `2 ≤ d` and `0 < μ₀`. -/
theorem walpoleBulkShift_pos {d : ℕ} (hd : 2 ≤ d) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    0 < walpoleBulkShift d μ₀ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [walpoleBulkShift_def]; exact mul_pos (div_pos (by linarith) (by linarith)) hμ₀

@[simp, grind =] theorem eshelbyTheta0_zero_right (d : ℕ) (κ₀ : ℝ) : eshelbyTheta0 d κ₀ 0 = 0 := by
  rw [eshelbyTheta0_def, zero_mul, zero_div]

@[simp, grind =] theorem eshelbyTheta0_two (κ₀ μ₀ : ℝ) :
    eshelbyTheta0 2 κ₀ μ₀ = κ₀ * μ₀ / (κ₀ + 2 * μ₀) := by
  rw [eshelbyTheta0_def]
  have hnum : μ₀ * ((2 : ℕ) ^ 2 * κ₀ + 2 * ((2 : ℕ) + 1) * ((2 : ℕ) - 2) * μ₀) =
      4 * (κ₀ * μ₀) := by push_cast; ring
  have hden : 2 * ((2 : ℕ) : ℝ) * (κ₀ + 2 * μ₀) = 4 * (κ₀ + 2 * μ₀) := by push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

@[simp, grind =] theorem eshelbyTheta0_three (κ₀ μ₀ : ℝ) :
    eshelbyTheta0 3 κ₀ μ₀ = μ₀ * (9 * κ₀ + 8 * μ₀) / (6 * (κ₀ + 2 * μ₀)) := by
  rw [eshelbyTheta0_def]; congr 1 <;> push_cast <;> ring

/-- Positivity of `eshelbyTheta0 d κ₀ μ₀` for `2 ≤ d`, `0 < κ₀`, `0 < μ₀`. -/
theorem eshelbyTheta0_pos {d : ℕ} (hd : 2 ≤ d) {κ₀ μ₀ : ℝ} (hκ₀ : 0 < κ₀) (hμ₀ : 0 < μ₀) :
    0 < eshelbyTheta0 d κ₀ μ₀ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnn : 0 ≤ 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2) * μ₀ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hμ₀.le
  rw [eshelbyTheta0_def]
  exact div_pos (mul_pos hμ₀ (by linarith [mul_pos (show (0 : ℝ) < (d : ℝ) ^ 2 by positivity) hκ₀]))
    (mul_pos (by linarith) (by linarith))

/-- Joint strict monotonicity of `eshelbyTheta0 d κ₀ μ₀` in `(κ₀, μ₀)` for `2 ≤ d`. -/
theorem eshelbyTheta0_lt_eshelbyTheta0 {d : ℕ} (hd : 2 ≤ d) {κ₁ κ₂ μ₁ μ₂ : ℝ}
    (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    eshelbyTheta0 d κ₂ μ₂ < eshelbyTheta0 d κ₁ μ₁ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hκ₁ : 0 < κ₁ := hκ₂.trans hκ
  have hμ₁ : 0 < μ₁ := hμ₂.trans hμ
  have hstep1 : eshelbyTheta0 d κ₂ μ₂ < eshelbyTheta0 d κ₁ μ₂ := by
    have hd_pos : 0 < (2 * (d : ℝ) * (κ₂ + 2 * μ₂)) * (2 * (d : ℝ) * (κ₁ + 2 * μ₂)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have hdiff : eshelbyTheta0 d κ₁ μ₂ - eshelbyTheta0 d κ₂ μ₂ =
        4 * (d : ℝ) * ((d : ℝ) + 2) * μ₂ ^ 2 * (κ₁ - κ₂) /
          ((2 * (d : ℝ) * (κ₂ + 2 * μ₂)) * (2 * (d : ℝ) * (κ₁ + 2 * μ₂))) := by
      rw [eshelbyTheta0_def, eshelbyTheta0_def, div_sub_div _ _
        (mul_pos (by linarith) (by linarith)).ne' (mul_pos (by linarith) (by linarith)).ne']
      congr 1 <;> ring
    have hnum : 0 < 4 * (d : ℝ) * ((d : ℝ) + 2) * μ₂ ^ 2 * (κ₁ - κ₂) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hμ₂)) (by linarith)
    linarith [div_pos hnum hd_pos]
  have hstep2 : eshelbyTheta0 d κ₁ μ₂ < eshelbyTheta0 d κ₁ μ₁ := by
    set B : ℝ := 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2)
    have hB : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
    have hd_pos : 0 < (2 * (d : ℝ) * (κ₁ + 2 * μ₂)) * (2 * (d : ℝ) * (κ₁ + 2 * μ₁)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have hdiff : eshelbyTheta0 d κ₁ μ₁ - eshelbyTheta0 d κ₁ μ₂ =
        2 * (d : ℝ) * (μ₁ - μ₂) * ((d : ℝ) ^ 2 * κ₁ ^ 2 + B * (κ₁ * (μ₁ + μ₂) + 2 * μ₁ * μ₂)) /
          ((2 * (d : ℝ) * (κ₁ + 2 * μ₂)) * (2 * (d : ℝ) * (κ₁ + 2 * μ₁))) := by
      rw [eshelbyTheta0_def, eshelbyTheta0_def, div_sub_div _ _
        (mul_pos (by linarith) (by linarith)).ne' (mul_pos (by linarith) (by linarith)).ne']
      dsimp only [B]; congr 1 <;> ring
    have hnum : 0 < 2 * (d : ℝ) * (μ₁ - μ₂) *
        ((d : ℝ) ^ 2 * κ₁ ^ 2 + B * (κ₁ * (μ₁ + μ₂) + 2 * μ₁ * μ₂)) :=
      mul_pos (mul_pos (by linarith) (by linarith))
        (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hB (by positivity)))
    linarith [div_pos hnum hd_pos]
  exact hstep1.trans hstep2

/-- Division-safe Walpole rational form of the shifted harmonic mean. -/
noncomputable def shiftedHarmonicBound (c₁ c₂ M₁ M₂ Mstar : ℝ) : ℝ :=
  voigtBound c₁ c₂ M₁ M₂ - c₁ * c₂ * (M₁ - M₂) ^ 2 / (c₂ * M₁ + c₁ * M₂ + Mstar)

theorem shiftedHarmonicBound_def (c₁ c₂ M₁ M₂ Mstar : ℝ) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar =
      voigtBound c₁ c₂ M₁ M₂ - c₁ * c₂ * (M₁ - M₂) ^ 2 / (c₂ * M₁ + c₁ * M₂ + Mstar) := by rfl

private lemma shiftedHarmonicBound_add_eq {c₁ c₂ M₁ M₂ Mstar : ℝ} (hc : c₁ + c₂ = 1)
    (hden : c₂ * M₁ + c₁ * M₂ + Mstar ≠ 0) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar + Mstar =
      (M₁ + Mstar) * (M₂ + Mstar) / (c₂ * M₁ + c₁ * M₂ + Mstar) := by
  have hlhs : shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar + Mstar =
      ((c₁ * M₁ + c₂ * M₂ + Mstar) * (c₂ * M₁ + c₁ * M₂ + Mstar) - c₁ * c₂ * (M₁ - M₂) ^ 2) /
        (c₂ * M₁ + c₁ * M₂ + Mstar) := by
    rw [shiftedHarmonicBound_def, voigtBound_def, sub_div, mul_div_cancel_right₀ _ hden]; ring
  rw [hlhs]; congr 1; have hc₂ : c₂ = 1 - c₁ := by linarith
  subst hc₂; ring

/-- Shifted-harmonic reciprocity for `(shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar + Mstar)⁻¹`. -/
theorem inv_shiftedHarmonicBound_add_eq {c₁ c₂ M₁ M₂ Mstar : ℝ} (hc : c₁ + c₂ = 1)
    (h1 : M₁ + Mstar ≠ 0) (h2 : M₂ + Mstar ≠ 0) (hden : c₂ * M₁ + c₁ * M₂ + Mstar ≠ 0) :
    (shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar + Mstar)⁻¹ =
      c₁ / (M₁ + Mstar) + c₂ / (M₂ + Mstar) := by
  rw [shiftedHarmonicBound_add_eq hc hden, inv_div, div_add_div _ _ h1 h2]
  congr 1; linear_combination -Mstar * hc

/-- Harmonic-shifted form `(c₁ / (M₁ + Mstar) + c₂ / (M₂ + Mstar))⁻¹ - Mstar`. -/
theorem shiftedHarmonicBound_eq_harmonic_sub {c₁ c₂ M₁ M₂ Mstar : ℝ} (hc : c₁ + c₂ = 1)
    (h1 : M₁ + Mstar ≠ 0) (h2 : M₂ + Mstar ≠ 0) (hden : c₂ * M₁ + c₁ * M₂ + Mstar ≠ 0) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar =
      (c₁ / (M₁ + Mstar) + c₂ / (M₂ + Mstar))⁻¹ - Mstar := by
  rw [← inv_shiftedHarmonicBound_add_eq hc h1 h2 hden, inv_inv, add_sub_cancel_right]

/-- At zero shift `Mstar = 0`, `shiftedHarmonicBound` reduces to `reussBound`. -/
theorem shiftedHarmonicBound_zero_eq_reussBound {c₁ c₂ M₁ M₂ : ℝ} (hc : c₁ + c₂ = 1)
    (h1 : M₁ ≠ 0) (h2 : M₂ ≠ 0) (hden : c₂ * M₁ + c₁ * M₂ ≠ 0) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ 0 = reussBound c₁ c₂ M₁ M₂ := by
  have h := shiftedHarmonicBound_eq_harmonic_sub (Mstar := 0) hc (by simpa only [add_zero] using h1)
    (by simpa only [add_zero] using h2) (by simpa only [add_zero] using hden)
  simpa only [add_zero, sub_zero, reussBound_def] using h

private lemma denom_shiftedHarmonicBound_pos {c₁ c₂ M₁ M₂ Mstar : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hMstar : -min M₁ M₂ < Mstar) :
    0 < c₂ * M₁ + c₁ * M₂ + Mstar := by
  have h1 : c₂ * min M₁ M₂ ≤ c₂ * M₁ := mul_le_mul_of_nonneg_left (min_le_left M₁ M₂) hc₂.le
  have h2 : c₁ * min M₁ M₂ ≤ c₁ * M₂ := mul_le_mul_of_nonneg_left (min_le_right M₁ M₂) hc₁.le
  have hsum : (c₂ + c₁) * min M₁ M₂ = min M₁ M₂ := by rw [add_comm, hc, one_mul]
  linarith

/-- Strict monotonicity of `shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar` for `Mstar > -min M₁ M₂`. -/
theorem shiftedHarmonicBound_strictMono {c₁ c₂ M₁ M₂ Mstar₁ Mstar₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hne : M₁ ≠ M₂)
    (h1 : -min M₁ M₂ < Mstar₁) (h12 : Mstar₁ < Mstar₂) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar₁ < shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar₂ := by
  have hd1 : 0 < c₂ * M₁ + c₁ * M₂ + Mstar₁ := denom_shiftedHarmonicBound_pos hc₁ hc₂ hc h1
  have hnum : 0 < c₁ * c₂ * (M₁ - M₂) ^ 2 :=
    mul_pos (mul_pos hc₁ hc₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rw [shiftedHarmonicBound_def, shiftedHarmonicBound_def]
  linarith [div_lt_div_of_pos_left hnum hd1 (by linarith :
    c₂ * M₁ + c₁ * M₂ + Mstar₁ < c₂ * M₁ + c₁ * M₂ + Mstar₂)]

/-- `StrictMonoOn` formulation of strict monotonicity on `Set.Ioi (-min M₁ M₂)`. -/
theorem strictMonoOn_shiftedHarmonicBound {c₁ c₂ M₁ M₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hne : M₁ ≠ M₂) :
    StrictMonoOn (shiftedHarmonicBound c₁ c₂ M₁ M₂) (Set.Ioi (-min M₁ M₂)) :=
  fun _ ha _ _ hab ↦ shiftedHarmonicBound_strictMono hc₁ hc₂ hc hne ha hab

/-- Strict Voigt upper bound `shiftedHarmonicBound < voigtBound` for `Mstar > -min M₁ M₂`. -/
theorem shiftedHarmonicBound_lt_voigtBound {c₁ c₂ M₁ M₂ Mstar : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hne : M₁ ≠ M₂) (hMstar : -min M₁ M₂ < Mstar) :
    shiftedHarmonicBound c₁ c₂ M₁ M₂ Mstar < voigtBound c₁ c₂ M₁ M₂ := by
  have hd : 0 < c₂ * M₁ + c₁ * M₂ + Mstar := denom_shiftedHarmonicBound_pos hc₁ hc₂ hc hMstar
  have hnum : 0 < c₁ * c₂ * (M₁ - M₂) ^ 2 :=
    mul_pos (mul_pos hc₁ hc₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rw [shiftedHarmonicBound_def]; linarith [div_pos hnum hd]

/-- `d`-dimensional Hashin–Shtrikman effective bulk modulus referenced to shear modulus `μ₀`. -/
noncomputable def hashinShtrikmanBulk (d : ℕ) (c₁ c₂ κ₁ κ₂ μ₀ : ℝ) : ℝ :=
  shiftedHarmonicBound c₁ c₂ κ₁ κ₂ (walpoleBulkShift d μ₀)

theorem hashinShtrikmanBulk_def (d : ℕ) (c₁ c₂ κ₁ κ₂ μ₀ : ℝ) :
    hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₀ =
      shiftedHarmonicBound c₁ c₂ κ₁ κ₂ (walpoleBulkShift d μ₀) := by rfl

/-- `d`-dimensional Hashin–Shtrikman effective shear modulus referenced to `(κ₀, μ₀)`. -/
noncomputable def hashinShtrikmanShear (d : ℕ) (c₁ c₂ μ₁ μ₂ κ₀ μ₀ : ℝ) : ℝ :=
  shiftedHarmonicBound c₁ c₂ μ₁ μ₂ (eshelbyTheta0 d κ₀ μ₀)

theorem hashinShtrikmanShear_def (d : ℕ) (c₁ c₂ μ₁ μ₂ κ₀ μ₀ : ℝ) :
    hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₀ μ₀ =
      shiftedHarmonicBound c₁ c₂ μ₁ μ₂ (eshelbyTheta0 d κ₀ μ₀) := by rfl

/-- `d`-dimensional spherical-inclusion Mori–Tanaka effective bulk modulus. -/
noncomputable def moriTanakaBulk (d : ℕ) (cₘ cᵢ κₘ κᵢ μₘ : ℝ) : ℝ :=
  κₘ + cᵢ * (κᵢ - κₘ) * κₘ / (κₘ + cₘ * eshelbySphereBulk d κₘ μₘ * (κᵢ - κₘ))

theorem moriTanakaBulk_def (d : ℕ) (cₘ cᵢ κₘ κᵢ μₘ : ℝ) :
    moriTanakaBulk d cₘ cᵢ κₘ κᵢ μₘ =
      κₘ + cᵢ * (κᵢ - κₘ) * κₘ / (κₘ + cₘ * eshelbySphereBulk d κₘ μₘ * (κᵢ - κₘ)) := by rfl

/-- `d`-dimensional spherical-inclusion Mori–Tanaka effective shear modulus. -/
noncomputable def moriTanakaShear (d : ℕ) (cₘ cᵢ κₘ μₘ μᵢ : ℝ) : ℝ :=
  μₘ + cᵢ * (μᵢ - μₘ) * μₘ / (μₘ + cₘ * eshelbySphereShear d κₘ μₘ * (μᵢ - μₘ))

theorem moriTanakaShear_def (d : ℕ) (cₘ cᵢ κₘ μₘ μᵢ : ℝ) :
    moriTanakaShear d cₘ cᵢ κₘ μₘ μᵢ =
      μₘ + cᵢ * (μᵢ - μₘ) * μₘ / (μₘ + cₘ * eshelbySphereShear d κₘ μₘ * (μᵢ - μₘ)) := by rfl

/-- `eshelbySphereBulk d κ₀ μ₀ = κ₀ / (κ₀ + walpoleBulkShift d μ₀)` for `d ≠ 0`. -/
theorem eshelbySphereBulk_eq_div_walpoleBulkShift {d : ℕ} (hd : d ≠ 0) (κ₀ μ₀ : ℝ) :
    eshelbySphereBulk d κ₀ μ₀ = κ₀ / (κ₀ + walpoleBulkShift d μ₀) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [eshelbySphereBulk_def, walpoleBulkShift_def]
  have hden : κ₀ + 2 * ((d : ℝ) - 1) / (d : ℝ) * μ₀ =
      ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀) / (d : ℝ) := by field_simp
  rw [hden, div_div_eq_mul_div, mul_comm κ₀ (d : ℝ)]

/-- `eshelbySphereShear d κ₀ μ₀ = μ₀ / (μ₀ + eshelbyTheta0 d κ₀ μ₀)` for `2 ≤ d`, `0 < κ₀, μ₀`. -/
theorem eshelbySphereShear_eq_div_eshelbyTheta0 {d : ℕ} (hd : 2 ≤ d) {κ₀ μ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hμ₀ : 0 < μ₀) :
    eshelbySphereShear d κ₀ μ₀ = μ₀ / (μ₀ + eshelbyTheta0 d κ₀ μ₀) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdR : (d : ℝ) ≠ 0 := by linarith
  have hsum : κ₀ + 2 * μ₀ ≠ 0 := by linarith
  have hμ_ne : μ₀ ≠ 0 := hμ₀.ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
  have hD : (d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀ ≠ 0 := by nlinarith
  rw [eshelbySphereShear_def, eshelbyTheta0_def]
  have hθ : μ₀ + μ₀ * ((d : ℝ) ^ 2 * κ₀ + 2 * ((d : ℝ) + 1) * ((d : ℝ) - 2) * μ₀) /
        (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) =
      μ₀ * ((d : ℝ) + 2) * ((d : ℝ) * κ₀ + 2 * ((d : ℝ) - 1) * μ₀) /
        (2 * (d : ℝ) * (κ₀ + 2 * μ₀)) := by field_simp; ring
  rw [hθ]; field_simp

private lemma moriTanaka_eq_shiftedHarmonic_aux {cₘ cᵢ Mₘ Mᵢ Mstar : ℝ} (hc : cₘ + cᵢ = 1)
    (hMₘ : Mₘ ≠ 0) (hsum : Mₘ + Mstar ≠ 0) (hden : cᵢ * Mₘ + cₘ * Mᵢ + Mstar ≠ 0) :
    Mₘ + cᵢ * (Mᵢ - Mₘ) * Mₘ / (Mₘ + cₘ * (Mₘ / (Mₘ + Mstar)) * (Mᵢ - Mₘ)) =
      shiftedHarmonicBound cₘ cᵢ Mₘ Mᵢ Mstar := by
  have hmt_den : Mₘ + cₘ * (Mₘ / (Mₘ + Mstar)) * (Mᵢ - Mₘ) =
      (cᵢ * Mₘ + cₘ * Mᵢ + Mstar) * Mₘ / (Mₘ + Mstar) := by
    have h1 : Mₘ + cₘ * (Mₘ / (Mₘ + Mstar)) * (Mᵢ - Mₘ) =
        (Mₘ * (Mₘ + Mstar) + cₘ * Mₘ * (Mᵢ - Mₘ)) / (Mₘ + Mstar) := by
      rw [add_div, mul_div_cancel_right₀ _ hsum]; ring
    rw [h1]; congr 1; linear_combination -Mₘ * Mₘ * hc
  have hlhs : Mₘ + cᵢ * (Mᵢ - Mₘ) * Mₘ / ((cᵢ * Mₘ + cₘ * Mᵢ + Mstar) * Mₘ / (Mₘ + Mstar)) =
      (Mₘ * (cᵢ * Mₘ + cₘ * Mᵢ + Mstar) + cᵢ * (Mᵢ - Mₘ) * (Mₘ + Mstar)) /
        (cᵢ * Mₘ + cₘ * Mᵢ + Mstar) := by
    rw [div_div_eq_mul_div, show cᵢ * (Mᵢ - Mₘ) * Mₘ * (Mₘ + Mstar) =
        (cᵢ * (Mᵢ - Mₘ) * (Mₘ + Mstar)) * Mₘ by ring,
      mul_div_mul_right _ _ hMₘ, add_div, mul_div_cancel_right₀ _ hden]
  have hrhs : shiftedHarmonicBound cₘ cᵢ Mₘ Mᵢ Mstar =
      ((cₘ * Mₘ + cᵢ * Mᵢ) * (cᵢ * Mₘ + cₘ * Mᵢ + Mstar) - cₘ * cᵢ * (Mₘ - Mᵢ) ^ 2) /
        (cᵢ * Mₘ + cₘ * Mᵢ + Mstar) := by
    rw [shiftedHarmonicBound_def, voigtBound_def, sub_div, mul_div_cancel_right₀ _ hden]
  rw [hmt_den, hlhs, hrhs]; congr 1; have hcᵢ : cᵢ = 1 - cₘ := by linarith
  subst hcᵢ; ring

/-- Mori–Tanaka = Hashin–Shtrikman bulk modulus coincidence for `2 ≤ d`, `0 ≤ cₘ, cᵢ`,
`cₘ + cᵢ = 1`, `0 < κₘ, μₘ`, and `0 ≤ κᵢ`. -/
theorem moriTanakaBulk_eq_hashinShtrikmanBulk {d : ℕ} (hd : 2 ≤ d) {cₘ cᵢ κₘ κᵢ μₘ : ℝ}
    (hcₘ : 0 ≤ cₘ) (hcᵢ : 0 ≤ cᵢ) (hc : cₘ + cᵢ = 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) (hκᵢ : 0 ≤ κᵢ) :
    moriTanakaBulk d cₘ cᵢ κₘ κᵢ μₘ = hashinShtrikmanBulk d cₘ cᵢ κₘ κᵢ μₘ := by
  have hW : 0 < walpoleBulkShift d μₘ := walpoleBulkShift_pos hd hμₘ
  have hden : 0 < cᵢ * κₘ + cₘ * κᵢ + walpoleBulkShift d μₘ :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hcᵢ hκₘ.le) (mul_nonneg hcₘ hκᵢ)) hW
  rw [moriTanakaBulk_def, hashinShtrikmanBulk_def,
    eshelbySphereBulk_eq_div_walpoleBulkShift (by omega)]
  exact moriTanaka_eq_shiftedHarmonic_aux hc hκₘ.ne' (by linarith) hden.ne'

/-- Mori–Tanaka = Hashin–Shtrikman shear modulus coincidence for `2 ≤ d`, `0 ≤ cₘ, cᵢ`,
`cₘ + cᵢ = 1`, `0 < κₘ, μₘ`, and `0 ≤ μᵢ`. -/
theorem moriTanakaShear_eq_hashinShtrikmanShear {d : ℕ} (hd : 2 ≤ d) {cₘ cᵢ κₘ μₘ μᵢ : ℝ}
    (hcₘ : 0 ≤ cₘ) (hcᵢ : 0 ≤ cᵢ) (hc : cₘ + cᵢ = 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) (hμᵢ : 0 ≤ μᵢ) :
    moriTanakaShear d cₘ cᵢ κₘ μₘ μᵢ = hashinShtrikmanShear d cₘ cᵢ μₘ μᵢ κₘ μₘ := by
  have hθ : 0 < eshelbyTheta0 d κₘ μₘ := eshelbyTheta0_pos hd hκₘ hμₘ
  have hden : 0 < cᵢ * μₘ + cₘ * μᵢ + eshelbyTheta0 d κₘ μₘ :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hcᵢ hμₘ.le) (mul_nonneg hcₘ hμᵢ)) hθ
  rw [moriTanakaShear_def, hashinShtrikmanShear_def,
    eshelbySphereShear_eq_div_eshelbyTheta0 hd hκₘ hμₘ]
  exact moriTanaka_eq_shiftedHarmonic_aux hc hμₘ.ne' (by linarith) hden.ne'

/-! #### Full Ordering Chains (`2 ≤ d`) -/

/-- Strict lower link `reussBound < hashinShtrikmanBulk` for `2 ≤ d`, `0 < κ₂ < κ₁`, `0 < μ₂`. -/
theorem reussBound_lt_hashinShtrikmanBulk {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁) (hμ₂ : 0 < μ₂) :
    reussBound c₁ c₂ κ₁ κ₂ < hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₂ := by
  have hκ₁ : 0 < κ₁ := hκ₂.trans hκ
  rw [← shiftedHarmonicBound_zero_eq_reussBound hc hκ₁.ne' hκ₂.ne' (by positivity),
    hashinShtrikmanBulk_def]
  exact shiftedHarmonicBound_strictMono hc₁ hc₂ hc hκ.ne'
    (by rw [min_eq_right hκ.le]; linarith) (walpoleBulkShift_pos hd hμ₂)

/-- Strict middle link between lower and upper Hashin–Shtrikman bulk bounds for `0 < μ₂ < μ₁`. -/
theorem hashinShtrikmanBulk_lt_hashinShtrikmanBulk {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₂ < hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₁ := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hW2 : 0 < walpoleBulkShift d μ₂ := walpoleBulkShift_pos hd hμ₂
  have hWlt : walpoleBulkShift d μ₂ < walpoleBulkShift d μ₁ := by
    rw [walpoleBulkShift_def, walpoleBulkShift_def]
    exact mul_lt_mul_of_pos_left hμ (div_pos (by linarith) (by linarith))
  rw [hashinShtrikmanBulk_def, hashinShtrikmanBulk_def]
  exact shiftedHarmonicBound_strictMono hc₁ hc₂ hc hκ.ne'
    (by rw [min_eq_right hκ.le]; linarith) hWlt

/-- Strict upper link `hashinShtrikmanBulk < voigtBound` for `2 ≤ d`, `0 < κ₂ < κ₁`, `0 < μ₁`. -/
theorem hashinShtrikmanBulk_lt_voigtBound {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₁ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁) (hμ₁ : 0 < μ₁) :
    hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₁ < voigtBound c₁ c₂ κ₁ κ₂ := by
  have hW1 : 0 < walpoleBulkShift d μ₁ := walpoleBulkShift_pos hd hμ₁
  rw [hashinShtrikmanBulk_def]
  exact shiftedHarmonicBound_lt_voigtBound hc₁ hc₂ hc hκ.ne' (by rw [min_eq_right hκ.le]; linarith)

/-- Complete strict Reuss–HS⁻–HS⁺–Voigt ordering chain for the `d`-dimensional bulk modulus. -/
theorem hashinShtrikmanBulk_bounds_chain {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    reussBound c₁ c₂ κ₁ κ₂ < hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₂ ∧
      hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₂ < hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₁ ∧
      hashinShtrikmanBulk d c₁ c₂ κ₁ κ₂ μ₁ < voigtBound c₁ c₂ κ₁ κ₂ :=
  ⟨reussBound_lt_hashinShtrikmanBulk hd hc₁ hc₂ hc hκ₂ hκ hμ₂,
    hashinShtrikmanBulk_lt_hashinShtrikmanBulk hd hc₁ hc₂ hc hκ₂ hκ hμ₂ hμ,
    hashinShtrikmanBulk_lt_voigtBound hd hc₁ hc₂ hc hκ₂ hκ (hμ₂.trans hμ)⟩

/-- Strict lower link `reussBound < hashinShtrikmanShear` for `2 ≤ d`, `0 < κ₂`, `0 < μ₂ < μ₁`. -/
theorem reussBound_lt_hashinShtrikmanShear {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₂ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    reussBound c₁ c₂ μ₁ μ₂ < hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₂ μ₂ := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans hμ
  rw [← shiftedHarmonicBound_zero_eq_reussBound hc hμ₁.ne' hμ₂.ne' (by positivity),
    hashinShtrikmanShear_def]
  exact shiftedHarmonicBound_strictMono hc₁ hc₂ hc hμ.ne'
    (by rw [min_eq_right hμ.le]; linarith) (eshelbyTheta0_pos hd hκ₂ hμ₂)

/-- Strict middle link between lower and upper Hashin–Shtrikman shear bounds. -/
theorem hashinShtrikmanShear_lt_hashinShtrikmanShear {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₂ μ₂ < hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₁ μ₁ := by
  have hθ2 : 0 < eshelbyTheta0 d κ₂ μ₂ := eshelbyTheta0_pos hd hκ₂ hμ₂
  rw [hashinShtrikmanShear_def, hashinShtrikmanShear_def]
  exact shiftedHarmonicBound_strictMono hc₁ hc₂ hc hμ.ne' (by rw [min_eq_right hμ.le]; linarith)
    (eshelbyTheta0_lt_eshelbyTheta0 hd hκ₂ hκ hμ₂ hμ)

/-- Strict upper link `hashinShtrikmanShear < voigtBound` for `2 ≤ d`, `0 < κ₁`, `0 < μ₂ < μ₁`. -/
theorem hashinShtrikmanShear_lt_voigtBound {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₁ : 0 < κ₁) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₁ μ₁ < voigtBound c₁ c₂ μ₁ μ₂ := by
  have hθ1 : 0 < eshelbyTheta0 d κ₁ μ₁ := eshelbyTheta0_pos hd hκ₁ (hμ₂.trans hμ)
  rw [hashinShtrikmanShear_def]
  exact shiftedHarmonicBound_lt_voigtBound hc₁ hc₂ hc hμ.ne' (by rw [min_eq_right hμ.le]; linarith)

/-- Complete strict Reuss–HS⁻–HS⁺–Voigt ordering chain for the `d`-dimensional shear modulus. -/
theorem hashinShtrikmanShear_bounds_chain {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ κ₁ κ₂ μ₁ μ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ + c₂ = 1) (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁)
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    reussBound c₁ c₂ μ₁ μ₂ < hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₂ μ₂ ∧
      hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₂ μ₂ < hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₁ μ₁ ∧
      hashinShtrikmanShear d c₁ c₂ μ₁ μ₂ κ₁ μ₁ < voigtBound c₁ c₂ μ₁ μ₂ :=
  ⟨reussBound_lt_hashinShtrikmanShear hd hc₁ hc₂ hc hκ₂ hμ₂ hμ,
    hashinShtrikmanShear_lt_hashinShtrikmanShear hd hc₁ hc₂ hc hκ₂ hκ hμ₂ hμ,
    hashinShtrikmanShear_lt_voigtBound hd hc₁ hc₂ hc (hκ₂.trans hκ) hμ₂ hμ⟩

/-! #### Porous / Void-Inclusion Specialization (`κᵢ = 0`, `μᵢ = 0`) -/

private lemma shiftedHarmonicBound_void_zero {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    shiftedHarmonicBound (1 - θ) θ M 0 0 = 0 := by
  rw [shiftedHarmonicBound_def, voigtBound_def]
  by_cases hM : M = 0
  · subst hM; simp
  · have hθ_ne : θ ≠ 0 := hθ.ne'; field_simp; ring

/-- Vanishing of the lower Hashin–Shtrikman bulk bound at void porosity `0 < θ`. -/
theorem hashinShtrikmanBulk_void_lower {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (κₘ : ℝ) :
    hashinShtrikmanBulk d (1 - θ) θ κₘ 0 0 = 0 := by
  rw [hashinShtrikmanBulk_def, walpoleBulkShift_zero_right]
  exact shiftedHarmonicBound_void_zero hθ κₘ

/-- Vanishing of the lower Hashin–Shtrikman shear bound at void porosity `0 < θ`. -/
theorem hashinShtrikmanShear_void_lower {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (μₘ : ℝ) :
    hashinShtrikmanShear d (1 - θ) θ μₘ 0 0 0 = 0 := by
  rw [hashinShtrikmanShear_def, eshelbyTheta0_zero_right]
  exact shiftedHarmonicBound_void_zero hθ μₘ

/-- Effective bulk modulus of a porous solid with spherical voids at porosity `θ`. -/
noncomputable def porousMoriTanakaBulk (d : ℕ) (θ κₘ μₘ : ℝ) : ℝ :=
  moriTanakaBulk d (1 - θ) θ κₘ 0 μₘ

theorem porousMoriTanakaBulk_def (d : ℕ) (θ κₘ μₘ : ℝ) :
    porousMoriTanakaBulk d θ κₘ μₘ = moriTanakaBulk d (1 - θ) θ κₘ 0 μₘ := by rfl

/-- Effective shear modulus of a porous solid with spherical voids at porosity `θ`. -/
noncomputable def porousMoriTanakaShear (d : ℕ) (θ κₘ μₘ : ℝ) : ℝ :=
  moriTanakaShear d (1 - θ) θ κₘ μₘ 0

theorem porousMoriTanakaShear_def (d : ℕ) (θ κₘ μₘ : ℝ) :
    porousMoriTanakaShear d θ κₘ μₘ = moriTanakaShear d (1 - θ) θ κₘ μₘ 0 := by rfl

@[simp, grind =] theorem porousMoriTanakaBulk_zero (d : ℕ) (κₘ μₘ : ℝ) :
    porousMoriTanakaBulk d 0 κₘ μₘ = κₘ := by
  rw [porousMoriTanakaBulk_def, moriTanakaBulk_def]; simp

@[simp, grind =] theorem porousMoriTanakaShear_zero (d : ℕ) (κₘ μₘ : ℝ) :
    porousMoriTanakaShear d 0 κₘ μₘ = μₘ := by
  rw [porousMoriTanakaShear_def, moriTanakaShear_def]; simp

private lemma porous_homographic_aux {θ M Mstar : ℝ} (hθ : 0 ≤ θ) (hM : 0 < M) (hMs : 0 < Mstar) :
    M + θ * (0 - M) * M / (M + (1 - θ) * (M / (M + Mstar)) * (0 - M)) =
      (1 - θ) * M / (1 + (M / Mstar) * θ) := by
  have hM_ne : M ≠ 0 := hM.ne'
  have hMs_ne : Mstar ≠ 0 := hMs.ne'
  have hsum : M + Mstar ≠ 0 := (add_pos hM hMs).ne'
  have hden : Mstar + θ * M ≠ 0 := (add_pos_of_pos_of_nonneg hMs (mul_nonneg hθ hM.le)).ne'
  have h1 : M + (1 - θ) * (M / (M + Mstar)) * (0 - M) = M * (Mstar + θ * M) / (M + Mstar) := by
    field_simp; ring
  have h2 : 1 + M / Mstar * θ = (Mstar + θ * M) / Mstar := by field_simp
  rw [h1, h2]; field_simp; ring

/-- Homographic form `(1 - θ) * κₘ / (1 + (κₘ / walpoleBulkShift d μₘ) * θ)` of
`porousMoriTanakaBulk`. -/
theorem porousMoriTanakaBulk_eq_homographic {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ : 0 ≤ θ) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaBulk d θ κₘ μₘ =
      (1 - θ) * κₘ / (1 + (κₘ / walpoleBulkShift d μₘ) * θ) := by
  rw [porousMoriTanakaBulk_def, moriTanakaBulk_def,
    eshelbySphereBulk_eq_div_walpoleBulkShift (by omega)]
  exact porous_homographic_aux hθ hκₘ (walpoleBulkShift_pos hd hμₘ)

/-- Homographic form `(1 - θ) * μₘ / (1 + (μₘ / eshelbyTheta0 d κₘ μₘ) * θ)` of
`porousMoriTanakaShear`. -/
theorem porousMoriTanakaShear_eq_homographic {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ : 0 ≤ θ) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaShear d θ κₘ μₘ =
      (1 - θ) * μₘ / (1 + (μₘ / eshelbyTheta0 d κₘ μₘ) * θ) := by
  rw [porousMoriTanakaShear_def, moriTanakaShear_def,
    eshelbySphereShear_eq_div_eshelbyTheta0 hd hκₘ hμₘ]
  exact porous_homographic_aux hθ hμₘ (eshelbyTheta0_pos hd hκₘ hμₘ)

/-- 3D closed form of `porousMoriTanakaBulk 3 θ κₘ μₘ` for `0 ≤ θ`, `0 < κₘ`, `0 < μₘ`. -/
theorem porousMoriTanakaBulk_three {θ κₘ μₘ : ℝ} (hθ : 0 ≤ θ) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaBulk 3 θ κₘ μₘ = 4 * (1 - θ) * κₘ * μₘ / (4 * μₘ + 3 * θ * κₘ) := by
  have hμ_ne : μₘ ≠ 0 := hμₘ.ne'
  have hden : 4 * μₘ + 3 * θ * κₘ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) hκₘ.le)).ne'
  have hden' : 1 + κₘ / (4 / 3 * μₘ) * θ ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hκₘ.le (by positivity)) hθ)).ne'
  rw [porousMoriTanakaBulk_eq_homographic (by decide) hθ hκₘ hμₘ, walpoleBulkShift_three]
  field_simp

/-- 3D closed form of `porousMoriTanakaShear 3 θ κₘ μₘ` for `0 ≤ θ`, `0 < κₘ`, `0 < μₘ`. -/
theorem porousMoriTanakaShear_three {θ κₘ μₘ : ℝ} (hθ : 0 ≤ θ) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaShear 3 θ κₘ μₘ =
      (1 - θ) * μₘ * (9 * κₘ + 8 * μₘ) / (9 * κₘ + 8 * μₘ + 6 * θ * (κₘ + 2 * μₘ)) := by
  have hμ_ne : μₘ ≠ 0 := hμₘ.ne'
  have h98 : 0 < 9 * κₘ + 8 * μₘ := by linarith
  have h98_ne : 9 * κₘ + 8 * μₘ ≠ 0 := h98.ne'
  have hs_ne : κₘ + 2 * μₘ ≠ 0 := by linarith
  have hden : 9 * κₘ + 8 * μₘ + 6 * θ * (κₘ + 2 * μₘ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg h98 (mul_nonneg (by linarith) (by linarith))).ne'
  have hθ0 : 0 < μₘ * (9 * κₘ + 8 * μₘ) / (6 * (κₘ + 2 * μₘ)) :=
    div_pos (mul_pos hμₘ h98) (by linarith)
  have hden' : 1 + μₘ / (μₘ * (9 * κₘ + 8 * μₘ) / (6 * (κₘ + 2 * μₘ))) * θ ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hμₘ.le hθ0.le) hθ)).ne'
  rw [porousMoriTanakaShear_eq_homographic (by decide) hθ hκₘ hμₘ, eshelbyTheta0_three]; field_simp

private lemma porousProfile_pos {θ M α : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hM : 0 < M) (hα : 0 < α) : 0 < (1 - θ) * M / (1 + α * θ) :=
  div_pos (mul_pos (by linarith) hM) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hα.le hθ₀))

private lemma porousProfile_lt_voigt {θ M α : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hM : 0 < M) (hα : 0 < α) : (1 - θ) * M / (1 + α * θ) < (1 - θ) * M :=
  div_lt_self (mul_pos (by linarith) hM) (by linarith [mul_pos hα hθ₀])

private lemma strictAntiOn_porousProfile {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    StrictAntiOn (fun θ ↦ (1 - θ) * M / (1 + α * θ)) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hu : 0 < 1 + α * x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hα.le hx.1)
  have hv : 0 < 1 + α * y := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hα.le hy.1)
  have hdiff : (1 - x) * M / (1 + α * x) - (1 - y) * M / (1 + α * y) =
      M * (1 + α) * (y - x) / ((1 + α * x) * (1 + α * y)) := by
    rw [div_sub_div _ _ hu.ne' hv.ne']; congr 1; ring
  have hpos : 0 < M * (1 + α) * (y - x) / ((1 + α * x) * (1 + α * y)) :=
    div_pos (mul_pos (mul_pos hM (by linarith)) (by linarith)) (mul_pos hu hv)
  linarith

private lemma strictConvexOn_porousProfile {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ico 0 1) (fun θ ↦ (1 - θ) * M / (1 + α * θ)) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hu : 0 < 1 + α * x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hα.le hx.1)
  have hv : 0 < 1 + α * y := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hα.le hy.1)
  have hw : 0 < 1 + α * (a * x + b * y) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hα.le (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)))
  have hdiff : a * ((1 - x) * M / (1 + α * x)) + b * ((1 - y) * M / (1 + α * y)) -
        (1 - (a * x + b * y)) * M / (1 + α * (a * x + b * y)) =
      M * α * (1 + α) * a * b * (x - y) ^ 2 /
        ((1 + α * x) * (1 + α * y) * (1 + α * (a * x + b * y))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hu.ne' hv.ne',
      div_sub_div _ _ (mul_ne_zero hu.ne' hv.ne') hw.ne']
    congr 1; have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  have hnum : 0 < M * α * (1 + α) * a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hM hα) (by linarith)) ha) hb)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  linarith [div_pos hnum (mul_pos (mul_pos hu hv) hw)]

/-- Positivity of `porousMoriTanakaBulk` on `[0, 1)` for `2 ≤ d`, `0 < κₘ`, `0 < μₘ`. -/
theorem porousMoriTanakaBulk_pos {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    0 < porousMoriTanakaBulk d θ κₘ μₘ := by
  rw [porousMoriTanakaBulk_eq_homographic hd hθ₀ hκₘ hμₘ]
  exact porousProfile_pos hθ₀ hθ₁ hκₘ (div_pos hκₘ (walpoleBulkShift_pos hd hμₘ))

/-- Positivity of `porousMoriTanakaShear` on `[0, 1)` for `2 ≤ d`, `0 < κₘ`, `0 < μₘ`. -/
theorem porousMoriTanakaShear_pos {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    0 < porousMoriTanakaShear d θ κₘ μₘ := by
  rw [porousMoriTanakaShear_eq_homographic hd hθ₀ hκₘ hμₘ]
  exact porousProfile_pos hθ₀ hθ₁ hμₘ (div_pos hμₘ (eshelbyTheta0_pos hd hκₘ hμₘ))

/-- Strict Voigt upper bound `porousMoriTanakaBulk < (1 - θ) * κₘ` on `(0, 1)` for `2 ≤ d`. -/
theorem porousMoriTanakaBulk_lt_voigt {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaBulk d θ κₘ μₘ < (1 - θ) * κₘ := by
  rw [porousMoriTanakaBulk_eq_homographic hd hθ₀.le hκₘ hμₘ]
  exact porousProfile_lt_voigt hθ₀ hθ₁ hκₘ (div_pos hκₘ (walpoleBulkShift_pos hd hμₘ))

/-- Strict Voigt upper bound `porousMoriTanakaShear < (1 - θ) * μₘ` on `(0, 1)` for `2 ≤ d`. -/
theorem porousMoriTanakaShear_lt_voigt {d : ℕ} (hd : 2 ≤ d) {θ κₘ μₘ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    porousMoriTanakaShear d θ κₘ μₘ < (1 - θ) * μₘ := by
  rw [porousMoriTanakaShear_eq_homographic hd hθ₀.le hκₘ hμₘ]
  exact porousProfile_lt_voigt hθ₀ hθ₁ hμₘ (div_pos hμₘ (eshelbyTheta0_pos hd hκₘ hμₘ))

/-- Strict decrease of `θ ↦ porousMoriTanakaBulk d θ κₘ μₘ` on `[0, 1)` for `2 ≤ d`. -/
theorem strictAntiOn_porousMoriTanakaBulk {d : ℕ} (hd : 2 ≤ d) {κₘ μₘ : ℝ}
    (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    StrictAntiOn (fun θ ↦ porousMoriTanakaBulk d θ κₘ μₘ) (Set.Ico 0 1) :=
  (strictAntiOn_porousProfile hκₘ (div_pos hκₘ (walpoleBulkShift_pos hd hμₘ))).congr
    fun _ hθ ↦ (porousMoriTanakaBulk_eq_homographic hd hθ.1 hκₘ hμₘ).symm

/-- Strict decrease of `θ ↦ porousMoriTanakaShear d θ κₘ μₘ` on `[0, 1)` for `2 ≤ d`. -/
theorem strictAntiOn_porousMoriTanakaShear {d : ℕ} (hd : 2 ≤ d) {κₘ μₘ : ℝ}
    (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    StrictAntiOn (fun θ ↦ porousMoriTanakaShear d θ κₘ μₘ) (Set.Ico 0 1) :=
  (strictAntiOn_porousProfile hμₘ (div_pos hμₘ (eshelbyTheta0_pos hd hκₘ hμₘ))).congr
    fun _ hθ ↦ (porousMoriTanakaShear_eq_homographic hd hθ.1 hκₘ hμₘ).symm

/-- Strict convexity of `θ ↦ porousMoriTanakaBulk d θ κₘ μₘ` on `[0, 1)` for `2 ≤ d`. -/
theorem strictConvexOn_porousMoriTanakaBulk {d : ℕ} (hd : 2 ≤ d) {κₘ μₘ : ℝ}
    (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    StrictConvexOn ℝ (Set.Ico 0 1) (fun θ ↦ porousMoriTanakaBulk d θ κₘ μₘ) :=
  (strictConvexOn_porousProfile hκₘ (div_pos hκₘ (walpoleBulkShift_pos hd hμₘ))).congr
    fun _ hθ ↦ (porousMoriTanakaBulk_eq_homographic hd hθ.1 hκₘ hμₘ).symm

/-- Strict convexity of `θ ↦ porousMoriTanakaShear d θ κₘ μₘ` on `[0, 1)` for `2 ≤ d`. -/
theorem strictConvexOn_porousMoriTanakaShear {d : ℕ} (hd : 2 ≤ d) {κₘ μₘ : ℝ}
    (hκₘ : 0 < κₘ) (hμₘ : 0 < μₘ) :
    StrictConvexOn ℝ (Set.Ico 0 1) (fun θ ↦ porousMoriTanakaShear d θ κₘ μₘ) :=
  (strictConvexOn_porousProfile hμₘ (div_pos hμₘ (eshelbyTheta0_pos hd hκₘ hμₘ))).congr
    fun _ hθ ↦ (porousMoriTanakaShear_eq_homographic hd hθ.1 hκₘ hμₘ).symm

end HomogenizationBounds

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Benchmark Witnesses on `Fin 3` -/

section BenchmarkWitnesses

/-- Concrete 3D plane-stress Schur-complement witness on `Matrix (Fin 3) (Fin 3) ℝ` at
`(E, ν) = (5 / 2, 1 / 4)` and non-diagonal symmetric biaxial-shear strain `[[2, 1], [1, -1]]`. -/
theorem planeStress_schur_witness_fin_three :
    ∃ (ε₂ : Matrix (Fin 2) (Fin 2) ℝ) (e3 : Matrix (Fin 3) (Fin 3) ℝ),
      ε₂.IsSymm ∧ e3.IsSymm ∧ e3 ≠ 0 ∧ (planeStressMatrix (5 / 2) (1 / 4)).PosDef ∧
        e3 = embed3DStrain ε₂ 0 0 (-(1 / 4 / (1 - 1 / 4)) * (ε₂ 0 0 + ε₂ 1 1)) ∧
        hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus (5 / 2) (1 / 4))
            (shearModulus (5 / 2) (1 / 4))) e3 =
          (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
            ((planeStressMatrix (5 / 2) (1 / 4)).mulVec (planeVoigtVec ε₂)) ∧
        0 < hookeStoredEnergy (isotropicElasticity (isotropicBulkModulus (5 / 2) (1 / 4))
            (shearModulus (5 / 2) (1 / 4))) e3 := by
  let ε₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦
    match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1
  have hε₂ : ε₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let e3 : Matrix (Fin 3) (Fin 3) ℝ :=
    embed3DStrain ε₂ 0 0 (-(1 / 4 / (1 - 1 / 4)) * (ε₂ 0 0 + ε₂ 1 1))
  have he3_ne : e3 ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; simp [e3, embed3DStrain_def, ε₂] at this
  have hpd : (planeStressMatrix (5 / 2) (1 / 4)).PosDef :=
    posDef_planeStressMatrix_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hmin := hookeStoredEnergy_embed3DStrain_min_eq (E := 5 / 2) (ν := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hε₂
  have hv_ne : planeVoigtVec ε₂ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [ε₂] at this
  have hpos_quad : 0 < (1 / 2 : ℝ) * dotProduct (planeVoigtVec ε₂)
      ((planeStressMatrix (5 / 2) (1 / 4)).mulVec (planeVoigtVec ε₂)) :=
    mul_pos (by norm_num) (hpd.dotProduct_mulVec_pos hv_ne)
  exact ⟨ε₂, e3, hε₂, isSymm_embed3DStrain hε₂ _ _ _, he3_ne, hpd, rfl, hmin, hmin ▸ hpos_quad⟩

/-- Sharpness witness separating 2D plane-stress positive definiteness (`-1 < ν < 1`) from 3D
thermodynamic bulk stability (`-1 < ν < 1 / 2`) on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem planeStress_posDef_not_bulk_pos_fin_three :
    (planeStressMatrix 1 (3 / 4)).PosDef ∧ isotropicBulkModulus 1 (3 / 4) < 0 ∧
      ¬ (planeStressMatrix 1 2).PosDef := by
  refine ⟨posDef_planeStressMatrix_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isotropicBulkModulus_def]; norm_num
  · rw [posDef_planeStressMatrix_iff]; norm_num

/-- Joint non-degenerate 3D composite witness (`d = 3`, `c₁ = c₂ = 1 / 2`, `(κ₁, μ₁) = (4, 3)`,
`(κ₂, μ₂) = (1, 1)`), verifying the strict Reuss–HS⁻–HS⁺–Voigt chains, Mori–Tanaka coincidence,
and porous strict convexity. -/
theorem hashinShtrikman_moriTanaka_witness_three :
    reussBound (1 / 2) (1 / 2) 4 1 < hashinShtrikmanBulk 3 (1 / 2) (1 / 2) 4 1 1 ∧
      hashinShtrikmanBulk 3 (1 / 2) (1 / 2) 4 1 1 <
        hashinShtrikmanBulk 3 (1 / 2) (1 / 2) 4 1 3 ∧
      hashinShtrikmanBulk 3 (1 / 2) (1 / 2) 4 1 3 < voigtBound (1 / 2) (1 / 2) 4 1 ∧
      moriTanakaBulk 3 (1 / 2) (1 / 2) 4 1 3 = hashinShtrikmanBulk 3 (1 / 2) (1 / 2) 4 1 3 ∧
      moriTanakaShear 3 (1 / 2) (1 / 2) 4 3 1 =
        hashinShtrikmanShear 3 (1 / 2) (1 / 2) 3 1 4 3 ∧
      StrictConvexOn ℝ (Set.Ico 0 1) (fun θ ↦ porousMoriTanakaBulk 3 θ 4 3) ∧
      StrictConvexOn ℝ (Set.Ico 0 1) (fun θ ↦ porousMoriTanakaShear 3 θ 4 3) := by
  have hchain := hashinShtrikmanBulk_bounds_chain (d := 3) (by decide)
    (c₁ := 1 / 2) (c₂ := 1 / 2) (κ₁ := 4) (κ₂ := 1) (μ₁ := 3) (μ₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨hchain.1, hchain.2.1, hchain.2.2,
    moriTanakaBulk_eq_hashinShtrikmanBulk (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    moriTanakaShear_eq_hashinShtrikmanShear (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    strictConvexOn_porousMoriTanakaBulk (by decide) (by norm_num) (by norm_num),
    strictConvexOn_porousMoriTanakaShear (by decide) (by norm_num) (by norm_num)⟩

end BenchmarkWitnesses

end Elasticity
