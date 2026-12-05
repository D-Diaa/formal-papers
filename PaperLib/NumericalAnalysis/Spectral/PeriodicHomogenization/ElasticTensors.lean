module

public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Hooke Elasticity Tensors, Voigt Correspondence, and Discrete Fields

Reusable infrastructure for two-dimensional periodic homogenization of linear elastic
composites, proved under standard Lean axioms:

1. **2D isotropic Hooke stiffness tensor (`PaperLib.NumericalAnalysis.hooke2D`)**: defined via
   Walpole projectors `Elasticity.isotropicTensor (2 * (lam + mu)) (2 * mu)` (equivalently
   `Elasticity.isotropicElasticity (lam + mu) mu` on `Fin 2`), with the exact Lamé component
   formula `lam * δ_ij * δ_kl + mu * (δ_ik * δ_jl + δ_il * δ_jk)`, minor and major symmetries,
   action `(lam * ε.trace) • 1 + (2 * mu) • Matrix.infinitesimalStrain ε`, Voigt–tensor
   correspondence with `Elasticity.orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu`,
   exact positive-definiteness criterion `0 < mu ∧ 0 < lam + mu`, and strict quadratic form
   positivity on nonzero symmetric `2 × 2` strain tensors.
2. **General 2D Voigt stiffness matrix (`PaperLib.NumericalAnalysis.voigtFromTensor2D`)**: maps any
   fourth-order tensor on `Fin 2` to its `3 × 3` Voigt matrix `[[C 0 0 0 0, C 0 0 1 1, C 0 0 0 1],
   [C 1 1 0 0, C 1 1 1 1, C 1 1 0 1], [C 0 1 0 0, C 0 1 1 1, C 0 1 0 1]]`, preserving symmetry
   under `HasMajorSymm`, satisfying `voigtStress2 (applyMatrix C ε) = voigtFromTensor2D C *ᵥ
   voigtStrain2 ε` under `HasMinorSymm` and `ε.IsSymm`, and recovering
   `orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu` on `hooke2D lam mu`.
3. **4-component zero-padded Voigt embedding (`PaperLib.NumericalAnalysis.voigtPad4`,
   `PaperLib.NumericalAnalysis.voigtPad4Complex`)**: embeds 3-component 2D Voigt vectors into
   `Fin 4` with trailing zero component (`![v 0, v 1, v 2, 0]`) while preserving Euclidean squared
   norms.
4. **Discrete 2D field norms and spatial averages (`PaperLib.NumericalAnalysis.fieldNormSq`,
   `PaperLib.NumericalAnalysis.fieldNormSqComplex`, `PaperLib.NumericalAnalysis.fieldMean`)**:
   Frobenius $L^2$ energy norms on `Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ` (and `ℂ`),
   spatial mean operator, linearity, mean-subtraction orthogonality, and `[Nontrivial]` concrete 2D
   elasticity witnesses.

## Main definitions

- `PaperLib.NumericalAnalysis.hooke2D`, `PaperLib.NumericalAnalysis.voigtPair2`,
  `PaperLib.NumericalAnalysis.voigtFromTensor2D`.
- `PaperLib.NumericalAnalysis.voigtPad4`, `PaperLib.NumericalAnalysis.voigtPad4Complex`.
- `PaperLib.NumericalAnalysis.fieldNormSq`, `PaperLib.NumericalAnalysis.fieldNormSqComplex`,
  `PaperLib.NumericalAnalysis.fieldMean`.

## Main results

- `PaperLib.NumericalAnalysis.hooke2D_apply`,
  `PaperLib.NumericalAnalysis.hooke2D_eq_isotropicElasticity`,
  `PaperLib.NumericalAnalysis.hasMinorSymm_hooke2D`,
  `PaperLib.NumericalAnalysis.hasMajorSymm_hooke2D`,
  `PaperLib.NumericalAnalysis.applyMatrix_hooke2D`,
  `PaperLib.NumericalAnalysis.applyMatrix_hooke2D_of_isSymm`,
  `PaperLib.NumericalAnalysis.posDef_hooke2D_voigt_iff`,
  `PaperLib.NumericalAnalysis.voigtStress2_applyMatrix_hooke2D`,
  `PaperLib.NumericalAnalysis.frobenius_inner_applyMatrix_hooke2D_pos`.
- `PaperLib.NumericalAnalysis.voigtFromTensor2D_isSymm`,
  `PaperLib.NumericalAnalysis.voigtStress2_applyMatrix_of_hasMinorSymm`,
  `PaperLib.NumericalAnalysis.voigtFromTensor2D_hooke2D`.
- `PaperLib.NumericalAnalysis.sum_sq_voigtPad4`,
  `PaperLib.NumericalAnalysis.sum_norm_sq_voigtPad4Complex`.
- `PaperLib.NumericalAnalysis.fieldMean_const`,
  `PaperLib.NumericalAnalysis.fieldMean_sub_fieldMean`,
  `PaperLib.NumericalAnalysis.fieldNormSq_add_const`.

## References

- H. Moulinec and P. Suquet, *A numerical method for computing the overall response of nonlinear
  composites with complex microstructure*, Comput. Methods Appl. Mech. Engrg. 157 (1998), 69–94,
  `doi:10.1016/s0045-7825(97)00218-1`.
- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer-Verlag, Berlin, 1994, `doi:10.1007/978-3-642-84659-5`.
- Z. Shen, *Periodic Homogenization of Elliptic Systems*, Birkhäuser, 2018,
  `doi:10.1007/978-3-319-91214-1`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Two-Dimensional Isotropic Hooke Fourth-Order Tensor -/

section Hooke2D

/-- Two-dimensional isotropic Hooke stiffness tensor with Lamé parameters `lam` and `mu`,
defined via Walpole projectors `Elasticity.isotropicTensor (2 * (lam + mu)) (2 * mu)`. -/
noncomputable def hooke2D (lam mu : ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  Elasticity.isotropicTensor (2 * (lam + mu)) (2 * mu)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.hooke2D`. -/
theorem hooke2D_def (lam mu : ℝ) :
    hooke2D lam mu = Elasticity.isotropicTensor (2 * (lam + mu)) (2 * mu) := by rfl

/-- `hooke2D lam mu` coincides with `Elasticity.isotropicElasticity (lam + mu) mu` on `Fin 2`
since the 2D bulk modulus is `κ = lam + mu`. -/
theorem hooke2D_eq_isotropicElasticity (lam mu : ℝ) :
    hooke2D lam mu = Elasticity.isotropicElasticity (lam + mu) mu := by
  simp [hooke2D_def, Elasticity.isotropicElasticity_def]

/-- Exact Lamé component formula for `hooke2D`:
`C_{ijkl} = lam * δ_{ij} δ_{kl} + mu * (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
@[simp, grind =]
theorem hooke2D_apply (lam mu : ℝ) (i j k l : Fin 2) :
    hooke2D lam mu i j k l =
      lam * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) k l) +
        mu * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j l +
          (1 : Matrix (Fin 2) (Fin 2) ℝ) i l * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) := by
  simp only [hooke2D_def, Elasticity.isotropicTensor_apply, Elasticity.deviatoricProjector_apply,
    Elasticity.symmIdentity_apply, Elasticity.sphericalProjector_apply, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

/-- `hooke2D lam mu` has minor symmetry in both index pairs. -/
theorem hasMinorSymm_hooke2D (lam mu : ℝ) : Elasticity.HasMinorSymm (hooke2D lam mu) :=
  Elasticity.hasMinorSymm_isotropicTensor _ _

/-- `hooke2D lam mu` has major symmetry `C_{klij} = C_{ijkl}`. -/
theorem hasMajorSymm_hooke2D (lam mu : ℝ) : Elasticity.HasMajorSymm (hooke2D lam mu) :=
  Elasticity.hasMajorSymm_isotropicTensor _ _

/-- Explicit double-contraction action of `hooke2D lam mu` on any `2 × 2` matrix `ε`:
`C : ε = (lam * tr ε) • 1 + (2 * mu) • infinitesimalStrain ε`. -/
theorem applyMatrix_hooke2D (lam mu : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    Elasticity.applyMatrix (hooke2D lam mu) ε =
      (lam * ε.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * mu) • Matrix.infinitesimalStrain ε := by
  rw [← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm (hasMinorSymm_hooke2D lam mu) ε,
    hooke2D_def, Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _
      (Matrix.isSymm_infinitesimalStrain ε),
    Elasticity.deviatoric_def, Matrix.trace_infinitesimalStrain]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Explicit action of `hooke2D lam mu` on a symmetric strain matrix `ε`:
`C : ε = (lam * tr ε) • 1 + (2 * mu) • ε`. -/
theorem applyMatrix_hooke2D_of_isSymm (lam mu : ℝ) {ε : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε.IsSymm) :
    Elasticity.applyMatrix (hooke2D lam mu) ε =
      (lam * ε.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • ε := by
  rw [applyMatrix_hooke2D, Matrix.infinitesimalStrain_eq_self_of_isSymm hε]

/-- Positive definiteness of the 2D isotropic Voigt stiffness matrix holds if and only if
`0 < mu` and `0 < lam + mu`. -/
theorem posDef_hooke2D_voigt_iff (lam mu : ℝ) :
    (Elasticity.orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu).PosDef ↔
      0 < mu ∧ 0 < lam + mu := by
  rw [Elasticity.posDef_orthotropicVoigt2D_iff]
  have hdet : (lam + 2 * mu) * (lam + 2 * mu) - lam ^ 2 = 4 * mu * (lam + mu) := by ring
  rw [hdet]
  constructor
  · rintro ⟨_, h4, hmu⟩
    have h4mu : 0 < 4 * mu := by positivity
    exact ⟨hmu, pos_of_mul_pos_right h4 h4mu.le⟩
  · rintro ⟨hmu, hk⟩
    exact ⟨by linarith, by positivity, hmu⟩

/-- Voigt–tensor correspondence for `hooke2D`: on any symmetric `2 × 2` strain `ε`,
`voigtStress2 (C : ε) = orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu *ᵥ
voigtStrain2 ε`. -/
theorem voigtStress2_applyMatrix_hooke2D (lam mu : ℝ) {ε : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε.IsSymm) :
    Elasticity.voigtStress2 (Elasticity.applyMatrix (hooke2D lam mu) ε) =
      Elasticity.orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu *ᵥ
        Elasticity.voigtStrain2 ε := by
  rw [applyMatrix_hooke2D_of_isSymm lam mu hε]
  ext i
  fin_cases i <;>
    simp [Elasticity.voigtStrain2_def, Elasticity.orthotropicVoigt2D_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.trace, Fin.sum_univ_two] <;>
    ring

/-- Strict positivity of the elastic energy quadratic form `⟪ε, hooke2D lam mu : ε⟫_ℝ` on nonzero
symmetric `2 × 2` strain tensors when `0 < mu` and `0 < lam + mu`. -/
theorem frobenius_inner_applyMatrix_hooke2D_pos {lam mu : ℝ} (hmu : 0 < mu) (hk : 0 < lam + mu)
    {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) (hne : ε ≠ 0) :
    0 < ⟪ε, Elasticity.applyMatrix (hooke2D lam mu) ε⟫_ℝ := by
  have hvne : Elasticity.voigtStrain2 ε ≠ 0 := by
    intro h0
    apply hne
    rw [← Elasticity.ofVoigtStrain2_voigtStrain2 hε, h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsymm : (Elasticity.applyMatrix (hooke2D lam mu) ε).IsSymm :=
    Elasticity.isSymm_applyMatrix_of_hasMinorSymm (hasMinorSymm_hooke2D lam mu) ε
  have hinner : ⟪ε, Elasticity.applyMatrix (hooke2D lam mu) ε⟫_ℝ =
      dotProduct (Elasticity.voigtStrain2 ε)
        (Elasticity.orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu *ᵥ
          Elasticity.voigtStrain2 ε) := by
    rw [real_inner_comm, Matrix.frobenius_real_inner_eq_sum_mul,
      Elasticity.frobenius_inner_eq_voigt2_dotProduct hsymm hε,
      voigtStress2_applyMatrix_hooke2D lam mu hε, dotProduct_comm]
  have hpd := (posDef_hooke2D_voigt_iff lam mu).mpr ⟨hmu, hk⟩
  rw [hinner]
  simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hvne

end Hooke2D

/-! ### 2. General 2D Voigt Stiffness Matrix Extraction -/

section GeneralVoigt2D

/-- Canonical 2D Voigt pair indexing `(0, 0), (1, 1), (0, 1)` on `Fin 3`. -/
def voigtPair2 (a : Fin 3) : Fin 2 × Fin 2 :=
  match a with
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)

theorem voigtPair2_zero : voigtPair2 0 = (0, 0) := by rfl

theorem voigtPair2_one : voigtPair2 1 = (1, 1) := by rfl

theorem voigtPair2_two : voigtPair2 2 = (0, 1) := by rfl

/-- Extracts the `3 × 3` Voigt matrix of a fourth-order tensor `C : FourthOrderTensor (Fin 2)`
using the symmetric index ordering `(0, 0), (1, 1), (0, 1)`. -/
def voigtFromTensor2D (C : Elasticity.FourthOrderTensor (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ C (voigtPair2 a).1 (voigtPair2 a).2 (voigtPair2 b).1 (voigtPair2 b).2

/-- Definitional expansion of `PaperLib.NumericalAnalysis.voigtFromTensor2D`. -/
theorem voigtFromTensor2D_def (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C =
      Matrix.of fun a b ↦
        C (voigtPair2 a).1 (voigtPair2 a).2 (voigtPair2 b).1 (voigtPair2 b).2 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_00 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 0 0 = C 0 0 0 0 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_01 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 0 1 = C 0 0 1 1 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_02 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 0 2 = C 0 0 0 1 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_10 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 1 0 = C 1 1 0 0 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_11 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 1 1 = C 1 1 1 1 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_12 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 1 2 = C 1 1 0 1 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_20 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 2 0 = C 0 1 0 0 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_21 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 2 1 = C 0 1 1 1 := by rfl

@[simp, grind =] theorem voigtFromTensor2D_apply_22 (C : Elasticity.FourthOrderTensor (Fin 2)) :
    voigtFromTensor2D C 2 2 = C 0 1 0 1 := by rfl

/-- Major symmetry of `C` implies symmetry of `voigtFromTensor2D C`. -/
theorem voigtFromTensor2D_isSymm {C : Elasticity.FourthOrderTensor (Fin 2)}
    (hC : Elasticity.HasMajorSymm C) : (voigtFromTensor2D C).IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.transpose_apply, voigtFromTensor2D_def, Matrix.of_apply] <;>
    exact Elasticity.hasMajorSymm_iff.mp hC _ _ _ _

/-- General Voigt–tensor action correspondence: for any minor-symmetric fourth-order tensor `C`
on `Fin 2` and symmetric strain matrix `ε`,
`voigtStress2 (applyMatrix C ε) = voigtFromTensor2D C *ᵥ voigtStrain2 ε`. -/
theorem voigtStress2_applyMatrix_of_hasMinorSymm {C : Elasticity.FourthOrderTensor (Fin 2)}
    (hC : Elasticity.HasMinorSymm C) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    Elasticity.voigtStress2 (Elasticity.applyMatrix C ε) =
      voigtFromTensor2D C *ᵥ Elasticity.voigtStrain2 ε := by
  have h10 : ε 1 0 = ε 0 1 := hε.apply 0 1
  ext a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, Elasticity.voigtStress2_zero_apply,
      Elasticity.applyMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      voigtFromTensor2D_apply_00, voigtFromTensor2D_apply_01, voigtFromTensor2D_apply_02,
      Elasticity.voigtStrain2_zero_apply, Elasticity.voigtStrain2_one_apply,
      Elasticity.voigtStrain2_two_apply]
    rw [(Elasticity.hasMinorSymm_iff.mp hC 0 0 0 1).2, h10]; ring
  · simp only [Fin.mk_one, Fin.isValue, Elasticity.voigtStress2_one_apply,
      Elasticity.applyMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      voigtFromTensor2D_apply_10, voigtFromTensor2D_apply_11, voigtFromTensor2D_apply_12,
      Elasticity.voigtStrain2_zero_apply, Elasticity.voigtStrain2_one_apply,
      Elasticity.voigtStrain2_two_apply]
    rw [(Elasticity.hasMinorSymm_iff.mp hC 1 1 0 1).2, h10]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Elasticity.voigtStress2_two_apply,
      Elasticity.applyMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      voigtFromTensor2D_apply_20, voigtFromTensor2D_apply_21, voigtFromTensor2D_apply_22,
      Elasticity.voigtStrain2_zero_apply, Elasticity.voigtStrain2_one_apply,
      Elasticity.voigtStrain2_two_apply]
    rw [(Elasticity.hasMinorSymm_iff.mp hC 0 1 0 1).2, h10]; ring

/-- `voigtFromTensor2D (hooke2D lam mu)` coincides with
`orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu`. -/
theorem voigtFromTensor2D_hooke2D (lam mu : ℝ) :
    voigtFromTensor2D (hooke2D lam mu) =
      Elasticity.orthotropicVoigt2D (lam + 2 * mu) (lam + 2 * mu) lam mu := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [voigtFromTensor2D_apply_00, voigtFromTensor2D_apply_01, voigtFromTensor2D_apply_02,
      voigtFromTensor2D_apply_10, voigtFromTensor2D_apply_11, voigtFromTensor2D_apply_12,
      voigtFromTensor2D_apply_20, voigtFromTensor2D_apply_21, voigtFromTensor2D_apply_22,
      hooke2D_apply] <;>
    ring

end GeneralVoigt2D

/-! ### 3. Zero-Padded 4-Component Voigt Embedding -/

section VoigtPad4

/-- Embeds a 3-component real Voigt vector into `Fin 4 → ℝ` by padding a fourth zero entry,
matching the `n_d = 2` qubit register encoding `d = 3, τ₄ = 0`. -/
def voigtPad4 (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![v 0, v 1, v 2, 0]

/-- Definitional expansion of `PaperLib.NumericalAnalysis.voigtPad4`. -/
theorem voigtPad4_def (v : Fin 3 → ℝ) : voigtPad4 v = ![v 0, v 1, v 2, 0] := by rfl

@[simp, grind =] theorem voigtPad4_zero_apply (v : Fin 3 → ℝ) : voigtPad4 v 0 = v 0 := by rfl

@[simp, grind =] theorem voigtPad4_one_apply (v : Fin 3 → ℝ) : voigtPad4 v 1 = v 1 := by rfl

@[simp, grind =] theorem voigtPad4_two_apply (v : Fin 3 → ℝ) : voigtPad4 v 2 = v 2 := by rfl

@[simp, grind =] theorem voigtPad4_three_apply (v : Fin 3 → ℝ) : voigtPad4 v 3 = 0 := by rfl

@[simp, grind =] theorem voigtPad4_zero : voigtPad4 (0 : Fin 3 → ℝ) = 0 := by
  ext i; fin_cases i <;> rfl

theorem voigtPad4_add (u v : Fin 3 → ℝ) : voigtPad4 (u + v) = voigtPad4 u + voigtPad4 v := by
  ext i; fin_cases i <;> simp

theorem voigtPad4_smul (c : ℝ) (v : Fin 3 → ℝ) : voigtPad4 (c • v) = c • voigtPad4 v := by
  ext i; fin_cases i <;> simp

/-- `voigtPad4` preserves the Euclidean squared `ℓ₂` norm. -/
theorem sum_sq_voigtPad4 (v : Fin 3 → ℝ) :
    ∑ i : Fin 4, (voigtPad4 v i) ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, voigtPad4_zero_apply, voigtPad4_one_apply,
    voigtPad4_two_apply, voigtPad4_three_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

/-- Complexified 4-component zero-padded Voigt embedding on `Fin 3 → ℂ`. -/
def voigtPad4Complex (v : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![v 0, v 1, v 2, 0]

/-- Definitional expansion of `PaperLib.NumericalAnalysis.voigtPad4Complex`. -/
theorem voigtPad4Complex_def (v : Fin 3 → ℂ) :
    voigtPad4Complex v = ![v 0, v 1, v 2, 0] := by rfl

@[simp, grind =] theorem voigtPad4Complex_zero_apply (v : Fin 3 → ℂ) :
    voigtPad4Complex v 0 = v 0 := by rfl

@[simp, grind =] theorem voigtPad4Complex_one_apply (v : Fin 3 → ℂ) :
    voigtPad4Complex v 1 = v 1 := by rfl

@[simp, grind =] theorem voigtPad4Complex_two_apply (v : Fin 3 → ℂ) :
    voigtPad4Complex v 2 = v 2 := by rfl

@[simp, grind =] theorem voigtPad4Complex_three_apply (v : Fin 3 → ℂ) :
    voigtPad4Complex v 3 = 0 := by rfl

@[simp, grind =] theorem voigtPad4Complex_zero : voigtPad4Complex (0 : Fin 3 → ℂ) = 0 := by
  ext i; fin_cases i <;> rfl

theorem voigtPad4Complex_add (u v : Fin 3 → ℂ) :
    voigtPad4Complex (u + v) = voigtPad4Complex u + voigtPad4Complex v := by
  ext i; fin_cases i <;> simp

theorem voigtPad4Complex_smul (c : ℂ) (v : Fin 3 → ℂ) :
    voigtPad4Complex (c • v) = c • voigtPad4Complex v := by
  ext i; fin_cases i <;> simp

/-- `voigtPad4Complex` preserves the complex Euclidean squared `ℓ₂` norm. -/
theorem sum_norm_sq_voigtPad4Complex (v : Fin 3 → ℂ) :
    ∑ i : Fin 4, ‖voigtPad4Complex v i‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, voigtPad4Complex_zero_apply,
    voigtPad4Complex_one_apply, voigtPad4Complex_two_apply, voigtPad4Complex_three_apply,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

end VoigtPad4

/-! ### 4. Discrete 2D Matrix-Field Frobenius `L²` Norms and Spatial Averages -/

section DiscreteFields

/-- Squared Frobenius `L²` energy norm `∑ p, ‖u p‖ ^ 2` of a discrete 2D real matrix field. -/
noncomputable def fieldNormSq {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ p : Fin N₁ × Fin N₂, ‖u p‖ ^ 2

/-- Definitional expansion of `PaperLib.NumericalAnalysis.fieldNormSq`. -/
theorem fieldNormSq_def {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq u = ∑ p : Fin N₁ × Fin N₂, ‖u p‖ ^ 2 := by rfl

@[simp, grind =]
theorem fieldNormSq_zero {N₁ N₂ : ℕ} :
    fieldNormSq (0 : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [fieldNormSq_def]

theorem fieldNormSq_nonneg {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ fieldNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem fieldNormSq_smul {N₁ N₂ : ℕ} (c : ℝ)
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq (c • u) = c ^ 2 * fieldNormSq u := by
  simp only [fieldNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]

/-- Explicit entrywise sum expansion of `fieldNormSq`. -/
theorem fieldNormSq_eq_sum_entries {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    fieldNormSq u = ∑ p : Fin N₁ × Fin N₂, ∑ i : Fin 2, ∑ j : Fin 2, (u p i j) ^ 2 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Squared Frobenius `L²` energy norm `∑ p, ‖u p‖ ^ 2` of a discrete 2D complex matrix field. -/
noncomputable def fieldNormSqComplex {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ p : Fin N₁ × Fin N₂, ‖u p‖ ^ 2

/-- Definitional expansion of `PaperLib.NumericalAnalysis.fieldNormSqComplex`. -/
theorem fieldNormSqComplex_def {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    fieldNormSqComplex u = ∑ p : Fin N₁ × Fin N₂, ‖u p‖ ^ 2 := by rfl

@[simp, grind =]
theorem fieldNormSqComplex_zero {N₁ N₂ : ℕ} :
    fieldNormSqComplex (0 : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [fieldNormSqComplex_def]

theorem fieldNormSqComplex_nonneg {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ fieldNormSqComplex u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem fieldNormSqComplex_eq_sum_entries {N₁ N₂ : ℕ}
    (u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    fieldNormSqComplex u =
      ∑ p : Fin N₁ × Fin N₂, ∑ i : Fin 2, ∑ j : Fin 2, ‖u p i j‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

/-- Spatial average `((N₁ * N₂ : ℝ)⁻¹) • ∑ p, u p` of a discrete 2D field taking values in a
real vector space `E`. -/
noncomputable def fieldMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N₁ N₂ : ℕ} (u : Fin N₁ × Fin N₂ → E) : E :=
  ((N₁ * N₂ : ℝ)⁻¹) • ∑ p : Fin N₁ × Fin N₂, u p

/-- Definitional expansion of `PaperLib.NumericalAnalysis.fieldMean`. -/
theorem fieldMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N₁ N₂ : ℕ} (u : Fin N₁ × Fin N₂ → E) :
    fieldMean u = ((N₁ * N₂ : ℝ)⁻¹) • ∑ p : Fin N₁ × Fin N₂, u p := by rfl

@[simp, grind =]
theorem fieldMean_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {N₁ N₂ : ℕ} :
    fieldMean (0 : Fin N₁ × Fin N₂ → E) = 0 := by
  simp [fieldMean_def]

theorem fieldMean_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {N₁ N₂ : ℕ}
    (u v : Fin N₁ × Fin N₂ → E) : fieldMean (u + v) = fieldMean u + fieldMean v := by
  simp [fieldMean_def, Finset.sum_add_distrib, smul_add]

theorem fieldMean_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {N₁ N₂ : ℕ}
    (u v : Fin N₁ × Fin N₂ → E) : fieldMean (u - v) = fieldMean u - fieldMean v := by
  simp [fieldMean_def, Finset.sum_sub_distrib, smul_sub]

theorem fieldMean_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {N₁ N₂ : ℕ}
    (c : ℝ) (u : Fin N₁ × Fin N₂ → E) : fieldMean (c • u) = c • fieldMean u := by
  simp only [fieldMean_def, Pi.smul_apply, ← Finset.smul_sum, smul_smul, mul_comm]

/-- Spatial average of a constant field on a nonempty `N₁ × N₂` grid equals that constant. -/
@[simp]
theorem fieldMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (c : E) :
    fieldMean (fun _ : Fin N₁ × Fin N₂ ↦ c) = c := by
  have hpos : (0 : ℝ) < (N₁ : ℝ) * (N₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos N₁)) (Nat.cast_pos.mpr (NeZero.pos N₂))
  rw [fieldMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Subtracting `fieldMean u` produces a mean-zero fluctuation field. -/
@[simp]
theorem fieldMean_sub_fieldMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (u : Fin N₁ × Fin N₂ → E) :
    fieldMean (fun p ↦ u p - fieldMean u) = 0 := by
  change fieldMean (u - fun _ ↦ fieldMean u) = 0
  rw [fieldMean_sub, fieldMean_const, sub_self]

/-- Discrete Pythagoras identity when adding a constant matrix `E₀` to a mean-zero fluctuation
field `u`: `fieldNormSq (fun p ↦ E₀ + u p) = (N₁ * N₂ : ℝ) * ‖E₀‖ ^ 2 + fieldNormSq u`. -/
theorem fieldNormSq_add_const {N₁ N₂ : ℕ}
    {E₀ : Matrix (Fin 2) (Fin 2) ℝ} {u : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (hu : fieldMean u = 0) (hN : N₁ ≠ 0 ∧ N₂ ≠ 0) :
    fieldNormSq (fun p ↦ E₀ + u p) = ((N₁ * N₂ : ℕ) : ℝ) * ‖E₀‖ ^ 2 + fieldNormSq u := by
  have hmul : (N₁ : ℝ) * (N₂ : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.1) (Nat.cast_ne_zero.mpr hN.2)
  have hsum : ∑ p : Fin N₁ × Fin N₂, u p = 0 := by
    rw [fieldMean_def] at hu
    have hsm := congrArg (((N₁ : ℝ) * (N₂ : ℝ)) • ·) hu
    rw [smul_smul, smul_zero, mul_inv_cancel₀ hmul, one_smul] at hsm
    exact hsm
  simp only [fieldNormSq_def, norm_add_sq_real, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hcross : ∑ p : Fin N₁ × Fin N₂, 2 * ⟪E₀, u p⟫_ℝ = 0 := by
    rw [← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero]
  rw [hcross, add_zero]

end DiscreteFields

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete isotropic 2D Hooke witness (`lam = 1`, `mu = 1`): positive definite Voigt matrix and
exact Voigt–tensor correspondence on a symmetric strain tensor with nontrivial shear. -/
private theorem hooke2D_one_one_witness :
    (Elasticity.orthotropicVoigt2D (1 + 2 * 1 : ℝ) (1 + 2 * 1) 1 1).PosDef ∧
      Elasticity.voigtStress2
          (Elasticity.applyMatrix (hooke2D 1 1) (Matrix.of ![![1, 1], ![1, 2]])) =
        ![5, 7, 2] := by
  refine ⟨(posDef_hooke2D_voigt_iff 1 1).mpr (by norm_num), ?_⟩
  have hsym : (Matrix.of ![![(1 : ℝ), 1], ![1, 2]]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [voigtStress2_applyMatrix_hooke2D 1 1 hsym]
  ext i
  fin_cases i <;>
    simp [Elasticity.voigtStrain2_def, Elasticity.orthotropicVoigt2D_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Sharpness witness: at the Lamé instability boundary `lam = -1, mu = 1` (`lam + mu = 0`),
the 2D isotropic Voigt matrix fails to be positive definite. -/
theorem not_posDef_hooke2D_voigt_boundary :
    ¬ (Elasticity.orthotropicVoigt2D (-1 + 2 * 1 : ℝ) (-1 + 2 * 1) (-1) 1).PosDef := by
  rw [posDef_hooke2D_voigt_iff]
  norm_num

end Witnesses

end PaperLib.NumericalAnalysis
