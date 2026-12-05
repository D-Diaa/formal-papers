module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Elasticity.Poromechanics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Finite-Strain Kinematics and Dimension-Generic Matrix Calculus

Dimension-generic finite-strain continuum kinematics on `Matrix ι ι ℝ` equipped with
`Matrix.Norms.Frobenius` and `Matrix.infinitesimalStrain`:

1. Kirchhoff stress `Elasticity.kirchhoffStress`, Piola deformation `Elasticity.piolaDeformation`
   (`F⁻¹ * F⁻¹ᵀ`), cofactor relations on `Matrix.cofactor`, first and second Piola–Kirchhoff
   stresses (`Elasticity.piolaStress`, `Elasticity.secondPiolaKirchhoff`), pushforward relations,
   and Frobenius congruence pairings.
2. Continuous linear matrix maps and dimension-generic Fréchet and curve derivatives (under
   `Matrix.Norms.Frobenius` and in norm-independent entrywise form) for `Matrix.det`, `Inv.inv`,
   `M ↦ M⁻¹ᵀ`, `Elasticity.piolaDeformation`, and `Matrix.greenStVenant`.
3. Concrete `Fin 2` simple-shear non-commutativity witness `Elasticity.simpleShear2` showing
   `piolaDeformation F ≠ F⁻¹ᵀ * F⁻¹`.

## Main declarations

- `Elasticity.kirchhoffStress`, `Elasticity.cofactor_mul`, `Elasticity.cofactor_mul_transpose`,
  `Elasticity.cofactor_eq_det_smul_inv_transpose`, `Elasticity.piolaDeformation`,
  `Elasticity.posDef_piolaDeformation_of_isUnit`,
  `Elasticity.rightCauchyGreen_mul_piolaDeformation`,
  `Elasticity.piolaDeformation_mul_rightCauchyGreen`,
  `Elasticity.piolaDeformation_mul_of_mem_orthogonalGroup`, `Elasticity.piolaStress`,
  `Elasticity.piolaStress_eq_mul_cofactor`, `Elasticity.secondPiolaKirchhoff`,
  `Elasticity.piolaStress_eq_mul_secondPiolaKirchhoff`,
  `Elasticity.mul_secondPiolaKirchhoff_mul_transpose`, `Elasticity.kirchhoffStress_eq_pushforward`,
  `Elasticity.frobenius_inner_conj_transpose`,
  `Elasticity.frobenius_inner_pushforward_infinitesimalStrain`.
- `Elasticity.matrixTransposeCLM`, `Elasticity.matrixTraceCLM`, `Elasticity.matrixMulLeftRightCLM`,
  `Elasticity.hasFDerivAt_det_frobenius`, `Elasticity.trace_adjugate_mul_eq_frobenius_inner`,
  `Elasticity.hasFDerivAt_det_frobenius_of_isUnit`, `Elasticity.hasFDerivAt_inv_frobenius`,
  `Elasticity.hasFDerivAt_inv_transpose_frobenius`, `Elasticity.hasFDerivAt_piolaDeformation`,
  `Elasticity.hasFDerivAt_greenStVenant`, `Elasticity.hasDerivAt_det_curve`,
  `Elasticity.hasDerivAt_det_curve_of_entrywise`, `Elasticity.hasDerivAt_det_curve_of_isUnit`,
  `Elasticity.hasDerivAt_inv_curve`, `Elasticity.hasDerivAt_inv_curve_of_entrywise`,
  `Elasticity.hasDerivAt_inv_transpose_curve`,
  `Elasticity.hasDerivAt_inv_transpose_curve_of_entrywise`,
  `Elasticity.hasDerivAt_greenStVenant_curve`,
  `Elasticity.hasDerivAt_greenStVenant_curve_of_entrywise`,
  `Elasticity.hasDerivAt_greenStVenant_curve_of_isUnit`.
- `Elasticity.simpleShear2`, `Elasticity.simpleShear2_piolaDeformation_ne_transpose_inv_mul_inv`.
-/

public section

namespace Elasticity

open Filter Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Finite-Strain Tensors, Stress Measures, and Pullbacks -/

section KirchhoffStress
variable {ι : Type*}

/-- Kirchhoff stress tensor `τ = J • σ` from volume ratio `J` and Cauchy stress `σ`. -/
def kirchhoffStress (J : ℝ) (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ := J • σ

theorem kirchhoffStress_def (J : ℝ) (σ : Matrix ι ι ℝ) : kirchhoffStress J σ = J • σ := by rfl

@[simp, grind =] theorem kirchhoffStress_apply (J : ℝ) (σ : Matrix ι ι ℝ) (i j : ι) :
    kirchhoffStress J σ i j = J * σ i j := by rfl

@[simp, grind =] theorem kirchhoffStress_one (σ : Matrix ι ι ℝ) :
    kirchhoffStress 1 σ = σ := by simp [kirchhoffStress_def]

theorem kirchhoffStress_transpose (J : ℝ) (σ : Matrix ι ι ℝ) :
    kirchhoffStress J σᵀ = (kirchhoffStress J σ)ᵀ := by
  rw [kirchhoffStress_def, kirchhoffStress_def, transpose_smul]

theorem isSymm_kirchhoffStress (J : ℝ) {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm) :
    (kirchhoffStress J σ).IsSymm := by rw [IsSymm, ← kirchhoffStress_transpose, hσ.eq]

end KirchhoffStress

section TensorsAndPullbacks
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplicativity `(A * B).cofactor = A.cofactor * B.cofactor` of the cofactor matrix. -/
theorem cofactor_mul {R : Type*} [CommRing R] (A B : Matrix ι ι R) :
    (A * B).cofactor = A.cofactor * B.cofactor := by
  rw [Matrix.cofactor_def, Matrix.cofactor_def, Matrix.cofactor_def, adjugate_mul_distrib,
    transpose_mul]

/-- Right transpose cofactor identity `F.cofactor * Fᵀ = F.det • 1`. -/
theorem cofactor_mul_transpose {R : Type*} [CommRing R] (F : Matrix ι ι R) :
    F.cofactor * Fᵀ = F.det • (1 : Matrix ι ι R) := by
  rw [Matrix.cofactor_def, ← transpose_mul, mul_adjugate, transpose_smul, transpose_one]

/-- Nanson/Piola cofactor identity `F.cofactor = F.det • F⁻¹ᵀ` for invertible `F`. -/
theorem cofactor_eq_det_smul_inv_transpose {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    F.cofactor = F.det • F⁻¹ᵀ := by
  rw [Matrix.cofactor_def, adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv F hF),
    transpose_smul]

/-- Inverse right Cauchy–Green / Piola deformation tensor `B = F⁻¹ * F⁻¹ᵀ`. -/
noncomputable def piolaDeformation (F : Matrix ι ι ℝ) : Matrix ι ι ℝ := F⁻¹ * F⁻¹ᵀ

theorem piolaDeformation_def (F : Matrix ι ι ℝ) : piolaDeformation F = F⁻¹ * F⁻¹ᵀ := by rfl

@[simp, grind =] theorem piolaDeformation_apply (F : Matrix ι ι ℝ) (i j : ι) :
    piolaDeformation F i j = ∑ k : ι, F⁻¹ i k * F⁻¹ j k := by
  simp only [piolaDeformation_def, Matrix.mul_apply, transpose_apply]

@[simp, grind =] theorem piolaDeformation_one :
    piolaDeformation (1 : Matrix ι ι ℝ) = 1 := by simp [piolaDeformation_def]

theorem isSymm_piolaDeformation (F : Matrix ι ι ℝ) : (piolaDeformation F).IsSymm := by
  rw [IsSymm, piolaDeformation_def, transpose_mul, transpose_transpose]

/-- For an invertible deformation gradient `F`, `piolaDeformation F` is positive definite. -/
theorem posDef_piolaDeformation_of_isUnit {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    (piolaDeformation F).PosDef := by
  have hrcg : piolaDeformation F = Matrix.rightCauchyGreen F⁻¹ᵀ := by
    rw [piolaDeformation_def, Matrix.rightCauchyGreen_def, transpose_transpose]
  rw [hrcg, Matrix.posDef_rightCauchyGreen_iff_det_ne_zero, det_transpose, det_nonsing_inv,
    Ring.inverse_eq_inv']
  exact inv_ne_zero hF.ne_zero

theorem rightCauchyGreen_mul_piolaDeformation {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    Matrix.rightCauchyGreen F * piolaDeformation F = 1 := by
  have hT : Fᵀ * F⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul F hF, transpose_one]
  rw [Matrix.rightCauchyGreen_def, piolaDeformation_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc F F⁻¹ F⁻¹ᵀ, mul_nonsing_inv F hF, Matrix.one_mul, hT]

theorem piolaDeformation_mul_rightCauchyGreen {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    piolaDeformation F * Matrix.rightCauchyGreen F = 1 := by
  have hT : F⁻¹ᵀ * Fᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv F hF, transpose_one]
  rw [piolaDeformation_def, Matrix.rightCauchyGreen_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc F⁻¹ᵀ Fᵀ F, hT, Matrix.one_mul, nonsing_inv_mul F hF]

/-- Frame-indifference of `piolaDeformation` under left orthogonal transformations `Q`. -/
theorem piolaDeformation_mul_of_mem_orthogonalGroup {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (F : Matrix ι ι ℝ) :
    piolaDeformation (Q * F) = piolaDeformation F := by
  have hQQ : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ
  by_cases hF : F.det = 0
  · have hQF : (Q * F).det = 0 := by rw [det_mul, hF, mul_zero]
    simp [piolaDeformation_def, inv_def, hQF, hF]
  · have hinv : (Q * F)⁻¹ = F⁻¹ * Qᵀ := inv_eq_left_inv (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q F, hQQ, Matrix.one_mul,
        nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF)])
    rw [piolaDeformation_def, piolaDeformation_def, hinv, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q F⁻¹ᵀ, hQQ, Matrix.one_mul]

/-- First Piola–Kirchhoff stress tensor `P = J • σ * F⁻¹ᵀ`. -/
noncomputable def piolaStress (F : Matrix ι ι ℝ) (J : ℝ) (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  J • σ * F⁻¹ᵀ

theorem piolaStress_def (F : Matrix ι ι ℝ) (J : ℝ) (σ : Matrix ι ι ℝ) :
    piolaStress F J σ = J • σ * F⁻¹ᵀ := by rfl

@[simp, grind =] theorem piolaStress_apply (F : Matrix ι ι ℝ) (J : ℝ) (σ : Matrix ι ι ℝ)
    (i j : ι) : piolaStress F J σ i j = J * ∑ k : ι, σ i k * F⁻¹ j k := by
  simp only [piolaStress_def, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply,
    Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem piolaStress_one (J : ℝ) (σ : Matrix ι ι ℝ) :
    piolaStress (1 : Matrix ι ι ℝ) J σ = kirchhoffStress J σ := by
  simp [piolaStress_def, kirchhoffStress_def]

/-- Cofactor factorization `piolaStress F F.det σ = σ * F.cofactor` for invertible `F`. -/
theorem piolaStress_eq_mul_cofactor {F : Matrix ι ι ℝ} (hF : IsUnit F.det)
    (σ : Matrix ι ι ℝ) : piolaStress F F.det σ = σ * F.cofactor := by
  rw [piolaStress_def, Matrix.smul_mul, ← Matrix.mul_smul,
    ← cofactor_eq_det_smul_inv_transpose hF]

/-- Second Piola–Kirchhoff stress tensor `S = F⁻¹ * τ * F⁻¹ᵀ` pulled back from Kirchhoff `τ`. -/
noncomputable def secondPiolaKirchhoff (F τ : Matrix ι ι ℝ) : Matrix ι ι ℝ := F⁻¹ * τ * F⁻¹ᵀ

theorem secondPiolaKirchhoff_def (F τ : Matrix ι ι ℝ) :
    secondPiolaKirchhoff F τ = F⁻¹ * τ * F⁻¹ᵀ := by rfl

@[simp, grind =] theorem secondPiolaKirchhoff_apply (F τ : Matrix ι ι ℝ) (i j : ι) :
    secondPiolaKirchhoff F τ i j = ∑ k : ι, ∑ l : ι, F⁻¹ i k * τ k l * F⁻¹ j l := by
  simp only [secondPiolaKirchhoff_def, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

@[simp, grind =] theorem secondPiolaKirchhoff_one (τ : Matrix ι ι ℝ) :
    secondPiolaKirchhoff (1 : Matrix ι ι ℝ) τ = τ := by simp [secondPiolaKirchhoff_def]

theorem secondPiolaKirchhoff_transpose (F τ : Matrix ι ι ℝ) :
    (secondPiolaKirchhoff F τ)ᵀ = secondPiolaKirchhoff F τᵀ := by
  rw [secondPiolaKirchhoff_def, secondPiolaKirchhoff_def, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

theorem isSymm_secondPiolaKirchhoff (F : Matrix ι ι ℝ) {τ : Matrix ι ι ℝ} (hτ : τ.IsSymm) :
    (secondPiolaKirchhoff F τ).IsSymm := by rw [IsSymm, secondPiolaKirchhoff_transpose, hτ.eq]

/-- Relation `P = F * S` linking the first and second Piola–Kirchhoff stress tensors. -/
theorem piolaStress_eq_mul_secondPiolaKirchhoff {F : Matrix ι ι ℝ} (hF : IsUnit F.det)
    (J : ℝ) (σ : Matrix ι ι ℝ) :
    piolaStress F J σ = F * secondPiolaKirchhoff F (kirchhoffStress J σ) := by
  rw [piolaStress_def, secondPiolaKirchhoff_def, kirchhoffStress_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, mul_nonsing_inv F hF, Matrix.one_mul]

/-- Pushforward relation `F * (F⁻¹ * τ * F⁻¹ᵀ) * Fᵀ = τ` for an invertible `F`. -/
theorem mul_secondPiolaKirchhoff_mul_transpose {F : Matrix ι ι ℝ} (hF : IsUnit F.det)
    (τ : Matrix ι ι ℝ) : F * secondPiolaKirchhoff F τ * Fᵀ = τ := by
  have hT : F⁻¹ᵀ * Fᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv F hF, transpose_one]
  rw [secondPiolaKirchhoff_def, Matrix.mul_assoc, Matrix.mul_assoc, hT, Matrix.mul_one,
    ← Matrix.mul_assoc, mul_nonsing_inv F hF, Matrix.one_mul]

/-- Pushforward of the second Piola–Kirchhoff stress recovers the Kirchhoff stress. -/
theorem kirchhoffStress_eq_pushforward {F : Matrix ι ι ℝ} (hF : IsUnit F.det) (J : ℝ)
    (σ : Matrix ι ι ℝ) :
    kirchhoffStress J σ = F * secondPiolaKirchhoff F (kirchhoffStress J σ) * Fᵀ :=
  (mul_secondPiolaKirchhoff_mul_transpose hF (kirchhoffStress J σ)).symm

section FrobeniusPairings
open scoped Matrix.Norms.Frobenius

omit [DecidableEq ι] in
/-- Frobenius congruence pullback identity `⟪F * S * Fᵀ, Lᵀ⟫_ℝ = ⟪S, Fᵀ * Lᵀ * F⟫_ℝ`. -/
theorem frobenius_inner_conj_transpose (F S L : Matrix ι ι ℝ) :
    ⟪F * S * Fᵀ, Lᵀ⟫_ℝ = ⟪S, Fᵀ * Lᵀ * F⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]; rw [trace_mul_comm F]; simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Frobenius pushforward pairing for symmetric `S` in terms of `Matrix.infinitesimalStrain L`. -/
theorem frobenius_inner_pushforward_infinitesimalStrain (F : Matrix ι ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (L : Matrix ι ι ℝ) :
    ⟪F * S * Fᵀ, Lᵀ⟫_ℝ = ⟪S, Fᵀ * Matrix.infinitesimalStrain L * F⟫_ℝ := by
  have hsymm :
      Matrix.infinitesimalStrain (Fᵀ * Lᵀ * F) = Fᵀ * Matrix.infinitesimalStrain L * F := by
    rw [Matrix.infinitesimalStrain_def, Matrix.infinitesimalStrain_def, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, add_comm]
    simp only [Matrix.mul_assoc]
  rw [frobenius_inner_conj_transpose, frobenius_inner_eq_infinitesimalStrain hS, hsymm]

end FrobeniusPairings
end TensorsAndPullbacks

/-! ### 2. Dimension-Generic Matrix Calculus under `Matrix.Norms.Frobenius` -/

section MatrixCLMs
variable {ι : Type*}

/-- Continuous linear map taking a matrix `H` to its transpose `Hᵀ`. -/
noncomputable def matrixTransposeCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  { toLinearMap := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap
    cont := continuous_id.matrix_transpose }

@[simp, grind =] theorem matrixTransposeCLM_apply (H : Matrix ι ι ℝ) :
    matrixTransposeCLM H = Hᵀ := by rfl

private noncomputable def rowsStdCLM : Matrix ι ι ℝ →L[ℝ] (ι → ι → ℝ) :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
    cont := by change Continuous (fun M : Matrix ι ι ℝ ↦ fun i j ↦ M i j); exact continuous_id }

variable [Fintype ι]

/-- Continuous linear map taking a matrix `H` to `H.trace`. -/
noncomputable def matrixTraceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap ι ℝ ℝ, cont := continuous_id.matrix_trace }

@[simp, grind =] theorem matrixTraceCLM_apply (H : Matrix ι ι ℝ) :
    matrixTraceCLM H = H.trace := by rfl

/-- Continuous linear map taking a matrix `H` to `A * H * B`. -/
noncomputable def matrixMulLeftRightCLM (A B : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  { toFun := fun H ↦ A * H * B
    map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c H ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
    cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }

@[simp, grind =] theorem matrixMulLeftRightCLM_apply (A B H : Matrix ι ι ℝ) :
    matrixMulLeftRightCLM A B H = A * H * B := by rfl

end MatrixCLMs

section FrobBridge
open scoped Matrix.Norms.Frobenius

private noncomputable def stdToFrobCLM {ι G : Type*} [Fintype ι] [TopologicalSpace G]
    [AddCommMonoid G] [Module ℝ G] (L : Matrix ι ι ℝ →L[ℝ] G) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid G _ _
      Matrix.frobeniusNormedSpace.toModule _ :=
  { toFun := L, map_add' := L.map_add', map_smul' := L.map_smul', cont := L.continuous }

private noncomputable def stdToFrobMatCLM {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid (Matrix ι ι ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedSpace.toModule Matrix.frobeniusNormedSpace.toModule :=
  { toFun := L, map_add' := L.map_add', map_smul' := L.map_smul', cont := L.continuous }

private lemma matrix_comp_hasDerivAt_mat {ι : Type*} [Finite ι]
    {g : Matrix ι ι ℝ → Matrix ι ι ℝ} {g' : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    {γ : ℝ → Matrix ι ι ℝ} {γ' d' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hg : HasFDerivAt g g' (γ t₀)) (hγ : HasDerivAt γ γ' t₀) (hd : g' γ' = d') :
    HasDerivAt (fun t ↦ g (γ t)) d' t₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hgF : HasFDerivAt g (stdToFrobMatCLM g') (γ t₀) := ⟨hg.1⟩
  have hγF : @HasDerivAt ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ γ γ' t₀ := ⟨hγ.1⟩
  exact hd ▸ ⟨(hgF.comp_hasDerivAt t₀ hγF).1⟩

private lemma hasDerivAt_entrywise_of_hasDerivAt {ι : Type*} [Finite ι]
    {G : ℝ → Matrix ι ι ℝ} {G' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hG : HasDerivAt G G' t₀) (i j : ι) : HasDerivAt (fun t ↦ G t i j) (G' i j) t₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hGF : @HasDerivAt ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ G G' t₀ := ⟨hG.1⟩
  exact ⟨((stdToFrobCLM L).hasFDerivAt.comp_hasDerivAt t₀ hGF).1⟩

private lemma hasDerivAt_of_entrywise {ι : Type*} [Finite ι] {F : ℝ → Matrix ι ι ℝ}
    {F' : Matrix ι ι ℝ} {t₀ : ℝ} (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀) :
    HasDerivAt F F' t₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  let L : (ι → ι → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by change Continuous (fun M : ι → ι → ℝ ↦ Matrix.of M); exact continuous_id }
  have hF' : ∀ i j, @HasDerivAt ℝ _ ℝ Real.normedAddCommGroup.toAddCommGroup
      RCLike.toInnerProductSpaceReal.toModule _ _ (fun t ↦ F t i j) (F' i j) t₀ :=
    fun i j ↦ ⟨(hF i j).1⟩
  exact ⟨(L.hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (hF' i))).1⟩

end FrobBridge

section MatrixCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fréchet derivative of `Matrix.det` at any matrix `F`: `H ↦ (F.adjugate * H).trace`. -/
theorem hasFDerivAt_det_frobenius (F : Matrix ι ι ℝ) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      (matrixTraceCLM.comp (matrixMulLeftRightCLM F.adjugate 1)) F := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(?_ : HasFDerivAt Matrix.det
    (stdToFrobCLM (matrixTraceCLM.comp (matrixMulLeftRightCLM F.adjugate 1))) F).1⟩
  let D : ContinuousMultilinearMap ℝ (fun _ : ι ↦ ι → ℝ) ℝ :=
    { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
      cont := by
        change Continuous (fun M : ι → ι → ℝ ↦ (Matrix.of M).det)
        simp only [Matrix.det_apply, Matrix.of_apply]; fun_prop }
  let rowsF : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      (ι → ι → ℝ) Pi.normedAddCommGroup.toUniformSpace.toTopologicalSpace
      Pi.normedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedSpace.toModule Pi.normedSpace.toModule :=
    { toFun := rowsStdCLM, map_add' := rowsStdCLM.map_add', map_smul' := rowsStdCLM.map_smul'
      cont := rowsStdCLM.continuous }
  have hcomp := (D.hasFDerivAt (rowsF F)).comp F rowsF.hasFDerivAt
  have hfun : (⇑D ∘ ⇑rowsF) = (Matrix.det : Matrix ι ι ℝ → ℝ) := by
    funext M; change (Matrix.of (fun i ↦ M i)).det = M.det; rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  have hrow : (∑ i : ι, D (Function.update (rowsF F) i (rowsF H i))) =
      ∑ i : ι, (F.updateRow i (H i)).det := rfl
  rw [hrow, Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  change (F.adjugate * H).trace = (F.adjugate * H * 1).trace; rw [Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
/-- Under `Matrix.Norms.Frobenius`, `(F.adjugate * H).trace = ⟪F.cofactor, H⟫_ℝ`. -/
theorem trace_adjugate_mul_eq_frobenius_inner (F H : Matrix ι ι ℝ) :
    (F.adjugate * H).trace = ⟪F.cofactor, H⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    Matrix.cofactor_def, transpose_transpose]

/-- Fréchet derivative of `Matrix.det` at invertible `F`: `H ↦ F.det * (F⁻¹ * H).trace`. -/
theorem hasFDerivAt_det_frobenius_of_isUnit {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ)
      (F.det • (matrixTraceCLM.comp (matrixMulLeftRightCLM F⁻¹ 1))) F := by
  refine (hasFDerivAt_det_frobenius F).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, matrixMulLeftRightCLM_apply, Matrix.mul_one,
    matrixTraceCLM_apply, smul_apply, smul_eq_mul]
  rw [adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv F hF), Matrix.smul_mul, trace_smul,
    smul_eq_mul]

/-- Fréchet derivative of matrix inversion at invertible `F`: `H ↦ -F⁻¹ * H * F⁻¹`. -/
theorem hasFDerivAt_inv_frobenius {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-matrixMulLeftRightCLM F⁻¹ F⁻¹) F := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(?_ : HasFDerivAt Inv.inv (stdToFrobMatCLM (-matrixMulLeftRightCLM F⁻¹ F⁻¹)) F).1⟩
  have hcomp : CompleteSpace (Matrix ι ι ℝ) := inferInstanceAs (CompleteSpace (ι → ι → ℝ))
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det F).mpr hF
  have huinv : ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = F⁻¹ := by rw [Matrix.coe_units_inv, hu]
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u; rw [huinv, hu] at h
  refine (h.congr_of_eventuallyEq
    (Eventually.of_forall fun M ↦ Matrix.nonsing_inv_eq_ringInverse M)).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
  simp [ContinuousLinearMap.mulLeftRight_apply, stdToFrobMatCLM]

/-- Fréchet derivative of `M ↦ M⁻¹ᵀ` at invertible `F`: `H ↦ -F⁻¹ᵀ * Hᵀ * F⁻¹ᵀ`. -/
theorem hasFDerivAt_inv_transpose_frobenius {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ M⁻¹ᵀ)
      ((-matrixMulLeftRightCLM F⁻¹ᵀ F⁻¹ᵀ).comp matrixTransposeCLM) F := by
  open scoped Matrix.Norms.Frobenius in
  have ht : HasFDerivAt matrixTransposeCLM (stdToFrobMatCLM matrixTransposeCLM) F⁻¹ :=
    ⟨(matrixTransposeCLM (ι := ι)).hasFDerivAt.1⟩
  have hi : HasFDerivAt Inv.inv (stdToFrobMatCLM (-matrixMulLeftRightCLM F⁻¹ F⁻¹)) F :=
    ⟨(hasFDerivAt_inv_frobenius hF).1⟩
  have hstd : HasFDerivAt (fun M : Matrix ι ι ℝ ↦ M⁻¹ᵀ)
      (matrixTransposeCLM.comp (-matrixMulLeftRightCLM F⁻¹ F⁻¹)) F := ⟨(ht.comp F hi).1⟩
  refine hstd.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Fréchet derivative of `piolaDeformation` (`M ↦ M⁻¹ * M⁻¹ᵀ`) at invertible `F`. -/
theorem hasFDerivAt_piolaDeformation {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    HasFDerivAt (piolaDeformation : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-(matrixMulLeftRightCLM F⁻¹ (F⁻¹ * F⁻¹ᵀ)) -
        (matrixMulLeftRightCLM (F⁻¹ * F⁻¹ᵀ) F⁻¹ᵀ).comp matrixTransposeCLM) F := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(?_ : HasFDerivAt piolaDeformation (stdToFrobMatCLM
    (-(matrixMulLeftRightCLM F⁻¹ (F⁻¹ * F⁻¹ᵀ)) -
      (matrixMulLeftRightCLM (F⁻¹ * F⁻¹ᵀ) F⁻¹ᵀ).comp matrixTransposeCLM)) F).1⟩
  have ha : HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (stdToFrobMatCLM (-matrixMulLeftRightCLM F⁻¹ F⁻¹)) F := ⟨(hasFDerivAt_inv_frobenius hF).1⟩
  have hb : HasFDerivAt (fun M : Matrix ι ι ℝ ↦ M⁻¹ᵀ)
      (stdToFrobMatCLM ((-matrixMulLeftRightCLM F⁻¹ᵀ F⁻¹ᵀ).comp matrixTransposeCLM)) F :=
    ⟨(hasFDerivAt_inv_transpose_frobenius hF).1⟩
  have hp := ha.fun_mul' hb
  have hfun : (fun M : Matrix ι ι ℝ ↦ M⁻¹ * M⁻¹ᵀ) = piolaDeformation := by
    funext M; exact (piolaDeformation_def M).symm
  rw [hfun] at hp; refine hp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change F⁻¹ * (-(F⁻¹ᵀ * Hᵀ * F⁻¹ᵀ)) + (-(F⁻¹ * H * F⁻¹)) * F⁻¹ᵀ =
    -(F⁻¹ * H * (F⁻¹ * F⁻¹ᵀ)) - F⁻¹ * F⁻¹ᵀ * Hᵀ * F⁻¹ᵀ
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]

/-- Fréchet derivative of `Matrix.greenStVenant` at any matrix `F`. -/
theorem hasFDerivAt_greenStVenant (F : Matrix ι ι ℝ) :
    HasFDerivAt (Matrix.greenStVenant : Matrix ι ι ℝ → Matrix ι ι ℝ)
      ((1 / 2 : ℝ) •
        ((matrixMulLeftRightCLM 1 F).comp matrixTransposeCLM + matrixMulLeftRightCLM Fᵀ 1)) F := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨(?_ : HasFDerivAt Matrix.greenStVenant (stdToFrobMatCLM ((1 / 2 : ℝ) •
    ((matrixMulLeftRightCLM 1 F).comp matrixTransposeCLM +
      matrixMulLeftRightCLM Fᵀ 1))) F).1⟩
  let htL := stdToFrobMatCLM (matrixTransposeCLM (ι := ι))
  have hp := ((htL.hasFDerivAt.fun_mul' (hasFDerivAt_id F)).sub_const 1).const_smul (1 / 2 : ℝ)
  have hfun : ((1 / 2 : ℝ) • fun x ↦ htL x * id x - 1) = Matrix.greenStVenant := by
    funext M; exact (Matrix.greenStVenant_def M).symm
  rw [hfun] at hp; refine hp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (1 / 2 : ℝ) • (Fᵀ * H + Hᵀ * F) = (1 / 2 : ℝ) • (1 * Hᵀ * F + Fᵀ * H * 1)
  simp only [Matrix.one_mul, Matrix.mul_one, add_comm]

/-- Curve derivative of the determinant. -/
theorem hasDerivAt_det_curve {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) :
    HasDerivAt (fun t ↦ (F t).det) (((F t₀).adjugate * F').trace) t₀ := by
  open scoped Matrix.Norms.Frobenius in
  have hgF : HasFDerivAt Matrix.det
      (stdToFrobCLM (matrixTraceCLM.comp (matrixMulLeftRightCLM (F t₀).adjugate 1))) (F t₀) :=
    ⟨(hasFDerivAt_det_frobenius (F t₀)).1⟩
  have hγF : @HasDerivAt ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ F F' t₀ := ⟨hF.1⟩
  have heq : stdToFrobCLM (matrixTraceCLM.comp (matrixMulLeftRightCLM (F t₀).adjugate 1)) F' =
      ((F t₀).adjugate * F').trace := by
    change ((F t₀).adjugate * F' * 1).trace = _; rw [Matrix.mul_one]
  exact heq ▸ hgF.comp_hasDerivAt t₀ hγF

/-- Norm-independent entrywise curve derivative of the determinant. -/
theorem hasDerivAt_det_curve_of_entrywise {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀) :
    HasDerivAt (fun t ↦ (F t).det) (((F t₀).adjugate * F').trace) t₀ :=
  hasDerivAt_det_curve (hasDerivAt_of_entrywise hF)

/-- Curve derivative of the determinant at an invertible configuration `F t₀`. -/
theorem hasDerivAt_det_curve_of_isUnit {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ (F t).det) ((F t₀).det * ((F t₀)⁻¹ * F').trace) t₀ := by
  have heq : ((F t₀).adjugate * F').trace = (F t₀).det * ((F t₀)⁻¹ * F').trace := by
    rw [adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv (F t₀) hU), Matrix.smul_mul,
      trace_smul, smul_eq_mul]
  exact heq ▸ hasDerivAt_det_curve hF

/-- Curve derivative of matrix inversion. -/
theorem hasDerivAt_inv_curve {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ (F t)⁻¹) (-(F t₀)⁻¹ * F' * (F t₀)⁻¹) t₀ :=
  matrix_comp_hasDerivAt_mat (hasFDerivAt_inv_frobenius hU) hF
    (by change -((F t₀)⁻¹ * F' * (F t₀)⁻¹) = _; rw [Matrix.neg_mul, Matrix.neg_mul])

/-- Norm-independent entrywise curve derivative of matrix inversion. -/
theorem hasDerivAt_inv_curve_of_entrywise {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀) (hU : IsUnit (F t₀).det) (i j : ι) :
    HasDerivAt (fun t ↦ (F t)⁻¹ i j) ((-(F t₀)⁻¹ * F' * (F t₀)⁻¹) i j) t₀ :=
  hasDerivAt_entrywise_of_hasDerivAt (hasDerivAt_inv_curve (hasDerivAt_of_entrywise hF) hU) i j

/-- Curve derivative of inverse transpose `t ↦ (F t)⁻¹ᵀ`. -/
theorem hasDerivAt_inv_transpose_curve {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ (F t)⁻¹ᵀ) (-(F t₀)⁻¹ᵀ * F'ᵀ * (F t₀)⁻¹ᵀ) t₀ :=
  matrix_comp_hasDerivAt_mat (g := fun M : Matrix ι ι ℝ ↦ M⁻¹ᵀ)
    (hasFDerivAt_inv_transpose_frobenius hU) hF
    (by change -((F t₀)⁻¹ᵀ * F'ᵀ * (F t₀)⁻¹ᵀ) = _; rw [Matrix.neg_mul, Matrix.neg_mul])

/-- Norm-independent entrywise curve derivative of inverse transpose `t ↦ (F t)⁻¹ᵀ`. -/
theorem hasDerivAt_inv_transpose_curve_of_entrywise {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ}
    {t₀ : ℝ} (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀)
    (hU : IsUnit (F t₀).det) (i j : ι) :
    HasDerivAt (fun t ↦ (F t)⁻¹ᵀ i j) ((-(F t₀)⁻¹ᵀ * F'ᵀ * (F t₀)⁻¹ᵀ) i j) t₀ :=
  hasDerivAt_entrywise_of_hasDerivAt
    (hasDerivAt_inv_transpose_curve (hasDerivAt_of_entrywise hF) hU) i j

/-- Curve derivative of `Matrix.greenStVenant`. -/
theorem hasDerivAt_greenStVenant_curve {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) :
    HasDerivAt (fun t ↦ Matrix.greenStVenant (F t))
      ((1 / 2 : ℝ) • (F'ᵀ * F t₀ + (F t₀)ᵀ * F')) t₀ :=
  matrix_comp_hasDerivAt_mat (hasFDerivAt_greenStVenant (F t₀)) hF (by
    change (1 / 2 : ℝ) • (1 * F'ᵀ * F t₀ + (F t₀)ᵀ * F' * 1) = _
    simp only [Matrix.one_mul, Matrix.mul_one])

/-- Norm-independent entrywise curve derivative of `Matrix.greenStVenant`. -/
theorem hasDerivAt_greenStVenant_curve_of_entrywise {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ}
    {t₀ : ℝ} (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀) (i j : ι) :
    HasDerivAt (fun t ↦ Matrix.greenStVenant (F t) i j)
      (((1 / 2 : ℝ) • (F'ᵀ * F t₀ + (F t₀)ᵀ * F')) i j) t₀ :=
  hasDerivAt_entrywise_of_hasDerivAt (hasDerivAt_greenStVenant_curve (hasDerivAt_of_entrywise hF))
    i j

/-- Pullback strain-rate identity `E' = Fᵀ * ε(F' * F⁻¹) * F` at an invertible configuration. -/
theorem hasDerivAt_greenStVenant_curve_of_isUnit {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ}
    {t₀ : ℝ} (hF : HasDerivAt F F' t₀) (hU : IsUnit (F t₀).det) :
    HasDerivAt (fun t ↦ Matrix.greenStVenant (F t))
      ((F t₀)ᵀ * Matrix.infinitesimalStrain (F' * (F t₀)⁻¹) * F t₀) t₀ := by
  have hderiv : (1 / 2 : ℝ) • (F'ᵀ * F t₀ + (F t₀)ᵀ * F') =
      (F t₀)ᵀ * Matrix.infinitesimalStrain (F' * (F t₀)⁻¹) * F t₀ := by
    have h1 : (F t₀)⁻¹ * F t₀ = 1 := nonsing_inv_mul (F t₀) hU
    have h2 : (F t₀)ᵀ * (F t₀)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    rw [Matrix.infinitesimalStrain_def, Matrix.mul_smul, Matrix.smul_mul, transpose_mul,
      Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc (F t₀)ᵀ (F t₀)⁻¹ᵀ, h2, Matrix.one_mul, add_comm]
  exact hderiv ▸ hasDerivAt_greenStVenant_curve hF

end MatrixCalculus

/-! ### 3. Non-Vacuity and Sharpness Witness on `Fin 2` -/

section Witnesses

/-- Concrete simple-shear family `F(t) = [[1 + t, t], [0, 1]]` on `Fin 2`. -/
def simpleShear2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 + t, t], ![0, 1]]

theorem simpleShear2_def (t : ℝ) :
    simpleShear2 t = Matrix.of ![![1 + t, t], ![0, 1]] := by rfl

@[simp, grind =] theorem simpleShear2_apply (t : ℝ) (i j : Fin 2) :
    simpleShear2 t i j = (![![1 + t, t], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Non-commutativity witness: for `F = simpleShear2 1`, `piolaDeformation F ≠ F⁻¹ᵀ * F⁻¹`. -/
theorem simpleShear2_piolaDeformation_ne_transpose_inv_mul_inv :
    piolaDeformation (simpleShear2 1) ≠ (simpleShear2 1)⁻¹ᵀ * (simpleShear2 1)⁻¹ := by
  have hdet : (simpleShear2 1).det = 2 := by rw [simpleShear2_def, det_fin_two]; norm_num
  have hinv : (simpleShear2 1)⁻¹ = Matrix.of ![![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![0, 1]] := by
    rw [inv_def, adjugate_fin_two, hdet, Ring.inverse_eq_inv']
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [simpleShear2_apply]
  intro h; have h00 := congrFun (congrFun h 0) 0
  rw [piolaDeformation_def, hinv] at h00; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses

end Elasticity
