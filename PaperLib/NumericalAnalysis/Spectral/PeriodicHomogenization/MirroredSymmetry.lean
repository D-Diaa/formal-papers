module

public import PaperLib.Analysis.Fourier.SymmetricDFT.MirrorSymmetry
public import PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization.LippmannSchwinger

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirrored-Domain PMUBC Tensor-Field Symmetries and Spectral Rays

Reusable periodic homogenization infrastructure extending
`PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization`. All results are proved under
standard Lean axioms.

1. **Mirrored-domain PMUBC tensor-field symmetries
   (`PaperLib.NumericalAnalysis.HasComponentMirrorParity`,
   `PaperLib.NumericalAnalysis.HasPMUBCNormalSymm`,
   `PaperLib.NumericalAnalysis.HasPMUBCShearSymm`,
   `PaperLib.NumericalAnalysis.IsAxisMirroredTensor`)**:
   models the even/odd axial mirror parities of periodic mixed uniform boundary condition (PMUBC)
   normal (`EE/EE/OO`) and shear (`OO/OO/EE`) load cases, quarter-domain mirror constructors
   (`pmubcMirrorField`, `pmubcMirrorStiffness`), parity preservation under orthotropic/isotropic
   polarization, the Common Spectral Ray Theorem (`dftField2D_pmubc_div_phase_im_eq_zero`), and
   the exact Nyquist characterization for preservation under `discreteGreenOp2D`.

## Main definitions

- `PaperLib.NumericalAnalysis.HasComponentMirrorParity`: componentwise 2D axial mirror parity
  for `2 × 2` real matrix fields.
- `PaperLib.NumericalAnalysis.HasPMUBCNormalSymm`,
  `PaperLib.NumericalAnalysis.HasPMUBCShearSymm`: normal (`EE/EE/OO`) and shear (`OO/OO/EE`)
  PMUBC mirror-symmetry predicates.
- `PaperLib.NumericalAnalysis.IsAxisMirroredTensor`: axiswise even mirror symmetry on 2D fields.
- `PaperLib.NumericalAnalysis.pmubcMirrorField`,
  `PaperLib.NumericalAnalysis.pmubcMirrorStiffness`: quarter-domain mirror-extension operators.
- `PaperLib.NumericalAnalysis.HasOrthotropicZeroCoupling`: vanishing normal–shear cross-coupling
  for 2D fourth-order elasticity tensors.

## Main results

- `PaperLib.NumericalAnalysis.hasComponentMirrorParity_pmubcMirrorField`,
  `PaperLib.NumericalAnalysis.isSymm_pmubcMirrorField`,
  `PaperLib.NumericalAnalysis.isAxisMirroredTensor_pmubcMirrorStiffness`: parity and symmetry
  properties of quarter-domain mirrored extensions.
- `PaperLib.NumericalAnalysis.hasOrthotropicZeroCoupling_hooke2D`,
  `PaperLib.NumericalAnalysis.polarizationField_hasComponentMirrorParity`,
  `PaperLib.NumericalAnalysis.polarizationField_pmubcNormalSymm`,
  `PaperLib.NumericalAnalysis.polarizationField_pmubcShearSymm`: preservation of PMUBC mirror
  parities under orthotropic and isotropic Hooke polarization.
- `PaperLib.NumericalAnalysis.dftField2D_pmubc_div_phase_im_eq_zero`: Common Spectral Ray Theorem
  showing every DFT entry of a PMUBC-symmetric field lies on the real-scaled `EE` phase ray.
- `PaperLib.NumericalAnalysis.hasPMUBCNormalSymm_discreteGreenOp2D_iff`,
  `PaperLib.NumericalAnalysis.hasPMUBCShearSymm_discreteGreenOp2D_iff`,
  `PaperLib.NumericalAnalysis.hasPMUBCNormalSymm_discreteGreenOp2D_of_nyquist_zero`,
  `PaperLib.NumericalAnalysis.hasPMUBCShearSymm_discreteGreenOp2D_of_nyquist_zero`: exact corner
  Nyquist characterizations and sufficient vanishing conditions for `discreteGreenOp2D`.

## References

- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  American Mathematical Society, Providence, RI, 2011, DOI `10.1090/chel/374`.
- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer-Verlag, Berlin, 1994, DOI `10.1007/978-3-642-84659-5`.
- H. Moulinec and P. Suquet, *A numerical method for computing the overall response of nonlinear
  composites with complex microstructure*, Computer Methods in Applied Mechanics and Engineering
  **157** (1998), no. 1-2, 69–94, DOI `10.1016/s0045-7825(97)00218-1`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.NumericalAnalysis

/-! ### Mirrored-Domain PMUBC Tensor-Field Symmetries and Spectral Rays -/

section PMUBCSymmetry

/-- Componentwise 2D mirror-symmetry parity predicate on a real `2 × 2` matrix field:
`(0, 0)` has parity `(p₀₀, p₀₀)`, `(1, 1)` has parity `(p₁₁, p₁₁)`, and `(0, 1)`, `(1, 0)`
have parity `(p₀₁, p₀₁)`. -/
def HasComponentMirrorParity (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {N₁ N₂ : ℕ}
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  SymmetricDFT.IsMirrorSymmetric2D p₀₀ p₀₀ (fun p ↦ ε p 0 0) ∧
    SymmetricDFT.IsMirrorSymmetric2D p₁₁ p₁₁ (fun p ↦ ε p 1 1) ∧
    SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 0 1) ∧
    SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 1 0)

theorem HasComponentMirrorParity_def (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {N₁ N₂ : ℕ}
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasComponentMirrorParity p₀₀ p₁₁ p₀₁ ε =
      (SymmetricDFT.IsMirrorSymmetric2D p₀₀ p₀₀ (fun p ↦ ε p 0 0) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₁₁ p₁₁ (fun p ↦ ε p 1 1) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 0 1) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 1 0)) := by rfl

@[grind =] theorem hasComponentMirrorParity_iff
    (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {N₁ N₂ : ℕ}
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasComponentMirrorParity p₀₀ p₁₁ p₀₁ ε ↔
      SymmetricDFT.IsMirrorSymmetric2D p₀₀ p₀₀ (fun p ↦ ε p 0 0) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₁₁ p₁₁ (fun p ↦ ε p 1 1) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 0 1) ∧
        SymmetricDFT.IsMirrorSymmetric2D p₀₁ p₀₁ (fun p ↦ ε p 1 0) := Iff.rfl

/-- PMUBC normal-loading mirror symmetry (`EE` on diagonal, `OO` on shear). -/
def HasPMUBCNormalSymm {N₁ N₂ : ℕ} (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  HasComponentMirrorParity .even .even .odd ε

theorem hasPMUBCNormalSymm_def {N₁ N₂ : ℕ} (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasPMUBCNormalSymm ε = HasComponentMirrorParity .even .even .odd ε := by rfl

@[grind =] theorem hasPMUBCNormalSymm_iff {N₁ N₂ : ℕ}
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasPMUBCNormalSymm ε ↔ HasComponentMirrorParity .even .even .odd ε := Iff.rfl

/-- PMUBC shear-loading mirror symmetry (`OO` on diagonal, `EE` on shear). -/
def HasPMUBCShearSymm {N₁ N₂ : ℕ} (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  HasComponentMirrorParity .odd .odd .even ε

theorem hasPMUBCShearSymm_def {N₁ N₂ : ℕ} (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasPMUBCShearSymm ε = HasComponentMirrorParity .odd .odd .even ε := by rfl

@[grind =] theorem hasPMUBCShearSymm_iff {N₁ N₂ : ℕ}
    (ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasPMUBCShearSymm ε ↔ HasComponentMirrorParity .odd .odd .even ε := Iff.rfl

/-- Axiswise even mirror symmetry on a 2D tensor or parameter field. -/
def IsAxisMirroredTensor {α : Type*} {N₁ N₂ : ℕ} (C : Fin N₁ × Fin N₂ → α) : Prop :=
  ∀ p : Fin N₁ × Fin N₂, C (Fin.rev p.1, p.2) = C p ∧ C (p.1, Fin.rev p.2) = C p

theorem isAxisMirroredTensor_def {α : Type*} {N₁ N₂ : ℕ} (C : Fin N₁ × Fin N₂ → α) :
    IsAxisMirroredTensor C =
      ∀ p : Fin N₁ × Fin N₂, C (Fin.rev p.1, p.2) = C p ∧ C (p.1, Fin.rev p.2) = C p := by rfl

@[grind =] theorem isAxisMirroredTensor_iff {α : Type*} {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → α) : IsAxisMirroredTensor C ↔
      ∀ p : Fin N₁ × Fin N₂, C (Fin.rev p.1, p.2) = C p ∧ C (p.1, Fin.rev p.2) = C p := Iff.rfl

/-- Quarter-domain mirror extension of `g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ`
to `Fin (2 * M₁) × Fin (2 * M₂)` with prescribed component mirror parities `(p₀₀, p₁₁, p₀₁)`. -/
def pmubcMirrorField (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {M₁ M₂ : ℕ}
    (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun p ↦ Matrix.of fun i j ↦ match i, j with
    | 0, 0 => SymmetricDFT.mirrorExtend2D p₀₀ p₀₀ (fun q ↦ g q 0 0) p
    | 0, 1 => SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 0 1) p
    | 1, 0 => SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 1 0) p
    | 1, 1 => SymmetricDFT.mirrorExtend2D p₁₁ p₁₁ (fun q ↦ g q 1 1) p

theorem pmubcMirrorField_def (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {M₁ M₂ : ℕ}
    (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    pmubcMirrorField p₀₀ p₁₁ p₀₁ g = fun p ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => SymmetricDFT.mirrorExtend2D p₀₀ p₀₀ (fun q ↦ g q 0 0) p
      | 0, 1 => SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 0 1) p
      | 1, 0 => SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 1 0) p
      | 1, 1 => SymmetricDFT.mirrorExtend2D p₁₁ p₁₁ (fun q ↦ g q 1 1) p := by rfl

@[simp, grind =] theorem pmubcMirrorField_apply_00 (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin (2 * M₁) × Fin (2 * M₂)) :
    pmubcMirrorField p₀₀ p₁₁ p₀₁ g p 0 0 =
      SymmetricDFT.mirrorExtend2D p₀₀ p₀₀ (fun q ↦ g q 0 0) p := by rfl

@[simp, grind =] theorem pmubcMirrorField_apply_11 (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin (2 * M₁) × Fin (2 * M₂)) :
    pmubcMirrorField p₀₀ p₁₁ p₀₁ g p 1 1 =
      SymmetricDFT.mirrorExtend2D p₁₁ p₁₁ (fun q ↦ g q 1 1) p := by rfl

@[simp, grind =] theorem pmubcMirrorField_apply_01 (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin (2 * M₁) × Fin (2 * M₂)) :
    pmubcMirrorField p₀₀ p₁₁ p₀₁ g p 0 1 =
      SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 0 1) p := by rfl

@[simp, grind =] theorem pmubcMirrorField_apply_10 (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin (2 * M₁) × Fin (2 * M₂)) :
    pmubcMirrorField p₀₀ p₁₁ p₀₁ g p 1 0 =
      SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 1 0) p := by rfl

theorem hasComponentMirrorParity_pmubcMirrorField (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    HasComponentMirrorParity p₀₀ p₁₁ p₀₁ (pmubcMirrorField p₀₀ p₁₁ p₀₁ g) :=
  ⟨by simpa using SymmetricDFT.isMirrorSymmetric2D_mirrorExtend2D p₀₀ p₀₀ (fun q ↦ g q 0 0),
   by simpa using SymmetricDFT.isMirrorSymmetric2D_mirrorExtend2D p₁₁ p₁₁ (fun q ↦ g q 1 1),
   by simpa using SymmetricDFT.isMirrorSymmetric2D_mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 0 1),
   by simpa using SymmetricDFT.isMirrorSymmetric2D_mirrorExtend2D p₀₁ p₀₁ (fun q ↦ g q 1 0)⟩

theorem isSymm_pmubcMirrorField (p₀₀ p₁₁ p₀₁ : SymmetricDFT.MirrorParity) {M₁ M₂ : ℕ}
    {g : Fin M₁ × Fin M₂ → Matrix (Fin 2) (Fin 2) ℝ} (hg : ∀ q, (g q).IsSymm)
    (p : Fin (2 * M₁) × Fin (2 * M₂)) : (pmubcMirrorField p₀₀ p₁₁ p₀₁ g p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact congrArg (SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ · p) (funext fun q ↦ (hg q).apply 0 1)
  · exact congrArg (SymmetricDFT.mirrorExtend2D p₀₁ p₀₁ · p)
      (funext fun q ↦ ((hg q).apply 0 1).symm)
  · rfl

/-- Quarter-domain even-even mirrored stiffness field on `Fin (2 * M₁) × Fin (2 * M₂)`. -/
def pmubcMirrorStiffness {α : Type*} {M₁ M₂ : ℕ} (C₀ : Fin M₁ × Fin M₂ → α) :
    Fin (2 * M₁) × Fin (2 * M₂) → α := fun p ↦ C₀
  (if h₁ : p.1.val < M₁ then ⟨p.1.val, h₁⟩ else ⟨2 * M₁ - 1 - p.1.val, by omega⟩,
   if h₂ : p.2.val < M₂ then ⟨p.2.val, h₂⟩ else ⟨2 * M₂ - 1 - p.2.val, by omega⟩)

theorem pmubcMirrorStiffness_def {α : Type*} {M₁ M₂ : ℕ} (C₀ : Fin M₁ × Fin M₂ → α) :
    pmubcMirrorStiffness C₀ = fun p ↦ C₀
      (if h₁ : p.1.val < M₁ then ⟨p.1.val, h₁⟩ else ⟨2 * M₁ - 1 - p.1.val, by omega⟩,
       if h₂ : p.2.val < M₂ then ⟨p.2.val, h₂⟩ else ⟨2 * M₂ - 1 - p.2.val, by omega⟩) := by rfl

private lemma mirror_idx_rev {M : ℕ} (j : Fin (2 * M)) :
    (if h : (Fin.rev j).val < M then ⟨(Fin.rev j).val, h⟩
      else ⟨2 * M - 1 - (Fin.rev j).val, by omega⟩ : Fin M) =
      if h : j.val < M then ⟨j.val, h⟩ else ⟨2 * M - 1 - j.val, by omega⟩ := by
  have hrev : (Fin.rev j).val = 2 * M - 1 - j.val := by rw [Fin.val_rev]; omega
  by_cases hj : j.val < M
  · simp only [hj, ↓reduceDIte, show ¬ (Fin.rev j).val < M by omega]; ext; dsimp only; omega
  · simp only [hj, ↓reduceDIte, show (Fin.rev j).val < M by omega]; ext; dsimp only; omega

theorem isAxisMirroredTensor_pmubcMirrorStiffness {α : Type*} {M₁ M₂ : ℕ}
    (C₀ : Fin M₁ × Fin M₂ → α) : IsAxisMirroredTensor (pmubcMirrorStiffness C₀) := fun p ↦
  ⟨congrArg C₀ (Prod.ext (mirror_idx_rev p.1) rfl),
   congrArg C₀ (Prod.ext rfl (mirror_idx_rev p.2))⟩

/-- Absence of normal–shear cross-coupling in a 2D fourth-order elasticity tensor. -/
def HasOrthotropicZeroCoupling (C : Elasticity.FourthOrderTensor (Fin 2)) : Prop :=
  C 0 0 0 1 = 0 ∧ C 0 0 1 0 = 0 ∧ C 1 1 0 1 = 0 ∧ C 1 1 1 0 = 0 ∧
    C 0 1 0 0 = 0 ∧ C 0 1 1 1 = 0 ∧ C 1 0 0 0 = 0 ∧ C 1 0 1 1 = 0

theorem hasOrthotropicZeroCoupling_def (C : Elasticity.FourthOrderTensor (Fin 2)) :
    HasOrthotropicZeroCoupling C = (C 0 0 0 1 = 0 ∧ C 0 0 1 0 = 0 ∧ C 1 1 0 1 = 0 ∧
      C 1 1 1 0 = 0 ∧ C 0 1 0 0 = 0 ∧ C 0 1 1 1 = 0 ∧ C 1 0 0 0 = 0 ∧ C 1 0 1 1 = 0) := by rfl

@[grind =] theorem hasOrthotropicZeroCoupling_iff
    (C : Elasticity.FourthOrderTensor (Fin 2)) : HasOrthotropicZeroCoupling C ↔
      C 0 0 0 1 = 0 ∧ C 0 0 1 0 = 0 ∧ C 1 1 0 1 = 0 ∧ C 1 1 1 0 = 0 ∧
      C 0 1 0 0 = 0 ∧ C 0 1 1 1 = 0 ∧ C 1 0 0 0 = 0 ∧ C 1 0 1 1 = 0 := Iff.rfl

theorem hasOrthotropicZeroCoupling_hooke2D (lam mu : ℝ) :
    HasOrthotropicZeroCoupling (hooke2D lam mu) := by
  simp [hasOrthotropicZeroCoupling_iff, hooke2D_apply]

theorem hasOrthotropicZeroCoupling_sub {C₁ C₂ : Elasticity.FourthOrderTensor (Fin 2)}
    (h1 : HasOrthotropicZeroCoupling C₁) (h2 : HasOrthotropicZeroCoupling C₂) :
    HasOrthotropicZeroCoupling (C₁ - C₂) := by
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases h2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]

theorem hasOrthotropicZeroCoupling_pmubcMirrorStiffness {M₁ M₂ : ℕ}
    {C₀ : Fin M₁ × Fin M₂ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ q, HasOrthotropicZeroCoupling (C₀ q)) (p : Fin (2 * M₁) × Fin (2 * M₂)) :
    HasOrthotropicZeroCoupling (pmubcMirrorStiffness C₀ p) := hC _

/-- Any axis-mirrored orthotropic stiffness field maps symmetric-parity strain fields (`pn` on
normal, `ps` on shear) to `polarizationField lam0 mu0 C ε` of the exact same parity. -/
theorem polarizationField_hasComponentMirrorParity {pn ps : SymmetricDFT.MirrorParity}
    (lam0 mu0 : ℝ) {N₁ N₂ : ℕ} {C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC_mir : IsAxisMirroredTensor C) (hC_orth : ∀ p, HasOrthotropicZeroCoupling (C p))
    {ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hε : HasComponentMirrorParity pn pn ps ε) :
    HasComponentMirrorParity pn pn ps (polarizationField lam0 mu0 C ε) := by
  rcases hε with ⟨h00, h11, h01, h10⟩
  obtain ⟨h00₁, h00₂⟩ := (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mp h00
  obtain ⟨h11₁, h11₂⟩ := (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mp h11
  obtain ⟨h01₁, h01₂⟩ := (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mp h01
  obtain ⟨h10₁, h10₂⟩ := (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mp h10
  have hD : ∀ p, HasOrthotropicZeroCoupling (C p - hooke2D lam0 mu0) :=
    fun p ↦ hasOrthotropicZeroCoupling_sub (hC_orth p) (hasOrthotropicZeroCoupling_hooke2D _ _)
  have hM1 : ∀ j₁ j₂, C (j₁, j₂) - hooke2D lam0 mu0 = C (Fin.rev j₁, j₂) - hooke2D lam0 mu0 :=
    fun j₁ j₂ ↦ by rw [(hC_mir (j₁, j₂)).1]
  have hM2 : ∀ j₁ j₂, C (j₁, j₂) - hooke2D lam0 mu0 = C (j₁, Fin.rev j₂) - hooke2D lam0 mu0 :=
    fun j₁ j₂ ↦ by rw [(hC_mir (j₁, j₂)).2]
  have hpol : ∀ p i j, polarizationField lam0 mu0 C ε p i j = match i, j with
      | 0, 0 => (C p - hooke2D lam0 mu0) 0 0 0 0 * ε p 0 0 +
          (C p - hooke2D lam0 mu0) 0 0 1 1 * ε p 1 1
      | 1, 1 => (C p - hooke2D lam0 mu0) 1 1 0 0 * ε p 0 0 +
          (C p - hooke2D lam0 mu0) 1 1 1 1 * ε p 1 1
      | 0, 1 => (C p - hooke2D lam0 mu0) 0 1 0 1 * ε p 0 1 +
          (C p - hooke2D lam0 mu0) 0 1 1 0 * ε p 1 0
      | 1, 0 => (C p - hooke2D lam0 mu0) 1 0 0 1 * ε p 0 1 +
          (C p - hooke2D lam0 mu0) 1 0 1 0 * ε p 1 0 := by
    intro p i j; have hz := (hasOrthotropicZeroCoupling_iff _).mp (hD p)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, polarizationField_apply,
        Elasticity.applyMatrix_apply, Fin.sum_univ_two, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
        hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2, zero_mul, zero_add,
        add_zero]
  refine ⟨(SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mpr ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩,
    (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mpr ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩,
    (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mpr ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩,
    (SymmetricDFT.isMirrorSymmetric2D_iff _ _ _).mpr ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩⟩ <;>
    simp only [hpol]
  · rw [hM1 j₁ j₂, h00₁ j₁ j₂, h11₁ j₁ j₂]; ring
  · rw [hM2 j₁ j₂, h00₂ j₁ j₂, h11₂ j₁ j₂]; ring
  · rw [hM1 j₁ j₂, h00₁ j₁ j₂, h11₁ j₁ j₂]; ring
  · rw [hM2 j₁ j₂, h00₂ j₁ j₂, h11₂ j₁ j₂]; ring
  · rw [hM1 j₁ j₂, h01₁ j₁ j₂, h10₁ j₁ j₂]; ring
  · rw [hM2 j₁ j₂, h01₂ j₁ j₂, h10₂ j₁ j₂]; ring
  · rw [hM1 j₁ j₂, h01₁ j₁ j₂, h10₁ j₁ j₂]; ring
  · rw [hM2 j₁ j₂, h01₂ j₁ j₂, h10₂ j₁ j₂]; ring

theorem polarizationField_pmubcNormalSymm (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    {C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC_mir : IsAxisMirroredTensor C) (hC_orth : ∀ p, HasOrthotropicZeroCoupling (C p))
    {ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hε : HasPMUBCNormalSymm ε) :
    HasPMUBCNormalSymm (polarizationField lam0 mu0 C ε) :=
  polarizationField_hasComponentMirrorParity lam0 mu0 hC_mir hC_orth hε

theorem polarizationField_pmubcShearSymm (lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    {C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC_mir : IsAxisMirroredTensor C) (hC_orth : ∀ p, HasOrthotropicZeroCoupling (C p))
    {ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hε : HasPMUBCShearSymm ε) :
    HasPMUBCShearSymm (polarizationField lam0 mu0 C ε) :=
  polarizationField_hasComponentMirrorParity lam0 mu0 hC_mir hC_orth hε

theorem polarizationField_hooke2D_hasComponentMirrorParity {pn ps : SymmetricDFT.MirrorParity}
    (lam0 mu0 : ℝ) {N₁ N₂ : ℕ} {lam mu : Fin N₁ × Fin N₂ → ℝ}
    (hlam : IsAxisMirroredTensor lam) (hmu : IsAxisMirroredTensor mu)
    {ε : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hε : HasComponentMirrorParity pn pn ps ε) :
    HasComponentMirrorParity pn pn ps
      (polarizationField lam0 mu0 (fun p ↦ hooke2D (lam p) (mu p)) ε) :=
  polarizationField_hasComponentMirrorParity lam0 mu0
    (fun p ↦ ⟨by rw [(hlam p).1, (hmu p).1], by rw [(hlam p).2, (hmu p).2]⟩)
    (fun _ ↦ hasOrthotropicZeroCoupling_hooke2D _ _) hε

private lemma mirrorPhaseFactor2D_odd_odd_eq (N₁ N₂ k₁ k₂ : ℕ) :
    SymmetricDFT.mirrorPhaseFactor2D .odd .odd N₁ N₂ k₁ k₂ =
      -(SymmetricDFT.mirrorPhaseFactor .even N₁ k₁ *
        SymmetricDFT.mirrorPhaseFactor .even N₂ k₂) := by
  rw [SymmetricDFT.mirrorPhaseFactor2D_def, SymmetricDFT.mirrorPhaseFactor_odd_eq,
    SymmetricDFT.mirrorPhaseFactor_odd_eq]
  calc ((-Complex.I) * SymmetricDFT.mirrorPhaseFactor .even N₁ k₁) *
        ((-Complex.I) * SymmetricDFT.mirrorPhaseFactor .even N₂ k₂)
      = (Complex.I * Complex.I) * (SymmetricDFT.mirrorPhaseFactor .even N₁ k₁ *
          SymmetricDFT.mirrorPhaseFactor .even N₂ k₂) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- **Common Spectral Ray Theorem (PMUBC normal/shear load cases)**: on any even grid
`Fin (2 * M₁) × Fin (2 * M₂)`, whenever `τ` satisfies `HasPMUBCNormalSymm` or `HasPMUBCShearSymm`,
every matrix entry `(i, j)` of `dftField2D (fun p ↦ (τ p).map Complex.ofReal) (k₁, k₂)` lies on
the same complex ray `u_E(k₁, k₂) * ℝ`. -/
theorem dftField2D_pmubc_div_phase_im_eq_zero {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ}
    (hτ : HasPMUBCNormalSymm τ ∨ HasPMUBCShearSymm τ)
    (k : Fin (2 * M₁) × Fin (2 * M₂)) (i j : Fin 2) :
    (dftField2D (fun p ↦ (τ p).map Complex.ofReal) k i j /
      (SymmetricDFT.mirrorPhaseFactor .even (2 * M₁) k.1.val *
        SymmetricDFT.mirrorPhaseFactor .even (2 * M₂) k.2.val)).im = 0 := by
  set uE : ℂ := SymmetricDFT.mirrorPhaseFactor .even (2 * M₁) k.1.val *
    SymmetricDFT.mirrorPhaseFactor .even (2 * M₂) k.2.val
  have huE_ne : uE ≠ 0 := mul_ne_zero (SymmetricDFT.mirrorPhaseFactor_ne_zero .even _ _)
    (SymmetricDFT.mirrorPhaseFactor_ne_zero .even _ _)
  have heven : ∀ f, SymmetricDFT.IsMirrorSymmetric2D .even .even f →
      ((Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k / uE).im = 0 :=
    fun f hf ↦ by
      rw [SymmetricDFT.unitaryDFT2D_mirrorSymmetric hf k, SymmetricDFT.mirrorPhaseFactor2D_def]
      change (uE * (SymmetricDFT.mirrorReducedCoeff2D .even .even f k : ℂ) / uE).im = 0
      rw [mul_div_cancel_left₀ _ huE_ne, Complex.ofReal_im]
  have hodd : ∀ f, SymmetricDFT.IsMirrorSymmetric2D .odd .odd f →
      ((Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k / uE).im = 0 :=
    fun f hf ↦ by
      rw [SymmetricDFT.unitaryDFT2D_mirrorSymmetric hf k, mirrorPhaseFactor2D_odd_odd_eq]
      change ((-uE) * (SymmetricDFT.mirrorReducedCoeff2D .odd .odd f k : ℂ) / uE).im = 0
      rw [neg_mul, neg_div, mul_div_cancel_left₀ _ huE_ne, Complex.neg_im, Complex.ofReal_im,
        neg_zero]
  rw [dftField2D_apply]
  rcases hτ with ⟨h00, h11, h01, h10⟩ | ⟨h00, h11, h01, h10⟩ <;> fin_cases i <;> fin_cases j <;>
    first | exact heven _ h00 | exact heven _ h11 | exact heven _ h01 | exact heven _ h10 |
      exact hodd _ h00 | exact hodd _ h11 | exact hodd _ h01 | exact hodd _ h10

private lemma unitaryDFT1D_mulVec_rev (N : ℕ) [NeZero N] (z : Fin N → ℂ) (k : Fin N) :
    (Matrix.unitaryDFT1D N *ᵥ (fun j ↦ z (Fin.rev j))) k =
      Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) *
        (Matrix.unitaryDFT1D N *ᵥ z) (-k) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Fintype.sum_equiv Fin.revPerm (fun j ↦ Matrix.unitaryDFT1D N k j * z (Fin.rev j))
    (fun j ↦ Matrix.unitaryDFT1D N k (Fin.rev j) * z j) fun j ↦ by simp [Fin.revPerm]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
    have hrev_val : ((Fin.rev j).val : ℂ) = (N : ℂ) - 1 - (j.val : ℂ) := by
      rw [Fin.val_rev, Nat.cast_sub j.isLt]; push_cast; ring
    have hneg_val : ((-k).val : ℂ) = (N : ℂ) - (k.val : ℂ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]; exact_mod_cast Nat.cast_sub k.isLt.le
    have e1 : Complex.exp (-(k.val : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 := by
      simpa using Complex.exp_int_mul_two_pi_mul_I (-(k.val : ℤ))
    have e2 : Complex.exp (-(j.val : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 := by
      simpa using Complex.exp_int_mul_two_pi_mul_I (-(j.val : ℤ))
    have h1 : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * ((N : ℂ) - 1 - (j.val : ℂ)) / (N : ℂ)) =
        -(k.val : ℂ) * (2 * ↑Real.pi * Complex.I) + (2 * ↑Real.pi * Complex.I * (k.val : ℂ) /
          (N : ℂ) + 2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
      field_simp [hN0]; ring
    have h2 : 2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ) +
        -(2 * ↑Real.pi * Complex.I * ((N : ℂ) - (k.val : ℂ)) * (j.val : ℂ) / (N : ℂ)) =
        -(j.val : ℂ) * (2 * ↑Real.pi * Complex.I) + (2 * ↑Real.pi * Complex.I * (k.val : ℂ) /
          (N : ℂ) + 2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
      field_simp [hN0]; ring
    rw [hrev_val, hneg_val, show Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
        ((N : ℂ) - 1 - (j.val : ℂ)) / (N : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * ((N : ℂ) - (k.val : ℂ)) *
            (j.val : ℂ) / (N : ℂ))) by
      rw [← Complex.exp_add, h1, h2]; simp only [Complex.exp_add, e1, e2]]; ring

private lemma unitaryDFT2D_mulVec_iter (N₁ N₂ : ℕ) (w : Fin N₁ × Fin N₂ → ℂ) (q : Fin N₁ × Fin N₂) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ w) q =
      (Matrix.unitaryDFT1D N₁ *ᵥ
        (fun j₁ ↦ (Matrix.unitaryDFT1D N₂ *ᵥ (fun j₂ ↦ w (j₁, j₂))) q.2)) q.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT2D_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

private lemma unitaryDFT2D_mulVec_rev_fst (N₁ N₂ : ℕ) [NeZero N₁]
    (z : Fin N₁ × Fin N₂ → ℂ) (k : Fin N₁ × Fin N₂) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ z (Fin.rev p.1, p.2))) k =
      Complex.exp (2 * ↑Real.pi * Complex.I * (k.1.val : ℂ) / (N₁ : ℂ)) *
        (Matrix.unitaryDFT2D N₁ N₂ *ᵥ z) (-k.1, k.2) := by
  rw [unitaryDFT2D_mulVec_iter, unitaryDFT2D_mulVec_iter]
  exact unitaryDFT1D_mulVec_rev N₁ (fun j₁ ↦ (Matrix.unitaryDFT1D N₂ *ᵥ (fun j₂ ↦ z (j₁, j₂))) k.2)
    k.1

private lemma unitaryDFT2D_mulVec_rev_snd (N₁ N₂ : ℕ) [NeZero N₂]
    (z : Fin N₁ × Fin N₂ → ℂ) (k : Fin N₁ × Fin N₂) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ z (p.1, Fin.rev p.2))) k =
      Complex.exp (2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) / (N₂ : ℂ)) *
        (Matrix.unitaryDFT2D N₁ N₂ *ᵥ z) (k.1, -k.2) := by
  rw [unitaryDFT2D_mulVec_iter, unitaryDFT2D_mulVec_iter]
  have hinner : (fun j₁ ↦ (Matrix.unitaryDFT1D N₂ *ᵥ (fun j₂ ↦ z (j₁, Fin.rev j₂))) k.2) =
      fun j₁ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) / (N₂ : ℂ)) *
        (Matrix.unitaryDFT1D N₂ *ᵥ (fun j₂ ↦ z (j₁, j₂))) (-k.2) :=
    funext fun j₁ ↦ unitaryDFT1D_mulVec_rev N₂ (fun j₂ ↦ z (j₁, j₂)) k.2
  rw [hinner]; simp only [Matrix.mulVec, dotProduct]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ by ring

private lemma mirror_axis_iff_unitaryDFT2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (p : SymmetricDFT.MirrorParity) (f : Fin N₁ × Fin N₂ → ℝ)
    (rev negK : Fin N₁ × Fin N₂ → Fin N₁ × Fin N₂) (hrev : ∀ q, rev (rev q) = q)
    (phase : Fin N₁ × Fin N₂ → ℂ)
    (hDFT : ∀ z k, (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ z (rev q))) k =
      phase k * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ z) (negK k)) :
    (∀ q, f q = p.sign * f (rev q)) ↔
      ∀ k, phase k * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ (f q : ℂ))) (negK k) =
        (p.sign : ℂ) * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ (f q : ℂ))) k := by
  have hinj : ∀ x y : Fin N₁ × Fin N₂ → ℂ,
      Matrix.unitaryDFT2D N₁ N₂ *ᵥ x = Matrix.unitaryDFT2D N₁ N₂ *ᵥ y ↔ x = y := fun x y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hmul := congrArg ((Matrix.unitaryDFT2D N₁ N₂)ᴴ *ᵥ ·) h
    simpa only [Matrix.unitaryDFT2D_conjTranspose_mulVec_self] using hmul
  have hsmul : ∀ c : ℂ, (fun k ↦ c * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ (f q : ℂ))) k) =
      Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ c * (f q : ℂ)) := fun c ↦ by
    ext k; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hfun : (fun k ↦ phase k * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ (f q : ℂ))) (negK k)) =
      Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun q ↦ (f (rev q) : ℂ)) := funext fun k ↦ (hDFT _ k).symm
  refine ⟨fun hf k ↦ ?_, fun hk q ↦ ?_⟩
  · have heq : (fun q ↦ (f (rev q) : ℂ)) = fun q ↦ (p.sign : ℂ) * (f q : ℂ) := by
      ext q; have hj := hf (rev q); rw [hrev q] at hj; exact_mod_cast hj
    have hm := congrFun (congrArg (Matrix.unitaryDFT2D N₁ N₂ *ᵥ ·) heq) k
    rw [← hfun, ← hsmul] at hm; exact hm
  · have hm : Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun r ↦ (f (rev r) : ℂ)) =
        Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun r ↦ (p.sign : ℂ) * (f r : ℂ)) := by
      ext k; rw [← hfun, ← hsmul]; exact hk k
    have hr : f (rev q) = p.sign * f q := by exact_mod_cast congrFun ((hinj _ _).mp hm) q
    calc f q = p.sign ^ 2 * f q := by rw [p.sign_sq, one_mul]
      _ = p.sign * f (rev q) := by rw [hr]; ring

private lemma isMirrorSymmetric2D_iff_unitaryDFT2D (p₁ p₂ : SymmetricDFT.MirrorParity)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (f : Fin N₁ × Fin N₂ → ℝ) :
    SymmetricDFT.IsMirrorSymmetric2D p₁ p₂ f ↔
      (∀ k : Fin N₁ × Fin N₂,
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.1.val : ℂ) / (N₁ : ℂ)) *
          (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ (f p : ℂ))) (-k.1, k.2) =
          (p₁.sign : ℂ) * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ (f p : ℂ))) k) ∧
      (∀ k : Fin N₁ × Fin N₂,
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) / (N₂ : ℂ)) *
          (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ (f p : ℂ))) (k.1, -k.2) =
          (p₂.sign : ℂ) * (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ (f p : ℂ))) k) := by
  rw [SymmetricDFT.isMirrorSymmetric2D_iff]
  exact and_congr
    (Prod.forall.symm.trans (mirror_axis_iff_unitaryDFT2D p₁ f (fun q ↦ (Fin.rev q.1, q.2))
      (fun k ↦ (-k.1, k.2)) (fun ⟨a, b⟩ ↦ by simp)
      (fun k ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (k.1.val : ℂ) / (N₁ : ℂ)))
      (unitaryDFT2D_mulVec_rev_fst N₁ N₂)))
    (Prod.forall.symm.trans (mirror_axis_iff_unitaryDFT2D p₂ f (fun q ↦ (q.1, Fin.rev q.2))
      (fun k ↦ (k.1, -k.2)) (fun ⟨a, b⟩ ↦ by simp)
      (fun k ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) / (N₂ : ℂ)))
      (unitaryDFT2D_mulVec_rev_snd N₁ N₂)))

private def flipOffDiag (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then A i j else -A i j

private lemma flipOffDiag_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    flipOffDiag A i j = if i = j then A i j else -A i j := rfl

private lemma greenSymbol_flip_fst_entry (κ₀ μ₀ ξ₀ ξ₁ : ℝ) (a b c d : Fin 2) :
    Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![-ξ₀, ξ₁] a b c d =
      (if a = b ↔ c = d then (1 : ℝ) else -1) *
        Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, ξ₁] a b c d := by
  simp only [Elasticity.greenSymbol_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Elasticity.outerProd_apply, Elasticity.psiVec_apply, Elasticity.greenAlpha0_def,
    Elasticity.greenBeta0_def, dotProduct, Fin.sum_univ_two, Nat.cast_ofNat]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (conv_lhs => norm_num [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, iff_self, true_iff,
      false_iff, eq_self_iff_true, zero_ne_one, one_ne_zero]) <;>
    (conv_rhs => norm_num [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, iff_self, true_iff,
      false_iff, eq_self_iff_true, zero_ne_one, one_ne_zero]) <;>
    ring

private lemma greenSymbol_flip_fst_applyMatrixComplex (κ₀ μ₀ ξ₀ ξ₁ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![-ξ₀, ξ₁])
        (flipOffDiag A) =
      flipOffDiag
        (Elasticity.applyMatrixComplex (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, ξ₁]) A) := by
  ext i j
  simp only [Elasticity.applyMatrixComplex_apply, flipOffDiag_apply, Fin.sum_univ_two,
    greenSymbol_flip_fst_entry]
  fin_cases i <;> fin_cases j <;>
    (conv_lhs => norm_num [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, iff_self,
      true_iff, false_iff, eq_self_iff_true, zero_ne_one, one_ne_zero]) <;>
    (conv_rhs => norm_num [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, iff_self,
      true_iff, false_iff, eq_self_iff_true, zero_ne_one, one_ne_zero]) <;>
    ring

private lemma greenSymbol_flip_snd_applyMatrixComplex (κ₀ μ₀ ξ₀ ξ₁ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, -ξ₁])
        (flipOffDiag A) =
      flipOffDiag
        (Elasticity.applyMatrixComplex (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, ξ₁]) A) := by
  have hneg : ![-ξ₀, ξ₁] = -(![ξ₀, -ξ₁] : Fin 2 → ℝ) := by ext i; fin_cases i <;> simp
  have hev := Elasticity.greenSymbol_neg κ₀ μ₀ ![ξ₀, -ξ₁]
  rw [← hneg] at hev; rw [← hev]; exact greenSymbol_flip_fst_applyMatrixComplex κ₀ μ₀ ξ₀ ξ₁ A

private lemma hasOrthotropicZeroCoupling_greenSymbol_avg_fst (κ₀ μ₀ ξ₀ ξ₁ : ℝ) :
    HasOrthotropicZeroCoupling ((1 / 2 : ℝ) • (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, ξ₁] +
      Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![-ξ₀, ξ₁])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, greenSymbol_flip_fst_entry]; norm_num

private lemma hasOrthotropicZeroCoupling_greenSymbol_avg_snd (κ₀ μ₀ ξ₀ ξ₁ : ℝ) :
    HasOrthotropicZeroCoupling ((1 / 2 : ℝ) • (Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, ξ₁] +
      Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, -ξ₁])) := by
  have hneg : ![-ξ₀, ξ₁] = -(![ξ₀, -ξ₁] : Fin 2 → ℝ) := by ext i; fin_cases i <;> simp
  have hev : Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![ξ₀, -ξ₁] =
      Elasticity.greenSymbol (d := 2) κ₀ μ₀ ![-ξ₀, ξ₁] := by
    rw [hneg, Elasticity.greenSymbol_neg]
  rw [hev]; exact hasOrthotropicZeroCoupling_greenSymbol_avg_fst κ₀ μ₀ ξ₀ ξ₁

private lemma applyMatrixComplex_flipOffDiag_of_orth {G : Elasticity.FourthOrderTensor (Fin 2)}
    (hG : HasOrthotropicZeroCoupling G) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex G (flipOffDiag A) =
      flipOffDiag (Elasticity.applyMatrixComplex G A) := by
  rcases hG with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  ext i j; simp only [Elasticity.applyMatrixComplex_apply, flipOffDiag_apply, Fin.sum_univ_two]
  revert i j; rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> (rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩)
  · simp only [ite_true, zero_ne_one, ite_false, a1, a2, Complex.ofReal_zero]; ring
  · simp only [zero_ne_one, ite_false, ite_true, one_ne_zero, a5, a6, Complex.ofReal_zero]; ring
  · simp only [one_ne_zero, ite_false, ite_true, zero_ne_one, a7, a8, Complex.ofReal_zero]; ring
  · simp only [ite_true, one_ne_zero, ite_false, a3, a4, Complex.ofReal_zero]; ring

private lemma neg_fin_val_ne {M : ℕ} [NeZero M] {k : Fin (2 * M)} (hk : k.val ≠ M) :
    (-k).val ≠ M := fun heq ↦ hk <| by
  have h := neg_eq_self_of_two_mul_eq (by omega : 2 * (-k).val = 2 * M)
  rw [neg_neg] at h; rw [h, heq]

private lemma hasOrthotropicZeroCoupling_greenSymbolDFT2D_mid (L₁ L₂ lam0 mu0 : ℝ)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (k₁ : Fin (2 * M₁)) (k₂ : Fin (2 * M₂))
    (h : (k₁.val = M₁ ∧ k₂.val ≠ M₂) ∨ (k₁.val ≠ M₁ ∧ k₂.val = M₂)) :
    HasOrthotropicZeroCoupling (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, k₂)) := by
  have hvec0 : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (k₁, k₂) =
      ![dftFreq1D L₁ (2 * M₁) k₁, dftFreq1D L₂ (2 * M₂) k₂] := by ext i; fin_cases i <;> simp
  rcases h with ⟨hk₁, hk₂⟩ | ⟨hk₁, hk₂⟩
  · have hneg₁ : -k₁ = k₁ := neg_eq_self_of_two_mul_eq (by omega)
    have hf2 : dftFreq1D L₂ (2 * M₂) (-k₂) = -dftFreq1D L₂ (2 * M₂) k₂ :=
      dftFreq1D_neg L₂ (2 * M₂) (by omega)
    have hvec : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (k₁, -k₂) =
        ![dftFreq1D L₁ (2 * M₁) k₁, -dftFreq1D L₂ (2 * M₂) k₂] := by
      ext i; fin_cases i <;> simp [hf2]
    rw [greenSymbolDFT2D_def, hneg₁, hvec0, hvec]
    exact hasOrthotropicZeroCoupling_greenSymbol_avg_snd (lam0 + mu0) mu0 _ _
  · have hneg₂ : -k₂ = k₂ := neg_eq_self_of_two_mul_eq (by omega)
    have hf1 : dftFreq1D L₁ (2 * M₁) (-k₁) = -dftFreq1D L₁ (2 * M₁) k₁ :=
      dftFreq1D_neg L₁ (2 * M₁) (by omega)
    have hvec : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (-k₁, k₂) =
        ![-dftFreq1D L₁ (2 * M₁) k₁, dftFreq1D L₂ (2 * M₂) k₂] := by
      ext i; fin_cases i <;> simp [hf1]
    rw [greenSymbolDFT2D_def, hneg₂, hvec0, hvec]
    exact hasOrthotropicZeroCoupling_greenSymbol_avg_fst (lam0 + mu0) mu0 _ _

private lemma greenSymbolDFT2D_flip_fst (L₁ L₂ lam0 mu0 : ℝ) {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] (k₁ : Fin (2 * M₁)) (k₂ : Fin (2 * M₂))
    (hk₁ : k₁.val ≠ M₁) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex
        (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (-k₁, k₂)) (flipOffDiag A) =
      flipOffDiag (Elasticity.applyMatrixComplex
        (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, k₂)) A) := by
  have hk₁' : 2 * k₁.val ≠ 2 * M₁ := by omega
  have hf1 := dftFreq1D_neg L₁ (2 * M₁) hk₁'
  by_cases hk₂ : k₂.val = M₂
  · have hG : greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (-k₁, k₂) =
        greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, k₂) := by
      rw [greenSymbolDFT2D_def, greenSymbolDFT2D_def, neg_neg,
        neg_eq_self_of_two_mul_eq (by omega : 2 * k₂.val = 2 * M₂), add_comm]
    rw [hG]
    exact applyMatrixComplex_flipOffDiag_of_orth
      (hasOrthotropicZeroCoupling_greenSymbolDFT2D_mid L₁ L₂ lam0 mu0 k₁ k₂ (Or.inr ⟨hk₁, hk₂⟩)) A
  · have hk₂' : 2 * k₂.val ≠ 2 * M₂ := by omega
    have hvec1 : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (-k₁, k₂) =
        ![-dftFreq1D L₁ (2 * M₁) k₁, dftFreq1D L₂ (2 * M₂) k₂] := by
      ext i; fin_cases i <;> simp [hf1]
    have hvec0 : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (k₁, k₂) =
        ![dftFreq1D L₁ (2 * M₁) k₁, dftFreq1D L₂ (2 * M₂) k₂] := by ext i; fin_cases i <;> simp
    have hneg_ne : 2 * (-k₁).val ≠ 2 * M₁ := by have := neg_fin_val_ne hk₁; omega
    rw [greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨hneg_ne, hk₂'⟩), hvec1,
      greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨hk₁', hk₂'⟩), hvec0]
    exact greenSymbol_flip_fst_applyMatrixComplex (lam0 + mu0) mu0 _ _ A

private lemma greenSymbolDFT2D_flip_snd (L₁ L₂ lam0 mu0 : ℝ) {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] (k₁ : Fin (2 * M₁)) (k₂ : Fin (2 * M₂))
    (hk₂ : k₂.val ≠ M₂) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex
        (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, -k₂)) (flipOffDiag A) =
      flipOffDiag (Elasticity.applyMatrixComplex
        (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, k₂)) A) := by
  have hk₂' : 2 * k₂.val ≠ 2 * M₂ := by omega
  have hf2 := dftFreq1D_neg L₂ (2 * M₂) hk₂'
  by_cases hk₁ : k₁.val = M₁
  · have hG : greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, -k₂) =
        greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) (k₁, k₂) := by
      rw [greenSymbolDFT2D_def, greenSymbolDFT2D_def,
        neg_eq_self_of_two_mul_eq (by omega : 2 * k₁.val = 2 * M₁), neg_neg, add_comm]
    rw [hG]
    exact applyMatrixComplex_flipOffDiag_of_orth
      (hasOrthotropicZeroCoupling_greenSymbolDFT2D_mid L₁ L₂ lam0 mu0 k₁ k₂ (Or.inl ⟨hk₁, hk₂⟩)) A
  · have hk₁' : 2 * k₁.val ≠ 2 * M₁ := by omega
    have hvec1 : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (k₁, -k₂) =
        ![dftFreq1D L₁ (2 * M₁) k₁, -dftFreq1D L₂ (2 * M₂) k₂] := by
      ext i; fin_cases i <;> simp [hf2]
    have hvec0 : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) (k₁, k₂) =
        ![dftFreq1D L₁ (2 * M₁) k₁, dftFreq1D L₂ (2 * M₂) k₂] := by ext i; fin_cases i <;> simp
    have hneg_ne : 2 * (-k₂).val ≠ 2 * M₂ := by have := neg_fin_val_ne hk₂; omega
    rw [greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨hk₁', hneg_ne⟩), hvec1,
      greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨hk₁', hk₂'⟩), hvec0]
    exact greenSymbol_flip_snd_applyMatrixComplex (lam0 + mu0) mu0 _ _ A

private lemma exp_nyquist_eq_neg_one (M : ℕ) [NeZero M] (k : Fin (2 * M)) (hk : k.val = M) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / ((2 * M : ℕ) : ℂ)) = -1 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [hk, show 2 * ↑Real.pi * Complex.I * (M : ℂ) / ((2 * M : ℕ) : ℂ) = ↑Real.pi * Complex.I by
    push_cast; field_simp [hM0], Complex.exp_pi_mul_I]

private lemma discreteGreenOp2D_dftField2D_eq (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    [NeZero N₁] [NeZero N₂] (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin N₁ × Fin N₂) (i j : Fin 2) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ (fun p ↦ (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p i j : ℂ))) k =
      Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
        (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k) i j := by
  have hfun : (fun p ↦ (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p i j : ℂ)) = fun p ↦
      discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p i j :=
    funext fun p ↦ congrFun (congrFun (discreteGreenOp2DComplex_ofReal L₁ L₂ lam0 mu0 τ p) i) j
  rw [hfun]
  simpa only [discreteGreenOp2DComplex_def, dftField2D_apply] using congrFun (congrFun (congrFun
    (dftField2D_idftField2D (fun m ↦ Elasticity.applyMatrixComplex
      (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ m)
      (dftField2D (fun q ↦ (τ q).map Complex.ofReal) m))) k) i) j

private lemma hasPMUBC_iff_dftField2D (pn ps : SymmetricDFT.MirrorParity)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hpn : ps.sign = -pn.sign)
    (f : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ) :
    HasComponentMirrorParity pn pn ps f ↔
      (∀ k : Fin (2 * M₁) × Fin (2 * M₂),
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.1.val : ℂ) / ((2 * M₁ : ℕ) : ℂ)) •
          dftField2D (fun p ↦ (f p).map Complex.ofReal) (-k.1, k.2) =
          (pn.sign : ℂ) • flipOffDiag (dftField2D (fun p ↦ (f p).map Complex.ofReal) k)) ∧
      (∀ k : Fin (2 * M₁) × Fin (2 * M₂),
        Complex.exp (2 * ↑Real.pi * Complex.I * (k.2.val : ℂ) / ((2 * M₂ : ℕ) : ℂ)) •
          dftField2D (fun p ↦ (f p).map Complex.ofReal) (k.1, -k.2) =
          (pn.sign : ℂ) • flipOffDiag (dftField2D (fun p ↦ (f p).map Complex.ofReal) k)) := by
  rw [hasComponentMirrorParity_iff, isMirrorSymmetric2D_iff_unitaryDFT2D pn pn,
    isMirrorSymmetric2D_iff_unitaryDFT2D pn pn, isMirrorSymmetric2D_iff_unitaryDFT2D ps ps,
    isMirrorSymmetric2D_iff_unitaryDFT2D ps ps]
  have hps_c : (ps.sign : ℂ) = -(pn.sign : ℂ) := by exact_mod_cast hpn
  have hentry : ∀ {z w : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ},
      (c • z = (pn.sign : ℂ) • flipOffDiag w) ↔
        (c * z 0 0 = (pn.sign : ℂ) * w 0 0 ∧ c * z 1 1 = (pn.sign : ℂ) * w 1 1 ∧
          c * z 0 1 = (ps.sign : ℂ) * w 0 1 ∧ c * z 1 0 = (ps.sign : ℂ) * w 1 0) := by
    intro z w c; refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h00, h11, h01, h10⟩ ↦ ?_⟩
    · simpa [flipOffDiag_apply] using congrFun (congrFun h 0) 0
    · simpa [flipOffDiag_apply] using congrFun (congrFun h 1) 1
    · have h' := congrFun (congrFun h 0) 1
      simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, zero_ne_one, ite_false] at h'
      rwa [mul_neg, ← neg_mul, ← hps_c] at h'
    · have h' := congrFun (congrFun h 1) 0
      simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, one_ne_zero, ite_false] at h'
      rwa [mul_neg, ← neg_mul, ← hps_c] at h'
    · ext i j; revert i j; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
        (rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩) <;>
        simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, ite_true,
          zero_ne_one, one_ne_zero, ite_false]
      · exact h00
      · rw [h01, hps_c, neg_mul]; ring
      · rw [h10, hps_c, neg_mul]; ring
      · exact h11
  simp only [hentry, dftField2D_apply, Matrix.map_apply]
  refine ⟨fun ⟨⟨h00a, h00b⟩, ⟨h11a, h11b⟩, ⟨h01a, h01b⟩, ⟨h10a, h10b⟩⟩ ↦
    ⟨fun k ↦ ⟨h00a k, h11a k, h01a k, h10a k⟩,
     fun k ↦ ⟨h00b k, h11b k, h01b k, h10b k⟩⟩, fun ⟨ha, hb⟩ ↦
    ⟨⟨fun k ↦ (ha k).1, fun k ↦ (hb k).1⟩,
     ⟨fun k ↦ (ha k).2.1, fun k ↦ (hb k).2.1⟩,
     ⟨fun k ↦ (ha k).2.2.1, fun k ↦ (hb k).2.2.1⟩,
     ⟨fun k ↦ (ha k).2.2.2, fun k ↦ (hb k).2.2.2⟩⟩⟩

private lemma applyMatrixComplex_smul_right (G : Elasticity.FourthOrderTensor (Fin 2)) (c : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Elasticity.applyMatrixComplex G (c • A) = c • Elasticity.applyMatrixComplex G A := by
  ext i j; simp only [Elasticity.applyMatrixComplex_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma hasPMUBC_discreteGreenOp2D_nyquist_iff (L₁ L₂ lam0 mu0 : ℝ)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (pn ps : SymmetricDFT.MirrorParity) (hpn : ps.sign = -pn.sign)
    (τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ)
    (hτ : HasComponentMirrorParity pn pn ps τ) :
    HasComponentMirrorParity pn pn ps (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) ↔
      (pn.sign : ℂ) • flipOffDiag (Elasticity.applyMatrixComplex
          (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩))
          (dftField2D (fun q ↦ (τ q).map Complex.ofReal)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩))) =
        -Elasticity.applyMatrixComplex
          (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩))
          (dftField2D (fun q ↦ (τ q).map Complex.ofReal)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩)) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁; have hM₂ : 0 < M₂ := NeZero.pos M₂
  set kNyq : Fin (2 * M₁) × Fin (2 * M₂) := (⟨M₁, by omega⟩, ⟨M₂, by omega⟩)
  set τHat := dftField2D (fun q ↦ (τ q).map Complex.ofReal)
  set xHat : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦
    Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) k) (τHat k)
  have hx_eq : dftField2D (fun p ↦ (discreteGreenOp2D L₁ L₂ lam0 mu0 τ p).map Complex.ofReal) =
      xHat := by
    ext k i j; rw [dftField2D_apply]; exact discreteGreenOp2D_dftField2D_eq L₁ L₂ lam0 mu0 τ k i j
  rcases (hasPMUBC_iff_dftField2D pn ps hpn τ).mp hτ with ⟨hτ1, hτ2⟩
  rw [hasPMUBC_iff_dftField2D pn ps hpn, hx_eq]
  set s : ℂ := (pn.sign : ℂ)
  have hmid : ∀ (k : Fin (2 * M₁) × Fin (2 * M₂)),
      ((k.1.val = M₁ ∧ k.2.val ≠ M₂) ∨ (k.1.val ≠ M₁ ∧ k.2.val = M₂)) →
      (s • flipOffDiag (τHat k) = -τHat k) → s • flipOffDiag (xHat k) = -xHat k := by
    intro k hk hτk; set G := greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) k
    calc s • flipOffDiag (Elasticity.applyMatrixComplex G (τHat k))
        = s • Elasticity.applyMatrixComplex G (flipOffDiag (τHat k)) := by
          rw [applyMatrixComplex_flipOffDiag_of_orth
            (hasOrthotropicZeroCoupling_greenSymbolDFT2D_mid L₁ L₂ lam0 mu0 k.1 k.2 hk)]
      _ = Elasticity.applyMatrixComplex G (s • flipOffDiag (τHat k)) :=
          (applyMatrixComplex_smul_right G s (flipOffDiag (τHat k))).symm
      _ = -Elasticity.applyMatrixComplex G (τHat k) := by
          rw [hτk, show -τHat k = (-1 : ℂ) • τHat k by ext i j; simp,
            applyMatrixComplex_smul_right]; simp
  constructor
  · rintro ⟨hx1, _⟩; have h1 := hx1 kNyq
    rw [neg_eq_self_of_two_mul_eq (rfl : 2 * kNyq.1.val = 2 * M₁),
      exp_nyquist_eq_neg_one M₁ kNyq.1 rfl] at h1
    change (-1 : ℂ) • xHat kNyq = s • flipOffDiag (xHat kNyq) at h1
    rw [← h1]; ext i j; simp [xHat]
  · intro hnyq
    have hnyq_eq : ∀ {w : Matrix (Fin 2) (Fin 2) ℂ},
        ((-1 : ℂ) • w = s • flipOffDiag w) ↔ (s • flipOffDiag w = -w) := fun {w} ↦ by
      rw [show (-1 : ℂ) • w = -w by ext i j; simp, eq_comm]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk1 : k.1.val = M₁
      · rw [neg_eq_self_of_two_mul_eq (by omega : 2 * k.1.val = 2 * M₁),
          exp_nyquist_eq_neg_one M₁ k.1 hk1, hnyq_eq]
        by_cases hk2 : k.2.val = M₂
        · rw [show k = kNyq from Prod.ext (Fin.ext hk1) (Fin.ext hk2)]; exact hnyq
        · refine hmid k (Or.inl ⟨hk1, hk2⟩) (hnyq_eq.mp ?_)
          have hk := hτ1 k; rwa [neg_eq_self_of_two_mul_eq (by omega : 2 * k.1.val = 2 * M₁),
            exp_nyquist_eq_neg_one M₁ k.1 hk1] at hk
      · simp only [xHat]; rw [← applyMatrixComplex_smul_right, hτ1 k,
          applyMatrixComplex_smul_right _ s (flipOffDiag _),
          greenSymbolDFT2D_flip_fst L₁ L₂ lam0 mu0 k.1 k.2 hk1]
    · by_cases hk2 : k.2.val = M₂
      · rw [neg_eq_self_of_two_mul_eq (by omega : 2 * k.2.val = 2 * M₂),
          exp_nyquist_eq_neg_one M₂ k.2 hk2, hnyq_eq]
        by_cases hk1 : k.1.val = M₁
        · rw [show k = kNyq from Prod.ext (Fin.ext hk1) (Fin.ext hk2)]; exact hnyq
        · refine hmid k (Or.inr ⟨hk1, hk2⟩) (hnyq_eq.mp ?_)
          have hk := hτ2 k; rwa [neg_eq_self_of_two_mul_eq (by omega : 2 * k.2.val = 2 * M₂),
            exp_nyquist_eq_neg_one M₂ k.2 hk2] at hk
      · simp only [xHat]; rw [← applyMatrixComplex_smul_right, hτ2 k,
          applyMatrixComplex_smul_right _ s (flipOffDiag _),
          greenSymbolDFT2D_flip_snd L₁ L₂ lam0 mu0 k.1 k.2 hk2]

private lemma greenSymbol2D_corner_0001_0111 {lam0 mu0 ξ₀ ξ₁ : ℝ}
    (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0) (hξ0 : ξ₀ ≠ 0) (hξ1 : ξ₁ ≠ 0) :
    let ξ : Fin 2 → ℝ := ![ξ₀, ξ₁]
    let c : ℝ := ξ₀ * ξ₁ / (2 * mu0 * (lam0 + 2 * mu0) * (ξ₀ ^ 2 + ξ₁ ^ 2) ^ 2)
    Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 0 0 0 1 =
        c * ((lam0 + 2 * mu0) * ξ₁ ^ 2 - lam0 * ξ₀ ^ 2) ∧
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ξ 1 1 0 1 =
        c * ((lam0 + 2 * mu0) * ξ₀ ^ 2 - lam0 * ξ₁ ^ 2) := by
  intro ξ c
  have hξ_ne : ξ ≠ 0 := fun h ↦ hξ0 (congrFun h 0)
  have hdot_sq : dotProduct ξ ξ = ξ₀ ^ 2 + ξ₁ ^ 2 := by simp [ξ, dotProduct, Fin.sum_univ_two, sq]
  have hdot_ne : ξ₀ ^ 2 + ξ₁ ^ 2 ≠ 0 := (add_pos (sq_pos_iff.mpr hξ0) (sq_pos_iff.mpr hξ1)).ne'
  have hden' : lam0 + mu0 * 2 ≠ 0 := by rwa [mul_comm]
  constructor <;>
    (rw [greenSymbol2D_eq_lame_formula hmu hden hξ_ne _ _ 0 1, hdot_sq]; dsimp only [ξ, c]
     simp only [Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
       ite_true, one_ne_zero, zero_ne_one, ite_false]
     field_simp [hmu, hden, hden', hdot_ne]; ring)

private lemma greenSymbolDFT2D_corner_eq (L₁ L₂ lam0 mu0 : ℝ) {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] :
    greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂)
        (⟨M₁, by have := NeZero.pos M₁; omega⟩, ⟨M₂, by have := NeZero.pos M₂; omega⟩) =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![(M₁ : ℝ) / L₁, (M₂ : ℝ) / L₂] := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁; have hM₂ : 0 < M₂ := NeZero.pos M₂
  set kNyq : Fin (2 * M₁) × Fin (2 * M₂) := (⟨M₁, by omega⟩, ⟨M₂, by omega⟩)
  have hvec : dftFreq2D L₁ L₂ (2 * M₁) (2 * M₂) kNyq = ![(M₁ : ℝ) / L₁, (M₂ : ℝ) / L₂] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [dftFreq1D_def, kNyq], by simp [dftFreq1D_def, kNyq]⟩)
  rw [greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inr ⟨rfl, rfl⟩), hvec]

private lemma corner_flipOffDiag_eq_neg_iff (s : ℂ) (hs : s = 1 ∨ s = -1)
    (w : Matrix (Fin 2) (Fin 2) ℂ) :
    s • flipOffDiag w = -w ↔
      (s = 1 → w 0 0 = 0 ∧ w 1 1 = 0) ∧ (s = -1 → w 0 1 = 0 ∧ w 1 0 = 0) := by
  rcases hs with rfl | rfl <;> simp only [one_smul, true_implies, false_implies, true_and, and_true,
      show (1 : ℂ) = -1 ↔ False by norm_num, show (-1 : ℂ) = 1 ↔ False by norm_num]
  · refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flipOffDiag_apply, h0, h1]⟩
    have h00 := congrFun (congrFun h 0) 0; have h11 := congrFun (congrFun h 1) 1
    simp only [flipOffDiag_apply, ite_true, Matrix.neg_apply] at h00 h11
    exact ⟨by linear_combination h00 / 2, by linear_combination h11 / 2⟩
  · refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flipOffDiag_apply, h0, h1]⟩
    have h01 := congrFun (congrFun h 0) 1; have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, Matrix.neg_apply,
      zero_ne_one, one_ne_zero, ite_false] at h01 h10
    exact ⟨by linear_combination h01 / 2, by linear_combination h10 / 2⟩

/-- Exact Nyquist characterization for `HasPMUBCNormalSymm` preservation under `discreteGreenOp2D`:
a normal-symmetric polarization field `τ` yields a normal-symmetric Green response iff the corner
Nyquist mode `(M₁, M₂)` satisfies `τ̂(M₁, M₂) 0 1 + τ̂(M₁, M₂) 1 0 = 0`. -/
theorem hasPMUBCNormalSymm_discreteGreenOp2D_iff {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ} (hτ : HasPMUBCNormalSymm τ) :
    HasPMUBCNormalSymm (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) ↔
      dftField2D (fun q ↦ (τ q).map Complex.ofReal)
          (⟨M₁, by have := NeZero.pos M₁; omega⟩,
           ⟨M₂, by have := NeZero.pos M₂; omega⟩) 0 1 +
        dftField2D (fun q ↦ (τ q).map Complex.ofReal)
          (⟨M₁, by have := NeZero.pos M₁; omega⟩,
           ⟨M₂, by have := NeZero.pos M₂; omega⟩) 1 0 = 0 := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁; have hM₂ : 0 < M₂ := NeZero.pos M₂
  set kNyq : Fin (2 * M₁) × Fin (2 * M₂) := (⟨M₁, by omega⟩, ⟨M₂, by omega⟩)
  set τHat := dftField2D (fun q ↦ (τ q).map Complex.ofReal)
  set xNyq := Elasticity.applyMatrixComplex
    (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) kNyq) (τHat kNyq)
  rw [hasPMUBCNormalSymm_def,
    hasPMUBC_discreteGreenOp2D_nyquist_iff L₁ L₂ lam0 mu0 .even .odd (by norm_num) τ hτ]
  have heven_c : (SymmetricDFT.MirrorParity.even.sign : ℂ) = 1 := by simp
  rcases (hasPMUBC_iff_dftField2D .even .odd (by norm_num) τ).mp hτ with ⟨hτ1, _⟩
  have hτ_diag : τHat kNyq 0 0 = 0 ∧ τHat kNyq 1 1 = 0 := by
    have hk := hτ1 kNyq
    rw [neg_eq_self_of_two_mul_eq (rfl : 2 * kNyq.1.val = 2 * M₁),
      exp_nyquist_eq_neg_one M₁ kNyq.1 rfl, heven_c] at hk
    change (-1 : ℂ) • τHat kNyq = (1 : ℂ) • flipOffDiag (τHat kNyq) at hk
    have h00 := congrFun (congrFun hk 0) 0; have h11 := congrFun (congrFun hk 1) 1
    simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, ite_true] at h00 h11
    exact ⟨by linear_combination -h00 / 2, by linear_combination -h11 / 2⟩
  set ξ₀ : ℝ := (M₁ : ℝ) / L₁; set ξ₁ : ℝ := (M₂ : ℝ) / L₂
  have hG_nyq : greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) kNyq =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] :=
    greenSymbolDFT2D_corner_eq L₁ L₂ lam0 mu0 (M₁ := M₁) (M₂ := M₂)
  have hξ0 : ξ₀ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₁)) hL₁
  have hξ1 : ξ₁ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₂)) hL₂
  have hmin0 := (Elasticity.hasMinorSymm_iff.mp
    (Elasticity.hasMinorSymm_greenSymbol (lam0 + mu0) mu0 ![ξ₀, ξ₁]) 0 0 0 1).2
  have hmin1 := (Elasticity.hasMinorSymm_iff.mp
    (Elasticity.hasMinorSymm_greenSymbol (lam0 + mu0) mu0 ![ξ₀, ξ₁]) 1 1 0 1).2
  have h00_val : xNyq 0 0 = ((Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁]
      0 0 0 1 : ℝ) : ℂ) * (τHat kNyq 0 1 + τHat kNyq 1 0) := by
    dsimp only [xNyq]; rw [hG_nyq]
    simp only [Elasticity.applyMatrixComplex_apply, Fin.sum_univ_two, hτ_diag.1, hτ_diag.2, hmin0,
      mul_zero, zero_add, add_zero]; ring
  have h11_val : xNyq 1 1 = ((Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁]
      1 1 0 1 : ℝ) : ℂ) * (τHat kNyq 0 1 + τHat kNyq 1 0) := by
    dsimp only [xNyq]; rw [hG_nyq]
    simp only [Elasticity.applyMatrixComplex_apply, Fin.sum_univ_two, hτ_diag.1, hτ_diag.2, hmin1,
      mul_zero, zero_add, add_zero]; ring
  rcases greenSymbol2D_corner_0001_0111 hmu hden hξ0 hξ1 with ⟨hG00, hG11⟩
  have hdot_ne : ξ₀ ^ 2 + ξ₁ ^ 2 ≠ 0 := (add_pos (sq_pos_iff.mpr hξ0) (sq_pos_iff.mpr hξ1)).ne'
  have hsum_ne : Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 0 0 0 1 +
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 1 1 0 1 ≠ 0 := by
    rw [hG00, hG11]
    have hsimp : (ξ₀ * ξ₁ / (2 * mu0 * (lam0 + 2 * mu0) * (ξ₀ ^ 2 + ξ₁ ^ 2) ^ 2)) *
          ((lam0 + 2 * mu0) * ξ₁ ^ 2 - lam0 * ξ₀ ^ 2) +
        (ξ₀ * ξ₁ / (2 * mu0 * (lam0 + 2 * mu0) * (ξ₀ ^ 2 + ξ₁ ^ 2) ^ 2)) *
          ((lam0 + 2 * mu0) * ξ₀ ^ 2 - lam0 * ξ₁ ^ 2) =
        ξ₀ * ξ₁ / ((lam0 + 2 * mu0) * (ξ₀ ^ 2 + ξ₁ ^ 2)) := by
      field_simp [hmu, hden, hdot_ne]; ring
    rw [hsimp]; exact div_ne_zero (mul_ne_zero hξ0 hξ1) (mul_ne_zero hden hdot_ne)
  rw [heven_c, corner_flipOffDiag_eq_neg_iff 1 (Or.inl rfl) xNyq,
    show (1 : ℂ) = 1 ↔ True by simp, show (1 : ℂ) = -1 ↔ False by norm_num,
    true_implies, false_implies, and_true, h00_val, h11_val]
  refine ⟨fun ⟨h00, h11⟩ ↦ ?_, fun hsum ↦ by rw [hsum, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩⟩
  have hfac : ((Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 0 0 0 1 +
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 1 1 0 1 : ℝ) : ℂ) *
      (τHat kNyq 0 1 + τHat kNyq 1 0) = 0 := by push_cast; linear_combination h00 + h11
  exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr hsum_ne)

/-- Exact Nyquist characterization for `HasPMUBCShearSymm` preservation under `discreteGreenOp2D`:
for `HasPMUBCShearSymm τ`, `discreteGreenOp2D L₁ L₂ lam0 mu0 τ` preserves `HasPMUBCShearSymm` iff
`((lam0 + 2 * mu0) * ξ₂ ^ 2 - lam0 * ξ₁ ^ 2) * τ̂(M₁, M₂) 0 0 +
 ((lam0 + 2 * mu0) * ξ₁ ^ 2 - lam0 * ξ₂ ^ 2) * τ̂(M₁, M₂) 1 1 = 0`. -/
theorem hasPMUBCShearSymm_discreteGreenOp2D_iff {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ} (hτ : HasPMUBCShearSymm τ) :
    HasPMUBCShearSymm (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) ↔
      (((lam0 + 2 * mu0) * ((M₂ : ℝ) / L₂) ^ 2 - lam0 * ((M₁ : ℝ) / L₁) ^ 2 : ℝ) : ℂ) *
          dftField2D (fun q ↦ (τ q).map Complex.ofReal)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩) 0 0 +
        (((lam0 + 2 * mu0) * ((M₁ : ℝ) / L₁) ^ 2 - lam0 * ((M₂ : ℝ) / L₂) ^ 2 : ℝ) : ℂ) *
          dftField2D (fun q ↦ (τ q).map Complex.ofReal)
            (⟨M₁, by have := NeZero.pos M₁; omega⟩,
             ⟨M₂, by have := NeZero.pos M₂; omega⟩) 1 1 = 0 := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁; have hM₂ : 0 < M₂ := NeZero.pos M₂
  set kNyq : Fin (2 * M₁) × Fin (2 * M₂) := (⟨M₁, by omega⟩, ⟨M₂, by omega⟩)
  set τHat := dftField2D (fun q ↦ (τ q).map Complex.ofReal)
  set xNyq := Elasticity.applyMatrixComplex
    (greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) kNyq) (τHat kNyq)
  rw [hasPMUBCShearSymm_def,
    hasPMUBC_discreteGreenOp2D_nyquist_iff L₁ L₂ lam0 mu0 .odd .even (by norm_num) τ hτ]
  have hodd_c : (SymmetricDFT.MirrorParity.odd.sign : ℂ) = -1 := by simp
  rcases (hasPMUBC_iff_dftField2D .odd .even (by norm_num) τ).mp hτ with ⟨hτ1, _⟩
  have hτ_off : τHat kNyq 0 1 = 0 ∧ τHat kNyq 1 0 = 0 := by
    have hk := hτ1 kNyq
    rw [neg_eq_self_of_two_mul_eq (rfl : 2 * kNyq.1.val = 2 * M₁),
      exp_nyquist_eq_neg_one M₁ kNyq.1 rfl, hodd_c] at hk
    change (-1 : ℂ) • τHat kNyq = (-1 : ℂ) • flipOffDiag (τHat kNyq) at hk
    have h01 := congrFun (congrFun hk 0) 1; have h10 := congrFun (congrFun hk 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, flipOffDiag_apply, zero_ne_one, one_ne_zero,
      ite_false] at h01 h10
    exact ⟨by linear_combination -h01 / 2, by linear_combination -h10 / 2⟩
  set ξ₀ : ℝ := (M₁ : ℝ) / L₁; set ξ₁ : ℝ := (M₂ : ℝ) / L₂
  have hG_nyq : greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) kNyq =
      Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] :=
    greenSymbolDFT2D_corner_eq L₁ L₂ lam0 mu0 (M₁ := M₁) (M₂ := M₂)
  have hξ0 : ξ₀ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₁)) hL₁
  have hξ1 : ξ₁ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₂)) hL₂
  have h01_eq : xNyq 0 1 =
      ((Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 0 1 0 0 : ℝ) : ℂ) *
          τHat kNyq 0 0 +
        ((Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₀, ξ₁] 0 1 1 1 : ℝ) : ℂ) *
          τHat kNyq 1 1 := by
    dsimp only [xNyq]; rw [hG_nyq]
    simp only [Elasticity.applyMatrixComplex_apply, Fin.sum_univ_two, hτ_off.1, hτ_off.2,
      mul_zero, add_zero, zero_add]
  have hx_sym : xNyq 1 0 = xNyq 0 1 := by
    simp only [xNyq, Elasticity.applyMatrixComplex_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(Elasticity.hasMinorSymm_iff.mp
      (hasMinorSymm_greenSymbolDFT2D L₁ L₂ lam0 mu0 (2 * M₁) (2 * M₂) kNyq) 1 0 a b).1]
  have hmaj0 := Elasticity.hasMajorSymm_iff.mp
    (Elasticity.hasMajorSymm_greenSymbol (lam0 + mu0) mu0 ![ξ₀, ξ₁]) 0 0 0 1
  have hmaj1 := Elasticity.hasMajorSymm_iff.mp
    (Elasticity.hasMajorSymm_greenSymbol (lam0 + mu0) mu0 ![ξ₀, ξ₁]) 1 1 0 1
  rcases greenSymbol2D_corner_0001_0111 hmu hden hξ0 hξ1 with ⟨hG00, hG11⟩
  set c : ℝ := ξ₀ * ξ₁ / (2 * mu0 * (lam0 + 2 * mu0) * (ξ₀ ^ 2 + ξ₁ ^ 2) ^ 2)
  have hdot_ne : ξ₀ ^ 2 + ξ₁ ^ 2 ≠ 0 := (add_pos (sq_pos_iff.mpr hξ0) (sq_pos_iff.mpr hξ1)).ne'
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hξ0 hξ1)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hmu) hden) (pow_ne_zero 2 hdot_ne))
  have h01_fac : xNyq 0 1 = (c : ℂ) *
      ((((lam0 + 2 * mu0) * ξ₁ ^ 2 - lam0 * ξ₀ ^ 2 : ℝ) : ℂ) * τHat kNyq 0 0 +
        (((lam0 + 2 * mu0) * ξ₀ ^ 2 - lam0 * ξ₁ ^ 2 : ℝ) : ℂ) * τHat kNyq 1 1) := by
    rw [h01_eq, hmaj0, hmaj1, hG00, hG11]; push_cast; ring
  rw [hodd_c, corner_flipOffDiag_eq_neg_iff (-1) (Or.inr rfl) xNyq,
    show (-1 : ℂ) = 1 ↔ False by norm_num, show (-1 : ℂ) = -1 ↔ True by simp,
    false_implies, true_implies, true_and, hx_sym, h01_fac]
  exact ⟨fun ⟨h01, _⟩ ↦ (mul_eq_zero.mp h01).resolve_left (Complex.ofReal_ne_zero.mpr hc_ne),
    fun hz ↦ by rw [hz, mul_zero]; exact ⟨rfl, rfl⟩⟩

/-- Sufficient condition: vanishing of the corner Nyquist DFT mode preserves `HasPMUBCNormalSymm`
under `discreteGreenOp2D`. -/
theorem hasPMUBCNormalSymm_discreteGreenOp2D_of_nyquist_zero {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ} (hτ : HasPMUBCNormalSymm τ)
    (hnyq : dftField2D (fun q ↦ (τ q).map Complex.ofReal)
      (⟨M₁, by have := NeZero.pos M₁; omega⟩, ⟨M₂, by have := NeZero.pos M₂; omega⟩) = 0) :
    HasPMUBCNormalSymm (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) := by
  refine (hasPMUBCNormalSymm_discreteGreenOp2D_iff hL₁ hL₂ hmu hden hτ).mpr ?_; rw [hnyq]; simp

/-- Sufficient condition: vanishing of the corner Nyquist DFT mode preserves `HasPMUBCShearSymm`
under `discreteGreenOp2D`. -/
theorem hasPMUBCShearSymm_discreteGreenOp2D_of_nyquist_zero {L₁ L₂ lam0 mu0 : ℝ}
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {τ : Fin (2 * M₁) × Fin (2 * M₂) → Matrix (Fin 2) (Fin 2) ℝ} (hτ : HasPMUBCShearSymm τ)
    (hnyq : dftField2D (fun q ↦ (τ q).map Complex.ofReal)
      (⟨M₁, by have := NeZero.pos M₁; omega⟩, ⟨M₂, by have := NeZero.pos M₂; omega⟩) = 0) :
    HasPMUBCShearSymm (discreteGreenOp2D L₁ L₂ lam0 mu0 τ) := by
  refine (hasPMUBCShearSymm_discreteGreenOp2D_iff hL₁ hL₂ hmu hden hτ).mpr ?_; rw [hnyq]; simp

end PMUBCSymmetry

end PaperLib.NumericalAnalysis
