module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Eigenstrain Equilibrium, Maxwell Stress Potentials, and Three-Component Uniqueness

Reusable continuum-elasticity and inverse-tomography infrastructure built on
`PaperLib.Analysis.Elasticity.BiotPoroelasticity`,
`PaperLib.Analysis.Elasticity.WalpoleProjector`, and
`PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart`:

1. **Isotropic 3D Hooke compliance and forward eigenstrain stress**:
   `Elasticity.hookeCompliance`, `Elasticity.hookeComplianceField`, and
   `Elasticity.eigenstrainStressField`, including symmetry, trace, engineering component
   formulas, compliance–stiffness inversion, diagonal/off-diagonal vanishing equivalences,
   and gauge invariance under `(X + u, ε* + symmGrad u)`.
2. **Equilibrium, traction-free boundaries, and Maxwell stress potentials**:
   `Elasticity.IsEquilibriumStressOn`, `Elasticity.IsZeroTractionOn`,
   `Elasticity.IsResidualStressOn`, and `Elasticity.maxwellStress`, with unconditional symmetry,
   `C^m` regularity (`m + 2 ≤ n`), divergence-free equilibrium for `C³` potentials,
   frontier-neighborhood vanishing, and traction-free residual stress fields.
3. **Canonical three-component strain uniqueness conjecture and witnesses**:
   `Elasticity.SymmIndex3`, `Elasticity.shearSymmIndices`, `Elasticity.diagSymmIndices`,
   `Elasticity.IsotropicEigenstrainThreeComponentUniquenessConjecture` on bounded Lipschitz
   domains in $\mathbb{R}^3$ with De Giorgi outer normals on the reduced boundary,
   `Elasticity.isotropicEigenstrainThreeComponentUniquenessConjecture_iff_zero`, and the
   non-vacuity witnesses `Elasticity.maxwellStress_polynomial_witness` and
   `Elasticity.exists_residualStress_and_conjecture_hypotheses_ball_fin3`.
-/

@[expose] public section

noncomputable section

namespace Elasticity

open Matrix MeasureTheory PaperLib.Analysis.PDE Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Isotropic 3D Hooke Compliance and Forward Eigenstrain Stress -/

section HookeCompliance

/-- Isotropic 3D Hooke compliance tensor:
$\mathcal{C}(E, \nu)\sigma = \frac{1 + \nu}{E}\sigma - \frac{\nu}{E}(\mathrm{tr}\,\sigma)I$. -/
def hookeCompliance (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 + ν) / E) • σ - (ν / E * σ.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem hookeCompliance_def (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν σ =
      ((1 + ν) / E) • σ - (ν / E * σ.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

@[simp, grind =] theorem hookeCompliance_apply (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : hookeCompliance E ν σ i j =
      ((1 + ν) / E) * σ i j - (ν / E * σ.trace) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

@[simp, grind =] theorem hookeCompliance_zero (E ν : ℝ) :
    hookeCompliance E ν (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by ext i j; simp

theorem hookeCompliance_add (E ν : ℝ) (σ₁ σ₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν (σ₁ + σ₂) = hookeCompliance E ν σ₁ + hookeCompliance E ν σ₂ := by
  ext i j; simp only [hookeCompliance_apply, Matrix.add_apply, trace_add]; ring

theorem hookeCompliance_sub (E ν : ℝ) (σ₁ σ₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν (σ₁ - σ₂) = hookeCompliance E ν σ₁ - hookeCompliance E ν σ₂ := by
  ext i j; simp only [hookeCompliance_apply, Matrix.sub_apply, trace_sub]; ring

theorem hookeCompliance_smul (E ν c : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν (c • σ) = c • hookeCompliance E ν σ := by
  ext i j; simp only [hookeCompliance_apply, Matrix.smul_apply, trace_smul, smul_eq_mul]; ring

theorem hookeCompliance_transpose (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν σᵀ = (hookeCompliance E ν σ)ᵀ := by
  ext i j; simp only [hookeCompliance_apply, transpose_apply, trace_transpose, Matrix.one_apply]
  by_cases h : j = i
  · subst h; ring
  · simp [h, Ne.symm h]

/-- Hooke compliance preserves matrix symmetry. -/
theorem isSymm_hookeCompliance {E ν : ℝ} {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    (hookeCompliance E ν σ).IsSymm := by
  rw [IsSymm, ← hookeCompliance_transpose, hσ.eq]

@[simp, grind =] theorem trace_hookeCompliance (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    (hookeCompliance E ν σ).trace = ((1 - 2 * ν) / E) * σ.trace := by
  rw [hookeCompliance_def, trace_sub, trace_smul, trace_smul, trace_one,
    smul_eq_mul, smul_eq_mul]
  norm_num; ring

theorem hookeCompliance_diag (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    hookeCompliance E ν σ i i = (σ i i - ν * (σ.trace - σ i i)) / E := by
  rw [hookeCompliance_apply, Matrix.one_apply_eq]; ring

theorem hookeCompliance_offdiag (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) {i j : Fin 3}
    (hij : i ≠ j) : hookeCompliance E ν σ i j = ((1 + ν) / E) * σ i j := by
  rw [hookeCompliance_apply, Matrix.one_apply_ne hij, mul_zero, sub_zero]

theorem hookeStress_engineering_diag (E ν : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    hookeStress (lameFirstParam E ν) (shearModulus E ν) ε i i =
      (E / (1 + ν)) * ε i i + (E * ν / ((1 + ν) * (1 - 2 * ν))) * ε.trace := by
  rw [hookeStress_apply, two_mul_shearModulus_eq, lameFirstParam_def,
    Matrix.one_apply_eq, mul_one]

theorem hookeStress_engineering_diag_of_ne (E ν : ℝ) (hν : 1 - 2 * ν ≠ 0)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    hookeStress (lameFirstParam E ν) (shearModulus E ν) ε i i =
      (E / ((1 + ν) * (1 - 2 * ν))) * ((1 - ν) * ε i i + ν * (ε.trace - ε i i)) := by
  rw [hookeStress_engineering_diag]
  by_cases hν₁ : 1 + ν = 0
  · simp [hν₁]
  · have hden : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν₁ hν
    apply mul_right_cancel₀ hden
    calc (E / (1 + ν) * ε i i + E * ν / ((1 + ν) * (1 - 2 * ν)) * ε.trace) *
          ((1 + ν) * (1 - 2 * ν))
        = (E / (1 + ν) * (1 + ν)) * (1 - 2 * ν) * ε i i +
            (E * ν / ((1 + ν) * (1 - 2 * ν)) * ((1 + ν) * (1 - 2 * ν))) * ε.trace := by ring
      _ = (E / ((1 + ν) * (1 - 2 * ν)) * ((1 + ν) * (1 - 2 * ν))) *
            ((1 - ν) * ε i i + ν * (ε.trace - ε i i)) := by
          rw [div_mul_cancel₀ _ hν₁, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring
      _ = E / ((1 + ν) * (1 - 2 * ν)) * ((1 - ν) * ε i i + ν * (ε.trace - ε i i)) *
            ((1 + ν) * (1 - 2 * ν)) := by ring

theorem hookeStress_engineering_offdiag (E ν : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) {i j : Fin 3}
    (hij : i ≠ j) :
    hookeStress (lameFirstParam E ν) (shearModulus E ν) ε i j = (E / (1 + ν)) * ε i j := by
  rw [hookeStress_apply, two_mul_shearModulus_eq, Matrix.one_apply_ne hij, mul_zero, add_zero]

/-- Left inversion: `hookeCompliance E ν (hookeStress ... ε) = ε`. -/
theorem hookeCompliance_hookeStress {E ν : ℝ} (hE : E ≠ 0) (hν₁ : 1 + ν ≠ 0) (hν₂ : 1 - 2 * ν ≠ 0)
    (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeCompliance E ν (hookeStress (lameFirstParam E ν) (shearModulus E ν) ε) = ε := by
  have htr : (hookeStress (lameFirstParam E ν) (shearModulus E ν) ε).trace =
      (E / (1 - 2 * ν)) * ε.trace := by
    rw [trace_hookeStress, Fintype.card_fin, two_mul_shearModulus_eq, lameFirstParam_def]
    push_cast
    have hν₂' : 1 - ν * 2 ≠ 0 := by simpa only [mul_comm ν 2] using hν₂
    field_simp
    ring
  have hc1 : ((1 + ν) / E) * (E / (1 + ν)) = 1 := by field_simp
  have hc2 : ((1 + ν) / E) * (E * ν / ((1 + ν) * (1 - 2 * ν))) = ν / (1 - 2 * ν) := by
    field_simp
  have hc3 : (ν / E) * (E / (1 - 2 * ν)) = ν / (1 - 2 * ν) := by field_simp
  ext i j; rw [hookeCompliance_apply, htr, hookeStress_apply, two_mul_shearModulus_eq,
    lameFirstParam_def]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq, mul_one]
    calc ((1 + ν) / E) * (E / (1 + ν) * ε i i + E * ν / ((1 + ν) * (1 - 2 * ν)) * ε.trace) -
          ν / E * (E / (1 - 2 * ν) * ε.trace)
        = (((1 + ν) / E) * (E / (1 + ν))) * ε i i +
            (((1 + ν) / E) * (E * ν / ((1 + ν) * (1 - 2 * ν)))) * ε.trace -
            ((ν / E) * (E / (1 - 2 * ν))) * ε.trace := by ring
      _ = ε i i := by rw [hc1, hc2, hc3]; ring
  · simp only [Matrix.one_apply_ne hij, mul_zero, add_zero, sub_zero]
    rw [← mul_assoc, hc1, one_mul]

/-- Right inversion: `hookeStress ... (hookeCompliance E ν σ) = σ`. -/
theorem hookeStress_hookeCompliance {E ν : ℝ} (hE : E ≠ 0) (hν₁ : 1 + ν ≠ 0) (hν₂ : 1 - 2 * ν ≠ 0)
    (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeStress (lameFirstParam E ν) (shearModulus E ν) (hookeCompliance E ν σ) = σ := by
  have hc1 : (E / (1 + ν)) * ((1 + ν) / E) = 1 := by field_simp
  have hc2 : (E / (1 + ν)) * (ν / E) = ν / (1 + ν) := by field_simp
  have hc3 : (E * ν / ((1 + ν) * (1 - 2 * ν))) * ((1 - 2 * ν) / E) = ν / (1 + ν) := by
    have hν₂' : 1 - ν * 2 ≠ 0 := by simpa only [mul_comm ν 2] using hν₂
    field_simp
  ext i j; rw [hookeStress_apply, two_mul_shearModulus_eq, lameFirstParam_def,
    trace_hookeCompliance, hookeCompliance_apply]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq, mul_one]
    calc E / (1 + ν) * ((1 + ν) / E * σ i i - ν / E * σ.trace) +
          E * ν / ((1 + ν) * (1 - 2 * ν)) * ((1 - 2 * ν) / E * σ.trace)
        = (E / (1 + ν) * ((1 + ν) / E)) * σ i i - (E / (1 + ν) * (ν / E)) * σ.trace +
            (E * ν / ((1 + ν) * (1 - 2 * ν)) * ((1 - 2 * ν) / E)) * σ.trace := by ring
      _ = σ i i := by rw [hc1, hc2, hc3]; ring
  · simp only [Matrix.one_apply_ne hij, mul_zero, sub_zero, add_zero]
    rw [← mul_assoc, hc1, one_mul]

theorem hookeCompliance_eq_zero_iff {E ν : ℝ} (hE : E ≠ 0) (hν₁ : 1 + ν ≠ 0) (hν₂ : 1 - 2 * ν ≠ 0)
    {σ : Matrix (Fin 3) (Fin 3) ℝ} : hookeCompliance E ν σ = 0 ↔ σ = 0 :=
  ⟨fun h ↦ by
    have h' := congrArg (hookeStress (lameFirstParam E ν) (shearModulus E ν)) h
    rwa [hookeStress_hookeCompliance hE hν₁ hν₂, hookeStress_zero] at h',
   fun h ↦ by rw [h, hookeCompliance_zero]⟩

theorem hookeCompliance_diag_eq_zero_iff {E ν : ℝ} (hE : E ≠ 0) (hν₁ : 1 + ν ≠ 0)
    (hν₂ : 1 - 2 * ν ≠ 0) {σ : Matrix (Fin 3) (Fin 3) ℝ} :
    (∀ i : Fin 3, hookeCompliance E ν σ i i = 0) ↔ ∀ i : Fin 3, σ i i = 0 := by
  constructor
  · intro h
    have htr_c : (hookeCompliance E ν σ).trace = 0 := by
      rw [Matrix.trace, Fin.sum_univ_three]
      change hookeCompliance E ν σ 0 0 + hookeCompliance E ν σ 1 1 +
          hookeCompliance E ν σ 2 2 = 0
      rw [h 0, h 1, h 2]; norm_num
    rw [trace_hookeCompliance] at htr_c
    have htr_σ : σ.trace = 0 := (mul_eq_zero.mp htr_c).resolve_left (div_ne_zero hν₂ hE)
    intro i; have hi := h i
    rw [hookeCompliance_apply, Matrix.one_apply_eq, htr_σ, mul_zero, mul_one, sub_zero,
      mul_eq_zero] at hi
    exact hi.resolve_left (div_ne_zero hν₁ hE)
  · intro h
    have htr_σ : σ.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_three, h 0, h 1, h 2]
    intro i; simp [hookeCompliance_apply, h i, htr_σ]

theorem hookeStress_diag_eq_zero_iff {E ν : ℝ} (hE : E ≠ 0) (hν₁ : 1 + ν ≠ 0)
    (hν₂ : 1 - 2 * ν ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℝ} :
    (∀ i : Fin 3, hookeStress (lameFirstParam E ν) (shearModulus E ν) ε i i = 0) ↔
      ∀ i : Fin 3, ε i i = 0 := by
  constructor
  · intro h; simpa only [hookeCompliance_hookeStress hE hν₁ hν₂] using
      (hookeCompliance_diag_eq_zero_iff hE hν₁ hν₂).mpr h
  · intro h; have htr : ε.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_three, h 0, h 1, h 2]
    intro i; rw [hookeStress_engineering_diag, h i, htr, mul_zero, mul_zero, add_zero]

theorem hookeCompliance_diag_eq_zero_iff_hookeStress_diag_eq_zero {E ν : ℝ} (hE : E ≠ 0)
    (hν₁ : 1 + ν ≠ 0) (hν₂ : 1 - 2 * ν ≠ 0) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ i : Fin 3, hookeCompliance E ν A i i = 0) ↔
      ∀ i : Fin 3, hookeStress (lameFirstParam E ν) (shearModulus E ν) A i i = 0 :=
  (hookeCompliance_diag_eq_zero_iff hE hν₁ hν₂).trans
    (hookeStress_diag_eq_zero_iff hE hν₁ hν₂).symm

/-- Each off-diagonal compliance entry vanishes iff the corresponding Hooke stress entry vanishes
($i \neq j$), requiring only $E \neq 0$ and $1 + \nu \neq 0$. -/
theorem hookeCompliance_offdiag_eq_zero_iff_hookeStress_offdiag_eq_zero {E ν : ℝ} (hE : E ≠ 0)
    (hν₁ : 1 + ν ≠ 0) (A : Matrix (Fin 3) (Fin 3) ℝ) {i j : Fin 3} (hij : i ≠ j) :
    hookeCompliance E ν A i j = 0 ↔
      hookeStress (lameFirstParam E ν) (shearModulus E ν) A i j = 0 := by
  rw [hookeCompliance_offdiag E ν A hij, hookeStress_engineering_offdiag E ν A hij,
    mul_eq_zero, mul_eq_zero]
  simp [div_ne_zero hν₁ hE, div_ne_zero hE hν₁]

/-- Spatial isotropic 3D Hooke compliance field applied pointwise to $\sigma$. -/
def hookeComplianceField (E ν : ℝ)
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ := hookeCompliance E ν (σ x)

theorem hookeComplianceField_def (E ν : ℝ)
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    hookeComplianceField E ν σ x = hookeCompliance E ν (σ x) := rfl

@[simp, grind =] theorem hookeComplianceField_apply (E ν : ℝ)
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    hookeComplianceField E ν σ x i j =
      ((1 + ν) / E) * σ x i j -
        (ν / E * (σ x).trace) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

theorem isSymm_hookeComplianceField (E ν : ℝ)
    {σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hσ : (σ x).IsSymm) :
    (hookeComplianceField E ν σ x).IsSymm := isSymm_hookeCompliance hσ

theorem contDiffOn_hookeComplianceField {n : WithTop ℕ∞} (E ν : ℝ)
    {σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hσ : ContDiffOn ℝ n σ U) :
    ContDiffOn ℝ n (hookeComplianceField E ν σ) U := by
  let trCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℝ ℝ)
  have htr : ContDiffOn ℝ n (fun x ↦ (σ x).trace) U :=
    trCLM.contDiff.contDiffOn.comp hσ (mapsTo_univ _ _)
  have h1 : ContDiffOn ℝ n (fun x ↦ ((1 + ν) / E) • σ x) U := hσ.const_smul ((1 + ν) / E)
  have h2 :
      ContDiffOn ℝ n (fun x ↦ (ν / E * (σ x).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) U :=
    (contDiffOn_const.mul htr).smul contDiffOn_const
  exact (h1.sub h2).congr (fun _ _ ↦ rfl)

end HookeCompliance

section EigenstrainStress

variable {d : ℕ}

/-- Forward isotropic eigenstrain Cauchy stress field
$\sigma(X, \varepsilon^*)(x) = \mathcal{L}(E, \nu)(\varepsilon(X)(x) - \varepsilon^*(x))$. -/
def eigenstrainStressField (E ν : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εStar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  hookeStress (lameFirstParam E ν) (shearModulus E ν) (symmGrad X x - εStar x)

theorem eigenstrainStressField_def (E ν : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εStar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eigenstrainStressField E ν X εStar x =
      hookeStress (lameFirstParam E ν) (shearModulus E ν) (symmGrad X x - εStar x) := rfl

@[simp, grind =] theorem eigenstrainStressField_apply (E ν : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εStar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    eigenstrainStressField E ν X εStar x i j =
      (2 * shearModulus E ν) * (symmGrad X x i j - εStar x i j) +
        (lameFirstParam E ν * (spatialDiv X x - (εStar x).trace)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [eigenstrainStressField_def, hookeStress_apply, Matrix.sub_apply, trace_sub, trace_symmGrad]

theorem isSymm_eigenstrainStressField (E ν : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {εStar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hε : (εStar x).IsSymm) :
    (eigenstrainStressField E ν X εStar x).IsSymm :=
  isSymm_hookeStress ((isSymm_symmGrad X x).sub hε)

theorem eigenstrainStressField_zero_eigenstrain (E ν : ℝ)
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : eigenstrainStressField E ν X 0 x =
      hookeStressField (lameFirstParam E ν) (shearModulus E ν) X x := by
  simp [eigenstrainStressField_def, hookeStressField_def]

private lemma symmGrad_add_at {X u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hX : DifferentiableAt ℝ X x) (hu : DifferentiableAt ℝ u x) :
    symmGrad (fun y ↦ X y + u y) x = symmGrad X x + symmGrad u x := by
  ext i j
  have hXi : DifferentiableAt ℝ (fun y ↦ X y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hX
  have hXj : DifferentiableAt ℝ (fun y ↦ X y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hX
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu
  simp only [symmGrad_apply, Matrix.add_apply, PiLp.add_apply]
  rw [partialDeriv_add j hXi hui, partialDeriv_add i hXj huj]; ring

theorem eigenstrainStressField_add_symmGrad (E ν : ℝ)
    {X u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (εStar : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hX : DifferentiableAt ℝ X x) (hu : DifferentiableAt ℝ u x) :
    eigenstrainStressField E ν (fun y ↦ X y + u y) (fun y ↦ εStar y + symmGrad u y) x =
      eigenstrainStressField E ν X εStar x := by
  rw [eigenstrainStressField_def, eigenstrainStressField_def, symmGrad_add_at hX hu]
  congr 1; abel

end EigenstrainStress

/-! ### 2. Equilibrium, Traction-Free Boundaries, and Maxwell Stress Potentials -/

section EquilibriumAndResidualStress

variable {d : ℕ}

/-- Predicate asserting static mechanical equilibrium $\mathrm{Div}(\sigma) = 0$ on $\Omega$. -/
def IsEquilibriumStressOn (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ x ∈ Ω, divMatrix σ x = 0

theorem isEquilibriumStressOn_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsEquilibriumStressOn σ Ω = ∀ x ∈ Ω, divMatrix σ x = 0 := rfl

@[simp, grind =] theorem isEquilibriumStressOn_iff
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsEquilibriumStressOn σ Ω ↔ ∀ x ∈ Ω, divMatrix σ x = 0 := Iff.rfl

theorem isEquilibriumStressOn_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsEquilibriumStressOn (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) Ω := by
  intro _ _; ext i; simp [divMatrix_apply]

theorem IsEquilibriumStressOn.mono {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))} (h : IsEquilibriumStressOn σ Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) : IsEquilibriumStressOn σ Ω₁ := fun x hx ↦ h x (hsub hx)

private lemma matrix_entry_diffAt {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hc : ContDiffOn ℝ 1 σ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ σ y i j) x := by
  let ev : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (ev.contDiff.contDiffAt.comp x (hc.contDiffAt (hU.mem_nhds hx))).differentiableAt
    one_ne_zero

theorem IsEquilibriumStressOn.add {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : Ω ⊆ U)
    (hc₁ : ContDiffOn ℝ 1 σ₁ U) (hc₂ : ContDiffOn ℝ 1 σ₂ U)
    (he₁ : IsEquilibriumStressOn σ₁ Ω) (he₂ : IsEquilibriumStressOn σ₂ Ω) :
    IsEquilibriumStressOn (fun y ↦ σ₁ y + σ₂ y) Ω := by
  intro x hx; ext i; simp only [divMatrix_apply, PiLp.zero_apply, Matrix.add_apply]
  simp_rw [fun j ↦ partialDeriv_add j (matrix_entry_diffAt hU hc₁ (hsub hx) i j)
    (matrix_entry_diffAt hU hc₂ (hsub hx) i j), Finset.sum_add_distrib]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (he₁ x hx)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (he₂ x hx)
  simp only [divMatrix_apply, PiLp.zero_apply] at h1 h2; linarith

theorem IsEquilibriumStressOn.sub {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : Ω ⊆ U)
    (hc₁ : ContDiffOn ℝ 1 σ₁ U) (hc₂ : ContDiffOn ℝ 1 σ₂ U)
    (he₁ : IsEquilibriumStressOn σ₁ Ω) (he₂ : IsEquilibriumStressOn σ₂ Ω) :
    IsEquilibriumStressOn (fun y ↦ σ₁ y - σ₂ y) Ω := by
  intro x hx; ext i; simp only [divMatrix_apply, PiLp.zero_apply, Matrix.sub_apply]
  simp_rw [fun j ↦ partialDeriv_sub j (matrix_entry_diffAt hU hc₁ (hsub hx) i j)
    (matrix_entry_diffAt hU hc₂ (hsub hx) i j), Finset.sum_sub_distrib]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (he₁ x hx)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (he₂ x hx)
  simp only [divMatrix_apply, PiLp.zero_apply] at h1 h2; linarith

theorem IsEquilibriumStressOn.smul (c : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : Ω ⊆ U)
    (hc : ContDiffOn ℝ 1 σ U) (he : IsEquilibriumStressOn σ Ω) :
    IsEquilibriumStressOn (fun y ↦ c • σ y) Ω := by
  intro x hx; ext i; simp only [divMatrix_apply, PiLp.zero_apply, Matrix.smul_apply]
  rw [Finset.sum_congr rfl fun j _ ↦
    partialDeriv_const_smul j c (matrix_entry_diffAt hU hc (hsub hx) i j)]
  simp_rw [smul_eq_mul, ← Finset.mul_sum]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (he x hx)
  simp only [divMatrix_apply, PiLp.zero_apply] at h1; rw [h1, mul_zero]

/-- Predicate asserting zero boundary traction $\sigma(x) n(x) = 0$ on $S$. -/
def IsZeroTractionOn (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ x ∈ S, (σ x).toEuclideanLin (n x) = 0

theorem isZeroTractionOn_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroTractionOn σ n S = ∀ x ∈ S, (σ x).toEuclideanLin (n x) = 0 := rfl

@[simp, grind =] theorem isZeroTractionOn_iff
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsZeroTractionOn σ n S ↔ ∀ x ∈ S, (σ x).toEuclideanLin (n x) = 0 := Iff.rfl

theorem isZeroTractionOn_zero (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsZeroTractionOn (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) n S := by
  intro _ _; simp

theorem IsZeroTractionOn.mono {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (h : IsZeroTractionOn σ n S₂) (hsub : S₁ ⊆ S₂) :
    IsZeroTractionOn σ n S₁ := fun x hx ↦ h x (hsub hx)

theorem IsZeroTractionOn.add {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h₁ : IsZeroTractionOn σ₁ n S)
    (h₂ : IsZeroTractionOn σ₂ n S) : IsZeroTractionOn (fun y ↦ σ₁ y + σ₂ y) n S := by
  intro x hx; rw [map_add, LinearMap.add_apply, h₁ x hx, h₂ x hx, add_zero]

theorem IsZeroTractionOn.sub {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h₁ : IsZeroTractionOn σ₁ n S)
    (h₂ : IsZeroTractionOn σ₂ n S) : IsZeroTractionOn (fun y ↦ σ₁ y - σ₂ y) n S := by
  intro x hx; rw [map_sub, LinearMap.sub_apply, h₁ x hx, h₂ x hx, sub_zero]

theorem IsZeroTractionOn.smul (c : ℝ) {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : IsZeroTractionOn σ n S) :
    IsZeroTractionOn (fun y ↦ c • σ y) n S := by
  intro x hx; rw [map_smul, LinearMap.smul_apply, h x hx, smul_zero]

/-- Predicate asserting that $\sigma$ is symmetric, $C^1$ on $U$, in equilibrium on $\Omega$, and
traction-free on $\partial \Omega$ with respect to $n$. -/
def IsResidualStressOn (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω U : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x ∈ U, (σ x).IsSymm) ∧ ContDiffOn ℝ 1 σ U ∧
    IsEquilibriumStressOn σ Ω ∧ IsZeroTractionOn σ n (frontier Ω)

theorem isResidualStressOn_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Ω U : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsResidualStressOn σ Ω U n = ((∀ x ∈ U, (σ x).IsSymm) ∧ ContDiffOn ℝ 1 σ U ∧
      IsEquilibriumStressOn σ Ω ∧ IsZeroTractionOn σ n (frontier Ω)) := rfl

theorem isResidualStressOn_iff {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsResidualStressOn σ Ω U n ↔ (∀ x ∈ U, (σ x).IsSymm) ∧ ContDiffOn ℝ 1 σ U ∧
      IsEquilibriumStressOn σ Ω ∧ IsZeroTractionOn σ n (frontier Ω) := Iff.rfl

theorem IsResidualStressOn.isSymm {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsResidualStressOn σ Ω U n) : ∀ x ∈ U, (σ x).IsSymm := h.1

theorem IsResidualStressOn.contDiffOn {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsResidualStressOn σ Ω U n) : ContDiffOn ℝ 1 σ U := h.2.1

theorem IsResidualStressOn.isEquilibriumStressOn
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsResidualStressOn σ Ω U n) : IsEquilibriumStressOn σ Ω := h.2.2.1

theorem IsResidualStressOn.isZeroTractionOn
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsResidualStressOn σ Ω U n) : IsZeroTractionOn σ n (frontier Ω) := h.2.2.2

theorem isResidualStressOn_zero (Ω U : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsResidualStressOn (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) Ω U n :=
  ⟨fun _ _ ↦ isSymm_zero, contDiffOn_const, isEquilibriumStressOn_zero Ω,
    isZeroTractionOn_zero n (frontier Ω)⟩

theorem IsResidualStressOn.add {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hsub : Ω ⊆ U)
    (h₁ : IsResidualStressOn σ₁ Ω U n) (h₂ : IsResidualStressOn σ₂ Ω U n) :
    IsResidualStressOn (fun y ↦ σ₁ y + σ₂ y) Ω U n :=
  ⟨fun x hx ↦ (h₁.isSymm x hx).add (h₂.isSymm x hx), h₁.contDiffOn.add h₂.contDiffOn,
    h₁.isEquilibriumStressOn.add hU hsub h₁.contDiffOn h₂.contDiffOn h₂.isEquilibriumStressOn,
    h₁.isZeroTractionOn.add h₂.isZeroTractionOn⟩

theorem IsResidualStressOn.sub {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hsub : Ω ⊆ U)
    (h₁ : IsResidualStressOn σ₁ Ω U n) (h₂ : IsResidualStressOn σ₂ Ω U n) :
    IsResidualStressOn (fun y ↦ σ₁ y - σ₂ y) Ω U n :=
  ⟨fun x hx ↦ (h₁.isSymm x hx).sub (h₂.isSymm x hx), h₁.contDiffOn.sub h₂.contDiffOn,
    h₁.isEquilibriumStressOn.sub hU hsub h₁.contDiffOn h₂.contDiffOn h₂.isEquilibriumStressOn,
    h₁.isZeroTractionOn.sub h₂.isZeroTractionOn⟩

theorem IsResidualStressOn.smul (c : ℝ) {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU : IsOpen U) (hsub : Ω ⊆ U) (h : IsResidualStressOn σ Ω U n) :
    IsResidualStressOn (fun y ↦ c • σ y) Ω U n :=
  ⟨fun x hx ↦ (h.isSymm x hx).smul c, h.contDiffOn.const_smul c,
    h.isEquilibriumStressOn.smul c hU hsub h.contDiffOn, h.isZeroTractionOn.smul c⟩

end EquilibriumAndResidualStress

section MaxwellStress

/-- Diagonal-potential Maxwell stress tensor generated by
$\Lambda : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def maxwellStress (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      partialDeriv (i + 2) (partialDeriv (i + 2) fun y ↦ Λ y (i + 1)) x +
        partialDeriv (i + 1) (partialDeriv (i + 1) fun y ↦ Λ y (i + 2)) x
    else -partialDeriv (min i j) (partialDeriv (max i j) fun y ↦ Λ y (-(i + j))) x

theorem maxwellStress_def (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : maxwellStress Λ x = Matrix.of fun i j ↦
      if i = j then
        partialDeriv (i + 2) (partialDeriv (i + 2) fun y ↦ Λ y (i + 1)) x +
          partialDeriv (i + 1) (partialDeriv (i + 1) fun y ↦ Λ y (i + 2)) x
      else -partialDeriv (min i j) (partialDeriv (max i j) fun y ↦ Λ y (-(i + j))) x := rfl

theorem isSymm_maxwellStress (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : (maxwellStress Λ x).IsSymm := by
  ext i j; simp only [transpose_apply, maxwellStress_def, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte, min_comm, max_comm, add_comm]

@[simp, grind =] theorem maxwellStress_diag
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : maxwellStress Λ x i i =
      partialDeriv (i + 2) (partialDeriv (i + 2) fun y ↦ Λ y (i + 1)) x +
        partialDeriv (i + 1) (partialDeriv (i + 1) fun y ↦ Λ y (i + 2)) x := by
  simp [maxwellStress_def]

@[simp high, grind =] theorem maxwellStress_00
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 0 0 = partialDeriv 2 (partialDeriv 2 fun y ↦ Λ y 1) x +
      partialDeriv 1 (partialDeriv 1 fun y ↦ Λ y 2) x := rfl

@[simp high, grind =] theorem maxwellStress_11
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 1 1 = partialDeriv 0 (partialDeriv 0 fun y ↦ Λ y 2) x +
      partialDeriv 2 (partialDeriv 2 fun y ↦ Λ y 0) x := rfl

@[simp high, grind =] theorem maxwellStress_22
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 2 2 = partialDeriv 1 (partialDeriv 1 fun y ↦ Λ y 0) x +
      partialDeriv 0 (partialDeriv 0 fun y ↦ Λ y 1) x := rfl

@[simp, grind =] theorem maxwellStress_01
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 0 1 = -partialDeriv 0 (partialDeriv 1 fun y ↦ Λ y 2) x := rfl

@[simp, grind =] theorem maxwellStress_02
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 0 2 = -partialDeriv 0 (partialDeriv 2 fun y ↦ Λ y 1) x := rfl

@[simp, grind =] theorem maxwellStress_12
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 1 2 = -partialDeriv 1 (partialDeriv 2 fun y ↦ Λ y 0) x := rfl

@[simp, grind =] theorem maxwellStress_10
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 1 0 = -partialDeriv 0 (partialDeriv 1 fun y ↦ Λ y 2) x := rfl

@[simp, grind =] theorem maxwellStress_20
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 2 0 = -partialDeriv 0 (partialDeriv 2 fun y ↦ Λ y 1) x := rfl

@[simp, grind =] theorem maxwellStress_21
    (Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    maxwellStress Λ x 2 1 = -partialDeriv 1 (partialDeriv 2 fun y ↦ Λ y 0) x := rfl

theorem contDiffOn_maxwellStress {n m : WithTop ℕ∞}
    {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hΛ : ContDiffOn ℝ n Λ U) (hU : IsOpen U)
    (hm : m + 2 ≤ n) : ContDiffOn ℝ m (maxwellStress Λ) U := by
  have hm1 : (m + 1) + 1 ≤ n := by
    calc (m + 1) + 1 = m + (1 + 1) := add_assoc m 1 1
      _ = m + 2 := by norm_num
      _ ≤ n := hm
  have h2nd : ∀ a b k : Fin 3,
      ContDiffOn ℝ m (partialDeriv a (partialDeriv b fun y ↦ Λ y k)) U := fun a b k ↦
    ContDiffOn.partialDeriv
      (ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn.comp hΛ (mapsTo_univ _ _))
        hU hm1 b)
      hU le_rfl a
  let toMat : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hentry : ContDiffOn ℝ m (fun x (i j : Fin 3) ↦ maxwellStress Λ x i j) U := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa only [maxwellStress_diag] using (h2nd (i + 2) (i + 2) (i + 1)).add
        (h2nd (i + 1) (i + 1) (i + 2))
    · have hfn : (fun x ↦ maxwellStress Λ x i j) =
          fun x ↦ -partialDeriv (min i j) (partialDeriv (max i j) fun y ↦ Λ y (-(i + j))) x :=
        funext fun x ↦ by
          change (if i = j then _ else _) = _; rw [ite_eq_right]; exact fun h ↦ absurd h hij
      rw [hfn]; exact (h2nd (min i j) (max i j) (-(i + j))).neg
  exact (toMat.contDiff.contDiffOn.comp hentry (mapsTo_univ _ _)).congr (fun _ _ ↦ rfl)

private lemma partialDeriv3_comm12 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 3 f x) (a b c : Fin 3) :
    partialDeriv a (partialDeriv b (partialDeriv c f)) x =
      partialDeriv b (partialDeriv a (partialDeriv c f)) x :=
  partialDeriv_comm (ContDiffAt.partialDeriv hf (m := 2) (by norm_num) c) a b

private lemma partialDeriv3_comm23 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 3 f x) (a b c : Fin 3) :
    partialDeriv a (partialDeriv b (partialDeriv c f)) x =
      partialDeriv a (partialDeriv c (partialDeriv b f)) x := by
  have hbc : partialDeriv b (partialDeriv c f) =ᶠ[𝓝 x] partialDeriv c (partialDeriv b f) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact partialDeriv_comm (hy.of_le (by norm_num)) b c
  exact partialDeriv_congr_nhds a hbc

/-- A $C^3$ Maxwell potential generates a pointwise divergence-free stress field. -/
theorem divMatrix_maxwellStress {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hΛ : ContDiffAt ℝ 3 Λ x) :
    divMatrix (maxwellStress Λ) x = 0 := by
  have hcomp : ∀ k : Fin 3, ContDiffAt ℝ 3 (fun y ↦ Λ y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hΛ
  have hf_diff : ∀ a b k : Fin 3,
      DifferentiableAt ℝ (partialDeriv a (partialDeriv b fun y ↦ Λ y k)) x := fun a b k ↦
    (ContDiffAt.partialDeriv (ContDiffAt.partialDeriv (hcomp k) (m := 2) (by norm_num) b) (m := 1)
      (by norm_num) a).differentiableAt (by norm_num)
  ext i; rw [divMatrix_apply, Fin.sum_univ_three]
  fin_cases i <;> dsimp
  · change partialDeriv 0 (fun y ↦ maxwellStress Λ y 0 0) x +
        partialDeriv 1 (fun y ↦ maxwellStress Λ y 0 1) x +
        partialDeriv 2 (fun y ↦ maxwellStress Λ y 0 2) x = 0
    simp_rw [maxwellStress_00, maxwellStress_01, maxwellStress_02, partialDeriv_neg]
    rw [partialDeriv_add 0 (hf_diff 2 2 1) (hf_diff 1 1 2),
      partialDeriv3_comm12 (hcomp 2) 1 0 1, partialDeriv3_comm12 (hcomp 1) 2 0 2]; ring
  · change partialDeriv 0 (fun y ↦ maxwellStress Λ y 1 0) x +
        partialDeriv 1 (fun y ↦ maxwellStress Λ y 1 1) x +
        partialDeriv 2 (fun y ↦ maxwellStress Λ y 1 2) x = 0
    simp_rw [maxwellStress_10, maxwellStress_11, maxwellStress_12, partialDeriv_neg]
    rw [partialDeriv_add 1 (hf_diff 0 0 2) (hf_diff 2 2 0),
      partialDeriv3_comm23 (hcomp 2) 0 0 1, partialDeriv3_comm12 (hcomp 2) 0 1 0,
      partialDeriv3_comm12 (hcomp 0) 2 1 2]; ring
  · change partialDeriv 0 (fun y ↦ maxwellStress Λ y 2 0) x +
        partialDeriv 1 (fun y ↦ maxwellStress Λ y 2 1) x +
        partialDeriv 2 (fun y ↦ maxwellStress Λ y 2 2) x = 0
    simp_rw [maxwellStress_20, maxwellStress_21, maxwellStress_22, partialDeriv_neg]
    rw [partialDeriv_add 2 (hf_diff 1 1 0) (hf_diff 0 0 1),
      partialDeriv3_comm23 (hcomp 1) 0 0 2, partialDeriv3_comm12 (hcomp 1) 0 2 0,
      partialDeriv3_comm23 (hcomp 0) 1 1 2, partialDeriv3_comm12 (hcomp 0) 1 2 1]; ring

private lemma partialDeriv_eq_zero_of_eventuallyEq_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : f =ᶠ[𝓝 x] 0) (i : Fin d) :
    partialDeriv i f x = 0 := by
  rw [partialDeriv_congr_nhds i hf]; simp

private lemma partialDeriv2_eq_zero_of_eventuallyEq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : f =ᶠ[𝓝 x] 0) (i j : Fin d) : partialDeriv i (partialDeriv j f) x = 0 := by
  have hj : partialDeriv j f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf.eventually_nhds] with y hy
    exact partialDeriv_eq_zero_of_eventuallyEq_zero hy j
  exact partialDeriv_eq_zero_of_eventuallyEq_zero hj i

theorem maxwellStress_eq_zero_of_eventuallyEq_zero
    {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hΛ : Λ =ᶠ[𝓝 x] 0) : maxwellStress Λ x = 0 := by
  have hcomp : ∀ k : Fin 3, (fun y ↦ Λ y k) =ᶠ[𝓝 x] 0 := fun k ↦ hΛ.mono fun y hy ↦ by simp [hy]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [maxwellStress_diag, partialDeriv2_eq_zero_of_eventuallyEq_zero (hcomp (i + 1)),
      partialDeriv2_eq_zero_of_eventuallyEq_zero (hcomp (i + 2)), add_zero, Matrix.zero_apply]
  · simp only [maxwellStress_def, Matrix.of_apply, hij, ↓reduceIte, Matrix.zero_apply]
    rw [partialDeriv2_eq_zero_of_eventuallyEq_zero (hcomp (-(i + j))), neg_zero]

theorem isZeroTractionOn_maxwellStress_of_vanish_near_frontier
    {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hΛ : ∀ x ∈ frontier Ω, Λ =ᶠ[𝓝 x] 0) : IsZeroTractionOn (maxwellStress Λ) n (frontier Ω) := by
  intro x hx; rw [maxwellStress_eq_zero_of_eventuallyEq_zero (hΛ x hx)]; simp

theorem isResidualStressOn_maxwellStress_of_vanish_near_frontier
    {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))}
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hU : IsOpen U) (hsub : Ω ⊆ U) (hΛ_cd : ContDiffOn ℝ 3 Λ U)
    (hΛ_bdy : ∀ x ∈ frontier Ω, Λ =ᶠ[𝓝 x] 0) : IsResidualStressOn (maxwellStress Λ) Ω U n :=
  ⟨fun x _ ↦ isSymm_maxwellStress Λ x, contDiffOn_maxwellStress hΛ_cd hU (by norm_num),
    fun x hx ↦ divMatrix_maxwellStress (hΛ_cd.contDiffAt (hU.mem_nhds (hsub hx))),
    isZeroTractionOn_maxwellStress_of_vanish_near_frontier n hΛ_bdy⟩

end MaxwellStress

/-! ### 3. Canonical Three-Component Eigenstrain Uniqueness Conjecture -/

section OpenConjecture

/-- Upper-triangular index pairs $(i, j)$ ($i \le j$) for symmetric $3 \times 3$ matrices. -/
abbrev SymmIndex3 := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- The three off-diagonal shear index pairs $(0,1), (0,2), (1,2)$ in `SymmIndex3`. -/
def shearSymmIndices : Finset SymmIndex3 :=
  {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩}

/-- The three diagonal normal index pairs $(0,0), (1,1), (2,2)$ in `SymmIndex3`. -/
def diagSymmIndices : Finset SymmIndex3 :=
  {⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 2), by decide⟩}

theorem shearSymmIndices_card : shearSymmIndices.card = 3 := by decide

theorem diagSymmIndices_card : diagSymmIndices.card = 3 := by decide

/-- Definitional unfolding of `shearSymmIndices`. -/
theorem shearSymmIndices_def :
    shearSymmIndices = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := rfl

/-- Definitional unfolding of `diagSymmIndices`. -/
theorem diagSymmIndices_def :
    diagSymmIndices = {⟨(0, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(2, 2), by decide⟩} := rfl

/-- Membership characterization for `shearSymmIndices`. -/
@[simp, grind =] theorem mem_shearSymmIndices_iff (p : SymmIndex3) :
    p ∈ shearSymmIndices ↔ p.1.1 < p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [shearSymmIndices_def]

/-- Membership characterization for `diagSymmIndices`. -/
@[simp, grind =] theorem mem_diagSymmIndices_iff (p : SymmIndex3) :
    p ∈ diagSymmIndices ↔ p.1.1 = p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [diagSymmIndices_def]

/-- **Canonical Open Conjecture (Isotropic Three-Component Eigenstrain Strain Uniqueness)**:
for every bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$, open
$U \supseteq \overline{\Omega}$, $E > 0$, $-1 < \nu < 1/2$, symmetric $C^2$ strain fields
$\varepsilon_1, \varepsilon_2$ on $U$ whose Hooke stresses satisfy equilibrium on $\Omega$ and
zero traction on $\partial^* \Omega$, and any $S \subseteq \mathrm{SymmIndex3}$ with $|S| = 3$,
agreement on $S$ over $\Omega$ forces $\varepsilon_1 = \varepsilon_2$ on $\Omega$. -/
def IsotropicEigenstrainThreeComponentUniquenessConjecture : Prop :=
  ∀ (Ω U : Set (EuclideanSpace ℝ (Fin 3))), IsBoundedLipschitzDomain Ω → IsOpen U →
    closure Ω ⊆ U → ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
    ∀ (ε₁ ε₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ x ∈ U, (ε₁ x).IsSymm) → (∀ x ∈ U, (ε₂ x).IsSymm) →
      ContDiffOn ℝ 2 ε₁ U → ContDiffOn ℝ 2 ε₂ U →
      IsEquilibriumStressOn
        (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x)) Ω →
      IsEquilibriumStressOn
        (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x)) Ω →
      IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x))
        (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
        (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
      IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x))
        (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
        (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
      ∀ (S : Finset SymmIndex3), S.card = 3 →
      (∀ x ∈ Ω, ∀ p ∈ S, ε₁ x p.1.1 p.1.2 = ε₂ x p.1.1 p.1.2) → ∀ x ∈ Ω, ε₁ x = ε₂ x

theorem isotropicEigenstrainThreeComponentUniquenessConjecture_def :
    IsotropicEigenstrainThreeComponentUniquenessConjecture =
      ∀ (Ω U : Set (EuclideanSpace ℝ (Fin 3))), IsBoundedLipschitzDomain Ω → IsOpen U →
        closure Ω ⊆ U → ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
        ∀ (ε₁ ε₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ x ∈ U, (ε₁ x).IsSymm) → (∀ x ∈ U, (ε₂ x).IsSymm) →
          ContDiffOn ℝ 2 ε₁ U → ContDiffOn ℝ 2 ε₂ U →
          IsEquilibriumStressOn
            (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x)) Ω →
          IsEquilibriumStressOn
            (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x)) Ω →
          IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x))
            (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
            (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
          IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x))
            (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
            (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
          ∀ (S : Finset SymmIndex3), S.card = 3 →
          (∀ x ∈ Ω, ∀ p ∈ S, ε₁ x p.1.1 p.1.2 = ε₂ x p.1.1 p.1.2) → ∀ x ∈ Ω, ε₁ x = ε₂ x := rfl

@[simp, grind =] theorem isotropicEigenstrainThreeComponentUniquenessConjecture_iff :
    IsotropicEigenstrainThreeComponentUniquenessConjecture ↔
      ∀ (Ω U : Set (EuclideanSpace ℝ (Fin 3))), IsBoundedLipschitzDomain Ω → IsOpen U →
        closure Ω ⊆ U → ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
        ∀ (ε₁ ε₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ x ∈ U, (ε₁ x).IsSymm) → (∀ x ∈ U, (ε₂ x).IsSymm) →
          ContDiffOn ℝ 2 ε₁ U → ContDiffOn ℝ 2 ε₂ U →
          IsEquilibriumStressOn
            (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x)) Ω →
          IsEquilibriumStressOn
            (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x)) Ω →
          IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ x))
            (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
            (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
          IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ x))
            (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
            (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
          ∀ (S : Finset SymmIndex3), S.card = 3 →
          (∀ x ∈ Ω, ∀ p ∈ S, ε₁ x p.1.1 p.1.2 = ε₂ x p.1.1 p.1.2) → ∀ x ∈ Ω, ε₁ x = ε₂ x :=
  Iff.rfl

theorem isotropicEigenstrainThreeComponentUniquenessConjecture_iff_zero :
    IsotropicEigenstrainThreeComponentUniquenessConjecture ↔
      ∀ (Ω U : Set (EuclideanSpace ℝ (Fin 3))), IsBoundedLipschitzDomain Ω → IsOpen U →
        closure Ω ⊆ U → ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
        ∀ (ε : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ x ∈ U, (ε x).IsSymm) → ContDiffOn ℝ 2 ε U →
          IsEquilibriumStressOn
            (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) Ω →
          IsZeroTractionOn (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x))
            (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
            (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) →
          ∀ (S : Finset SymmIndex3), S.card = 3 →
          (∀ x ∈ Ω, ∀ p ∈ S, ε x p.1.1 p.1.2 = 0) → ∀ x ∈ Ω, ε x = 0 := by
  let hookeCLM : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ := fun E ν ↦
    LinearMap.toContinuousLinearMap
      { toFun := hookeStress (lameFirstParam E ν) (shearModulus E ν)
        map_add' := hookeStress_add _ _, map_smul' := fun c A ↦ hookeStress_smul _ _ c A }
  constructor
  · intro hConj Ω U hΩ hU hsub E ν hE hν₁ hν₂ ε hsymm hcd heq htr S hS hvan
    have h0_eq : IsEquilibriumStressOn
        (fun _ ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) 0) Ω := by
      intro _ _; ext i; simp [divMatrix_apply, hookeStress_zero]
    have h0_tr : IsZeroTractionOn
        (fun _ ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) 0)
        (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
        (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) := by
      intro _ _; simp [hookeStress_zero]
    exact hConj Ω U hΩ hU hsub E ν hE hν₁ hν₂ ε 0 hsymm (fun _ _ ↦ isSymm_zero) hcd
      contDiffOn_const heq h0_eq htr h0_tr S hS
      (fun x hx p hp ↦ by simpa only [Pi.zero_apply, Matrix.zero_apply] using hvan x hx p hp)
  · intro hZero Ω U hΩ hU hsub E ν hE hν₁ hν₂ ε₁ ε₂ hs₁ hs₂ hc₁ hc₂ he₁ he₂ ht₁ ht₂
      S hS hag x hx
    let σ₁ := fun y ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ y)
    let σ₂ := fun y ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₂ y)
    have hσ₁_cd : ContDiffOn ℝ 1 σ₁ U :=
      (hookeCLM E ν).contDiff.contDiffOn.comp (hc₁.of_le (by norm_num)) (mapsTo_univ _ _)
    have hσ₂_cd : ContDiffOn ℝ 1 σ₂ U :=
      (hookeCLM E ν).contDiff.contDiffOn.comp (hc₂.of_le (by norm_num)) (mapsTo_univ _ _)
    have hfn : (fun y ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ y - ε₂ y)) =
        fun y ↦ σ₁ y - σ₂ y := funext fun y ↦ hookeStress_sub _ _ _ _
    have hdiff_eq : IsEquilibriumStressOn
        (fun y ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ y - ε₂ y)) Ω := by
      rw [hfn]; exact he₁.sub hU (subset_closure.trans hsub) hσ₁_cd hσ₂_cd he₂
    have hdiff_tr : IsZeroTractionOn
        (fun y ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε₁ y - ε₂ y))
        (outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
        (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) := by
      rw [hfn]; exact ht₁.sub ht₂
    exact sub_eq_zero.mp (hZero Ω U hΩ hU hsub E ν hE hν₁ hν₂ (fun y ↦ ε₁ y - ε₂ y)
      (fun y hy ↦ (hs₁ y hy).sub (hs₂ y hy)) (hc₁.sub hc₂) hdiff_eq hdiff_tr S hS
      (fun y hy p hp ↦ by simp [Matrix.sub_apply, hag y hy p hp]) x hx)

end OpenConjecture

/-! ### 4. Concrete `Fin 3` Maxwell and Conjecture Witnesses -/

section Witnesses

private lemma partialDeriv_proj_fin3 (k i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x = if i = k then 1 else 0 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [partialDeriv_apply, hproj.fderiv]; change Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) k = _
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private lemma partialDeriv_proj_pow_fin3 (k : Fin 3) :
    ∀ n : ℕ, ∀ i : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
      partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 1)) x =
        if i = k then ((n + 1 : ℕ) : ℝ) * (x k) ^ n else 0
  | 0, i, x => by simpa using partialDeriv_proj_fin3 k i x
  | n + 1, i, x => by
    have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
    have hdn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 1)) x :=
      hd.pow (n + 1)
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ (n + 2)) =
        fun y ↦ y k * (y k) ^ (n + 1) from funext fun y ↦ by ring,
      partialDeriv_fun_mul i hd hdn, partialDeriv_proj_fin3, partialDeriv_proj_pow_fin3 k n i x]
    split_ifs <;> push_cast <;> ring

private lemma partialDeriv_mul_proj_sq_fin3 (k : Fin 3) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv i (fun y ↦ f y * (y k) ^ 2) x =
      partialDeriv i f x * (x k) ^ 2 + f x * (if i = k then 2 * x k else 0) := by
  have hk : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y k) ^ 2) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt).pow 2
  rw [partialDeriv_fun_mul i hf hk, partialDeriv_proj_pow_fin3 k 1]; simp

/-- Polynomial Maxwell stress witness on $\mathbb{R}^3$. -/
theorem maxwellStress_polynomial_witness :
    let Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2 * (x 1) ^ 2 * (x 2) ^ 2, 0, 0]
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    ContDiff ℝ ∞ Λ ∧ (∀ x, divMatrix (maxwellStress Λ) x = 0) ∧
      maxwellStress Λ p 1 1 = 2 ∧ maxwellStress Λ p 1 2 = -4 := by
  let L0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let L1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let L2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0) ^ 2 * (x 1) ^ 2 * (x 2) ^ 2
  let Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![f x, 0, 0]
  have hΛ_eq : Λ = fun x ↦ ((x 0) ^ 2 * (x 1) ^ 2 * (x 2) ^ 2) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    funext x; ext i; fin_cases i <;> simp [Λ, f, EuclideanSpace.single]
  have hΛ_cd : ContDiff ℝ ∞ Λ := by
    rw [hΛ_eq]
    exact (((L0.contDiff.pow 2).mul (L1.contDiff.pow 2)).mul
      (L2.contDiff.pow 2)).smul contDiff_const
  have hd0 : ∀ i (y : EuclideanSpace ℝ (Fin 3)),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z i) ^ 2) y := fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).pow 2
  have hd01 : ∀ y : EuclideanSpace ℝ (Fin 3),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0) ^ 2 * (z 1) ^ 2) y :=
    fun y ↦ (hd0 0 y).fun_mul (hd0 1 y)
  have hL2 : ∀ y : EuclideanSpace ℝ (Fin 3),
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) y :=
    fun _ ↦ L2.differentiableAt
  have hf_d2 : partialDeriv 2 f = fun y ↦ (2 * y 2) * (y 0) ^ 2 * (y 1) ^ 2 := funext fun y ↦ by
    rw [show f = fun z ↦ ((z 0) ^ 2 * (z 1) ^ 2) * (z 2) ^ 2 from rfl,
      partialDeriv_mul_proj_sq_fin3 2 (hd01 y),
      partialDeriv_mul_proj_sq_fin3 1 (hd0 0 y), partialDeriv_proj_pow_fin3 0 1]
    simp; ring
  have hf_d12 : partialDeriv 1 (partialDeriv 2 f) = fun y ↦ 4 * (y 0) ^ 2 * y 1 * y 2 :=
    funext fun y ↦ by
      have h2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 2) y :=
        (hL2 y).const_mul 2
      have h2d : partialDeriv 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 2) y = 0 := by
        change partialDeriv 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) • z 2) y = 0
        rw [partialDeriv_const_smul 1 (2 : ℝ) (hL2 y), partialDeriv_proj_fin3]; simp
      rw [hf_d2, partialDeriv_mul_proj_sq_fin3 1 (h2.fun_mul (hd0 0 y)),
        partialDeriv_mul_proj_sq_fin3 0 h2, h2d]
      simp; ring
  have hf_d22 : partialDeriv 2 (partialDeriv 2 f) = fun y ↦ 2 * (y 0) ^ 2 * (y 1) ^ 2 :=
    funext fun y ↦ by
      have h2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 2) y :=
        (hL2 y).const_mul 2
      have h2d : partialDeriv 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 2) y = 2 := by
        change partialDeriv 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) • z 2) y = 2
        rw [partialDeriv_const_smul 2 (2 : ℝ) (hL2 y), partialDeriv_proj_fin3]; simp
      rw [hf_d2, show (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 2 * (z 0) ^ 2 * (z 1) ^ 2) =
          fun z ↦ (2 * z 2) * ((z 0) ^ 2 * (z 1) ^ 2) from funext fun z ↦ by ring,
        partialDeriv_fun_mul 2 h2 (hd01 y),
        partialDeriv_mul_proj_sq_fin3 1 (hd0 0 y), partialDeriv_proj_pow_fin3 0 1, h2d]
      simp; ring
  refine ⟨hΛ_cd, fun x ↦ divMatrix_maxwellStress (hΛ_cd.contDiffAt.of_le (by simp)), ?_, ?_⟩
  · have hΛ2 : (fun y ↦ Λ y 2) = 0 := funext fun _ ↦ rfl
    have hpd0 : partialDeriv 0 (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 :=
      funext fun y ↦ partialDeriv_zero 0 y
    rw [maxwellStress_11, show (fun y ↦ Λ y 0) = f from rfl, hΛ2, hpd0, partialDeriv_zero,
      zero_add, hf_d22]
    simp
  · rw [maxwellStress_12, show (fun y ↦ Λ y 0) = f from rfl, hf_d12]
    simp

private def cutoffBallMaxwellPotential (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (χ y * ((1 / 2 : ℝ) * (y 1) ^ 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma contDiff_cutoffBallMaxwellPotential {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (cutoffBallMaxwellPotential χ) := by
  let L1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  exact (hχ.mul (contDiff_const.mul (L1.contDiff.pow 2))).smul contDiff_const

private lemma cutoffBallMaxwellPotential_eventuallyEq_zero_frontier
    {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hχ_supp : tsupport χ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    cutoffBallMaxwellPotential χ =ᶠ[𝓝 x] 0 := by
  have hx_notin : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa only [Metric.isOpen_ball.interior_eq] using hx.2
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
    (fun h ↦ hx_notin (hχ_supp h))] with y hy
  simp [cutoffBallMaxwellPotential, image_eq_zero_of_notMem_tsupport hy]

private lemma maxwellStress_cutoffBallMaxwellPotential_22_zero
    {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hχ_one : χ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] 1) :
    maxwellStress (cutoffBallMaxwellPotential χ) 0 2 2 = 1 := by
  let L1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 1) ^ 2
  have hΛ_near0 : (fun y ↦ cutoffBallMaxwellPotential χ y 0) =ᶠ[𝓝 0] q := by
    filter_upwards [hχ_one] with y hy
    simp [cutoffBallMaxwellPotential, hy, q, EuclideanSpace.single]
  have hΛ2 : (fun y ↦ cutoffBallMaxwellPotential χ y 1) = 0 := funext fun y ↦ by
    simp [cutoffBallMaxwellPotential, EuclideanSpace.single]
  have hq_d1 : partialDeriv 1 q = fun y ↦ y 1 := funext fun y ↦ by
    have h1d : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 1) ^ 2) y :=
      L1.differentiableAt.pow 2
    change partialDeriv 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) • (z 1) ^ 2) y = y 1
    rw [partialDeriv_const_smul 1 (1 / 2 : ℝ) h1d, partialDeriv_proj_pow_fin3 1 1]
    simp
  have h1_near0 :
      partialDeriv 1 (fun y ↦ cutoffBallMaxwellPotential χ y 0) =ᶠ[𝓝 0] partialDeriv 1 q := by
    filter_upwards [hΛ_near0.eventually_nhds] with y hy
    exact partialDeriv_congr_nhds 1 hy
  have hpd0 : partialDeriv 0 (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = 0 :=
    funext fun y ↦ partialDeriv_zero 0 y
  rw [maxwellStress_22, hΛ2, hpd0, partialDeriv_zero, add_zero,
    partialDeriv_congr_nhds 1 h1_near0, hq_d1, partialDeriv_proj_fin3]
  simp

private lemma isResidualStressOn_cutoffBallMaxwellPotential
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_one : χ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] 1)
    (hχ_supp : tsupport χ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let σ := maxwellStress (cutoffBallMaxwellPotential χ)
    IsResidualStressOn σ Ω Set.univ n ∧ ContDiffOn ℝ 2 σ Set.univ ∧ σ 0 2 2 = 1 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  let Λ := cutoffBallMaxwellPotential χ
  have hΛ_cd : ContDiffOn ℝ 3 Λ Set.univ :=
    (contDiff_cutoffBallMaxwellPotential hχ_cd).contDiffOn.of_le (by simp)
  have hΛ_cd4 : ContDiffOn ℝ 4 Λ Set.univ :=
    (contDiff_cutoffBallMaxwellPotential hχ_cd).contDiffOn.of_le (by simp)
  have hΛ_bdy : ∀ x ∈ frontier Ω, Λ =ᶠ[𝓝 x] 0 := fun _ hx ↦
    cutoffBallMaxwellPotential_eventuallyEq_zero_frontier hχ_supp hx
  refine ⟨isResidualStressOn_maxwellStress_of_vanish_near_frontier n isOpen_univ
      (subset_univ Ω) hΛ_cd hΛ_bdy,
    contDiffOn_maxwellStress hΛ_cd4 isOpen_univ (by norm_num),
    maxwellStress_cutoffBallMaxwellPotential_22_zero hχ_one⟩

private lemma conjecture_hypotheses_of_residualStress
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hres : IsResidualStressOn σ Ω Set.univ n)
    (hσ_cd : ContDiffOn ℝ 2 σ Set.univ)
    (hσ0 : σ 0 2 2 = 1) :
    ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
      let ε := hookeComplianceField E ν σ
      (∀ x, (ε x).IsSymm) ∧ ContDiffOn ℝ 2 ε Set.univ ∧
      IsEquilibriumStressOn
        (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) Ω ∧
      IsZeroTractionOn
        (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) n
        (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) ∧
      ε 0 ≠ 0 := by
  intro E ν hE hν₁ hν₂ ε
  have hν₁' : 1 + ν ≠ 0 := by linarith
  have hν₂' : 1 - 2 * ν ≠ 0 := by linarith
  have hhooke : (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) = σ :=
    funext fun x ↦ hookeStress_hookeCompliance hE.ne' hν₁' hν₂' (σ x)
  refine ⟨fun x ↦ isSymm_hookeComplianceField E ν (hres.isSymm x (mem_univ x)),
    contDiffOn_hookeComplianceField E ν hσ_cd, ?_, ?_, ?_⟩
  · rw [hhooke]; exact hres.isEquilibriumStressOn
  · rw [hhooke]; exact hres.isZeroTractionOn.mono reducedBoundary_subset_frontier
  · intro hε0
    have h0 := (congrFun hhooke 0).symm
    rw [hε0, hookeStress_zero] at h0
    have h22 := congrFun (congrFun h0 2) 2
    rw [hσ0, Matrix.zero_apply] at h22; exact one_ne_zero h22

/-- Intended-domain non-vacuity witness on $B(0, 1) \subset \mathbb{R}^3$. -/
theorem exists_residualStress_and_conjecture_hypotheses_ball_fin3 :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let n := outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω
    ∃ σ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ,
      IsBoundedLipschitzDomain Ω ∧ IsResidualStressOn σ Ω Set.univ n ∧ σ 0 2 2 = 1 ∧
      ∀ (E ν : ℝ), 0 < E → -1 < ν → ν < 1 / 2 →
        let ε := hookeComplianceField E ν σ
        (∀ x, (ε x).IsSymm) ∧ ContDiffOn ℝ 2 ε Set.univ ∧
        IsEquilibriumStressOn
          (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) Ω ∧
        IsZeroTractionOn
          (fun x ↦ hookeStress (lameFirstParam E ν) (shearModulus E ν) (ε x)) n
          (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) ∧
        ε 0 ≠ 0 := by
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_supp⟩ := _root_.IsCompact.exists_contDiff_cutoff
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2))
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hχ_nhds : χ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] 1 :=
    mem_interior_iff_mem_nhds.mp (hχ_one (Metric.mem_closedBall_self (by norm_num)))
  obtain ⟨hres, hσ_cd, hσ0⟩ :=
    isResidualStressOn_cutoffBallMaxwellPotential _ χ hχ_cd hχ_nhds hχ_supp
  exact ⟨maxwellStress (cutoffBallMaxwellPotential χ),
    isBoundedLipschitzDomain_ball3 0 zero_lt_one,
    hres, hσ0, conjecture_hypotheses_of_residualStress _ _ _ hres hσ_cd hσ0⟩

end Witnesses

end Elasticity

end
