module

public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Anelasticity: Eigenstrain Equilibrium, Spectral Positivity, and Metric KKT Solvers

Reusable continuum-mechanics, spectral-cone, and metric-weighted optimization theory
built on `PaperLib.Analysis.Elasticity.WalpoleProjector`,
`PaperLib.Analysis.Elasticity.PlaneVoigt`, and `PaperLib.Analysis.PDE.Biharmonic`:

1. **Eigenstrain constitutive algebra, variational equilibrium, and Betti reciprocity**:
   stress `Elasticity.eigenstrainStress`, stored elastic energy `Elasticity.eigenstrainEnergy`,
   directional variation and lower bounds under symmetric positive-semidefiniteness of the
   fourth-order elasticity tensor, continuum weak equilibrium
   `Elasticity.HasEigenstrainEquilibrium`, equivalence with potential-energy minimization
   (`Elasticity.hasEigenstrainEquilibrium_iff_isMinOn`), Betti's reciprocal identity for
   eigenstrains (`Elasticity.betti_reciprocal_eigenstrain`), and load-free residual stress
   `Elasticity.residualStressField`.
2. **Two-dimensional symmetric minimum eigenvalue and engineering-strain PSD cone**:
   closed-form minimum eigenvalue `Elasticity.symmMinEigenvalue2` and its 2D Voigt strain
   counterpart `Elasticity.voigtStrainMinEigenvalue2`, exact spectral equivalence with
   `Matrix.PosSemidef` and `Matrix.PosDef`, superadditivity, continuity, concavity, convexity and
   closedness of the positive-semidefinite strain cone, and polar radial/hoop projections
   (`Elasticity.radialStressComponent`, `Elasticity.hoopStressComponent`).
3. **Diagonal metric-weighted null-space projectors and KKT closed-form solvers**:
   diagonal positive-definite metric matrices `Elasticity.diagPosMatrix`, explicit inverse and
   square root, metric-weighted orthogonal null-space projector `Elasticity.metricKerProjector`,
   right/left inverse operators `Elasticity.metricRightInv` and `Elasticity.metricLeftInv`,
   positive semidefiniteness of the projected inverse metric `Elasticity.metricProjectedInv`, unique
   closed-form KKT solutions for linearly constrained metric-regularized problems, and the
   cone-interiority threshold for perturbed positive-semidefinite increments.

## Main declarations

- `Elasticity.eigenstrainStress`, `Elasticity.eigenstrainEnergy`,
  `Elasticity.eigenstrainEnergy_add`, `Elasticity.eigenstrainEnergy_add_ge`,
  `Elasticity.HasEigenstrainEquilibrium`, `Elasticity.hasEigenstrainEquilibrium_iff_isMinOn`,
  `Elasticity.betti_reciprocal_eigenstrain`, `Elasticity.residualStressField`,
  `Elasticity.integral_inner_residualStressField_eq_zero`,
  `Elasticity.hasEigenstrainEquilibrium_compatible`.
- `Elasticity.symmMinEigenvalue2`, `Elasticity.voigtStrainMinEigenvalue2`,
  `Elasticity.voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2`,
  `Elasticity.symmMinEigenvalue2_nonneg_iff_posSemidef`,
  `Elasticity.voigtStrainMinEigenvalue2_nonneg_iff_posSemidef`,
  `Elasticity.symmMinEigenvalue2_pos_iff_posDef`,
  `Elasticity.symmMinEigenvalue2_add_ge`, `Elasticity.continuous_voigtStrainMinEigenvalue2`,
  `Elasticity.concaveOn_voigtStrainMinEigenvalue2`,
  `Elasticity.convex_posSemidef_ofVoigtStrain2`,
  `Elasticity.isClosed_posSemidef_ofVoigtStrain2`,
  `Elasticity.radialStressComponent`, `Elasticity.hoopStressComponent`,
  `Elasticity.radialStressComponent_add_hoopStressComponent`.
- `Elasticity.diagPosMatrix`, `Elasticity.posDef_diagPosMatrix_iff`,
  `Elasticity.diagPosMatrixInvSqrt_mul_self`, `Elasticity.metricKerProjector`,
  `Elasticity.metricRightInv`, `Elasticity.metricLeftInv`, `Elasticity.metricProjectedInv`,
  `Elasticity.isSymm_metricKerProjector`, `Elasticity.metricKerProjector_mul_self`,
  `Elasticity.posSemidef_metricProjectedInv`, `Elasticity.metricWeightedKktSol`,
  `Elasticity.metricWeightedKktMul`, `Elasticity.isMetricWeightedKkt_sol_mul`,
  `Elasticity.metricWeightedKkt_iff`, `Elasticity.existsUnique_metricWeightedKkt`,
  `Elasticity.voigtStrainMinEigenvalue2_sub_smul_nonneg_of_pos`.
-/

@[expose] public section

namespace Elasticity

open Matrix MeasureTheory PaperLib.Analysis.PDE Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Eigenstrain Constitutive Algebra, Variational Equilibrium, and Betti Reciprocity -/

section EigenstrainConstitutive

variable {ι : Type*} [Fintype ι]

/-- Cauchy stress tensor `C : (ε - εg)` induced by total strain `ε` and eigenstrain `εg`. -/
def eigenstrainStress (C : FourthOrderTensor ι) (ε εg : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  applyMatrix C (ε - εg)

theorem eigenstrainStress_def (C : FourthOrderTensor ι) (ε εg : Matrix ι ι ℝ) :
    eigenstrainStress C ε εg = applyMatrix C (ε - εg) := rfl

@[simp, grind =]
theorem eigenstrainStress_zero_right (C : FourthOrderTensor ι) (ε : Matrix ι ι ℝ) :
    eigenstrainStress C ε 0 = applyMatrix C ε := by
  rw [eigenstrainStress_def, sub_zero]

@[simp, grind =]
theorem eigenstrainStress_self (C : FourthOrderTensor ι) (ε : Matrix ι ι ℝ) :
    eigenstrainStress C ε ε = 0 := by
  rw [eigenstrainStress_def, sub_self, applyMatrix_zero_right]

theorem eigenstrainStress_eq_sub (C : FourthOrderTensor ι) (ε εg : Matrix ι ι ℝ) :
    eigenstrainStress C ε εg = applyMatrix C ε - applyMatrix C εg := by
  rw [eigenstrainStress_def, applyMatrix_sub_right]

theorem isSymm_eigenstrainStress {C : FourthOrderTensor ι} (hmin : HasMinorSymm C)
    (ε εg : Matrix ι ι ℝ) : (eigenstrainStress C ε εg).IsSymm :=
  isSymm_applyMatrix_of_hasMinorSymm hmin (ε - εg)

/-- Elastic stored energy `(1 / 2) * ⟪C : (ε - εg), ε - εg⟫_ℝ` with eigenstrain `εg`. -/
noncomputable def eigenstrainEnergy (C : FourthOrderTensor ι) (ε εg : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪eigenstrainStress C ε εg, ε - εg⟫_ℝ

theorem eigenstrainEnergy_def (C : FourthOrderTensor ι) (ε εg : Matrix ι ι ℝ) :
    eigenstrainEnergy C ε εg = (1 / 2 : ℝ) * ⟪eigenstrainStress C ε εg, ε - εg⟫_ℝ := rfl

@[simp, grind =]
theorem eigenstrainEnergy_self (C : FourthOrderTensor ι) (ε : Matrix ι ι ℝ) :
    eigenstrainEnergy C ε ε = 0 := by
  simp [eigenstrainEnergy_def]

private lemma frobenius_inner_smul_right_real (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma sum_comm_2_2 (f : ι → ι → ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, ∑ p : ι, ∑ q : ι, f k l p q =
      ∑ p : ι, ∑ q : ι, ∑ k : ι, ∑ l : ι, f k l p q := by
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma inner_applyMatrix_comm {C : FourthOrderTensor ι}
    (hmaj : HasMajorSymm C) (A B : Matrix ι ι ℝ) :
    ⟪applyMatrix C A, B⟫_ℝ = ⟪applyMatrix C B, A⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, applyMatrix_apply, Finset.sum_mul]
  rw [sum_comm_2_2]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(hasMajorSymm_iff.mp hmaj) k l i j]; ring

/-- Exact quadratic expansion of `eigenstrainEnergy` under a strain perturbation `η`:
`W(ε + η, εg) = W(ε, εg) + ⟪C : (ε - εg), η⟫_ℝ + (1 / 2) * ⟪C : η, η⟫_ℝ`. -/
theorem eigenstrainEnergy_add {C : FourthOrderTensor ι} (hmaj : HasMajorSymm C)
    (ε η εg : Matrix ι ι ℝ) :
    eigenstrainEnergy C (ε + η) εg =
      eigenstrainEnergy C ε εg + ⟪eigenstrainStress C ε εg, η⟫_ℝ +
        (1 / 2 : ℝ) * ⟪applyMatrix C η, η⟫_ℝ := by
  rw [eigenstrainEnergy_def, eigenstrainEnergy_def, eigenstrainStress_def, eigenstrainStress_def]
  have hsub : ε + η - εg = (ε - εg) + η := by abel
  rw [hsub, applyMatrix_add_right, inner_add_left, inner_add_right, inner_add_right]
  have hsymm : ⟪applyMatrix C (ε - εg), η⟫_ℝ = ⟪applyMatrix C η, ε - εg⟫_ℝ :=
    inner_applyMatrix_comm hmaj (ε - εg) η
  linarith

/-- Lower bound `W(ε, εg) + ⟪C : (ε - εg), η⟫_ℝ ≤ W(ε + η, εg)` when `C` is positive
semidefinite on symmetric matrices. -/
theorem eigenstrainEnergy_add_ge {C : FourthOrderTensor ι} (hmaj : HasMajorSymm C)
    (hpsd : ∀ A : Matrix ι ι ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ)
    {ε η εg : Matrix ι ι ℝ} (hη : η.IsSymm) :
    eigenstrainEnergy C ε εg + ⟪eigenstrainStress C ε εg, η⟫_ℝ ≤
      eigenstrainEnergy C (ε + η) εg := by
  rw [eigenstrainEnergy_add hmaj]
  have hnn := hpsd η hη
  linarith

end EigenstrainConstitutive

section ContinuumEigenstrain

variable {d : ℕ}

/-- Continuum weak equilibrium for an elastic body on `Ω ⊆ ℝ^d` with eigenstrain field `εg` and
boundary traction `p` on `ΓN`:
`∫ x in Ω, ⟪C : (symmGrad u x - εg x), symmGrad φ x⟫_ℝ = ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN` for all
kinematically admissible variations `φ ∈ V`. -/
def HasEigenstrainEquilibrium
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  u ∈ V ∧ ∀ φ ∈ V,
    ∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ =
      ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN

theorem hasEigenstrainEquilibrium_def
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasEigenstrainEquilibrium V Ω ΓN μN C εg p u =
      (u ∈ V ∧ ∀ φ ∈ V,
        ∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ =
          ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN) := rfl

@[simp, grind =]
theorem hasEigenstrainEquilibrium_iff
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasEigenstrainEquilibrium V Ω ΓN μN C εg p u ↔
      (u ∈ V ∧ ∀ φ ∈ V,
        ∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ =
          ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN) := Iff.rfl

/-- Total elastic potential energy functional
`Π(v) = ∫ x in Ω, eigenstrainEnergy C (symmGrad v x) (εg x) - ∫ x in ΓN, ⟪p x, v x⟫_ℝ ∂μN`. -/
noncomputable def eigenstrainPotentialEnergy
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ x in Ω, eigenstrainEnergy C (symmGrad v x) (εg x)) -
    ∫ x in ΓN, ⟪p x, v x⟫_ℝ ∂μN

theorem eigenstrainPotentialEnergy_def
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    eigenstrainPotentialEnergy Ω ΓN μN C εg p v =
      (∫ x in Ω, eigenstrainEnergy C (symmGrad v x) (εg x)) -
        ∫ x in ΓN, ⟪p x, v x⟫_ℝ ∂μN := rfl

private lemma symmGrad_add_of_differentiable
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    symmGrad (u + v) x = symmGrad u x + symmGrad v x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu
  have hvj : DifferentiableAt ℝ (fun y ↦ v y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hv
  have h1 : (fun y ↦ (u + v) y i) = fun y ↦ u y i + v y i := rfl
  have h2 : (fun y ↦ (u + v) y j) = fun y ↦ u y j + v y j := rfl
  simp only [symmGrad_apply, Matrix.add_apply]
  rw [h1, h2, partialDeriv_add j hui hvi, partialDeriv_add i huj hvj]
  ring

private lemma symmGrad_smul_of_differentiable {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    symmGrad (c • u) x = c • symmGrad u x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu
  have h1 : (fun y ↦ (c • u) y i) = fun y ↦ c • u y i := rfl
  have h2 : (fun y ↦ (c • u) y j) = fun y ↦ c • u y j := rfl
  simp only [symmGrad_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h1, h2, partialDeriv_const_smul j c hui, partialDeriv_const_smul i c huj,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Variational equivalence for continuum eigenstrain elasticity**: for differentiable fields on
measurable `Ω` with integrable energy and work terms, weak equilibrium
`HasEigenstrainEquilibrium` is equivalent to global minimization of `eigenstrainPotentialEnergy`
over `V`. -/
theorem hasEigenstrainEquilibrium_iff_isMinOn
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))} {μN : Measure (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΓN : MeasurableSet ΓN)
    {C : FourthOrderTensor (Fin d)} (hmaj : HasMajorSymm C)
    (hpsd : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → 0 ≤ ⟪applyMatrix C A, A⟫_ℝ)
    {εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ v ∈ V, ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hintW : ∀ v ∈ V, IntegrableOn (fun x ↦ eigenstrainEnergy C (symmGrad v x) (εg x)) Ω)
    (hintB : ∀ u₁ ∈ V, ∀ u₂ ∈ V,
      IntegrableOn
        (fun x ↦ ⟪eigenstrainStress C (symmGrad u₁ x) (εg x), symmGrad u₂ x⟫_ℝ) Ω)
    (hintQ : ∀ v ∈ V, IntegrableOn (fun x ↦ ⟪applyMatrix C (symmGrad v x), symmGrad v x⟫_ℝ) Ω)
    (hintP : ∀ v ∈ V, IntegrableOn (fun x ↦ ⟪p x, v x⟫_ℝ) ΓN μN) :
    HasEigenstrainEquilibrium V Ω ΓN μN C εg p u ↔
      u ∈ V ∧ IsMinOn (eigenstrainPotentialEnergy Ω ΓN μN C εg p) (V : Set _) u := by
  refine ⟨fun ⟨huV, heq⟩ ↦ ⟨huV, fun v hvV ↦ ?_⟩, fun ⟨huV, hmin⟩ ↦ ⟨huV, fun φ hφV ↦ ?_⟩⟩
  · set φ := v - u
    have hφV : φ ∈ V := V.sub_mem hvV huV
    have hv_eq : v = u + φ := (add_sub_cancel u v).symm
    have hW_expand :
        (∫ x in Ω, eigenstrainEnergy C (symmGrad v x) (εg x)) =
          (∫ x in Ω, eigenstrainEnergy C (symmGrad u x) (εg x)) +
            (∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) +
            (1 / 2 : ℝ) * ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ := by
      have hpt : ∀ x ∈ Ω, eigenstrainEnergy C (symmGrad v x) (εg x) =
          eigenstrainEnergy C (symmGrad u x) (εg x) +
            ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ +
            (1 / 2 : ℝ) * ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ := by
        intro x hx
        rw [hv_eq, symmGrad_add_of_differentiable (hdiff u huV x hx) (hdiff φ hφV x hx)]
        exact eigenstrainEnergy_add hmaj (symmGrad u x) (symmGrad φ x) (εg x)
      have hInt1 : IntegrableOn
          (fun x ↦ eigenstrainEnergy C (symmGrad u x) (εg x) +
            ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) Ω :=
        (hintW u huV).add (hintB u huV φ hφV)
      have hInt2 : IntegrableOn
          (fun x ↦ (1 / 2 : ℝ) * ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ) Ω :=
        (hintQ φ hφV).const_mul (1 / 2 : ℝ)
      rw [setIntegral_congr_fun hΩ hpt]
      rw [integral_add hInt1 hInt2,
        integral_add (hintW u huV) (hintB u huV φ hφV), integral_const_mul]
    have hP_expand :
        (∫ x in ΓN, ⟪p x, v x⟫_ℝ ∂μN) =
          (∫ x in ΓN, ⟪p x, u x⟫_ℝ ∂μN) + ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN := by
      have hpt : ∀ x ∈ ΓN, ⟪p x, v x⟫_ℝ = ⟪p x, u x⟫_ℝ + ⟪p x, φ x⟫_ℝ := fun x _ ↦ by
        rw [hv_eq]
        exact inner_add_right (p x) (u x) (φ x)
      rw [setIntegral_congr_fun hΓN hpt, integral_add (hintP u huV) (hintP φ hφV)]
    have hquad_nn : 0 ≤ ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ :=
      integral_nonneg fun x ↦ hpsd (symmGrad φ x) (isSymm_symmGrad φ x)
    change eigenstrainPotentialEnergy Ω ΓN μN C εg p u ≤
      eigenstrainPotentialEnergy Ω ΓN μN C εg p v
    rw [eigenstrainPotentialEnergy_def, eigenstrainPotentialEnergy_def, hW_expand, hP_expand,
      heq φ hφV]
    linarith
  · have hquad_nn : 0 ≤ ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ :=
      integral_nonneg fun x ↦ hpsd (symmGrad φ x) (isSymm_symmGrad φ x)
    have hdir : ∀ t : ℝ,
        0 ≤ t * ((∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) -
          ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN) +
          (1 / 2 : ℝ) * t ^ 2 *
            ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ := by
      intro t
      have htV : u + t • φ ∈ (V : Set _) := V.add_mem huV (V.smul_mem t hφV)
      have hle : eigenstrainPotentialEnergy Ω ΓN μN C εg p u ≤
          eigenstrainPotentialEnergy Ω ΓN μN C εg p (u + t • φ) := hmin htV
      have hW_expand :
          (∫ x in Ω, eigenstrainEnergy C (symmGrad (u + t • φ) x) (εg x)) =
            (∫ x in Ω, eigenstrainEnergy C (symmGrad u x) (εg x)) +
              t * (∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) +
              (1 / 2 : ℝ) * t ^ 2 *
                ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ := by
        have hpt : ∀ x ∈ Ω, eigenstrainEnergy C (symmGrad (u + t • φ) x) (εg x) =
            eigenstrainEnergy C (symmGrad u x) (εg x) +
              t * ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ +
              (1 / 2 : ℝ) * t ^ 2 *
                ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ := by
          intro x hx
          rw [symmGrad_add_of_differentiable (hdiff u huV x hx)
              ((hdiff φ hφV x hx).const_smul t),
            symmGrad_smul_of_differentiable (hdiff φ hφV x hx),
            eigenstrainEnergy_add hmaj, applyMatrix_smul_right]
          rw [frobenius_inner_smul_right_real, frobenius_inner_smul_right_real,
            frobenius_inner_smul_left, RCLike.conj_to_real]
          ring
        have hInt1 : IntegrableOn
            (fun x ↦ eigenstrainEnergy C (symmGrad u x) (εg x) +
              t * ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) Ω :=
          (hintW u huV).add ((hintB u huV φ hφV).const_mul t)
        have hInt2 : IntegrableOn
            (fun x ↦ ((1 / 2 : ℝ) * t ^ 2) *
              ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ) Ω :=
          (hintQ φ hφV).const_mul ((1 / 2 : ℝ) * t ^ 2)
        rw [setIntegral_congr_fun hΩ hpt]
        rw [integral_add hInt1 hInt2,
          integral_add (hintW u huV) ((hintB u huV φ hφV).const_mul t),
          integral_const_mul, integral_const_mul]
      have hP_expand :
          (∫ x in ΓN, ⟪p x, (u + t • φ) x⟫_ℝ ∂μN) =
            (∫ x in ΓN, ⟪p x, u x⟫_ℝ ∂μN) + t * ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN := by
        have hpt : ∀ x ∈ ΓN, ⟪p x, (u + t • φ) x⟫_ℝ = ⟪p x, u x⟫_ℝ + t * ⟪p x, φ x⟫_ℝ :=
          fun x _ ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right]
        rw [setIntegral_congr_fun hΓN hpt, integral_add (hintP u huV) ((hintP φ hφV).const_mul t),
          integral_const_mul]
      rw [eigenstrainPotentialEnergy_def, eigenstrainPotentialEnergy_def,
        hW_expand, hP_expand] at hle
      linarith
    set A := (∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad φ x⟫_ℝ) -
      ∫ x in ΓN, ⟪p x, φ x⟫_ℝ ∂μN
    set B := ∫ x in Ω, ⟪applyMatrix C (symmGrad φ x), symmGrad φ x⟫_ℝ
    have hA_zero : A = 0 := by
      by_contra hne
      by_cases hB : B = 0
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hdir 1
          rw [hB] at h1
          linarith
        · have h1 := hdir (-1)
          rw [hB] at h1
          linarith
      · have hBpos : 0 < B := lt_of_le_of_ne hquad_nn (Ne.symm hB)
        set t := -A / B
        have hpoly := hdir t
        have hid : t * A + (1 / 2 : ℝ) * t ^ 2 * B = -(A ^ 2) / (2 * B) := by
          simp only [t]; field_simp [hB]; ring
        rw [hid] at hpoly
        have hneg : -(A ^ 2) / (2 * B) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hne)) (by positivity)
        linarith
    exact sub_eq_zero.mp hA_zero

/-- **Betti's reciprocal identity for eigenstrain elasticity**: if `u₀` solves the purely elastic
problem (`εg = 0`) under traction `p` and `u` solves the eigenstrain problem with eigenstrain `εg`
and the same traction `p`, then `∫ x in ΓN, ⟪p x, u x⟫_ℝ ∂μN` equals
`(∫ x in Ω, ⟪C : εg x, symmGrad u₀ x⟫_ℝ) + ∫ x in ΓN, ⟪p x, u₀ x⟫_ℝ ∂μN`. -/
theorem betti_reciprocal_eigenstrain
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))} {μN : Measure (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω)
    {C : FourthOrderTensor (Fin d)} (hmaj : HasMajorSymm C)
    {εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p u₀ u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₀ : HasEigenstrainEquilibrium V Ω ΓN μN C 0 p u₀)
    (hu : HasEigenstrainEquilibrium V Ω ΓN μN C εg p u)
    (hint1 : IntegrableOn (fun x ↦ ⟪applyMatrix C (symmGrad u x), symmGrad u₀ x⟫_ℝ) Ω)
    (hint2 : IntegrableOn (fun x ↦ ⟪applyMatrix C (εg x), symmGrad u₀ x⟫_ℝ) Ω) :
    ∫ x in ΓN, ⟪p x, u x⟫_ℝ ∂μN =
      (∫ x in Ω, ⟪applyMatrix C (εg x), symmGrad u₀ x⟫_ℝ) +
        ∫ x in ΓN, ⟪p x, u₀ x⟫_ℝ ∂μN := by
  have h0 := hu₀.2 u hu.1
  have h1 := hu.2 u₀ hu₀.1
  simp only [Pi.zero_apply, eigenstrainStress_zero_right] at h0
  have hsymm :
      (∫ x in Ω, ⟪applyMatrix C (symmGrad u₀ x), symmGrad u x⟫_ℝ) =
        ∫ x in Ω, ⟪applyMatrix C (symmGrad u x), symmGrad u₀ x⟫_ℝ :=
    setIntegral_congr_fun hΩ fun x _ ↦
      inner_applyMatrix_comm hmaj (symmGrad u₀ x) (symmGrad u x)
  have hsplit :
      (∫ x in Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad u₀ x⟫_ℝ) =
        (∫ x in Ω, ⟪applyMatrix C (symmGrad u x), symmGrad u₀ x⟫_ℝ) -
          ∫ x in Ω, ⟪applyMatrix C (εg x), symmGrad u₀ x⟫_ℝ := by
    have hpt : ∀ x ∈ Ω, ⟪eigenstrainStress C (symmGrad u x) (εg x), symmGrad u₀ x⟫_ℝ =
        ⟪applyMatrix C (symmGrad u x), symmGrad u₀ x⟫_ℝ -
          ⟪applyMatrix C (εg x), symmGrad u₀ x⟫_ℝ := fun x _ ↦ by
      rw [eigenstrainStress_eq_sub, inner_sub_left]
    rw [setIntegral_congr_fun hΩ hpt, integral_sub hint1 hint2]
  linarith

/-- Residual stress tensor field `C : (symmGrad u₀ x - εg x)` corresponding to a load-free
equilibrium displacement field `u₀`. -/
noncomputable def residualStressField (C : FourthOrderTensor (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  eigenstrainStress C (symmGrad u₀ x) (εg x)

theorem residualStressField_def (C : FourthOrderTensor (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    residualStressField C u₀ εg x = eigenstrainStress C (symmGrad u₀ x) (εg x) := rfl

/-- In a load-free eigenstrain equilibrium (`p = 0`), the residual stress field is `L^2(Ω)`-
orthogonal to `symmGrad φ` for every kinematically admissible displacement `φ ∈ V`. -/
theorem integral_inner_residualStressField_eq_zero
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    {Ω ΓN : Set (EuclideanSpace ℝ (Fin d))} {μN : Measure (EuclideanSpace ℝ (Fin d))}
    {C : FourthOrderTensor (Fin d)}
    {εg : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₀ : HasEigenstrainEquilibrium V Ω ΓN μN C εg 0 u₀) (hφ : φ ∈ V) :
    ∫ x in Ω, ⟪residualStressField C u₀ εg x, symmGrad φ x⟫_ℝ = 0 := by
  have h := hu₀.2 φ hφ
  simp only [Pi.zero_apply, inner_zero_left, integral_zero] at h
  exact h

/-- If the eigenstrain field is kinematically compatible (`εg = symmGrad w` on `Ω` for some
`w ∈ V`), then `w` solves the load-free equilibrium problem with identically zero residual
stress. -/
theorem hasEigenstrainEquilibrium_compatible
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (Ω ΓN : Set (EuclideanSpace ℝ (Fin d))) (μN : Measure (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : w ∈ V) :
    HasEigenstrainEquilibrium V Ω ΓN μN C (symmGrad w) 0 w ∧
      ∀ x, residualStressField C w (symmGrad w) x = 0 := by
  refine ⟨⟨hw, fun φ _ ↦ ?_⟩, fun x ↦ eigenstrainStress_self C (symmGrad w x)⟩
  simp [eigenstrainStress_self]

end ContinuumEigenstrain

/-! ### 2. Two-Dimensional Symmetric Minimum Eigenvalue and Engineering-Strain PSD Cone -/

section MinEigenvalue2D

/-- Smallest eigenvalue of a symmetric `2 × 2` real matrix `A`:
`λ_min(A) = (A₀₀ + A₁₁) / 2 - √(((A₀₀ - A₁₁) / 2)^2 + A₀₁^2)`. -/
noncomputable def symmMinEigenvalue2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A 0 0 + A 1 1) / 2 - Real.sqrt (((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2)

theorem symmMinEigenvalue2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMinEigenvalue2 A =
      (A 0 0 + A 1 1) / 2 - Real.sqrt (((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2) := rfl

@[simp, grind =]
theorem symmMinEigenvalue2_zero : symmMinEigenvalue2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [symmMinEigenvalue2_def]

@[simp, grind =]
theorem symmMinEigenvalue2_smul_one (c : ℝ) :
    symmMinEigenvalue2 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = c := by
  simp [symmMinEigenvalue2_def]

/-- Minimum eigenvalue of a 2D symmetric tensor given in engineering Voigt strain coordinates
`v = (γ₁₁, γ₂₂, γ₁₂)`. -/
noncomputable def voigtStrainMinEigenvalue2 (v : Fin 3 → ℝ) : ℝ :=
  (v 0 + v 1) / 2 - Real.sqrt (((v 0 - v 1) / 2) ^ 2 + v 2 ^ 2 / 4)

theorem voigtStrainMinEigenvalue2_def (v : Fin 3 → ℝ) :
    voigtStrainMinEigenvalue2 v =
      (v 0 + v 1) / 2 - Real.sqrt (((v 0 - v 1) / 2) ^ 2 + v 2 ^ 2 / 4) := rfl

@[simp, grind =]
theorem voigtStrainMinEigenvalue2_zero : voigtStrainMinEigenvalue2 (0 : Fin 3 → ℝ) = 0 := by
  simp [voigtStrainMinEigenvalue2_def]

/-- Exact bridge between `voigtStrainMinEigenvalue2 v` and
`symmMinEigenvalue2 (ofVoigtStrain2 v)`. -/
theorem voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2 (v : Fin 3 → ℝ) :
    voigtStrainMinEigenvalue2 v = symmMinEigenvalue2 (ofVoigtStrain2 v) := by
  rw [voigtStrainMinEigenvalue2_def, symmMinEigenvalue2_def, ofVoigtStrain2_apply_00,
    ofVoigtStrain2_apply_11, ofVoigtStrain2_apply_01]
  have hdiv : (v 2 / 2) ^ 2 = v 2 ^ 2 / 4 := by ring
  rw [hdiv]

/-- Positive scaling of `symmMinEigenvalue2` for `c ≥ 0`. -/
theorem symmMinEigenvalue2_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMinEigenvalue2 (c • A) = c * symmMinEigenvalue2 A := by
  rw [symmMinEigenvalue2_def, symmMinEigenvalue2_def]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hrad :
      ((c * A 0 0 - c * A 1 1) / 2) ^ 2 + (c * A 0 1) ^ 2 =
        c ^ 2 * (((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- Positive scaling of `voigtStrainMinEigenvalue2` for `c ≥ 0`. -/
theorem voigtStrainMinEigenvalue2_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Fin 3 → ℝ) :
    voigtStrainMinEigenvalue2 (c • v) = c * voigtStrainMinEigenvalue2 v := by
  rw [voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2,
    voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2]
  have hmap : ofVoigtStrain2 (c • v) = c • ofVoigtStrain2 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofVoigtStrain2_def] <;> ring
  rw [hmap, symmMinEigenvalue2_smul_nonneg hc]

private lemma quadForm_fin2_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) =
      A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two]
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  rw [h10]
  ring

/-- **Spectral characterization of positive semidefiniteness in 2D**: a symmetric `2 × 2` real
matrix `A` is positive semidefinite if and only if `0 ≤ symmMinEigenvalue2 A`. -/
theorem symmMinEigenvalue2_nonneg_iff_posSemidef {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    0 ≤ symmMinEigenvalue2 A ↔ A.PosSemidef := by
  rw [symmMinEigenvalue2_def]
  set m := (A 0 0 + A 1 1) / 2
  set d := ((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2
  have hm_eq : m = (A 0 0 + A 1 1) / 2 := rfl
  have hd_nn : 0 ≤ d := by positivity
  have hm_sq : m ^ 2 - d = A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    simp only [m, d]; ring
  constructor
  · intro hmin
    have hsqrt_le : Real.sqrt d ≤ m := sub_nonneg.mp hmin
    have hm_nn : 0 ≤ (A 0 0 + A 1 1) / 2 := (Real.sqrt_nonneg d).trans hsqrt_le
    have hsq : d ≤ m ^ 2 := by
      calc d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd_nn).symm
        _ ≤ m ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg d]) hsqrt_le
    have hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by linarith
    have ha00 : 0 ≤ A 0 0 := by
      by_contra hlt
      push Not at hlt
      have ha11 : 0 < A 1 1 := by linarith
      nlinarith [sq_nonneg (A 0 1)]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hA) fun x ↦ ?_
    rw [quadForm_fin2_eq hA]
    rcases eq_or_lt_of_le ha00 with ha0 | ha0_pos
    · have hprod : A 0 0 * A 1 1 = 0 := by rw [← ha0, zero_mul]
      have ha01_sq : A 0 1 ^ 2 ≤ 0 := by linarith
      have ha01 : A 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm ha01_sq (sq_nonneg _))
      have ha11 : 0 ≤ A 1 1 := by linarith
      rw [← ha0, ha01]
      simp only [zero_mul, mul_zero, zero_add]
      positivity
    · have hfac :
          A 0 0 * (A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
            (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by
        ring
      have hrhs :
          0 ≤ (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 +
            (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by
        positivity
      nlinarith
  · intro hpsd
    have ha00 : 0 ≤ A 0 0 := by simpa using hpsd.diag_nonneg (i := 0)
    have ha11 : 0 ≤ A 1 1 := by simpa using hpsd.diag_nonneg (i := 1)
    have hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
      have h := hpsd.det_nonneg
      rw [Matrix.det_fin_two, hA.apply 0 1] at h
      simpa [pow_two] using h
    have hm_nn : 0 ≤ m := by simp only [m]; linarith
    have hsq : d ≤ m ^ 2 := by linarith
    have hsqrt_le : Real.sqrt d ≤ m := (Real.sqrt_le_iff).mpr ⟨hm_nn, hsq⟩
    linarith

/-- **Spectral characterization of positive semidefiniteness for 2D Voigt strain vectors**:
`0 ≤ voigtStrainMinEigenvalue2 v ↔ (ofVoigtStrain2 v).PosSemidef`. -/
theorem voigtStrainMinEigenvalue2_nonneg_iff_posSemidef (v : Fin 3 → ℝ) :
    0 ≤ voigtStrainMinEigenvalue2 v ↔ (ofVoigtStrain2 v).PosSemidef := by
  rw [voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2]
  exact symmMinEigenvalue2_nonneg_iff_posSemidef (isSymm_ofVoigtStrain2 v)

/-- **Spectral characterization of positive definiteness in 2D**: a symmetric `2 × 2` real
matrix `A` is positive definite if and only if `0 < symmMinEigenvalue2 A`. -/
theorem symmMinEigenvalue2_pos_iff_posDef {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    0 < symmMinEigenvalue2 A ↔ A.PosDef := by
  rw [symmMinEigenvalue2_def]
  set m := (A 0 0 + A 1 1) / 2
  set d := ((A 0 0 - A 1 1) / 2) ^ 2 + A 0 1 ^ 2
  have hm_eq : m = (A 0 0 + A 1 1) / 2 := rfl
  have hd_nn : 0 ≤ d := by positivity
  have hm_sq : m ^ 2 - d = A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    simp only [m, d]; ring
  constructor
  · intro hmin
    have hsqrt_lt : Real.sqrt d < m := sub_pos.mp hmin
    have hm_pos : 0 < (A 0 0 + A 1 1) / 2 := (Real.sqrt_nonneg d).trans_lt hsqrt_lt
    have hsq : d < m ^ 2 := by
      calc d = Real.sqrt d ^ 2 := (Real.sq_sqrt hd_nn).symm
        _ < m ^ 2 := by nlinarith [Real.sqrt_nonneg d]
    have hdet : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by linarith
    have ha00 : 0 < A 0 0 := by
      by_contra hle
      push Not at hle
      have ha11 : 0 < A 1 1 := by linarith
      nlinarith [sq_nonneg (A 0 1)]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA) fun x hx ↦ ?_
    rw [quadForm_fin2_eq hA]
    have hfac :
        A 0 0 * (A 0 0 * x 0 ^ 2 + 2 * A 0 1 * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
          (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by
      ring
    have hrhs :
        0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 + (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by
      by_cases hx1 : x 1 ≠ 0
      · have h1 : 0 ≤ (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 := sq_nonneg _
        have h2 : 0 < (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by positivity
        linarith
      · push Not at hx1
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
        have h1 : 0 < (A 0 0 * x 0 + A 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]; positivity
        have h2 : 0 ≤ (A 0 0 * A 1 1 - A 0 1 ^ 2) * x 1 ^ 2 := by positivity
        linarith
    nlinarith
  · intro hpd
    have ha00 : 0 < A 0 0 := by simpa using hpd.diag_pos (i := 0)
    have ha11 : 0 < A 1 1 := by simpa using hpd.diag_pos (i := 1)
    have hdet : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
      have h := hpd.det_pos
      rw [Matrix.det_fin_two, hA.apply 0 1] at h
      simpa [pow_two] using h
    have hm_pos : 0 < m := by simp only [m]; linarith
    have hsq : d < m ^ 2 := by linarith
    have hsqrt_lt : Real.sqrt d < m := (Real.sqrt_lt' hm_pos).mpr hsq
    linarith

/-- **Superadditivity of `symmMinEigenvalue2`** on `2 × 2` matrices:
`symmMinEigenvalue2 A + symmMinEigenvalue2 B ≤ symmMinEigenvalue2 (A + B)`. -/
theorem symmMinEigenvalue2_add_ge (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    symmMinEigenvalue2 A + symmMinEigenvalue2 B ≤ symmMinEigenvalue2 (A + B) := by
  rw [symmMinEigenvalue2_def, symmMinEigenvalue2_def, symmMinEigenvalue2_def]
  simp only [Matrix.add_apply]
  set x₁ := (A 0 0 - A 1 1) / 2
  set y₁ := A 0 1
  set x₂ := (B 0 0 - B 1 1) / 2
  set y₂ := B 0 1
  have htrace :
      (A 0 0 + B 0 0 + (A 1 1 + B 1 1)) / 2 =
        (A 0 0 + A 1 1) / 2 + (B 0 0 + B 1 1) / 2 := by ring
  have hdiff : (A 0 0 + B 0 0 - (A 1 1 + B 1 1)) / 2 = x₁ + x₂ := by
    simp only [x₁, x₂]; ring
  rw [htrace, hdiff]
  have htri :
      Real.sqrt ((x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) ≤
        Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    have hrhs : 0 ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hcs :
        x₁ * x₂ + y₁ * y₂ ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
      have hsq : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
        nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    calc (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2
        = (x₁ ^ 2 + y₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2) + 2 * (x₁ * x₂ + y₁ * y₂) := by ring
      _ ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 + Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 +
            2 * (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          linarith
      _ = (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) ^ 2 := by ring
  linarith

/-- **Superadditivity of `voigtStrainMinEigenvalue2`**. -/
theorem voigtStrainMinEigenvalue2_add_ge (u v : Fin 3 → ℝ) :
    voigtStrainMinEigenvalue2 u + voigtStrainMinEigenvalue2 v ≤
      voigtStrainMinEigenvalue2 (u + v) := by
  rw [voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2,
    voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2,
    voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2]
  have hadd : ofVoigtStrain2 (u + v) = ofVoigtStrain2 u + ofVoigtStrain2 v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofVoigtStrain2_def] <;> ring
  rw [hadd]
  exact symmMinEigenvalue2_add_ge (ofVoigtStrain2 u) (ofVoigtStrain2 v)

/-- Continuity of `voigtStrainMinEigenvalue2` on `Fin 3 → ℝ`. -/
theorem continuous_voigtStrainMinEigenvalue2 : Continuous voigtStrainMinEigenvalue2 := by
  unfold voigtStrainMinEigenvalue2
  fun_prop

/-- Concavity of `voigtStrainMinEigenvalue2` on `Set.univ`. -/
theorem concaveOn_voigtStrainMinEigenvalue2 :
    ConcaveOn ℝ Set.univ voigtStrainMinEigenvalue2 := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  have h1 := voigtStrainMinEigenvalue2_add_ge (a • u) (b • v)
  rw [voigtStrainMinEigenvalue2_smul_nonneg ha, voigtStrainMinEigenvalue2_smul_nonneg hb] at h1
  simpa only [smul_eq_mul] using h1

/-- Convexity of the 2D engineering Voigt positive-semidefinite strain cone. -/
theorem convex_posSemidef_ofVoigtStrain2 :
    Convex ℝ {v : Fin 3 → ℝ | (ofVoigtStrain2 v).PosSemidef} := by
  intro u hu v hv a b ha hb _
  rw [Set.mem_ofPred_eq, ← voigtStrainMinEigenvalue2_nonneg_iff_posSemidef] at hu hv ⊢
  have h1 := voigtStrainMinEigenvalue2_add_ge (a • u) (b • v)
  rw [voigtStrainMinEigenvalue2_smul_nonneg ha, voigtStrainMinEigenvalue2_smul_nonneg hb] at h1
  exact le_trans (by positivity) h1

/-- Closedness of the 2D engineering Voigt positive-semidefinite strain cone. -/
theorem isClosed_posSemidef_ofVoigtStrain2 :
    IsClosed {v : Fin 3 → ℝ | (ofVoigtStrain2 v).PosSemidef} := by
  have heq : {v : Fin 3 → ℝ | (ofVoigtStrain2 v).PosSemidef} =
      voigtStrainMinEigenvalue2 ⁻¹' Set.Ici 0 := by
    ext v; simp [voigtStrainMinEigenvalue2_nonneg_iff_posSemidef]
  rw [heq]
  exact isClosed_Ici.preimage continuous_voigtStrainMinEigenvalue2

/-- Radial unit vector `(cos θ, sin θ)` at polar angle `θ`. -/
noncomputable def radialUnitVec2 (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

theorem radialUnitVec2_def (θ : ℝ) : radialUnitVec2 θ = ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem radialUnitVec2_apply_zero (θ : ℝ) : radialUnitVec2 θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem radialUnitVec2_apply_one (θ : ℝ) : radialUnitVec2 θ 1 = Real.sin θ := rfl

/-- Circumferential (hoop) unit vector `(-sin θ, cos θ)` at polar angle `θ`. -/
noncomputable def hoopUnitVec2 (θ : ℝ) : Fin 2 → ℝ := ![-Real.sin θ, Real.cos θ]

theorem hoopUnitVec2_def (θ : ℝ) : hoopUnitVec2 θ = ![-Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem hoopUnitVec2_apply_zero (θ : ℝ) : hoopUnitVec2 θ 0 = -Real.sin θ := rfl

@[simp, grind =]
theorem hoopUnitVec2_apply_one (θ : ℝ) : hoopUnitVec2 θ 1 = Real.cos θ := rfl

/-- Radial normal component `e_rᵀ σ e_r` of a `2 × 2` stress tensor `σ` at angle `θ`. -/
noncomputable def radialStressComponent (σ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  radialUnitVec2 θ ⬝ᵥ (σ *ᵥ radialUnitVec2 θ)

theorem radialStressComponent_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    radialStressComponent σ θ = radialUnitVec2 θ ⬝ᵥ (σ *ᵥ radialUnitVec2 θ) := rfl

/-- Circumferential (hoop) normal component `e_θᵀ σ e_θ` of a `2 × 2` stress tensor `σ` at `θ`. -/
noncomputable def hoopStressComponent (σ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  hoopUnitVec2 θ ⬝ᵥ (σ *ᵥ hoopUnitVec2 θ)

theorem hoopStressComponent_def (σ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    hoopStressComponent σ θ = hoopUnitVec2 θ ⬝ᵥ (σ *ᵥ hoopUnitVec2 θ) := rfl

/-- Rotational trace invariance: the sum of radial and hoop stress components equals `σ.trace`. -/
theorem radialStressComponent_add_hoopStressComponent (σ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    radialStressComponent σ θ + hoopStressComponent σ θ = σ.trace := by
  simp only [radialStressComponent, hoopStressComponent, radialUnitVec2, hoopUnitVec2,
    dotProduct, mulVec, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h1 :
      (Real.cos θ * (σ 0 0 * Real.cos θ + σ 0 1 * Real.sin θ) +
          Real.sin θ * (σ 1 0 * Real.cos θ + σ 1 1 * Real.sin θ)) +
        (-Real.sin θ * (σ 0 0 * -Real.sin θ + σ 0 1 * Real.cos θ) +
          Real.cos θ * (σ 1 0 * -Real.sin θ + σ 1 1 * Real.cos θ)) =
        σ 0 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          σ 1 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    ring
  rw [h1, hsc]
  ring

end MinEigenvalue2D

/-! ### 3. Diagonal Positive-Definite Metrics, Null-Space Projectors, and KKT Solvers -/

section DiagPosMatrixBasic

/-- Diagonal matrix `Matrix.diagonal w` representing a diagonal metric or weight tensor. -/
def diagPosMatrix {n : Type*} [DecidableEq n] (w : n → ℝ) : Matrix n n ℝ := Matrix.diagonal w

theorem diagPosMatrix_def {n : Type*} [DecidableEq n] (w : n → ℝ) :
    diagPosMatrix w = Matrix.diagonal w := rfl

@[simp, grind =]
theorem diagPosMatrix_apply {n : Type*} [DecidableEq n] (w : n → ℝ) (i j : n) :
    diagPosMatrix w i j = if i = j then w i else 0 :=
  Matrix.diagonal_apply w i j

theorem isSymm_diagPosMatrix {n : Type*} [DecidableEq n] (w : n → ℝ) :
    (diagPosMatrix w).IsSymm :=
  Matrix.diagonal_transpose w

/-- Entrywise reciprocal diagonal matrix `diagPosMatrix (fun i ↦ (w i)⁻¹)`. -/
noncomputable def diagPosMatrixInv {n : Type*} [DecidableEq n] (w : n → ℝ) : Matrix n n ℝ :=
  diagPosMatrix (fun i ↦ (w i)⁻¹)

theorem diagPosMatrixInv_def {n : Type*} [DecidableEq n] (w : n → ℝ) :
    diagPosMatrixInv w = diagPosMatrix (fun i ↦ (w i)⁻¹) := rfl

@[simp, grind =]
theorem diagPosMatrixInv_apply {n : Type*} [DecidableEq n] (w : n → ℝ) (i j : n) :
    diagPosMatrixInv w i j = if i = j then (w i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun i ↦ (w i)⁻¹) i j

/-- Entrywise inverse square-root diagonal matrix `diagPosMatrix (fun i ↦ Real.sqrt (w i)⁻¹)`. -/
noncomputable def diagPosMatrixInvSqrt {n : Type*} [DecidableEq n] (w : n → ℝ) : Matrix n n ℝ :=
  diagPosMatrix (fun i ↦ Real.sqrt (w i)⁻¹)

theorem diagPosMatrixInvSqrt_def {n : Type*} [DecidableEq n] (w : n → ℝ) :
    diagPosMatrixInvSqrt w = diagPosMatrix (fun i ↦ Real.sqrt (w i)⁻¹) := rfl

@[simp, grind =]
theorem diagPosMatrixInvSqrt_apply {n : Type*} [DecidableEq n] (w : n → ℝ) (i j : n) :
    diagPosMatrixInvSqrt w i j = if i = j then Real.sqrt (w i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun i ↦ Real.sqrt (w i)⁻¹) i j

theorem diagPosMatrix_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, w i ≠ 0) : diagPosMatrix w * diagPosMatrixInv w = 1 := by
  ext i j
  simp only [diagPosMatrix_def, diagPosMatrixInv_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact mul_inv_cancel₀ (hw i)
  · rfl

theorem diagPosMatrixInv_mul {n : Type*} [Fintype n] [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, w i ≠ 0) : diagPosMatrixInv w * diagPosMatrix w = 1 := by
  ext i j
  simp only [diagPosMatrix_def, diagPosMatrixInv_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact inv_mul_cancel₀ (hw i)
  · rfl

theorem diagPosMatrixInvSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    diagPosMatrixInvSqrt w * diagPosMatrixInvSqrt w = diagPosMatrixInv w := by
  ext i j
  simp only [diagPosMatrix_def, diagPosMatrixInvSqrt_def, diagPosMatrixInv_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · exact Real.mul_self_sqrt (inv_nonneg.mpr (hw i))
  · rfl

end DiagPosMatrixBasic

/-- Exact positive-definiteness characterization for `diagPosMatrix w`: positive definite iff
every diagonal entry `w i` is strictly positive. -/
theorem posDef_diagPosMatrix_iff {n : Type*} [Finite n] [DecidableEq n] (w : n → ℝ) :
    (diagPosMatrix w).PosDef ↔ ∀ i : n, 0 < w i := by
  have := Fintype.ofFinite n
  constructor
  · intro hpd i
    simpa [diagPosMatrix_def] using hpd.diag_pos (i := i)
  · intro hw
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_diagPosMatrix w)) fun x hx ↦ ?_
    simp only [star_trivial, diagPosMatrix_def, dotProduct, mulVec_diagonal]
    have hne : ∃ i : n, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h1 : x i * (w i * x i) = w i * x i ^ 2 := by ring
      rw [h1]; exact mul_nonneg (hw i).le (sq_nonneg (x i))
    · have h1 : x i₀ * (w i₀ * x i₀) = w i₀ * x i₀ ^ 2 := by ring
      rw [h1]; exact mul_pos (hw i₀) (sq_pos_of_ne_zero hi₀)

private lemma posSemidef_mul_idem_mul {n : Type*} [Fintype n]
    {S Q : Matrix n n ℝ} (hS : S.IsSymm) (hQ_symm : Q.IsSymm) (hQ_idem : Q * Q = Q) :
    (S * Q * S).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hS.eq, hQ_symm.eq, Matrix.mul_assoc]
  · set y := Q *ᵥ (S *ᵥ x)
    have hsplit : (S * Q * S) *ᵥ x = S *ᵥ (Q *ᵥ (S *ᵥ x)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hQ2 : (Q * Q) *ᵥ (S *ᵥ x) = Q *ᵥ (Q *ᵥ (S *ᵥ x)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hquad : star x ⬝ᵥ ((S * Q * S) *ᵥ x) = y ⬝ᵥ y := by
      rw [star_trivial, hsplit, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
      calc (S *ᵥ x) ⬝ᵥ (Q *ᵥ (S *ᵥ x))
          = (S *ᵥ x) ⬝ᵥ ((Q * Q) *ᵥ (S *ᵥ x)) :=
              congrArg ((S *ᵥ x) ⬝ᵥ ·) (congrArg (· *ᵥ (S *ᵥ x)) hQ_idem.symm)
        _ = (S *ᵥ x) ⬝ᵥ (Q *ᵥ (Q *ᵥ (S *ᵥ x))) := by rw [hQ2]
        _ = ((S *ᵥ x) ᵥ* Q) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = (Qᵀ *ᵥ (S *ᵥ x)) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
        _ = y ⬝ᵥ y := by rw [hQ_symm.eq]
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)

section MetricProjectedKKT

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Exact quadratic form `x ⬝ᵥ (diagPosMatrix w *ᵥ x) = ∑ i, w i * x i ^ 2`. -/
theorem dotProduct_diagPosMatrix_mulVec (w x : n → ℝ) :
    x ⬝ᵥ (diagPosMatrix w *ᵥ x) = ∑ i : n, w i * x i ^ 2 := by
  simp only [diagPosMatrix_def, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Metric-weighted orthogonal projector
`P = L⁻¹/² Aᵀ (A L⁻¹ Aᵀ)⁻¹ A L⁻¹/²` onto `range (L⁻¹/² Aᵀ)`. -/
noncomputable def metricKerProjector (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) : Matrix n n ℝ :=
  LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt

theorem metricKerProjector_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) :
    metricKerProjector L A LinvSqrt =
      LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt := rfl

/-- Right inverse operator `V = L⁻¹/² Aᵀ (A L⁻¹ Aᵀ)⁻¹` for `A L⁻¹/²`. -/
noncomputable def metricRightInv (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) : Matrix n m ℝ :=
  LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹

theorem metricRightInv_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) :
    metricRightInv L A LinvSqrt = LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ := rfl

/-- Left inverse operator `U = (A L⁻¹ Aᵀ)⁻¹ A L⁻¹/²` for `(A L⁻¹/²)ᵀ`. -/
noncomputable def metricLeftInv (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) : Matrix m n ℝ :=
  (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt

theorem metricLeftInv_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) :
    metricLeftInv L A LinvSqrt = (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt := rfl

/-- Projected inverse metric `LinvSqrt * (1 - P) * LinvSqrt`. -/
noncomputable def metricProjectedInv (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) : Matrix n n ℝ :=
  LinvSqrt * (1 - metricKerProjector L A LinvSqrt) * LinvSqrt

theorem metricProjectedInv_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) :
    metricProjectedInv L A LinvSqrt =
      LinvSqrt * (1 - metricKerProjector L A LinvSqrt) * LinvSqrt := rfl

/-- Right-inverse identity `(A * LinvSqrt) * metricRightInv L A LinvSqrt = 1` when
`LinvSqrt * LinvSqrt = L⁻¹` and `A * L⁻¹ * Aᵀ` is nonsingular. -/
theorem mul_metricRightInv {L : Matrix n n ℝ} {A : Matrix m n ℝ} {LinvSqrt : Matrix n n ℝ}
    (hsqrt : LinvSqrt * LinvSqrt = L⁻¹) (hunit : IsUnit (A * L⁻¹ * Aᵀ).det) :
    (A * LinvSqrt) * metricRightInv L A LinvSqrt = 1 := by
  have hinv : (A * L⁻¹ * Aᵀ) * (A * L⁻¹ * Aᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  calc (A * LinvSqrt) * (LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹)
      = A * (LinvSqrt * LinvSqrt) * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (A * L⁻¹ * Aᵀ) * (A * L⁻¹ * Aᵀ)⁻¹ := by rw [hsqrt]
    _ = 1 := hinv

/-- Left-inverse identity `metricLeftInv L A LinvSqrt * (LinvSqrt * Aᵀ) = 1` when
`LinvSqrt * LinvSqrt = L⁻¹` and `A * L⁻¹ * Aᵀ` is nonsingular. -/
theorem metricLeftInv_mul {L : Matrix n n ℝ} {A : Matrix m n ℝ} {LinvSqrt : Matrix n n ℝ}
    (hsqrt : LinvSqrt * LinvSqrt = L⁻¹) (hunit : IsUnit (A * L⁻¹ * Aᵀ).det) :
    metricLeftInv L A LinvSqrt * (LinvSqrt * Aᵀ) = 1 := by
  have hinv : (A * L⁻¹ * Aᵀ)⁻¹ * (A * L⁻¹ * Aᵀ) = 1 := Matrix.nonsing_inv_mul _ hunit
  calc ((A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt) * (LinvSqrt * Aᵀ)
      = (A * L⁻¹ * Aᵀ)⁻¹ * (A * (LinvSqrt * LinvSqrt) * Aᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (A * L⁻¹ * Aᵀ)⁻¹ * (A * L⁻¹ * Aᵀ) := by rw [hsqrt]
    _ = 1 := hinv

/-- Idempotence `P * P = P` of `metricKerProjector`. -/
theorem metricKerProjector_mul_self {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {LinvSqrt : Matrix n n ℝ} (hsqrt : LinvSqrt * LinvSqrt = L⁻¹)
    (hunit : IsUnit (A * L⁻¹ * Aᵀ).det) :
    metricKerProjector L A LinvSqrt * metricKerProjector L A LinvSqrt =
      metricKerProjector L A LinvSqrt := by
  have hinv : (A * L⁻¹ * Aᵀ)⁻¹ * (A * L⁻¹ * Aᵀ) = (1 : Matrix m m ℝ) :=
    Matrix.nonsing_inv_mul _ hunit
  calc (LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt) *
        (LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt)
      = LinvSqrt * Aᵀ * (((A * L⁻¹ * Aᵀ)⁻¹ * (A * (LinvSqrt * LinvSqrt) * Aᵀ)) *
          ((A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt)) := by
          simp only [Matrix.mul_assoc]
    _ = LinvSqrt * Aᵀ * ((1 : Matrix m m ℝ) * ((A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt)) := by
          rw [hsqrt, hinv]
    _ = LinvSqrt * Aᵀ * (A * L⁻¹ * Aᵀ)⁻¹ * A * LinvSqrt := by
          rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- Symmetry `Pᵀ = P` of `metricKerProjector` when `L` and `LinvSqrt` are symmetric. -/
theorem isSymm_metricKerProjector {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {LinvSqrt : Matrix n n ℝ} (hL : L.IsSymm) (hS : LinvSqrt.IsSymm) :
    (metricKerProjector L A LinvSqrt).IsSymm := by
  have hGram : (A * L⁻¹ * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hL.eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, metricKerProjector]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hS.eq, hL.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `metricProjectedInv L A LinvSqrt = LinvSqrt * (1 - P) * LinvSqrt`
whenever `L` and `LinvSqrt` are symmetric, `LinvSqrt * LinvSqrt = L⁻¹`, and `A * L⁻¹ * Aᵀ` is
nonsingular. -/
theorem posSemidef_metricProjectedInv {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {LinvSqrt : Matrix n n ℝ} (hL : L.IsSymm) (hS : LinvSqrt.IsSymm)
    (hsqrt : LinvSqrt * LinvSqrt = L⁻¹) (hunit : IsUnit (A * L⁻¹ * Aᵀ).det) :
    (metricProjectedInv L A LinvSqrt).PosSemidef := by
  set P := metricKerProjector L A LinvSqrt
  have hP_symm : P.IsSymm := isSymm_metricKerProjector hL hS
  have hP_idem : P * P = P := metricKerProjector_mul_self hsqrt hunit
  have hQ_symm : (1 - P).IsSymm := Matrix.isSymm_one.sub hP_symm
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 * (1 - P) - P * (1 - P) := Matrix.sub_mul 1 P (1 - P)
      _ = (1 - P) - (P * 1 - P * P) := by rw [Matrix.one_mul, Matrix.mul_sub]
      _ = 1 - P := by rw [Matrix.mul_one, hP_idem, sub_self, sub_zero]
  exact posSemidef_mul_idem_mul hS hQ_symm hQ_idem

/-- Closed-form primal KKT solution
`d = -(k⁻¹) • (metricProjectedInv L A LinvSqrt *ᵥ g) +`
`(LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b`. -/
noncomputable def metricWeightedKktSol (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) (k : ℝ) (g : n → ℝ) (b : m → ℝ) : n → ℝ :=
  -(k⁻¹) • (metricProjectedInv L A LinvSqrt *ᵥ g) +
    (LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b

theorem metricWeightedKktSol_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) (k : ℝ) (g : n → ℝ) (b : m → ℝ) :
    metricWeightedKktSol L A LinvSqrt k g b =
      -(k⁻¹) • (metricProjectedInv L A LinvSqrt *ᵥ g) +
        (LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b := rfl

/-- Closed-form Lagrange multiplier
`λ = -(metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) + k • ((A * L⁻¹ * Aᵀ)⁻¹ *ᵥ b))`. -/
noncomputable def metricWeightedKktMul (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) (k : ℝ) (g : n → ℝ) (b : m → ℝ) : m → ℝ :=
  -(metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) + k • ((A * L⁻¹ * Aᵀ)⁻¹ *ᵥ b))

theorem metricWeightedKktMul_def (L : Matrix n n ℝ) (A : Matrix m n ℝ)
    (LinvSqrt : Matrix n n ℝ) (k : ℝ) (g : n → ℝ) (b : m → ℝ) :
    metricWeightedKktMul L A LinvSqrt k g b =
      -(metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) +
        k • ((A * L⁻¹ * Aᵀ)⁻¹ *ᵥ b)) := rfl

/-- **Closed-form solution of the metric-weighted linear KKT system**: for `k ≠ 0`, nonsingular
`L`, `LinvSqrt * LinvSqrt = L⁻¹`, and nonsingular `A * L⁻¹ * Aᵀ`, the closed-form pair
`(metricWeightedKktSol L A LinvSqrt k g b, metricWeightedKktMul L A LinvSqrt k g b)` solves
`A *ᵥ d = b` and `g + k • (L *ᵥ d) + Aᵀ *ᵥ lam = 0`. -/
theorem isMetricWeightedKkt_sol_mul {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {LinvSqrt : Matrix n n ℝ} {k : ℝ} (hk : k ≠ 0)
    (hL_unit : IsUnit L.det) (hsqrt : LinvSqrt * LinvSqrt = L⁻¹)
    (hGram_unit : IsUnit (A * L⁻¹ * Aᵀ).det) (g : n → ℝ) (b : m → ℝ) :
    A *ᵥ metricWeightedKktSol L A LinvSqrt k g b = b ∧
      g + k • (L *ᵥ metricWeightedKktSol L A LinvSqrt k g b) +
        Aᵀ *ᵥ metricWeightedKktMul L A LinvSqrt k g b = 0 := by
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_unit
  set S := (A * L⁻¹ * Aᵀ)⁻¹
  have hGram_inv : (A * L⁻¹ * Aᵀ) * S = 1 := Matrix.mul_nonsing_inv _ hGram_unit
  set dStar := metricWeightedKktSol L A LinvSqrt k g b
  set lamStar := metricWeightedKktMul L A LinvSqrt k g b
  have hd_eq : dStar = -(k⁻¹) • (L⁻¹ *ᵥ g) - (k⁻¹) • (L⁻¹ *ᵥ (Aᵀ *ᵥ lamStar)) := by
    have h1 : metricProjectedInv L A LinvSqrt *ᵥ g =
        L⁻¹ *ᵥ g - L⁻¹ *ᵥ (Aᵀ *ᵥ (metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g))) := by
      have hmat :
          LinvSqrt * (LinvSqrt * Aᵀ * S * A * LinvSqrt) * LinvSqrt =
            L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
        calc LinvSqrt * (LinvSqrt * Aᵀ * S * A * LinvSqrt) * LinvSqrt
            = (LinvSqrt * LinvSqrt) * (Aᵀ * (S * A * (LinvSqrt * LinvSqrt))) := by
                simp only [Matrix.mul_assoc]
          _ = L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
                rw [hsqrt, Matrix.mul_assoc (S * A) LinvSqrt LinvSqrt, hsqrt]
      have hsub : metricProjectedInv L A LinvSqrt =
          L⁻¹ - L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
        rw [metricProjectedInv, metricKerProjector, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, hsqrt]
        exact congrArg (L⁻¹ - ·) hmat
      rw [hsub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [metricLeftInv, S, ← Matrix.mulVec_mulVec]
    have h2 : (LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b =
        L⁻¹ *ᵥ (Aᵀ *ᵥ (S *ᵥ b)) := by
      have hmat : LinvSqrt * metricRightInv L A LinvSqrt = L⁻¹ * (Aᵀ * S) := by
        calc LinvSqrt * (LinvSqrt * Aᵀ * S)
            = (LinvSqrt * LinvSqrt) * (Aᵀ * S) := by simp only [Matrix.mul_assoc]
          _ = L⁻¹ * (Aᵀ * S) := by rw [hsqrt]
      rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change -(k⁻¹) • (metricProjectedInv L A LinvSqrt *ᵥ g) +
        (LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b =
      -(k⁻¹) • (L⁻¹ *ᵥ g) - (k⁻¹) • (L⁻¹ *ᵥ (Aᵀ *ᵥ lamStar))
    rw [h1, h2]
    ext i
    simp only [lamStar, metricWeightedKktMul_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul]
    field_simp [hk]
    ring
  refine ⟨?_, ?_⟩
  · rw [hd_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h3 : A *ᵥ (L⁻¹ *ᵥ (Aᵀ *ᵥ lamStar)) = (A * L⁻¹ * Aᵀ) *ᵥ lamStar := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h4 : (A * L⁻¹ * Aᵀ) *ᵥ lamStar = -(A *ᵥ (L⁻¹ *ᵥ g) + k • b) := by
      have hleft : (A * L⁻¹ * Aᵀ) * (S * A * LinvSqrt * LinvSqrt) = A * L⁻¹ := by
        calc (A * L⁻¹ * Aᵀ) * (S * A * LinvSqrt * LinvSqrt)
            = ((A * L⁻¹ * Aᵀ) * S) * A * (LinvSqrt * LinvSqrt) := by
                simp only [Matrix.mul_assoc]
          _ = (1 : Matrix m m ℝ) * A * L⁻¹ := by rw [hGram_inv, hsqrt]
          _ = A * L⁻¹ := by rw [Matrix.one_mul]
      have hS1 : (A * L⁻¹ * Aᵀ) *ᵥ (metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g)) =
          A *ᵥ (L⁻¹ *ᵥ g) := by
        have hmat : (A * L⁻¹ * Aᵀ) * (metricLeftInv L A LinvSqrt * LinvSqrt) = A * L⁻¹ := by
          rw [metricLeftInv]
          calc (A * L⁻¹ * Aᵀ) * ((S * A * LinvSqrt) * LinvSqrt)
              = (A * L⁻¹ * Aᵀ) * (S * A * LinvSqrt * LinvSqrt) := by
                  simp only [Matrix.mul_assoc]
            _ = A * L⁻¹ := hleft
        have hstep1 : metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) =
            (metricLeftInv L A LinvSqrt * LinvSqrt) *ᵥ g := by
          rw [Matrix.mulVec_mulVec]
        have hstep2 : (A * L⁻¹ * Aᵀ) *ᵥ ((metricLeftInv L A LinvSqrt * LinvSqrt) *ᵥ g) =
            ((A * L⁻¹ * Aᵀ) * (metricLeftInv L A LinvSqrt * LinvSqrt)) *ᵥ g := by
          rw [Matrix.mulVec_mulVec]
        rw [hstep1, hstep2, hmat, ← Matrix.mulVec_mulVec]
      have hS2 : (A * L⁻¹ * Aᵀ) *ᵥ (S *ᵥ b) = b := by
        rw [Matrix.mulVec_mulVec, hGram_inv, Matrix.one_mulVec]
      simp only [lamStar, metricWeightedKktMul_def, S, Matrix.mulVec_neg, Matrix.mulVec_add,
        Matrix.mulVec_smul, hS1, hS2]
    rw [h3, h4]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hk]
    ring
  · rw [hd_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLLinv, Matrix.one_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [hk]
    ring

/-- **Closed-form characterization of metric-weighted linear KKT solutions**: under `k ≠ 0`,
nonsingular `L`, `LinvSqrt * LinvSqrt = L⁻¹`, and nonsingular `A * L⁻¹ * Aᵀ`, a pair `(d, lam)`
solves `A *ᵥ d = b ∧ g + k • (L *ᵥ d) + Aᵀ *ᵥ lam = 0` iff
`d = metricWeightedKktSol L A LinvSqrt k g b ∧ lam = metricWeightedKktMul L A LinvSqrt k g b`. -/
theorem metricWeightedKkt_iff {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {LinvSqrt : Matrix n n ℝ} {k : ℝ} (hk : k ≠ 0)
    (hL_unit : IsUnit L.det) (hsqrt : LinvSqrt * LinvSqrt = L⁻¹)
    (hGram_unit : IsUnit (A * L⁻¹ * Aᵀ).det) (g : n → ℝ) (b : m → ℝ)
    (d : n → ℝ) (lam : m → ℝ) :
    (A *ᵥ d = b ∧ g + k • (L *ᵥ d) + Aᵀ *ᵥ lam = 0) ↔
      d = metricWeightedKktSol L A LinvSqrt k g b ∧
        lam = metricWeightedKktMul L A LinvSqrt k g b := by
  refine ⟨fun ⟨hAd, hstat⟩ ↦ ?_, fun ⟨hd, hlam⟩ ↦ ?_⟩
  · have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_unit
    set S := (A * L⁻¹ * Aᵀ)⁻¹
    have hd_from_lam : d = -(k⁻¹) • (L⁻¹ *ᵥ g) - (k⁻¹) • (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) := by
      have hmul := congrArg (fun v ↦ L⁻¹ *ᵥ v) hstat
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hLinvL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      ext i
      have hi := congrFun hmul i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hkd : k * d i = -((L⁻¹ *ᵥ g) i + (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i) := by linarith
      calc d i = k⁻¹ * (k * d i) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
        _ = k⁻¹ * -((L⁻¹ *ᵥ g) i + (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i) := by rw [hkd]
        _ = -k⁻¹ * (L⁻¹ *ᵥ g) i - k⁻¹ * (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i := by ring
    have hlam_eq : lam = metricWeightedKktMul L A LinvSqrt k g b := by
      have hA_mul := congrArg (fun v ↦ A *ᵥ v) hd_from_lam
      rw [hAd, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul] at hA_mul
      have hGram_lam : (A * L⁻¹ * Aᵀ) *ᵥ lam = -(A *ᵥ (L⁻¹ *ᵥ g) + k • b) := by
        ext i
        have hi := congrFun hA_mul i
        have hassoc : (A *ᵥ (L⁻¹ *ᵥ (Aᵀ *ᵥ lam))) i = ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
        rw [hassoc] at hi
        have h1 : k * b i = -((A *ᵥ (L⁻¹ *ᵥ g)) i) - ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by
          calc k * b i = k * (-k⁻¹ * (A *ᵥ (L⁻¹ *ᵥ g)) i -
              k⁻¹ * ((A * L⁻¹ * Aᵀ) *ᵥ lam) i) := by rw [← hi]
            _ = -(k * k⁻¹ * (A *ᵥ (L⁻¹ *ᵥ g)) i) -
                k * k⁻¹ * ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by ring
            _ = -((A *ᵥ (L⁻¹ *ᵥ g)) i) - ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by
                rw [mul_inv_cancel₀ hk, one_mul, one_mul]
        linarith
      have hS_mul := congrArg (fun v ↦ S *ᵥ v) hGram_lam
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGram_unit,
        Matrix.one_mulVec] at hS_mul
      have hS_g : S *ᵥ (A *ᵥ (L⁻¹ *ᵥ g)) =
          metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) := by
        have hmat : metricLeftInv L A LinvSqrt * LinvSqrt = S * A * L⁻¹ := by
          rw [metricLeftInv, Matrix.mul_assoc (S * A) LinvSqrt LinvSqrt, hsqrt]
        have hstep1 : metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g) =
            (metricLeftInv L A LinvSqrt * LinvSqrt) *ᵥ g := by
          rw [Matrix.mulVec_mulVec]
        rw [hstep1, hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hS_mul, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul, hS_g]
      rfl
    have hdStar_from_lam :
        metricWeightedKktSol L A LinvSqrt k g b =
          -(k⁻¹) • (L⁻¹ *ᵥ g) -
            (k⁻¹) • (L⁻¹ *ᵥ (Aᵀ *ᵥ metricWeightedKktMul L A LinvSqrt k g b)) := by
      have h1 : metricProjectedInv L A LinvSqrt *ᵥ g =
          L⁻¹ *ᵥ g - L⁻¹ *ᵥ (Aᵀ *ᵥ (metricLeftInv L A LinvSqrt *ᵥ (LinvSqrt *ᵥ g))) := by
        have hmat :
            LinvSqrt * (LinvSqrt * Aᵀ * S * A * LinvSqrt) * LinvSqrt =
              L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
          calc LinvSqrt * (LinvSqrt * Aᵀ * S * A * LinvSqrt) * LinvSqrt
              = (LinvSqrt * LinvSqrt) * (Aᵀ * (S * A * (LinvSqrt * LinvSqrt))) := by
                  simp only [Matrix.mul_assoc]
            _ = L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
                  rw [hsqrt, Matrix.mul_assoc (S * A) LinvSqrt LinvSqrt, hsqrt]
        have hsub : metricProjectedInv L A LinvSqrt =
            L⁻¹ - L⁻¹ * (Aᵀ * (S * A * LinvSqrt * LinvSqrt)) := by
          rw [metricProjectedInv, metricKerProjector, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, hsqrt]
          exact congrArg (L⁻¹ - ·) hmat
        rw [hsub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [metricLeftInv, S, ← Matrix.mulVec_mulVec]
      have h2 : (LinvSqrt * metricRightInv L A LinvSqrt) *ᵥ b =
          L⁻¹ *ᵥ (Aᵀ *ᵥ (S *ᵥ b)) := by
        have hmat : LinvSqrt * metricRightInv L A LinvSqrt = L⁻¹ * (Aᵀ * S) := by
          calc LinvSqrt * (LinvSqrt * Aᵀ * S)
              = (LinvSqrt * LinvSqrt) * (Aᵀ * S) := by simp only [Matrix.mul_assoc]
            _ = L⁻¹ * (Aᵀ * S) := by rw [hsqrt]
        rw [hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [metricWeightedKktSol_def, h1, h2]
      ext i
      simp only [metricWeightedKktMul_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul]
      field_simp [hk]
      ring
    exact ⟨by rw [hd_from_lam, hlam_eq, ← hdStar_from_lam], hlam_eq⟩
  · subst hd; subst hlam
    exact isMetricWeightedKkt_sol_mul hk hL_unit hsqrt hGram_unit g b

/-- **Unique solvability of the metric-regularized linear KKT system**: for `k ≠ 0`, nonsingular
`L`, and nonsingular `A * L⁻¹ * Aᵀ`, the linear KKT system
`A *ᵥ d = b` and `g + k • (L *ᵥ d) + Aᵀ *ᵥ lam = 0` admits a unique solution `(d, lam)`. -/
theorem existsUnique_metricWeightedKkt {L : Matrix n n ℝ} {A : Matrix m n ℝ}
    {k : ℝ} (hk : k ≠ 0) (hL_unit : IsUnit L.det)
    (hGram_unit : IsUnit (A * L⁻¹ * Aᵀ).det) (g : n → ℝ) (b : m → ℝ) :
    ∃! p : (n → ℝ) × (m → ℝ),
      A *ᵥ p.1 = b ∧ g + k • (L *ᵥ p.1) + Aᵀ *ᵥ p.2 = 0 := by
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_unit
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_unit
  set S := (A * L⁻¹ * Aᵀ)⁻¹
  have hGram_inv : (A * L⁻¹ * Aᵀ) * S = 1 := Matrix.mul_nonsing_inv _ hGram_unit
  set lamStar : m → ℝ := -(S *ᵥ (A *ᵥ (L⁻¹ *ᵥ g) + k • b))
  set dStar : n → ℝ := -(k⁻¹) • (L⁻¹ *ᵥ (g + Aᵀ *ᵥ lamStar))
  refine ⟨(dStar, lamStar), ⟨?_, ?_⟩, ?_⟩
  · have hd_split : dStar = -(k⁻¹) • (L⁻¹ *ᵥ g) - (k⁻¹) • (L⁻¹ *ᵥ (Aᵀ *ᵥ lamStar)) := by
      simp only [dStar, Matrix.mulVec_add]; ext i; simp [smul_eq_mul]; ring
    rw [hd_split, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h3 : A *ᵥ (L⁻¹ *ᵥ (Aᵀ *ᵥ lamStar)) = (A * L⁻¹ * Aᵀ) *ᵥ lamStar := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h4 : (A * L⁻¹ * Aᵀ) *ᵥ lamStar = -(A *ᵥ (L⁻¹ *ᵥ g) + k • b) := by
      simp only [lamStar, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hGram_inv, Matrix.one_mulVec]
    rw [h3, h4]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    field_simp [hk]
    ring
  · have hLd : k • (L *ᵥ dStar) = -(g + Aᵀ *ᵥ lamStar) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hLLinv, Matrix.one_mulVec]
      ext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp [hk]
    rw [hLd]; ext i; simp
  · rintro ⟨d, lam⟩ ⟨hAd, hstat⟩
    have hd_from_lam : d = -(k⁻¹) • (L⁻¹ *ᵥ (g + Aᵀ *ᵥ lam)) := by
      have hmul := congrArg (fun v ↦ L⁻¹ *ᵥ v) hstat
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hLinvL, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      ext i
      have hi := congrFun hmul i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_add] at hi ⊢
      have hkd : k * d i = -((L⁻¹ *ᵥ g) i + (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i) := by linarith
      calc d i = k⁻¹ * (k * d i) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
        _ = k⁻¹ * -((L⁻¹ *ᵥ g) i + (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i) := by rw [hkd]
        _ = -k⁻¹ * ((L⁻¹ *ᵥ g) i + (L⁻¹ *ᵥ (Aᵀ *ᵥ lam)) i) := by ring
    have hlam_eq : lam = lamStar := by
      have hA_mul := congrArg (fun v ↦ A *ᵥ v) hd_from_lam
      simp_rw [Matrix.mulVec_smul, Matrix.mulVec_add] at hA_mul
      rw [hAd] at hA_mul
      have hGram_lam : (A * L⁻¹ * Aᵀ) *ᵥ lam = -(A *ᵥ (L⁻¹ *ᵥ g) + k • b) := by
        ext i
        have hi := congrFun hA_mul i
        have hassoc : (A *ᵥ (L⁻¹ *ᵥ (Aᵀ *ᵥ lam))) i = ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
        rw [hassoc] at hi
        have hkb : k * b i = -((A *ᵥ (L⁻¹ *ᵥ g)) i) - ((A * L⁻¹ * Aᵀ) *ᵥ lam) i := by
          rw [hi]
          field_simp [hk]
          ring
        linarith
      have hS_mul := congrArg (fun v ↦ S *ᵥ v) hGram_lam
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGram_unit,
        Matrix.one_mulVec, Matrix.mulVec_neg] at hS_mul
      exact hS_mul
    ext x
    · exact congrFun (by rw [hd_from_lam, hlam_eq]) x
    · exact congrFun hlam_eq x

/-- **Cone-interiority threshold for perturbed positive-semidefinite increments**: if a baseline
increment `v₀ : Fin 3 → ℝ` satisfies `c₀ ≤ voigtStrainMinEigenvalue2 v₀` (such as
isotropic growth `(Γ / 2, Γ / 2, 0)` with `c₀ = Γ / 2`), and a perturbation `w : Fin 3 → ℝ`
satisfies `-r ≤ voigtStrainMinEigenvalue2 (-w)`, then for any step size `α ≥ 0` with
`α * r ≤ c₀`, the perturbed increment `v₀ - α • w` remains positive semidefinite. -/
theorem voigtStrainMinEigenvalue2_sub_smul_nonneg_of_pos {v₀ w : Fin 3 → ℝ} {c₀ r α : ℝ}
    (hv₀ : c₀ ≤ voigtStrainMinEigenvalue2 v₀) (hw : -r ≤ voigtStrainMinEigenvalue2 (-w))
    (hα : 0 ≤ α) (hbound : α * r ≤ c₀) :
    0 ≤ voigtStrainMinEigenvalue2 (v₀ - α • w) := by
  have heq : v₀ - α • w = v₀ + α • (-w) := by rw [smul_neg, sub_eq_add_neg]
  rw [heq]
  have hadd := voigtStrainMinEigenvalue2_add_ge v₀ (α • (-w))
  rw [voigtStrainMinEigenvalue2_smul_nonneg hα] at hadd
  have hmul : -(α * r) ≤ α * voigtStrainMinEigenvalue2 (-w) := by
    calc -(α * r) = α * (-r) := by ring
      _ ≤ α * voigtStrainMinEigenvalue2 (-w) := mul_le_mul_of_nonneg_left hw hα
  linarith

end MetricProjectedKKT

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive-semidefinite vs indefinite 2D Voigt strain witnesses:
isotropic expansion `![1 / 2, 1 / 2, 0]` is positive definite (`λ_min = 1 / 2`), rank-one
uniaxial strain `![1 / 2, 0, 0]` is positive semidefinite with zero minimum eigenvalue, and
pure shear `![0, 0, 1]` fails positive semidefiniteness (`λ_min = -1 / 2`). -/
theorem voigtStrainMinEigenvalue2_witnesses :
    (ofVoigtStrain2 ![1 / 2, 1 / 2, 0]).PosDef ∧
      (ofVoigtStrain2 ![1 / 2, 0, 0]).PosSemidef ∧
      voigtStrainMinEigenvalue2 ![1 / 2, 0, 0] = 0 ∧
      ¬ (ofVoigtStrain2 ![0, 0, 1]).PosSemidef := by
  have hsqrt_16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← symmMinEigenvalue2_pos_iff_posDef (isSymm_ofVoigtStrain2 _),
      ← voigtStrainMinEigenvalue2_eq_symmMinEigenvalue2, voigtStrainMinEigenvalue2_def]
    norm_num
  · rw [← voigtStrainMinEigenvalue2_nonneg_iff_posSemidef, voigtStrainMinEigenvalue2_def]
    have hrad : ((![1 / 2, 0, 0] 0 - ![1 / 2, 0, 0] 1 : ℝ) / 2) ^ 2 +
        (![1 / 2, 0, 0] 2 : ℝ) ^ 2 / 4 = 1 / 16 := by norm_num
    rw [hrad, hsqrt_16]
    norm_num
  · rw [voigtStrainMinEigenvalue2_def]
    have hrad : ((![1 / 2, 0, 0] 0 - ![1 / 2, 0, 0] 1 : ℝ) / 2) ^ 2 +
        (![1 / 2, 0, 0] 2 : ℝ) ^ 2 / 4 = 1 / 16 := by norm_num
    rw [hrad, hsqrt_16]
    norm_num
  · rw [← voigtStrainMinEigenvalue2_nonneg_iff_posSemidef, voigtStrainMinEigenvalue2_def]
    have hrad : ((![0, 0, 1] 0 - ![0, 0, 1] 1 : ℝ) / 2) ^ 2 +
        (![0, 0, 1] 2 : ℝ) ^ 2 / 4 = 1 / 4 := by norm_num
    rw [hrad, hsqrt_4]
    norm_num

/-- Concrete `Fin 2` diagonal metric KKT witness: for `L = diag(2, 2)`, `A = [[1, 1]]`, `k = 10`,
`g = ![1, -1]`, and `b = ![1 / 10]`, the unique KKT solution `(d, lam)` satisfies
`d 0 + d 1 = 1 / 10` and equals the closed-form projected formula
`(metricWeightedKktSol L A L⁻¹/² 10 g b, metricWeightedKktMul L A L⁻¹/² 10 g b)`. -/
theorem existsUnique_metricWeightedKkt_witness_fin2 :
    let w : Fin 2 → ℝ := ![2, 2]
    let L := diagPosMatrix w
    let LinvSqrt := diagPosMatrixInvSqrt w
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    (∃! p : (Fin 2 → ℝ) × (Fin 1 → ℝ),
      A *ᵥ p.1 = ![1 / 10] ∧ ![1, -1] + (10 : ℝ) • (L *ᵥ p.1) + Aᵀ *ᵥ p.2 = 0) ∧
      (A *ᵥ metricWeightedKktSol L A LinvSqrt 10 ![1, -1] ![1 / 10] = ![1 / 10] ∧
        ![1, -1] + (10 : ℝ) • (L *ᵥ metricWeightedKktSol L A LinvSqrt 10 ![1, -1] ![1 / 10]) +
          Aᵀ *ᵥ metricWeightedKktMul L A LinvSqrt 10 ![1, -1] ![1 / 10] = 0) := by
  intro w L LinvSqrt A
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_ne : ∀ i : Fin 2, w i ≠ 0 := fun i ↦ (hw_pos i).ne'
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have hL_pd : L.PosDef := (posDef_diagPosMatrix_iff w).mpr hw_pos
  have hL_unit : IsUnit L.det := IsUnit.mk0 _ hL_pd.det_pos.ne'
  have hLinv : L⁻¹ = diagPosMatrixInv w := Matrix.inv_eq_right_inv (diagPosMatrix_mul_inv hw_ne)
  have hsqrt : LinvSqrt * LinvSqrt = L⁻¹ := by
    rw [hLinv]
    exact diagPosMatrixInvSqrt_mul_self hw_nn
  have hGram_eq : A * L⁻¹ * Aᵀ = Matrix.of ![![1]] := by
    rw [hLinv]
    ext i j
    fin_cases i; fin_cases j
    simp only [A, diagPosMatrixInv, diagPosMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply]
    norm_num [w]
  have hGram_unit : IsUnit (A * L⁻¹ * Aᵀ).det := by
    rw [hGram_eq, Matrix.det_fin_one]
    simp
  exact ⟨existsUnique_metricWeightedKkt (by norm_num) hL_unit hGram_unit ![1, -1] ![1 / 10],
    isMetricWeightedKkt_sol_mul (by norm_num) hL_unit hsqrt hGram_unit ![1, -1] ![1 / 10]⟩

end Witnesses

end Elasticity
