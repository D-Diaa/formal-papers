module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.LinearizedConvection
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Korteweg Capillary Stress, Viscous Dissipation, and Energy-Flux Identities

General $d$-dimensional tensor-calculus and energy-dissipation identities on
`EuclideanSpace ℝ (Fin d)` for Navier–Stokes–Cahn–Hilliard binary-fluid systems, built on
`PaperLib.Analysis.PDE` and `TauCeti.PDE` spatial/temporal differential operators
(`partialDeriv`, `spatialGrad`, `spatialDiv`,
`gradMatrix`, `symmGrad`, `divMatrix`, `timeDerivVec`) and the Frobenius inner product
`Matrix.Norms.Frobenius`.

## Main declarations

- Outer products & divergence algebra: `CahnHilliard.outerProdVec`,
  `CahnHilliard.mulVec_outerProdVec`, `CahnHilliard.toEuclideanLin_outerProdVec`,
  `CahnHilliard.transpose_outerProdVec`, `CahnHilliard.isSymm_outerProdVec_self`,
  `CahnHilliard.frobenius_inner_gradMatrix_outerProdVec`,
  `CahnHilliard.frobenius_inner_gradMatrix_one`, `CahnHilliard.divMatrix_smul_one`,
  `CahnHilliard.spatialDiv_toEuclideanLin_transpose`.
- Viscous stress & dissipation positivity: `CahnHilliard.viscousStress`,
  `CahnHilliard.isSymm_viscousStress`, `CahnHilliard.frobenius_inner_gradMatrix_viscousStress_eq`,
  `CahnHilliard.frobenius_inner_gradMatrix_viscousStress_eq_sum`,
  `CahnHilliard.frobenius_inner_gradMatrix_viscousStress_nonneg`.
- Korteweg capillary stress & work identity: `CahnHilliard.capillaryStress`,
  `CahnHilliard.isSymm_capillaryStress`, `CahnHilliard.toEuclideanLin_capillaryStress`,
  `CahnHilliard.divMatrix_outerProdVec_spatialGrad`,
  `CahnHilliard.divMatrix_outerProdVec_spatialGrad_eq_sub_chemPot`,
  `CahnHilliard.divMatrix_capillaryStress_eq_chemPot_smul_spatialGrad`,
  `CahnHilliard.neg_inner_vel_chemPot_grad_eq`.
- Kinetic flux & material identities: `CahnHilliard.kinetic_flux_div_identity`,
  `CahnHilliard.kinetic_material_identity`.
- Non-vacuity witness: `CahnHilliard.korteweg_and_viscous_witness`.
-/

@[expose] public section

noncomputable section

namespace CahnHilliard

open Filter InnerProductSpace Laplacian PaperLib.Analysis.PDE TauCeti.PDE
open scoped ContDiff Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Rank-One Outer Products and Matrix-Divergence Calculus -/

section OuterProduct

variable {d : ℕ}

/-- Rank-one outer product matrix `(outerProdVec a b) i j = a i * b j` of two vectors
`a b : EuclideanSpace ℝ (Fin d)`. -/
def outerProdVec (a b : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ a i * b j

theorem outerProdVec_def (a b : EuclideanSpace ℝ (Fin d)) :
    outerProdVec a b = Matrix.of fun i j ↦ a i * b j := rfl

@[simp, grind =]
theorem outerProdVec_apply (a b : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProdVec a b i j = a i * b j := rfl

@[simp, grind =]
theorem outerProdVec_zero_left (b : EuclideanSpace ℝ (Fin d)) :
    outerProdVec 0 b = 0 := by
  ext i j; simp [outerProdVec_apply]

@[simp, grind =]
theorem outerProdVec_zero_right (a : EuclideanSpace ℝ (Fin d)) :
    outerProdVec a 0 = 0 := by
  ext i j; simp [outerProdVec_apply]

@[simp, grind =]
theorem outerProdVec_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    outerProdVec (c • a) b = c • outerProdVec a b := by
  ext i j; simp [outerProdVec_apply, mul_assoc]

@[simp, grind =]
theorem outerProdVec_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    outerProdVec a (c • b) = c • outerProdVec a b := by
  ext i j; simp [outerProdVec_apply, mul_left_comm]

@[simp, grind =]
theorem transpose_outerProdVec (a b : EuclideanSpace ℝ (Fin d)) :
    (outerProdVec a b)ᵀ = outerProdVec b a := by
  ext i j; simp [outerProdVec_apply, mul_comm]

/-- Self-outer products `outerProdVec a a` are symmetric matrices. -/
theorem isSymm_outerProdVec_self (a : EuclideanSpace ℝ (Fin d)) :
    (outerProdVec a a).IsSymm :=
  transpose_outerProdVec a a

/-- Matrix-vector action of `outerProdVec a b` on `v : EuclideanSpace ℝ (Fin d)`:
`(outerProdVec a b).mulVec v.ofLp = (⟪b, v⟫_ℝ • a).ofLp`. -/
theorem mulVec_outerProdVec (a b v : EuclideanSpace ℝ (Fin d)) :
    (outerProdVec a b).mulVec v.ofLp = (⟪b, v⟫_ℝ • a).ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, outerProdVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean linear map action of `outerProdVec a b`:
`(outerProdVec a b).toEuclideanLin v = ⟪b, v⟫_ℝ • a`. -/
@[simp, grind =]
theorem toEuclideanLin_outerProdVec (a b v : EuclideanSpace ℝ (Fin d)) :
    (outerProdVec a b).toEuclideanLin v = ⟪b, v⟫_ℝ • a := by
  ext i
  change ((outerProdVec a b).mulVec v.ofLp) i = (⟪b, v⟫_ℝ • a).ofLp i
  rw [mulVec_outerProdVec]

/-- Frobenius pairing between `gradMatrix u x` and a rank-one outer product `outerProdVec a b`. -/
theorem frobenius_inner_gradMatrix_outerProdVec_eq_sum
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x a b : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, outerProdVec a b⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, partialDeriv j (fun y ↦ u y i) x * (a i * b j) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  rfl

/-- Unconditional Frobenius pairing `⟪gradMatrix u x, outerProdVec a b⟫_ℝ =
⟪(gradMatrix u x).toEuclideanLin b, a⟫_ℝ`. -/
theorem frobenius_inner_gradMatrix_outerProdVec
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x a b : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, outerProdVec a b⟫_ℝ = ⟪(gradMatrix u x).toEuclideanLin b, a⟫_ℝ := by
  rw [frobenius_inner_gradMatrix_outerProdVec_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, gradMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Frobenius pairing between `gradMatrix u x` and the identity matrix equals `spatialDiv u x`. -/
theorem frobenius_inner_gradMatrix_one
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = spatialDiv u x := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, spatialDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply, gradMatrix_apply]

private lemma frobenius_inner_smul_right (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Frobenius pairing between `gradMatrix u x` and `c • 1` equals `c * spatialDiv u x`. -/
theorem frobenius_inner_gradMatrix_smul_one
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, c • (1 : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ = c * spatialDiv u x := by
  rw [frobenius_inner_smul_right, frobenius_inner_gradMatrix_one]

end OuterProduct

section MatrixDivHelpers

variable {d : ℕ}

private lemma coord_diffAt {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

/-- Additivity of `divMatrix` for entrywise differentiable matrix fields. -/
theorem divMatrix_add {M N : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    divMatrix (fun y ↦ M y + N y) x = divMatrix M x + divMatrix N x := by
  ext i
  rw [divMatrix_apply, PiLp.add_apply, divMatrix_apply, divMatrix_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Matrix.add_apply] using partialDeriv_add j (hM i j) (hN i j)

/-- Subtractivity of `divMatrix` for entrywise differentiable matrix fields. -/
theorem divMatrix_sub {M N : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y i j) x) :
    divMatrix (fun y ↦ M y - N y) x = divMatrix M x - divMatrix N x := by
  ext i
  rw [divMatrix_apply, PiLp.sub_apply, divMatrix_apply, divMatrix_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Matrix.sub_apply] using partialDeriv_sub j (hM i j) (hN i j)

/-- Negation pulls out of `divMatrix` unconditionally. -/
theorem divMatrix_neg (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (fun y ↦ -M y) x = -divMatrix M x := by
  ext i
  rw [divMatrix_apply, PiLp.neg_apply, divMatrix_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Matrix.neg_apply] using partialDeriv_neg j (fun y ↦ M y i j) x

/-- Constant scalar homogeneity of `divMatrix` for entrywise differentiable matrix fields. -/
theorem divMatrix_const_smul (c : ℝ) {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    divMatrix (fun y ↦ c • M y) x = c • divMatrix M x := by
  ext i
  rw [divMatrix_apply, PiLp.smul_apply, smul_eq_mul, divMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Matrix.smul_apply, smul_eq_mul] using partialDeriv_const_smul j c (hM i j)

/-- Row-wise divergence of an isotropic scalar matrix field `f • 1` equals `spatialGrad f`. -/
theorem divMatrix_smul_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (fun y ↦ f y • (1 : Matrix (Fin d) (Fin d) ℝ)) x = spatialGrad f x := by
  ext i
  rw [divMatrix_apply, spatialGrad_apply]
  have hterm : ∀ j : Fin d,
      partialDeriv j (fun y ↦ (f y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x =
        if j = i then partialDeriv i f x else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp [Matrix.smul_apply]
    · have hzero : (fun y ↦ (f y • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) = fun _ ↦ 0 := by
        ext y; simp [Matrix.smul_apply, Ne.symm hji]
      rw [hzero, partialDeriv_const]
      simp [hji]
  simp_rw [hterm]
  simp

/-- Product rule for `div (Mᵀ · u) = ⟪u, div M⟫ + ⟪∇u, M⟫` for entrywise differentiable `M`
and differentiable `u`. -/
theorem spatialDiv_toEuclideanLin_transpose
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ (M y)ᵀ.toEuclideanLin (u y)) x =
      ⟪u x, divMatrix M x⟫_ℝ + ⟪gradMatrix u x, M x⟫_ℝ := by
  have hui : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x := fun i ↦ coord_diffAt hu i
  have hdiv_lhs : spatialDiv (fun y ↦ (M y)ᵀ.toEuclideanLin (u y)) x =
      ∑ j : Fin d, ∑ i : Fin d,
        (partialDeriv j (fun y ↦ M y i j) x * u x i +
          M x i j * partialDeriv j (fun y ↦ u y i) x) := by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : (fun y ↦ ((M y)ᵀ.toEuclideanLin (u y)) j) =
        fun y ↦ ∑ i : Fin d, M y i j * u y i := by
      ext y
      change ((M y)ᵀ.mulVec (u y).ofLp) j = _
      simp [Matrix.mulVec, dotProduct]
    rw [hcoord, partialDeriv_sum Finset.univ j fun i _ ↦ (hM i j).fun_mul (hui i)]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_fun_mul j (hM i j) (hui i)
  rw [hdiv_lhs, EuclideanSpace.inner_eq_star_dotProduct, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [star_trivial, dotProduct, divMatrix_apply, gradMatrix_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end MatrixDivHelpers

/-! ### Newtonian Viscous Stress and Dissipation Positivity -/

section ViscousStress

variable {d : ℕ}

/-- Newtonian viscous stress tensor `viscousStress η u x = (2 * η) • symmGrad u x`. -/
def viscousStress (η : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * η) • symmGrad u x

theorem viscousStress_def (η : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    viscousStress η u x = (2 * η) • symmGrad u x := rfl

@[simp, grind =]
theorem viscousStress_apply (η : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    viscousStress η u x i j = (2 * η) * symmGrad u x i j := rfl

/-- The Newtonian viscous stress tensor is always symmetric. -/
theorem isSymm_viscousStress (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (viscousStress η u x).IsSymm := by
  rw [viscousStress_def, Matrix.IsSymm, Matrix.transpose_smul, (isSymm_symmGrad u x).eq]

/-- Orthogonality of symmetric and skew parts implies
`⟪gradMatrix u x, symmGrad u x⟫_ℝ = ‖symmGrad u x‖ ^ 2`. -/
theorem frobenius_inner_gradMatrix_symmGrad
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, symmGrad u x⟫_ℝ = ‖symmGrad u x‖ ^ 2 := by
  have hdecomp := Matrix.infinitesimalStrain_add_infinitesimalRotation (gradMatrix u x)
  have horth := Matrix.frobenius_inner_infinitesimalStrain_infinitesimalRotation (gradMatrix u x)
  rw [← symmGrad_def] at hdecomp horth
  conv_lhs => rw [← hdecomp]
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, horth, add_zero]

/-- Exact Frobenius pairing between velocity gradient and viscous stress:
`⟪gradMatrix u x, viscousStress η u x⟫_ℝ = (2 * η) * ‖symmGrad u x‖ ^ 2`. -/
theorem frobenius_inner_gradMatrix_viscousStress_eq (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, viscousStress η u x⟫_ℝ = (2 * η) * ‖symmGrad u x‖ ^ 2 := by
  rw [viscousStress_def, frobenius_inner_smul_right, frobenius_inner_gradMatrix_symmGrad]

/-- Coordinate sum-of-squares form of viscous dissipation:
`⟪gradMatrix u x, viscousStress η u x⟫_ℝ = (2 * η) * ∑ i, ∑ j, (symmGrad u x i j) ^ 2`. -/
theorem frobenius_inner_gradMatrix_viscousStress_eq_sum (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, viscousStress η u x⟫_ℝ =
      (2 * η) * ∑ i : Fin d, ∑ j : Fin d, (symmGrad u x i j) ^ 2 := by
  rw [frobenius_inner_gradMatrix_viscousStress_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- Nonnegativity of viscous dissipation `0 ≤ ⟪gradMatrix u x, viscousStress η u x⟫_ℝ` whenever
`0 ≤ η`. -/
theorem frobenius_inner_gradMatrix_viscousStress_nonneg {η : ℝ} (hη : 0 ≤ η)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪gradMatrix u x, viscousStress η u x⟫_ℝ := by
  rw [frobenius_inner_gradMatrix_viscousStress_eq]
  positivity

end ViscousStress

/-! ### Korteweg Capillary Stress, Force Balance, and Work Identity -/

section CapillaryStress

variable {d : ℕ}

/-- Korteweg capillary stress tensor:
`ζ = -(σ * ε) • (∇φ ⊗ ∇φ) + ((σ * ε / 2) * ‖∇φ‖² + (σ / ε) * Ψ(φ)) • I`. -/
def capillaryStress (Ψ : ℝ → ℝ) (σ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  -(σ * ε) • outerProdVec (spatialGrad φ x) (spatialGrad φ x) +
    ((σ * ε / 2) * ‖spatialGrad φ x‖ ^ 2 + (σ / ε) * Ψ (φ x)) •
      (1 : Matrix (Fin d) (Fin d) ℝ)

theorem capillaryStress_def (Ψ : ℝ → ℝ) (σ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    capillaryStress Ψ σ ε φ x =
      -(σ * ε) • outerProdVec (spatialGrad φ x) (spatialGrad φ x) +
        ((σ * ε / 2) * ‖spatialGrad φ x‖ ^ 2 + (σ / ε) * Ψ (φ x)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =]
theorem capillaryStress_apply (Ψ : ℝ → ℝ) (σ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    capillaryStress Ψ σ ε φ x i j =
      -(σ * ε) * (spatialGrad φ x i * spatialGrad φ x j) +
        ((σ * ε / 2) * ‖spatialGrad φ x‖ ^ 2 + (σ / ε) * Ψ (φ x)) *
          (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- The Korteweg capillary stress tensor is symmetric. -/
theorem isSymm_capillaryStress (Ψ : ℝ → ℝ) (σ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (capillaryStress Ψ σ ε φ x).IsSymm := by
  rw [capillaryStress_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, (isSymm_outerProdVec_self _).eq]

/-- Euclidean linear map action of the Korteweg capillary stress tensor on a vector `v`. -/
@[simp, grind =]
theorem toEuclideanLin_capillaryStress (Ψ : ℝ → ℝ) (σ ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    (capillaryStress Ψ σ ε φ x).toEuclideanLin v =
      -(σ * ε * ⟪spatialGrad φ x, v⟫_ℝ) • spatialGrad φ x +
        ((σ * ε / 2) * ‖spatialGrad φ x‖ ^ 2 + (σ / ε) * Ψ (φ x)) • v := by
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    ext i; simp
  rw [capillaryStress_def, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_outerProdVec, hone, smul_smul]
  congr 2; ring

/-- Frobenius pairing between `gradMatrix u x` and `capillaryStress Ψ σ ε φ x`. -/
theorem frobenius_inner_gradMatrix_capillaryStress (Ψ : ℝ → ℝ) (σ ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradMatrix u x, capillaryStress Ψ σ ε φ x⟫_ℝ =
      -(σ * ε) * ⟪gradMatrix u x, outerProdVec (spatialGrad φ x) (spatialGrad φ x)⟫_ℝ +
        ((σ * ε / 2) * ‖spatialGrad φ x‖ ^ 2 + (σ / ε) * Ψ (φ x)) * spatialDiv u x := by
  rw [capillaryStress_def, inner_add_right, frobenius_inner_smul_right,
    frobenius_inner_gradMatrix_smul_one]

private lemma norm_sq_spatialGrad_eq_sum (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖spatialGrad φ y‖ ^ 2 = ∑ j : Fin d, spatialGrad φ y j * spatialGrad φ y j := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma partialDeriv_norm_sq_spatialGrad {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin d) :
    partialDeriv i (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x =
      (2 : ℝ) * ∑ j : Fin d, spatialGrad φ x j * partialDeriv i (partialDeriv j φ) x := by
  have hgrad_diff : DifferentiableAt ℝ (spatialGrad φ) x :=
    differentiableAt_spatialGrad_of_contDiffAt hφ
  have hgi : ∀ j, DifferentiableAt ℝ (fun y ↦ spatialGrad φ y j) x :=
    fun j ↦ coord_diffAt hgrad_diff j
  have hsum_fn : (fun y ↦ ‖spatialGrad φ y‖ ^ 2) =
      fun y ↦ ∑ j : Fin d, spatialGrad φ y j * spatialGrad φ y j :=
    funext (norm_sq_spatialGrad_eq_sum φ)
  rw [hsum_fn, partialDeriv_sum Finset.univ i fun j _ ↦ (hgi j).fun_mul (hgi j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_fun_mul i (hgi j) (hgi j)]
  change partialDeriv i (partialDeriv j φ) x * spatialGrad φ x j +
      spatialGrad φ x j * partialDeriv i (partialDeriv j φ) x = _
  ring

private lemma diffAt_norm_sq_spatialGrad {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x := by
  have hgrad_diff := differentiableAt_spatialGrad_of_contDiffAt hφ
  have hsum_fn : (fun y ↦ ‖spatialGrad φ y‖ ^ 2) =
      fun y ↦ ∑ j : Fin d, spatialGrad φ y j * spatialGrad φ y j :=
    funext (norm_sq_spatialGrad_eq_sum φ)
  rw [hsum_fn]
  exact DifferentiableAt.fun_sum fun j _ ↦
    (coord_diffAt hgrad_diff j).fun_mul (coord_diffAt hgrad_diff j)

/-- **Tensor divergence of the rank-one gradient outer product:**
`div ((σ * ε) • (∇φ ⊗ ∇φ)) = (σ * ε) • (Δφ • ∇φ + (1/2) • ∇(|∇φ|²))`. -/
theorem divMatrix_outerProdVec_spatialGrad (σ ε : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    divMatrix (fun y ↦ (σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) x =
      (σ * ε) • ((Δ φ x) • spatialGrad φ x +
        (1 / 2 : ℝ) • spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x) := by
  have hgrad_diff := differentiableAt_spatialGrad_of_contDiffAt hφ
  have hgi : ∀ k, DifferentiableAt ℝ (fun y ↦ spatialGrad φ y k) x :=
    fun k ↦ coord_diffAt hgrad_diff k
  have hM : ∀ i j, DifferentiableAt ℝ
      (fun y ↦ outerProdVec (spatialGrad φ y) (spatialGrad φ y) i j) x :=
    fun i j ↦ (hgi i).fun_mul (hgi j)
  rw [divMatrix_const_smul (σ * ε) hM]
  congr 1
  ext i
  rw [divMatrix_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, spatialGrad_apply, spatialGrad_apply,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hφ,
    partialDeriv_norm_sq_spatialGrad hφ i, Finset.sum_mul]
  have hstep : ∀ j : Fin d,
      partialDeriv j (fun y ↦ outerProdVec (spatialGrad φ y) (spatialGrad φ y) i j) x =
        partialDeriv j (partialDeriv j φ) x * spatialGrad φ x i +
          spatialGrad φ x j * partialDeriv i (partialDeriv j φ) x := fun j ↦ by
    change partialDeriv j (fun y ↦ spatialGrad φ y i * spatialGrad φ y j) x = _
    rw [partialDeriv_fun_mul j (hgi i) (hgi j)]
    change partialDeriv j (partialDeriv i φ) x * spatialGrad φ x j +
        spatialGrad φ x i * partialDeriv j (partialDeriv j φ) x = _
    rw [partialDeriv_comm hφ j i]
    ring
  simp_rw [hstep, Finset.sum_add_distrib, spatialGrad_apply]
  ring

private lemma spatialGrad_comp_potential {Ψ : ℝ → ℝ} {Ψ' : ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hΨ : HasDerivAt Ψ (Ψ' (φ x)) (φ x)) :
    spatialGrad (fun y ↦ Ψ (φ y)) x = Ψ' (φ x) • spatialGrad φ x := by
  ext i
  rw [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply, partialDeriv_apply,
    partialDeriv_apply]
  change fderiv ℝ (Ψ ∘ φ) x (EuclideanSpace.single i 1) = _
  rw [(hΨ.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv]
  simp

/-- **Korteweg tensor identity with chemical potential:** under
`μ + σ * ε * Δφ - (σ / ε) * Ψ'(φ) = 0`,
`div ((σ * ε) • (∇φ ⊗ ∇φ)) = ∇((σ / ε) Ψ(φ) + (σ * ε / 2) |∇φ|²) - μ • ∇φ`. -/
theorem divMatrix_outerProdVec_spatialGrad_eq_sub_chemPot {Ψ Ψ' : ℝ → ℝ} {σ ε μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (hΨ : HasDerivAt Ψ (Ψ' (φ x)) (φ x))
    (_hε : ε ≠ 0) (hμ : μ + σ * ε * Δ φ x - (σ / ε) * Ψ' (φ x) = 0) :
    divMatrix (fun y ↦ (σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) x =
      spatialGrad (fun y ↦ (σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) x -
        μ • spatialGrad φ x := by
  have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ (fun y ↦ Ψ (φ y)) x := hΨ.differentiableAt.comp x hφ_diff
  have hns_diff : DifferentiableAt ℝ (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x :=
    diffAt_norm_sq_spatialGrad hφ
  have hgrad_energy :
      spatialGrad (fun y ↦ (σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) x =
        ((σ / ε) * Ψ' (φ x)) • spatialGrad φ x +
          (σ * ε / 2) • spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x := by
    ext i
    rw [spatialGrad_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, partialDeriv_add i (hΨ_diff.const_mul _) (hns_diff.const_mul _)]
    have hsmul1 : (fun y ↦ (σ / ε) * Ψ (φ y)) = fun y ↦ (σ / ε) • Ψ (φ y) := rfl
    have hsmul2 : (fun y ↦ (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) =
        fun y ↦ (σ * ε / 2) • ‖spatialGrad φ y‖ ^ 2 := rfl
    rw [hsmul1, hsmul2, partialDeriv_const_smul i (σ / ε) hΨ_diff,
      partialDeriv_const_smul i (σ * ε / 2) hns_diff]
    have hgΨ := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (spatialGrad_comp_potential hφ_diff hΨ)
    simp only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] at hgΨ
    rw [hgΨ, spatialGrad_apply, smul_eq_mul, smul_eq_mul]
    rw [← spatialGrad_apply (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x i]
    ring
  rw [divMatrix_outerProdVec_spatialGrad σ ε hφ, hgrad_energy]
  have hΔ : σ * ε * Δ φ x = (σ / ε) * Ψ' (φ x) - μ := by linarith
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  calc
    (σ * ε) * (Δ φ x * spatialGrad φ x i +
        (1 / 2 : ℝ) * spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x i)
        = (σ * ε * Δ φ x) * spatialGrad φ x i +
            (σ * ε / 2) * spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x i := by ring
    _ = ((σ / ε) * Ψ' (φ x) - μ) * spatialGrad φ x i +
            (σ * ε / 2) * spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x i := by rw [hΔ]
    _ = (σ / ε) * Ψ' (φ x) * spatialGrad φ x i +
          (σ * ε / 2) * spatialGrad (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x i -
          μ * spatialGrad φ x i := by ring

/-- **Divergence of the Korteweg capillary stress:** under
`μ + σ * ε * Δφ - (σ / ε) * Ψ'(φ) = 0`,
`divMatrix (capillaryStress Ψ σ ε φ) x = μ • spatialGrad φ x`. -/
theorem divMatrix_capillaryStress_eq_chemPot_smul_spatialGrad {Ψ Ψ' : ℝ → ℝ} {σ ε μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (hΨ : HasDerivAt Ψ (Ψ' (φ x)) (φ x))
    (hε : ε ≠ 0) (hμ : μ + σ * ε * Δ φ x - (σ / ε) * Ψ' (φ x) = 0) :
    divMatrix (capillaryStress Ψ σ ε φ) x = μ • spatialGrad φ x := by
  have hgrad_diff := differentiableAt_spatialGrad_of_contDiffAt hφ
  have hgi : ∀ k, DifferentiableAt ℝ (fun y ↦ spatialGrad φ y k) x :=
    fun k ↦ coord_diffAt hgrad_diff k
  have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ (fun y ↦ Ψ (φ y)) x := hΨ.differentiableAt.comp x hφ_diff
  have hns_diff : DifferentiableAt ℝ (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x :=
    diffAt_norm_sq_spatialGrad hφ
  have hM1 : ∀ i j, DifferentiableAt ℝ
      (fun y ↦ (-(σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) i j) x :=
    fun i j ↦ ((hgi i).fun_mul (hgi j)).const_mul (-(σ * ε))
  have hM2 : ∀ i j, DifferentiableAt ℝ
      (fun y ↦ (((σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2 + (σ / ε) * Ψ (φ y)) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) i j) x := fun i j ↦
    ((hns_diff.const_mul (σ * ε / 2)).add (hΨ_diff.const_mul (σ / ε))).mul_const _
  have hcap_eq : capillaryStress Ψ σ ε φ =
      fun y ↦ (-(σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) +
        (((σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2 + (σ / ε) * Ψ (φ y)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl
  have hneg : (fun y ↦ -(σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) =
      fun y ↦ -((σ * ε) • outerProdVec (spatialGrad φ y) (spatialGrad φ y)) := by
    ext y i j; simp
  have hcomm :
      (fun y ↦ (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2 + (σ / ε) * Ψ (φ y)) =
        fun y ↦ (σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2 := by
    ext y; ring
  rw [hcap_eq, divMatrix_add hM1 hM2, hneg, divMatrix_neg,
    divMatrix_smul_one _ x, hcomm,
    divMatrix_outerProdVec_spatialGrad_eq_sub_chemPot hφ hΨ hε hμ]
  abel

/-- **Pointwise Korteweg-work identity:** under `μ + σ * ε * Δφ - (σ / ε) * Ψ'(φ) = 0`,
reduces `-(μ * ⟪u, ∇φ⟫)` to capillary work `⟪∇u, ζ⟫` plus boundary-flux divergences. -/
theorem neg_inner_vel_chemPot_grad_eq {Ψ Ψ' : ℝ → ℝ} {σ ε μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (hu : DifferentiableAt ℝ u x)
    (hΨ : HasDerivAt Ψ (Ψ' (φ x)) (φ x))
    (hε : ε ≠ 0) (hμ : μ + σ * ε * Δ φ x - (σ / ε) * Ψ' (φ x) = 0) :
    -(μ * ⟪u x, spatialGrad φ x⟫_ℝ) =
      -spatialDiv (fun y ↦ ((σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) • u y) x +
        ⟪gradMatrix u x, capillaryStress Ψ σ ε φ x⟫_ℝ +
        spatialDiv (fun y ↦ (σ * ε * ⟪u y, spatialGrad φ y⟫_ℝ) • spatialGrad φ y) x := by
  have hgrad_diff := differentiableAt_spatialGrad_of_contDiffAt hφ
  have hgi : ∀ k, DifferentiableAt ℝ (fun y ↦ spatialGrad φ y k) x :=
    fun k ↦ coord_diffAt hgrad_diff k
  have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ (fun y ↦ Ψ (φ y)) x := hΨ.differentiableAt.comp x hφ_diff
  have hns_diff : DifferentiableAt ℝ (fun y ↦ ‖spatialGrad φ y‖ ^ 2) x :=
    diffAt_norm_sq_spatialGrad hφ
  have hcap_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ capillaryStress Ψ σ ε φ y i j) x := by
    intro i j
    simp only [capillaryStress_apply]
    exact (((hgi i).fun_mul (hgi j)).const_mul (-(σ * ε))).add
      (((hns_diff.const_mul (σ * ε / 2)).add (hΨ_diff.const_mul (σ / ε))).mul_const _)
  have hlin_cap := spatialDiv_toEuclideanLin_transpose hcap_diff hu
  have hsymm_fn :
      (fun y ↦ (capillaryStress Ψ σ ε φ y)ᵀ.toEuclideanLin (u y)) =
        fun y ↦ ((σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) • u y -
          (σ * ε * ⟪u y, spatialGrad φ y⟫_ℝ) • spatialGrad φ y := by
    ext y i
    rw [(isSymm_capillaryStress Ψ σ ε φ y).eq, toEuclideanLin_capillaryStress]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      real_inner_comm (u y) (spatialGrad φ y)]
    ring
  have hf_diff : DifferentiableAt ℝ
      (fun y ↦ ((σ / ε) * Ψ (φ y) + (σ * ε / 2) * ‖spatialGrad φ y‖ ^ 2) • u y) x :=
    ((hΨ_diff.const_mul (σ / ε)).add (hns_diff.const_mul (σ * ε / 2))).smul hu
  have hg_diff : DifferentiableAt ℝ
      (fun y ↦ (σ * ε * ⟪u y, spatialGrad φ y⟫_ℝ) • spatialGrad φ y) x :=
    (((hu.inner ℝ hgrad_diff).const_mul (σ * ε))).smul hgrad_diff
  rw [hsymm_fn, spatialDiv_sub hf_diff hg_diff,
    divMatrix_capillaryStress_eq_chemPot_smul_spatialGrad hφ hΨ hε hμ, inner_smul_right] at hlin_cap
  linarith

end CapillaryStress

/-! ### Kinetic Flux Divergence and Material Kinetic-Energy Identities -/

section KineticIdentities

variable {d : ℕ}

private lemma norm_sq_vec_eq_sum (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖u y‖ ^ 2 = ∑ i : Fin d, u y i * u y i := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

/-- **Kinetic flux divergence identity:** for differentiable vector fields `u, J`,
`-⟪u, div(u ⊗ J)⟫ + (1/2) |u|² (div J) = -div(((1/2) |u|²) J)`. -/
theorem kinetic_flux_div_identity
    {u J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hJ : DifferentiableAt ℝ J x) :
    -⟪u x, divMatrix (fun y ↦ outerProdVec (u y) (J y)) x⟫_ℝ +
        (1 / 2 : ℝ) * ‖u x‖ ^ 2 * spatialDiv J x =
      -spatialDiv (fun y ↦ ((1 / 2 : ℝ) * ‖u y‖ ^ 2) • J y) x := by
  have hui : ∀ i, DifferentiableAt ℝ (fun y ↦ u y i) x := fun i ↦ coord_diffAt hu i
  have hJj : ∀ j, DifferentiableAt ℝ (fun y ↦ J y j) x := fun j ↦ coord_diffAt hJ j
  have hns_eq : (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin d, u y i * u y i := by
    ext y; rw [norm_sq_vec_eq_sum]
  have hns_diff : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x := by
    rw [hns_eq]
    exact (DifferentiableAt.fun_sum fun i _ ↦ (hui i).fun_mul (hui i)).const_mul (1 / 2 : ℝ)
  have hdiv_M : ⟪u x, divMatrix (fun y ↦ outerProdVec (u y) (J y)) x⟫_ℝ =
      (∑ i : Fin d, ∑ j : Fin d,
        u x i * (partialDeriv j (fun y ↦ u y i) x * J x j)) +
        ‖u x‖ ^ 2 * spatialDiv J x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, norm_sq_vec_eq_sum]
    simp only [star_trivial, dotProduct, divMatrix_apply, outerProdVec_apply, spatialDiv_apply]
    have hsum1 :
        ∑ i : Fin d, (∑ j : Fin d, partialDeriv j (fun y ↦ u y i * J y j) x) * u x i =
          ∑ i : Fin d, ∑ j : Fin d,
            (u x i * (partialDeriv j (fun y ↦ u y i) x * J x j) +
              u x i * u x i * partialDeriv j (fun y ↦ J y j) x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv_fun_mul j (hui i) (hJj j)]
      ring
    rw [hsum1]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hdiv_rhs : spatialDiv (fun y ↦ ((1 / 2 : ℝ) * ‖u y‖ ^ 2) • J y) x =
      (∑ i : Fin d, ∑ j : Fin d,
        u x i * (partialDeriv j (fun y ↦ u y i) x * J x j)) +
        (1 / 2 : ℝ) * ‖u x‖ ^ 2 * spatialDiv J x := by
    rw [spatialDiv_smul hns_diff hJ, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, spatialGrad_apply]
    have hpd : ∀ j : Fin d,
        partialDeriv j (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x =
          ∑ i : Fin d, u x i * partialDeriv j (fun y ↦ u y i) x := fun j ↦ by
      rw [hns_eq]
      change partialDeriv j (fun y ↦ (1 / 2 : ℝ) • ∑ i : Fin d, u y i * u y i) x = _
      rw [partialDeriv_const_smul j (1 / 2 : ℝ)
          (DifferentiableAt.fun_sum fun i _ ↦ (hui i).fun_mul (hui i)),
        partialDeriv_sum Finset.univ j fun i _ ↦ (hui i).fun_mul (hui i), smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partialDeriv_fun_mul j (hui i) (hui i)]
      ring
    have hsum2 :
        ∑ j : Fin d, J x j * partialDeriv j (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x =
          ∑ i : Fin d, ∑ j : Fin d, u x i * (partialDeriv j (fun y ↦ u y i) x * J x j) := by
      simp_rw [hpd, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum2]
  linarith

/-- **Material kinetic-energy identity:** for space-time `C¹` fields `ρ` and `u` at `(t, x)`,
`∂_t ((1/2) ρ |u|²) + div (((1/2) ρ |u|²) u) = ⟪u, ∂_t (ρ u) + div (ρ u ⊗ u)⟫ -
(1/2) |u|² (∂_t ρ + div (ρ u))`. -/
theorem kinetic_material_identity {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 1 ρ (t, x)) (hu : ContDiffAt ℝ 1 u (t, x)) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ρ (s, x) * ‖u (s, x)‖ ^ 2) t +
        spatialDiv (fun y ↦ ((1 / 2 : ℝ) * ρ (t, y) * ‖u (t, y)‖ ^ 2) • u (t, y)) x =
      ⟪u (t, x), timeDerivVec (fun q ↦ ρ q • u q) t x +
        divMatrix (fun y ↦ ρ (t, y) • outerProdVec (u (t, y)) (u (t, y))) x⟫_ℝ -
        (1 / 2 : ℝ) * ‖u (t, x)‖ ^ 2 *
          (deriv (fun s ↦ ρ (s, x)) t + spatialDiv (fun y ↦ ρ (t, y) • u (t, y)) x) := by
  have hρ_diff : DifferentiableAt ℝ ρ (t, x) := hρ.differentiableAt one_ne_zero
  have hu_diff : DifferentiableAt ℝ u (t, x) := hu.differentiableAt one_ne_zero
  have hρ_t : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t :=
    hρ_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hu_t : DifferentiableAt ℝ (fun s ↦ u (s, x)) t :=
    hu_diff.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hρ_x : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x :=
    hρ_diff.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hu_x : DifferentiableAt ℝ (fun y ↦ u (t, y)) x :=
    hu_diff.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hnorm_t : HasDerivAt (fun s ↦ ‖u (s, x)‖ ^ 2)
      (2 * ⟪u (t, x), timeDerivVec u t x⟫_ℝ) t := by
    have hinner := hu_t.hasDerivAt.inner ℝ hu_t.hasDerivAt
    have hfn : (fun s ↦ ‖u (s, x)‖ ^ 2) = fun s ↦ ⟪u (s, x), u (s, x)⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]
    rw [← hfn, ← timeDerivVec_apply u t x] at hinner
    refine hinner.congr_deriv ?_
    rw [real_inner_comm (timeDerivVec u t x) (u (t, x))]
    ring
  have hdt_kin :
      deriv (fun s ↦ (1 / 2 : ℝ) * ρ (s, x) * ‖u (s, x)‖ ^ 2) t =
        (1 / 2 : ℝ) * deriv (fun s ↦ ρ (s, x)) t * ‖u (t, x)‖ ^ 2 +
          ρ (t, x) * ⟪u (t, x), timeDerivVec u t x⟫_ℝ := by
    have hmul := ((hρ_t.hasDerivAt.const_mul (1 / 2 : ℝ)).mul hnorm_t).deriv
    change deriv (fun s ↦ (1 / 2 : ℝ) * ρ (s, x) * ‖u (s, x)‖ ^ 2) t =
      (1 / 2 : ℝ) * deriv (fun s ↦ ρ (s, x)) t * ‖u (t, x)‖ ^ 2 +
        (1 / 2 : ℝ) * ρ (t, x) * (2 * ⟪u (t, x), timeDerivVec u t x⟫_ℝ) at hmul
    rw [hmul]
    ring
  have hdt_mom :
      timeDerivVec (fun q ↦ ρ q • u q) t x =
        deriv (fun s ↦ ρ (s, x)) t • u (t, x) + ρ (t, x) • timeDerivVec u t x := by
    have hd := (hρ_t.hasDerivAt.smul hu_t.hasDerivAt).deriv
    change deriv (fun s ↦ ρ (s, x) • u (s, x)) t =
      ρ (t, x) • timeDerivVec u t x + deriv (fun s ↦ ρ (s, x)) t • u (t, x) at hd
    rw [timeDerivVec_apply, hd, add_comm]
  have hJ_x : DifferentiableAt ℝ (fun y ↦ ρ (t, y) • u (t, y)) x := hρ_x.smul hu_x
  have hflux := kinetic_flux_div_identity hu_x hJ_x
  have hflux_lhs :
      spatialDiv (fun y ↦ ((1 / 2 : ℝ) * ρ (t, y) * ‖u (t, y)‖ ^ 2) • u (t, y)) x =
        spatialDiv (fun y ↦ ((1 / 2 : ℝ) * ‖u (t, y)‖ ^ 2) • (ρ (t, y) • u (t, y))) x := by
    refine congrArg (fun f ↦ spatialDiv f x) (funext fun y ↦ ?_)
    rw [smul_smul]; congr 1; ring
  have hflux_mat :
      (fun y ↦ outerProdVec (u (t, y)) (ρ (t, y) • u (t, y))) =
        fun y ↦ ρ (t, y) • outerProdVec (u (t, y)) (u (t, y)) := by
    ext y i j; simp [outerProdVec_apply, mul_left_comm]
  rw [hflux_mat] at hflux
  rw [hflux_lhs, hdt_kin, hdt_mom, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

end KineticIdentities

/-! ### Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def doubleWell (r : ℝ) : ℝ := (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2

private def doubleWellDeriv (r : ℝ) : ℝ := r * (r ^ 2 - 1)

private lemma hasDerivAt_doubleWell (r : ℝ) :
    HasDerivAt doubleWell (doubleWellDeriv r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (s ^ 2 - 1) ^ 2)
      ((1 / 4 : ℝ) * ((2 : ℕ) * (r ^ 2 - 1) ^ (2 - 1) * (2 * r))) r :=
    (h1.pow 2).const_mul (1 / 4 : ℝ)
  have h3 : (1 / 4 : ℝ) * ((2 : ℕ) * (r ^ 2 - 1) ^ (2 - 1) * (2 * r)) = r * (r ^ 2 - 1) := by
    norm_num; ring
  have hfn : (fun s : ℝ ↦ (1 / 4 : ℝ) * (s ^ 2 - 1) ^ 2) = doubleWell := rfl
  rw [hfn, h3] at h2
  exact h2

private def witnessPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 + x 1

private def witnessVel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 1) • EuclideanSpace.single 0 1 + (x 0) • EuclideanSpace.single 1 1

private lemma contDiff_witnessPhi : ContDiff ℝ 2 witnessPhi := by
  have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (h0.pow 2).add h1

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` with $\Psi(r) = \frac{1}{4}(r^2 - 1)^2$,
$\sigma = 1$, $\varepsilon = 1$, $\varphi(x) = x_0^2 + x_1$, and $u(x) = (x_1, x_0)$, the
capillary stress divergence identity holds nontrivially and viscous dissipation
$\langle \nabla u, \mathrm{viscousStress}\,1\,u\,x \rangle$ is strictly positive. -/
theorem korteweg_and_viscous_witness (x : EuclideanSpace ℝ (Fin 2)) :
    let Ψ : ℝ → ℝ := fun r ↦ (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 1
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ (y 1) • EuclideanSpace.single 0 1 + (y 0) • EuclideanSpace.single 1 1
    let μ := φ x * (φ x ^ 2 - 1) - Δ φ x
    divMatrix (capillaryStress Ψ 1 1 φ) x = μ • spatialGrad φ x ∧
      0 < ⟪gradMatrix u x, viscousStress 1 u x⟫_ℝ := by
  intro Ψ φ u μ
  change divMatrix (capillaryStress doubleWell 1 1 witnessPhi) x =
      (doubleWellDeriv (witnessPhi x) - Δ witnessPhi x) • spatialGrad witnessPhi x ∧
    0 < ⟪gradMatrix witnessVel x, viscousStress 1 witnessVel x⟫_ℝ
  have hμ : (doubleWellDeriv (witnessPhi x) - Δ witnessPhi x) +
      1 * 1 * Δ witnessPhi x - (1 / 1) * doubleWellDeriv (witnessPhi x) = 0 := by
    ring
  refine ⟨divMatrix_capillaryStress_eq_chemPot_smul_spatialGrad
    contDiff_witnessPhi.contDiffAt (hasDerivAt_doubleWell (witnessPhi x)) one_ne_zero hμ, ?_⟩
  have hsymm01 : symmGrad witnessVel x 0 1 = 1 := by
    have hv0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ witnessVel y 0) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
      ext y; simp [witnessVel]
    have hv1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ witnessVel y 1) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
      ext y; simp [witnessVel]
    rw [symmGrad_apply, hv0, hv1, partialDeriv_clm, partialDeriv_clm]
    simp
    norm_num
  rw [frobenius_inner_gradMatrix_viscousStress_eq_sum]
  have hsum_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, (symmGrad witnessVel x i j) ^ 2 := by
    have hle : (symmGrad witnessVel x 0 1) ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, (symmGrad witnessVel x i j) ^ 2 := by
      have h1 : (symmGrad witnessVel x 0 1) ^ 2 ≤
          ∑ j : Fin 2, (symmGrad witnessVel x 0 j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ (0 : Fin 2)))
    rw [hsymm01] at hle
    linarith
  linarith

end Witnesses

end CahnHilliard
