module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walpole Projectors and Isotropic Fourth-Order Tensor Algebra

Dimension-generic symmetric/deviatoric second-order tensor algebra and Walpole fourth-order
projectors $\mathcal{J}$ and $\mathcal{K}$ on `Matrix ι ι ℝ` equipped with `Matrix.Norms.Frobenius`
and `Matrix.infinitesimalStrain`.

## Main declarations

- `Elasticity.deviatoric`, `Elasticity.trace_deviatoric`, `Elasticity.isSymm_deviatoric`,
  `Elasticity.deviatoric_deviatoric`, `Elasticity.frobenius_inner_one_deviatoric`,
  `Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric`.
- `Elasticity.FourthOrderTensor`, `Elasticity.applyMatrix`, `Elasticity.tensorComp`,
  `Elasticity.quadContract`, `Elasticity.outerProd`, `Elasticity.trace23`,
  `Elasticity.HasMinorSymm`, `Elasticity.HasMajorSymm`.
- `Elasticity.symmIdentity`, `Elasticity.sphericalProjector`, `Elasticity.deviatoricProjector`,
  `Elasticity.dimSymm`, `Elasticity.dimSpherical`, `Elasticity.dimDeviatoric`,
  `Elasticity.isotropicTensor`, `Elasticity.IsIsotropicTensor`, `Elasticity.isotropicElasticity`.
- `Elasticity.parallelStrain`, `Elasticity.orthogStrain`, `Elasticity.orthogStrainNorm`,
  `Elasticity.hydrostaticStrain`, `Elasticity.vonMisesStrain`,
  `Elasticity.frobenius_norm_sq_eq_parallel_add_orthog`, `Elasticity.hydrostaticStrain_sq_eq`,
  `Elasticity.vonMisesStrain_sq_eq`, `Elasticity.frobenius_norm_sq_eq_hydrostatic_add_vonMises`.
- `Elasticity.IsProjectorEigenbasis`, `Elasticity.IsProjectorEigenbasis.card_eq_one_of_spherical`,
  `Elasticity.IsProjectorEigenbasis.card_eq_dimDeviatoric`,
  `Elasticity.IsProjectorEigenbasis.sum_quadContract`, `Elasticity.isProjectorEigenbasis_dev2`,
  `Elasticity.isProjectorEigenbasis_dev3`, and `[Nontrivial]` `Fin 2` witnesses.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma sum_comm_2_2 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, ∑ p : ι, ∑ q : ι, f k l p q =
      ∑ p : ι, ∑ q : ι, ∑ k : ι, ∑ l : ι, f k l p q := by
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma frobenius_inner_one_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma frobenius_inner_one_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪A, (1 : Matrix ι ι ℝ)⟫_ℝ = A.trace := by
  rw [real_inner_comm, frobenius_inner_one_left]

private lemma frobenius_norm_sq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_one_left, trace_one]

private lemma sum_one_mul_one_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (i j : ι) :
    ∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l * f k l = f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki; exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_one_mul_one_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (i j : ι) :
    ∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k * f k l = f j i := by
  rw [Finset.sum_comm]; exact sum_one_mul_one_mul (fun l k ↦ f k l) i j

private lemma sum_one_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) i j = (Fintype.card ι : ℝ) := by
  have hinner : ∀ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) i j = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hinner]

/-! ### Deviatoric Part and Spherical–Deviatoric Frobenius Orthogonality -/

section Deviatoric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace-free deviatoric part `A - (card ι)⁻¹ • (tr A) • 1` of a real square matrix `A`. -/
noncomputable def deviatoric (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A - (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ)

theorem deviatoric_def (A : Matrix ι ι ℝ) :
    deviatoric A = A - (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
theorem deviatoric_apply (A : Matrix ι ι ℝ) (i j : ι) :
    deviatoric A i j = A i j - (Fintype.card ι : ℝ)⁻¹ * A.trace * (1 : Matrix ι ι ℝ) i j := by
  simp only [deviatoric_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =]
theorem deviatoric_zero : deviatoric (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp

theorem deviatoric_add (A B : Matrix ι ι ℝ) :
    deviatoric (A + B) = deviatoric A + deviatoric B := by
  ext i j; simp only [deviatoric_apply, Matrix.add_apply, trace_add]; ring

theorem deviatoric_sub (A B : Matrix ι ι ℝ) :
    deviatoric (A - B) = deviatoric A - deviatoric B := by
  ext i j; simp only [deviatoric_apply, Matrix.sub_apply, trace_sub]; ring

theorem deviatoric_smul (c : ℝ) (A : Matrix ι ι ℝ) : deviatoric (c • A) = c • deviatoric A := by
  ext i j; simp only [deviatoric_apply, Matrix.smul_apply, trace_smul, smul_eq_mul]; ring

theorem deviatoric_transpose (A : Matrix ι ι ℝ) : deviatoric Aᵀ = (deviatoric A)ᵀ := by
  ext i j; simp only [deviatoric_apply, transpose_apply, trace_transpose, Matrix.one_apply]
  by_cases h : j = i
  · subst h; ring
  · simp [h, Ne.symm h]

/-- The deviatoric part of a symmetric matrix is symmetric. -/
theorem isSymm_deviatoric {A : Matrix ι ι ℝ} (hA : A.IsSymm) : (deviatoric A).IsSymm := by
  rw [IsSymm, ← deviatoric_transpose, hA.eq]

/-- For a nonempty index type, the deviatoric part has trace zero. -/
@[simp, grind =]
theorem trace_deviatoric [Nonempty ι] (A : Matrix ι ι ℝ) : (deviatoric A).trace = 0 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deviatoric_def, trace_sub, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  field_simp [hd]; ring

@[simp, grind =]
theorem deviatoric_one [Nonempty ι] : deviatoric (1 : Matrix ι ι ℝ) = 0 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j; simp only [deviatoric_apply, trace_one, Matrix.zero_apply]; field_simp [hd]; ring

@[simp, grind =]
theorem deviatoric_deviatoric [Nonempty ι] (A : Matrix ι ι ℝ) :
    deviatoric (deviatoric A) = deviatoric A := by
  rw [deviatoric_def, trace_deviatoric, zero_smul, smul_zero, sub_zero]

/-- On a nonempty index set, a matrix equals its deviatoric part iff it has trace zero. -/
theorem deviatoric_eq_self_iff [Nonempty ι] {A : Matrix ι ι ℝ} :
    deviatoric A = A ↔ A.trace = 0 :=
  ⟨fun h ↦ by rw [← h, trace_deviatoric], fun h ↦ by
    rw [deviatoric_def, h, zero_smul, smul_zero, sub_zero]⟩

/-- The identity matrix is Frobenius-orthogonal to every deviatoric matrix. -/
theorem frobenius_inner_one_deviatoric [Nonempty ι] (A : Matrix ι ι ℝ) :
    ⟪(1 : Matrix ι ι ℝ), deviatoric A⟫_ℝ = 0 := by
  rw [frobenius_inner_one_left, trace_deviatoric]

theorem frobenius_inner_deviatoric_one [Nonempty ι] (A : Matrix ι ι ℝ) :
    ⟪deviatoric A, (1 : Matrix ι ι ℝ)⟫_ℝ = 0 := by
  rw [real_inner_comm, frobenius_inner_one_deviatoric]

/-- Spherical–deviatoric Frobenius Pythagoras identity:
`‖A‖ ^ 2 = (card ι)⁻¹ * (tr A) ^ 2 + ‖deviatoric A‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_trace_add_deviatoric [Nonempty ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * A.trace ^ 2 + ‖deviatoric A‖ ^ 2 := by
  have hdecomp : A = ((Fintype.card ι : ℝ)⁻¹ * A.trace) • (1 : Matrix ι ι ℝ) + deviatoric A := by
    rw [deviatoric_def, smul_smul, add_sub_cancel]
  have horth :
      ⟪((Fintype.card ι : ℝ)⁻¹ * A.trace) • (1 : Matrix ι ι ℝ), deviatoric A⟫_ℝ = 0 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_one_deviatoric, mul_zero]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    frobenius_norm_sq_one]
  field_simp [hd]; ring

theorem frobenius_inner_deviatoric_left [Nonempty ι] (A B : Matrix ι ι ℝ) :
    ⟪deviatoric A, B⟫_ℝ = ⟪deviatoric A, deviatoric B⟫_ℝ := by
  have hB : B = ((Fintype.card ι : ℝ)⁻¹ * B.trace) • (1 : Matrix ι ι ℝ) + deviatoric B := by
    rw [deviatoric_def, smul_smul, add_sub_cancel]
  conv_lhs => rw [hB]
  rw [inner_add_right, frobenius_inner_smul_right_real, frobenius_inner_deviatoric_one, mul_zero,
    zero_add]

theorem frobenius_inner_deviatoric_right [Nonempty ι] (A B : Matrix ι ι ℝ) :
    ⟪A, deviatoric B⟫_ℝ = ⟪deviatoric A, deviatoric B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_deviatoric_left, real_inner_comm]

end Deviatoric

/-! ### Fourth-Order Tensors and Contraction Algebra -/

section FourthOrderBase

variable {ι : Type*}

/-- Canonical real fourth-order tensor indexed by `ι`. -/
abbrev FourthOrderTensor (ι : Type*) := ι → ι → ι → ι → ℝ

/-- Tensor (outer) product `(A ⊗ B)_{ijkl} = A_{ij} B_{kl}` of two matrices. -/
def outerProd (A B : Matrix ι ι ℝ) : FourthOrderTensor ι := fun i j k l ↦ A i j * B k l

theorem outerProd_def (A B : Matrix ι ι ℝ) :
    outerProd A B = fun i j k l ↦ A i j * B k l := by rfl

@[simp, grind =] theorem outerProd_apply (A B : Matrix ι ι ℝ) (i j k l : ι) :
    outerProd A B i j k l = A i j * B k l := by rfl

/-- Minor index symmetries `C_{jikl} = C_{ijkl}` and `C_{ijlk} = C_{ijkl}`. -/
def HasMinorSymm (C : FourthOrderTensor ι) : Prop :=
  ∀ i j k l : ι, C j i k l = C i j k l ∧ C i j l k = C i j k l

theorem hasMinorSymm_def (C : FourthOrderTensor ι) :
    HasMinorSymm C = ∀ i j k l : ι, C j i k l = C i j k l ∧ C i j l k = C i j k l := by rfl

@[simp, grind =] theorem hasMinorSymm_iff {C : FourthOrderTensor ι} :
    HasMinorSymm C ↔ ∀ i j k l : ι, C j i k l = C i j k l ∧ C i j l k = C i j k l := Iff.rfl

/-- Major index symmetry `C_{klij} = C_{ijkl}`. -/
def HasMajorSymm (C : FourthOrderTensor ι) : Prop := ∀ i j k l : ι, C k l i j = C i j k l

theorem hasMajorSymm_def (C : FourthOrderTensor ι) :
    HasMajorSymm C = ∀ i j k l : ι, C k l i j = C i j k l := by rfl

@[simp, grind =] theorem hasMajorSymm_iff {C : FourthOrderTensor ι} :
    HasMajorSymm C ↔ ∀ i j k l : ι, C k l i j = C i j k l := Iff.rfl

theorem hasMinorSymm_add {A B : FourthOrderTensor ι} (hA : HasMinorSymm A) (hB : HasMinorSymm B) :
    HasMinorSymm (A + B) := fun i j k l ↦
  ⟨by simp [(hA i j k l).1, (hB i j k l).1], by simp [(hA i j k l).2, (hB i j k l).2]⟩

theorem hasMinorSymm_sub {A B : FourthOrderTensor ι} (hA : HasMinorSymm A) (hB : HasMinorSymm B) :
    HasMinorSymm (A - B) := fun i j k l ↦
  ⟨by simp [(hA i j k l).1, (hB i j k l).1], by simp [(hA i j k l).2, (hB i j k l).2]⟩

theorem hasMinorSymm_smul (c : ℝ) {A : FourthOrderTensor ι} (hA : HasMinorSymm A) :
    HasMinorSymm (c • A) := fun i j k l ↦ ⟨by simp [(hA i j k l).1], by simp [(hA i j k l).2]⟩

theorem hasMinorSymm_sum {κ : Type*} (s : Finset κ) {F : κ → FourthOrderTensor ι}
    (hF : ∀ r ∈ s, HasMinorSymm (F r)) : HasMinorSymm (∑ r ∈ s, F r) := fun i j k l ↦ by
  refine ⟨?_, ?_⟩ <;>
    · simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      first | exact (hF r hr i j k l).1 | exact (hF r hr i j k l).2

theorem hasMinorSymm_outerProd {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    HasMinorSymm (outerProd A B) := fun i j k l ↦
  ⟨by simp [outerProd_apply, hA.apply i j], by simp [outerProd_apply, hB.apply k l]⟩

theorem hasMajorSymm_add {A B : FourthOrderTensor ι} (hA : HasMajorSymm A) (hB : HasMajorSymm B) :
    HasMajorSymm (A + B) := fun i j k l ↦ by simp [hA i j k l, hB i j k l]

theorem hasMajorSymm_sub {A B : FourthOrderTensor ι} (hA : HasMajorSymm A) (hB : HasMajorSymm B) :
    HasMajorSymm (A - B) := fun i j k l ↦ by simp [hA i j k l, hB i j k l]

theorem hasMajorSymm_smul (c : ℝ) {A : FourthOrderTensor ι} (hA : HasMajorSymm A) :
    HasMajorSymm (c • A) := fun i j k l ↦ by simp [hA i j k l]

theorem hasMajorSymm_sum {κ : Type*} (s : Finset κ) {F : κ → FourthOrderTensor ι}
    (hF : ∀ r ∈ s, HasMajorSymm (F r)) : HasMajorSymm (∑ r ∈ s, F r) := fun i j k l ↦ by
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun r hr ↦ hF r hr i j k l

theorem hasMajorSymm_outerProd_self (A : Matrix ι ι ℝ) : HasMajorSymm (outerProd A A) :=
  fun i j k l ↦ by simp only [outerProd_apply, mul_comm]

end FourthOrderBase

section FourthOrderContractions

variable {ι : Type*} [Fintype ι]

/-- Double contraction `C : A` of a fourth-order tensor `C` with a matrix `A`. -/
def applyMatrix (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑ k : ι, ∑ l : ι, C i j k l * A k l

theorem applyMatrix_def (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    applyMatrix C A = Matrix.of fun i j ↦ ∑ k : ι, ∑ l : ι, C i j k l * A k l := by rfl

@[simp, grind =] theorem applyMatrix_apply (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) (i j : ι) :
    applyMatrix C A i j = ∑ k : ι, ∑ l : ι, C i j k l * A k l := by rfl

@[simp, grind =] theorem applyMatrix_zero_left (A : Matrix ι ι ℝ) :
    applyMatrix (0 : FourthOrderTensor ι) A = 0 := by ext i j; simp

@[simp, grind =] theorem applyMatrix_zero_right (C : FourthOrderTensor ι) :
    applyMatrix C (0 : Matrix ι ι ℝ) = 0 := by ext i j; simp

theorem applyMatrix_add_left (C₁ C₂ : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    applyMatrix (C₁ + C₂) A = applyMatrix C₁ A + applyMatrix C₂ A := by
  ext i j
  simp only [applyMatrix_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, Matrix.add_apply]

theorem applyMatrix_sub_left (C₁ C₂ : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    applyMatrix (C₁ - C₂) A = applyMatrix C₁ A - applyMatrix C₂ A := by
  ext i j
  simp only [applyMatrix_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply]

theorem applyMatrix_smul_left (c : ℝ) (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    applyMatrix (c • C) A = c • applyMatrix C A := by
  ext i j
  simp only [applyMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
    Matrix.smul_apply]

theorem applyMatrix_add_right (C : FourthOrderTensor ι) (A B : Matrix ι ι ℝ) :
    applyMatrix C (A + B) = applyMatrix C A + applyMatrix C B := by
  ext i j; simp only [applyMatrix_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem applyMatrix_sub_right (C : FourthOrderTensor ι) (A B : Matrix ι ι ℝ) :
    applyMatrix C (A - B) = applyMatrix C A - applyMatrix C B := by
  ext i j; simp only [applyMatrix_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem applyMatrix_smul_right (C : FourthOrderTensor ι) (c : ℝ) (A : Matrix ι ι ℝ) :
    applyMatrix C (c • A) = c • applyMatrix C A := by
  ext i j; simp only [applyMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem applyMatrix_sum_left {κ : Type*} (s : Finset κ) (F : κ → FourthOrderTensor ι)
    (A : Matrix ι ι ℝ) : applyMatrix (∑ r ∈ s, F r) A = ∑ r ∈ s, applyMatrix (F r) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, applyMatrix_add_left, ih, Finset.sum_insert ha]

/-- Double-contraction composition `(A : B)_{ijkl} = ∑_{p,q} A_{ijpq} B_{pqkl}`. -/
def tensorComp (A B : FourthOrderTensor ι) : FourthOrderTensor ι :=
  fun i j k l ↦ ∑ p : ι, ∑ q : ι, A i j p q * B p q k l

theorem tensorComp_def (A B : FourthOrderTensor ι) :
    tensorComp A B = fun i j k l ↦ ∑ p : ι, ∑ q : ι, A i j p q * B p q k l := by rfl

@[simp, grind =] theorem tensorComp_apply (A B : FourthOrderTensor ι) (i j k l : ι) :
    tensorComp A B i j k l = ∑ p : ι, ∑ q : ι, A i j p q * B p q k l := by rfl

@[simp, grind =] theorem tensorComp_zero_left (B : FourthOrderTensor ι) :
    tensorComp (0 : FourthOrderTensor ι) B = 0 := by funext i j k l; simp

@[simp, grind =] theorem tensorComp_zero_right (A : FourthOrderTensor ι) :
    tensorComp A (0 : FourthOrderTensor ι) = 0 := by funext i j k l; simp

theorem tensorComp_add_left (A₁ A₂ B : FourthOrderTensor ι) :
    tensorComp (A₁ + A₂) B = tensorComp A₁ B + tensorComp A₂ B := by
  funext i j k l; simp only [tensorComp_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tensorComp_sub_left (A₁ A₂ B : FourthOrderTensor ι) :
    tensorComp (A₁ - A₂) B = tensorComp A₁ B - tensorComp A₂ B := by
  funext i j k l; simp only [tensorComp_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem tensorComp_smul_left (c : ℝ) (A B : FourthOrderTensor ι) :
    tensorComp (c • A) B = c • tensorComp A B := by
  funext i j k l
  simp only [tensorComp_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem tensorComp_add_right (A B₁ B₂ : FourthOrderTensor ι) :
    tensorComp A (B₁ + B₂) = tensorComp A B₁ + tensorComp A B₂ := by
  funext i j k l; simp only [tensorComp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tensorComp_sub_right (A B₁ B₂ : FourthOrderTensor ι) :
    tensorComp A (B₁ - B₂) = tensorComp A B₁ - tensorComp A B₂ := by
  funext i j k l; simp only [tensorComp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem tensorComp_smul_right (A : FourthOrderTensor ι) (c : ℝ) (B : FourthOrderTensor ι) :
    tensorComp A (c • B) = c • tensorComp A B := by
  funext i j k l; simp only [tensorComp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Action of a composed fourth-order tensor `tensorComp A B` equals iterated action. -/
theorem applyMatrix_tensorComp (A B : FourthOrderTensor ι) (M : Matrix ι ι ℝ) :
    applyMatrix (tensorComp A B) M = applyMatrix A (applyMatrix B M) := by
  ext i j
  simp only [applyMatrix_apply, tensorComp_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact sum_comm_2_2 fun k l p q ↦ A i j p q * (B p q k l * M k l)

/-- Quadruple contraction `A :: B = ∑_{i,j,k,l} A_{ijkl} B_{ijkl}`. -/
def quadContract (A B : FourthOrderTensor ι) : ℝ :=
  ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j k l * B i j k l

theorem quadContract_def (A B : FourthOrderTensor ι) :
    quadContract A B = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j k l * B i j k l := by rfl

theorem quadContract_comm (A B : FourthOrderTensor ι) : quadContract A B = quadContract B A := by
  simp only [quadContract_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem quadContract_self_nonneg (A : FourthOrderTensor ι) : 0 ≤ quadContract A A := by
  simp only [quadContract_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

@[simp, grind =] theorem quadContract_zero_left (B : FourthOrderTensor ι) :
    quadContract (0 : FourthOrderTensor ι) B = 0 := by simp [quadContract_def]

@[simp, grind =] theorem quadContract_zero_right (A : FourthOrderTensor ι) :
    quadContract A (0 : FourthOrderTensor ι) = 0 := by simp [quadContract_def]

theorem quadContract_add_left (A₁ A₂ B : FourthOrderTensor ι) :
    quadContract (A₁ + A₂) B = quadContract A₁ B + quadContract A₂ B := by
  simp only [quadContract_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem quadContract_sub_left (A₁ A₂ B : FourthOrderTensor ι) :
    quadContract (A₁ - A₂) B = quadContract A₁ B - quadContract A₂ B := by
  simp only [quadContract_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem quadContract_smul_left (c : ℝ) (A B : FourthOrderTensor ι) :
    quadContract (c • A) B = c * quadContract A B := by
  simp only [quadContract_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem quadContract_add_right (A B₁ B₂ : FourthOrderTensor ι) :
    quadContract A (B₁ + B₂) = quadContract A B₁ + quadContract A B₂ := by
  rw [quadContract_comm, quadContract_add_left, quadContract_comm B₁, quadContract_comm B₂]

theorem quadContract_sub_right (A B₁ B₂ : FourthOrderTensor ι) :
    quadContract A (B₁ - B₂) = quadContract A B₁ - quadContract A B₂ := by
  rw [quadContract_comm, quadContract_sub_left, quadContract_comm B₁, quadContract_comm B₂]

theorem quadContract_smul_right (A : FourthOrderTensor ι) (c : ℝ) (B : FourthOrderTensor ι) :
    quadContract A (c • B) = c * quadContract A B := by
  rw [quadContract_comm, quadContract_smul_left, quadContract_comm]

theorem quadContract_sum_left {κ : Type*} (s : Finset κ) (F : κ → FourthOrderTensor ι)
    (B : FourthOrderTensor ι) :
    quadContract (∑ r ∈ s, F r) B = ∑ r ∈ s, quadContract (F r) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, quadContract_add_left, ih, Finset.sum_insert ha]

theorem quadContract_sum_right {κ : Type*} (A : FourthOrderTensor ι) (s : Finset κ)
    (F : κ → FourthOrderTensor ι) :
    quadContract A (∑ r ∈ s, F r) = ∑ r ∈ s, quadContract A (F r) := by
  rw [quadContract_comm, quadContract_sum_left]
  exact Finset.sum_congr rfl fun r _ ↦ quadContract_comm _ _

theorem applyMatrix_outerProd (A B M : Matrix ι ι ℝ) :
    applyMatrix (outerProd A B) M = ⟪B, M⟫_ℝ • A := by
  ext i j
  simp only [applyMatrix_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul,
    frobenius_real_inner_eq_sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem tensorComp_outerProd (A B C D : Matrix ι ι ℝ) :
    tensorComp (outerProd A B) (outerProd C D) = ⟪B, C⟫_ℝ • outerProd A D := by
  funext i j k l
  simp only [tensorComp_apply, outerProd_apply, Pi.smul_apply, smul_eq_mul,
    frobenius_real_inner_eq_sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Quadruple contraction of `C` with `A ⊗ B` equals `⟪A, C : B⟫`. -/
theorem quadContract_outerProd_right (C : FourthOrderTensor ι) (A B : Matrix ι ι ℝ) :
    quadContract C (outerProd A B) = ⟪A, applyMatrix C B⟫_ℝ := by
  simp only [quadContract_def, outerProd_apply, frobenius_real_inner_eq_sum_mul, applyMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

theorem quadContract_outerProd_left (A B : Matrix ι ι ℝ) (C : FourthOrderTensor ι) :
    quadContract (outerProd A B) C = ⟪A, applyMatrix C B⟫_ℝ := by
  rw [quadContract_comm, quadContract_outerProd_right]

theorem quadContract_outerProd_outerProd (A B C D : Matrix ι ι ℝ) :
    quadContract (outerProd A B) (outerProd C D) = ⟪A, C⟫_ℝ * ⟪B, D⟫_ℝ := by
  rw [quadContract_outerProd_left, applyMatrix_outerProd, frobenius_inner_smul_right_real,
    real_inner_comm D B, mul_comm]

/-- Middle-index trace `tr_{23}[P]_{ij} = ∑_k P_{ikkj}` of a fourth-order tensor `P`. -/
def trace23 (P : FourthOrderTensor ι) : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∑ k : ι, P i k k j

theorem trace23_def (P : FourthOrderTensor ι) :
    trace23 P = Matrix.of fun i j ↦ ∑ k : ι, P i k k j := by rfl

@[simp, grind =] theorem trace23_apply (P : FourthOrderTensor ι) (i j : ι) :
    trace23 P i j = ∑ k : ι, P i k k j := by rfl

@[simp, grind =] theorem trace23_zero : trace23 (0 : FourthOrderTensor ι) = 0 := by ext i j; simp

theorem trace23_add (P Q : FourthOrderTensor ι) : trace23 (P + Q) = trace23 P + trace23 Q := by
  ext i j; simp only [trace23_apply, Pi.add_apply, Finset.sum_add_distrib, Matrix.add_apply]

theorem trace23_sub (P Q : FourthOrderTensor ι) : trace23 (P - Q) = trace23 P - trace23 Q := by
  ext i j; simp only [trace23_apply, Pi.sub_apply, Finset.sum_sub_distrib, Matrix.sub_apply]

theorem trace23_smul (c : ℝ) (P : FourthOrderTensor ι) : trace23 (c • P) = c • trace23 P := by
  ext i j; simp only [trace23_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.smul_apply]

theorem trace23_sum {κ : Type*} (s : Finset κ) (F : κ → FourthOrderTensor ι) :
    trace23 (∑ r ∈ s, F r) = ∑ r ∈ s, trace23 (F r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, trace23_add, ih, Finset.sum_insert ha]

/-- The middle-index trace of an outer product `A ⊗ B` is the matrix product `A * B`. -/
theorem trace23_outerProd (A B : Matrix ι ι ℝ) : trace23 (outerProd A B) = A * B := by
  ext i j; simp only [trace23_apply, outerProd_apply, Matrix.mul_apply]

/-- A tensor with minor symmetry maps every matrix to a symmetric matrix. -/
theorem isSymm_applyMatrix_of_hasMinorSymm {C : FourthOrderTensor ι} (hC : HasMinorSymm C)
    (A : Matrix ι ι ℝ) : (applyMatrix C A).IsSymm := by
  ext i j; simp only [transpose_apply, applyMatrix_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [(hC i j k l).1]

/-- A tensor with minor symmetry acts identically on `A` and `Aᵀ`. -/
theorem applyMatrix_transpose_of_hasMinorSymm {C : FourthOrderTensor ι} (hC : HasMinorSymm C)
    (A : Matrix ι ι ℝ) : applyMatrix C Aᵀ = applyMatrix C A := by
  ext i j; simp only [applyMatrix_apply, transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [(hC i j k l).2]

/-- A tensor with minor symmetry depends only on `Matrix.infinitesimalStrain A`. -/
theorem applyMatrix_infinitesimalStrain_of_hasMinorSymm {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) (A : Matrix ι ι ℝ) :
    applyMatrix C (Matrix.infinitesimalStrain A) = applyMatrix C A := by
  rw [Matrix.infinitesimalStrain_def, applyMatrix_smul_right, applyMatrix_add_right,
    applyMatrix_transpose_of_hasMinorSymm hC]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- A tensor with major symmetry is self-adjoint for the Frobenius inner product. -/
theorem frobenius_inner_applyMatrix_of_hasMajorSymm {C : FourthOrderTensor ι} (hC : HasMajorSymm C)
    (A B : Matrix ι ι ℝ) : ⟪A, applyMatrix C B⟫_ℝ = ⟪applyMatrix C A, B⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, applyMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm_2_2]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hC i j k l]; ring

end FourthOrderContractions

/-! ### Walpole Projectors and Isotropic Fourth-Order Tensors -/

section SymmIdentityDef

variable {ι : Type*} [DecidableEq ι]

/-- Fourth-order symmetric identity tensor `I_{ijkl} = (1/2) (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
noncomputable def symmIdentity : FourthOrderTensor ι :=
  fun i j k l ↦
    (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
      (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k)

theorem symmIdentity_def :
    (symmIdentity : FourthOrderTensor ι) = fun i j k l ↦
      (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
        (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k) := by rfl

@[simp, grind =] theorem symmIdentity_apply (i j k l : ι) :
    symmIdentity i j k l =
      (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
        (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k) := by rfl

theorem hasMinorSymm_symmIdentity : HasMinorSymm (symmIdentity : FourthOrderTensor ι) := by
  intro i j k l; constructor <;> simp only [symmIdentity_apply] <;> ring

theorem hasMajorSymm_symmIdentity : HasMajorSymm (symmIdentity : FourthOrderTensor ι) := by
  intro i j k l; simp only [symmIdentity_apply, Matrix.one_apply]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> simp [hik, hjl, hil, hjk, eq_comm]

end SymmIdentityDef

section WalpoleProjectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Walpole spherical fourth-order projector `J = (card ι)⁻¹ • (1 ⊗ 1)`. -/
noncomputable def sphericalProjector : FourthOrderTensor ι :=
  (Fintype.card ι : ℝ)⁻¹ • outerProd (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)

theorem sphericalProjector_def :
    (sphericalProjector : FourthOrderTensor ι) =
      (Fintype.card ι : ℝ)⁻¹ • outerProd (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =] theorem sphericalProjector_apply (i j k l : ι) :
    sphericalProjector i j k l =
      (Fintype.card ι : ℝ)⁻¹ * ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l) := by rfl

/-- Walpole deviatoric fourth-order projector `K = I - J`. -/
noncomputable def deviatoricProjector : FourthOrderTensor ι := symmIdentity - sphericalProjector

theorem deviatoricProjector_def :
    (deviatoricProjector : FourthOrderTensor ι) = symmIdentity - sphericalProjector := by rfl

@[simp, grind =] theorem deviatoricProjector_apply (i j k l : ι) :
    deviatoricProjector i j k l = symmIdentity i j k l - sphericalProjector i j k l := by rfl

theorem sphericalProjector_add_deviatoricProjector :
    (sphericalProjector : FourthOrderTensor ι) + deviatoricProjector = symmIdentity := by
  rw [deviatoricProjector_def, add_sub_cancel]

theorem hasMinorSymm_sphericalProjector :
    HasMinorSymm (sphericalProjector : FourthOrderTensor ι) :=
  hasMinorSymm_smul _ (hasMinorSymm_outerProd isSymm_one isSymm_one)

theorem hasMajorSymm_sphericalProjector :
    HasMajorSymm (sphericalProjector : FourthOrderTensor ι) :=
  hasMajorSymm_smul _ (hasMajorSymm_outerProd_self 1)

theorem hasMinorSymm_deviatoricProjector :
    HasMinorSymm (deviatoricProjector : FourthOrderTensor ι) :=
  hasMinorSymm_sub hasMinorSymm_symmIdentity hasMinorSymm_sphericalProjector

theorem hasMajorSymm_deviatoricProjector :
    HasMajorSymm (deviatoricProjector : FourthOrderTensor ι) :=
  hasMajorSymm_sub hasMajorSymm_symmIdentity hasMajorSymm_sphericalProjector

/-- Applying `symmIdentity` to any matrix yields `Matrix.infinitesimalStrain A`. -/
theorem applyMatrix_symmIdentity (A : Matrix ι ι ℝ) :
    applyMatrix symmIdentity A = Matrix.infinitesimalStrain A := by
  ext i j
  simp only [applyMatrix_apply, symmIdentity_apply, Matrix.infinitesimalStrain_apply]
  have h1 : ∑ k : ι, ∑ l : ι,
      (1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
        (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k) * A k l =
      (1 / 2 : ℝ) * (∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l * A k l +
        ∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k * A k l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, sum_one_mul_one_mul (fun k l ↦ A k l) i j, sum_one_mul_one_swap (fun k l ↦ A k l) i j]

theorem applyMatrix_symmIdentity_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    applyMatrix symmIdentity A = A := by
  rw [applyMatrix_symmIdentity, Matrix.infinitesimalStrain_eq_self_of_isSymm hA]

/-- Applying `sphericalProjector` extracts `(card ι)⁻¹ • (tr A) • 1`. -/
theorem applyMatrix_sphericalProjector (A : Matrix ι ι ℝ) :
    applyMatrix sphericalProjector A = (Fintype.card ι : ℝ)⁻¹ • A.trace • (1 : Matrix ι ι ℝ) := by
  rw [sphericalProjector_def, applyMatrix_smul_left, applyMatrix_outerProd,
    frobenius_inner_one_left]

/-- Applying `deviatoricProjector` extracts `deviatoric (infinitesimalStrain A)`. -/
theorem applyMatrix_deviatoricProjector (A : Matrix ι ι ℝ) :
    applyMatrix deviatoricProjector A = deviatoric (Matrix.infinitesimalStrain A) := by
  rw [deviatoricProjector_def, applyMatrix_sub_left, applyMatrix_symmIdentity,
    applyMatrix_sphericalProjector, deviatoric_def, Matrix.trace_infinitesimalStrain]

/-- On symmetric matrices, `deviatoricProjector` acts as `deviatoric`. -/
theorem applyMatrix_deviatoricProjector_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    applyMatrix deviatoricProjector A = deviatoric A := by
  rw [applyMatrix_deviatoricProjector, Matrix.infinitesimalStrain_eq_self_of_isSymm hA]

theorem tensorComp_symmIdentity_left_of_hasMinorSymm {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) : tensorComp symmIdentity C = C := by
  funext i j k l
  have h := congrFun (congrFun (applyMatrix_symmIdentity (Matrix.of fun p q ↦ C p q k l)) i) j
  have hsym : (Matrix.of fun p q ↦ C p q k l).IsSymm := by
    ext p q; simp only [transpose_apply, Matrix.of_apply, (hC p q k l).1]
  rw [Matrix.infinitesimalStrain_eq_self_of_isSymm hsym] at h
  rw [tensorComp_apply]; simpa only [applyMatrix_apply, Matrix.of_apply] using h

theorem tensorComp_symmIdentity_right_of_hasMinorSymm {C : FourthOrderTensor ι}
    (hC : HasMinorSymm C) : tensorComp C symmIdentity = C := by
  funext i j k l
  have h1 : tensorComp C symmIdentity i j k l =
      (1 / 2 : ℝ) * (∑ p : ι, ∑ q : ι,
          (1 : Matrix ι ι ℝ) k p * (1 : Matrix ι ι ℝ) l q * C i j p q +
        ∑ p : ι, ∑ q : ι, (1 : Matrix ι ι ℝ) l p * (1 : Matrix ι ι ℝ) k q * C i j p q) := by
    simp only [tensorComp_apply, symmIdentity_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.one_apply, eq_comm]; ring
  rw [h1, sum_one_mul_one_mul (fun p q ↦ C i j p q) k l,
    sum_one_mul_one_mul (fun p q ↦ C i j p q) l k, (hC i j k l).2]; ring

theorem tensorComp_symmIdentity_self :
    tensorComp (symmIdentity : FourthOrderTensor ι) symmIdentity = symmIdentity :=
  tensorComp_symmIdentity_left_of_hasMinorSymm hasMinorSymm_symmIdentity

/-- Idempotence `J : J = J` of the spherical Walpole projector. -/
theorem tensorComp_sphericalProjector_self [Nonempty ι] :
    tensorComp (sphericalProjector : FourthOrderTensor ι) sphericalProjector =
      sphericalProjector := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sphericalProjector_def, tensorComp_smul_left, tensorComp_smul_right, tensorComp_outerProd,
    frobenius_inner_one_left, trace_one, smul_smul, smul_smul]
  congr 1; field_simp [hd]

/-- Orthogonality `J : K = 0` of the Walpole projectors. -/
theorem tensorComp_sphericalProjector_deviatoricProjector [Nonempty ι] :
    tensorComp (sphericalProjector : FourthOrderTensor ι) deviatoricProjector = 0 := by
  rw [deviatoricProjector_def, tensorComp_sub_right,
    tensorComp_symmIdentity_right_of_hasMinorSymm hasMinorSymm_sphericalProjector,
    tensorComp_sphericalProjector_self, sub_self]

/-- Orthogonality `K : J = 0` of the Walpole projectors. -/
theorem tensorComp_deviatoricProjector_sphericalProjector [Nonempty ι] :
    tensorComp (deviatoricProjector : FourthOrderTensor ι) sphericalProjector = 0 := by
  rw [deviatoricProjector_def, tensorComp_sub_left,
    tensorComp_symmIdentity_left_of_hasMinorSymm hasMinorSymm_sphericalProjector,
    tensorComp_sphericalProjector_self, sub_self]

/-- Idempotence `K : K = K` of the deviatoric Walpole projector. -/
theorem tensorComp_deviatoricProjector_self [Nonempty ι] :
    tensorComp (deviatoricProjector : FourthOrderTensor ι) deviatoricProjector =
      deviatoricProjector := by
  rw [deviatoricProjector_def, tensorComp_sub_left, tensorComp_sub_right, tensorComp_sub_right,
    tensorComp_symmIdentity_self,
    tensorComp_symmIdentity_left_of_hasMinorSymm hasMinorSymm_sphericalProjector,
    tensorComp_symmIdentity_right_of_hasMinorSymm hasMinorSymm_sphericalProjector,
    tensorComp_sphericalProjector_self]
  abel

/-! #### Subspace Dimensions and Quadruple Contractions -/

/-- Dimension `d (d + 1) / 2` of the space of symmetric `d × d` matrices. -/
def dimSymm (d : ℕ) : ℕ := d * (d + 1) / 2

theorem dimSymm_def (d : ℕ) : dimSymm d = d * (d + 1) / 2 := by rfl

theorem dimSymm_cast_real (d : ℕ) : (dimSymm d : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  have heven : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
  rw [dimSymm_def, Nat.cast_div heven (by norm_num)]; push_cast; ring

/-- Dimension of the spherical subspace (`1` for `d ≥ 1`, `0` for `d = 0`). -/
def dimSpherical (d : ℕ) : ℕ := if d = 0 then 0 else 1

theorem dimSpherical_def (d : ℕ) : dimSpherical d = if d = 0 then 0 else 1 := by rfl

@[simp, grind =] theorem dimSpherical_of_ne_zero {d : ℕ} (hd : d ≠ 0) : dimSpherical d = 1 := by
  simp [dimSpherical_def, hd]

/-- Dimension `d (d + 1) / 2 - 1` of the deviatoric symmetric subspace (`0` when `d = 0`). -/
def dimDeviatoric (d : ℕ) : ℕ := dimSymm d - dimSpherical d

theorem dimDeviatoric_def (d : ℕ) : dimDeviatoric d = dimSymm d - dimSpherical d := by rfl

theorem dimDeviatoric_cast_real {d : ℕ} (hd : 1 ≤ d) :
    (dimDeviatoric d : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 - 1 := by
  have hle : 1 ≤ dimSymm d := by
    rw [dimSymm_def]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  rw [dimDeviatoric_def, dimSpherical_of_ne_zero (by omega), Nat.cast_sub hle, dimSymm_cast_real,
    Nat.cast_one]

theorem dimDeviatoric_cast_real_factor {d : ℕ} (hd : 1 ≤ d) :
    (dimDeviatoric d : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) + 2) / 2 := by
  rw [dimDeviatoric_cast_real hd]; ring

theorem dimDeviatoric_pos {d : ℕ} (hd : 2 ≤ d) : 0 < (dimDeviatoric d : ℝ) := by
  rw [dimDeviatoric_cast_real_factor (by omega)]
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-- Quadruple contraction of a minor-symmetric tensor with `symmIdentity`. -/
theorem quadContract_symmIdentity_eq {C : FourthOrderTensor ι} (hC : HasMinorSymm C) :
    quadContract C symmIdentity = ∑ i : ι, ∑ j : ι, C i j i j := by
  simp only [quadContract_def, symmIdentity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : ∑ k : ι, ∑ l : ι,
      C i j k l * ((1 / 2 : ℝ) * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
        (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k)) =
      (1 / 2 : ℝ) *
        (∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l * C i j k l +
          ∑ k : ι, ∑ l : ι, (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k * C i j k l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, sum_one_mul_one_mul (fun k l ↦ C i j k l) i j,
    sum_one_mul_one_swap (fun k l ↦ C i j k l) i j, (hC i j i j).2]; ring

/-- Quadruple contraction of `C` with `sphericalProjector` equals `(card ι)⁻¹ ∑ i j, C i i j j`. -/
theorem quadContract_sphericalProjector_eq (C : FourthOrderTensor ι) :
    quadContract C sphericalProjector = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, C i i j j := by
  rw [sphericalProjector_def, quadContract_smul_right, quadContract_outerProd_right,
    frobenius_inner_one_left, Matrix.trace]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diag_apply, applyMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Quadruple contraction of a minor-symmetric tensor `C` with `deviatoricProjector`. -/
theorem quadContract_deviatoricProjector_eq {C : FourthOrderTensor ι} (hC : HasMinorSymm C) :
    quadContract C deviatoricProjector =
      (∑ i : ι, ∑ j : ι, C i j i j) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, C i i j j := by
  rw [deviatoricProjector_def, quadContract_sub_right, quadContract_symmIdentity_eq hC,
    quadContract_sphericalProjector_eq]

/-- `I :: I = n_I = d (d + 1) / 2`. -/
theorem quadContract_symmIdentity_self :
    quadContract (symmIdentity : FourthOrderTensor ι) symmIdentity =
      (dimSymm (Fintype.card ι) : ℝ) := by
  rw [quadContract_symmIdentity_eq hasMinorSymm_symmIdentity, dimSymm_cast_real]
  have h2 : ∑ i : ι, ∑ j : ι, (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) j i =
      (Fintype.card ι : ℝ) := by
    simpa only [Matrix.one_apply, eq_comm] using sum_one_mul_self (ι := ι)
  simp only [symmIdentity_apply, Matrix.one_apply_eq, one_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, h2]
  have h1 : ∑ _i : ι, ∑ _j : ι, (1 : ℝ) = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := by simp
  rw [h1]; ring

/-- `J :: J = n_J = 1`. -/
theorem quadContract_sphericalProjector_self [Nonempty ι] :
    quadContract (sphericalProjector : FourthOrderTensor ι) sphericalProjector = 1 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sphericalProjector_def, quadContract_smul_left, quadContract_smul_right,
    quadContract_outerProd_outerProd, frobenius_inner_one_left, trace_one]
  field_simp [hd]

/-- `J :: K = 0`. -/
theorem quadContract_sphericalProjector_deviatoricProjector [Nonempty ι] :
    quadContract (sphericalProjector : FourthOrderTensor ι) deviatoricProjector = 0 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deviatoricProjector_def, quadContract_sub_right,
    quadContract_symmIdentity_eq hasMinorSymm_sphericalProjector,
    quadContract_sphericalProjector_self]
  simp only [sphericalProjector_apply, ← Finset.mul_sum, sum_one_mul_self]
  field_simp [hd]; ring

/-- `K :: K = n_K = d (d + 1) / 2 - 1`. -/
theorem quadContract_deviatoricProjector_self [Nonempty ι] :
    quadContract (deviatoricProjector : FourthOrderTensor ι) deviatoricProjector =
      (dimDeviatoric (Fintype.card ι) : ℝ) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hJK := quadContract_sphericalProjector_deviatoricProjector (ι := ι)
  have hI : quadContract (symmIdentity : FourthOrderTensor ι) symmIdentity =
      quadContract (sphericalProjector : FourthOrderTensor ι) sphericalProjector +
        quadContract (deviatoricProjector : FourthOrderTensor ι) deviatoricProjector := by
    conv_lhs => rw [← sphericalProjector_add_deviatoricProjector]
    rw [quadContract_add_left, quadContract_add_right, quadContract_add_right, hJK,
      quadContract_comm deviatoricProjector sphericalProjector, hJK]
    ring
  rw [quadContract_symmIdentity_self, quadContract_sphericalProjector_self, dimSymm_cast_real] at hI
  rw [dimDeviatoric_cast_real hd]; linarith

/-! #### Isotropic Fourth-Order Tensors and Compliance Inversion -/

/-- The isotropic fourth-order tensor `a • J + b • K`. -/
noncomputable def isotropicTensor (a b : ℝ) : FourthOrderTensor ι :=
  a • sphericalProjector + b • deviatoricProjector

theorem isotropicTensor_def (a b : ℝ) :
    (isotropicTensor a b : FourthOrderTensor ι) =
      a • sphericalProjector + b • deviatoricProjector := by rfl

@[simp, grind =] theorem isotropicTensor_apply (a b : ℝ) (i j k l : ι) :
    isotropicTensor a b i j k l =
      a * sphericalProjector i j k l + b * deviatoricProjector i j k l := by rfl

/-- Predicate stating that a fourth-order tensor belongs to the Walpole isotropic span. -/
def IsIsotropicTensor (C : FourthOrderTensor ι) : Prop := ∃ a b : ℝ, C = isotropicTensor a b

theorem isIsotropicTensor_def (C : FourthOrderTensor ι) :
    IsIsotropicTensor C = ∃ a b : ℝ, C = isotropicTensor a b := by rfl

@[simp, grind =] theorem isIsotropicTensor_iff {C : FourthOrderTensor ι} :
    IsIsotropicTensor C ↔ ∃ a b : ℝ, C = isotropicTensor a b := Iff.rfl

/-- Isotropic linear elasticity stiffness tensor `L(κ, μ) = d κ • J + 2 μ • K`. -/
noncomputable def isotropicElasticity (κ μ : ℝ) : FourthOrderTensor ι :=
  isotropicTensor ((Fintype.card ι : ℝ) * κ) (2 * μ)

theorem isotropicElasticity_def (κ μ : ℝ) :
    (isotropicElasticity κ μ : FourthOrderTensor ι) =
      isotropicTensor ((Fintype.card ι : ℝ) * κ) (2 * μ) := by rfl

theorem isIsotropicTensor_isotropicTensor (a b : ℝ) :
    IsIsotropicTensor (isotropicTensor a b : FourthOrderTensor ι) := ⟨a, b, rfl⟩

theorem isIsotropicTensor_isotropicElasticity (κ μ : ℝ) :
    IsIsotropicTensor (isotropicElasticity κ μ : FourthOrderTensor ι) :=
  ⟨(Fintype.card ι : ℝ) * κ, 2 * μ, rfl⟩

theorem hasMinorSymm_isotropicTensor (a b : ℝ) :
    HasMinorSymm (isotropicTensor a b : FourthOrderTensor ι) :=
  hasMinorSymm_add (hasMinorSymm_smul a hasMinorSymm_sphericalProjector)
    (hasMinorSymm_smul b hasMinorSymm_deviatoricProjector)

theorem hasMajorSymm_isotropicTensor (a b : ℝ) :
    HasMajorSymm (isotropicTensor a b : FourthOrderTensor ι) :=
  hasMajorSymm_add (hasMajorSymm_smul a hasMajorSymm_sphericalProjector)
    (hasMajorSymm_smul b hasMajorSymm_deviatoricProjector)

theorem applyMatrix_isotropicTensor_of_isSymm (a b : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    applyMatrix (isotropicTensor a b) A =
      (a * (Fintype.card ι : ℝ)⁻¹ * A.trace) • (1 : Matrix ι ι ℝ) + b • deviatoric A := by
  rw [isotropicTensor_def, applyMatrix_add_left, applyMatrix_smul_left, applyMatrix_smul_left,
    applyMatrix_sphericalProjector, applyMatrix_deviatoricProjector_of_isSymm hA, smul_smul,
    smul_smul, mul_assoc]

/-- Composition of isotropic fourth-order tensors multiplies Walpole components. -/
theorem tensorComp_isotropicTensor [Nonempty ι] (a₁ b₁ a₂ b₂ : ℝ) :
    tensorComp (isotropicTensor a₁ b₁ : FourthOrderTensor ι) (isotropicTensor a₂ b₂) =
      isotropicTensor (a₁ * a₂) (b₁ * b₂) := by
  rw [isotropicTensor_def, isotropicTensor_def, isotropicTensor_def, tensorComp_add_left,
    tensorComp_add_right, tensorComp_add_right, tensorComp_smul_left, tensorComp_smul_left,
    tensorComp_smul_left, tensorComp_smul_left, tensorComp_smul_right, tensorComp_smul_right,
    tensorComp_smul_right, tensorComp_smul_right, tensorComp_sphericalProjector_self,
    tensorComp_sphericalProjector_deviatoricProjector,
    tensorComp_deviatoricProjector_sphericalProjector, tensorComp_deviatoricProjector_self]
  simp [smul_smul]

/-- Compliance inversion `(a • J + b • K) : (a⁻¹ • J + b⁻¹ • K) = I` for `a ≠ 0` and `b ≠ 0`. -/
theorem tensorComp_isotropicTensor_inv [Nonempty ι] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tensorComp (isotropicTensor a b : FourthOrderTensor ι) (isotropicTensor a⁻¹ b⁻¹) =
      symmIdentity := by
  rw [tensorComp_isotropicTensor, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, isotropicTensor_def,
    one_smul, one_smul, sphericalProjector_add_deviatoricProjector]

/-- Spherical Walpole projection recovery `(a • J + b • K) :: J = a`. -/
theorem quadContract_isotropicTensor_sphericalProjector [Nonempty ι] (a b : ℝ) :
    quadContract (isotropicTensor a b : FourthOrderTensor ι) sphericalProjector = a := by
  rw [isotropicTensor_def, quadContract_add_left, quadContract_smul_left, quadContract_smul_left,
    quadContract_sphericalProjector_self, quadContract_comm deviatoricProjector sphericalProjector,
    quadContract_sphericalProjector_deviatoricProjector]
  ring

/-- Deviatoric Walpole projection recovery `(a • J + b • K) :: K = n_K * b`. -/
theorem quadContract_isotropicTensor_deviatoricProjector [Nonempty ι] (a b : ℝ) :
    quadContract (isotropicTensor a b : FourthOrderTensor ι) deviatoricProjector =
      (dimDeviatoric (Fintype.card ι) : ℝ) * b := by
  rw [isotropicTensor_def, quadContract_add_left, quadContract_smul_left, quadContract_smul_left,
    quadContract_sphericalProjector_deviatoricProjector, quadContract_deviatoricProjector_self]
  ring

/-- Uniqueness of Walpole coordinates `(a, b)` for `2 ≤ Fintype.card ι`. -/
theorem isotropicTensor_injective (hd : 2 ≤ Fintype.card ι) {a₁ b₁ a₂ b₂ : ℝ}
    (h : (isotropicTensor a₁ b₁ : FourthOrderTensor ι) = isotropicTensor a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have ha : a₁ = a₂ := by
    have hq := congrArg (fun C ↦ quadContract C (sphericalProjector (ι := ι))) h
    simpa only [quadContract_isotropicTensor_sphericalProjector] using hq
  have hb : b₁ = b₂ := by
    have hq := congrArg (fun C ↦ quadContract C (deviatoricProjector (ι := ι))) h
    simp only [quadContract_isotropicTensor_deviatoricProjector] at hq
    exact mul_left_cancel₀ (dimDeviatoric_pos hd).ne' hq
  exact ⟨ha, hb⟩

/-! #### Middle-Index Trace `trace23` of Walpole Projectors -/

theorem trace23_symmIdentity :
    trace23 (symmIdentity : FourthOrderTensor ι) =
      (((Fintype.card ι : ℝ) + 1) / 2) • (1 : Matrix ι ι ℝ) := by
  ext i j
  have h1 : ∑ k : ι, (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) k j = (1 : Matrix ι ι ℝ) i j := by
    simpa only [Matrix.mul_apply] using congrFun (congrFun (Matrix.one_mul (1 : Matrix ι ι ℝ)) i) j
  have h2 : ∑ k : ι, (1 : Matrix ι ι ℝ) k k = (Fintype.card ι : ℝ) := by simp
  simp only [trace23_apply, symmIdentity_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, h1, h2]
  ring

/-- `tr_{23}[J] = d⁻¹ • I`. -/
theorem trace23_sphericalProjector :
    trace23 (sphericalProjector : FourthOrderTensor ι) =
      (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [sphericalProjector_def, trace23_smul, trace23_outerProd, Matrix.mul_one]

/-- `tr_{23}[K] = ((d - 1)(d + 2) / (2 d)) • I`. -/
theorem trace23_deviatoricProjector [Nonempty ι] :
    trace23 (deviatoricProjector : FourthOrderTensor ι) =
      (((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) + 2) /
        (2 * (Fintype.card ι : ℝ))) • (1 : Matrix ι ι ℝ) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [deviatoricProjector_def, trace23_sub, trace23_symmIdentity, trace23_sphericalProjector,
    ← sub_smul]
  congr 1; field_simp [hd]; ring

end WalpoleProjectors

/-! ### Parallel/Orthogonal and Hydrostatic/Von Mises Strain Decompositions -/

section HydrostaticStrain

variable {ι : Type*} [Fintype ι]

/-- Hydrostatic strain `ε_0 = d⁻¹ tr ε`. -/
noncomputable def hydrostaticStrain (ε : Matrix ι ι ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ε.trace

theorem hydrostaticStrain_def (ε : Matrix ι ι ℝ) :
    hydrostaticStrain ε = (Fintype.card ι : ℝ)⁻¹ * ε.trace := by rfl

end HydrostaticStrain

section StrainDecompositions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Signed parallel component `ε_∥ = ⟪ε, εBar⟫ / ‖εBar‖` of `ε` along `εBar`. -/
noncomputable def parallelStrain (ε εBar : Matrix ι ι ℝ) : ℝ := ⟪ε, εBar⟫_ℝ / ‖εBar‖

theorem parallelStrain_def (ε εBar : Matrix ι ι ℝ) :
    parallelStrain ε εBar = ⟪ε, εBar⟫_ℝ / ‖εBar‖ := by rfl

/-- Orthogonal component `ε_⊥ = ε - (ε_∥ / ‖εBar‖) • εBar` of `ε` relative to `εBar`. -/
noncomputable def orthogStrain (ε εBar : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ε - (parallelStrain ε εBar / ‖εBar‖) • εBar

theorem orthogStrain_def (ε εBar : Matrix ι ι ℝ) :
    orthogStrain ε εBar = ε - (parallelStrain ε εBar / ‖εBar‖) • εBar := by rfl

/-- Frobenius norm `‖ε_⊥‖` of the orthogonal strain component. -/
noncomputable def orthogStrainNorm (ε εBar : Matrix ι ι ℝ) : ℝ := ‖orthogStrain ε εBar‖

theorem orthogStrainNorm_def (ε εBar : Matrix ι ι ℝ) :
    orthogStrainNorm ε εBar = ‖orthogStrain ε εBar‖ := by rfl

theorem parallelStrain_add_orthogStrain (ε εBar : Matrix ι ι ℝ) :
    (parallelStrain ε εBar / ‖εBar‖) • εBar + orthogStrain ε εBar = ε := by
  rw [orthogStrain_def, add_sub_cancel]

theorem frobenius_inner_orthogStrain_right (ε : Matrix ι ι ℝ) {εBar : Matrix ι ι ℝ}
    (hBar : εBar ≠ 0) : ⟪orthogStrain ε εBar, εBar⟫_ℝ = 0 := by
  have hn : ‖εBar‖ ≠ 0 := norm_ne_zero_iff.mpr hBar
  rw [orthogStrain_def, inner_sub_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, parallelStrain_def]
  field_simp [hn]; ring

/-- Orthogonal strain Pythagoras identity `‖ε‖ ^ 2 = ε_∥ ^ 2 + ε_⊥ ^ 2`. -/
theorem frobenius_norm_sq_eq_parallel_add_orthog (ε : Matrix ι ι ℝ) {εBar : Matrix ι ι ℝ}
    (hBar : εBar ≠ 0) :
    ‖ε‖ ^ 2 = parallelStrain ε εBar ^ 2 + orthogStrainNorm ε εBar ^ 2 := by
  have hn : ‖εBar‖ ≠ 0 := norm_ne_zero_iff.mpr hBar
  have horth : ⟪(parallelStrain ε εBar / ‖εBar‖) • εBar, orthogStrain ε εBar⟫_ℝ = 0 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      frobenius_inner_orthogStrain_right ε hBar, mul_zero]
  conv_lhs => rw [← parallelStrain_add_orthogStrain ε εBar]
  rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, orthogStrainNorm_def]
  field_simp [hn]; ring

/-- Dimension-generic von Mises equivalent strain `ε_eq = √(((d - 1) / d) * ‖dev ε‖ ^ 2)`. -/
noncomputable def vonMisesStrain (ε : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * ‖deviatoric ε‖ ^ 2)

theorem vonMisesStrain_def (ε : Matrix ι ι ℝ) :
    vonMisesStrain ε =
      Real.sqrt ((((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * ‖deviatoric ε‖ ^ 2) := by
  rfl

/-- Projector representation of squared hydrostatic strain: `ε_0 ^ 2 = d⁻¹ (J :: (ε ⊗ ε))`. -/
theorem hydrostaticStrain_sq_eq (ε : Matrix ι ι ℝ) :
    hydrostaticStrain ε ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * quadContract sphericalProjector (outerProd ε ε) := by
  rw [quadContract_outerProd_right, applyMatrix_sphericalProjector, frobenius_inner_smul_right_real,
    frobenius_inner_smul_right_real, frobenius_inner_one_right, hydrostaticStrain_def]
  ring

/-- Projector representation of squared von Mises equivalent strain on symmetric matrices. -/
theorem vonMisesStrain_sq_eq [Nonempty ι] {ε : Matrix ι ι ℝ} (hε : ε.IsSymm) :
    vonMisesStrain ε ^ 2 =
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) *
        quadContract deviatoricProjector (outerProd ε ε) := by
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hnn : 0 ≤ (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * ‖deviatoric ε‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  rw [vonMisesStrain_def, Real.sq_sqrt hnn, quadContract_outerProd_right,
    applyMatrix_deviatoricProjector_of_isSymm hε, frobenius_inner_deviatoric_right,
    real_inner_self_eq_norm_sq]

/-- Hydrostatic–von Mises Pythagoras identity for `2 ≤ Fintype.card ι`. -/
theorem frobenius_norm_sq_eq_hydrostatic_add_vonMises (hd : 2 ≤ Fintype.card ι)
    (ε : Matrix ι ι ℝ) :
    ‖ε‖ ^ 2 = (Fintype.card ι : ℝ) * hydrostaticStrain ε ^ 2 +
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * vonMisesStrain ε ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hd
  have hd0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hd1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hnn : 0 ≤ (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * ‖deviatoric ε‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  rw [frobenius_norm_sq_eq_trace_add_deviatoric, hydrostaticStrain_def, vonMisesStrain_def,
    Real.sq_sqrt hnn]
  field_simp [hd0, hd1]

end StrainDecompositions

/-! ### Orthogonal Eigenbases of Fourth-Order Projectors and Witnesses -/

section ProjectorEigenbasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate asserting that `B : κ → Matrix ι ι ℝ` is a mutually Frobenius-orthogonal family of
nonzero symmetric matrices resolving `P` as `P = ∑ r, ‖B r‖⁻² • (B r ⊗ B r)`. -/
def IsProjectorEigenbasis {κ : Type*} [Fintype κ]
    (P : FourthOrderTensor ι) (B : κ → Matrix ι ι ℝ) : Prop :=
  (∀ r, (B r).IsSymm) ∧ (∀ r, B r ≠ 0) ∧ (∀ r s, r ≠ s → ⟪B r, B s⟫_ℝ = 0) ∧
    P = ∑ r : κ, (‖B r‖ ^ 2)⁻¹ • outerProd (B r) (B r)

theorem isProjectorEigenbasis_def {κ : Type*} [Fintype κ]
    (P : FourthOrderTensor ι) (B : κ → Matrix ι ι ℝ) :
    IsProjectorEigenbasis P B =
      ((∀ r, (B r).IsSymm) ∧ (∀ r, B r ≠ 0) ∧ (∀ r s, r ≠ s → ⟪B r, B s⟫_ℝ = 0) ∧
        P = ∑ r : κ, (‖B r‖ ^ 2)⁻¹ • outerProd (B r) (B r)) := by rfl

@[simp, grind =] theorem isProjectorEigenbasis_iff {κ : Type*} [Fintype κ]
    {P : FourthOrderTensor ι} {B : κ → Matrix ι ι ℝ} :
    IsProjectorEigenbasis P B ↔
      (∀ r, (B r).IsSymm) ∧ (∀ r, B r ≠ 0) ∧ (∀ r s, r ≠ s → ⟪B r, B s⟫_ℝ = 0) ∧
        P = ∑ r : κ, (‖B r‖ ^ 2)⁻¹ • outerProd (B r) (B r) := Iff.rfl

/-- Each eigenbasis element `B r` is fixed by the projector `P`. -/
theorem IsProjectorEigenbasis.applyMatrix_self {κ : Type*} [Fintype κ]
    {P : FourthOrderTensor ι} {B : κ → Matrix ι ι ℝ}
    (hB : IsProjectorEigenbasis P B) (r : κ) : applyMatrix P (B r) = B r := by
  classical
  rcases hB with ⟨_, hne, horth, hP⟩
  rw [hP, applyMatrix_sum_left, Finset.sum_eq_single r]
  · have hn : ‖B r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne r))
    rw [applyMatrix_smul_left, applyMatrix_outerProd, real_inner_self_eq_norm_sq, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  · intro s _ hsr
    rw [applyMatrix_smul_left, applyMatrix_outerProd, horth s r hsr, zero_smul, smul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Contracting any fourth-order tensor `C` against an eigenbasis resolves `C :: P`. -/
theorem IsProjectorEigenbasis.sum_quadContract {κ : Type*} [Fintype κ]
    {P : FourthOrderTensor ι} {B : κ → Matrix ι ι ℝ}
    (hB : IsProjectorEigenbasis P B) (C : FourthOrderTensor ι) :
    ∑ r : κ, (‖B r‖ ^ 2)⁻¹ * quadContract C (outerProd (B r) (B r)) = quadContract C P := by
  rw [hB.2.2.2, quadContract_sum_right]
  exact Finset.sum_congr rfl fun r _ ↦ (quadContract_smul_right C _ _).symm

/-- The quadruple self-contraction `P :: P` equals the cardinality of any eigenbasis of `P`. -/
theorem IsProjectorEigenbasis.quadContract_self {κ : Type*} [Fintype κ]
    {P : FourthOrderTensor ι} {B : κ → Matrix ι ι ℝ}
    (hB : IsProjectorEigenbasis P B) : quadContract P P = (Fintype.card κ : ℝ) := by
  rw [← hB.sum_quadContract P]
  have hterm : ∀ r : κ, (‖B r‖ ^ 2)⁻¹ * quadContract P (outerProd (B r) (B r)) = 1 := fun r ↦ by
    have hn : ‖B r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hB.2.1 r))
    rw [quadContract_outerProd_right, hB.applyMatrix_self r, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ hn]
  simp [hterm]

/-- Any eigenbasis of `sphericalProjector` on a nonempty index set has cardinality `1`. -/
theorem IsProjectorEigenbasis.card_eq_one_of_spherical [Nonempty ι] {κ : Type*} [Fintype κ]
    {B : κ → Matrix ι ι ℝ} (hB : IsProjectorEigenbasis (sphericalProjector (ι := ι)) B) :
    Fintype.card κ = 1 := by
  have h := hB.quadContract_self; rw [quadContract_sphericalProjector_self] at h
  exact_mod_cast h.symm

/-- Any eigenbasis of `deviatoricProjector` on a nonempty index set has cardinality `n_K`. -/
theorem IsProjectorEigenbasis.card_eq_dimDeviatoric [Nonempty ι] {κ : Type*} [Fintype κ]
    {B : κ → Matrix ι ι ℝ} (hB : IsProjectorEigenbasis (deviatoricProjector (ι := ι)) B) :
    Fintype.card κ = dimDeviatoric (Fintype.card ι) := by
  have h := hB.quadContract_self; rw [quadContract_deviatoricProjector_self] at h
  exact_mod_cast h.symm

/-- The singleton `{I}` is an orthogonal eigenbasis of `sphericalProjector` for `d ≥ 1`. -/
theorem isProjectorEigenbasis_spherical [Nonempty ι] :
    IsProjectorEigenbasis (sphericalProjector (ι := ι)) (fun (_ : Fin 1) ↦ (1 : Matrix ι ι ℝ)) := by
  refine ⟨fun _ ↦ isSymm_one, fun _ ↦ one_ne_zero, fun r s hrs ↦ absurd (Subsingleton.elim r s) hrs,
    ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, frobenius_norm_sq_one,
    sphericalProjector_def]

/-- Standard 2D deviatoric eigenbasis `{e₁ ⊗ e₂ + e₂ ⊗ e₁, e₁ ⊗ e₁ - e₂ ⊗ e₂}`. -/
def devBasis2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  | 1 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- `devBasis2` is an orthogonal eigenbasis of `deviatoricProjector` in dimension `2`. -/
theorem isProjectorEigenbasis_dev2 :
    IsProjectorEigenbasis (deviatoricProjector (ι := Fin 2)) devBasis2 := by
  have hnorm : (‖devBasis2 0‖ ^ 2 = 2) ∧ (‖devBasis2 1‖ ^ 2 = 2) := by
    refine ⟨?_, ?_⟩ <;>
      · rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_two, devBasis2]; norm_num
  refine ⟨fun r ↦ by fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [devBasis2],
    fun r h0 ↦ by
      fin_cases r
      · have := congrFun (congrFun h0 0) 1; simp [devBasis2] at this
      · have := congrFun (congrFun h0 0) 0; simp [devBasis2] at this,
    fun r s hrs ↦ by
      fin_cases r <;> fin_cases s <;>
        first | exact absurd rfl hrs
              | (rw [frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_two, devBasis2]),
    ?_⟩
  funext i j k l
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hnorm.1, hnorm.2,
    outerProd_apply, deviatoricProjector_apply, symmIdentity_apply, sphericalProjector_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [devBasis2] <;> norm_num

/-- Standard 3D five-element orthogonal deviatoric eigenbasis. -/
def devBasis3 : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  | 1 => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else if i = 2 ∧ j = 2 then -2 else 0
  | 2 => Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  | 3 => Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  | 4 => Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- `devBasis3` is an orthogonal eigenbasis of `deviatoricProjector` in dimension `3`. -/
theorem isProjectorEigenbasis_dev3 :
    IsProjectorEigenbasis (deviatoricProjector (ι := Fin 3)) devBasis3 := by
  have hnorm : (‖devBasis3 0‖ ^ 2 = 2) ∧ (‖devBasis3 1‖ ^ 2 = 6) ∧ (‖devBasis3 2‖ ^ 2 = 2) ∧
      (‖devBasis3 3‖ ^ 2 = 2) ∧ (‖devBasis3 4‖ ^ 2 = 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_three, devBasis3]; norm_num
  refine ⟨fun r ↦ by fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [devBasis3],
    fun r h0 ↦ by
      fin_cases r
      · have := congrFun (congrFun h0 0) 0; simp [devBasis3] at this
      · have := congrFun (congrFun h0 0) 0; simp [devBasis3] at this
      · have := congrFun (congrFun h0 0) 1; simp [devBasis3] at this
      · have := congrFun (congrFun h0 0) 2; simp [devBasis3] at this
      · have := congrFun (congrFun h0 1) 2; simp [devBasis3] at this,
    fun r s hrs ↦ by
      fin_cases r <;> fin_cases s
      all_goals first
        | exact absurd rfl hrs
        | (rw [frobenius_real_inner_eq_sum_mul]; simp [Fin.sum_univ_three, devBasis3]),
    ?_⟩
  funext i j k l
  simp only [Finset.sum_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, hnorm.1, hnorm.2.1,
    hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2, outerProd_apply, deviatoricProjector_apply,
    symmIdentity_apply, sphericalProjector_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [devBasis3] <;> norm_num

/-! #### Nontrivial Positive and Negative Witnesses on `Fin 2` -/

/-- Non-vacuity witness: `isotropicElasticity 1 1` on `Fin 2` is isotropic with minor and major
symmetries. -/
theorem exists_isIsotropicTensor_fin_two :
    ∃ C : FourthOrderTensor (Fin 2), IsIsotropicTensor C ∧ HasMinorSymm C ∧ HasMajorSymm C :=
  ⟨isotropicElasticity 1 1, isIsotropicTensor_isotropicElasticity 1 1,
    hasMinorSymm_isotropicTensor _ _, hasMajorSymm_isotropicTensor _ _⟩

/-- Non-tautology witness: `E₀₀ ⊗ E₀₀` on `Fin 2` has minor and major symmetries but is not
isotropic. -/
theorem exists_not_isIsotropicTensor_fin_two :
    ∃ C : FourthOrderTensor (Fin 2), HasMinorSymm C ∧ HasMajorSymm C ∧ ¬ IsIsotropicTensor C := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hE : E.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  refine ⟨outerProd E E, hasMinorSymm_outerProd hE hE, hasMajorSymm_outerProd_self E, ?_⟩
  rintro ⟨a, b, hab⟩
  have h00 := congrFun (congrFun (congrFun (congrFun hab 0) 0) 0) 0
  have h11 := congrFun (congrFun (congrFun (congrFun hab 1) 1) 1) 1
  have h01 := congrFun (congrFun (congrFun (congrFun hab 0) 0) 1) 1
  simp [E, outerProd_apply, isotropicTensor_apply, deviatoricProjector_apply, symmIdentity_apply,
    sphericalProjector_apply] at h00 h11 h01
  linarith

/-- Non-tautology witness: there exists a `Fin 2` tensor lacking minor and major symmetry. -/
theorem exists_not_hasMinorSymm_not_hasMajorSymm_fin_two :
    ∃ C : FourthOrderTensor (Fin 2), ¬ HasMinorSymm C ∧ ¬ HasMajorSymm C := by
  let C : FourthOrderTensor (Fin 2) := fun i j k l ↦
    if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0 then 1 else 0
  exact ⟨C, fun h ↦ by simpa [C] using (h 0 1 0 0).1, fun h ↦ by simpa [C] using h 0 1 0 0⟩

/-- Non-tautology witness: `{1, 1}` is not an orthogonal eigenbasis of `deviatoricProjector` on
`Fin 2`. -/
theorem not_isProjectorEigenbasis_const_one_fin_two :
    ¬ IsProjectorEigenbasis (deviatoricProjector (ι := Fin 2))
        (fun (_ : Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have horth := h.2.2.1 0 1 (by decide)
  rw [frobenius_inner_one_left, trace_one] at horth
  norm_num at horth

end ProjectorEigenbasis

end Elasticity
