module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Port-Hamiltonian Systems, Willems Passivity, and Structure-Preserving Model Reduction

Unbundled Layer 3 foundation for finite-dimensional nonlinear, state/input/time-varying, and linear
port-Hamiltonian (PH) dynamical systems, Willems' dissipation inequality and passivity,
power-conserving skew-symmetric interconnection, congruence-based structure-preserving model order
reduction, and Gugercin--Polyuga--Beattie--van der Schaft (2012) MIMO tangential interpolation and
$\mathcal{H}_2$ mirror-image optimality conditions.

## Main declarations

- **Calculus helpers**: `Dynamics.dotProductCLM`, `Dynamics.mulVecCLM`,
  `Dynamics.hasFDerivAt_quadraticForm`, `Dynamics.hasFDerivAt_comp_mulVec`,
  `Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM`, `Dynamics.continuousOn_dotProduct`.
- **Nonlinear PH & Willems passivity**: `Dynamics.phVectorField`, `Dynamics.phOutput`,
  `Dynamics.IsPortHamiltonian`, `Dynamics.IsPortHamiltonianTrajectoryOn`,
  `Dynamics.dotProduct_gradH_phVectorField`, `Dynamics.hasDerivAt_H_comp_phTrajectory`,
  `Dynamics.H_sub_H_eq_integral_supply_sub_dissipation`, `Dynamics.H_sub_H_le_integral_supply`,
  `Dynamics.H_sub_H_le_integral_supply_of_continuous`, `Dynamics.neg_H_le_integral_supply`,
  `Dynamics.H_le_H_of_input_eq_zero`, `Dynamics.H_eq_H_of_conservative`,
  `Dynamics.isPortHamiltonian_add_const_of_bddBelow`, `Dynamics.exists_add_const_pos_of_bddBelow`.
- **Interconnection & time-varying PH**: `Dynamics.isPortHamiltonian_interconnect`,
  `Dynamics.interconnect_coupling_power_eq_zero`, `Dynamics.IsTimeVaryingPortHamiltonian`,
  `Dynamics.IsTimeVaryingPHTrajectoryOn`, `Dynamics.timeVarying_dotProduct_gradH_phVectorField`,
  `Dynamics.timeVarying_H_sub_H_le_integral_supply`, `Dynamics.timeVarying_congruence_skewSymm`,
  `Dynamics.timeVarying_congruence_posSemidef`.
- **Congruence reduction**: `Dynamics.congruence_skewSymm`, `Dynamics.congruence_posSemidef`,
  `Dynamics.congruence_posDef`, `Dynamics.isPortHamiltonian_congruence`,
  `Dynamics.continuous_reduced_gradH`, `Dynamics.contDiff_reduced_H`.
- **Linear PH, tangential interpolation & $\mathcal{H}_2$ optimality**:
  `Dynamics.IsLinearPortHamiltonian`, `Dynamics.IsLinearPortHamiltonian.isPortHamiltonian`,
  `Dynamics.phTransfer`, `Dynamics.resolvent_eq_inv_mul_pencil_inv`,
  `Dynamics.phTransfer_eq_inv_pencil`, `Dynamics.phTransfer_tangential_interpolation`,
  `Dynamics.phTransfer_tangential_interpolation_general`,
  `Dynamics.phTransfer_cholesky_orthonormalization`, `Dynamics.SatisfiesH2MirrorInterpolation`,
  `Dynamics.satisfiesH2MirrorInterpolation_of_krylov_range`.
- **Witnesses**: `Dynamics.portHamiltonian_witness_fin_two`,
  `Dynamics.not_isPortHamiltonian_witness_fin_two`,
  `Dynamics.not_isLinearPortHamiltonian_witness_fin_two`,
  `Dynamics.satisfiesH2MirrorInterpolation_witness_fin_two`,
  `Dynamics.not_satisfiesH2MirrorInterpolation_witness_fin_two`.
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace Dynamics

/-! ### 1. Linear functional and matrix calculus helpers -/

section CalculusHelpers

variable {m n r : Type*} [Fintype n]

/-- Continuous linear functional `x ↦ v ⬝ᵥ x` on `n → ℝ`. -/
noncomputable def dotProductCLM (v : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

/-- Definitional expansion of `Dynamics.dotProductCLM`. -/
theorem dotProductCLM_def (v : n → ℝ) :
    dotProductCLM v = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ v ⬝ᵥ x
        map_add' := fun x y ↦ dotProduct_add v x y
        map_smul' := fun c x ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] } := by
  rfl

@[simp, grind =] theorem dotProductCLM_apply (v x : n → ℝ) : dotProductCLM v x = v ⬝ᵥ x := by rfl

/-- Continuous linear map `x ↦ A *ᵥ x` from `n → ℝ` to `m → ℝ`. -/
noncomputable def mulVecCLM (A : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ A *ᵥ x
      map_add' := fun x y ↦ mulVec_add A x y
      map_smul' := fun c x ↦ by simp only [mulVec_smul, RingHom.id_apply] }

/-- Definitional expansion of `Dynamics.mulVecCLM`. -/
theorem mulVecCLM_def (A : Matrix m n ℝ) :
    mulVecCLM A = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ A *ᵥ x
        map_add' := fun x y ↦ mulVec_add A x y
        map_smul' := fun c x ↦ by simp only [mulVec_smul, RingHom.id_apply] } := by
  rfl

@[simp, grind =] theorem mulVecCLM_apply (A : Matrix m n ℝ) (x : n → ℝ) :
    mulVecCLM A x = A *ᵥ x := by
  rfl

private lemma dotProductCLM_comp_mulVecCLM [Fintype r] (v : n → ℝ) (V : Matrix n r ℝ) :
    (dotProductCLM v).comp (mulVecCLM V) = dotProductCLM (Vᵀ *ᵥ v) := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply, mulVecCLM_apply,
    dotProduct_mulVec, mulVec_transpose]

/-- Fréchet derivative of a symmetric quadratic form `x ↦ (1 / 2) * (x ⬝ᵥ Q *ᵥ x)` is
`dotProductCLM (Q *ᵥ x)`. -/
theorem hasFDerivAt_quadraticForm {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (x : n → ℝ) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ Q *ᵥ y)) (dotProductCLM (Q *ᵥ x)) x := by
  have hcoord : ∀ i : n, HasFDerivAt (fun y : n → ℝ ↦ y i * (Q *ᵥ y) i)
      (x i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp (mulVecCLM Q) +
        (Q *ᵥ x) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i)
      x := fun i ↦ by
    have h1 : HasFDerivAt (fun y : n → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
    have h2 : HasFDerivAt (fun y : n → ℝ ↦ (Q *ᵥ y) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp (mulVecCLM Q)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp (mulVecCLM Q)).hasFDerivAt
    simpa only [mulVecCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using h1.fun_mul h2
  have hsum : HasFDerivAt (fun y : n → ℝ ↦ ∑ i : n, y i * (Q *ᵥ y) i)
      (∑ i : n,
        (x i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp (mulVecCLM Q) +
          (Q *ᵥ x) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [dotProductCLM_apply, smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    mulVecCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
  have hsym : x ⬝ᵥ Q *ᵥ h = (Q *ᵥ x) ⬝ᵥ h := by rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
  change (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ h + (Q *ᵥ x) ⬝ᵥ h) = (Q *ᵥ x) ⬝ᵥ h
  rw [hsym]; ring

/-- Chain rule for composing a differentiable scalar function `H` with linear injection `V *ᵥ ·`. -/
theorem hasFDerivAt_comp_mulVec [Fintype r] {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    (V : Matrix n r ℝ) (x_r : r → ℝ)
    (hH : HasFDerivAt H (dotProductCLM (gradH (V *ᵥ x_r))) (V *ᵥ x_r)) :
    HasFDerivAt (fun z ↦ H (V *ᵥ z)) (dotProductCLM (Vᵀ *ᵥ gradH (V *ᵥ x_r))) x_r := by
  rw [← dotProductCLM_comp_mulVecCLM]
  exact hH.comp x_r (mulVecCLM V).hasFDerivAt

/-- Chain rule along a differentiable curve `x : ℝ → n → ℝ` for a scalar function `H` with
Fréchet derivative `dotProductCLM (gradH (x t))`. -/
theorem hasDerivAt_comp_of_hasFDerivAt_dotProductCLM {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ}
    (hx : HasDerivAt x v t)
    (hH : HasFDerivAt H (dotProductCLM (gradH (x t))) (x t)) :
    HasDerivAt (fun s ↦ H (x s)) (gradH (x t) ⬝ᵥ v) t :=
  hH.comp_hasDerivAt t hx

/-- Continuity on `s` of the pointwise dot product of two vector-valued functions continuous on
`s`. -/
theorem continuousOn_dotProduct {α : Type*} [TopologicalSpace α] {f g : α → n → ℝ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ f t ⬝ᵥ g t) s := by
  unfold dotProduct
  fun_prop (disch := assumption)

end CalculusHelpers

/-! ### 2. Nonlinear port-Hamiltonian systems and Willems' passivity -/

section NonlinearPH

variable {m n : Type*} [Fintype n]

/-- Vector field of a port-Hamiltonian system: `(J - R) *ᵥ gradH x + B *ᵥ u`. -/
def phVectorField [Fintype m] (J R : Matrix n n ℝ) (B : Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  (J - R) *ᵥ gradH x + B *ᵥ u

/-- Definitional expansion of `Dynamics.phVectorField`. -/
theorem phVectorField_def [Fintype m] (J R : Matrix n n ℝ) (B : Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    phVectorField J R B gradH x u = (J - R) *ᵥ gradH x + B *ᵥ u := by rfl

/-- Collocated power-conjugate output of a port-Hamiltonian system: `Bᵀ *ᵥ gradH x`. -/
def phOutput (B : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : m → ℝ := Bᵀ *ᵥ gradH x

/-- Definitional expansion of `Dynamics.phOutput`. -/
theorem phOutput_def (B : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    phOutput B gradH x = Bᵀ *ᵥ gradH x := by rfl

/-- Unbundled predicate for a finite-dimensional nonlinear port-Hamiltonian structure:
skew-symmetric interconnection `Jᵀ = -J`, positive semidefinite dissipation `R.PosSemidef`,
Hamiltonian `H` with gradient `gradH`, and nonnegativity `0 ≤ H x`. -/
def IsPortHamiltonian (J R : Matrix n n ℝ) (H : (n → ℝ) → ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) : Prop :=
  Jᵀ = -J ∧ R.PosSemidef ∧ (∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x) ∧ (∀ x, 0 ≤ H x)

@[simp, grind =] theorem isPortHamiltonian_iff {J R : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} :
    IsPortHamiltonian J R H gradH ↔
      Jᵀ = -J ∧ R.PosSemidef ∧ (∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x) ∧
        (∀ x, 0 ≤ H x) := Iff.rfl

/-- Predicate that a curve `x : ℝ → n → ℝ` solves the port-Hamiltonian ODE with input `u` on `s`. -/
def IsPortHamiltonianTrajectoryOn [Fintype m] (J R : Matrix n n ℝ) (B : Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (phVectorField J R B gradH (x t) (u t)) t

@[simp, grind =] theorem isPortHamiltonianTrajectoryOn_iff [Fintype m] {J R : Matrix n n ℝ}
    {B : Matrix n m ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {s : Set ℝ} :
    IsPortHamiltonianTrajectoryOn J R B gradH x u s ↔
      ∀ t ∈ s, HasDerivAt x (phVectorField J R B gradH (x t) (u t)) t := Iff.rfl

private lemma dotProduct_mulVec_skewSymm_eq_zero {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (v : n → ℝ) :
    v ⬝ᵥ J *ᵥ v = 0 := by
  have h1 : v ⬝ᵥ J *ᵥ v = -(v ⬝ᵥ J *ᵥ v) := by
    calc v ⬝ᵥ J *ᵥ v = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((-J) *ᵥ v) ⬝ᵥ v := by rw [hJ]
      _ = -(v ⬝ᵥ J *ᵥ v) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Pointwise power balance for a skew-symmetric interconnection matrix `J`:
`gradH x ⬝ᵥ phVectorField J R B gradH x u = phOutput B gradH x ⬝ᵥ u - gradH x ⬝ᵥ R *ᵥ gradH x`. -/
theorem dotProduct_gradH_phVectorField [Fintype m] {J R : Matrix n n ℝ} (hJ : Jᵀ = -J)
    (B : Matrix n m ℝ) (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    gradH x ⬝ᵥ phVectorField J R B gradH x u =
      phOutput B gradH x ⬝ᵥ u - gradH x ⬝ᵥ R *ᵥ gradH x := by
  rw [phVectorField_def, phOutput_def, sub_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_mulVec_skewSymm_eq_zero hJ, zero_sub]
  have hB : gradH x ⬝ᵥ B *ᵥ u = (Bᵀ *ᵥ gradH x) ⬝ᵥ u := by rw [dotProduct_mulVec, mulVec_transpose]
  rw [hB]; ring

/-- Time derivative of the Hamiltonian along a port-Hamiltonian trajectory equals the supply rate
minus the nonnegative dissipation rate. -/
theorem hasDerivAt_H_comp_phTrajectory [Fintype m] {J R : Matrix n n ℝ} {B : Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ}
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ H (x τ))
      (phOutput B gradH (x t) ⬝ᵥ u t - gradH (x t) ⬝ᵥ R *ᵥ gradH (x t)) t := by
  rw [← dotProduct_gradH_phVectorField hPH.1 B gradH (x t) (u t)]
  exact hasDerivAt_comp_of_hasFDerivAt_dotProductCLM (htraj t ht) (hPH.2.2.1 (x t))

/-- Exact integral energy-dissipation balance on `[t₀, t₁]`:
`H (x t₁) - H (x t₀) = ∫ t in t₀..t₁, y(t) ⬝ᵥ u(t) - ∫ t in t₀..t₁, ∇H(x(t)) ⬝ᵥ R ∇H(x(t))`. -/
theorem H_sub_H_eq_integral_supply_sub_dissipation [Fintype m] {J R : Matrix n n ℝ}
    {B : Matrix n m ℝ} {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u (Set.uIcc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ phOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ R *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) =
      (∫ t in t₀..t₁, phOutput B gradH (x t) ⬝ᵥ u t) -
        ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ R *ᵥ gradH (x t) := by
  rw [← integral_sub hsup hdiss]
  exact (integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_H_comp_phTrajectory hPH htraj ht) (hsup.sub hdiss)).symm

/-- **Willems' dissipation inequality (passivity)** for a nonlinear port-Hamiltonian system:
for `t₀ ≤ t₁`, `H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, y(t) ⬝ᵥ u(t)`. -/
theorem H_sub_H_le_integral_supply [Fintype m] {J R : Matrix n n ℝ} {B : Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ phOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ R *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, phOutput B gradH (x t) ⬝ᵥ u t := by
  have hbal := H_sub_H_eq_integral_supply_sub_dissipation hPH
    (by rwa [Set.uIcc_of_le ht]) hsup hdiss
  have hnonneg : 0 ≤ ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ R *ᵥ gradH (x t) :=
    integral_nonneg ht fun t _ ↦ by
      simpa only [star_trivial] using hPH.2.1.dotProduct_mulVec_nonneg (gradH (x t))
  linarith

/-- Willems' dissipation inequality with automatic integrability from continuity of `gradH ∘ x`
and `u` on `[t₀, t₁]`. -/
theorem H_sub_H_le_integral_supply_of_continuous [Fintype m] {J R : Matrix n n ℝ}
    {B : Matrix n m ℝ} {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hgrad : ContinuousOn (fun t ↦ gradH (x t)) (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, phOutput B gradH (x t) ⬝ᵥ u t := by
  have hy : ContinuousOn (fun t ↦ phOutput B gradH (x t)) (Set.Icc t₀ t₁) :=
    (mulVecCLM Bᵀ).continuous.comp_continuousOn hgrad
  have hRg : ContinuousOn (fun t ↦ R *ᵥ gradH (x t)) (Set.Icc t₀ t₁) :=
    (mulVecCLM R).continuous.comp_continuousOn hgrad
  exact H_sub_H_le_integral_supply ht hPH htraj
    ((continuousOn_dotProduct hy hu).intervalIntegrable_of_Icc ht)
    ((continuousOn_dotProduct hgrad hRg).intervalIntegrable_of_Icc ht)

/-- Available-storage lower bound: since `0 ≤ H (x t₁)`, the supplied energy on `[t₀, t₁]` is
bounded below by `-H (x t₀)`. -/
theorem neg_H_le_integral_supply [Fintype m] {J R : Matrix n n ℝ} {B : Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ phOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ R *ᵥ gradH (x t)) volume t₀ t₁) :
    -H (x t₀) ≤ ∫ t in t₀..t₁, phOutput B gradH (x t) ⬝ᵥ u t := by
  linarith [H_sub_H_le_integral_supply ht hPH htraj hsup hdiss, hPH.2.2.2 (x t₁)]

/-- Unforced Lyapunov monotonicity: along a zero-input trajectory on `[t₀, t₁]`,
`H (x t₁) ≤ H (x t₀)`. -/
theorem H_le_H_of_input_eq_zero [Fintype m] {J R : Matrix n n ℝ} {B : Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsPortHamiltonian J R H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hu : ∀ t ∈ Set.Icc t₀ t₁, u t = 0)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ R *ᵥ gradH (x t)) volume t₀ t₁) :
    H (x t₁) ≤ H (x t₀) := by
  have hsup0 : ∀ t ∈ Set.uIcc t₀ t₁, phOutput B gradH (x t) ⬝ᵥ u t = 0 := fun t ht' ↦ by
    rw [Set.uIcc_of_le ht] at ht'; rw [hu t ht', dotProduct_zero]
  have hsup : IntervalIntegrable (fun t ↦ phOutput B gradH (x t) ⬝ᵥ u t) volume t₀ t₁ :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht' ↦
      (hsup0 t (Set.uIoc_subset_uIcc ht')).symm
  have hint0 : ∫ t in t₀..t₁, phOutput B gradH (x t) ⬝ᵥ u t = 0 := by
    rw [integral_congr fun t ht' ↦ hsup0 t ht', intervalIntegral.integral_zero]
  linarith [H_sub_H_le_integral_supply ht hPH htraj hsup hdiss]

/-- Energy conservation for conservative (`R = 0`, `B = 0`) port-Hamiltonian trajectories:
`H (x t₁) = H (x t₀)`. -/
theorem H_eq_H_of_conservative [Fintype m] {J : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hPH : IsPortHamiltonian J 0 H gradH)
    (htraj : IsPortHamiltonianTrajectoryOn J 0 (0 : Matrix n m ℝ) gradH x u (Set.uIcc t₀ t₁)) :
    H (x t₁) = H (x t₀) := by
  have hsup0 : (fun t ↦ phOutput (0 : Matrix n m ℝ) gradH (x t) ⬝ᵥ u t) = fun _ ↦ 0 := by
    ext t; simp [phOutput_def]
  have hdiss0 : (fun t ↦ gradH (x t) ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ gradH (x t)) = fun _ ↦ 0 := by
    ext t; simp
  have hbal := H_sub_H_eq_integral_supply_sub_dissipation hPH htraj
    (by rw [hsup0]; exact intervalIntegrable_const)
    (by rw [hdiss0]; exact intervalIntegrable_const)
  rw [hsup0, hdiss0, intervalIntegral.integral_zero, sub_self] at hbal
  linarith

/-- Shifting the Hamiltonian by a constant `c` preserves `IsPortHamiltonian` provided
`∀ x, -c ≤ H x`. -/
theorem isPortHamiltonian_add_const_of_bddBelow {J R : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {c : ℝ}
    (hJ : Jᵀ = -J) (hR : R.PosSemidef)
    (hH : ∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x)
    (hbdd : ∀ x, -c ≤ H x) :
    IsPortHamiltonian J R (fun x ↦ H x + c) gradH :=
  ⟨hJ, hR, fun x ↦ by simpa only [add_zero] using (hH x).add_const c,
    fun x ↦ by linarith [hbdd x]⟩

/-- Any Hamiltonian bounded below admits a constant shift `c` making `(J, R, H + c, gradH)`
satisfy `IsPortHamiltonian`. -/
theorem exists_add_const_pos_of_bddBelow {J R : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)}
    (hJ : Jᵀ = -J) (hR : R.PosSemidef)
    (hH : ∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x)
    (hbdd : BddBelow (Set.range H)) :
    ∃ c : ℝ, IsPortHamiltonian J R (fun x ↦ H x + c) gradH := by
  obtain ⟨m₀, hm₀⟩ := hbdd
  exact ⟨-m₀, isPortHamiltonian_add_const_of_bddBelow hJ hR hH fun x ↦ by
    rw [neg_neg]; exact hm₀ ⟨x, rfl⟩⟩

end NonlinearPH

/-! ### 3. Power-conserving skew-symmetric interconnection and time-varying PH systems -/

section InterconnectionAndTimeVarying

private lemma sum_dotProduct_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (v₁ w₁ : n₁ → ℝ) (v₂ w₂ : n₂ → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ Sum.elim w₁ w₂ = v₁ ⬝ᵥ w₁ + v₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_diag {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {R₁ : Matrix n₁ n₁ ℝ} {R₂ : Matrix n₂ n₂ ℝ}
    (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) :
    (fromBlocks R₁ (0 : Matrix n₁ n₂ ℝ) (0 : Matrix n₂ n₁ ℝ) R₂).PosSemidef := by
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_zero, transpose_zero,
      show R₁ᵀ = R₁ by simpa [Matrix.IsHermitian] using hR₁.isHermitian,
      show R₂ᵀ = R₂ by simpa [Matrix.IsHermitian] using hR₂.isHermitian]
  · simp only [star_trivial]
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hx, fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add, sum_dotProduct_eq]
    exact add_nonneg
      (by simpa [star_trivial] using hR₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa [star_trivial] using hR₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

/-- Power-conserving skew-symmetric interconnection of two port-Hamiltonian systems via coupling
matrix `K : Matrix n₁ n₂ ℝ` yields a port-Hamiltonian system on `n₁ ⊕ n₂`. -/
theorem isPortHamiltonian_interconnect {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {J₁ R₁ : Matrix n₁ n₁ ℝ} {J₂ R₂ : Matrix n₂ n₂ ℝ}
    {H₁ : (n₁ → ℝ) → ℝ} {gradH₁ : (n₁ → ℝ) → (n₁ → ℝ)}
    {H₂ : (n₂ → ℝ) → ℝ} {gradH₂ : (n₂ → ℝ) → (n₂ → ℝ)}
    (K : Matrix n₁ n₂ ℝ)
    (h1 : IsPortHamiltonian J₁ R₁ H₁ gradH₁)
    (h2 : IsPortHamiltonian J₂ R₂ H₂ gradH₂) :
    IsPortHamiltonian
      (fromBlocks J₁ K (-Kᵀ) J₂)
      (fromBlocks R₁ 0 0 R₂)
      (fun x ↦ H₁ (x ∘ Sum.inl) + H₂ (x ∘ Sum.inr))
      (fun x ↦ Sum.elim (gradH₁ (x ∘ Sum.inl)) (gradH₂ (x ∘ Sum.inr))) := by
  refine ⟨?_, posSemidef_fromBlocks_diag h1.2.1 h2.2.1, fun x ↦ ?_,
    fun x ↦ add_nonneg (h1.2.2.2 _) (h2.2.2.2 _)⟩
  · rw [fromBlocks_transpose, fromBlocks_neg, h1.1, h2.1, transpose_neg, transpose_transpose,
      neg_neg]
  · let p₁ : (n₁ ⊕ n₂ → ℝ) →L[ℝ] (n₁ → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p₂ : (n₁ ⊕ n₂ → ℝ) →L[ℝ] (n₂ → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ z ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine (((h1.2.2.1 (x ∘ Sum.inl)).comp x p₁.hasFDerivAt).fun_add
      ((h2.2.2.1 (x ∘ Sum.inr)).comp x p₂.hasFDerivAt)).congr_fderiv ?_
    ext h
    have hh : h = Sum.elim (h ∘ Sum.inl) (h ∘ Sum.inr) := by ext (i | j) <;> rfl
    change gradH₁ (x ∘ Sum.inl) ⬝ᵥ (h ∘ Sum.inl) + gradH₂ (x ∘ Sum.inr) ⬝ᵥ (h ∘ Sum.inr) =
      Sum.elim (gradH₁ (x ∘ Sum.inl)) (gradH₂ (x ∘ Sum.inr)) ⬝ᵥ h
    conv_rhs => rw [hh, sum_dotProduct_eq]

/-- Zero net coupling power across a skew-symmetric interconnection block
`fromBlocks 0 K (-Kᵀ) 0`. -/
theorem interconnect_coupling_power_eq_zero {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (K : Matrix n₁ n₂ ℝ) (v₁ : n₁ → ℝ) (v₂ : n₂ → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ (fromBlocks (0 : Matrix n₁ n₁ ℝ) K (-Kᵀ) (0 : Matrix n₂ n₂ ℝ)) *ᵥ
      Sum.elim v₁ v₂ = 0 := by
  have hskew : (fromBlocks (0 : Matrix n₁ n₁ ℝ) K (-Kᵀ) (0 : Matrix n₂ n₂ ℝ))ᵀ =
      -(fromBlocks (0 : Matrix n₁ n₁ ℝ) K (-Kᵀ) (0 : Matrix n₂ n₂ ℝ)) := by
    rw [fromBlocks_transpose, fromBlocks_neg, transpose_zero, transpose_zero, neg_zero, neg_zero,
      transpose_neg, transpose_transpose, neg_neg]
  exact dotProduct_mulVec_skewSymm_eq_zero hskew (Sum.elim v₁ v₂)

/-- Predicate for a state-, input-, and time-varying port-Hamiltonian system. -/
def IsTimeVaryingPortHamiltonian {m n : Type*} [Fintype n]
    (J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ)
    (H : (n → ℝ) → ℝ) (gradH : (n → ℝ) → (n → ℝ)) : Prop :=
  (∀ x u t, (J x u t)ᵀ = -J x u t) ∧ (∀ x u t, (R x u t).PosSemidef) ∧
    (∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x) ∧ (∀ x, 0 ≤ H x)

@[simp, grind =] theorem isTimeVaryingPortHamiltonian_iff {m n : Type*} [Fintype n]
    {J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} :
    IsTimeVaryingPortHamiltonian J R H gradH ↔
      (∀ x u t, (J x u t)ᵀ = -J x u t) ∧ (∀ x u t, (R x u t).PosSemidef) ∧
        (∀ x, HasFDerivAt H (dotProductCLM (gradH x)) x) ∧ (∀ x, 0 ≤ H x) := Iff.rfl

/-- Trajectory predicate for a state/input/time-varying port-Hamiltonian system on `s`. -/
def IsTimeVaryingPHTrajectoryOn {m n : Type*} [Fintype m] [Fintype n]
    (J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ)
    (B : (n → ℝ) → (m → ℝ) → ℝ → Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (phVectorField (J (x t) (u t) t) (R (x t) (u t) t)
    (B (x t) (u t) t) gradH (x t) (u t)) t

@[simp, grind =] theorem isTimeVaryingPHTrajectoryOn_iff {m n : Type*} [Fintype m] [Fintype n]
    {J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    {B : (n → ℝ) → (m → ℝ) → ℝ → Matrix n m ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ} :
    IsTimeVaryingPHTrajectoryOn J R B gradH x u s ↔
      ∀ t ∈ s, HasDerivAt x (phVectorField (J (x t) (u t) t) (R (x t) (u t) t)
        (B (x t) (u t) t) gradH (x t) (u t)) t := Iff.rfl

/-- Pointwise power balance for a state/input/time-varying port-Hamiltonian system. -/
theorem timeVarying_dotProduct_gradH_phVectorField {m n : Type*} [Fintype m] [Fintype n]
    {J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    (hJ : ∀ x u t, (J x u t)ᵀ = -J x u t)
    (B : (n → ℝ) → (m → ℝ) → ℝ → Matrix n m ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) (t : ℝ) :
    gradH x ⬝ᵥ phVectorField (J x u t) (R x u t) (B x u t) gradH x u =
      phOutput (B x u t) gradH x ⬝ᵥ u - gradH x ⬝ᵥ (R x u t) *ᵥ gradH x :=
  dotProduct_gradH_phVectorField (hJ x u t) (B x u t) gradH x u

/-- Integral Willems dissipation inequality for state/input/time-varying port-Hamiltonian
systems on `[t₀, t₁]`. -/
theorem timeVarying_H_sub_H_le_integral_supply {m n : Type*} [Fintype m] [Fintype n]
    {J R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    {B : (n → ℝ) → (m → ℝ) → ℝ → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPH : IsTimeVaryingPortHamiltonian J R H gradH)
    (htraj : IsTimeVaryingPHTrajectoryOn J R B gradH x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ phOutput (B (x t) (u t) t) gradH (x t) ⬝ᵥ u t)
      volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ gradH (x t) ⬝ᵥ (R (x t) (u t) t) *ᵥ gradH (x t))
      volume t₀ t₁) :
    H (x t₁) - H (x t₀) ≤ ∫ t in t₀..t₁, phOutput (B (x t) (u t) t) gradH (x t) ⬝ᵥ u t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun τ ↦ H (x τ))
        (phOutput (B (x t) (u t) t) gradH (x t) ⬝ᵥ u t -
          gradH (x t) ⬝ᵥ (R (x t) (u t) t) *ᵥ gradH (x t)) t := fun t ht' ↦ by
    rw [Set.uIcc_of_le ht] at ht'
    rw [← timeVarying_dotProduct_gradH_phVectorField hPH.1 B gradH (x t) (u t) t]
    exact hasDerivAt_comp_of_hasFDerivAt_dotProductCLM (htraj t ht') (hPH.2.2.1 (x t))
  have hbal : H (x t₁) - H (x t₀) =
      (∫ t in t₀..t₁, phOutput (B (x t) (u t) t) gradH (x t) ⬝ᵥ u t) -
        ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ (R (x t) (u t) t) *ᵥ gradH (x t) := by
    rw [← integral_sub hsup hdiss]
    exact (integral_eq_sub_of_hasDerivAt hderiv (hsup.sub hdiss)).symm
  have hnonneg : 0 ≤ ∫ t in t₀..t₁, gradH (x t) ⬝ᵥ (R (x t) (u t) t) *ᵥ gradH (x t) :=
    integral_nonneg ht fun t _ ↦ by
      simpa only [star_trivial] using (hPH.2.1 (x t) (u t) t).dotProduct_mulVec_nonneg (gradH (x t))
  linarith

/-- Congruence reduction preserves skew-symmetry for state/input/time-varying `J`. -/
theorem timeVarying_congruence_skewSymm {m n r : Type*} [Fintype n] [Fintype r]
    {J : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    (hJ : ∀ x u t, (J x u t)ᵀ = -J x u t)
    (W : (r → ℝ) → (m → ℝ) → ℝ → Matrix n r ℝ) (V : Matrix n r ℝ) (x_r : r → ℝ) (u : m → ℝ)
    (t : ℝ) :
    ((W x_r u t)ᵀ * J (V *ᵥ x_r) u t * W x_r u t)ᵀ =
      -((W x_r u t)ᵀ * J (V *ᵥ x_r) u t * W x_r u t) := by
  simp only [transpose_mul, transpose_transpose, hJ, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- Congruence reduction preserves positive semidefiniteness for state/input/time-varying `R`. -/
theorem timeVarying_congruence_posSemidef {m n r : Type*} [Fintype n] [Fintype r]
    {R : (n → ℝ) → (m → ℝ) → ℝ → Matrix n n ℝ}
    (hR : ∀ x u t, (R x u t).PosSemidef)
    (W : (r → ℝ) → (m → ℝ) → ℝ → Matrix n r ℝ) (V : Matrix n r ℝ) (x_r : r → ℝ) (u : m → ℝ)
    (t : ℝ) :
    ((W x_r u t)ᵀ * R (V *ᵥ x_r) u t * W x_r u t).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hR (V *ᵥ x_r) u t).conjTranspose_mul_mul_same (W x_r u t)

end InterconnectionAndTimeVarying

/-! ### 4. Congruence structure-preserving model reduction -/

section CongruenceReduction

variable {n r : Type*} [Fintype n]

/-- Congruence preserves skew-symmetry: if `Jᵀ = -J`, then `(Wᵀ * J * W)ᵀ = -(Wᵀ * J * W)`. -/
theorem congruence_skewSymm {𝕜 : Type*} [CommRing 𝕜] {J : Matrix n n 𝕜} (hJ : Jᵀ = -J)
    (W : Matrix n r 𝕜) : (Wᵀ * J * W)ᵀ = -(Wᵀ * J * W) := by
  simp only [transpose_mul, transpose_transpose, hJ, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- Congruence preserves positive semidefiniteness: if `R.PosSemidef`, then
`(Wᵀ * R * W).PosSemidef`. -/
theorem congruence_posSemidef [Finite r] {R : Matrix n n ℝ} (hR : R.PosSemidef)
    (W : Matrix n r ℝ) : (Wᵀ * R * W).PosSemidef := by
  have := Fintype.ofFinite r
  simpa only [conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same W

/-- Congruence by a full-column-rank matrix preserves positive definiteness:
if `Q.PosDef` and `Function.Injective V.mulVec`, then `(Vᵀ * Q * V).PosDef`. -/
theorem congruence_posDef [Fintype r] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {V : Matrix n r ℝ}
    (hV : Function.Injective V.mulVec) : (Vᵀ * Q * V).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same hV

/-- Structure-preserving nonlinear port-Hamiltonian congruence reduction: for any matrices
`V, W : Matrix n r ℝ`, the reduced matrices `(Wᵀ * J * W, Wᵀ * R * W)` and reduced Hamiltonian
`z ↦ H (V *ᵥ z)` with gradient `z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)` form a port-Hamiltonian system. -/
theorem isPortHamiltonian_congruence [Fintype r] {J R : Matrix n n ℝ} {H : (n → ℝ) → ℝ}
    {gradH : (n → ℝ) → (n → ℝ)} (hPH : IsPortHamiltonian J R H gradH) (V W : Matrix n r ℝ) :
    IsPortHamiltonian (Wᵀ * J * W) (Wᵀ * R * W)
      (fun z ↦ H (V *ᵥ z)) (fun z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)) :=
  ⟨congruence_skewSymm hPH.1 W, congruence_posSemidef hPH.2.1 W,
    fun z ↦ hasFDerivAt_comp_mulVec V z (hPH.2.2.1 (V *ᵥ z)), fun z ↦ hPH.2.2.2 (V *ᵥ z)⟩

/-- Continuity of the reduced gradient `z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)` when `gradH` is continuous. -/
theorem continuous_reduced_gradH [Fintype r] {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Continuous gradH)
    (V : Matrix n r ℝ) : Continuous (fun z ↦ Vᵀ *ᵥ gradH (V *ᵥ z)) :=
  (mulVecCLM Vᵀ).continuous.comp (hgrad.comp (mulVecCLM V).continuous)

/-- Preservation of `C^k` smoothness (`ContDiff ℝ k`) under linear state reduction
`z ↦ H (V *ᵥ z)`. -/
theorem contDiff_reduced_H [Fintype r] {k : WithTop ℕ∞} {H : (n → ℝ) → ℝ} (hH : ContDiff ℝ k H)
    (V : Matrix n r ℝ) : ContDiff ℝ k (fun z ↦ H (V *ᵥ z)) :=
  hH.comp (mulVecCLM V).contDiff

end CongruenceReduction

/-! ### 5. Linear PH systems, MIMO tangential interpolation, and H2 mirror-image optimality -/

section LinearPH

/-- Unbundled predicate for a linear port-Hamiltonian system `(J, R, Q)`: skew-symmetric `J`,
positive semidefinite `R`, and positive definite energy matrix `Q`. -/
def IsLinearPortHamiltonian {n : Type*} (J R Q : Matrix n n ℝ) : Prop :=
  Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef

@[simp, grind =] theorem isLinearPortHamiltonian_iff {n : Type*} {J R Q : Matrix n n ℝ} :
    IsLinearPortHamiltonian J R Q ↔ Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef := Iff.rfl

/-- Every linear port-Hamiltonian system is a nonlinear port-Hamiltonian system with quadratic
Hamiltonian `H(x) = (1 / 2) * (x ⬝ᵥ Q *ᵥ x)` and gradient `Q *ᵥ x`. -/
theorem IsLinearPortHamiltonian.isPortHamiltonian {n : Type*} [Fintype n] {J R Q : Matrix n n ℝ}
    (hLPH : IsLinearPortHamiltonian J R Q) :
    IsPortHamiltonian J R (fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x)) (fun x ↦ Q *ᵥ x) := by
  have hQsym : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hLPH.2.2.isHermitian
  exact ⟨hLPH.1, hLPH.2.1, fun x ↦ hasFDerivAt_quadraticForm hQsym x, fun x ↦
    mul_nonneg (by norm_num)
      (by simpa only [star_trivial] using hLPH.2.2.posSemidef.dotProduct_mulVec_nonneg x)⟩

/-- Transfer function `G(s) = Bᵀ * Q * (s • I - (J - R) * Q)⁻¹ * B` of a linear port-Hamiltonian
system over any field `𝕜`. -/
noncomputable def phTransfer {m n 𝕜 : Type*} [Fintype n] [Field 𝕜] [DecidableEq n]
    (J R Q : Matrix n n 𝕜) (B : Matrix n m 𝕜) (s : 𝕜) : Matrix m m 𝕜 :=
  Bᵀ * Q * (s • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ * B

/-- Definitional expansion of `Dynamics.phTransfer`. -/
theorem phTransfer_def {m n 𝕜 : Type*} [Fintype n] [Field 𝕜] [DecidableEq n]
    (J R Q : Matrix n n 𝕜) (B : Matrix n m 𝕜) (s : 𝕜) :
    phTransfer J R Q B s = Bᵀ * Q * (s • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ * B := by rfl

/-- Resolvent factorization: for invertible `Q` and `s • Q⁻¹ - (J - R)`,
`(s • I - (J - R) * Q)⁻¹ = Q⁻¹ * (s • Q⁻¹ - (J - R))⁻¹`. -/
theorem resolvent_eq_inv_mul_pencil_inv {n 𝕜 : Type*} [Fintype n] [Field 𝕜] [DecidableEq n]
    {J R Q : Matrix n n 𝕜} (hQ : IsUnit Q) {s : 𝕜} (hpencil : IsUnit (s • Q⁻¹ - (J - R))) :
    (s • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ = Q⁻¹ * (s • Q⁻¹ - (J - R))⁻¹ := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hPdet : IsUnit (s • Q⁻¹ - (J - R)).det := (Matrix.isUnit_iff_isUnit_det _).mp hpencil
  refine Matrix.inv_eq_right_inv ?_
  calc (s • (1 : Matrix n n 𝕜) - (J - R) * Q) * (Q⁻¹ * (s • Q⁻¹ - (J - R))⁻¹)
      = ((s • (1 : Matrix n n 𝕜) - (J - R) * Q) * Q⁻¹) * (s • Q⁻¹ - (J - R))⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = (s • Q⁻¹ - (J - R)) * (s • Q⁻¹ - (J - R))⁻¹ := by
        rw [sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Q hQdet, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hPdet

/-- Equivalent symmetric-pencil representation of the port-Hamiltonian transfer function:
`phTransfer J R Q B s = Bᵀ * (s • Q⁻¹ - (J - R))⁻¹ * B`. -/
theorem phTransfer_eq_inv_pencil {m n 𝕜 : Type*} [Fintype n] [Field 𝕜] [DecidableEq n]
    {J R Q : Matrix n n 𝕜} (hQ : IsUnit Q) (B : Matrix n m 𝕜) {s : 𝕜}
    (hpencil : IsUnit (s • Q⁻¹ - (J - R))) :
    phTransfer J R Q B s = Bᵀ * (s • Q⁻¹ - (J - R))⁻¹ * B := by
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [phTransfer_def, resolvent_eq_inv_mul_pencil_inv hQ hpencil]
  calc Bᵀ * Q * (Q⁻¹ * (s • Q⁻¹ - (J - R))⁻¹) * B
      = Bᵀ * (Q * Q⁻¹) * (s • Q⁻¹ - (J - R))⁻¹ * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * (s • Q⁻¹ - (J - R))⁻¹ * B := by rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.mul_one]

/-- **General MIMO tangential interpolation theorem (Gugercin--Polyuga--Beattie--van der Schaft
2012)**: for symmetric `Q` and invertible `Q_r = Vᵀ * Q * V`, setting `W = Q * V * Q_r⁻¹`, if the
resolvent vector `(s • I - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ b)` lies in the column span of `V` and both
full and reduced pencils are invertible, then the reduced port-Hamiltonian system interpolates
`G(s)` along the tangential direction `b`. -/
theorem phTransfer_tangential_interpolation_general {m n r 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Field 𝕜] [DecidableEq n] [DecidableEq r]
    {J R Q : Matrix n n 𝕜} (hQsym : Qᵀ = Q) (B : Matrix n m 𝕜) (V : Matrix n r 𝕜)
    (hQr : IsUnit (Vᵀ * Q * V)) {s : 𝕜} (b : m → 𝕜)
    (hfull : IsUnit (s • (1 : Matrix n n 𝕜) - (J - R) * Q))
    (hred : IsUnit (s • (1 : Matrix r r 𝕜) -
      ((Q * V * (Vᵀ * Q * V)⁻¹)ᵀ * J * (Q * V * (Vᵀ * Q * V)⁻¹) -
        (Q * V * (Vᵀ * Q * V)⁻¹)ᵀ * R * (Q * V * (Vᵀ * Q * V)⁻¹)) * (Vᵀ * Q * V)))
    (hrange : ∃ c : r → 𝕜, V *ᵥ c = (s • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ b)) :
    let Qr := Vᵀ * Q * V
    let W := Q * V * Qr⁻¹
    phTransfer (Wᵀ * J * W) (Wᵀ * R * W) Qr (Wᵀ * B) s *ᵥ b = phTransfer J R Q B s *ᵥ b := by
  dsimp only
  set Qr : Matrix r r 𝕜 := Vᵀ * Q * V
  set W : Matrix n r 𝕜 := Q * V * Qr⁻¹
  set A : Matrix n n 𝕜 := s • (1 : Matrix n n 𝕜) - (J - R) * Q
  set Ar : Matrix r r 𝕜 := s • (1 : Matrix r r 𝕜) - (Wᵀ * J * W - Wᵀ * R * W) * Qr
  have hQrdet : IsUnit Qr.det := (Matrix.isUnit_iff_isUnit_det Qr).mp hQr
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hfull
  have hArdet : IsUnit Ar.det := (Matrix.isUnit_iff_isUnit_det Ar).mp hred
  have hQrsym : Qrᵀ = Qr := by
    simp only [Qr, transpose_mul, transpose_transpose, hQsym, Matrix.mul_assoc]
  have hWV : Wᵀ * V = 1 := by
    have h1 : Wᵀ = Qr⁻¹ * (Vᵀ * Q) := by
      simp only [W, transpose_mul, hQsym, transpose_nonsing_inv, hQrsym, Matrix.mul_assoc]
    calc Wᵀ * V = Qr⁻¹ * (Vᵀ * Q * V) := by rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul Qr hQrdet
  have hWQr : W * Qr = Q * V := by
    simp only [W, Matrix.mul_assoc, Matrix.nonsing_inv_mul Qr hQrdet, Matrix.mul_one]
  have hAr_eq : Ar = Wᵀ * A * V := by
    have h1 : Wᵀ * J * W - Wᵀ * R * W = Wᵀ * (J - R) * W := by rw [Matrix.mul_sub, Matrix.sub_mul]
    calc Ar = s • (1 : Matrix r r 𝕜) - (Wᵀ * (J - R) * W) * Qr := by rw [← h1]
      _ = s • (Wᵀ * V) - Wᵀ * ((J - R) * Q) * V := by
          rw [hWV, Matrix.mul_assoc (Wᵀ * (J - R)) W Qr, hWQr]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * A * V := by
          simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
  obtain ⟨c, hc⟩ := hrange
  have hAVc : A *ᵥ (V *ᵥ c) = B *ᵥ b := by
    rw [hc, mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, one_mulVec]
  have hArc : Ar *ᵥ c = (Wᵀ * B) *ᵥ b := by
    rw [hAr_eq, ← mulVec_mulVec, ← mulVec_mulVec, hAVc, mulVec_mulVec]
  have hc_eq : c = Ar⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b) := by
    rw [← hArc, mulVec_mulVec, Matrix.nonsing_inv_mul Ar hArdet, one_mulVec]
  have hQWc : (Wᵀ * B)ᵀ * Qr = Bᵀ * Q * V := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hWQr, Matrix.mul_assoc]
  rw [phTransfer_def, phTransfer_def]
  calc ((Wᵀ * B)ᵀ * Qr * Ar⁻¹ * (Wᵀ * B)) *ᵥ b
      = ((Wᵀ * B)ᵀ * Qr) *ᵥ (Ar⁻¹ *ᵥ ((Wᵀ * B) *ᵥ b)) := by
        simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = (Bᵀ * Q * V) *ᵥ c := by rw [hQWc, ← hc_eq]
    _ = (Bᵀ * Q) *ᵥ (V *ᵥ c) := by rw [mulVec_mulVec]
    _ = (Bᵀ * Q * A⁻¹ * B) *ᵥ b := by rw [hc]; simp only [Matrix.mul_assoc, mulVec_mulVec]

/-- **MIMO tangential interpolation theorem for $Q$-orthonormal bases (`Vᵀ * Q * V = 1`)**:
with `W = Q * V`, the reduced system `(Wᵀ * J * W, Wᵀ * R * W, 1, Wᵀ * B)` interpolates `G(s) b`
whenever `(s • I - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ b)` lies in `range V`. -/
theorem phTransfer_tangential_interpolation {m n r 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Field 𝕜] [DecidableEq n] [DecidableEq r]
    {J R Q : Matrix n n 𝕜} (hQsym : Qᵀ = Q) (B : Matrix n m 𝕜) (V : Matrix n r 𝕜)
    (hVorth : Vᵀ * Q * V = 1) {s : 𝕜} (b : m → 𝕜)
    (hfull : IsUnit (s • (1 : Matrix n n 𝕜) - (J - R) * Q))
    (hred : IsUnit (s • (1 : Matrix r r 𝕜) -
      ((Q * V)ᵀ * J * (Q * V) - (Q * V)ᵀ * R * (Q * V))))
    (hrange : ∃ c : r → 𝕜, V *ᵥ c = (s • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ b)) :
    let W := Q * V
    phTransfer (Wᵀ * J * W) (Wᵀ * R * W) (1 : Matrix r r 𝕜) (Wᵀ * B) s *ᵥ b =
      phTransfer J R Q B s *ᵥ b := by
  have hQr : IsUnit (Vᵀ * Q * V) := by rw [hVorth]; exact isUnit_one
  have hgen := phTransfer_tangential_interpolation_general hQsym B V hQr b hfull
    (by simpa only [hVorth, inv_one, Matrix.mul_one] using hred) hrange
  simpa only [hVorth, inv_one, Matrix.mul_one] using hgen

/-- **Cholesky $Q$-orthonormalization for real linear port-Hamiltonian model reduction**:
given a linear PH system `(J, R, Q)` and a full-column-rank matrix `Vtilde : Matrix n r ℝ`,
letting `G = Vtildeᵀ * Q * Vtilde` (`hG : G.PosDef`), `R_chol = hG.choleskyUpper`,
`V = Vtilde * R_chol⁻¹`, and `W = Q * V`, we obtain $Q$-orthonormality, biorthogonality
`Matrix.IsBiorthogonalPair V W`, range invariance, reduced linear PH structure, and exact
tangential interpolation. -/
theorem phTransfer_cholesky_orthonormalization {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq n] [LinearOrder r]
    {J R Q : Matrix n n ℝ} (hLPH : IsLinearPortHamiltonian J R Q)
    (B : Matrix n m ℝ) (Vtilde : Matrix n r ℝ) (hVtilde : Function.Injective Vtilde.mulVec) :
    let hG : (Vtildeᵀ * Q * Vtilde).PosDef :=
      congruence_posDef (isLinearPortHamiltonian_iff.mp hLPH).2.2 hVtilde
    let R_chol := hG.choleskyUpper
    let V := Vtilde * R_chol⁻¹
    let W := Q * V
    Vᵀ * Q * V = 1 ∧
      Matrix.IsBiorthogonalPair V W ∧
      LinearMap.range V.mulVecLin = LinearMap.range Vtilde.mulVecLin ∧
      IsLinearPortHamiltonian (Wᵀ * J * W) (Wᵀ * R * W) (1 : Matrix r r ℝ) ∧
      ∀ (s : ℝ) (b : m → ℝ),
        IsUnit (s • (1 : Matrix n n ℝ) - (J - R) * Q) →
        IsUnit (s • (1 : Matrix r r ℝ) - (Wᵀ * J * W - Wᵀ * R * W)) →
        (∃ c : r → ℝ, Vtilde *ᵥ c = (s • (1 : Matrix n n ℝ) - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ b)) →
        phTransfer (Wᵀ * J * W) (Wᵀ * R * W) (1 : Matrix r r ℝ) (Wᵀ * B) s *ᵥ b =
          phTransfer J R Q B s *ᵥ b := by
  dsimp only
  let hG : (Vtildeᵀ * Q * Vtilde).PosDef :=
    congruence_posDef (isLinearPortHamiltonian_iff.mp hLPH).2.2 hVtilde
  let R_chol : Matrix r r ℝ := hG.choleskyUpper
  let V : Matrix n r ℝ := Vtilde * R_chol⁻¹
  let W : Matrix n r ℝ := Q * V
  have hRdet : IsUnit R_chol.det := (Matrix.isUnit_iff_isUnit_det R_chol).mp hG.isUnit_choleskyUpper
  have hRTdet : IsUnit R_cholᵀ.det := by rw [det_transpose]; exact hRdet
  have hgram : R_cholᵀ * R_chol = Vtildeᵀ * Q * Vtilde := hG.transpose_choleskyUpper_mul_self
  have hVorth : Vᵀ * Q * V = 1 := by
    calc Vᵀ * Q * V
        = (R_chol⁻¹)ᵀ * (Vtildeᵀ * Q * Vtilde) * R_chol⁻¹ := by
          simp only [V, transpose_mul, Matrix.mul_assoc]
      _ = ((R_cholᵀ)⁻¹ * R_cholᵀ) * (R_chol * R_chol⁻¹) := by
          rw [← hgram, ← transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul R_cholᵀ hRTdet, Matrix.mul_nonsing_inv R_chol hRdet,
            Matrix.one_mul]
  have hQsym : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hLPH.2.2.isHermitian
  have hbio : Matrix.IsBiorthogonalPair V W := by
    rw [Matrix.isBiorthogonalPair_iff, conjTranspose_eq_transpose_of_trivial]
    simpa only [W, transpose_mul, hQsym, Matrix.mul_assoc] using hVorth
  have hrange_eq : LinearMap.range V.mulVecLin = LinearMap.range Vtilde.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨R_chol⁻¹ *ᵥ c, by simpa only [V, mulVec_mulVec] using hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨R_chol *ᵥ c, by
        simpa only [V, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul R_chol hRdet,
          Matrix.mul_one] using hc⟩⟩
  refine ⟨hVorth, hbio, hrange_eq,
    ⟨congruence_skewSymm hLPH.1 W, congruence_posSemidef hLPH.2.1 W, Matrix.PosDef.one⟩,
    fun s b hfull hred ⟨c, hc⟩ ↦
      phTransfer_tangential_interpolation hQsym B V hVorth b hfull hred
        ⟨R_chol *ᵥ c, by
          simpa only [V, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul R_chol hRdet,
            Matrix.mul_one] using hc⟩⟩

/-- **$\mathcal{H}_2$ mirror-image tangential interpolation optimality condition**:
at the reflected poles `-lam i` with right tangential directions `B_rᵀ *ᵥ z i`, the reduced
transfer function matches the full transfer function along each direction. -/
def SatisfiesH2MirrorInterpolation {m n r 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype r]
    [Field 𝕜] [DecidableEq n] [DecidableEq r]
    (J R Q : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (J_r R_r Q_r : Matrix r r 𝕜) (B_r : Matrix r m 𝕜) (lam : r → 𝕜) (z : r → r → 𝕜) : Prop :=
  ∀ i : r,
    phTransfer J_r R_r Q_r B_r (-lam i) *ᵥ (B_rᵀ *ᵥ z i) =
      phTransfer J R Q B (-lam i) *ᵥ (B_rᵀ *ᵥ z i)

@[simp, grind =] theorem satisfiesH2MirrorInterpolation_iff {m n r 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Field 𝕜] [DecidableEq n] [DecidableEq r]
    {J R Q : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    {J_r R_r Q_r : Matrix r r 𝕜} {B_r : Matrix r m 𝕜} {lam : r → 𝕜} {z : r → r → 𝕜} :
    SatisfiesH2MirrorInterpolation J R Q B J_r R_r Q_r B_r lam z ↔
      ∀ i : r,
        phTransfer J_r R_r Q_r B_r (-lam i) *ᵥ (B_rᵀ *ᵥ z i) =
          phTransfer J R Q B (-lam i) *ᵥ (B_rᵀ *ᵥ z i) :=
  Iff.rfl

/-- Sufficiency of the Krylov range condition for the $\mathcal{H}_2$ mirror-image optimality
interpolation conditions: if each mirrored resolvent vector
`((-lam i) • I - (J - R) * Q)⁻¹ *ᵥ (B *ᵥ ((Wᵀ * B)ᵀ *ᵥ z i))` lies in `range V`, then the
$Q$-orthonormal reduced port-Hamiltonian system satisfies `SatisfiesH2MirrorInterpolation`. -/
theorem satisfiesH2MirrorInterpolation_of_krylov_range {m n r 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Field 𝕜] [DecidableEq n] [DecidableEq r]
    {J R Q : Matrix n n 𝕜} (hQsym : Qᵀ = Q)
    (B : Matrix n m 𝕜) (V : Matrix n r 𝕜) (hVorth : Vᵀ * Q * V = 1)
    (lam : r → 𝕜) (z : r → r → 𝕜)
    (hfull : ∀ i : r, IsUnit ((-lam i) • (1 : Matrix n n 𝕜) - (J - R) * Q))
    (hred : ∀ i : r, IsUnit ((-lam i) • (1 : Matrix r r 𝕜) -
      ((Q * V)ᵀ * J * (Q * V) - (Q * V)ᵀ * R * (Q * V))))
    (hkrylov : ∀ i : r, ∃ c : r → 𝕜,
      V *ᵥ c = ((-lam i) • (1 : Matrix n n 𝕜) - (J - R) * Q)⁻¹ *ᵥ
        (B *ᵥ (((Q * V)ᵀ * B)ᵀ *ᵥ z i))) :
    let W := Q * V
    SatisfiesH2MirrorInterpolation J R Q B
      (Wᵀ * J * W) (Wᵀ * R * W) (1 : Matrix r r 𝕜) (Wᵀ * B) lam z := by
  dsimp only
  intro i
  exact phTransfer_tangential_interpolation hQsym B V hVorth (((Q * V)ᵀ * B)ᵀ *ᵥ z i)
    (hfull i) (hred i) (hkrylov i)

end LinearPH

/-! ### 6. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Explicit `Fin 2` non-vacuity witness for linear and nonlinear port-Hamiltonian systems,
congruence reduction to `Fin 1`, and exact tangential interpolation at `s = 1`. -/
theorem portHamiltonian_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) / Real.sqrt 5 else -(1 : ℝ) / Real.sqrt 5
    IsLinearPortHamiltonian J R Q ∧
      IsPortHamiltonian J R (fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x)) (fun x ↦ Q *ᵥ x) ∧
      Vᵀ * Q * V = 1 ∧
      IsLinearPortHamiltonian (Vᵀ * J * V) (Vᵀ * R * V) (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      phTransfer (Vᵀ * J * V) (Vᵀ * R * V) (1 : Matrix (Fin 1) (Fin 1) ℝ) (Vᵀ * B) (1 : ℝ) *ᵥ
        (![1] : Fin 1 → ℝ) =
      phTransfer J R Q B (1 : ℝ) *ᵥ (![1] : Fin 1 → ℝ) := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) / Real.sqrt 5 else -(1 : ℝ) / Real.sqrt 5
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hR : R.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLPH : IsLinearPortHamiltonian J R Q := ⟨hJ, hR, Matrix.PosDef.one⟩
  have hVorth : Vᵀ * Q * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Q, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      Matrix.one_apply_eq, V, Matrix.of_apply, ↓reduceIte, h10]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]; nlinarith [hsq]
  have hA : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (J - R) * Q =
      Matrix.of fun i j ↦ if i = j then 2 else if i = 0 ∧ j = 1 then -1 else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, R, Q] <;> norm_num
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 5 : ℝ) else if i = 0 ∧ j = 1 then 1 / 5 else -1 / 5
  have hAinv_mul : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (J - R) * Q) * Ainv = 1 := by
    rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ainv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAunit : IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (J - R) * Q) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr <| isUnit_iff_exists_inv.mpr <|
      ⟨Ainv.det, by rw [← det_mul, hAinv_mul, det_one]⟩
  have hAinv : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (J - R) * Q)⁻¹ = Ainv :=
    Matrix.inv_eq_right_inv hAinv_mul
  have hred_unit :
      IsUnit ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (Vᵀ * J * V - Vᵀ * R * V)) := by
    have hR1 : R = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R]
    have hVJV : Vᵀ * J * V = 0 := by
      have hs := congruence_skewSymm hJ V
      ext i j; fin_cases i; fin_cases j
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hs
      simp only [transpose_apply, Matrix.neg_apply] at h00
      change (Vᵀ * J * V) 0 0 = 0; linarith
    have hred_eq : (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (Vᵀ * J * V - Vᵀ * R * V) =
        Matrix.of fun _ _ ↦ (2 : ℝ) := by
      rw [hVJV, show Vᵀ * R * V = 1 by simpa only [hR1, Q] using hVorth]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hred_eq, Matrix.isUnit_iff_isUnit_det]; simp
  have hrange : ∃ c : Fin 1 → ℝ,
      V *ᵥ c = ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (J - R) * Q)⁻¹ *ᵥ
        (B *ᵥ (![1] : Fin 1 → ℝ)) := by
    refine ⟨![Real.sqrt 5 / 5], ?_⟩
    rw [hAinv]; ext i
    have hne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases i <;> simp [V, B, Ainv, mulVec, dotProduct] <;> field_simp [hne]
  have hinterp := phTransfer_tangential_interpolation (Q := Q) transpose_one B V hVorth
    (![1] : Fin 1 → ℝ) hAunit
    (by simpa only [Q, Matrix.one_mul] using hred_unit) hrange
  refine ⟨hLPH, hLPH.isPortHamiltonian, hVorth,
    ⟨congruence_skewSymm hJ V, congruence_posSemidef hR V, Matrix.PosDef.one⟩, ?_⟩
  simpa only [Q, Matrix.one_mul] using hinterp

/-- Negative sharpness witness on `Fin 2`: a non-skew matrix `J = 1` violates
`IsPortHamiltonian` even when `R = 0` and `H(x) = (1 / 2) * (x ⬝ᵥ x)`. -/
theorem not_isPortHamiltonian_witness_fin_two :
    ¬ IsPortHamiltonian (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))
      (fun x ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h.1
  norm_num at h00

/-- Negative `Fin 2` witness: `Q = diagonal ![1, -1]` violates `IsLinearPortHamiltonian`. -/
theorem not_isLinearPortHamiltonian_witness_fin_two :
    ¬ IsLinearPortHamiltonian (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (diagonal ![1, -1]) := by
  intro h
  have hpos := h.2.2.dotProduct_mulVec_pos (x := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
  norm_num [dotProduct, mulVec, diagonal, Fin.sum_univ_two] at hpos

/-- Positive `Fin 2` → `Fin 1` witness for `SatisfiesH2MirrorInterpolation` at `s = 1`. -/
theorem satisfiesH2MirrorInterpolation_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    SatisfiesH2MirrorInterpolation (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 B
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 ![-1] (fun _ ↦ ![1]) := by
  dsimp only; intro i; fin_cases i
  have h2 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (0 - 1) * 1)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  have h1 : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (0 - 1) * 1)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp; norm_num)
  simp only [phTransfer_def, Fin.isValue, Matrix.cons_val_fin_one, neg_neg, h1, h2]
  ext j; fin_cases j; simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Negative `Fin 2` → `Fin 1` witness refuting `SatisfiesH2MirrorInterpolation` at `s = 1`. -/
theorem not_satisfiesH2MirrorInterpolation_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    ¬ SatisfiesH2MirrorInterpolation (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 B
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 ![-1] (fun _ ↦ ![1]) := by
  dsimp only; intro h
  have h0 := congrArg (fun v : Fin 1 → ℝ ↦ v 0) (h 0)
  have h2 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (0 - 1) * 1)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  simp only [phTransfer_def, Fin.isValue, Matrix.cons_val_fin_one, neg_neg, h2] at h0
  norm_num [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] at h0

end Witnesses

end Dynamics
