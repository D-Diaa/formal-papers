module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Kalman–Bucy Homotopy and Riccati–Lyapunov Equations

Continuous-time Bayesian linear-Gaussian homotopy flows, precision-interpolated Langevin /
Ornstein–Uhlenbeck moment dynamics, and coupled Riccati–Lyapunov equations over $\mathbb{R}$:
matrix inverse calculus and Riccati precision linearization; `kalmanBucyGain`, `kalmanBucyCov`,
and `kalmanBucyMean` bridging $(m_0, \Sigma_0)$ at $\tau = 0$ to `kalmanFilterGain` and
`kalmanMeasUpdateCov` at $\tau = 1$ with Woodbury identities and exact ODEs; `langevinPrecision`,
`langevinCov`, and `langevinMean` with Riccati/drift ODEs and $\tau \to +\infty$ convergence;
`matrixIntervalIntegral`, $(\Sigma_s^{-1} P_s \Sigma_s^{-1})' = R_s$, Loewner bounds
$0 \preceq P_\tau \preceq \tau\,\Sigma_\tau M \Sigma_\tau$, and non-diagonal `Fin 2` witnesses.

## Main declarations
`continuousAt_matrix_nonsing_inv`, `differentiableAt_matrix_nonsing_inv`,
`hasDerivAt_matrix_nonsing_inv`, `hasDerivAt_nonsing_inv_of_riccati`, `kalmanBucyGain`,
`kalmanBucyCov`, `kalmanBucyMean`, `kalmanBucyGain_one`, `kalmanBucyCov_one`,
`kalmanBucyCov_eq_inv_precision`, `posDef_kalmanBucyCov`, `hasDerivAt_kalmanBucyCov`,
`hasDerivAt_kalmanBucyMean`, `langevinPrecision`, `langevinCov`, `langevinMean`,
`posDef_langevinCov`, `hasDerivAt_langevinCov`, `hasDerivAt_langevinMean`,
`tendsto_langevinCov_atTop`, `tendsto_langevinMean_atTop`, `matrixIntervalIntegral`,
`posSemidef_matrixIntervalIntegral`, `hasDerivAt_inv_mul_mul_inv_of_riccati_lyapunov`,
`coupled_lyapunov_eq_mul_matrixIntervalIntegral`, `coupled_lyapunov_eq_smul_of_const_forcing`,
`posDef_coupled_lyapunov_one_sub_half_smul`, `coupled_lyapunov_loewner_bounds`,
`planarCoupledCovFinTwo`, `exists_kalmanBucy_and_coupled_lyapunov_fin_two`.
-/

@[expose] public section
open Filter MeasureTheory Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Matrix Inverse Differentiation and Riccati Precision Flow -/
section PrivateHelpers
private lemma continuous_finset_sum_real {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod_real {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∏ a ∈ s, f a x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_real {α β : Type*} (s : Finset α) {f : α → β → ℝ} {l : Filter β}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, g a)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_matrix_det_real {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous fun M : Matrix ι ι ℝ ↦ M.det := by
  simp_rw [Matrix.det_apply']
  exact continuous_finset_sum_real Finset.univ fun σ _ ↦ continuous_const.mul
    (continuous_finset_prod_real Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply (σ i)))

private lemma continuous_matrix_adjugate_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Continuous fun M : Matrix ι ι ℝ ↦ M.adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_matrix_det_real.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, continuous_const]
  · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)

private lemma differentiableAt_finset_prod_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {τ : ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) τ) : DifferentiableAt ℝ (fun t ↦ ∏ a ∈ s, f a t) τ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma differentiableAt_matrix_det_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {τ : ℝ} (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) τ) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) τ := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
    (differentiableAt_finset_prod_real Finset.univ fun i _ ↦ hA (σ i) i) _

private lemma differentiableAt_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {τ : ℝ} (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) τ)
    (hUnit : IsUnit (A τ)) (i j : ι) : DifferentiableAt ℝ (fun s ↦ (A s)⁻¹ i j) τ := by
  have hdet0 : (A τ).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hadj : DifferentiableAt ℝ (fun s ↦ (A s).adjugate i j) τ := by
    simp_rw [Matrix.adjugate_apply]; refine differentiableAt_matrix_det_real fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hr]; exact hA r c
  have hfn : (fun s ↦ (A s)⁻¹ i j) = fun s ↦ ((A s).det)⁻¹ * (A s).adjugate i j := by
    ext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]; exact ((differentiableAt_matrix_det_real hA).inv hdet0).mul hadj

private lemma hasDerivAt_matrix_mul_entry {α β γ : Type*} [Fintype β] {M : ℝ → Matrix α β ℝ}
    {M' : Matrix α β ℝ} {N : ℝ → Matrix β γ ℝ} {N' : Matrix β γ ℝ} {τ : ℝ}
    (hM : ∀ i k, HasDerivAt (fun s ↦ M s i k) (M' i k) τ)
    (hN : ∀ k j, HasDerivAt (fun s ↦ N s k j) (N' k j) τ) (i : α) (j : γ) :
    HasDerivAt (fun s ↦ (M s * N s) i j) ((M' * N τ + M τ * N') i j) τ := by
  simp_rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM i k).mul (hN k j)

private lemma hasDerivAt_matrix_mulVec_entry {α β : Type*} [Fintype β] {M : ℝ → Matrix α β ℝ}
    {M' : Matrix α β ℝ} {v : ℝ → β → ℝ} {v' : β → ℝ} {τ : ℝ}
    (hM : ∀ i k, HasDerivAt (fun s ↦ M s i k) (M' i k) τ)
    (hv : ∀ k, HasDerivAt (fun s ↦ v s k) (v' k) τ) (i : α) :
    HasDerivAt (fun s ↦ (M s *ᵥ v s) i) ((M' *ᵥ v τ + M τ *ᵥ v') i) τ := by
  simp_rw [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM i k).mul (hv k)

private lemma hasDerivAt_matrix_iff {α β : Type*} [Finite β] {M : ℝ → Matrix α β ℝ}
    {M' : Matrix α β ℝ} {τ : ℝ} :
    HasDerivAt M M' τ ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) τ := by
  cases nonempty_fintype β
  exact ⟨fun h i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j,
    fun h ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j⟩

private lemma hasDerivAt_exp_neg_real (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-τ) * -1) τ :=
    ((hasDerivAt_id' τ).neg).exp
  rwa [mul_neg_one] at h

private lemma intervalIntegrable_finset_sum_real {α : Type*} (u : Finset α) {g : α → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ x ∈ u, IntervalIntegrable (g x) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ x ∈ u, g x s) volume a b := by
  classical induction u using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x u hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hg x (by simp)).add (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
end PrivateHelpers

section MatrixInverseCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Continuity of the nonsingular matrix inverse map `M ↦ M⁻¹` at any invertible matrix `M₀`. -/
theorem continuousAt_matrix_nonsing_inv {M₀ : Matrix ι ι ℝ} (hUnit : IsUnit M₀) :
    ContinuousAt (fun M : Matrix ι ι ℝ ↦ M⁻¹) M₀ := by
  have hdet0 : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp hUnit)
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  have hfn : (fun M : Matrix ι ι ℝ ↦ M⁻¹ i j) = fun M ↦ (M.det)⁻¹ * M.adjugate i j := by
    ext M; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]; exact ((continuous_matrix_det_real.continuousAt).inv₀ hdet0).mul
    (continuous_matrix_adjugate_entry i j).continuousAt

/-- Differentiability of `s ↦ (A s)⁻¹` at `τ` when `A` is differentiable and `IsUnit (A τ)`. -/
theorem differentiableAt_matrix_nonsing_inv {A : ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : DifferentiableAt ℝ A τ) (hUnit : IsUnit (A τ)) : DifferentiableAt ℝ (fun s ↦ (A s)⁻¹) τ :=
  differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ differentiableAt_matrix_inv_entry
    (fun r c ↦ differentiableAt_pi.mp (differentiableAt_pi.mp hA r) c) hUnit i j

/-- Derivative `(A⁻¹)'(τ) = -(A τ)⁻¹ * A' * (A τ)⁻¹` when `IsUnit (A τ)`. -/
theorem hasDerivAt_matrix_nonsing_inv {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {τ : ℝ}
    (hA : HasDerivAt A A' τ) (hUnit : IsUnit (A τ)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A τ)⁻¹ * A' * (A τ)⁻¹) τ := by
  have hAe := hasDerivAt_matrix_iff.mp hA
  have hAij : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) τ := fun i j ↦ (hAe i j).differentiableAt
  let D : Matrix ι ι ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ (A s)⁻¹ i j) τ
  have hDe : ∀ i j, HasDerivAt (fun s ↦ (A s)⁻¹ i j) (D i j) τ :=
    fun i j ↦ (differentiableAt_matrix_inv_entry hAij hUnit i j).hasDerivAt
  have hdet : IsUnit (A τ).det := (Matrix.isUnit_iff_isUnit_det (A τ)).mp hUnit
  have hdet_ev : ∀ᶠ s in 𝓝 τ, (A s).det ≠ 0 :=
    (differentiableAt_matrix_det_real hAij).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hdet)
  have hmul0 : A' * (A τ)⁻¹ + A τ * D = 0 := by
    ext r c
    have hev : (fun s ↦ (A s * (A s)⁻¹) r c) =ᶠ[𝓝 τ] fun _ ↦ (1 : Matrix ι ι ℝ) r c := by
      filter_upwards [hdet_ev] with s hs; rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)]
    exact (hasDerivAt_matrix_mul_entry hAe hDe r c).unique
      ((hasDerivAt_const τ ((1 : Matrix ι ι ℝ) r c)).congr_of_eventuallyEq hev)
  have hDeq : D = -(A τ)⁻¹ * A' * (A τ)⁻¹ := by
    rw [← Matrix.nonsing_inv_mul_cancel_left (A τ) D hdet, eq_neg_of_add_eq_zero_right hmul0]
    simp [Matrix.mul_assoc]
  rw [← hDeq]; exact hasDerivAt_matrix_iff.mpr hDe

/-- Precision-flow linearization `((S s)⁻¹)' = H` along `S' = -S τ * H * S τ`. -/
theorem hasDerivAt_nonsing_inv_of_riccati {S : ℝ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ} {τ : ℝ}
    (hUnit : IsUnit (S τ)) (hS : HasDerivAt S (-S τ * H * S τ) τ) :
    HasDerivAt (fun s ↦ (S s)⁻¹) H τ := by
  have hdet : IsUnit (S τ).det := (Matrix.isUnit_iff_isUnit_det (S τ)).mp hUnit
  have hEq : -(S τ)⁻¹ * (-S τ * H * S τ) * (S τ)⁻¹ = H := by
    calc
      -(S τ)⁻¹ * (-S τ * H * S τ) * (S τ)⁻¹ = ((S τ)⁻¹ * S τ) * H * (S τ * (S τ)⁻¹) := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = H := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
          Matrix.mul_one]
  have hInv := hasDerivAt_matrix_nonsing_inv hS hUnit; rwa [hEq] at hInv
end MatrixInverseCalculus

/-! ### 2. Continuous-Time Kalman–Bucy Bayesian Homotopy -/
section KalmanBucyInnovPosDef
variable {ι κ : Type*} [Fintype ι]
/-- Strict positive definiteness of $\Gamma + \tau G \Sigma_0 G^\top$ on $\tau \ge 0$. -/
theorem posDef_kalmanBucyInnov (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : S₀.PosSemidef) (hΓ : Γ.PosDef) : (Γ + τ • (G * S₀ * Gᵀ)).PosDef := by
  have hQuad : (G * S₀ * Gᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same G
  exact hΓ.add_posSemidef (hQuad.smul hτ)
end KalmanBucyInnovPosDef

section KalmanBucyHomotopy
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Homotopy gain $K_\tau = \tau \Sigma_0 G^\top (\Gamma + \tau G \Sigma_0 G^\top)^{-1}$. -/
noncomputable def kalmanBucyGain (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ)
    (τ : ℝ) : Matrix ι κ ℝ := τ • (S₀ * Gᵀ * (Γ + τ • (G * S₀ * Gᵀ))⁻¹)

/-- Definitional unfolding of `kalmanBucyGain G Γ S₀ τ`. -/
lemma kalmanBucyGain_def (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) (τ : ℝ) :
    kalmanBucyGain G Γ S₀ τ = τ • (S₀ * Gᵀ * (Γ + τ • (G * S₀ * Gᵀ))⁻¹) := rfl

/-- Entry `(i, j)` of `kalmanBucyGain G Γ S₀ τ`. -/
@[simp, grind =] lemma kalmanBucyGain_apply (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (S₀ : Matrix ι ι ℝ) (τ : ℝ) (i : ι) (j : κ) :
    kalmanBucyGain G Γ S₀ τ i j = τ * (S₀ * Gᵀ * (Γ + τ • (G * S₀ * Gᵀ))⁻¹) i j := rfl

/-- Homotopy covariance $\Sigma_\tau = \Sigma_0 - K_\tau G \Sigma_0$. -/
noncomputable def kalmanBucyCov (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ)
    (τ : ℝ) : Matrix ι ι ℝ := S₀ - kalmanBucyGain G Γ S₀ τ * G * S₀

/-- Definitional unfolding of `kalmanBucyCov G Γ S₀ τ`. -/
lemma kalmanBucyCov_def (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) (τ : ℝ) :
    kalmanBucyCov G Γ S₀ τ = S₀ - kalmanBucyGain G Γ S₀ τ * G * S₀ := rfl

/-- Entry `(i, j)` of `kalmanBucyCov G Γ S₀ τ`. -/
@[simp, grind =] lemma kalmanBucyCov_apply (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (S₀ : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    kalmanBucyCov G Γ S₀ τ i j = S₀ i j - (kalmanBucyGain G Γ S₀ τ * G * S₀) i j := rfl

/-- Homotopy mean $\mu_\tau = m_0 - K_\tau (G m_0 - y)$. -/
noncomputable def kalmanBucyMean (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ)
    (m₀ : ι → ℝ) (y : κ → ℝ) (τ : ℝ) : ι → ℝ := m₀ - kalmanBucyGain G Γ S₀ τ *ᵥ (G *ᵥ m₀ - y)

/-- Definitional unfolding of `kalmanBucyMean G Γ S₀ m₀ y τ`. -/
lemma kalmanBucyMean_def (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) (m₀ : ι → ℝ)
    (y : κ → ℝ) (τ : ℝ) :
    kalmanBucyMean G Γ S₀ m₀ y τ = m₀ - kalmanBucyGain G Γ S₀ τ *ᵥ (G *ᵥ m₀ - y) := rfl

/-- Coordinate `i` of `kalmanBucyMean G Γ S₀ m₀ y τ`. -/
@[simp, grind =] lemma kalmanBucyMean_apply (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (S₀ : Matrix ι ι ℝ) (m₀ : ι → ℝ) (y : κ → ℝ) (τ : ℝ) (i : ι) :
    kalmanBucyMean G Γ S₀ m₀ y τ i = m₀ i - (kalmanBucyGain G Γ S₀ τ *ᵥ (G *ᵥ m₀ - y)) i := rfl

/-- At $\tau = 0$, `kalmanBucyGain G Γ S₀ 0 = 0`. -/
@[simp] theorem kalmanBucyGain_zero (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) :
    kalmanBucyGain G Γ S₀ 0 = 0 := by simp [kalmanBucyGain_def]

/-- At $\tau = 0$, `kalmanBucyCov G Γ S₀ 0 = S₀`. -/
@[simp] theorem kalmanBucyCov_zero (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) :
    kalmanBucyCov G Γ S₀ 0 = S₀ := by simp [kalmanBucyCov_def]

/-- At $\tau = 0$, `kalmanBucyMean G Γ S₀ m₀ y 0 = m₀`. -/
@[simp] theorem kalmanBucyMean_zero (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ)
    (m₀ : ι → ℝ) (y : κ → ℝ) : kalmanBucyMean G Γ S₀ m₀ y 0 = m₀ := by simp [kalmanBucyMean_def]

/-- Bridge at $\tau = 1$: `kalmanBucyGain G Γ S₀ 1 = kalmanFilterGain G Γ S₀`. -/
theorem kalmanBucyGain_one (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ) :
    kalmanBucyGain G Γ S₀ 1 = kalmanFilterGain G Γ S₀ := by
  rw [kalmanBucyGain_def, kalmanFilterGain_def, one_smul, one_smul, add_comm Γ (G * S₀ * Gᵀ)]

/-- Bridge at $\tau = 1$: `kalmanBucyCov G Γ S₀ 1 = kalmanMeasUpdateCov G Γ S₀`. -/
theorem kalmanBucyCov_one [DecidableEq ι] (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ)
    (S₀ : Matrix ι ι ℝ) : kalmanBucyCov G Γ S₀ 1 = kalmanMeasUpdateCov G Γ S₀ := by
  rw [kalmanBucyCov_def, kalmanBucyGain_one, kalmanMeasUpdateCov_eq_sub]

/-- Bridge at $\tau = 1$: `kalmanBucyMean G Γ S₀ m₀ y 1` applies `kalmanFilterGain G Γ S₀`. -/
theorem kalmanBucyMean_one (G : Matrix κ ι ℝ) (Γ : Matrix κ κ ℝ) (S₀ : Matrix ι ι ℝ)
    (m₀ : ι → ℝ) (y : κ → ℝ) :
    kalmanBucyMean G Γ S₀ m₀ y 1 = m₀ - kalmanFilterGain G Γ S₀ *ᵥ (G *ᵥ m₀ - y) := by
  rw [kalmanBucyMean_def, kalmanBucyGain_one]

/-- Strict positive definiteness of $\Sigma_0^{-1} + \tau G^\top \Gamma^{-1} G$ on $\tau \ge 0$. -/
theorem posDef_kalmanBucyPrecision [DecidableEq ι] (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) :
    (S₀⁻¹ + τ • (Gᵀ * Γ⁻¹ * G)).PosDef := by
  have hQuad : (Gᵀ * Γ⁻¹ * G).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.inv.posSemidef.conjTranspose_mul_mul_same G
  exact hS₀.inv.add_posSemidef (hQuad.smul hτ)

private lemma eventually_isUnit_kalmanBucyInnov (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosSemidef) (hΓ : Γ.PosDef) :
    ∀ᶠ s in 𝓝 τ, IsUnit (Γ + s • (G * S₀ * Gᵀ)) := by
  have hSτ : IsUnit (Γ + τ • (G * S₀ * Gᵀ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_kalmanBucyInnov G hτ hS₀ hΓ).isUnit
  have hCont : Continuous fun s : ℝ ↦ (Γ + s • (G * S₀ * Gᵀ)).det :=
    continuous_matrix_det_real.comp (continuous_const.add (continuous_id.smul continuous_const))
  filter_upwards [hCont.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hSτ)] with s hs
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)

private lemma kalmanBucyGain_eq_smul_cov_mul_inv_of_isUnit (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    (S₀ : Matrix ι ι ℝ) {s : ℝ} (hΓ : IsUnit Γ) (hInn : IsUnit (Γ + s • (G * S₀ * Gᵀ))) :
    kalmanBucyGain G Γ S₀ s = s • (kalmanBucyCov G Γ S₀ s * Gᵀ * Γ⁻¹) := by
  set Inn : Matrix κ κ ℝ := Γ + s • (G * S₀ * Gᵀ)
  have hInnInv : Inn⁻¹ * Inn = 1 :=
    Matrix.nonsing_inv_mul Inn ((Matrix.isUnit_iff_isUnit_det Inn).mp hInn)
  have hΓinv : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ)
  have hsG : s • (G * S₀ * Gᵀ) = Inn - Γ := eq_sub_of_add_eq' rfl
  have hPush : s • (kalmanBucyCov G Γ S₀ s * Gᵀ) = kalmanBucyGain G Γ S₀ s * Γ := by
    rw [kalmanBucyCov_def, kalmanBucyGain_def]
    calc
      s • ((S₀ - (s • (S₀ * Gᵀ * Inn⁻¹)) * G * S₀) * Gᵀ)
          = s • (S₀ * Gᵀ) - (s • (S₀ * Gᵀ * Inn⁻¹)) * (Inn - Γ) := by
            rw [← hsG]
            simp only [Matrix.sub_mul, smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = s • (S₀ * Gᵀ) - (s • (S₀ * Gᵀ)) * (Inn⁻¹ * Inn) + (s • (S₀ * Gᵀ * Inn⁻¹)) * Γ := by
            simp only [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc]; abel
      _ = (s • (S₀ * Gᵀ * Inn⁻¹)) * Γ := by rw [hInnInv, Matrix.mul_one, sub_self, zero_add]
  rw [← Matrix.mul_one (kalmanBucyGain G Γ S₀ s), ← hΓinv, ← Matrix.mul_assoc, ← hPush,
    Matrix.smul_mul]

private lemma kalmanBucyCov_eq_inv_precision_of_isUnit [DecidableEq ι] (G : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} {s : ℝ} (hS₀ : IsUnit S₀) (hΓ : IsUnit Γ)
    (hInn : IsUnit (Γ + s • (G * S₀ * Gᵀ))) :
    kalmanBucyCov G Γ S₀ s = (S₀⁻¹ + s • (Gᵀ * Γ⁻¹ * G))⁻¹ := by
  have hS₀inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₀)
  have hGain := kalmanBucyGain_eq_smul_cov_mul_inv_of_isUnit G S₀ hΓ hInn
  have hMulOne : kalmanBucyCov G Γ S₀ s * (S₀⁻¹ + s • (Gᵀ * Γ⁻¹ * G)) = 1 := by
    calc
      kalmanBucyCov G Γ S₀ s * (S₀⁻¹ + s • (Gᵀ * Γ⁻¹ * G))
          = (S₀ - kalmanBucyGain G Γ S₀ s * G * S₀) * S₀⁻¹ +
              (s • (kalmanBucyCov G Γ S₀ s * Gᵀ * Γ⁻¹)) * G := by
            rw [Matrix.mul_add, kalmanBucyCov_def]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = S₀ * S₀⁻¹ - kalmanBucyGain G Γ S₀ s * G * (S₀ * S₀⁻¹) +
            kalmanBucyGain G Γ S₀ s * G := by rw [← hGain, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hS₀inv, Matrix.mul_one, sub_add_cancel]
  have hΛdet : IsUnit (S₀⁻¹ + s • (Gᵀ * Γ⁻¹ * G)).det :=
    IsUnit.of_mul_eq_one (kalmanBucyCov G Γ S₀ s).det
      (by rw [← Matrix.det_mul, mul_eq_one_comm.mp hMulOne, Matrix.det_one])
  rw [← Matrix.mul_one (kalmanBucyCov G Γ S₀ s), ← Matrix.mul_nonsing_inv _ hΛdet,
    ← Matrix.mul_assoc, hMulOne, Matrix.one_mul]

private lemma kalmanBucyMean_eq_cov_mulVec_precision_of_isUnit [DecidableEq ι] (G : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} (m₀ : ι → ℝ) (y : κ → ℝ) {s : ℝ} (hS₀ : IsUnit S₀)
    (hΓ : IsUnit Γ) (hInn : IsUnit (Γ + s • (G * S₀ * Gᵀ))) : kalmanBucyMean G Γ S₀ m₀ y s =
      kalmanBucyCov G Γ S₀ s *ᵥ (S₀⁻¹ *ᵥ m₀ + s • ((Gᵀ * Γ⁻¹) *ᵥ y)) := by
  have hS₀inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₀)
  have hGain := kalmanBucyGain_eq_smul_cov_mul_inv_of_isUnit G S₀ hΓ hInn
  have hCovInv : kalmanBucyCov G Γ S₀ s * S₀⁻¹ = 1 - kalmanBucyGain G Γ S₀ s * G := by
    rw [kalmanBucyCov_def, Matrix.sub_mul, hS₀inv, Matrix.mul_assoc, hS₀inv, Matrix.mul_one]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCovInv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.smul_mulVec, ← hGain, Matrix.sub_mulVec, Matrix.one_mulVec,
    kalmanBucyMean_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

/-- Push-through gain identity $K_\tau = \tau \Sigma_\tau G^\top \Gamma^{-1}$ on $\tau \ge 0$. -/
theorem kalmanBucyGain_eq_smul_cov_mul_inv (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosSemidef) (hΓ : Γ.PosDef) :
    kalmanBucyGain G Γ S₀ τ = τ • (kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹) :=
  kalmanBucyGain_eq_smul_cov_mul_inv_of_isUnit G S₀ hΓ.isUnit
    (posDef_kalmanBucyInnov G hτ hS₀ hΓ).isUnit

/-- Woodbury precision identity $\Sigma_\tau = (\Sigma_0^{-1} + \tau G^\top \Gamma^{-1} G)^{-1}$. -/
theorem kalmanBucyCov_eq_inv_precision [DecidableEq ι] (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) :
    kalmanBucyCov G Γ S₀ τ = (S₀⁻¹ + τ • (Gᵀ * Γ⁻¹ * G))⁻¹ :=
  kalmanBucyCov_eq_inv_precision_of_isUnit G hS₀.isUnit hΓ.isUnit
    (posDef_kalmanBucyInnov G hτ hS₀.posSemidef hΓ).isUnit

/-- Strict positive definiteness of `kalmanBucyCov G Γ S₀ τ` on $\tau \ge 0$. -/
theorem posDef_kalmanBucyCov (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) : (kalmanBucyCov G Γ S₀ τ).PosDef := by
  classical
  rw [kalmanBucyCov_eq_inv_precision G hτ hS₀ hΓ]
  exact (posDef_kalmanBucyPrecision G hτ hS₀ hΓ).inv

/-- Symmetry of `kalmanBucyCov G Γ S₀ τ` on $\tau \ge 0$. -/
theorem isSymm_kalmanBucyCov (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) : (kalmanBucyCov G Γ S₀ τ).IsSymm :=
  (posDef_kalmanBucyCov G hτ hS₀ hΓ).isHermitian.isSymm

/-- Precision update $\Sigma_\tau^{-1} = \Sigma_0^{-1} + \tau G^\top \Gamma^{-1} G$. -/
theorem inv_kalmanBucyCov_eq_precision [DecidableEq ι] (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) :
    (kalmanBucyCov G Γ S₀ τ)⁻¹ = S₀⁻¹ + τ • (Gᵀ * Γ⁻¹ * G) := by
  rw [kalmanBucyCov_eq_inv_precision G hτ hS₀ hΓ, Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_kalmanBucyPrecision G hτ hS₀ hΓ).isUnit)]

/-- Precision-weighted mean `Στ *ᵥ (S₀⁻¹ *ᵥ m₀ + τ • ((Gᵀ * Γ⁻¹) *ᵥ y))`. -/
theorem kalmanBucyMean_eq_cov_mulVec_precision [DecidableEq ι] (G : Matrix κ ι ℝ)
    {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ} (m₀ : ι → ℝ) (y : κ → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) : kalmanBucyMean G Γ S₀ m₀ y τ =
      kalmanBucyCov G Γ S₀ τ *ᵥ (S₀⁻¹ *ᵥ m₀ + τ • ((Gᵀ * Γ⁻¹) *ᵥ y)) :=
  kalmanBucyMean_eq_cov_mulVec_precision_of_isUnit G m₀ y hS₀.isUnit hΓ.isUnit
    (posDef_kalmanBucyInnov G hτ hS₀.posSemidef hΓ).isUnit

/-- Exact Kalman–Bucy covariance ODE `Σ' = -Σ * Gᵀ * Γ⁻¹ * G * Σ` on `0 ≤ τ`. -/
theorem hasDerivAt_kalmanBucyCov (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) : HasDerivAt (kalmanBucyCov G Γ S₀)
      (-kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹ * G * kalmanBucyCov G Γ S₀ τ) τ := by
  classical
  let H : Matrix ι ι ℝ := Gᵀ * Γ⁻¹ * G
  have hEvEq : kalmanBucyCov G Γ S₀ =ᶠ[𝓝 τ] fun s ↦ (S₀⁻¹ + s • H)⁻¹ := by
    filter_upwards [eventually_isUnit_kalmanBucyInnov G hτ hS₀.posSemidef hΓ] with s hs
    exact kalmanBucyCov_eq_inv_precision_of_isUnit G hS₀.isUnit hΓ.isUnit hs
  have hΛderiv : HasDerivAt (fun s : ℝ ↦ S₀⁻¹ + s • H) H τ := hasDerivAt_matrix_iff.mpr fun i j ↦ by
    have h1 := (hasDerivAt_const τ (S₀⁻¹ i j)).add ((hasDerivAt_id' τ).mul_const (H i j))
    rwa [zero_add, one_mul] at h1
  have hInv := hasDerivAt_matrix_iff.mp
    (hasDerivAt_matrix_nonsing_inv hΛderiv (posDef_kalmanBucyPrecision G hτ hS₀ hΓ).isUnit)
  have hTarget : -(S₀⁻¹ + τ • H)⁻¹ * H * (S₀⁻¹ + τ • H)⁻¹ =
      -kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹ * G * kalmanBucyCov G Γ S₀ τ := by
    dsimp only [H]; rw [← kalmanBucyCov_eq_inv_precision G hτ hS₀ hΓ]; simp only [Matrix.mul_assoc]
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  rw [← hTarget]; exact (hInv i j).congr_of_eventuallyEq
    (hEvEq.mono fun s hs ↦ congrFun (congrFun hs i) j)

/-- Linearized precision derivative $(\Sigma_\tau^{-1})' = G^\top \Gamma^{-1} G$ on $\tau \ge 0$. -/
theorem hasDerivAt_inv_kalmanBucyCov [DecidableEq ι] (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ}
    {S₀ : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) :
    HasDerivAt (fun s ↦ (kalmanBucyCov G Γ S₀ s)⁻¹) (Gᵀ * Γ⁻¹ * G) τ := by
  have hODE := hasDerivAt_kalmanBucyCov G hτ hS₀ hΓ
  have hAssoc : -kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹ * G * kalmanBucyCov G Γ S₀ τ =
      -kalmanBucyCov G Γ S₀ τ * (Gᵀ * Γ⁻¹ * G) * kalmanBucyCov G Γ S₀ τ := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc] at hODE
  exact hasDerivAt_nonsing_inv_of_riccati (posDef_kalmanBucyCov G hτ hS₀ hΓ).isUnit hODE

/-- Exact Kalman–Bucy mean ODE `μ' = -(Σ * Gᵀ * Γ⁻¹) *ᵥ (G *ᵥ μ - y)` on `0 ≤ τ`. -/
theorem hasDerivAt_kalmanBucyMean (G : Matrix κ ι ℝ) {Γ : Matrix κ κ ℝ} {S₀ : Matrix ι ι ℝ}
    (m₀ : ι → ℝ) (y : κ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hΓ : Γ.PosDef) :
    HasDerivAt (kalmanBucyMean G Γ S₀ m₀ y)
      (-((kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹) *ᵥ (G *ᵥ kalmanBucyMean G Γ S₀ m₀ y τ - y))) τ := by
  classical
  let u : ι → ℝ := (Gᵀ * Γ⁻¹) *ᵥ y
  have hEvEq : kalmanBucyMean G Γ S₀ m₀ y =ᶠ[𝓝 τ]
      fun s ↦ kalmanBucyCov G Γ S₀ s *ᵥ (S₀⁻¹ *ᵥ m₀ + s • u) := by
    filter_upwards [eventually_isUnit_kalmanBucyInnov G hτ hS₀.posSemidef hΓ] with s hs
    exact kalmanBucyMean_eq_cov_mulVec_precision_of_isUnit G m₀ y hS₀.isUnit hΓ.isUnit hs
  have hv : ∀ k, HasDerivAt (fun s : ℝ ↦ (S₀⁻¹ *ᵥ m₀ + s • u) k) (u k) τ := fun k ↦ by
    have h1 := (hasDerivAt_const τ ((S₀⁻¹ *ᵥ m₀) k)).add ((hasDerivAt_id' τ).mul_const (u k))
    rwa [zero_add, one_mul] at h1
  have hCov := hasDerivAt_matrix_iff.mp (hasDerivAt_kalmanBucyCov G hτ hS₀ hΓ)
  have hAlg : (-kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹ * G * kalmanBucyCov G Γ S₀ τ) *ᵥ
        (S₀⁻¹ *ᵥ m₀ + τ • u) + kalmanBucyCov G Γ S₀ τ *ᵥ u =
      -((kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹) *ᵥ (G *ᵥ kalmanBucyMean G Γ S₀ m₀ y τ - y)) := by
    set K₁ : Matrix ι κ ℝ := kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹
    have hMean := (kalmanBucyMean_eq_cov_mulVec_precision G m₀ y hτ hS₀ hΓ).symm
    have hNeg : -kalmanBucyCov G Γ S₀ τ * Gᵀ * Γ⁻¹ * G = -(K₁ * G) := by
      simp only [K₁, Matrix.neg_mul]
    have hY : kalmanBucyCov G Γ S₀ τ *ᵥ u = K₁ *ᵥ y := by
      simp only [u, K₁, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mulVec_mulVec, hMean, hNeg, hY, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub]; abel
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [← hAlg]; exact (hasDerivAt_matrix_mulVec_entry hCov hv i).congr_of_eventuallyEq
    (hEvEq.mono fun s hs ↦ congrFun hs i)
end KalmanBucyHomotopy

/-! ### 3. Precision-Interpolated Langevin / Ornstein–Uhlenbeck Riccati Trajectory -/
section LangevinOrnsteinUhlenbeck
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Langevin precision $e^{-\tau}\Sigma_0^{-1} + (1-e^{-\tau})\Sigma_{\mathrm{post}}^{-1}$. -/
noncomputable def langevinPrecision (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  Real.exp (-τ) • S₀⁻¹ + (1 - Real.exp (-τ)) • Spost⁻¹

/-- Definitional unfolding of `langevinPrecision S₀ Spost τ`. -/
lemma langevinPrecision_def (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) :
    langevinPrecision S₀ Spost τ = Real.exp (-τ) • S₀⁻¹ + (1 - Real.exp (-τ)) • Spost⁻¹ := rfl

/-- Entry `(i, j)` of `langevinPrecision S₀ Spost τ`. -/
@[simp, grind =] lemma langevinPrecision_apply (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    langevinPrecision S₀ Spost τ i j =
      Real.exp (-τ) * S₀⁻¹ i j + (1 - Real.exp (-τ)) * Spost⁻¹ i j := rfl

/-- Langevin covariance $\Sigma^{\mathrm{OU}}_\tau = (\Lambda^{\mathrm{OU}}_\tau)^{-1}$. -/
noncomputable def langevinCov (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) : Matrix ι ι ℝ :=
  (langevinPrecision S₀ Spost τ)⁻¹

/-- Definitional unfolding of `langevinCov S₀ Spost τ`. -/
lemma langevinCov_def (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) :
    langevinCov S₀ Spost τ = (langevinPrecision S₀ Spost τ)⁻¹ := rfl

/-- Entry `(i, j)` of `langevinCov S₀ Spost τ`. -/
@[simp, grind =] lemma langevinCov_apply (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) (i j : ι) :
    langevinCov S₀ Spost τ i j = (langevinPrecision S₀ Spost τ)⁻¹ i j := rfl

/-- Langevin mean `mpost + exp (-τ) • ((langevinCov S₀ Spost τ * S₀⁻¹) *ᵥ (m₀ - mpost))`. -/
noncomputable def langevinMean (S₀ Spost : Matrix ι ι ℝ) (m₀ mpost : ι → ℝ) (τ : ℝ) : ι → ℝ :=
  mpost + Real.exp (-τ) • ((langevinCov S₀ Spost τ * S₀⁻¹) *ᵥ (m₀ - mpost))

/-- Definitional unfolding of `langevinMean S₀ Spost m₀ mpost τ`. -/
lemma langevinMean_def (S₀ Spost : Matrix ι ι ℝ) (m₀ mpost : ι → ℝ) (τ : ℝ) :
    langevinMean S₀ Spost m₀ mpost τ =
      mpost + Real.exp (-τ) • ((langevinCov S₀ Spost τ * S₀⁻¹) *ᵥ (m₀ - mpost)) := rfl

/-- Coordinate `i` of `langevinMean S₀ Spost m₀ mpost τ`. -/
@[simp, grind =] lemma langevinMean_apply (S₀ Spost : Matrix ι ι ℝ) (m₀ mpost : ι → ℝ)
    (τ : ℝ) (i : ι) : langevinMean S₀ Spost m₀ mpost τ i =
      mpost i + Real.exp (-τ) * ((langevinCov S₀ Spost τ * S₀⁻¹) *ᵥ (m₀ - mpost)) i := rfl

/-- At $\tau = 0$, `langevinPrecision S₀ Spost 0 = S₀⁻¹`. -/
@[simp] theorem langevinPrecision_zero (S₀ Spost : Matrix ι ι ℝ) :
    langevinPrecision S₀ Spost 0 = S₀⁻¹ := by simp [langevinPrecision_def]

/-- At $\tau = 0$, for invertible $\Sigma_0$, `langevinCov S₀ Spost 0 = S₀`. -/
theorem langevinCov_zero {S₀ : Matrix ι ι ℝ} (Spost : Matrix ι ι ℝ) (hS₀ : IsUnit S₀) :
    langevinCov S₀ Spost 0 = S₀ := by
  rw [langevinCov_def, langevinPrecision_zero,
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀)]

/-- At $\tau = 0$, for invertible $\Sigma_0$, `langevinMean S₀ Spost m₀ mpost 0 = m₀`. -/
theorem langevinMean_zero {S₀ : Matrix ι ι ℝ} (Spost : Matrix ι ι ℝ) (m₀ mpost : ι → ℝ)
    (hS₀ : IsUnit S₀) : langevinMean S₀ Spost m₀ mpost 0 = m₀ := by
  have hInv : S₀ * S₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S₀ ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀)
  rw [langevinMean_def, langevinCov_zero Spost hS₀, neg_zero, Real.exp_zero, one_smul, hInv,
    Matrix.one_mulVec, add_sub_cancel]

/-- Strict positive definiteness of `langevinPrecision S₀ Spost τ` on $\tau \ge 0$. -/
theorem posDef_langevinPrecision {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) : (langevinPrecision S₀ Spost τ).PosDef := by
  rw [langevinPrecision_def]
  exact (hS₀.inv.smul (Real.exp_pos (-τ))).add_posSemidef
    (hSpost.inv.posSemidef.smul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ))))

/-- Symmetry of `langevinPrecision S₀ Spost τ` on $\tau \ge 0$. -/
theorem isSymm_langevinPrecision {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) : (langevinPrecision S₀ Spost τ).IsSymm :=
  (posDef_langevinPrecision hτ hS₀ hSpost).isHermitian.isSymm

/-- Strict positive definiteness of `langevinCov S₀ Spost τ` on $\tau \ge 0$. -/
theorem posDef_langevinCov {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) : (langevinCov S₀ Spost τ).PosDef :=
  (posDef_langevinPrecision hτ hS₀ hSpost).inv

/-- Symmetry of `langevinCov S₀ Spost τ` on $\tau \ge 0$. -/
theorem isSymm_langevinCov {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) : (langevinCov S₀ Spost τ).IsSymm :=
  (posDef_langevinCov hτ hS₀ hSpost).isHermitian.isSymm

/-- Inverse relation `(langevinCov S₀ Spost τ)⁻¹ = langevinPrecision S₀ Spost τ` on $\tau \ge 0$. -/
theorem inv_langevinCov {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) :
    (langevinCov S₀ Spost τ)⁻¹ = langevinPrecision S₀ Spost τ :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_langevinPrecision hτ hS₀ hSpost).isUnit)

/-- Relaxation ODE `Λ' = Spost⁻¹ - langevinPrecision S₀ Spost τ`. -/
theorem hasDerivAt_langevinPrecision (S₀ Spost : Matrix ι ι ℝ) (τ : ℝ) :
    HasDerivAt (langevinPrecision S₀ Spost) (Spost⁻¹ - langevinPrecision S₀ Spost τ) τ := by
  have hexp := hasDerivAt_exp_neg_real τ; refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  have h1 := (hexp.mul_const (S₀⁻¹ i j)).add
    (((hasDerivAt_const τ (1 : ℝ)).sub hexp).mul_const (Spost⁻¹ i j))
  have heq : -Real.exp (-τ) * S₀⁻¹ i j + (0 - -Real.exp (-τ)) * Spost⁻¹ i j =
      (Spost⁻¹ - langevinPrecision S₀ Spost τ) i j := by
    simp only [Matrix.sub_apply, langevinPrecision_apply]; ring
  rwa [heq] at h1

/-- Langevin Riccati ODE `Σ' = -Σ * Spost⁻¹ * Σ + Σ` on $\tau \ge 0$. -/
theorem hasDerivAt_langevinCov {S₀ Spost : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) : HasDerivAt (langevinCov S₀ Spost)
      (-langevinCov S₀ Spost τ * Spost⁻¹ * langevinCov S₀ Spost τ + langevinCov S₀ Spost τ) τ := by
  set Λ := langevinPrecision S₀ Spost τ
  have hΛ : IsUnit Λ := (posDef_langevinPrecision hτ hS₀ hSpost).isUnit
  have hL : Λ⁻¹ * Λ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΛ)
  have hInvDeriv : HasDerivAt (langevinCov S₀ Spost) (-Λ⁻¹ * (Spost⁻¹ - Λ) * Λ⁻¹) τ :=
    hasDerivAt_matrix_nonsing_inv (hasDerivAt_langevinPrecision S₀ Spost τ) hΛ
  have halg : -Λ⁻¹ * (Spost⁻¹ - Λ) * Λ⁻¹ = -Λ⁻¹ * Spost⁻¹ * Λ⁻¹ + Λ⁻¹ := by
    calc
      -Λ⁻¹ * (Spost⁻¹ - Λ) * Λ⁻¹ = -Λ⁻¹ * Spost⁻¹ * Λ⁻¹ + (Λ⁻¹ * Λ) * Λ⁻¹ := by
        ext i j; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_assoc]; ring
      _ = -Λ⁻¹ * Spost⁻¹ * Λ⁻¹ + Λ⁻¹ := by rw [hL, Matrix.one_mul]
  rw [langevinCov_def, ← halg]; exact hInvDeriv

/-- Langevin mean ODE `m' = -(Σ * Spost⁻¹) *ᵥ (m - mpost)` on $\tau \ge 0$. -/
theorem hasDerivAt_langevinMean {S₀ Spost : Matrix ι ι ℝ} (m₀ mpost : ι → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hS₀ : S₀.PosDef) (hSpost : Spost.PosDef) :
    HasDerivAt (langevinMean S₀ Spost m₀ mpost)
      (-((langevinCov S₀ Spost τ * Spost⁻¹) *ᵥ (langevinMean S₀ Spost m₀ mpost τ - mpost))) τ := by
  set w : ι → ℝ := S₀⁻¹ *ᵥ (m₀ - mpost)
  set C : Matrix ι ι ℝ := langevinCov S₀ Spost τ
  have hexp := hasDerivAt_exp_neg_real τ
  have hu : ∀ k, HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) • w) k) (-(Real.exp (-τ) • w) k) τ :=
    fun k ↦ by have h1 := hexp.mul_const (w k); rwa [neg_mul] at h1
  have hCov := hasDerivAt_matrix_iff.mp (hasDerivAt_langevinCov hτ hS₀ hSpost)
  have hfn (s : ℝ) : langevinMean S₀ Spost m₀ mpost s =
      mpost + langevinCov S₀ Spost s *ᵥ (Real.exp (-s) • w) := by
    rw [langevinMean_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hDiff : langevinMean S₀ Spost m₀ mpost τ - mpost = C *ᵥ (Real.exp (-τ) • w) := by
    rw [hfn τ, add_sub_cancel_left]
  have halg : (-C * Spost⁻¹ * C + C) *ᵥ (Real.exp (-τ) • w) + C *ᵥ -(Real.exp (-τ) • w) =
      -((C * Spost⁻¹) *ᵥ (langevinMean S₀ Spost m₀ mpost τ - mpost)) := by
    rw [Matrix.add_mulVec, Matrix.mulVec_neg, add_neg_cancel_right, ← Matrix.mulVec_mulVec,
      ← hDiff, Matrix.neg_mul, Matrix.neg_mulVec]
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [← halg]; exact ((hasDerivAt_matrix_mulVec_entry hCov hu i).const_add (mpost i)
    ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ congrFun (hfn s) i)

/-- Convergence `langevinPrecision S₀ Spost τ → Spost⁻¹` as `τ → +∞`. -/
theorem tendsto_langevinPrecision_atTop (S₀ Spost : Matrix ι ι ℝ) :
    Tendsto (langevinPrecision S₀ Spost) atTop (𝓝 Spost⁻¹) := by
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : (0 : ℝ) • S₀⁻¹ + (1 - (0 : ℝ)) • Spost⁻¹ = Spost⁻¹ := by simp
  rw [← hlim]; exact (hexp.smul_const S₀⁻¹).add (((tendsto_const_nhds.sub hexp)).smul_const Spost⁻¹)

/-- Convergence `langevinCov S₀ Spost τ → Spost` as `τ → +∞` when `Spost.PosDef`. -/
theorem tendsto_langevinCov_atTop (S₀ : Matrix ι ι ℝ) {Spost : Matrix ι ι ℝ}
    (hSpost : Spost.PosDef) : Tendsto (langevinCov S₀ Spost) atTop (𝓝 Spost) := by
  have hInvInv : (Spost⁻¹)⁻¹ = Spost :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Spost).mp hSpost.isUnit)
  have hComp : Tendsto (langevinCov S₀ Spost) atTop (𝓝 (Spost⁻¹)⁻¹) :=
    (continuousAt_matrix_nonsing_inv hSpost.inv.isUnit).tendsto.comp
      (tendsto_langevinPrecision_atTop S₀ Spost)
  rwa [hInvInv] at hComp

/-- Convergence `langevinMean S₀ Spost m₀ mpost τ → mpost` as `τ → +∞` when `Spost.PosDef`. -/
theorem tendsto_langevinMean_atTop (S₀ : Matrix ι ι ℝ) {Spost : Matrix ι ι ℝ}
    (m₀ mpost : ι → ℝ) (hSpost : Spost.PosDef) :
    Tendsto (langevinMean S₀ Spost m₀ mpost) atTop (𝓝 mpost) := by
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hCov := tendsto_langevinCov_atTop S₀ hSpost; refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hVec : Tendsto (fun τ : ℝ ↦ ((langevinCov S₀ Spost τ * S₀⁻¹) *ᵥ (m₀ - mpost)) i)
      atTop (𝓝 (((Spost * S₀⁻¹) *ᵥ (m₀ - mpost)) i)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
    refine (tendsto_finset_sum_real Finset.univ fun l _ ↦ ?_).mul tendsto_const_nhds
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hCov i) l)).mul tendsto_const_nhds
  have hlim : mpost i + (0 : ℝ) * (((Spost * S₀⁻¹) *ᵥ (m₀ - mpost)) i) = mpost i := by simp
  rw [← hlim]; exact tendsto_const_nhds.add (hexp.mul hVec)
end LangevinOrnsteinUhlenbeck

/-! ### 4. Matrix Interval Integrals and Coupled Riccati–Lyapunov Equations -/
section MatrixIntervalIntegral
variable {ι κ : Type*}
/-- Entrywise Bochner interval integral $\int_a^b R_s\,\mathrm{d}s$ over $[a, b]$. -/
noncomputable def matrixIntervalIntegral (R : ℝ → Matrix ι κ ℝ) (a b : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ s in a..b, R s i j

/-- Definitional unfolding of `matrixIntervalIntegral R a b`. -/
lemma matrixIntervalIntegral_def (R : ℝ → Matrix ι κ ℝ) (a b : ℝ) :
    matrixIntervalIntegral R a b = Matrix.of fun i j ↦ ∫ s in a..b, R s i j := rfl

/-- Entry `(i, j)` of `matrixIntervalIntegral R a b`. -/
@[simp, grind =] lemma matrixIntervalIntegral_apply (R : ℝ → Matrix ι κ ℝ) (a b : ℝ)
    (i : ι) (j : κ) : matrixIntervalIntegral R a b i j = ∫ s in a..b, R s i j := rfl

/-- Over $[a, a]$, `matrixIntervalIntegral R a a = 0`. -/
@[simp] lemma matrixIntervalIntegral_same (R : ℝ → Matrix ι κ ℝ) (a : ℝ) :
    matrixIntervalIntegral R a a = 0 := by ext i j; simp

/-- The interval integral of `0` vanishes. -/
@[simp] lemma matrixIntervalIntegral_zero (a b : ℝ) :
    matrixIntervalIntegral (0 : ℝ → Matrix ι κ ℝ) a b = 0 := by ext i j; simp

/-- The interval integral of a constant matrix $M$ over $[a, b]$ equals $(b - a) \bullet M$. -/
@[simp] lemma matrixIntervalIntegral_const (M : Matrix ι κ ℝ) (a b : ℝ) :
    matrixIntervalIntegral (fun _ ↦ M) a b = (b - a) • M := by ext i j; simp

/-- Commutation of `matrixIntervalIntegral` with matrix transposition. -/
lemma transpose_matrixIntervalIntegral (R : ℝ → Matrix ι κ ℝ) (a b : ℝ) :
    (matrixIntervalIntegral R a b)ᵀ = matrixIntervalIntegral (fun s ↦ (R s)ᵀ) a b := rfl

/-- `matrixIntervalIntegral R a b` is positive semidefinite for $a \le b$ and $R_s \succeq 0$. -/
theorem posSemidef_matrixIntervalIntegral [Finite ι] {R : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hab : a ≤ b) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume a b)
    (hPSD : ∀ s ∈ Icc a b, (R s).PosSemidef) : (matrixIntervalIntegral R a b).PosSemidef := by
  cases nonempty_fintype ι
  have hSymm : (matrixIntervalIntegral R a b).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, matrixIntervalIntegral_apply]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hab]; exact fun s hs ↦ (hPSD s hs).isHermitian.isSymm.apply i j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v ↦ ?_
  have hQuad : star v ⬝ᵥ (matrixIntervalIntegral R a b *ᵥ v) =
      ∫ s in a..b, star v ⬝ᵥ (R s *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, matrixIntervalIntegral_apply,
      Finset.mul_sum]
    have hSumInt (i : ι) : IntervalIntegrable (fun s ↦ ∑ j : ι, v i * (R s i j * v j)) volume a b :=
      intervalIntegrable_finset_sum_real Finset.univ fun j _ ↦
        ((hInt i j).mul_const (v j)).const_mul (v i)
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ hSumInt i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ ((hInt i j).mul_const (v j)).const_mul (v i)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [hQuad]; exact intervalIntegral.integral_nonneg hab fun s hs ↦
    (hPSD s hs).dotProduct_mulVec_nonneg v
end MatrixIntervalIntegral

section CoupledLyapunovForward
variable {ι : Type*} [Fintype ι]
/-- Forward ODE derivative of `t ↦ (t * Δτ) • (S t * Ω * S t)` along `S' = -S s * H₀ * S s`. -/
theorem hasDerivAt_smul_cov_mul_const_mul_cov {S : ℝ → Matrix ι ι ℝ} {H₀ : Matrix ι ι ℝ}
    (Δτ : ℝ) (Ω : Matrix ι ι ℝ) {s : ℝ} (hS : HasDerivAt S (-S s * H₀ * S s) s) :
    HasDerivAt (fun t ↦ (t * Δτ) • (S t * Ω * S t))
      (-S s * H₀ * ((s * Δτ) • (S s * Ω * S s)) -
        ((s * Δτ) • (S s * Ω * S s)) * H₀ * S s + S s * (Δτ • Ω) * S s) s := by
  let D : Matrix ι ι ℝ := -S s * H₀ * S s
  have hSe := hasDerivAt_matrix_iff.mp hS
  have hL (i k : ι) : HasDerivAt (fun t ↦ (S t * Ω) i k) ((D * Ω) i k) s := by
    have hm := hasDerivAt_matrix_mul_entry (N' := (0 : Matrix ι ι ℝ)) hSe
      (fun r c ↦ hasDerivAt_const s (Ω r c)) i k
    rwa [Matrix.mul_zero, add_zero] at hm
  have hQuad (i j : ι) :
      HasDerivAt (fun t ↦ (S t * Ω * S t) i j) ((D * Ω * S s + S s * Ω * D) i j) s :=
    hasDerivAt_matrix_mul_entry hL hSe i j
  have halg : Δτ • (S s * Ω * S s) + (s * Δτ) • (D * Ω * S s + S s * Ω * D) =
      -S s * H₀ * ((s * Δτ) • (S s * Ω * S s)) -
        ((s * Δτ) • (S s * Ω * S s)) * H₀ * S s + S s * (Δτ • Ω) * S s := by
    simp only [D, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg,
      smul_neg, Matrix.mul_assoc]; abel
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  rw [← halg]; have hm := ((hasDerivAt_id' s).mul_const Δτ).mul (hQuad i j)
  have heq : 1 * Δτ * (S s * Ω * S s) i j + s * Δτ * (D * Ω * S s + S s * Ω * D) i j =
      (Δτ • (S s * Ω * S s) + (s * Δτ) • (D * Ω * S s + S s * Ω * D)) i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
  rwa [heq] at hm
end CoupledLyapunovForward

section CoupledRiccatiLyapunov
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Pointwise integrating-factor derivative $(\Sigma_t^{-1} P_t \Sigma_t^{-1})'|_{t=s} = R_0$. -/
theorem hasDerivAt_inv_mul_mul_inv_of_riccati_lyapunov {S P : ℝ → Matrix ι ι ℝ}
    {H₀ R₀ : Matrix ι ι ℝ} {s : ℝ} (hUnit : IsUnit (S s)) (hS : HasDerivAt S (-S s * H₀ * S s) s)
    (hP : HasDerivAt P (-S s * H₀ * P s - P s * H₀ * S s + S s * R₀ * S s) s) :
    HasDerivAt (fun t ↦ (S t)⁻¹ * P t * (S t)⁻¹) R₀ s := by
  have hdet : IsUnit (S s).det := (Matrix.isUnit_iff_isUnit_det (S s)).mp hUnit
  have hInvL : (S s)⁻¹ * S s = 1 := Matrix.nonsing_inv_mul _ hdet
  have hInvR : S s * (S s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hSinve := hasDerivAt_matrix_iff.mp (hasDerivAt_nonsing_inv_of_riccati hUnit hS)
  have hPe := hasDerivAt_matrix_iff.mp hP
  have halg : (H₀ * P s + (S s)⁻¹ * (-S s * H₀ * P s - P s * H₀ * S s + S s * R₀ * S s)) *
        (S s)⁻¹ + ((S s)⁻¹ * P s) * H₀ = R₀ := by
    have hL1 : (S s)⁻¹ * (-S s * H₀ * P s) = -(H₀ * P s) := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc (S s)⁻¹,
        ← Matrix.mul_assoc (S s)⁻¹ (S s) H₀, hInvL, Matrix.one_mul]
    have hL2 : (S s)⁻¹ * (S s * R₀ * S s) = R₀ * S s := by
      rw [← Matrix.mul_assoc (S s)⁻¹, ← Matrix.mul_assoc (S s)⁻¹ (S s) R₀, hInvL, Matrix.one_mul]
    have hMid : (S s)⁻¹ * (-S s * H₀ * P s - P s * H₀ * S s + S s * R₀ * S s) =
        -(H₀ * P s) - (S s)⁻¹ * P s * H₀ * S s + R₀ * S s := by
      rw [Matrix.mul_add, Matrix.mul_sub, hL1, hL2]; simp only [Matrix.mul_assoc]
    have hR1 : ((S s)⁻¹ * P s * H₀ * S s) * (S s)⁻¹ = (S s)⁻¹ * P s * H₀ := by
      rw [Matrix.mul_assoc ((S s)⁻¹ * P s * H₀), hInvR, Matrix.mul_one]
    have hR2 : (R₀ * S s) * (S s)⁻¹ = R₀ := by rw [Matrix.mul_assoc R₀, hInvR, Matrix.mul_one]
    rw [hMid]; ext i j
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, hR1, hR2, Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_apply]; ring
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  rw [← halg]; exact hasDerivAt_matrix_mul_entry
    (fun r c ↦ hasDerivAt_matrix_mul_entry hSinve hPe r c) hSinve i j

/-- Conjugated identity `(S τ)⁻¹ * P τ * (S τ)⁻¹ = matrixIntervalIntegral R 0 τ` when `P 0 = 0`. -/
theorem inv_mul_mul_inv_eq_matrixIntervalIntegral {S P H R : ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hUnit : ∀ s ∈ Icc 0 τ, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 τ, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 τ, HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * R s * S s) s)
    (hP₀ : P 0 = 0) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume 0 τ) :
    (S τ)⁻¹ * P τ * (S τ)⁻¹ = matrixIntervalIntegral R 0 τ := by
  ext i j
  have hDerivEntry : ∀ s ∈ uIcc 0 τ,
      HasDerivAt (fun t ↦ ((S t)⁻¹ * P t * (S t)⁻¹) i j) (R s i j) s := by
    rw [uIcc_of_le hτ]; exact fun s hs ↦ hasDerivAt_matrix_iff.mp
      (hasDerivAt_inv_mul_mul_inv_of_riccati_lyapunov (hUnit s hs) (hS s hs) (hP s hs)) i j
  rw [matrixIntervalIntegral_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivEntry (hInt i j), hP₀,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_zero]

/-- Integrating-factor solution `P τ = S τ * matrixIntervalIntegral R 0 τ * S τ` when `P 0 = 0`. -/
theorem coupled_lyapunov_eq_mul_matrixIntervalIntegral {S P H R : ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hUnit : ∀ s ∈ Icc 0 τ, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 τ, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 τ, HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * R s * S s) s)
    (hP₀ : P 0 = 0) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume 0 τ) :
    P τ = S τ * matrixIntervalIntegral R 0 τ * S τ := by
  have hConj := inv_mul_mul_inv_eq_matrixIntervalIntegral hτ hUnit hS hP hP₀ hInt
  have hdet : IsUnit (S τ).det := (Matrix.isUnit_iff_isUnit_det (S τ)).mp (hUnit τ ⟨hτ, le_rfl⟩)
  calc
    P τ = (S τ * (S τ)⁻¹) * P τ * ((S τ)⁻¹ * S τ) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
            Matrix.mul_one]
    _ = S τ * matrixIntervalIntegral R 0 τ * S τ := by simp only [Matrix.mul_assoc, ← hConj]

/-- Horizon-$[0, T]$ form of `coupled_lyapunov_eq_mul_matrixIntervalIntegral` on `Icc 0 T`. -/
theorem coupled_lyapunov_eq_mul_matrixIntervalIntegral_on_Icc {S P H R : ℝ → Matrix ι ι ℝ}
    {T τ : ℝ} (hτ : τ ∈ Icc 0 T) (hUnit : ∀ s ∈ Icc 0 T, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 T, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 T, HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * R s * S s) s)
    (hP₀ : P 0 = 0) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume 0 τ) :
    P τ = S τ * matrixIntervalIntegral R 0 τ * S τ :=
  coupled_lyapunov_eq_mul_matrixIntervalIntegral hτ.1
    (fun s hs ↦ hUnit s (Icc_subset_Icc_right hτ.2 hs))
    (fun s hs ↦ hS s (Icc_subset_Icc_right hτ.2 hs))
    (fun s hs ↦ hP s (Icc_subset_Icc_right hτ.2 hs)) hP₀ hInt

/-- Constant-forcing identity `P τ = (τ * Δτ) • (S τ * Ω * S τ)` for `P 0 = 0` and `0 ≤ τ`. -/
theorem coupled_lyapunov_eq_smul_of_const_forcing {S P H : ℝ → Matrix ι ι ℝ}
    (Δτ : ℝ) (Ω : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hUnit : ∀ s ∈ Icc 0 τ, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 τ, HasDerivAt S (-S s * H s * S s) s) (hP : ∀ s ∈ Icc 0 τ,
      HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * (Δτ • Ω) * S s) s)
    (hP₀ : P 0 = 0) : P τ = (τ * Δτ) • (S τ * Ω * S τ) := by
  have hSol := coupled_lyapunov_eq_mul_matrixIntervalIntegral hτ hUnit hS hP hP₀
    (fun _ _ ↦ intervalIntegrable_const)
  rw [hSol, matrixIntervalIntegral_const, sub_zero, smul_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Constant-forcing identity at `τ = 1`: `P 1 = Δτ • (S 1 * Ω * S 1)`. -/
theorem coupled_lyapunov_one_eq_smul_of_const_forcing {S P H : ℝ → Matrix ι ι ℝ}
    (Δτ : ℝ) (Ω : Matrix ι ι ℝ) (hUnit : ∀ s ∈ Icc 0 1, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 1, HasDerivAt S (-S s * H s * S s) s) (hP : ∀ s ∈ Icc 0 1,
      HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * (Δτ • Ω) * S s) s)
    (hP₀ : P 0 = 0) : P 1 = Δτ • (S 1 * Ω * S 1) := by
  simpa only [one_mul] using
    coupled_lyapunov_eq_smul_of_const_forcing Δτ Ω zero_le_one hUnit hS hP hP₀

/-- Strict Loewner excess `(P 1 - (Δτ / 2) • (S 1 * Ω * S 1)).PosDef` at `τ = 1`. -/
theorem posDef_coupled_lyapunov_one_sub_half_smul {S P H : ℝ → Matrix ι ι ℝ}
    {Δτ : ℝ} {Ω : Matrix ι ι ℝ} (hΔτ : 0 < Δτ) (hΩ : Ω.PosDef) (hSymm : (S 1).IsSymm)
    (hUnit : ∀ s ∈ Icc 0 1, IsUnit (S s)) (hS : ∀ s ∈ Icc 0 1, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 1,
      HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * (Δτ • Ω) * S s) s)
    (hP₀ : P 0 = 0) : (P 1 - (Δτ / 2) • (S 1 * Ω * S 1)).PosDef := by
  have hP1 := coupled_lyapunov_one_eq_smul_of_const_forcing Δτ Ω hUnit hS hP hP₀
  have hDiff : P 1 - (Δτ / 2) • (S 1 * Ω * S 1) = (Δτ / 2) • (S 1 * Ω * S 1) := by
    rw [hP1, ← sub_smul]; congr 1; ring
  have hStar : star (S 1) = S 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  have hEq : S 1 * Ω * S 1 = S 1 * Ω * star (S 1) := by rw [hStar]
  rw [hDiff, hEq]
  exact ((Matrix.IsUnit.posDef_star_right_conjugate_iff (hUnit 1 ⟨zero_le_one, le_rfl⟩)).mpr
    hΩ).smul (half_pos hΔτ)

/-- Lower Loewner bound `(P τ).PosSemidef` for symmetric `S τ` and `(R s).PosSemidef`. -/
theorem posSemidef_coupled_lyapunov_of_posSemidef {S P H R : ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hUnit : ∀ s ∈ Icc 0 τ, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 τ, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 τ, HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * R s * S s) s)
    (hP₀ : P 0 = 0) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume 0 τ)
    (hSymm : (S τ).IsSymm) (hPSD : ∀ s ∈ Icc 0 τ, (R s).PosSemidef) : (P τ).PosSemidef := by
  rw [coupled_lyapunov_eq_mul_matrixIntervalIntegral hτ hUnit hS hP hP₀ hInt]
  have hConj : (S τ)ᴴ = S τ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  have hEq : S τ * matrixIntervalIntegral R 0 τ * S τ =
      S τ * matrixIntervalIntegral R 0 τ * (S τ)ᴴ := by rw [hConj]
  rw [hEq]; exact (posSemidef_matrixIntervalIntegral hτ hInt hPSD).mul_mul_conjTranspose_same (S τ)

/-- Two-sided Loewner sandwich `0 ≼ P τ ≼ τ • (S τ * M * S τ)` for `0 ≼ R s ≼ M` on `[0, τ]`. -/
theorem coupled_lyapunov_loewner_bounds {S P H R : ℝ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hUnit : ∀ s ∈ Icc 0 τ, IsUnit (S s))
    (hS : ∀ s ∈ Icc 0 τ, HasDerivAt S (-S s * H s * S s) s)
    (hP : ∀ s ∈ Icc 0 τ, HasDerivAt P (-S s * H s * P s - P s * H s * S s + S s * R s * S s) s)
    (hP₀ : P 0 = 0) (hInt : ∀ i j, IntervalIntegrable (fun s ↦ R s i j) volume 0 τ)
    (hSymm : (S τ).IsSymm) (hLower : ∀ s ∈ Icc 0 τ, (R s).PosSemidef)
    (hUpper : ∀ s ∈ Icc 0 τ, (M - R s).PosSemidef) :
    (P τ).PosSemidef ∧ (τ • (S τ * M * S τ) - P τ).PosSemidef := by
  refine ⟨posSemidef_coupled_lyapunov_of_posSemidef hτ hUnit hS hP hP₀ hInt hSymm hLower, ?_⟩
  rw [coupled_lyapunov_eq_mul_matrixIntervalIntegral hτ hUnit hS hP hP₀ hInt]
  have hIntSub (i j : ι) : IntervalIntegrable (fun s ↦ (M - R s) i j) volume 0 τ :=
    intervalIntegrable_const.sub (hInt i j)
  have hDiffInt : matrixIntervalIntegral (fun s ↦ M - R s) 0 τ =
      τ • M - matrixIntervalIntegral R 0 τ := by
    ext i j; simp only [matrixIntervalIntegral_apply, Matrix.sub_apply, Matrix.smul_apply]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hInt i j),
      intervalIntegral.integral_const, sub_zero]
  have hConj : (S τ)ᴴ = S τ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
  have hRewrite : τ • (S τ * M * S τ) - S τ * matrixIntervalIntegral R 0 τ * S τ =
      S τ * matrixIntervalIntegral (fun s ↦ M - R s) 0 τ * (S τ)ᴴ := by
    rw [hConj, hDiffInt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hRewrite]
  exact (posSemidef_matrixIntervalIntegral hτ hIntSub hUpper).mul_mul_conjTranspose_same (S τ)
end CoupledRiccatiLyapunov

/-! ### 5. Planar `Fin 2` Non-Diagonal Witnesses -/
section PlanarWitnesses
/-- Coupled non-diagonal symmetric $2 \times 2$ matrix `![![2, 1], ![1, 2]]` on `Fin 2`. -/
def planarCoupledCovFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2

/-- Definitional unfolding of `planarCoupledCovFinTwo`. -/
lemma planarCoupledCovFinTwo_def :
    planarCoupledCovFinTwo = Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := rfl

/-- Entry `(i, j)` of `planarCoupledCovFinTwo`. -/
@[simp, grind =] lemma planarCoupledCovFinTwo_apply (i j : Fin 2) :
    planarCoupledCovFinTwo i j = if i = j then 2 else 1 := by fin_cases i <;> fin_cases j <;> rfl

/-- Off-diagonal entry `(0, 1)` of `planarCoupledCovFinTwo` is nonzero. -/
theorem planarCoupledCovFinTwo_offDiag_ne_zero : planarCoupledCovFinTwo 0 1 ≠ 0 := by simp

/-- Strict positive definiteness of `planarCoupledCovFinTwo` on `Fin 2`. -/
theorem posDef_planarCoupledCovFinTwo : planarCoupledCovFinTwo.PosDef := by
  have hSymm : planarCoupledCovFinTwo.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h.1, h.2]
  have hquad : star v ⬝ᵥ (planarCoupledCovFinTwo *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      planarCoupledCovFinTwo_apply, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
      Fin.one_eq_zero_iff]; ring
  rw [hquad]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]

/-- For all $\tau \ge 0$, `kalmanBucyCov 1 1 planarCoupledCovFinTwo τ` is coupled off-diagonal. -/
theorem kalmanBucyCov_planarCoupledCovFinTwo_offDiag_ne_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    kalmanBucyCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 planarCoupledCovFinTwo τ 0 1 ≠ 0 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₂ : I₂.PosDef := Matrix.PosDef.one
  have hPos := posDef_kalmanBucyCov I₂ hτ posDef_planarCoupledCovFinTwo hI₂
  have hInv := inv_kalmanBucyCov_eq_precision I₂ hτ posDef_planarCoupledCovFinTwo hI₂
  have hIinv : I₂⁻¹ = I₂ := by simp [I₂]
  have hAinv : planarCoupledCovFinTwo⁻¹ 0 1 = -1 / 3 := by
    let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 2 / 3 | 0, 1 => -1 / 3 | 1, 0 => -1 / 3 | 1, 1 => 2 / 3
    have hMul : planarCoupledCovFinTwo * Ainv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ainv, Matrix.mul_apply, Fin.sum_univ_two, planarCoupledCovFinTwo_apply] <;> norm_num
    have hdet : IsUnit planarCoupledCovFinTwo.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp posDef_planarCoupledCovFinTwo.isUnit
    rw [← Matrix.mul_one planarCoupledCovFinTwo⁻¹, ← hMul,
      Matrix.nonsing_inv_mul_cancel_left _ _ hdet]; rfl
  intro hZero
  set S : Matrix (Fin 2) (Fin 2) ℝ := kalmanBucyCov I₂ I₂ planarCoupledCovFinTwo τ
  have hProd : (S * S⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hPos.isUnit)]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, hZero, zero_mul, add_zero, hInv] at hProd
  have hEntry : (planarCoupledCovFinTwo⁻¹ + τ • (I₂ᵀ * I₂⁻¹ * I₂)) 0 1 = -1 / 3 := by
    rw [hIinv]; simp only [I₂, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one, smul_zero, add_zero, hAinv]
  rw [hEntry] at hProd
  have hS00_pos : 0 < S 0 0 := by
    have hq := hPos.dotProduct_mulVec_pos (x := ![1, 0])
      (by intro hc; have := congrFun hc 0; norm_num at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  linarith

/-- Non-diagonal `Fin 2` witness for Kalman–Bucy homotopy and coupled Riccati–Lyapunov excess. -/
theorem exists_kalmanBucy_and_coupled_lyapunov_fin_two {Δτ : ℝ} (hΔτ : 0 < Δτ) :
    ∃ (S₀ G Γ Ω : Matrix (Fin 2) (Fin 2) ℝ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ Γ.PosDef ∧ Ω.PosDef ∧ S₀ 0 1 ≠ 0 ∧ Ω 0 1 ≠ 0 ∧ P 0 = 0 ∧
      (∀ τ : ℝ, 0 ≤ τ →
        (kalmanBucyCov G Γ S₀ τ).PosDef ∧ kalmanBucyCov G Γ S₀ τ 0 1 ≠ 0 ∧
        kalmanBucyCov G Γ S₀ τ = (S₀⁻¹ + τ • (Gᵀ * Γ⁻¹ * G))⁻¹ ∧
        HasDerivAt (kalmanBucyCov G Γ S₀)
          (-kalmanBucyCov G Γ S₀ τ * (Gᵀ * Γ⁻¹ * G) * kalmanBucyCov G Γ S₀ τ) τ ∧
        HasDerivAt P
          (-kalmanBucyCov G Γ S₀ τ * (Gᵀ * Γ⁻¹ * G) * P τ -
            P τ * (Gᵀ * Γ⁻¹ * G) * kalmanBucyCov G Γ S₀ τ +
            kalmanBucyCov G Γ S₀ τ * (Δτ • Ω) * kalmanBucyCov G Γ S₀ τ) τ) ∧
      P 1 = Δτ • (kalmanBucyCov G Γ S₀ 1 * Ω * kalmanBucyCov G Γ S₀ 1) ∧ P 1 0 1 ≠ 0 ∧
      (P 1 - (Δτ / 2) • (kalmanBucyCov G Γ S₀ 1 * Ω * kalmanBucyCov G Γ S₀ 1)).PosDef := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := planarCoupledCovFinTwo
  let Scurve : ℝ → Matrix (Fin 2) (Fin 2) ℝ := kalmanBucyCov I₂ I₂ A
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (s * Δτ) • (Scurve s * A * Scurve s)
  have hA : A.PosDef := posDef_planarCoupledCovFinTwo
  have hI₂ : I₂.PosDef := Matrix.PosDef.one
  have hODE (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt Scurve (-Scurve s * (I₂ᵀ * I₂⁻¹ * I₂) * Scurve s) s := by
    have h := hasDerivAt_kalmanBucyCov I₂ hs hA hI₂
    have hAssoc : -kalmanBucyCov I₂ I₂ A s * I₂ᵀ * I₂⁻¹ * I₂ * kalmanBucyCov I₂ I₂ A s =
        -Scurve s * (I₂ᵀ * I₂⁻¹ * I₂) * Scurve s := by simp only [Scurve, Matrix.mul_assoc]
    rwa [hAssoc] at h
  have hPODE (s : ℝ) (hs : 0 ≤ s) : HasDerivAt P
      (-Scurve s * (I₂ᵀ * I₂⁻¹ * I₂) * P s -
        P s * (I₂ᵀ * I₂⁻¹ * I₂) * Scurve s + Scurve s * (Δτ • A) * Scurve s) s :=
    hasDerivAt_smul_cov_mul_const_mul_cov Δτ A (hODE s hs)
  have hP0 : P 0 = 0 := by simp [P]
  have hS1_eq : Scurve 1 = Matrix.of (fun
      | (0 : Fin 2), (0 : Fin 2) => (5 / 8 : ℝ) | 0, 1 => 1 / 8 | 1, 0 => 1 / 8
      | 1, 1 => 5 / 8) := by
    let M3 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 3
    let M3i : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 3 / 8 | 0, 1 => -1 / 8 | 1, 0 => -1 / 8 | 1, 1 => 3 / 8
    have h1A : I₂ + (1 : ℝ) • (I₂ * A * I₂ᵀ) = M3 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [I₂, M3, A, planarCoupledCovFinTwo_apply] <;> norm_num
    have hInv3 : M3⁻¹ = M3i := by
      have hMul : M3 * M3i = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M3, M3i, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hdet3 : IsUnit M3.det := by
        rw [← h1A]; exact (Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_kalmanBucyInnov I₂ zero_le_one hA.posSemidef hI₂).isUnit
      rw [← Matrix.mul_one M3⁻¹, ← hMul, Matrix.nonsing_inv_mul_cancel_left _ _ hdet3]
    change kalmanBucyCov I₂ I₂ A 1 = _; rw [kalmanBucyCov_def, kalmanBucyGain_def, h1A, hInv3]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [I₂, A, M3i, planarCoupledCovFinTwo_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hP1_off : P 1 0 1 ≠ 0 := by
    have hval : P 1 0 1 = Δτ * (23 / 32) := by
      simp only [P, hS1_eq, one_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, A, planarCoupledCovFinTwo_apply, smul_eq_mul]; norm_num
    rw [hval]; positivity
  refine ⟨A, I₂, I₂, A, P, hA, hI₂, hA, planarCoupledCovFinTwo_offDiag_ne_zero,
    planarCoupledCovFinTwo_offDiag_ne_zero, hP0, ?_, ?_, hP1_off, ?_⟩
  · exact fun τ hτ ↦ ⟨posDef_kalmanBucyCov I₂ hτ hA hI₂,
      kalmanBucyCov_planarCoupledCovFinTwo_offDiag_ne_zero hτ,
      kalmanBucyCov_eq_inv_precision I₂ hτ hA hI₂, hODE τ hτ, hPODE τ hτ⟩
  · exact coupled_lyapunov_one_eq_smul_of_const_forcing Δτ A
      (fun s hs ↦ (posDef_kalmanBucyCov I₂ hs.1 hA hI₂).isUnit)
      (fun s hs ↦ hODE s hs.1) (fun s hs ↦ hPODE s hs.1) hP0
  · exact posDef_coupled_lyapunov_one_sub_half_smul hΔτ hA
      (isSymm_kalmanBucyCov I₂ zero_le_one hA hI₂)
      (fun s hs ↦ (posDef_kalmanBucyCov I₂ hs.1 hA hI₂).isUnit)
      (fun s hs ↦ hODE s hs.1) (fun s hs ↦ hPODE s hs.1) hP0
end PlanarWitnesses

end ProbabilityTheory
