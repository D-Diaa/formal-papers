/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.L2OperatorBounds
public import PaperLib.Probability.HypoellipticDiffusion.ExpScheme
public import PaperLib.Probability.HypoellipticDiffusion.ItoProductRule

/-!
# Stochastic Fundamental Matrix Flow, Inverse Flow, and Conditional Covariance

This module develops the clamped forward stochastic fundamental matrix flow $\Phi_t$ and its exact
inverse flow $\Psi_t = \Phi_t^{-1}$ for general linear matrix SDEs
$$d\Phi_t = \Bigl(M + \frac{1}{2}\sum_{k \in \kappa} N_k^2\Bigr)\Phi_t\,dt
  + \sum_{k \in \kappa} N_k \Phi_t\,dW^{(k)}_t, \qquad \Phi_0 = I$$
under two-sided single-step exponential $\ell^2$ growth/coercivity bounds
$e^{-r_{\mathrm{inv}} h}\|v\|_2^2 \le \|E(h,\delta)v\|_2^2 \le e^{r_{\mathrm{fwd}} h}\|v\|_2^2$,
and instantiates the construction to boundary-driven Langevin diffusions
`B : BoundaryLangevinDiffusion ι κ`:

1. **Bounded Itô process and matrix-integral helpers**:
   `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_congr_drift_diff`,
   `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_zero`,
   `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_finsetSum`,
   `PaperLib.ProbabilityTheory.integrableOn_Ioc_nnvolume_of_continuous`,
   `PaperLib.ProbabilityTheory.dotProduct_matrix_integral_mulVec`.
2. **General linear matrix SDE fundamental flows**:
   `PaperLib.ProbabilityTheory.clampedFlowMat`,
   `PaperLib.ProbabilityTheory.clampedInvFlowMat`,
   `PaperLib.ProbabilityTheory.ae_forall_clampedFlowMat_props`,
   `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_clampedFlowMat`,
   `PaperLib.ProbabilityTheory.isBoundedMultiItoProcess_clampedInvFlowMat`,
   `PaperLib.ProbabilityTheory.ae_forall_clampedInvFlowMat_mul_transpose`.
3. **Boundary Langevin instantiation and conditional covariance**:
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.flowMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.invFlowMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.ae_forall_flowMat_props`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.isBoundedMultiItoProcess_flowMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.isBoundedMultiItoProcess_invFlowMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.ae_forall_invFlowMat_mul_transpose`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.gramianMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.covMat`,
   `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.ae_forall_covMat_identity_and_bounds`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.Matrix Filter Topology
open scoped NNReal ENNReal BigOperators Matrix

namespace PaperLib.ProbabilityTheory

section ItoAndIntegralHelpers

variable {κ : Type*} [Fintype κ]

/-- Replacing drift and diffusion of an `IsBoundedMultiItoProcess` by pointwise equal functions
preserves the property. -/
lemma isBoundedMultiItoProcess_congr_drift_diff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a a' : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b b' : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b)
    (ha : ∀ t ω, a t ω = a' t ω) (hb : ∀ k t ω, b k t ω = b' k t ω) :
    IsBoundedMultiItoProcess X X₀ a' b' := by
  have ha' : a = a' := funext fun t ↦ funext (ha t)
  have hb' : b = b' := funext fun k ↦ funext fun t ↦ funext (hb k t)
  subst ha'; subst hb'; exact hX

/-- The identically zero process is an `IsBoundedMultiItoProcess`. -/
lemma isBoundedMultiItoProcess_zero :
    IsBoundedMultiItoProcess (κ := κ) (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  refine ⟨stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const,
    fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩, stronglyMeasurable_const,
    fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩, fun t ↦ ?_⟩
  have hz (k : κ) :
      (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral 0 t =ᵐ[
        multiWienerMeasure κ] 0 :=
    ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral_zero_indist
      (.of_forall (continuous_multiWienerCoord k))).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  have hmi : multiItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hω k
  simp [hmi]

/-- Finite sum of `IsBoundedMultiItoProcess` processes. -/
lemma isBoundedMultiItoProcess_finsetSum {α : Type*} (s : Finset α)
    {X : α → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : α → MultiWienerSpace κ → ℝ}
    {a : α → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : α → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (h : ∀ i ∈ s, IsBoundedMultiItoProcess (X i) (X₀ i) (a i) (b i)) :
    IsBoundedMultiItoProcess (fun t ω ↦ ∑ i ∈ s, X i t ω) (fun ω ↦ ∑ i ∈ s, X₀ i ω)
      (fun t ω ↦ ∑ i ∈ s, a i t ω) (fun k t ω ↦ ∑ i ∈ s, b i k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isBoundedMultiItoProcess_zero (κ := κ)
  | insert i s' hi ih =>
    have h1 := h i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

/-- Dense countable sequence of rational times `(n : ℝ) / (k + 1)` in `ℝ≥0`. -/
private def ratTime (n k : ℕ) : ℝ≥0 :=
  ⟨(n : ℝ) / ((k : ℝ) + 1), by positivity⟩

private lemma tendsto_ratTime_floor (t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ratTime (Nat.floor (((k : ℝ) + 1) * (t : ℝ))) k) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfl_le : (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) ≤ ((k : ℝ) + 1) * (t : ℝ) :=
    Nat.floor_le (by positivity)
  have hlt_fl : ((k : ℝ) + 1) * (t : ℝ) < (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiv_le : (ratTime (Nat.floor (((k : ℝ) + 1) * (t : ℝ))) k : ℝ) ≤ (t : ℝ) := by
    change (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) / ((k : ℝ) + 1) ≤ (t : ℝ)
    exact (div_le_iff₀ hk1).mpr (by linarith)
  have hsub_lt : (t : ℝ) - (ratTime (Nat.floor (((k : ℝ) + 1) * (t : ℝ))) k : ℝ) <
      1 / ((k : ℝ) + 1) := by
    change (t : ℝ) - (Nat.floor (((k : ℝ) + 1) * (t : ℝ)) : ℝ) / ((k : ℝ) + 1) <
      1 / ((k : ℝ) + 1)
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hk1]
    linarith
  have hinv_lt : 1 / ((k : ℝ) + 1) < ε := by
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : ε⁻¹ < (k : ℝ) + 1 := by linarith
    rw [one_div, inv_lt_comm₀ hk1 hε]
    exact h1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hdiv_le), neg_sub]
  exact hsub_lt.trans hinv_lt

/-- A continuous function `ℝ≥0 → ℝ` is `IntegrableOn` every `Set.Ioc 0 t` for `TauCeti.nnvolume`.
-/
lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 t) TauCeti.nnvolume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hf.continuousOn
  refine IntegrableOn.of_bound (by simp [TauCeti.nnvolume_Ioc]) hf.aestronglyMeasurable M ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hM s ⟨zero_le, hs.2⟩

private lemma continuous_mul_const_mul_transpose {ι : Type*} [Fintype ι]
    {A : ℝ≥0 → Matrix ι ι ℝ} (hA : Continuous A) (M : Matrix ι ι ℝ) :
    Continuous (fun s : ℝ≥0 ↦ A s * M * (A s)ᵀ) := by
  have hent (p q : ι) : Continuous (fun s : ℝ≥0 ↦ A s p q) :=
    (continuous_apply q).comp ((continuous_apply p).comp hA)
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

/-- Quadratic form of a matrix integral `Matrix.of fun a b ↦ ∫ s in Ioc 0 t, A s a b` equals the
integral of the quadratic form when `A` is continuous. -/
lemma dotProduct_matrix_integral_mulVec {ι : Type*} [Fintype ι]
    {A : ℝ≥0 → Matrix ι ι ℝ} (hA : Continuous A) (t : ℝ≥0) (v : ι → ℝ) :
    dotProduct v ((Matrix.of fun a b ↦ ∫ s in Set.Ioc 0 t, A s a b ∂TauCeti.nnvolume).mulVec v) =
      ∫ s in Set.Ioc 0 t, dotProduct v ((A s).mulVec v) ∂TauCeti.nnvolume := by
  have hint (a b : ι) : IntegrableOn (fun s ↦ A s a b) (Set.Ioc 0 t) TauCeti.nnvolume :=
    integrableOn_Ioc_nnvolume_of_continuous
      ((continuous_apply b).comp ((continuous_apply a).comp hA)) t
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hinner (a : ι) : ∑ b : ι, (∫ s in Set.Ioc 0 t, A s a b ∂TauCeti.nnvolume) * v b =
      ∫ s in Set.Ioc 0 t, ∑ b : ι, A s a b * v b ∂TauCeti.nnvolume := by
    simp_rw [← integral_mul_const]
    exact (integral_finsetSum Finset.univ fun b _ ↦ (hint a b).mul_const _).symm
  simp_rw [hinner, ← integral_const_mul]
  exact (integral_finsetSum Finset.univ fun a _ ↦
    (integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).mul_const _).const_mul _).symm

end ItoAndIntegralHelpers

section GeneralExpSchemeAlgebra

open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Single-step matrix of the transposed inverse exponential scheme associated to
`(-Mᵀ, fun k ↦ -(N k)ᵀ)` equals `(exp (-(h • M + ∑ k, δ k • N k)))ᵀ`. -/
lemma expStepMat_neg_transpose_eq (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (h : ℝ) (δ : κ → ℝ) :
    expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ =
      (NormedSpace.exp (-(h • M + ∑ k : κ, δ k • N k)))ᵀ := by
  rw [expStepMat_def, ← Matrix.exp_transpose]
  congr 1
  rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sum,
    smul_neg, neg_add]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_smul, smul_neg]

/-- Two-sided $\ell^2$ operator-norm bounds for the transposed inverse single-step matrix
`expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ` from two-sided $\ell^2$ bounds on `expStepMat M N h δ`.
-/
lemma dotProduct_expStepMat_neg_transpose_bounds (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv h : ℝ} (δ : κ → ℝ)
    (hFwd : ∀ w : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec w) ((expStepMat M N h δ).mulVec w) ≤
        Real.exp (rFwd * h) * dotProduct w w)
    (hInv : ∀ w : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct w w ≤
        dotProduct ((expStepMat M N h δ).mulVec w) ((expStepMat M N h δ).mulVec w))
    (v : ι → ℝ) :
    Real.exp (-(rFwd * h)) * dotProduct v v ≤
        dotProduct ((expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ).mulVec v)
          ((expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ).mulVec v) ∧
      dotProduct ((expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ).mulVec v)
          ((expStepMat (-Mᵀ) (fun k ↦ -(N k)ᵀ) h δ).mulVec v) ≤
        Real.exp (rInv * h) * dotProduct v v := by
  rw [expStepMat_neg_transpose_eq]
  set A := h • M + ∑ k : κ, δ k • N k
  have hEA_fwd (w : ι → ℝ) :
      dotProduct ((NormedSpace.exp A).mulVec w) ((NormedSpace.exp A).mulVec w) ≤
        Real.exp (rFwd * h) * dotProduct w w := by
    simpa only [expStepMat_def] using hFwd w
  have hEA_inv (w : ι → ℝ) :
      Real.exp (-(rInv * h)) * dotProduct w w ≤
        dotProduct ((NormedSpace.exp A).mulVec w) ((NormedSpace.exp A).mulVec w) := by
    simpa only [expStepMat_def] using hInv w
  have hEA_tr_fwd := dotProduct_transpose_mulVec_le_of_mulVec_le hEA_fwd
  have hEneg_tr_ub : ∀ u : ι → ℝ,
      dotProduct ((NormedSpace.exp (-A))ᵀ.mulVec u) ((NormedSpace.exp (-A))ᵀ.mulVec u) ≤
        Real.exp (rInv * h) * dotProduct u u := by
    have hEneg_ub : ∀ u : ι → ℝ,
        dotProduct ((NormedSpace.exp (-A)).mulVec u) ((NormedSpace.exp (-A)).mulVec u) ≤
          Real.exp (rInv * h) * dotProduct u u := by
      intro u
      set z : ι → ℝ := (NormedSpace.exp (-A)).mulVec u
      have hz : (NormedSpace.exp A).mulVec z = u := by
        simp only [z, Matrix.mulVec_mulVec]
        rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
          NormedSpace.exp_zero, Matrix.one_mulVec]
      have h1 := hEA_inv z
      rw [hz] at h1
      calc dotProduct z z
          = Real.exp (rInv * h) * (Real.exp (-(rInv * h)) * dotProduct z z) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (rInv * h) * dotProduct u u :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    exact dotProduct_transpose_mulVec_le_of_mulVec_le hEneg_ub
  have hEneg_tr_lb :
      Real.exp (-(rFwd * h)) * dotProduct v v ≤
        dotProduct ((NormedSpace.exp (-A))ᵀ.mulVec v) ((NormedSpace.exp (-A))ᵀ.mulVec v) := by
    set w : ι → ℝ := (NormedSpace.exp (-A))ᵀ.mulVec v
    have hw : (NormedSpace.exp A)ᵀ.mulVec w = v := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left, neg_add_cancel,
        NormedSpace.exp_zero, Matrix.transpose_one, Matrix.one_mulVec]
    have h1 := hEA_tr_fwd w
    rw [hw] at h1
    calc Real.exp (-(rFwd * h)) * dotProduct v v
        ≤ Real.exp (-(rFwd * h)) * (Real.exp (rFwd * h) * dotProduct w w) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = dotProduct w w := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨hEneg_tr_lb, hEneg_tr_ub v⟩

omit [DecidableEq ι] in
/-- Transpose of the adjoint Itô drift matrix `-M + (1/2) • ∑ k, N k * N k` equals the Itô drift
matrix associated to `(-Mᵀ, fun k ↦ -(N k)ᵀ)`. -/
lemma adjItoDriftMat_transpose_eq (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) :
    (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ =
      (-Mᵀ) + (1 / 2 : ℝ) • ∑ k : κ, (-(N k)ᵀ) * (-(N k)ᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, neg_mul_neg]

/-- Exact discrete invertibility between the forward exponential scheme `expScheme M N` and the
transposed inverse scheme `expScheme (-Mᵀ) (fun k ↦ -(N k)ᵀ)` at every step `(T, n, j, ω)`. -/
lemma expScheme_inv_mul_eq_one (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n j : ℕ) (ω : MultiWienerSpace κ) :
    (expScheme (-Mᵀ) (fun k ↦ -(N k)ᵀ) T n j ω)ᵀ * expScheme M N T n j ω = 1 := by
  induction j with
  | zero => simp [expScheme_zero]
  | succ j ih =>
    rw [expScheme_succ, expScheme_succ, expStepMat_neg_transpose_eq, expStepMat_def,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    set A := ((T : ℝ) / (2 : ℝ) ^ n) • M +
      ∑ k : κ, wienerIncr (dyadicTime T n j) (dyadicTime T n (j + 1)) ω k • N k
    have hinv : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
      rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    calc (expScheme (-Mᵀ) (fun k ↦ -(N k)ᵀ) T n j ω)ᵀ * NormedSpace.exp (-A) *
            (NormedSpace.exp A * expScheme M N T n j ω)
        = (expScheme (-Mᵀ) (fun k ↦ -(N k)ᵀ) T n j ω)ᵀ *
            (NormedSpace.exp (-A) * NormedSpace.exp A) * expScheme M N T n j ω := by
          simp only [Matrix.mul_assoc]
      _ = (expScheme (-Mᵀ) (fun k ↦ -(N k)ᵀ) T n j ω)ᵀ * expScheme M N T n j ω := by
          rw [hinv, Matrix.mul_one]
      _ = 1 := ih

end GeneralExpSchemeAlgebra

section GeneralClampedFlows

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Clamped forward stochastic fundamental matrix flow $\Phi_t(\omega)$ for the linear matrix
SDE with Stratonovich drift `M`, diffusion family `N`, and exponential $\ell^2$ growth rate `rFwd`:
entries are clamped to $[-\exp(\frac{r_{\mathrm{fwd}}}{2} t), \exp(\frac{r_{\mathrm{fwd}}}{2} t)]$
to enforce deterministic local boundedness while remaining indistinguishable from
`linearMatrixSDE (M + (1/2) • ∑ k, N k * N k) N`. -/
@[expose]
def clampedFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rFwd : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦
    let R := Real.exp ((rFwd / 2) * (t : ℝ))
    let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    max (-R) (min R (linearMatrixSDE D N t ω a b))

/-- Clamped inverse stochastic fundamental matrix flow $\Psi_t(\omega) = \Phi_t(\omega)^{-1}$ for
the linear matrix SDE `(M, N)` with inverse exponential $\ell^2$ growth rate `rInv`: entries are
clamped to $[-\exp(\frac{r_{\mathrm{inv}}}{2} t), \exp(\frac{r_{\mathrm{inv}}}{2} t)]$ while
remaining indistinguishable from
`(linearMatrixSDE (-M + (1/2) • ∑ k, N k * N k)ᵀ (fun k ↦ -(N k)ᵀ))ᵀ`. -/
@[expose]
def clampedInvFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rInv : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦
    let R := Real.exp ((rInv / 2) * (t : ℝ))
    let DAdjT : Matrix ι ι ℝ := (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ
    max (-R) (min R (linearMatrixSDE DAdjT (fun k ↦ -(N k)ᵀ) t ω b a))

/-- Entrywise unfolding lemma for `PaperLib.ProbabilityTheory.clampedFlowMat`. -/
lemma clampedFlowMat_apply (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rFwd : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    clampedFlowMat M N rFwd t ω a b =
      max (-Real.exp ((rFwd / 2) * (t : ℝ)))
        (min (Real.exp ((rFwd / 2) * (t : ℝ)))
          (linearMatrixSDE (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N t ω a b)) := rfl

/-- Entrywise unfolding lemma for `PaperLib.ProbabilityTheory.clampedInvFlowMat`. -/
lemma clampedInvFlowMat_apply (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rInv : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    clampedInvFlowMat M N rInv t ω a b =
      max (-Real.exp ((rInv / 2) * (t : ℝ)))
        (min (Real.exp ((rInv / 2) * (t : ℝ)))
          (linearMatrixSDE (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ
            (fun k ↦ -(N k)ᵀ) t ω b a)) := rfl

/-- Deterministic local entrywise bound `|clampedFlowMat M N rFwd t ω a b| ≤ exp ((rFwd / 2) * t)`.
-/
lemma abs_clampedFlowMat_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rFwd : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    |clampedFlowMat M N rFwd t ω a b| ≤ Real.exp ((rFwd / 2) * (t : ℝ)) := by
  rw [clampedFlowMat_apply, abs_le]
  have hR : 0 ≤ Real.exp ((rFwd / 2) * (t : ℝ)) := (Real.exp_pos _).le
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Deterministic local entrywise bound
`|clampedInvFlowMat M N rInv t ω a b| ≤ exp ((rInv / 2) * t)`. -/
lemma abs_clampedInvFlowMat_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (rInv : ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    |clampedInvFlowMat M N rInv t ω a b| ≤ Real.exp ((rInv / 2) * (t : ℝ)) := by
  rw [clampedInvFlowMat_apply, abs_le]
  have hR : 0 ≤ Real.exp ((rInv / 2) * (t : ℝ)) := (Real.exp_pos _).le
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Strong predictability of every entry of `clampedFlowMat M N rFwd`. -/
lemma isStronglyPredictable_clampedFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (rFwd : ℝ) (a b : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ clampedFlowMat M N rFwd t ω a b) := by
  have hR_cont : Continuous (fun t : ℝ≥0 ↦ Real.exp ((rFwd / 2) * (t : ℝ))) := by fun_prop
  have hR_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun (t : ℝ≥0) (_ : MultiWienerSpace κ) ↦ Real.exp ((rFwd / 2) * (t : ℝ))) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable]
      (fun p : ℝ≥0 × MultiWienerSpace κ ↦ Real.exp ((rFwd / 2) * (p.1 : ℝ)))
    exact (hR_cont.measurable.comp
      ((multiWienerFiltration κ).measurable_fst_predictable)).stronglyMeasurable
  have hY_pred := isStronglyPredictable_linearMatrixSDE
    (M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k) N a b
  have hclamp : Continuous (fun p : ℝ × ℝ ↦ max (-p.1) (min p.1 p.2)) := by fun_prop
  exact hclamp.comp_stronglyMeasurable (hR_pred.prodMk hY_pred)

/-- Strong predictability of every entry of `clampedInvFlowMat M N rInv`. -/
lemma isStronglyPredictable_clampedInvFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (rInv : ℝ) (a b : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ clampedInvFlowMat M N rInv t ω a b) := by
  have hR_cont : Continuous (fun t : ℝ≥0 ↦ Real.exp ((rInv / 2) * (t : ℝ))) := by fun_prop
  have hR_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun (t : ℝ≥0) (_ : MultiWienerSpace κ) ↦ Real.exp ((rInv / 2) * (t : ℝ))) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable]
      (fun p : ℝ≥0 × MultiWienerSpace κ ↦ Real.exp ((rInv / 2) * (p.1 : ℝ)))
    exact (hR_cont.measurable.comp
      ((multiWienerFiltration κ).measurable_fst_predictable)).stronglyMeasurable
  have hZ_pred := isStronglyPredictable_linearMatrixSDE
    (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ (fun k ↦ -(N k)ᵀ) b a
  have hclamp : Continuous (fun p : ℝ × ℝ ↦ max (-p.1) (min p.1 p.2)) := by fun_prop
  exact hclamp.comp_stronglyMeasurable (hR_pred.prodMk hZ_pred)

private lemma ae_fixed_time_raw_bounds (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v))
    (t : ℝ≥0) :
    let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    let DAdjT : Matrix ι ι ℝ := (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ
    let N' : κ → Matrix ι ι ℝ := fun k ↦ -(N k)ᵀ
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      (linearMatrixSDE DAdjT N' t ω)ᵀ * linearMatrixSDE D N t ω = 1 ∧
      linearMatrixSDE D N t ω * (linearMatrixSDE DAdjT N' t ω)ᵀ = 1 ∧
      (∀ v : ι → ℝ,
        dotProduct ((linearMatrixSDE D N t ω).mulVec v)
          ((linearMatrixSDE D N t ω).mulVec v) ≤
          Real.exp (rFwd * (t : ℝ)) * dotProduct v v) ∧
      (∀ v : ι → ℝ,
        dotProduct ((linearMatrixSDE DAdjT N' t ω).mulVec v)
          ((linearMatrixSDE DAdjT N' t ω).mulVec v) ≤
          Real.exp (rInv * (t : ℝ)) * dotProduct v v) := by
  intro D DAdjT N'
  have hinv_growth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat (-Mᵀ) N' h δ).mulVec v)
        ((expStepMat (-Mᵀ) N' h δ).mulVec v) ≤ Real.exp (rInv * h) * dotProduct v v :=
    fun {h} hh δ v ↦
      (dotProduct_expStepMat_neg_transpose_bounds M N δ (hFwd hh δ) (hInv hh δ) v).2
  have hlim_fwd := ae_tendsto_expScheme_linearMatrixSDE M N hrFwd hFwd t
  have hlim_inv := ae_tendsto_expScheme_linearMatrixSDE (-Mᵀ) N' hrInv hinv_growth t
  change ∀ᵐ ω ∂(multiWienerMeasure κ), Tendsto (fun n ↦ expScheme M N t n (2 ^ n) ω) atTop
      (𝓝 (linearMatrixSDE D N t ω)) at hlim_fwd
  rw [← adjItoDriftMat_transpose_eq M N] at hlim_inv
  change ∀ᵐ ω ∂(multiWienerMeasure κ),
      Tendsto (fun n ↦ expScheme (-Mᵀ) N' t n (2 ^ n) ω) atTop
        (𝓝 (linearMatrixSDE DAdjT N' t ω)) at hlim_inv
  filter_upwards [hlim_fwd, hlim_inv] with ω hΦ hZ
  have hmul_lim : Tendsto
      (fun n ↦ (expScheme (-Mᵀ) N' t n (2 ^ n) ω)ᵀ * expScheme M N t n (2 ^ n) ω)
      atTop (𝓝 ((linearMatrixSDE DAdjT N' t ω)ᵀ * linearMatrixSDE D N t ω)) := by
    have hZ' : Tendsto (fun n ↦ (expScheme (-Mᵀ) N' t n (2 ^ n) ω)ᵀ) atTop
        (𝓝 (linearMatrixSDE DAdjT N' t ω)ᵀ) :=
      tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hZ b) a
    have hcont_mul : Continuous (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    exact hcont_mul.continuousAt.tendsto.comp (hZ'.prodMk_nhds hΦ)
  have hprod1 : (linearMatrixSDE DAdjT N' t ω)ᵀ * linearMatrixSDE D N t ω = 1 :=
    tendsto_nhds_unique hmul_lim
      (tendsto_const_nhds.congr fun n ↦ (expScheme_inv_mul_eq_one M N t n (2 ^ n) ω).symm)
  have hprod2 : linearMatrixSDE D N t ω * (linearMatrixSDE DAdjT N' t ω)ᵀ = 1 :=
    mul_eq_one_comm.mp hprod1
  have hcont_quad (v : ι → ℝ) :
      Continuous (fun A : Matrix ι ι ℝ ↦ dotProduct (A.mulVec v) (A.mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  refine ⟨hprod1, hprod2, fun v ↦ ?_, fun v ↦ ?_⟩
  · refine le_of_tendsto ((hcont_quad v).continuousAt.tendsto.comp hΦ) (.of_forall fun n ↦ ?_)
    have hle := dotProduct_expScheme_mulVec_le M N hFwd t n le_rfl ω v
    rw [dyadicTime_last] at hle; exact hle
  · refine le_of_tendsto ((hcont_quad v).continuousAt.tendsto.comp hZ) (.of_forall fun n ↦ ?_)
    have hle := dotProduct_expScheme_mulVec_le (-Mᵀ) N' hinv_growth t n le_rfl ω v
    rw [dyadicTime_last] at hle; exact hle

/-- **Simultaneous sample-path properties of `clampedFlowMat` and `clampedInvFlowMat`** for a
general linear matrix SDE `(M, N)` under arbitrary exponential $\ell^2$ growth/contraction rates
`rFwd, rInv ≥ 0`: for a.e. `ω`, sample paths are continuous, coincide with `linearMatrixSDE`,
satisfy $\Psi_t \Phi_t = \Phi_t \Psi_t = I$, and satisfy two-sided $\ell^2$ growth/coercivity
bounds simultaneously for all $t \in \mathbb{R}_{\ge 0}$ and $v \in \mathbb{R}^\iota$. -/
theorem ae_forall_clampedFlowMat_props (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v)) :
    let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    let DAdjT : Matrix ι ι ℝ := (-M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k)ᵀ
    let N' : κ → Matrix ι ι ℝ := fun k ↦ -(N k)ᵀ
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ clampedFlowMat M N rFwd t ω) ∧
      Continuous (fun t : ℝ≥0 ↦ clampedInvFlowMat M N rInv t ω) ∧
      (∀ t : ℝ≥0, clampedFlowMat M N rFwd t ω = linearMatrixSDE D N t ω) ∧
      (∀ t : ℝ≥0, clampedInvFlowMat M N rInv t ω = (linearMatrixSDE DAdjT N' t ω)ᵀ) ∧
      (∀ t : ℝ≥0, clampedInvFlowMat M N rInv t ω * clampedFlowMat M N rFwd t ω = 1 ∧
        clampedFlowMat M N rFwd t ω * clampedInvFlowMat M N rInv t ω = 1) ∧
      (∀ (t : ℝ≥0) (v : ι → ℝ),
        Real.exp (-(rInv * (t : ℝ))) * dotProduct v v ≤
          dotProduct ((clampedFlowMat M N rFwd t ω).mulVec v)
            ((clampedFlowMat M N rFwd t ω).mulVec v) ∧
        dotProduct ((clampedFlowMat M N rFwd t ω).mulVec v)
            ((clampedFlowMat M N rFwd t ω).mulVec v) ≤
          Real.exp (rFwd * (t : ℝ)) * dotProduct v v ∧
        dotProduct ((clampedFlowMat M N rFwd t ω)ᵀ.mulVec v)
            ((clampedFlowMat M N rFwd t ω)ᵀ.mulVec v) ≤
          Real.exp (rFwd * (t : ℝ)) * dotProduct v v) ∧
      (∀ (t : ℝ≥0) (v : ι → ℝ),
        Real.exp (-(rFwd * (t : ℝ))) * dotProduct v v ≤
          dotProduct ((clampedInvFlowMat M N rInv t ω).mulVec v)
            ((clampedInvFlowMat M N rInv t ω).mulVec v) ∧
        dotProduct ((clampedInvFlowMat M N rInv t ω).mulVec v)
            ((clampedInvFlowMat M N rInv t ω).mulVec v) ≤
          Real.exp (rInv * (t : ℝ)) * dotProduct v v) := by
  intro D DAdjT N'
  have hcont_fwd : ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ linearMatrixSDE D N t ω) := by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      ae_continuous_linearMatrixSDE D N a b] with ω hω
    exact continuous_pi fun a ↦ continuous_pi fun b ↦ hω a b
  have hcont_inv : ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ linearMatrixSDE DAdjT N' t ω) := by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      ae_continuous_linearMatrixSDE DAdjT N' a b] with ω hω
    exact continuous_pi fun a ↦ continuous_pi fun b ↦ hω a b
  have hrat : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ n k : ℕ,
      (linearMatrixSDE DAdjT N' (ratTime n k) ω)ᵀ * linearMatrixSDE D N (ratTime n k) ω = 1 ∧
      linearMatrixSDE D N (ratTime n k) ω * (linearMatrixSDE DAdjT N' (ratTime n k) ω)ᵀ = 1 ∧
      (∀ v : ι → ℝ,
        dotProduct ((linearMatrixSDE D N (ratTime n k) ω).mulVec v)
          ((linearMatrixSDE D N (ratTime n k) ω).mulVec v) ≤
          Real.exp (rFwd * (ratTime n k : ℝ)) * dotProduct v v) ∧
      (∀ v : ι → ℝ,
        dotProduct ((linearMatrixSDE DAdjT N' (ratTime n k) ω).mulVec v)
          ((linearMatrixSDE DAdjT N' (ratTime n k) ω).mulVec v) ≤
          Real.exp (rInv * (ratTime n k : ℝ)) * dotProduct v v) :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      ae_fixed_time_raw_bounds M N hrFwd hrInv hFwd hInv (ratTime n k)
  filter_upwards [hcont_fwd, hcont_inv, hrat] with ω hcΦ hcZ hq
  let Φr (t : ℝ≥0) := linearMatrixSDE D N t ω
  let Zr (t : ℝ≥0) := linearMatrixSDE DAdjT N' t ω
  have hcont_quad (v : ι → ℝ) :
      Continuous (fun A : Matrix ι ι ℝ ↦ dotProduct (A.mulVec v) (A.mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hcont_mul : Continuous (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ p.1 * p.2) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.mul_apply]; fun_prop
  have hcZT : Continuous (fun t : ℝ≥0 ↦ (Zr t)ᵀ) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply a).comp ((continuous_apply b).comp hcZ)
  have hall_raw (t : ℝ≥0) :
      (Zr t)ᵀ * Φr t = 1 ∧ Φr t * (Zr t)ᵀ = 1 ∧
      (∀ v : ι → ℝ, dotProduct ((Φr t).mulVec v) ((Φr t).mulVec v) ≤
        Real.exp (rFwd * (t : ℝ)) * dotProduct v v) ∧
      (∀ v : ι → ℝ, dotProduct ((Zr t).mulVec v) ((Zr t).mulVec v) ≤
        Real.exp (rInv * (t : ℝ)) * dotProduct v v) := by
    let seq (k : ℕ) : ℝ≥0 := ratTime (Nat.floor (((k : ℝ) + 1) * (t : ℝ))) k
    have hseq : Tendsto seq atTop (𝓝 t) := tendsto_ratTime_floor t
    have h1 : (Zr t)ᵀ * Φr t = 1 :=
      tendsto_nhds_unique
        ((hcont_mul.comp (hcZT.prodMk hcΦ)).continuousAt.tendsto.comp hseq)
        (tendsto_const_nhds.congr fun k ↦ (hq _ k).1.symm)
    have h2 : Φr t * (Zr t)ᵀ = 1 := mul_eq_one_comm.mp h1
    refine ⟨h1, h2, fun v ↦ ?_, fun v ↦ ?_⟩
    · have hrhs : Continuous (fun s : ℝ≥0 ↦
          Real.exp (rFwd * (s : ℝ)) * dotProduct v v) := by fun_prop
      exact le_of_tendsto_of_tendsto (((hcont_quad v).comp hcΦ).continuousAt.tendsto.comp hseq)
        (hrhs.continuousAt.tendsto.comp hseq) (.of_forall fun k ↦ (hq _ k).2.2.1 v)
    · have hrhs : Continuous (fun s : ℝ≥0 ↦
          Real.exp (rInv * (s : ℝ)) * dotProduct v v) := by fun_prop
      exact le_of_tendsto_of_tendsto (((hcont_quad v).comp hcZ).continuousAt.tendsto.comp hseq)
        (hrhs.continuousAt.tendsto.comp hseq) (.of_forall fun k ↦ (hq _ k).2.2.2 v)
  have hΦ_eq (t : ℝ≥0) : clampedFlowMat M N rFwd t ω = Φr t := by
    ext a b
    rw [clampedFlowMat_apply]
    have hab : |Φr t a b| ≤ Real.exp ((rFwd / 2) * (t : ℝ)) := by
      have h1 := abs_entry_le_sqrt_of_mulVec_le (hall_raw t).2.2.1 a b
      have hsqrt : Real.sqrt (Real.exp (rFwd * (t : ℝ))) =
          Real.exp ((rFwd / 2) * (t : ℝ)) := by
        rw [← Real.exp_half]; congr 1; ring
      simpa only [hsqrt] using h1
    rw [abs_le] at hab
    change max _ (min _ (Φr t a b)) = Φr t a b
    rw [min_eq_right hab.2, max_eq_right hab.1]
  have hΨ_eq (t : ℝ≥0) : clampedInvFlowMat M N rInv t ω = (Zr t)ᵀ := by
    ext a b
    rw [clampedInvFlowMat_apply]
    have hZT_bound : ∀ v : ι → ℝ, dotProduct ((Zr t)ᵀ.mulVec v) ((Zr t)ᵀ.mulVec v) ≤
        Real.exp (rInv * (t : ℝ)) * dotProduct v v :=
      dotProduct_transpose_mulVec_le_of_mulVec_le (hall_raw t).2.2.2
    have hab : |(Zr t)ᵀ a b| ≤ Real.exp ((rInv / 2) * (t : ℝ)) := by
      have h1 := abs_entry_le_sqrt_of_mulVec_le hZT_bound a b
      have hsqrt : Real.sqrt (Real.exp (rInv * (t : ℝ))) =
          Real.exp ((rInv / 2) * (t : ℝ)) := by
        rw [← Real.exp_half]; congr 1; ring
      simpa only [hsqrt] using h1
    rw [abs_le] at hab
    change max _ (min _ ((Zr t)ᵀ a b)) = (Zr t)ᵀ a b
    rw [min_eq_right hab.2, max_eq_right hab.1]
  have hcΦ' : Continuous (fun t : ℝ≥0 ↦ clampedFlowMat M N rFwd t ω) := by
    simpa only [funext hΦ_eq] using hcΦ
  have hcΨ' : Continuous (fun t : ℝ≥0 ↦ clampedInvFlowMat M N rInv t ω) := by
    simpa only [funext hΨ_eq] using hcZT
  refine ⟨hcΦ', hcΨ', hΦ_eq, hΨ_eq, fun t ↦ by
    rw [hΦ_eq t, hΨ_eq t]; exact ⟨(hall_raw t).1, (hall_raw t).2.1⟩, fun t v ↦ ?_, fun t v ↦ ?_⟩
  · rw [hΦ_eq t]
    have hup := (hall_raw t).2.2.1
    have hZT := dotProduct_transpose_mulVec_le_of_mulVec_le (hall_raw t).2.2.2
    have hlo : Real.exp (-(rInv * (t : ℝ))) * dotProduct v v ≤
        dotProduct ((Φr t).mulVec v) ((Φr t).mulVec v) := by
      have h1 : dotProduct v v ≤ Real.exp (rInv * (t : ℝ)) *
          dotProduct ((Φr t).mulVec v) ((Φr t).mulVec v) := by
        have hv : (Zr t)ᵀ.mulVec ((Φr t).mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, (hall_raw t).1, Matrix.one_mulVec]
        simpa only [hv] using hZT ((Φr t).mulVec v)
      calc Real.exp (-(rInv * (t : ℝ))) * dotProduct v v
          ≤ Real.exp (-(rInv * (t : ℝ))) *
              (Real.exp (rInv * (t : ℝ)) *
                dotProduct ((Φr t).mulVec v) ((Φr t).mulVec v)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = dotProduct ((Φr t).mulVec v) ((Φr t).mulVec v) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have htr := dotProduct_transpose_mulVec_le_of_mulVec_le hup v
    exact ⟨hlo, hup v, htr⟩
  · rw [hΨ_eq t]
    have hZT := dotProduct_transpose_mulVec_le_of_mulVec_le (hall_raw t).2.2.2 v
    have hlo : Real.exp (-(rFwd * (t : ℝ))) * dotProduct v v ≤
        dotProduct ((Zr t)ᵀ.mulVec v) ((Zr t)ᵀ.mulVec v) := by
      have h1 : dotProduct v v ≤ Real.exp (rFwd * (t : ℝ)) *
          dotProduct ((Zr t)ᵀ.mulVec v) ((Zr t)ᵀ.mulVec v) := by
        have hv : (Φr t).mulVec ((Zr t)ᵀ.mulVec v) = v := by
          rw [Matrix.mulVec_mulVec, (hall_raw t).2.1, Matrix.one_mulVec]
        simpa only [hv] using (hall_raw t).2.2.1 ((Zr t)ᵀ.mulVec v)
      calc Real.exp (-(rFwd * (t : ℝ))) * dotProduct v v
          ≤ Real.exp (-(rFwd * (t : ℝ))) *
              (Real.exp (rFwd * (t : ℝ)) *
                dotProduct ((Zr t)ᵀ.mulVec v) ((Zr t)ᵀ.mulVec v)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = dotProduct ((Zr t)ᵀ.mulVec v) ((Zr t)ᵀ.mulVec v) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact ⟨hlo, hZT⟩

/-- Every entry of `clampedFlowMat M N rFwd` is a locally bounded multi-Brownian Itô process
solving $d\Phi_t = D \Phi_t \, dt + \sum_k N_k \Phi_t \, dW^{(k)}_t$ with $\Phi_0 = I$. -/
theorem isBoundedMultiItoProcess_clampedFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v))
    (a b : ι) :
    let D : Matrix ι ι ℝ := M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    IsBoundedMultiItoProcess (fun t ω ↦ clampedFlowMat M N rFwd t ω a b)
      (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
      (fun s ω ↦ (D * clampedFlowMat M N rFwd s ω) a b)
      (fun k s ω ↦ (N k * clampedFlowMat M N rFwd s ω) a b) := by
  intro D
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Φ := clampedFlowMat M N rFwd
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hr_nn : 0 ≤ rFwd / 2 := by positivity
  have hpred_Φ (p q : ι) := isStronglyPredictable_clampedFlowMat M N rFwd p q
  have hpred_mul (C : Matrix ι ι ℝ) :
      IsStronglyPredictable ℱ (fun s ω ↦ (C * Φ s ω) a b) := by
    have hrew : (fun s ω ↦ (C * Φ s ω) a b) =
        fun s ω ↦ ∑ c : ι, C a c * Φ s ω c b :=
      funext fun s ↦ funext fun ω ↦ by simp [Matrix.mul_apply]
    rw [hrew]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ (hpred_Φ c b).const_mul _
  have hR_mono (T s : ℝ≥0) (hs : s ≤ T) :
      Real.exp ((rFwd / 2) * (s : ℝ)) ≤ Real.exp ((rFwd / 2) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hr_nn)
  have hbdd_mul (C : Matrix ι ι ℝ) :
      ∀ T : ℝ≥0, ∃ K : ℝ, ∀ s ≤ T, ∀ ω, |(C * Φ s ω) a b| ≤ K := fun T ↦
    ⟨Real.exp ((rFwd / 2) * (T : ℝ)) * ∑ c : ι, |C a c|, fun s hs ω ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, mul_comm (|C a c|)]
      exact mul_le_mul_of_nonneg_right
        ((abs_clampedFlowMat_le M N rFwd s ω c b).trans (hR_mono T s hs)) (abs_nonneg _)⟩
  have hprops := ae_forall_clampedFlowMat_props M N hrFwd hrInv hFwd hInv
  refine ⟨hpred_Φ a b, ?_,
    fun T ↦ ⟨Real.exp ((rFwd / 2) * (T : ℝ)),
      fun s hs ω ↦ (abs_clampedFlowMat_le M N rFwd s ω a b).trans (hR_mono T s hs)⟩,
    hpred_mul D, hbdd_mul D, fun k ↦ hpred_mul (N k), ?_, ?_⟩
  · filter_upwards [hprops] with ω hω
    exact (continuous_apply b).comp ((continuous_apply a).comp hω.1)
  · intro T
    refine ⟨Real.exp ((rFwd / 2) * (T : ℝ)) * ∑ k : κ, ∑ c : ι, |N k a c|,
      fun k s hs ω ↦ ?_⟩
    rw [Matrix.mul_apply]
    have h1 : |∑ c : ι, N k a c * Φ s ω c b| ≤
        Real.exp ((rFwd / 2) * (T : ℝ)) * ∑ c : ι, |N k a c| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul, mul_comm (|N k a c|)]
      exact mul_le_mul_of_nonneg_right
        ((abs_clampedFlowMat_le M N rFwd s ω c b).trans (hR_mono T s hs)) (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun l : κ ↦ ∑ c : ι, |N l a c|)
        (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
      (Real.exp_pos _).le)
  · intro t
    have hito_eq (k : κ) :
        (hW k).itoIntegral (fun s ω ↦ (N k * linearMatrixSDE D N s ω) a b) t =ᵐ[P]
          (hW k).itoIntegral (fun s ω ↦ (N k * Φ s ω) a b) t := by
      refine ((hW k).itoIntegral_congr_indist (hc k)
        (brownianIntegrable_mul_linearMatrixSDE D N (N k) a b)
        (hpred_mul (N k)) fun T ↦ ?_).ae_eq_eval t
      have hprod_ae : ∀ᵐ p : ℝ≥0 × MultiWienerSpace κ
          ∂((TauCeti.Probability.timeMeasure T).prod P),
          Φ p.1 p.2 = linearMatrixSDE D N p.1 p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (hprops.mono fun ω hω ↦ hω.2.2.1)
          |>.mono fun ⟨s, ω⟩ hω ↦ hω s
      filter_upwards [hprod_ae] with ⟨s, ω⟩ hEq
      change (N k * linearMatrixSDE D N s ω) a b = (N k * Φ s ω) a b
      rw [hEq]
    filter_upwards [hprops, linearMatrixSDE_ae_eq D N t a b,
      ae_all_iff.mpr hito_eq] with ω hω hsde hito
    have hdrift : ∫ s in Set.Ioc 0 t, (D * linearMatrixSDE D N s ω) a b ∂TauCeti.nnvolume =
        ∫ s in Set.Ioc 0 t, (D * Φ s ω) a b ∂TauCeti.nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        change (D * linearMatrixSDE D N s ω) a b = (D * clampedFlowMat M N rFwd s ω) a b
        rw [hω.2.2.1 s]
    have hmi : multiItoIntegral (fun k s ω ↦ (N k * linearMatrixSDE D N s ω) a b) t ω =
        multiItoIntegral (fun k s ω ↦ (N k * Φ s ω) a b) t ω :=
      Finset.sum_congr rfl fun k _ ↦ hito k
    rw [hω.2.2.1 t, hsde, hdrift, hmi]

/-- Every entry of `clampedInvFlowMat M N rInv` is a locally bounded multi-Brownian Itô process
solving $d\Psi_t = \Psi_t D_{\mathrm{adj}} \, dt - \sum_k \Psi_t N_k \, dW^{(k)}_t$ with
$\Psi_0 = I$. -/
theorem isBoundedMultiItoProcess_clampedInvFlowMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v))
    (a b : ι) :
    let DAdj : Matrix ι ι ℝ := -M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
    IsBoundedMultiItoProcess (fun t ω ↦ clampedInvFlowMat M N rInv t ω a b)
      (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
      (fun s ω ↦ (clampedInvFlowMat M N rInv s ω * DAdj) a b)
      (fun k s ω ↦ -((clampedInvFlowMat M N rInv s ω * N k) a b)) := by
  intro DAdj
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Ψ := clampedInvFlowMat M N rInv
  let N' : κ → Matrix ι ι ℝ := fun k ↦ -(N k)ᵀ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hr_nn : 0 ≤ rInv / 2 := by positivity
  have hpred_Ψ (p q : ι) := isStronglyPredictable_clampedInvFlowMat M N rInv p q
  have hpred_rmul (C : Matrix ι ι ℝ) :
      IsStronglyPredictable ℱ (fun s ω ↦ (Ψ s ω * C) a b) := by
    have hrew : (fun s ω ↦ (Ψ s ω * C) a b) = fun s ω ↦ ∑ c : ι, Ψ s ω a c * C c b :=
      funext fun s ↦ funext fun ω ↦ by simp [Matrix.mul_apply]
    rw [hrew]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ (hpred_Ψ a c).mul_const _
  have hpred_neg_rmul (k : κ) :
      IsStronglyPredictable ℱ (fun s ω ↦ -((Ψ s ω * N k) a b)) :=
    continuous_neg.comp_stronglyMeasurable (hpred_rmul (N k))
  have hR_mono (T s : ℝ≥0) (hs : s ≤ T) :
      Real.exp ((rInv / 2) * (s : ℝ)) ≤ Real.exp ((rInv / 2) * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hr_nn)
  have hbdd_rmul (C : Matrix ι ι ℝ) :
      ∀ T : ℝ≥0, ∃ K : ℝ, ∀ s ≤ T, ∀ ω, |(Ψ s ω * C) a b| ≤ K := fun T ↦
    ⟨Real.exp ((rInv / 2) * (T : ℝ)) * ∑ c : ι, |C c b|, fun s hs ω ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_clampedInvFlowMat_le M N rInv s ω a c).trans (hR_mono T s hs)) (abs_nonneg _)⟩
  have hprops := ae_forall_clampedFlowMat_props M N hrFwd hrInv hFwd hInv
  refine ⟨hpred_Ψ a b, ?_,
    fun T ↦ ⟨Real.exp ((rInv / 2) * (T : ℝ)),
      fun s hs ω ↦ (abs_clampedInvFlowMat_le M N rInv s ω a b).trans (hR_mono T s hs)⟩,
    hpred_rmul DAdj, hbdd_rmul DAdj, hpred_neg_rmul, ?_, ?_⟩
  · filter_upwards [hprops] with ω hω
    exact (continuous_apply b).comp ((continuous_apply a).comp hω.2.1)
  · intro T
    refine ⟨Real.exp ((rInv / 2) * (T : ℝ)) * ∑ k : κ, ∑ c : ι, |N k c b|,
      fun k s hs ω ↦ ?_⟩
    rw [abs_neg, Matrix.mul_apply]
    have h1 : |∑ c : ι, Ψ s ω a c * N k c b| ≤
        Real.exp ((rInv / 2) * (T : ℝ)) * ∑ c : ι, |N k c b| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_clampedInvFlowMat_le M N rInv s ω a c).trans (hR_mono T s hs)) (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun l : κ ↦ ∑ c : ι, |N l c b|)
        (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
      (Real.exp_pos _).le)
  · intro t
    have hito_eq (k : κ) :
        (hW k).itoIntegral (fun s ω ↦ (N' k * linearMatrixSDE DAdjᵀ N' s ω) b a) t =ᵐ[P]
          (hW k).itoIntegral (fun s ω ↦ -((Ψ s ω * N k) a b)) t := by
      refine ((hW k).itoIntegral_congr_indist (hc k)
        (brownianIntegrable_mul_linearMatrixSDE DAdjᵀ N' (N' k) b a)
        (hpred_neg_rmul k) fun T ↦ ?_).ae_eq_eval t
      have hprod_ae : ∀ᵐ p : ℝ≥0 × MultiWienerSpace κ
          ∂((TauCeti.Probability.timeMeasure T).prod P),
          Ψ p.1 p.2 = (linearMatrixSDE DAdjᵀ N' p.1 p.2)ᵀ :=
        Measure.quasiMeasurePreserving_snd.ae (hprops.mono fun ω hω ↦ hω.2.2.2.1)
          |>.mono fun ⟨s, ω⟩ hω ↦ hω s
      filter_upwards [hprod_ae] with ⟨s, ω⟩ hEq
      change (N' k * linearMatrixSDE DAdjᵀ N' s ω) b a = -((Ψ s ω * N k) a b)
      have hT : (N' k * linearMatrixSDE DAdjᵀ N' s ω) b a =
          ((linearMatrixSDE DAdjᵀ N' s ω)ᵀ * (N' k)ᵀ) a b := by
        rw [← Matrix.transpose_mul, Matrix.transpose_apply]
      have hNk' : (N' k)ᵀ = -N k := by
        dsimp only [N']; rw [Matrix.transpose_neg, Matrix.transpose_transpose]
      rw [hT, ← hEq, hNk', Matrix.mul_neg, Matrix.neg_apply]
    filter_upwards [hprops, linearMatrixSDE_ae_eq DAdjᵀ N' t b a,
      ae_all_iff.mpr hito_eq] with ω hω hsde hito
    have hdrift :
        ∫ s in Set.Ioc 0 t, (DAdjᵀ * linearMatrixSDE DAdjᵀ N' s ω) b a ∂TauCeti.nnvolume =
        ∫ s in Set.Ioc 0 t, (Ψ s ω * DAdj) a b ∂TauCeti.nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        have hT : (DAdjᵀ * linearMatrixSDE DAdjᵀ N' s ω) b a =
            ((linearMatrixSDE DAdjᵀ N' s ω)ᵀ * DAdj) a b := by
          rw [← Matrix.transpose_transpose DAdj, ← Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.transpose_apply]
        rw [hT, ← hω.2.2.2.1 s]
    have hmi : multiItoIntegral
        (fun k s ω ↦ (N' k * linearMatrixSDE DAdjᵀ N' s ω) b a) t ω =
        multiItoIntegral (fun k s ω ↦ -((Ψ s ω * N k) a b)) t ω :=
      Finset.sum_congr rfl fun k _ ↦ hito k
    have h1ab : (1 : Matrix ι ι ℝ) b a = (1 : Matrix ι ι ℝ) a b := by
      simp [Matrix.one_apply, eq_comm]
    have hΨt : clampedInvFlowMat M N rInv t ω a b = linearMatrixSDE DAdjᵀ N' t ω b a := by
      rw [hω.2.2.2.1 t, Matrix.transpose_apply]
    rw [hΨt, hsde, h1ab, hdrift, hmi]

/-- **Exact deterministic-drift integral identity for $\Psi_t \Psi_t^\top$**: when every noise
matrix `N k` is skew-symmetric (`(N k)ᵀ = -N k`), the stochastic diffusion cancels identically,
leaving
$$\Psi_t \Psi_t^\top = I + \int_0^t \Psi_s (-M - M^\top) \Psi_s^\top \, ds$$
simultaneously for all $t \in \mathbb{R}_{\ge 0}$, a.s. -/
theorem ae_forall_clampedInvFlowMat_mul_transpose (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {rFwd rInv : ℝ} (hrFwd : 0 ≤ rFwd) (hrInv : 0 ≤ rInv)
    (hFwd : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (rFwd * h) * dotProduct v v)
    (hInv : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      Real.exp (-(rInv * h)) * dotProduct v v ≤
        dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v))
    (hN_skew : ∀ k : κ, (N k)ᵀ = -N k) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      clampedInvFlowMat M N rInv t ω * (clampedInvFlowMat M N rInv t ω)ᵀ =
        1 + Matrix.of fun a b ↦
          ∫ s in Set.Ioc 0 t,
            (clampedInvFlowMat M N rInv s ω * (-M - Mᵀ) *
              (clampedInvFlowMat M N rInv s ω)ᵀ) a b ∂TauCeti.nnvolume := by
  let P := multiWienerMeasure κ
  let Ψ := clampedInvFlowMat M N rInv
  let DAdj : Matrix ι ι ℝ := -M + (1 / 2 : ℝ) • ∑ k : κ, N k * N k
  have hDAdj_symm : DAdj + DAdjᵀ + ∑ k : κ, N k * (N k)ᵀ = -M - Mᵀ := by
    have hN2 : ∑ k : κ, N k * (N k)ᵀ = -∑ k : κ, N k * N k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hN_skew k, Matrix.mul_neg]
    have hDAdjT : DAdjᵀ = -Mᵀ + (1 / 2 : ℝ) • ∑ k : κ, N k * N k := by
      dsimp only [DAdj]
      rw [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sum]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, hN_skew k, neg_mul_neg]
    dsimp only [DAdj]
    rw [hDAdjT, hN2]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    ring
  have hΨ (p q : ι) :=
    isBoundedMultiItoProcess_clampedInvFlowMat M N hrFwd hrInv hFwd hInv p q
  have h_ito (a b : ι) :
      IsBoundedMultiItoProcess (fun t ω ↦ (Ψ t ω * (Ψ t ω)ᵀ) a b)
        (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
        (fun s ω ↦ (Ψ s ω * (-M - Mᵀ) * (Ψ s ω)ᵀ) a b)
        (fun _ _ _ ↦ 0) := by
    have hsum := isBoundedMultiItoProcess_finsetSum (Finset.univ : Finset ι)
      fun c _ ↦ (hΨ a c).mul (hΨ b c)
    have hX_eq : (fun t ω ↦ ∑ c : ι, Ψ t ω a c * Ψ t ω b c) =
        fun t ω ↦ (Ψ t ω * (Ψ t ω)ᵀ) a b :=
      funext fun t ↦ funext fun ω ↦ by simp [Matrix.mul_apply]
    have hX0_eq : (fun _ : MultiWienerSpace κ ↦
          ∑ c : ι, (1 : Matrix ι ι ℝ) a c * (1 : Matrix ι ι ℝ) b c) =
        fun _ ↦ (1 : Matrix ι ι ℝ) a b := by
      ext ω
      simp [Matrix.one_apply]
    rw [hX_eq, hX0_eq] at hsum
    refine isBoundedMultiItoProcess_congr_drift_diff hsum (fun s ω ↦ ?_) (fun k s ω ↦ ?_)
    · have h1 : ∑ c : ι, Ψ s ω a c * (Ψ s ω * DAdj) b c = (Ψ s ω * DAdjᵀ * (Ψ s ω)ᵀ) a b := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have h2 : ∑ c : ι, Ψ s ω b c * (Ψ s ω * DAdj) a c = (Ψ s ω * DAdj * (Ψ s ω)ᵀ) a b := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      have h3 : ∑ c : ι, ∑ k : κ, (-(Ψ s ω * N k) a c) * (-(Ψ s ω * N k) b c) =
          (Ψ s ω * (∑ k : κ, N k * (N k)ᵀ) * (Ψ s ω)ᵀ) a b := by
        rw [Finset.sum_comm]; simp_rw [neg_mul_neg]
        have hk (k : κ) : ∑ c : ι, (Ψ s ω * N k) a c * (Ψ s ω * N k) b c =
            (Ψ s ω * (N k * (N k)ᵀ) * (Ψ s ω)ᵀ) a b := by
          rw [show ∑ c : ι, (Ψ s ω * N k) a c * (Ψ s ω * N k) b c =
              ((Ψ s ω * N k) * (Ψ s ω * N k)ᵀ) a b from by rw [Matrix.mul_apply]; rfl,
            Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        simp_rw [hk, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
      have hcomb : (Ψ s ω * DAdjᵀ * (Ψ s ω)ᵀ) a b + (Ψ s ω * DAdj * (Ψ s ω)ᵀ) a b +
          (Ψ s ω * (∑ k : κ, N k * (N k)ᵀ) * (Ψ s ω)ᵀ) a b =
          (Ψ s ω * (DAdj + DAdjᵀ + ∑ k : κ, N k * (N k)ᵀ) * (Ψ s ω)ᵀ) a b := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; ring
      change ∑ c : ι, (Ψ s ω a c * (Ψ s ω * DAdj) b c + Ψ s ω b c * (Ψ s ω * DAdj) a c +
          ∑ k : κ, -((Ψ s ω * N k) a c) * -((Ψ s ω * N k) b c)) = _
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, hcomb, hDAdj_symm]
    · have h1 : ∑ c : ι, Ψ s ω a c * -((Ψ s ω * N k) b c) = -((Ψ s ω * (N k)ᵀ * (Ψ s ω)ᵀ) a b) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have h2 : ∑ c : ι, Ψ s ω b c * -((Ψ s ω * N k) a c) = -((Ψ s ω * N k * (Ψ s ω)ᵀ) a b) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.transpose_apply]
        congr 1; exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      change ∑ c : ι, (Ψ s ω a c * -((Ψ s ω * N k) b c) + Ψ s ω b c * -((Ψ s ω * N k) a c)) = 0
      rw [Finset.sum_add_distrib, h1, h2, hN_skew k, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.neg_apply, neg_neg, add_neg_cancel]
  have hfixed (t : ℝ≥0) (a b : ι) :
      (fun ω ↦ (Ψ t ω * (Ψ t ω)ᵀ) a b) =ᵐ[P] fun ω ↦
        (1 : Matrix ι ι ℝ) a b +
          ∫ s in Set.Ioc 0 t, (Ψ s ω * (-M - Mᵀ) * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume := by
    have hz (k : κ) :=
      ((isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))).ae_eq_eval t
    filter_upwards [(h_ito a b).ae_eq t, ae_all_iff.mpr hz] with ω h1 h2
    have hmi : multiItoIntegral (fun (_ : κ) _ _ ↦ (0 : ℝ)) t ω = 0 :=
      Finset.sum_eq_zero fun k _ ↦ h2 k
    rw [h1, hmi, add_zero]
  have hcont_int (a b : ι) :
      ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦
        ∫ s in Set.Ioc 0 t, (Ψ s ω * (-M - Mᵀ) * (Ψ s ω)ᵀ) a b ∂TauCeti.nnvolume) :=
    (ae_integrableOn_and_continuous_integral_Ioc
      (brownianIntegrable_of_local_bound (h_ito a b).isStronglyPredictable_drift
        (h_ito a b).local_bound_drift)).mono fun _ h ↦ h.2
  have hrat := ae_all_iff.mpr fun n : ℕ ↦ ae_all_iff.mpr fun k : ℕ ↦
    ae_all_iff.mpr fun a : ι ↦ ae_all_iff.mpr fun b : ι ↦ hfixed (ratTime n k) a b
  filter_upwards [ae_forall_clampedFlowMat_props M N hrFwd hrInv hFwd hInv,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hcont_int a b, hrat] with ω hprops hcint hq
  intro t
  ext a b
  simp only [Matrix.add_apply, Matrix.of_apply]
  let seq (k : ℕ) : ℝ≥0 := ratTime (Nat.floor (((k : ℝ) + 1) * (t : ℝ))) k
  have hseq : Tendsto seq atTop (𝓝 t) := tendsto_ratTime_floor t
  have hcont_lhs : Continuous (fun s : ℝ≥0 ↦ (Ψ s ω * (Ψ s ω)ᵀ) a b) := by
    have hcΨ : Continuous (fun s : ℝ≥0 ↦ Ψ s ω) := hprops.2.1
    have hent (p q : ι) : Continuous (fun s : ℝ≥0 ↦ Ψ s ω p q) :=
      (continuous_apply q).comp ((continuous_apply p).comp hcΨ)
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hcont_rhs : Continuous (fun s : ℝ≥0 ↦ (1 : Matrix ι ι ℝ) a b +
      ∫ u in Set.Ioc 0 s, (Ψ u ω * (-M - Mᵀ) * (Ψ u ω)ᵀ) a b ∂TauCeti.nnvolume) :=
    continuous_const.add (hcint a b)
  exact tendsto_nhds_unique (hcont_lhs.continuousAt.tendsto.comp hseq)
    ((hcont_rhs.continuousAt.tendsto.comp hseq).congr fun k ↦ (hq _ k a b).symm)

end GeneralClampedFlows

section BoundaryLangevinFlow

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Clamped forward stochastic fundamental matrix flow $\Phi_t(\omega)$ for
`B : BoundaryLangevinDiffusion ι κ`, instantiated from `clampedFlowMat B.matM B.matN 0`. -/
@[expose]
def BoundaryLangevinDiffusion.flowMat (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  clampedFlowMat B.matM B.matN 0 t ω

/-- Clamped inverse stochastic fundamental matrix flow $\Psi_t(\omega) = \Phi_t(\omega)^{-1}$ for
`B : BoundaryLangevinDiffusion ι κ`, instantiated from
`clampedInvFlowMat B.matM B.matN (B.scale * B.γTilde)`. -/
@[expose]
def BoundaryLangevinDiffusion.invFlowMat (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  clampedInvFlowMat B.matM B.matN (B.scale * B.γTilde) t ω

/-- Entrywise unfolding lemma for
`PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.flowMat`. -/
@[grind =]
lemma BoundaryLangevinDiffusion.flowMat_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    BoundaryLangevinDiffusion.flowMat B t ω a b =
      max (-1) (min 1 (linearMatrixSDE B.matD B.matN t ω a b)) := by
  simp only [BoundaryLangevinDiffusion.flowMat, clampedFlowMat_apply, zero_div, zero_mul,
    Real.exp_zero, B.matD_def]

/-- Entrywise unfolding lemma for
`PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.invFlowMat`. -/
@[grind =]
lemma BoundaryLangevinDiffusion.invFlowMat_apply
    (B : BoundaryLangevinDiffusion ι κ) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    BoundaryLangevinDiffusion.invFlowMat B t ω a b =
      max (-Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)))
        (min (Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)))
          (linearMatrixSDE B.matDAdjᵀ B.matN t ω b a)) := by
  have hN : (fun k ↦ -(B.matN k)ᵀ) = B.matN :=
    funext fun k ↦ by rw [B.matN_transpose hX k, neg_neg]
  simp only [BoundaryLangevinDiffusion.invFlowMat, clampedInvFlowMat_apply, hN, B.matDAdj_def]

/-- Deterministic uniform entrywise bound `|BoundaryLangevinDiffusion.flowMat B t ω a b| ≤ 1`. -/
lemma BoundaryLangevinDiffusion.abs_flowMat_le (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    |BoundaryLangevinDiffusion.flowMat B t ω a b| ≤ 1 := by
  simpa only [BoundaryLangevinDiffusion.flowMat, zero_div, zero_mul, Real.exp_zero] using
    abs_clampedFlowMat_le B.matM B.matN 0 t ω a b

/-- Deterministic local entrywise bound
`|BoundaryLangevinDiffusion.invFlowMat B t ω a b| ≤ exp ((α γ̃ / 2) * t)`. -/
lemma BoundaryLangevinDiffusion.abs_invFlowMat_le (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    |BoundaryLangevinDiffusion.invFlowMat B t ω a b| ≤
      Real.exp ((B.scale * B.γTilde / 2) * (t : ℝ)) :=
  abs_clampedInvFlowMat_le B.matM B.matN (B.scale * B.γTilde) t ω a b

/-- Strong predictability of every entry of `BoundaryLangevinDiffusion.flowMat B`. -/
lemma BoundaryLangevinDiffusion.isStronglyPredictable_flowMat (B : BoundaryLangevinDiffusion ι κ)
    (a b : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ BoundaryLangevinDiffusion.flowMat B t ω a b) :=
  isStronglyPredictable_clampedFlowMat B.matM B.matN 0 a b

/-- Strong predictability of every entry of `BoundaryLangevinDiffusion.invFlowMat B`. -/
lemma BoundaryLangevinDiffusion.isStronglyPredictable_invFlowMat
    (B : BoundaryLangevinDiffusion ι κ) (a b : ι) :
    IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ BoundaryLangevinDiffusion.invFlowMat B t ω a b) :=
  isStronglyPredictable_clampedInvFlowMat B.matM B.matN (B.scale * B.γTilde) a b

private lemma stepGen_fwd_bound
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (v : ι → ℝ) :
    dotProduct ((expStepMat B.matM B.matN h δ).mulVec v)
      ((expStepMat B.matM B.matN h δ).mulVec v) ≤ Real.exp (0 * h) * dotProduct v v := by
  rw [zero_mul, Real.exp_zero, one_mul, expStepMat_def]
  exact (B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ v).2

private lemma stepGen_inv_bound
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) (v : ι → ℝ) :
    Real.exp (-((B.scale * B.γTilde) * h)) * dotProduct v v ≤
      dotProduct ((expStepMat B.matM B.matN h δ).mulVec v)
        ((expStepMat B.matM B.matN h δ).mulVec v) := by
  rw [expStepMat_def, mul_comm (B.scale * B.γTilde) h]
  exact (B.dotProduct_exp_stepGenMat_bounds hA₀ hX hh δ v).1

/-- **Simultaneous sample-path properties of `BoundaryLangevinDiffusion.flowMat` and
`BoundaryLangevinDiffusion.invFlowMat`**: instantiated from `ae_forall_clampedFlowMat_props`. -/
theorem BoundaryLangevinDiffusion.ae_forall_flowMat_props
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ),
      Continuous (fun t : ℝ≥0 ↦ BoundaryLangevinDiffusion.flowMat B t ω) ∧
      Continuous (fun t : ℝ≥0 ↦ BoundaryLangevinDiffusion.invFlowMat B t ω) ∧
      (∀ t : ℝ≥0, BoundaryLangevinDiffusion.flowMat B t ω =
        linearMatrixSDE B.matD B.matN t ω) ∧
      (∀ t : ℝ≥0, BoundaryLangevinDiffusion.invFlowMat B t ω =
        (linearMatrixSDE B.matDAdjᵀ B.matN t ω)ᵀ) ∧
      (∀ t : ℝ≥0, BoundaryLangevinDiffusion.invFlowMat B t ω *
          BoundaryLangevinDiffusion.flowMat B t ω = 1 ∧
        BoundaryLangevinDiffusion.flowMat B t ω *
          BoundaryLangevinDiffusion.invFlowMat B t ω = 1) ∧
      (∀ (t : ℝ≥0) (v : ι → ℝ),
        Real.exp (-(B.scale * B.γTilde * (t : ℝ))) * dotProduct v v ≤
          dotProduct ((BoundaryLangevinDiffusion.flowMat B t ω).mulVec v)
            ((BoundaryLangevinDiffusion.flowMat B t ω).mulVec v) ∧
        dotProduct ((BoundaryLangevinDiffusion.flowMat B t ω).mulVec v)
            ((BoundaryLangevinDiffusion.flowMat B t ω).mulVec v) ≤ dotProduct v v ∧
        dotProduct ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v)
            ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v) ≤ dotProduct v v) ∧
      (∀ (t : ℝ≥0) (v : ι → ℝ),
        dotProduct v v ≤
          dotProduct ((BoundaryLangevinDiffusion.invFlowMat B t ω).mulVec v)
            ((BoundaryLangevinDiffusion.invFlowMat B t ω).mulVec v) ∧
        dotProduct ((BoundaryLangevinDiffusion.invFlowMat B t ω).mulVec v)
            ((BoundaryLangevinDiffusion.invFlowMat B t ω).mulVec v) ≤
          Real.exp (B.scale * B.γTilde * (t : ℝ)) * dotProduct v v) := by
  have hr_nn : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  have hN : (fun k ↦ -(B.matN k)ᵀ) = B.matN :=
    funext fun k ↦ by rw [B.matN_transpose hX k, neg_neg]
  have hgen := ae_forall_clampedFlowMat_props B.matM B.matN le_rfl hr_nn
    (fun hh δ v ↦ stepGen_fwd_bound B hA₀ hX hh δ v)
    (fun hh δ v ↦ stepGen_inv_bound B hA₀ hX hh δ v)
  filter_upwards [hgen] with ω hω
  refine ⟨hω.1, hω.2.1, fun t ↦ ?_, fun t ↦ ?_, hω.2.2.2.2.1, fun t v ↦ ?_, fun t v ↦ ?_⟩
  · simpa only [BoundaryLangevinDiffusion.flowMat, B.matD_def] using hω.2.2.1 t
  · simpa only [BoundaryLangevinDiffusion.invFlowMat, B.matDAdj_def, hN] using hω.2.2.2.1 t
  · obtain ⟨h1, h2, h3⟩ := hω.2.2.2.2.2.1 t v
    simp only [zero_mul, Real.exp_zero, one_mul] at h2 h3
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2⟩ := hω.2.2.2.2.2.2 t v
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h1
    exact ⟨h1, h2⟩

/-- Every entry of `BoundaryLangevinDiffusion.flowMat B` is a locally bounded multi-Brownian Itô
process solving $d\Phi_t = D \Phi_t \, dt + \sum_k N_k \Phi_t \, dW^{(k)}_t$ with $\Phi_0 = I$. -/
theorem BoundaryLangevinDiffusion.isBoundedMultiItoProcess_flowMat
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ BoundaryLangevinDiffusion.flowMat B t ω a b)
      (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
      (fun s ω ↦ (B.matD * BoundaryLangevinDiffusion.flowMat B s ω) a b)
      (fun k s ω ↦ (B.matN k * BoundaryLangevinDiffusion.flowMat B s ω) a b) := by
  have hr_nn : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  simpa only [BoundaryLangevinDiffusion.flowMat, B.matD_def] using
    isBoundedMultiItoProcess_clampedFlowMat B.matM B.matN le_rfl hr_nn
      (fun hh δ v ↦ stepGen_fwd_bound B hA₀ hX hh δ v)
      (fun hh δ v ↦ stepGen_inv_bound B hA₀ hX hh δ v) a b

/-- Every entry of `BoundaryLangevinDiffusion.invFlowMat B` is a locally bounded multi-Brownian Itô
process solving $d\Psi_t = \Psi_t D' \, dt - \sum_k \Psi_t N_k \, dW^{(k)}_t$ with $\Psi_0 = I$.
-/
theorem BoundaryLangevinDiffusion.isBoundedMultiItoProcess_invFlowMat
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (a b : ι) :
    IsBoundedMultiItoProcess (fun t ω ↦ BoundaryLangevinDiffusion.invFlowMat B t ω a b)
      (fun _ ↦ (1 : Matrix ι ι ℝ) a b)
      (fun s ω ↦ (BoundaryLangevinDiffusion.invFlowMat B s ω * B.matDAdj) a b)
      (fun k s ω ↦ -((BoundaryLangevinDiffusion.invFlowMat B s ω * B.matN k) a b)) := by
  have hr_nn : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  simpa only [BoundaryLangevinDiffusion.invFlowMat, B.matDAdj_def] using
    isBoundedMultiItoProcess_clampedInvFlowMat B.matM B.matN le_rfl hr_nn
      (fun hh δ v ↦ stepGen_fwd_bound B hA₀ hX hh δ v)
      (fun hh δ v ↦ stepGen_inv_bound B hA₀ hX hh δ v) a b

/-- **Exact deterministic-drift identity for $\Psi_t \Psi_t^\top$**: the bulk-noise diffusion
cancels identically by skew-symmetry of `B.matN k`, leaving
$$\Psi_t \Psi_t^\top = I + \alpha_{\mathrm{scale}} \tilde\gamma
\int_0^t \Psi_s (P_{i_-} + P_{i_+}) \Psi_s^\top \, ds$$
simultaneously for all $t \in \mathbb{R}_{\ge 0}$, a.s. -/
theorem BoundaryLangevinDiffusion.ae_forall_invFlowMat_mul_transpose
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      BoundaryLangevinDiffusion.invFlowMat B t ω *
          (BoundaryLangevinDiffusion.invFlowMat B t ω)ᵀ =
        1 + (B.scale * B.γTilde) • Matrix.of fun a b ↦
          ∫ s in Set.Ioc 0 t,
            (BoundaryLangevinDiffusion.invFlowMat B s ω *
                (coordProjMat B.iMinus + coordProjMat B.iPlus) *
              (BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ) a b ∂TauCeti.nnvolume := by
  have hr_nn : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
  have hnegM : -B.matM - B.matMᵀ =
      (B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
    have h := B.matM_add_transpose hA₀
    calc -B.matM - B.matMᵀ = -(B.matM + B.matMᵀ) := by rw [sub_eq_add_neg, neg_add]
      _ = -(-(B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus)) := by rw [h]
      _ = (B.scale * B.γTilde) • (coordProjMat B.iMinus + coordProjMat B.iPlus) := by
          rw [← neg_smul, neg_neg]
  have hgen := ae_forall_clampedInvFlowMat_mul_transpose B.matM B.matN le_rfl hr_nn
    (fun hh δ v ↦ stepGen_fwd_bound B hA₀ hX hh δ v)
    (fun hh δ v ↦ stepGen_inv_bound B hA₀ hX hh δ v)
    (B.matN_transpose hX)
  filter_upwards [hgen] with ω hω t
  have ht := hω t
  rw [hnegM] at ht
  ext a b
  have hpt := congrArg (fun M : Matrix ι ι ℝ ↦ M a b) ht
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp only [Matrix.add_apply, Matrix.of_apply] at hpt
  change (clampedInvFlowMat B.matM B.matN (B.scale * B.γTilde) t ω *
    (clampedInvFlowMat B.matM B.matN (B.scale * B.γTilde) t ω)ᵀ) a b = _
  rw [hpt]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    integral_const_mul]
  rfl

/-- Controllability / Malliavin Gramian
$K_t(\omega) = \int_0^t \Psi_s(\omega) Q \Psi_s(\omega)^\top \, ds$. -/
@[expose]
def BoundaryLangevinDiffusion.gramianMat (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦
    ∫ s in Set.Ioc 0 t,
      (BoundaryLangevinDiffusion.invFlowMat B s ω * B.matQ *
        (BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ) a b ∂TauCeti.nnvolume

/-- Conditional Gaussian covariance matrix
$C_t(\omega) = \Phi_t(\omega) K_t(\omega) \Phi_t(\omega)^\top$. -/
@[expose]
def BoundaryLangevinDiffusion.covMat (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
  BoundaryLangevinDiffusion.flowMat B t ω * BoundaryLangevinDiffusion.gramianMat B t ω *
    (BoundaryLangevinDiffusion.flowMat B t ω)ᵀ

/-- Entrywise unfolding lemma for
`PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.gramianMat`. -/
@[grind =]
lemma BoundaryLangevinDiffusion.gramianMat_apply
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) (a b : ι) :
    BoundaryLangevinDiffusion.gramianMat B t ω a b =
      ∫ s in Set.Ioc 0 t,
        (BoundaryLangevinDiffusion.invFlowMat B s ω * B.matQ *
          (BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ) a b ∂TauCeti.nnvolume := rfl

/-- Definitional unfolding lemma for
`PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.covMat`. -/
@[grind =]
lemma BoundaryLangevinDiffusion.covMat_def
    (B : BoundaryLangevinDiffusion ι κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    BoundaryLangevinDiffusion.covMat B t ω =
      BoundaryLangevinDiffusion.flowMat B t ω * BoundaryLangevinDiffusion.gramianMat B t ω *
        (BoundaryLangevinDiffusion.flowMat B t ω)ᵀ := rfl

/-- Symmetry of `BoundaryLangevinDiffusion.gramianMat B t ω`. -/
lemma BoundaryLangevinDiffusion.gramianMat_transpose (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    (BoundaryLangevinDiffusion.gramianMat B t ω)ᵀ = BoundaryLangevinDiffusion.gramianMat B t ω := by
  ext a b
  simp only [Matrix.transpose_apply, BoundaryLangevinDiffusion.gramianMat_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hsym : (BoundaryLangevinDiffusion.invFlowMat B s ω * B.matQ *
        (BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ)ᵀ =
      BoundaryLangevinDiffusion.invFlowMat B s ω * B.matQ *
        (BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, B.matQ_transpose,
      Matrix.mul_assoc]
  exact congrArg (fun M : Matrix ι ι ℝ ↦ M a b) hsym

/-- Symmetry of `BoundaryLangevinDiffusion.covMat B t ω`. -/
lemma BoundaryLangevinDiffusion.covMat_transpose (B : BoundaryLangevinDiffusion ι κ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    (BoundaryLangevinDiffusion.covMat B t ω)ᵀ = BoundaryLangevinDiffusion.covMat B t ω := by
  rw [BoundaryLangevinDiffusion.covMat_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, BoundaryLangevinDiffusion.gramianMat_transpose, Matrix.mul_assoc]

/-- Quadratic form of `BoundaryLangevinDiffusion.gramianMat B t ω` along any continuous sample path
of `BoundaryLangevinDiffusion.invFlowMat B`. -/
lemma BoundaryLangevinDiffusion.dotProduct_gramianMat_mulVec (B : BoundaryLangevinDiffusion ι κ)
    {ω : MultiWienerSpace κ}
    (hcont : Continuous (fun s : ℝ≥0 ↦ BoundaryLangevinDiffusion.invFlowMat B s ω))
    (t : ℝ≥0) (v : ι → ℝ) :
    dotProduct v ((BoundaryLangevinDiffusion.gramianMat B t ω).mulVec v) =
      ∫ s in Set.Ioc 0 t,
        dotProduct ((BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ.mulVec v)
          (B.matQ.mulVec ((BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ.mulVec v))
          ∂TauCeti.nnvolume := by
  have hA := continuous_mul_const_mul_transpose hcont B.matQ
  rw [BoundaryLangevinDiffusion.gramianMat, dotProduct_matrix_integral_mulVec hA t v]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]

/-- **Exact conditional covariance identity and uniform quadratic-form bounds**: for a.e. `ω`,
simultaneously for all $t \in \mathbb{R}_{\ge 0}$ and all $v \in \mathbb{R}^\iota$:
1. $T_+ \Phi_t \Phi_t^\top + C_t = T_+ I + \alpha_{\mathrm{scale}} \tilde\gamma (T_- - T_+)
   \int_0^t (\Phi_t \Psi_s) P_{i_-} (\Phi_t \Psi_s)^\top \, ds$,
2. $\min(T_-, T_+) (\|v\|^2 - \|\Phi_t^\top v\|^2) \le v^\top C_t v \le
   \max(T_-, T_+) (\|v\|^2 - \|\Phi_t^\top v\|^2)$,
3. $0 \le v^\top C_t v \le \max(T_-, T_+) \|v\|^2$. -/
theorem BoundaryLangevinDiffusion.ae_forall_covMat_identity_and_bounds
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0,
      ((B.TPlus : ℝ) •
          (BoundaryLangevinDiffusion.flowMat B t ω *
            (BoundaryLangevinDiffusion.flowMat B t ω)ᵀ) +
          BoundaryLangevinDiffusion.covMat B t ω =
        (B.TPlus : ℝ) • (1 : Matrix ι ι ℝ) +
          (B.scale * B.γTilde * ((B.TMinus : ℝ) - (B.TPlus : ℝ))) • Matrix.of fun a b ↦
            ∫ s in Set.Ioc 0 t,
              ((BoundaryLangevinDiffusion.flowMat B t ω *
                  BoundaryLangevinDiffusion.invFlowMat B s ω) * coordProjMat B.iMinus *
                (BoundaryLangevinDiffusion.flowMat B t ω *
                  BoundaryLangevinDiffusion.invFlowMat B s ω)ᵀ) a b ∂TauCeti.nnvolume) ∧
      (∀ v : ι → ℝ,
        min (B.TMinus : ℝ) (B.TPlus : ℝ) *
          (dotProduct v v -
            dotProduct ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v)
              ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v)) ≤
          dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ∧
        dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ≤
          max (B.TMinus : ℝ) (B.TPlus : ℝ) *
            (dotProduct v v -
              dotProduct ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v)
                ((BoundaryLangevinDiffusion.flowMat B t ω)ᵀ.mulVec v)) ∧
        0 ≤ dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ∧
        dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ≤
          max (B.TMinus : ℝ) (B.TPlus : ℝ) * dotProduct v v) := by
  filter_upwards [BoundaryLangevinDiffusion.ae_forall_flowMat_props B hA₀ hX,
    BoundaryLangevinDiffusion.ae_forall_invFlowMat_mul_transpose B hA₀ hX] with ω hprops hΨΨ t
  let Φ := BoundaryLangevinDiffusion.flowMat B t ω
  let Ψ := fun s : ℝ≥0 ↦ BoundaryLangevinDiffusion.invFlowMat B s ω
  let Q0 : Matrix ι ι ℝ := coordProjMat B.iMinus + coordProjMat B.iPlus
  have hcΨ : Continuous Ψ := hprops.2.1
  have hΦΨ : Φ * Ψ t = 1 := (hprops.2.2.2.2.1 t).2
  have hΨTΦT : (Ψ t)ᵀ * Φᵀ = 1 := by
    rw [← Matrix.transpose_mul, hΦΨ, Matrix.transpose_one]
  have hcont_mat (M : Matrix ι ι ℝ) : Continuous (fun s : ℝ≥0 ↦ Ψ s * M * (Ψ s)ᵀ) :=
    continuous_mul_const_mul_transpose hcΨ M
  have hint_M (M : Matrix ι ι ℝ) (a b : ι) :
      IntegrableOn (fun s ↦ (Ψ s * M * (Ψ s)ᵀ) a b) (Set.Ioc 0 t) TauCeti.nnvolume :=
    integrableOn_Ioc_nnvolume_of_continuous
      ((continuous_apply b).comp ((continuous_apply a).comp (hcont_mat M))) t
  have hQ_decomp : B.matQ = (B.scale * B.γTilde * (B.TPlus : ℝ)) • Q0 +
      (B.scale * B.γTilde * ((B.TMinus : ℝ) - (B.TPlus : ℝ))) • coordProjMat B.iMinus := by
    ext a b
    simp only [BoundaryLangevinDiffusion.matQ_def, Q0, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hK_eq : BoundaryLangevinDiffusion.gramianMat B t ω =
      (B.TPlus : ℝ) • (Ψ t * (Ψ t)ᵀ - 1) +
      (B.scale * B.γTilde * ((B.TMinus : ℝ) - (B.TPlus : ℝ))) • Matrix.of fun a b ↦
        ∫ s in Set.Ioc 0 t, (Ψ s * coordProjMat B.iMinus * (Ψ s)ᵀ) a b ∂TauCeti.nnvolume := by
    have hΨΨt : (B.scale * B.γTilde) • Matrix.of (fun a b ↦
          ∫ s in Set.Ioc 0 t, (Ψ s * Q0 * (Ψ s)ᵀ) a b ∂TauCeti.nnvolume) =
        Ψ t * (Ψ t)ᵀ - 1 := by
      have h := hΨΨ t; exact eq_sub_of_add_eq' h.symm
    ext a b
    have hpt := congrArg (fun M : Matrix ι ι ℝ ↦ M a b) hΨΨt
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul] at hpt
    simp only [BoundaryLangevinDiffusion.gramianMat_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    have hrew : (fun s ↦ (Ψ s * B.matQ * (Ψ s)ᵀ) a b) = fun s ↦
        (B.scale * B.γTilde * (B.TPlus : ℝ)) * (Ψ s * Q0 * (Ψ s)ᵀ) a b +
        (B.scale * B.γTilde * ((B.TMinus : ℝ) - (B.TPlus : ℝ))) *
          (Ψ s * coordProjMat B.iMinus * (Ψ s)ᵀ) a b := funext fun s ↦ by
      rw [hQ_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
    rw [hrew, integral_add ((hint_M Q0 a b).const_mul _)
        ((hint_M (coordProjMat B.iMinus) a b).const_mul _),
      integral_const_mul, integral_const_mul]
    have hmul : B.scale * B.γTilde * (B.TPlus : ℝ) *
        (∫ s in Set.Ioc 0 t, (Ψ s * Q0 * (Ψ s)ᵀ) a b ∂TauCeti.nnvolume) =
        (B.TPlus : ℝ) * ((Ψ t * (Ψ t)ᵀ) a b - (1 : Matrix ι ι ℝ) a b) := by
      rw [← hpt]; ring
    linarith
  have hmul_int (M : Matrix ι ι ℝ) :
      Φ * (Matrix.of fun a b ↦
          ∫ s in Set.Ioc 0 t, (Ψ s * M * (Ψ s)ᵀ) a b ∂TauCeti.nnvolume) * Φᵀ =
      Matrix.of fun a b ↦
        ∫ s in Set.Ioc 0 t, ((Φ * Ψ s) * M * (Φ * Ψ s)ᵀ) a b ∂TauCeti.nnvolume := by
    ext a b
    have hinner (c : ι) :
        (∑ d : ι, Φ a d *
            ∫ s in Set.Ioc 0 t, (Ψ s * M * (Ψ s)ᵀ) d c ∂TauCeti.nnvolume) * Φ b c =
        ∫ s in Set.Ioc 0 t, (∑ d : ι, Φ a d * (Ψ s * M * (Ψ s)ᵀ) d c) * Φ b c
          ∂TauCeti.nnvolume := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum Finset.univ fun d _ ↦ (hint_M M d c).const_mul _,
        ← integral_mul_const]
    calc (Φ * (Matrix.of fun a b ↦
            ∫ s in Set.Ioc 0 t, (Ψ s * M * (Ψ s)ᵀ) a b ∂TauCeti.nnvolume) * Φᵀ) a b
        = ∑ c : ι, (∑ d : ι, Φ a d *
              ∫ s in Set.Ioc 0 t, (Ψ s * M * (Ψ s)ᵀ) d c ∂TauCeti.nnvolume) * Φ b c := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.transpose_apply]
          simp only [Matrix.of_apply]
      _ = ∑ c : ι, ∫ s in Set.Ioc 0 t,
            (∑ d : ι, Φ a d * (Ψ s * M * (Ψ s)ᵀ) d c) * Φ b c ∂TauCeti.nnvolume :=
          Finset.sum_congr rfl fun c _ ↦ hinner c
      _ = ∫ s in Set.Ioc 0 t, ∑ c : ι,
            (∑ d : ι, Φ a d * (Ψ s * M * (Ψ s)ᵀ) d c) * Φ b c ∂TauCeti.nnvolume :=
          (integral_finsetSum Finset.univ fun c _ ↦
            (integrable_finsetSum Finset.univ fun d _ ↦
              (hint_M M d c).const_mul _).mul_const _).symm
      _ = ∫ s in Set.Ioc 0 t, ((Φ * Ψ s) * M * (Φ * Ψ s)ᵀ) a b ∂TauCeti.nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          have hmat : ((Φ * Ψ s) * M * (Φ * Ψ s)ᵀ) a b =
              (Φ * (Ψ s * M * (Ψ s)ᵀ) * Φᵀ) a b := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          rw [hmat, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hC : BoundaryLangevinDiffusion.covMat B t ω =
        (B.TPlus : ℝ) • (1 - Φ * Φᵀ) +
        (B.scale * B.γTilde * ((B.TMinus : ℝ) - (B.TPlus : ℝ))) • Matrix.of fun a b ↦
          ∫ s in Set.Ioc 0 t,
            ((Φ * Ψ s) * coordProjMat B.iMinus * (Φ * Ψ s)ᵀ) a b ∂TauCeti.nnvolume := by
      rw [BoundaryLangevinDiffusion.covMat_def, hK_eq, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hmul_int,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      have h1 : Φ * (Ψ t * (Ψ t)ᵀ) * Φᵀ = 1 := by
        calc Φ * (Ψ t * (Ψ t)ᵀ) * Φᵀ = (Φ * Ψ t) * ((Ψ t)ᵀ * Φᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hΦΨ, hΨTΦT, Matrix.mul_one]
      rw [h1]
    rw [hC]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · set w : ι → ℝ := Φᵀ.mulVec v
    have hcov_w : dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) =
        ∫ s in Set.Ioc 0 t,
          dotProduct ((Ψ s)ᵀ.mulVec w) (B.matQ.mulVec ((Ψ s)ᵀ.mulVec w)) ∂TauCeti.nnvolume := by
      rw [BoundaryLangevinDiffusion.covMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
        BoundaryLangevinDiffusion.dotProduct_gramianMat_mulVec B hcΨ t w]
    have hnorm_diff : dotProduct v v - dotProduct w w =
        (B.scale * B.γTilde) * ∫ s in Set.Ioc 0 t,
          (((Ψ s)ᵀ.mulVec w B.iMinus) ^ 2 + ((Ψ s)ᵀ.mulVec w B.iPlus) ^ 2)
            ∂TauCeti.nnvolume := by
      have h1 := congrArg (fun M : Matrix ι ι ℝ ↦ dotProduct w (M.mulVec w)) (hΨΨ t)
      have hlhs : dotProduct w ((Ψ t * (Ψ t)ᵀ).mulVec w) = dotProduct v v := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          show (Ψ t)ᵀ.mulVec w = v by
            dsimp only [w]; rw [Matrix.mulVec_mulVec, hΨTΦT, Matrix.one_mulVec]]
      rw [hlhs, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, dotProduct_matrix_integral_mulVec (hcont_mat Q0) t w] at h1
      have hint_eq : ∫ s in Set.Ioc 0 t,
            dotProduct w ((Ψ s * Q0 * (Ψ s)ᵀ).mulVec w) ∂TauCeti.nnvolume =
          ∫ s in Set.Ioc 0 t,
            (((Ψ s)ᵀ.mulVec w B.iMinus) ^ 2 + ((Ψ s)ᵀ.mulVec w B.iPlus) ^ 2)
              ∂TauCeti.nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
        simp only [Q0, Matrix.add_mulVec, dotProduct_add, dotProduct_coordProjMat_mulVec]
      rw [hint_eq] at h1
      linarith
    have hcoord (i : ι) : Continuous (fun s : ℝ≥0 ↦ (Ψ s)ᵀ.mulVec w i) := by
      have hent (p q : ι) : Continuous (fun s : ℝ≥0 ↦ Ψ s p q) :=
        (continuous_apply q).comp ((continuous_apply p).comp hcΨ)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fun_prop
    have hc_base : Continuous (fun s : ℝ≥0 ↦
        (B.scale * B.γTilde) *
          (((Ψ s)ᵀ.mulVec w B.iMinus) ^ 2 + ((Ψ s)ᵀ.mulVec w B.iPlus) ^ 2)) :=
      continuous_const.mul (((hcoord B.iMinus).pow 2).add ((hcoord B.iPlus).pow 2))
    have hc_Q : Continuous (fun s : ℝ≥0 ↦
        dotProduct ((Ψ s)ᵀ.mulVec w) (B.matQ.mulVec ((Ψ s)ᵀ.mulVec w))) := by
      simp_rw [B.dotProduct_matQ_mulVec]
      exact (continuous_const.mul ((hcoord B.iMinus).pow 2)).add
        (continuous_const.mul ((hcoord B.iPlus).pow 2))
    have hi_base := integrableOn_Ioc_nnvolume_of_continuous hc_base t
    have hi_Q := integrableOn_Ioc_nnvolume_of_continuous hc_Q t
    have hcoeff_nn : 0 ≤ B.scale * B.γTilde := mul_nonneg B.scale_pos.le B.γTilde_pos.le
    have hlo : min (B.TMinus : ℝ) (B.TPlus : ℝ) * (dotProduct v v - dotProduct w w) ≤
        dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) := by
      rw [hcov_w, hnorm_diff, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hi_base.const_mul _) hi_Q measurableSet_Ioc fun s _ ↦ ?_
      rw [B.dotProduct_matQ_mulVec]
      have h1 := min_le_left (B.TMinus : ℝ) (B.TPlus : ℝ)
      have h2 := min_le_right (B.TMinus : ℝ) (B.TPlus : ℝ)
      have hm := mul_nonneg hcoeff_nn (sq_nonneg ((Ψ s)ᵀ.mulVec w B.iMinus))
      have hp := mul_nonneg hcoeff_nn (sq_nonneg ((Ψ s)ᵀ.mulVec w B.iPlus))
      nlinarith only [h1, h2, hm, hp]
    have hhi : dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ≤
        max (B.TMinus : ℝ) (B.TPlus : ℝ) * (dotProduct v v - dotProduct w w) := by
      rw [hcov_w, hnorm_diff, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on hi_Q (hi_base.const_mul _) measurableSet_Ioc fun s _ ↦ ?_
      rw [B.dotProduct_matQ_mulVec]
      have h1 := le_max_left (B.TMinus : ℝ) (B.TPlus : ℝ)
      have h2 := le_max_right (B.TMinus : ℝ) (B.TPlus : ℝ)
      have hm := mul_nonneg hcoeff_nn (sq_nonneg ((Ψ s)ᵀ.mulVec w B.iMinus))
      have hp := mul_nonneg hcoeff_nn (sq_nonneg ((Ψ s)ᵀ.mulVec w B.iPlus))
      nlinarith only [h1, h2, hm, hp]
    have hcov_nn : 0 ≤ dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) := by
      rw [hcov_w]
      refine setIntegral_nonneg measurableSet_Ioc fun s _ ↦ ?_
      rw [B.dotProduct_matQ_mulVec]
      have h1 : 0 ≤ (B.TMinus : ℝ) := B.TMinus.coe_nonneg
      have h2 : 0 ≤ (B.TPlus : ℝ) := B.TPlus.coe_nonneg
      positivity
    have hmax_nn : 0 ≤ max (B.TMinus : ℝ) (B.TPlus : ℝ) :=
      le_trans B.TMinus.coe_nonneg (le_max_left _ _)
    have hw_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    have hcov_unif : dotProduct v ((BoundaryLangevinDiffusion.covMat B t ω).mulVec v) ≤
        max (B.TMinus : ℝ) (B.TPlus : ℝ) * dotProduct v v :=
      hhi.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hw_nn) hmax_nn)
    exact ⟨hlo, hhi, hcov_nn, hcov_unif⟩

end BoundaryLangevinFlow

end PaperLib.ProbabilityTheory
