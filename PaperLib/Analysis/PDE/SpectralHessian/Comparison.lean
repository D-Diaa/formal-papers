/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SpectralHessian.Defs

import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Spectral Cone Calculus, Ball Comparison, and Positive-Orthant Alexandrov Regularity

Differential and Schur–Horn matrix calculus (proved under standard Lean axioms) for symmetric open
convex cones and concave positively $1$-homogeneous spectral operators, continuity and degenerate
ellipticity of lifted spectral operators, monotone power invariance of viscosity solutions,
classical comparison and uniqueness on Euclidean balls, and unconditional convexity and
almost-everywhere Alexandrov twice differentiability for continuous viscosity subsolutions on the
positive orthant.

## Main results

* Cone & trace positivity: `PaperLib.PDE.zero_mem_frontier_of_isSymmetricOpenConvexCone`,
  `PaperLib.PDE.ones_mem_isSymmetricOpenConvexCone`,
  `PaperLib.PDE.sum_pos_of_isSymmetricOpenConvexCone`,
  `PaperLib.PDE.mem_of_le_of_isSymmetricOpenConvexCone`, `PaperLib.PDE.one_mem_spectralMatrixCone`,
  `PaperLib.PDE.trace_pos_of_mem_spectralMatrixCone`,
  `PaperLib.PDE.zero_notMem_spectralMatrixCone`.
* Spectral profile differential calculus:
  `PaperLib.PDE.differentiableAt_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.fderiv_eq_sum_vecPartial_mul`, `PaperLib.PDE.hasDerivAt_line_vecPartial`,
  `PaperLib.PDE.sum_grad_mul_ge_of_concaveOn`,
  `PaperLib.PDE.euler_identity_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.vecPartial_smul_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.vecPartial_comp_equiv_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.supergradient_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.ones_le_sum_vecPartial`,
  `PaperLib.PDE.IsSymmetricOpenConvexCone.isAdmissibleSpectralDomain`,
  `PaperLib.PDE.IsConcaveHomogeneousSpectralOp.isConcaveSpectralOp`,
  `PaperLib.PDE.mono_of_isConcaveHomogeneousSpectralOp`,
  `PaperLib.PDE.apply_le_mul_ones_of_forall_le`,
  `PaperLib.PDE.superadd_of_isConcaveHomogeneousSpectralOp`, `PaperLib.PDE.vecPartial_le_of_le`.
* Matrix lift, comparison, and positive-orthant Alexandrov regularity:
  `PaperLib.PDE.mem_spectralMatrixCone_conj_orth`, `PaperLib.PDE.spectralMatrixOp_conj_orth`,
  `PaperLib.PDE.mem_spectralMatrixCone_smul`, `PaperLib.PDE.spectralMatrixOp_smul`,
  `PaperLib.PDE.mem_spectralMatrixCone_add_posSemidef`, `PaperLib.PDE.spectralMatrixOp_one_eq`,
  `PaperLib.PDE.spectralMatrixOp_nonneg_of_isHermitian`,
  `PaperLib.PDE.continuous_coneZeroExtendVec`, `PaperLib.PDE.continuous_spectralMatrixOp`,
  `PaperLib.PDE.continuousOn_spectralMatrixOp`,
  `PaperLib.PDE.isSymmDegenerateEllipticOn_spectralMatrixOp`,
  `PaperLib.PDE.isSymmDegenerateElliptic_spectralMatrixOp`,
  `PaperLib.PDE.spectralMatrixOp_add_smul_one_lt`,
  `PaperLib.PDE.isMatrixViscositySolution_spectralMatrixOp_pow_iff`,
  `PaperLib.PDE.isMatrixViscositySolution_spectralMatrixOp_pow_eq_iff`,
  `PaperLib.PDE.spectralMatrixOp_comparison_ball`,
  `PaperLib.PDE.spectralMatrixOp_dirichlet_uniqueness_ball`,
  `PaperLib.PDE.isAlexandrovTwiceDiffAE_of_convexOn`,
  `PaperLib.PDE.convexOn_of_isMatrixViscositySubsolution_posOrthant`,
  `PaperLib.PDE.isAlexandrovTwiceDiffAE_posOrthant_subsolution`.

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second-order
  elliptic equations. III. Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301.
* N. S. Trudinger, *On the Dirichlet problem for Hessian equations*, Acta Math. **175** (1995),
  151–164.
* A. D. Alexandrov, *Almost everywhere existence of the second differential of a convex function
  and some properties of convex surfaces connected with it*, Leningrad State Univ. Annals [Uchenye
  Zapiski] Math. Ser. **6** (1939), 3–35.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology Unitary
open scoped InnerProductSpace Matrix

namespace PaperLib.PDE

section ConeAndVectorCalculus

variable {n : ℕ}

/-- When $1 \le n$, the origin lies on the frontier of any `IsSymmetricOpenConvexCone`. -/
theorem zero_mem_frontier_of_isSymmetricOpenConvexCone (hn : 1 ≤ n) {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) : (0 : Fin n → ℝ) ∈ frontier Γ := by
  rcases (isSymmetricOpenConvexCone_iff Γ).mp hΓ with ⟨_, _, h0not, hscale, _, horth⟩
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨mem_closure_iff_nhds.mpr fun U hU ↦ ?_, fun h0int ↦ h0not (interior_subset h0int)⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨(r / 2) • (fun _ : Fin n ↦ (1 : ℝ)), hball ?_,
    hscale (half_pos hr) (horth fun _ ↦ one_pos)⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
  intro _; simp [abs_of_pos hr, half_lt_self hr]

/-- The all-ones vector $\mathbf{1}$ belongs to every `IsSymmetricOpenConvexCone`. -/
theorem ones_mem_isSymmetricOpenConvexCone {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ Γ :=
  ((isSymmetricOpenConvexCone_iff Γ).mp hΓ).2.2.2.2.2 fun _ ↦ one_pos

/-- Every symmetric open convex cone $\Gamma \subset \mathbb{R}^n$ ($1 \le n$) satisfies
$\sum_i \lambda_i > 0$ for all $\lambda \in \Gamma$. -/
theorem sum_pos_of_isSymmetricOpenConvexCone (hn : 1 ≤ n) {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    0 < ∑ i : Fin n, lam i := by
  rcases (isSymmetricOpenConvexCone_iff Γ).mp hΓ with ⟨_, hconv, h0not, hscale, hperm, horth⟩
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  set w : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹
  set avg : Fin n → ℝ := ∑ σ : Equiv.Perm (Fin n), w • (lam ∘ σ)
  have havg_mem : avg ∈ Γ := hconv.sum_mem (fun _ _ ↦ (inv_pos.mpr hcard_pos).le)
    (by simp [w, hcard_pos.ne']) (fun σ _ ↦ hperm σ hlam)
  have havg_eq : ∀ i j : Fin n, avg i = avg j := fun i j ↦ by
    simp only [avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      ← Finset.mul_sum]
    exact congrArg (w * ·) ((Finset.sum_congr rfl fun σ _ ↦ by simp).trans
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) fun σ : Equiv.Perm (Fin n) ↦ lam (σ j)))
  let i₀ : Fin n := ⟨0, hn⟩
  have havg_sum : (n : ℝ) * avg i₀ = ∑ i : Fin n, lam i := by
    calc (n : ℝ) * avg i₀ = ∑ i : Fin n, avg i := by
          rw [Finset.sum_congr rfl fun i _ ↦ havg_eq i i₀]; simp
      _ = ∑ σ : Equiv.Perm (Fin n), w * ∑ i : Fin n, lam i := by
          simp only [avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ ↦
            (Finset.mul_sum _ _ _).symm.trans (congrArg _ (Equiv.sum_comp σ lam))
      _ = ∑ i : Fin n, lam i := by simp [w, hcard_pos.ne']
  have havg_const : avg = (avg i₀) • (fun _ : Fin n ↦ (1 : ℝ)) := by ext i; simp [havg_eq i i₀]
  by_contra hS_le; push Not at hS_le
  rcases eq_or_lt_of_le (by nlinarith [havg_sum, (Nat.cast_pos.mpr hn : (0 : ℝ) < n)] :
      avg i₀ ≤ 0) with h0 | hneg
  · rw [h0, zero_smul] at havg_const; exact h0not (havg_const ▸ havg_mem)
  · have hmid := hconv havg_mem (hscale (neg_pos.mpr hneg) (horth fun _ ↦ one_pos))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    exact h0not ((show (1 / 2 : ℝ) • avg +
        (1 / 2 : ℝ) • ((-avg i₀) • (fun _ : Fin n ↦ (1 : ℝ))) = 0 by
      rw [havg_const]; ext; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring) ▸ hmid)

/-- Upward-closedness of any `IsSymmetricOpenConvexCone` under coordinatewise order. -/
theorem mem_of_le_of_isSymmetricOpenConvexCone {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) {lam mu : Fin n → ℝ} (hlam : lam ∈ Γ)
    (hle : ∀ i : Fin n, lam i ≤ mu i) : mu ∈ Γ := by
  rcases (isSymmetricOpenConvexCone_iff Γ).mp hΓ with ⟨hopen, hconv, _, hscale, _, horth⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen lam hlam
  have hlam' : (fun i ↦ lam i - r / 2) ∈ Γ := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro _; simp [abs_of_pos hr, half_lt_self hr]
  convert hscale (t := 2) two_pos (hconv hlam'
    (horth fun i ↦ show 0 < mu i - (lam i - r / 2) by linarith [hle i])
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) using 1
  ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Differentiability of $f$ at any interior point $\lambda \in \Gamma$. -/
theorem differentiableAt_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam : Fin n → ℝ}
    (hlam : lam ∈ Γ) : DifferentiableAt ℝ f lam := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  exact (hp.2.2.1.contDiffAt (((isSymmetricOpenConvexCone_iff Γ).mp hp.1).1.mem_nhds hlam)
    ).differentiableAt (by norm_num)

/-- Coordinate expansion of `fderiv ℝ f lam v` in terms of `vecPartial`. -/
theorem fderiv_eq_sum_vecPartial_mul (f : (Fin n → ℝ) → ℝ) (lam v : Fin n → ℝ) :
    fderiv ℝ f lam v = ∑ i : Fin n, vecPartial f lam i * v i := by
  conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, vecPartial_def]

/-- Directional derivative along a line in terms of `vecPartial`. -/
theorem hasDerivAt_line_vecPartial {f : (Fin n → ℝ) → ℝ} {lam v : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f lam) :
    HasDerivAt (fun t : ℝ ↦ f (lam + t • v)) (∑ i : Fin n, vecPartial f lam i * v i) 0 :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add lam) (by simp)).congr_deriv
    (fderiv_eq_sum_vecPartial_mul f lam v)

/-- First-order concavity inequality for any concave positively $1$-homogeneous function on a
cone with directional derivative $\sum_i w_i (\mu_i - \lambda_i)$ and $\sum_i w_i \lambda_i =
g(\lambda)$. -/
theorem sum_grad_mul_ge_of_concaveOn {Γ : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg_conc : ConcaveOn ℝ Γ g) {lam mu : Fin n → ℝ} (hlam : lam ∈ Γ) (hmu : mu ∈ Γ)
    {w : Fin n → ℝ}
    (hderiv : HasDerivAt (fun t : ℝ ↦ g (lam + t • (mu - lam)))
      (∑ i : Fin n, w i * (mu i - lam i)) 0)
    (heuler : ∑ i : Fin n, w i * lam i = g lam) : g mu ≤ ∑ i : Fin n, w i * mu i := by
  have hge_slope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      g mu - g lam ≤ (g (lam + t • (mu - lam)) - g lam) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hc := hg_conc.2 hlam hmu (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [show (1 - t) • lam + t • mu = lam + t • (mu - lam) by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul] at hc
    rw [le_div_iff₀ ht0]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ (g (lam + t • (mu - lam)) - g lam) / t)
      (𝓝[>] 0) (𝓝 (∑ i : Fin n, w i * (mu i - lam i))) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t); simp [slope_def_field]
  have hle := ge_of_tendsto hlim hge_slope
  linarith [show ∑ i : Fin n, w i * (mu i - lam i) =
    (∑ i : Fin n, w i * mu i) - ∑ i : Fin n, w i * lam i by
    simp_rw [mul_sub, Finset.sum_sub_distrib]]

/-- Euler's homogeneous function identity $\sum_i f_i(\lambda) \lambda_i = f(\lambda)$ on $\Gamma$.
-/
theorem euler_identity_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam : Fin n → ℝ}
    (hlam : lam ∈ Γ) : ∑ i : Fin n, vecPartial f lam i * lam i = f lam := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hev : (fun t : ℝ ↦ (1 + t) * f lam) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ f (lam + t • lam) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    rw [show lam + t • lam = (1 + t) • lam by ext i; simp [add_mul],
      hp.2.2.2.2.2.2.2 (by linarith) lam hlam]
  exact ((hasDerivAt_line_vecPartial
    (differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf hlam) (v := lam)
    ).congr_of_eventuallyEq hev).unique
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (f lam))

/-- Zero-homogeneity of partial derivatives $f_i(t \lambda) = f_i(\lambda)$ for $t > 0$. -/
theorem vecPartial_smul_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {t : ℝ} (ht : 0 < t)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) (i : Fin n) :
    vecPartial f (t • lam) i = vecPartial f lam i := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  let Lt : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := t • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have huniq := (((differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf
    (hcone.2.2.2.1 ht hlam)).hasFDerivAt.comp lam Lt.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hcone.1.mem_nhds hlam) fun x hx ↦
        (hp.2.2.2.2.2.2.2 ht x hx).symm)).unique
    ((differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf hlam).hasFDerivAt.const_mul t)
  have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) huniq
  simp only [ContinuousLinearMap.comp_apply, Lt, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, ← vecPartial_def] at happ
  exact mul_left_cancel₀ ht.ne' happ

/-- Permutation covariance $f_i(\lambda \circ \sigma) = f_{\sigma(i)}(\lambda)$ on $\Gamma$. -/
theorem vecPartial_comp_equiv_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f)
    (σ : Equiv.Perm (Fin n)) {lam : Fin n → ℝ} (hlam : lam ∈ Γ) (i : Fin n) :
    vecPartial f (lam ∘ σ) i = vecPartial f lam (σ i) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  let Lσ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ({ toFun := fun v ↦ v ∘ σ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap
  have huniq := (((differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf
    (hcone.2.2.2.2.1 σ hlam)).hasFDerivAt.comp lam Lσ.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hcone.1.mem_nhds hlam) fun x hx ↦
        (hp.2.2.2.1 σ x (subset_closure hx)).symm)).unique
    (differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf hlam).hasFDerivAt
  have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single (σ i) 1)) huniq
  simp only [ContinuousLinearMap.comp_apply, Lσ, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] at happ
  rwa [show (Pi.single (σ i) (1 : ℝ)) ∘ σ = Pi.single i (1 : ℝ) by
    ext j; simp [Pi.single_apply, σ.injective.eq_iff], ← vecPartial_def, ← vecPartial_def] at happ

/-- Vector supergradient inequality $f(\mu) \le \sum_i f_i(\lambda) \mu_i$ on $\Gamma$. -/
theorem supergradient_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam mu : Fin n → ℝ}
    (hlam : lam ∈ Γ) (hmu : mu ∈ Γ) : f mu ≤ ∑ i : Fin n, vecPartial f lam i * mu i :=
  sum_grad_mul_ge_of_concaveOn
    ((isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf).2.2.2.2.2.2.1 hlam hmu
    (hasDerivAt_line_vecPartial (differentiableAt_of_isConcaveHomogeneousSpectralOp hΓf hlam))
    (euler_identity_of_isConcaveHomogeneousSpectralOp hΓf hlam)

/-- Positivity of $f(\mathbf{1})$ and uniform trace lower bound $f(\mathbf{1}) \le \sum_i f_i$. -/
theorem ones_le_sum_vecPartial {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    0 < f (fun _ ↦ 1) ∧ f (fun _ ↦ 1) ≤ ∑ i : Fin n, vecPartial f lam i := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hones := ones_mem_isSymmetricOpenConvexCone hp.1
  exact ⟨hp.2.2.2.2.1.1 _ hones,
    by simpa using supergradient_of_isConcaveHomogeneousSpectralOp hΓf hlam hones⟩

/-- Every symmetric open convex cone is an admissible spectral domain. -/
theorem IsSymmetricOpenConvexCone.isAdmissibleSpectralDomain {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) : IsAdmissibleSpectralDomain Γ := by
  rcases (isSymmetricOpenConvexCone_iff Γ).mp hΓ with ⟨hopen, hconv, h0not, _, hperm, _⟩
  exact ⟨hopen, hconv, ⟨fun _ ↦ 1, ones_mem_isSymmetricOpenConvexCone hΓ⟩, h0not, hperm,
    fun hlam hle ↦ mem_of_le_of_isSymmetricOpenConvexCone hΓ hlam hle⟩

/-- Every concave positively $1$-homogeneous spectral operator is a concave spectral operator. -/
theorem IsConcaveHomogeneousSpectralOp.isConcaveSpectralOp {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) :
    IsConcaveSpectralOp Γ f := by
  rcases (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf with
    ⟨hΓ, hcont, hcd, hsym, hpos, hpart, hconc, _⟩
  refine ⟨hΓ.isAdmissibleSpectralDomain, hcont, hcd, hsym, hpos, hpart, hconc,
    fun _ _ ↦ ⟨f (fun _ ↦ 1),
      (ones_le_sum_vecPartial hΓf (ones_mem_isSymmetricOpenConvexCone hΓ)).1,
      fun lam hlam _ ↦ (ones_le_sum_vecPartial hΓf hlam).2⟩⟩

/-- Monotonicity of $f$ on $\Gamma$ with respect to the coordinatewise partial order. -/
theorem mono_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam mu : Fin n → ℝ} (hlam : lam ∈ Γ)
    (hle : ∀ i : Fin n, lam i ≤ mu i) : f lam ≤ f mu := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hmu : mu ∈ Γ := mem_of_le_of_isSymmetricOpenConvexCone hp.1 hlam hle
  rw [← euler_identity_of_isConcaveHomogeneousSpectralOp hΓf hmu]
  exact (supergradient_of_isConcaveHomogeneousSpectralOp hΓf hmu hlam).trans
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hp.2.2.2.2.2.1 mu hmu i).le)

/-- Maximum-eigenvalue upper bound: $\lambda_i \le b$ ($b > 0$) implies $f(\lambda) \le b f(1)$. -/
theorem apply_le_mul_ones_of_forall_le {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam : Fin n → ℝ} (hlam : lam ∈ Γ)
    {b : ℝ} (hb : 0 < b) (hle : ∀ i : Fin n, lam i ≤ b) : f lam ≤ b * f (fun _ ↦ 1) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have h1 := mono_of_isConcaveHomogeneousSpectralOp hΓf (mu := fun _ ↦ b) hlam hle
  have h2 := hp.2.2.2.2.2.2.2 hb (fun _ : Fin n ↦ (1 : ℝ))
    (ones_mem_isSymmetricOpenConvexCone hp.1)
  rw [show b • (fun _ : Fin n ↦ (1 : ℝ)) = fun _ ↦ b by ext; simp] at h2; linarith

/-- Superadditivity of $f$ on $\Gamma$: $f(\lambda) + f(\mu) \le f(\lambda + \mu)$. -/
theorem superadd_of_isConcaveHomogeneousSpectralOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam mu : Fin n → ℝ} (hlam : lam ∈ Γ)
    (hmu : mu ∈ Γ) : lam + mu ∈ Γ ∧ f lam + f mu ≤ f (lam + mu) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  have hconv := hcone.2.1; have hconc := hp.2.2.2.2.2.2.1.2
  have hsum : lam + mu ∈ Γ := by
    have hmid := @hconv _ (hcone.2.2.2.1 two_pos hlam) _ (hcone.2.2.2.1 two_pos hmu)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc := @hconc _ (hcone.2.2.2.1 two_pos hlam) _ (hcone.2.2.2.1 two_pos hmu)
    (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (2 : ℝ) • lam + (1 / 2 : ℝ) • (2 : ℝ) • mu = lam + mu by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    smul_eq_mul, smul_eq_mul, hp.2.2.2.2.2.2.2 two_pos lam hlam,
    hp.2.2.2.2.2.2.2 two_pos mu hmu] at hc
  exact ⟨hsum, by linarith⟩

/-- Reverse ordering of partial derivatives: $\lambda_i \le \lambda_j \implies f_j \le f_i$. -/
theorem vecPartial_le_of_le {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {lam : Fin n → ℝ} (hlam : lam ∈ Γ)
    {i j : Fin n} (hij_le : lam i ≤ lam j) : vecPartial f lam j ≤ vecPartial f lam i := by
  by_cases hij : i = j; · subst hij; exact le_rfl
  classical
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  rcases eq_or_lt_of_le hij_le with heq_val | hlt_val
  · have hswap : lam ∘ σ = lam := by
      ext r; by_cases hri : r = i; · subst hri; simp [σ, heq_val]
      by_cases hrj : r = j; · subst hrj; simp [σ, heq_val]
      simp [σ, Equiv.swap_apply_of_ne_of_ne hri hrj]
    have hc := vecPartial_comp_equiv_of_isConcaveHomogeneousSpectralOp hΓf σ hlam i
    rw [hswap, Equiv.swap_apply_left] at hc; exact hc.ge
  · have hsup := supergradient_of_isConcaveHomogeneousSpectralOp hΓf hlam (hcone.2.2.2.2.1 σ hlam)
    rw [hp.2.2.2.1 σ lam (subset_closure hlam),
      ← euler_identity_of_isConcaveHomogeneousSpectralOp hΓf hlam] at hsup
    let term : Fin n → ℝ := fun r ↦ vecPartial f lam r * lam (σ r) - vecPartial f lam r * lam r
    have hdiff : (∑ r : Fin n, vecPartial f lam r * (lam ∘ σ) r) -
        (∑ r : Fin n, vecPartial f lam r * lam r) =
        (vecPartial f lam i - vecPartial f lam j) * (lam j - lam i) := by
      rw [← Finset.sum_sub_distrib]; change ∑ r : Fin n, term r = _
      rw [show ∑ r : Fin n, term r = term i + term j by
        rw [← Finset.sum_pair hij]
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        dsimp [term]; rw [Equiv.swap_apply_of_ne_of_ne hr.1 hr.2, sub_self]]
      simp only [term, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    nlinarith

end ConeAndVectorCalculus

section MatrixLiftAndComparison

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private lemma spectralSymmPart_eigs_eq {M S : Mat} (hS : S.IsHermitian)
    (hMS : spectralSymmPart M = S) :
    (isHermitian_spectralSymmPart M).eigenvalues = hS.eigenvalues := by subst hMS; rfl

private lemma isHermitian_smul_real {a : ℝ} {M : Mat} (hM : M.IsHermitian) :
    (a • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    show Mᵀ = M from by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq]

private lemma isHermitian_conj_orth {A O : Mat} (hA : A.IsHermitian) :
    (Oᵀ * A * O).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    show Aᵀ = A from by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq,
    Matrix.mul_assoc]

private lemma eigU_orth {M : Mat} (hM : M.IsHermitian) :
    ((hM.eigenvectorUnitary : Mat)ᵀ * (hM.eigenvectorUnitary : Mat) = 1) ∧
    ((hM.eigenvectorUnitary : Mat) * (hM.eigenvectorUnitary : Mat)ᵀ = 1) ∧
    (M = (hM.eigenvectorUnitary : Mat) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Mat)ᵀ) := by
  have h2 : (hM.eigenvectorUnitary : Mat) * (hM.eigenvectorUnitary : Mat)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  refine ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h2, h2, ?_⟩
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hM.spectral_theorem

private lemma eigU_conj_diag {M : Mat} (hM : M.IsHermitian) :
    ((hM.eigenvectorUnitary : Mat)ᵀ * (hM.eigenvectorUnitary : Mat) = 1) ∧
    ((hM.eigenvectorUnitary : Mat) * (hM.eigenvectorUnitary : Mat)ᵀ = 1) ∧
    ((hM.eigenvectorUnitary : Mat)ᵀ * M * (hM.eigenvectorUnitary : Mat) =
      Matrix.diagonal hM.eigenvalues) := by
  obtain ⟨h1, h2, hspec⟩ := eigU_orth hM
  refine ⟨h1, h2, ?_⟩
  conv_lhs => arg 1; arg 2; rw [hspec]
  calc _ = (hM.eigenvectorUnitary : Mat)ᵀ * (hM.eigenvectorUnitary : Mat) *
          Matrix.diagonal hM.eigenvalues *
          ((hM.eigenvectorUnitary : Mat)ᵀ * (hM.eigenvectorUnitary : Mat)) := by
        simp [Matrix.mul_assoc]
    _ = Matrix.diagonal hM.eigenvalues := by rw [h1, Matrix.one_mul, Matrix.mul_one]

private lemma dotProduct_conj_orth_nonneg {N U : Mat} (hN : N.PosSemidef) (k : Fin n) :
    0 ≤ (Uᵀ * N * U) k k := by
  rw [show (Uᵀ * N * U) k k = (fun r ↦ U r k) ⬝ᵥ (N *ᵥ (fun r ↦ U r k)) by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm]
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hN).2 (fun r ↦ U r k)

private lemma eq_perm_of_roots_eq {u v : Fin n → ℝ}
    (h : Multiset.map u Finset.univ.val = Multiset.map v Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), u = v ∘ σ := by
  classical
  have hEquiv : ∀ r : ℝ, {i : Fin n // u i = r} ≃ {i : Fin n // v i = r} := fun r ↦
    Fintype.equivOfCardEq <| by
      have hc := congrArg (Multiset.count r) h; simp only [Multiset.count_map] at hc
      simpa [Fintype.card_subtype, Finset.card_def, Finset.filter_val, eq_comm] using hc
  let e1 : Fin n ≃ Σ r : ℝ, {i : Fin n // u i = r} :=
    ⟨fun i ↦ ⟨u i, ⟨i, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl, fun ⟨_, ⟨_, hi⟩⟩ ↦ by subst hi; rfl⟩
  let e2 : Fin n ≃ Σ r : ℝ, {i : Fin n // v i = r} :=
    ⟨fun i ↦ ⟨v i, ⟨i, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl, fun ⟨_, ⟨_, hi⟩⟩ ↦ by subst hi; rfl⟩
  exact ⟨(e1.trans (Equiv.sigmaCongrRight hEquiv)).trans e2.symm,
    funext fun i ↦ (hEquiv (u i) ⟨i, rfl⟩).2.symm⟩

private lemma eigenvalues_eq_perm_of_charpoly_diagonal {A : Mat} (hA : A.IsHermitian)
    {w : Fin n → ℝ} (hcp : (Matrix.diagonal w).charpoly = A.charpoly) :
    ∃ σ : Equiv.Perm (Fin n), hA.eigenvalues = w ∘ σ := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1
  refine eq_perm_of_roots_eq ?_
  rw [← h1, ← hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, ← Multiset.bind_singleton]

private lemma eigenvalues_eq_perm_of_isHermitian_conj {A O : Mat}
    (hA : A.IsHermitian) (hO : Oᵀ * O = 1) (hB : (Oᵀ * A * O).IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n), hB.eigenvalues = hA.eigenvalues ∘ σ := by
  have hO' : O * Oᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hO
  have hcp := (Matrix.charpoly_mul_comm (Oᵀ * A) O).trans
    (by rw [← Matrix.mul_assoc, hO', Matrix.one_mul])
  have h1 := hB.roots_charpoly_eq_eigenvalues; have h2 := hA.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2
  exact eq_perm_of_roots_eq (by rw [← h1, hcp, h2])

private lemma eigenvalues_one_eq_ones :
    (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).eigenvalues = fun _ ↦ 1 := by
  have hcp : (Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ))).charpoly = (1 : Mat).charpoly := by simp
  obtain ⟨σ, hσ⟩ := eigenvalues_eq_perm_of_charpoly_diagonal Matrix.isHermitian_one hcp
  simpa [Function.comp_def] using hσ

/-- The identity matrix $I_n$ lies in `spectralMatrixCone Γ` for every
`IsSymmetricOpenConvexCone Γ`. -/
theorem one_mem_spectralMatrixCone {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) : (1 : Mat) ∈ spectralMatrixCone Γ := by
  rw [mem_spectralMatrixCone_iff_eigenvalues Matrix.isHermitian_one, eigenvalues_one_eq_ones]
  exact ones_mem_isSymmetricOpenConvexCone hΓ

/-- Positivity of $\mathrm{tr}(M)$ for $M \in \mathcal{K}_\Gamma$ ($n \ge 1$). -/
theorem trace_pos_of_mem_spectralMatrixCone (hn : 1 ≤ n) {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) {M : Mat} (hM : M ∈ spectralMatrixCone Γ) :
    0 < M.trace := by
  have hM' := (mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM
  have htr : M.trace = ∑ i : Fin n, hM.1.eigenvalues i := by
    simpa using hM.1.trace_eq_sum_eigenvalues
  rw [htr]; exact sum_pos_of_isSymmetricOpenConvexCone hn hΓ hM'

/-- The zero matrix never lies in `spectralMatrixCone Γ`. -/
theorem zero_notMem_spectralMatrixCone {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) : (0 : Mat) ∉ spectralMatrixCone Γ := fun h0 ↦ by
  have h0' := (mem_spectralMatrixCone_iff_eigenvalues Matrix.isHermitian_zero).mp h0
  have heig : (Matrix.isHermitian_zero (n := Fin n) (α := ℝ)).eigenvalues = 0 :=
    (Matrix.isHermitian_zero.eigenvalues_eq_zero_iff).mpr rfl
  exact ((isSymmetricOpenConvexCone_iff Γ).mp hΓ).2.2.1 (heig ▸ h0')

/-- Evaluation of the lifted operator at $I_n$: $F_{\Gamma, f}(I_n) = f(\mathbf{1})$. -/
theorem spectralMatrixOp_one_eq {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓ : IsSymmetricOpenConvexCone Γ) :
    spectralMatrixOp Γ f (1 : Mat) = f (fun _ ↦ 1) := by
  rw [spectralMatrixOp_eq_apply_eigenvalues Matrix.isHermitian_one
    (one_mem_spectralMatrixCone hΓ), eigenvalues_one_eq_ones]

/-- Orthogonal conjugation invariance of `spectralMatrixCone Γ`. -/
theorem mem_spectralMatrixCone_conj_orth {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) {M O : Mat} (hO : Oᵀ * O = 1)
    (hM : M ∈ spectralMatrixCone Γ) : Oᵀ * M * O ∈ spectralMatrixCone Γ := by
  have hBH := isHermitian_conj_orth (O := O) hM.1
  obtain ⟨σ, hσ⟩ := eigenvalues_eq_perm_of_isHermitian_conj hM.1 hO hBH
  rw [mem_spectralMatrixCone_iff_eigenvalues hBH, hσ]
  exact ((isSymmetricOpenConvexCone_iff Γ).mp hΓ).2.2.2.2.1 σ
    ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM)

/-- Orthogonal conjugation invariance of `spectralMatrixOp Γ f` on symmetric matrices. -/
theorem spectralMatrixOp_conj_orth {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {M O : Mat} (hO : Oᵀ * O = 1)
    (hM : M.IsHermitian) : spectralMatrixOp Γ f (Oᵀ * M * O) = spectralMatrixOp Γ f M := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hBH := isHermitian_conj_orth (O := O) hM
  obtain ⟨σ, hσ⟩ := eigenvalues_eq_perm_of_isHermitian_conj hM hO hBH
  by_cases hMΓ : M ∈ spectralMatrixCone Γ
  · rw [spectralMatrixOp_eq_apply_eigenvalues hBH (mem_spectralMatrixCone_conj_orth hp.1 hO hMΓ),
      spectralMatrixOp_eq_apply_eigenvalues hM hMΓ, hσ]
    exact hp.2.2.2.1 σ _ (subset_closure ((mem_spectralMatrixCone_iff_eigenvalues hM).mp hMΓ))
  · have hBΓ : Oᵀ * M * O ∉ spectralMatrixCone Γ := fun h ↦ by
      have hO' : O * Oᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hO
      have hback := mem_spectralMatrixCone_conj_orth hp.1 (O := Oᵀ) (by simpa using hO') h
      exact hMΓ ((show (Oᵀ)ᵀ * (Oᵀ * M * O) * Oᵀ = M by
        rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hO',
          Matrix.one_mul, Matrix.mul_assoc, hO', Matrix.mul_one]) ▸ hback)
    have hnotB : (isHermitian_spectralSymmPart (Oᵀ * M * O)).eigenvalues ∉ Γ := fun h ↦
      hBΓ ((mem_spectralMatrixCone_iff_eigenvalues hBH).mpr
        (spectralSymmPart_eigs_eq hBH (spectralSymmPart_of_isHermitian hBH) ▸ h))
    have hnotM : (isHermitian_spectralSymmPart M).eigenvalues ∉ Γ := fun h ↦
      hMΓ ((mem_spectralMatrixCone_iff_eigenvalues hM).mpr
        (spectralSymmPart_eigs_eq hM (spectralSymmPart_of_isHermitian hM) ▸ h))
    rw [spectralMatrixOp_of_notMem hnotB, spectralMatrixOp_of_notMem hnotM]

private lemma smul_eigs_perm {t : ℝ} {M : Mat} (hM : M.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n),
      (isHermitian_smul_real (a := t) hM).eigenvalues = (t • hM.eigenvalues) ∘ σ := by
  obtain ⟨_, hO', hMconj⟩ := eigU_conj_diag hM
  set U : Mat := (hM.eigenvectorUnitary : Mat)
  have hconj : Uᵀ * (t • M) * U = Matrix.diagonal (t • hM.eigenvalues) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hMconj]; ext i j; by_cases h : i = j <;> simp [h]
  have hcp : (Matrix.diagonal (t • hM.eigenvalues)).charpoly = (t • M).charpoly := by
    rw [← hconj]
    exact (Matrix.charpoly_mul_comm (Uᵀ * (t • M)) U).trans
      (by rw [← Matrix.mul_assoc, hO', Matrix.one_mul])
  exact eigenvalues_eq_perm_of_charpoly_diagonal (isHermitian_smul_real hM) hcp

/-- Positive scaling invariance of `spectralMatrixCone Γ`. -/
theorem mem_spectralMatrixCone_smul {Γ : Set (Fin n → ℝ)} (hΓ : IsSymmetricOpenConvexCone Γ)
    {t : ℝ} (ht : 0 < t) {M : Mat} (hM : M ∈ spectralMatrixCone Γ) :
    t • M ∈ spectralMatrixCone Γ := by
  have htH := isHermitian_smul_real (a := t) hM.1
  obtain ⟨σ, hσ⟩ := smul_eigs_perm (t := t) hM.1
  rw [mem_spectralMatrixCone_iff_eigenvalues htH, hσ]
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hΓ
  exact hcone.2.2.2.2.1 σ (hcone.2.2.2.1 ht ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM))

/-- Positive $1$-homogeneity of `spectralMatrixOp Γ f` on $\mathcal{K}_\Gamma$. -/
theorem spectralMatrixOp_smul {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {t : ℝ} (ht : 0 < t) {M : Mat}
    (hM : M ∈ spectralMatrixCone Γ) :
    spectralMatrixOp Γ f (t • M) = t * spectralMatrixOp Γ f M := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have htH := isHermitian_smul_real (a := t) hM.1
  obtain ⟨σ, hσ⟩ := smul_eigs_perm (t := t) hM.1
  rw [spectralMatrixOp_eq_apply_eigenvalues htH (mem_spectralMatrixCone_smul hp.1 ht hM),
    spectralMatrixOp_eq_apply_eigenvalues hM.1 hM, hσ, hp.2.2.2.1 σ _
    (subset_closure (((isSymmetricOpenConvexCone_iff Γ).mp hp.1).2.2.2.1 ht
      ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM)))]
  exact hp.2.2.2.2.2.2.2 ht _ ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM)

private lemma schur_diag_mem_convexHull {X U : Mat} (hX : X.IsHermitian) (hU : Uᵀ * U = 1) :
    (fun k : Fin n ↦ (Uᵀ * X * U) k k) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hX.eigenvalues ∘ σ) := by
  obtain ⟨_, _, hX_spec⟩ := eigU_orth hX
  have hUT_mem : Uᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hschur := Matrix.re_diag_mul_diagonal_mul_star_mem_convexHull (𝕜 := ℝ)
    (Submonoid.mul_mem _ hUT_mem hX.eigenvectorUnitary.2) hX.eigenvalues
  refine (congrArg (fun v : Fin n → ℝ ↦ v ∈ convexHull ℝ _) ?_).mp hschur
  ext k; simp only [RCLike.re_to_real, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  conv_rhs => rw [hX_spec]
  simp [Matrix.mul_assoc]

/-- Upward PSD-closedness of `spectralMatrixCone Γ`. -/
theorem mem_spectralMatrixCone_add_posSemidef {Γ : Set (Fin n → ℝ)}
    (hΓ : IsSymmetricOpenConvexCone Γ) {M N : Mat} (hM : M ∈ spectralMatrixCone Γ)
    (hN : N.PosSemidef) : M + N ∈ spectralMatrixCone Γ := by
  have hCH : (M + N).IsHermitian := hM.1.add hN.1
  rw [mem_spectralMatrixCone_iff_eigenvalues hCH]
  obtain ⟨hU_orth, _, hconj⟩ := eigU_conj_diag hCH
  set U : Mat := (hCH.eigenvectorUnitary : Mat)
  have hdiagM : (fun k : Fin n ↦ (Uᵀ * M * U) k k) ∈ Γ := convexHull_min (by
    rintro _ ⟨σ, rfl⟩
    exact ((isSymmetricOpenConvexCone_iff Γ).mp hΓ).2.2.2.2.1 σ
      ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM))
    ((isSymmetricOpenConvexCone_iff Γ).mp hΓ).2.1 (schur_diag_mem_convexHull hM.1 hU_orth)
  refine mem_of_le_of_isSymmetricOpenConvexCone hΓ hdiagM fun k ↦ ?_
  have hk := congrFun (congrFun hconj k) k
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_apply_eq] at hk
  linarith [dotProduct_conj_orth_nonneg hN k (U := U)]

/-- Nonnegativity of `spectralMatrixOp Γ f` everywhere on $\mathbb{R}^{n \times n}$. -/
theorem spectralMatrixOp_nonneg_of_isHermitian {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) (M : Mat) : 0 ≤ spectralMatrixOp Γ f M := by
  by_cases hM : (isHermitian_spectralSymmPart M).eigenvalues ∈ Γ
  · rw [spectralMatrixOp_of_mem hM]
    exact (((isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf).2.2.2.2.1.1 _ hM).le
  · rw [spectralMatrixOp_of_notMem hM]

/-- Global continuity of the zero-extended vector profile `coneZeroExtendVec Γ f`. -/
theorem continuous_coneZeroExtendVec {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) : Continuous (coneZeroExtendVec Γ f) := by
  rw [continuous_iff_continuousAt]; intro lam
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hopen := ((isSymmetricOpenConvexCone_iff Γ).mp hp.1).1
  by_cases hlam : lam ∈ Γ
  · exact ((hp.2.1 lam (subset_closure hlam)).continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hlam) subset_closure)).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hlam) fun _ hmu ↦
        (coneZeroExtendVec_of_mem hmu).symm)
  · by_cases hcl : lam ∈ closure Γ
    · rw [ContinuousAt, coneZeroExtendVec_of_notMem hlam, Metric.tendsto_nhds]; intro ε hε
      have hf0 : f lam = 0 := hp.2.2.2.2.1.2 lam ⟨hcl, fun h ↦ hlam (hopen.interior_eq ▸ h)⟩
      have ht := (Metric.tendsto_nhds.mp (hp.2.1 lam hcl)) ε hε
      rw [hf0, eventually_nhdsWithin_iff] at ht
      exact ht.mono fun mu hmu ↦ by
        by_cases hmuΓ : mu ∈ Γ
        · rw [coneZeroExtendVec_of_mem hmuΓ]; exact hmu (subset_closure hmuΓ)
        · rw [coneZeroExtendVec_of_notMem hmuΓ, dist_self]; exact hε
    · exact continuousAt_const.congr (Filter.eventually_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hcl) fun _ hmu ↦
        (coneZeroExtendVec_of_notMem fun h ↦ hmu (subset_closure h)).symm)

/-- Global continuity of the lifted spectral operator `spectralMatrixOp Γ f`. -/
theorem continuous_spectralMatrixOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) : Continuous (spectralMatrixOp Γ f) := by
  let symmCLM : Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap
    { toFun := spectralSymmPart
      map_add' := spectralSymmPart_add
      map_smul' := spectralSymmPart_smul }
  have heig : Continuous (fun M : Mat ↦ (isHermitian_spectralSymmPart M).eigenvalues) :=
    (Matrix.continuous_eigenvalues (n := Fin n) (𝕜 := ℝ)).comp
      (Continuous.subtype_mk (f := fun M : Mat ↦ symmCLM M)
        symmCLM.continuous fun M ↦ isHermitian_spectralSymmPart M)
  rw [show spectralMatrixOp Γ f = (coneZeroExtendVec Γ f) ∘
      (fun M : Mat ↦ (isHermitian_spectralSymmPart M).eigenvalues) from
    funext fun M ↦ spectralMatrixOp_def Γ f M]
  exact (continuous_coneZeroExtendVec hΓf).comp heig

/-- Continuity of `spectralMatrixOp Γ f` restricted to real symmetric matrices. -/
theorem continuousOn_spectralMatrixOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) :
    ContinuousOn (spectralMatrixOp Γ f) {M : Mat | M.IsHermitian} :=
  (continuous_spectralMatrixOp hΓf).continuousOn

/-- Degenerate ellipticity of `spectralMatrixOp Γ f` on $\mathcal{K}_\Gamma$ via Schur–Horn. -/
theorem isSymmDegenerateEllipticOn_spectralMatrixOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) :
    IsSymmDegenerateEllipticOn (spectralMatrixCone Γ) (spectralMatrixOp Γ f) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  intro M hM N hN
  have hSM : M + N ∈ spectralMatrixCone Γ :=
    mem_spectralMatrixCone_add_posSemidef hp.1 hM hN
  rw [spectralMatrixOp_eq_apply_eigenvalues hM.1 hM,
    spectralMatrixOp_eq_apply_eigenvalues hSM.1 hSM]
  obtain ⟨hU_orth, _, hconj⟩ := eigU_conj_diag hSM.1
  set U : Mat := (hSM.1.eigenvectorUnitary : Mat)
  set dM : Fin n → ℝ := fun k ↦ (Uᵀ * M * U) k k
  let S : Set (Fin n → ℝ) := {lam ∈ Γ | f hM.1.eigenvalues ≤ f lam}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦
    ⟨hcone.2.1 hx.1 hy.1 ha hb hab, by
      have hc := hp.2.2.2.2.2.2.1.2 hx.1 hy.1 ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hc
      have heq : f hM.1.eigenvalues = a * f hM.1.eigenvalues + b * f hM.1.eigenvalues := by
        rw [← add_mul, hab, one_mul]
      exact heq.trans_le (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)) |>.trans hc⟩
  have hdM_mem : dM ∈ S := convexHull_min (by
    rintro _ ⟨σ, rfl⟩
    refine ⟨hcone.2.2.2.2.1 σ ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM), ?_⟩
    rw [hp.2.2.2.1 σ _ (subset_closure ((mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM))])
    hS_conv (schur_diag_mem_convexHull hM.1 hU_orth)
  refine hdM_mem.2.trans (mono_of_isConcaveHomogeneousSpectralOp hΓf hdM_mem.1 fun k ↦ ?_)
  have hk := congrFun (congrFun hconj k) k
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_apply_eq] at hk
  linarith [dotProduct_conj_orth_nonneg hN k (U := U)]

/-- Global degenerate ellipticity of `spectralMatrixOp Γ f` on real symmetric matrices. -/
theorem isSymmDegenerateElliptic_spectralMatrixOp {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) :
    IsSymmDegenerateElliptic (spectralMatrixOp Γ f) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hell := isSymmDegenerateEllipticOn_spectralMatrixOp hΓf
  intro M hM N hN
  rw [← coneZeroExtend_spectralMatrixOp_eq hM, ← coneZeroExtend_spectralMatrixOp_eq (hM.add hN.1)]
  exact isSymmDegenerateElliptic_coneZeroExtend
    (fun _ hA B hB ↦ mem_spectralMatrixCone_add_posSemidef hp.1 hA hB)
    (fun _ _ ↦ spectralMatrixOp_nonneg_of_isHermitian hΓf _) hell M hM N hN

/-- Strict positivity increment under $M \mapsto M + \varepsilon I_n$ on $\mathcal{K}_\Gamma$. -/
theorem spectralMatrixOp_add_smul_one_lt {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {M : Mat} (hM : M ∈ spectralMatrixCone Γ)
    {ε : ℝ} (hε : 0 < ε) :
    M + ε • (1 : Mat) ∈ spectralMatrixCone Γ ∧
      spectralMatrixOp Γ f M + ε * f (fun _ ↦ 1) ≤
        spectralMatrixOp Γ f (M + ε • (1 : Mat)) ∧
      spectralMatrixOp Γ f M < spectralMatrixOp Γ f (M + ε • (1 : Mat)) := by
  have hp := (isConcaveHomogeneousSpectralOp_iff Γ f).mp hΓf
  have hcone := (isSymmetricOpenConvexCone_iff Γ).mp hp.1
  have hMεH : (M + ε • (1 : Mat)).IsHermitian :=
    hM.1.add (isHermitian_smul_real Matrix.isHermitian_one)
  have hε1_psd : (ε • (1 : Mat)).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_real Matrix.isHermitian_one)
      fun x ↦ by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg hε.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hMε_cone : M + ε • (1 : Mat) ∈ spectralMatrixCone Γ :=
    mem_spectralMatrixCone_add_posSemidef hp.1 hM hε1_psd
  obtain ⟨hU_orth, hO', hMconj⟩ := eigU_conj_diag hM.1
  set U : Mat := (hM.1.eigenvectorUnitary : Mat)
  have hconj : Uᵀ * (M + ε • (1 : Mat)) * U =
      Matrix.diagonal (hM.1.eigenvalues + fun _ ↦ ε) := by
    rw [Matrix.mul_add, Matrix.add_mul, hMconj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU_orth]
    ext i j; by_cases h : i = j <;> simp [h]
  have hcp : (Matrix.diagonal (hM.1.eigenvalues + fun _ ↦ ε)).charpoly =
      (M + ε • (1 : Mat)).charpoly := by
    rw [← hconj]; exact (Matrix.charpoly_mul_comm (Uᵀ * (M + ε • 1)) U).trans
      (by rw [← Matrix.mul_assoc, hO', Matrix.one_mul])
  obtain ⟨σ, hσ⟩ := eigenvalues_eq_perm_of_charpoly_diagonal hMεH hcp
  have hM_eig : hM.1.eigenvalues ∈ Γ := (mem_spectralMatrixCone_iff_eigenvalues hM.1).mp hM
  have hε1 : (fun _ : Fin n ↦ ε) ∈ Γ := by
    rw [show (fun _ : Fin n ↦ ε) = ε • (fun _ : Fin n ↦ (1 : ℝ)) by ext; simp]
    exact hcone.2.2.2.1 hε (ones_mem_isSymmetricOpenConvexCone hp.1)
  obtain ⟨hsum_mem, hsuper⟩ := superadd_of_isConcaveHomogeneousSpectralOp hΓf hM_eig hε1
  have hf_eq_sum : spectralMatrixOp Γ f (M + ε • (1 : Mat)) =
      f (hM.1.eigenvalues + fun _ ↦ ε) := by
    rw [spectralMatrixOp_eq_apply_eigenvalues hMεH hMε_cone, hσ]
    exact hp.2.2.2.1 σ _ (subset_closure hsum_mem)
  have hf_ε : f (fun _ : Fin n ↦ ε) = ε * f (fun _ ↦ 1) := by
    rw [show (fun _ : Fin n ↦ ε) = ε • (fun _ : Fin n ↦ (1 : ℝ)) by ext; simp]
    exact hp.2.2.2.2.2.2.2 hε _ (ones_mem_isSymmetricOpenConvexCone hp.1)
  have hf_ones_pos : 0 < f (fun _ ↦ 1) :=
    hp.2.2.2.2.1.1 _ (ones_mem_isSymmetricOpenConvexCone hp.1)
  rw [spectralMatrixOp_eq_apply_eigenvalues hM.1 hM, hf_eq_sum]
  exact ⟨hMε_cone, by linarith, by nlinarith⟩

/-- Monotone power invariance of viscosity solutions for $F_{\Gamma,f}(D^2 u)^m = c_1^m$. -/
theorem isMatrixViscositySolution_spectralMatrixOp_pow_iff {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {c₁ : ℝ} (hc₁ : 0 < c₁)
    {m : ℕ} (hm : 1 ≤ m) {Ω : Set E} {u : E → ℝ} :
    IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ f M ^ m - c₁ ^ m) Ω u ↔
      IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ f M - c₁) Ω u := by
  let Φ : ℝ → ℝ := fun t ↦ (t + c₁) ^ m - c₁ ^ m
  have heq : (fun M ↦ spectralMatrixOp Γ f M ^ m - c₁ ^ m) =
      fun M ↦ Φ (spectralMatrixOp Γ f M - c₁) := by
    ext M; dsimp [Φ]; ring
  rw [heq]
  refine isMatrixViscositySolution_comp_iff (fun M _ ↦ ?_)
  have hnn : 0 ≤ spectralMatrixOp Γ f M := spectralMatrixOp_nonneg_of_isHermitian hΓf M
  have hm0 : m ≠ 0 := by omega
  constructor
  · rw [show Φ (spectralMatrixOp Γ f M - c₁) = spectralMatrixOp Γ f M ^ m - c₁ ^ m by
      dsimp [Φ]; ring, sub_nonneg, sub_nonneg]
    exact ⟨fun h ↦ by
        by_contra hlt; push Not at hlt
        exact absurd (pow_lt_pow_left₀ hlt hnn hm0) (not_lt.mpr h),
      fun h ↦ pow_le_pow_left₀ hc₁.le h m⟩
  · rw [show Φ (spectralMatrixOp Γ f M - c₁) = spectralMatrixOp Γ f M ^ m - c₁ ^ m by
      dsimp [Φ]; ring, sub_nonpos, sub_nonpos]
    exact ⟨fun h ↦ by
        by_contra hlt; push Not at hlt
        exact absurd (pow_lt_pow_left₀ hlt hc₁.le hm0) (not_lt.mpr h),
      fun h ↦ pow_le_pow_left₀ hnn h m⟩

/-- Monotone power invariance for $F_{\Gamma,f}(D^2 u)^m = c$ ($c > 0$). -/
theorem isMatrixViscositySolution_spectralMatrixOp_pow_eq_iff {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {c : ℝ} (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) {Ω : Set E} {u : E → ℝ} :
    IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ f M ^ m - c) Ω u ↔
      IsMatrixViscositySolution (fun M ↦ spectralMatrixOp Γ f M - c ^ ((1 : ℝ) / m)) Ω u := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1_pos : 0 < c ^ ((1 : ℝ) / m) := Real.rpow_pos_of_pos hc _
  have hc1_pow : (c ^ ((1 : ℝ) / m)) ^ m = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_cancel hm0, Real.rpow_one]
  have h := isMatrixViscositySolution_spectralMatrixOp_pow_iff hΓf hc1_pos hm (Ω := Ω) (u := u)
  rwa [hc1_pow] at h

/-- Classical comparison principle on balls for `spectralMatrixOp Γ f`
(`\label{prop:shp-cmp-spectral-comparison}`). -/
theorem spectralMatrixOp_comparison_ball {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {x₀ : E} {R : ℝ} (hR : 0 < R) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hv_cont : ContinuousOn v (Metric.closedBall x₀ R))
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.ball x₀ R)) (hv_c2 : ContDiffOn ℝ 2 v (Metric.ball x₀ R))
    (hu_adm : ∀ x ∈ Metric.ball x₀ R, TauCeti.PDE.euclidHessian u x ∈ spectralMatrixCone Γ)
    (hpde : ∀ x ∈ Metric.ball x₀ R,
      spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x) ≤
        spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian u x))
    (hbdy : ∀ z ∈ Metric.sphere x₀ R, u z ≤ v z) :
    ∀ x ∈ Metric.closedBall x₀ R, u x ≤ v x := by
  by_contra hnot; push Not at hnot
  obtain ⟨z₀, hz₀, hz₀_lt⟩ := hnot
  have hcb_ne : (Metric.closedBall x₀ R).Nonempty := ⟨x₀, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn hcb_ne (hu_cont.sub hv_cont)
  set m : ℝ := u y₀ - v y₀
  have hmax_z₀ : u z₀ - v z₀ ≤ m := hmax hz₀
  have hm_pos : 0 < m := by linarith
  let ε : ℝ := m / (R ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  let q : E → ℝ := matQuadPoly (ε / 2 * R ^ 2) 0 (-(ε • (1 : Mat))) x₀
  have hq_val : ∀ x : E, q x = -((ε / 2) * (‖x - x₀‖ ^ 2 - R ^ 2)) := fun x ↦ by
    have hadd := matQuadPoly_add_smul_one (ε / 2 * R ^ 2) 0 (-(ε • (1 : Mat))) ε x₀ x
    simp only [neg_add_cancel, matQuadPoly_def, inner_zero_left, add_zero, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, mul_zero] at hadd
    dsimp [q]; rw [matQuadPoly_def]; simp only [inner_zero_left, add_zero]; linarith
  have hq_cd : ContDiff ℝ 2 q := contDiff_matQuadPoly 2 _ _ _ _
  let uε : E → ℝ := fun x ↦ u x - q x
  have huε_cont : ContinuousOn (fun x ↦ uε x - v x) (Metric.closedBall x₀ R) :=
    (hu_cont.sub hq_cd.continuous.continuousOn).sub hv_cont
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn hcb_ne huε_cont
  have hy_ball : y ∈ Metric.ball x₀ R := by
    rcases eq_or_lt_of_le (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) with
        heq | hlt
    · have hy_sph : y ∈ Metric.sphere x₀ R := by simpa [Metric.mem_sphere, dist_eq_norm] using heq
      have hsub_y : uε y - v y ≤ 0 := by
        dsimp [uε]; rw [hq_val, heq, sub_self, mul_zero, neg_zero, sub_zero]
        linarith [hbdy y hy_sph]
      have hsub_y₀ : 0 < uε y₀ - v y₀ := by
        have hy₀_norm : ‖y₀ - x₀‖ ^ 2 ≤ R ^ 2 := by
          have : ‖y₀ - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy₀
          nlinarith [norm_nonneg (y₀ - x₀)]
        have hlt_eps : (ε / 2) * R ^ 2 < m := by
          have h1 : (ε / 2) * R ^ 2 = (m * R ^ 2) / ((R ^ 2 + 1) * 2) := by
            dsimp [ε]; field_simp
          rw [h1, div_lt_iff₀ (by positivity)]
          nlinarith [sq_nonneg R]
        dsimp [uε]; rw [hq_val]; nlinarith [hε_pos]
      have hle_max : uε y₀ - v y₀ ≤ uε y - v y := hymax hy₀
      linarith
    · simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have huε_c2 : ContDiffOn ℝ 2 uε (Metric.ball x₀ R) := hu_c2.sub hq_cd.contDiffOn
  have hcd_diff : ContDiffOn ℝ 2 (fun x ↦ uε x - v x) (Metric.ball x₀ R) := huε_c2.sub hv_c2
  have hcd_at : ContDiffAt ℝ 2 (fun x ↦ uε x - v x) y :=
    hcd_diff.contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball)
  have hpsd : (TauCeti.PDE.euclidHessian (fun x ↦ v x - uε x) y).PosSemidef := by
    have hmax_loc : IsLocalMax (fun x ↦ uε x - v x) y :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun x hx ↦
        hymax (Metric.ball_subset_closedBall hx)
    have hneg_psd := TauCeti.PDE.posSemidef_neg_fderiv_fderiv hcd_at
      (TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun x hx ↦
          (hcd_diff.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
        hmax_loc)
    convert hneg_psd using 1; ext i j
    have hsub_neg : (fun x ↦ v x - uε x) = -(fun x ↦ uε x - v x) := by ext x; simp
    have hderiv1 : (fun z ↦ fderiv ℝ (fun x ↦ v x - uε x) z (EuclideanSpace.single j 1)) =
        -(fun z ↦ fderiv ℝ (fun x ↦ uε x - v x) z (EuclideanSpace.single j 1)) := by
      ext z
      rw [Pi.neg_apply, congrArg (fun g ↦ fderiv ℝ g z (EuclideanSpace.single j 1)) hsub_neg,
        fderiv_neg, neg_apply]
    simp only [Matrix.of_apply]
    rw [TauCeti.PDE.euclidHessian_apply, hderiv1, fderiv_neg, neg_apply,
      ((hcd_at.hasFDerivAt_fderiv le_rfl).clm_apply (hasFDerivAt_const _ y)).fderiv]
    simp
  have huε_H : TauCeti.PDE.euclidHessian uε y = TauCeti.PDE.euclidHessian u y + ε • 1 := by
    dsimp [uε]; rw [TauCeti.PDE.euclidHessian_sub Metric.isOpen_ball hy_ball hu_c2 hq_cd.contDiffOn,
      hessianMatrix_matQuadPoly _ 0 (isHermitian_smul_real Matrix.isHermitian_one).neg x₀ y,
      sub_neg_eq_add]
  rw [TauCeti.PDE.euclidHessian_sub Metric.isOpen_ball hy_ball hv_c2 huε_c2, huε_H] at hpsd
  have hstrict := spectralMatrixOp_add_smul_one_lt hΓf (hu_adm y hy_ball) hε_pos
  have hell := isSymmDegenerateEllipticOn_spectralMatrixOp hΓf
    (TauCeti.PDE.euclidHessian u y + ε • 1) hstrict.1
    (TauCeti.PDE.euclidHessian v y - (TauCeti.PDE.euclidHessian u y + ε • 1)) hpsd
  rw [add_sub_cancel] at hell
  linarith [hpde y hy_ball, hstrict.2.2]

/-- Uniqueness for classical solutions of $F_{\Gamma,f}(D^2 u) = \psi$ on a ball. -/
theorem spectralMatrixOp_dirichlet_uniqueness_ball {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hΓf : IsConcaveHomogeneousSpectralOp Γ f) {x₀ : E} {R : ℝ} (hR : 0 < R) {u v : E → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall x₀ R))
    (hv_cont : ContinuousOn v (Metric.closedBall x₀ R))
    (hu_c2 : ContDiffOn ℝ 2 u (Metric.ball x₀ R)) (hv_c2 : ContDiffOn ℝ 2 v (Metric.ball x₀ R))
    (hu_adm : ∀ x ∈ Metric.ball x₀ R, TauCeti.PDE.euclidHessian u x ∈ spectralMatrixCone Γ)
    (hv_adm : ∀ x ∈ Metric.ball x₀ R, TauCeti.PDE.euclidHessian v x ∈ spectralMatrixCone Γ)
    (hpde : ∀ x ∈ Metric.ball x₀ R,
      spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian u x) =
        spectralMatrixOp Γ f (TauCeti.PDE.euclidHessian v x))
    (hbdy : ∀ z ∈ Metric.sphere x₀ R, u z = v z) :
    ∀ x ∈ Metric.closedBall x₀ R, u x = v x := fun x hx ↦
  le_antisymm (spectralMatrixOp_comparison_ball hΓf hR hu_cont hv_cont hu_c2 hv_c2 hu_adm
      (fun y hy ↦ (hpde y hy).ge) (fun z hz ↦ (hbdy z hz).le) x hx)
    (spectralMatrixOp_comparison_ball hΓf hR hv_cont hu_cont hv_c2 hu_c2 hv_adm
      (fun y hy ↦ (hpde y hy).le) (fun z hz ↦ (hbdy z hz).ge) x hx)

end MatrixLiftAndComparison

section PositiveOrthantAlexandrov

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Unconditional Alexandrov twice differentiability a.e. under standard Lean axioms for convex
functions on measurable sets (`TauCeti.Analysis.Convex.Alexandrov`). -/
theorem isAlexandrovTwiceDiffAE_of_convexOn {Ω : Set E} (hΩ : MeasurableSet Ω) {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) : IsAlexandrovTwiceDiffAE Ω u := by
  rw [isAlexandrovTwiceDiffAE_iff]
  have hae := hu.ae_existsUnique_isPositive_isLittleO (μ := MeasureTheory.volume)
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ] with x hx hxΩ
  obtain ⟨_, A, ⟨hA_pos, hT⟩, _⟩ := hx hxΩ
  let M : Mat := Matrix.of fun i j ↦
    inner ℝ (A (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    simpa [real_inner_comm] using
      hA_pos.isSymmetric (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hquad : ∀ v : E, inner ℝ (A v) v = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * v j :=
    fun v ↦ by
      have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
      conv_lhs => rw [hv]
      rw [map_sum, sum_inner]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
      rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]; simp only [M, Matrix.of_apply]; ring
  rw [isAlexandrovTwiceDiffAt_iff]
  refine ⟨gradient u x, M, (hasSecondOrderTaylorAt_iff _ _ _ _).mpr ⟨hM_herm,
    hT.congr' (Filter.Eventually.of_forall fun x' ↦ ?_) EventuallyEq.rfl⟩⟩
  dsimp only; rw [matQuadPoly_def, ← hquad (x' - x)]; ring

private lemma projMat_quadForm (k : ℝ) (d z : E) (hd : d ≠ 0) :
    (∑ i : Fin n, ∑ j : Fin n,
      (k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)) * z i * z j) =
      k * (‖z‖ ^ 2 - inner ℝ z d ^ 2 / ‖d‖ ^ 2) := by
  have hzd : inner ℝ z d = ∑ i : Fin n, d i * z i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_trivial]
  have hzn : ‖z‖ ^ 2 = ∑ i : Fin n, z i * z i := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * z i * z j = ‖z‖ ^ 2 := by
    rw [hzn]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [eq_comm]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (d i * d j / ‖d‖ ^ 2) * z i * z j =
      inner ℝ z d ^ 2 / ‖d‖ ^ 2 := by
    rw [hzd, pow_two (∑ i : Fin n, d i * z i), Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp : ∀ i j : Fin n, (k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)) *
      z i * z j = k * ((if i = j then (1 : ℝ) else 0) * z i * z j -
        (d i * d j / ‖d‖ ^ 2) * z i * z j) := fun i j ↦ by ring
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2]

private lemma projMat_quadPoly_id (u_xk ux₁ ux₂ k tk : ℝ) (x₁ d xk x : E) (hd : d ≠ 0) :
    let a₀ := xk - (x₁ + tk • d)
    let p := ((ux₂ - ux₁) / ‖d‖ ^ 2) • d + k • (a₀ - (inner ℝ a₀ d / ‖d‖ ^ 2) • d)
    let M : Mat := Matrix.of fun i j ↦
      k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)
    let t := tk + inner ℝ (x - xk) d / ‖d‖ ^ 2
    matQuadPoly u_xk p M xk x =
      u_xk + (((1 - t) * ux₁ + t * ux₂) - ((1 - tk) * ux₁ + tk * ux₂)) +
        (k / 2) * (‖x - (x₁ + t • d)‖ ^ 2 - ‖a₀‖ ^ 2) := by
  intro a₀ p M t
  have hd_sq : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
  set z : E := x - xk; set α : ℝ := inner ℝ z d / ‖d‖ ^ 2; set w : E := z - α • d
  have hLdiff : (((1 - t) * ux₁ + t * ux₂) - ((1 - tk) * ux₁ + tk * ux₂)) =
      α * (ux₂ - ux₁) := by dsimp [t, α, z]; ring
  have hdiff_x : x - (x₁ + t • d) = a₀ + w := by dsimp [a₀, w, t, z, α]; module
  have hw_sq : ‖w‖ ^ 2 = ‖z‖ ^ 2 - inner ℝ z d ^ 2 / ‖d‖ ^ 2 := by
    dsimp [w, α]; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hd_sq]; ring
  have haw_inner : inner ℝ a₀ w = inner ℝ (a₀ - (inner ℝ a₀ d / ‖d‖ ^ 2) • d) z := by
    have hL : inner ℝ a₀ w = inner ℝ a₀ z - (inner ℝ z d / ‖d‖ ^ 2) * inner ℝ a₀ d := by
      rw [show w = z - (inner ℝ z d / ‖d‖ ^ 2) • d from rfl, inner_sub_right,
        real_inner_smul_right]
    have hR : inner ℝ (a₀ - (inner ℝ a₀ d / ‖d‖ ^ 2) • d) z =
        inner ℝ a₀ z - (inner ℝ a₀ d / ‖d‖ ^ 2) * inner ℝ d z :=
      (inner_sub_left _ _ _).trans (by rw [real_inner_smul_left])
    rw [hL, hR, real_inner_comm d z]; ring
  have hp_inner : inner ℝ p z = α * (ux₂ - ux₁) + k * inner ℝ a₀ w := by
    have h1 : inner ℝ p z = ((ux₂ - ux₁) / ‖d‖ ^ 2) * inner ℝ d z +
        k * inner ℝ (a₀ - (inner ℝ a₀ d / ‖d‖ ^ 2) • d) z :=
      (inner_add_left _ _ _).trans (by rw [real_inner_smul_left, real_inner_smul_left])
    rw [h1, haw_inner, real_inner_comm z d]; dsimp [α]; ring
  have hMsum : ∑ i : Fin n, ∑ j : Fin n, M i j * z i * z j =
      k * (‖z‖ ^ 2 - inner ℝ z d ^ 2 / ‖d‖ ^ 2) := by
    simpa only [M, Matrix.of_apply] using projMat_quadForm k d z hd
  rw [matQuadPoly_def]
  change u_xk + inner ℝ p z + 1 / 2 * ∑ i : Fin n, ∑ j : Fin n, M i j * z i * z j = _
  rw [hMsum, hp_inner, hLdiff, hdiff_x, norm_add_sq_real, hw_sq]; ring

private lemma projMat_not_mem_posOrthant (f : (Fin n → ℝ) → ℝ) (k : ℝ) {d : E} (hd_ne : d ≠ 0) :
    spectralMatrixOp {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} f
      (Matrix.of fun i j ↦ k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)) = 0 := by
  let Γpos : Set (Fin n → ℝ) := {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i}
  let M : Mat := Matrix.of fun i j ↦ k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply, eq_comm]; ring
  by_contra hnot
  have hM_mem : (isHermitian_spectralSymmPart M).eigenvalues ∈ Γpos := by
    by_contra hmem; exact hnot (spectralMatrixOp_of_notMem hmem)
  rw [spectralSymmPart_eigs_eq hM_herm (spectralSymmPart_of_isHermitian hM_herm)] at hM_mem
  have hd_pos : 0 < d.ofLp ⬝ᵥ (M *ᵥ d.ofLp) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp
      (hM_herm.posDef_iff_eigenvalues_pos.mpr hM_mem)).2 fun h0 ↦
      hd_ne ((WithLp.equiv 2 (Fin n → ℝ)).injective h0)
  have hd_sq : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd_ne)).ne'
  have hsum : d.ofLp ⬝ᵥ (M *ᵥ d.ofLp) = ∑ i : Fin n, ∑ j : Fin n,
      (k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)) * d i * d j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, projMat_quadForm k d d hd_ne, real_inner_self_eq_norm_sq,
    show ‖d‖ ^ 2 - (‖d‖ ^ 2) ^ 2 / ‖d‖ ^ 2 = 0 by
      rw [pow_two (‖d‖ ^ 2), mul_div_cancel_right₀ _ hd_sq, sub_self], mul_zero] at hd_pos
  exact lt_irrefl 0 hd_pos

/-- Convexity of continuous viscosity subsolutions on the positive orthant $\Gamma_n$ for
$F_{\Gamma_n, f}(D^2 u) - c = 0$ with $c > 0$ (`\label{thm:shp-cmp-convex-alexandrov}`). -/
theorem convexOn_of_isMatrixViscositySubsolution_posOrthant {f : (Fin n → ℝ) → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {c : ℝ} (hc : 0 < c) {u : E → ℝ}
    (hu_cont : ContinuousOn u Ω)
    (hsub : IsMatrixViscositySubsolution
      (fun M ↦ spectralMatrixOp {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} f M - c) Ω u) :
    ConvexOn ℝ Ω u := by
  let Γpos : Set (Fin n → ℝ) := {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i}
  refine ⟨hconv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  by_cases hx12 : x₁ = x₂
  · subst hx12; rw [← add_smul, hab, one_smul, ← add_smul, hab, one_smul]
  set d : E := x₂ - x₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
  let g : ℝ → E := fun t ↦ x₁ + t • d
  let L : ℝ → ℝ := fun t ↦ (1 - t) * u x₁ + t * u x₂
  have hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Ω := fun t ht ↦ by
    rw [show g t = (1 - t) • x₁ + t • x₂ by dsimp [g, d]; module]
    exact hconv hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul]
  rw [show a • x₁ + b • x₂ = g b by rw [show a = 1 - b by linarith]; dsimp [g, d]; module,
    show a * u x₁ + b * u x₂ = L b by rw [show a = 1 - b by linarith]]
  by_contra hcontra; push Not at hcontra
  set m : ℝ := u (g b) - L b
  have hm_pos : 0 < m := sub_pos.mpr hcontra
  let S : Set E := g '' Icc (0 : ℝ) 1
  have hg_cont : Continuous g := by fun_prop
  have hS_comp : IsCompact S := isCompact_Icc.image hg_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS_comp.exists_cthickening_subset_open hΩ
    (fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ hg_mem t ht)
  let K : Set E := Metric.cthickening (δ / 2) S
  have hK_sub : K ⊆ Ω := (Metric.cthickening_mono (by linarith) S).trans hδ_sub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((Metric.tendsto_nhds.mp ((hu_cont x₁ hx₁).continuousAt (hΩ.mem_nhds hx₁)).tendsto)
      (m / 2) (half_pos hm_pos))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    ((Metric.tendsto_nhds.mp ((hu_cont x₂ hx₂).continuousAt (hΩ.mem_nhds hx₂)).tendsto)
      (m / 2) (half_pos hm_pos))
  set r₀ : ℝ := min (δ / 2) (min r₁ r₂)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (lt_min hr₁ hr₂)
  have hKI_comp : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := hS_comp.cthickening.prod isCompact_Icc
  have hKI_ne : (K ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨⟨x₁, 0⟩,
    Metric.self_subset_cthickening _ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩,
    ⟨le_rfl, zero_le_one⟩⟩
  let φ₀ : E × ℝ → ℝ := fun z ↦ u z.1 - L z.2
  have hφ₀_cont : ContinuousOn φ₀ (K ×ˢ Icc (0 : ℝ) 1) :=
    ((hu_cont.mono hK_sub).comp (continuousOn_fst (s := K ×ˢ Icc (0 : ℝ) 1))
        fun _ hz ↦ hz.1).sub
      ((continuous_const.sub continuous_snd).mul continuous_const |>.add
        (continuous_snd.mul continuous_const)).continuousOn
  obtain ⟨zM, _, hφ₀_max⟩ := hKI_comp.exists_isMaxOn hKI_ne hφ₀_cont
  set Mu : ℝ := φ₀ zM
  have hgb_mem : (g b, b) ∈ K ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Metric.self_subset_cthickening _ ⟨b, ⟨hb_pos.le, by linarith⟩, rfl⟩,
      ⟨hb_pos.le, by linarith⟩⟩
  have hMu_pos : 0 < Mu := hm_pos.trans_le (hφ₀_max hgb_mem)
  set k : ℝ := 2 * (Mu + 1) / r₀ ^ 2
  have hk_pos : 0 < k := div_pos (by linarith) (sq_pos_of_pos hr₀_pos)
  let Φ : E × ℝ → ℝ := fun z ↦ u z.1 - L z.2 - (k / 2) * ‖z.1 - g z.2‖ ^ 2
  have hΦ_cont : ContinuousOn Φ (K ×ˢ Icc (0 : ℝ) 1) := hφ₀_cont.sub
    (continuous_const.mul ((continuous_fst.sub (hg_cont.comp continuous_snd)).norm.pow 2)
      ).continuousOn
  obtain ⟨⟨xk, tk⟩, hxk_mem, hΦ_max⟩ := hKI_comp.exists_isMaxOn hKI_ne hΦ_cont
  have hΦ_ge_m : m ≤ Φ (xk, tk) := by have := hΦ_max hgb_mem; simpa [Φ, m] using this
  have hnorm_lt : ‖xk - g tk‖ < r₀ := by
    have hle1 : Φ (xk, tk) ≤ Mu - (k / 2) * ‖xk - g tk‖ ^ 2 := by
      have := hφ₀_max hxk_mem; dsimp [Φ, φ₀, Mu] at *; linarith
    have hsq_lt : ‖xk - g tk‖ ^ 2 < r₀ ^ 2 := by
      have h1 : (k / 2) * ‖xk - g tk‖ ^ 2 < Mu + 1 := by linarith
      dsimp [k] at h1
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h1
      nlinarith
    nlinarith [norm_nonneg (xk - g tk), hr₀_pos]
  have htk_oo : tk ∈ Ioo (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le hxk_mem.2.1 with h0 | h0
    · exfalso; have htk0 : tk = 0 := h0.symm; subst htk0
      have h2 := hball₁ (Metric.mem_ball.mpr (by
        simpa [dist_eq_norm, g] using
          hnorm_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      change dist (u xk) (u x₁) < m / 2 at h2
      rw [Real.dist_eq, abs_lt] at h2
      have : Φ (xk, 0) ≤ u xk - u x₁ := by
        dsimp [Φ, L]; simp only [sub_zero, one_mul, zero_mul, add_zero]
        linarith [mul_nonneg (half_pos hk_pos).le (sq_nonneg ‖xk - g 0‖)]
      linarith
    rcases eq_or_lt_of_le hxk_mem.2.2 with h1 | h1
    · exfalso; have htk1 : tk = 1 := h1; subst htk1
      have hg1 : g 1 = x₂ := by dsimp [g, d]; ext; simp
      have h2 := hball₂ (Metric.mem_ball.mpr (by
        simpa [dist_eq_norm, hg1] using
          hnorm_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      change dist (u xk) (u x₂) < m / 2 at h2
      rw [Real.dist_eq, abs_lt] at h2
      have : Φ (xk, 1) ≤ u xk - u x₂ := by
        dsimp [Φ, L]; simp only [sub_self, zero_mul, one_mul, zero_add]
        linarith [mul_nonneg (half_pos hk_pos).le (sq_nonneg ‖xk - g 1‖)]
      linarith
    exact ⟨h0, h1⟩
  have hxk_intK : K ∈ 𝓝 xk :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by
      simpa [dist_eq_norm] using hnorm_lt.trans_le (min_le_left _ _)) :
      xk ∈ Metric.ball (g tk) (δ / 2))) fun _ hx ↦ Metric.thickening_subset_cthickening (δ / 2) S
      (Metric.mem_thickening_iff.mpr ⟨g tk, ⟨tk, hxk_mem.2, rfl⟩, hx⟩)
  let tfn : E → ℝ := fun x ↦ tk + inner ℝ (x - xk) d / ‖d‖ ^ 2
  have htfn_at : ContinuousAt tfn xk := (by fun_prop : Continuous tfn).continuousAt
  have htfn_mem : tfn xk ∈ Ioo (0 : ℝ) 1 := by
    simpa [tfn, sub_self, inner_zero_left, zero_div, add_zero] using htk_oo
  have htfn_nhds : tfn ⁻¹' Icc (0 : ℝ) 1 ∈ 𝓝 xk :=
    Filter.mem_of_superset (htfn_at.preimage_mem_nhds (isOpen_Ioo.mem_nhds htfn_mem))
      (Set.preimage_mono Ioo_subset_Icc_self)
  set a₀ : E := xk - g tk
  set p : E := ((u x₂ - u x₁) / ‖d‖ ^ 2) • d + k • (a₀ - (inner ℝ a₀ d / ‖d‖ ^ 2) • d)
  set M : Mat := Matrix.of fun i j ↦ k * ((if i = j then (1 : ℝ) else 0) - d i * d j / ‖d‖ ^ 2)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, M, Matrix.of_apply, eq_comm]; ring
  have htouch : ∀ᶠ x in 𝓝 xk, u x ≤ matQuadPoly (u xk) p M xk x := by
    filter_upwards [hxk_intK, htfn_nhds] with x hxK htx
    have hmx : u x - L (tfn x) - (k / 2) * ‖x - g (tfn x)‖ ^ 2 ≤
        u xk - L tk - (k / 2) * ‖a₀‖ ^ 2 :=
      @hΦ_max (x, tfn x) ⟨hxK, htx⟩
    have hqp : matQuadPoly (u xk) p M xk x =
        u xk + (L (tfn x) - L tk) + (k / 2) * (‖x - g (tfn x)‖ ^ 2 - ‖a₀‖ ^ 2) :=
      projMat_quadPoly_id (u xk) (u x₁) (u x₂) k tk x₁ d xk x hd_ne
    linarith only [hmx, hqp]
  have hsub_at := hsub xk (hK_sub hxk_mem.1) p M hM_herm htouch
  have hzero : spectralMatrixOp Γpos f M = 0 := projMat_not_mem_posOrthant f k hd_ne
  change 0 ≤ spectralMatrixOp Γpos f M - c at hsub_at
  linarith

/-- Almost-everywhere Alexandrov twice differentiability for continuous viscosity subsolutions
on the positive orthant $\Gamma_n$ (`\label{thm:shp-cmp-convex-alexandrov}`). -/
theorem isAlexandrovTwiceDiffAE_posOrthant_subsolution {f : (Fin n → ℝ) → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {c : ℝ} (hc : 0 < c) {u : E → ℝ}
    (hu_cont : ContinuousOn u Ω)
    (hsub : IsMatrixViscositySubsolution
      (fun M ↦ spectralMatrixOp {lam : Fin n → ℝ | ∀ i : Fin n, 0 < lam i} f M - c) Ω u) :
    IsAlexandrovTwiceDiffAE Ω u :=
  isAlexandrovTwiceDiffAE_of_convexOn hΩ.measurableSet
    (convexOn_of_isMatrixViscositySubsolution_posOrthant hΩ hconv hc hu_cont hsub)

end PositiveOrthantAlexandrov

end PaperLib.PDE
