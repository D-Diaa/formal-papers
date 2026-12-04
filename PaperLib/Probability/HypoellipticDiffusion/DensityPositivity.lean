/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.AffineKillingFlow
public import PaperLib.Probability.HypoellipticDiffusion.KohnAdjoint

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import PaperLib.Probability.HypoellipticDiffusion.LinearLyapunov

/-!
# Bony–Stroock–Varadhan Propagation of Zeros and Strict Positivity

This module develops the strong minimum principle of Bony–Stroock–Varadhan type for second-order
degenerate-elliptic operators in Hörmander form
$$\mathcal{L}\rho + c\rho = \frac{1}{2}\sum_{j \in J} V_j^2 \rho + V_0 \rho + c\rho$$
with skew-symmetric affine diffusion vector fields $V_j(x) = A_j x + b_j$, smooth or affine
drift $V_0$, and nonnegative potential $c \ge 0$, and derives strict everywhere positivity of
smooth stationary Fokker–Planck densities for hypoelliptic linear-bulk boundary-driven Langevin
diffusions.

## Main definitions

* `PaperLib.ProbabilityTheory.zeroTranslationSubmodule`:
  translational invariance subspace $\{v \in E \mid \forall x \in Z,\, \forall t \in \mathbb{R},\,
  x + t v \in Z\}$ of a subset $Z \subseteq E$.

## Main results

* `PaperLib.ProbabilityTheory.contDiff_stratonovichDiffusionOp`,
  `PaperLib.ProbabilityTheory.stratonovichDiffusionOp_add`,
  `PaperLib.ProbabilityTheory.stratonovichDiffusionOp_const_mul`,
  `PaperLib.ProbabilityTheory.stratonovichDiffusionOp_nonneg_of_isLocalMin`:
  smoothness, linearity, and second-order local-minimum nonnegativity for
  `ProbabilityTheory.stratonovichDiffusionOp` with affine diffusion fields.
* `PaperLib.ProbabilityTheory.hopf_barrier_contradiction`:
  Hopf exponential barrier principle for subsolutions of $\mathcal{M}_{V_0, V}\rho + c\rho \le 0$.
* `PaperLib.ProbabilityTheory.inner_affineDiffusion_eq_zero_of_closest`:
  tangency $\langle x_0 - y_0, A_j x_0 + b_j \rangle = 0$ at any closest zero $x_0$ to a positive
  point $y_0$.
* `PaperLib.ProbabilityTheory.affineFlow_mem_zeroSet_of_tangency`,
  `PaperLib.ProbabilityTheory.affineFlow_sum_mem_zeroSet_of_le_zero`:
  propagation of zeros along skew-symmetric affine flows and linear combinations thereof.
* `PaperLib.ProbabilityTheory.inner_drift_nonneg_of_closest`:
  Bony–Stroock–Varadhan one-sided drift barrier $\langle x_0 - y_0, V_0(x_0)\rangle \ge 0$.
* `PaperLib.ProbabilityTheory.isClosed_zeroTranslationSubmodule`,
  `PaperLib.ProbabilityTheory.pos_of_stratonovichDiffusionOp_affine_le_zero`:
  strong minimum principle and global strict positivity under affine controllability.
* `PaperLib.ProbabilityTheory.BoundaryLangevinDiffusion.pos_of_unscaledAdjointAt0_eq_zero`:
  strict everywhere positivity of smooth nonnegative unit-mass solutions $\rho$ of
  `B.unscaledAdjointAt0 ρ = 0` under hypoellipticity.

## References

* J.-M. Bony, *Principe du maximum, inégalité de Harnack et unicité du problème de Cauchy pour
  les opérateurs elliptiques dégénérés*, Ann. Inst. Fourier **19** (1969), 277–304,
  DOI `10.5802/aif.319`.
* D. W. Stroock and S. R. S. Varadhan, *On the support of diffusion processes with applications
  to the strong maximum principle*, Proc. Sixth Berkeley Symp. Math. Statist. Probab., Vol. III
  (1972), 333–359, DOI `10.1525/9780520375918-020`.
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1997, DOI `10.1007/3-540-28999-2`.
* J.-P. Eckmann, C.-A. Pillet, and L. Rey-Bellet, *Non-equilibrium statistical mechanics of
  anharmonic chains coupled to two heat baths at different temperatures*, Comm. Math. Phys.
  **201** (1999), 657–697, DOI `10.1007/s002200050572`.
* L. Rey-Bellet and L. E. Thomas, *Exponential convergence to non-equilibrium stationary states in
  classical statistical mechanics*, Comm. Math. Phys. **225** (2002), 305–329,
  DOI `10.1007/s002200100583`.
-/

public section

open MeasureTheory Set Filter Topology LineDeriv ProbabilityTheory
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

private lemma skew_inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} (hskew : ∀ v : E, inner ℝ v (A v) = 0) (u v : E) :
    inner ℝ u (A v) = -inner ℝ (A u) v := by
  have h := hskew (u + v)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hskew u, hskew v,
    zero_add, add_zero, real_inner_comm (A u) v] at h
  linarith

section OperatorCalculus

/-- Smoothness ($C^\infty$) of `ProbabilityTheory.stratonovichDiffusionOp V₀ V F` for smooth
vector fields `V₀, (V j)_{j ∈ J}` and smooth observable `F`. -/
theorem contDiff_stratonovichDiffusionOp {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {V₀ : E → E} {V : J → E → E} {F : E → ℝ}
    (hV₀ : ContDiff ℝ ∞ V₀) (hV : ∀ j : J, ContDiff ℝ ∞ (V j)) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (stratonovichDiffusionOp V₀ V F) := by
  have heq : stratonovichDiffusionOp V₀ V F = fun x ↦
      vecFieldAct V₀ F x +
        (1 / 2 : ℝ) * ∑ j : J, vecFieldAct (V j) (vecFieldAct (V j) F) x := by
    ext x; exact stratonovichDiffusionOp_apply V₀ V F x
  rw [heq]
  exact (contDiff_vecFieldAct hV₀ hF).add (contDiff_const.mul (ContDiff.sum fun j _ ↦
    contDiff_vecFieldAct (hV j) (contDiff_vecFieldAct (hV j) hF)))

/-- Pointwise additivity of `ProbabilityTheory.stratonovichDiffusionOp V₀ V` in the scalar
observable argument for smooth observables and smooth diffusion fields. -/
theorem stratonovichDiffusionOp_add {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (V₀ : E → E) {V : J → E → E} (hV : ∀ j : J, ContDiff ℝ ∞ (V j))
    {F G : E → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : E) :
    stratonovichDiffusionOp V₀ V (fun y ↦ F y + G y) x =
      stratonovichDiffusionOp V₀ V F x + stratonovichDiffusionOp V₀ V G x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdG : Differentiable ℝ G := hG.differentiable (by simp)
  have h1 : vecFieldAct V₀ (fun y ↦ F y + G y) x = vecFieldAct V₀ F x + vecFieldAct V₀ G x :=
    vecFieldAct_add V₀ (hdF x) (hdG x)
  have h2 : ∀ j : J,
      vecFieldAct (V j) (vecFieldAct (V j) (fun y ↦ F y + G y)) x =
        vecFieldAct (V j) (vecFieldAct (V j) F) x +
          vecFieldAct (V j) (vecFieldAct (V j) G) x := fun j ↦ by
    have hfun : vecFieldAct (V j) (fun y ↦ F y + G y) =
        fun y ↦ vecFieldAct (V j) F y + vecFieldAct (V j) G y :=
      funext fun y ↦ vecFieldAct_add (V j) (hdF y) (hdG y)
    rw [hfun]
    exact vecFieldAct_add (V j)
      ((contDiff_vecFieldAct (hV j) hF).differentiable (by simp) x)
      ((contDiff_vecFieldAct (hV j) hG).differentiable (by simp) x)
  simp only [stratonovichDiffusionOp_apply, h1, h2, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.stratonovichDiffusionOp V₀ V` in the scalar
observable argument. -/
theorem stratonovichDiffusionOp_const_mul {E J : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype J]
    (V₀ : E → E) (V : J → E → E) (c : ℝ) (F : E → ℝ) (x : E) :
    stratonovichDiffusionOp V₀ V (fun y ↦ c * F y) x =
      c * stratonovichDiffusionOp V₀ V F x := by
  have h2 : ∀ j : J,
      vecFieldAct (V j) (vecFieldAct (V j) (fun y ↦ c * F y)) x =
        c * vecFieldAct (V j) (vecFieldAct (V j) F) x := fun j ↦ by
    have hfun : vecFieldAct (V j) (fun y ↦ c * F y) =
        fun y ↦ c * vecFieldAct (V j) F y :=
      funext (vecFieldAct_const_mul (V j) c F)
    rw [hfun, vecFieldAct_const_mul]
  simp only [stratonovichDiffusionOp_apply, h2, vecFieldAct_const_mul, ← Finset.mul_sum]
  ring

/-- Second-order nonnegativity at a local minimum: if `F ∈ C^∞(E, ℝ)` attains a local minimum
at `x` and the diffusion vector fields `y ↦ A j y + b j` are affine, then
`0 ≤ stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) F x` for any drift `V₀`. -/
theorem stratonovichDiffusionOp_nonneg_of_isLocalMin {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype J]
    (V₀ : E → E) (A : J → (E →L[ℝ] E)) (b : J → E)
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) {x : E} (hmin : IsLocalMin F x) :
    0 ≤ stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) F x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdrift0 : vecFieldAct V₀ F x = 0 := by
    rw [vecFieldAct_eq_fderiv _ (hdF x), hmin.fderiv_eq_zero]
    simp
  have hdiff_nn : ∀ j : J,
      0 ≤ vecFieldAct (fun y ↦ A j y + b j) (vecFieldAct (fun y ↦ A j y + b j) F) x :=
    fun j ↦ by
      rw [← (vecFieldAct_affineFlow (A j) (b j) hF x).2]
      have hγ_cont : Continuous (fun t ↦ affineFlow (A j) (b j) t x) :=
        (contDiff_affineFlow (A j) (b j) x).continuous
      have hloc : IsLocalMin (fun t ↦ F (affineFlow (A j) (b j) t x)) 0 := by
        have h1 : Tendsto (fun t ↦ affineFlow (A j) (b j) t x) (𝓝 0) (𝓝 x) := by
          have hc := hγ_cont.continuousAt (x := (0 : ℝ))
          rw [ContinuousAt, affineFlow_zero] at hc
          exact hc
        change ∀ᶠ t in 𝓝 (0 : ℝ),
          F (affineFlow (A j) (b j) 0 x) ≤ F (affineFlow (A j) (b j) t x)
        rw [affineFlow_zero]
        exact h1.eventually hmin
      exact deriv_deriv_nonneg_of_isLocalMin
        ((hF.comp (contDiff_affineFlow _ _ _)).of_le (by simp)) hloc
  rw [stratonovichDiffusionOp_apply, hdrift0, zero_add]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ hdiff_nn j)

end OperatorCalculus

section HopfBarrier

/-- Hopf exponential barrier contradiction for a smooth nonnegative subsolution `ρ` of
`stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ρ x + c x * ρ x ≤ 0` with `c ≥ 0`:
if `ρ x₀ = 0` and a smooth comparison function `ψ` satisfies `ψ x₀ = 0`, `ρ > 0` on
`{x ≠ x₀ | ψ x ≤ 0}`, `fderiv ℝ ψ x₀ v < 0`, and `stratonovichDiffusionOp V₀ V ψ x₀ < 0`,
then `False`. -/
theorem hopf_barrier_contradiction {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype J]
    {V₀ : E → E} (hV₀ : ContDiff ℝ ∞ V₀)
    (A : J → (E →L[ℝ] E)) (b : J → E) {c : E → ℝ} (hc : ∀ x, 0 ≤ c x)
    {ρ ψ : E → ℝ} {x₀ v : E}
    (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ρ x₀ = 0)
    (hpde : ∀ x,
      stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ρ x + c x * ρ x ≤ 0)
    (hψ_sm : ContDiff ℝ ∞ ψ) (hψ_zero : ψ x₀ = 0)
    (hψ_pos : ∀ x, x ≠ x₀ → ψ x ≤ 0 → 0 < ρ x)
    (hψ_deriv : fderiv ℝ ψ x₀ v < 0)
    (hM_neg :
      stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψ x₀ < 0) : False := by
  let V : J → E → E := fun j y ↦ A j y + b j
  have hV_sm : ∀ j : J, ContDiff ℝ ∞ (V j) := fun j ↦ (A j).contDiff.add contDiff_const
  have hM_cont : Continuous (stratonovichDiffusionOp V₀ V ψ) :=
    (contDiff_stratonovichDiffusionOp hV₀ hV_sm hψ_sm).continuous
  obtain ⟨δ, hδ_pos, hδ_neg⟩ : ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
      stratonovichDiffusionOp V₀ V ψ x < 0 := by
    have hop : IsOpen {x : E | stratonovichDiffusionOp V₀ V ψ x < 0} :=
      isOpen_lt hM_cont continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop x₀ hM_neg
    exact ⟨r / 2, half_pos hr, fun x hx ↦
      hball (Metric.closedBall_subset_ball (by linarith) hx)⟩
  let K : Set E := Metric.closedBall x₀ δ ∩ {x | ψ x ≤ 0}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₀ δ).inter_right (isClosed_le hψ_sm.continuous continuous_const)
  have hK_ne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self hδ_pos.le, by simp [hψ_zero]⟩
  let S : Set E := Metric.sphere x₀ δ ∩ {x | ψ x ≤ 0}
  have hS_comp : IsCompact S :=
    (isCompact_sphere x₀ δ).inter_right (isClosed_le hψ_sm.continuous continuous_const)
  obtain ⟨η, hη_pos, hη_S⟩ : ∃ η > 0, ∀ x ∈ S, 0 < ρ x + η * ψ x := by
    by_cases hS_empty : S = ∅
    · exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hS_empty] at hx; exact hx.elim⟩
    · have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨xs, hxs, hmin_ρ⟩ :=
        hS_comp.exists_isMinOn hS_ne hρ_sm.continuous.continuousOn
      have hm_pos : 0 < ρ xs := by
        refine hψ_pos xs ?_ hxs.2
        intro heq
        have hdist : dist xs x₀ = δ := hxs.1
        rw [heq, dist_self] at hdist
        linarith
      obtain ⟨xm, _, hmax_ψ⟩ := hK_comp.exists_isMaxOn hK_ne
        hψ_sm.continuous.abs.continuousOn
      let Mψ : ℝ := |ψ xm|
      have hMψ_nn : 0 ≤ Mψ := abs_nonneg _
      refine ⟨ρ xs / (2 * (Mψ + 1)), div_pos hm_pos (by linarith), fun x hx ↦ ?_⟩
      have hxK : x ∈ K := ⟨Metric.sphere_subset_closedBall hx.1, hx.2⟩
      have hψ_le : |ψ x| ≤ Mψ := hmax_ψ hxK
      have hρ_ge : ρ xs ≤ ρ x := hmin_ρ hx
      have hη_mul : ρ xs / (2 * (Mψ + 1)) * |ψ x| ≤ ρ xs / 2 := by
        calc ρ xs / (2 * (Mψ + 1)) * |ψ x|
            ≤ ρ xs / (2 * (Mψ + 1)) * Mψ :=
              mul_le_mul_of_nonneg_left hψ_le (div_nonneg hm_pos.le (by linarith))
          _ ≤ ρ xs / (2 * (Mψ + 1)) * (Mψ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hm_pos.le (by linarith))
          _ = ρ xs / 2 := by field_simp [show Mψ + 1 ≠ 0 by linarith]
      have hneg_abs : -|ψ x| ≤ ψ x := neg_abs_le _
      have h1 : -(ρ xs / 2) ≤ ρ xs / (2 * (Mψ + 1)) * ψ x := by
        have h2 := mul_le_mul_of_nonneg_left hneg_abs
          (div_nonneg hm_pos.le (show (0 : ℝ) ≤ 2 * (Mψ + 1) by linarith))
        linarith
      linarith
  let F : E → ℝ := fun x ↦ ρ x + η * ψ x
  have hF_sm : ContDiff ℝ ∞ F := hρ_sm.add (contDiff_const.mul hψ_sm)
  have hρ_fd0 : fderiv ℝ ρ x₀ = 0 := by
    have hmin_ρ : IsLocalMin ρ x₀ := Filter.Eventually.of_forall fun x ↦ by
      rw [hρ_zero]; exact hρ_nn x
    exact hmin_ρ.fderiv_eq_zero
  have hF_deriv : fderiv ℝ F x₀ v < 0 := by
    have h1 := (hρ_sm.differentiable (by simp) x₀).hasFDerivAt.add
      ((hψ_sm.differentiable (by simp) x₀).hasFDerivAt.const_mul η)
    have hfd : fderiv ℝ F x₀ = fderiv ℝ ρ x₀ + η • fderiv ℝ ψ x₀ := h1.fderiv
    rw [hfd, hρ_fd0, zero_add]
    change η * fderiv ℝ ψ x₀ v < 0
    exact mul_neg_of_pos_of_neg hη_pos hψ_deriv
  obtain ⟨x₁, hx₁K, hFx₁⟩ : ∃ x₁ ∈ K, F x₁ < 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
      have ha := (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa only [zero_add, one_smul, id_eq] using ha
    have hψ_line : HasDerivAt (fun t : ℝ ↦ ψ (x₀ + t • v)) (fderiv ℝ ψ x₀ v) 0 := by
      have h0 : HasFDerivAt ψ (fderiv ℝ ψ x₀) (x₀ + (0 : ℝ) • v) := by
        simpa using (hψ_sm.differentiable (by simp) x₀).hasFDerivAt
      exact h0.comp_hasDerivAt 0 hline
    have hF_line : HasDerivAt (fun t : ℝ ↦ F (x₀ + t • v)) (fderiv ℝ F x₀ v) 0 := by
      have h0 : HasFDerivAt F (fderiv ℝ F x₀) (x₀ + (0 : ℝ) • v) := by
        simpa using (hF_sm.differentiable (by simp) x₀).hasFDerivAt
      exact h0.comp_hasDerivAt 0 hline
    have hψ_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ (x₀ + t • v) < 0 := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hψ_line).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
      filter_upwards [h1.eventually (gt_mem_nhds hψ_deriv), self_mem_nhdsWithin] with t ht htpos
      simp only [slope, vsub_eq_sub, zero_smul, add_zero, hψ_zero, sub_zero, smul_eq_mul] at ht
      have hmul := mul_neg_of_pos_of_neg htpos ht
      rwa [mul_inv_cancel_left₀ (ne_of_gt htpos)] at hmul
    have hF_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (x₀ + t • v) < 0 := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hF_line).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
      have hF0 : F x₀ = 0 := by simp [F, hρ_zero, hψ_zero]
      filter_upwards [h1.eventually (gt_mem_nhds hF_deriv), self_mem_nhdsWithin] with t ht htpos
      simp only [slope, vsub_eq_sub, zero_smul, add_zero, hF0, sub_zero, smul_eq_mul] at ht
      have hmul := mul_neg_of_pos_of_neg htpos ht
      rwa [mul_inv_cancel_left₀ (ne_of_gt htpos)] at hmul
    have hball_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • v ∈ Metric.closedBall x₀ δ := by
      have hc_line : Continuous (fun t : ℝ ↦ x₀ + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : Metric.ball x₀ δ ∈ 𝓝 (x₀ + (0 : ℝ) • v) := by
        simpa using Metric.ball_mem_nhds x₀ hδ_pos
      filter_upwards [nhdsWithin_le_nhds (hc_line.continuousAt.tendsto.eventually hmem)] with t ht
      exact Metric.ball_subset_closedBall ht
    obtain ⟨t, htψ, htF, htball⟩ := (hψ_ev.and (hF_ev.and hball_ev)).exists
    exact ⟨x₀ + t • v, ⟨htball, htψ.le⟩, htF⟩
  obtain ⟨xstar, hxstarK, hminF⟩ :=
    hK_comp.exists_isMinOn hK_ne hF_sm.continuous.continuousOn
  have hFxstar_neg : F xstar < 0 := lt_of_le_of_lt (hminF hx₁K) hFx₁
  have hxstar_ball : xstar ∈ Metric.ball x₀ δ := by
    have hle : dist xstar x₀ ≤ δ := hxstarK.1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hpos := hη_S xstar ⟨heq, hxstarK.2⟩
      linarith
  have hψstar_neg : ψ xstar < 0 := by
    have hψ_le : ψ xstar ≤ 0 := hxstarK.2
    rcases lt_or_eq_of_le hψ_le with hlt | heq
    · exact hlt
    · exfalso
      have hnn : 0 ≤ F xstar := by simp [F, heq, hρ_nn xstar]
      linarith
  have hloc_min : IsLocalMin F xstar := by
    let U : Set E := Metric.ball x₀ δ ∩ {x | ψ x < 0}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt hψ_sm.continuous continuous_const)
    have hU_mem : xstar ∈ U := ⟨hxstar_ball, hψstar_neg⟩
    filter_upwards [hU_open.mem_nhds hU_mem] with x hx
    have hx_lt : ψ x < 0 := hx.2
    exact hminF ⟨Metric.ball_subset_closedBall hx.1, hx_lt.le⟩
  have hM_nn : 0 ≤ stratonovichDiffusionOp V₀ V F xstar :=
    stratonovichDiffusionOp_nonneg_of_isLocalMin V₀ A b hF_sm hloc_min
  have hM_eq : stratonovichDiffusionOp V₀ V F xstar =
      stratonovichDiffusionOp V₀ V ρ xstar + η * stratonovichDiffusionOp V₀ V ψ xstar := by
    rw [show F = fun x ↦ ρ x + η * ψ x from rfl,
      stratonovichDiffusionOp_add V₀ hV_sm hρ_sm (contDiff_const.mul hψ_sm) xstar,
      stratonovichDiffusionOp_const_mul V₀ V η ψ xstar]
  have hMρ_nonpos : stratonovichDiffusionOp V₀ V ρ xstar ≤ 0 := by
    have h0 := hpde xstar
    have hgt : 0 ≤ c xstar * ρ xstar := mul_nonneg (hc xstar) (hρ_nn xstar)
    linarith
  have hMψ_neg : stratonovichDiffusionOp V₀ V ψ xstar < 0 := hδ_neg xstar hxstarK.1
  have hηM_neg : η * stratonovichDiffusionOp V₀ V ψ xstar < 0 :=
    mul_neg_of_pos_of_neg hη_pos hMψ_neg
  linarith

/-- Tangency of every affine diffusion vector field `A j x₀ + b j` to the normal `x₀ - y₀` at
any closest zero `x₀` of a smooth nonnegative subsolution `ρ` to a positive point `y₀`. -/
theorem inner_affineDiffusion_eq_zero_of_closest {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [Fintype J]
    {V₀ : E → E} (hV₀ : ContDiff ℝ ∞ V₀)
    (A : J → (E →L[ℝ] E)) (b : J → E) {c : E → ℝ} (hc : ∀ x, 0 ≤ c x)
    {ρ : E → ℝ} (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hpde : ∀ x,
      stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ρ x + c x * ρ x ≤ 0)
    {y₀ x₀ : E} (hy₀ : 0 < ρ y₀) (hx₀ : ρ x₀ = 0)
    (hclosest : Metric.infDist y₀ {x | ρ x = 0} = dist y₀ x₀) (j : J) :
    inner ℝ (x₀ - y₀) (A j x₀ + b j) = 0 := by
  let V : J → E → E := fun j' y ↦ A j' y + b j'
  by_contra hne
  let Z : Set E := {x | ρ x = 0}
  let r : ℝ := ‖x₀ - y₀‖
  have hr_pos : 0 < r := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq; rw [heq] at hx₀; linarith
  let y₁ : E := (1 / 2 : ℝ) • (x₀ + y₀)
  have hx₀y₁ : x₀ - y₁ = (1 / 2 : ℝ) • (x₀ - y₀) := by
    dsimp only [y₁]; rw [smul_add]; module
  have hnorm_x₀y₁ : ‖x₀ - y₁‖ = r / 2 := by
    rw [hx₀y₁, norm_smul, Real.norm_of_nonneg (by norm_num)]
    dsimp only [r]; ring
  have hball_pos : ∀ x : E, x ≠ x₀ → ‖x - y₁‖ ≤ r / 2 → 0 < ρ x := by
    intro x hne_x hle
    have hpara : ‖x - y₀‖ ^ 2 + ‖x - x₀‖ ^ 2 = 2 * ‖x - y₁‖ ^ 2 + r ^ 2 / 2 := by
      have h1 : x - y₀ = (x - y₁) + (x₀ - y₁) := by
        rw [hx₀y₁]; dsimp only [y₁]; rw [smul_add, smul_sub]; module
      have h2 : x - x₀ = (x - y₁) - (x₀ - y₁) := by abel
      rw [h1, h2, norm_add_sq_real (x - y₁) (x₀ - y₁), norm_sub_sq_real (x - y₁) (x₀ - y₁),
        hnorm_x₀y₁]
      ring
    have hxx₀ : 0 < ‖x - x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_x)) 2
    have hsq_lt : ‖x - y₀‖ ^ 2 < r ^ 2 := by
      have hle2 : ‖x - y₁‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith
    have hdist_lt : dist y₀ x < Metric.infDist y₀ Z := by
      rw [hclosest, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
      nlinarith [norm_nonneg (x - y₀)]
    have hxnotZ : x ∉ Z := fun hxZ ↦
      not_lt.mpr (Metric.infDist_le_dist_of_mem hxZ) hdist_lt
    exact lt_of_le_of_ne (hρ_nn x) (Ne.symm hxnotZ)
  let φ : E → ℝ := fun x ↦ ‖x - y₁‖ ^ 2
  have hφ_sm : ContDiff ℝ ∞ φ := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hφ_fd : ∀ (x v : E), fderiv ℝ φ x v = 2 * inner ℝ (x - y₁) v := fun x v ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ y - y₁) (ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).fun_sub (hasFDerivAt_const y₁ x)).congr_fderiv (by simp)
    have h2 := h1.inner ℝ h1
    have h3 : HasFDerivAt φ ((2 : ℝ) • (innerSL ℝ (x - y₁))) x := by
      convert h2 using 1
      · ext y; exact (real_inner_self_eq_norm_sq _).symm
      · ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_comm w (x - y₁)]
        ring
    rw [h3.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hφ_vfa : ∀ (W : E → E) (x : E),
      vecFieldAct W φ x = 2 * inner ℝ (x - y₁) (W x) := fun W x ↦ by
    rw [vecFieldAct_eq_fderiv _ (hφ_sm.differentiable (by simp) x), hφ_fd]
  have hφ_at_x₀ : ∀ (j' : J),
      vecFieldAct (V j') φ x₀ = inner ℝ (x₀ - y₀) (V j' x₀) := fun j' ↦ by
    rw [hφ_vfa, hx₀y₁, inner_smul_left]
    simp only [conj_trivial]; ring
  let C₁ : ℝ := stratonovichDiffusionOp V₀ V φ x₀
  let S2 : ℝ := ∑ j' : J, (inner ℝ (x₀ - y₀) (V j' x₀)) ^ 2
  have hS2_pos : 0 < S2 := by
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hne) ?_
    exact Finset.single_le_sum
      (f := fun j' : J ↦ (inner ℝ (x₀ - y₀) (V j' x₀)) ^ 2)
      (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
  let α : ℝ := (|C₁| + 1) / (S2 / 2) + 1
  have hα_pos : 0 < α := by
    have : 0 < (|C₁| + 1) / (S2 / 2) := div_pos (by positivity) (half_pos hS2_pos)
    dsimp only [α]
    linarith
  let ψ : E → ℝ := fun x ↦ Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * φ x)
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hφ_sm))
  have hψ_zero : ψ x₀ = 0 := by simp [ψ, φ, hnorm_x₀y₁]
  have hψ_pos : ∀ x, x ≠ x₀ → ψ x ≤ 0 → 0 < ρ x := fun x hne_x hle ↦ by
    have hexp_le : Real.exp (-α * (r / 2) ^ 2) ≤ Real.exp (-α * φ x) := by
      dsimp only [ψ] at hle; linarith
    have harg : -α * (r / 2) ^ 2 ≤ -α * φ x := Real.exp_le_exp.mp hexp_le
    have hφ_le : φ x ≤ (r / 2) ^ 2 := by nlinarith
    have hnorm_le : ‖x - y₁‖ ≤ r / 2 := by
      have h1 := Real.sqrt_le_sqrt hφ_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hr_pos).le] at h1
    exact hball_pos x hne_x hnorm_le
  have hψ_vfa : ∀ (W : E → E) (x : E),
      vecFieldAct W ψ x = α * Real.exp (-α * φ x) * vecFieldAct W φ x := fun W x ↦ by
    have hd1 : HasFDerivAt (fun y ↦ -α * φ y) ((-α) • fderiv ℝ φ x) x :=
      (hφ_sm.differentiable (by simp) x).hasFDerivAt.const_mul (-α)
    have hd2 : HasFDerivAt (fun y ↦ Real.exp (-α * φ y))
        (Real.exp (-α * φ x) • ((-α) • fderiv ℝ φ x)) x :=
      (Real.hasDerivAt_exp (-α * φ x)).comp_hasFDerivAt (f := fun y ↦ -α * φ y) x hd1
    have hd3 : HasFDerivAt ψ (-(Real.exp (-α * φ x) • ((-α) • fderiv ℝ φ x))) x := by
      simpa only [zero_sub] using
        (hasFDerivAt_const (Real.exp (-α * (r / 2) ^ 2)) x).fun_sub hd2
    rw [vecFieldAct_eq_fderiv _ hd3.differentiableAt, hd3.fderiv,
      vecFieldAct_eq_fderiv _ (hφ_sm.differentiable (by simp) x)]
    simp only [neg_apply, smul_apply, smul_eq_mul]
    ring
  have hψ_vfa2 : ∀ (j' : J),
      vecFieldAct (V j') (vecFieldAct (V j') ψ) x₀ =
        α * Real.exp (-α * (r / 2) ^ 2) *
          (-α * (vecFieldAct (V j') φ x₀) ^ 2 +
            vecFieldAct (V j') (vecFieldAct (V j') φ) x₀) := fun j' ↦ by
    have hfun : vecFieldAct (V j') ψ =
        fun x ↦ (α * Real.exp (-α * φ x)) * vecFieldAct (V j') φ x :=
      funext (hψ_vfa (V j'))
    rw [hfun]
    have hA_sm : ContDiff ℝ ∞ (fun x ↦ α * Real.exp (-α * φ x)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hφ_sm))
    have hB_sm : ContDiff ℝ ∞ (vecFieldAct (V j') φ) :=
      contDiff_vecFieldAct ((A j').contDiff.add contDiff_const) hφ_sm
    rw [vecFieldAct_mul _ (hA_sm.differentiable (by simp) x₀)
      (hB_sm.differentiable (by simp) x₀)]
    have hA_der : vecFieldAct (V j') (fun x ↦ α * Real.exp (-α * φ x)) x₀ =
        -α ^ 2 * Real.exp (-α * φ x₀) * vecFieldAct (V j') φ x₀ := by
      rw [vecFieldAct_const_mul]
      have hd1 : HasFDerivAt (fun y ↦ -α * φ y) ((-α) • fderiv ℝ φ x₀) x₀ :=
        (hφ_sm.differentiable (by simp) x₀).hasFDerivAt.const_mul (-α)
      have hd2 : HasFDerivAt (fun y ↦ Real.exp (-α * φ y))
          (Real.exp (-α * φ x₀) • ((-α) • fderiv ℝ φ x₀)) x₀ :=
        (Real.hasDerivAt_exp (-α * φ x₀)).comp_hasFDerivAt (f := fun y ↦ -α * φ y) x₀ hd1
      rw [vecFieldAct_eq_fderiv _ hd2.differentiableAt, hd2.fderiv,
        vecFieldAct_eq_fderiv _ (hφ_sm.differentiable (by simp) x₀)]
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [hA_der]
    have hφ0 : φ x₀ = (r / 2) ^ 2 := by simp [φ, hnorm_x₀y₁]
    rw [hφ0]
    ring
  have hM_neg : stratonovichDiffusionOp V₀ V ψ x₀ < 0 := by
    rw [stratonovichDiffusionOp_apply, hψ_vfa V₀ x₀]
    simp_rw [hψ_vfa2]
    have hφ0 : φ x₀ = (r / 2) ^ 2 := by simp [φ, hnorm_x₀y₁]
    rw [hφ0]
    have hsum_eq : ∑ j' : J,
        α * Real.exp (-α * (r / 2) ^ 2) *
          (-α * (vecFieldAct (V j') φ x₀) ^ 2 +
            vecFieldAct (V j') (vecFieldAct (V j') φ) x₀) =
        α * Real.exp (-α * (r / 2) ^ 2) *
          (-α * S2 + ∑ j' : J,
            vecFieldAct (V j') (vecFieldAct (V j') φ) x₀) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS2_eq : ∑ j' : J, (vecFieldAct (V j') φ x₀) ^ 2 = S2 :=
        Finset.sum_congr rfl fun j' _ ↦ by rw [hφ_at_x₀ j']
      rw [hS2_eq]
    rw [hsum_eq]
    have hfact : α * Real.exp (-α * (r / 2) ^ 2) * vecFieldAct V₀ φ x₀ +
        (1 / 2 : ℝ) * (α * Real.exp (-α * (r / 2) ^ 2) *
          (-α * S2 + ∑ j' : J,
            vecFieldAct (V j') (vecFieldAct (V j') φ) x₀)) =
        α * Real.exp (-α * (r / 2) ^ 2) * (-(α * (S2 / 2)) + C₁) := by
      dsimp only [C₁]; rw [stratonovichDiffusionOp_apply]; ring
    rw [hfact]
    have hbr : -(α * (S2 / 2)) + C₁ < 0 := by
      have hα_ge : |C₁| + 1 < α * (S2 / 2) := by
        dsimp only [α]
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (half_pos hS2_pos)), one_mul]
        linarith [half_pos hS2_pos]
      have hC1_le : C₁ ≤ |C₁| := le_abs_self C₁
      linarith
    exact mul_neg_of_pos_of_neg (mul_pos hα_pos (Real.exp_pos _)) hbr
  have hψ_deriv : fderiv ℝ ψ x₀ (-(x₀ - y₀)) < 0 := by
    have h1 := hψ_vfa (fun _ ↦ -(x₀ - y₀)) x₀
    rw [vecFieldAct_eq_fderiv _ (hψ_sm.differentiable (by simp) x₀),
      hφ_vfa, hx₀y₁, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq] at h1
    simp only [conj_trivial] at h1
    rw [h1]
    have hr2 : 0 < ‖x₀ - y₀‖ ^ 2 := pow_pos hr_pos 2
    nlinarith [mul_pos hα_pos (Real.exp_pos (-α * φ x₀))]
  exact hopf_barrier_contradiction hV₀ A b hc hρ_sm hρ_nn hx₀ hpde hψ_sm hψ_zero hψ_pos
    hψ_deriv hM_neg

end HopfBarrier

section FlowPropagationAndDriftBarrier

/-- Propagation of zeros along a skew-symmetric affine flow `affineFlow A b`: if the zero set
`{x | ρ x = 0}` of a continuous nonnegative function `ρ` satisfies the tangency condition
`⟨x₀ - y₀, A x₀ + b⟩ = 0` at every closest zero `x₀` to a positive point `y₀`, then
`{x | ρ x = 0}` is invariant under `affineFlow A b t` for all `t : ℝ`. -/
theorem affineFlow_mem_zeroSet_of_tangency {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ρ : E → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    {A : E →L[ℝ] E} (hskew : ∀ v, inner ℝ v (A v) = 0) (b : E)
    (htang : ∀ {y₀ x₀ : E}, 0 < ρ y₀ → ρ x₀ = 0 →
      Metric.infDist y₀ {x | ρ x = 0} = dist y₀ x₀ →
      inner ℝ (x₀ - y₀) (A x₀ + b) = 0) :
    ∀ {z : E}, ρ z = 0 → ∀ t : ℝ, ρ (affineFlow A b t z) = 0 := by
  let Z : Set E := {x | ρ x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hρ_cont continuous_const
  have hfwd : ∀ (A' : E →L[ℝ] E) (b' : E),
      (∀ v, inner ℝ v (A' v) = 0) →
      (∀ {y₀ x₀ : E}, 0 < ρ y₀ → ρ x₀ = 0 →
        Metric.infDist y₀ Z = dist y₀ x₀ → inner ℝ (x₀ - y₀) (A' x₀ + b') = 0) →
      ∀ {z : E}, ρ z = 0 → ∀ T : ℝ, 0 ≤ T → ρ (affineFlow A' b' T z) = 0 := by
    intro A' b' hsk' ht' z hz T hT
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simpa [affineFlow_zero] using hz
    · by_contra hne
      have hZ_ne : Z.Nonempty := ⟨z, hz⟩
      let γ : ℝ → E := fun t ↦ affineFlow A' b' t z
      have hγ_cont : Continuous γ := (contDiff_affineFlow A' b' z).continuous
      let u : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Metric.infDist (γ t) Z) ^ 2
      have hu_cont : Continuous u :=
        (Real.continuous_exp.comp continuous_neg).mul
          (((Metric.continuous_infDist_pt Z).comp hγ_cont).pow 2)
      have hu0 : u 0 = 0 := by
        simp only [u, γ, affineFlow_zero]
        rw [Metric.infDist_zero_of_mem hz]
        simp
      have huT_pos : 0 < u T := by
        have hpos : 0 < Metric.infDist (γ T) Z :=
          (hZ_closed.notMem_iff_infDist_pos hZ_ne).mp hne
        exact mul_pos (Real.exp_pos _) (pow_pos hpos 2)
      let c : ℝ := u T / 2
      have hc_pos : 0 < c := half_pos huT_pos
      let S : Set ℝ := Icc 0 T ∩ {t | u t ≤ c}
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hu_cont continuous_const)
      have hS_ne : S.Nonempty :=
        ⟨0, ⟨le_rfl, hTpos.le⟩, show u 0 ≤ c by rw [hu0]; exact hc_pos.le⟩
      have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
      let t₀ : ℝ := sSup S
      have ht₀_mem : t₀ ∈ S := hS_closed.closure_eq ▸ csSup_mem_closure hS_ne hS_bdd
      have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
        have hle : u t₀ ≤ c := ht₀_mem.2
        rw [heq] at hle
        dsimp only [c] at hle
        linarith
      have hut₀_eq : u t₀ = c := by
        refine le_antisymm ht₀_mem.2 (not_lt.mp fun hlt ↦ ?_)
        have hop : IsOpen {t : ℝ | u t < c} := isOpen_lt hu_cont continuous_const
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hop t₀ hlt
        let t₁ : ℝ := t₀ + min (δ / 2) ((T - t₀) / 2)
        have hstep : 0 < min (δ / 2) ((T - t₀) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₀_lt))
        have ht₁_in : t₁ ∈ S := by
          have ht₁_lt : u t₁ < c := hball <| by
            rw [Metric.mem_ball, Real.dist_eq,
              show t₁ - t₀ = min (δ / 2) ((T - t₀) / 2) by ring, abs_of_pos hstep]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
          exact ⟨⟨by linarith [ht₀_mem.1.1],
            by linarith [min_le_right (δ / 2) ((T - t₀) / 2)]⟩, ht₁_lt.le⟩
        have hle_sup : t₁ ≤ t₀ := le_csSup hS_bdd ht₁_in
        linarith
      have hgt_after : ∀ t ∈ Ioo t₀ T, c < u t := fun t ht ↦ by
        by_contra hle
        push Not at hle
        have htS : t ∈ S := ⟨⟨by linarith [ht₀_mem.1.1, ht.1], ht.2.le⟩, hle⟩
        exact not_lt.mpr (le_csSup hS_bdd htS) ht.1
      have hdist_pos : 0 < Metric.infDist (γ t₀) Z := by
        by_contra hle
        push Not at hle
        have h0 : Metric.infDist (γ t₀) Z = 0 := le_antisymm hle Metric.infDist_nonneg
        have hu0' : u t₀ = 0 := by simp [u, h0]
        linarith
      have hρ_gt0 : 0 < ρ (γ t₀) :=
        lt_of_le_of_ne (hρ_nn _)
          (Ne.symm ((hZ_closed.notMem_iff_infDist_pos hZ_ne).mpr hdist_pos))
      obtain ⟨z₀, hz₀, hclosest⟩ := hZ_closed.exists_infDist_eq_dist hZ_ne (γ t₀)
      let ψ : ℝ → ℝ := fun s ↦ Real.exp (-s) * ‖γ s - z₀‖ ^ 2
      have hψ_t₀ : ψ t₀ = c := by
        rw [← hut₀_eq]
        simp only [ψ, u, hclosest, dist_eq_norm]
      have hψ_gt : ∀ s ∈ Ioo t₀ T, ψ t₀ < ψ s := fun s hs ↦ by
        rw [hψ_t₀]
        have hu_le : u s ≤ ψ s := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hle := Metric.infDist_le_dist_of_mem (x := γ s) hz₀
          rw [dist_eq_norm] at hle
          exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
        exact lt_of_lt_of_le (hgt_after s hs) hu_le
      have hψ_deriv : HasDerivAt ψ (-c) t₀ := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t₀)) t₀ := by
          have hc := (Real.hasDerivAt_exp (-t₀)).comp t₀ (hasDerivAt_neg t₀)
          rw [mul_neg_one] at hc
          exact hc
        have hdiff : HasDerivAt (fun s : ℝ ↦ γ s - z₀) (A' (γ t₀) + b') t₀ := by
          simpa using (hasDerivAt_affineFlow A' b' z t₀).fun_sub (hasDerivAt_const t₀ z₀)
        have hsq : HasDerivAt (fun s : ℝ ↦ ‖γ s - z₀‖ ^ 2)
            (2 * inner ℝ (γ t₀ - z₀) (A' (γ t₀) + b')) t₀ := by
          convert hdiff.inner ℝ hdiff using 1
          · ext s; exact (real_inner_self_eq_norm_sq _).symm
          · rw [real_inner_comm (A' (γ t₀) + b')]; ring
        have hinner0 : inner ℝ (γ t₀ - z₀) (A' (γ t₀) + b') = 0 := by
          have hdecomp : A' (γ t₀) + b' = (A' z₀ + b') + A' (γ t₀ - z₀) := by
            rw [map_sub]; abel
          rw [hdecomp, inner_add_right, hsk' (γ t₀ - z₀), add_zero]
          have ht0 := ht' hρ_gt0 hz₀ hclosest
          rw [show γ t₀ - z₀ = -(z₀ - γ t₀) by abel, inner_neg_left, ht0, neg_zero]
        rw [hinner0, mul_zero] at hsq
        have hprod := h1.fun_mul hsq
        convert hprod using 1
        have heq : -Real.exp (-t₀) * ‖γ t₀ - z₀‖ ^ 2 = -c := by
          rw [← hψ_t₀]; dsimp only [ψ]; ring
        linarith
      have hderiv_nn : 0 ≤ -c := by
        have h1 := (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
          (nhdsWithin_mono t₀ (show Ioi t₀ ⊆ ({t₀} : Set ℝ)ᶜ from fun _ hs ↦ ne_of_gt hs))
        refine ge_of_tendsto h1 ?_
        have hIoo : Ioo t₀ T ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT ht₀_lt
        filter_upwards [hIoo] with s hs
        simp only [slope, vsub_eq_sub, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hs.1).le) (sub_pos.mpr (hψ_gt s hs)).le
      linarith
  intro z hz t
  rcases le_or_gt 0 t with hle | hlt
  · exact hfwd A b hskew htang hz t hle
  · rw [← neg_neg t, ← affineFlow_neg_eq]
    refine hfwd (-A) (-b) (fun v ↦ by simp [hskew v]) ?_ hz (-t) (neg_pos.mpr hlt).le
    intro y₀ x₀ hy₀ hx₀ hcl
    have h0 := htang hy₀ hx₀ hcl
    have hneg : (-A) x₀ + (-b) = -(A x₀ + b) := by simp; abel
    rw [hneg, inner_neg_right, h0, neg_zero]

/-- Propagation of zeros along the affine flow of any linear combination
`∑ j, coeff j • (A j x + b j)` of skew-symmetric affine diffusion fields of a smooth
nonnegative subsolution `ρ`. -/
theorem affineFlow_sum_mem_zeroSet_of_le_zero {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [Fintype J]
    {V₀ : E → E} (hV₀ : ContDiff ℝ ∞ V₀)
    {A : J → (E →L[ℝ] E)} (hskew : ∀ j v, inner ℝ v (A j v) = 0)
    (b : J → E) {c : E → ℝ} (hc : ∀ x, 0 ≤ c x)
    {ρ : E → ℝ} (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hpde : ∀ x,
      stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ρ x + c x * ρ x ≤ 0)
    (coeff : J → ℝ) {z : E} (hz : ρ z = 0) (t : ℝ) :
    ρ (affineFlow (∑ j, coeff j • A j) (∑ j, coeff j • b j) t z) = 0 := by
  refine affineFlow_mem_zeroSet_of_tangency hρ_sm.continuous hρ_nn
    (fun v ↦ by
      simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, hskew, mul_zero,
        Finset.sum_const_zero])
    (∑ j, coeff j • b j) (fun {y₀ x₀} hy₀ hx₀ hcl ↦ ?_) hz t
  have hsum : (∑ j, coeff j • A j) x₀ + ∑ j, coeff j • b j =
      ∑ j, coeff j • (A j x₀ + b j) := by
    simp only [sum_apply, smul_apply, smul_add, Finset.sum_add_distrib]
  rw [hsum, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [inner_smul_right,
    inner_affineDiffusion_eq_zero_of_closest hV₀ A b hc hρ_sm hρ_nn hpde hy₀ hx₀ hcl j,
    mul_zero]

private noncomputable def affineCombAugCLM {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (A : J → (E →L[ℝ] E)) (b : J → E) :
    (J → ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ augCLM (∑ j, c j • A j) (∑ j, c j • b j)
      map_add' := fun c₁ c₂ ↦ by
        have hA : (∑ j, (c₁ + c₂) j • A j) = (∑ j, c₁ j • A j) + ∑ j, c₂ j • A j := by
          simp [add_smul, Finset.sum_add_distrib]
        have hb : (∑ j, (c₁ + c₂) j • b j) = (∑ j, c₁ j • b j) + ∑ j, c₂ j • b j := by
          simp [add_smul, Finset.sum_add_distrib]
        rw [hA, hb, augCLM_add]
      map_smul' := fun a c ↦ by
        have hA : (∑ j, (a • c) j • A j) = a • ∑ j, c j • A j := by
          simp [mul_smul, ← Finset.smul_sum]
        have hb : (∑ j, (a • c) j • b j) = a • ∑ j, c j • b j := by
          simp [mul_smul, ← Finset.smul_sum]
        rw [hA, hb, augCLM_smul, RingHom.id_apply] }

private lemma affineCombAugCLM_apply {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (A : J → (E →L[ℝ] E)) (b : J → E) (c : J → ℝ) :
    affineCombAugCLM A b c = augCLM (∑ j, c j • A j) (∑ j, c j • b j) := rfl

/-- One-sided drift barrier (Bony–Stroock–Varadhan) at a closest zero `x₀` to a positive point
`y₀`: for skew-symmetric affine diffusion fields `A j x + b j`, `0 ≤ inner ℝ (x₀ - y₀) (V₀ x₀)`.
-/
theorem inner_drift_nonneg_of_closest {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    {V₀ : E → E} (hV₀ : ContDiff ℝ ∞ V₀)
    {A : J → (E →L[ℝ] E)} (hskew : ∀ j v, inner ℝ v (A j v) = 0)
    (b : J → E) {c : E → ℝ} (hc : ∀ x, 0 ≤ c x)
    {ρ : E → ℝ} (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hpde : ∀ x,
      stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ρ x + c x * ρ x ≤ 0)
    {y₀ x₀ : E} (hy₀ : 0 < ρ y₀) (hx₀ : ρ x₀ = 0)
    (hclosest : Metric.infDist y₀ {x | ρ x = 0} = dist y₀ x₀) :
    0 ≤ inner ℝ (x₀ - y₀) (V₀ x₀) := by
  classical
  let Z : Set E := {x | ρ x = 0}
  let n : E := x₀ - y₀
  let r : ℝ := ‖n‖
  have hr_pos : 0 < r := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq; rw [heq] at hx₀; linarith
  let combA : (J → ℝ) → (E →L[ℝ] E) := fun lam ↦ ∑ j, lam j • A j
  let combB : (J → ℝ) → E := fun lam ↦ ∑ j, lam j • b j
  let combV : (J → ℝ) → E → E := fun lam x ↦ combA lam x + combB lam
  have hcombV_eq : ∀ lam x, combV lam x = ∑ j, lam j • (A j x + b j) := fun lam x ↦ by
    simp only [combV, combA, combB, sum_apply, smul_apply, smul_add, Finset.sum_add_distrib]
  have hcombV_single : ∀ j x, combV (Pi.single j 1) x = A j x + b j := fun j x ↦ by
    rw [hcombV_eq]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hcombA_skew : ∀ lam v, inner ℝ v (combA lam v) = 0 := fun lam v ↦ by
    simp only [combA, sum_apply, smul_apply, inner_sum, inner_smul_right, hskew, mul_zero,
      Finset.sum_const_zero]
  have hcombV_add : ∀ c₁ c₂ x, combV (c₁ + c₂) x = combV c₁ x + combV c₂ x := fun c₁ c₂ x ↦ by
    simp only [hcombV_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hcombV_smul : ∀ (a : ℝ) c₁ x, combV (a • c₁) x = a • combV c₁ x := fun a c₁ x ↦ by
    simp only [hcombV_eq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  have htang_j : ∀ {y x : E}, 0 < ρ y → ρ x = 0 →
      Metric.infDist y Z = dist y x →
      ∀ j : J, inner ℝ (x - y) (A j x + b j) = 0 :=
    fun hy hx hcl j ↦ inner_affineDiffusion_eq_zero_of_closest hV₀ A b hc hρ_sm hρ_nn hpde
      hy hx hcl j
  have hflow_Z : ∀ (lam : J → ℝ) {z : E}, ρ z = 0 → ∀ t : ℝ,
      ρ (affineFlow (combA lam) (combB lam) t z) = 0 := fun lam z hz t ↦
    affineFlow_sum_mem_zeroSet_of_le_zero hV₀ hskew b hc hρ_sm hρ_nn hpde lam hz t
  have hinfDist_flow : ∀ (lam : J → ℝ) (t : ℝ),
      Metric.infDist (affineFlow (combA lam) (combB lam) t y₀) Z = r := fun lam t ↦ by
    let Φ := affineFlow (combA lam) (combB lam) t
    have hisom : Isometry Φ := isometry_affineFlow_of_skew (hcombA_skew lam) _ t
    have himg : Φ '' Z = Z := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨affineFlow (combA lam) (combB lam) (-t) z,
        hflow_Z lam hz (-t), by simp [Φ, ← affineFlow_add]⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hflow_Z lam hw t
    rw [← himg, Metric.infDist_image hisom, hclosest, dist_comm, dist_eq_norm]
  have hdist_ge_r : ∀ (lam : J → ℝ) (t : ℝ) {z : E}, ρ z = 0 →
      r ≤ ‖z - affineFlow (combA lam) (combB lam) t y₀‖ := fun lam t z hz ↦ by
    rw [← hinfDist_flow lam t, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hz
  have hn_Vc : ∀ lam : J → ℝ,
      inner ℝ n (combV lam x₀) = 0 ∧ inner ℝ n (combV lam y₀) = 0 := fun lam ↦ by
    have h1 : inner ℝ n (combV lam x₀) = 0 := by
      rw [hcombV_eq, inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [inner_smul_right, htang_j hy₀ hx₀ hclosest j, mul_zero]
    have h2 : inner ℝ n (combV lam y₀) = 0 := by
      have hdiff : combV lam x₀ - combV lam y₀ = combA lam n := by
        simp [combV, n, map_sub]
      have hsub : inner ℝ n (combV lam x₀ - combV lam y₀) = 0 := by
        rw [hdiff, hcombA_skew]
      rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at hsub
      exact hsub
    exact ⟨h1, h2⟩
  have hQ_nn : ∀ lam : J → ℝ,
      0 ≤ inner ℝ (combV lam x₀) (combV lam y₀) := fun lam ↦ by
    let fc : ℝ → ℝ := fun t ↦ ‖x₀ - affineFlow (combA lam) (combB lam) t y₀‖ ^ 2
    have hfc_sm : ContDiff ℝ ∞ fc :=
      (contDiff_norm_sq ℝ).comp (contDiff_const.sub (contDiff_affineFlow _ _ _))
    have hfc_min : IsLocalMin fc 0 := Filter.Eventually.of_forall fun t ↦ by
      simp only [fc, affineFlow_zero]
      exact pow_le_pow_left₀ hr_pos.le (hdist_ge_r lam t hx₀) 2
    have hdd_nn : 0 ≤ deriv (deriv fc) 0 :=
      deriv_deriv_nonneg_of_isLocalMin (hfc_sm.of_le (by simp)) hfc_min
    have hfc_d1 : ∀ t : ℝ, HasDerivAt fc
        (-2 * inner ℝ (x₀ - affineFlow (combA lam) (combB lam) t y₀)
          (combV lam (affineFlow (combA lam) (combB lam) t y₀))) t := by
      intro t
      have hg : HasDerivAt
          (fun s ↦ x₀ - affineFlow (combA lam) (combB lam) s y₀)
          (-(combV lam (affineFlow (combA lam) (combB lam) t y₀))) t := by
        simpa [combV] using (hasDerivAt_const t x₀).fun_sub
          (hasDerivAt_affineFlow (combA lam) (combB lam) y₀ t)
      convert hg.inner ℝ hg using 1
      · ext s; exact (real_inner_self_eq_norm_sq _).symm
      · rw [inner_neg_left, inner_neg_right, real_inner_comm (combV lam _)]; ring
    have hfc_d2 : HasDerivAt (deriv fc) (2 * inner ℝ (combV lam x₀) (combV lam y₀)) 0 := by
      have hdeq : deriv fc = fun t ↦
          -2 * inner ℝ (x₀ - affineFlow (combA lam) (combB lam) t y₀)
            (combV lam (affineFlow (combA lam) (combB lam) t y₀)) :=
        funext fun t ↦ (hfc_d1 t).deriv
      rw [hdeq]
      have hA : HasDerivAt
          (fun t ↦ x₀ - affineFlow (combA lam) (combB lam) t y₀) (-(combV lam y₀)) 0 := by
        simpa [combV, affineFlow_zero] using (hasDerivAt_const (0 : ℝ) x₀).fun_sub
          (hasDerivAt_affineFlow (combA lam) (combB lam) y₀ 0)
      have hB : HasDerivAt (fun t ↦ combV lam (affineFlow (combA lam) (combB lam) t y₀))
          (combA lam (combV lam y₀)) 0 := by
        have h1 := (combA lam).hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_affineFlow (combA lam) (combB lam) y₀ 0)
        simpa [combV, affineFlow_zero] using h1.fun_add (hasDerivAt_const (0 : ℝ) (combB lam))
      have hprod := (hA.inner ℝ hB).const_mul (-2 : ℝ)
      convert hprod using 1
      simp only [affineFlow_zero, inner_neg_left, real_inner_self_eq_norm_sq]
      have hskew_id : inner ℝ n (combA lam (combV lam y₀)) =
          -inner ℝ (combV lam x₀ - combV lam y₀) (combV lam y₀) := by
        rw [skew_inner_symm (hcombA_skew lam) n (combV lam y₀)]
        congr 2
        simp [combV, n, map_sub]
      rw [show x₀ - y₀ = n from rfl, hskew_id, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    linarith [hfc_d2.deriv]
  have hQ_null : ∀ u v : J → ℝ, combV u x₀ = 0 →
      inner ℝ (combV v x₀) (combV u y₀) = 0 := fun u v hu0 ↦ by
    have hpoly : ∀ t : ℝ, 0 ≤ t * inner ℝ (combV v x₀) (combV u y₀) +
        t ^ 2 * inner ℝ (combV v x₀) (combV v y₀) := fun t ↦ by
      have h := hQ_nn (u + t • v)
      rw [hcombV_add, hcombV_add, hcombV_smul, hcombV_smul, hu0, zero_add] at h
      simp only [inner_add_right, inner_smul_left, inner_smul_right, conj_trivial] at h
      linarith
    by_contra hne
    set a := inner ℝ (combV v x₀) (combV u y₀)
    set b' := inner ℝ (combV v x₀) (combV v y₀)
    let t : ℝ := -a / (2 * (|b'| + 1))
    have ht := hpoly t
    have h1 : t * a = -a ^ 2 / (2 * (|b'| + 1)) := by dsimp only [t]; ring
    have h2 : t ^ 2 * b' ≤ a ^ 2 / (4 * (|b'| + 1)) := by
      have hb_le : b' ≤ |b'| + 1 := (le_abs_self b').trans (by linarith)
      have hdenom : 0 < 2 * (|b'| + 1) := by positivity
      calc t ^ 2 * b' ≤ t ^ 2 * (|b'| + 1) := mul_le_mul_of_nonneg_left hb_le (sq_nonneg t)
        _ = a ^ 2 / (4 * (|b'| + 1)) := by
            dsimp only [t]; field_simp [show |b'| + 1 ≠ 0 by positivity]; ring
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    have hneg : -a ^ 2 / (2 * (|b'| + 1)) + a ^ 2 / (4 * (|b'| + 1)) < 0 := by
      have heq : -a ^ 2 / (2 * (|b'| + 1)) + a ^ 2 / (4 * (|b'| + 1)) =
          -a ^ 2 / (4 * (|b'| + 1)) := by
        field_simp [show |b'| + 1 ≠ 0 by positivity]; ring
      rw [heq]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha2) (by positivity)
    linarith
  let T : (J → ℝ) →ₗ[ℝ] E :=
    { toFun := fun lam ↦ combV lam x₀
      map_add' := fun c₁ c₂ ↦ hcombV_add c₁ c₂ x₀
      map_smul' := fun a lam ↦ by simpa using hcombV_smul a lam x₀ }
  obtain ⟨Rsec, hRsec⟩ :=
    T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨L_lin, hL_lin⟩ := LinearMap.exists_extend Rsec
  let L : E →L[ℝ] (J → ℝ) := L_lin.toContinuousLinearMap
  have hL_sec : ∀ j : J, combV (L (A j x₀ + b j)) x₀ = A j x₀ + b j := fun j ↦ by
    have hmem : A j x₀ + b j ∈ LinearMap.range T :=
      ⟨Pi.single j 1, hcombV_single j x₀⟩
    have h1 : L (A j x₀ + b j) = Rsec ⟨A j x₀ + b j, hmem⟩ :=
      LinearMap.ext_iff.mp hL_lin ⟨A j x₀ + b j, hmem⟩
    have h2 := LinearMap.ext_iff.mp hRsec ⟨A j x₀ + b j, hmem⟩
    change T (L (A j x₀ + b j)) = A j x₀ + b j
    rw [h1]
    exact congrArg Subtype.val h2
  let Φ : E →L[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) := (affineCombAugCLM A b).comp L
  let Ymap : E → E := fun x ↦ (NormedSpace.exp (Φ (x - x₀)) (y₀, (1 : ℝ))).1
  have hYmap_eq : ∀ x : E,
      Ymap x = affineFlow (combA (L (x - x₀))) (combB (L (x - x₀))) 1 y₀ :=
    fun x ↦ by simp [Ymap, Φ, affineFlow_def, affineCombAugCLM_apply, combA, combB]
  have hY0 : Ymap x₀ = y₀ := by
    simp [Ymap, sub_self, NormedSpace.exp_zero]
  have hYmap_sm : ContDiff ℝ ∞ Ymap := by
    let 𝔸 := (E × ℝ) →L[ℝ] (E × ℝ)
    have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝔸 → 𝔸) :=
      contDiff_iff_contDiffAt.mpr fun X ↦ (NormedSpace.exp_analytic X).contDiffAt
    have hg1 : ContDiff ℝ ∞ (fun x : E ↦ Φ (x - x₀)) :=
      Φ.contDiff.comp (contDiff_id.sub contDiff_const)
    have hg2 : ContDiff ℝ ∞ (fun x : E ↦ NormedSpace.exp (Φ (x - x₀))) :=
      hexp.comp hg1
    let ev : 𝔸 →L[ℝ] (E × ℝ) := ContinuousLinearMap.apply ℝ (E × ℝ) (y₀, (1 : ℝ))
    exact (ContinuousLinearMap.fst ℝ E ℝ).contDiff.comp (ev.contDiff.comp hg2)
  let ψL : E → ℝ := fun x ↦ ‖x - Ymap x‖ ^ 2 - r ^ 2
  have hψL_sm : ContDiff ℝ ∞ ψL :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub hYmap_sm)).sub contDiff_const
  have hψL_zero : ψL x₀ = 0 := by simp [ψL, hY0, r, n]
  have hψL_nn_Z : ∀ x : E, ρ x = 0 → 0 ≤ ψL x := fun x hx ↦ by
    dsimp only [ψL]
    rw [hYmap_eq]
    have hge := hdist_ge_r (L (x - x₀)) 1 hx
    have hsq := pow_le_pow_left₀ hr_pos.le hge 2
    linarith
  have hψL_fd : ∀ v : E, fderiv ℝ ψL x₀ v = 2 * inner ℝ n v := fun v ↦ by
    let g : ℝ → ℝ := fun t ↦ ψL (x₀ + t • v)
    have hl : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
      have ha := (hasDerivAt_const (0 : ℝ) x₀).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa only [zero_add, one_smul, id_eq] using ha
    have hdg : HasDerivAt g (fderiv ℝ ψL x₀ v) 0 := by
      have h0 : HasFDerivAt ψL (fderiv ℝ ψL x₀) (x₀ + (0 : ℝ) • v) := by
        simpa using (hψL_sm.differentiable (by simp) x₀).hasFDerivAt
      exact h0.comp_hasDerivAt 0 hl
    have hY_line : HasDerivAt (fun t : ℝ ↦ Ymap (x₀ + t • v))
        (combV (L v) y₀) 0 := by
      have heq : (fun t : ℝ ↦ Ymap (x₀ + t • v)) =
          fun t ↦ (NormedSpace.exp (t • Φ v) (y₀, (1 : ℝ))).1 := by
        ext t
        simp only [Ymap, add_sub_cancel_left, map_smul]
      rw [heq]
      have h1 := hasDerivAt_exp_smul_const' (Φ v) (0 : ℝ)
      have h2 := (ContinuousLinearMap.apply ℝ (E × ℝ)
        (y₀, (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 h1
      have h3 := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
      exact h3.congr_deriv (by
        simp [Φ, affineCombAugCLM_apply, NormedSpace.exp_zero, augCLM_apply, combV, combA,
          combB])
    have hdiff_line : HasDerivAt (fun t : ℝ ↦ (x₀ + t • v) - Ymap (x₀ + t • v))
        (v - combV (L v) y₀) 0 := hl.fun_sub hY_line
    have hg2 : HasDerivAt g (2 * inner ℝ n (v - combV (L v) y₀)) 0 := by
      have hsq := (hdiff_line.inner ℝ hdiff_line).fun_sub (hasDerivAt_const (0 : ℝ) (r ^ 2))
      convert hsq using 1
      · ext t; simp only [g, ψL, real_inner_self_eq_norm_sq]
      · simp only [zero_smul, add_zero, hY0, sub_zero,
          real_inner_comm (v - combV (L v) y₀)]
        dsimp only [n]
        ring
    have heq := hdg.unique hg2
    rw [heq, inner_sub_right, (hn_Vc (L v)).2, sub_zero]
  have hψL_vfa2 : ∀ j : J,
      vecFieldAct (fun y ↦ A j y + b j) (vecFieldAct (fun y ↦ A j y + b j) ψL) x₀ = 0 :=
    fun j ↦ by
      rw [← (vecFieldAct_affineFlow (A j) (b j) hψL_sm x₀).2]
      let γ : ℝ → E := fun t ↦ affineFlow (A j) (b j) t x₀
      let v₁ : E := A j x₀ + b j
      let v₂ : E := A j v₁
      let c₁ : J → ℝ := L v₁
      let c₂ : J → ℝ := L v₂
      let d₀ : E := n
      let d₁ : E := v₁ - combV c₁ y₀
      let d₂ : E := v₂ - combV c₂ y₀ - combA c₁ (combV c₁ y₀)
      obtain ⟨Cx, δx, hδx, hγ_rem⟩ := affineFlow_cubic_taylor (A j) (b j) x₀
      obtain ⟨Cy, δy, hδy, hY_rem⟩ := exp_composed_cubic_taylor (y₀ := y₀) Φ hδx hγ_rem
      have hΦ1 : (Φ v₁ (y₀, (1 : ℝ))).1 = combV c₁ y₀ := by
        simp [Φ, c₁, affineCombAugCLM_apply, augCLM_apply, combV, combA, combB]
      have hΦ2 : (Φ v₂ (y₀, (1 : ℝ))).1 = combV c₂ y₀ := by
        simp [Φ, c₂, affineCombAugCLM_apply, augCLM_apply, combV, combA, combB]
      have hΦsq : ((Φ v₁ ^ 2) (y₀, (1 : ℝ))).1 = combA c₁ (combV c₁ y₀) := by
        simp [Φ, c₁, affineCombAugCLM_apply, augCLM_sq_apply, combV, combA, combB]
      have hd_tay : ∀ t : ℝ, |t| < min δx δy →
          ‖(γ t - Ymap (γ t)) - (d₀ + t • d₁ + (t ^ 2 / 2) • d₂)‖ ≤
            (Cx + Cy) * |t| ^ 3 := by
        intro t ht
        have heq : (γ t - Ymap (γ t)) - (d₀ + t • d₁ + (t ^ 2 / 2) • d₂) =
            (γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂)) -
              (Ymap (γ t) - (y₀ + t • (Φ v₁ (y₀, (1 : ℝ))).1 +
                (t ^ 2 / 2) • ((Φ v₂ (y₀, (1 : ℝ))).1 + ((Φ v₁ ^ 2) (y₀, (1 : ℝ))).1))) := by
          rw [hΦ1, hΦ2, hΦsq]
          dsimp only [d₀, d₁, d₂, n]
          simp only [smul_sub, smul_add]; abel
        rw [heq]
        calc ‖_ - _‖
            ≤ ‖γ t - (x₀ + t • v₁ + (t ^ 2 / 2) • v₂)‖ +
                ‖Ymap (γ t) - (y₀ + t • (Φ v₁ (y₀, (1 : ℝ))).1 +
                  (t ^ 2 / 2) • ((Φ v₂ (y₀, (1 : ℝ))).1 +
                    ((Φ v₁ ^ 2) (y₀, (1 : ℝ))).1))‖ := norm_sub_le _ _
          _ ≤ Cx * |t| ^ 3 + Cy * |t| ^ 3 :=
              add_le_add (hγ_rem t (lt_of_lt_of_le ht (min_le_left _ _)))
                (hY_rem t (lt_of_lt_of_le ht (min_le_right _ _)))
          _ = (Cx + Cy) * |t| ^ 3 := by ring
      obtain ⟨C', hC'⟩ := cubic_taylor_norm_sq (lt_min hδx hδy) hd_tay
      have hdd_val : deriv (deriv (fun t ↦ ψL (γ t))) 0 =
          2 * (‖d₁‖ ^ 2 + inner ℝ d₀ d₂) := by
        refine deriv_deriv_eq_of_taylor_cubic
          (a₀ := 0) (a₁ := 2 * inner ℝ d₀ d₁) (C := C')
          ((hψL_sm.comp (contDiff_affineFlow _ _ _)).of_le (by simp))
          (lt_min (lt_min hδx hδy) zero_lt_one) (fun t ht ↦ ?_)
        simpa only [Function.comp_apply, ψL, d₀, r, γ] using hC' t ht
      rw [hdd_val]
      have hVc1_x₀ : combV c₁ x₀ = v₁ := hL_sec j
      have hn_v₂ : inner ℝ n v₂ = -‖v₁‖ ^ 2 + inner ℝ v₁ (A j y₀ + b j) := by
        dsimp only [v₂]
        rw [skew_inner_symm (hskew j) n v₁]
        have hAn : A j n = v₁ - (A j y₀ + b j) := by
          simp [n, v₁, map_sub]
        rw [hAn, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_comm (A j y₀ + b j) v₁]
        ring
      have hn_c1 : inner ℝ n (combA c₁ (combV c₁ y₀)) =
          -inner ℝ v₁ (combV c₁ y₀) + ‖combV c₁ y₀‖ ^ 2 := by
        rw [skew_inner_symm (hcombA_skew c₁) n (combV c₁ y₀)]
        have hAn : combA c₁ n = v₁ - combV c₁ y₀ := by
          rw [← hVc1_x₀]
          simp [n, combV, map_sub]
        rw [hAn, inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have hcancel : ‖d₁‖ ^ 2 + inner ℝ d₀ d₂ =
          inner ℝ v₁ (combV (Pi.single j 1 - c₁) y₀) := by
        dsimp only [d₀, d₁, d₂]
        rw [norm_sub_sq_real, inner_sub_right, inner_sub_right, hn_v₂, (hn_Vc c₂).2, hn_c1,
          show combV (Pi.single j 1 - c₁) y₀ = (A j y₀ + b j) - combV c₁ y₀ by
            rw [sub_eq_add_neg, hcombV_add, ← neg_one_smul ℝ c₁, hcombV_smul,
              hcombV_single]; simp [sub_eq_add_neg],
          inner_sub_right]
        ring
      rw [hcancel]
      have hnull_arg : combV (Pi.single j 1 - c₁) x₀ = 0 := by
        rw [sub_eq_add_neg, hcombV_add, ← neg_one_smul ℝ c₁, hcombV_smul,
          hcombV_single, hVc1_x₀, neg_one_smul, add_neg_cancel]
      have hzero := hQ_null (Pi.single j 1 - c₁) (Pi.single j 1) hnull_arg
      rw [hcombV_single] at hzero
      rw [hzero, mul_zero]
  have hM_ψL : stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψL x₀ =
      2 * inner ℝ n (V₀ x₀) := by
    rw [stratonovichDiffusionOp_apply]
    simp_rw [hψL_vfa2, Finset.sum_const_zero, mul_zero, add_zero]
    rw [vecFieldAct_eq_fderiv _ (hψL_sm.differentiable (by simp) x₀), hψL_fd]
  by_contra hlt
  push Not at hlt
  have hM_ψL_neg : stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψL x₀ < 0 := by
    rw [hM_ψL]; linarith
  let q : E → ℝ := fun x ↦ ‖x - x₀‖ ^ 2
  have hq_sm : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  let Cq : ℝ := stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) q x₀
  let ε : ℝ :=
    (-stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψL x₀) / (2 * (|Cq| + 1))
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hM_ψL_neg) (by positivity)
  let ψε : E → ℝ := fun x ↦ ψL x + ε * q x
  have hψε_sm : ContDiff ℝ ∞ ψε := hψL_sm.add (contDiff_const.mul hq_sm)
  have hψε_zero : ψε x₀ = 0 := by simp [ψε, hψL_zero, q]
  have hψε_pos : ∀ x, x ≠ x₀ → ψε x ≤ 0 → 0 < ρ x := fun x hne hle ↦ by
    have hq_pos : 0 < q x := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
    have hψL_neg : ψL x < 0 := by dsimp only [ψε] at hle; nlinarith
    have hxnotZ : ρ x ≠ 0 := fun hxZ ↦ not_lt.mpr (hψL_nn_Z x hxZ) hψL_neg
    exact lt_of_le_of_ne (hρ_nn x) (Ne.symm hxnotZ)
  have hq_fd0 : fderiv ℝ q x₀ = 0 := by
    have hmin_q : IsLocalMin q x₀ := Filter.Eventually.of_forall fun x ↦ by simp [q]
    exact hmin_q.fderiv_eq_zero
  have hψε_deriv : fderiv ℝ ψε x₀ (-n) < 0 := by
    have h1 := (hψL_sm.differentiable (by simp) x₀).hasFDerivAt.fun_add
      ((hq_sm.differentiable (by simp) x₀).hasFDerivAt.const_mul ε)
    rw [h1.fderiv]
    simp only [hq_fd0, smul_zero, add_zero, hψL_fd, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [pow_pos hr_pos 2]
  have hV_sm : ∀ j : J, ContDiff ℝ ∞ (fun y ↦ A j y + b j) :=
    fun j ↦ (A j).contDiff.add contDiff_const
  have hM_ψε_neg : stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψε x₀ < 0 := by
    rw [show ψε = fun x ↦ ψL x + ε * q x from rfl,
      stratonovichDiffusionOp_add V₀ hV_sm hψL_sm (contDiff_const.mul hq_sm) x₀,
      stratonovichDiffusionOp_const_mul V₀ (fun j y ↦ A j y + b j) ε q x₀]
    have hle : ε * Cq ≤ (-stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψL x₀) / 2 := by
      calc ε * Cq ≤ ε * |Cq| := mul_le_mul_of_nonneg_left (le_abs_self Cq) hε_pos.le
        _ ≤ ε * (|Cq| + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ = (-stratonovichDiffusionOp V₀ (fun j y ↦ A j y + b j) ψL x₀) / 2 := by
            dsimp only [ε]; field_simp [show |Cq| + 1 ≠ 0 by positivity]
    dsimp only [Cq] at hle
    linarith
  exact hopf_barrier_contradiction hV₀ A b hc hρ_sm hρ_nn hx₀ hpde hψε_sm hψε_zero hψε_pos
    hψε_deriv hM_ψε_neg

end FlowPropagationAndDriftBarrier

section GlobalPositivity

/-- Translational invariance subspace `{v : E | ∀ x ∈ Z, ∀ t : ℝ, x + t • v ∈ Z}` of a
subset `Z ⊆ E`. -/
@[expose]
def zeroTranslationSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) : Submodule ℝ E where
  carrier := {v : E | ∀ x ∈ Z, ∀ t : ℝ, x + t • v ∈ Z}
  zero_mem' := fun x hx t ↦ by simpa using hx
  add_mem' := fun {u v} hu hv x hx t ↦ by
    rw [smul_add, ← add_assoc]
    exact hv _ (hu x hx t) t
  smul_mem' := fun c v hv x hx t ↦ by
    rw [smul_smul]
    exact hv x hx (t * c)

/-- Membership characterization for `PaperLib.ProbabilityTheory.zeroTranslationSubmodule`. -/
lemma mem_zeroTranslationSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Z : Set E) (v : E) :
    v ∈ zeroTranslationSubmodule Z ↔ ∀ x ∈ Z, ∀ t : ℝ, x + t • v ∈ Z := Iff.rfl

/-- Topological closedness of `zeroTranslationSubmodule Z` when `Z` is closed in a real normed
space. -/
theorem isClosed_zeroTranslationSubmodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Set E} (hZ : IsClosed Z) :
    IsClosed (zeroTranslationSubmodule Z : Set E) := by
  have heq : (zeroTranslationSubmodule Z : Set E) =
      ⋂ x ∈ Z, ⋂ t : ℝ, (fun v : E ↦ x + t • v) ⁻¹' Z := by
    ext v; simp [mem_zeroTranslationSubmodule]
  rw [heq]
  refine isClosed_biInter fun x _ ↦ isClosed_iInter fun t ↦ ?_
  exact hZ.preimage (by fun_prop)

/-- Strong minimum principle (Bony–Stroock–Varadhan) for smooth nonnegative subsolutions of a
second-order degenerate-elliptic operator `(1/2) ∑_j V_j^2 + V_0 + c` with skew-symmetric affine
diffusion fields `V_j(x) = A_j x + b_j`, affine drift `V_0(x) = A_0 x + b_0`, and nonnegative
potential `c ≥ 0`: if `ρ` is somewhere positive and every `(A_0, A_j)`-invariant subspace
containing `{b_j | A_j = 0}` equals `⊤`, then `0 < ρ x` everywhere. -/
theorem pos_of_stratonovichDiffusionOp_affine_le_zero {E J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (A₀ : E →L[ℝ] E) (b₀ : E)
    {A : J → (E →L[ℝ] E)} (hskew : ∀ j v, inner ℝ v (A j v) = 0)
    (b : J → E) {c : E → ℝ} (hc : ∀ x, 0 ≤ c x)
    (hctrl : ∀ U : Submodule ℝ E,
      (∀ j, A j = 0 → b j ∈ U) →
      (∀ v ∈ U, A₀ v ∈ U) →
      (∀ j, ∀ v ∈ U, A j v ∈ U) → U = ⊤)
    {ρ : E → ℝ} (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_pos_ex : ∃ y, 0 < ρ y)
    (hpde : ∀ x,
      stratonovichDiffusionOp (fun y ↦ A₀ y + b₀) (fun j y ↦ A j y + b j) ρ x +
        c x * ρ x ≤ 0) :
    ∀ x, 0 < ρ x := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀_le⟩ := hnot
  have hz₀ : ρ z₀ = 0 := le_antisymm hz₀_le (hρ_nn z₀)
  obtain ⟨y_pos, hy_pos⟩ := hρ_pos_ex
  have hV₀_sm : ContDiff ℝ ∞ (fun y : E ↦ A₀ y + b₀) := A₀.contDiff.add contDiff_const
  let Z : Set E := {x | ρ x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hρ_sm.continuous continuous_const
  let S : Submodule ℝ E := zeroTranslationSubmodule Z
  have hS_closed : IsClosed (S : Set E) := isClosed_zeroTranslationSubmodule hZ_closed
  have hflow_j : ∀ (j : J) {z : E}, ρ z = 0 → ∀ t : ℝ,
      ρ (affineFlow (A j) (b j) t z) = 0 := fun j z hz t ↦ by
    have h := affineFlow_sum_mem_zeroSet_of_le_zero hV₀_sm hskew b hc hρ_sm hρ_nn hpde
      (Pi.single j 1) hz t
    simpa [Pi.single_apply] using h
  have hS_b : ∀ j : J, A j = 0 → b j ∈ S := fun j hAj x hx t ↦ by
    have h := hflow_j j hx t
    change ρ _ = 0
    simpa [hAj, affineFlow_zero_lin] using h
  have hS_A : ∀ (j : J), ∀ v ∈ S, A j v ∈ S := by
    intro j v hv
    let K := augCLM (A j) (b j)
    let w : ℝ → E := fun s ↦ (NormedSpace.exp (s • K) (v, (0 : ℝ))).1
    have hw_mem : ∀ s : ℝ, w s ∈ S := fun s x hx t ↦ by
      have hx' : ρ (affineFlow (A j) (b j) (-s) x) = 0 := hflow_j j hx (-s)
      have hx't : ρ (affineFlow (A j) (b j) (-s) x + t • v) = 0 := hv _ hx' t
      have hflow_in : ρ (affineFlow (A j) (b j) s (affineFlow (A j) (b j) (-s) x + t • v)) = 0 :=
        hflow_j j hx't s
      have heq : affineFlow (A j) (b j) s (affineFlow (A j) (b j) (-s) x + t • v) =
          x + t • w s := by
        have hpair : (affineFlow (A j) (b j) (-s) x + t • v, (1 : ℝ)) =
            (affineFlow (A j) (b j) (-s) x, (1 : ℝ)) + t • (v, (0 : ℝ)) := by
          ext <;> simp
        change (NormedSpace.exp (s • K)
          (affineFlow (A j) (b j) (-s) x + t • v, 1)).1 = _
        rw [hpair, map_add, map_smul, Prod.fst_add, Prod.smul_fst]
        have hback : (NormedSpace.exp (s • K) (affineFlow (A j) (b j) (-s) x, 1)).1 = x := by
          change affineFlow (A j) (b j) s (affineFlow (A j) (b j) (-s) x) = x
          rw [← affineFlow_add, add_neg_cancel, affineFlow_zero]
        rw [hback]
      rwa [heq] at hflow_in
    have hw_deriv : HasDerivAt w (A j v) 0 := by
      have h1 := hasDerivAt_exp_smul_const' K (0 : ℝ)
      have h2 := (ContinuousLinearMap.apply ℝ (E × ℝ)
        (v, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 h1
      have h3 := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
      exact h3.congr_deriv (by simp [K, NormedSpace.exp_zero, augCLM_apply])
    have hslope_tend : Tendsto (fun s : ℝ ↦ s⁻¹ • (w s - v)) (𝓝[≠] 0) (𝓝 (A j v)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hw_deriv
      refine h.congr fun s ↦ ?_
      simp [slope, vsub_eq_sub, w, NormedSpace.exp_zero]
    have hslope_mem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s⁻¹ • (w s - v) ∈ (S : Set E) :=
      Filter.Eventually.of_forall fun s ↦ S.smul_mem s⁻¹ (S.sub_mem (hw_mem s) hv)
    exact hS_closed.mem_of_tendsto hslope_tend hslope_mem
  have hS_A₀ : ∀ v ∈ S, A₀ v ∈ S := by
    intro v hv
    have htang_A₀ : ∀ {y₀ x₀ : E}, 0 < ρ y₀ → ρ x₀ = 0 →
        Metric.infDist y₀ Z = dist y₀ x₀ → inner ℝ (x₀ - y₀) (A₀ v) = 0 := by
      intro y₀ x₀ hy₀ hx₀ hcl
      have hineq : ∀ t : ℝ, 0 ≤ inner ℝ (x₀ - y₀) (A₀ x₀ + b₀) +
          t * inner ℝ (x₀ - y₀) (A₀ v) := fun t ↦ by
        have hisom : Isometry (fun z : E ↦ z + t • v) := isometry_add_right (t • v)
        have himg : (fun z : E ↦ z + t • v) '' Z = Z := by
          ext z
          refine ⟨?_, fun hz ↦ ⟨z + (-t) • v, hv z hz (-t), by simp [neg_smul]⟩⟩
          rintro ⟨w, hw, rfl⟩
          exact hv w hw t
        have hy_t : 0 < ρ (y₀ + t • v) := by
          refine lt_of_le_of_ne (hρ_nn _) (Ne.symm fun h0 ↦ ?_)
          have hyZ : y₀ ∈ Z := by simpa [neg_smul] using hv (y₀ + t • v) h0 (-t)
          exact (ne_of_gt hy₀) hyZ
        have hx_t : ρ (x₀ + t • v) = 0 := hv x₀ hx₀ t
        have hcl_t : Metric.infDist (y₀ + t • v) Z = dist (y₀ + t • v) (x₀ + t • v) := by
          rw [← himg, Metric.infDist_image hisom, hcl, hisom.dist_eq]
        have hstep := inner_drift_nonneg_of_closest hV₀_sm hskew b hc hρ_sm hρ_nn hpde
          hy_t hx_t hcl_t
        have hsub_t : (x₀ + t • v) - (y₀ + t • v) = x₀ - y₀ := by abel
        have hdr_t : A₀ (x₀ + t • v) + b₀ = (A₀ x₀ + b₀) + t • A₀ v := by
          simp only [map_add, map_smul]; abel
        rw [hsub_t, hdr_t, inner_add_right, inner_smul_right] at hstep
        exact hstep
      by_contra hne
      let t : ℝ := -(inner ℝ (x₀ - y₀) (A₀ x₀ + b₀) + 1) / inner ℝ (x₀ - y₀) (A₀ v)
      have ht := hineq t
      have hmul : t * inner ℝ (x₀ - y₀) (A₀ v) =
          -(inner ℝ (x₀ - y₀) (A₀ x₀ + b₀) + 1) := div_mul_cancel₀ _ hne
      linarith
    intro x hx t
    have h := affineFlow_mem_zeroSet_of_tangency hρ_sm.continuous hρ_nn
      (A := (0 : E →L[ℝ] E)) (fun _ ↦ by simp) (A₀ v)
      (fun hy hx' hcl ↦ by simpa using htang_A₀ hy hx' hcl) hx t
    change ρ _ = 0
    simpa [affineFlow_zero_lin] using h
  have hS_top : S = ⊤ := hctrl S hS_b hS_A₀ hS_A
  have hv_mem : y_pos - z₀ ∈ S := by rw [hS_top]; trivial
  have hyZ : z₀ + (1 : ℝ) • (y_pos - z₀) ∈ Z := hv_mem z₀ hz₀ 1
  have hy_eq : z₀ + (1 : ℝ) • (y_pos - z₀) = y_pos := by simp
  rw [hy_eq] at hyZ
  exact (ne_of_gt hy_pos) hyZ

end GlobalPositivity

section BoundaryLangevinPositivity

private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def diffA {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    κ ⊕ Bool → (Euc ι →L[ℝ] Euc ι)
  | Sum.inl k => (Real.sqrt B.γ • eucLinOf (hX k)).toContinuousLinearMap
  | Sum.inr _ => 0

private noncomputable def diffB {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : κ ⊕ Bool → Euc ι
  | Sum.inl _ => 0
  | Sum.inr false =>
      Real.sqrt (B.γTilde * (B.TMinus : ℝ)) • EuclideanSpace.single B.iMinus (1 : ℝ)
  | Sum.inr true =>
      Real.sqrt (B.γTilde * (B.TPlus : ℝ)) • EuclideanSpace.single B.iPlus (1 : ℝ)

private noncomputable def driftLinA₀ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) :
    Euc ι →L[ℝ] Euc ι :=
  (-(eucLinOf hA₀) + (B.γTilde / 2) • bdryProjOp B).toContinuousLinearMap

private noncomputable def driftVecB₀ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) : Euc ι :=
  -(B.τExt 0 • EuclideanSpace.single B.iPlus (1 : ℝ))

private lemma diffA_skew {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (j : κ ⊕ Bool) (v : Euc ι) :
    inner ℝ v (diffA B hX j v) = 0 := by
  cases j with
  | inl k =>
    change inner ℝ v (Real.sqrt B.γ • eucLinOf (hX k) v) = 0
    rw [inner_smul_right]
    have h0 : inner ℝ v (eucLinOf (hX k) v) = 0 := by
      simpa [PiLp.inner_apply, mul_comm] using
        B.sum_mul_X_eq_zero k (EuclideanSpace.equiv ι ℝ v)
    rw [h0, mul_zero]
  | inr b => simp [diffA]

private lemma unscaledAdjointAt0_eq_stratonovichDiffusionOp {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ρ : (ι → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Euc ι) :
    B.unscaledAdjointAt0 ρ (WithLp.ofLp x) =
      stratonovichDiffusionOp (fun y ↦ driftLinA₀ B hA₀ y + driftVecB₀ B)
        (fun j y ↦ diffA B hX j y + diffB B j) (fun y ↦ ρ (WithLp.ofLp y)) x +
        B.γTilde * ρ (WithLp.ofLp x) := by
  have hfderiv_ofLp : ∀ {f : (ι → ℝ) → ℝ}, Differentiable ℝ f → ∀ (y v : Euc ι),
      fderiv ℝ (fun z : Euc ι ↦ f (WithLp.ofLp z)) y v =
        fderiv ℝ f (WithLp.ofLp y) (WithLp.ofLp v) := fun {f} hf y v ↦ by
    let e : Euc ι →L[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
    have h := (hf (WithLp.ofLp y)).hasFDerivAt.comp y e.hasFDerivAt
    exact congrArg (fun L ↦ L v) h.fderiv
  let ρE : Euc ι → ℝ := fun y ↦ ρ (WithLp.ofLp y)
  have hdρ : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρE : ContDiff ℝ ∞ ρE := hρ.comp (EuclideanSpace.equiv ι ℝ).contDiff
  have hdρE : Differentiable ℝ ρE := hρE.differentiable (by simp)
  have hX1 : ∀ (k : κ) (y : Euc ι),
      vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k)) ρE y =
        Real.sqrt B.γ * vecFieldAct (B.X k) ρ (WithLp.ofLp y) := fun k y ↦ by
    rw [vecFieldAct_eq_fderiv _ (hdρE y), hfderiv_ofLp hdρ, vecFieldAct_eq_fderiv _ (hdρ _)]
    have hv : WithLp.ofLp (diffA B hX (Sum.inl k) y + diffB B (Sum.inl k)) =
        Real.sqrt B.γ • B.X k (WithLp.ofLp y) := by
      ext i
      change Real.sqrt B.γ * B.X k (WithLp.ofLp y) i + 0 = Real.sqrt B.γ * B.X k (WithLp.ofLp y) i
      exact add_zero _
    rw [hv, map_smul, smul_eq_mul]
  have hX2 : ∀ k : κ,
      vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k))
          (vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k)) ρE) x =
        B.γ * vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) (WithLp.ofLp x) := fun k ↦ by
    have hfun : vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k)) ρE =
        fun y ↦ Real.sqrt B.γ * vecFieldAct (B.X k) ρ (WithLp.ofLp y) := funext (hX1 k)
    rw [hfun, vecFieldAct_const_mul]
    have hdXk : Differentiable ℝ (vecFieldAct (B.X k) ρ) :=
      (contDiff_vecFieldAct (B.contDiff_X k) hρ).differentiable (by simp)
    have hdXkE : Differentiable ℝ (fun y : Euc ι ↦ vecFieldAct (B.X k) ρ (WithLp.ofLp y)) :=
      hdXk.comp (EuclideanSpace.equiv ι ℝ).differentiable
    rw [vecFieldAct_eq_fderiv _ (hdXkE x), hfderiv_ofLp hdXk, vecFieldAct_eq_fderiv _ (hdXk _)]
    have hv : WithLp.ofLp (diffA B hX (Sum.inl k) x + diffB B (Sum.inl k)) =
        Real.sqrt B.γ • B.X k (WithLp.ofLp x) := by
      ext i
      change Real.sqrt B.γ * B.X k (WithLp.ofLp x) i + 0 = Real.sqrt B.γ * B.X k (WithLp.ofLp x) i
      exact add_zero _
    rw [hv, map_smul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt B.γ_nonneg]
  have hconst_vf : ∀ (c : ℝ) (i : ι) (f : (ι → ℝ) → ℝ), Differentiable ℝ f →
      ∀ y : Euc ι, vecFieldAct (fun _ ↦ c • EuclideanSpace.single i (1 : ℝ))
        (fun z ↦ f (WithLp.ofLp z)) y = c * coordPartial i f (WithLp.ofLp y) :=
    fun c i f hdf y ↦ by
      have hdfE : Differentiable ℝ (fun z : Euc ι ↦ f (WithLp.ofLp z)) :=
        hdf.comp (EuclideanSpace.equiv ι ℝ).differentiable
      rw [vecFieldAct_eq_fderiv _ (hdfE y), hfderiv_ofLp hdf, coordPartial_apply,
        (hdf _).lineDeriv_eq_fderiv]
      have hv : WithLp.ofLp (c • EuclideanSpace.single i (1 : ℝ)) =
          c • Pi.single i (1 : ℝ) := by
        ext j; simp [PiLp.single_apply, Pi.single_apply]
      rw [hv, map_smul, smul_eq_mul]
  have hm2 : vecFieldAct (fun z ↦ diffA B hX (Sum.inr false) z + diffB B (Sum.inr false))
      (vecFieldAct (fun z ↦ diffA B hX (Sum.inr false) z + diffB B (Sum.inr false)) ρE) x =
      (B.γTilde * (B.TMinus : ℝ)) *
        coordPartial B.iMinus (coordPartial B.iMinus ρ) (WithLp.ofLp x) := by
    have hvf : (fun z ↦ diffA B hX (Sum.inr false) z + diffB B (Sum.inr false)) = fun _ ↦
        Real.sqrt (B.γTilde * (B.TMinus : ℝ)) • EuclideanSpace.single B.iMinus (1 : ℝ) := by
      ext y i; simp [diffA, diffB]
    rw [hvf]
    have hfun : vecFieldAct (fun _ ↦ Real.sqrt (B.γTilde * (B.TMinus : ℝ)) •
        EuclideanSpace.single B.iMinus (1 : ℝ)) ρE =
        fun y ↦ Real.sqrt (B.γTilde * (B.TMinus : ℝ)) *
          coordPartial B.iMinus ρ (WithLp.ofLp y) :=
      funext (hconst_vf _ B.iMinus ρ hdρ)
    rw [hfun, vecFieldAct_const_mul,
      hconst_vf _ B.iMinus _ ((contDiff_coordPartial B.iMinus hρ).differentiable (by simp)),
      ← mul_assoc, Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TMinus.coe_nonneg)]
  have hp2 : vecFieldAct (fun z ↦ diffA B hX (Sum.inr true) z + diffB B (Sum.inr true))
      (vecFieldAct (fun z ↦ diffA B hX (Sum.inr true) z + diffB B (Sum.inr true)) ρE) x =
      (B.γTilde * (B.TPlus : ℝ)) *
        coordPartial B.iPlus (coordPartial B.iPlus ρ) (WithLp.ofLp x) := by
    have hvf : (fun z ↦ diffA B hX (Sum.inr true) z + diffB B (Sum.inr true)) = fun _ ↦
        Real.sqrt (B.γTilde * (B.TPlus : ℝ)) • EuclideanSpace.single B.iPlus (1 : ℝ) := by
      ext y i; simp [diffA, diffB]
    rw [hvf]
    have hfun : vecFieldAct (fun _ ↦ Real.sqrt (B.γTilde * (B.TPlus : ℝ)) •
        EuclideanSpace.single B.iPlus (1 : ℝ)) ρE =
        fun y ↦ Real.sqrt (B.γTilde * (B.TPlus : ℝ)) *
          coordPartial B.iPlus ρ (WithLp.ofLp y) :=
      funext (hconst_vf _ B.iPlus ρ hdρ)
    rw [hfun, vecFieldAct_const_mul,
      hconst_vf _ B.iPlus _ ((contDiff_coordPartial B.iPlus hρ).differentiable (by simp)),
      ← mul_assoc, Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TPlus.coe_nonneg)]
  have hdrift : vecFieldAct (fun y ↦ driftLinA₀ B hA₀ y + driftVecB₀ B) ρE x =
      -vecFieldAct (B.driftAt 0) ρ (WithLp.ofLp x) +
        (B.γTilde / 2) *
          (WithLp.ofLp x B.iMinus * coordPartial B.iMinus ρ (WithLp.ofLp x) +
            WithLp.ofLp x B.iPlus * coordPartial B.iPlus ρ (WithLp.ofLp x)) := by
    rw [vecFieldAct_eq_fderiv _ (hdρE x), hfderiv_ofLp hdρ,
      vecFieldAct_eq_fderiv _ (hdρ _), B.driftAt_apply, coordPartial_apply, coordPartial_apply,
      (hdρ _).lineDeriv_eq_fderiv, (hdρ _).lineDeriv_eq_fderiv]
    have hv : WithLp.ofLp (driftLinA₀ B hA₀ x + driftVecB₀ B) =
        -(B.A₀ (WithLp.ofLp x) + B.τExt 0 • Pi.single B.iPlus (1 : ℝ)) +
          (B.γTilde / 2) • (WithLp.ofLp x B.iMinus • Pi.single B.iMinus (1 : ℝ) +
            WithLp.ofLp x B.iPlus • Pi.single B.iPlus (1 : ℝ)) := by
      have hlin : driftLinA₀ B hA₀ x =
          -(eucLinOf hA₀ x) + (B.γTilde / 2) • bdryProjOp B x := rfl
      ext i
      rw [PiLp.add_apply, hlin]
      simp only [driftVecB₀, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, bdryProjOp_apply,
        eucLinOf_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, PiLp.single_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hAeuc : ((EuclideanSpace.equiv ι ℝ).symm
          (B.A₀ ((EuclideanSpace.equiv ι ℝ) x))).ofLp i = B.A₀ (WithLp.ofLp x) i := rfl
      rw [hAeuc]
      ring
    rw [hv]
    simp only [map_add, map_neg, map_smul, smul_eq_mul]
  rw [stratonovichDiffusionOp_apply, Fintype.sum_sum_type, Fintype.sum_bool, hm2, hp2, hdrift,
    B.unscaledAdjointAt0_apply]
  have hXsum : ∑ k : κ, vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k))
      (vecFieldAct (fun z ↦ diffA B hX (Sum.inl k) z + diffB B (Sum.inl k)) ρE) x =
      B.γ * ∑ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) (WithLp.ofLp x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hX2 k
  rw [hXsum]
  ring

/-- Every smooth nonnegative unit-mass density solving `B.unscaledAdjointAt0 ρ = 0` for a
hypoelliptic linear-bulk boundary-driven Langevin diffusion is strictly positive everywhere. -/
theorem BoundaryLangevinDiffusion.pos_of_unscaledAdjointAt0_eq_zero {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ρ : (ι → ℝ) → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_one : ∫ x, ρ x ∂volume = 1)
    (hpde : ∀ x, B.unscaledAdjointAt0 ρ x = 0) :
    ∀ x, 0 < ρ x := by
  let ρE : Euc ι → ℝ := fun x ↦ ρ (WithLp.ofLp x)
  have hρE_sm : ContDiff ℝ ∞ ρE := hρ_smooth.comp (EuclideanSpace.equiv ι ℝ).contDiff
  have hρE_nn : ∀ x, 0 ≤ ρE x := fun x ↦ hρ_nonneg (WithLp.ofLp x)
  have hρE_ex : ∃ y : Euc ι, 0 < ρE y := by
    by_contra hall
    push Not at hall
    have hzero : ∀ y : ι → ℝ, ρ y = 0 := fun y ↦
      le_antisymm (hall (WithLp.toLp 2 y)) (hρ_nonneg y)
    simp only [hzero, integral_zero] at hρ_one
    exact zero_ne_one hρ_one
  have hpdeE : ∀ x : Euc ι,
      stratonovichDiffusionOp (fun y ↦ driftLinA₀ B hA₀ y + driftVecB₀ B)
        (fun j y ↦ diffA B hX j y + diffB B j) ρE x + B.γTilde * ρE x ≤ 0 := fun x ↦ by
    rw [← unscaledAdjointAt0_eq_stratonovichDiffusionOp B hA₀ hX hρ_smooth x,
      hpde (WithLp.ofLp x)]
  have hctrl : ∀ S : Submodule ℝ (Euc ι),
      (∀ j, diffA B hX j = 0 → diffB B j ∈ S) →
      (∀ v ∈ S, driftLinA₀ B hA₀ v ∈ S) →
      (∀ j, ∀ v ∈ S, diffA B hX j v ∈ S) → S = ⊤ := fun S hSb hSA₀ hSX ↦ by
    have hm_mem : EuclideanSpace.single B.iMinus (1 : ℝ) ∈ S := by
      let c := Real.sqrt (B.γTilde * (B.TMinus : ℝ))
      have hc_pos : 0 < c := Real.sqrt_pos.mpr
        (mul_pos B.γTilde_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)))
      have hcmem : c • EuclideanSpace.single B.iMinus (1 : ℝ) ∈ S :=
        hSb (Sum.inr false) rfl
      simpa [inv_smul_smul₀ hc_pos.ne'] using S.smul_mem c⁻¹ hcmem
    have hp_mem : EuclideanSpace.single B.iPlus (1 : ℝ) ∈ S := by
      let c := Real.sqrt (B.γTilde * (B.TPlus : ℝ))
      have hc_pos : 0 < c := Real.sqrt_pos.mpr
        (mul_pos B.γTilde_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)))
      have hcmem : c • EuclideanSpace.single B.iPlus (1 : ℝ) ∈ S :=
        hSb (Sum.inr true) rfl
      simpa [inv_smul_smul₀ hc_pos.ne'] using S.smul_mem c⁻¹ hcmem
    have hS_A₀ : ∀ v ∈ S, eucLinOf hA₀ v ∈ S := fun v hv ↦ by
      have hbdry : bdryProjOp B v ∈ S := by
        rw [bdryProjOp_apply]
        exact S.add_mem (S.smul_mem _ hm_mem) (S.smul_mem _ hp_mem)
      have heq : eucLinOf hA₀ v =
          (B.γTilde / 2) • bdryProjOp B v - driftLinA₀ B hA₀ v := by
        change eucLinOf hA₀ v =
          (B.γTilde / 2) • bdryProjOp B v - (-(eucLinOf hA₀ v) + (B.γTilde / 2) • bdryProjOp B v)
        abel
      rw [heq]
      exact S.sub_mem (S.smul_mem _ hbdry) (hSA₀ v hv)
    let U : Submodule ℝ (ι → ℝ) := S.map (EuclideanSpace.equiv ι ℝ).toLinearEquiv.toLinearMap
    have hU_top : U = ⊤ := by
      refine B.controllable_subspace_eq_top hA₀ hX U ?_ ?_ ?_ ?_
      · refine ⟨EuclideanSpace.single B.iMinus (1 : ℝ), hm_mem, ?_⟩
        ext i; simp [PiLp.single_apply, Pi.single_apply]
      · refine ⟨EuclideanSpace.single B.iPlus (1 : ℝ), hp_mem, ?_⟩
        ext i; simp [PiLp.single_apply, Pi.single_apply]
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨eucLinOf hA₀ v, hS_A₀ v hv, rfl⟩
      · rintro k _ ⟨v, hv, rfl⟩
        refine ⟨diffA B hX (Sum.inl k) v, hSX (Sum.inl k) v hv, ?_⟩
        ext i
        change (Real.sqrt B.γ • eucLinOf (hX k) v) i =
          Real.sqrt B.γ * B.X k (EuclideanSpace.equiv ι ℝ v) i
        simp [eucLinOf_apply]
    ext v
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hmem : (EuclideanSpace.equiv ι ℝ) v ∈ U := by rw [hU_top]; trivial
    rcases hmem with ⟨w, hw, hweq⟩
    exact ((EuclideanSpace.equiv ι ℝ).injective hweq) ▸ hw
  have hposE := pos_of_stratonovichDiffusionOp_affine_le_zero
    (driftLinA₀ B hA₀) (driftVecB₀ B) (diffA_skew B hX) (diffB B)
    (fun _ ↦ B.γTilde_pos.le) hctrl hρE_sm hρE_nn hρE_ex hpdeE
  exact fun x ↦ hposE (WithLp.toLp 2 x)

end BoundaryLangevinPositivity

end PaperLib.ProbabilityTheory
