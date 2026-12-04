module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Rellich Identity and Boundary Determination for Weighted $p$-Conductivity Equations

This module develops the Rellich vector flux, pointwise and integral Rellich identities for the
weighted $p$-conductivity operator $\mathrm{div}(\sigma \, J_p(\nabla u))$, and abstract boundary
approximate identities implementing the Salo--Zhong boundary value recovery and Brander boundary
gradient determination principles, together with concrete finite-dimensional and ball witnesses.

## Main declarations

* `PaperLib.PDE.rellichFlux`, `PaperLib.PDE.rellichFlux_def`, `PaperLib.PDE.rellichFlux_zero_grad`,
  `PaperLib.PDE.rellichFlux_smul_alpha`, `PaperLib.PDE.inner_rellichFlux_normal`:
  the Rellich flux field $R_\alpha(\sigma, g) = (\sigma \|g\|^p)\,\alpha
  - p \langle \alpha, g \rangle \sigma \, J_p(g)$ and its algebraic identities.
* `PaperLib.PDE.fderivDivergence_smul`, `PaperLib.PDE.contDiff_pLaplaceVec_of_two_le`,
  `PaperLib.PDE.fderivDivergence_rellichFlux_of_ne_zero`,
  `PaperLib.PDE.fderivDivergence_rellichFlux_of_two_le`,
  `PaperLib.PDE.fderivDivergence_rellichFlux_two`:
  product rule for Fréchet divergence, global $C^1$ regularity of $J_p$ for $2 \le p$, and
  pointwise differential Rellich identities for arbitrary $p \in \mathbb{R}$ (where
  $\nabla u(x) \neq 0$) and unconditionally for all $2 \le p$ (including $p = 2$).
* `PaperLib.PDE.integral_rellich_of_divergence_eq`,
  `PaperLib.PDE.integral_rellich_of_isGaussGreenBoundaryDomain`,
  `PaperLib.PDE.integral_rellich_of_isGaussGreenBoundaryDomain_of_two_le`,
  `PaperLib.PDE.integral_rellich_two_of_isGaussGreenBoundaryDomain`:
  integral Rellich identities for $p$-conductivity solutions on abstract divergence domains and
  `MeasureTheory.IsGaussGreenBoundaryDomain`.
* `PaperLib.PDE.normalFluxMap`, `PaperLib.PDE.normalFluxMap_def`,
  `PaperLib.PDE.normalFluxMap_apply`, `PaperLib.PDE.strictMono_normalFluxMap`,
  `PaperLib.PDE.eq_of_tangential_and_pLaplace_normal_flux`:
  strict monotonicity of the scalar nonlinear normal-flux map and full boundary gradient recovery
  from tangential gradients and normal flux.
* `PaperLib.PDE.IsBoundaryApproximateIdentity`, `PaperLib.PDE.isBoundaryApproximateIdentity_def`,
  `PaperLib.PDE.isBoundaryApproximateIdentity_iff`,
  `PaperLib.PDE.tendsto_integral_mul_of_isBoundaryApproximateIdentity`:
  boundary approximate identities and continuous-function limit extraction.
* `PaperLib.PDE.eq_of_isBoundaryApproximateIdentity_energy_eq`,
  `PaperLib.PDE.gradient_eq_of_isBoundaryApproximateIdentity_rellich`:
  Salo--Zhong boundary conductivity determination and Brander boundary gradient recovery.
* `PaperLib.PDE.isBoundaryApproximateIdentity_Ioo_zero`,
  `PaperLib.PDE.isBoundaryApproximateIdentity_euclideanBall_unit`,
  `PaperLib.PDE.not_isBoundaryApproximateIdentity_zero`:
  concrete positive and negative witnesses on $(0, 1)$ and $B(0, 1) \subset \mathbb{R}^d$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace PaperLib.PDE

/-! ### Rellich flux vector field and algebraic identities -/

section RellichFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Rellich flux vector field
$R_\alpha(\sigma, g)(x) = (\sigma(x)\|g(x)\|^p)\,\alpha - p \langle \alpha, g(x)\rangle
\sigma(x)\,J_p(g(x))$ associated with direction $\alpha \in E$, conductivity $\sigma$, and
gradient field $g$. -/
def rellichFlux (p : ℝ) (α : E) (σ : E → ℝ) (g : E → E) (x : E) : E :=
  (σ x * ‖g x‖ ^ p) • α - (p * ⟪α, g x⟫_ℝ * σ x) • pLaplaceVec p (g x)

/-- Definitional unfolding of `rellichFlux`. -/
theorem rellichFlux_def (p : ℝ) (α : E) (σ : E → ℝ) (g : E → E) (x : E) :
    rellichFlux p α σ g x =
      (σ x * ‖g x‖ ^ p) • α - (p * ⟪α, g x⟫_ℝ * σ x) • pLaplaceVec p (g x) := by rfl

/-- The Rellich flux vanishes at points where the gradient field vanishes (for `0 < p`). -/
theorem rellichFlux_zero_grad {p : ℝ} (hp : 0 < p) (α : E) (σ : E → ℝ) {g : E → E} {x : E}
    (hg : g x = 0) : rellichFlux p α σ g x = 0 := by
  simp [rellichFlux_def, hg, Real.zero_rpow hp.ne']

/-- Homogeneity of `rellichFlux` in the constant direction vector `α`. -/
@[simp] theorem rellichFlux_smul_alpha (p c : ℝ) (α : E) (σ : E → ℝ) (g : E → E) (x : E) :
    rellichFlux p (c • α) σ g x = c • rellichFlux p α σ g x := by
  simp only [rellichFlux_def, real_inner_smul_left, smul_sub, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Normal component of the Rellich flux against a vector `ν : E`. -/
theorem inner_rellichFlux_normal (p : ℝ) (α ν : E) (σ : E → ℝ) (g : E → E) (x : E) :
    ⟪rellichFlux p α σ g x, ν⟫_ℝ =
      ⟪α, ν⟫_ℝ * σ x * ‖g x‖ ^ p -
        p * ⟪α, g x⟫_ℝ * σ x * ⟪pLaplaceVec p (g x), ν⟫_ℝ := by
  rw [rellichFlux_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

end RellichFlux

/-! ### Pointwise differential Rellich identities on Euclidean space -/

section PointwiseRellich

variable {n : ℕ}

private lemma hasFDerivAt_gradient_of_contDiffAt {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (gradient u)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x)) x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp x ((hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private lemma fderiv_gradient_inner_eq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
  rw [(hasFDerivAt_gradient_of_contDiffAt hu).fderiv]
  simp [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_symm_apply]

private lemma fderiv_inner_const_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (α v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪α, gradient u y⟫_ℝ) x v =
      fderiv ℝ (fderiv ℝ u) x v α := by
  have hg := (hasFDerivAt_gradient_of_contDiffAt hu).differentiableAt
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪α, gradient u y⟫_ℝ)
      ((innerSL ℝ α).comp (fderiv ℝ (gradient u) x)) x := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ α).hasFDerivAt.comp x hg.hasFDerivAt
  rw [hlin.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
    fderiv_gradient_inner_eq hu]

private lemma hasFDerivAt_norm_sq_comp {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖g y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (g x)).comp (fderiv ℝ g x))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖g y‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (g x)).comp (fderiv ℝ g x)) x :=
    (hasStrictFDerivAt_norm_sq (g x)).hasFDerivAt.comp x hg.hasFDerivAt
  convert h1 using 1; ext v
  change (2 : ℝ) * ⟪g x, fderiv ℝ g x v⟫_ℝ = (2 : ℕ) • ⟪g x, fderiv ℝ g x v⟫_ℝ
  simp [nsmul_eq_mul]

private lemma hasFDerivAt_norm_rpow_of_ne_zero {p : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖g y‖ ^ p)
      ((p * ‖g x‖ ^ (p - 2)) • ((innerSL ℝ (g x)).comp (fderiv ℝ g x))) x := by
  have hsq_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hsq_pos.ne')).comp_hasFDerivAt x
    (hasFDerivAt_norm_sq_comp hg)
  have heq : ((fun t : ℝ ↦ t ^ (p / 2)) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖g y‖ ^ 2) =
      fun y ↦ ‖g y‖ ^ p := by
    ext y; simp only [Function.comp_apply]
    rw [← Real.rpow_natCast ‖g y‖ 2, ← Real.rpow_mul (norm_nonneg (g y))]
    congr 1; push_cast; ring
  rw [heq] at hcomp
  have hcoef : (p / 2) * (‖g x‖ ^ 2) ^ (p / 2 - 1) * 2 = p * ‖g x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg (g x))]
    have hexp : (2 : ℕ) * (p / 2 - 1) = p - 2 := by push_cast; ring
    rw [hexp]; ring
  convert hcomp using 1; ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  linear_combination (innerSL ℝ (g x) (fderiv ℝ g x v)) * hcoef.symm

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  have h1 : (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) k =
      ∑ j : Fin n, (v j • EuclideanSpace.single j (1 : ℝ)) k :=
    map_sum (EuclideanSpace.proj k) _ _
  rw [h1]; simp [PiLp.single_apply]

private lemma fderivDivergence_smul_const {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x)
    (α : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • α) x = fderiv ℝ φ x α := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y * α j) x (EuclideanSpace.single j 1) =
        α j * fderiv ℝ φ x (EuclideanSpace.single j 1) := fun j ↦ by
    rw [(hφ.hasFDerivAt.mul_const (α j)).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [PiLp.smul_apply, smul_eq_mul, hterm]
  conv_rhs => rw [euclideanSpace_eq_sum_single α]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

/-- Product rule for `fderivDivergence` on `EuclideanSpace ℝ (Fin n)`:
`div(φ • F)(x) = ⟪F x, ∇φ x⟫ + φ x * div(F)(x)` for differentiable `φ` and `F` at `x`. -/
theorem fderivDivergence_smul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪F x, gradient φ x⟫_ℝ + φ x * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y * F y j) x (EuclideanSpace.single j 1) =
        F x j * fderiv ℝ φ x (EuclideanSpace.single j 1) +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : HasFDerivAt (fun y ↦ F y j) (fderiv ℝ (fun y ↦ F y j) x) x :=
      (qj.hasFDerivAt.comp x hF.hasFDerivAt).differentiableAt.hasFDerivAt
    rw [(hφ.hasFDerivAt.fun_mul hFj).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hinner : fderiv ℝ φ x (F x) = ⟪F x, gradient φ x⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left]
  rw [← hinner]
  conv_rhs => rw [euclideanSpace_eq_sum_single (F x)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

private lemma fderivDivergence_scalar_mul_field {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      fderiv ℝ φ x (F x) + φ x * fderivDivergence F x := by
  rw [fderivDivergence_smul hφ hF, real_inner_comm, inner_gradient_left]

private lemma fderivDivergence_sub
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (qj.hasFDerivAt.comp x hF.hasFDerivAt).differentiableAt
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (qj.hasFDerivAt.comp x hG.hasFDerivAt).differentiableAt
  simp only [PiLp.sub_apply]
  rw [(hFj.hasFDerivAt.fun_sub hGj.hasFDerivAt).fderiv, sub_apply]

/-- For `2 ≤ p`, the `p`-Laplace vector field `ξ ↦ pLaplaceVec p ξ` is globally `C¹` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_pLaplaceVec_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (pLaplaceVec p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show (pLaplaceVec 2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id from
      funext pLaplaceVec_two]
    exact contDiff_id
  · have hcomp_on : ContDiffOn ℝ 1
        (pLaplaceVec p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {0}ᶜ := by
      intro ξ hξ
      have hξ0 : ξ ≠ 0 := hξ
      have hrpow : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ ((p - 2) / 2))
          ξ :=
        (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ0))
      have heq : (pLaplaceVec p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
          fun y ↦ (‖y‖ ^ 2) ^ ((p - 2) / 2) • y := by
        ext y
        rw [pLaplaceVec_def, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
        have hexp : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by push_cast; ring
        rw [hexp]
      rw [heq]
      exact (hrpow.smul contDiffAt_id).contDiffWithinAt
    exact TauCeti.contDiff_of_homogeneous (k := 1) (p := p - 1) hcomp_on (pLaplaceVec_zero p)
      (fun t ht ξ ↦ pLaplaceVec_smul_of_nonneg (one_lt_two.trans hp2) ht.le ξ)
      (by push_cast; linarith)

private lemma contDiffAt_pLaplaceVec_grad_of_ne_zero {p : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hg0 : gradient u x ≠ 0) :
    ContDiffAt ℝ 1 (fun y ↦ pLaplaceVec p (gradient u y)) x := by
  have hg : ContDiffAt ℝ 1 (gradient u) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      (hu.fderiv_right (by norm_num))
  have hrpow : ContDiffAt ℝ 1 (fun y ↦ (‖gradient u y‖ ^ 2) ^ ((p - 2) / 2)) x :=
    ((contDiff_norm_sq ℝ).contDiffAt.comp x hg).rpow_const_of_ne
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0))
  have heq : (fun y ↦ pLaplaceVec p (gradient u y)) =
      fun y ↦ (‖gradient u y‖ ^ 2) ^ ((p - 2) / 2) • gradient u y := by
    ext y
    rw [pLaplaceVec_def, ← Real.rpow_natCast ‖gradient u y‖ 2,
      ← Real.rpow_mul (norm_nonneg (gradient u y))]
    have hexp : ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 := by push_cast; ring
    rw [hexp]
  rw [heq]; exact hrpow.smul hg

private lemma contDiff_rellichFlux_of_ne_zero {p : ℝ} {σ u : EuclideanSpace ℝ (Fin n) → ℝ}
    (α : EuclideanSpace ℝ (Fin n)) (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 2 u)
    (hgrad : ∀ x, gradient u x ≠ 0) :
    ContDiff ℝ 1 (rellichFlux p α σ (gradient u)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have hσx : ContDiffAt ℝ 1 σ x := hσ.contDiffAt
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt
  have hg : ContDiffAt ℝ 1 (gradient u) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      (hux.fderiv_right (by norm_num))
  have hrpow : ContDiffAt ℝ 1 (fun y ↦ ‖gradient u y‖ ^ p) x := by
    have h1 : ContDiffAt ℝ 1 (fun y ↦ (‖gradient u y‖ ^ 2) ^ (p / 2)) x :=
      ((contDiff_norm_sq ℝ).contDiffAt.comp x hg).rpow_const_of_ne
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad x)))
    have heq : (fun y ↦ (‖gradient u y‖ ^ 2) ^ (p / 2)) = fun y ↦ ‖gradient u y‖ ^ p := by
      ext y
      rw [← Real.rpow_natCast ‖gradient u y‖ 2, ← Real.rpow_mul (norm_nonneg (gradient u y))]
      have hexp : ((2 : ℕ) : ℝ) * (p / 2) = p := by push_cast; ring
      rw [hexp]
    rwa [heq] at h1
  exact ((hσx.mul hrpow).smul contDiffAt_const).sub
    (((contDiffAt_const.mul ((innerSL ℝ α).contDiff.contDiffAt.comp x hg)).mul hσx).smul
      (contDiffAt_pLaplaceVec_grad_of_ne_zero hux (hgrad x)))

private lemma contDiff_rellichFlux_of_two_le {p : ℝ} (hp : 2 ≤ p)
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} (α : EuclideanSpace ℝ (Fin n)) (hσ : ContDiff ℝ 1 σ)
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (rellichFlux p α σ (gradient u)) := by
  have hg : ContDiff ℝ 1 (gradient u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (by norm_num))
  have hrpow : ContDiff ℝ 1 (fun y ↦ ‖gradient u y‖ ^ p) :=
    (TauCeti.contDiff_norm_rpow_of_lt (E := EuclideanSpace ℝ (Fin n)) (k := 1)
      (by push_cast; linarith)).comp hg
  have hJp : ContDiff ℝ 1 (fun y ↦ pLaplaceVec p (gradient u y)) :=
    (contDiff_pLaplaceVec_of_two_le hp).comp hg
  exact ((hσ.mul hrpow).smul contDiff_const).sub
    (((contDiff_const.mul ((innerSL ℝ α).contDiff.comp hg)).mul hσ).smul hJp)

/-- **Pointwise differential Rellich identity (nonvanishing gradient).**
For any real exponent $p \in \mathbb{R}$, $\sigma \in C^1$, $u \in C^2$ near $x$ with
$\nabla u(x) \neq 0$, and any direction $\alpha \in \mathbb{R}^n$,
$$\mathrm{div}\,R_\alpha(\sigma, \nabla u)(x)
  = \langle \alpha, \nabla \sigma(x)\rangle \|\nabla u(x)\|^p
    - p \langle \alpha, \nabla u(x)\rangle\,\mathrm{div}(\sigma\,J_p(\nabla u))(x).$$ -/
theorem fderivDivergence_rellichFlux_of_ne_zero (p : ℝ)
    (α : EuclideanSpace ℝ (Fin n)) {σ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hσ : ContDiffAt ℝ 1 σ x) (hu : ContDiffAt ℝ 2 u x)
    (hgrad : gradient u x ≠ 0) :
    fderivDivergence (rellichFlux p α σ (gradient u)) x =
      ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p -
        p * ⟪α, gradient u x⟫_ℝ *
          fderivDivergence (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x := by
  have hσ_diff : DifferentiableAt ℝ σ x := hσ.differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ (gradient u) x :=
    (hasFDerivAt_gradient_of_contDiffAt hu).differentiableAt
  have hrpow := hasFDerivAt_norm_rpow_of_ne_zero (p := p) hg_diff hgrad
  have hJp_diff : DifferentiableAt ℝ (fun y ↦ pLaplaceVec p (gradient u y)) x :=
    (contDiffAt_pLaplaceVec_grad_of_ne_zero hu hgrad).differentiableAt one_ne_zero
  have hF_diff : DifferentiableAt ℝ (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x :=
    hσ_diff.smul hJp_diff
  have hinner_diff : DifferentiableAt ℝ (fun y ↦ ⟪α, gradient u y⟫_ℝ) x :=
    ((innerSL ℝ α).hasFDerivAt.comp x hg_diff.hasFDerivAt).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (fun y ↦ p * ⟪α, gradient u y⟫_ℝ) x :=
    hinner_diff.const_mul p
  have hσrpow_diff : DifferentiableAt ℝ (fun y ↦ σ y * ‖gradient u y‖ ^ p) x :=
    hσ_diff.fun_mul hrpow.differentiableAt
  have hterm1_diff : DifferentiableAt ℝ (fun y ↦ (σ y * ‖gradient u y‖ ^ p) • α) x :=
    hσrpow_diff.smul (differentiableAt_const α)
  have hterm2_diff : DifferentiableAt ℝ
      (fun y ↦ (p * ⟪α, gradient u y⟫_ℝ) • (σ y • pLaplaceVec p (gradient u y))) x :=
    hφ_diff.smul hF_diff
  have hflux_eq : rellichFlux p α σ (gradient u) =
      fun y ↦ (σ y * ‖gradient u y‖ ^ p) • α -
        (p * ⟪α, gradient u y⟫_ℝ) • (σ y • pLaplaceVec p (gradient u y)) := by
    ext y; simp [rellichFlux_def, smul_smul, mul_assoc]
  rw [hflux_eq, fderivDivergence_sub hterm1_diff hterm2_diff,
    fderivDivergence_smul_const hσrpow_diff α,
    fderivDivergence_scalar_mul_field hφ_diff hF_diff]
  have hmul1 : fderiv ℝ (fun y ↦ σ y * ‖gradient u y‖ ^ p) x α =
      fderiv ℝ σ x α * ‖gradient u x‖ ^ p +
        σ x * (p * ‖gradient u x‖ ^ (p - 2) * fderiv ℝ (fderiv ℝ u) x α (gradient u x)) := by
    rw [(hσ_diff.hasFDerivAt.fun_mul hrpow).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
      Pi.add_apply, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm (fderiv ℝ (gradient u) x α) (gradient u x), fderiv_gradient_inner_eq hu]
    ring
  have hmul2 : fderiv ℝ (fun y ↦ p * ⟪α, gradient u y⟫_ℝ) x
        (σ x • pLaplaceVec p (gradient u x)) =
      p * σ x * ‖gradient u x‖ ^ (p - 2) * fderiv ℝ (fderiv ℝ u) x (gradient u x) α := by
    rw [(hinner_diff.hasFDerivAt.const_mul p).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_inner_const_gradient hu, pLaplaceVec_def, smul_smul, map_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmul1, hmul2, hu.isSymmSndFDerivAt (by simp) α (gradient u x),
    show fderiv ℝ σ x α = ⟪α, gradient σ x⟫_ℝ by rw [real_inner_comm, inner_gradient_left]]
  ring

/-- **Pointwise differential Rellich identity for all `2 ≤ p` (unconditional).**
Whenever $2 \le p$, $\sigma \in C^1$, and $u \in C^2$ near $x$, no nonvanishing hypothesis on
$\nabla u(x)$ is needed:
$$\mathrm{div}\,R_\alpha(\sigma, \nabla u)(x)
  = \langle \alpha, \nabla \sigma(x)\rangle \|\nabla u(x)\|^p
    - p \langle \alpha, \nabla u(x)\rangle\,\mathrm{div}(\sigma\,J_p(\nabla u))(x).$$ -/
theorem fderivDivergence_rellichFlux_of_two_le {p : ℝ} (hp : 2 ≤ p)
    (α : EuclideanSpace ℝ (Fin n)) {σ u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hσ : ContDiffAt ℝ 1 σ x) (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (rellichFlux p α σ (gradient u)) x =
      ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p -
        p * ⟪α, gradient u x⟫_ℝ *
          fderivDivergence (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x := by
  by_cases hg0 : gradient u x = 0
  · have hσ_diff : DifferentiableAt ℝ σ x := hσ.differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (gradient u) x :=
      (hasFDerivAt_gradient_of_contDiffAt hu).differentiableAt
    have hrpow0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
      TauCeti.hasFDerivAt_zero_of_norm_rpow_bound (p := p) (C := 1)
        (by simp [Real.zero_rpow (by linarith : p ≠ 0)])
        (fun ξ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) p)])
        (by linarith)
    have hrpow : HasFDerivAt (fun y ↦ ‖gradient u y‖ ^ p)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      simpa [Function.comp_def, ContinuousLinearMap.zero_comp] using
        (hg0 ▸ hrpow0).comp x hg_diff.hasFDerivAt
    have hJp_diff : DifferentiableAt ℝ (fun y ↦ pLaplaceVec p (gradient u y)) x :=
      ((contDiff_pLaplaceVec_of_two_le hp).differentiable one_ne_zero (gradient u x)).comp x hg_diff
    have hF_diff : DifferentiableAt ℝ (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x :=
      hσ_diff.smul hJp_diff
    have hinner_diff : DifferentiableAt ℝ (fun y ↦ ⟪α, gradient u y⟫_ℝ) x :=
      ((innerSL ℝ α).hasFDerivAt.comp x hg_diff.hasFDerivAt).differentiableAt
    have hφ_diff : DifferentiableAt ℝ (fun y ↦ p * ⟪α, gradient u y⟫_ℝ) x :=
      hinner_diff.const_mul p
    have hσrpow_diff : DifferentiableAt ℝ (fun y ↦ σ y * ‖gradient u y‖ ^ p) x :=
      hσ_diff.fun_mul hrpow.differentiableAt
    have hterm1_diff : DifferentiableAt ℝ (fun y ↦ (σ y * ‖gradient u y‖ ^ p) • α) x :=
      hσrpow_diff.smul (differentiableAt_const α)
    have hterm2_diff : DifferentiableAt ℝ
        (fun y ↦ (p * ⟪α, gradient u y⟫_ℝ) • (σ y • pLaplaceVec p (gradient u y))) x :=
      hφ_diff.smul hF_diff
    have hflux_eq : rellichFlux p α σ (gradient u) =
        fun y ↦ (σ y * ‖gradient u y‖ ^ p) • α -
          (p * ⟪α, gradient u y⟫_ℝ) • (σ y • pLaplaceVec p (gradient u y)) := by
      ext y; simp [rellichFlux_def, smul_smul, mul_assoc]
    have hmul1 : fderiv ℝ (fun y ↦ σ y * ‖gradient u y‖ ^ p) x α = 0 := by
      rw [(hσ_diff.hasFDerivAt.fun_mul hrpow).fderiv]
      simp [hg0, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hflux_eq, fderivDivergence_sub hterm1_diff hterm2_diff,
      fderivDivergence_smul_const hσrpow_diff α,
      fderivDivergence_scalar_mul_field hφ_diff hF_diff, hmul1, hg0, pLaplaceVec_zero, smul_zero,
      map_zero, inner_zero_right, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    ring
  · exact fderivDivergence_rellichFlux_of_ne_zero p α hσ hu hg0

/-- **Pointwise differential Rellich identity for the linear conductivity case (`p = 2`).**
Unlike the general $p \neq 2$ formula, no nonvanishing hypothesis on $\nabla u(x)$ is needed:
$$\mathrm{div}\,R_\alpha(\sigma, \nabla u)(x)
  = \langle \alpha, \nabla \sigma(x)\rangle \|\nabla u(x)\|^2
    - 2 \langle \alpha, \nabla u(x)\rangle\,\mathrm{div}(\sigma\,\nabla u)(x).$$ -/
theorem fderivDivergence_rellichFlux_two (α : EuclideanSpace ℝ (Fin n))
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hσ : ContDiffAt ℝ 1 σ x) (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (rellichFlux 2 α σ (gradient u)) x =
      ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ (2 : ℝ) -
        2 * ⟪α, gradient u x⟫_ℝ *
          fderivDivergence (fun y ↦ σ y • pLaplaceVec 2 (gradient u y)) x :=
  fderivDivergence_rellichFlux_of_two_le le_rfl α hσ hu

end PointwiseRellich

/-! ### Integral Rellich identities on divergence domains -/

section IntegralRellich

variable {n : ℕ}

/-- **Abstract integral Rellich identity from a divergence theorem hypothesis.**
Whenever a domain $\Omega$ with boundary set $B$, measures $\mu, \mu_B$, and outward normal
$\nu$ satisfies the divergence identity for `rellichFlux p α σ (gradient u)`, and $u$ solves the
weighted $p$-conductivity equation on $\Omega$, the bulk Rellich integral equals the difference of
the two boundary Rellich integrals. -/
theorem integral_rellich_of_divergence_eq {p : ℝ} (α : EuclideanSpace ℝ (Fin n))
    {Ω B : Set (EuclideanSpace ℝ (Fin n))} {μ μB : Measure (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiv : ∫ x in Ω, fderivDivergence (rellichFlux p α σ (gradient u)) x ∂μ =
      ∫ x in B, ⟪rellichFlux p α σ (gradient u) x, ν x⟫_ℝ ∂μB)
    (hpt : ∀ᵐ x ∂(μ.restrict Ω),
      fderivDivergence (rellichFlux p α σ (gradient u)) x =
        ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p)
    (hb1 : IntegrableOn (fun x ↦ ⟪α, ν x⟫_ℝ * σ x * ‖gradient u x‖ ^ p) B μB)
    (hb2 : IntegrableOn
      (fun x ↦ ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), ν x⟫_ℝ) B μB) :
    ∫ x in Ω, ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p ∂μ =
      (∫ x in B, ⟪α, ν x⟫_ℝ * σ x * ‖gradient u x‖ ^ p ∂μB) -
        p * ∫ x in B,
          ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), ν x⟫_ℝ ∂μB := by
  rw [← integral_congr_ae hpt, hdiv]
  have hnorm : (fun x ↦ ⟪rellichFlux p α σ (gradient u) x, ν x⟫_ℝ) =
      fun x ↦ ⟪α, ν x⟫_ℝ * σ x * ‖gradient u x‖ ^ p -
        p * (⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), ν x⟫_ℝ) := by
    ext x; rw [inner_rellichFlux_normal]; ring
  rw [hnorm, integral_sub hb1 (hb2.const_mul p), integral_const_mul]

private lemma continuous_gradient_of_contDiff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (gradient u) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))).continuous

private lemma integrableOn_rellich_boundary_terms {p : ℝ} (α : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 2 u)
    (hnorm_cont : Continuous (fun x ↦ ‖gradient u x‖ ^ p))
    (hJp_cont : Continuous (fun x ↦ pLaplaceVec p (gradient u x)))
    (hΩ_bdd : IsBounded Ω) :
    IntegrableOn (fun x ↦ ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ p)
        (frontier Ω) D.boundaryMeasure ∧
      IntegrableOn
        (fun x ↦ ⟪α, gradient u x⟫_ℝ * σ x *
          ⟪pLaplaceVec p (gradient u x), D.outwardNormal x⟫_ℝ)
        (frontier Ω) D.boundaryMeasure := by
  obtain ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  have hg_cont : Continuous (gradient u) := continuous_gradient_of_contDiff hu
  have hfr_cpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  obtain ⟨C1, hC1⟩ := hfr_cpt.exists_bound_of_continuousOn
    (hσ.continuous.mul hnorm_cont).continuousOn
  obtain ⟨C2, hC2⟩ := hfr_cpt.exists_bound_of_continuousOn
    (((continuous_const.inner (𝕜 := ℝ) hg_cont).mul hσ.continuous).mul hJp_cont.norm).continuousOn
  have hmeas1 : Measurable fun x ↦ ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ p :=
    (((continuous_const.inner (𝕜 := ℝ) continuous_id).measurable.comp hmeas_ν).mul
      hσ.continuous.measurable).mul hnorm_cont.measurable
  have hmeas2 : Measurable fun x ↦
      ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), D.outwardNormal x⟫_ℝ :=
    (((continuous_const.inner (𝕜 := ℝ) hg_cont).measurable.mul hσ.continuous.measurable).mul
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hJp_cont.measurable.prodMk hmeas_ν)))
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const (‖α‖ * C1)) hmeas1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have h1 : ‖⟪α, D.outwardNormal x⟫_ℝ‖ ≤ ‖α‖ := by
      simpa [Real.norm_eq_abs, hunit_ν x hx] using abs_real_inner_le_norm α (D.outwardNormal x)
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h1 (hC1 x hx) (norm_nonneg _) (norm_nonneg _)
  · refine Integrable.mono' (integrable_const C2) hmeas2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have h1 : ‖⟪pLaplaceVec p (gradient u x), D.outwardNormal x⟫_ℝ‖ ≤
        ‖pLaplaceVec p (gradient u x)‖ := by
      simpa [Real.norm_eq_abs, hunit_ν x hx] using
        abs_real_inner_le_norm (pLaplaceVec p (gradient u x)) (D.outwardNormal x)
    have h2 : ‖⟪α, gradient u x⟫_ℝ * σ x‖ * ‖pLaplaceVec p (gradient u x)‖ ≤ C2 := by
      simpa [norm_mul] using hC2 x hx
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h2

/-- **Integral Rellich identity on a Gauss--Green boundary domain (`1 < p`, `∇u ≠ 0`).**
For a bounded `IsGaussGreenBoundaryDomain Ω D` with measurable `Ω`, conductivity `σ ∈ C¹`, and
$C^2$ $p$-conductivity solution $u$ having nonvanishing gradient,
$$\int_\Omega \langle \alpha, \nabla \sigma \rangle \|\nabla u\|^p
  = \int_{\partial\Omega} \langle \alpha, \nu \rangle \sigma \|\nabla u\|^p \, dS
    - p \int_{\partial\Omega} \langle \alpha, \nabla u \rangle \sigma
      \langle J_p(\nabla u), \nu \rangle \, dS.$$ -/
theorem integral_rellich_of_isGaussGreenBoundaryDomain {p : ℝ} (hp : 1 < p)
    (α : EuclideanSpace ℝ (Fin n)) {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 2 u)
    (hgrad : ∀ x, gradient u x ≠ 0)
    (hsol : ∀ x ∈ Ω, fderivDivergence (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x = 0) :
    ∫ x in Ω, ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p =
      (∫ x in frontier Ω, ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ p
          ∂D.boundaryMeasure) -
        p * ∫ x in frontier Ω,
          ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), D.outwardNormal x⟫_ℝ
            ∂D.boundaryMeasure := by
  have hdiv := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2
    (rellichFlux p α σ (gradient u)) (contDiff_rellichFlux_of_ne_zero α hσ hu hgrad)).2.2
  have hg_cont : Continuous (gradient u) := continuous_gradient_of_contDiff hu
  obtain ⟨hb1, hb2⟩ := integrableOn_rellich_boundary_terms α hD hσ hu
    (hg_cont.norm.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le)
    ((continuous_pLaplaceVec hp).comp hg_cont) hΩ_bdd
  refine integral_rellich_of_divergence_eq α hdiv ?_ hb1 hb2
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  rw [fderivDivergence_rellichFlux_of_ne_zero p α hσ.contDiffAt hu.contDiffAt (hgrad x),
    hsol x hx, mul_zero, sub_zero]

/-- **Integral Rellich identity on a Gauss--Green boundary domain for all `2 ≤ p`.**
No nonvanishing hypothesis on $\nabla u$ is required whenever $2 \le p$. -/
theorem integral_rellich_of_isGaussGreenBoundaryDomain_of_two_le {p : ℝ} (hp : 2 ≤ p)
    (α : EuclideanSpace ℝ (Fin n)) {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x ∈ Ω, fderivDivergence (fun y ↦ σ y • pLaplaceVec p (gradient u y)) x = 0) :
    ∫ x in Ω, ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ p =
      (∫ x in frontier Ω, ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ p
          ∂D.boundaryMeasure) -
        p * ∫ x in frontier Ω,
          ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec p (gradient u x), D.outwardNormal x⟫_ℝ
            ∂D.boundaryMeasure := by
  have hp1 : 1 < p := one_lt_two.trans_le hp
  have hdiv := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2
    (rellichFlux p α σ (gradient u)) (contDiff_rellichFlux_of_two_le hp α hσ hu)).2.2
  have hg_cont : Continuous (gradient u) := continuous_gradient_of_contDiff hu
  obtain ⟨hb1, hb2⟩ := integrableOn_rellich_boundary_terms α hD hσ hu
    (hg_cont.norm.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp1).le)
    ((continuous_pLaplaceVec hp1).comp hg_cont) hΩ_bdd
  refine integral_rellich_of_divergence_eq α hdiv ?_ hb1 hb2
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  rw [fderivDivergence_rellichFlux_of_two_le hp α hσ.contDiffAt hu.contDiffAt,
    hsol x hx, mul_zero, sub_zero]

/-- **Integral Rellich identity on a Gauss--Green boundary domain for `p = 2`.**
No nonvanishing hypothesis on $\nabla u$ is required in the linear conductivity case `p = 2`. -/
theorem integral_rellich_two_of_isGaussGreenBoundaryDomain (α : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    {σ u : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x ∈ Ω, fderivDivergence (fun y ↦ σ y • pLaplaceVec 2 (gradient u y)) x = 0) :
    ∫ x in Ω, ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ (2 : ℝ) =
      (∫ x in frontier Ω, ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ (2 : ℝ)
          ∂D.boundaryMeasure) -
        2 * ∫ x in frontier Ω,
          ⟪α, gradient u x⟫_ℝ * σ x * ⟪pLaplaceVec 2 (gradient u x), D.outwardNormal x⟫_ℝ
            ∂D.boundaryMeasure :=
  integral_rellich_of_isGaussGreenBoundaryDomain_of_two_le le_rfl α hD hΩ_meas hΩ_bdd hσ hu hsol

end IntegralRellich

/-! ### Injectivity of the nonlinear normal flux map -/

section NormalFluxInjectivity

/-- Scalar nonlinear normal-flux map `s ↦ s_σ * (a^2 + s^2) ^ ((p - 2) / 2) * s`. -/
def normalFluxMap (p s_σ a s : ℝ) : ℝ := s_σ * (a ^ 2 + s ^ 2) ^ ((p - 2) / 2) * s

/-- Definitional unfolding of `normalFluxMap`. -/
theorem normalFluxMap_def (p s_σ a s : ℝ) :
    normalFluxMap p s_σ a s = s_σ * (a ^ 2 + s ^ 2) ^ ((p - 2) / 2) * s := by rfl

@[simp, grind =]
theorem normalFluxMap_apply (p s_σ a s : ℝ) :
    normalFluxMap p s_σ a s = s_σ * (a ^ 2 + s ^ 2) ^ ((p - 2) / 2) * s := by rfl

/-- Strict monotonicity of `s ↦ normalFluxMap p s_σ a s` on `ℝ` whenever `1 < p` and `0 < s_σ`. -/
theorem strictMono_normalFluxMap {p s_σ : ℝ} (hp : 1 < p) (hs_σ : 0 < s_σ) (a : ℝ) :
    StrictMono (normalFluxMap p s_σ a) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply]
  let ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ a • e₀ + s • e₁
  have hrep : ∀ s : ℝ, normalFluxMap p s_σ a s = s_σ * ⟪pLaplaceVec p (ξ s), e₁⟫_ℝ := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [ξ, pLaplaceVec_def, real_inner_smul_left, horth]
    · have hnorm_sq : ‖ξ s‖ ^ 2 = a ^ 2 + s ^ 2 := by
        dsimp only [ξ]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₀, he₁, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, horth]
        ring
      have hrpow : ‖ξ s‖ ^ (p - 2) = (a ^ 2 + s ^ 2) ^ ((p - 2) / 2) := by
        rw [← hnorm_sq, ← Real.rpow_natCast ‖ξ s‖ 2, ← Real.rpow_mul (norm_nonneg (ξ s))]
        congr 1; push_cast; ring
      have he₁_self : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      rw [normalFluxMap_def, pLaplaceVec_def, real_inner_smul_left, hrpow]
      dsimp only [ξ]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, he₁_self]; ring
  intro s₁ s₂ hlt
  rw [hrep s₁, hrep s₂]
  refine mul_lt_mul_of_pos_left ?_ hs_σ
  have hdiff : ξ s₂ - ξ s₁ = (s₂ - s₁) • e₁ := by dsimp only [ξ]; rw [sub_smul]; abel
  have hne : ξ s₂ ≠ ξ s₁ := fun heq ↦ by
    have h0 : ‖(s₂ - s₁) • e₁‖ = 0 := by rw [← hdiff, heq, sub_self, norm_zero]
    rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_eq_zero] at h0; linarith
  have hpos_mono := inner_pLaplaceVec_sub_pos_of_ne hp hne
  rw [hdiff, real_inner_smul_right, inner_sub_left] at hpos_mono
  linarith [pos_of_mul_pos_right hpos_mono (sub_pos.mpr hlt).le]

/-- Full boundary gradient recovery from matching tangential components and nonlinear normal flux
(`1 < p`) in any real inner product space. -/
theorem eq_of_tangential_and_pLaplace_normal_flux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p) {ν ξ₁ ξ₂ : E}
    (htan : ξ₁ - ⟪ξ₁, ν⟫_ℝ • ν = ξ₂ - ⟪ξ₂, ν⟫_ℝ • ν)
    (hflux : ⟪pLaplaceVec p ξ₁, ν⟫_ℝ = ⟪pLaplaceVec p ξ₂, ν⟫_ℝ) :
    ξ₁ = ξ₂ := by
  have hdiff : ξ₁ - ξ₂ = (⟪ξ₁, ν⟫_ℝ - ⟪ξ₂, ν⟫_ℝ) • ν := by
    rw [sub_smul]
    calc ξ₁ - ξ₂
        = (ξ₁ - ⟪ξ₁, ν⟫_ℝ • ν) - (ξ₂ - ⟪ξ₂, ν⟫_ℝ • ν) +
            (⟪ξ₁, ν⟫_ℝ • ν - ⟪ξ₂, ν⟫_ℝ • ν) := by abel
      _ = ⟪ξ₁, ν⟫_ℝ • ν - ⟪ξ₂, ν⟫_ℝ • ν := by rw [htan, sub_self, zero_add]
  have hinner_zero : ⟪pLaplaceVec p ξ₁ - pLaplaceVec p ξ₂, ξ₁ - ξ₂⟫_ℝ = 0 := by
    rw [hdiff, real_inner_smul_right, inner_sub_left, hflux, sub_self, mul_zero]
  exact (inner_pLaplaceVec_sub_eq_zero_iff hp).mp hinner_zero

end NormalFluxInjectivity

/-! ### Boundary approximate identities and Salo--Zhong / Brander determination -/

section BoundaryApproximateIdentity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A sequence of nonnegative integrable weights `w : ℕ → X → ℝ` forms a boundary approximate
identity for `(μ, x₀)` if its total mass converges to `1` while the mass outside every
neighborhood of `x₀` vanishes as `n → ∞`. -/
def IsBoundaryApproximateIdentity (μ : Measure X) (x₀ : X) (w : ℕ → X → ℝ) : Prop :=
  (∀ n, ∀ᵐ x ∂μ, 0 ≤ w n x) ∧
  (∀ n, Integrable (w n) μ) ∧
  Tendsto (fun n ↦ ∫ x, w n x ∂μ) atTop (𝓝 1) ∧
  ∀ U ∈ 𝓝 x₀, Tendsto (fun n ↦ ∫ x in Uᶜ, w n x ∂μ) atTop (𝓝 0)

/-- Definitional unfolding of `IsBoundaryApproximateIdentity`. -/
theorem isBoundaryApproximateIdentity_def (μ : Measure X) (x₀ : X) (w : ℕ → X → ℝ) :
    IsBoundaryApproximateIdentity μ x₀ w =
      ((∀ n, ∀ᵐ x ∂μ, 0 ≤ w n x) ∧
       (∀ n, Integrable (w n) μ) ∧
       Tendsto (fun n ↦ ∫ x, w n x ∂μ) atTop (𝓝 1) ∧
       ∀ U ∈ 𝓝 x₀, Tendsto (fun n ↦ ∫ x in Uᶜ, w n x ∂μ) atTop (𝓝 0)) := by rfl

/-- Characterization of `IsBoundaryApproximateIdentity`. -/
@[grind =] theorem isBoundaryApproximateIdentity_iff {μ : Measure X} {x₀ : X}
    {w : ℕ → X → ℝ} :
    IsBoundaryApproximateIdentity μ x₀ w ↔
      (∀ n, ∀ᵐ x ∂μ, 0 ≤ w n x) ∧
      (∀ n, Integrable (w n) μ) ∧
      Tendsto (fun n ↦ ∫ x, w n x ∂μ) atTop (𝓝 1) ∧
      ∀ U ∈ 𝓝 x₀, Tendsto (fun n ↦ ∫ x in Uᶜ, w n x ∂μ) atTop (𝓝 0) := by rfl

/-- **Boundary approximate identity limit extraction.**
If `w` is a boundary approximate identity at `x₀` for `μ` and `g : X → ℝ` is `μ`-a.e. strongly
measurable, essentially bounded, and continuous at `x₀`, then
`∫ x, g x * w n x ∂μ → g x₀` as `n → ∞`. -/
theorem tendsto_integral_mul_of_isBoundaryApproximateIdentity [OpensMeasurableSpace X]
    {μ : Measure X} {x₀ : X} {w : ℕ → X → ℝ}
    (hw : IsBoundaryApproximateIdentity μ x₀ w) {g : X → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∃ M, ∀ᵐ x ∂μ, |g x| ≤ M)
    (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun n ↦ ∫ x, g x * w n x ∂μ) atTop (𝓝 (g x₀)) := by
  rcases hw with ⟨hw_nonneg, hw_int, hw_mass, hw_tail⟩
  obtain ⟨M, hM⟩ := hg_bdd
  set B := max M |g x₀| + |g x₀|
  have hB_nonneg : 0 ≤ B := add_nonneg (le_trans (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
  have hB_bound : ∀ᵐ x ∂μ, |g x - g x₀| ≤ B :=
    hM.mono fun x hx ↦ (abs_sub (g x) (g x₀)).trans (by linarith [le_max_left M |g x₀|])
  have hgw_int : ∀ n, Integrable (fun x ↦ g x * w n x) μ := fun n ↦ by
    refine Integrable.mono' ((hw_int n).norm.const_mul (max M 0))
      (hg_meas.mul (hw_int n).aestronglyMeasurable) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (abs_nonneg _)
  have hdiff_int : ∀ n, Integrable (fun x ↦ (g x - g x₀) * w n x) μ := fun n ↦ by
    have heq : (fun x ↦ (g x - g x₀) * w n x) = fun x ↦ g x * w n x - g x₀ * w n x := by
      ext x; ring
    rw [heq]; exact (hgw_int n).sub ((hw_int n).const_mul (g x₀))
  have hdiff_zero : Tendsto (fun n ↦ ∫ x, (g x - g x₀) * w n x ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨U, hU_sub, hU_open, hx₀U⟩ :=
      mem_nhds_iff.mp (hg_cont.preimage_mem_nhds (Metric.ball_mem_nhds (g x₀) hε3))
    have hmass_ev : ∀ᶠ n in atTop, ∫ x, w n x ∂μ < 2 :=
      hw_mass.eventually (gt_mem_nhds one_lt_two)
    have htail_ev : ∀ᶠ n in atTop, ∫ x in Uᶜ, w n x ∂μ < ε / (3 * (B + 1)) :=
      (hw_tail U (hU_open.mem_nhds hx₀U)).eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hmass_ev.and htail_ev)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hmass_n, htail_n⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, ← integral_add_compl hU_open.measurableSet (hdiff_int n)]
    have hpart1 : |∫ x in U, (g x - g x₀) * w n x ∂μ| ≤ (ε / 3) * ∫ x, w n x ∂μ := by
      have h1 : |∫ x in U, (g x - g x₀) * w n x ∂μ| ≤ ∫ x in U, |(g x - g x₀) * w n x| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ (g x - g x₀) * w n x)
      have h2 : ∫ x in U, |(g x - g x₀) * w n x| ∂μ ≤ ∫ x in U, (ε / 3) * w n x ∂μ := by
        refine integral_mono_ae ((hdiff_int n).integrableOn.abs)
          ((hw_int n).integrableOn.const_mul (ε / 3)) ?_
        filter_upwards [ae_restrict_mem hU_open.measurableSet, ae_restrict_of_ae (hw_nonneg n)]
          with x hx hw0
        have hgx : |g x - g x₀| < ε / 3 := by
          simpa [Metric.mem_ball, Real.dist_eq] using hU_sub hx
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_right hgx.le hw0
      calc |∫ x in U, (g x - g x₀) * w n x ∂μ|
          ≤ (ε / 3) * ∫ x in U, w n x ∂μ := (h1.trans h2).trans_eq (integral_const_mul _ _)
        _ ≤ (ε / 3) * ∫ x, w n x ∂μ :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral (hw_int n) (hw_nonneg n)) hε3.le
    have hpart2 : |∫ x in Uᶜ, (g x - g x₀) * w n x ∂μ| ≤ B * ∫ x in Uᶜ, w n x ∂μ := by
      have h1 : |∫ x in Uᶜ, (g x - g x₀) * w n x ∂μ| ≤
          ∫ x in Uᶜ, |(g x - g x₀) * w n x| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ (g x - g x₀) * w n x)
      have h2 : ∫ x in Uᶜ, |(g x - g x₀) * w n x| ∂μ ≤ ∫ x in Uᶜ, B * w n x ∂μ := by
        refine integral_mono_ae ((hdiff_int n).integrableOn.abs)
          ((hw_int n).integrableOn.const_mul B) ?_
        filter_upwards [ae_restrict_of_ae hB_bound, ae_restrict_of_ae (hw_nonneg n)] with x hx hw0
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_right hx hw0
      exact (h1.trans h2).trans_eq (integral_const_mul _ _)
    have hB_lt : B * ∫ x in Uᶜ, w n x ∂μ < ε / 3 := by
      have hstep : B * ∫ x in Uᶜ, w n x ∂μ ≤ B * (ε / (3 * (B + 1))) :=
        mul_le_mul_of_nonneg_left htail_n.le hB_nonneg
      have hstrict : B * (ε / (3 * (B + 1))) < ε / 3 := by
        have hB1 : 0 < B + 1 := by linarith
        rw [show B * (ε / (3 * (B + 1))) = (B / (B + 1)) * (ε / 3) by field_simp]
        have hlt1 : B / (B + 1) < 1 := (div_lt_one hB1).mpr (by linarith)
        nlinarith
      exact hstep.trans_lt hstrict
    exact (abs_add_le _ _).trans_lt (by nlinarith)
  have hshift : (fun n ↦ ∫ x, g x * w n x ∂μ) =
      fun n ↦ (∫ x, (g x - g x₀) * w n x ∂μ) + g x₀ * ∫ x, w n x ∂μ := by
    ext n
    have heq : (fun x ↦ g x * w n x) = fun x ↦ (g x - g x₀) * w n x + g x₀ * w n x := by
      ext x; ring
    rw [heq, integral_add (hdiff_int n) ((hw_int n).const_mul (g x₀)), integral_const_mul]
  rw [hshift]
  simpa using hdiff_zero.add (hw_mass.const_mul (g x₀))

/-- **Salo--Zhong boundary conductivity determination.**
If two conductivities `σ₁, σ₂` are measurable, essentially bounded, and continuous at `x₀`, and
their weighted energy integrals against a boundary approximate identity `w` at `x₀` agree along the
sequence, then `σ₁ x₀ = σ₂ x₀`. -/
theorem eq_of_isBoundaryApproximateIdentity_energy_eq [OpensMeasurableSpace X]
    {μ : Measure X} {x₀ : X} {w : ℕ → X → ℝ}
    (hw : IsBoundaryApproximateIdentity μ x₀ w) {σ₁ σ₂ : X → ℝ}
    (hσ₁_meas : AEStronglyMeasurable σ₁ μ) (hσ₁_bdd : ∃ M, ∀ᵐ x ∂μ, |σ₁ x| ≤ M)
    (hσ₁_cont : ContinuousAt σ₁ x₀)
    (hσ₂_meas : AEStronglyMeasurable σ₂ μ) (hσ₂_bdd : ∃ M, ∀ᵐ x ∂μ, |σ₂ x| ≤ M)
    (hσ₂_cont : ContinuousAt σ₂ x₀)
    (heq : ∀ n, ∫ x, σ₁ x * w n x ∂μ = ∫ x, σ₂ x * w n x ∂μ) :
    σ₁ x₀ = σ₂ x₀ := by
  have h1 := tendsto_integral_mul_of_isBoundaryApproximateIdentity hw hσ₁_meas hσ₁_bdd hσ₁_cont
  have h2 := tendsto_integral_mul_of_isBoundaryApproximateIdentity hw hσ₂_meas hσ₂_bdd hσ₂_cont
  exact tendsto_nhds_unique h1 (by simpa only [heq] using h2)

/-- **Brander boundary gradient determination from Rellich limits.**
If `w` is a boundary approximate identity at `x₀ ∈ ℝⁿ` for `μ` and two conductivities `σ₁, σ₂`
have measurable, essentially bounded gradients that are continuous at `x₀` and produce identical
directional Rellich bulk integrals `∫ ⟪α, ∇σᵢ⟫ w_k ∂μ` for every direction `α`, then
`gradient σ₁ x₀ = gradient σ₂ x₀`. -/
theorem gradient_eq_of_isBoundaryApproximateIdentity_rellich {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsBoundaryApproximateIdentity μ x₀ w) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : AEStronglyMeasurable (gradient σ₁) μ)
    (hσ₁_bdd : ∃ M, ∀ᵐ x ∂μ, ‖gradient σ₁ x‖ ≤ M)
    (hσ₁_cont : ContinuousAt (gradient σ₁) x₀)
    (hσ₂_meas : AEStronglyMeasurable (gradient σ₂) μ)
    (hσ₂_bdd : ∃ M, ∀ᵐ x ∂μ, ‖gradient σ₂ x‖ ≤ M)
    (hσ₂_cont : ContinuousAt (gradient σ₂) x₀)
    (hrellich : ∀ α : EuclideanSpace ℝ (Fin n), ∀ k : ℕ,
      ∫ x, ⟪α, gradient σ₁ x⟫_ℝ * w k x ∂μ = ∫ x, ⟪α, gradient σ₂ x⟫_ℝ * w k x ∂μ) :
    gradient σ₁ x₀ = gradient σ₂ x₀ := by
  obtain ⟨M₁, hM₁⟩ := hσ₁_bdd
  obtain ⟨M₂, hM₂⟩ := hσ₂_bdd
  refine ext_inner_left ℝ fun α ↦ eq_of_isBoundaryApproximateIdentity_energy_eq hw
    ((innerSL ℝ α).continuous.comp_aestronglyMeasurable hσ₁_meas)
    ⟨‖α‖ * M₁, hM₁.mono fun x hx ↦
      (abs_real_inner_le_norm α (gradient σ₁ x)).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg α))⟩
    (((innerSL ℝ α).continuous.continuousAt).comp hσ₁_cont)
    ((innerSL ℝ α).continuous.comp_aestronglyMeasurable hσ₂_meas)
    ⟨‖α‖ * M₂, hM₂.mono fun x hx ↦
      (abs_real_inner_le_norm α (gradient σ₂ x)).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg α))⟩
    (((innerSL ℝ α).continuous.continuousAt).comp hσ₂_cont) (hrellich α)

end BoundaryApproximateIdentity

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- **Negative witness:** the identically zero weight sequence is never a boundary approximate
identity for any measure `μ` and point `x₀`. -/
theorem not_isBoundaryApproximateIdentity_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (x₀ : X) :
    ¬ IsBoundaryApproximateIdentity μ x₀ (fun _ _ ↦ 0) := by
  rintro ⟨_, _, hmass, _⟩
  simp only [integral_zero] at hmass
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hmass)

private lemma integral_Ioo_one_sub_pow (k : ℕ) {a : ℝ} (ha : a ≤ 1) :
    ∫ x in Ioo a 1, ((k : ℝ) + 1) * (1 - x) ^ k = (1 - a) ^ (k + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha]
  have hderiv : ∀ x ∈ uIcc a 1,
      HasDerivAt (fun y : ℝ ↦ -((1 - y) ^ (k + 1))) (((k : ℝ) + 1) * (1 - x) ^ k) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    convert (h1.pow (k + 1)).neg using 1; push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) * (1 - x) ^ k) volume a 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable a 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

/-- **One-dimensional positive witness:** the boundary-layer power weights
$w_k(x) = (k + 1)(1 - x)^k$ form a boundary approximate identity on $(0, 1)$ at the boundary
point $x_0 = 0$. -/
theorem isBoundaryApproximateIdentity_Ioo_zero :
    IsBoundaryApproximateIdentity (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ)
      (fun k x ↦ ((k : ℝ) + 1) * (1 - x) ^ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith [hx.2]) k)
  · intro k
    exact ((continuous_const.mul
      ((continuous_const.sub continuous_id).pow k)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  · simp_rw [show ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, ((k : ℝ) + 1) * (1 - x) ^ k = 1 from
      fun k ↦ by simpa using integral_Ioo_one_sub_pow k zero_le_one]
    exact tendsto_const_nhds
  · intro U hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    set ε := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have htail_le : ∀ k : ℕ,
        ∫ x in Uᶜ, ((k : ℝ) + 1) * (1 - x) ^ k ∂(volume.restrict (Ioo (0 : ℝ) 1)) ≤
          (1 - ε) ^ (k + 1) := fun k ↦ by
      have hsub' : Uᶜ ∩ Ioo (0 : ℝ) 1 ⊆ Ioo ε 1 := by
        intro x ⟨hx_compl, hx_Ioo⟩
        refine ⟨?_, hx_Ioo.2⟩
        by_contra hle; push Not at hle
        apply hx_compl; apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_Ioo.1]
        exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      have hint_Ioo : IntegrableOn (fun x : ℝ ↦ ((k : ℝ) + 1) * (1 - x) ^ k) (Ioo (0 : ℝ) 1) :=
        ((continuous_const.mul
          ((continuous_const.sub continuous_id).pow k)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hnonneg' : ∀ᵐ x ∂(volume.restrict (Ioo ε 1)),
          0 ≤ ((k : ℝ) + 1) * (1 - x) ^ k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact mul_nonneg (by positivity) (pow_nonneg (by linarith [hx.2]) k)
      rw [Measure.restrict_restrict' measurableSet_Ioo]
      exact (setIntegral_mono_set (hint_Ioo.mono_set (Ioo_subset_Ioo hε_pos.le le_rfl)) hnonneg'
        (Eventually.of_forall hsub')).trans_eq (integral_Ioo_one_sub_pow k hε_lt1.le)
    have hnonneg : ∀ k : ℕ,
        0 ≤ ∫ x in Uᶜ, ((k : ℝ) + 1) * (1 - x) ^ k ∂(volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦ by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioo)] with x hx
      exact mul_nonneg (by positivity) (pow_nonneg (by linarith [hx.2]) k)
    exact squeeze_zero hnonneg htail_le
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
        (tendsto_add_atTop_nat 1))

/-- **Multi-dimensional positive witness (`d ≥ 1`):** normalized indicator weights on shrinking
interior balls $B((1 - r_k) x_0, r_k) \subset B(0, 1) \subset \mathbb{R}^d$ (with
$r_k = 1 / (k + 2)$) form a boundary approximate identity on the unit ball $B(0, 1)$ at any unit
boundary point $x_0 \in \partial B(0, 1)$. -/
theorem isBoundaryApproximateIdentity_euclideanBall_unit {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1) :
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ ball ((1 - r k) • x₀) (r k)
    IsBoundaryApproximateIdentity (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) x₀
      (fun k x ↦ (volume (B k)).toReal⁻¹ * (B k).indicator (fun _ ↦ (1 : ℝ)) x) := by
  intro r B
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_lt1 : ∀ k, r k < 1 := fun k ↦ by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  have hB_sub : ∀ k, B k ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun k x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖x‖ = ‖(x - (1 - r k) • x₀) + (1 - r k) • x₀‖ := by abel_nf
      _ ≤ ‖x - (1 - r k) • x₀‖ + ‖(1 - r k) • x₀‖ := norm_add_le _ _
      _ < r k + (1 - r k) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [hr_lt1 k]), hx₀, mul_one]; linarith
      _ = 1 := by ring
  have hB_toReal_pos : ∀ k, 0 < (volume (B k)).toReal := fun k ↦
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (hr_pos k)).ne'
      MeasureTheory.measure_ball_lt_top.ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun k ↦ ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr (hB_toReal_pos k).le)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  · intro k
    refine ((integrable_indicator_iff measurableSet_ball).mpr ?_).const_mul _
    rw [IntegrableOn, Measure.restrict_restrict_of_subset (hB_sub k)]
    exact integrableOn_const MeasureTheory.measure_ball_lt_top.ne
  · simp_rw [show ∀ k,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (volume (B k)).toReal⁻¹ * (B k).indicator (fun _ ↦ (1 : ℝ)) x = 1 from fun k ↦ by
      rw [integral_const_mul, integral_indicator measurableSet_ball,
        Measure.restrict_restrict_of_subset (hB_sub k), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, inv_mul_cancel₀ (hB_toReal_pos k).ne']]
    exact tendsto_const_nhds
  · intro U hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hr_zero : Tendsto r atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ ?_
      dsimp [r, Function.comp_apply]; push_cast; ring_nf
    have hev : ∀ᶠ k in atTop,
        ∫ x in Uᶜ,
          (volume (B k)).toReal⁻¹ * (B k).indicator (fun _ ↦ (1 : ℝ)) x
            ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) = 0 := by
      filter_upwards [hr_zero.eventually (gt_mem_nhds (half_pos hδ_pos))] with k hk
      have hdisj : Disjoint (B k) Uᶜ := by
        rw [Set.disjoint_compl_right_iff_subset]; intro x hx
        apply hball; rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        calc ‖x - x₀‖ = ‖(x - (1 - r k) • x₀) - r k • x₀‖ := by
              congr 1; rw [sub_smul, one_smul]; abel
          _ ≤ ‖x - (1 - r k) • x₀‖ + ‖r k • x₀‖ := norm_sub_le _ _
          _ < r k + r k := by
              rw [norm_smul, Real.norm_of_nonneg (hr_pos k).le, hx₀, mul_one]; linarith
          _ < δ := by linarith
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      simp [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hx)]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Concrete Rellich witness on the unit 3-ball:** for `ballGaussGreenBundle3 0 1`, `p = 2`,
constant conductivity `σ ≡ 1`, and linear harmonic function `u(x) = ⟪e₀, x⟫`, the integral
Rellich identity holds non-vacuously. -/
private theorem integral_rellich_ball3_linear_witness (α : EuclideanSpace ℝ (Fin 3)) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ
    let D := ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪α, gradient σ x⟫_ℝ * ‖gradient u x‖ ^ (2 : ℝ)) =
      (∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
          ⟪α, D.outwardNormal x⟫_ℝ * σ x * ‖gradient u x‖ ^ (2 : ℝ) ∂D.boundaryMeasure) -
        2 * ∫ x in frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
          ⟪α, gradient u x⟫_ℝ * σ x *
            ⟪pLaplaceVec 2 (gradient u x), D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  intro e₀ σ u D
  have hgrad_u : ∀ x, gradient u x = e₀ := fun x ↦ by
    have hhas : HasGradientAt u e₀ x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) e₀).hasFDerivAt
    exact hhas.gradient
  have hsol : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      fderivDivergence (fun y ↦ σ y • pLaplaceVec 2 (gradient u y)) x = 0 := fun x _ ↦ by
    have hconst : (fun y ↦ σ y • pLaplaceVec 2 (gradient u y)) = fun _ ↦ e₀ := by
      ext y; simp [σ, pLaplaceVec_two, hgrad_u]
    rw [hconst, fderivDivergence_apply]; simp
  exact integral_rellich_two_of_isGaussGreenBoundaryDomain α
    (isGaussGreenBoundaryDomain_ball3 0 zero_lt_one) measurableSet_ball isBounded_ball
    contDiff_const (innerSL ℝ e₀).contDiff hsol

end Witnesses

end PaperLib.PDE

end
