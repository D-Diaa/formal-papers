module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWulff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Anisotropic Legendre Duality and Open Wulff Shapes

Euler homogeneity, Legendre–Fenchel duality for `1 / 2 * F ^ 2`, `C^2` regularity of `dualNorm F`
away from the origin, and connected `C^2` domain geometry of open Wulff shapes.

## Main declarations

* `HypersurfaceRigidity.gradient_anisotropicNorm_smul_pos`,
  `HypersurfaceRigidity.inner_gradient_anisotropicNorm_self`,
  `HypersurfaceRigidity.fderiv_gradient_anisotropicNorm_self`,
  `HypersurfaceRigidity.fderiv_gradient_anisotropicNorm_symm`,
  `HypersurfaceRigidity.hessian_anisotropicNorm_orth_pos`,
  `HypersurfaceRigidity.dualNorm_gradient_eq_one`:
  Euler homogeneity, radial kernel, symmetry, tangential strict positivity of `D(∇F)`, and unit
  dual norm of the Cahn–Hoffman vector `∇F(x)`.
* `HypersurfaceRigidity.contDiffOn_dualNorm_sq`,
  `HypersurfaceRigidity.contDiffOn_dualNorm`,
  `HypersurfaceRigidity.hasGradientAt_dualNorm_sq_smul`,
  `HypersurfaceRigidity.anisotropicNorm_gradient_dualNorm`,
  `HypersurfaceRigidity.gradient_F_gradient_dualNorm`,
  `HypersurfaceRigidity.gradient_dualNorm_gradient_F`:
  global Legendre–Fenchel inversion of `x ↦ F(x) ∇F(x)` and `C^2` regularity and Cahn–Hoffman
  reciprocity of `dualNorm F` on `E \ {0}`.
* `HypersurfaceRigidity.closure_openWulff_eq_wulffShape`,
  `HypersurfaceRigidity.frontier_openWulff_eq`,
  `HypersurfaceRigidity.isPreconnected_frontier_openWulff`,
  `HypersurfaceRigidity.isC2BoundedDomain_openWulff`:
  topological and `C^2` domain properties of open Wulff shapes `{x | dualNorm F (x - x₀) < t}`.
-/

public section

namespace HypersurfaceRigidity

open Filter Metric Module Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Euler Homogeneity and Hessian Structure of Anisotropic Norms -/

section EulerAndHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffAt_anisotropicNorm {F : E → ℝ} (hconv : IsUniformlyConvexSq F) {x : E}
    (hx : x ≠ 0) : ContDiffAt ℝ 2 F x :=
  hconv.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hx)

private lemma differentiableAt_anisotropicNorm {F : E → ℝ} (hconv : IsUniformlyConvexSq F) {x : E}
    (hx : x ≠ 0) : DifferentiableAt ℝ F x :=
  (contDiffAt_anisotropicNorm hconv hx).differentiableAt (by norm_num)

variable [CompleteSpace E]

private lemma contDiffOn_gradient_anisotropicNorm {F : E → ℝ} (hconv : IsUniformlyConvexSq F) :
    ContDiffOn ℝ 1 (gradient F) ({(0 : E)}ᶜ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (hconv.contDiffOn.fderiv_of_isOpen isOpen_compl_singleton (by norm_num))

private lemma contDiffAt_gradient_anisotropicNorm {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 1 (gradient F) x :=
  (contDiffOn_gradient_anisotropicNorm hconv).contDiffAt (isOpen_compl_singleton.mem_nhds hx)

private lemma differentiableAt_gradient_anisotropicNorm {F : E → ℝ}
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (gradient F) x :=
  (contDiffAt_gradient_anisotropicNorm hconv hx).differentiableAt one_ne_zero

/-- Positive `0`-homogeneity of the Cahn–Hoffman gradient `∇F` away from the origin. -/
theorem gradient_anisotropicNorm_smul_pos {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    gradient F (t • x) = gradient F x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hd1 : HasFDerivAt (fun y : E ↦ F (t • y))
      ((fderiv ℝ F (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    (differentiableAt_anisotropicNorm hconv htx).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)
  have hd2 : HasFDerivAt (fun y : E ↦ t * F y) (t • fderiv ℝ F x) x :=
    (differentiableAt_anisotropicNorm hconv hx).hasFDerivAt.const_mul t
  have heq_fn : (fun y : E ↦ F (t • y)) = fun y ↦ t * F y :=
    funext fun y ↦ hF.map_smul_of_nonneg ht.le y
  have hfd := (heq_fn ▸ hd1).unique hd2
  apply (InnerProductSpace.toDual ℝ E).injective
  ext w
  have hw := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hfd
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hw
  have hw' : fderiv ℝ F (t • x) w = fderiv ℝ F x w := mul_left_cancel₀ ht.ne' hw
  simpa [toDual_gradient] using hw'

/-- Euler's homogeneous function identity `⟪∇F(x), x⟫ = F(x)` for `x ≠ 0`. -/
theorem inner_gradient_anisotropicNorm_self {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) :
    inner ℝ (gradient F x) x = F x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ F (t • x)) (inner ℝ (gradient F x) x) 1 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • x) x 1 :=
      ((hasDerivAt_id (1 : ℝ)).smul_const x).congr_deriv (one_smul ℝ x)
    have hF_at : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F x)) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact hasGradientAt_iff_hasFDerivAt.mp
        (differentiableAt_anisotropicNorm hconv hx).hasGradientAt
    exact (hF_at.comp_hasDerivAt 1 hlin).congr_deriv InnerProductSpace.toDual_apply_apply
  have hev : (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t * F x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact hF.map_smul_of_nonneg (le_of_lt ht) x
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * F x) (F x) 1 :=
    ((hasDerivAt_id (1 : ℝ)).mul_const (F x)).congr_deriv (one_mul _)
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Radial vanishing `D(∇F)(x)(x) = 0` for `x ≠ 0` by `0`-homogeneity of `∇F`. -/
theorem fderiv_gradient_anisotropicNorm_self {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (gradient F) x x = 0 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ gradient F (t • x)) (fderiv ℝ (gradient F) x x) 1 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t • x) x 1 :=
      ((hasDerivAt_id (1 : ℝ)).smul_const x).congr_deriv (one_smul ℝ x)
    have hg_at : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact (differentiableAt_gradient_anisotropicNorm hconv hx).hasFDerivAt
    exact hg_at.comp_hasDerivAt 1 hlin
  have hev : (fun t : ℝ ↦ gradient F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ gradient F x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact gradient_anisotropicNorm_smul_pos hF hconv hx ht
  exact hd1.unique ((hasDerivAt_const (1 : ℝ) (gradient F x)).congr_of_eventuallyEq hev)

private lemma fderiv_gradient_symm_of_contDiffAt {φ : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (u v : E) :
    inner ℝ (fderiv ℝ (gradient φ) x u) v = inner ℝ u (fderiv ℝ (gradient φ) x v) := by
  have hsymm : IsSymmSndFDerivAt ℝ φ x := hφ.isSymmSndFDerivAt (by simp)
  have hrel : ∀ w : E, fderiv ℝ (gradient φ) x w =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) x w) := fun w ↦ by
    have hfd := ((InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp x
      ((hφ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] E ↦ L w) hfd
  rw [hrel u, hrel v, InnerProductSpace.toDual_symm_apply, real_inner_comm _ u,
    InnerProductSpace.toDual_symm_apply]
  exact hsymm.eq u v

/-- Symmetry of the Hessian operator `D(∇F)(x)` on `E` for `x ≠ 0`. -/
theorem fderiv_gradient_anisotropicNorm_symm {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) (u v : E) :
    inner ℝ (fderiv ℝ (gradient F) x u) v = inner ℝ u (fderiv ℝ (gradient F) x v) :=
  fderiv_gradient_symm_of_contDiffAt (contDiffAt_anisotropicNorm hconv hx) u v

/-- Every value of `D(∇F)(x)` is orthogonal to `x` (`⟪D(∇F)(x) u, x⟫ = 0`). -/
theorem inner_fderiv_gradient_anisotropicNorm_self_right {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) (u : E) :
    inner ℝ (fderiv ℝ (gradient F) x u) x = 0 := by
  rw [fderiv_gradient_anisotropicNorm_symm hconv hx u x,
    fderiv_gradient_anisotropicNorm_self hF hconv hx, inner_zero_right]

private noncomputable def anisotropicSq (F : E → ℝ) (y : E) : ℝ := (1 / 2 : ℝ) * F y ^ 2

private lemma hasFDerivAt_anisotropicSq_of_ne_zero {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (anisotropicSq F) (InnerProductSpace.toDual ℝ E (F x • gradient F x)) x := by
  have hdF : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (differentiableAt_anisotropicNorm hconv hx).hasGradientAt
  have hd := (HasFDerivAt.pow hdF 2).const_mul (1 / 2 : ℝ)
  change HasFDerivAt (anisotropicSq F) _ x at hd
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  ring

omit [CompleteSpace E] in
private lemma contDiffAt_anisotropicSq_of_ne_zero {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 2 (anisotropicSq F) x := by
  have hpow : ContDiffAt ℝ 2 (fun y : E ↦ F y ^ 2) x :=
    (contDiffAt_anisotropicNorm hconv hx).pow 2
  exact contDiffAt_const.mul hpow

private lemma gradient_anisotropicSq_of_ne_zero {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) :
    gradient (anisotropicSq F) x = F x • gradient F x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_anisotropicSq_of_ne_zero hconv hx)).gradient

private lemma fderiv_gradient_anisotropicSq_apply {F : E → ℝ} (hconv : IsUniformlyConvexSq F)
    {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (gradient (anisotropicSq F)) x v =
      inner ℝ (gradient F x) v • gradient F x + F x • fderiv ℝ (gradient F) x v := by
  have hev : (fun y ↦ F y • gradient F y) =ᶠ[𝓝 x] gradient (anisotropicSq F) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (gradient_anisotropicSq_of_ne_zero hconv hy).symm
  have hdF : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (differentiableAt_anisotropicNorm hconv hx).hasGradientAt
  have hdg : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) x) x :=
    (differentiableAt_gradient_anisotropicNorm hconv hx).hasFDerivAt
  have hsmul : HasFDerivAt (fun y ↦ F y • gradient F y) _ x := hdF.smul hdg
  have hfd := hsmul.congr_of_eventuallyEq hev.symm
  rw [hfd.fderiv]
  simp [add_comm]

private lemma inner_fderiv_gradient_anisotropicSq_ge {F : E → ℝ} {lam : ℝ}
    (hconv : IsUniformlyConvexSq F)
    (hlam : ∀ x : E, x ≠ 0 → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v)
    {x : E} (hx : x ≠ 0) (v : E) :
    lam * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient (anisotropicSq F)) x v) v := by
  have hcd := contDiffAt_anisotropicSq_of_ne_zero hconv hx
  have hrel : fderiv ℝ (gradient (anisotropicSq F)) x v =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ (anisotropicSq F)) x v) := by
    have hfd := ((InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp x
      ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] E ↦ L v) hfd
  rw [hrel, InnerProductSpace.toDual_symm_apply]
  exact hlam x hx v

/-- Uniform tangential positivity of `D(∇F)(x)` on `(ℝ ∙ x)ᗮ`: if `1 / 2 * F ^ 2` has Hessian
lower bound `lam`, then `lam * ‖v‖ ^ 2 ≤ F x * ⟪D(∇F)(x) v, v⟫` whenever `⟪x, v⟫ = 0`. -/
theorem hessian_anisotropicNorm_orth_pos {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ x : E, x ≠ 0 → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v)
    {x v : E} (hx : x ≠ 0) (horth : inner ℝ x v = 0) :
    lam * ‖v‖ ^ 2 ≤ F x * inner ℝ (fderiv ℝ (gradient F) x v) v := by
  have hFx : 0 < F x := hF.pos_of_ne_zero hx
  let α : ℝ := inner ℝ (gradient F x) v / F x
  let w : E := v - α • x
  have hgw : inner ℝ (gradient F x) w = 0 := by
    dsimp [w, α]
    rw [inner_sub_right, real_inner_smul_right, inner_gradient_anisotropicNorm_self hF hconv hx,
      div_mul_cancel₀ _ hFx.ne', sub_self]
  have hfw : fderiv ℝ (gradient F) x w = fderiv ℝ (gradient F) x v := by
    dsimp [w]
    rw [map_sub, map_smul, fderiv_gradient_anisotropicNorm_self hF hconv hx, smul_zero, sub_zero]
  have hinner_w : inner ℝ (fderiv ℝ (gradient F) x v) w =
      inner ℝ (fderiv ℝ (gradient F) x v) v := by
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right,
      inner_fderiv_gradient_anisotropicNorm_self_right hF hconv hx v, mul_zero, sub_zero]
  have hQ := inner_fderiv_gradient_anisotropicSq_ge hconv hlam hx w
  rw [fderiv_gradient_anisotropicSq_apply hconv hx w, hgw, zero_smul, zero_add,
    real_inner_smul_left, hfw, hinner_w] at hQ
  have hnorm_w : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hvx : inner ℝ v (α • x) = 0 := by
      rw [real_inner_smul_right, real_inner_comm, horth, mul_zero]
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖α • x‖ ^ 2 := by
      dsimp [w]
      rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, hvx, neg_zero, mul_zero, add_zero,
        norm_neg]
    nlinarith [sq_nonneg ‖α • x‖]
  exact (mul_le_mul_of_nonneg_left hnorm_w hlam_pos.le).trans hQ

/-- Supporting hyperplane inequality `⟪∇F(x), w⟫ ≤ F(w)` for all `x ≠ 0` and `w : E`. -/
theorem inner_gradient_anisotropicNorm_le {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) (w : E) :
    inner ℝ (gradient F x) w ≤ F w := by
  have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • (w - x)))
      (inner ℝ (gradient F x) (w - x)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x).congr_deriv (one_smul ℝ _)
    have hF_at : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F x))
        (x + (0 : ℝ) • (w - x)) := by
      simp only [zero_smul, add_zero]
      exact hasGradientAt_iff_hasFDerivAt.mp
        (differentiableAt_anisotropicNorm hconv hx).hasGradientAt
    exact (hF_at.comp_hasDerivAt 0 hlin).congr_deriv InnerProductSpace.toDual_apply_apply
  have htend : Tendsto (slope (fun s : ℝ ↦ F (x + s • (w - x))) 0) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient F x) (w - x))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ ↦ F (x + s • (w - x))) 0 t ≤ F w - F x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv_t : F ((1 - t) • x + t • w) ≤ (1 - t) * F x + t * F w :=
      hF.convexOn.2 trivial trivial (by linarith [ht.2]) ht.1.le (by ring)
    have hpt : x + t • (w - x) = (1 - t) • x + t • w := by module
    rw [slope_def_field, zero_smul, add_zero, sub_zero, hpt, div_le_iff₀ ht.1]
    linarith
  have hle : inner ℝ (gradient F x) (w - x) ≤ F w - F x := le_of_tendsto htend hev
  rw [inner_sub_right, inner_gradient_anisotropicNorm_self hF hconv hx] at hle
  linarith

end EulerAndHessian

/-! ### 2. Global Legendre–Fenchel Inversion and `C^2` Regularity of `dualNorm` -/

section LegendreDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every Cahn–Hoffman vector `∇F(x)` (`x ≠ 0`) lies on the unit Wulff sphere `F_*(∇F(x)) = 1`. -/
theorem dualNorm_gradient_eq_one {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {x : E} (hx : x ≠ 0) :
    dualNorm F (gradient F x) = 1 := by
  have hFx : 0 < F x := hF.pos_of_ne_zero hx
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le (dualNorm_set_nonempty hF (gradient F x)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (inner_gradient_anisotropicNorm_le hF hconv hx w).trans hw
  · have hw : (F x)⁻¹ • x ∈ {v : E | F v ≤ 1} := by
      change F ((F x)⁻¹ • x) ≤ 1
      rw [hF.map_smul_of_nonneg (inv_nonneg.mpr hFx.le), inv_mul_cancel₀ hFx.ne']
    have hval : inner ℝ (gradient F x) ((F x)⁻¹ • x) = 1 := by
      rw [real_inner_smul_right, inner_gradient_anisotropicNorm_self hF hconv hx,
        inv_mul_cancel₀ hFx.ne']
    rw [← hval]
    exact le_csSup (dualNorm_set_bddAbove hF (gradient F x)) ⟨(F x)⁻¹ • x, hw, rfl⟩

private lemma hasFDerivAt_anisotropicSq_zero {F : E → ℝ} (hF : IsAnisotropicNorm F) :
    HasFDerivAt (anisotropicSq F) (0 : E →L[ℝ] ℝ) 0 := by
  obtain ⟨_, C, _, hCpos, hbounds⟩ := hF.exists_bounds
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := 2 * ε / C ^ 2
  filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < δ)] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hFh : F h ≤ C * ‖h‖ := (hbounds h).2
  have hnn : 0 ≤ (1 / 2 : ℝ) * F h ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  simp only [zero_add, zero_apply, sub_zero, anisotropicSq, hF.map_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.norm_eq_abs]
  rw [abs_of_nonneg hnn]
  have hsq : F h ^ 2 ≤ C ^ 2 * ‖h‖ ^ 2 := by
    calc F h ^ 2 ≤ (C * ‖h‖) ^ 2 := pow_le_pow_left₀ (hF.nonneg h) hFh 2
      _ = C ^ 2 * ‖h‖ ^ 2 := by ring
  have hlt : (1 / 2 : ℝ) * C ^ 2 * ‖h‖ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ (1 / 2 : ℝ) * C ^ 2)
    dsimp [δ] at h1
    calc (1 / 2 : ℝ) * C ^ 2 * ‖h‖ ≤ (1 / 2 : ℝ) * C ^ 2 * (2 * ε / C ^ 2) := h1
      _ = ε := by field_simp [hCpos.ne']
  calc (1 / 2 : ℝ) * F h ^ 2 ≤ (1 / 2 : ℝ) * (C ^ 2 * ‖h‖ ^ 2) := by nlinarith
    _ = ((1 / 2 : ℝ) * C ^ 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg h)

private lemma gradient_anisotropicSq_zero {F : E → ℝ} (hF : IsAnisotropicNorm F) :
    gradient (anisotropicSq F) 0 = 0 := by
  have hd : HasFDerivAt (anisotropicSq F) (InnerProductSpace.toDual ℝ E 0) 0 := by
    simpa using hasFDerivAt_anisotropicSq_zero hF
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

private lemma exists_norm_gradient_anisotropicNorm_le {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) :
    ∃ M > 0, ∀ x : E, x ≠ 0 → ‖gradient F x‖ ≤ M := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨1, one_pos, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  · have hcont : ContinuousOn (fun u : E ↦ ‖gradient F u‖) (sphere (0 : E) 1) :=
      ((contDiffOn_gradient_anisotropicNorm hconv).continuousOn.mono fun u hu ↦ by
        intro h0; simp [Set.mem_singleton_iff.mp h0] at hu).norm
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
    have hne : (sphere (0 : E) 1).Nonempty := ⟨‖u₀‖⁻¹ • u₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]⟩
    obtain ⟨x₀, _, hx₀max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hne hcont
    refine ⟨‖gradient F x₀‖ + 1, by positivity, fun x hx ↦ ?_⟩
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have heq : gradient F (‖x‖⁻¹ • x) = gradient F x :=
      gradient_anisotropicNorm_smul_pos hF hconv hx (inv_pos.mpr hnx)
    have hle : ‖gradient F (‖x‖⁻¹ • x)‖ ≤ ‖gradient F x₀‖ := hx₀max hu
    rw [heq] at hle
    linarith

private lemma contDiff_one_anisotropicSq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) : ContDiff ℝ 1 (anisotropicSq F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · exact hx ▸ (hasFDerivAt_anisotropicSq_zero hF).differentiableAt
    · exact (hasFDerivAt_anisotropicSq_of_ne_zero hconv hx).differentiableAt
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨_, C, _, hCpos, hbounds⟩ := hF.exists_bounds
      obtain ⟨M, hMpos, hM⟩ := exists_norm_gradient_anisotropicNorm_le hF hconv
      refine ⟨ε / (C * M), div_pos hε (mul_pos hCpos hMpos), fun y hy ↦ ?_⟩
      rw [(hasFDerivAt_anisotropicSq_zero hF).fderiv, dist_zero_right]
      rw [dist_zero_right] at hy
      by_cases hy0 : y = 0
      · rw [hy0, (hasFDerivAt_anisotropicSq_zero hF).fderiv, norm_zero]; exact hε
      · rw [(hasFDerivAt_anisotropicSq_of_ne_zero hconv hy0).fderiv, LinearIsometryEquiv.norm_map,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (hF.nonneg y)]
        calc F y * ‖gradient F y‖ ≤ (C * ‖y‖) * M :=
              mul_le_mul (hbounds y).2 (hM y hy0) (norm_nonneg _) (by positivity)
          _ = (C * M) * ‖y‖ := by ring
          _ < (C * M) * (ε / (C * M)) := mul_lt_mul_of_pos_left hy (mul_pos hCpos hMpos)
          _ = ε := mul_div_cancel₀ ε (mul_pos hCpos hMpos).ne'
    · have hcd := contDiffAt_anisotropicSq_of_ne_zero hconv hx
      exact (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt

private lemma strong_monotone_gradient_anisotropicSq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {lam : ℝ}
    (hlam : ∀ x : E, x ≠ 0 → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y : E ↦ (1 / 2 : ℝ) * F y ^ 2)) x v v)
    (x y : E) :
    lam * ‖y - x‖ ^ 2 ≤
      inner ℝ (gradient (anisotropicSq F) y - gradient (anisotropicSq F) x) (y - x) := by
  by_cases hxy : y = x
  · simp [hxy]
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy
    let G := gradient (anisotropicSq F)
    have hG_cont : Continuous G :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_one_anisotropicSq hF hconv).continuous_fderiv one_ne_zero)
    let γ : ℝ → E := fun s ↦ x + s • (y - x)
    let ψ : ℝ → ℝ := fun s ↦ inner ℝ (G (γ s)) (y - x)
    have hψ_cont : Continuous ψ :=
      (hG_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const
    have hseg_deriv : ∀ {a b : ℝ}, a < b → (∀ s ∈ Ioo a b, γ s ≠ 0) →
        lam * ‖y - x‖ ^ 2 * (b - a) ≤ ψ b - ψ a := fun {a b} hab hnz ↦ by
      have hd : ∀ s ∈ Ioo a b,
          HasDerivAt ψ (inner ℝ (fderiv ℝ G (γ s) (y - x)) (y - x)) s := fun s hs ↦ by
        have hGd : HasFDerivAt G (fderiv ℝ G (γ s)) (γ s) := by
          have hcd : ContDiffAt ℝ 1 G (γ s) :=
            (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (γ s)
              ((contDiffAt_anisotropicSq_of_ne_zero hconv (hnz s hs)).fderiv_right (by norm_num))
          exact hcd.differentiableAt one_ne_zero |>.hasFDerivAt
        have hlin : HasDerivAt γ (y - x) s :=
          (((hasDerivAt_id s).smul_const (y - x)).const_add x).congr_deriv (one_smul ℝ _)
        have hGγ : HasDerivAt (G ∘ γ) (fderiv ℝ G (γ s) (y - x)) s := hGd.comp_hasDerivAt s hlin
        exact (hGγ.inner ℝ (hasDerivAt_const s (y - x))).congr_deriv (by simp)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hab hψ_cont.continuousOn hd
      have hge := inner_fderiv_gradient_anisotropicSq_ge hconv hlam (hnz ξ hξ) (y - x)
      rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
      nlinarith [sub_pos.mpr hab]
    have hinj : Function.Injective γ := fun s₁ s₂ h ↦
      smul_left_injective ℝ hne (add_left_cancel h)
    have hdiff : ψ 1 - ψ 0 = inner ℝ (G y - G x) (y - x) := by
      simp [ψ, γ, inner_sub_left]
    rw [← hdiff]
    by_cases h0 : ∃ s₀ ∈ Icc (0 : ℝ) 1, γ s₀ = 0
    · rcases h0 with ⟨s₀, ⟨hs₀0, hs₀1⟩, hγ0⟩
      have hnz_left : ∀ s ∈ Ioo 0 s₀, γ s ≠ 0 :=
        fun s hs h ↦ (ne_of_lt hs.2) (hinj (h.trans hγ0.symm))
      have hnz_right : ∀ s ∈ Ioo s₀ 1, γ s ≠ 0 :=
        fun s hs h ↦ (ne_of_gt hs.1) (hinj (h.trans hγ0.symm))
      have hleft : lam * ‖y - x‖ ^ 2 * (s₀ - 0) ≤ ψ s₀ - ψ 0 := by
        rcases eq_or_lt_of_le hs₀0 with rfl | hpos
        · simp
        · exact hseg_deriv hpos hnz_left
      have hright : lam * ‖y - x‖ ^ 2 * (1 - s₀) ≤ ψ 1 - ψ s₀ := by
        rcases eq_or_lt_of_le hs₀1 with rfl | hlt
        · simp
        · exact hseg_deriv hlt hnz_right
      linarith
    · push Not at h0
      simpa using hseg_deriv zero_lt_one fun s hs ↦ h0 s ⟨hs.1.le, hs.2.le⟩

private lemma exists_unique_gradient_anisotropicSq_eq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (y : E) :
    ∃! v : E, gradient (anisotropicSq F) v = y := by
  obtain ⟨lam, hlam_pos, hlam⟩ := hconv.exists_hessian_bound
  obtain ⟨c, _, hcpos, _, hbounds⟩ := hF.exists_bounds
  let G := gradient (anisotropicSq F)
  let Φ : E → ℝ := fun v ↦ inner ℝ y v - anisotropicSq F v
  have hΦ_cont : Continuous Φ :=
    (continuous_const.inner continuous_id).sub (contDiff_one_anisotropicSq hF hconv).continuous
  let R : ℝ := 2 * ‖y‖ / c ^ 2 + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨v₀, _, hv₀_max⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMaxOn (nonempty_closedBall.mpr hR_pos.le)
      hΦ_cont.continuousOn
  have hΦ0 : Φ 0 = 0 := by simp [Φ, anisotropicSq, hF.map_zero]
  have h0_mem : (0 : E) ∈ closedBall (0 : E) R := mem_closedBall_self hR_pos.le
  have hv₀_ge0 : 0 ≤ Φ v₀ := hΦ0 ▸ hv₀_max h0_mem
  have hv₀_global : ∀ v : E, Φ v ≤ Φ v₀ := fun v ↦ by
    by_cases hv : v ∈ closedBall (0 : E) R
    · exact hv₀_max hv
    · rw [mem_closedBall, dist_zero_right, not_le] at hv
      have hcv : c * ‖v‖ ≤ F v := (hbounds v).1
      have hsq : c ^ 2 * ‖v‖ ^ 2 ≤ F v ^ 2 := by
        calc c ^ 2 * ‖v‖ ^ 2 = (c * ‖v‖) ^ 2 := by ring
          _ ≤ F v ^ 2 := pow_le_pow_left₀ (by positivity) hcv 2
      have hgt : 2 * ‖y‖ < c ^ 2 * ‖v‖ := by
        have h1 : 2 * ‖y‖ / c ^ 2 < ‖v‖ := by dsimp [R] at hv; linarith
        have h2 := (div_lt_iff₀ (pow_pos hcpos 2)).mp h1
        linarith
      have hneg : Φ v < 0 := by
        dsimp [Φ, anisotropicSq]
        have hin : inner ℝ y v ≤ ‖y‖ * ‖v‖ := real_inner_le_norm y v
        have hpos_v : 0 < ‖v‖ := lt_trans hR_pos hv
        nlinarith [mul_lt_mul_of_pos_right hgt hpos_v]
      exact hneg.le.trans hv₀_ge0
  have hQd : HasFDerivAt (anisotropicSq F) (InnerProductSpace.toDual ℝ E (G v₀)) v₀ :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((contDiff_one_anisotropicSq hF hconv).differentiable one_ne_zero v₀).hasGradientAt
  have hΦd : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E (y - G v₀)) v₀ := by
    have h1 := ((innerSL ℝ y).hasFDerivAt (x := v₀)).sub hQd
    change HasFDerivAt Φ _ v₀ at h1
    refine h1.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  have hmax : IsLocalMax Φ v₀ := Filter.Eventually.of_forall hv₀_global
  have hzero : InnerProductSpace.toDual ℝ E (y - G v₀) = 0 := hmax.fderiv_eq_zero ▸ hΦd.fderiv.symm
  have hv₀_eq : gradient (anisotropicSq F) v₀ = y :=
    (sub_eq_zero.mp ((InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp hzero)).symm
  refine ⟨v₀, hv₀_eq, fun v₁ hv₁ ↦ ?_⟩
  dsimp only at hv₁
  have hmon := strong_monotone_gradient_anisotropicSq hF hconv hlam v₀ v₁
  rw [hv₀_eq, hv₁, sub_self, inner_zero_left] at hmon
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
    by_contra hpos; push Not at hpos
    linarith [mul_pos hlam_pos (sq_pos_of_pos hpos)]))

private noncomputable def legendreInv {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (y : E) : E :=
  (exists_unique_gradient_anisotropicSq_eq hF hconv y).choose

private lemma gradient_anisotropicSq_legendreInv {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (y : E) :
    gradient (anisotropicSq F) (legendreInv hF hconv y) = y :=
  (exists_unique_gradient_anisotropicSq_eq hF hconv y).choose_spec.1

private lemma legendreInv_gradient_anisotropicSq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (x : E) :
    legendreInv hF hconv (gradient (anisotropicSq F) x) = x :=
  ((exists_unique_gradient_anisotropicSq_eq hF hconv (gradient (anisotropicSq F) x)).choose_spec.2
    x rfl).symm

private noncomputable def legendreHomeomorph {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) : E ≃ₜ E where
  toFun := gradient (anisotropicSq F)
  invFun := legendreInv hF hconv
  left_inv := legendreInv_gradient_anisotropicSq hF hconv
  right_inv := gradient_anisotropicSq_legendreInv hF hconv
  continuous_toFun :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_one_anisotropicSq hF hconv).continuous_fderiv one_ne_zero)
  continuous_invFun := by
    obtain ⟨lam, hlam_pos, hlam⟩ := hconv.exists_hessian_bound
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal lam⁻¹) fun y₁ y₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hlam_pos.le)]
    by_cases h12 : legendreInv hF hconv y₁ = legendreInv hF hconv y₂
    · rw [h12, sub_self, norm_zero]; positivity
    · have hpos : 0 < ‖legendreInv hF hconv y₁ - legendreInv hF hconv y₂‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      have hmon := strong_monotone_gradient_anisotropicSq hF hconv hlam
        (legendreInv hF hconv y₂) (legendreInv hF hconv y₁)
      rw [gradient_anisotropicSq_legendreInv hF hconv y₁,
        gradient_anisotropicSq_legendreInv hF hconv y₂] at hmon
      have hcs := real_inner_le_norm (y₁ - y₂) (legendreInv hF hconv y₁ - legendreInv hF hconv y₂)
      have hmul : lam * ‖legendreInv hF hconv y₁ - legendreInv hF hconv y₂‖ ≤ ‖y₁ - y₂‖ :=
        le_of_mul_le_mul_right (by nlinarith [hmon, hcs]) hpos
      exact (le_inv_mul_iff₀ hlam_pos).mpr hmul

private lemma legendreInv_zero {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) : legendreInv hF hconv 0 = 0 := by
  simpa [gradient_anisotropicSq_zero hF] using legendreInv_gradient_anisotropicSq hF hconv 0

private lemma legendreInv_ne_zero {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    legendreInv hF hconv y ≠ 0 := fun h0 ↦ hy (by
  have := gradient_anisotropicSq_legendreInv hF hconv y
  rw [h0, gradient_anisotropicSq_zero hF] at this
  exact this.symm)

private lemma contDiffAt_legendreInv {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (legendreInv hF hconv) y := by
  obtain ⟨lam, hlam_pos, hlam⟩ := hconv.exists_hessian_bound
  let h := legendreHomeomorph hF hconv
  let v := legendreInv hF hconv y
  have hv : v ≠ 0 := legendreInv_ne_zero hF hconv hy
  have hG_cd : ContDiffAt ℝ 1 (gradient (anisotropicSq F)) v :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp v
      ((contDiffAt_anisotropicSq_of_ne_zero hconv hv).fderiv_right (by norm_num))
  let L : E →L[ℝ] E := fderiv ℝ (gradient (anisotropicSq F)) v
  have hL_inj : Function.Injective L := fun w₁ w₂ hw ↦ by
    have hsub : L (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    have hge := inner_fderiv_gradient_anisotropicSq_ge hconv hlam hv (w₁ - w₂)
    have hLw : fderiv ℝ (gradient (anisotropicSq F)) v (w₁ - w₂) = 0 := hsub
    rw [hLw, inner_zero_left] at hge
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      by_contra hp; push Not at hp; linarith [mul_pos hlam_pos (sq_pos_of_pos hp)]))
  let Lequiv : E ≃L[ℝ] E := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩)
  have hL_fd : HasFDerivAt h (Lequiv : E →L[ℝ] E) (h.toOpenPartialHomeomorph.symm y) :=
    (hG_cd.differentiableAt one_ne_zero).hasFDerivAt
  exact h.toOpenPartialHomeomorph.contDiffAt_symm trivial hL_fd hG_cd

private lemma anisotropicNorm_legendreInv {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (y : E) :
    F (legendreInv hF hconv y) = dualNorm F y := by
  by_cases hy : y = 0
  · rw [hy, legendreInv_zero hF hconv, hF.map_zero, dualNorm_zero]
  · let v := legendreInv hF hconv y
    have hv : v ≠ 0 := legendreInv_ne_zero hF hconv hy
    have hGv : y = F v • gradient F v := by
      rw [← gradient_anisotropicSq_of_ne_zero hconv hv]
      exact (gradient_anisotropicSq_legendreInv hF hconv y).symm
    conv_rhs => rw [hGv, dualNorm_smul_of_nonneg F (hF.nonneg v),
      dualNorm_gradient_eq_one hF hconv hv, mul_one]

private lemma dualNorm_sq_eq_legendre {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (y : E) :
    (1 / 2 : ℝ) * (dualNorm F y) ^ 2 =
      inner ℝ y (legendreInv hF hconv y) - anisotropicSq F (legendreInv hF hconv y) := by
  by_cases hy : y = 0
  · simp [hy, legendreInv_zero hF hconv, anisotropicSq, hF.map_zero]
  · let v := legendreInv hF hconv y
    have hv : v ≠ 0 := legendreInv_ne_zero hF hconv hy
    have hGv : y = F v • gradient F v := by
      rw [← gradient_anisotropicSq_of_ne_zero hconv hv]
      exact (gradient_anisotropicSq_legendreInv hF hconv y).symm
    rw [← anisotropicNorm_legendreInv hF hconv y]
    change (1 / 2 : ℝ) * F v ^ 2 = inner ℝ y v - (1 / 2 : ℝ) * F v ^ 2
    rw [hGv, real_inner_smul_left, inner_gradient_anisotropicNorm_self hF hconv hv]
    ring

private lemma hasGradientAt_dualNorm_sq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * (dualNorm F z) ^ 2)
      (legendreInv hF hconv y) y := by
  have hsymm_d : DifferentiableAt ℝ (legendreInv hF hconv) y :=
    (contDiffAt_legendreInv hF hconv hy).differentiableAt one_ne_zero
  have hQd : HasFDerivAt (anisotropicSq F)
      (InnerProductSpace.toDual ℝ E
        (gradient (anisotropicSq F) (legendreInv hF hconv y))) (legendreInv hF hconv y) :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((contDiff_one_anisotropicSq hF hconv).differentiable one_ne_zero
        (legendreInv hF hconv y)).hasGradientAt
  have h1 : HasFDerivAt (fun z : E ↦ inner ℝ z (legendreInv hF hconv z))
      (InnerProductSpace.toDual ℝ E (legendreInv hF hconv y) +
        (InnerProductSpace.toDual ℝ E y).comp (fderiv ℝ (legendreInv hF hconv) y)) y := by
    have hinner := (hasFDerivAt_id y).inner ℝ hsymm_d.hasFDerivAt
    refine hinner.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, add_comm]
  have h2 : HasFDerivAt (fun z : E ↦ anisotropicSq F (legendreInv hF hconv z))
      ((InnerProductSpace.toDual ℝ E y).comp (fderiv ℝ (legendreInv hF hconv) y)) y := by
    have hc := hQd.comp y hsymm_d.hasFDerivAt
    rwa [gradient_anisotropicSq_legendreInv hF hconv y] at hc
  have hsub := (h1.sub h2).congr_fderiv (add_sub_cancel_right _ _)
  have heq : (fun z : E ↦ inner ℝ z (legendreInv hF hconv z) -
      anisotropicSq F (legendreInv hF hconv z)) =
      fun z ↦ (1 / 2 : ℝ) * (dualNorm F z) ^ 2 :=
    funext fun z ↦ (dualNorm_sq_eq_legendre hF hconv z).symm
  exact hasGradientAt_iff_hasFDerivAt.mpr (heq ▸ hsub)

/-- `1 / 2 * (dualNorm F)^2` is `C^2` away from `0`. -/
theorem contDiffOn_dualNorm_sq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) :
    ContDiffOn ℝ 2 (fun y : E ↦ (1 / 2 : ℝ) * (dualNorm F y) ^ 2) ({(0 : E)}ᶜ) := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun z ↦ (InnerProductSpace.toDual ℝ E) (legendreInv hF hconv z),
    eventually_iff_exists_mem.mp ?_, ?_⟩
  · filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_dualNorm_sq hF hconv hz)
  · exact (InnerProductSpace.toDual ℝ E).contDiff.contDiffAt.comp y
      (contDiffAt_legendreInv hF hconv hy)

/-- The dual norm `dualNorm F` is `C^2` on `E \ {0}`. -/
theorem contDiffOn_dualNorm {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) :
    ContDiffOn ℝ 2 (dualNorm F) ({(0 : E)}ᶜ) := by
  have hFstar := isAnisotropicNorm_dualNorm hF
  have hrad : ContDiffOn ℝ 2 (fun y : E ↦ 2 * ((1 / 2 : ℝ) * (dualNorm F y) ^ 2)) ({(0 : E)}ᶜ) :=
    contDiffOn_const.mul (contDiffOn_dualNorm_sq hF hconv)
  have hsqrt : ContDiffOn ℝ 2
      (fun y : E ↦ Real.sqrt (2 * ((1 / 2 : ℝ) * (dualNorm F y) ^ 2))) ({(0 : E)}ᶜ) :=
    hrad.sqrt fun y hy ↦ by
      have hp : 0 < dualNorm F y := hFstar.pos_of_ne_zero hy
      have hmul : 2 * ((1 / 2 : ℝ) * (dualNorm F y) ^ 2) = (dualNorm F y) ^ 2 := by ring
      rw [hmul]
      exact (sq_pos_of_pos hp).ne'
  refine hsqrt.congr fun y _ ↦ ?_
  have hmul : 2 * ((1 / 2 : ℝ) * (dualNorm F y) ^ 2) = (dualNorm F y) ^ 2 := by ring
  rw [hmul, Real.sqrt_sq (hFstar.nonneg y)]

private lemma gradient_dualNorm_eq_inv_smul_legendre {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    gradient (dualNorm F) y =
      (dualNorm F y)⁻¹ • legendreInv hF hconv y := by
  have hFstar := isAnisotropicNorm_dualNorm hF
  have hpos : 0 < dualNorm F y := hFstar.pos_of_ne_zero hy
  have hsq : HasFDerivAt (fun z : E ↦ (dualNorm F z) ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • legendreInv hF hconv y)) y := by
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_dualNorm_sq hF hconv hy)).const_mul 2
    have hfn : (fun z : E ↦ 2 * ((1 / 2 : ℝ) * (dualNorm F z) ^ 2)) =
        fun z ↦ (dualNorm F z) ^ 2 := funext fun z ↦ by ring
    rw [hfn] at h1
    refine h1.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y hsq
  change HasFDerivAt (fun z : E ↦ Real.sqrt ((dualNorm F z) ^ 2)) _ y at hcomp
  rw [show (fun z : E ↦ Real.sqrt ((dualNorm F z) ^ 2)) = dualNorm F from
      funext fun z ↦ Real.sqrt_sq (hFstar.nonneg z), Real.sqrt_sq hpos.le] at hcomp
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hcomp using 1
  ext w
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  field_simp [hpos.ne']

/-- For `y ≠ 0`, `∇(1 / 2 * F_*^2)(y) = F_*(y) • ∇F_*(y)`. -/
theorem hasGradientAt_dualNorm_sq_smul {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * (dualNorm F z) ^ 2)
      (dualNorm F y • gradient (dualNorm F) y) y := by
  have hpos : 0 < dualNorm F y := (isAnisotropicNorm_dualNorm hF).pos_of_ne_zero hy
  have hsmul : dualNorm F y • gradient (dualNorm F) y = legendreInv hF hconv y := by
    rw [gradient_dualNorm_eq_inv_smul_legendre hF hconv hy, smul_inv_smul₀ hpos.ne']
  rw [hsmul]
  exact hasGradientAt_dualNorm_sq hF hconv hy

/-- For every `y ≠ 0`, `F(∇F_*(y)) = 1` (in particular `∇F_*(y) ≠ 0`). -/
theorem anisotropicNorm_gradient_dualNorm {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    F (gradient (dualNorm F) y) = 1 := by
  have hpos : 0 < dualNorm F y := (isAnisotropicNorm_dualNorm hF).pos_of_ne_zero hy
  rw [gradient_dualNorm_eq_inv_smul_legendre hF hconv hy,
    hF.map_smul_of_nonneg (inv_nonneg.mpr hpos.le),
    anisotropicNorm_legendreInv hF hconv y, inv_mul_cancel₀ hpos.ne']

/-- Cahn–Hoffman reciprocity `∇F(∇F_*(y)) = F_*(y)⁻¹ • y` for `y ≠ 0`. -/
theorem gradient_F_gradient_dualNorm {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {y : E} (hy : y ≠ 0) :
    gradient F (gradient (dualNorm F) y) = (dualNorm F y)⁻¹ • y := by
  have hpos : 0 < dualNorm F y := (isAnisotropicNorm_dualNorm hF).pos_of_ne_zero hy
  have hv_ne : legendreInv hF hconv y ≠ 0 := legendreInv_ne_zero hF hconv hy
  rw [gradient_dualNorm_eq_inv_smul_legendre hF hconv hy,
    gradient_anisotropicNorm_smul_pos hF hconv hv_ne (inv_pos.mpr hpos)]
  have hGy : dualNorm F y • gradient F (legendreInv hF hconv y) = y := by
    rw [← anisotropicNorm_legendreInv hF hconv y, ← gradient_anisotropicSq_of_ne_zero hconv hv_ne]
    exact gradient_anisotropicSq_legendreInv hF hconv y
  calc gradient F (legendreInv hF hconv y)
      = (dualNorm F y)⁻¹ • (dualNorm F y • gradient F (legendreInv hF hconv y)) :=
          (inv_smul_smul₀ hpos.ne' _).symm
    _ = (dualNorm F y)⁻¹ • y := by rw [hGy]

/-- Dual Cahn–Hoffman reciprocity `∇F_*(∇F(v)) = F(v)⁻¹ • v` for `v ≠ 0`. -/
theorem gradient_dualNorm_gradient_F {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) {v : E} (hv : v ≠ 0) :
    gradient (dualNorm F) (gradient F v) = (F v)⁻¹ • v := by
  have hFv : 0 < F v := hF.pos_of_ne_zero hv
  have hg_ne : gradient F v ≠ 0 := fun hg0 ↦ by
    have h1 := dualNorm_gradient_eq_one hF hconv hv
    rw [hg0, dualNorm_zero] at h1; norm_num at h1
  have hsymm : legendreInv hF hconv (gradient F v) = (F v)⁻¹ • v := by
    have hw_ne : (F v)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hFv.ne') hv
    have hG : gradient (anisotropicSq F) ((F v)⁻¹ • v) = gradient F v := by
      rw [gradient_anisotropicSq_of_ne_zero hconv hw_ne,
        hF.map_smul_of_nonneg (inv_nonneg.mpr hFv.le), inv_mul_cancel₀ hFv.ne', one_smul,
        gradient_anisotropicNorm_smul_pos hF hconv hv (inv_pos.mpr hFv)]
    rw [← hG, legendreInv_gradient_anisotropicSq hF hconv]
  rw [gradient_dualNorm_eq_inv_smul_legendre hF hconv hg_ne,
    dualNorm_gradient_eq_one hF hconv hv, inv_one, one_smul, hsymm]

end LegendreDuality

/-! ### 3. Topology and `C^2` Geometry of Open Wulff Shapes -/

section OpenWulffShapes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma convex_openWulff {F : E → ℝ} (hF : IsAnisotropicNorm F) (x₀ : E) (t : ℝ) :
    Convex ℝ {x : E | dualNorm F (x - x₀) < t} := by
  have hF₀ : IsAnisotropicNorm (dualNorm F) := isAnisotropicNorm_dualNorm hF
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]; conv_lhs => rw [← h1]
    abel
  rw [hsub]
  calc dualNorm F (a • (x - x₀) + b • (y - x₀))
      ≤ dualNorm F (a • (x - x₀)) + dualNorm F (b • (y - x₀)) := hF₀.map_add_le _ _
    _ = a * dualNorm F (x - x₀) + b * dualNorm F (y - x₀) := by
        rw [hF₀.map_smul_of_nonneg ha, hF₀.map_smul_of_nonneg hb]
    _ < t := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simp [hy]
        · have h1 : a * dualNorm F (x - x₀) < a * t := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * dualNorm F (y - x₀) ≤ b * t := mul_le_mul_of_nonneg_left hy.le hb
          linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]

/-- For `t > 0`, the closure of the open Wulff shape `{x | dualNorm F (x - x₀) < t}` equals
`wulffShape F x₀ t = {x | dualNorm F (x - x₀) ≤ t}`. -/
theorem closure_openWulff_eq_wulffShape {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x₀ : E) {t : ℝ} (ht : 0 < t) :
    closure {x : E | dualNorm F (x - x₀) < t} = wulffShape F x₀ t := by
  refine Subset.antisymm
    (closure_minimal (fun x hx ↦ mem_wulffShape.mpr (le_of_lt hx)) (isClosed_wulffShape hF x₀ t)) ?_
  intro x hx
  rw [mem_wulffShape] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxx₀ : x = x₀
  · refine ⟨x₀, ?_, by simp [hxx₀, hε]⟩
    change dualNorm F (x₀ - x₀) < t
    simpa using ht
  · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx₀)
    let θ : ℝ := max (1 / 2) (1 - ε / (2 * ‖x - x₀‖))
    have hθ_nonneg : 0 ≤ θ := le_trans (by norm_num) (le_max_left _ _)
    have hθ_lt_one : θ < 1 :=
      max_lt (by norm_num) (by linarith [div_pos hε (by positivity : 0 < 2 * ‖x - x₀‖)])
    let y : E := x₀ + θ • (x - x₀)
    refine ⟨y, ?_, ?_⟩
    · change dualNorm F (y - x₀) < t
      dsimp [y]
      rw [add_sub_cancel_left, dualNorm_smul_of_nonneg F hθ_nonneg]
      calc θ * dualNorm F (x - x₀) ≤ θ * t := mul_le_mul_of_nonneg_left hx hθ_nonneg
        _ < 1 * t := mul_lt_mul_of_pos_right hθ_lt_one ht
        _ = t := one_mul t
    · rw [dist_eq_norm, show x - y = (1 - θ) • (x - x₀) by dsimp [y]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hθ_lt_one)]
      have h1 : 1 - θ ≤ ε / (2 * ‖x - x₀‖) := by
        have := le_max_right (1 / 2 : ℝ) (1 - ε / (2 * ‖x - x₀‖))
        linarith
      calc (1 - θ) * ‖x - x₀‖ ≤ (ε / (2 * ‖x - x₀‖)) * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = ε / 2 := by field_simp [hpos.ne']
        _ < ε := half_lt_self hε

/-- For `t > 0`, the frontier of the open Wulff shape `{x | dualNorm F (x - x₀) < t}` is the Wulff
sphere `{x | dualNorm F (x - x₀) = t}`. -/
theorem frontier_openWulff_eq {F : E → ℝ} (hF : IsAnisotropicNorm F)
    (x₀ : E) {t : ℝ} (ht : 0 < t) :
    frontier {x : E | dualNorm F (x - x₀) < t} = {x : E | dualNorm F (x - x₀) = t} := by
  have hopen : IsOpen {x : E | dualNorm F (x - x₀) < t} :=
    isOpen_lt ((isAnisotropicNorm_dualNorm hF).continuous.comp (continuous_id.sub continuous_const))
      continuous_const
  rw [frontier, closure_openWulff_eq_wulffShape hF x₀ ht, hopen.interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_wulffShape, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

end OpenWulffShapes

section OpenWulffEuclidean

/-- For `1 ≤ n` and `t > 0`, the frontier of the open Wulff shape in `ℝ^{n+1}` is preconnected. -/
theorem isPreconnected_frontier_openWulff {n : ℕ} (hn : 1 ≤ n) {F : Euc[n + 1] → ℝ}
    (hF : IsAnisotropicNorm F) (x₀ : Euc[n + 1]) {t : ℝ} (ht : 0 < t) :
    IsPreconnected (frontier {x : Euc[n + 1] | dualNorm F (x - x₀) < t}) := by
  rw [frontier_openWulff_eq hF x₀ ht]
  have hFstar := isAnisotropicNorm_dualNorm hF
  let Ψ : Euc[n + 1] → Euc[n + 1] := fun u ↦ x₀ + (t / dualNorm F u) • u
  have hΨ_cont : ContinuousOn Ψ (sphere (0 : Euc[n + 1]) 1) := by
    refine continuousOn_const.add ((continuousOn_const.div hFstar.continuous.continuousOn ?_).smul
      continuousOn_id)
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
    exact (hFstar.pos_of_ne_zero hu_ne).ne'
  have himg : Ψ '' sphere (0 : Euc[n + 1]) 1 = {x : Euc[n + 1] | dualNorm F (x - x₀) = t} := by
    ext x
    simp only [mem_image, mem_sphere_zero_iff_norm, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu1, rfl⟩
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
      have hdu : 0 < dualNorm F u := hFstar.pos_of_ne_zero hu_ne
      dsimp [Ψ]
      rw [add_sub_cancel_left, dualNorm_smul_of_nonneg F (div_nonneg ht.le hdu.le),
        div_mul_cancel₀ _ hdu.ne']
    · intro hxt
      have hne : x - x₀ ≠ 0 := fun h0 ↦ by rw [h0, dualNorm_zero] at hxt; exact ht.ne hxt
      have hnx : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hne
      let u : Euc[n + 1] := ‖x - x₀‖⁻¹ • (x - x₀)
      refine ⟨u, ?_, ?_⟩
      · dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      · dsimp [Ψ, u]
        rw [dualNorm_smul_of_nonneg F (inv_nonneg.mpr hnx.le), hxt, smul_smul]
        have hmul : t / (‖x - x₀‖⁻¹ * t) * ‖x - x₀‖⁻¹ = 1 := by field_simp [ht.ne', hnx.ne']
        rw [hmul, one_smul, add_sub_cancel]
  have hrank : 1 < Module.rank ℝ Euc[n + 1] := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  rw [← himg]
  exact (isPreconnected_sphere hrank (0 : Euc[n + 1]) 1).image Ψ hΨ_cont

private lemma openWulff_defining_fn {n : ℕ} {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (x₀ : Euc[n + 1]) {t : ℝ} (ht : 0 < t) :
    let φ : Euc[n + 1] → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * (dualNorm F (y - x₀)) ^ 2 - (1 / 2 : ℝ) * t ^ 2
    ContDiffOn ℝ 2 φ ({x₀}ᶜ) ∧
      (∀ y ∈ ({x₀}ᶜ : Set Euc[n + 1]), y ∈ {z | dualNorm F (z - x₀) < t} ↔ φ y < 0) ∧
      (∀ y ∈ ({x₀}ᶜ : Set Euc[n + 1]),
        y ∈ frontier {z | dualNorm F (z - x₀) < t} ↔ φ y = 0) ∧
      ∀ x ∈ ({x₀}ᶜ : Set Euc[n + 1]),
        HasGradientAt φ (legendreInv hF hconv (x - x₀)) x ∧ gradient φ x ≠ 0 := by
  intro φ
  have hFstar := isAnisotropicNorm_dualNorm hF
  have hmaps : MapsTo (fun y : Euc[n + 1] ↦ y - x₀) ({x₀}ᶜ) ({(0 : Euc[n + 1])}ᶜ) :=
    fun y hy ↦ sub_ne_zero.mpr hy
  have hcd : ContDiffOn ℝ 2 φ ({x₀}ᶜ) :=
    ((contDiffOn_dualNorm_sq hF hconv).comp (contDiff_id.sub contDiff_const).contDiffOn hmaps).sub
      contDiffOn_const
  refine ⟨hcd, fun y _ ↦ ?_, fun y _ ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [φ]
    rw [sub_lt_zero]
    exact ⟨fun h ↦ by nlinarith [hFstar.nonneg (y - x₀)],
      fun h ↦ by nlinarith [hFstar.nonneg (y - x₀)]⟩
  · rw [frontier_openWulff_eq hF x₀ ht, mem_ofPred_eq]
    dsimp [φ]
    rw [sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [hFstar.nonneg (y - x₀)]⟩
  · have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    have hgrad_sq := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_dualNorm_sq hF hconv hne)
    have hcomp := (hgrad_sq.comp x ((hasFDerivAt_id x).sub_const x₀)).sub_const
      ((1 / 2 : ℝ) * t ^ 2)
    change HasFDerivAt φ _ x at hcomp
    have hg : HasGradientAt φ (legendreInv hF hconv (x - x₀)) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv (by ext w; simp))
    exact ⟨hg, by rw [hg.gradient]; exact legendreInv_ne_zero hF hconv hne⟩

/-- Every open Wulff shape `{x ∈ ℝ^{n+1} | F_*(x - x₀) < t}` (`t > 0`) is a connected `C^2`
bounded domain (`IsC2BoundedDomain n`). -/
theorem isC2BoundedDomain_openWulff (n : ℕ) {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F)
    (hconv : IsUniformlyConvexSq F) (x₀ : Euc[n + 1]) {t : ℝ} (ht : 0 < t) :
    IsC2BoundedDomain n {x : Euc[n + 1] | dualNorm F (x - x₀) < t} := by
  have hFstar := isAnisotropicNorm_dualNorm hF
  rcases openWulff_defining_fn hF hconv x₀ ht with ⟨hcd, hW, hfr, hgrad⟩
  refine ⟨isOpen_lt (hFstar.continuous.comp (continuous_id.sub continuous_const)) continuous_const,
    (isCompact_wulffShape hF x₀ t).isBounded.subset fun y hy ↦ mem_wulffShape.mpr (le_of_lt hy),
    ⟨x₀, by simp [ht]⟩, (convex_openWulff hF x₀ t).isPreconnected, fun x hx ↦ ?_⟩
  have hxx₀ : x ∈ ({x₀}ᶜ : Set Euc[n + 1]) := fun h0 ↦ by
    rw [frontier_openWulff_eq hF x₀ ht, mem_ofPred_eq, Set.mem_singleton_iff.mp h0,
      sub_self, dualNorm_zero] at hx
    exact ht.ne hx
  exact ⟨{x₀}ᶜ, isOpen_compl_singleton, hxx₀, _, hcd, hW, hfr, (hgrad x hxx₀).2⟩

end OpenWulffEuclidean

end HypersurfaceRigidity
