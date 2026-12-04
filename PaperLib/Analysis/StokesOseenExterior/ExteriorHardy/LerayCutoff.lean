module

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Rotated Gradient and Leray's Solenoidal Cutoff

This module constructs Leray's kinematical solenoidal cutoff in $\mathbb{R}^2$

1. **Planar rotated gradient (`planarSkewGrad`)**: stream-function divergence cancellation
   `pointwiseDiv_planarSkewGrad_eq_zero` for $C^2$ stream functions on
   `EuclideanSpace ℝ (Fin 2)`.
2. **Planar polar frame and annulus integration**: unit radial and angular frames
   `planarPolarVec`, `planarPolarPerp` and polar-coordinate annulus integration
   `integral_annulus_planarPolarVec`.
3. **Leray's logarithmic solenoidal cutoff (`planarLerayCutoffVel`)**: smooth divergence-free
   vector fields on $\mathbb{R}^2 \setminus \{0\}$ vanishing on $0 < \|x\| \le a$, equal to an
   arbitrary constant velocity $U$ outside a bounded ball, and achieving arbitrarily small exterior
   Dirichlet energy on $\{x \in \mathbb{R}^2 : \|x\| > a\}$
   (`exists_planar_solenoidal_cutoff_small_dirichlet`).

## Main declarations

* `TauCeti.PDE.planarSkewGrad`, `TauCeti.PDE.planarSkewGrad_def`,
  `TauCeti.PDE.planarSkewGrad_apply_zero`, `TauCeti.PDE.planarSkewGrad_apply_one`,
  `TauCeti.PDE.pointwiseDiv_planarSkewGrad_eq_zero`: planar rotated gradient and $C^2$
  stream-function divergence cancellation.
* `TauCeti.PDE.planarPolarVec`, `TauCeti.PDE.planarPolarVec_def`,
  `TauCeti.PDE.planarPolarPerp`, `TauCeti.PDE.planarPolarPerp_def`,
  `TauCeti.PDE.norm_planarPolarVec`, `TauCeti.PDE.continuous_planarPolarVec`,
  `TauCeti.PDE.continuous_planarPolarPerp`, `TauCeti.PDE.integral_annulus_planarPolarVec`: planar
  polar frame and polar annulus integration formula.
* `TauCeti.PDE.planarLerayCutoffVel`, `TauCeti.PDE.planarLerayCutoffVel_def`,
  `TauCeti.PDE.planarLerayCutoffVel_apply`, `TauCeti.PDE.contDiffOn_planarLerayCutoffVel`,
  `TauCeti.PDE.pointwiseDiv_planarLerayCutoffVel_eq_zero`,
  `TauCeti.PDE.planarLerayCutoffVel_eq_zero_of_norm_le`,
  `TauCeti.PDE.planarLerayCutoffVel_eq_const_of_exp_le`,
  `TauCeti.PDE.exists_planar_solenoidal_cutoff_small_dirichlet`: Leray's planar solenoidal cutoff
  with arbitrarily small exterior Dirichlet energy.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### Planar rotated gradient and Leray's solenoidal cutoff -/

/-- Planar rotated gradient $\nabla^\perp \Psi(x) = (\partial_2 \Psi(x), -\partial_1 \Psi(x))$ of a
scalar stream function $\Psi : \mathbb{R}^2 \to \mathbb{R}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planarSkewGrad (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ Ψ x (EuclideanSpace.single 1 1) • EuclideanSpace.single 0 1 -
    fderiv ℝ Ψ x (EuclideanSpace.single 0 1) • EuclideanSpace.single 1 1

/-- Definitional unfolding of the planar rotated gradient `planarSkewGrad`. -/
theorem planarSkewGrad_def (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewGrad Ψ x =
      fderiv ℝ Ψ x (EuclideanSpace.single 1 1) • EuclideanSpace.single 0 1 -
        fderiv ℝ Ψ x (EuclideanSpace.single 0 1) • EuclideanSpace.single 1 1 := by rfl

/-- The `0`-th coordinate of `planarSkewGrad Ψ x` equals the partial derivative along $e_1$. -/
@[simp, grind =]
theorem planarSkewGrad_apply_zero (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewGrad Ψ x 0 = fderiv ℝ Ψ x (EuclideanSpace.single 1 1) := by
  simp [planarSkewGrad]

/-- The `1`-st coordinate of `planarSkewGrad Ψ x` equals the negated derivative along $e_0$. -/
@[simp, grind =]
theorem planarSkewGrad_apply_one (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewGrad Ψ x 1 = -fderiv ℝ Ψ x (EuclideanSpace.single 0 1) := by
  simp [planarSkewGrad]

/-- Symmetry of mixed second derivatives implies that the planar rotated gradient of any $C^2$
stream function has vanishing pointwise divergence. -/
theorem pointwiseDiv_planarSkewGrad_eq_zero {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hΨ : ContDiffAt ℝ 2 Ψ x) :
    pointwiseDiv (planarSkewGrad Ψ) x = 0 := by
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) x :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ Ψ x := hΨ.isSymmSndFDerivAt (by simp)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hd0 : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y e₁ • e₀)
      ((fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e₁) x).smulRight e₀) x :=
    (hdΨ.clm_apply (differentiableAt_const e₁)).hasFDerivAt.smul_const e₀
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ Ψ y e₀ • e₁)
      ((fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e₀) x).smulRight e₁) x :=
    (hdΨ.clm_apply (differentiableAt_const e₀)).hasFDerivAt.smul_const e₁
  have hfd : fderiv ℝ (planarSkewGrad Ψ) x =
      (fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e₁) x).smulRight e₀ -
        (fderiv ℝ (fun y ↦ fderiv ℝ Ψ y e₀) x).smulRight e₁ :=
    (hd0.sub hd1).fderiv
  rw [pointwiseDiv_apply, hfd, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  rw [fderiv_clm_apply hdΨ (differentiableAt_const e₁),
    fderiv_clm_apply hdΨ (differentiableAt_const e₀)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
  exact sub_eq_zero.mpr (hsymm.eq e₀ e₁)

/-- Leray's planar solenoidal cutoff velocity field
$u_{a, T, U}(x) = \nabla^\perp(\chi(\log(\|x\| / a) / T) (U_0 x_1 - U_1 x_0))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarLerayCutoffVel (a T : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarSkewGrad fun x ↦
    Real.smoothTransition (Real.log (‖x‖ / a) / T) * (U 0 * x 1 - U 1 * x 0)

/-- Definitional unfolding of Leray's planar solenoidal cutoff velocity field
`planarLerayCutoffVel`. -/
theorem planarLerayCutoffVel_def (a T : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    planarLerayCutoffVel a T U =
      planarSkewGrad fun x ↦
        Real.smoothTransition (Real.log (‖x‖ / a) / T) * (U 0 * x 1 - U 1 * x 0) := by rfl

/-- Pointwise evaluation of `planarLerayCutoffVel` at `x ∈ ℝ²`. -/
@[simp, grind =]
theorem planarLerayCutoffVel_apply (a T : ℝ) (U x : EuclideanSpace ℝ (Fin 2)) :
    planarLerayCutoffVel a T U x =
      planarSkewGrad (fun y ↦
        Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)) x := by rfl

private def c2e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Planar radial unit vector $e_\theta = (\cos\theta, \sin\theta)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarPolarVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1

/-- Definitional unfolding of the planar radial unit vector `planarPolarVec`. -/
theorem planarPolarVec_def (θ : ℝ) :
    planarPolarVec θ =
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by rfl

/-- The `0`-th coordinate of `planarPolarVec θ` equals $\cos \theta$. -/
@[simp, grind =]
theorem planarPolarVec_apply_zero (θ : ℝ) : planarPolarVec θ 0 = Real.cos θ := by
  simp [planarPolarVec]

/-- The `1`-st coordinate of `planarPolarVec θ` equals $\sin \theta$. -/
@[simp, grind =]
theorem planarPolarVec_apply_one (θ : ℝ) : planarPolarVec θ 1 = Real.sin θ := by
  simp [planarPolarVec]

/-- Planar angular unit vector $e_\theta^\perp = (-\sin\theta, \cos\theta)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarPolarPerp (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1

/-- Definitional unfolding of the planar angular unit vector `planarPolarPerp`. -/
theorem planarPolarPerp_def (θ : ℝ) :
    planarPolarPerp θ =
      (-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 := by rfl

/-- The `0`-th coordinate of `planarPolarPerp θ` equals $-\sin \theta$. -/
@[simp, grind =]
theorem planarPolarPerp_apply_zero (θ : ℝ) : planarPolarPerp θ 0 = -Real.sin θ := by
  simp [planarPolarPerp]

/-- The `1`-st coordinate of `planarPolarPerp θ` equals $\cos \theta$. -/
@[simp, grind =]
theorem planarPolarPerp_apply_one (θ : ℝ) : planarPolarPerp θ 1 = Real.cos θ := by
  simp [planarPolarPerp]

private lemma c2e_circleMap_eq (r θ : ℝ) :
    c2e (circleMap 0 r θ) = r • planarPolarVec θ := by
  ext i; fin_cases i <;>
    simp [c2e, planarPolarVec, circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- `planarPolarVec θ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_planarPolarVec (θ : ℝ) : ‖planarPolarVec θ‖ = 1 := by
  have hsq : ‖planarPolarVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [planarPolarVec, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarPolarVec θ)]

private lemma planarPolarVec_ne_zero (θ : ℝ) : planarPolarVec θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_planarPolarVec]; exact one_ne_zero)

/-- Continuity of `planarPolarVec`. -/
theorem continuous_planarPolarVec : Continuous planarPolarVec :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

/-- Continuity of `planarPolarPerp`. -/
theorem continuous_planarPolarPerp : Continuous planarPolarPerp :=
  (Real.continuous_sin.neg.smul continuous_const).add (Real.continuous_cos.smul continuous_const)

/-- Polar-coordinate integration formula on a closed planar annulus
$\{x \in \mathbb{R}^2 : r_1 \le \|x\| \le r_2\}$. -/
theorem integral_annulus_planarPolarVec {f : EuclideanSpace ℝ (Fin 2) → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hf : ContinuousOn f {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, f x) =
      ∫ r in r₁..r₂, r * ∫ θ in -Real.pi..Real.pi, f (r • planarPolarVec θ) := by
  have hpre : c2e ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} =
      {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂} := by ext z; simp [c2e.norm_map]
  have h1 := c2e.measurePreserving.setIntegral_preimage_emb
    c2e.toHomeomorph.measurableEmbedding f {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  rw [← h1, hpre]
  have hfc : ContinuousOn (fun z : ℂ ↦ f (c2e z)) {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂} :=
    hf.comp c2e.continuous.continuousOn fun z hz ↦ by simpa [c2e.norm_map] using hz
  simpa only [c2e_circleMap_eq, smul_eq_mul] using
    TauCeti.integral_annulus_eq_integral_circleMap hr₁ hr₁₂ hfc

private lemma contDiffAt_lerayStream {a T : ℝ} (ha : 0 < a) (U : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlog : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖ / a) / T) x :=
    ((Real.contDiffAt_log.mpr (div_pos hnx ha).ne').comp x
      ((contDiffAt_norm ℝ hx).div_const a)).div_const T
  have hlin : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ U 0 * y 1 - U 1 * y 0) x :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).contDiffAt
  exact (Real.smoothTransition.contDiff.contDiffAt.comp x hlog).mul hlin

/-- Smoothness of `planarLerayCutoffVel` on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem contDiffOn_planarLerayCutoffVel {a T : ℝ} (ha : 0 < a) (U : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (planarLerayCutoffVel a T U) ({0}ᶜ) := by
  have hΨ : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)) ({0}ᶜ) :=
    fun x hx ↦ (contDiffAt_lerayStream ha U hx).contDiffWithinAt
  have hdΨ : ContDiffOn ℝ ∞
      (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)) ({0}ᶜ) :=
    hΨ.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  exact ((hdΨ.clm_apply contDiffOn_const).smul contDiffOn_const).sub
    ((hdΨ.clm_apply contDiffOn_const).smul contDiffOn_const)

/-- Pointwise solenoidality of `planarLerayCutoffVel` away from the origin. -/
theorem pointwiseDiv_planarLerayCutoffVel_eq_zero {a T : ℝ} (ha : 0 < a)
    (U : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    pointwiseDiv (planarLerayCutoffVel a T U) x = 0 :=
  pointwiseDiv_planarSkewGrad_eq_zero ((contDiffAt_lerayStream ha U hx).of_le (by simp))

/-- `planarLerayCutoffVel` vanishes on $0 < \|x\| \le a$ when $T > 0$. -/
theorem planarLerayCutoffVel_eq_zero_of_norm_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (U : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_pos : 0 < ‖x‖) (hx_le : ‖x‖ ≤ a) :
    planarLerayCutoffVel a T U x = 0 := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)
  by_cases hxa : ‖x‖ < a
  · have hmem : {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0 ∧ ‖y‖ < a} ∈ 𝓝 x :=
      (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨norm_pos_iff.mp hx_pos, hxa⟩
    have hev : Ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hmem] with y ⟨hy0, hya⟩
      have hlog : Real.log (‖y‖ / a) ≤ 0 :=
        Real.log_nonpos (div_nonneg (norm_nonneg y) ha.le) ((div_le_one ha).mpr hya.le)
      have hdiv : Real.log (‖y‖ / a) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hT.le
      simp [Ψ, Real.smoothTransition.zero_of_nonpos hdiv]
    change planarSkewGrad Ψ x = 0
    rw [planarSkewGrad_def, hev.fderiv_eq]
    simp
  · have hnorm_eq : ‖x‖ = a := le_antisymm hx_le (not_lt.mp hxa)
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hcont : ContinuousAt (planarLerayCutoffVel a T U) x :=
      (contDiffOn_planarLerayCutoffVel ha U).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hx0)
    let γ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • x
    have hγ_tend : Tendsto γ atTop (𝓝 x) := by
      have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [γ] using hc.smul_const x
    have hγ_zero : ∀ n, planarLerayCutoffVel a T U (γ n) = 0 := by
      intro n
      have hc_pos : 0 < (1 : ℝ) - ((n : ℝ) + 2)⁻¹ := by
        have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hc_lt : (1 : ℝ) - ((n : ℝ) + 2)⁻¹ < 1 := by
        have : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
        linarith
      have hγ_n : ‖γ n‖ = (1 - ((n : ℝ) + 2)⁻¹) * a := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hnorm_eq]
      have hγ_lt_a : ‖γ n‖ < a := by
        rw [hγ_n]
        nlinarith
      have hmem : {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0 ∧ ‖y‖ < a} ∈ 𝓝 (γ n) :=
        (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
          ⟨norm_pos_iff.mp (by rw [hγ_n]; positivity), hγ_lt_a⟩
      have hev : Ψ =ᶠ[𝓝 (γ n)] 0 := by
        filter_upwards [hmem] with y ⟨_, hya⟩
        have hlog : Real.log (‖y‖ / a) ≤ 0 :=
          Real.log_nonpos (div_nonneg (norm_nonneg y) ha.le) ((div_le_one ha).mpr hya.le)
        simp [Ψ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog hT.le)]
      change planarSkewGrad Ψ (γ n) = 0
      rw [planarSkewGrad_def, hev.fderiv_eq]
      simp
    exact tendsto_nhds_unique (hcont.tendsto.comp hγ_tend)
      (tendsto_const_nhds.congr fun n ↦ (hγ_zero n).symm)

/-- `planarLerayCutoffVel` equals the constant stream $U$ on $\|x\| \ge a e^T$ when $T > 0$. -/
theorem planarLerayCutoffVel_eq_const_of_exp_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (U : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : a * Real.exp T ≤ ‖x‖) :
    planarLerayCutoffVel a T U x = U := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.smoothTransition (Real.log (‖y‖ / a) / T) * (U 0 * y 1 - U 1 * y 0)
  let Ψ_lin : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ U 0 * y 1 - U 1 * y 0
  have h_open_eq : ∀ z : EuclideanSpace ℝ (Fin 2), a * Real.exp T < ‖z‖ →
      planarLerayCutoffVel a T U z = U := by
    intro z hz
    have hmem : {y : EuclideanSpace ℝ (Fin 2) | a * Real.exp T < ‖y‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    have hev : Ψ =ᶠ[𝓝 z] Ψ_lin := by
      filter_upwards [hmem] with y (hy : a * Real.exp T < ‖y‖)
      have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy.le
      have hdiv_gt : Real.exp T < ‖y‖ / a := (lt_div_iff₀ ha).mpr (by linarith)
      have hlog_gt : T < Real.log (‖y‖ / a) :=
        (Real.lt_log_iff_exp_lt (div_pos hy_pos ha)).mpr hdiv_gt
      have h1 : 1 ≤ Real.log (‖y‖ / a) / T := (one_le_div hT).mpr hlog_gt.le
      simp [Ψ, Ψ_lin, Real.smoothTransition.one_of_one_le h1]
    have hd_lin : HasFDerivAt Ψ_lin
        (U 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
          U 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_smul (U 0)).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_smul (U 1)))
    change planarSkewGrad Ψ z = U
    rw [planarSkewGrad_def, hev.fderiv_eq, hd_lin.fderiv]
    ext i
    fin_cases i <;> simp
  by_cases hgt : a * Real.exp T < ‖x‖
  · exact h_open_eq x hgt
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)
    have hcont : ContinuousAt (planarLerayCutoffVel a T U) x :=
      (contDiffOn_planarLerayCutoffVel ha U).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hx0)
    let γ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 + ((n : ℝ) + 1)⁻¹) • x
    have hγ_tend : Tendsto γ atTop (𝓝 x) := by
      have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [γ] using hc.smul_const x
    have hγ_U : ∀ n, planarLerayCutoffVel a T U (γ n) = U := fun n ↦ by
      apply h_open_eq
      have hc_gt : 1 < (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := by
        have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_pos_iff.mpr hx0]
    exact tendsto_nhds_unique (hcont.tendsto.comp hγ_tend)
      (tendsto_const_nhds.congr fun n ↦ (hγ_U n).symm)

private lemma norm_fderiv_lerayCutoff_le
    {a T M₁ M₂ : ℝ} (ha : 0 < a) (hT : 1 ≤ T) (hM₁_nn : 0 ≤ M₁)
    (hM₁ : ∀ s, |deriv Real.smoothTransition s| ≤ M₁)
    (hM₂ : ∀ s, |deriv (deriv Real.smoothTransition) s| ≤ M₂)
    (U : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∑ i : Fin 2, ‖fderiv ℝ (planarLerayCutoffVel a T U) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      2 * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2 / (T ^ 2 * ‖x‖ ^ 2) := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.log (‖y‖ / a) / T
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.smoothTransition (τ y)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    U 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
      U 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1) -
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)
  have hhd_τ : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      HasFDerivAt τ ((T * ‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
    intro y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 := ((TauCeti.hasFDerivAt_log_norm_of_ne hy).sub_const (Real.log a)).const_smul T⁻¹
    refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [eventually_ne_nhds hy] with z hz
      simp only [τ, Pi.smul_apply, smul_eq_mul, Real.log_div (norm_pos_iff.mpr hz).ne' ha.ne']
      ring
    · ext v
      simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]
      field_simp [hT_pos.ne', hny.ne']
  have hhd_χ : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      HasFDerivAt χ ((deriv Real.smoothTransition (τ y) / (T * ‖y‖ ^ 2)) • innerSL ℝ y) y := by
    intro y hy
    refine (hhd_τ y hy).smoothTransition.congr_fderiv ?_
    ext v
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]
    ring
  have h_vel_eq : ∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 →
      planarLerayCutoffVel a T U y =
        χ y • U + (deriv Real.smoothTransition (τ y) * L y * (T * ‖y‖ ^ 2)⁻¹) • J y := by
    intro y hy
    have hd_L : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ U 0 * z 1 - U 1 * z 0) L y := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ U 0 * z 1 - U 1 * z 0) = ⇑L := by
        funext z; simp [L]
      rw [heq]
      exact L.hasFDerivAt
    have hd_Ψ := (hhd_χ y hy).fun_mul hd_L
    have hfd : fderiv ℝ (fun z ↦ χ z * (U 0 * z 1 - U 1 * z 0)) y =
        χ y • L + (deriv Real.smoothTransition (τ y) * L y * (T * ‖y‖ ^ 2)⁻¹) • innerSL ℝ y := by
      rw [hd_Ψ.fderiv]
      ext v
      simp [L]
      ring
    change planarSkewGrad (fun z ↦ χ z * (U 0 * z 1 - U 1 * z 0)) y = _
    rw [planarSkewGrad_def, hfd]
    ext i
    fin_cases i
    · simp [L, J, EuclideanSpace.single, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
    · simp [L, J, EuclideanSpace.single, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      ring
  have hd_χ1 : HasFDerivAt (fun y ↦ deriv Real.smoothTransition (τ y))
      ((deriv (deriv Real.smoothTransition) (τ x) / (T * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
    have hcd1 : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 2)).deriv'
    have h1 := (hcd1.differentiable one_ne_zero (τ x)).hasDerivAt.comp_hasFDerivAt x (hhd_τ x hx)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]
    ring
  have hd_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (T * ‖y‖ ^ 2)⁻¹)
      ((-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹) • innerSL ℝ x) x := by
    have h1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx).const_smul T⁻¹
    refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [eventually_ne_nhds hx] with y hy
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hny.le, Real.rpow_natCast,
        mul_inv]
    · ext v
      have hpow4 : ‖x‖ ^ (-2 - 2 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
        rw [show (-2 - 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnx.le, Real.rpow_natCast]
      simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, hpow4]
      ring
  let α : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ deriv Real.smoothTransition (τ y) * L y * (T * ‖y‖ ^ 2)⁻¹
  let α' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (L x * (T * ‖x‖ ^ 2)⁻¹) •
      ((deriv (deriv Real.smoothTransition) (τ x) / (T * ‖x‖ ^ 2)) • innerSL ℝ x) +
    (deriv Real.smoothTransition (τ x) * (T * ‖x‖ ^ 2)⁻¹) • L +
    (deriv Real.smoothTransition (τ x) * L x) • ((-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹) • innerSL ℝ x)
  have hd_α : HasFDerivAt α α' x := by
    have h12 := hd_χ1.fun_mul L.hasFDerivAt
    have h123 := h12.fun_mul hd_inv
    refine h123.congr_fderiv ?_
    ext v
    simp only [α', add_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
    ring
  have hd_u : HasFDerivAt (planarLerayCutoffVel a T U)
      (((deriv Real.smoothTransition (τ x) / (T * ‖x‖ ^ 2)) • innerSL ℝ x).smulRight U +
        (α x • J + α'.smulRight (J x))) x := by
    have h1 := (hhd_χ x hx).smul_const U
    have h2 := hd_α.smul J.hasFDerivAt
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact h_vel_eq y hy
  have h_op_bound : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
      ‖fderiv ℝ (planarLerayCutoffVel a T U) x v‖ ≤
        (5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖) := by
    intro v hv
    rw [hd_u.fderiv]
    have hL_le : ∀ w, |L w| ≤ ‖U‖ * ‖w‖ := by
      intro w
      have hLw : L w =
          ⟪U 0 • EuclideanSpace.single 1 1 - U 1 • EuclideanSpace.single 0 1, w⟫_ℝ := by
        simp [L, EuclideanSpace.inner_eq_star_dotProduct]
      have hnorm_rot : ‖U 0 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) -
          U 1 • EuclideanSpace.single 0 1‖ = ‖U‖ := by
        have hsq : ‖U 0 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) -
            U 1 • EuclideanSpace.single 0 1‖ ^ 2 = ‖U‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply,
            Real.norm_eq_abs, sq_abs]
          ring
        nlinarith [norm_nonneg (U 0 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) -
          U 1 • EuclideanSpace.single 0 1), norm_nonneg U]
      rw [hLw]
      exact (abs_real_inner_le_norm _ w).trans_eq (by rw [hnorm_rot])
    have hJ_norm : ∀ w, ‖J w‖ = ‖w‖ := by
      intro w
      have hsq : ‖J w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [J, Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (J w), norm_nonneg w]
    have hxv : |⟪x, v⟫_ℝ| ≤ ‖x‖ := by
      simpa [hv] using abs_real_inner_le_norm x v
    have hLv : |L v| ≤ ‖U‖ := by simpa [hv] using hL_le v
    have hLx : |L x| ≤ ‖U‖ * ‖x‖ := hL_le x
    have hχ1_le : |deriv Real.smoothTransition (τ x)| ≤ M₁ := hM₁ (τ x)
    have hχ2_le : |deriv (deriv Real.smoothTransition) (τ x)| ≤ M₂ := hM₂ (τ x)
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coe_innerSL_apply,
      smul_eq_mul]
    have h_t1 : ‖(deriv Real.smoothTransition (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) • U‖ ≤
        M₁ * ‖U‖ / (T * ‖x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < T * ‖x‖ ^ 2)]
      calc |deriv Real.smoothTransition (τ x)| / (T * ‖x‖ ^ 2) * |⟪x, v⟫_ℝ| * ‖U‖
          ≤ M₁ / (T * ‖x‖ ^ 2) * ‖x‖ * ‖U‖ := by gcongr
        _ = M₁ * ‖U‖ / (T * ‖x‖) := by field_simp [hT_pos.ne', hnx.ne']
    have h_t3 : ‖α x • J v‖ ≤ M₁ * ‖U‖ / (T * ‖x‖) := by
      rw [norm_smul, hJ_norm, hv, mul_one, Real.norm_eq_abs]
      simp only [α, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < T * ‖x‖ ^ 2)]
      calc |deriv Real.smoothTransition (τ x)| * |L x| * (T * ‖x‖ ^ 2)⁻¹
          ≤ M₁ * (‖U‖ * ‖x‖) * (T * ‖x‖ ^ 2)⁻¹ := by gcongr
        _ = M₁ * ‖U‖ / (T * ‖x‖) := by field_simp [hT_pos.ne', hnx.ne']
    have h_α'v : |α' v| ≤ (3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖ ^ 2) := by
      simp only [α', add_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
      have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans hχ2_le
      have ha1 : |L x * (T * ‖x‖ ^ 2)⁻¹ *
          (deriv (deriv Real.smoothTransition) (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ)| ≤
          M₂ * ‖U‖ / (T ^ 2 * ‖x‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_inv,
          abs_of_pos (by positivity : 0 < T * ‖x‖ ^ 2)]
        calc |L x| * (T * ‖x‖ ^ 2)⁻¹ * (|deriv (deriv Real.smoothTransition) (τ x)| /
              (T * ‖x‖ ^ 2) * |⟪x, v⟫_ℝ|)
            ≤ (‖U‖ * ‖x‖) * (T * ‖x‖ ^ 2)⁻¹ * (M₂ / (T * ‖x‖ ^ 2) * ‖x‖) := by gcongr
          _ = M₂ * ‖U‖ / (T ^ 2 * ‖x‖ ^ 2) := by field_simp [hT_pos.ne', hnx.ne']
      have ha1' : M₂ * ‖U‖ / (T ^ 2 * ‖x‖ ^ 2) ≤ M₂ * ‖U‖ / (T * ‖x‖ ^ 2) := by
        gcongr
        nlinarith
      have ha2 : |deriv Real.smoothTransition (τ x) * (T * ‖x‖ ^ 2)⁻¹ * L v| ≤
          M₁ * ‖U‖ / (T * ‖x‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < T * ‖x‖ ^ 2)]
        calc |deriv Real.smoothTransition (τ x)| * (T * ‖x‖ ^ 2)⁻¹ * |L v|
            ≤ M₁ * (T * ‖x‖ ^ 2)⁻¹ * ‖U‖ := by gcongr
          _ = M₁ * ‖U‖ / (T * ‖x‖ ^ 2) := by field_simp [hT_pos.ne', hnx.ne']
      have ha3 : |deriv Real.smoothTransition (τ x) * L x * (-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ⟪x, v⟫_ℝ)| ≤
          2 * M₁ * ‖U‖ / (T * ‖x‖ ^ 2) := by
        have hrew : deriv Real.smoothTransition (τ x) * L x * (-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ⟪x, v⟫_ℝ) =
            -(2 * deriv Real.smoothTransition (τ x) * L x * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ⟪x, v⟫_ℝ) := by ring
        rw [hrew, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_inv, abs_inv,
          abs_of_pos hT_pos, abs_of_pos (pow_pos hnx 4)]
        calc 2 * |deriv Real.smoothTransition (τ x)| * |L x| * T⁻¹ * (‖x‖ ^ 4)⁻¹ * |⟪x, v⟫_ℝ|
            ≤ 2 * M₁ * (‖U‖ * ‖x‖) * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ‖x‖ := by gcongr
          _ = 2 * M₁ * ‖U‖ / (T * ‖x‖ ^ 2) := by field_simp [hT_pos.ne', hnx.ne']
      calc |L x * (T * ‖x‖ ^ 2)⁻¹ *
              (deriv (deriv Real.smoothTransition) (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) +
            deriv Real.smoothTransition (τ x) * (T * ‖x‖ ^ 2)⁻¹ * L v +
            deriv Real.smoothTransition (τ x) * L x * (-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ⟪x, v⟫_ℝ)|
          ≤ |L x * (T * ‖x‖ ^ 2)⁻¹ *
              (deriv (deriv Real.smoothTransition) (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ)| +
            |deriv Real.smoothTransition (τ x) * (T * ‖x‖ ^ 2)⁻¹ * L v| +
            |deriv Real.smoothTransition (τ x) * L x * (-2 * T⁻¹ * (‖x‖ ^ 4)⁻¹ * ⟪x, v⟫_ℝ)| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ M₂ * ‖U‖ / (T * ‖x‖ ^ 2) + M₁ * ‖U‖ / (T * ‖x‖ ^ 2) +
              2 * M₁ * ‖U‖ / (T * ‖x‖ ^ 2) := by linarith [ha1.trans ha1', ha2, ha3]
        _ = (3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖ ^ 2) := by ring
    have h_t2 : ‖α' v • J x‖ ≤ (3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖) := by
      rw [norm_smul, hJ_norm, Real.norm_eq_abs]
      calc |α' v| * ‖x‖
          ≤ ((3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖ ^ 2)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right h_α'v (norm_nonneg x)
        _ = (3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖) := by field_simp [hT_pos.ne', hnx.ne']
    calc ‖(deriv Real.smoothTransition (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) • U +
            (α x • J v + α' v • J x)‖
        ≤ ‖(deriv Real.smoothTransition (τ x) / (T * ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) • U‖ +
            (‖α x • J v‖ + ‖α' v • J x‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ M₁ * ‖U‖ / (T * ‖x‖) +
            (M₁ * ‖U‖ / (T * ‖x‖) + (3 * M₁ + M₂) * ‖U‖ / (T * ‖x‖)) :=
          add_le_add h_t1 (add_le_add h_t3 h_t2)
      _ = (5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖) := by ring
  rw [Fin.sum_univ_two]
  have he0 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have he1 : ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hb0 := h_op_bound _ he0
  have hb1 := h_op_bound _ he1
  have hsq0 : ‖fderiv ℝ (planarLerayCutoffVel a T U) x (EuclideanSpace.single 0 1)‖ ^ 2 ≤
      ((5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb0 2
  have hsq1 : ‖fderiv ℝ (planarLerayCutoffVel a T U) x (EuclideanSpace.single 1 1)‖ ^ 2 ≤
      ((5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb1 2
  calc ‖fderiv ℝ (planarLerayCutoffVel a T U) x (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ (planarLerayCutoffVel a T U) x (EuclideanSpace.single 1 1)‖ ^ 2
      ≤ ((5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖)) ^ 2 + ((5 * M₁ + M₂) * ‖U‖ / (T * ‖x‖)) ^ 2 :=
        add_le_add hsq0 hsq1
    _ = 2 * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2 / (T ^ 2 * ‖x‖ ^ 2) := by
        field_simp [hT_pos.ne', hnx.ne']
        ring

private lemma hasDerivAt_log_div_const {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / a)) r⁻¹ r := by
  convert ((hasDerivAt_id' r).div_const a).log (div_pos hr ha).ne' using 1
  field_simp [ha.ne', hr.ne']

/-- **Kinematical Leray solenoidal cutoff in $\mathbb{R}^2$: arbitrarily small Dirichlet energy.**
For every inner radius $a > 0$, far-field velocity $U \in \mathbb{R}^2$, and tolerance
$\varepsilon > 0$, there exists $u \in C^\infty(\mathbb{R}^2 \setminus \{0\}; \mathbb{R}^2)$
that is divergence-free away from $0$, vanishes on $0 < \|x\| \le a$, equals $U$ outside some ball
of radius $R > a$ (hence converges to $U$ at infinity), and has exterior Dirichlet energy strictly
less than $\varepsilon$ on $\{x \in \mathbb{R}^2 : \|x\| > a\}$. -/
theorem exists_planar_solenoidal_cutoff_small_dirichlet
    {a : ℝ} (ha : 0 < a) (U : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (ContDiffOn ℝ ∞ u ({0}ᶜ) ∧ ∀ x ≠ 0, pointwiseDiv u x = 0) ∧
      (∀ x, 0 < ‖x‖ → ‖x‖ ≤ a → u x = 0) ∧
      ((∃ R > a, ∀ x, R ≤ ‖x‖ → u x = U) ∧ Tendsto u (cocompact _) (𝓝 U)) ∧
      (IntegrableOn (fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2)
        {x | a < ‖x‖} volume ∧
        ∫ x in {x | a < ‖x‖},
          (∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2) < ε) := by
  obtain ⟨M₁, hM₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨M₂, hM₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  simp only [Real.norm_eq_abs] at hM₁ hM₂
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  let K : ℝ := 4 * Real.pi * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let T : ℝ := max 1 ((K + 1) / ε)
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  let u := planarLerayCutoffVel a T U
  let R := a * Real.exp T
  have hRa : a < R := lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr hT_pos)
  have hu_cd : ContDiffOn ℝ ∞ u ({0}ᶜ) := contDiffOn_planarLerayCutoffVel ha U
  have hu_R : ∀ x, R ≤ ‖x‖ → u x = U := fun x hx ↦
    planarLerayCutoffVel_eq_const_of_exp_le ha hT_pos U hx
  have hu_tend : Tendsto u (cocompact _) (𝓝 U) := by
    refine tendsto_const_nhds.congr' ?_
    have hball_cocomp : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ ∈
        cocompact (EuclideanSpace ℝ (Fin 2)) :=
      (isCompact_closedBall 0 R).compl_mem_cocompact
    filter_upwards [hball_cocomp] with x hx
    have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (hu_R x hgt.le).symm
  let D_fun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ i : Fin 2, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2
  have hD_zero_out : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → D_fun x = 0 := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] fun _ ↦ U := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hu_R y (le_of_lt hy)
    simp only [D_fun, hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  have hD_cont : ContinuousOn D_fun ({0}ᶜ) := by
    have hfd_cont : ContinuousOn (fderiv ℝ u) ({0}ᶜ) :=
      (hu_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen
        isOpen_compl_singleton le_rfl
    have hc0 : ContinuousOn
        (fun x ↦ ‖fderiv ℝ u x (EuclideanSpace.single 0 1)‖ ^ 2) ({0}ᶜ) :=
      ((hfd_cont.clm_apply continuousOn_const).norm).pow 2
    have hc1 : ContinuousOn
        (fun x ↦ ‖fderiv ℝ u x (EuclideanSpace.single 1 1)‖ ^ 2) ({0}ᶜ) :=
      ((hfd_cont.clm_apply continuousOn_const).norm).pow 2
    refine (hc0.add hc1).congr fun x _ ↦ ?_
    simp [D_fun, Fin.sum_univ_two]
  let Ann : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hAnn_sub : Ann ⊆ ({0}ᶜ) := fun x hx ↦ norm_pos_iff.mp (lt_of_lt_of_le ha hx.1)
  have hD_int_Ann : IntegrableOn D_fun Ann volume :=
    (hD_cont.mono hAnn_sub).integrableOn_compact (isCompact_annulus a R)
  let Ann_open : Set (EuclideanSpace ℝ (Fin 2)) := {x | a < ‖x‖ ∧ ‖x‖ ≤ R}
  have hAnn_ae : Ann_open =ᵐ[volume] Ann := by
    have hdiff_sub : Ann \ Ann_open ⊆ Metric.sphere 0 a := by
      intro x ⟨⟨h1, h2⟩, h3⟩
      simp only [Metric.mem_sphere, dist_zero_right]
      have hnot : ¬ a < ‖x‖ := fun ha_lt ↦ h3 ⟨ha_lt, h2⟩
      exact le_antisymm (not_lt.mp hnot) h1
    have hnull1 : volume (Ann_open \ Ann) = 0 := by
      have hempty : Ann_open \ Ann = ∅ :=
        Set.sdiff_eq_empty.mpr fun x hx ↦ ⟨hx.1.le, hx.2⟩
      simp [hempty]
    have hnull2 : volume (Ann \ Ann_open) = 0 :=
      measure_mono_null hdiff_sub (Measure.addHaar_sphere volume 0 a)
    exact ae_eq_set.mpr ⟨hnull1, hnull2⟩
  have hD_ae_ind : ∀ x ∈ ({x : EuclideanSpace ℝ (Fin 2) | a < ‖x‖} : Set _),
      D_fun x = Ann_open.indicator D_fun x := by
    intro x (hx : a < ‖x‖)
    by_cases hxR : ‖x‖ ≤ R
    · have hmem : x ∈ Ann_open := ⟨hx, hxR⟩
      exact (indicator_of_mem hmem D_fun).symm
    · have hnmem : x ∉ Ann_open := fun h ↦ hxR h.2
      rw [indicator_of_notMem hnmem, hD_zero_out x (not_le.mp hxR)]
  have hAnn_open_meas : MeasurableSet Ann_open :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hD_int_open : IntegrableOn D_fun Ann_open volume :=
    hD_int_Ann.congr_set_ae hAnn_ae
  have hD_int_ext : IntegrableOn D_fun {x | a < ‖x‖} volume := by
    have hind : Integrable (Ann_open.indicator D_fun) volume :=
      hD_int_open.integrable_indicator hAnn_open_meas
    refine hind.integrableOn.congr_fun (fun x hx ↦ (hD_ae_ind x hx).symm)
      (isOpen_lt continuous_const continuous_norm).measurableSet
  have hint_eq_Ann : ∫ x in {x | a < ‖x‖}, D_fun x = ∫ x in Ann, D_fun x := by
    have hsub_ext : Ann_open ⊆ {x | a < ‖x‖} := fun x hx ↦ hx.1
    rw [setIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet hD_ae_ind,
      setIntegral_indicator hAnn_open_meas, inter_eq_self_of_subset_right hsub_ext,
      setIntegral_congr_set hAnn_ae]
  have hint_Ann_le : ∫ x in Ann, D_fun x ≤ K / T := by
    rw [integral_annulus_planarPolarVec ha.le hRa.le (hD_cont.mono hAnn_sub)]
    let B_rad : ℝ → ℝ := fun r ↦ 4 * Real.pi * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2 / (T ^ 2 * r)
    have hslice_le : ∀ r ∈ Icc a R,
        r * (∫ θ in -Real.pi..Real.pi, D_fun (r • planarPolarVec θ)) ≤ B_rad r := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
      have hθ_cont : Continuous (fun θ ↦ D_fun (r • planarPolarVec θ)) :=
        hD_cont.comp_continuous (continuous_planarPolarVec.const_smul r) fun θ ↦
          smul_ne_zero hr_pos.ne' (planarPolarVec_ne_zero θ)
      have hθ_le : ∀ θ ∈ Icc (-Real.pi) Real.pi,
          D_fun (r • planarPolarVec θ) ≤
            2 * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2 / (T ^ 2 * r ^ 2) := by
        intro θ _
        have hnz : r • planarPolarVec θ ≠ 0 := smul_ne_zero hr_pos.ne' (planarPolarVec_ne_zero θ)
        have hnorm_r : ‖r • planarPolarVec θ‖ = r := by
          rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hr_pos.le]
        simpa [D_fun, u, hnorm_r] using
          norm_fderiv_lerayCutoff_le ha hT_ge1 hM₁_nn hM₁ hM₂ U hnz
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hint_θ := intervalIntegral.integral_mono_on hpi_le
        (hθ_cont.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume)) hθ_le
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
        at hint_θ
      calc r * (∫ θ in -Real.pi..Real.pi, D_fun (r • planarPolarVec θ))
          ≤ r * (2 * Real.pi * (2 * (5 * M₁ + M₂) ^ 2 * ‖U‖ ^ 2 / (T ^ 2 * r ^ 2))) :=
            mul_le_mul_of_nonneg_left hint_θ hr_pos.le
        _ = B_rad r := by
            simp only [B_rad]
            field_simp [hT_pos.ne', hr_pos.ne']
            ring
    have hslice_int : IntervalIntegrable
        (fun r ↦ r * ∫ θ in -Real.pi..Real.pi, D_fun (r • planarPolarVec θ)) volume a R := by
      have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 • planarPolarVec p.2) :=
        Continuous.smul continuous_fst (continuous_planarPolarVec.comp continuous_snd)
      have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * D_fun (p.1 • planarPolarVec p.2))
          (Icc a R ×ˢ Icc (-Real.pi) Real.pi) :=
        continuous_fst.continuousOn.mul (hD_cont.comp hmap_cont.continuousOn
          fun p hp ↦ smul_ne_zero (lt_of_lt_of_le ha hp.1.1).ne' (planarPolarVec_ne_zero p.2))
      have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * D_fun (p.1 • planarPolarVec p.2))
          (Ioc a R ×ˢ Ioc (-Real.pi) Real.pi) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hjoint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hRa.le]
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      simp_rw [intervalIntegral.integral_of_le hpi_le, ← MeasureTheory.integral_const_mul]
      rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
      exact hint_prod.integral_prod_left
    have hB_cont : ContinuousOn B_rad (Icc a R) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun r hr ↦ mul_ne_zero (pow_ne_zero 2 hT_pos.ne') (lt_of_lt_of_le ha hr.1).ne'
    have hint_B := intervalIntegral.integral_mono_on hRa.le hslice_int
      (hB_cont.intervalIntegrable_of_Icc (μ := volume) hRa.le) hslice_le
    let P_rad : ℝ → ℝ := fun r ↦ (K / T ^ 2) * Real.log (r / a)
    have hP_deriv : ∀ r ∈ Icc a R, HasDerivAt P_rad (B_rad r) r := by
      intro r hr
      have hrp : 0 < r := lt_of_lt_of_le ha hr.1
      refine ((hasDerivAt_log_div_const ha hrp).const_mul (K / T ^ 2)).congr_deriv ?_
      simp only [B_rad, K]
      field_simp [hT_pos.ne', hrp.ne']
    have hP_cont : ContinuousOn P_rad (Icc a R) :=
      fun r hr ↦ (hP_deriv r hr).continuousAt.continuousWithinAt
    have hB_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRa.le hP_cont
      (fun r hr ↦ hP_deriv r (Ioo_subset_Icc_self hr))
      (hB_cont.intervalIntegrable_of_Icc (μ := volume) hRa.le)
    have hPR : P_rad R - P_rad a = K / T := by
      simp only [P_rad, R, mul_div_cancel_left₀ _ ha.ne', Real.log_exp, div_self ha.ne',
        Real.log_one, mul_zero, sub_zero]
      field_simp [hT_pos.ne']
    exact hint_B.trans_eq (hB_eval.trans hPR)
  have hKT_lt : K / T < ε := by
    have hT_gt : K / ε < T := by
      have h1 : (K + 1) / ε ≤ T := le_max_right _ _
      have h2 : K / ε < (K + 1) / ε := by gcongr; linarith
      exact h2.trans_le h1
    exact (div_lt_iff₀ hT_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hT_gt)
  refine ⟨u, ⟨hu_cd, fun x hx ↦ pointwiseDiv_planarLerayCutoffVel_eq_zero ha U hx⟩,
    fun x hpos hle ↦ planarLerayCutoffVel_eq_zero_of_norm_le ha hT_pos U hpos hle,
    ⟨⟨R, hRa, hu_R⟩, hu_tend⟩,
    ⟨hD_int_ext, by linarith [hint_eq_Ann, hint_Ann_le]⟩⟩

end TauCeti.PDE
