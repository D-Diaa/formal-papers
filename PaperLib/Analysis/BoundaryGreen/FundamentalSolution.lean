module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Unified Fundamental Solution and Critical Newtonian Potential Regularity

This module defines the Newtonian fundamental solution `Γ_N` of `-Δ` uniformly across all
dimensions `N ≥ 1` on `EuclideanSpace ℝ (Fin N)` together with its Newtonian convolution potential
`Γ_N ⋆ g`, and establishes:

1. Orthogonal invariance, local integrability, smooth punctured regularity, explicit gradient, and
   punctured harmonicity in every dimension `N ≥ 1`.
2. The distributional fundamental-solution identity `-Δ Γ_N = δ_0` (and its translated-pole form)
   against `C_c^2(ℝ^N)` test functions in every dimension `N ≥ 1`.
3. Critical `L^{3 N / 4}_c(ℝ^N) → C^{0, 2 / 3}(ℝ^N)` global Hölder regularity and the
   distributional Poisson identity `-Δ(Γ_N ⋆ g) = g` for `N ≥ 2`.
4. Global `L^1_c(ℝ^1) → C^1(ℝ^1)` regularity, explicit sign-kernel Fréchet derivative, uniform
   Lipschitz gradient bound, and the distributional Poisson identity `-Δ(Γ_1 ⋆ g) = g` for `N = 1`.

## Main declarations

* `TauCeti.PDE.fundamentalSolution`, `TauCeti.PDE.newtonianPotential`:
  unified Newtonian fundamental solution `Γ_N` and potential `Γ_N ⋆ g` on `ℝ^N`.
* `TauCeti.PDE.locallyIntegrable_fundamentalSolution`,
  `TauCeti.PDE.contDiffOn_fundamentalSolution_compl_zero`,
  `TauCeti.PDE.gradient_fundamentalSolution`,
  `TauCeti.PDE.norm_gradient_fundamentalSolution`,
  `TauCeti.PDE.norm_fderiv_fundamentalSolution`,
  `TauCeti.PDE.harmonicOnNhd_fundamentalSolution_compl_zero`,
  `TauCeti.PDE.laplacian_fundamentalSolution`:
  punctured smoothness, gradient formula, harmonicity, and local integrability for `1 ≤ N`.
* `TauCeti.PDE.integrable_fundamentalSolution_mul_laplacian`,
  `TauCeti.PDE.integral_fundamentalSolution_mul_neg_laplacian`,
  `TauCeti.PDE.integrable_fundamentalSolution_sub_mul_laplacian`,
  `TauCeti.PDE.integral_fundamentalSolution_sub_mul_neg_laplacian`:
  distributional fundamental-solution identity `-Δ Γ_N = δ_0` and translated-pole identity.
* `TauCeti.PDE.exists_holderWith_newtonianPotential_two_thirds`:
  global `C^{0, 2 / 3}` Hölder continuity and distributional Poisson equation for `2 ≤ N` and
  `g ∈ L^{3 N / 4}_c(ℝ^N)`.
* `TauCeti.PDE.integrable_fundamentalSolution_one_sub_mul`,
  `TauCeti.PDE.contDiff_newtonianPotential_one`,
  `TauCeti.PDE.fderiv_newtonianPotential_one_apply`,
  `TauCeti.PDE.norm_fderiv_newtonianPotential_one_le`,
  `TauCeti.PDE.lipschitzWith_newtonianPotential_one`,
  `TauCeti.PDE.integrable_newtonianPotential_one_mul_laplacian`,
  `TauCeti.PDE.integral_newtonianPotential_one_mul_neg_laplacian`:
  global `C^1` regularity, explicit derivative, Lipschitz bound, and distributional Poisson
  equation for `N = 1` and `g ∈ L^1_c(ℝ^1)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ENNReal Gradient Interval NNReal RealInnerProductSpace

/-! ### 1. Definition and Basic Invariance of `Γ_N` and `Γ_N ⋆ g` -/

section Defs

/-- The Newtonian fundamental solution `Γ_N` of `-Δ` on `EuclideanSpace ℝ (Fin N)`:
* `N = 0`: `0` (degenerate totalization),
* `N = 1`: `-(1 / 2) * ‖z‖`,
* `N = 2`: `-(1 / (2 * π)) * log ‖z‖` (taking value `0` at `z = 0`),
* `3 ≤ N`: `TauCeti.newtonianKernel N z = (N (N - 2) ω_N)⁻¹ * ‖z‖ ^ (2 - N)`
  (taking value `0` at `z = 0`). -/
def fundamentalSolution (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  match N with
  | 0 => 0
  | 1 => -(1 / 2 : ℝ) * ‖z‖
  | 2 => -(1 / (2 * Real.pi)) * Real.log ‖z‖
  | m + 3 => TauCeti.newtonianKernel (m + 3) z

/-- Unfolding lemma for `TauCeti.PDE.fundamentalSolution`. -/
theorem fundamentalSolution_def (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N z =
      if N = 0 then 0
      else if N = 1 then -(1 / 2 : ℝ) * ‖z‖
      else if N = 2 then -(1 / (2 * Real.pi)) * Real.log ‖z‖
      else TauCeti.newtonianKernel N z := by
  match N with | 0 => rfl | 1 => rfl | 2 => rfl | m + 3 => simp [fundamentalSolution]

/-- Formula for `fundamentalSolution` in dimension `N = 1`. -/
theorem fundamentalSolution_one (z : EuclideanSpace ℝ (Fin 1)) :
    fundamentalSolution 1 z = -(1 / 2 : ℝ) * ‖z‖ := by rfl

/-- Formula for `fundamentalSolution` in dimension `N = 2`. -/
theorem fundamentalSolution_two (z : EuclideanSpace ℝ (Fin 2)) :
    fundamentalSolution 2 z = -(1 / (2 * Real.pi)) * Real.log ‖z‖ := by rfl

/-- For `3 ≤ N`, `fundamentalSolution N` coincides with `TauCeti.newtonianKernel N`. -/
theorem fundamentalSolution_of_three_le {N : ℕ} (hN : 3 ≤ N) (z : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N z = TauCeti.newtonianKernel N z := by
  rw [fundamentalSolution_def]
  simp [show N ≠ 0 by omega, show N ≠ 1 by omega, show N ≠ 2 by omega]

@[simp, grind =]
theorem fundamentalSolution_zero (N : ℕ) :
    fundamentalSolution N 0 = 0 := by
  rw [fundamentalSolution_def]; split_ifs <;> simp

/-- Radiality of `fundamentalSolution`: its value depends only on `‖z‖`. -/
theorem fundamentalSolution_eq_of_norm_eq {N : ℕ}
    {z w : EuclideanSpace ℝ (Fin N)} (h : ‖z‖ = ‖w‖) :
    fundamentalSolution N z = fundamentalSolution N w := by
  rw [fundamentalSolution_def, fundamentalSolution_def]
  split_ifs
  · rfl
  · rw [h]
  · rw [h]
  · rw [TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_def, h]

@[simp, grind =]
theorem fundamentalSolution_neg {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N (-z) = fundamentalSolution N z :=
  fundamentalSolution_eq_of_norm_eq (norm_neg z)

theorem fundamentalSolution_sub_comm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N (x - y) = fundamentalSolution N (y - x) :=
  fundamentalSolution_eq_of_norm_eq (norm_sub_rev x y)

/-- Orthogonal invariance of `fundamentalSolution` under any linear isometry `e`. -/
@[simp, grind =]
theorem fundamentalSolution_map_linearIsometry {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N (e z) = fundamentalSolution N z :=
  fundamentalSolution_eq_of_norm_eq (e.norm_map z)

/-- Orthogonal invariance of `fundamentalSolution` under any linear isometric equivalence `e`. -/
@[simp, grind =]
theorem fundamentalSolution_map_linearIsometryEquiv {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (z : EuclideanSpace ℝ (Fin N)) :
    fundamentalSolution N (e z) = fundamentalSolution N z :=
  fundamentalSolution_map_linearIsometry e.toLinearIsometry z

/-- Measurability of `fundamentalSolution N` on `EuclideanSpace ℝ (Fin N)`. -/
@[fun_prop]
theorem measurable_fundamentalSolution (N : ℕ) :
    Measurable (fundamentalSolution N) := by
  have heq : fundamentalSolution N = fun z : EuclideanSpace ℝ (Fin N) ↦
      if N = 0 then 0
      else if N = 1 then -(1 / 2 : ℝ) * ‖z‖
      else if N = 2 then -(1 / (2 * Real.pi)) * Real.log ‖z‖
      else ((N : ℝ) * ((N : ℝ) - 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * ‖z‖ ^ (2 - (N : ℝ)) := by
    ext z; rw [fundamentalSolution_def]; split_ifs <;> simp [TauCeti.newtonianKernel_def]
  rw [heq]; split_ifs <;> fun_prop

/-- The Newtonian convolution potential `(Γ_N ⋆ g)(x) = ∫ y, Γ_N(x - y) g(y) dy` on
`EuclideanSpace ℝ (Fin N)` (evaluating to `0` by Bochner integral convention wherever the
integrand is not integrable). -/
def newtonianPotential (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, fundamentalSolution N (x - y) * g y

/-- Unfolding lemma for `TauCeti.PDE.newtonianPotential`. -/
theorem newtonianPotential_def (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    newtonianPotential N g = fun x ↦ ∫ y, fundamentalSolution N (x - y) * g y := by rfl

@[simp, grind =]
theorem newtonianPotential_apply (N : ℕ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    newtonianPotential N g x = ∫ y, fundamentalSolution N (x - y) * g y := by rfl

end Defs

/-! ### 2. Punctured Smoothness, Gradient, Harmonicity, and Local Integrability -/

section PointwiseAndLocInt

private lemma roundSphereVolume_zero_eq_two : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos (1 / 2 : ℝ)).ne']

private lemma roundSphereVolume_one_eq_two_pi : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_one]

/-- Away from the origin, `fundamentalSolution N` is `C^∞` smooth for every `1 ≤ N`. -/
theorem contDiffAt_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fundamentalSolution N) z := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · rw [funext fundamentalSolution_one]; exact contDiffAt_const.mul (contDiffAt_norm ℝ hz)
  · rw [funext fundamentalSolution_two]
    exact contDiffAt_const.mul ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz))
  · have hfun : fundamentalSolution N = fun y : EuclideanSpace ℝ (Fin N) ↦
        ((N : ℝ) * ((N : ℝ) - 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * ‖y‖ ^ (2 - (N : ℝ)) :=
      funext fun y ↦ (fundamentalSolution_of_three_le hN3 y).trans (TauCeti.newtonianKernel_def N y)
    rw [hfun]
    exact contDiffAt_const.mul ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz))

/-- Smoothness (`C^∞`) of `fundamentalSolution N` on the punctured space `{0}ᶜ` (`1 ≤ N`). -/
theorem contDiffOn_fundamentalSolution_compl_zero {N : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ ⊤ (fundamentalSolution N) ({0}ᶜ) := fun _ hz ↦
  (contDiffAt_fundamentalSolution hN hz).contDiffWithinAt

/-- Continuity of `fundamentalSolution N` on `{0}ᶜ`. -/
theorem continuousOn_fundamentalSolution_compl_zero (N : ℕ) :
    ContinuousOn (fundamentalSolution N) ({0}ᶜ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact continuousOn_const
  · exact (contDiffOn_fundamentalSolution_compl_zero hN).continuousOn

/-- Local integrability of `fundamentalSolution N` on `ℝ^N` for `1 ≤ N`. -/
theorem locallyIntegrable_fundamentalSolution {N : ℕ} (hN : 1 ≤ N) :
    LocallyIntegrable (fundamentalSolution N) volume := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · rw [funext fundamentalSolution_one]
    exact (continuous_const.mul continuous_norm).locallyIntegrable
  · have hfun : fundamentalSolution 2 =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(1 / (2 * Real.pi)) : ℝ) • Real.log ‖y‖ := by
      ext y; simp [fundamentalSolution_two]
    rw [hfun]
    exact TauCeti.locallyIntegrable_log_norm.smul (-(1 / (2 * Real.pi)) : ℝ)
  · rw [funext (fundamentalSolution_of_three_le hN3)]
    exact TauCeti.locallyIntegrable_newtonianKernel N

/-- Explicit Fréchet derivative of `fundamentalSolution N` away from the origin (`1 ≤ N`):
`D Γ_N(z) = -(1 / (|S^{N - 1}| * ‖z‖ ^ N)) • ⟪z, ·⟫`. -/
theorem hasFDerivAt_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    HasFDerivAt (fundamentalSolution N)
      ((-(1 / (TauCeti.roundSphereVolume (N - 1) * ‖z‖ ^ N))) • innerSL ℝ z) z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · rw [funext fundamentalSolution_one]
    refine ((TauCeti.hasFDerivAt_norm_of_ne hz).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      Nat.sub_self, roundSphereVolume_zero_eq_two, pow_one]; field_simp
  · rw [funext fundamentalSolution_two]
    refine ((TauCeti.hasFDerivAt_log_norm_of_ne hz).const_mul
      (-(1 / (2 * Real.pi)))).congr_fderiv ?_
    ext v; rw [show (2 : ℕ) - 1 = 1 from rfl, roundSphereVolume_one_eq_two_pi]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  · rw [funext (fundamentalSolution_of_three_le hN3)]
    refine (TauCeti.hasFDerivAt_newtonianKernel N (by omega) hz).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      TauCeti.natCast_mul_volume_real_unitBall_eq_roundSphereVolume hN,
      Real.rpow_neg hnorm.le, Real.rpow_natCast]
    field_simp [(TauCeti.roundSphereVolume_pos (N - 1)).ne']

/-- Explicit gradient formula for `fundamentalSolution N` away from the origin (`1 ≤ N`):
`∇ Γ_N(z) = -(1 / (|S^{N - 1}| * ‖z‖ ^ N)) • z`. -/
theorem gradient_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    ∇ (fundamentalSolution N) z =
      -(1 / (TauCeti.roundSphereVolume (N - 1) * ‖z‖ ^ N)) • z := by
  refine ((hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient).trans (neg_smul _ z).symm
  refine (hasFDerivAt_fundamentalSolution hN hz).congr_fderiv ?_; ext v; simp

/-- Operator norm of `fderiv ℝ (fundamentalSolution N) z` away from the origin (`1 ≤ N`):
`‖D Γ_N(z)‖ = 1 / (|S^{N - 1}| * ‖z‖ ^ (N - 1))`. -/
theorem norm_fderiv_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    ‖fderiv ℝ (fundamentalSolution N) z‖ =
      1 / (TauCeti.roundSphereVolume (N - 1) * ‖z‖ ^ (N - 1)) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hS : 0 < TauCeti.roundSphereVolume (N - 1) := TauCeti.roundSphereVolume_pos _
  have hpow : ‖z‖ ^ N = ‖z‖ ^ (N - 1) * ‖z‖ :=
    (congrArg (‖z‖ ^ ·) (Nat.sub_add_cancel hN).symm).trans (pow_succ ‖z‖ (N - 1))
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, gradient_fundamentalSolution hN hz,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hpow]
  field_simp

/-- Norm of the gradient `∇ (fundamentalSolution N) z` away from the origin (`1 ≤ N`):
`‖∇ Γ_N(z)‖ = 1 / (|S^{N - 1}| * ‖z‖ ^ (N - 1))`. -/
theorem norm_gradient_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    ‖∇ (fundamentalSolution N) z‖ =
      1 / (TauCeti.roundSphereVolume (N - 1) * ‖z‖ ^ (N - 1)) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_fderiv_fundamentalSolution hN hz]

/-- Pointwise homogeneous Laplace equation `Δ Γ_N(z) = 0` away from the origin (`1 ≤ N`). -/
theorem laplacian_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    Δ (fundamentalSolution N) z = 0 := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · rw [show fundamentalSolution 1 =
        (-(1 / 2 : ℝ)) • fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ (1 : ℝ)
      from funext fun y ↦ by simp [fundamentalSolution_one],
      laplacian_smul _ ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)),
      TauCeti.laplacian_norm_rpow_of_ne 1 hz, finrank_euclideanSpace_fin]
    norm_num
  · rw [show fundamentalSolution 2 =
        (-(1 / (2 * Real.pi))) • fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖
      from funext fun y ↦ by simp [fundamentalSolution_two],
      laplacian_smul _ ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)),
      TauCeti.laplacian_log_norm_of_ne hz, finrank_euclideanSpace_fin]
    norm_num
  · rw [funext (fundamentalSolution_of_three_le hN3)]
    exact TauCeti.laplacian_newtonianKernel N hz

/-- Harmonicity of `fundamentalSolution N` at every nonzero point `z ≠ 0` (`1 ≤ N`). -/
theorem harmonicAt_fundamentalSolution {N : ℕ} (hN : 1 ≤ N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ≠ 0) :
    HarmonicAt (fundamentalSolution N) z :=
  ⟨contDiffAt_fundamentalSolution hN hz,
    (eventually_ne_nhds hz).mono fun _ hy ↦ laplacian_fundamentalSolution hN hy⟩

/-- Harmonicity of `fundamentalSolution N` on the punctured space `{0}ᶜ` (`1 ≤ N`). -/
theorem harmonicOnNhd_fundamentalSolution_compl_zero {N : ℕ} (hN : 1 ≤ N) :
    HarmonicOnNhd (fundamentalSolution N) ({0}ᶜ) := fun _ hz ↦
  harmonicAt_fundamentalSolution hN hz

end PointwiseAndLocInt

/-! ### 3. Distributional Fundamental-Solution Identity `-Δ Γ_N = δ_0` -/

section DistributionalIdentity

private def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma norm_euclidean_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← lineEquiv.symm.norm_map, lineEquiv_symm_apply, Real.norm_eq_abs]

private lemma integral_abs_mul_deriv_deriv_real {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∫ t : ℝ, (-(1 / 2 : ℝ) * |t|) * (-deriv (deriv ψ) t) = ψ 0 := by
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let R := max M 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hout : ∀ {s : ℝ → ℝ}, tsupport s ⊆ tsupport ψ → s R = 0 ∧ s (-R) = 0 := fun hs ↦ by
    have hMR : M < R := by dsimp [R]; linarith [le_max_left M 0]
    refine ⟨image_eq_zero_of_notMem_tsupport fun ht ↦ ?_,
        image_eq_zero_of_notMem_tsupport fun ht ↦ ?_⟩
    · have hmem := hM (hs ht); rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
      linarith [hmem.2]
    · have hmem := hM (hs ht); rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
      linarith [hmem.1]
  obtain ⟨hψ_R, hψ_negR⟩ := hout Subset.rfl
  obtain ⟨hψ'_R, hψ'_negR⟩ := hout tsupport_deriv_subset
  let F : ℝ → ℝ := fun t ↦ (-(1 / 2 : ℝ) * |t|) * (-deriv (deriv ψ) t)
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hψ2_cont : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv le_rfl
  have hF_cont : Continuous F := (continuous_const.mul continuous_abs).mul hψ2_cont.neg
  have hF_supp : Function.support F ⊆ Icc (-R) R := fun t ht ↦ by
    have hdd : deriv (deriv ψ) t ≠ 0 := fun h0 ↦ ht (by simp [F, h0])
    have hmem := hM (tsupport_deriv_subset (tsupport_deriv_subset (subset_tsupport _ hdd)))
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
    have hMR : M < R := by dsimp [R]; linarith [le_max_left M 0]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have h_whole : ∫ t : ℝ, F t = ∫ t in (-R)..R, F t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ Function.notMem_support.mp (fun hs ↦ ht (hF_supp hs))),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h_split : ∫ t in (-R)..R, F t = (∫ t in (-R)..(0 : ℝ), F t) + ∫ t in (0 : ℝ)..R, F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (-R) 0) (hF_cont.intervalIntegrable 0 R)).symm
  have hibp : ∀ a b : ℝ, ∫ t in a..b, t * deriv (deriv ψ) t =
      b * deriv ψ b - a * deriv ψ a - (ψ b - ψ a) := fun a b ↦ by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := id) (u' := fun _ ↦ 1) (v := deriv ψ) (v' := deriv (deriv ψ))
      (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ (hψ1.differentiable one_ne_zero x).hasDerivAt)
      intervalIntegrable_const (hψ2_cont.intervalIntegrable _ _)
    have h2 : ∫ t in a..b, (1 : ℝ) * deriv ψ t = ψ b - ψ a := by
      simpa using intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ hψ.differentiable (by norm_num) x)
        ((hψ.continuous_deriv (by norm_num)).intervalIntegrable _ _)
    simp only [id_eq] at h1; rw [h1, h2]
  have h_left : ∫ t in (-R)..(0 : ℝ), F t =
      -(1 / 2 : ℝ) * ∫ t in (-R)..(0 : ℝ), t * deriv (deriv ψ) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht; simp only [F, abs_of_nonpos ht.2]; ring
  have h_right : ∫ t in (0 : ℝ)..R, F t =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..R, t * deriv (deriv ψ) t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hR_pos.le] at ht; simp only [F, abs_of_nonneg ht.1]; ring
  rw [h_whole, h_split, h_left, h_right, hibp (-R) 0, hibp 0 R,
    hψ_R, hψ_negR, hψ'_R, hψ'_negR]; ring

/-- For `1 ≤ N` and `φ ∈ C_c^2(ℝ^N)`, `z ↦ fundamentalSolution N z * Δ φ z` is integrable on
`ℝ^N`. -/
theorem integrable_fundamentalSolution_mul_laplacian {N : ℕ} (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z ↦ fundamentalSolution N z * Δ φ z) volume :=
  (locallyIntegrable_fundamentalSolution hN).integrable_smul_right_of_hasCompactSupport
    hφ.continuous_laplacian hφc.laplacian

/-- **Distributional fundamental-solution identity `-Δ Γ_N = δ_0`** (`1 ≤ N`):
for every `φ ∈ C_c^2(ℝ^N)`, `∫ z, fundamentalSolution N z * (-Δ φ z) = φ 0`. -/
theorem integral_fundamentalSolution_mul_neg_laplacian {N : ℕ} (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ z, fundamentalSolution N z * (-Δ φ z) = φ 0 := by
  rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
  · let ψ : ℝ → ℝ := φ ∘ lineEquiv
    have hlap : ∀ t : ℝ, Δ φ (lineEquiv t) = deriv (deriv ψ) t := fun t ↦ by
      have h1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right lineEquiv φ) t
      simp only [Function.comp_apply] at h1; rw [← h1]
      change Δ ψ t = deriv (deriv ψ) t
      rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← lineEquiv.measurePreserving.integral_comp lineEquiv.toHomeomorph.measurableEmbedding,
      show (fun t : ℝ ↦ fundamentalSolution 1 (lineEquiv t) * (-Δ φ (lineEquiv t))) =
        fun t : ℝ ↦ (-(1 / 2 : ℝ) * |t|) * (-deriv (deriv ψ) t) from funext fun t ↦ by
          rw [fundamentalSolution_one, norm_euclidean_one, lineEquiv_apply_zero, hlap t],
      integral_abs_mul_deriv_deriv_real (hφ.comp lineEquiv.contDiff)
        (hφc.comp_homeomorph lineEquiv.toHomeomorph)]
    dsimp [ψ]; simp
  · let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
    let ψ : ℂ → ℝ := φ ∘ e
    have hlap : ∀ w : ℂ, Δ φ (e w) = Δ ψ w := fun w ↦
      (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e φ) w).symm
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
      show (fun w : ℂ ↦ fundamentalSolution 2 (e w) * (-Δ φ (e w))) =
        fun w : ℂ ↦ -(Δ ψ w * TauCeti.planarNewtonianKernel w) from funext fun w ↦ by
          rw [fundamentalSolution_two, TauCeti.planarNewtonianKernel_def, e.norm_map, one_div,
            hlap w]
          ring,
      integral_neg, TauCeti.integral_laplacian_mul_planarNewtonianKernel (hφ.comp e.contDiff)
        (hφc.comp_homeomorph e.toHomeomorph), neg_neg]
    dsimp [ψ]; simp
  · rw [show (fun z : EuclideanSpace ℝ (Fin N) ↦ fundamentalSolution N z * (-Δ φ z)) =
        fun z ↦ -(Δ φ z * TauCeti.newtonianKernel N z) from funext fun z ↦ by
          rw [fundamentalSolution_of_three_le hN3]; ring,
      integral_neg, TauCeti.integral_laplacian_mul_newtonianKernel (by omega) (by omega) hφ hφc,
      neg_neg]

private lemma laplacian_sub_left_eq {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    Δ (fun w ↦ φ (x - w)) z = Δ φ (x - z) := by
  let e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin N))).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin N)) x)
  rw [show (fun w ↦ φ (x - w)) = φ ∘ e from funext fun w ↦ by simp [e, sub_eq_add_neg],
    congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right e φ) z]
  simp [e, sub_eq_add_neg]

/-- Translated-pole integrability: for `1 ≤ N`, `x ∈ ℝ^N`, and `φ ∈ C_c^2(ℝ^N)`,
`y ↦ fundamentalSolution N (x - y) * Δ φ y` is integrable on `ℝ^N`. -/
theorem integrable_fundamentalSolution_sub_mul_laplacian {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦ fundamentalSolution N (x - y) * Δ φ y) volume := by
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ φ (x - w)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft x)
  refine ((integrable_fundamentalSolution_mul_laplacian hN hψ hψc).comp_sub_left x).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply, ψ]
  rw [laplacian_sub_left_eq x φ (x - y), sub_sub_cancel]

/-- Translated-pole distributional identity (`1 ≤ N`): for `x ∈ ℝ^N` and `φ ∈ C_c^2(ℝ^N)`,
`∫ y, fundamentalSolution N (x - y) * (-Δ φ y) = φ x`. -/
theorem integral_fundamentalSolution_sub_mul_neg_laplacian {N : ℕ} (hN : 1 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ y, fundamentalSolution N (x - y) * (-Δ φ y) = φ x := by
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ φ (x - w)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft x)
  have hsub := integral_sub_left_eq_self
    (fun z ↦ fundamentalSolution N z * (-Δ φ (x - z))) volume x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, show (fun z ↦ fundamentalSolution N z * (-Δ φ (x - z))) =
      fun z ↦ fundamentalSolution N z * (-Δ ψ z) from funext fun z ↦ by
        dsimp [ψ]; rw [laplacian_sub_left_eq x φ z],
    integral_fundamentalSolution_mul_neg_laplacian hN hψ hψc]
  simp [ψ]

end DistributionalIdentity

/-! ### 4. Critical `L^{3 N / 4}_c → C^{0, 2 / 3}` Regularity for `2 ≤ N` -/

section HolderTwoThirds

private lemma abs_log_le_add_rpow {t : ℝ} (ht : 0 ≤ t) :
    |Real.log t| ≤ 4 * (t ^ (-(1 / 4 : ℝ)) + t ^ (1 / 4 : ℝ)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · norm_num
  · have hup := Real.log_le_rpow_div ht_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hlow := Real.neg_rpow_div_le_log ht_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [abs_le]; constructor <;>
      linarith [Real.rpow_nonneg ht_pos.le (-(1 / 4 : ℝ)), Real.rpow_nonneg ht_pos.le (1 / 4 : ℝ)]

private lemma memLp_indicator_ball_fundamentalSolution {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MemLp ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator (fundamentalSolution N))
      (ENNReal.ofReal (3 * (N : ℝ) / (3 * (N : ℝ) - 4))) volume := by
  have hNℝ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let qℝ : ℝ := 3 * (N : ℝ) / (3 * (N : ℝ) - 4)
  have hden : 0 < 3 * (N : ℝ) - 4 := by linarith
  have hq_pos : 0 < qℝ := div_pos (by linarith) hden
  have hq0 : ENNReal.ofReal qℝ ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_top : ENNReal.ofReal qℝ ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator (fundamentalSolution N)) volume :=
    (measurable_fundamentalSolution N).aestronglyMeasurable.indicator measurableSet_ball
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top hm,
    ENNReal.toReal_ofReal hq_pos.le]
  suffices hint : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin N) ↦ |fundamentalSolution N z| ^ qℝ)
      (Metric.ball 0 R) volume by
    have hcongr : (∫⁻ z : EuclideanSpace ℝ (Fin N),
          ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
            (fundamentalSolution N) z‖ₑ ^ qℝ) =
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
          ENNReal.ofReal (|fundamentalSolution N z| ^ qℝ) := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
      · rw [indicator_of_mem hz, indicator_of_mem hz, ← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, eNorm_zero,
          ENNReal.zero_rpow_of_pos hq_pos]
    rw [hcongr]
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.hasFiniteIntegral
  rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN3
  · rw [show qℝ = 3 by dsimp [qℝ]; norm_num]
    have hp1 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ (-(3 / 4 : ℝ)))
        (Metric.ball 0 R) volume :=
      integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := 3 / 4)
        (by rw [finrank_euclideanSpace_fin]; norm_num)
        (ae_of_all _ fun z ↦ by simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)])
        (by fun_prop : Measurable _).aestronglyMeasurable
    have hp2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        (Metric.ball 0 R) volume := integrableOn_const measure_ball_ne_top
    let C₀ : ℝ := (4 / (2 * Real.pi)) ^ 3 * 8 * max 1 (R ^ (3 / 4 : ℝ))
    refine ((hp1.add hp2).const_mul C₀).mono'
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
        |fundamentalSolution 2 z| ^ (3 : ℝ)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have hlog := abs_log_le_add_rpow (norm_nonneg z)
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_le : |fundamentalSolution 2 z| ≤
        (4 / (2 * Real.pi)) * (‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ)) := by
      rw [fundamentalSolution_two, abs_mul, abs_neg, one_div, abs_inv, abs_of_pos hpi_pos]
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)
    have hcube : (‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ)) ^ 3 ≤
        8 * (‖z‖ ^ (-(3 / 4 : ℝ)) + R ^ (3 / 4 : ℝ)) := by
      set a := ‖z‖ ^ (-(1 / 4 : ℝ)); set b := ‖z‖ ^ (1 / 4 : ℝ)
      have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg z) _
      have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg z) _
      have ha3 : a ^ 3 = ‖z‖ ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (norm_nonneg z)]; norm_num
      have hb3 : b ^ 3 ≤ R ^ (3 / 4 : ℝ) := by
        have hb3_eq : b ^ 3 = ‖z‖ ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast b 3, ← Real.rpow_mul (norm_nonneg z)]; norm_num
        rw [hb3_eq]
        exact Real.rpow_le_rpow (norm_nonneg z) hzR.le (by norm_num)
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg (a - b)) (add_nonneg ha hb)]
    dsimp only [Pi.add_apply]
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    have hsum : ‖z‖ ^ (-(3 / 4 : ℝ)) + R ^ (3 / 4 : ℝ) ≤
        max 1 (R ^ (3 / 4 : ℝ)) * (‖z‖ ^ (-(3 / 4 : ℝ)) + 1) := by
      nlinarith [le_max_left 1 (R ^ (3 / 4 : ℝ)), le_max_right 1 (R ^ (3 / 4 : ℝ)),
        Real.rpow_nonneg (norm_nonneg z) (-(3 / 4 : ℝ))]
    calc |fundamentalSolution 2 z| ^ 3
        ≤ ((4 / (2 * Real.pi)) * (‖z‖ ^ (-(1 / 4 : ℝ)) + ‖z‖ ^ (1 / 4 : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hk_le 3
      _ ≤ (4 / (2 * Real.pi)) ^ 3 * (8 * (‖z‖ ^ (-(3 / 4 : ℝ)) + R ^ (3 / 4 : ℝ))) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ C₀ * (‖z‖ ^ (-(3 / 4 : ℝ)) + 1) := by
          dsimp [C₀]
          calc (4 / (2 * Real.pi)) ^ 3 * (8 * (‖z‖ ^ (-(3 / 4 : ℝ)) + R ^ (3 / 4 : ℝ)))
              = ((4 / (2 * Real.pi)) ^ 3 * 8) * (‖z‖ ^ (-(3 / 4 : ℝ)) + R ^ (3 / 4 : ℝ)) := by
                  ring
            _ ≤ ((4 / (2 * Real.pi)) ^ 3 * 8) *
                  (max 1 (R ^ (3 / 4 : ℝ)) * (‖z‖ ^ (-(3 / 4 : ℝ)) + 1)) :=
                  mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = (4 / (2 * Real.pi)) ^ 3 * 8 * max 1 (R ^ (3 / 4 : ℝ)) *
                  (‖z‖ ^ (-(3 / 4 : ℝ)) + 1) := by ring
  · have hN3ℝ : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    let c_N : ℝ := ((N : ℝ) * ((N : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
    have hc_pos : 0 < c_N := inv_pos.mpr
      (mul_pos (mul_pos (by positivity) (by linarith)) (TauCeti.volume_real_unitBall_pos N))
    have hα : ((N : ℝ) - 2) * qℝ < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [finrank_euclideanSpace_fin]
      have hrew : ((N : ℝ) - 2) * qℝ = (((N : ℝ) - 2) * (3 * (N : ℝ))) / (3 * (N : ℝ) - 4) := by
        dsimp [qℝ]; ring
      rw [hrew, div_lt_iff₀ hden]; nlinarith
    refine integrableOn_ball_of_norm_le_rpow (by rw [finrank_euclideanSpace_fin]; omega)
      (C := c_N ^ qℝ) (α := ((N : ℝ) - 2) * qℝ) hα ?_
      ((measurable_fundamentalSolution N).norm.pow_const qℝ).aestronglyMeasurable
    filter_upwards with z
    rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
      abs_of_pos hc_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
      Real.mul_rpow hc_pos.le (Real.rpow_nonneg (norm_nonneg z) _),
      ← Real.rpow_mul (norm_nonneg z), show (2 - (N : ℝ)) * qℝ = -(((N : ℝ) - 2) * qℝ) by ring]

private lemma holderConjugate_critical {N : ℕ} (hN : 2 ≤ N) :
    (ENNReal.ofReal (3 * (N : ℝ) / (3 * (N : ℝ) - 4))).HolderConjugate
      (ENNReal.ofReal (3 * (N : ℝ) / 4)) := by
  have hNℝ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpq : (3 * (N : ℝ) / 4).HolderConjugate (3 * (N : ℝ) / (3 * (N : ℝ) - 4)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp [(by linarith : 0 < 3 * (N : ℝ) - 4).ne', (by linarith : (3 * (N : ℝ)) ≠ 0)]
    ring
  exact hpq.symm.ennrealOfReal

private lemma integrable_fundamentalSolution_sub_mul_of_memLp {N : ℕ} (hN : 2 ≤ N)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hgc : HasCompactSupport g)
    (hg : MemLp g (ENNReal.ofReal (3 * (N : ℝ) / 4)) volume)
    (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun y ↦ fundamentalSolution N (x - y) * g y) volume := by
  let q : ℝ≥0∞ := ENNReal.ofReal (3 * (N : ℝ) / (3 * (N : ℝ) - 4))
  have : q.HolderConjugate (ENNReal.ofReal (3 * (N : ℝ) / 4)) := holderConjugate_critical hN
  obtain ⟨M, hM⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max M 0 + ‖x‖ + 1
  have hker_x : MemLp (fun y ↦ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R).indicator
      (fundamentalSolution N) (x - y)) q volume :=
    (memLp_indicator_ball_fundamentalSolution hN R).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  refine (hker_x.integrable_mul hg).congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : g y = 0
  · simp [hy]
  · have hyM : ‖y‖ ≤ M := mem_closedBall_zero_iff.mp (hM (subset_tsupport g hy))
    have hxy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := by
      rw [mem_ball_zero_iff]; dsimp [R]; linarith [norm_sub_le x y, le_max_left M 0]
    simp [indicator_of_mem hxy]

private lemma exists_unitScale_diffKernel_bound {N : ℕ} (hN : 2 ≤ N) :
    let q : ℝ≥0∞ := ENNReal.ofReal (3 * (N : ℝ) / (3 * (N : ℝ) - 4))
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ = 1 →
      MemLp (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u)) q volume ∧
      (eLpNorm (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u))
        q volume).toReal ≤ C_N := by
  have hN1 : 1 ≤ N := by omega
  have hNℝ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let qℝ : ℝ := 3 * (N : ℝ) / (3 * (N : ℝ) - 4)
  have hden : 0 < 3 * (N : ℝ) - 4 := by linarith
  have hq_pos : 0 < qℝ := div_pos (by linarith) hden
  have hq1 : 1 < qℝ := by dsimp [qℝ]; rw [one_lt_div hden]; linarith
  have hq0 : ENNReal.ofReal qℝ ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_top : ENNReal.ofReal qℝ ≠ ∞ := ENNReal.ofReal_ne_top
  let q : ℝ≥0∞ := ENNReal.ofReal qℝ
  have : Fact (1 ≤ q) := ⟨by rw [ENNReal.one_le_ofReal]; exact hq1.le⟩
  let K_b2 : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball 0 2).indicator (fundamentalSolution N)
  let K_b3 : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball 0 3).indicator (fundamentalSolution N)
  have hm_b2 : MemLp K_b2 q volume := memLp_indicator_ball_fundamentalSolution hN 2
  have hm_b3 : MemLp K_b3 q volume := memLp_indicator_ball_fundamentalSolution hN 3
  let A_N : ℝ := (2 : ℝ) ^ (N - 1) / TauCeti.roundSphereVolume (N - 1)
  have hA_pos : 0 < A_N := div_pos (by positivity) (TauCeti.roundSphereVolume_pos _)
  have hexp_tail : (1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1) =
      -((N : ℝ) / (3 * (N : ℝ) - 4)) - 1 := by
    suffices hmul : ((1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1)) * (3 * (N : ℝ) - 4) =
        (-((N : ℝ) / (3 * (N : ℝ) - 4)) - 1) * (3 * (N : ℝ) - 4) from
      mul_right_cancel₀ hden.ne' hmul
    have hlhs : ((1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1)) * (3 * (N : ℝ) - 4) =
        (1 - (N : ℝ)) * (3 * (N : ℝ)) + ((N : ℝ) - 1) * (3 * (N : ℝ) - 4) := by
      dsimp [qℝ]; rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']
    have hrhs : (-((N : ℝ) / (3 * (N : ℝ) - 4)) - 1) * (3 * (N : ℝ) - 4) =
        -(N : ℝ) - (3 * (N : ℝ) - 4) := by
      rw [sub_mul, neg_mul, div_mul_cancel₀ _ hden.ne', one_mul]
    rw [hlhs, hrhs]; ring
  have hs_lt : (1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1) < -1 := by
    rw [hexp_tail]; linarith [div_pos (by positivity : (0 : ℝ) < N) hden]
  let tailVal : ℝ := TauCeti.roundSphereVolume (N - 1) *
    (A_N ^ qℝ * (-(2 : ℝ) ^ (-((N : ℝ) / (3 * (N : ℝ) - 4))) /
      (-((N : ℝ) / (3 * (N : ℝ) - 4)))))
  have htail_pos : 0 < tailVal := by
    dsimp [tailVal]
    exact mul_pos (TauCeti.roundSphereVolume_pos _)
      (mul_pos (Real.rpow_pos_of_pos hA_pos _)
        (div_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
          (neg_neg_of_pos (div_pos (by positivity) hden))))
  let C_N : ℝ :=
    (eLpNorm K_b2 q volume).toReal + (eLpNorm K_b3 q volume).toReal + tailVal ^ (1 / qℝ) + 1
  refine ⟨C_N, by dsimp [C_N]; positivity, fun u hu ↦ ?_⟩
  let K_near2 : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball 0 2).indicator fun w ↦ fundamentalSolution N (w - u)
  let K_far : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball 0 2)ᶜ.indicator fun w ↦
      fundamentalSolution N w - fundamentalSolution N (w - u)
  have hm3_sub : MemLp (fun w ↦ K_b3 (w - u)) q volume :=
    hm_b3.comp_measurePreserving (measurePreserving_sub_right volume u)
  have hdom_m2 : ∀ w : EuclideanSpace ℝ (Fin N), ‖K_near2 w‖ ≤ ‖K_b3 (w - u)‖ := fun w ↦ by
    by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2
    · have hw3 : w - u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 3 := by
        rw [mem_ball_zero_iff] at hw ⊢; linarith [norm_sub_le w u]
      simp [K_near2, K_b3, indicator_of_mem hw, indicator_of_mem hw3]
    · simp [K_near2, indicator_of_notMem hw]
  have hm2 : MemLp K_near2 q volume :=
    hm3_sub.norm.mono'
      (((measurable_fundamentalSolution N).comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall hdom_m2)
  have hnorm_m2 : eLpNorm K_near2 q volume ≤ eLpNorm K_b3 q volume :=
    (eLpNorm_mono hm2.aestronglyMeasurable hdom_m2).trans_eq
      (eLpNorm_comp_measurePreserving hm_b3.aestronglyMeasurable
        (measurePreserving_sub_right volume u))
  have hfar_pt : ∀ w : EuclideanSpace ℝ (Fin N), 2 ≤ ‖w‖ →
      |fundamentalSolution N w - fundamentalSolution N (w - u)| ≤
        A_N * ‖w‖ ^ (1 - (N : ℝ)) := fun w hw ↦ by
    let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall w 1
    have hB_norm : ∀ z ∈ B, ‖w‖ / 2 ≤ ‖z‖ := fun z hz ↦ by
      have h1 : ‖z - w‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
      have h2 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      rw [norm_sub_rev] at h1; linarith
    have hB_ne : ∀ z ∈ B, z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hB_norm z hz))
    have hbound : ∀ z ∈ B, ‖fderiv ℝ (fundamentalSolution N) z‖ ≤
        A_N * ‖w‖ ^ (1 - (N : ℝ)) := fun z hz ↦ by
      rw [norm_fderiv_fundamentalSolution hN1 (hB_ne z hz)]
      have hw_pos : 0 < ‖w‖ := by linarith
      have hpow_le : (‖w‖ / 2) ^ (N - 1) ≤ ‖z‖ ^ (N - 1) :=
        pow_le_pow_left₀ (by positivity) (hB_norm z hz) (N - 1)
      have hS_pos : 0 < TauCeti.roundSphereVolume (N - 1) := TauCeti.roundSphereVolume_pos _
      calc 1 / (TauCeti.roundSphereVolume (N - 1) * ‖z‖ ^ (N - 1))
          ≤ 1 / (TauCeti.roundSphereVolume (N - 1) * (‖w‖ / 2) ^ (N - 1)) :=
            one_div_le_one_div_of_le (mul_pos hS_pos (pow_pos (half_pos hw_pos) _))
              (mul_le_mul_of_nonneg_left hpow_le hS_pos.le)
        _ = A_N * (‖w‖ ^ (N - 1))⁻¹ := by
            dsimp [A_N]; rw [div_pow]; field_simp [hS_pos.ne', (pow_pos hw_pos (N - 1)).ne']
        _ = A_N * ‖w‖ ^ (1 - (N : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast ‖w‖ (N - 1), ← Real.rpow_neg hw_pos.le,
              Nat.cast_sub hN1, Nat.cast_one]
            ring_nf
    have hwu_mem : w - u ∈ B := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hu]
    simpa [Real.norm_eq_abs, sub_sub_cancel_left, hu] using
      (convex_closedBall w 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hasFDerivAt_fundamentalSolution hN1 (hB_ne z hz)).differentiableAt)
        hbound hwu_mem (mem_closedBall_self zero_le_one)
  have hfar_lint : ∫⁻ w, ‖K_far w‖ₑ ^ qℝ ≤ ENNReal.ofReal tailVal := by
    have hmeas_compl : MeasurableSet ({w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖}) :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have hset_eq : (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ =
        {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖} := by ext w; simp
    calc ∫⁻ w, ‖K_far w‖ₑ ^ qℝ
        ≤ ∫⁻ w in {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖},
            ENNReal.ofReal ((A_N * ‖w‖ ^ (1 - (N : ℝ))) ^ qℝ) := by
          rw [← lintegral_indicator hmeas_compl]
          refine lintegral_mono fun w ↦ ?_
          by_cases hw : 2 ≤ ‖w‖
          · have hw_set : w ∈ {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖} := hw
            have hw_compl : w ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ :=
              hset_eq.symm ▸ hw_set
            dsimp only [K_far]
            rw [indicator_of_mem hw_compl, indicator_of_mem hw_set, ← ofReal_norm,
              Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (abs_nonneg _) (hfar_pt w hw) hq_pos.le)
          · have hw_not_set : w ∉ {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖} := hw
            have hw_not_compl : w ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ :=
              hset_eq.symm ▸ hw_not_set
            dsimp only [K_far]
            rw [indicator_of_notMem hw_not_compl, indicator_of_notMem hw_not_set,
              eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
      _ = ENNReal.ofReal tailVal := by
          let g_rad : ℝ → ℝ := fun r ↦ (A_N * r ^ (1 - (N : ℝ))) ^ qℝ
          have hrad_congr : EqOn (fun r : ℝ ↦ g_rad r * r ^ (N - 1))
              (fun r : ℝ ↦ A_N ^ qℝ * r ^ ((1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1))) (Ioi 2) :=
            fun r (hr : 2 < r) ↦ by
              have hr_pos : 0 < r := by linarith
              dsimp [g_rad]
              rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hr_pos.le _),
                ← Real.rpow_mul hr_pos.le, mul_assoc, ← Real.rpow_natCast r (N - 1),
                ← Real.rpow_add hr_pos, Nat.cast_sub hN1, Nat.cast_one]
          have hg_int : IntegrableOn (fun r : ℝ ↦ g_rad r * r ^ (N - 1)) (Ioi 2) volume :=
            IntegrableOn.congr_fun
              ((integrableOn_Ioi_rpow_of_lt hs_lt zero_lt_two).const_mul (A_N ^ qℝ))
              (fun r hr ↦ (hrad_congr hr).symm) measurableSet_Ioi
          have hg_eucl : IntegrableOn (fun w : EuclideanSpace ℝ (Fin N) ↦ g_rad ‖w‖)
              {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖} volume := by
            have hind : Integrable (fun w : EuclideanSpace ℝ (Fin N) ↦
                (Ici (2 : ℝ)).indicator g_rad ‖w‖) volume := by
              rw [TauCeti.integrable_norm_comp_iff hN1]
              have heq : EqOn (fun r : ℝ ↦ (Ici (2 : ℝ)).indicator g_rad r * r ^ (N - 1))
                  ((Ici 2).indicator fun r : ℝ ↦ g_rad r * r ^ (N - 1)) (Ioi 0) := fun r _ ↦ by
                by_cases hr2 : 2 ≤ r <;> simp [indicator, hr2]
              rw [integrableOn_congr_fun heq measurableSet_Ioi]
              refine ((integrable_indicator_iff measurableSet_Ici).mpr ?_).mono_measure
                Measure.restrict_le_self
              change Integrable (fun r ↦ g_rad r * r ^ (N - 1)) (volume.restrict (Ici 2))
              rw [← restrict_Ioi_eq_restrict_Ici (μ := volume) (a := (2 : ℝ))]
              exact hg_int
            exact (integrable_indicator_iff hmeas_compl).mp (hind.congr
              (Eventually.of_forall fun w ↦ by by_cases hw : 2 ≤ ‖w‖ <;> simp [indicator, hw]))
          have hnn : 0 ≤ᵐ[volume.restrict {w : EuclideanSpace ℝ (Fin N) | 2 ≤ ‖w‖}]
              fun w : EuclideanSpace ℝ (Fin N) ↦ g_rad ‖w‖ :=
            Eventually.of_forall fun w ↦
              Real.rpow_nonneg (mul_nonneg hA_pos.le (Real.rpow_nonneg (norm_nonneg w) _)) _
          have hexp1 : (1 - (N : ℝ)) * qℝ + ((N : ℝ) - 1) + 1 =
              -((N : ℝ) / (3 * (N : ℝ) - 4)) := by linarith [hexp_tail]
          rw [← ofReal_integral_eq_lintegral_ofReal hg_eucl hnn,
            TauCeti.setIntegral_compl_ball_norm_comp hN1 g_rad zero_lt_two,
            setIntegral_congr_fun measurableSet_Ioi hrad_congr, integral_const_mul,
            integral_Ioi_rpow_of_lt hs_lt zero_lt_two, hexp1]
  have hm_far_meas : AEStronglyMeasurable K_far volume :=
    ((measurable_fundamentalSolution N).sub
      ((measurable_fundamentalSolution N).comp
        (measurable_id.sub measurable_const))).aestronglyMeasurable.indicator
          measurableSet_ball.compl
  have hm_far : MemLp K_far q volume := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top hm_far_meas,
      ENNReal.toReal_ofReal hq_pos.le]
    exact hfar_lint.trans_lt ENNReal.ofReal_lt_top
  have hnorm_far : eLpNorm K_far q volume ≤ ENNReal.ofReal (tailVal ^ (1 / qℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hm_far_meas,
      ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.ofReal_rpow_of_pos htail_pos]
    exact ENNReal.rpow_le_rpow hfar_lint (by positivity)
  have hdecomp : (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u)) =
      K_b2 - K_near2 + K_far := by
    ext w
    dsimp only [Pi.add_apply, Pi.sub_apply, K_b2, K_near2, K_far]
    by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2
    · have hnw : w ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ := fun hc ↦ hc hw
      rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_notMem hnw, add_zero]
    · have hcw : w ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ := hw
      rw [indicator_of_notMem hw, indicator_of_notMem hw, indicator_of_mem hcw, sub_zero, zero_add]
  have hm_tot : MemLp (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u))
      q volume := by rw [hdecomp]; exact (hm_b2.sub hm2).add hm_far
  have htri1 : eLpNorm (K_b2 - K_near2 + K_far) q volume ≤
      eLpNorm (K_b2 - K_near2) q volume + eLpNorm K_far q volume :=
    eLpNorm_add_le Fact.out
  have htri2 : eLpNorm (K_b2 - K_near2) q volume ≤
      eLpNorm K_b2 q volume + eLpNorm K_near2 q volume :=
    eLpNorm_sub_le Fact.out
  have hle_enn : eLpNorm (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u))
      q volume ≤ eLpNorm K_b2 q volume + eLpNorm K_b3 q volume +
        ENNReal.ofReal (tailVal ^ (1 / qℝ)) := by
    rw [hdecomp]
    exact htri1.trans (add_le_add (htri2.trans (add_le_add le_rfl hnorm_m2)) hnorm_far)
  have hfin : eLpNorm K_b2 q volume + eLpNorm K_b3 q volume +
      ENNReal.ofReal (tailVal ^ (1 / qℝ)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hm_b2.eLpNorm_lt_top.ne, hm_b3.eLpNorm_lt_top.ne⟩,
        ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hfin hle_enn
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨hm_b2.eLpNorm_lt_top.ne, hm_b3.eLpNorm_lt_top.ne⟩)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hm_b2.eLpNorm_lt_top.ne hm_b3.eLpNorm_lt_top.ne,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact ⟨hm_tot, by dsimp [C_N]; linarith⟩

private lemma diffKernel_scale_ae {N : ℕ} (hN : 2 ≤ N) {x₁ x₂ : EuclideanSpace ℝ (Fin N)}
    (hx : x₁ ≠ x₂) :
    let r := ‖x₁ - x₂‖
    let u := r⁻¹ • (x₁ - x₂)
    (fun y ↦ fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) =ᵐ[volume]
      fun y ↦ r ^ (2 - (N : ℝ)) *
        (fundamentalSolution N (r⁻¹ • (x₁ - y)) -
          fundamentalSolution N (r⁻¹ • (x₁ - y) - u)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let r := ‖x₁ - x₂‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let u := r⁻¹ • (x₁ - x₂)
  filter_upwards [volume.ae_ne x₁, volume.ae_ne x₂] with y hy₁ hy₂
  let w := r⁻¹ • (x₁ - y)
  have hw_eq : x₁ - y = r • w := (smul_inv_smul₀ hr.ne' (x₁ - y)).symm
  have hwu_eq : x₂ - y = r • (w - u) := by
    have h1 : r • (w - u) = (x₁ - y) - (x₁ - x₂) := by
      dsimp [w, u]
      rw [smul_sub, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne']
    rw [h1]; abel
  change fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y) =
    r ^ (2 - (N : ℝ)) * (fundamentalSolution N w - fundamentalSolution N (w - u))
  rw [hw_eq, hwu_eq]
  rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN3
  · rw [show (2 : ℝ) - (2 : ℕ) = 0 by norm_num, Real.rpow_zero, one_mul]
    have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hy₁.symm)
    have hwu_ne : w - u ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hy₂.symm (by rw [hwu_eq, h0, smul_zero])
    rw [fundamentalSolution_two, fundamentalSolution_two, fundamentalSolution_two,
      fundamentalSolution_two, norm_smul (r : ℝ) w, norm_smul (r : ℝ) (w - u),
      Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hw_ne),
      Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hwu_ne)]
    ring
  · rw [fundamentalSolution_of_three_le hN3, fundamentalSolution_of_three_le hN3,
      fundamentalSolution_of_three_le hN3, fundamentalSolution_of_three_le hN3,
      TauCeti.newtonianKernel_smul N r w, TauCeti.newtonianKernel_smul N r (w - u),
      Real.norm_of_nonneg hr.le]
    ring

/-- **Global `C^{0, 2 / 3}` Hölder continuity and distributional Poisson equation** for `2 ≤ N`
and `g ∈ L^{3 N / 4}_c(ℝ^N)`. -/
theorem exists_holderWith_newtonianPotential_two_thirds {N : ℕ} (hN : 2 ≤ N) :
    let p : ℝ≥0∞ := ENNReal.ofReal (3 * (N : ℝ) / 4)
    ∃ C_N > 0, ∀ (g : EuclideanSpace ℝ (Fin N) → ℝ),
      HasCompactSupport g → MemLp g p volume →
        (∀ x, Integrable (fun y ↦ fundamentalSolution N (x - y) * g y) volume) ∧
        (∀ x₁ x₂, |newtonianPotential N g x₁ - newtonianPotential N g x₂| ≤
          C_N * (eLpNorm g p volume).toReal * ‖x₁ - x₂‖ ^ (2 / 3 : ℝ)) ∧
        HolderWith (C_N * (eLpNorm g p volume).toReal).toNNReal (2 / 3 : ℝ≥0)
          (newtonianPotential N g) ∧
        (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          Integrable (fun x ↦ newtonianPotential N g x * Δ φ x) volume ∧
          ∫ x, newtonianPotential N g x * (-Δ φ x) = ∫ x, g x * φ x) := by
  have hN1 : 1 ≤ N := by omega
  have hNℝ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let p : ℝ≥0∞ := ENNReal.ofReal (3 * (N : ℝ) / 4)
  let qℝ : ℝ := 3 * (N : ℝ) / (3 * (N : ℝ) - 4)
  let q : ℝ≥0∞ := ENNReal.ofReal qℝ
  have hden : 0 < 3 * (N : ℝ) - 4 := by linarith
  have hq_pos : 0 < qℝ := div_pos (by linarith) hden
  have : q.HolderConjugate p := holderConjugate_critical hN
  obtain ⟨C_N, hC_pos, hunit⟩ := exists_unitScale_diffKernel_bound hN
  refine ⟨C_N, hC_pos, fun g hgc hg ↦ ?_⟩
  have hint_pt : ∀ x, Integrable (fun y ↦ fundamentalSolution N (x - y) * g y) volume :=
    integrable_fundamentalSolution_sub_mul_of_memLp hN hgc hg
  have hholder_pt : ∀ x₁ x₂, |newtonianPotential N g x₁ - newtonianPotential N g x₂| ≤
      C_N * (eLpNorm g p volume).toReal * ‖x₁ - x₂‖ ^ (2 / 3 : ℝ) := fun x₁ x₂ ↦ by
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    let r := ‖x₁ - x₂‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    let u := r⁻¹ • (x₁ - x₂)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    obtain ⟨hm_unit, hnorm_unit⟩ := hunit u hu
    let K_dil : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
      fundamentalSolution N (r⁻¹ • z) - fundamentalSolution N (r⁻¹ • z - u)
    have hnorm_dil : eLpNorm K_dil q volume =
        ENNReal.ofReal (r ^ ((N : ℝ) / qℝ)) *
          eLpNorm (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u)) q volume := by
      simpa [K_dil, abs_of_pos hr, finrank_euclideanSpace_fin, q,
        ENNReal.toReal_ofReal hq_pos.le] using
        Measure.eLpNorm_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin N)))
          (fun w ↦ fundamentalSolution N w - fundamentalSolution N (w - u)) hr.ne' q
    have hm_dil : MemLp K_dil q volume := by
      rw [memLp_iff, hnorm_dil]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm_unit.eLpNorm_lt_top
    let K_tr : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ K_dil (x₁ - y)
    have hnorm_tr : eLpNorm K_tr q volume = eLpNorm K_dil q volume :=
      eLpNorm_comp_measurePreserving hm_dil.aestronglyMeasurable
        (Measure.measurePreserving_sub_left volume x₁)
    let K_scaled : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ r ^ (2 - (N : ℝ)) * K_tr y
    have hae_diff : (fun y ↦ fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y))
        =ᵐ[volume] K_scaled := diffKernel_scale_ae hN hx
    have hnorm_scaled : (eLpNorm (fun y ↦
          fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) q volume).toReal ≤
        C_N * r ^ (2 / 3 : ℝ) := by
      rw [eLpNorm_congr_ae hae_diff]
      have hsmul : K_scaled = (r ^ (2 - (N : ℝ))) • K_tr := rfl
      rw [hsmul, eLpNorm_const_smul, hnorm_tr, hnorm_dil, ENNReal.toReal_mul,
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg hr.le _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← mul_assoc, ← Real.rpow_add hr]
      have hexp : 2 - (N : ℝ) + (N : ℝ) / qℝ = 2 / 3 := by
        dsimp [qℝ]; field_simp [(by linarith : (0 : ℝ) < N).ne', hden.ne']; ring
      rw [hexp, mul_comm (r ^ (2 / 3 : ℝ))]
      exact mul_le_mul_of_nonneg_right hnorm_unit (Real.rpow_nonneg hr.le _)
    rw [newtonianPotential_apply, newtonianPotential_apply,
      ← integral_sub (hint_pt x₁) (hint_pt x₂),
      show (fun y ↦ fundamentalSolution N (x₁ - y) * g y -
          fundamentalSolution N (x₂ - y) * g y) =
        fun y ↦ (fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) * g y
        from funext fun y ↦ by ring]
    have hholder := TauCeti.enorm_integral_mul_le (μ := volume) (p := q) (q := p)
      (u := fun y ↦ fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) (v := g)
    have hK_fin : eLpNorm (fun y ↦
        fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) q volume ≠ ∞ := by
      rw [eLpNorm_congr_ae hae_diff]
      exact ((hm_dil.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x₁)).const_mul _).eLpNorm_lt_top.ne
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK_fin hg.eLpNorm_lt_top.ne) hholder
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_mul] at htoReal
    calc |∫ y, (fundamentalSolution N (x₁ - y) - fundamentalSolution N (x₂ - y)) * g y|
        ≤ (eLpNorm (fun y ↦ fundamentalSolution N (x₁ - y) -
            fundamentalSolution N (x₂ - y)) q volume).toReal * (eLpNorm g p volume).toReal :=
          htoReal
      _ ≤ (C_N * r ^ (2 / 3 : ℝ)) * (eLpNorm g p volume).toReal :=
          mul_le_mul_of_nonneg_right hnorm_scaled ENNReal.toReal_nonneg
      _ = C_N * (eLpNorm g p volume).toReal * ‖x₁ - x₂‖ ^ (2 / 3 : ℝ) := by dsimp [r]; ring
  have hholder_with : HolderWith (C_N * (eLpNorm g p volume).toReal).toNNReal
      (2 / 3 : ℝ≥0) (newtonianPotential N g) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x₁ _ x₂ _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (mul_nonneg hC_pos.le ENNReal.toReal_nonneg)]
    simpa using hholder_pt x₁ x₂
  have hpot_cont : Continuous (newtonianPotential N g) :=
    hholder_with.continuous (by norm_num : (0 : ℝ≥0) < (2 / 3 : ℝ≥0))
  refine ⟨hint_pt, hholder_pt, hholder_with, fun φ hφ hφc ↦ ?_⟩
  refine ⟨(hpot_cont.mul hφ.continuous_laplacian).integrable_of_hasCompactSupport
    hφc.laplacian.mul_left, ?_⟩
  obtain ⟨M_g, hM_g⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M_φ, hM_φ⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  let R_tot : ℝ := max M_φ 0 + max M_g 0 + 1
  let K_cut : EuclideanSpace ℝ (Fin N) → ℝ :=
    (Metric.ball 0 R_tot).indicator (fundamentalSolution N)
  have hK_cut_mem : MemLp K_cut q volume :=
    memLp_indicator_ball_fundamentalSolution hN R_tot
  let χ_φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖Δ φ x‖
  have hχ_int : Integrable χ_φ volume :=
    hφ.continuous_laplacian.norm.integrable_of_hasCompactSupport hφc.laplacian.norm
  let F_prod : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z ↦ K_cut (z.1 - z.2) * g z.2 * (-Δ φ z.1)
  have hF_eq : ∀ x y, fundamentalSolution N (x - y) * g y * (-Δ φ x) = F_prod (x, y) :=
    fun x y ↦ by
      dsimp [F_prod, K_cut]
      by_cases hg0 : g y = 0
      · simp [hg0]
      by_cases hΔ0 : Δ φ x = 0
      · simp [hΔ0]
      have hyM : ‖y‖ ≤ M_g := mem_closedBall_zero_iff.mp (hM_g (subset_tsupport g hg0))
      have hxM : ‖x‖ ≤ M_φ := mem_closedBall_zero_iff.mp
        (hM_φ (TauCeti.tsupport_laplacian_subset (f := φ) (subset_tsupport _ hΔ0)))
      have hxy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_tot := by
        rw [mem_ball_zero_iff]; dsimp [R_tot]
        linarith [norm_sub_le x y, le_max_left M_φ 0, le_max_left M_g 0]
      rw [indicator_of_mem hxy]
  have hF_meas : AEStronglyMeasurable F_prod (volume.prod volume) :=
    ((((measurable_fundamentalSolution N).indicator measurableSet_ball).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd).mul
      (hφ.continuous_laplacian.neg.comp continuous_fst).aestronglyMeasurable
  have hF_int : Integrable F_prod (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    have hslice : ∀ x, Integrable (fun y ↦ F_prod (x, y)) volume := fun x ↦
      ((hK_cut_mem.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul hg).mul_const (-Δ φ x)
    refine ⟨Eventually.of_forall hslice, ?_⟩
    refine (hχ_int.const_mul ((eLpNorm K_cut q volume).toReal *
      (eLpNorm g p volume).toReal)).mono'
      (AEStronglyMeasurable.integral_prod_right' hF_meas.norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ y, ‖F_prod (x, y)‖) = (∫ y, ‖K_cut (x - y)‖ * ‖g y‖) * χ_φ x by
        dsimp [χ_φ]; rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [F_prod])]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hh := TauCeti.enorm_integral_mul_le (μ := volume) (p := q) (q := p)
      (u := fun y ↦ ‖K_cut (x - y)‖) (v := fun y ↦ ‖g y‖)
    have hK_x : MemLp (fun y ↦ K_cut (x - y)) q volume :=
      hK_cut_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have heK : eLpNorm (fun y ↦ K_cut (x - y)) q volume = eLpNorm K_cut q volume :=
      eLpNorm_comp_measurePreserving hK_cut_mem.aestronglyMeasurable
        (Measure.measurePreserving_sub_left volume x)
    rw [eLpNorm_norm _ hK_x.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable,
      heK] at hh
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK_cut_mem.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hh
    have hnn_int : 0 ≤ ∫ y, ‖K_cut (x - y)‖ * ‖g y‖ :=
      integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rwa [Real.eNorm_eq_ofReal hnn_int, ENNReal.toReal_ofReal hnn_int, ENNReal.toReal_mul] at hto
  calc ∫ x, newtonianPotential N g x * (-Δ φ x)
      = ∫ x, ∫ y, F_prod (x, y) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [newtonianPotential_apply, ← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ hF_eq x y)
    _ = ∫ y, ∫ x, F_prod (x, y) := integral_integral_swap hF_int
    _ = ∫ y, g y * ∫ x, fundamentalSolution N (y - x) * (-Δ φ x) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [show (fun x ↦ F_prod (x, y)) =
              fun x ↦ g y * (fundamentalSolution N (y - x) * (-Δ φ x)) from funext fun x ↦ by
                rw [← hF_eq x y, fundamentalSolution_sub_comm x y]; ring,
            integral_const_mul]
    _ = ∫ y, g y * φ y := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [integral_fundamentalSolution_sub_mul_neg_laplacian hN1 y hφ hφc]

end HolderTwoThirds

/-! ### 5. Global `L^1_c → C^1` Regularity in Dimension `N = 1` -/

section DimensionOne

private def signKernelOne (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if y 0 < x 0 then 1 else if x 0 < y 0 then -1 else 0

private lemma abs_signKernelOne_le_one (x y : EuclideanSpace ℝ (Fin 1)) :
    |signKernelOne x y| ≤ 1 := by
  unfold signKernelOne; split_ifs <;> norm_num

/-- Pointwise integrability of `y ↦ fundamentalSolution 1 (x - y) * g y` for `g ∈ L^1_c(ℝ^1)`. -/
theorem integrable_fundamentalSolution_one_sub_mul
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun y ↦ fundamentalSolution 1 (x - y) * g y) volume := by
  obtain ⟨M, hM⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  let B : ℝ := (1 / 2 : ℝ) * (‖x‖ + max M 0)
  refine (hg.norm.const_mul B).mono'
    (((measurable_fundamentalSolution 1).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  change ‖fundamentalSolution 1 (x - y) * g y‖ ≤ B * ‖g y‖
  by_cases hy : g y = 0
  · simp [hy]
  · have hyM : ‖y‖ ≤ max M 0 :=
      (mem_closedBall_zero_iff.mp (hM (subset_tsupport g hy))).trans (le_max_left M 0)
    rw [fundamentalSolution_one, norm_mul, norm_mul, norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_norm]
    have hxy : ‖x - y‖ ≤ ‖x‖ + max M 0 := (norm_sub_le x y).trans (by linarith)
    calc (1 / 2 : ℝ) * ‖x - y‖ * ‖g y‖
        ≤ (1 / 2 : ℝ) * (‖x‖ + max M 0) * ‖g y‖ := by gcongr
      _ = B * ‖g y‖ := rfl

private lemma tendsto_signIntegral_real {g₁ : ℝ → ℝ} (hg₁ : Integrable g₁ volume) (t₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * ∫ s : ℝ,
        (if s < t then (1 : ℝ) else if t < s then -1 else 0) * g₁ s)
      (𝓝 t₀)
      (𝓝 (-(1 / 2 : ℝ) * ∫ s : ℝ,
        (if s < t₀ then (1 : ℝ) else if t₀ < s then -1 else 0) * g₁ s)) := by
  refine Filter.Tendsto.const_mul _ <|
    tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g₁ s‖)
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_) hg₁.norm ?_
  · exact (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)).aestronglyMeasurable.mul hg₁.aestronglyMeasurable
  · exact Eventually.of_forall fun s ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (by split_ifs <;> norm_num)
  · filter_upwards [volume.ae_ne t₀] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with t (ht : s < t); simp [ht, hlt]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with t (ht : t < s)
      simp [ht, hgt, not_lt.mpr ht.le, not_lt.mpr hgt.le]

private lemma potential_one_real_ftc {g₁ : ℝ → ℝ} (hgc₁ : HasCompactSupport g₁)
    (hg₁ : Integrable g₁ volume) (t : ℝ) :
    let u₁ : ℝ → ℝ := fun r ↦ ∫ s : ℝ, (-(1 / 2 : ℝ) * |r - s|) * g₁ s
    let v₁ : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * ∫ s : ℝ,
      (if s < r then (1 : ℝ) else if r < s then -1 else 0) * g₁ s
    u₁ t - u₁ 0 = ∫ r in (0 : ℝ)..t, v₁ r := by
  intro u₁ v₁
  obtain ⟨M, hM⟩ := hgc₁.isCompact.isBounded.subset_closedBall 0
  have hint_u : ∀ r : ℝ, Integrable (fun s : ℝ ↦ (-(1 / 2 : ℝ) * |r - s|) * g₁ s) volume :=
    fun r ↦ by
      let B := (1 / 2 : ℝ) * (|r| + max M 0)
      refine (hg₁.norm.const_mul B).mono'
        ((continuous_const.mul (continuous_const.sub continuous_id).abs).aestronglyMeasurable.mul
          hg₁.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      change ‖(-(1 / 2 : ℝ) * |r - s|) * g₁ s‖ ≤ B * ‖g₁ s‖
      by_cases hs : g₁ s = 0
      · simp [hs]
      · have hsM : |s| ≤ max M 0 := by
          have hmem := hM (subset_tsupport g₁ hs)
          rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
          exact (abs_le.mpr hmem).trans (le_max_left M 0)
        rw [norm_mul, norm_mul, norm_neg,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_of_nonneg (abs_nonneg _)]
        have hrs : |r - s| ≤ |r| + max M 0 := (abs_sub r s).trans (by linarith)
        calc (1 / 2 : ℝ) * |r - s| * ‖g₁ s‖
            ≤ (1 / 2 : ℝ) * (|r| + max M 0) * ‖g₁ s‖ := by gcongr
          _ = B * ‖g₁ s‖ := rfl
  have hpt : ∀ s : ℝ, (-(1 / 2 : ℝ) * |t - s| - (-(1 / 2 : ℝ) * |0 - s|)) =
      ∫ r in (0 : ℝ)..t, -(1 / 2 : ℝ) *
        (if s < r then (1 : ℝ) else if r < s then -1 else 0) := fun s ↦ by
    let φ_s : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * |r - s|
    let d_s : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) *
      (if s < r then (1 : ℝ) else if r < s then -1 else 0)
    have hd_meas : Measurable d_s :=
      measurable_const.mul (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const))
    have hd_int : ∀ a b : ℝ, IntervalIntegrable d_s volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      have hfin : volume (Ι a b) < ∞ := by rw [uIoc]; exact measure_Ioc_lt_top
      refine IntegrableOn.of_bound hfin hd_meas.aestronglyMeasurable.restrict (1 / 2)
        (Eventually.of_forall fun r ↦ ?_)
      change ‖d_s r‖ ≤ 1 / 2
      dsimp [d_s]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      split_ifs <;> norm_num
    have hftc_interval : ∀ a b : ℝ, a ≤ b → (b ≤ s ∨ s ≤ a) →
        ∫ r in a..b, d_s r = φ_s b - φ_s a := fun a b hab hside ↦ by
      rcases hab.eq_or_lt with rfl | _
      · simp
      rcases hside with hbs | hsa
      · have hae : ∀ᵐ r ∂volume, r ∈ uIoc a b → d_s r = (1 / 2 : ℝ) := by
          filter_upwards [volume.ae_ne s] with r hrs hr
          rw [uIoc_of_le hab] at hr
          have hrlt : r < s := lt_of_le_of_ne (hr.2.trans hbs) hrs
          simp [d_s, hrlt, not_lt.mpr hrlt.le]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
        dsimp [φ_s]
        rw [abs_of_nonpos (by linarith : b - s ≤ 0), abs_of_nonpos (by linarith : a - s ≤ 0)]; ring
      · have hae : ∀ᵐ r ∂volume, r ∈ uIoc a b → d_s r = -(1 / 2 : ℝ) := by
          filter_upwards [volume.ae_ne s] with r _ hr
          rw [uIoc_of_le hab] at hr; simp [d_s, hsa.trans_lt hr.1]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
        dsimp [φ_s]
        rw [abs_of_nonneg (by linarith : 0 ≤ b - s), abs_of_nonneg (by linarith : 0 ≤ a - s)]; ring
    have key : ∀ a b : ℝ, a ≤ b → ∫ r in a..b, d_s r = φ_s b - φ_s a := fun a b hab ↦ by
      by_cases hbs : b ≤ s
      · exact hftc_interval a b hab (Or.inl hbs)
      by_cases hsa : s ≤ a
      · exact hftc_interval a b hab (Or.inr hsa)
      push Not at hbs hsa
      rw [← intervalIntegral.integral_add_adjacent_intervals (hd_int a s) (hd_int s b),
        hftc_interval a s hsa.le (Or.inl le_rfl), hftc_interval s b hbs.le (Or.inr le_rfl)]; ring
    rcases le_total 0 t with h0t | ht0
    · exact (key 0 t h0t).symm
    · rw [intervalIntegral.integral_symm, key t 0 ht0]; ring
  rw [show u₁ t - u₁ 0 =
      ∫ s : ℝ, ((-(1 / 2 : ℝ) * |t - s|) - (-(1 / 2 : ℝ) * |0 - s|)) * g₁ s by
    dsimp [u₁]; rw [← integral_sub (hint_u t) (hint_u 0)]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)]
  simp_rw [hpt]
  have hswap : ∀ a b : ℝ, a ≤ b →
      (∫ s : ℝ, (∫ r in a..b, -(1 / 2 : ℝ) *
        (if s < r then (1 : ℝ) else if r < s then -1 else 0)) * g₁ s) =
      ∫ r in a..b, v₁ r := fun a b hab ↦ by
    let H : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) *
      (if p.2 < p.1 then (1 : ℝ) else if p.1 < p.2 then -1 else 0) * g₁ p.2
    have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioc a b)).prod volume) :=
      (measurable_const.mul (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        measurable_const (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          measurable_const measurable_const))).aestronglyMeasurable.mul
        hg₁.aestronglyMeasurable.comp_snd
    have hH_int : Integrable H ((volume.restrict (Ioc a b)).prod volume) := by
      refine ((integrableOn_const (C := (1 / 2 : ℝ)) measure_Ioc_lt_top.ne).mul_prod hg₁.norm).mono'
        hH_meas (Eventually.of_forall fun p ↦ ?_)
      have hbound : ‖H p‖ ≤ (1 / 2 : ℝ) * ‖g₁ p.2‖ := by
        dsimp [H]
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 : |if p.2 < p.1 then (1 : ℝ) else if p.1 < p.2 then -1 else 0| ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith [abs_nonneg (g₁ p.2)]
      simpa using hbound
    calc (∫ s : ℝ, (∫ r in a..b, -(1 / 2 : ℝ) *
            (if s < r then (1 : ℝ) else if r < s then -1 else 0)) * g₁ s)
        = ∫ s : ℝ, ∫ r in Ioc a b, H (r, s) := by
            refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
            dsimp only; rw [intervalIntegral.integral_of_le hab, ← integral_mul_const]
      _ = ∫ r in Ioc a b, ∫ s : ℝ, H (r, s) := (integral_integral_swap hH_int).symm
      _ = ∫ r in a..b, v₁ r := by
            rw [← intervalIntegral.integral_of_le hab]
            refine intervalIntegral.integral_congr fun r _ ↦ ?_
            dsimp [v₁, H]; simp_rw [mul_assoc]; rw [integral_const_mul]
  rcases le_total 0 t with h0t | ht0
  · exact hswap 0 t h0t
  · calc (∫ s : ℝ, (∫ r in (0 : ℝ)..t, -(1 / 2 : ℝ) *
            (if s < r then (1 : ℝ) else if r < s then -1 else 0)) * g₁ s)
        = -(∫ s : ℝ, (∫ r in t..(0 : ℝ), -(1 / 2 : ℝ) *
            (if s < r then (1 : ℝ) else if r < s then -1 else 0)) * g₁ s) := by
            rw [← integral_neg]
            refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
            dsimp only; rw [intervalIntegral.integral_symm 0 t]; ring
      _ = -∫ r in t..(0 : ℝ), v₁ r := by rw [hswap t 0 ht0]
      _ = ∫ r in (0 : ℝ)..t, v₁ r := by rw [intervalIntegral.integral_symm 0 t, neg_neg]

private lemma hasFDerivAt_newtonianPotential_one
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (newtonianPotential 1 g)
      ((-(1 / 2 : ℝ) * ∫ y, signKernelOne x y * g y) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x ∧
    Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦
      -(1 / 2 : ℝ) * ∫ y, signKernelOne z y * g y) := by
  let g₁ : ℝ → ℝ := g ∘ lineEquiv
  have hgc₁ : HasCompactSupport g₁ := hgc.comp_homeomorph lineEquiv.toHomeomorph
  have hg₁ : Integrable g₁ volume :=
    (lineEquiv.measurePreserving.integrable_comp_emb
      lineEquiv.toHomeomorph.measurableEmbedding).mpr hg
  let u₁ : ℝ → ℝ := fun r ↦ ∫ s : ℝ, (-(1 / 2 : ℝ) * |r - s|) * g₁ s
  let v₁ : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * ∫ s : ℝ,
    (if s < r then (1 : ℝ) else if r < s then -1 else 0) * g₁ s
  have hv₁_cont : Continuous v₁ :=
    continuous_iff_continuousAt.mpr fun t₀ ↦ tendsto_signIntegral_real hg₁ t₀
  have hu₁_eq : ∀ r : ℝ, u₁ r = u₁ 0 + ∫ τ in (0 : ℝ)..r, v₁ τ := fun r ↦ by
    linarith [potential_one_real_ftc hgc₁ hg₁ r]
  have hu₁_deriv : ∀ r : ℝ, HasDerivAt u₁ (v₁ r) r := fun r ↦ by
    rw [funext hu₁_eq]
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hv₁_cont.intervalIntegrable 0 r)
      hv₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hv₁_cont.continuousAt).const_add (u₁ 0)
  have hpot_eq : newtonianPotential 1 g = fun z ↦ u₁ (z 0) := by
    ext z
    rw [newtonianPotential_apply,
      ← lineEquiv.measurePreserving.integral_comp lineEquiv.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hnorm : ‖z - lineEquiv s‖ = |z 0 - s| := by
      rw [norm_euclidean_one, PiLp.sub_apply, lineEquiv_apply_zero]
    simp [g₁, fundamentalSolution_one, hnorm]
  have hv_eq : ∀ z : EuclideanSpace ℝ (Fin 1),
      -(1 / 2 : ℝ) * (∫ y, signKernelOne z y * g y) = v₁ (z 0) := fun z ↦ by
    dsimp [v₁]; congr 1
    rw [← lineEquiv.measurePreserving.integral_comp lineEquiv.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp [g₁, signKernelOne, lineEquiv_apply_zero])
  let P0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) P0 x := P0.hasFDerivAt
  refine ⟨?_, ?_⟩
  · rw [hpot_eq, hv_eq x]
    exact (hu₁_deriv (x 0)).comp_hasFDerivAt x hproj
  · rw [funext hv_eq]
    exact hv₁_cont.comp P0.continuous

/-- **Global `C^1` regularity** of `newtonianPotential 1 g` for `g ∈ L^1_c(ℝ^1)`. -/
theorem contDiff_newtonianPotential_one
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume) :
    ContDiff ℝ 1 (newtonianPotential 1 g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_newtonianPotential_one hgc hg x).1.differentiableAt, ?_⟩
  rw [show fderiv ℝ (newtonianPotential 1 g) = fun x ↦
      (-(1 / 2 : ℝ) * ∫ y, signKernelOne x y * g y) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) from
    funext fun x ↦ (hasFDerivAt_newtonianPotential_one hgc hg x).1.fderiv]
  exact (hasFDerivAt_newtonianPotential_one hgc hg 0).2.smul continuous_const

/-- **Explicit Fréchet derivative** of `newtonianPotential 1 g` for `g ∈ L^1_c(ℝ^1)`:
`D(Γ_1 ⋆ g)(x)(v) = -(1 / 2) * v_0 * ∫ y, sgn(x_0 - y_0) g(y) dy`. -/
theorem fderiv_newtonianPotential_one_apply
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (newtonianPotential 1 g) x v =
      -(1 / 2 : ℝ) * (v 0) *
        ∫ y, (if y 0 < x 0 then (1 : ℝ) else if x 0 < y 0 then -1 else 0) * g y := by
  rw [(hasFDerivAt_newtonianPotential_one hgc hg x).1.fderiv]
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, signKernelOne]; ring

/-- **Uniform derivative bound** `‖D(Γ_1 ⋆ g)(x)‖ ≤ (1 / 2) * ∫ y, |g y|` for `g ∈ L^1_c(ℝ^1)`. -/
theorem norm_fderiv_newtonianPotential_one_le
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (newtonianPotential 1 g) x‖ ≤ (1 / 2 : ℝ) * ∫ y, |g y| := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ y, |g y| :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦ ?_
  rw [fderiv_newtonianPotential_one_apply hgc hg x v, Real.norm_eq_abs]
  have hv_le : |v 0| ≤ ‖v‖ := by rw [norm_euclidean_one]
  have hint_le : |∫ y, signKernelOne x y * g y| ≤ ∫ y, |g y| := by
    calc |∫ y, signKernelOne x y * g y|
        = ‖∫ y, signKernelOne x y * g y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖signKernelOne x y * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, |g y| := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hg.abs (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_signKernelOne_le_one x y))
  have hrew : |-(1 / 2 : ℝ) * v 0 * ∫ y,
        (if y 0 < x 0 then (1 : ℝ) else if x 0 < y 0 then -1 else 0) * g y| =
      (1 / 2 : ℝ) * |v 0| * |∫ y, signKernelOne x y * g y| := by
    unfold signKernelOne
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hrew]
  exact (by gcongr : (1 / 2 : ℝ) * |v 0| * |∫ y, signKernelOne x y * g y| ≤
    (1 / 2 : ℝ) * ‖v‖ * ∫ y, |g y|).trans_eq (by ring)

/-- Global Lipschitz bound for `newtonianPotential 1 g` with constant `((1 / 2) * ∫ |g|).toNNReal`
when `g ∈ L^1_c(ℝ^1)`. -/
theorem lipschitzWith_newtonianPotential_one
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume) :
    LipschitzWith ((1 / 2 : ℝ) * ∫ y, |g y|).toNNReal (newtonianPotential 1 g) := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ y, |g y| :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_newtonianPotential_one hgc hg).differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hnn]
  exact norm_fderiv_newtonianPotential_one_le hgc hg x

/-- Integrability of `x ↦ newtonianPotential 1 g x * Δ φ x` for `g ∈ L^1_c(ℝ^1)` and
`φ ∈ C_c^2(ℝ^1)`. -/
theorem integrable_newtonianPotential_one_mul_laplacian
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ newtonianPotential 1 g x * Δ φ x) volume :=
  ((contDiff_newtonianPotential_one hgc hg).continuous.mul
    hφ.continuous_laplacian).integrable_of_hasCompactSupport hφc.laplacian.mul_left

/-- **Distributional Poisson identity** `∫ x, (Γ_1 ⋆ g)(x) (-Δ φ(x)) = ∫ x, g(x) φ(x)` for
`g ∈ L^1_c(ℝ^1)` and `φ ∈ C_c^2(ℝ^1)`. -/
theorem integral_newtonianPotential_one_mul_neg_laplacian
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hgc : HasCompactSupport g) (hg : Integrable g volume)
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, newtonianPotential 1 g x * (-Δ φ x) = ∫ x, g x * φ x := by
  obtain ⟨M_g, hM_g⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M_φ, hM_φ⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  let R_tot : ℝ := max M_φ 0 + max M_g 0
  let F_prod : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ fundamentalSolution 1 (z.1 - z.2) * g z.2 * (-Δ φ z.1)
  have hF_meas : AEStronglyMeasurable F_prod (volume.prod volume) :=
    (((measurable_fundamentalSolution 1).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable.comp_snd).mul
      (hφ.continuous_laplacian.neg.comp continuous_fst).aestronglyMeasurable
  have hΔ_int : Integrable (fun x ↦ ‖Δ φ x‖) volume :=
    hφ.continuous_laplacian.norm.integrable_of_hasCompactSupport hφc.laplacian.norm
  have hF_int : Integrable F_prod (volume.prod volume) := by
    refine ((hΔ_int.const_mul ((1 / 2 : ℝ) * R_tot)).mul_prod hg.norm).mono' hF_meas
      (Eventually.of_forall fun z ↦ ?_)
    have hbound : ‖F_prod z‖ ≤ ((1 / 2 : ℝ) * R_tot * ‖Δ φ z.1‖) * ‖g z.2‖ := by
      dsimp [F_prod]
      by_cases hg0 : g z.2 = 0
      · simp [hg0]
      by_cases hΔ0 : Δ φ z.1 = 0
      · simp [hΔ0]
      have hyM : ‖z.2‖ ≤ max M_g 0 :=
        (mem_closedBall_zero_iff.mp (hM_g (subset_tsupport g hg0))).trans (le_max_left M_g 0)
      have hxM : ‖z.1‖ ≤ max M_φ 0 :=
        (mem_closedBall_zero_iff.mp
          (hM_φ (TauCeti.tsupport_laplacian_subset (f := φ) (subset_tsupport _ hΔ0)))).trans
          (le_max_left M_φ 0)
      have hxy : ‖z.1 - z.2‖ ≤ R_tot := (norm_sub_le z.1 z.2).trans (by dsimp [R_tot]; linarith)
      rw [fundamentalSolution_one, abs_mul, abs_mul, abs_neg, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_norm]
      calc (1 / 2 : ℝ) * ‖z.1 - z.2‖ * |g z.2| * |Δ φ z.1|
          ≤ (1 / 2 : ℝ) * R_tot * |g z.2| * |Δ φ z.1| := by gcongr
        _ = (1 / 2 : ℝ) * R_tot * |Δ φ z.1| * |g z.2| := by ring
    simpa using hbound
  calc ∫ x, newtonianPotential 1 g x * (-Δ φ x)
      = ∫ x, ∫ y, F_prod (x, y) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [newtonianPotential_apply, ← integral_mul_const]
    _ = ∫ y, ∫ x, F_prod (x, y) := integral_integral_swap hF_int
    _ = ∫ y, g y * ∫ x, fundamentalSolution 1 (y - x) * (-Δ φ x) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [show (fun x ↦ F_prod (x, y)) =
              fun x ↦ g y * (fundamentalSolution 1 (y - x) * (-Δ φ x)) from funext fun x ↦ by
                dsimp [F_prod]; rw [fundamentalSolution_sub_comm x y]; ring,
            integral_const_mul]
    _ = ∫ y, g y * φ y := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [integral_fundamentalSolution_sub_mul_neg_laplacian le_rfl y hφ hφc]

end DimensionOne

end TauCeti.PDE
