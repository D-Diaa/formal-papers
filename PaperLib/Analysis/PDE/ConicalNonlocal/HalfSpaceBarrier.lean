module

public import PaperLib.Analysis.PDE.ConicalNonlocal.GrowthSpace
public import PaperLib.Analysis.PDE.ConicalNonlocal.OneDimPower
public import PaperLib.Analysis.PDE.ConicalNonlocal.Operator
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Half-Space Power Barriers, Directional Ellipticity, and Carré du Champ Regularity

For a finite-dimensional real inner product space `E`, fractional order `0 < s < 1`, admissible
conical jump kernel `a : E → ℝ`, direction `η : E`, and exponent `α ∈ (0, 2s)`, this module
develops the directional half-space power barrier `w_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α` and
its nonlocal evaluation, directional ellipticity, and carré du champ boundary regularity:

1. **Definitions**: `halfSpacePowerProfile`, `directionalKernelMoment`, `halfSpaceBarrierConst`,
   with `_def` unfolding, half-space simplification, continuity, and `C^∞`/analytic regularity on
   `EuclideanGeometry.halfSpace η`.
2. **Part (i) — Subcritical tail membership & strict directional ellipticity**:
   `w_{η, α} ∈ ℒ_s(E) ⊆ L_s(E)` for arbitrary `η : E` and `0 < α < 2s`; spherical-to-ball
   polar-coordinate moment identity; uniform upper bound `directionalKernelMoment_le`; and
   explicit uniform positive lower bound `directionalEllipticityLowerBound E s d τ₀` across all
   unit directions `η` (`‖η‖ = 1`) and all admissible conical kernels with parameters `(d, τ₀)`.
3. **Part (ii) — Exact half-space evaluation & sign trichotomy**:
   `conicalOp a s (halfSpacePowerProfile η α) x =`
   `halfSpaceBarrierConst a s η α * ⟪x, η⟫_ℝ ^ (α - 2s)` for `x ∈ EuclideanGeometry.halfSpace η`,
   strict sign trichotomy (`= 0` for `α = s`, `> 0` for `s < α < 2s`, `< 0` for `0 < α < s`),
   and the isotropic `fracLaplacianPointwise` specialization.
4. **Part (iii) — Integrability and continuity of `conicalCarre` up to `∂H_η`**:
   for `max 0 (2s - 1) < α < 2s` and `φ ∈ C_c^1(E)`, both `conicalCarreIntegrand` and
   `conicalCarreSymmIntegrand` of `(halfSpacePowerProfile η α, φ)` belong to `L^1(E)` everywhere
   on `E` (with `conicalCarreSymm = conicalCarre`), and `conicalCarre a s ... φ` is continuous
   on all of `E`, hence on `closure (EuclideanGeometry.halfSpace η)`.
5. **Private non-vacuity checks** on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.ConicalNonlocal.halfSpacePowerProfile`: directional half-space power barrier
  `w_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α`.
* `PaperLib.ConicalNonlocal.directionalKernelMoment`: directional `2s`-moment of a conical jump
  kernel on the unit sphere.
* `PaperLib.ConicalNonlocal.halfSpaceBarrierConst`: exact half-space barrier eigenvalue
  `μ_a^s(η, α) = M_a^s(η) * I_1(2s, α)`.
* `PaperLib.ConicalNonlocal.directionalEllipticityLowerBound`: explicit uniform directional
  ellipticity lower bound across unit directions and admissible conical kernels.

## Main results

* `PaperLib.ConicalNonlocal.memGrowthLs_halfSpacePowerProfile`,
  `PaperLib.ConicalNonlocal.memWeightedLs_halfSpacePowerProfile`: subcritical tail membership in
  `ℒ_s(E) ⊆ L_s(E)` for `0 < α < 2s`.
* `PaperLib.ConicalNonlocal.integrable_toSphere_abs_inner_rpow_mul`,
  `PaperLib.ConicalNonlocal.integral_toSphere_abs_inner_rpow_mul_eq`,
  `PaperLib.ConicalNonlocal.directionalKernelMoment_le`,
  `PaperLib.ConicalNonlocal.directionalEllipticityLowerBound_pos`,
  `PaperLib.ConicalNonlocal.directionalEllipticityLowerBound_le_directionalKernelMoment`,
  `PaperLib.ConicalNonlocal.exists_pos_le_directionalKernelMoment`,
  `PaperLib.ConicalNonlocal.directionalKernelMoment_pos`: polar-coordinate moment identity and
  uniform strict directional ellipticity bounds.
* `PaperLib.ConicalNonlocal.conicalOp_halfSpacePowerProfile_eq`,
  `PaperLib.ConicalNonlocal.conicalOp_halfSpacePowerProfile_self`,
  `PaperLib.ConicalNonlocal.conicalOp_halfSpacePowerProfile_pos`,
  `PaperLib.ConicalNonlocal.conicalOp_halfSpacePowerProfile_neg`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_halfSpacePowerProfile_eq`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_halfSpacePowerProfile_self`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_halfSpacePowerProfile_pos`,
  `PaperLib.ConicalNonlocal.fracLaplacianPointwise_halfSpacePowerProfile_neg`: exact half-space
  evaluation and sign trichotomy for conical nonlocal operators and the fractional Laplacian.
* `PaperLib.ConicalNonlocal.integrable_conicalCarreIntegrand_halfSpacePowerProfile`,
  `PaperLib.ConicalNonlocal.integrable_conicalCarreSymmIntegrand_halfSpacePowerProfile`,
  `PaperLib.ConicalNonlocal.conicalCarreSymm_halfSpacePowerProfile_eq`,
  `PaperLib.ConicalNonlocal.continuous_conicalCarre_halfSpacePowerProfile`,
  `PaperLib.ConicalNonlocal.continuousOn_conicalCarre_halfSpacePowerProfile_closure`:
  integrability and continuity of the nonlocal carré du champ up to `∂H_η`.

## References

* C. Bucur, E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer, Cham (2016),
  DOI `10.1007/978-3-319-28739-3`.
* X. Ros-Oton, J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up to the
  boundary*, J. Math. Pures Appl. 101 (2014), 275–302, DOI `10.1016/j.matpur.2013.06.003`.
* X. Ros-Oton, J. Serra, *Regularity theory for general stable operators*, J. Differential
  Equations 260 (2016), 8675–8715, DOI `10.1016/j.jde.2016.02.033`.
* K. Bogdan, K. Burdzy, Z.-Q. Chen, *Censored stable processes*, Probab. Theory Relat. Fields 127
  (2003), 89–152, DOI `10.1007/s00440-003-0275-1`.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press (1971), DOI `10.1515/9781400883882`.
-/

public section

noncomputable section

namespace PaperLib.ConicalNonlocal

open _root_.ConicalNonlocal Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Real Topology

section Helpers

private theorem norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left ha, max_eq_left hb]

private theorem abs_max_zero_rpow_sub_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (a b : ℝ) :
    |(max a 0) ^ α - (max b 0) ^ α| ≤ |a - b| ^ α := by
  let u : ℝ := max a 0
  let v : ℝ := max b 0
  have hu : 0 ≤ u := le_max_right a 0
  have hv : 0 ≤ v := le_max_right b 0
  have haux : ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ^ α - y ^ α ≤ (x - y) ^ α := fun x y hy hyx ↦ by
    have hadd := Real.rpow_add_le_add_rpow hy (sub_nonneg.mpr hyx) hα₀.le hα₁
    rw [add_sub_cancel] at hadd; linarith
  have hlip : |u - v| ≤ |a - b| := abs_max_zero_sub_max_zero_le a b
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hα₀.le))]
    refine (haux u v hv hvu).trans (Real.rpow_le_rpow (sub_nonneg.mpr hvu) ?_ hα₀.le)
    rwa [← abs_of_nonneg (sub_nonneg.mpr hvu)]
  · rw [abs_sub_comm (u ^ α), abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu huv hα₀.le))]
    refine (haux v u hu huv).trans (Real.rpow_le_rpow (sub_nonneg.mpr huv) ?_ hα₀.le)
    rwa [← abs_of_nonneg (sub_nonneg.mpr huv), abs_sub_comm v u]

private theorem hasDerivAt_max_zero_rpow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max y 0) ^ α) (α * (max t 0) ^ (α - 1)) t := by
  have hne : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (fun x : ℝ ↦ (max x 0) ^ α) (α * (max y 0) ^ (α - 1)) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have h0 : α * (max y 0) ^ (α - 1) = 0 := by
        rw [max_eq_right hy_neg.le, Real.zero_rpow (by linarith), mul_zero]
      rw [h0]
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy_neg] with x (hx : x < 0)
      rw [max_eq_right hx.le, Real.zero_rpow (by linarith)]
    · rw [max_eq_left hy_pos.le]
      refine (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy_pos] with x (hx : 0 < x)
      rw [max_eq_left hx.le]
  rcases eq_or_ne t 0 with rfl | ht
  · refine hasDerivAt_of_hasDerivAt_of_ne hne ?_ ?_
    · exact ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousAt
    · exact (continuousAt_const.mul ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousAt)
  · exact hne t ht

end Helpers

section ProfileDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional half-space power profile `w_{η, α}(x) = (max ⟪x, η⟫_ℝ 0) ^ α`. -/
def halfSpacePowerProfile (η : E) (α : ℝ) (x : E) : ℝ :=
  (max ⟪x, η⟫_ℝ 0) ^ α

/-- Definitional formula for `halfSpacePowerProfile`. -/
theorem halfSpacePowerProfile_def (η : E) (α : ℝ) (x : E) :
    halfSpacePowerProfile η α x = (max ⟪x, η⟫_ℝ 0) ^ α := by rfl

/-- On `EuclideanGeometry.halfSpace η`, `halfSpacePowerProfile η α x` simplifies to
`⟪x, η⟫_ℝ ^ α`. -/
@[simp, grind =]
theorem halfSpacePowerProfile_apply_of_mem_halfSpace {η : E} (α : ℝ) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    halfSpacePowerProfile η α x = ⟪x, η⟫_ℝ ^ α := by
  rw [halfSpacePowerProfile_def, max_eq_left (EuclideanGeometry.mem_halfSpace_iff.mp hx).le]

/-- At `0`, `halfSpacePowerProfile η α 0 = 0` for `0 < α`. -/
@[simp]
theorem halfSpacePowerProfile_zero_right (η : E) {α : ℝ} (hα : 0 < α) :
    halfSpacePowerProfile η α 0 = 0 := by
  rw [halfSpacePowerProfile_def, inner_zero_left, max_self, Real.zero_rpow hα.ne']

/-- For `α = 0`, `halfSpacePowerProfile η 0 x = 1`. -/
@[simp]
theorem halfSpacePowerProfile_zero_exp (η : E) (x : E) :
    halfSpacePowerProfile η 0 x = 1 := by
  rw [halfSpacePowerProfile_def, Real.rpow_zero]

/-- On `{x : E | ⟪x, η⟫_ℝ ≤ 0}`, `halfSpacePowerProfile η α` vanishes whenever `0 < α`. -/
theorem halfSpacePowerProfile_eq_zero_of_inner_nonpos {η : E} {α : ℝ} (hα : 0 < α) {x : E}
    (hx : ⟪x, η⟫_ℝ ≤ 0) :
    halfSpacePowerProfile η α x = 0 := by
  rw [halfSpacePowerProfile_def, max_eq_right hx, Real.zero_rpow hα.ne']

/-- Nonnegativity of `halfSpacePowerProfile`. -/
theorem halfSpacePowerProfile_nonneg (η : E) (α : ℝ) (x : E) :
    0 ≤ halfSpacePowerProfile η α x :=
  Real.rpow_nonneg (le_max_right _ _) α

/-- Global continuity of `halfSpacePowerProfile η α` for `0 < α`. -/
theorem continuous_halfSpacePowerProfile (η : E) {α : ℝ} (hα : 0 < α) :
    Continuous (halfSpacePowerProfile η α) := by
  have heq : halfSpacePowerProfile η α = fun x : E ↦ (max ⟪x, η⟫_ℝ 0) ^ α := rfl
  rw [heq]
  exact ((continuous_id.inner continuous_const).max continuous_const).rpow_const
    fun _ ↦ Or.inr hα.le

/-- On the open half-space `EuclideanGeometry.halfSpace η`, `halfSpacePowerProfile η α` is
real-analytic (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_halfSpacePowerProfile (η : E) (α : ℝ) :
    ContDiffOn ℝ ⊤ (halfSpacePowerProfile η α) (EuclideanGeometry.halfSpace η) := by
  have hinner : ContDiffOn ℝ ⊤ (fun x : E ↦ ⟪x, η⟫_ℝ ^ α) (EuclideanGeometry.halfSpace η) :=
    (contDiff_id.inner ℝ contDiff_const).contDiffOn.rpow_const_of_ne
      fun x hx ↦ (EuclideanGeometry.mem_halfSpace_iff.mp hx).ne'
  exact hinner.congr fun _ hx ↦ halfSpacePowerProfile_apply_of_mem_halfSpace α hx

end ProfileDefs

section MomentDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Directional `2s`-moment of a conical jump kernel `a` in direction `η`:
`(1 / 2) * ∫ σ : sphere 0 1, |⟪σ, η⟫_ℝ| ^ (2s) * a σ ∂volume.toSphere`. -/
def directionalKernelMoment (a : E → ℝ) (s : ℝ) (η : E) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ σ : Metric.sphere (0 : E) 1, |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)
      ∂(volume : Measure E).toSphere

/-- Definitional formula for `directionalKernelMoment`. -/
theorem directionalKernelMoment_def (a : E → ℝ) (s : ℝ) (η : E) :
    directionalKernelMoment a s η =
      (1 / 2 : ℝ) *
        ∫ σ : Metric.sphere (0 : E) 1, |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)
          ∂(volume : Measure E).toSphere := by rfl

/-- Negating the direction leaves `directionalKernelMoment` invariant. -/
@[simp]
theorem directionalKernelMoment_neg (a : E → ℝ) (s : ℝ) (η : E) :
    directionalKernelMoment a s (-η) = directionalKernelMoment a s η := by
  simp only [directionalKernelMoment_def, inner_neg_right, abs_neg]

/-- Nonnegativity of `directionalKernelMoment` for kernels nonnegative on the unit sphere. -/
theorem directionalKernelMoment_nonneg {a : E → ℝ}
    (ha_nn : ∀ θ : E, ‖θ‖ = 1 → 0 ≤ a θ) (s : ℝ) (η : E) :
    0 ≤ directionalKernelMoment a s η := by
  rw [directionalKernelMoment_def]
  refine mul_nonneg (by norm_num) (integral_nonneg fun σ ↦ ?_)
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (ha_nn (σ : E) (norm_eq_of_mem_sphere σ))

/-- Half-space barrier constant `μ_a^s(η, α) = M_a^s(η) * I_1(2s, α)`. -/
def halfSpaceBarrierConst (a : E → ℝ) (s : ℝ) (η : E) (α : ℝ) : ℝ :=
  directionalKernelMoment a s η * oneDimFracPowerConst s α

/-- Definitional formula for `halfSpaceBarrierConst`. -/
theorem halfSpaceBarrierConst_def (a : E → ℝ) (s : ℝ) (η : E) (α : ℝ) :
    halfSpaceBarrierConst a s η α =
      directionalKernelMoment a s η * oneDimFracPowerConst s α := by rfl

/-- Negating the direction leaves `halfSpaceBarrierConst` invariant. -/
@[simp]
theorem halfSpaceBarrierConst_neg_dir (a : E → ℝ) (s : ℝ) (η : E) (α : ℝ) :
    halfSpaceBarrierConst a s (-η) α = halfSpaceBarrierConst a s η α := by
  rw [halfSpaceBarrierConst_def, halfSpaceBarrierConst_def, directionalKernelMoment_neg]

end MomentDefs

section PartI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Subcritical tail membership: for `0 < s`, `0 < α < 2s`, and any `η : E`,
`halfSpacePowerProfile η α ∈ ℒ_s(E)`. -/
theorem memGrowthLs_halfSpacePowerProfile {s α : ℝ} (hs₀ : 0 < s) (hα₀ : 0 < α)
    (hα₁ : α < 2 * s) (η : E) :
    MemGrowthLs s (halfSpacePowerProfile η α) := by
  have hloc : LocallyIntegrable (halfSpacePowerProfile η α) volume :=
    (continuous_halfSpacePowerProfile η hα₀).locallyIntegrable
  set δ : ℝ := min (2 * s) (2 * s - α)
  have hδ : δ ∈ Set.Ioc 0 (2 * s) :=
    ⟨lt_min (by linarith) (sub_pos.mpr hα₁), min_le_left _ _⟩
  have hα_le : α ≤ 2 * s - δ := by
    have hmin : δ ≤ 2 * s - α := min_le_right _ _
    linarith
  refine MemGrowthLs.of_one_add_norm_bound hloc hδ (C := ‖η‖ ^ α) fun x ↦ ?_
  rw [abs_of_nonneg (halfSpacePowerProfile_nonneg η α x), halfSpacePowerProfile_def]
  have hbase : max ⟪x, η⟫_ℝ 0 ≤ ‖η‖ * (1 + ‖x‖) := by
    refine max_le ?_ (by positivity)
    calc ⟪x, η⟫_ℝ ≤ |⟪x, η⟫_ℝ| := le_abs_self _
      _ ≤ ‖x‖ * ‖η‖ := abs_real_inner_le_norm x η
      _ ≤ (1 + ‖x‖) * ‖η‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)
      _ = ‖η‖ * (1 + ‖x‖) := mul_comm _ _
  calc (max ⟪x, η⟫_ℝ 0) ^ α
      ≤ (‖η‖ * (1 + ‖x‖)) ^ α := Real.rpow_le_rpow (le_max_right _ _) hbase hα₀.le
    _ = ‖η‖ ^ α * (1 + ‖x‖) ^ α := Real.mul_rpow (norm_nonneg η) (by positivity)
    _ ≤ ‖η‖ ^ α * (1 + ‖x‖) ^ (2 * s - δ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hα_le)
          (Real.rpow_nonneg (norm_nonneg η) α)

/-- Weighted-`L_s` membership `halfSpacePowerProfile η α ∈ L_s(E)` for `0 < s`, `0 < α < 2s`, and
any `η : E`. -/
theorem memWeightedLs_halfSpacePowerProfile {s α : ℝ} (hs₀ : 0 < s) (hα₀ : 0 < α)
    (hα₁ : α < 2 * s) (η : E) :
    MemWeightedLs s (halfSpacePowerProfile η α) :=
  (memGrowthLs_halfSpacePowerProfile hs₀ hα₀ hα₁ η).memWeightedLs

private theorem integrable_ball_indicator_abs_inner_rpow_mul [Nontrivial E] {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs : 0 ≤ s) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) :
    Integrable
      ((Metric.ball (0 : E) 1).indicator (fun y : E ↦ |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y)))
      volume := by
  let g : E → ℝ := fun y ↦ |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y)
  have hg_meas : AEStronglyMeasurable g volume :=
    ((continuous_abs.comp (continuous_id.inner continuous_const)).rpow_const
      fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable.mul ha.aestronglyMeasurable
  let C : ℝ := ‖η‖ ^ (2 * s) * D
  have hC_int : Integrable ((Metric.ball (0 : E) 1).indicator (fun _ : E ↦ C)) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  refine hC_int.mono' (hg_meas.indicator isOpen_ball.measurableSet) ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy_ne
  by_cases hy : y ∈ Metric.ball (0 : E) 1
  · rw [indicator_of_mem hy, indicator_of_mem hy, Real.norm_eq_abs]
    have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hinner : |⟪y, η⟫_ℝ| ≤ ‖η‖ := by
      calc |⟪y, η⟫_ℝ| ≤ ‖y‖ * ‖η‖ := abs_real_inner_le_norm y η
        _ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right hy1.le (norm_nonneg η)
        _ = ‖η‖ := one_mul _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (ha.nonneg_unit hy_ne)]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hinner (by linarith))
      (ha.le_upper_unit hy_ne) (ha.nonneg_unit hy_ne) (Real.rpow_nonneg (norm_nonneg η) _)
  · simp [hy]

/-- Integrability of `σ ↦ |⟪(σ : E), η⟫_ℝ| ^ (2s) * a (σ : E)` on the unit sphere with respect
to `(volume : Measure E).toSphere` for an admissible conical kernel `a` and `0 ≤ s`. -/
theorem integrable_toSphere_abs_inner_rpow_mul [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s : ℝ} (hs : 0 ≤ s) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) :
    Integrable
      (fun σ : Metric.sphere (0 : E) 1 ↦ |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E))
      (volume : Measure E).toSphere := by
  let f : E → ℝ :=
    (Metric.ball (0 : E) 1).indicator (fun y : E ↦ |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y))
  have hf_int := integrable_ball_indicator_abs_inner_rpow_mul hs ha η
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere (μ := volume)
    f hf_int).1.prod_left_ae
  have hprod_ae : ∀ᵐ r : ℝ, 0 < r →
      Integrable (fun σ : Metric.sphere (0 : E) 1 ↦ f (r • (σ : E)))
        (volume : Measure E).toSphere :=
    (TauCeti.ae_volumeIoiPow_iff (Module.finrank ℝ E - 1)
      (fun r : ℝ ↦ Integrable (fun σ : Metric.sphere (0 : E) 1 ↦ f (r • (σ : E)))
        (volume : Measure E).toSphere)).mp hprod
  have hne : (Set.Ioo (0 : ℝ) 1 ∩
      {r : ℝ | 0 < r →
        Integrable (fun σ : Metric.sphere (0 : E) 1 ↦ f (r • (σ : E)))
          (volume : Measure E).toSphere}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        {r : ℝ | 0 < r →
          Integrable (fun σ : Metric.sphere (0 : E) 1 ↦ f (r • (σ : E)))
            (volume : Measure E).toSphere}ᶜ :=
      subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    have hnull : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (mem_ae_iff.mp hprod_ae)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hnull
    exact one_ne_zero hnull
  obtain ⟨r₀, hr₀_mem, hr₀_int⟩ := hne
  have hint_r₀ := hr₀_int hr₀_mem.1
  have hrpow_pos : 0 < r₀ ^ (2 * s) := Real.rpow_pos_of_pos hr₀_mem.1 (2 * s)
  refine (hint_r₀.const_mul (r₀ ^ (2 * s))⁻¹).congr (.of_forall fun σ ↦ ?_)
  have hσ_norm : ‖(σ : E)‖ = 1 := norm_eq_of_mem_sphere σ
  have hmem_ball : r₀ • (σ : E) ∈ Metric.ball (0 : E) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀_mem.1.le, hσ_norm,
      mul_one]
    exact hr₀_mem.2
  have hunit : ‖r₀ • (σ : E)‖⁻¹ • (r₀ • (σ : E)) = (σ : E) := by
    rw [norm_smul, Real.norm_of_nonneg hr₀_mem.1.le, hσ_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hr₀_mem.1.ne', one_smul]
  dsimp only [f]
  rw [indicator_of_mem hmem_ball, hunit, real_inner_smul_left, abs_mul,
    abs_of_pos hr₀_mem.1, Real.mul_rpow hr₀_mem.1.le (abs_nonneg _), mul_assoc,
    inv_mul_cancel_left₀ hrpow_pos.ne']

/-- Polar-coordinate moment identity linking the spherical integral and the unit-ball integral:
for `[Nontrivial E]`, `0 ≤ s` (in particular `0 < s`), and `IsAdmissibleConicalKernel a d D ν₀ τ₀`,
`∫ σ : sphere 0 1, |⟪σ, η⟫_ℝ| ^ (2s) * a σ ∂volume.toSphere =
  (finrank ℝ E + 2s) * ∫ y in ball 0 1, |⟪y, η⟫_ℝ| ^ (2s) * a (‖y‖⁻¹ • y)`. -/
theorem integral_toSphere_abs_inner_rpow_mul_eq [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s : ℝ} (hs : 0 ≤ s) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) :
    (∫ σ : Metric.sphere (0 : E) 1, |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)
        ∂(volume : Measure E).toSphere) =
      ((Module.finrank ℝ E : ℝ) + 2 * s) *
        ∫ y in Metric.ball (0 : E) 1, |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y) := by
  let f : E → ℝ :=
    (Metric.ball (0 : E) 1).indicator (fun y : E ↦ |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y))
  have hf_int := integrable_ball_indicator_abs_inner_rpow_mul hs ha η
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := volume) f hf_int
  have hball_eq :
      (∫ y in Metric.ball (0 : E) 1, |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y)) = ∫ y : E, f y :=
    (integral_indicator isOpen_ball.measurableSet).symm
  have hd_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hradial :
      (∫ r in Set.Ioo (0 : ℝ) 1, r ^ ((Module.finrank ℝ E : ℝ) - 1 + 2 * s)) =
        ((Module.finrank ℝ E : ℝ) + 2 * s)⁻¹ := by
    have hgt : -1 < (Module.finrank ℝ E : ℝ) - 1 + 2 * s := by
      have : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd_pos
      linarith
    have hsum : (Module.finrank ℝ E : ℝ) - 1 + 2 * s + 1 = (Module.finrank ℝ E : ℝ) + 2 * s := by
      ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hgt), hsum, Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero, one_div]
  have hray : ∀ σ : Metric.sphere (0 : E) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r • (σ : E))) =
        ((Module.finrank ℝ E : ℝ) + 2 * s)⁻¹ * (|⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)) := by
    intro σ
    have heq : Set.EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f (r • (σ : E)))
        ((Set.Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦
          r ^ ((Module.finrank ℝ E : ℝ) - 1 + 2 * s) * (|⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E))))
        (Set.Ioi 0) := by
      intro r (hr : 0 < r)
      dsimp only
      have hσ_norm : ‖(σ : E)‖ = 1 := norm_eq_of_mem_sphere σ
      have hmem : r • (σ : E) ∈ Metric.ball (0 : E) 1 ↔ r < 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hσ_norm,
          mul_one]
      by_cases hr1 : r < 1
      · rw [indicator_of_mem (Set.mem_Ioo.mpr ⟨hr, hr1⟩), smul_eq_mul]
        dsimp only [f]
        rw [indicator_of_mem (hmem.mpr hr1)]
        have hunit : ‖r • (σ : E)‖⁻¹ • (r • (σ : E)) = (σ : E) := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, hσ_norm, mul_one, smul_smul,
            inv_mul_cancel₀ hr.ne', one_smul]
        rw [hunit, real_inner_smul_left, abs_mul, abs_of_pos hr,
          Real.mul_rpow hr.le (abs_nonneg _), ← Real.rpow_natCast r (Module.finrank ℝ E - 1),
          Nat.cast_sub hd_pos, Nat.cast_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hr,
          mul_assoc]
      · rw [indicator_of_notMem (fun h ↦ hr1 (Set.mem_Ioo.mp h).2), smul_eq_mul]
        dsimp only [f]
        rw [indicator_of_notMem (mt hmem.mp hr1), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, integral_mul_const, hradial]
  rw [hball_eq, hpol]
  simp_rw [hray, integral_const_mul]
  have hpos : 0 < (Module.finrank ℝ E : ℝ) + 2 * s := by
    have : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd_pos
    linarith
  field_simp [hpos.ne']

/-- Uniform upper bound on `directionalKernelMoment` for an admissible kernel `a` and unit
direction `η` (`‖η‖ = 1`): `directionalKernelMoment a s η ≤ D * volume.toSphere.real univ / 2`. -/
theorem directionalKernelMoment_le {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ} (hs : 0 ≤ s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) :
    directionalKernelMoment a s η ≤ D * (volume : Measure E).toSphere.real Set.univ / 2 := by
  have : Nontrivial E := ⟨⟨η, 0, fun h ↦ by simp [h] at hη⟩⟩
  have hint := integrable_toSphere_abs_inner_rpow_mul hs ha η
  have hle :
      (∫ σ : Metric.sphere (0 : E) 1, |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)
          ∂(volume : Measure E).toSphere) ≤
        ∫ _ : Metric.sphere (0 : E) 1, D ∂(volume : Measure E).toSphere := by
    refine integral_mono hint (integrable_const D) fun σ ↦ ?_
    have hσ_norm : ‖(σ : E)‖ = 1 := norm_eq_of_mem_sphere σ
    have hinner : |⟪(σ : E), η⟫_ℝ| ≤ 1 := by
      calc |⟪(σ : E), η⟫_ℝ| ≤ ‖(σ : E)‖ * ‖η‖ := abs_real_inner_le_norm (σ : E) η
        _ = 1 := by rw [hσ_norm, hη, mul_one]
    have hrpow : |⟪(σ : E), η⟫_ℝ| ^ (2 * s) ≤ 1 := by
      simpa using Real.rpow_le_rpow (abs_nonneg _) hinner (by linarith)
    calc |⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)
        ≤ 1 * D := mul_le_mul hrpow (ha.le_upper_of_norm_eq_one hσ_norm)
          (ha.nonneg_of_norm_eq_one hσ_norm) zero_le_one
      _ = D := one_mul D
  rw [integral_const, smul_eq_mul] at hle
  rw [directionalKernelMoment_def]
  linarith

end PartI

section LowerBound

/-- Explicit uniform lower bound `(d * (finrank ℝ E + 2s) / 2) * (τ₀ / 32) ^ (2s) *
volume.real (ball 0 (τ₀ / 32))` for `directionalKernelMoment` across all unit directions `η`
and all admissible conical kernels with lower ellipticity `d` and aperture `τ₀`. -/
def directionalEllipticityLowerBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s d τ₀ : ℝ) : ℝ :=
  (d * ((Module.finrank ℝ E : ℝ) + 2 * s) / 2) * (τ₀ / 32) ^ (2 * s) *
    (volume : Measure E).real (Metric.ball (0 : E) (τ₀ / 32))

/-- Definitional formula for `directionalEllipticityLowerBound`. -/
theorem directionalEllipticityLowerBound_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s d τ₀ : ℝ) :
    directionalEllipticityLowerBound E s d τ₀ =
      (d * ((Module.finrank ℝ E : ℝ) + 2 * s) / 2) * (τ₀ / 32) ^ (2 * s) *
        (volume : Measure E).real (Metric.ball (0 : E) (τ₀ / 32)) := by rfl

end LowerBound

section PartICont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Strict positivity of `directionalEllipticityLowerBound E s d τ₀` for `[Nontrivial E]`,
`0 < s`, `0 < d`, and `τ₀ ∈ Set.Ioc 0 1`. -/
theorem directionalEllipticityLowerBound_pos [Nontrivial E] {s d τ₀ : ℝ}
    (hs₀ : 0 < s) (hd : 0 < d) (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    0 < directionalEllipticityLowerBound E s d τ₀ := by
  have hdim : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E)
  have hvol : 0 < (volume : Measure E).real (Metric.ball (0 : E) (τ₀ / 32)) :=
    ENNReal.toReal_pos
      (measure_ball_pos volume (0 : E) (by linarith [hτ₀.1])).ne'
      measure_ball_lt_top.ne
  rw [directionalEllipticityLowerBound_def]
  have hτ₀_pos : 0 < τ₀ := hτ₀.1
  positivity

/-- Quantitative uniform directional ellipticity lower bound for any admissible conical kernel `a`
and any unit direction `η` (`‖η‖ = 1`). -/
theorem directionalEllipticityLowerBound_le_directionalKernelMoment {a : E → ℝ} {d D : ℝ}
    {ν₀ : E} {τ₀ s : ℝ} (hs : 0 ≤ s) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    {η : E} (hη : ‖η‖ = 1) :
    directionalEllipticityLowerBound E s d τ₀ ≤ directionalKernelMoment a s η := by
  have : Nontrivial E := ⟨⟨η, 0, fun h ↦ by simp [h] at hη⟩⟩
  have hτ_pos : 0 < τ₀ := ha.aperture_mem.1
  have hτ_le : τ₀ ≤ 1 := ha.aperture_mem.2
  obtain ⟨ν', hν'_norm, hinner, hcone_sub⟩ :=
    EuclideanGeometry.exists_unit_inner_pos_twoFoldCone_subset hη ha.norm_axis ha.aperture_mem
  let ρ : ℝ := τ₀ / 32
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  let y₀ : E := (1 / 2 : ℝ) • ν'
  have hρ_le_cone : ρ ≤ |(1 / 2 : ℝ)| * min (τ₀ / 2) 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min (by dsimp only [ρ]; linarith) (by dsimp only [ρ]; linarith)
  have hcone_mid :
      Metric.ball y₀ (|(1 / 2 : ℝ)| * min (τ₀ / 2) 1) ⊆
        EuclideanGeometry.twoFoldCone 0 ν' (τ₀ / 2) := by
    simpa [y₀] using EuclideanGeometry.ball_add_smul_subset_twoFoldCone (x := (0 : E))
      hν'_norm (half_pos hτ_pos) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hball_cone : Metric.ball y₀ ρ ⊆ EuclideanGeometry.twoFoldCone 0 ν₀ τ₀ :=
    (Metric.ball_subset_ball hρ_le_cone).trans (hcone_mid.trans hcone_sub)
  have hball_unit : Metric.ball y₀ ρ ⊆ Metric.ball (0 : E) 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [sub_zero]
    have hy₀_norm : ‖y₀‖ = 1 / 2 := by
      dsimp only [y₀]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hν'_norm, mul_one]
    have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - y₀) y₀
    dsimp only [ρ] at hy
    linarith
  let F : E → ℝ := fun y ↦ |⟪y, η⟫_ℝ| ^ (2 * s) * a (‖y‖⁻¹ • y)
  have hF_int : IntegrableOn F (Metric.ball (0 : E) 1) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mp
      (integrable_ball_indicator_abs_inner_rpow_mul hs ha η)
  have hF_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : E) 1)] F := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))]
      with y hy_ne
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (ha.nonneg_unit hy_ne)
  have hmono_set : ∫ y in Metric.ball y₀ ρ, F y ≤ ∫ y in Metric.ball (0 : E) 1, F y :=
    setIntegral_mono_set hF_int hF_nn hball_unit.eventuallySubset
  have hpt : ∀ y ∈ Metric.ball y₀ ρ, ρ ^ (2 * s) * d ≤ F y := by
    intro y hy
    have hy_dist : ‖y - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy_ne : y ≠ 0 := by
      intro hy0
      subst hy0
      rw [zero_sub, norm_neg, show ‖y₀‖ = 1 / 2 by
        dsimp only [y₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hν'_norm, mul_one]]
        at hy_dist
      dsimp only [ρ] at hy_dist
      linarith
    have hy_inner : ρ ≤ |⟪y, η⟫_ℝ| := by
      have hcs : |⟪y - y₀, η⟫_ℝ| ≤ ‖y - y₀‖ := by
        simpa [hη] using abs_real_inner_le_norm (y - y₀) η
      have hy₀_inner : τ₀ / 16 ≤ ⟪y₀, η⟫_ℝ := by
        dsimp only [y₀]
        rw [real_inner_smul_left]
        linarith
      have hy_pos : ρ ≤ ⟪y, η⟫_ℝ := by
        have heq : ⟪y, η⟫_ℝ = ⟪y₀, η⟫_ℝ + ⟪y - y₀, η⟫_ℝ := by
          rw [inner_sub_left]; ring
        have hlt : -ρ < ⟪y - y₀, η⟫_ℝ := (abs_lt.mp (hcs.trans_lt hy_dist)).1
        dsimp only [ρ] at *
        linarith
      exact hy_pos.trans (le_abs_self _)
    have hrpow : ρ ^ (2 * s) ≤ |⟪y, η⟫_ℝ| ^ (2 * s) :=
      Real.rpow_le_rpow hρ_pos.le hy_inner (by linarith)
    have ha_lb : d ≤ a (‖y‖⁻¹ • y) := ha.lower_of_mem_twoFoldCone_zero hy_ne (hball_cone hy)
    exact mul_le_mul hrpow ha_lb ha.d_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hmono_ball :
      (volume : Measure E).real (Metric.ball (0 : E) ρ) * (ρ ^ (2 * s) * d) ≤
        ∫ y in Metric.ball y₀ ρ, F y := by
    have hconst := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hF_int.mono_set hball_unit) isOpen_ball.measurableSet hpt
    rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_ball_center volume y₀ ρ] at hconst
    exact hconst
  have hdim_nn : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
  rw [directionalEllipticityLowerBound_def, directionalKernelMoment_def,
    integral_toSphere_abs_inner_rpow_mul_eq hs ha η]
  have hcomb : (volume : Measure E).real (Metric.ball (0 : E) ρ) * (ρ ^ (2 * s) * d) ≤
      ∫ y in Metric.ball (0 : E) 1, F y := hmono_ball.trans hmono_set
  have hscaled := mul_le_mul_of_nonneg_left hcomb
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hdim_nn)
  calc (d * ((Module.finrank ℝ E : ℝ) + 2 * s) / 2) * (τ₀ / 32) ^ (2 * s) *
        (volume : Measure E).real (Metric.ball (0 : E) (τ₀ / 32))
      = (1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) + 2 * s) *
          ((volume : Measure E).real (Metric.ball (0 : E) ρ) * (ρ ^ (2 * s) * d)) := by
          dsimp only [ρ]; ring
    _ ≤ (1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) + 2 * s) *
          ∫ y in Metric.ball (0 : E) 1, F y := hscaled
    _ = (1 / 2 : ℝ) * (((Module.finrank ℝ E : ℝ) + 2 * s) *
          ∫ y in Metric.ball (0 : E) 1, F y) := by ring

/-- Uniform strict directional ellipticity: for `[Nontrivial E]`, `0 < s`, `0 < d`, and
`τ₀ ∈ Set.Ioc 0 1`, there exists `c_* > 0` depending only on `E, s, d, τ₀` such that
`c_* ≤ directionalKernelMoment a s η` for every admissible conical kernel `a` with parameters
`(d, D, ν₀, τ₀)` and every unit vector `η`. -/
theorem exists_pos_le_directionalKernelMoment [Nontrivial E] {s d τ₀ : ℝ}
    (hs₀ : 0 < s) (hd : 0 < d) (hτ₀ : τ₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ c > 0, ∀ (a : E → ℝ) (D : ℝ) (ν₀ : E),
      IsAdmissibleConicalKernel a d D ν₀ τ₀ →
        ∀ η : E, ‖η‖ = 1 → c ≤ directionalKernelMoment a s η :=
  ⟨directionalEllipticityLowerBound E s d τ₀,
    directionalEllipticityLowerBound_pos hs₀ hd hτ₀,
    fun _ _ _ ha _ hη ↦ directionalEllipticityLowerBound_le_directionalKernelMoment hs₀.le ha hη⟩

/-- Strict positivity of `directionalKernelMoment a s η` for any admissible conical kernel `a`,
`0 < s`, and unit vector `η` (`‖η‖ = 1`). -/
theorem directionalKernelMoment_pos {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s : ℝ}
    (hs₀ : 0 < s) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) :
    0 < directionalKernelMoment a s η := by
  have : Nontrivial E := ⟨⟨η, 0, fun h ↦ by simp [h] at hη⟩⟩
  exact (directionalEllipticityLowerBound_pos hs₀ ha.d_pos ha.aperture_mem).trans_le
    (directionalEllipticityLowerBound_le_directionalKernelMoment hs₀.le ha hη)

/-- Strict positivity of the isotropic directional moment `directionalKernelMoment (fun _ ↦ 1) s η`
for `0 < s` and any unit vector `η` (`‖η‖ = 1`). -/
theorem directionalKernelMoment_const_one_pos {s : ℝ} (hs₀ : 0 < s) {η : E} (hη : ‖η‖ = 1) :
    0 < directionalKernelMoment (fun _ : E ↦ 1) s η :=
  directionalKernelMoment_pos hs₀ (isAdmissibleConicalKernel_const zero_lt_one hη
    ⟨zero_lt_one, le_rfl⟩) hη

/-- In dimension `n = 1` (`E = ℝ`), the isotropic directional moment equals `1` for every unit
direction `η` (`‖η‖ = 1`) and every `s : ℝ`. -/
theorem directionalKernelMoment_const_one_real (s : ℝ) {η : ℝ} (hη : ‖η‖ = 1) :
    directionalKernelMoment (fun _ : ℝ ↦ 1) s η = 1 := by
  have h1 : ∀ σ : Metric.sphere (0 : ℝ) 1, |⟪(σ : ℝ), η⟫_ℝ| ^ (2 * s) * (1 : ℝ) = 1 := fun σ ↦ by
    have hσ : |(σ : ℝ)| = 1 := norm_eq_of_mem_sphere σ
    have hη_abs : |η| = 1 := hη
    rw [Real.inner_apply, abs_mul, hσ, hη_abs, one_mul, Real.one_rpow, mul_one]
  rw [directionalKernelMoment_def]
  simp_rw [h1]
  rw [integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ, Module.finrank_self,
    Nat.cast_one, one_mul, Real.ball_zero_eq_Ioo, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- In dimension `n = 1` (`E = ℝ`), the isotropic half-space barrier constant reduces to
`oneDimFracPowerConst s α` for every unit direction `η` (`‖η‖ = 1`). -/
theorem halfSpaceBarrierConst_const_one_real (s α : ℝ) {η : ℝ} (hη : ‖η‖ = 1) :
    halfSpaceBarrierConst (fun _ : ℝ ↦ 1) s η α = oneDimFracPowerConst s α := by
  rw [halfSpaceBarrierConst_def, directionalKernelMoment_const_one_real s hη, one_mul]

end PartICont

section PartII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact half-space evaluation: for `[Nontrivial E]`, `0 < s < 1`, `0 < α < 2s`, admissible
conical kernel `a`, arbitrary `η : E`, and `x ∈ EuclideanGeometry.halfSpace η`,
`conicalOp a s (halfSpacePowerProfile η α) x = halfSpaceBarrierConst a s η α * ⟪x, η⟫_ℝ ^ (α - 2s)`.
-/
theorem conicalOp_halfSpacePowerProfile_eq [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    conicalOp a s (halfSpacePowerProfile η α) x =
      halfSpaceBarrierConst a s η α * ⟪x, η⟫_ℝ ^ (α - 2 * s) := by
  let w : E → ℝ := halfSpacePowerProfile η α
  let t : ℝ := ⟪x, η⟫_ℝ
  have ht : 0 < t := EuclideanGeometry.mem_halfSpace_iff.mp hx
  have hw_ls : MemWeightedLs s w := memWeightedLs_halfSpacePowerProfile hs₀ hα₀ hα₁ η
  have hw_c2 : ContDiffAt ℝ 2 w x :=
    ((contDiffOn_halfSpacePowerProfile η α).contDiffAt
      ((EuclideanGeometry.isOpen_halfSpace η).mem_nhds hx)).of_le le_top
  have hint : Integrable (conicalOpIntegrand a s w x) volume :=
    integrable_conicalOpIntegrand_of_contDiffAt hs₀ hs₁ ha hw_ls hw_c2
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := volume)
    (conicalOpIntegrand a s w x) hint
  have hd_pos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hinner_ray : ∀ σ : Metric.sphere (0 : E) 1,
      (∫ r in Set.Ioi (0 : ℝ),
          r ^ (Module.finrank ℝ E - 1) • conicalOpIntegrand a s w x (r • (σ : E))) =
        (|⟪(σ : E), η⟫_ℝ| ^ (2 * s) * a (σ : E)) *
          (t ^ (α - 2 * s) * oneDimFracPowerConst s α) := by
    intro σ
    have heq : Set.EqOn
        (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • conicalOpIntegrand a s w x (r • (σ : E)))
        (fun r : ℝ ↦
          (((max (t + r * ⟪(σ : E), η⟫_ℝ) 0) ^ α + (max (t - r * ⟪(σ : E), η⟫_ℝ) 0) ^ α -
            2 * t ^ α) / r ^ (1 + 2 * s)) * a (σ : E))
        (Set.Ioi 0) := by
      intro r (hr : 0 < r)
      dsimp only
      have hσ_norm : ‖(σ : E)‖ = 1 := norm_eq_of_mem_sphere σ
      have hr_norm : ‖r • (σ : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hσ_norm, mul_one]
      have hunit : ‖r • (σ : E)‖⁻¹ • (r • (σ : E)) = (σ : E) := by
        rw [hr_norm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      have hwx : w x = t ^ α := halfSpacePowerProfile_apply_of_mem_halfSpace α hx
      have hwp : w (x + r • (σ : E)) = (max (t + r * ⟪(σ : E), η⟫_ℝ) 0) ^ α := by
        simp only [w, halfSpacePowerProfile_def, inner_add_left, real_inner_smul_left, t]
      have hwm : w (x - r • (σ : E)) = (max (t - r * ⟪(σ : E), η⟫_ℝ) 0) ^ α := by
        simp only [w, halfSpacePowerProfile_def, inner_sub_left, real_inner_smul_left, t]
      have hpow : r ^ (Module.finrank ℝ E - 1) / r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) =
          (r ^ (1 + 2 * s))⁻¹ := by
        rw [← Real.rpow_natCast r (Module.finrank ℝ E - 1), Nat.cast_sub hd_pos, Nat.cast_one,
          ← Real.rpow_sub hr,
          show (Module.finrank ℝ E : ℝ) - 1 - ((Module.finrank ℝ E : ℝ) + 2 * s) =
            -(1 + 2 * s) by ring,
          Real.rpow_neg hr.le]
      rw [smul_eq_mul, conicalOpIntegrand_def, hunit, hr_norm, hwx, hwp, hwm]
      calc r ^ (Module.finrank ℝ E - 1) *
            (((max (t + r * ⟪(σ : E), η⟫_ℝ) 0) ^ α + (max (t - r * ⟪(σ : E), η⟫_ℝ) 0) ^ α -
              2 * t ^ α) / r ^ ((Module.finrank ℝ E : ℝ) + 2 * s) * a (σ : E))
          = ((max (t + r * ⟪(σ : E), η⟫_ℝ) 0) ^ α + (max (t - r * ⟪(σ : E), η⟫_ℝ) 0) ^ α -
              2 * t ^ α) *
              (r ^ (Module.finrank ℝ E - 1) / r ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) *
              a (σ : E) := by ring
        _ = (((max (t + r * ⟪(σ : E), η⟫_ℝ) 0) ^ α + (max (t - r * ⟪(σ : E), η⟫_ℝ) 0) ^ α -
              2 * t ^ α) / r ^ (1 + 2 * s)) * a (σ : E) := by rw [hpow, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
      integral_ray_posPart_rpow_second_diff hs₀ hs₁ hα₀ hα₁ ht]
    ring
  rw [conicalOp_def]
  change (1 / 2 : ℝ) * ∫ z : E, conicalOpIntegrand a s w x z = _
  rw [hpol]
  simp_rw [hinner_ray, integral_mul_const]
  rw [halfSpaceBarrierConst_def, directionalKernelMoment_def]
  ring

/-- Critical vanishing of the half-space barrier constant at `α = s`:
`halfSpaceBarrierConst a s η s = 0`. -/
theorem halfSpaceBarrierConst_self (a : E → ℝ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (η : E) :
    halfSpaceBarrierConst a s η s = 0 := by
  rw [halfSpaceBarrierConst_def, oneDimFracPowerConst_self hs₀ hs₁, mul_zero]

/-- Critical vanishing on the open half-space at `α = s`:
`conicalOp a s (halfSpacePowerProfile η s) x = 0` for `x ∈ EuclideanGeometry.halfSpace η`. -/
theorem conicalOp_halfSpacePowerProfile_self [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀)
    (η : E) {x : E} (hx : x ∈ EuclideanGeometry.halfSpace η) :
    conicalOp a s (halfSpacePowerProfile η s) x = 0 := by
  rw [conicalOp_halfSpacePowerProfile_eq hs₀ hs₁ hs₀ (by linarith) ha η hx,
    halfSpaceBarrierConst_self a hs₀ hs₁ η, zero_mul]

/-- Supercritical strict positivity of the half-space barrier constant for `s < α < 2s`:
`0 < halfSpaceBarrierConst a s η α`. -/
theorem halfSpaceBarrierConst_pos {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hαs : s < α) (hα₁ : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) :
    0 < halfSpaceBarrierConst a s η α :=
  mul_pos (directionalKernelMoment_pos hs₀ ha hη) (oneDimFracPowerConst_pos hs₀ hs₁ hαs hα₁)

/-- Supercritical strict positivity on the open half-space for `s < α < 2s`:
`0 < conicalOp a s (halfSpacePowerProfile η α) x` for `x ∈ EuclideanGeometry.halfSpace η`. -/
theorem conicalOp_halfSpacePowerProfile_pos [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hαs : s < α) (hα₁ : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    0 < conicalOp a s (halfSpacePowerProfile η α) x := by
  rw [conicalOp_halfSpacePowerProfile_eq hs₀ hs₁ (hs₀.trans hαs) hα₁ ha η hx]
  exact mul_pos (halfSpaceBarrierConst_pos hs₀ hs₁ hαs hα₁ ha hη)
    (Real.rpow_pos_of_pos (EuclideanGeometry.mem_halfSpace_iff.mp hx) _)

/-- Subcritical strict negativity of the half-space barrier constant for `0 < α < s`:
`halfSpaceBarrierConst a s η α < 0`. -/
theorem halfSpaceBarrierConst_neg {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) :
    halfSpaceBarrierConst a s η α < 0 :=
  mul_neg_of_pos_of_neg (directionalKernelMoment_pos hs₀ ha hη)
    (oneDimFracPowerConst_neg hs₀ hs₁ hα₀ hαs)

/-- Subcritical strict negativity on the open half-space for `0 < α < s`:
`conicalOp a s (halfSpacePowerProfile η α) x < 0` for `x ∈ EuclideanGeometry.halfSpace η`. -/
theorem conicalOp_halfSpacePowerProfile_neg [Nontrivial E] {a : E → ℝ} {d D : ℝ} {ν₀ : E}
    {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    conicalOp a s (halfSpacePowerProfile η α) x < 0 := by
  rw [conicalOp_halfSpacePowerProfile_eq hs₀ hs₁ hα₀ (by linarith) ha η hx]
  exact mul_neg_of_neg_of_pos (halfSpaceBarrierConst_neg hs₀ hs₁ hα₀ hαs ha hη)
    (Real.rpow_pos_of_pos (EuclideanGeometry.mem_halfSpace_iff.mp hx) _)

/-- Isotropic `fracLaplacianPointwise` evaluation on `EuclideanGeometry.halfSpace η` for `0 < s < 1`
and `0 < α < 2s`. -/
theorem fracLaplacianPointwise_halfSpacePowerProfile_eq [Nontrivial E] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    fracLaplacianPointwise s (halfSpacePowerProfile η α) x =
      -MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        halfSpaceBarrierConst (fun _ ↦ 1) s η α * ⟪x, η⟫_ℝ ^ (α - 2 * s) := by
  have ha1 := isAdmissibleConicalKernel_const (E := E) zero_lt_one hη ⟨zero_lt_one, le_rfl⟩
  rw [fracLaplacianPointwise_eq_neg_mul_conicalOp_one,
    conicalOp_halfSpacePowerProfile_eq hs₀ hs₁ hα₀ hα₁ ha1 η hx, mul_assoc]

/-- Critical vanishing of `fracLaplacianPointwise` on `halfSpacePowerProfile η s` in
`EuclideanGeometry.halfSpace η`. -/
theorem fracLaplacianPointwise_halfSpacePowerProfile_self [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    fracLaplacianPointwise s (halfSpacePowerProfile η s) x = 0 := by
  rw [fracLaplacianPointwise_halfSpacePowerProfile_eq hs₀ hs₁ hs₀ (by linarith) hη hx,
    halfSpaceBarrierConst_self _ hs₀ hs₁ η, mul_zero, zero_mul]

/-- Subcritical strict positivity of `fracLaplacianPointwise` on `halfSpacePowerProfile η α` in
`EuclideanGeometry.halfSpace η` for `0 < α < s`. -/
theorem fracLaplacianPointwise_halfSpacePowerProfile_pos [Nontrivial E] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    0 < fracLaplacianPointwise s (halfSpacePowerProfile η α) x := by
  have ha1 := isAdmissibleConicalKernel_const (E := E) zero_lt_one hη ⟨zero_lt_one, le_rfl⟩
  have hneg := conicalOp_halfSpacePowerProfile_neg hs₀ hs₁ hα₀ hαs ha1 hη hx
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  rw [fracLaplacianPointwise_eq_neg_mul_conicalOp_one, neg_mul]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hc_pos hneg)

/-- Supercritical strict negativity of `fracLaplacianPointwise` on `halfSpacePowerProfile η α` in
`EuclideanGeometry.halfSpace η` for `s < α < 2s`. -/
theorem fracLaplacianPointwise_halfSpacePowerProfile_neg [Nontrivial E] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hαs : s < α) (hα₁ : α < 2 * s) {η : E} (hη : ‖η‖ = 1) {x : E}
    (hx : x ∈ EuclideanGeometry.halfSpace η) :
    fracLaplacianPointwise s (halfSpacePowerProfile η α) x < 0 := by
  have ha1 := isAdmissibleConicalKernel_const (E := E) zero_lt_one hη ⟨zero_lt_one, le_rfl⟩
  have hpos := conicalOp_halfSpacePowerProfile_pos hs₀ hs₁ hαs hα₁ ha1 hη hx
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  rw [fracLaplacianPointwise_eq_neg_mul_conicalOp_one, neg_mul]
  exact neg_neg_of_pos (mul_pos hc_pos hpos)

end PartII

section PartIII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_local_holder_bound_halfSpacePowerProfile {α : ℝ} (hα₀ : 0 < α)
    (η : E) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ 0, ∀ x ∈ Metric.ball (0 : E) R, ∀ z ∈ Metric.ball (0 : E) 1,
      |halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x| ≤ C * ‖z‖ ^ min α 1 := by
  rcases le_or_gt α 1 with hα₁ | hα₁
  · refine ⟨‖η‖ ^ α, Real.rpow_nonneg (norm_nonneg η) α, fun x _ z _ ↦ ?_⟩
    rw [min_eq_left hα₁, halfSpacePowerProfile_def, halfSpacePowerProfile_def]
    have h1 := abs_max_zero_rpow_sub_le hα₀ hα₁ ⟪x + z, η⟫_ℝ ⟪x, η⟫_ℝ
    have hinner : |⟪x + z, η⟫_ℝ - ⟪x, η⟫_ℝ| ≤ ‖η‖ * ‖z‖ := by
      rw [inner_add_left, add_sub_cancel_left, mul_comm ‖η‖]
      exact abs_real_inner_le_norm z η
    calc |(max ⟪x + z, η⟫_ℝ 0) ^ α - (max ⟪x, η⟫_ℝ 0) ^ α|
        ≤ |⟪x + z, η⟫_ℝ - ⟪x, η⟫_ℝ| ^ α := h1
      _ ≤ (‖η‖ * ‖z‖) ^ α := Real.rpow_le_rpow (abs_nonneg _) hinner hα₀.le
      _ = ‖η‖ ^ α * ‖z‖ ^ α := Real.mul_rpow (norm_nonneg η) (norm_nonneg z)
  · let M : ℝ := ‖η‖ * (R + 1)
    have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg η) (by linarith)
    refine ⟨α * M ^ (α - 1) * ‖η‖, by positivity, fun x hx z hz ↦ ?_⟩
    rw [min_eq_right hα₁.le, Real.rpow_one, halfSpacePowerProfile_def, halfSpacePowerProfile_def]
    have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hmem_x : ⟪x, η⟫_ℝ ∈ Set.Icc (-M) M := by
      rw [Set.mem_Icc, ← abs_le]
      calc |⟪x, η⟫_ℝ| ≤ ‖x‖ * ‖η‖ := abs_real_inner_le_norm x η
        _ ≤ (R + 1) * ‖η‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)
        _ = M := by dsimp only [M]; ring
    have hmem_xz : ⟪x + z, η⟫_ℝ ∈ Set.Icc (-M) M := by
      rw [Set.mem_Icc, ← abs_le]
      calc |⟪x + z, η⟫_ℝ| ≤ ‖x + z‖ * ‖η‖ := abs_real_inner_le_norm (x + z) η
        _ ≤ (‖x‖ + ‖z‖) * ‖η‖ := mul_le_mul_of_nonneg_right (norm_add_le x z) (norm_nonneg η)
        _ ≤ (R + 1) * ‖η‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)
        _ = M := by dsimp only [M]; ring
    have hderiv_bd : ∀ t ∈ Set.Icc (-M) M, ‖α * (max t 0) ^ (α - 1)‖ ≤ α * M ^ (α - 1) :=
      fun t ht ↦ by
        have ht_le : max t 0 ≤ M := max_le ht.2 hM_nn
        rw [Real.norm_of_nonneg (mul_nonneg hα₀.le (Real.rpow_nonneg (le_max_right _ _) _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_right _ _) ht_le (by linarith)) hα₀.le
    have hmvt := (convex_Icc (-M) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_max_zero_rpow hα₁ t).hasDerivWithinAt) hderiv_bd hmem_x hmem_xz
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |(max ⟪x + z, η⟫_ℝ 0) ^ α - (max ⟪x, η⟫_ℝ 0) ^ α|
        ≤ α * M ^ (α - 1) * |⟪x + z, η⟫_ℝ - ⟪x, η⟫_ℝ| := hmvt
      _ = α * M ^ (α - 1) * |⟪z, η⟫_ℝ| := by rw [inner_add_left, add_sub_cancel_left]
      _ ≤ α * M ^ (α - 1) * (‖z‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z η) (by positivity)
      _ = α * M ^ (α - 1) * ‖η‖ * ‖z‖ := by ring

private theorem exists_ball_dominated_conicalCarreIntegrand_halfSpacePowerProfile [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) :
    ∃ B : E → ℝ, Integrable B volume ∧
      ∀ x ∈ Metric.ball (0 : E) R, ∀ z : E, z ≠ 0 →
        ‖conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x z‖ ≤ B z := by
  classical
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα_lb
  have hα_s : 2 * s - 1 < α := (le_max_right 0 (2 * s - 1)).trans_lt hα_lb
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let γ : ℝ := min α 1
  have hβ_pos : 0 < γ + 1 - 2 * s := by
    dsimp only [γ]
    rcases le_or_gt α 1 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h.le]; linarith
  obtain ⟨C_w, _, hC_w⟩ := exists_local_holder_bound_halfSpacePowerProfile hα₀ η hR
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₁, hM₁⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  let M₀' : ℝ := max M₀ 0
  let M₁' : ℝ := max M₁ 0
  have hφ_bd : ∀ y : E, |φ y| ≤ M₀' :=
    fun y ↦ (Real.norm_eq_abs (φ y) ▸ hM₀ y).trans (le_max_left _ _)
  have hφ_lip : ∀ x z : E, |φ (x + z) - φ x| ≤ M₁' * ‖z‖ := fun x z ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hφ.differentiable one_ne_zero).differentiableAt)
      (C := M₁') (fun y _ ↦ (hM₁ y).trans (le_max_left M₁ 0))
      (Set.mem_univ x) (Set.mem_univ (x + z))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using h
  let K₁ : ℝ := C_w * M₁' * D
  let K₂ : ℝ := 2 * M₀' * D * (‖η‖ * (R + 1)) ^ α
  let K₃ : ℝ := 2 * M₀' * D * (‖η‖ * R) ^ α
  let B : E → ℝ := fun z ↦
    if z ∈ Metric.ball (0 : E) 1 then K₁ * ‖z‖ ^ (γ + 1 - (n + 2 * s))
    else K₂ * ‖z‖ ^ (α - (n + 2 * s)) + K₃ * ‖z‖ ^ (-(n + 2 * s))
  have hB_int : Integrable B volume := by
    have hball_int : IntegrableOn (fun z : E ↦ K₁ * ‖z‖ ^ (γ + 1 - (n + 2 * s)))
        (Metric.ball (0 : E) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := 1)
        (by dsimp only [n]; linarith)).const_mul K₁
    have hcompl_sub : (Metric.ball (0 : E) 1)ᶜ ⊆ (Metric.closedBall (0 : E) (1 / 2))ᶜ := by
      intro z hz
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith
    have hcompl_int : IntegrableOn
        (fun z : E ↦ K₂ * ‖z‖ ^ (α - (n + 2 * s)) + K₃ * ‖z‖ ^ (-(n + 2 * s)))
        (Metric.ball (0 : E) 1)ᶜ volume :=
      ((((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
          (R := 1 / 2) (by norm_num)).mpr (by dsimp only [n]; linarith)).mono_set
          hcompl_sub).const_mul K₂).add
        ((((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
          (R := 1 / 2) (by norm_num)).mpr (by dsimp only [n]; linarith)).mono_set
          hcompl_sub).const_mul K₃)
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : E) 1)]
    refine IntegrableOn.union
      (hball_int.congr_fun (fun z hz ↦ by
        dsimp only [B]; rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]) isOpen_ball.measurableSet)
      (hcompl_int.congr_fun (fun z hz ↦ by
        dsimp only [B]; rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim])
        isOpen_ball.isClosed_compl.measurableSet)
  refine ⟨B, hB_int, fun x hx z hz_ne ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have ha_nn : 0 ≤ a (‖z‖⁻¹ • z) := ha.nonneg_unit hz_ne
  have ha_le : a (‖z‖⁻¹ • z) ≤ D := ha.le_upper_unit hz_ne
  rw [conicalCarreIntegrand_def, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hz_pos (n + 2 * s)), abs_of_nonneg ha_nn]
  by_cases hz : z ∈ Metric.ball (0 : E) 1
  · dsimp only [B]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    have hw_bd := hC_w x hx z hz
    have hφ_bd' := hφ_lip x z
    calc |halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x| *
            |φ (x + z) - φ x| / ‖z‖ ^ (n + 2 * s) * a (‖z‖⁻¹ • z)
        ≤ (C_w * ‖z‖ ^ γ) * (M₁' * ‖z‖) / ‖z‖ ^ (n + 2 * s) * D := by gcongr
      _ = K₁ * ((‖z‖ ^ γ * ‖z‖ ^ (1 : ℝ)) / ‖z‖ ^ (n + 2 * s)) := by
          rw [Real.rpow_one]; dsimp only [K₁]; ring
      _ = K₁ * ‖z‖ ^ (γ + 1 - (n + 2 * s)) := by
          rw [← Real.rpow_add hz_pos, ← Real.rpow_sub hz_pos]
  · dsimp only [B]
    rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
    have hz_ge : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hwx : halfSpacePowerProfile η α x ≤ (‖η‖ * R) ^ α := by
      rw [halfSpacePowerProfile_def]
      refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (by positivity)) hα₀.le
      calc ⟪x, η⟫_ℝ ≤ |⟪x, η⟫_ℝ| := le_abs_self _
        _ ≤ ‖x‖ * ‖η‖ := abs_real_inner_le_norm x η
        _ ≤ R * ‖η‖ := mul_le_mul_of_nonneg_right hx_lt.le (norm_nonneg η)
        _ = ‖η‖ * R := mul_comm _ _
    have hwxz : halfSpacePowerProfile η α (x + z) ≤ (‖η‖ * (R + 1)) ^ α * ‖z‖ ^ α := by
      rw [halfSpacePowerProfile_def, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
      refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (by positivity)) hα₀.le
      calc ⟪x + z, η⟫_ℝ ≤ |⟪x + z, η⟫_ℝ| := le_abs_self _
        _ ≤ ‖x + z‖ * ‖η‖ := abs_real_inner_le_norm (x + z) η
        _ ≤ (‖x‖ + ‖z‖) * ‖η‖ := mul_le_mul_of_nonneg_right (norm_add_le x z) (norm_nonneg η)
        _ ≤ (R + 1) * ‖z‖ * ‖η‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg η)
        _ = ‖η‖ * (R + 1) * ‖z‖ := by ring
    have hw_diff : |halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x| ≤
        (‖η‖ * (R + 1)) ^ α * ‖z‖ ^ α + (‖η‖ * R) ^ α := by
      calc |halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x|
          ≤ |halfSpacePowerProfile η α (x + z)| + |halfSpacePowerProfile η α x| :=
            abs_sub _ _
        _ = halfSpacePowerProfile η α (x + z) + halfSpacePowerProfile η α x := by
            rw [abs_of_nonneg (halfSpacePowerProfile_nonneg _ _ _),
              abs_of_nonneg (halfSpacePowerProfile_nonneg _ _ _)]
        _ ≤ (‖η‖ * (R + 1)) ^ α * ‖z‖ ^ α + (‖η‖ * R) ^ α := add_le_add hwxz hwx
    have hφ_diff : |φ (x + z) - φ x| ≤ 2 * M₀' := by
      linarith [abs_sub (φ (x + z)) (φ x), hφ_bd (x + z), hφ_bd x]
    calc |halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x| *
            |φ (x + z) - φ x| / ‖z‖ ^ (n + 2 * s) * a (‖z‖⁻¹ • z)
        ≤ ((‖η‖ * (R + 1)) ^ α * ‖z‖ ^ α + (‖η‖ * R) ^ α) * (2 * M₀') /
            ‖z‖ ^ (n + 2 * s) * D := by gcongr
      _ = K₂ * (‖z‖ ^ α / ‖z‖ ^ (n + 2 * s)) + K₃ * (‖z‖ ^ (n + 2 * s))⁻¹ := by
          dsimp only [K₂, K₃]; ring
      _ = K₂ * ‖z‖ ^ (α - (n + 2 * s)) + K₃ * ‖z‖ ^ (-(n + 2 * s)) := by
          rw [← Real.rpow_sub hz_pos, ← Real.rpow_neg hz_pos.le]

private theorem aestronglyMeasurable_conicalCarreIntegrand_halfSpacePowerProfile
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hα₀ : 0 < α)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : Continuous φ)
    (x : E) :
    AEStronglyMeasurable (conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x) volume := by
  have hw_cont := continuous_halfSpacePowerProfile η hα₀
  have hm1 : Continuous (fun z : E ↦
      (halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x) * (φ (x + z) - φ x)) :=
    ((hw_cont.comp (continuous_const.add continuous_id)).sub continuous_const).mul
      ((hφ.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hm2 : Measurable (fun z : E ↦ (‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹) :=
    (measurable_norm.pow_const _).inv
  exact ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul
    ha.aestronglyMeasurable).congr (.of_forall fun z ↦ by
      simp [conicalCarreIntegrand_def, div_eq_mul_inv])

/-- Integrability of `conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x` at every point
`x : E` (in particular on `closure (EuclideanGeometry.halfSpace η)`) for `0 < s < 1`,
`max 0 (2s - 1) < α < 2s`, and `φ ∈ C_c^1(E)`. -/
theorem integrable_conicalCarreIntegrand_halfSpacePowerProfile [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) (x : E) :
    Integrable (conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x) volume := by
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα_lb
  obtain ⟨B, hB_int, hB⟩ :=
    exists_ball_dominated_conicalCarreIntegrand_halfSpacePowerProfile hs₀ hs₁ hα_lb hα_ub ha η
      hφ hcpt (R := ‖x‖ + 1) (by positivity)
  have hx_mem : x ∈ Metric.ball (0 : E) (‖x‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  refine hB_int.mono' (aestronglyMeasurable_conicalCarreIntegrand_halfSpacePowerProfile hα₀ ha η
    hφ.continuous x) ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with z hz_ne
  exact hB x hx_mem z hz_ne

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem conicalCarreSymmIntegrand_eq_add_neg {a : E → ℝ} {s : ℝ} {g h : E → ℝ} {x : E}
    (ha_even : ∀ θ : E, ‖θ‖ = 1 → a (-θ) = a θ) :
    conicalCarreSymmIntegrand a s g h x =
      fun z : E ↦ conicalCarreIntegrand a s g h x z + conicalCarreIntegrand a s g h x (-z) := by
  ext z
  rw [conicalCarreSymmIntegrand_def, add_div, add_mul, ← conicalCarreIntegrand_def]
  congr 1
  rw [conicalCarreIntegrand_def, ← sub_eq_add_neg, norm_neg]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [smul_neg, ha_even _ (norm_inv_smul_eq_one hz)]

/-- Integrability of `conicalCarreSymmIntegrand a s (halfSpacePowerProfile η α) φ x` at every
point `x : E` for `0 < s < 1`, `max 0 (2s - 1) < α < 2s`, and `φ ∈ C_c^1(E)`. -/
theorem integrable_conicalCarreSymmIntegrand_halfSpacePowerProfile [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) (x : E) :
    Integrable (conicalCarreSymmIntegrand a s (halfSpacePowerProfile η α) φ x) volume := by
  have hint := integrable_conicalCarreIntegrand_halfSpacePowerProfile hs₀ hs₁ hα_lb hα_ub ha η
    hφ hcpt x
  rw [conicalCarreSymmIntegrand_eq_add_neg (fun _ hθ ↦ ha.even_of_norm_eq_one hθ)]
  exact hint.add hint.comp_neg

/-- Coincidence of the symmetrized and single-difference carré du champ
`conicalCarreSymm` and `conicalCarre` on `(halfSpacePowerProfile η α, φ)` at every `x : E`. -/
theorem conicalCarreSymm_halfSpacePowerProfile_eq [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) (x : E) :
    conicalCarreSymm a s (halfSpacePowerProfile η α) φ x =
      conicalCarre a s (halfSpacePowerProfile η α) φ x :=
  conicalCarreSymm_eq_conicalCarre (fun _ hθ ↦ ha.even_of_norm_eq_one hθ)
    (integrable_conicalCarreIntegrand_halfSpacePowerProfile hs₀ hs₁ hα_lb hα_ub ha η hφ hcpt x)

/-- Global continuity of `x ↦ conicalCarre a s (halfSpacePowerProfile η α) φ x` on `E` for
`0 < s < 1`, `max 0 (2s - 1) < α < 2s`, and `φ ∈ C_c^1(E)`. -/
theorem continuous_conicalCarre_halfSpacePowerProfile [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) :
    Continuous (conicalCarre a s (halfSpacePowerProfile η α) φ) := by
  have hα₀ : 0 < α := (le_max_left 0 (2 * s - 1)).trans_lt hα_lb
  have hw_cont := continuous_halfSpacePowerProfile η hα₀
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := ‖x₀‖ + 1
  obtain ⟨B, hB_int, hB⟩ :=
    exists_ball_dominated_conicalCarreIntegrand_halfSpacePowerProfile hs₀ hs₁ hα_lb hα_ub ha η
      hφ hcpt (R := R) (by positivity)
  have hint_cont : ContinuousAt
      (fun x : E ↦ ∫ z : E, conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x z) x₀ := by
    refine continuousAt_of_dominated (μ := volume) (bound := B)
      (.of_forall fun x ↦
        aestronglyMeasurable_conicalCarreIntegrand_halfSpacePowerProfile hα₀ ha η hφ.continuous x)
      ?_ hB_int ?_
    · filter_upwards [isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith :
          x₀ ∈ Metric.ball (0 : E) R)] with x hx
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with z hz_ne
      exact hB x hx z hz_ne
    · filter_upwards with z
      have heq : (fun x : E ↦ conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x z) =
          fun x : E ↦
            ((halfSpacePowerProfile η α (x + z) - halfSpacePowerProfile η α x) *
              (φ (x + z) - φ x)) *
              ((‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹ * a (‖z‖⁻¹ • z)) := by
        ext x
        rw [conicalCarreIntegrand_def, div_eq_mul_inv]
        ring
      rw [heq]
      refine Continuous.continuousAt ?_
      exact (((hw_cont.comp (continuous_id.add continuous_const)).sub hw_cont).mul
        ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous)).mul
        continuous_const
  rw [show conicalCarre a s (halfSpacePowerProfile η α) φ =
      fun x : E ↦ (1 / 2 : ℝ) *
        ∫ z : E, conicalCarreIntegrand a s (halfSpacePowerProfile η α) φ x z from
    funext fun x ↦ conicalCarre_def _ _ _ _ x]
  exact continuousAt_const.mul hint_cont

/-- Continuity of `x ↦ conicalCarre a s (halfSpacePowerProfile η α) φ x` on the closed half-space
`closure (EuclideanGeometry.halfSpace η)` up to `∂H_η`. -/
theorem continuousOn_conicalCarre_halfSpacePowerProfile_closure [Nontrivial E]
    {a : E → ℝ} {d D : ℝ} {ν₀ : E} {τ₀ s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hα_lb : max 0 (2 * s - 1) < α) (hα_ub : α < 2 * s)
    (ha : IsAdmissibleConicalKernel a d D ν₀ τ₀) (η : E) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcpt : HasCompactSupport φ) :
    ContinuousOn (conicalCarre a s (halfSpacePowerProfile η α) φ)
      (closure (EuclideanGeometry.halfSpace η)) :=
  (continuous_conicalCarre_halfSpacePowerProfile hs₀ hs₁ hα_lb hα_ub ha η hφ hcpt).continuousOn

end PartIII

section Witnesses

/-- Non-vacuity and sign-trichotomy witness on `EuclideanSpace ℝ (Fin 2)` at `s = 1 / 2`:
for `η = EuclideanSpace.single 0 1` and isotropic kernel `a ≡ 1`, `halfSpacePowerProfile η α`
belongs to `ℒ_{1/2}(ℝ²)` for `α ∈ {1/4, 1/2, 3/4}`, `conicalOp` vanishes at `α = 1/2`, is
strictly positive at `α = 3/4`, and is strictly negative at `α = 1/4` (with `(-Δ)^{1/2} > 0`
at `α = 1/4`). -/
private theorem exists_halfSpaceBarrier_trichotomy_euclideanSpace_fin_two :
    ∃ η x : EuclideanSpace ℝ (Fin 2), ‖η‖ = 1 ∧ x ∈ EuclideanGeometry.halfSpace η ∧
      MemGrowthLs (1 / 2 : ℝ) (halfSpacePowerProfile η (1 / 2)) ∧
      conicalOp (fun _ ↦ 1) (1 / 2) (halfSpacePowerProfile η (1 / 2)) x = 0 ∧
      0 < conicalOp (fun _ ↦ 1) (1 / 2) (halfSpacePowerProfile η (3 / 4)) x ∧
      conicalOp (fun _ ↦ 1) (1 / 2) (halfSpacePowerProfile η (1 / 4)) x < 0 ∧
      0 < fracLaplacianPointwise (1 / 2) (halfSpacePowerProfile η (1 / 4)) x := by
  let η : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hη : ‖η‖ = 1 := by simp [η, PiLp.norm_single]
  have hx : η ∈ EuclideanGeometry.halfSpace η :=
    EuclideanGeometry.self_mem_halfSpace fun h ↦ by simp [h] at hη
  have ha1 := isAdmissibleConicalKernel_const (E := EuclideanSpace ℝ (Fin 2))
    zero_lt_one hη ⟨zero_lt_one, le_rfl⟩
  refine ⟨η, η, hη, hx,
    memGrowthLs_halfSpacePowerProfile (by norm_num) (by norm_num) (by norm_num) η,
    conicalOp_halfSpacePowerProfile_self (by norm_num) (by norm_num) ha1 η hx,
    conicalOp_halfSpacePowerProfile_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha1 hη hx,
    conicalOp_halfSpacePowerProfile_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ha1 hη hx,
    fracLaplacianPointwise_halfSpacePowerProfile_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hη hx⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for boundary continuity of
`conicalCarre` at `s = 1 / 2`, `α = 1 / 4`, and a smooth compactly supported radial cutoff `φ`. -/
private theorem exists_continuous_conicalCarre_halfSpace_euclideanSpace_fin_two :
    ∃ (η : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ‖η‖ = 1 ∧ ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (EuclideanGeometry.halfSpace η) ∧
      Integrable (conicalCarreIntegrand (fun _ ↦ 1) (1 / 2) (halfSpacePowerProfile η (1 / 4)) φ 0)
        volume ∧
      Continuous (conicalCarre (fun _ ↦ 1) (1 / 2) (halfSpacePowerProfile η (1 / 4)) φ) := by
  let η : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hη : ‖η‖ = 1 := by simp [η, PiLp.norm_single]
  have hη_ne : η ≠ 0 := fun h ↦ by simp [h] at hη
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have hsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 - ‖x‖ ^ 2) :=
      contDiff_const.sub (contDiff_id.norm_sq ℝ)
    exact (Real.smoothTransition.contDiff (n := 1)).comp hsq
  have hφ_cpt : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 2)
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hnonpos : 2 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact hx (Real.smoothTransition.zero_of_nonpos hnonpos)
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (EuclideanGeometry.halfSpace η) := by
    rw [EuclideanGeometry.closure_halfSpace_eq hη_ne, Set.mem_ofPred_eq, inner_zero_left]
  have ha1 := isAdmissibleConicalKernel_const (E := EuclideanSpace ℝ (Fin 2))
    zero_lt_one hη ⟨zero_lt_one, le_rfl⟩
  exact ⟨η, φ, hη, hφ_c1, hφ_cpt, h0_cl,
    integrable_conicalCarreIntegrand_halfSpacePowerProfile (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha1 η hφ_c1 hφ_cpt 0,
    continuous_conicalCarre_halfSpacePowerProfile (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ha1 η hφ_c1 hφ_cpt⟩

end Witnesses

end PaperLib.ConicalNonlocal

end
