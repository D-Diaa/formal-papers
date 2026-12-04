module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Darboux Frame ODE and Endpoint Angle Calculus

Moving Darboux frame along a curve of geodesic curvature `κ : ℝ → ℝ` on the sphere of radius
`K⁻¹` in `EuclideanSpace ℝ (Fin 3)` (`ℝ³`), via `TauCeti.dysonSeries`, with rescaled tangent
integral and spherical endpoint angle calculus:

1. **Darboux generator (`PaperLib.InnerProductGeometry.darbouxGen`)**: skew-adjoint operator mapping
   `(e₀, e₁, e₂)` to `(K • e₁, -K • e₀ + κ s • e₂, -(κ s) • e₁)`, jointly continuous in `(K, s)`.
2. **Darboux frame (`PaperLib.InnerProductGeometry.darbouxFrame`)**:
   `TauCeti.dysonSeries (darbouxGen κ K) s`, unitary
   (`PaperLib.InnerProductGeometry.darbouxFrame_mem_unitary`), inner-product preserving
   (`PaperLib.InnerProductGeometry.inner_darbouxFrame_apply`),
   `PaperLib.InnerProductGeometry.darbouxFrameIso`, right-handed
   (`PaperLib.InnerProductGeometry.isRightHandedFrame3_darbouxFrame`), solving the Darboux ODEs,
   periodic monodromy (`PaperLib.InnerProductGeometry.darbouxFrame_add_period`), and `C¹` in `K` for
   continuous `κ` (`PaperLib.InnerProductGeometry.hasDerivAt_darbouxFrame_param`,
   `PaperLib.InnerProductGeometry.continuous_deriv_darbouxFrame_param`).
3. **Rescaled displacement (`PaperLib.InnerProductGeometry.darbouxDisp`)**:
   `∫ u in 0..s, darbouxTan κ K u`, with
   `K • darbouxDisp κ K s = darbouxPos κ K s - darbouxPos κ K 0`, `C¹` in `K`, and matching
   `‖γ s - γ 0‖` at `K = 0` for `C²` unit-speed planar curves
   (`PaperLib.InnerProductGeometry.norm_darbouxDisp_zero_eq`).
4. **Spherical endpoint angle (`PaperLib.InnerProductGeometry.darbouxEndAngle`)**: bound
   `angle (darbouxPos κ K 0) (darbouxPos κ K s) ≤ K * s`
   (`PaperLib.InnerProductGeometry.angle_darbouxPos_le`), equality with
   `2 * arcsin ((K / 2) * ‖disp‖)` (`PaperLib.InnerProductGeometry.darbouxEndAngle_eq_angle`),
   `ContDiffAt ℝ 1` at `K = 0` with derivative `‖darbouxDisp κ 0 L‖`
   (`PaperLib.InnerProductGeometry.contDiffAt_darbouxEndAngle_zero`,
   `PaperLib.InnerProductGeometry.hasDerivAt_darbouxEndAngle_zero`), and monotonicity on
   `Set.Icc 0 K₂` (`PaperLib.InnerProductGeometry.exists_pos_strictMonoOn_darbouxEndAngle`).
5. **Constant-curvature witnesses**: great-circle and planar-circle witnesses separating `κ ≡ 0`
   from `κ ≡ 1`.

## Main declarations

* `PaperLib.InnerProductGeometry.darbouxGen`, `PaperLib.InnerProductGeometry.inner_darbouxGen_skew`,
  `PaperLib.InnerProductGeometry.continuous_darbouxGen`,
  `PaperLib.InnerProductGeometry.continuous_uncurry_darbouxGen`,
  `PaperLib.InnerProductGeometry.darbouxFrame`,
  `PaperLib.InnerProductGeometry.inner_darbouxFrame_apply`,
  `PaperLib.InnerProductGeometry.darbouxPos`, `PaperLib.InnerProductGeometry.darbouxTan`,
  `PaperLib.InnerProductGeometry.darbouxBinorm`,
  `PaperLib.InnerProductGeometry.isRightHandedFrame3_darbouxFrame`,
  `PaperLib.InnerProductGeometry.darbouxFrameIso`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxPos`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxTan`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxBinorm`,
  `PaperLib.InnerProductGeometry.darbouxFrame_add_period`,
  `PaperLib.InnerProductGeometry.darbouxFrame_natCast_mul_period`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxFrame_param`,
  `PaperLib.InnerProductGeometry.continuous_deriv_darbouxFrame_param`,
  `PaperLib.InnerProductGeometry.darbouxDisp`,
  `PaperLib.InnerProductGeometry.smul_darbouxDisp_eq_sub`,
  `PaperLib.InnerProductGeometry.continuous_darbouxDisp`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxDisp_param`,
  `PaperLib.InnerProductGeometry.continuous_deriv_darbouxDisp_param`,
  `PaperLib.InnerProductGeometry.norm_darbouxDisp_zero_eq`,
  `PaperLib.InnerProductGeometry.angle_darbouxPos_le`,
  `PaperLib.InnerProductGeometry.darbouxEndAngle`,
  `PaperLib.InnerProductGeometry.darbouxEndAngle_eq_angle`,
  `PaperLib.InnerProductGeometry.contDiffAt_darbouxEndAngle_zero`,
  `PaperLib.InnerProductGeometry.hasDerivAt_darbouxEndAngle_zero`,
  `PaperLib.InnerProductGeometry.exists_pos_strictMonoOn_darbouxEndAngle`,
  `PaperLib.InnerProductGeometry.darbouxPos_zero_curvature_eq`.
-/

public section

noncomputable section

open Filter InnerProductGeometry intervalIntegral MeasureTheory Set Topology
open scoped Real Interval RealInnerProductSpace EuclideanSpace

namespace PaperLib.InnerProductGeometry

section DarbouxGenerator

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The skew-adjoint Darboux generator on `EuclideanSpace ℝ (Fin 3)` with sphere curvature `K`
and geodesic curvature `κ s`: it sends `(e₀, e₁, e₂)` to
`(K • e₁, (-K) • e₀ + κ s • e₂, (-(κ s)) • e₁)`. -/
def darbouxGen (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  K • ((EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) -
        (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1)) +
  κ s • ((EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) -
        (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 1 1))

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxGen`. -/
lemma darbouxGen_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxGen κ K s =
      K • ((EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) -
            (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1)) +
      κ s • ((EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) -
            (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 1 1)) := by rfl

/-- Applying `PaperLib.InnerProductGeometry.darbouxGen` to a vector `v : ℝ³`. -/
lemma darbouxGen_apply (κ : ℝ → ℝ) (K s : ℝ) (v : ℝ³) :
    darbouxGen κ K s v =
      K • (v 0 • EuclideanSpace.single 1 1 - v 1 • EuclideanSpace.single 0 1) +
      κ s • (v 1 • EuclideanSpace.single 2 1 - v 2 • EuclideanSpace.single 1 1) := by
  simp [darbouxGen_def]

@[simp, grind =] lemma darbouxGen_single_zero (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxGen κ K s (EuclideanSpace.single 0 1) = K • EuclideanSpace.single 1 1 := by
  simp [darbouxGen_apply]

@[simp, grind =] lemma darbouxGen_single_one (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxGen κ K s (EuclideanSpace.single 1 1) =
      (-K) • EuclideanSpace.single 0 1 + κ s • EuclideanSpace.single 2 1 := by
  simp [darbouxGen_apply]

@[simp, grind =] lemma darbouxGen_single_two (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxGen κ K s (EuclideanSpace.single 2 1) = (-(κ s)) • EuclideanSpace.single 1 1 := by
  simp [darbouxGen_apply]

/-- Decomposition of `darbouxGen κ K s` into its `K`-part and `κ s`-part. -/
theorem darbouxGen_eq_smul_add (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxGen κ K s = K • darbouxGen 0 1 0 + κ s • darbouxGen (fun _ ↦ 1) 0 0 := by
  simp [darbouxGen_def]

/-- Linear dependence of `darbouxGen` on the sphere curvature parameter `K`. -/
theorem darbouxGen_sub (κ : ℝ → ℝ) (K₁ K₂ s : ℝ) :
    darbouxGen κ K₁ s - darbouxGen κ K₂ s = (K₁ - K₂) • darbouxGen 0 1 0 := by
  rw [darbouxGen_eq_smul_add κ K₁ s, darbouxGen_eq_smul_add κ K₂ s, sub_smul]; abel

/-- Skew-adjointness of `PaperLib.InnerProductGeometry.darbouxGen` with respect to the Euclidean
inner product on `ℝ³`. -/
theorem inner_darbouxGen_skew (κ : ℝ → ℝ) (K s : ℝ) (u v : ℝ³) :
    ⟪darbouxGen κ K s u, v⟫ + ⟪u, darbouxGen κ K s v⟫ = 0 := by
  simp only [darbouxGen_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial]
  ring

/-- The adjoint of `darbouxGen κ K s` is `-darbouxGen κ K s`. -/
theorem star_darbouxGen (κ : ℝ → ℝ) (K s : ℝ) :
    star (darbouxGen κ K s) = -darbouxGen κ K s := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; simp only [neg_apply, inner_neg_left]; linarith [inner_darbouxGen_skew κ K s x y]

/-- Continuity of `s ↦ darbouxGen κ K s` for continuous `κ`. -/
theorem continuous_darbouxGen {κ : ℝ → ℝ} (hκ : Continuous κ) (K : ℝ) :
    Continuous (darbouxGen κ K) := by
  rw [show darbouxGen κ K = fun s ↦ K • darbouxGen 0 1 0 + κ s • darbouxGen (fun _ ↦ 1) 0 0 from
    funext (darbouxGen_eq_smul_add κ K)]
  exact continuous_const.add (hκ.smul continuous_const)

/-- Joint continuity of `(K, s) ↦ darbouxGen κ K s` for continuous `κ`. -/
theorem continuous_uncurry_darbouxGen {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous (Function.uncurry (darbouxGen κ)) := by
  rw [show Function.uncurry (darbouxGen κ) =
      fun q : ℝ × ℝ ↦ q.1 • darbouxGen 0 1 0 + κ q.2 • darbouxGen (fun _ ↦ 1) 0 0 from
    funext fun q ↦ darbouxGen_eq_smul_add κ q.1 q.2]
  exact (continuous_fst.smul continuous_const).add ((hκ.comp continuous_snd).smul continuous_const)

end DarbouxGenerator

section DarbouxFrameODE

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Darboux frame propagator `darbouxFrame κ K s : ℝ³ →L[ℝ] ℝ³`, defined as the Dyson series
`TauCeti.dysonSeries (darbouxGen κ K) s`. -/
def darbouxFrame (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  TauCeti.dysonSeries (darbouxGen κ K) s

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxFrame`. -/
lemma darbouxFrame_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxFrame κ K s = TauCeti.dysonSeries (darbouxGen κ K) s := by rfl

@[simp] theorem darbouxFrame_zero (κ : ℝ → ℝ) (K : ℝ) :
    darbouxFrame κ K 0 = ContinuousLinearMap.id ℝ ℝ³ := by
  rw [darbouxFrame_def, TauCeti.dysonSeries_zero]; rfl

/-- The Darboux frame propagator solves `F'(s) = F(s) ∘L darbouxGen κ K s` for continuous `κ`. -/
theorem hasDerivAt_darbouxFrame {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (darbouxFrame κ K) ((darbouxFrame κ K s).comp (darbouxGen κ K s)) s := by
  rw [show darbouxFrame κ K = TauCeti.dysonSeries (darbouxGen κ K) from
    funext (darbouxFrame_def κ K)]
  exact TauCeti.hasDerivAt_dysonSeries (continuous_darbouxGen hκ K) s

/-- Continuity of `s ↦ darbouxFrame κ K s` for continuous `κ`. -/
theorem continuous_darbouxFrame {κ : ℝ → ℝ} (hκ : Continuous κ) (K : ℝ) :
    Continuous (darbouxFrame κ K) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_darbouxFrame hκ K s).continuousAt

/-- Joint continuity of `(K, s) ↦ darbouxFrame κ K s` for continuous `κ`. -/
theorem continuous_uncurry_darbouxFrame {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous (fun q : ℝ × ℝ ↦ darbouxFrame κ q.1 q.2) := by
  simpa only [darbouxFrame_def] using
    TauCeti.continuous_parametric_dysonSeries (continuous_uncurry_darbouxGen hκ)

/-- For continuous `κ`, `darbouxFrame κ K s` is unitary in `ℝ³ →L[ℝ] ℝ³`. -/
theorem darbouxFrame_mem_unitary {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    darbouxFrame κ K s ∈ unitary (ℝ³ →L[ℝ] ℝ³) := by
  rw [darbouxFrame_def]
  exact TauCeti.dysonSeries_mem_unitary (continuous_darbouxGen hκ K) (star_darbouxGen κ K) s

/-- The Darboux frame propagator preserves the Euclidean inner product on `ℝ³`. -/
theorem inner_darbouxFrame_apply {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) (u v : ℝ³) :
    ⟪darbouxFrame κ K s u, darbouxFrame κ K s v⟫ = ⟪u, v⟫ := by
  have hunit := Unitary.coe_star_mul_self ⟨darbouxFrame κ K s, darbouxFrame_mem_unitary hκ K s⟩
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪u, (star (darbouxFrame κ K s) * darbouxFrame κ K s) v⟫ = ⟪u, v⟫
  rw [hunit]; rfl

/-- The Darboux frame propagator preserves Euclidean norms on `ℝ³`. -/
theorem norm_darbouxFrame_apply {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) (v : ℝ³) :
    ‖darbouxFrame κ K s v‖ = ‖v‖ := by
  have hsq : ‖darbouxFrame κ K s v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_darbouxFrame_apply hκ]
  nlinarith [norm_nonneg (darbouxFrame κ K s v), norm_nonneg v]

/-- The position vector `p(s) = F(s) e₀` of the spherical Darboux frame on `S² ⊆ ℝ³`. -/
def darbouxPos (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ := darbouxFrame κ K s (EuclideanSpace.single 0 1)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxPos`. -/
lemma darbouxPos_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxPos κ K s = darbouxFrame κ K s (EuclideanSpace.single 0 1) := by rfl

@[simp] theorem darbouxPos_zero (κ : ℝ → ℝ) (K : ℝ) :
    darbouxPos κ K 0 = EuclideanSpace.single 0 1 := by simp [darbouxPos_def]

/-- The unit tangent vector `t(s) = F(s) e₁` of the spherical Darboux frame. -/
def darbouxTan (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ := darbouxFrame κ K s (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxTan`. -/
lemma darbouxTan_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxTan κ K s = darbouxFrame κ K s (EuclideanSpace.single 1 1) := by rfl

@[simp] theorem darbouxTan_zero (κ : ℝ → ℝ) (K : ℝ) :
    darbouxTan κ K 0 = EuclideanSpace.single 1 1 := by simp [darbouxTan_def]

/-- The spherical binormal vector `b(s) = F(s) e₂` of the spherical Darboux frame. -/
def darbouxBinorm (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ := darbouxFrame κ K s (EuclideanSpace.single 2 1)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxBinorm`. -/
lemma darbouxBinorm_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxBinorm κ K s = darbouxFrame κ K s (EuclideanSpace.single 2 1) := by rfl

@[simp] theorem darbouxBinorm_zero (κ : ℝ → ℝ) (K : ℝ) :
    darbouxBinorm κ K 0 = EuclideanSpace.single 2 1 := by simp [darbouxBinorm_def]

/-- Joint continuity of `(K, s) ↦ darbouxPos κ K s` for continuous `κ`. -/
theorem continuous_uncurry_darbouxPos {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous (fun q : ℝ × ℝ ↦ darbouxPos κ q.1 q.2) :=
  (continuous_uncurry_darbouxFrame hκ).clm_apply continuous_const

/-- Joint continuity of `(K, s) ↦ darbouxTan κ K s` for continuous `κ`. -/
theorem continuous_uncurry_darbouxTan {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous (fun q : ℝ × ℝ ↦ darbouxTan κ q.1 q.2) :=
  (continuous_uncurry_darbouxFrame hκ).clm_apply continuous_const

/-- Joint continuity of `(K, s) ↦ darbouxBinorm κ K s` for continuous `κ`. -/
theorem continuous_uncurry_darbouxBinorm {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous (fun q : ℝ × ℝ ↦ darbouxBinorm κ q.1 q.2) :=
  (continuous_uncurry_darbouxFrame hκ).clm_apply continuous_const

private lemma norm_single_fin3 (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma inner_single_fin3_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left, hij]

private lemma continuous_cross3 {f g : ℝ → ℝ³} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun r ↦ cross3 (f r) (g r) := by
  let E := EuclideanSpace.equiv (Fin 3) ℝ
  have hfun : (fun r ↦ cross3 (f r) (g r)) = fun r ↦ E.symm (fun i ↦ (cross3 (f r) (g r)).ofLp i) :=
    funext fun _ ↦ rfl
  rw [hfun]
  refine E.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hf' (j : Fin 3) : Continuous fun r ↦ (f r).ofLp j :=
    (continuous_apply j).comp (E.continuous.comp hf)
  have hg' (j : Fin 3) : Continuous fun r ↦ (g r).ofLp j :=
    (continuous_apply j).comp (E.continuous.comp hg)
  fin_cases i
  · change Continuous fun r ↦ (cross3 (f r) (g r)).ofLp 0
    rw [show (fun r ↦ (cross3 (f r) (g r)).ofLp 0) =
        (fun r ↦ (f r).ofLp 1) * (fun r ↦ (g r).ofLp 2) -
          (fun r ↦ (f r).ofLp 2) * (fun r ↦ (g r).ofLp 1) from
      funext fun r ↦ cross3_apply_zero _ _]
    exact ((hf' 1).mul (hg' 2)).sub ((hf' 2).mul (hg' 1))
  · change Continuous fun r ↦ (cross3 (f r) (g r)).ofLp 1
    rw [show (fun r ↦ (cross3 (f r) (g r)).ofLp 1) =
        (fun r ↦ (f r).ofLp 2) * (fun r ↦ (g r).ofLp 0) -
          (fun r ↦ (f r).ofLp 0) * (fun r ↦ (g r).ofLp 2) from
      funext fun r ↦ cross3_apply_one _ _]
    exact ((hf' 2).mul (hg' 0)).sub ((hf' 0).mul (hg' 2))
  · change Continuous fun r ↦ (cross3 (f r) (g r)).ofLp 2
    rw [show (fun r ↦ (cross3 (f r) (g r)).ofLp 2) =
        (fun r ↦ (f r).ofLp 0) * (fun r ↦ (g r).ofLp 1) -
          (fun r ↦ (f r).ofLp 1) * (fun r ↦ (g r).ofLp 0) from
      funext fun r ↦ cross3_apply_two _ _]
    exact ((hf' 0).mul (hg' 1)).sub ((hf' 1).mul (hg' 0))

/-- For continuous `κ`, `(darbouxPos κ K s, darbouxTan κ K s, darbouxBinorm κ K s)` is a
right-handed orthonormal frame in `ℝ³` for all `K, s : ℝ`. -/
theorem isRightHandedFrame3_darbouxFrame {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    IsRightHandedFrame3 (darbouxPos κ K s) (darbouxTan κ K s) (darbouxBinorm κ K s) := by
  let p := darbouxPos κ K; let t := darbouxTan κ K; let b := darbouxBinorm κ K
  have hp_norm (r : ℝ) : ‖p r‖ = 1 :=
    (norm_darbouxFrame_apply hκ K r _).trans (norm_single_fin3 0)
  have ht_norm (r : ℝ) : ‖t r‖ = 1 :=
    (norm_darbouxFrame_apply hκ K r _).trans (norm_single_fin3 1)
  have hb_norm (r : ℝ) : ‖b r‖ = 1 :=
    (norm_darbouxFrame_apply hκ K r _).trans (norm_single_fin3 2)
  have hpt (r : ℝ) : ⟪p r, t r⟫ = 0 :=
    (inner_darbouxFrame_apply hκ K r _ _).trans (inner_single_fin3_ne (by decide))
  have hpb (r : ℝ) : ⟪p r, b r⟫ = 0 :=
    (inner_darbouxFrame_apply hκ K r _ _).trans (inner_single_fin3_ne (by decide))
  have htb (r : ℝ) : ⟪t r, b r⟫ = 0 :=
    (inner_darbouxFrame_apply hκ K r _ _).trans (inner_single_fin3_ne (by decide))
  have hb_eq (r : ℝ) : b r = tripleProduct3 (p r) (t r) (b r) • cross3 (p r) (t r) := by
    have hfr : IsRightHandedFrame3 (p r) (t r) (cross3 (p r) (t r)) :=
      (isRightHandedFrame3_iff _ _ _).2 ⟨hp_norm r, ht_norm r, hpt r, rfl⟩
    have hexp := hfr.eq_inner_smul_add (b r)
    rwa [hpb r, zero_smul, zero_add, htb r, zero_smul, zero_add,
      ← tripleProduct3_eq_inner_cross3_left] at hexp
  have htp_sq (r : ℝ) : tripleProduct3 (p r) (t r) (b r) ^ 2 = 1 := by
    have hc_norm : ‖cross3 (p r) (t r)‖ = 1 := by
      rw [norm_cross3_of_inner_eq_zero (hpt r), hp_norm r, ht_norm r, mul_one]
    have h := congrArg (fun v : ℝ³ ↦ ‖v‖ ^ 2) (hb_eq r)
    rw [hb_norm r, one_pow, norm_smul, hc_norm, mul_one, Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have htp_cont : Continuous fun r ↦ tripleProduct3 (p r) (t r) (b r) := by
    rw [show (fun r ↦ tripleProduct3 (p r) (t r) (b r)) = fun r ↦ ⟪p r, cross3 (t r) (b r)⟫ from
      funext fun r ↦ tripleProduct3_def (p r) (t r) (b r)]
    exact ((continuous_darbouxFrame hκ K).clm_apply continuous_const).inner
      (continuous_cross3 ((continuous_darbouxFrame hκ K).clm_apply continuous_const)
        ((continuous_darbouxFrame hκ K).clm_apply continuous_const))
  have htp_one : tripleProduct3 (p s) (t s) (b s) = 1 := by
    have h0 : tripleProduct3 (p 0) (t 0) (b 0) = 1 := by
      simpa [p, t, b, EuclideanSpace.basisFun_apply] using
        isRightHandedFrame3_basisFun.tripleProduct3_eq_one
    by_contra hne
    have hneg : tripleProduct3 (p s) (t s) (b s) = -1 :=
      (sq_eq_one_iff.1 (htp_sq s)).resolve_left hne
    have hzm : (0 : ℝ) ∈ Set.Icc (tripleProduct3 (p s) (t s) (b s))
        (tripleProduct3 (p 0) (t 0) (b 0)) := by rw [h0, hneg]; exact ⟨by norm_num, by norm_num⟩
    rcases le_total 0 s with hs0 | hs0
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs0 htp_cont.continuousOn hzm
      dsimp only at hc; have hsq := htp_sq c; rw [hc] at hsq; norm_num at hsq
    · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs0 htp_cont.continuousOn hzm
      dsimp only at hc; have hsq := htp_sq c; rw [hc] at hsq; norm_num at hsq
  refine (isRightHandedFrame3_iff _ _ _).2 ⟨hp_norm s, ht_norm s, hpt s, ?_⟩
  change b s = cross3 (p s) (t s); rw [hb_eq s, htp_one, one_smul]

/-- The Darboux frame propagator bundled as a linear isometry equivalence `ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
def darbouxFrameIso (κ : ℝ → ℝ) (hκ : Continuous κ) (K s : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun := darbouxFrame κ K s
  invFun := (star (darbouxFrame κ K s) : ℝ³ →L[ℝ] ℝ³)
  map_add' := map_add _; map_smul' := map_smul _
  left_inv v := by
    have h := congrArg (fun T : ℝ³ →L[ℝ] ℝ³ ↦ T v)
      (Unitary.coe_star_mul_self ⟨darbouxFrame κ K s, darbouxFrame_mem_unitary hκ K s⟩)
    simpa [ContinuousLinearMap.mul_def] using h
  right_inv v := by
    have h := congrArg (fun T : ℝ³ →L[ℝ] ℝ³ ↦ T v)
      (Unitary.coe_mul_star_self ⟨darbouxFrame κ K s, darbouxFrame_mem_unitary hκ K s⟩)
    simpa [ContinuousLinearMap.mul_def] using h
  norm_map' := norm_darbouxFrame_apply hκ K s

@[simp] theorem darbouxFrameIso_apply (κ : ℝ → ℝ) (hκ : Continuous κ) (K s : ℝ) (v : ℝ³) :
    darbouxFrameIso κ hκ K s v = darbouxFrame κ K s v := by rfl

@[simp] theorem darbouxFrameIso_symm_apply (κ : ℝ → ℝ) (hκ : Continuous κ) (K s : ℝ) (v : ℝ³) :
    (darbouxFrameIso κ hκ K s).symm v = (star (darbouxFrame κ K s) : ℝ³ →L[ℝ] ℝ³) v := by rfl

@[simp] theorem darbouxFrameIso_toContinuousLinearMap (κ : ℝ → ℝ) (hκ : Continuous κ) (K s : ℝ) :
    (darbouxFrameIso κ hκ K s).toContinuousLinearMap = darbouxFrame κ K s := by ext v; simp

@[simp] theorem darbouxFrameIso_zero (κ : ℝ → ℝ) (hκ : Continuous κ) (K : ℝ) :
    darbouxFrameIso κ hκ K 0 = LinearIsometryEquiv.refl ℝ ℝ³ := by ext v; simp

private lemma hasDerivAt_darbouxFrame_apply {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) (v : ℝ³) :
    HasDerivAt (fun r ↦ darbouxFrame κ K r v) (darbouxFrame κ K s (darbouxGen κ K s v)) s := by
  simpa using (hasDerivAt_darbouxFrame hκ K s).clm_apply (hasDerivAt_const s v)

/-- First Darboux frame ODE: `p'(s) = K • t(s)`. -/
theorem hasDerivAt_darbouxPos {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (darbouxPos κ K) (K • darbouxTan κ K s) s := by
  rw [show darbouxPos κ K = fun r ↦ darbouxFrame κ K r (EuclideanSpace.single 0 1) from
    funext (darbouxPos_def κ K)]
  simpa [darbouxTan_def] using hasDerivAt_darbouxFrame_apply hκ K s (EuclideanSpace.single 0 1)

/-- Second Darboux frame ODE: `t'(s) = (-K) • p(s) + κ s • b(s)`. -/
theorem hasDerivAt_darbouxTan {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (darbouxTan κ K) ((-K) • darbouxPos κ K s + κ s • darbouxBinorm κ K s) s := by
  rw [show darbouxTan κ K = fun r ↦ darbouxFrame κ K r (EuclideanSpace.single 1 1) from
    funext (darbouxTan_def κ K)]
  simpa [darbouxPos_def, darbouxBinorm_def] using
    hasDerivAt_darbouxFrame_apply hκ K s (EuclideanSpace.single 1 1)

/-- Third Darboux frame ODE: `b'(s) = (-(κ s)) • t(s)`. -/
theorem hasDerivAt_darbouxBinorm {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (darbouxBinorm κ K) ((-(κ s)) • darbouxTan κ K s) s := by
  rw [show darbouxBinorm κ K = fun r ↦ darbouxFrame κ K r (EuclideanSpace.single 2 1) from
    funext (darbouxBinorm_def κ K)]
  simpa [darbouxTan_def] using hasDerivAt_darbouxFrame_apply hκ K s (EuclideanSpace.single 2 1)

/-- Periodic monodromy over one period: if `Function.Periodic κ L`, then
`darbouxFrame κ K (s + L) = (darbouxFrame κ K L).comp (darbouxFrame κ K s)`. -/
theorem darbouxFrame_add_period {κ : ℝ → ℝ} (hκ : Continuous κ) {L : ℝ}
    (hper : Function.Periodic κ L) (K s : ℝ) :
    darbouxFrame κ K (s + L) = (darbouxFrame κ K L).comp (darbouxFrame κ K s) := by
  have hf : ∀ r, HasDerivAt (fun x ↦ darbouxFrame κ K (x + L))
      (darbouxFrame κ K (r + L) * darbouxGen κ K r) r := fun r ↦ by
    have hd := (hasDerivAt_darbouxFrame hκ K (r + L)).comp_add_const r L
    have hgen : darbouxGen κ K (r + L) = darbouxGen κ K r := by simp [darbouxGen_def, hper r]
    rw [hgen] at hd; exact hd
  simpa [darbouxFrame_def, ContinuousLinearMap.mul_def] using
    TauCeti.eq_mul_dysonSeries (continuous_darbouxGen hκ K) hf s

/-- Periodic monodromy over `m` periods: if `Function.Periodic κ L`, then
`darbouxFrame κ K (s + m * L) = (darbouxFrame κ K L ^ m).comp (darbouxFrame κ K s)`. -/
theorem darbouxFrame_natCast_mul_period {κ : ℝ → ℝ} (hκ : Continuous κ) {L : ℝ}
    (hper : Function.Periodic κ L) (K s : ℝ) (m : ℕ) :
    darbouxFrame κ K (s + (m : ℝ) * L) = (darbouxFrame κ K L ^ m).comp (darbouxFrame κ K s) := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero]; rfl
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, darbouxFrame_add_period hκ hper, ih,
      pow_succ']; rfl

private lemma hasDerivAt_star_darbouxFrame {κ : ℝ → ℝ} (hκ : Continuous κ) (K u : ℝ) :
    HasDerivAt (fun r ↦ star (darbouxFrame κ K r))
      (-(darbouxGen κ K u * star (darbouxFrame κ K u))) u := by
  refine ((hasDerivAt_darbouxFrame hκ K u).star).congr_deriv ?_
  rw [← ContinuousLinearMap.mul_def, star_mul, star_darbouxGen, neg_mul]

/-- Duhamel difference formula for the parameter dependence of `darbouxFrame κ K s` on `K`. -/
theorem darbouxFrame_sub_eq_smul_integral {κ : ℝ → ℝ} (hκ : Continuous κ) (K' K s : ℝ) :
    darbouxFrame κ K' s - darbouxFrame κ K s =
      (K' - K) • ((∫ u in (0 : ℝ)..s,
        darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K u)) *
          darbouxFrame κ K s) := by
  have hd (u : ℝ) :
      HasDerivAt (fun r ↦ (darbouxFrame κ K' r - darbouxFrame κ K r) * star (darbouxFrame κ K r))
        ((K' - K) • (darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K u))) u := by
    refine (((hasDerivAt_darbouxFrame hκ K' u).sub (hasDerivAt_darbouxFrame hκ K u)).mul
      (hasDerivAt_star_darbouxFrame hκ K u)).congr_deriv ?_
    simp only [← ContinuousLinearMap.mul_def]
    calc (darbouxFrame κ K' u * darbouxGen κ K' u - darbouxFrame κ K u * darbouxGen κ K u) *
            star (darbouxFrame κ K u) +
          (darbouxFrame κ K' u - darbouxFrame κ K u) *
            -(darbouxGen κ K u * star (darbouxFrame κ K u))
        = darbouxFrame κ K' u * (darbouxGen κ K' u - darbouxGen κ K u) *
            star (darbouxFrame κ K u) := by noncomm_ring
      _ = (K' - K) • (darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K u)) := by
          rw [darbouxGen_sub, mul_smul_comm, smul_mul_assoc]
  have hint_cont : Continuous fun u ↦
      darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K u) :=
    (((continuous_darbouxFrame hκ K').mul continuous_const).mul
      (continuous_star.comp (continuous_darbouxFrame hκ K)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    ((hint_cont.const_smul (K' - K)).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_smul,
    show (darbouxFrame κ K' 0 - darbouxFrame κ K 0) * star (darbouxFrame κ K 0) = 0 by simp,
    sub_zero] at hftc
  have hunit := Unitary.coe_star_mul_self ⟨darbouxFrame κ K s, darbouxFrame_mem_unitary hκ K s⟩
  calc darbouxFrame κ K' s - darbouxFrame κ K s
      = ((darbouxFrame κ K' s - darbouxFrame κ K s) * star (darbouxFrame κ K s)) *
          darbouxFrame κ K s := by rw [mul_assoc, hunit, mul_one]
    _ = (K' - K) • ((∫ u in (0 : ℝ)..s, darbouxFrame κ K' u * darbouxGen 0 1 0 *
            star (darbouxFrame κ K u)) * darbouxFrame κ K s) := by rw [← hftc, smul_mul_assoc]

/-- Differentiability of `K ↦ darbouxFrame κ K s` with respect to the sphere curvature `K` for
any continuous `κ`, with explicit Duhamel integral derivative. -/
theorem hasDerivAt_darbouxFrame_param {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (fun K' ↦ darbouxFrame κ K' s)
      ((∫ u in (0 : ℝ)..s,
        darbouxFrame κ K u * darbouxGen 0 1 0 * star (darbouxFrame κ K u)) *
          darbouxFrame κ K s) K := by
  rw [hasDerivAt_iff_tendsto_slope]
  let g : ℝ → ℝ³ →L[ℝ] ℝ³ := fun K' ↦
    (∫ u in (0 : ℝ)..s, darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K u)) *
      darbouxFrame κ K s
  have hg_cont : Continuous g :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((((continuous_uncurry_darbouxFrame hκ).mul continuous_const).mul
        (continuous_star.comp ((continuous_darbouxFrame hκ K).comp continuous_snd)))) 0 s).mul
      continuous_const
  change Tendsto (slope (fun K' ↦ darbouxFrame κ K' s) K) (𝓝[≠] K) (𝓝 (g K))
  refine (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K' (hK' : K' ≠ K)
  rw [slope_def_module, darbouxFrame_sub_eq_smul_integral hκ K' K s, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hK'), one_smul]

/-- Joint continuity in `(K, s)` of the `K`-derivative of `darbouxFrame κ K s`. -/
theorem continuous_deriv_darbouxFrame_param {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous fun q : ℝ × ℝ ↦ deriv (fun K' ↦ darbouxFrame κ K' q.2) q.1 := by
  rw [show (fun q : ℝ × ℝ ↦ deriv (fun K' ↦ darbouxFrame κ K' q.2) q.1) =
      fun q : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..q.2,
        darbouxFrame κ q.1 u * darbouxGen 0 1 0 * star (darbouxFrame κ q.1 u)) *
          darbouxFrame κ q.1 q.2 from
    funext fun q ↦ (hasDerivAt_darbouxFrame_param hκ q.1 q.2).deriv]
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun K' u ↦ darbouxFrame κ K' u * darbouxGen 0 1 0 * star (darbouxFrame κ K' u))
    (((continuous_uncurry_darbouxFrame hκ).mul continuous_const).mul
      (continuous_star.comp (continuous_uncurry_darbouxFrame hκ)))).mul
    (continuous_uncurry_darbouxFrame hκ)

end DarbouxFrameODE

section RescaledDisplacement

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The rescaled Darboux displacement vector `∫ u in 0..s, darbouxTan κ K u`. -/
def darbouxDisp (κ : ℝ → ℝ) (K s : ℝ) : ℝ³ := ∫ u in (0 : ℝ)..s, darbouxTan κ K u

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxDisp`. -/
lemma darbouxDisp_def (κ : ℝ → ℝ) (K s : ℝ) :
    darbouxDisp κ K s = ∫ u in (0 : ℝ)..s, darbouxTan κ K u := by rfl

@[simp] theorem darbouxDisp_zero (κ : ℝ → ℝ) (K : ℝ) : darbouxDisp κ K 0 = 0 := by
  simp [darbouxDisp_def]

/-- Scaling `darbouxDisp κ K s` by `K` recovers `darbouxPos κ K s - darbouxPos κ K 0`. -/
theorem smul_darbouxDisp_eq_sub {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    K • darbouxDisp κ K s = darbouxPos κ K s - darbouxPos κ K 0 := by
  rw [darbouxDisp_def, ← intervalIntegral.integral_smul]
  have hcont : Continuous fun u ↦ K • darbouxTan κ K u := by
    simp_rw [darbouxTan_def]
    exact (continuous_const (y := K)).smul
      ((continuous_darbouxFrame hκ K).clm_apply continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_darbouxPos hκ K u) (hcont.intervalIntegrable 0 s)

/-- Joint continuity of `(K, s) ↦ darbouxDisp κ K s` for continuous `κ`. -/
theorem continuous_darbouxDisp {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous fun q : ℝ × ℝ ↦ darbouxDisp κ q.1 q.2 := by
  simpa only [darbouxDisp_def] using intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun K u ↦ darbouxTan κ K u) (continuous_uncurry_darbouxTan hκ)

private lemma hasDerivAt_darbouxTan_param {κ : ℝ → ℝ} (hκ : Continuous κ) (K u : ℝ) :
    HasDerivAt (fun K' ↦ darbouxTan κ K' u)
      ((deriv (fun K' ↦ darbouxFrame κ K' u) K) (EuclideanSpace.single 1 1)) K := by
  have h1 := hasDerivAt_darbouxFrame_param hκ K u
  simpa [darbouxTan_def, h1.deriv] using
    h1.clm_apply (hasDerivAt_const K (EuclideanSpace.single 1 (1 : ℝ)))

/-- Differentiability of `K ↦ darbouxDisp κ K s` with respect to `K` for continuous `κ`. -/
theorem hasDerivAt_darbouxDisp_param {κ : ℝ → ℝ} (hκ : Continuous κ) (K s : ℝ) :
    HasDerivAt (fun K' ↦ darbouxDisp κ K' s)
      (∫ u in (0 : ℝ)..s, deriv (fun K' ↦ darbouxTan κ K' u) K) K := by
  let F : ℝ → ℝ → ℝ³ := fun K' u ↦ darbouxTan κ K' u
  let F' : ℝ → ℝ → ℝ³ := fun K' u ↦
    (deriv (fun r ↦ darbouxFrame κ r u) K') (EuclideanSpace.single 1 1)
  have hF_cont : Continuous (Function.uncurry F) := continuous_uncurry_darbouxTan hκ
  have hF'_cont : Continuous (Function.uncurry F') :=
    (continuous_deriv_darbouxFrame_param hκ).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (K - 1) (K + 1) ×ˢ [[(0 : ℝ), s]]) hF'_cont.continuousOn
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun _ ↦ C) (s := Metric.ball K 1) (Metric.ball_mem_nhds K one_pos)
    (Eventually.of_forall fun K' ↦ (hF_cont.uncurry_left K').aestronglyMeasurable)
    ((hF_cont.uncurry_left K).intervalIntegrable 0 s)
    (hF'_cont.uncurry_left K).aestronglyMeasurable
    (Eventually.of_forall fun u hu K' hK' ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hK'
      exact hC (K', u) ⟨⟨by linarith, by linarith⟩, Set.uIoc_subset_uIcc hu⟩)
    (continuous_const.intervalIntegrable 0 s)
    (Eventually.of_forall fun u _ K' _ ↦ hasDerivAt_darbouxTan_param hκ K' u)).2
  rw [show (fun u ↦ F' K u) = fun u ↦ deriv (fun K' ↦ darbouxTan κ K' u) K from
    funext fun u ↦ (hasDerivAt_darbouxTan_param hκ K u).deriv.symm] at hd
  exact hd

/-- Joint continuity in `(K, s)` of the `K`-derivative of `darbouxDisp κ K s`. -/
theorem continuous_deriv_darbouxDisp_param {κ : ℝ → ℝ} (hκ : Continuous κ) :
    Continuous fun q : ℝ × ℝ ↦ deriv (fun K' ↦ darbouxDisp κ K' q.2) q.1 := by
  rw [show (fun q : ℝ × ℝ ↦ deriv (fun K' ↦ darbouxDisp κ K' q.2) q.1) =
      fun q : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..q.2,
        (deriv (fun r ↦ darbouxFrame κ r u) q.1) (EuclideanSpace.single 1 1) from by
    ext1 q; rw [(hasDerivAt_darbouxDisp_param hκ q.1 q.2).deriv]
    congr 1; exact funext fun u ↦ (hasDerivAt_darbouxTan_param hκ q.1 u).deriv]
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (f := fun K' u ↦ (deriv (fun r ↦ darbouxFrame κ r u) K') (EuclideanSpace.single 1 1))
    ((continuous_deriv_darbouxFrame_param hκ).clm_apply continuous_const)

/-- `K ↦ darbouxDisp κ K L` is `C¹` on `ℝ` for every continuous `κ` and `L : ℝ`. -/
theorem contDiff_darbouxDisp_param {κ : ℝ → ℝ} (hκ : Continuous κ) (L : ℝ) :
    ContDiff ℝ 1 (fun K ↦ darbouxDisp κ K L) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun K ↦ (hasDerivAt_darbouxDisp_param hκ K L).differentiableAt,
    (continuous_deriv_darbouxDisp_param hκ).comp (continuous_id.prodMk continuous_const)⟩

private lemma darbouxFrame_unique {κ : ℝ → ℝ} (K : ℝ) {f₁ g₁ f₂ g₂ f₃ g₃ : ℝ → ℝ³}
    (hf₁ : ∀ s, HasDerivAt f₁ (K • f₂ s) s) (hg₁ : ∀ s, HasDerivAt g₁ (K • g₂ s) s)
    (hf₂ : ∀ s, HasDerivAt f₂ ((-K) • f₁ s + κ s • f₃ s) s)
    (hg₂ : ∀ s, HasDerivAt g₂ ((-K) • g₁ s + κ s • g₃ s) s)
    (hf₃ : ∀ s, HasDerivAt f₃ ((-(κ s)) • f₂ s) s)
    (hg₃ : ∀ s, HasDerivAt g₃ ((-(κ s)) • g₂ s) s)
    (h0₁ : f₁ 0 = g₁ 0) (h0₂ : f₂ 0 = g₂ 0) (h0₃ : f₃ 0 = g₃ 0) (s : ℝ) :
    f₁ s = g₁ s ∧ f₂ s = g₂ s ∧ f₃ s = g₃ s := by
  let E : ℝ → ℝ := fun r ↦ ‖(f₁ - g₁) r‖ ^ 2 + ‖(f₂ - g₂) r‖ ^ 2 + ‖(f₃ - g₃) r‖ ^ 2
  have hE (r : ℝ) : HasDerivAt E 0 r := by
    have hd1 := (((hf₁ r).sub (hg₁ r)).congr_deriv (by rw [← smul_sub])).norm_sq
    have hd2 := (((hf₂ r).sub (hg₂ r)).congr_deriv (by
      change (-K) • f₁ r + κ r • f₃ r - ((-K) • g₁ r + κ r • g₃ r) =
        (-K) • (f₁ - g₁) r + κ r • (f₃ - g₃) r
      simp only [Pi.sub_apply, smul_sub]; abel)).norm_sq
    have hd3 := (((hf₃ r).sub (hg₃ r)).congr_deriv (by rw [← smul_sub])).norm_sq
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    simp only [inner_add_right, real_inner_smul_right, Pi.sub_apply,
      real_inner_comm (f₂ r - g₂ r) (f₁ r - g₁ r),
      real_inner_comm (f₃ r - g₃ r) (f₂ r - g₂ r)]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hE r).differentiableAt) fun r ↦ (hE r).deriv
  have hEs : E s = 0 := by simpa [E, h0₁, h0₂, h0₃] using hconst s 0
  have hsq : ∀ v : ℝ³, ‖v‖ ^ 2 ≤ E s → v = 0 := fun v hv ↦
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (hv.trans_eq hEs) (sq_nonneg _)))
  have h1 : f₁ s = g₁ s := sub_eq_zero.1 (hsq ((f₁ - g₁) s) (by
    dsimp only [E]; linarith [sq_nonneg ‖(f₂ - g₂) s‖, sq_nonneg ‖(f₃ - g₃) s‖]))
  have h2 : f₂ s = g₂ s := sub_eq_zero.1 (hsq ((f₂ - g₂) s) (by
    dsimp only [E]; linarith [sq_nonneg ‖(f₁ - g₁) s‖, sq_nonneg ‖(f₃ - g₃) s‖]))
  have h3 : f₃ s = g₃ s := sub_eq_zero.1 (hsq ((f₃ - g₃) s) (by
    dsimp only [E]; linarith [sq_nonneg ‖(f₁ - g₁) s‖, sq_nonneg ‖(f₂ - g₂) s‖]))
  exact ⟨h1, h2, h3⟩

private noncomputable def planarEmbed (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℝ³ where
  toFun v := ⟪u, v⟫ • EuclideanSpace.single 1 1 +
    ⟪EuclideanGeometry.rot90 u, v⟫ • EuclideanSpace.single 2 1
  map_add' x y := by simp only [inner_add_right, add_smul]; abel
  map_smul' c x := by simp only [real_inner_smul_right, smul_smul, RingHom.id_apply, smul_add]
  norm_map' v := by
    have hsq : ‖⟪u, v⟫ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ⟪EuclideanGeometry.rot90 u, v⟫ • EuclideanSpace.single 2 1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
        PiLp.single_apply]
      norm_num
      rw [EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu v,
        real_inner_comm v u, real_inner_comm v (EuclideanGeometry.rot90 u)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **Planar correspondence at `K = 0`**: for a `C²` unit-speed planar curve `γ`, the Euclidean
norm of the rescaled Darboux displacement at `K = 0` equals the chord length `‖γ s - γ 0‖`. -/
theorem norm_darbouxDisp_zero_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ s, ‖deriv γ s‖ = 1) (s : ℝ) :
    ‖darbouxDisp (EuclideanGeometry.planarSignedCurvature γ) 0 s‖ = ‖γ s - γ 0‖ := by
  let κ := EuclideanGeometry.planarSignedCurvature γ
  have hκ : Continuous κ := by
    have h_eq : κ = fun r ↦ ⟪EuclideanGeometry.rot90CLM (deriv γ r), deriv (deriv γ) r⟫ :=
      funext fun r ↦ by
        dsimp [κ]
        rw [EuclideanGeometry.planarSignedCurvature_of_norm_deriv_eq_one (hunit r),
          EuclideanGeometry.planarCross_eq_inner_rot90, EuclideanGeometry.rot90CLM_apply]
    rw [h_eq]
    have hd1 : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
    have hd2 : Continuous (deriv (deriv γ)) :=
      ((hγ.of_le (by norm_num) : ContDiff ℝ ((1 : ℕ) + 1) γ).deriv').continuous_deriv le_rfl
    exact (EuclideanGeometry.rot90CLM.continuous.comp hd1).inner hd2
  let Φ := planarEmbed (deriv γ 0) (hunit 0)
  have hT_eq : EuclideanGeometry.planarUnitTangent γ = deriv γ :=
    funext fun r ↦ EuclideanGeometry.planarUnitTangent_of_norm_deriv_eq_one (hunit r)
  have hN_eq : EuclideanGeometry.planarUnitNormal γ = fun r ↦ EuclideanGeometry.rot90 (deriv γ r) :=
    funext fun r ↦ by rw [EuclideanGeometry.planarUnitNormal_def, hT_eq]
  have hdT (u : ℝ) : HasDerivAt (fun r ↦ Φ (deriv γ r))
      ((-0 : ℝ) • EuclideanSpace.single 0 1 + κ u • Φ (EuclideanGeometry.rot90 (deriv γ u))) u := by
    have h1 := EuclideanGeometry.hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one
      (γ := γ) (t := u) hγ.contDiffAt (hunit u)
    rw [hT_eq, hN_eq] at h1
    have h2 := Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h1
    dsimp only [κ, Function.comp_def] at h2 ⊢; simpa using h2
  have hdN (u : ℝ) : HasDerivAt (fun r ↦ Φ (EuclideanGeometry.rot90 (deriv γ r)))
      ((-(κ u)) • Φ (deriv γ u)) u := by
    have h1 := EuclideanGeometry.hasDerivAt_planarUnitNormal_of_norm_deriv_eq_one
      (γ := γ) (t := u) hγ.contDiffAt (hunit u)
    rw [hT_eq, hN_eq] at h1
    have h2 := Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h1
    dsimp only [κ, Function.comp_def] at h2 ⊢; simpa using h2
  have htan (r : ℝ) : darbouxTan κ 0 r = Φ (deriv γ r) :=
    (darbouxFrame_unique (κ := κ) 0 (hasDerivAt_darbouxPos hκ 0)
      (fun u ↦ by simpa using hasDerivAt_const u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (hasDerivAt_darbouxTan hκ 0) hdT (hasDerivAt_darbouxBinorm hκ 0) hdN (by simp)
      (by simp [Φ, planarEmbed, hunit 0, EuclideanGeometry.inner_rot90_self])
      (by simp [Φ, planarEmbed, hunit 0, EuclideanGeometry.norm_rot90,
        EuclideanGeometry.inner_self_rot90]) r).2.1
  have hint_γ : IntervalIntegrable (deriv γ) volume 0 s :=
    (hγ.continuous_deriv (by norm_num)).intervalIntegrable 0 s
  have hdisp : darbouxDisp κ 0 s = Φ (γ s - γ 0) := by
    rw [darbouxDisp_def]; simp_rw [htan]
    change ∫ u in (0 : ℝ)..s, Φ.toContinuousLinearMap (deriv γ u) = Φ (γ s - γ 0)
    rw [Φ.toContinuousLinearMap.intervalIntegral_comp_comm hint_γ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hγ.differentiable (by norm_num) u).hasDerivAt) hint_γ]
    rfl
  rw [hdisp, Φ.norm_map]

end RescaledDisplacement

section EndpointAngleCalculus

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Spherical endpoint angle bound: for `0 ≤ K`, `0 ≤ s`, and `K * s ≤ π`, the spherical angle
between `darbouxPos κ K 0` and `darbouxPos κ K s` is at most `K * s`. -/
theorem angle_darbouxPos_le {κ : ℝ → ℝ} (hκ : Continuous κ) {K s : ℝ} (hK : 0 ≤ K)
    (hs : 0 ≤ s) (hKs : K * s ≤ Real.pi) :
    InnerProductGeometry.angle (darbouxPos κ K 0) (darbouxPos κ K s) ≤ K * s := by
  rcases eq_or_lt_of_le hKs with hpi | hlt_pi
  · exact (angle_le_pi _ _).trans_eq hpi.symm
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hconst : darbouxPos κ 0 s = darbouxPos κ 0 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hasDerivAt_darbouxPos hκ 0 r).differentiableAt)
        (fun r ↦ (by simpa using hasDerivAt_darbouxPos hκ 0 r :
          HasDerivAt (darbouxPos κ 0) 0 r).deriv) s 0
    simp [hconst]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  let p := darbouxPos κ K; let t := darbouxTan κ K; let b := darbouxBinorm κ K
  have hp0_norm : ‖p 0‖ = 1 := (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t
  have hps_norm : ‖p s‖ = 1 := (isRightHandedFrame3_darbouxFrame hκ K s).norm_t
  have hcos_η : ∀ η ∈ Set.Ioo 0 (Real.pi - K * s), Real.cos (K * s + η) ≤ ⟪p 0, p s⟫ := by
    intro η ⟨hη0, hηpi⟩
    let ε := η / 2; let δ := η / (2 * (K * s))
    let φ : ℝ → ℝ := fun r ↦ K * (1 + δ) * r + ε
    let h : ℝ → ℝ := fun r ↦ ⟪p 0, p r⟫ - Real.cos (φ r)
    have hε0 : 0 < ε := half_pos hη0; have hδ0 : 0 < δ := div_pos hη0 (by positivity)
    have hφs : φ s = K * s + η := by
      dsimp [φ, ε, δ]; field_simp [(mul_pos hK_pos hs_pos).ne']; ring
    have h0_pos : 0 < h 0 := by
      have hεpi : ε < Real.pi := by dsimp [ε]; linarith [hηpi, mul_pos hK_pos hs_pos]
      have hcos_lt : Real.cos ε < 1 := (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hε0.le, hεpi.le⟩ hε0).trans_eq Real.cos_zero
      have hpp : ⟪p 0, p 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp0_norm, one_pow]
      dsimp [h, φ]; rw [mul_zero, zero_add, hpp]; linarith
    have hh_cont : Continuous h :=
      (continuous_const.inner ((continuous_darbouxFrame hκ K).clm_apply continuous_const)).sub
        (Real.continuous_cos.comp (by fun_prop))
    by_contra hneg; push Not at hneg
    let S : Set ℝ := {r ∈ Set.Icc 0 s | h r ≤ 0}
    have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.1⟩
    let r₀ := sInf S
    have hr₀_mem : r₀ ∈ S := (isClosed_Icc.inter (isClosed_Iic.preimage hh_cont)).csInf_mem
      ⟨s, ⟨hs_pos.le, le_rfl⟩, show h s ≤ 0 by dsimp [h]; rw [hφs]; linarith⟩ hS_bdd
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_mem.1.1 fun h0 ↦ by
      rw [← h0] at hr₀_mem; linarith [hr₀_mem.2, h0_pos]
    have hh_pos_lt : ∀ r ∈ Set.Ico 0 r₀, 0 < h r := fun r hr ↦ by
      by_contra hle; push Not at hle
      exact absurd (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hr₀_mem.1.2⟩, hle⟩) (not_le_of_gt hr.2)
    have hh_ge0 : 0 ≤ h r₀ := ge_of_tendsto (hh_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (Filter.eventually_of_mem (Ico_mem_nhdsLT hr₀_pos)
        fun r hr ↦ (hh_pos_lt r hr).le)
    have hr₀_eq : h r₀ = 0 := le_antisymm hr₀_mem.2 hh_ge0
    have hφr₀_pos : 0 < φ r₀ := by
      have : 0 ≤ K * (1 + δ) * r₀ := mul_nonneg (mul_nonneg hK_pos.le (by linarith)) hr₀_pos.le
      dsimp [φ]; linarith
    have hφr₀_lt : φ r₀ < Real.pi := by
      have : 0 ≤ K * (1 + δ) := mul_nonneg hK_pos.le (by linarith)
      have : φ r₀ ≤ φ s := by dsimp [φ]; nlinarith [hr₀_mem.1.2]
      linarith
    let h' := K * ⟪p 0, t r₀⟫ + K * (1 + δ) * Real.sin (φ r₀)
    have hh_deriv : HasDerivAt h h' r₀ := by
      have hp_d := (hasDerivAt_const r₀ (p 0)).inner ℝ (hasDerivAt_darbouxPos hκ K r₀)
      have hφ_d : HasDerivAt φ (K * (1 + δ)) r₀ := by
        simpa [φ] using (((hasDerivAt_id r₀).const_mul (K * (1 + δ))).add_const ε)
      refine (hp_d.sub ((Real.hasDerivAt_cos (φ r₀)).comp r₀ hφ_d)).congr_deriv ?_
      simp only [h', real_inner_smul_right, inner_zero_left, neg_mul, sub_neg_eq_add]; ring
    have hh'_le : h' ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hh_deriv).mono_left
        (nhdsLT_le_nhdsNE r₀)) ?_
      filter_upwards [Ico_mem_nhdsLT hr₀_pos, self_mem_nhdsWithin] with r hr (hr_lt : r < r₀)
      rw [slope_def_field, hr₀_eq, sub_zero, div_le_iff_of_neg (sub_neg.2 hr_lt)]
      linarith [hh_pos_lt r hr]
    have hcos_eq : ⟪p 0, p r₀⟫ = Real.cos (φ r₀) :=
      sub_eq_zero.1 (show ⟪p 0, p r₀⟫ - Real.cos (φ r₀) = 0 from hr₀_eq)
    have hpt_sq : ⟪p 0, t r₀⟫ ^ 2 ≤ Real.sin (φ r₀) ^ 2 := by
      have hfr : IsRightHandedFrame3 (p r₀) (t r₀) (b r₀) :=
        isRightHandedFrame3_darbouxFrame hκ K r₀
      have hexp : p 0 = ⟪p 0, p r₀⟫ • p r₀ + ⟪p 0, t r₀⟫ • t r₀ + ⟪p 0, b r₀⟫ • b r₀ := by
        simpa [real_inner_comm] using hfr.eq_inner_smul_add (p 0)
      have hsq : ‖p 0‖ ^ 2 = ⟪p 0, p r₀⟫ ^ 2 + ⟪p 0, t r₀⟫ ^ 2 + ⟪p 0, b r₀⟫ ^ 2 := by
        conv_lhs => rw [hexp, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hfr.inner_t_t, hfr.inner_n_n, hfr.inner_b_b, hfr.inner_t_n, hfr.inner_n_t,
          hfr.inner_t_b, hfr.inner_b_t, hfr.inner_n_b, hfr.inner_b_n]
        ring
      rw [hp0_norm, one_pow, hcos_eq] at hsq
      nlinarith [Real.sin_sq_add_cos_sq (φ r₀), sq_nonneg ⟪p 0, b r₀⟫]
    have hsin_pos : 0 < Real.sin (φ r₀) := Real.sin_pos_of_pos_of_lt_pi hφr₀_pos hφr₀_lt
    have hneg_sin_le : -Real.sin (φ r₀) ≤ ⟪p 0, t r₀⟫ := (abs_le_of_sq_le_sq' hpt_sq hsin_pos.le).1
    have h1 : K * (-Real.sin (φ r₀)) + K * (1 + δ) * Real.sin (φ r₀) ≤ h' := by
      dsimp [h']; nlinarith [hK_pos]
    linarith [show (0 : ℝ) < K * δ * Real.sin (φ r₀) from by positivity]
  have hcos_le : Real.cos (K * s) ≤ ⟪p 0, p s⟫ := by
    have htend : Tendsto (fun η ↦ Real.cos (K * s + η)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos (K * s))) := by
      have h1 : Tendsto (fun η ↦ Real.cos (K * s + η)) (𝓝 (0 : ℝ)) (𝓝 (Real.cos (K * s + 0))) :=
        (Real.continuous_cos.comp (continuous_const.add continuous_id)).continuousAt
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 hlt_pi)) hcos_η)
  rw [inner_eq_cos_angle_of_norm_eq_one hp0_norm hps_norm] at hcos_le
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨mul_nonneg hK_pos.le hs_pos.le, hlt_pi.le⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hcos_le

/-- The spherical endpoint angle function `K ↦ 2 * arcsin ((K / 2) * ‖darbouxDisp κ K L‖)`. -/
def darbouxEndAngle (κ : ℝ → ℝ) (L K : ℝ) : ℝ :=
  2 * Real.arcsin ((K / 2) * ‖darbouxDisp κ K L‖)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.darbouxEndAngle`. -/
lemma darbouxEndAngle_def (κ : ℝ → ℝ) (L K : ℝ) :
    darbouxEndAngle κ L K = 2 * Real.arcsin ((K / 2) * ‖darbouxDisp κ K L‖) := by rfl

@[simp] theorem darbouxEndAngle_zero (κ : ℝ → ℝ) (L : ℝ) :
    darbouxEndAngle κ L 0 = 0 := by simp [darbouxEndAngle_def]

@[simp] theorem darbouxEndAngle_zero_len (κ : ℝ → ℝ) (K : ℝ) :
    darbouxEndAngle κ 0 K = 0 := by simp [darbouxEndAngle_def]

/-- For `0 ≤ K` and continuous `κ`, `darbouxEndAngle κ L K` equals the unoriented angle between
the endpoints `darbouxPos κ K 0` and `darbouxPos κ K L`. -/
theorem darbouxEndAngle_eq_angle {κ : ℝ → ℝ} (hκ : Continuous κ) (L : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    darbouxEndAngle κ L K = InnerProductGeometry.angle (darbouxPos κ K 0) (darbouxPos κ K L) := by
  have hsub : ‖darbouxPos κ K L - darbouxPos κ K 0‖ =
      2 * Real.sin (InnerProductGeometry.angle (darbouxPos κ K 0) (darbouxPos κ K L) / 2) := by
    rw [norm_sub_rev, norm_sub_eq_two_mul_sin_half_angle
      (isRightHandedFrame3_darbouxFrame hκ K 0).norm_t
      (isRightHandedFrame3_darbouxFrame hκ K L).norm_t]
  rw [← smul_darbouxDisp_eq_sub hκ K L, norm_smul, Real.norm_of_nonneg hK] at hsub
  rw [darbouxEndAngle_def, show (K / 2) * ‖darbouxDisp κ K L‖ =
      Real.sin (InnerProductGeometry.angle (darbouxPos κ K 0) (darbouxPos κ K L) / 2) by
    linarith, Real.arcsin_sin]
  · ring
  · linarith [angle_nonneg (darbouxPos κ K 0) (darbouxPos κ K L), Real.pi_pos]
  · linarith [angle_le_pi (darbouxPos κ K 0) (darbouxPos κ K L)]

/-- Upper bound `darbouxEndAngle κ L K ≤ K * L` when `0 ≤ K`, `0 ≤ L`, and `K * L ≤ π`. -/
theorem darbouxEndAngle_le_mul {κ : ℝ → ℝ} (hκ : Continuous κ) {L K : ℝ} (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hKL : K * L ≤ Real.pi) : darbouxEndAngle κ L K ≤ K * L := by
  rw [darbouxEndAngle_eq_angle hκ L hK]; exact angle_darbouxPos_le hκ hK hL hKL

/-- Strict sub-antipodal bound `darbouxEndAngle κ L K < π` when `0 ≤ K`, `0 ≤ L`, `K * L < π`. -/
theorem darbouxEndAngle_lt_pi {κ : ℝ → ℝ} (hκ : Continuous κ) {L K : ℝ} (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hKL : K * L < Real.pi) : darbouxEndAngle κ L K < Real.pi :=
  (darbouxEndAngle_le_mul hκ hK hL hKL.le).trans_lt hKL

/-- If `darbouxDisp κ 0 L ≠ 0`, then `K ↦ darbouxEndAngle κ L K` is `C¹` at `K = 0`. -/
theorem contDiffAt_darbouxEndAngle_zero {κ : ℝ → ℝ} (hκ : Continuous κ) {L : ℝ}
    (hdisp : darbouxDisp κ 0 L ≠ 0) : ContDiffAt ℝ 1 (darbouxEndAngle κ L) 0 := by
  have harg : ContDiffAt ℝ 1 (fun K ↦ (K / 2) * ‖darbouxDisp κ K L‖) 0 :=
    (contDiffAt_id.div_const 2).mul (((contDiff_darbouxDisp_param hκ L).contDiffAt).norm ℝ hdisp)
  have harc : ContDiffAt ℝ 1 Real.arcsin ((0 / 2 : ℝ) * ‖darbouxDisp κ 0 L‖) := by
    rw [zero_div, zero_mul]; exact Real.contDiffAt_arcsin (by norm_num) (by norm_num)
  rw [show darbouxEndAngle κ L = fun K ↦ 2 * Real.arcsin ((K / 2) * ‖darbouxDisp κ K L‖) from
    funext (darbouxEndAngle_def κ L)]
  exact contDiffAt_const.mul (ContDiffAt.comp (g := Real.arcsin) 0 harc harg)

/-- If `darbouxDisp κ 0 L ≠ 0`, then `K ↦ darbouxEndAngle κ L K` has derivative
`‖darbouxDisp κ 0 L‖ > 0` at `K = 0`. -/
theorem hasDerivAt_darbouxEndAngle_zero {κ : ℝ → ℝ} (hκ : Continuous κ) {L : ℝ}
    (hdisp : darbouxDisp κ 0 L ≠ 0) : HasDerivAt (darbouxEndAngle κ L) ‖darbouxDisp κ 0 L‖ 0 := by
  have hnorm_d := (((contDiff_darbouxDisp_param hκ L).contDiffAt).norm ℝ hdisp
    |>.differentiableAt one_ne_zero).hasDerivAt
  have harg_d : HasDerivAt (fun K ↦ (K / 2) * ‖darbouxDisp κ K L‖)
      ((1 / 2 : ℝ) * ‖darbouxDisp κ 0 L‖) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const 2).mul hnorm_d).congr_deriv ?_; simp
  have harc0 : HasDerivAt Real.arcsin 1 ((0 / 2 : ℝ) * ‖darbouxDisp κ 0 L‖) := by
    simpa using Real.hasDerivAt_arcsin (x := (0 / 2 : ℝ) * ‖darbouxDisp κ 0 L‖) (by simp) (by simp)
  have harc := HasDerivAt.comp (h₂ := Real.arcsin) (0 : ℝ) harc0 harg_d
  rw [show darbouxEndAngle κ L = fun K ↦ 2 * Real.arcsin ((K / 2) * ‖darbouxDisp κ K L‖) from
    funext (darbouxEndAngle_def κ L)]
  exact (harc.const_mul 2).congr_deriv (by ring)

/-- For continuous `κ`, `0 < L`, and `darbouxDisp κ 0 L ≠ 0`, there exists `K₂ ∈ (0, π / L)` such
that `darbouxEndAngle κ L` is strictly positive on `(0, K₂]` and strictly increasing on
`[0, K₂]`. -/
theorem exists_pos_strictMonoOn_darbouxEndAngle {κ : ℝ → ℝ} (hκ : Continuous κ) {L : ℝ}
    (hL : 0 < L) (hdisp : darbouxDisp κ 0 L ≠ 0) :
    ∃ K₂ ∈ Set.Ioo 0 (Real.pi / L),
      (∀ K ∈ Set.Ioc 0 K₂, 0 < darbouxEndAngle κ L K) ∧
      StrictMonoOn (darbouxEndAngle κ L) (Set.Icc 0 K₂) := by
  obtain ⟨f', u, hu, hf'_cont, hf'_deriv⟩ :=
    contDiffAt_one_iff.1 (contDiffAt_darbouxEndAngle_zero hκ hdisp)
  have h0_mem : (0 : ℝ) ∈ u := mem_of_mem_nhds hu
  have hderiv_pos_at_0 : 0 < f' 0 1 := by
    rw [((hf'_deriv 0 h0_mem).hasDerivAt).unique (hasDerivAt_darbouxEndAngle_zero hκ hdisp)]
    exact norm_pos_iff.2 hdisp
  have heval_cont : ContinuousOn (fun K ↦ f' K 1) u :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hf'_cont
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and hu
    (((heval_cont.continuousWithinAt h0_mem).continuousAt hu).eventually
      (lt_mem_nhds hderiv_pos_at_0)))
  let K₂ := min (δ / 2) (Real.pi / (2 * L))
  have hK₂_pos : 0 < K₂ := lt_min (half_pos hδ0) (div_pos Real.pi_pos (mul_pos two_pos hL))
  have hK₂_lt : K₂ < Real.pi / L := (min_le_right _ _).trans_lt
    ((div_lt_div_iff₀ (mul_pos two_pos hL) hL).2 (by nlinarith [Real.pi_pos]))
  have hIcc_sub : Set.Icc 0 K₂ ⊆ Metric.ball (0 : ℝ) δ := fun K hK ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hK.1]
    exact hK.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0))
  have hmono : StrictMonoOn (darbouxEndAngle κ L) (Set.Icc 0 K₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 K₂)
      (fun K hK ↦ ((hf'_deriv K (hδ K (hIcc_sub hK)).1).continuousAt).continuousWithinAt)
      fun K hK ↦ by
        have hball := hδ K (hIcc_sub (interior_subset hK))
        rw [(hf'_deriv K hball.1).hasDerivAt.deriv]; exact hball.2
  refine ⟨K₂, ⟨hK₂_pos, hK₂_lt⟩, fun K hK ↦ ?_, hmono⟩
  rw [← darbouxEndAngle_zero κ L]; exact hmono ⟨le_rfl, hK₂_pos.le⟩ ⟨hK.1.le, hK.2⟩ hK.1

end EndpointAngleCalculus

section ConstantCurvatureWitnesses

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma darbouxFrame_zero_curvature (K s : ℝ) :
    darbouxPos (fun _ ↦ 0) K s =
        Real.cos (K * s) • EuclideanSpace.single 0 1 +
          Real.sin (K * s) • EuclideanSpace.single 1 1 ∧
      darbouxTan (fun _ ↦ 0) K s =
        (-Real.sin (K * s)) • EuclideanSpace.single 0 1 +
          Real.cos (K * s) • EuclideanSpace.single 1 1 ∧
      darbouxBinorm (fun _ ↦ 0) K s = EuclideanSpace.single 2 1 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1; let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  have hc (r : ℝ) : HasDerivAt (fun x ↦ Real.cos (K * x)) (-Real.sin (K * r) * K) r :=
    (Real.hasDerivAt_cos (K * r)).comp r (by simpa using (hasDerivAt_id r).const_mul K)
  have hs (r : ℝ) : HasDerivAt (fun x ↦ Real.sin (K * x)) (Real.cos (K * r) * K) r :=
    (Real.hasDerivAt_sin (K * r)).comp r (by simpa using (hasDerivAt_id r).const_mul K)
  exact darbouxFrame_unique (κ := fun _ ↦ 0) K (hasDerivAt_darbouxPos continuous_const K)
    (fun r ↦ (((hc r).smul_const e₀).add ((hs r).smul_const e₁)).congr_deriv
      (by simp [smul_add, smul_smul, mul_comm]))
    (hasDerivAt_darbouxTan continuous_const K)
    (fun r ↦ (((hs r).neg.smul_const e₀).add ((hc r).smul_const e₁)).congr_deriv
      (by simp [smul_add, smul_smul, mul_comm]))
    (hasDerivAt_darbouxBinorm continuous_const K)
    (fun r ↦ by simpa using hasDerivAt_const r e₂)
    (by simp [e₀]) (by simp [e₁]) (by simp [e₂]) s

/-- Exact great-circle witness at `κ ≡ 0`: `darbouxPos (fun _ ↦ 0) K s` traces
`cos (K * s) • e₀ + sin (K * s) • e₁`. -/
theorem darbouxPos_zero_curvature_eq (K s : ℝ) :
    darbouxPos (fun _ ↦ 0) K s = Real.cos (K * s) • EuclideanSpace.single 0 1 +
      Real.sin (K * s) • EuclideanSpace.single 1 1 := (darbouxFrame_zero_curvature K s).1

/-- Exact planar-circle tangent witness at `K = 0`, `κ ≡ 1`:
`darbouxTan (fun _ ↦ 1) 0 s = cos s • e₁ + sin s • e₂`. -/
theorem darbouxTan_one_curvature_zero_eq (s : ℝ) :
    darbouxTan (fun _ ↦ 1) 0 s =
      Real.cos s • EuclideanSpace.single 1 1 + Real.sin s • EuclideanSpace.single 2 1 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1; let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let e₂ : ℝ³ := EuclideanSpace.single 2 1
  exact (darbouxFrame_unique (κ := fun _ ↦ 1) 0 (hasDerivAt_darbouxPos continuous_const 0)
    (fun r ↦ by simpa using hasDerivAt_const r e₀) (hasDerivAt_darbouxTan continuous_const 0)
    (fun r ↦ (((Real.hasDerivAt_cos r).smul_const e₁).add
      ((Real.hasDerivAt_sin r).smul_const e₂)).congr_deriv (by simp [add_comm]))
    (hasDerivAt_darbouxBinorm continuous_const 0)
    (fun r ↦ (((Real.hasDerivAt_sin r).neg.smul_const e₁).add
      ((Real.hasDerivAt_cos r).smul_const e₂)).congr_deriv (by simp [smul_add]))
    (by simp [e₀]) (by simp [e₁]) (by simp [e₂]) s).2.1

/-- Separating `κ ≡ 1` from `κ ≡ 0`: at `K = 0` and `L = 2 * π`, the planar circle has
vanishing rescaled displacement `darbouxDisp (fun _ ↦ 1) 0 (2 * π) = 0`. -/
theorem darbouxDisp_const_one_two_pi_eq_zero : darbouxDisp (fun _ ↦ 1) 0 (2 * Real.pi) = 0 := by
  rw [darbouxDisp_def]; simp_rw [darbouxTan_one_curvature_zero_eq]
  have h1 (r : ℝ) : HasDerivAt (fun x ↦ Real.sin x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (-Real.cos x) • EuclideanSpace.single 2 1)
      (Real.cos r • EuclideanSpace.single 1 1 + Real.sin r • EuclideanSpace.single 2 1) r :=
    (((Real.hasDerivAt_sin r).smul_const _).add
      ((Real.hasDerivAt_cos r).neg.smul_const _)).congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h1 r)
    (((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)).intervalIntegrable 0 (2 * Real.pi))]
  simp [Real.sin_two_pi, Real.cos_two_pi]

/-- Separating `κ ≡ 0` from `κ ≡ 1` and witnessing `exists_pos_strictMonoOn_darbouxEndAngle`:
at `K = 0`, `darbouxDisp (fun _ ↦ 0) 0 (2 * π) ≠ 0`. -/
theorem darbouxDisp_const_zero_two_pi_ne_zero : darbouxDisp (fun _ ↦ 0) 0 (2 * Real.pi) ≠ 0 := by
  have htan (r : ℝ) : darbouxTan (fun _ ↦ 0) 0 r = EuclideanSpace.single 1 1 := by
    simpa using (darbouxFrame_zero_curvature 0 r).2.1
  rw [darbouxDisp_def]; simp_rw [htan, intervalIntegral.integral_const, sub_zero, smul_ne_zero_iff]
  exact ⟨Real.two_pi_pos.ne', by simp⟩

end ConstantCurvatureWitnesses

end PaperLib.InnerProductGeometry
