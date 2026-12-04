module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Gage-Hamilton Curve-Shortening Flow, Isoperimetric Monotonicity, and Homogeneous Ricci Flow
Smooth periodic planar curve flows in `EuclideanSpace ℝ (Fin 2)` and the homogeneous matrix
Ricci flow ODE under standard Lean axioms: planar Frenet geometry, length and area first variations
(`curveLengthEvolution_negCurvatureSq`, `enclosedArea_curveShortening_twoPi`), Gage ratio
monotonicity (`gageIsoperimetricRatio_monotone`), shrinking circle, radial barrier, avoidance,
and homogeneous matrix Ricci flow (`homogeneousRicciODE_bianchiIdentity`, Riccati blow-up).
-/

public section

namespace Geometry.FlowCurrentManifold
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

section PlanarGeometry
section RotDet
variable (u v : EuclideanSpace ℝ (Fin 2))
/-- Counterclockwise `90°` rotation on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRot90 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
@[simp] theorem planarRot90_apply_zero : planarRot90 v 0 = -v 1 := by rfl
@[simp] theorem planarRot90_apply_one : planarRot90 v 1 = v 0 := by rfl
@[simp] theorem planarRot90_add : planarRot90 (u + v) = planarRot90 u + planarRot90 v := by
  ext i; fin_cases i <;> simp [planarRot90]; ring
@[simp] theorem planarRot90_neg : planarRot90 (-v) = -planarRot90 v := by
  ext i; fin_cases i <;> simp [planarRot90]
@[simp] theorem planarRot90_smul (c : ℝ) : planarRot90 (c • v) = c • planarRot90 v := by
  ext i; fin_cases i <;> simp [planarRot90]
@[simp] theorem planarRot90_planarRot90 : planarRot90 (planarRot90 v) = -v := by
  ext i; fin_cases i <;> simp [planarRot90]
@[simp] theorem norm_planarRot90 : ‖planarRot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [planarRot90]; ring
@[simp] theorem inner_planarRot90_self : ⟪planarRot90 v, v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planarRot90]; ring
@[simp] theorem inner_self_planarRot90 : ⟪v, planarRot90 v⟫ = 0 := by
  rw [real_inner_comm, inner_planarRot90_self]
/-- Signed `2 × 2` determinant `u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarDet : ℝ := u 0 * v 1 - u 1 * v 0
theorem planarDet_apply : planarDet u v = u 0 * v 1 - u 1 * v 0 := by rfl
theorem planarDet_antisymm : planarDet u v = -planarDet v u := by simp only [planarDet_apply]; ring
theorem planarDet_smul_right (c : ℝ) : planarDet u (c • v) = c * planarDet u v := by
  simp only [planarDet_apply, PiLp.smul_apply, smul_eq_mul]; ring
theorem planarDet_eq_inner_planarRot90 : planarDet u v = ⟪planarRot90 u, v⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [planarDet_apply, planarRot90]; ring
theorem inner_planarRot90_eq_neg_planarDet : ⟪u, planarRot90 v⟫ = -planarDet u v := by
  rw [real_inner_comm, ← planarDet_eq_inner_planarRot90, planarDet_antisymm]
end RotDet
private theorem eq_inner_smul_add_rot {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : v = ⟪e, v⟫ • e + ⟪planarRot90 e, v⟫ • planarRot90 e := by
  have hsq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h; exact h
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, planarRot90_apply_zero,
      planarRot90_apply_one] <;>
    [ (conv_lhs => rw [← mul_one (v 0), ← hsq]); (conv_lhs => rw [← mul_one (v 1), ← hsq]) ] <;>
    ring
private theorem hasDerivAt_planarDet {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ planarDet (f s) (g s)) (planarDet f' (g t) + planarDet (f t) g') t := by
  have hc (h : ℝ → EuclideanSpace ℝ (Fin 2)) (h' : EuclideanSpace ℝ (Fin 2))
      (hh : HasDerivAt h h' t) (i : Fin 2) : HasDerivAt (fun s ↦ h s i) (h' i) t :=
    (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t hh
  convert ((hc f f' hf 0).fun_mul (hc g g' hg 1)).fun_sub
    ((hc f f' hf 1).fun_mul (hc g g' hg 0)) using 1 <;> [simp only [planarDet_apply];
      (simp only [planarDet_apply]; ring)]
section CurveOps
variable (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u P : ℝ)
/-- Speed `‖deriv γ u‖` of a planar curve `γ` at parameter `u`. -/
noncomputable def curveSpeed : ℝ := ‖deriv γ u‖
theorem curveSpeed_apply : curveSpeed γ u = ‖deriv γ u‖ := by rfl
theorem curveSpeed_nonneg : 0 ≤ curveSpeed γ u := norm_nonneg _
/-- Unit tangent vector `‖deriv γ u‖⁻¹ • deriv γ u` of a planar curve `γ` at parameter `u`. -/
noncomputable def unitTangent : EuclideanSpace ℝ (Fin 2) := (curveSpeed γ u)⁻¹ • deriv γ u
theorem unitTangent_apply : unitTangent γ u = (curveSpeed γ u)⁻¹ • deriv γ u := by rfl
/-- Unit inward normal `planarRot90 (unitTangent γ u)` of a planar curve `γ` at parameter `u`. -/
noncomputable def unitNormal : EuclideanSpace ℝ (Fin 2) := planarRot90 (unitTangent γ u)
theorem unitNormal_apply : unitNormal γ u = planarRot90 (unitTangent γ u) := by rfl
theorem inner_unitTangent_unitNormal : ⟪unitTangent γ u, unitNormal γ u⟫ = 0 := by
  rw [unitNormal_apply]; exact inner_self_planarRot90 _
/-- Signed curvature `planarDet (deriv γ u) (deriv (deriv γ) u) / ‖deriv γ u‖ ^ 3`. -/
noncomputable def signedCurvature : ℝ := planarDet (deriv γ u) (deriv (deriv γ) u) / ‖deriv γ u‖ ^ 3
theorem signedCurvature_apply :
    signedCurvature γ u = planarDet (deriv γ u) (deriv (deriv γ) u) / ‖deriv γ u‖ ^ 3 := by rfl
section Regular
variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ}
theorem norm_unitTangent (h : deriv γ u ≠ 0) : ‖unitTangent γ u‖ = 1 := by
  rw [unitTangent_apply, curveSpeed_apply, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
theorem norm_unitNormal (h : deriv γ u ≠ 0) : ‖unitNormal γ u‖ = 1 := by
  rw [unitNormal_apply, norm_planarRot90, norm_unitTangent h]
theorem deriv_eq_curveSpeed_smul_unitTangent (h : deriv γ u ≠ 0) :
    deriv γ u = curveSpeed γ u • unitTangent γ u := by
  rw [unitTangent_apply, smul_smul, curveSpeed_apply, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),
    one_smul]
theorem signedCurvature_eq_inner_unitNormal (h : deriv γ u ≠ 0) :
    signedCurvature γ u = ⟪deriv (deriv γ) u, unitNormal γ u⟫ / curveSpeed γ u ^ 2 := by
  have hs : ‖deriv γ u‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [signedCurvature_apply, unitNormal_apply, unitTangent_apply, curveSpeed_apply,
    planarRot90_smul, inner_smul_right, real_inner_comm, ← planarDet_eq_inner_planarRot90]
  field_simp [hs]
end Regular
/-- Arc length `∫ u in (0 : ℝ)..P, ‖deriv γ u‖` over one period `[0, P]`. -/
noncomputable def planarLength : ℝ := ∫ u in (0 : ℝ)..P, curveSpeed γ u
theorem planarLength_apply : planarLength γ P = ∫ u in (0 : ℝ)..P, curveSpeed γ u := by rfl
/-- Signed enclosed area `(1 / 2) * ∫ u in (0 : ℝ)..P, planarDet (γ u) (deriv γ u)`. -/
noncomputable def enclosedArea : ℝ := (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..P, planarDet (γ u) (deriv γ u)
theorem enclosedArea_apply :
    enclosedArea γ P = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..P, planarDet (γ u) (deriv γ u) := by rfl
/-- Total signed curvature `∫ u in (0 : ℝ)..P, signedCurvature γ u * curveSpeed γ u`. -/
noncomputable def totalCurvature : ℝ := ∫ u in (0 : ℝ)..P, signedCurvature γ u * curveSpeed γ u
theorem totalCurvature_apply :
    totalCurvature γ P = ∫ u in (0 : ℝ)..P, signedCurvature γ u * curveSpeed γ u := by rfl
/-- Isoperimetric deficit `L^2 - 4 * π * A`. -/
noncomputable def isoperimetricDeficit : ℝ := planarLength γ P ^ 2 - 4 * Real.pi * enclosedArea γ P
theorem isoperimetricDeficit_apply :
    isoperimetricDeficit γ P = planarLength γ P ^ 2 - 4 * Real.pi * enclosedArea γ P := by rfl
/-- Gage's isoperimetric ratio `L^2 / (4 * π * A)`. -/
noncomputable def gageIsoperimetricRatio : ℝ :=
  planarLength γ P ^ 2 / (4 * Real.pi * enclosedArea γ P)
theorem gageIsoperimetricRatio_apply :
    gageIsoperimetricRatio γ P = planarLength γ P ^ 2 / (4 * Real.pi * enclosedArea γ P) := by rfl
end CurveOps
end PlanarGeometry
section CurveFamilies
/-- A smooth time-dependent family of regular `P`-periodic planar curves on `timeInterval`. -/
structure PeriodicPlanarCurveFamily where
  /-- Time-parameterized planar curve family `γ t u`. -/
  γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Positive spatial period `P > 0`. -/
  period : ℝ
  /-- Strict positivity of `period`. -/
  period_pos : 0 < period
  /-- Open time interval of definition. -/
  timeInterval : Set ℝ
  /-- Openness of `timeInterval`. -/
  isOpen_timeInterval : IsOpen timeInterval
  /-- Spatial periodicity `γ t (u + period) = γ t u`. -/
  periodic : ∀ t ∈ timeInterval, ∀ u : ℝ, γ t (u + period) = γ t u
  /-- Regularity (nonvanishing speed) on `timeInterval × ℝ`. -/
  regular : ∀ t ∈ timeInterval, ∀ u : ℝ, deriv (γ t) u ≠ 0
  /-- Joint `C^2` smoothness of `(t, u) ↦ γ t u` on `timeInterval ×ˢ univ`. -/
  smooth : ContDiffOn ℝ 2 (Function.uncurry γ) (timeInterval ×ˢ Set.univ)
namespace PeriodicPlanarCurveFamily
private theorem continuousOn_planarDet {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → EuclideanSpace ℝ (Fin 2)} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p ↦ planarDet (f p) (g p)) s :=
  (((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous.comp_continuousOn hf).mul
    ((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous.comp_continuousOn hg)).sub
    (((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous.comp_continuousOn hf).mul
      ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous.comp_continuousOn hg))
private theorem continuous_planarDet {f g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun u ↦ planarDet (f u) (g u)) :=
  continuousOn_univ.mp (continuousOn_planarDet hf.continuousOn hg.continuousOn)
private theorem hasDerivAt_norm_of_hasDerivAt {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {g' : EuclideanSpace ℝ (Fin 2)} {x : ℝ} (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun t ↦ ‖g t‖) ⟪‖g x‖⁻¹ • g x, g'⟫ x := by
  have hn : ‖g x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  convert hg.norm_sq.sqrt (pow_ne_zero 2 hn) using 1
  · funext t; rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _), inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp [hn]
variable (F : PeriodicPlanarCurveFamily)
private noncomputable def uncurryFDeriv (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ (Function.uncurry F.γ) p
private theorem continuousOn_uncurryFDeriv :
    ContinuousOn F.uncurryFDeriv (F.timeInterval ×ˢ Set.univ) :=
  F.smooth.continuousOn_fderiv_of_isOpen (F.isOpen_timeInterval.prod isOpen_univ) (by decide)
section TimeSlice
variable {t : ℝ} (ht : t ∈ F.timeInterval)
include ht
theorem contDiff_space : ContDiff ℝ 2 (F.γ t) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ (F.smooth.contDiffAt ((F.isOpen_timeInterval.prod
    isOpen_univ).mem_nhds ⟨ht, Set.mem_univ u⟩)).comp u (contDiffAt_const.prodMk contDiffAt_id)
theorem differentiable_space : Differentiable ℝ (F.γ t) :=
  (F.contDiff_space ht).differentiable (by decide)
theorem continuous_deriv_space : Continuous (deriv (F.γ t)) :=
  (F.contDiff_space ht).continuous_deriv (by decide)
theorem differentiable_deriv_space : Differentiable ℝ (deriv (F.γ t)) :=
  (F.contDiff_space ht).differentiable_deriv_two
theorem continuous_second_deriv_space : Continuous (deriv (deriv (F.γ t))) :=
  ((show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (F.γ t) from
    F.contDiff_space ht).deriv').continuous_deriv (by decide)
theorem continuous_curveSpeed : Continuous (curveSpeed (F.γ t)) :=
  (F.continuous_deriv_space ht).norm
theorem continuous_unitTangent : Continuous (unitTangent (F.γ t)) :=
  ((F.continuous_curveSpeed ht).inv₀ fun u ↦ norm_ne_zero_iff.mpr (F.regular t ht u)).smul
    (F.continuous_deriv_space ht)
theorem continuous_unitNormal : Continuous (unitNormal (F.γ t)) :=
  ((LinearMap.mkContinuous
      ({ toFun := planarRot90, map_add' := planarRot90_add, map_smul' := fun _ _ ↦ by simp } :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      1 fun _ ↦ by simp).continuous).comp (F.continuous_unitTangent ht)
theorem continuous_signedCurvature : Continuous (signedCurvature (F.γ t)) :=
  (continuous_planarDet (F.continuous_deriv_space ht)
    (F.continuous_second_deriv_space ht)).div ((F.continuous_deriv_space ht).norm.pow 3)
    fun u ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (F.regular t ht u))
theorem curveLength_pos : 0 < planarLength (F.γ t) F.period :=
  intervalIntegral.intervalIntegral_pos_of_pos ((F.continuous_curveSpeed ht).intervalIntegrable 0 _)
    (fun u ↦ norm_pos_iff.mpr (F.regular t ht u)) F.period_pos
theorem periodic_deriv_space (u : ℝ) : deriv (F.γ t) (u + F.period) = deriv (F.γ t) u := by
  rw [← deriv_comp_add_const (F.γ t) F.period u,
    show (fun x ↦ F.γ t (x + F.period)) = F.γ t from funext (F.periodic t ht)]
theorem periodic_timeDeriv (u : ℝ) :
    deriv (fun s ↦ F.γ s (u + F.period)) t = deriv (fun s ↦ F.γ s u) t :=
  Filter.EventuallyEq.deriv_eq <| by
    filter_upwards [F.isOpen_timeInterval.mem_nhds ht] with s hs; exact F.periodic s hs u
theorem differentiableAt_time (u : ℝ) : DifferentiableAt ℝ (fun s ↦ F.γ s u) t :=
  ((F.smooth.contDiffAt ((F.isOpen_timeInterval.prod isOpen_univ).mem_nhds
    ⟨ht, Set.mem_univ u⟩)).comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by decide)
theorem hasDerivAt_time (u : ℝ) :
    HasDerivAt (fun s ↦ F.γ s u) (deriv (fun s ↦ F.γ s u) t) t :=
  (F.differentiableAt_time ht u).hasDerivAt
private theorem deriv_partial_eq_fderiv (u : ℝ) :
    deriv (fun s ↦ F.γ s u) t = F.uncurryFDeriv (t, u) (1, 0) ∧
      deriv (F.γ t) u = F.uncurryFDeriv (t, u) (0, 1) := by
  have hf : HasFDerivAt (Function.uncurry F.γ) (F.uncurryFDeriv (t, u)) (t, u) :=
    ((F.smooth.contDiffAt ((F.isOpen_timeInterval.prod isOpen_univ).mem_nhds
      ⟨ht, Set.mem_univ u⟩)).differentiableAt (by decide)).hasFDerivAt
  refine ⟨by simpa [Function.comp_def] using
      (hf.comp t (hasFDerivAt_prodMk_left t u)).hasDerivAt.deriv,
    by simpa [Function.comp_def] using
      (hf.comp u (hasFDerivAt_prodMk_right t u)).hasDerivAt.deriv⟩
private theorem differentiableAt_uncurryFDeriv (u : ℝ) :
    DifferentiableAt ℝ F.uncurryFDeriv (t, u) :=
  ((F.smooth.contDiffAt ((F.isOpen_timeInterval.prod isOpen_univ).mem_nhds
    ⟨ht, Set.mem_univ u⟩)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
private theorem hasDerivAt_timeDeriv_space (u : ℝ) :
    HasDerivAt (fun v ↦ deriv (fun s ↦ F.γ s v) t)
      (fderiv ℝ F.uncurryFDeriv (t, u) (0, 1) (1, 0)) u :=
  (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)).hasFDerivAt.comp (t, u)
    (F.differentiableAt_uncurryFDeriv ht u).hasFDerivAt).comp u
      (hasFDerivAt_prodMk_right t u)).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (F.deriv_partial_eq_fderiv ht v).1)
private theorem hasDerivAt_spaceDeriv_time (u : ℝ) :
    HasDerivAt (fun s ↦ deriv (F.γ s) u) (fderiv ℝ F.uncurryFDeriv (t, u) (1, 0) (0, 1)) t :=
  (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (0, 1)).hasFDerivAt.comp (t, u)
    (F.differentiableAt_uncurryFDeriv ht u).hasFDerivAt).comp t
      (hasFDerivAt_prodMk_left t u)).hasDerivAt.congr_of_eventuallyEq (by
    filter_upwards [F.isOpen_timeInterval.mem_nhds ht] with s hs
    exact (F.deriv_partial_eq_fderiv hs u).2)
theorem mixed_partials_eq (u : ℝ) :
    deriv (fun s ↦ deriv (F.γ s) u) t = deriv (fun v ↦ deriv (fun s ↦ F.γ s v) t) u := by
  rw [(F.hasDerivAt_spaceDeriv_time ht u).deriv, (F.hasDerivAt_timeDeriv_space ht u).deriv]
  exact ((F.smooth.contDiffAt ((F.isOpen_timeInterval.prod isOpen_univ).mem_nhds
    ⟨ht, Set.mem_univ u⟩)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])).eq (1, 0) (0, 1)
theorem hasDerivAt_spaceDeriv_time_eq_space (u : ℝ) :
    HasDerivAt (fun s ↦ deriv (F.γ s) u) (deriv (fun v ↦ deriv (fun s ↦ F.γ s v) t) u) t := by
  have h := F.hasDerivAt_spaceDeriv_time ht u; rw [← F.mixed_partials_eq ht u, h.deriv]; exact h
theorem hasDerivAt_unitTangent_space (u : ℝ) :
    HasDerivAt (unitTangent (F.γ t))
      ((signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) • unitNormal (F.γ t) u) u := by
  have hr := F.regular t ht u
  set s := curveSpeed (F.γ t) u; set T := unitTangent (F.γ t) u; set N := unitNormal (F.γ t) u
  have hsne : s ≠ 0 := norm_ne_zero_iff.mpr hr
  have hγ := (F.differentiable_deriv_space ht u).hasDerivAt
  have hnorm : HasDerivAt (curveSpeed (F.γ t)) ⟪T, deriv (deriv (F.γ t)) u⟫ u := by
    simpa only [← curveSpeed_apply, ← unitTangent_apply] using hasDerivAt_norm_of_hasDerivAt hγ hr
  have hinv : HasDerivAt (fun v ↦ (curveSpeed (F.γ t) v)⁻¹)
      (-(⟪T, deriv (deriv (F.γ t)) u⟫ / s ^ 2)) u := by convert hnorm.inv hsne using 1; ring
  have hprod : HasDerivAt (unitTangent (F.γ t))
      ((-(⟪T, deriv (deriv (F.γ t)) u⟫ / s ^ 2)) • deriv (F.γ t) u +
        s⁻¹ • deriv (deriv (F.γ t)) u) u := by
    convert hinv.fun_smul hγ using 1 <;> [rfl; rw [add_comm]]
  convert hprod using 1; apply ext_inner_right ℝ; intro w
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_unitTangent hr, one_pow]
  have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_unitNormal hr, one_pow]
  have hTN : ⟪T, N⟫ = 0 := inner_unitTangent_unitNormal (F.γ t) u
  have hγe : deriv (F.γ t) u = s • T := deriv_eq_curveSpeed_smul_unitTangent hr
  have hκe : signedCurvature (F.γ t) u = ⟪deriv (deriv (F.γ t)) u, N⟫ / s ^ 2 :=
    signedCurvature_eq_inner_unitNormal hr
  have hw : w = ⟪T, w⟫ • T + ⟪N, w⟫ • N := eq_inner_smul_add_rot (norm_unitTangent hr) w
  rw [hw, hγe, hκe]
  simp only [inner_add_right, inner_smul_right, inner_smul_left, inner_add_left,
    starRingEnd_apply, star_trivial, hTT, hNN, hTN, real_inner_comm T]; field_simp [hsne]; ring
end TimeSlice
private theorem continuousOn_timeDeriv :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F.γ s p.2) p.1) (F.timeInterval ×ˢ Set.univ) :=
  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)).continuous.comp_continuousOn
    F.continuousOn_uncurryFDeriv).congr fun p hp ↦ (F.deriv_partial_eq_fderiv hp.1 p.2).1
private theorem continuousOn_spaceDeriv :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (F.γ p.1) p.2) (F.timeInterval ×ˢ Set.univ) :=
  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (0, 1)).continuous.comp_continuousOn
    F.continuousOn_uncurryFDeriv).congr fun p hp ↦ (F.deriv_partial_eq_fderiv hp.1 p.2).2
theorem continuous_timeDeriv {t : ℝ} (ht : t ∈ F.timeInterval) :
    Continuous (fun u ↦ deriv (fun s ↦ F.γ s u) t) := continuous_iff_continuousAt.mpr fun u ↦
  ((F.continuousOn_timeDeriv (t, u) ⟨ht, Set.mem_univ u⟩).continuousAt
    ((F.isOpen_timeInterval.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ u⟩)).comp
    (continuous_const.prodMk continuous_id).continuousAt
end PeriodicPlanarCurveFamily
/-- Normal evolution predicate `∂_t γ = V • N` on `F.timeInterval × ℝ`. -/
def IsNormalCurveFlow (F : PeriodicPlanarCurveFamily) (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ F.timeInterval, ∀ u : ℝ, deriv (fun s ↦ F.γ s u) t = V t u • unitNormal (F.γ t) u
theorem isNormalCurveFlow_iff (F : PeriodicPlanarCurveFamily) (V : ℝ → ℝ → ℝ) :
    IsNormalCurveFlow F V ↔
      ∀ t ∈ F.timeInterval, ∀ u : ℝ, deriv (fun s ↦ F.γ s u) t = V t u • unitNormal (F.γ t) u :=
  Iff.rfl
/-- Curve-shortening flow predicate `∂_t γ = κ • N` on `F.timeInterval × ℝ`. -/
def IsCurveShorteningFlow (F : PeriodicPlanarCurveFamily) : Prop :=
  IsNormalCurveFlow F (fun t u ↦ signedCurvature (F.γ t) u)
theorem isCurveShorteningFlow_iff (F : PeriodicPlanarCurveFamily) :
    IsCurveShorteningFlow F ↔ ∀ t ∈ F.timeInterval, ∀ u : ℝ,
      deriv (fun s ↦ F.γ s u) t = signedCurvature (F.γ t) u • unitNormal (F.γ t) u := Iff.rfl
end CurveFamilies
section FirstVariations
private theorem continuous_slice_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (U ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ U) :
    Continuous (g t) := continuous_iff_continuousAt.mpr fun u ↦
  ((hg (t, u) ⟨ht, Set.mem_univ u⟩).continuousAt
    ((hU.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ u⟩)).comp
    (continuous_const.prodMk continuous_id).continuousAt
private theorem continuousOn_mixedPartial (F : PeriodicPlanarCurveFamily) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun v ↦ deriv (fun s ↦ F.γ s v) p.1) p.2)
      (F.timeInterval ×ˢ Set.univ) :=
  (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (1, 0)).continuous.comp
    (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (0, 1)).continuous
    ).comp_continuousOn ((F.smooth.fderiv_of_isOpen (m := 1)
      (F.isOpen_timeInterval.prod isOpen_univ) (by decide)).continuousOn_fderiv_of_isOpen
      (F.isOpen_timeInterval.prod isOpen_univ) (by decide))).congr fun p hp ↦
    (F.hasDerivAt_timeDeriv_space hp.1 p.2).deriv
private theorem hasDerivAt_integral_of_continuousOn {U : Set ℝ} (hU : IsOpen U) {P t : ℝ}
    (hP : 0 < P) (ht : t ∈ U) {f g : ℝ → ℝ → ℝ} (hf : ∀ s ∈ U, Continuous (f s))
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (U ×ˢ Set.univ))
    (hdiff : ∀ s ∈ U, ∀ u : ℝ, HasDerivAt (fun τ ↦ f τ u) (g s u) s) :
    HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..P, f s u) (∫ u in (0 : ℝ)..P, g t u) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hcb : Metric.closedBall t (ε / 2) ⊆ U := fun s hs ↦
    hball ((Metric.mem_closedBall.mp hs).trans_lt (half_lt_self hε))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (ε / 2)).prod isCompact_Icc).bddAbove_image
    (hg.mono fun p (hp : p ∈ Metric.closedBall t (ε / 2) ×ˢ Set.Icc 0 P) ↦
      ⟨hcb hp.1, Set.mem_univ _⟩).norm
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ max M 0) (Metric.ball_mem_nhds t (half_pos hε))
    (by filter_upwards [hU.mem_nhds ht] with s hs; exact (hf s hs).aestronglyMeasurable)
    ((hf t ht).intervalIntegrable 0 P)
    (continuous_slice_of_continuousOn hU hg ht).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u hu s hs ↦ le_trans (hM ⟨(s, u),
      ⟨Metric.ball_subset_closedBall hs, (Set.uIoc_of_le hP.le ▸ Set.Ioc_subset_Icc_self) hu⟩, rfl⟩)
      (le_max_left M 0)) intervalIntegrable_const (Filter.Eventually.of_forall fun u _ s hs ↦
      hdiff s (hcb (Metric.ball_subset_closedBall hs)) u)).2
variable (F : PeriodicPlanarCurveFamily)
private theorem inner_unitNormal_self_eq_one {t : ℝ} (ht : t ∈ F.timeInterval) (u : ℝ) :
    ⟪unitNormal (F.γ t) u, unitNormal (F.γ t) u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitNormal (F.regular t ht u), one_pow]
/-- First variation of length for any smooth periodic planar curve family. -/
theorem hasDerivAt_curveLength {t : ℝ} (ht : t ∈ F.timeInterval) :
    HasDerivAt (fun s ↦ planarLength (F.γ s) F.period)
      (-∫ u in (0 : ℝ)..F.period, ⟪deriv (fun s ↦ F.γ s u) t, unitNormal (F.γ t) u⟫ *
        signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) t := by
  let g : ℝ → ℝ → ℝ := fun s u ↦
    ⟪unitTangent (F.γ s) u, deriv (fun v ↦ deriv (fun τ ↦ F.γ τ v) s) u⟫
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.timeInterval ×ˢ Set.univ) :=
    ((F.continuousOn_spaceDeriv.norm.inv₀ fun p hp ↦
      norm_ne_zero_iff.mpr (F.regular p.1 hp.1 p.2)).smul F.continuousOn_spaceDeriv).inner
      (continuousOn_mixedPartial F)
  have hparam : HasDerivAt (fun s ↦ planarLength (F.γ s) F.period)
      (∫ u in (0 : ℝ)..F.period, g t u) t := by
    simpa [planarLength] using hasDerivAt_integral_of_continuousOn F.isOpen_timeInterval
      F.period_pos ht (fun s hs ↦ F.continuous_curveSpeed hs) hg_cont fun s hs u ↦ by
        simpa only [← curveSpeed_apply, ← unitTangent_apply] using
          PeriodicPlanarCurveFamily.hasDerivAt_norm_of_hasDerivAt
            (F.hasDerivAt_spaceDeriv_time_eq_space hs u) (F.regular s hs u)
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ deriv (fun s ↦ F.γ s u) t
  have hcont_g := continuous_slice_of_continuousOn F.isOpen_timeInterval hg_cont ht
  have hcont_rhs : Continuous fun u ↦
      ⟪(signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) • unitNormal (F.γ t) u, φ u⟫ :=
    (((F.continuous_signedCurvature ht).mul (F.continuous_curveSpeed ht)).smul
      (F.continuous_unitNormal ht)).inner (F.continuous_timeDeriv ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (F.hasDerivAt_unitTangent_space ht u).inner ℝ (by
      have hd := F.hasDerivAt_timeDeriv_space ht u; change HasDerivAt φ _ u at hd
      rw [hd.deriv]; exact hd)) ((hcont_g.add hcont_rhs).intervalIntegrable 0 F.period)
  have hper_T : unitTangent (F.γ t) F.period = unitTangent (F.γ t) 0 := by
    simp [unitTangent_apply, curveSpeed_apply, show deriv (F.γ t) F.period = deriv (F.γ t) 0 from
      by simpa using F.periodic_deriv_space ht 0]
  rw [show ⟪unitTangent (F.γ t) F.period, φ F.period⟫ - ⟪unitTangent (F.γ t) 0, φ 0⟫ = 0 by
      rw [hper_T, show φ F.period = φ 0 from by simpa [φ] using F.periodic_timeDeriv ht 0,
        sub_self],
    intervalIntegral.integral_add (hcont_g.intervalIntegrable 0 _)
      (hcont_rhs.intervalIntegrable 0 _)] at hftc
  have hibp : (∫ u in (0 : ℝ)..F.period, g t u) = -∫ u in (0 : ℝ)..F.period,
      ⟪φ u, unitNormal (F.γ t) u⟫ * signedCurvature (F.γ t) u * curveSpeed (F.γ t) u := by
    rw [show (∫ u in (0 : ℝ)..F.period, g t u) = -∫ u in (0 : ℝ)..F.period,
        ⟪(signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) • unitNormal (F.γ t) u, φ u⟫ by
      linarith]
    congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]; ring
  rwa [hibp] at hparam
/-- General normal flow length variation `dL/dt = - ∫ V κ |γ_u| du`. -/
theorem hasDerivAt_curveLength_normalFlow {V : ℝ → ℝ → ℝ} (hV : IsNormalCurveFlow F V) {t : ℝ}
    (ht : t ∈ F.timeInterval) :
    HasDerivAt (fun s ↦ planarLength (F.γ s) F.period)
      (-∫ u in (0 : ℝ)..F.period, V t u * signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) t := by
  convert hasDerivAt_curveLength F ht using 2; exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [hV t ht u, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_unitNormal_self_eq_one F ht u, mul_one]
/-- First variation of signed enclosed area for any smooth periodic planar curve family. -/
theorem hasDerivAt_enclosedArea {t : ℝ} (ht : t ∈ F.timeInterval) :
    HasDerivAt (fun s ↦ enclosedArea (F.γ s) F.period)
      (-∫ u in (0 : ℝ)..F.period,
        ⟪deriv (fun s ↦ F.γ s u) t, unitNormal (F.γ t) u⟫ * curveSpeed (F.γ t) u) t := by
  let g : ℝ → ℝ → ℝ := fun s u ↦ planarDet (deriv (fun τ ↦ F.γ τ u) s) (deriv (F.γ s) u) +
    planarDet (F.γ s u) (deriv (fun v ↦ deriv (fun τ ↦ F.γ τ v) s) u)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (F.timeInterval ×ˢ Set.univ) :=
    (PeriodicPlanarCurveFamily.continuousOn_planarDet F.continuousOn_timeDeriv
      F.continuousOn_spaceDeriv).add (PeriodicPlanarCurveFamily.continuousOn_planarDet
        F.smooth.continuousOn (continuousOn_mixedPartial F))
  have hparam := (hasDerivAt_integral_of_continuousOn F.isOpen_timeInterval F.period_pos ht
    (fun s hs ↦ PeriodicPlanarCurveFamily.continuous_planarDet
      (F.differentiable_space hs).continuous (F.continuous_deriv_space hs))
    hg_cont fun s hs u ↦ hasDerivAt_planarDet (F.hasDerivAt_time hs u)
      (F.hasDerivAt_spaceDeriv_time_eq_space hs u)).const_mul (1 / 2 : ℝ)
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ deriv (fun s ↦ F.γ s u) t
  have hcont_g := continuous_slice_of_continuousOn F.isOpen_timeInterval hg_cont ht
  have hcont_det1 := PeriodicPlanarCurveFamily.continuous_planarDet
    (F.continuous_deriv_space ht) (F.continuous_timeDeriv ht)
  have hterm1 : Continuous fun u ↦ planarDet (φ u) (deriv (F.γ t) u) :=
    hcont_det1.neg.congr fun u ↦ (planarDet_antisymm _ _).symm
  have hcont_det2 : Continuous fun u ↦ planarDet (F.γ t u) (deriv φ u) :=
    (hcont_g.sub hterm1).congr fun u ↦ by simp only [Pi.sub_apply, g, φ]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_planarDet (F.differentiable_space ht u).hasDerivAt (by
      have hd := F.hasDerivAt_timeDeriv_space ht u; change HasDerivAt φ _ u at hd
      rw [hd.deriv]; exact hd)) ((hcont_det1.add hcont_det2).intervalIntegrable 0 F.period)
  rw [show planarDet (F.γ t F.period) (φ F.period) - planarDet (F.γ t 0) (φ 0) = 0 by
      rw [show F.γ t F.period = F.γ t 0 from by simpa using F.periodic t ht 0,
        show φ F.period = φ 0 from by simpa [φ] using F.periodic_timeDeriv ht 0, sub_self],
    intervalIntegral.integral_add (hcont_det1.intervalIntegrable 0 _)
      (hcont_det2.intervalIntegrable 0 _)] at hftc
  have hibp2 : (∫ u in (0 : ℝ)..F.period, planarDet (F.γ t u) (deriv φ u)) =
      ∫ u in (0 : ℝ)..F.period, planarDet (φ u) (deriv (F.γ t) u) := by
    have hneg : (∫ u in (0 : ℝ)..F.period, planarDet (deriv (F.γ t) u) (φ u)) =
        -∫ u in (0 : ℝ)..F.period, planarDet (φ u) (deriv (F.γ t) u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ planarDet_antisymm _ _
    linarith
  convert hparam using 1
  · funext s; rw [enclosedArea_apply]
  · rw [show g t = fun u ↦ planarDet (φ u) (deriv (F.γ t) u) + planarDet (F.γ t u) (deriv φ u)
        from rfl, intervalIntegral.integral_add (hterm1.intervalIntegrable 0 _)
        (hcont_det2.intervalIntegrable 0 _), hibp2,
      show (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..F.period, planarDet (φ u) (deriv (F.γ t) u)) +
          ∫ u in (0 : ℝ)..F.period, planarDet (φ u) (deriv (F.γ t) u)) =
        ∫ u in (0 : ℝ)..F.period, planarDet (φ u) (deriv (F.γ t) u) by ring,
      ← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_congr fun u _ ↦ by
      rw [deriv_eq_curveSpeed_smul_unitTangent (F.regular t ht u), planarDet_smul_right,
        unitNormal_apply, inner_planarRot90_eq_neg_planarDet]; ring).symm
/-- General normal flow area variation `dA/dt = - ∫ V |γ_u| du`. -/
theorem hasDerivAt_enclosedArea_normalFlow {V : ℝ → ℝ → ℝ} (hV : IsNormalCurveFlow F V) {t : ℝ}
    (ht : t ∈ F.timeInterval) :
    HasDerivAt (fun s ↦ enclosedArea (F.γ s) F.period)
      (-∫ u in (0 : ℝ)..F.period, V t u * curveSpeed (F.γ t) u) t := by
  convert hasDerivAt_enclosedArea F ht using 2; exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [hV t ht u, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_unitNormal_self_eq_one F ht u, mul_one]
/-- First variation of length under curve-shortening flow: `dL/dt = - ∫ κ² |γ_u| du`. -/
theorem curveLengthEvolution_negCurvatureSq (hcsf : IsCurveShorteningFlow F) {t : ℝ}
    (ht : t ∈ F.timeInterval) :
    HasDerivAt (fun s ↦ planarLength (F.γ s) F.period)
      (-∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u) t := by
  convert hasDerivAt_curveLength_normalFlow F hcsf ht using 2
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
/-- Arc length is antitone on any convex subinterval under curve-shortening flow. -/
theorem curveLength_antitone (hcsf : IsCurveShorteningFlow F) {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_sub : I ⊆ F.timeInterval) : AntitoneOn (fun t ↦ planarLength (F.γ t) F.period) I := by
  have hd := fun t (ht : t ∈ I) ↦ curveLengthEvolution_negCurvatureSq F hcsf (hI_sub ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hI_conv
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun _ _ ↦ neg_nonpos.mpr
      (intervalIntegral.integral_nonneg F.period_pos.le fun _ _ ↦
        mul_nonneg (sq_nonneg _) (curveSpeed_nonneg _ _))
/-- Exact area derivative `-2π` under curve-shortening flow with total curvature `2π`. -/
theorem enclosedArea_curveShortening_twoPi (hcsf : IsCurveShorteningFlow F) {t : ℝ}
    (ht : t ∈ F.timeInterval) (hκ : totalCurvature (F.γ t) F.period = 2 * Real.pi) :
    HasDerivAt (fun s ↦ enclosedArea (F.γ s) F.period) (-2 * Real.pi) t := by
  have h := hasDerivAt_enclosedArea_normalFlow F hcsf ht
  rw [← totalCurvature_apply, hκ] at h; convert h using 1; ring
/-- Linear area evolution `A(t) = A(t₀) - 2π(t - t₀)` under total curvature `2π`. -/
theorem enclosedArea_eq_sub_twoPi_mul (hcsf : IsCurveShorteningFlow F) {t₀ t : ℝ}
    (hseg : Set.uIcc t₀ t ⊆ F.timeInterval)
    (hκ : ∀ s ∈ Set.uIcc t₀ t, totalCurvature (F.γ s) F.period = 2 * Real.pi) :
    enclosedArea (F.γ t) F.period = enclosedArea (F.γ t₀) F.period - 2 * Real.pi * (t - t₀) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ enclosedArea_curveShortening_twoPi F hcsf (hseg hs) (hκ s hs))
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at hftc; linarith
/-- Exact finite extinction time `T = A(0) / (2π)` when area reaches `0` at `T`. -/
theorem extinctionTime_eq_area_div_twoPi (hcsf : IsCurveShorteningFlow F) {T : ℝ}
    (hseg : Set.uIcc 0 T ⊆ F.timeInterval)
    (hκ : ∀ s ∈ Set.uIcc 0 T, totalCurvature (F.γ s) F.period = 2 * Real.pi)
    (hzero : enclosedArea (F.γ T) F.period = 0) :
    T = enclosedArea (F.γ 0) F.period / (2 * Real.pi) := by
  have hlin := enclosedArea_eq_sub_twoPi_mul F hcsf hseg hκ
  rw [hzero, sub_zero] at hlin; field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]; linarith
end FirstVariations
section IsoperimetricAndGage
variable (F : PeriodicPlanarCurveFamily)
/-- Cauchy-Schwarz on `[0, P]` with arc-length weight `|γ_u|`: `(∫ κ ds)² ≤ L ∫ κ² ds`. -/
theorem sq_totalCurvature_le_curveLength_mul_integral_curvatureSq {t : ℝ}
    (ht : t ∈ F.timeInterval) :
    totalCurvature (F.γ t) F.period ^ 2 ≤ planarLength (F.γ t) F.period *
      ∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u := by
  set L := planarLength (F.γ t) F.period; set K := totalCurvature (F.γ t) F.period
  set I2 := ∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u
  have hLpos := F.curveLength_pos ht
  have hs : IntervalIntegrable (fun u ↦ curveSpeed (F.γ t) u) volume 0 F.period :=
    (F.continuous_curveSpeed ht).intervalIntegrable 0 F.period
  have ht' : IntervalIntegrable (fun u ↦ signedCurvature (F.γ t) u * curveSpeed (F.γ t) u)
      volume 0 F.period :=
    ((F.continuous_signedCurvature ht).mul (F.continuous_curveSpeed ht)).intervalIntegrable 0 _
  have hsq : IntervalIntegrable (fun u ↦ signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u)
      volume 0 F.period :=
    (((F.continuous_signedCurvature ht).pow 2).mul
      (F.continuous_curveSpeed ht)).intervalIntegrable 0 _
  let c : ℝ := K / L
  have h0 : 0 ≤ ∫ u in (0 : ℝ)..F.period,
      (signedCurvature (F.γ t) u - c) ^ 2 * curveSpeed (F.γ t) u :=
    intervalIntegral.integral_nonneg F.period_pos.le fun _ _ ↦
      mul_nonneg (sq_nonneg _) (curveSpeed_nonneg _ _)
  rw [show (fun u ↦ (signedCurvature (F.γ t) u - c) ^ 2 * curveSpeed (F.γ t) u) =
      fun u ↦ signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u -
        (2 * c) * (signedCurvature (F.γ t) u * curveSpeed (F.γ t) u) +
        c ^ 2 * curveSpeed (F.γ t) u from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hsq.sub (ht'.const_mul (2 * c))) (hs.const_mul (c ^ 2)),
    intervalIntegral.integral_sub hsq (ht'.const_mul (2 * c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← totalCurvature_apply, ← planarLength_apply] at h0
  change 0 ≤ I2 - 2 * c * K + c ^ 2 * L at h0
  rw [show I2 - 2 * c * K + c ^ 2 * L = I2 - K ^ 2 / L by
      simp only [c]; field_simp [hLpos.ne']; ring,
    sub_nonneg, div_le_iff₀ hLpos] at h0; linarith
/-- Lower bound `∫ κ² ds ≥ 4π² / L` when total curvature is `2π`. -/
theorem four_pi_sq_div_curveLength_le_integral_curvatureSq {t : ℝ} (ht : t ∈ F.timeInterval)
    (hκ : totalCurvature (F.γ t) F.period = 2 * Real.pi) :
    4 * Real.pi ^ 2 / planarLength (F.γ t) F.period ≤
      ∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u := by
  have hcs := sq_totalCurvature_le_curveLength_mul_integral_curvatureSq F ht
  rw [hκ] at hcs; rw [div_le_iff₀ (F.curveLength_pos ht)]; nlinarith
/-- Derivative formula `d/dt (L² - 4πA) = -2 L ∫ κ² ds + 8π²` under CSF with `κ_tot = 2π`. -/
theorem hasDerivAt_isoperimetricDeficit (hcsf : IsCurveShorteningFlow F) {t : ℝ}
    (ht : t ∈ F.timeInterval) (hκ : totalCurvature (F.γ t) F.period = 2 * Real.pi) :
    HasDerivAt (fun s ↦ isoperimetricDeficit (F.γ s) F.period)
      (-2 * planarLength (F.γ t) F.period *
          (∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u) +
        8 * Real.pi ^ 2) t := by
  convert ((curveLengthEvolution_negCurvatureSq F hcsf ht).fun_pow 2).fun_sub
    ((enclosedArea_curveShortening_twoPi F hcsf ht hκ).const_mul (4 * Real.pi)) using 1
  · funext s; rw [isoperimetricDeficit_apply]
  · simp only [Nat.cast_ofNat]; ring
/-- The isoperimetric deficit `L² - 4πA` has nonpositive time derivative under CSF. -/
theorem deriv_isoperimetricDeficit_nonpos {t : ℝ} (ht : t ∈ F.timeInterval)
    (hκ : totalCurvature (F.γ t) F.period = 2 * Real.pi) :
    -2 * planarLength (F.γ t) F.period *
        (∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u) +
      8 * Real.pi ^ 2 ≤ 0 := by
  have hcs := sq_totalCurvature_le_curveLength_mul_integral_curvatureSq F ht
  rw [hκ] at hcs; linarith [show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]
/-- Unconditional antitonicity of the isoperimetric deficit `L² - 4πA` under CSF. -/
theorem isoperimetricDeficit_antitone (hcsf : IsCurveShorteningFlow F) {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ F.timeInterval)
    (hκ : ∀ t ∈ I, totalCurvature (F.γ t) F.period = 2 * Real.pi) :
    AntitoneOn (fun t ↦ isoperimetricDeficit (F.γ t) F.period) I := by
  have hd := fun t (ht : t ∈ I) ↦ hasDerivAt_isoperimetricDeficit F hcsf (hI_sub ht) (hκ t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hI_conv
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ deriv_isoperimetricDeficit_nonpos F (hI_sub (interior_subset ht))
      (hκ t (interior_subset ht)))
/-- Exact derivative `d/dt (L² / (4π A)) = L / (2π A²) * (π L - A ∫ κ² ds)`. -/
theorem hasDerivAt_gageIsoperimetricRatio (hcsf : IsCurveShorteningFlow F) {t : ℝ}
    (ht : t ∈ F.timeInterval) (hκ : totalCurvature (F.γ t) F.period = 2 * Real.pi)
    (hA : enclosedArea (F.γ t) F.period ≠ 0) :
    HasDerivAt (fun s ↦ gageIsoperimetricRatio (F.γ s) F.period)
      ((planarLength (F.γ t) F.period / (2 * Real.pi * enclosedArea (F.γ t) F.period ^ 2)) *
        (Real.pi * planarLength (F.γ t) F.period - enclosedArea (F.γ t) F.period *
          ∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u)) t := by
  convert ((curveLengthEvolution_negCurvatureSq F hcsf ht).fun_pow 2).fun_div
    ((enclosedArea_curveShortening_twoPi F hcsf ht hκ).const_mul (4 * Real.pi))
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hA) using 1
  · funext s; rw [gageIsoperimetricRatio_apply]
  · field_simp [hA, Real.pi_ne_zero]; ring
/-- Gage's ratio `L² / (4π A)` is antitone when `A > 0`, `κ_tot = 2π`, and `π L ≤ A ∫ κ² ds`. -/
theorem gageIsoperimetricRatio_monotone (hcsf : IsCurveShorteningFlow F) {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ F.timeInterval)
    (hκ : ∀ t ∈ I, totalCurvature (F.γ t) F.period = 2 * Real.pi)
    (hA_pos : ∀ t ∈ I, 0 < enclosedArea (F.γ t) F.period)
    (hgage : ∀ t ∈ I, Real.pi * planarLength (F.γ t) F.period ≤ enclosedArea (F.γ t) F.period *
      ∫ u in (0 : ℝ)..F.period, signedCurvature (F.γ t) u ^ 2 * curveSpeed (F.γ t) u) :
    AntitoneOn (fun t ↦ gageIsoperimetricRatio (F.γ t) F.period) I := by
  have hd := fun t (ht : t ∈ I) ↦
    hasDerivAt_gageIsoperimetricRatio F hcsf (hI_sub ht) (hκ t ht) (hA_pos t ht).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI_conv
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  have htI := interior_subset ht
  have hLpos := F.curveLength_pos (hI_sub htI); have hAp := hA_pos t htI
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hgage t htI))
/-- Constant-radius circle of radius `r` parameterized by angle `θ ∈ [0, 2π]`. -/
noncomputable def circleCurve (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
@[simp] theorem circleCurve_apply_zero (r θ : ℝ) : circleCurve r θ 0 = r * Real.cos θ := by rfl
@[simp] theorem circleCurve_apply_one (r θ : ℝ) : circleCurve r θ 1 = r * Real.sin θ := by rfl
private theorem deriv_circleCurve (r θ : ℝ) :
    deriv (circleCurve r) θ = WithLp.toLp 2 ![-r * Real.sin θ, r * Real.cos θ] := by
  have hpi : HasDerivAt (fun x : ℝ ↦ ![r * Real.cos x, r * Real.sin x])
      ![-r * Real.sin θ, r * Real.cos θ] θ := hasDerivAt_pi.mpr fun i : Fin 2 ↦ by
    fin_cases i <;> [simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r;
      simpa using (Real.hasDerivAt_sin θ).const_mul r]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    hpi).deriv
private theorem deriv_deriv_circleCurve (r θ : ℝ) :
    deriv (deriv (circleCurve r)) θ = WithLp.toLp 2 ![-r * Real.cos θ, -r * Real.sin θ] := by
  rw [show deriv (circleCurve r) = fun x ↦ WithLp.toLp 2 ![-r * Real.sin x, r * Real.cos x] from
    funext (deriv_circleCurve r)]
  have hpi : HasDerivAt (fun x : ℝ ↦ ![-r * Real.sin x, r * Real.cos x])
      ![-r * Real.cos θ, -r * Real.sin θ] θ := hasDerivAt_pi.mpr fun i : Fin 2 ↦ by
    fin_cases i <;> [simpa [neg_mul] using (Real.hasDerivAt_sin θ).const_mul (-r);
      simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    hpi).deriv
theorem curveSpeed_circleCurve {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    curveSpeed (circleCurve r) θ = r := by
  rw [curveSpeed_apply, deriv_circleCurve, ← sq_eq_sq₀ (norm_nonneg _) hr.le,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [Real.sin_sq_add_cos_sq θ]
theorem unitTangent_circleCurve {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    unitTangent (circleCurve r) θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by
  rw [unitTangent_apply, curveSpeed_circleCurve hr, deriv_circleCurve]
  ext i; fin_cases i <;> simp <;> field_simp [hr.ne']
theorem unitNormal_circleCurve {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    unitNormal (circleCurve r) θ = WithLp.toLp 2 ![-Real.cos θ, -Real.sin θ] := by
  rw [unitNormal_apply, unitTangent_circleCurve hr]; ext i; fin_cases i <;> simp [planarRot90]
theorem signedCurvature_circleCurve {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    signedCurvature (circleCurve r) θ = r⁻¹ := by
  rw [signedCurvature_apply, deriv_circleCurve, deriv_deriv_circleCurve,
    show ‖WithLp.toLp 2 ![-r * Real.sin θ, r * Real.cos θ]‖ = r by
      rw [← deriv_circleCurve, ← curveSpeed_apply, curveSpeed_circleCurve hr]]
  simp only [planarDet_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (-r * Real.sin θ) * (-r * Real.sin θ) - (r * Real.cos θ) * (-r * Real.cos θ) =
      r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]
  field_simp [hr.ne']
theorem curveLength_circleCurve {r : ℝ} (hr : 0 < r) :
    planarLength (circleCurve r) (2 * Real.pi) = 2 * Real.pi * r := by
  rw [planarLength_apply, show (fun θ ↦ curveSpeed (circleCurve r) θ) = fun _ ↦ r from
    funext (curveSpeed_circleCurve hr), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
theorem enclosedArea_circleCurve (r : ℝ) :
    enclosedArea (circleCurve r) (2 * Real.pi) = Real.pi * r ^ 2 := by
  rw [enclosedArea_apply, show (fun θ ↦ planarDet (circleCurve r θ) (deriv (circleCurve r) θ)) =
      fun _ ↦ r ^ 2 from funext fun θ ↦ by
    rw [deriv_circleCurve]; simp [planarDet_apply]; nlinarith [Real.cos_sq_add_sin_sq θ],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
theorem totalCurvature_circleCurve {r : ℝ} (hr : 0 < r) :
    totalCurvature (circleCurve r) (2 * Real.pi) = 2 * Real.pi := by
  rw [totalCurvature_apply, show (fun θ ↦ signedCurvature (circleCurve r) θ *
      curveSpeed (circleCurve r) θ) = fun _ ↦ 1 from funext fun θ ↦ by
    rw [signedCurvature_circleCurve hr, curveSpeed_circleCurve hr, inv_mul_cancel₀ hr.ne'],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
/-- Gage's inequality holds with equality on every circle of radius `r > 0`. -/
theorem gageInequality_eq_circleCurve {r : ℝ} (hr : 0 < r) :
    Real.pi * planarLength (circleCurve r) (2 * Real.pi) =
      enclosedArea (circleCurve r) (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        signedCurvature (circleCurve r) θ ^ 2 * curveSpeed (circleCurve r) θ := by
  rw [curveLength_circleCurve hr, enclosedArea_circleCurve,
    show (fun θ ↦ signedCurvature (circleCurve r) θ ^ 2 * curveSpeed (circleCurve r) θ) =
      fun _ ↦ r⁻¹ from funext fun θ ↦ by
    rw [signedCurvature_circleCurve hr, curveSpeed_circleCurve hr]; field_simp [hr.ne'],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hr.ne']
/-- On every circle of radius `r > 0`, Gage's isoperimetric ratio equals `1`. -/
theorem gageIsoperimetricRatio_circleCurve {r : ℝ} (hr : 0 < r) :
    gageIsoperimetricRatio (circleCurve r) (2 * Real.pi) = 1 := by
  rw [gageIsoperimetricRatio_apply, curveLength_circleCurve hr, enclosedArea_circleCurve]
  field_simp [hr.ne', Real.pi_ne_zero]; ring
/-- If `π ≤ A * κ(u)²` on `[0, P]`, then Gage's inequality `π L ≤ A ∫ κ² ds` holds. -/
theorem gageInequality_of_pointwise_bound {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {P : ℝ}
    (hP : 0 < P) (hdiff : ContDiff ℝ 2 γ) (hreg : ∀ u, deriv γ u ≠ 0)
    (hsupp : ∀ u ∈ Set.Icc 0 P, Real.pi ≤ enclosedArea γ P * signedCurvature γ u ^ 2) :
    Real.pi * planarLength γ P ≤
      enclosedArea γ P * ∫ u in (0 : ℝ)..P, signedCurvature γ u ^ 2 * curveSpeed γ u := by
  have hd := hdiff.continuous_deriv (by decide)
  have hdd := ((show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) γ from hdiff).deriv').continuous_deriv
    (by decide)
  have hs : Continuous (curveSpeed γ) := hd.norm
  have hk : Continuous (signedCurvature γ) :=
    (PeriodicPlanarCurveFamily.continuous_planarDet hd hdd).div (hd.norm.pow 3)
      fun u ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hreg u))
  have hle := intervalIntegral.integral_mono_on hP.le
    ((hs.const_mul Real.pi).intervalIntegrable (μ := volume) 0 P)
    ((((hk.pow 2).mul hs).const_mul (enclosedArea γ P)).intervalIntegrable (μ := volume) 0 P)
    fun u hu ↦ by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hsupp u hu) (curveSpeed_nonneg γ u)
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← planarLength_apply] at hle
end IsoperimetricAndGage
section ShrinkingCircleAndAvoidance
private theorem shrinkingCircle_rad_pos {r₀ t : ℝ} (ht : t < r₀ ^ 2 / 2) : 0 < r₀ ^ 2 - 2 * t := by
  linarith
private noncomputable def circleFamily (U : Set ℝ) (hU : IsOpen U) (rad : ℝ → ℝ)
    (hpos : ∀ t ∈ U, 0 < rad t)
    (hrad : ∀ p ∈ U ×ˢ (Set.univ : Set ℝ), ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ rad q.1) p) :
    PeriodicPlanarCurveFamily where
  γ t θ := circleCurve (rad t) θ
  period := 2 * Real.pi
  period_pos := by positivity
  timeInterval := U
  isOpen_timeInterval := hU
  periodic _ _ θ := by simp [circleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi]
  regular t ht θ h0 := by
    have hs : curveSpeed (circleCurve (rad t)) θ = 0 := by rw [curveSpeed_apply, h0, norm_zero]
    rw [curveSpeed_circleCurve (hpos t ht)] at hs; exact (hpos t ht).ne' hs
  smooth p hp := by
    have hpi : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ![rad q.1 * Real.cos q.2, rad q.1 * Real.sin q.2])
        p := contDiffAt_pi.mpr fun i : Fin 2 ↦ by
      fin_cases i <;> [(exact (hrad p hp).mul (Real.contDiff_cos.contDiffAt.comp p contDiffAt_snd));
        (exact (hrad p hp).mul (Real.contDiff_sin.contDiffAt.comp p contDiffAt_snd))]
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      p hpi).contDiffWithinAt
/-- The shrinking circle `shrinkingCircle r₀` (`γ(t, θ) = √(r₀² - 2t)(cos θ, sin θ)`). -/
noncomputable def shrinkingCircle (r₀ : ℝ) : PeriodicPlanarCurveFamily :=
  circleFamily (Set.Iio (r₀ ^ 2 / 2)) isOpen_Iio (fun t ↦ √(r₀ ^ 2 - 2 * t))
    (fun _ ht ↦ Real.sqrt_pos.mpr (shrinkingCircle_rad_pos ht))
    (fun _ hp ↦ (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst)).sqrt
      (shrinkingCircle_rad_pos hp.1).ne')
@[simp] theorem shrinkingCircle_γ (r₀ t θ : ℝ) :
    (shrinkingCircle r₀).γ t θ = circleCurve √(r₀ ^ 2 - 2 * t) θ := by rfl
@[simp] theorem shrinkingCircle_period (r₀ : ℝ) :
    (shrinkingCircle r₀).period = 2 * Real.pi := by rfl
@[simp] theorem shrinkingCircle_timeInterval (r₀ : ℝ) :
    (shrinkingCircle r₀).timeInterval = Set.Iio (r₀ ^ 2 / 2) := by rfl
/-- The shrinking circle solves curve-shortening flow `∂_t γ = κ • N`. -/
theorem isCurveShorteningFlow_shrinkingCircle (r₀ : ℝ) :
    IsCurveShorteningFlow (shrinkingCircle r₀) := fun t ht θ ↦ by
  have hpos := shrinkingCircle_rad_pos ht; have hrad := Real.sqrt_pos.mpr hpos
  have hsub : HasDerivAt (fun s ↦ r₀ ^ 2 - 2 * s) (-2) t := by
    simpa using (hasDerivAt_const t (r₀ ^ 2)).fun_sub ((hasDerivAt_id t).const_mul 2)
  have hR : HasDerivAt (fun s ↦ √(r₀ ^ 2 - 2 * s)) (-1 / √(r₀ ^ 2 - 2 * t)) t := by
    convert hsub.sqrt hpos.ne' using 1; ring
  have hpi : HasDerivAt (fun s : ℝ ↦ ![√(r₀ ^ 2 - 2 * s) * Real.cos θ,
        √(r₀ ^ 2 - 2 * s) * Real.sin θ])
      ![(-1 / √(r₀ ^ 2 - 2 * t)) * Real.cos θ, (-1 / √(r₀ ^ 2 - 2 * t)) * Real.sin θ] t :=
    hasDerivAt_pi.mpr fun i : Fin 2 ↦ by
      fin_cases i <;> [exact hR.mul_const (Real.cos θ); exact hR.mul_const (Real.sin θ)]
  have hvec : HasDerivAt (fun s ↦ (shrinkingCircle r₀).γ s θ)
      (WithLp.toLp 2 ![(-1 / √(r₀ ^ 2 - 2 * t)) * Real.cos θ,
        (-1 / √(r₀ ^ 2 - 2 * t)) * Real.sin θ]) t :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  rw [hvec.deriv]
  change WithLp.toLp 2 ![(-1 / √(r₀ ^ 2 - 2 * t)) * Real.cos θ,
      (-1 / √(r₀ ^ 2 - 2 * t)) * Real.sin θ] =
    signedCurvature (circleCurve √(r₀ ^ 2 - 2 * t)) θ •
      unitNormal (circleCurve √(r₀ ^ 2 - 2 * t)) θ
  rw [signedCurvature_circleCurve hrad, unitNormal_circleCurve hrad]
  ext i; fin_cases i <;> simp <;> ring
/-- Exact geometric invariants of the shrinking circle at time `t < r₀² / 2`. -/
theorem shrinkingCircle_invariants {r₀ t : ℝ} (ht : t < r₀ ^ 2 / 2) :
    planarLength ((shrinkingCircle r₀).γ t) (shrinkingCircle r₀).period =
        2 * Real.pi * √(r₀ ^ 2 - 2 * t) ∧
      enclosedArea ((shrinkingCircle r₀).γ t) (shrinkingCircle r₀).period =
        Real.pi * (r₀ ^ 2 - 2 * t) ∧
      totalCurvature ((shrinkingCircle r₀).γ t) (shrinkingCircle r₀).period = 2 * Real.pi ∧
      gageIsoperimetricRatio ((shrinkingCircle r₀).γ t) (shrinkingCircle r₀).period = 1 := by
  have hr := Real.sqrt_pos.mpr (shrinkingCircle_rad_pos ht)
  exact ⟨curveLength_circleCurve hr, by
    change enclosedArea (circleCurve √(r₀ ^ 2 - 2 * t)) (2 * Real.pi) = _
    rw [enclosedArea_circleCurve, Real.sq_sqrt (shrinkingCircle_rad_pos ht).le],
    totalCurvature_circleCurve hr, gageIsoperimetricRatio_circleCurve hr⟩
/-- Static circle family `γ(t, θ) = circleCurve r₀ θ` on `ℝ`. -/
noncomputable def staticCircle (r₀ : ℝ) (hr₀ : 0 < r₀) : PeriodicPlanarCurveFamily :=
  circleFamily Set.univ isOpen_univ (fun _ ↦ r₀) (fun _ _ ↦ hr₀) (fun _ _ ↦ contDiffAt_const)
/-- A static circle of radius `r₀ > 0` does not solve curve-shortening flow. -/
theorem not_isCurveShorteningFlow_staticCircle {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ IsCurveShorteningFlow (staticCircle r₀ hr₀) := fun hcsf ↦ by
  have h := congrArg norm (hcsf 0 (Set.mem_univ 0) 0)
  rw [show deriv (fun s ↦ (staticCircle r₀ hr₀).γ s 0) 0 = 0 from deriv_const _ _] at h
  have hκ : signedCurvature ((staticCircle r₀ hr₀).γ 0) 0 = r₀⁻¹ :=
    signedCurvature_circleCurve hr₀ 0
  simp only [norm_zero, norm_smul,
    norm_unitNormal ((staticCircle r₀ hr₀).regular 0 (Set.mem_univ 0) 0), mul_one,
    hκ, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀)] at h
  exact (inv_pos.mpr hr₀).ne' h.symm
private theorem eq_inner_unitNormal_smul {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ}
    (hreg : deriv γ u ≠ 0) {v : EuclideanSpace ℝ (Fin 2)} (hT : ⟪v, unitTangent γ u⟫ = 0) :
    v = ⟪v, unitNormal γ u⟫ • unitNormal γ u := by
  have hT' : ⟪unitTangent γ u, v⟫ = 0 := by rwa [real_inner_comm]
  conv_lhs => rw [eq_inner_smul_add_rot (norm_unitTangent hreg) v]
  rw [hT', zero_smul, zero_add]; simp [unitNormal_apply, real_inner_comm]
private theorem second_deriv_nonpos_of_isLocalMax {ψ ψ' : ℝ → ℝ} {a c : ℝ}
    (hmax : IsLocalMax ψ a) (h1 : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h2 : HasDerivAt ψ' c a) (h0 : ψ' a = 0) : c ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hts : Tendsto (fun v ↦ ψ' v / (v - a)) (𝓝[≠] a) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp h2).congr fun v ↦ by simp [slope_def_field, h0]
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hts.eventually (Ioi_mem_nhds hpos))
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hmax
  set ρ := min ε η / 2; have hρpos : 0 < ρ := by positivity
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope ψ ψ' (a := a) (b := a + ρ) (by linarith)
    (continuous_iff_continuousAt.mpr fun x ↦ (h1 x).continuousAt).continuousOn fun x _ ↦ h1 x
  have hpos_der : 0 < ψ' ξ := (div_pos_iff_of_pos_right (sub_pos.mpr hξ.1)).mp (hε ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    have hρ_lt : ρ < ε := by dsimp only [ρ]; linarith [min_le_left ε η]
    linarith [hξ.2], hξ.1.ne'⟩)
  have hle_max : ψ (a + ρ) ≤ ψ a := hη (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hρpos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hεpos hηpos)) (min_le_right ε η))
  rw [add_sub_cancel_left, eq_div_iff hρpos.ne'] at hmv; linarith [mul_pos hpos_der hρpos]
private theorem not_isMaxOn_Icc_of_hasDerivAt_neg {f : ℝ → ℝ} {a b s d : ℝ}
    (hs_gt : a < s) (hs_le : s ≤ b) (hmax : IsMaxOn f (Set.Icc a b) s)
    (hd : HasDerivAt f d s) (hd_neg : d < 0) : False := by
  have hts : Tendsto (fun x ↦ (f x - f s) / (x - s)) (𝓝[≠] s) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ slope_def_field f s x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hts.eventually (Iio_mem_nhds hd_neg))
  set δ := min r (s - a) / 2; have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < r ∧ δ < s - a :=
    ⟨lt_of_lt_of_le (half_lt_self (lt_min hr (sub_pos.mpr hs_gt))) (min_le_left _ _),
     lt_of_lt_of_le (half_lt_self (lt_min hr (sub_pos.mpr hs_gt))) (min_le_right _ _)⟩
  have hdiv : (f (s - δ) - f s) / ((s - δ) - s) < 0 := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, show (s - δ) - s = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt.1, by change s - δ ≠ s; linarith⟩
  have hmul := mul_pos_of_neg_of_neg hdiv (show (s - δ) - s < 0 by linarith)
  rw [div_mul_cancel₀ _ (show (s - δ) - s ≠ 0 by linarith)] at hmul
  have hle : f (s - δ) ≤ f s := hmax ⟨by linarith [hδ_lt.2], by linarith⟩; linarith
private theorem periodic_exists_mem_Icc (F : PeriodicPlanarCurveFamily) {t : ℝ}
    (ht : t ∈ F.timeInterval) (u : ℝ) : ∃ v ∈ Set.Icc 0 F.period, F.γ t u = F.γ t v :=
  let ⟨v, hv, h⟩ := Function.Periodic.exists_mem_Ico₀ (fun x ↦ F.periodic t ht x) F.period_pos u
  ⟨v, Set.Ico_subset_Icc_self hv, h⟩
/-- Radial barrier identity at a spatial maximum `u*` of `u ↦ ‖γ(t, u)‖²` for CSF. -/
theorem hasDerivAt_norm_sq_le_neg_two_at_spatialMax (F : PeriodicPlanarCurveFamily)
    (hcsf : IsCurveShorteningFlow F) {t u : ℝ} (ht : t ∈ F.timeInterval)
    (hmax : IsLocalMax (fun v ↦ ‖F.γ t v‖ ^ 2) u) :
    HasDerivAt (fun s ↦ ‖F.γ s u‖ ^ 2)
        (2 * ⟪F.γ t u, signedCurvature (F.γ t) u • unitNormal (F.γ t) u⟫) t ∧
      2 * ⟪F.γ t u, signedCurvature (F.γ t) u • unitNormal (F.γ t) u⟫ ≤ -2 := by
  have hreg := F.regular t ht u; have hsne : curveSpeed (F.γ t) u ≠ 0 := norm_ne_zero_iff.mpr hreg
  refine ⟨(by rw [← hcsf t ht u]; exact F.hasDerivAt_time ht u : HasDerivAt (fun s ↦ F.γ s u)
    (signedCurvature (F.γ t) u • unitNormal (F.γ t) u) t).norm_sq, ?_⟩
  have h1 : ∀ v, HasDerivAt (fun w ↦ ‖F.γ t w‖ ^ 2) (2 * ⟪F.γ t v, deriv (F.γ t) v⟫) v :=
    fun v ↦ (F.differentiable_space ht v).hasDerivAt.norm_sq
  have hfirst0 : 2 * ⟪F.γ t u, deriv (F.γ t) u⟫ = 0 := by
    rw [← (h1 u).deriv]; exact hmax.deriv_eq_zero
  have hγT0 : ⟪F.γ t u, unitTangent (F.γ t) u⟫ = 0 := by
    rw [deriv_eq_curveSpeed_smul_unitTangent hreg, inner_smul_right] at hfirst0
    exact (mul_eq_zero.mp (by linarith : (2 * curveSpeed (F.γ t) u) *
      ⟪F.γ t u, unitTangent (F.γ t) u⟫ = 0)).resolve_left (mul_ne_zero two_ne_zero hsne)
  have hsec := second_deriv_nonpos_of_isLocalMax hmax h1
    (((F.differentiable_space ht u).hasDerivAt.inner ℝ
      (F.differentiable_deriv_space ht u).hasDerivAt).const_mul 2) hfirst0
  have hγuu : ⟪F.γ t u, deriv (deriv (F.γ t)) u⟫ = ⟪F.γ t u, unitNormal (F.γ t) u⟫ *
      (signedCurvature (F.γ t) u * curveSpeed (F.γ t) u ^ 2) := by
    rw [signedCurvature_eq_inner_unitNormal hreg]; field_simp [hsne]
    conv_lhs => rw [eq_inner_unitNormal_smul hreg hγT0]
    rw [inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm (unitNormal (F.γ t) u) (deriv (deriv (F.γ t)) u)]
  rw [real_inner_self_eq_norm_sq, ← curveSpeed_apply, hγuu,
    show 2 * (⟪F.γ t u, unitNormal (F.γ t) u⟫ *
          (signedCurvature (F.γ t) u * curveSpeed (F.γ t) u ^ 2) + curveSpeed (F.γ t) u ^ 2) =
      curveSpeed (F.γ t) u ^ 2 *
        (2 + 2 * ⟪F.γ t u, signedCurvature (F.γ t) u • unitNormal (F.γ t) u⟫) by
      rw [inner_smul_right]; ring] at hsec
  nlinarith [sq_pos_of_ne_zero hsne]
/-- Radial barrier comparison: `‖F.γ t u‖² ≤ R₀² - 2 (t - t₀)` for CSF on `[t₀, t₁]`. -/
theorem curveShortening_radial_barrier (F : PeriodicPlanarCurveFamily)
    (hcsf : IsCurveShorteningFlow F) {t₀ t₁ R₀ : ℝ}
    (hseg : Set.Icc t₀ t₁ ⊆ F.timeInterval) (hR₀ : 0 ≤ R₀) (hinit : ∀ u : ℝ, ‖F.γ t₀ u‖ ≤ R₀) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ u : ℝ, ‖F.γ t u‖ ^ 2 ≤ R₀ ^ 2 - 2 * (t - t₀) := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨t_end, ht_end, u_end, hgt⟩
  have hinit_sq (u : ℝ) : ‖F.γ t₀ u‖ ^ 2 ≤ R₀ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR₀).mpr (hinit u)
  have ht₀_lt : t₀ < t_end := lt_of_le_of_ne ht_end.1 fun h ↦ by subst h; linarith [hinit_sq u_end]
  set ε := (‖F.γ t_end u_end‖ ^ 2 + 2 * t_end - (R₀ ^ 2 + 2 * t₀)) / (2 * (t_end - t₀))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ‖F.γ p.1 p.2‖ ^ 2 + 2 * p.1 - ε * (p.1 - t₀)
  obtain ⟨⟨s, u_star⟩, ⟨hs_mem, hu_mem⟩, hsu_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn (f := Φ)
      (s := Set.Icc t₀ t_end ×ˢ Set.Icc 0 F.period)
      ⟨(t₀, 0), ⟨le_rfl, ht₀_lt.le⟩, Set.left_mem_Icc.mpr F.period_pos.le⟩
      ((((F.smooth.continuousOn.mono fun p (hp : p ∈ Set.Icc t₀ t_end ×ˢ Set.Icc 0 F.period) ↦
        ⟨hseg ⟨hp.1.1, hp.1.2.trans ht_end.2⟩, Set.mem_univ _⟩).norm.pow 2).add
          (continuousOn_const.mul continuousOn_fst)).sub
        (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const)))
  obtain ⟨v_end, hv_end, hv_eq⟩ := periodic_exists_mem_Icc F (hseg ht_end) u_end
  have hs_gt : t₀ < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
    have hΦe : R₀ ^ 2 + 2 * t₀ < Φ (t_end, v_end) := by
      dsimp only [Φ]; rw [← hv_eq]; simp only [ε]; field_simp [(sub_pos.mpr ht₀_lt).ne']; linarith
    have hle : Φ (t_end, v_end) ≤ Φ (s, u_star) :=
      hsu_max (a := (t_end, v_end)) ⟨⟨ht₀_lt.le, le_rfl⟩, hv_end⟩
    rw [← h] at hle; simp only [Φ, sub_self, mul_zero, sub_zero] at hle; linarith [hinit_sq u_star]
  have hs_in : s ∈ F.timeInterval := hseg ⟨hs_mem.1, hs_mem.2.trans ht_end.2⟩
  have hu_loc : IsLocalMax (fun v ↦ ‖F.γ s v‖ ^ 2) u_star := Filter.Eventually.of_forall fun v ↦ by
    obtain ⟨v', hv', hv'_eq⟩ := periodic_exists_mem_Icc F hs_in v
    have hle : Φ (s, v') ≤ Φ (s, u_star) := hsu_max (a := (s, v')) ⟨hs_mem, hv'⟩
    dsimp only [Φ] at hle; rw [← hv'_eq] at hle; linarith
  obtain ⟨hd_norm, hd_le⟩ := hasDerivAt_norm_sq_le_neg_two_at_spatialMax F hcsf hs_in hu_loc
  exact not_isMaxOn_Icc_of_hasDerivAt_neg hs_gt hs_mem.2
    (fun t ht ↦ hsu_max (a := (t, u_star)) ⟨ht, hu_mem⟩)
    ((hd_norm.fun_add (by simpa using (hasDerivAt_id s).const_mul 2)).fun_sub
      (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ε)) (by linarith)
/-- Finite extinction bound from radial barrier: `t₁ ≤ t₀ + R₀² / 2`. -/
theorem curveShortening_extinction_time_le (F : PeriodicPlanarCurveFamily)
    (hcsf : IsCurveShorteningFlow F) {t₀ t₁ R₀ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hseg : Set.Icc t₀ t₁ ⊆ F.timeInterval) (hR₀ : 0 ≤ R₀) (hinit : ∀ u : ℝ, ‖F.γ t₀ u‖ ≤ R₀) :
    t₁ ≤ t₀ + R₀ ^ 2 / 2 := by
  have hbar := curveShortening_radial_barrier F hcsf hseg hR₀ hinit t₁ ⟨ht₀₁, le_rfl⟩ 0
  linarith [sq_nonneg ‖F.γ t₁ 0‖]
private theorem inner_inv_sq_second_deriv (F : PeriodicPlanarCurveFamily) {t u : ℝ}
    (ht : t ∈ F.timeInterval) {d : EuclideanSpace ℝ (Fin 2)}
    (hd : d = ⟪d, unitNormal (F.γ t) u⟫ • unitNormal (F.γ t) u) :
    ⟪d, ((curveSpeed (F.γ t) u)⁻¹ ^ 2) • deriv (deriv (F.γ t)) u⟫ =
      ⟪d, signedCurvature (F.γ t) u • unitNormal (F.γ t) u⟫ := by
  have hreg := F.regular t ht u; have hs : curveSpeed (F.γ t) u ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hL : ⟪d, deriv (deriv (F.γ t)) u⟫ =
      ⟪d, unitNormal (F.γ t) u⟫ * ⟪deriv (deriv (F.γ t)) u, unitNormal (F.γ t) u⟫ := by
    conv_lhs => rw [hd]
    rw [inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm (unitNormal (F.γ t) u) (deriv (deriv (F.γ t)) u)]
  rw [inner_smul_right, inner_smul_right, hL, signedCurvature_eq_inner_unitNormal hreg]
  field_simp [hs]
private theorem hasDerivAt_reparam_first_second {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : Differentiable ℝ γ) (h2 : Differentiable ℝ (deriv γ)) (u c : ℝ) :
    (∀ x, HasDerivAt (fun y ↦ γ (u + c * y)) (c • deriv γ (u + c * x)) x) ∧
      HasDerivAt (fun y ↦ c • deriv γ (u + c * y)) ((c ^ 2) • deriv (deriv γ) u) 0 := by
  have hlin : ∀ x, HasDerivAt (fun y : ℝ ↦ u + c * y) c x := fun x ↦ by
    simpa using (hasDerivAt_const x u).fun_add ((hasDerivAt_id x).const_mul c)
  refine ⟨fun x ↦ by simpa [Function.comp_def] using (h1 _).hasDerivAt.scomp x (hlin x), ?_⟩
  have hd := (h2 (u + c * 0)).hasDerivAt.scomp 0 (hlin 0); simp only [mul_zero, add_zero] at hd
  convert hd.fun_const_smul c using 1 <;> [rfl; rw [sq, smul_smul]]
/-- Two-curve avoidance identity at a spatial minimum pair `(u₁, u₂)`. -/
theorem hasDerivAt_dist_sq_nonneg_at_spatialMin (F₁ F₂ : PeriodicPlanarCurveFamily)
    (hcsf₁ : IsCurveShorteningFlow F₁) (hcsf₂ : IsCurveShorteningFlow F₂)
    {t u₁ u₂ : ℝ} (ht₁ : t ∈ F₁.timeInterval) (ht₂ : t ∈ F₂.timeInterval)
    (hmin : IsLocalMin (fun p : ℝ × ℝ ↦ ‖F₁.γ t p.1 - F₂.γ t p.2‖ ^ 2) (u₁, u₂))
    (hne : F₁.γ t u₁ ≠ F₂.γ t u₂) :
    HasDerivAt (fun s ↦ ‖F₁.γ s u₁ - F₂.γ s u₂‖ ^ 2)
        (2 * ⟪F₁.γ t u₁ - F₂.γ t u₂, signedCurvature (F₁.γ t) u₁ • unitNormal (F₁.γ t) u₁ -
          signedCurvature (F₂.γ t) u₂ • unitNormal (F₂.γ t) u₂⟫) t ∧
      0 ≤ 2 * ⟪F₁.γ t u₁ - F₂.γ t u₂, signedCurvature (F₁.γ t) u₁ • unitNormal (F₁.γ t) u₁ -
        signedCurvature (F₂.γ t) u₂ • unitNormal (F₂.γ t) u₂⟫ := by
  have hreg₁ := F₁.regular t ht₁ u₁; have hreg₂ := F₂.regular t ht₂ u₂
  refine ⟨((by rw [← hcsf₁ t ht₁ u₁]; exact F₁.hasDerivAt_time ht₁ u₁ :
      HasDerivAt (fun s ↦ F₁.γ s u₁) (signedCurvature (F₁.γ t) u₁ • unitNormal (F₁.γ t) u₁) t
    ).fun_sub (by rw [← hcsf₂ t ht₂ u₂]; exact F₂.hasDerivAt_time ht₂ u₂ :
      HasDerivAt (fun s ↦ F₂.γ s u₂)
        (signedCurvature (F₂.γ t) u₂ • unitNormal (F₂.γ t) u₂) t)).norm_sq, ?_⟩
  let d := F₁.γ t u₁ - F₂.γ t u₂; have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  set s₁ := curveSpeed (F₁.γ t) u₁; set s₂ := curveSpeed (F₂.γ t) u₂
  have hs₁ : s₁ ≠ 0 := norm_ne_zero_iff.mpr hreg₁; have hs₂ : s₂ ≠ 0 := norm_ne_zero_iff.mpr hreg₂
  set T₁ := unitTangent (F₁.γ t) u₁; set T₂ := unitTangent (F₂.γ t) u₂
  set N₁ := unitNormal (F₁.γ t) u₁; set N₂ := unitNormal (F₂.γ t) u₂
  have hdT₁ : ⟪d, T₁⟫ = 0 := by
    have h0 : 2 * ⟪d, deriv (F₁.γ t) u₁⟫ = 0 := by
      rw [← (((F₁.differentiable_space ht₁ u₁).hasDerivAt.sub_const _).norm_sq).deriv]
      exact (hmin.comp_continuous (g := fun x ↦ (x, u₂))
        (continuous_id.prodMk continuous_const).continuousAt).deriv_eq_zero
    rw [deriv_eq_curveSpeed_smul_unitTangent hreg₁, inner_smul_right] at h0
    exact (mul_eq_zero.mp (by linarith : (2 * s₁) * ⟪d, T₁⟫ = 0)).resolve_left
      (mul_ne_zero two_ne_zero hs₁)
  have hdT₂ : ⟪d, T₂⟫ = 0 := by
    have h0 : 2 * ⟪d, 0 - deriv (F₂.γ t) u₂⟫ = 0 := by
      rw [← (((hasDerivAt_const u₂ (F₁.γ t u₁)).fun_sub
        (F₂.differentiable_space ht₂ u₂).hasDerivAt).norm_sq).deriv]
      exact (hmin.comp_continuous (g := fun y ↦ (u₁, y))
        (continuous_const.prodMk continuous_id).continuousAt).deriv_eq_zero
    rw [zero_sub, inner_neg_right, deriv_eq_curveSpeed_smul_unitTangent hreg₂,
      inner_smul_right] at h0
    exact (mul_eq_zero.mp (by linarith : (2 * s₂) * ⟪d, T₂⟫ = 0)).resolve_left
      (mul_ne_zero two_ne_zero hs₂)
  have hd_col := eq_inner_unitNormal_smul hreg₁ hdT₁
  have hT₂N₁ : ⟪N₁, T₂⟫ = 0 := by
    have h1 := hdT₂; rw [hd_col, inner_smul_left, starRingEnd_apply, star_trivial] at h1
    exact (mul_eq_zero.mp h1).resolve_left fun h0 ↦ hd_ne (by rw [hd_col, h0, zero_smul])
  set σ := ⟪T₁, T₂⟫
  have hT₂_eq : T₂ = σ • T₁ := by
    conv_lhs => rw [eq_inner_smul_add_rot (norm_unitTangent hreg₁) T₂]
    rw [show planarRot90 T₁ = N₁ from rfl, hT₂N₁, zero_smul, add_zero]
  have hσ_sq : σ ^ 2 = 1 := by
    have h := congrArg (fun v ↦ ‖v‖ ^ 2) hT₂_eq
    rw [norm_unitTangent hreg₂, one_pow, norm_smul, Real.norm_eq_abs, norm_unitTangent hreg₁,
      mul_one, sq_abs] at h; exact h.symm
  have hN₂_eq : N₂ = σ • N₁ := by
    change planarRot90 T₂ = σ • planarRot90 T₁; rw [hT₂_eq, planarRot90_smul]
  obtain ⟨hq₁_der, hq₁_2⟩ := hasDerivAt_reparam_first_second
    (F₁.differentiable_space ht₁) (F₁.differentiable_deriv_space ht₁) u₁ s₁⁻¹
  obtain ⟨hq₂_der, hq₂_2⟩ := hasDerivAt_reparam_first_second
    (F₂.differentiable_space ht₂) (F₂.differentiable_deriv_space ht₂) u₂ (σ / s₂)
  have hdiff0 : s₁⁻¹ • deriv (F₁.γ t) (u₁ + s₁⁻¹ * 0) -
      (σ / s₂) • deriv (F₂.γ t) (u₂ + (σ / s₂) * 0) = 0 := by
    simp only [mul_zero, add_zero]
    rw [deriv_eq_curveSpeed_smul_unitTangent hreg₁, deriv_eq_curveSpeed_smul_unitTangent hreg₂,
      smul_smul, smul_smul, inv_mul_cancel₀ hs₁, one_smul, div_mul_cancel₀ _ hs₂,
      show unitTangent (F₂.γ t) u₂ = T₂ from rfl, hT₂_eq, smul_smul,
      show σ * σ = 1 by nlinarith [hσ_sq], one_smul, sub_self]
  let g : ℝ → ℝ × ℝ := fun x ↦ (u₁ + s₁⁻¹ * x, u₂ + (σ / s₂) * x)
  have hψ'_der : HasDerivAt (fun x ↦ 2 * ⟪F₁.γ t (u₁ + s₁⁻¹ * x) - F₂.γ t (u₂ + (σ / s₂) * x),
        s₁⁻¹ • deriv (F₁.γ t) (u₁ + s₁⁻¹ * x) - (σ / s₂) • deriv (F₂.γ t) (u₂ + (σ / s₂) * x)⟫)
      (2 * ⟪d, (s₁⁻¹ ^ 2) • deriv (deriv (F₁.γ t)) u₁ -
        ((σ / s₂) ^ 2) • deriv (deriv (F₂.γ t)) u₂⟫) 0 := by
    convert (((hq₁_der 0).fun_sub (hq₂_der 0)).inner ℝ (hq₁_2.fun_sub hq₂_2)).const_mul 2 using 1
    rw [hdiff0, inner_zero_left, add_zero]; simp [d]
  have hnonpos := second_deriv_nonpos_of_isLocalMax
    ((show IsLocalMin (fun p : ℝ × ℝ ↦ ‖F₁.γ t p.1 - F₂.γ t p.2‖ ^ 2) (g 0) by
      simpa [g] using hmin).comp_continuous (by fun_prop : Continuous g).continuousAt).neg
    (fun x ↦ ((hq₁_der x).fun_sub (hq₂_der x)).norm_sq.neg) hψ'_der.neg
    (show -(2 * ⟪F₁.γ t (u₁ + s₁⁻¹ * 0) - F₂.γ t (u₂ + (σ / s₂) * 0),
        s₁⁻¹ • deriv (F₁.γ t) (u₁ + s₁⁻¹ * 0) - (σ / s₂) • deriv (F₂.γ t) (u₂ + (σ / s₂) * 0)⟫) =
      0 by rw [hdiff0, inner_zero_right, mul_zero, neg_zero])
  have hψ_nonneg : 0 ≤ 2 * ⟪d, (s₁⁻¹ ^ 2) • deriv (deriv (F₁.γ t)) u₁ -
      ((σ / s₂) ^ 2) • deriv (deriv (F₂.γ t)) u₂⟫ := by linarith
  have h2 : ⟪d, ((σ / s₂) ^ 2) • deriv (deriv (F₂.γ t)) u₂⟫ =
      ⟪d, signedCurvature (F₂.γ t) u₂ • N₂⟫ := by
    rw [show (σ / s₂) ^ 2 = s₂⁻¹ ^ 2 by rw [div_pow, hσ_sq, one_div, inv_pow]]
    exact inner_inv_sq_second_deriv F₂ ht₂ (by
      change d = ⟪d, N₂⟫ • N₂
      rw [hN₂_eq, inner_smul_right, smul_smul, show σ * ⟪d, N₁⟫ * σ = σ ^ 2 * ⟪d, N₁⟫ by ring,
        hσ_sq, one_mul, ← hd_col])
  rwa [inner_sub_right, inner_inv_sq_second_deriv F₁ ht₁ hd_col, h2, ← inner_sub_right] at hψ_nonneg
/-- Two-curve avoidance principle: initially `d₀`-separated CSF curves stay `d₀`-separated. -/
theorem curveShortening_avoidance (F₁ F₂ : PeriodicPlanarCurveFamily)
    (hcsf₁ : IsCurveShorteningFlow F₁) (hcsf₂ : IsCurveShorteningFlow F₂)
    {t₀ t₁ d₀ : ℝ} (hseg₁ : Set.Icc t₀ t₁ ⊆ F₁.timeInterval)
    (hseg₂ : Set.Icc t₀ t₁ ⊆ F₂.timeInterval) (hd₀ : 0 < d₀)
    (hinit : ∀ u₁ u₂ : ℝ, d₀ ≤ ‖F₁.γ t₀ u₁ - F₂.γ t₀ u₂‖) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ u₁ u₂ : ℝ, d₀ ≤ ‖F₁.γ t u₁ - F₂.γ t u₂‖ := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨t_bad, ht_bad, u₁_bad, u₂_bad, hlt⟩
  have hinit_sq (u₁ u₂ : ℝ) : d₀ ^ 2 ≤ ‖F₁.γ t₀ u₁ - F₂.γ t₀ u₂‖ ^ 2 :=
    (sq_le_sq₀ hd₀.le (norm_nonneg _)).mpr (hinit u₁ u₂)
  have hlt_sq : ‖F₁.γ t_bad u₁_bad - F₂.γ t_bad u₂_bad‖ ^ 2 < d₀ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hd₀.le).mpr hlt
  let S_all := Set.Icc t₀ t₁ ×ˢ (Set.Icc 0 F₁.period ×ˢ Set.Icc 0 F₂.period)
  have hcont_all : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ‖F₁.γ q.1 q.2.1 - F₂.γ q.1 q.2.2‖ ^ 2)
      S_all := ((F₁.smooth.continuousOn.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun (q : ℝ × ℝ × ℝ) (hq : q ∈ S_all) ↦ ⟨hseg₁ hq.1, Set.mem_univ _⟩)).sub
    (F₂.smooth.continuousOn.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
    (fun (q : ℝ × ℝ × ℝ) (hq : q ∈ S_all) ↦ ⟨hseg₂ hq.1, Set.mem_univ _⟩))).norm.pow 2
  let B₀ : Set ℝ := {t ∈ Set.Icc t₀ t₁ | ∃ u₁ u₂ : ℝ, ‖F₁.γ t u₁ - F₂.γ t u₂‖ ^ 2 ≤ d₀ ^ 2 / 2}
  let B : Set ℝ := B₀ ∪ {t_bad}
  have hB₀_closed : IsClosed B₀ := by
    rw [show B₀ = Prod.fst '' (S_all ∩ (fun q : ℝ × ℝ × ℝ ↦
        ‖F₁.γ q.1 q.2.1 - F₂.γ q.1 q.2.2‖ ^ 2) ⁻¹' Set.Iic (d₀ ^ 2 / 2)) by
      ext t; simp only [B₀, S_all, Set.mem_sep_iff, Set.mem_image, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_preimage, Set.mem_Iic, Prod.exists]
      refine ⟨fun ⟨ht, u₁, u₂, hu⟩ ↦ ?_,
        fun ⟨t', v₁, v₂, ⟨⟨ht, _⟩, hv⟩, ht'⟩ ↦ ht' ▸ ⟨ht, v₁, v₂, hv⟩⟩
      obtain ⟨v₁, hv₁, e₁⟩ := periodic_exists_mem_Icc F₁ (hseg₁ ht) u₁
      obtain ⟨v₂, hv₂, e₂⟩ := periodic_exists_mem_Icc F₂ (hseg₂ ht) u₂
      exact ⟨t, v₁, v₂, ⟨⟨ht, hv₁, hv₂⟩, by simpa [e₁, e₂] using hu⟩, rfl⟩]
    exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      (hcont_all.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) isClosed_Iic)
      Set.inter_subset_left).image continuous_fst |>.isClosed
  set t_end := sInf B
  have hB_bdd : BddBelow B := ⟨t₀, fun _ hx ↦ hx.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ ht_bad.1)⟩
  have ht_end_B : t_end ∈ B :=
    (hB₀_closed.union isClosed_singleton).csInf_mem ⟨t_bad, Or.inr rfl⟩ hB_bdd
  have ht_end_mem : t_end ∈ Set.Icc t₀ t₁ := ht_end_B.elim (fun h ↦ h.1) (fun h ↦ h ▸ ht_bad)
  have ht₀_lt : t₀ < t_end := lt_of_le_of_ne ht_end_mem.1 fun heq ↦ ht_end_B.elim
    (fun ⟨_, u₁, u₂, hu⟩ ↦ by rw [← heq] at hu; linarith [hinit_sq u₁ u₂, sq_pos_of_pos hd₀])
    (fun h ↦ by
      rw [← heq, Set.mem_singleton_iff] at h; rw [h] at hinit_sq; linarith [hinit_sq u₁_bad u₂_bad])
  have h_half : ∀ s ∈ Set.Icc t₀ t_end, ∀ w₁ w₂ : ℝ, d₀ ^ 2 / 2 ≤ ‖F₁.γ s w₁ - F₂.γ s w₂‖ ^ 2 := by
    intro s hs w₁ w₂; by_contra hlt_half; push Not at hlt_half
    rcases eq_or_lt_of_le hs.2 with rfl | hlt_end
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((((F₁.differentiableAt_time (hseg₁ ht_end_mem) w₁).continuousAt.sub
          (F₂.differentiableAt_time (hseg₂ ht_end_mem) w₂).continuousAt).norm.pow 2).eventually
          (Iio_mem_nhds hlt_half))
      set δ := min r (t_end - t₀) / 2; have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < r ∧ δ < t_end - t₀ :=
        ⟨lt_of_lt_of_le (half_lt_self (lt_min hr (sub_pos.mpr ht₀_lt))) (min_le_left _ _),
         lt_of_lt_of_le (half_lt_self (lt_min hr (sub_pos.mpr ht₀_lt))) (min_le_right _ _)⟩
      have hτB : t_end - δ ∈ B := Or.inl ⟨⟨by linarith [hδ_lt.2], by linarith [ht_end_mem.2]⟩,
        w₁, w₂, (hball (by rw [Metric.mem_ball, Real.dist_eq, show (t_end - δ) - t_end = -δ by ring,
          abs_neg, abs_of_pos hδ_pos]; exact hδ_lt.1)).le⟩
      linarith [csInf_le hB_bdd hτB]
    · exact absurd (csInf_le hB_bdd (Or.inl ⟨⟨hs.1, hs.2.trans ht_end_mem.2⟩, w₁, w₂, hlt_half.le⟩))
        hlt_end.not_ge
  obtain ⟨u₁_end, u₂_end, hu_end_lt⟩ :
      ∃ u₁ u₂ : ℝ, ‖F₁.γ t_end u₁ - F₂.γ t_end u₂‖ ^ 2 < d₀ ^ 2 := ht_end_B.elim
    (fun ⟨_, u₁, u₂, hu⟩ ↦ ⟨u₁, u₂, by linarith [sq_pos_of_pos hd₀]⟩)
    (fun h ↦ by rw [Set.mem_singleton_iff.mp h]; exact ⟨u₁_bad, u₂_bad, hlt_sq⟩)
  obtain ⟨v₁, hv₁, e₁⟩ := periodic_exists_mem_Icc F₁ (hseg₁ ht_end_mem) u₁_end
  obtain ⟨v₂, hv₂, e₂⟩ := periodic_exists_mem_Icc F₂ (hseg₂ ht_end_mem) u₂_end
  have hv_lt : ‖F₁.γ t_end v₁ - F₂.γ t_end v₂‖ ^ 2 < d₀ ^ 2 := by rw [← e₁, ← e₂]; exact hu_end_lt
  set ε := (d₀ ^ 2 - ‖F₁.γ t_end v₁ - F₂.γ t_end v₂‖ ^ 2) / (2 * (t_end - t₀))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun q ↦ ‖F₁.γ q.1 q.2.1 - F₂.γ q.1 q.2.2‖ ^ 2 + ε * (q.1 - t₀)
  let K_sub := Set.Icc t₀ t_end ×ˢ (Set.Icc 0 F₁.period ×ˢ Set.Icc 0 F₂.period)
  obtain ⟨⟨s, u₁_star, u₂_star⟩, ⟨hs_mem, hu_mem⟩, hsu_min⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMinOn (f := Φ) (s := K_sub)
      ⟨(t₀, 0, 0), ⟨le_rfl, ht₀_lt.le⟩, Set.left_mem_Icc.mpr F₁.period_pos.le,
        Set.left_mem_Icc.mpr F₂.period_pos.le⟩
      ((hcont_all.mono fun (q : ℝ × ℝ × ℝ) (hq : q ∈ K_sub) ↦
        ⟨⟨hq.1.1, hq.1.2.trans ht_end_mem.2⟩, hq.2⟩).add
        (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const)))
  have hs_gt : t₀ < s := lt_of_le_of_ne hs_mem.1 fun heq ↦ by
    have hΦe : Φ (t_end, v₁, v₂) < d₀ ^ 2 := by
      dsimp only [Φ, ε]; field_simp [(sub_pos.mpr ht₀_lt).ne']; linarith
    have hle : Φ (s, u₁_star, u₂_star) ≤ Φ (t_end, v₁, v₂) :=
      hsu_min (a := (t_end, v₁, v₂)) ⟨⟨ht₀_lt.le, le_rfl⟩, hv₁, hv₂⟩
    rw [← heq] at hle; simp only [Φ, sub_self, mul_zero, add_zero] at hle
    linarith [hinit_sq u₁_star u₂_star]
  have hs_in₁ : s ∈ F₁.timeInterval := hseg₁ ⟨hs_mem.1, hs_mem.2.trans ht_end_mem.2⟩
  have hs_in₂ : s ∈ F₂.timeInterval := hseg₂ ⟨hs_mem.1, hs_mem.2.trans ht_end_mem.2⟩
  have hmin : IsLocalMin (fun p : ℝ × ℝ ↦ ‖F₁.γ s p.1 - F₂.γ s p.2‖ ^ 2) (u₁_star, u₂_star) :=
    Filter.Eventually.of_forall fun p ↦ by
      obtain ⟨w₁, hw₁, e₁'⟩ := periodic_exists_mem_Icc F₁ hs_in₁ p.1
      obtain ⟨w₂, hw₂, e₂'⟩ := periodic_exists_mem_Icc F₂ hs_in₂ p.2
      have hle : Φ (s, u₁_star, u₂_star) ≤ Φ (s, w₁, w₂) :=
        hsu_min (a := (s, w₁, w₂)) ⟨hs_mem, hw₁, hw₂⟩
      dsimp only [Φ] at hle; rw [← e₁', ← e₂'] at hle; linarith
  have hne : F₁.γ s u₁_star ≠ F₂.γ s u₂_star := fun heq ↦ by
    have h0 := h_half s hs_mem u₁_star u₂_star
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h0; linarith [sq_pos_of_pos hd₀]
  obtain ⟨hd, hd_ge⟩ := hasDerivAt_dist_sq_nonneg_at_spatialMin F₁ F₂ hcsf₁ hcsf₂
    hs_in₁ hs_in₂ hmin hne
  exact not_isMaxOn_Icc_of_hasDerivAt_neg hs_gt hs_mem.2
    (fun τ hτ ↦ neg_le_neg (hsu_min (a := (τ, u₁_star, u₂_star)) ⟨hτ, hu_mem⟩))
    (hd.fun_add (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ε)).neg (by linarith)
end ShrinkingCircleAndAvoidance
section RicciFlowODE
variable {n : ℕ}
section Scalars
variable (g ric : Matrix (Fin n) (Fin n) ℝ)
/-- Scalar curvature `R(g, Ric) = tr(g⁻¹ Ric)` for metric matrix `g` and Ricci tensor `Ric`. -/
noncomputable def ricciScalar : ℝ := (g⁻¹ * ric).trace
@[simp] theorem ricciScalar_apply : ricciScalar g ric = (g⁻¹ * ric).trace := by rfl
/-- Squared Ricci norm `|Ric|_g² = tr((g⁻¹ Ric)²)`. -/
noncomputable def ricciNormSq : ℝ := (g⁻¹ * ric * (g⁻¹ * ric)).trace
@[simp] theorem ricciNormSq_apply : ricciNormSq g ric = (g⁻¹ * ric * (g⁻¹ * ric)).trace := by rfl
end Scalars
/-- Smooth family of positive-definite metrics `g(t)` and Ricci tensors solving `∂_t g = -2 Ric`. -/
structure HomogeneousRicciFlow (n : ℕ) where
  /-- Time-dependent positive-definite metric matrix `g(t)`. -/
  metric : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Time-dependent symmetric Ricci tensor matrix `Ric(t)`. -/
  ricci : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Entrywise time derivative `∂_t Ric(t)` of the Ricci tensor. -/
  ricciDeriv : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Open time interval of existence. -/
  timeInterval : Set ℝ
  /-- Openness of `timeInterval`. -/
  isOpen_timeInterval : IsOpen timeInterval
  /-- Positive definiteness of `metric t` on `timeInterval`. -/
  metric_posDef : ∀ t ∈ timeInterval, (metric t).PosDef
  /-- Symmetry of `ricci t` on `timeInterval`. -/
  ricci_hermitian : ∀ t ∈ timeInterval, (ricci t).IsHermitian
  /-- Matrix Ricci flow equation `∂_t g_{ij}(t) = -2 Ric_{ij}(t)` on `timeInterval`. -/
  hasDerivAt_metric : ∀ t ∈ timeInterval, ∀ i j : Fin n,
    HasDerivAt (fun s ↦ metric s i j) (-2 * ricci t i j) t
  /-- Entrywise time derivative of `ricci` on `timeInterval`. -/
  hasDerivAt_ricci : ∀ t ∈ timeInterval, ∀ i j : Fin n,
    HasDerivAt (fun s ↦ ricci s i j) (ricciDeriv t i j) t

section MatrixCalcHelpers
open scoped Matrix.Norms.Frobenius MatrixOrder
private theorem hasDerivAt_matrix_of_entrywise {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (A' i j) t) : HasDerivAt A A' t := by
  have heq (M : Matrix (Fin n) (Fin n) ℝ) :
      M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, ∑ j : Fin n, A s i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin n, ∑ j : Fin n, A' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  simpa only [← heq] using hsum
private theorem hasDerivAt_matrix_inv {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hg : HasDerivAt g g' t) (hpd : (g t).PosDef) :
    HasDerivAt (fun s ↦ (g s)⁻¹) (-(g t)⁻¹ * g' * (g t)⁻¹) t := by
  obtain ⟨u, hu⟩ := hpd.isUnit
  have hcomp := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t hg
  have hcoe : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (g t)⁻¹ := by rw [Matrix.coe_units_inv, hu]
  rwa [show (Ring.inverse ∘ g) = fun s ↦ (g s)⁻¹ from
      funext fun s ↦ (Matrix.nonsing_inv_eq_ringInverse (g s)).symm,
    show (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) ↑u⁻¹ ↑u⁻¹) g' =
      -(g t)⁻¹ * g' * (g t)⁻¹ by simp [ContinuousLinearMap.mulLeftRight_apply, hcoe]] at hcomp
private theorem hasDerivAt_matrix_trace {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).trace) M'.trace t :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hM
/-- Symmetric conjugate representation: `R² ≤ n * |Ric|_g²`. -/
theorem sq_ricciScalar_le_dim_mul_ricciNormSq {g ric : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hric : ric.IsHermitian) :
    ricciScalar g ric ^ 2 ≤ (n : ℝ) * ricciNormSq g ric := by
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt g⁻¹
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg g⁻¹)).isHermitian
  have hS_sq : S * S = g⁻¹ := by rw [← sq, CFC.sq_sqrt g⁻¹ hg.inv.posSemidef.nonneg]
  set A : Matrix (Fin n) (Fin n) ℝ := S * ric * S
  have hA_herm : A.IsHermitian := by
    rw [show A = S.conjTranspose * ric * S from by rw [hSh.eq]]
    exact Matrix.isHermitian_conjTranspose_mul_mul S hric
  have htrA : A.trace = ricciScalar g ric := by
    rw [ricciScalar_apply, show A = S * ric * S from rfl, Matrix.trace_mul_cycle, hS_sq]
  have htrA2 : (A * A).trace = ricciNormSq g ric := by
    rw [ricciNormSq_apply, show A * A = (S * ric * (S * S) * ric) * S by simp only [A,
      Matrix.mul_assoc], Matrix.trace_mul_comm, show S * (S * ric * (S * S) * ric) =
      (S * S) * ric * ((S * S) * ric) by simp only [Matrix.mul_assoc], hS_sq]
  have hAA_ge_diag : ∑ i : Fin n, (A i i) ^ 2 ≤ (A * A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsym (j : Fin n) : A i j * A j i = (A i j) ^ 2 := by
      rw [show A j i = A i j by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm.eq i) j, sq]
    simp_rw [hsym]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i j)) (Finset.mem_univ i)
  rw [← htrA, ← htrA2]; by_cases hn : n = 0
  · subst hn; simp [Matrix.trace]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); set c : ℝ := A.trace / n
    have hcs : 0 ≤ ∑ i : Fin n, (A i i - c) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin n, (A i i - c) ^ 2 = (∑ i : Fin n, (A i i) ^ 2) - A.trace ^ 2 / n := by
      have hsq (i : Fin n) : (A i i - c) ^ 2 = (A i i) ^ 2 - 2 * c * A i i + c ^ 2 := by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (∑ i : Fin n, A i i ^ 2) - 2 * c * A.trace + (n : ℝ) * c ^ 2 = _
      simp only [c]; field_simp [hn_pos.ne']; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hn_pos] at hcs; nlinarith
theorem ricciNormSq_nonneg {g ric : Matrix (Fin n) (Fin n) ℝ}
    (hg : g.PosDef) (hric : ric.IsHermitian) : 0 ≤ ricciNormSq g ric := by
  by_cases hn : n = 0
  · subst hn; simp [ricciNormSq_apply, Matrix.trace]
  · have hcs := sq_ricciScalar_le_dim_mul_ricciNormSq hg hric
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    nlinarith [sq_nonneg (ricciScalar g ric)]
/-- Contracted Bianchi identity: under `∂_t g = -2 Ric`, `dR/dt = tr(g⁻¹ ∂_t Ric) + 2 |Ric|_g²`. -/
theorem homogeneousRicciODE_bianchiIdentity (F : HomogeneousRicciFlow n) {t lapR : ℝ}
    (ht : t ∈ F.timeInterval) (hbianchi : ((F.metric t)⁻¹ * F.ricciDeriv t).trace = lapR) :
    HasDerivAt (fun s ↦ ricciScalar (F.metric s) (F.ricci s))
      (lapR + 2 * ricciNormSq (F.metric t) (F.ricci t)) t := by
  have hg : HasDerivAt F.metric ((-2 : ℝ) • F.ricci t) t :=
    hasDerivAt_matrix_of_entrywise fun i j ↦ F.hasDerivAt_metric t ht i j
  have hric := hasDerivAt_matrix_of_entrywise fun i j ↦ F.hasDerivAt_ricci t ht i j
  convert hasDerivAt_matrix_trace
    ((hasDerivAt_matrix_inv hg (F.metric_posDef t ht)).fun_mul hric) using 1
  · funext s; rw [ricciScalar_apply]
  · simp only [Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.trace_neg,
      Matrix.trace_smul, smul_eq_mul, hbianchi, ricciNormSq_apply, Matrix.mul_assoc]; ring
end MatrixCalcHelpers
/-- Homogeneous scalar curvature inequality `dR/dt ≥ (2 / n) R²` when `tr(g⁻¹ ∂_t Ric) = 0`. -/
theorem homogeneousRicci_deriv_ricciScalar_ge (hn : 0 < n) (F : HomogeneousRicciFlow n)
    {t : ℝ} (ht : t ∈ F.timeInterval) (hbianchi : ((F.metric t)⁻¹ * F.ricciDeriv t).trace = 0) :
    HasDerivAt (fun s ↦ ricciScalar (F.metric s) (F.ricci s))
        (2 * ricciNormSq (F.metric t) (F.ricci t)) t ∧
      (2 / (n : ℝ)) * ricciScalar (F.metric t) (F.ricci t) ^ 2 ≤
        2 * ricciNormSq (F.metric t) (F.ricci t) := by
  have hd := homogeneousRicciODE_bianchiIdentity F ht hbianchi; rw [zero_add] at hd
  have hcs := sq_ricciScalar_le_dim_mul_ricciNormSq (F.metric_posDef t ht) (F.ricci_hermitian t ht)
  exact ⟨hd, by rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith⟩
/-- Riccati blow-up bound: on `[0, t]` with `R(0) > 0`, `1 - (2/n) R(0) t > 0` and
`R(t) ≥ R(0) / (1 - (2/n) R(0) t)`. -/
theorem homogeneousRicci_riccati_blowup (hn : 0 < n) (F : HomogeneousRicciFlow n) {t : ℝ}
    (ht0 : 0 ≤ t) (hseg : Set.Icc 0 t ⊆ F.timeInterval)
    (hbianchi : ∀ s ∈ Set.Icc 0 t, ((F.metric s)⁻¹ * F.ricciDeriv s).trace = 0)
    (hR0 : 0 < ricciScalar (F.metric 0) (F.ricci 0)) :
    0 < 1 - (2 / (n : ℝ)) * ricciScalar (F.metric 0) (F.ricci 0) * t ∧
      ricciScalar (F.metric 0) (F.ricci 0) /
          (1 - (2 / (n : ℝ)) * ricciScalar (F.metric 0) (F.ricci 0) * t) ≤
        ricciScalar (F.metric t) (F.ricci t) := by
  let R : ℝ → ℝ := fun s ↦ ricciScalar (F.metric s) (F.ricci s)
  have hd := fun s (hs : s ∈ Set.Icc 0 t) ↦
    (homogeneousRicci_deriv_ricciScalar_ge hn F (hseg hs) (hbianchi s hs)).1
  have hR_mono : MonotoneOn R (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hd s (interior_subset hs)).deriv]
      exact mul_nonneg two_pos.le (ricciNormSq_nonneg
        (F.metric_posDef s (hseg (interior_subset hs)))
        (F.ricci_hermitian s (hseg (interior_subset hs))))
  have hR_pos (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 < R s :=
    hR0.trans_le (hR_mono ⟨le_rfl, ht0⟩ hs hs.1)
  let φ : ℝ → ℝ := fun s ↦ (R s)⁻¹ + (2 / (n : ℝ)) * s
  have hφd (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt φ (-2 * ricciNormSq (F.metric s) (F.ricci s) / R s ^ 2 + 2 / (n : ℝ)) s := by
    convert ((hd s hs).inv (hR_pos s hs).ne').fun_add
      (by simpa using (hasDerivAt_id s).const_mul (2 / (n : ℝ))) using 1; ring
  have hφ_anti : AntitoneOn φ (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hφd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφd s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ by
        have hsI := interior_subset hs
        have hdiv : 2 / (n : ℝ) ≤ (2 * ricciNormSq (F.metric s) (F.ricci s)) / R s ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos (hR_pos s hsI))).mpr
            (homogeneousRicci_deriv_ricciScalar_ge hn F (hseg hsI) (hbianchi s hsI)).2
        linarith [show -2 * ricciNormSq (F.metric s) (F.ricci s) / R s ^ 2 =
          -(2 * ricciNormSq (F.metric s) (F.ricci s) / R s ^ 2) by ring]
  have hle : (R t)⁻¹ + (2 / (n : ℝ)) * t ≤ (R 0)⁻¹ := by
    simpa [φ] using hφ_anti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hRt_pos := hR_pos t ⟨ht0, le_rfl⟩
  have hden_pos : 0 < 1 - (2 / (n : ℝ)) * R 0 * t := by
    have hmul := mul_le_mul_of_nonneg_left hle hR0.le
    rw [mul_inv_cancel₀ hR0.ne'] at hmul; linarith [mul_pos hR0 (inv_pos.mpr hRt_pos)]
  refine ⟨hden_pos, (div_le_iff₀ hden_pos).mpr ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hR0 hRt_pos).le
  rw [show R 0 * R t * ((R t)⁻¹ + 2 / ↑n * t) = R 0 + 2 / ↑n * R 0 * t * R t by
      calc _ = R 0 * (R t * (R t)⁻¹) + 2 / ↑n * R 0 * t * R t := by ring
        _ = R 0 + 2 / ↑n * R 0 * t * R t := by rw [mul_inv_cancel₀ hRt_pos.ne', mul_one],
    show R 0 * R t * (R 0)⁻¹ = R t by
      rw [mul_comm (R 0) (R t), mul_assoc, mul_inv_cancel₀ hR0.ne', mul_one]] at hmul; linarith
/-- Explicit Einstein shrinking Ricci flow `g(t) = (1 - 2 λ t) • g₀` with `Ric(t) = λ • g₀`. -/
noncomputable def einsteinRicciFlow (g₀ : Matrix (Fin n) (Fin n) ℝ) (hg₀ : g₀.PosDef)
    (lam : ℝ) (hlam : 0 < lam) : HomogeneousRicciFlow n where
  metric t := (1 - 2 * lam * t) • g₀
  ricci _ := lam • g₀
  ricciDeriv _ := 0
  timeInterval := Set.Iio (1 / (2 * lam))
  isOpen_timeInterval := isOpen_Iio
  metric_posDef t ht := hg₀.smul <| by
    have := (lt_div_iff₀ (show (0 : ℝ) < 2 * lam by positivity)).mp ht; linarith
  ricci_hermitian _ _ := hg₀.isHermitian.smul (IsSelfAdjoint.all _)
  hasDerivAt_metric t _ i j := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * lam * s) (-2 * lam) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (2 * lam))
    simpa [Matrix.smul_apply, smul_eq_mul, mul_assoc] using h1.mul_const (g₀ i j)
  hasDerivAt_ricci t _ _ _ := hasDerivAt_const t _
section Einstein
variable {g₀ : Matrix (Fin n) (Fin n) ℝ} (hg₀ : g₀.PosDef) {lam t : ℝ} (hlam : 0 < lam)
  (ht : t < 1 / (2 * lam))
include hg₀ hlam ht
private theorem einstein_inv_mul : ((1 - 2 * lam * t) • g₀)⁻¹ * (lam • g₀) =
    (lam / (1 - 2 * lam * t)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpos : 0 < 1 - 2 * lam * t := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 2 * lam by positivity)).mp ht; linarith
  have hdet : IsUnit ((1 - 2 * lam * t) • g₀).det :=
    isUnit_iff_ne_zero.mpr (hg₀.smul hpos).det_pos.ne'
  rw [show lam • g₀ = (lam / (1 - 2 * lam * t)) • ((1 - 2 * lam * t) • g₀) by
      rw [smul_smul, div_mul_cancel₀ _ hpos.ne'], Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet]
theorem einsteinRicciFlow_ricciScalar :
    ricciScalar ((einsteinRicciFlow g₀ hg₀ lam hlam).metric t)
        ((einsteinRicciFlow g₀ hg₀ lam hlam).ricci t) = (n : ℝ) * lam / (1 - 2 * lam * t) := by
  change (((1 - 2 * lam * t) • g₀)⁻¹ * (lam • g₀)).trace = _
  rw [einstein_inv_mul hg₀ hlam ht, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]; ring
theorem einsteinRicciFlow_ricciNormSq :
    ricciNormSq ((einsteinRicciFlow g₀ hg₀ lam hlam).metric t)
        ((einsteinRicciFlow g₀ hg₀ lam hlam).ricci t) =
      (n : ℝ) * (lam / (1 - 2 * lam * t)) ^ 2 := by
  change ((((1 - 2 * lam * t) • g₀)⁻¹ * (lam • g₀)) *
    (((1 - 2 * lam * t) • g₀)⁻¹ * (lam • g₀))).trace = _
  rw [einstein_inv_mul hg₀ hlam ht, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, sq]; ring
/-- Einstein shrinking flow attains equality `dR/dt = (2 / n) R²` in the Bianchi ODE. -/
theorem einsteinRicciFlow_bianchi_equality (hn : 0 < n) :
    HasDerivAt (fun s ↦ ricciScalar ((einsteinRicciFlow g₀ hg₀ lam hlam).metric s)
        ((einsteinRicciFlow g₀ hg₀ lam hlam).ricci s))
      ((2 / (n : ℝ)) * ricciScalar ((einsteinRicciFlow g₀ hg₀ lam hlam).metric t)
        ((einsteinRicciFlow g₀ hg₀ lam hlam).ricci t) ^ 2) t := by
  have hb : (((einsteinRicciFlow g₀ hg₀ lam hlam).metric t)⁻¹ *
      (einsteinRicciFlow g₀ hg₀ lam hlam).ricciDeriv t).trace = 0 := by
    change (((1 - 2 * lam * t) • g₀)⁻¹ * 0).trace = 0; simp
  have hd := homogeneousRicciODE_bianchiIdentity (einsteinRicciFlow g₀ hg₀ lam hlam) ht hb
  rw [zero_add, einsteinRicciFlow_ricciNormSq hg₀ hlam ht] at hd
  rw [einsteinRicciFlow_ricciScalar hg₀ hlam ht]
  convert hd using 1; field_simp [Nat.cast_ne_zero.mpr hn.ne']
end Einstein
/-- Round `n`-sphere shrinking Ricci flow (`n ≥ 2`) with `λ = (n - 1) / r₀²`. -/
noncomputable def roundSphereRicciFlow (n : ℕ) (hn : 2 ≤ n) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    HomogeneousRicciFlow n :=
  einsteinRicciFlow (r₀ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.PosDef.one.smul (sq_pos_of_pos hr₀)) (((n : ℝ) - 1) / r₀ ^ 2)
    (div_pos (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith) (sq_pos_of_pos hr₀))
theorem roundSphereRicciFlow_spec (hn : 2 ≤ n) {r₀ t : ℝ} (hr₀ : 0 < r₀) :
    (roundSphereRicciFlow n hn r₀ hr₀).metric t =
        (r₀ ^ 2 - 2 * ((n : ℝ) - 1) * t) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (roundSphereRicciFlow n hn r₀ hr₀).timeInterval = Set.Iio (r₀ ^ 2 / (2 * ((n : ℝ) - 1))) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  refine ⟨?_, ?_⟩
  · change (1 - 2 * (((n : ℝ) - 1) / r₀ ^ 2) * t) • (r₀ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [smul_smul]; congr 1; field_simp [(sq_pos_of_pos hr₀).ne']
  · change Set.Iio (1 / (2 * (((n : ℝ) - 1) / r₀ ^ 2))) = _; congr 1
    field_simp [hn1, (sq_pos_of_pos hr₀).ne']
/-- Negative witness: constant `g = 1, Ric = 1` fails `∂_t g = -2 Ric` for `n > 0`. -/
theorem not_ricciFlow_staticMetric_nonzeroRicci (hn : 0 < n) :
    ¬ (∀ i j : Fin n, HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j)
      (-2 * (1 : Matrix (Fin n) (Fin n) ℝ) i j) 0) := fun h ↦ by
  have heq := (h ⟨0, hn⟩ ⟨0, hn⟩).unique (hasDerivAt_const 0 _); simp at heq
end RicciFlowODE
end Geometry.FlowCurrentManifold
