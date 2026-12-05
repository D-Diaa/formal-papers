module

public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tubular Geometry, Signed Distance, and Arclength Transport on Smooth Planar Curves

General differential geometry of smooth periodic regular closed curves
$\gamma \colon \mathbb{R} \to \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`): planar quarter-turn and
outward Frenet frame, cumulative and inverse arclength, tubular diffeomorphism, eikonal signed
distance, closest-point projection, Hessian eigenstructure, arclength transport waves (surface and
embedded advection PDEs), and a unit circle witness.

## Main declarations

- `EuclideanGeometry.planarOutward90`, `EuclideanGeometry.planarCurveSpeed`,
  `EuclideanGeometry.planarCurveTangent`, `EuclideanGeometry.planarCurveNormal`,
  `EuclideanGeometry.planarCurveCurv`, `EuclideanGeometry.deriv_planarCurveNormal_eq`,
  `EuclideanGeometry.deriv_planarCurveTangent_eq`: Frenet frame, curvature, and Frenet equations.
- `EuclideanGeometry.curveCumArcLength`, `EuclideanGeometry.curvePerimeter`,
  `EuclideanGeometry.curveInvArcLength`, `EuclideanGeometry.hasDerivAt_curveCumArcLength`,
  `EuclideanGeometry.curveCumArcLength_add_period`,
  `EuclideanGeometry.strictMono_curveCumArcLength`,
  `EuclideanGeometry.bijective_curveCumArcLength`, `EuclideanGeometry.curveCumArcLength_inv`,
  `EuclideanGeometry.curveInvArcLength_cum`, `EuclideanGeometry.curveInvArcLength_add_perimeter`,
  `EuclideanGeometry.hasDerivAt_curveInvArcLength`: arclength reparametrization API.
- `EuclideanGeometry.planarTubeMap`, `EuclideanGeometry.planarOpenTube`,
  `EuclideanGeometry.isOpen_planarOpenTube`, `EuclideanGeometry.planarCurveSignedDist`,
  `EuclideanGeometry.planarCurveAngleProj`, `EuclideanGeometry.planarCurveSignedDist_planarTubeMap`,
  `EuclideanGeometry.contDiffOn_planarCurveSignedDist`,
  `EuclideanGeometry.contDiffOn_two_planarCurveSignedDist`,
  `EuclideanGeometry.hasGradientAt_planarCurveSignedDist`,
  `EuclideanGeometry.isEikonalOn_planarCurveSignedDist`,
  `EuclideanGeometry.closestPointMap_planarCurveSignedDist`,
  `EuclideanGeometry.matVecMul_euclideanHessian_planarCurveSignedDist_tangent`,
  `EuclideanGeometry.matVecMul_euclideanHessian_planarCurveSignedDist_normal`: tubular
  neighborhood, eikonal signed distance, closest-point map, and Hessian eigenstructure.
- `EuclideanGeometry.planarCurveArcWave`, `EuclideanGeometry.planarCurveArcWave_closestPointMap`,
  `EuclideanGeometry.planarCurveArcWave_surface_pde`,
  `EuclideanGeometry.planarCurveArcWave_embedded_pde`: arclength transport waves and PDEs.
- `EuclideanGeometry.planarCurveCurv_unitCircle`, `EuclideanGeometry.curvePerimeter_unitCircle`,
  `EuclideanGeometry.planarCurveSignedDist_unitCircle_eq_sphereSignedDist`: unit circle witness.

## Source correspondence

- Standalone Layer 3 geometry of smooth periodic regular planar curves in
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace EuclideanGeometry

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Private 2D Euclidean helpers -/

section PrivateHelpers

private lemma ext_fin2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma deriv_periodic {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : ℝ → α} {P : ℝ} (hper : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro θ; have h : (fun t ↦ f (t + P)) = f := funext hper; rw [← deriv_comp_add_const f P θ, h]

private lemma periodic_add_int_mul {α : Type*} {f : ℝ → α} {P : ℝ}
    (hper : Function.Periodic f P) (θ : ℝ) (k : ℤ) : f (θ + k * P) = f θ := by
  rw [← zsmul_eq_mul]; exact hper.zsmul k θ

private lemma hasDerivAt_fin2 {f : ℝ → E2} {v : E2} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) t) (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i; rw [hasFDerivWithinAt_univ]
  have hproj : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ v = ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext; simp
  rw [hproj, ← hasDerivAt_iff_hasFDerivAt]; fin_cases i; exacts [h0, h1]

end PrivateHelpers

/-! ### 1. Planar Quarter-Turn and Frenet Frame -/

section PlanarOutward90

/-- Outward 90-degree clockwise rotation $(v_0, v_1) \mapsto (v_1, -v_0)$ on $\mathbb{R}^2$,
sending the unit tangent of a counterclockwise curve to its outward unit normal. -/
def planarOutward90 (v : E2) : E2 := WithLp.toLp 2 ![v 1, -v 0]

lemma planarOutward90_def (v : E2) : planarOutward90 v = WithLp.toLp 2 ![v 1, -v 0] := rfl

@[simp, grind =] lemma planarOutward90_apply_zero (v : E2) : planarOutward90 v 0 = v 1 := rfl

@[simp, grind =] lemma planarOutward90_apply_one (v : E2) : planarOutward90 v 1 = -v 0 := rfl

@[simp] lemma planarOutward90_zero : planarOutward90 0 = 0 := ext_fin2 (by simp) (by simp)

@[simp] lemma planarOutward90_add (u v : E2) :
    planarOutward90 (u + v) = planarOutward90 u + planarOutward90 v :=
  ext_fin2 rfl (by simp; ring)

@[simp] lemma planarOutward90_sub (u v : E2) :
    planarOutward90 (u - v) = planarOutward90 u - planarOutward90 v :=
  ext_fin2 rfl (by simp [sub_eq_add_neg])

@[simp] lemma planarOutward90_neg (v : E2) : planarOutward90 (-v) = -planarOutward90 v :=
  ext_fin2 rfl (by simp)

@[simp] lemma planarOutward90_smul (c : ℝ) (v : E2) :
    planarOutward90 (c • v) = c • planarOutward90 v := ext_fin2 rfl (by simp)

@[simp] lemma planarOutward90_planarOutward90 (v : E2) :
    planarOutward90 (planarOutward90 v) = -v := ext_fin2 rfl (by simp)

@[simp] lemma norm_planarOutward90 (v : E2) : ‖planarOutward90 v‖ = ‖v‖ := by
  have hsq : ‖planarOutward90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_fin2, norm_sq_fin2, planarOutward90_apply_zero, planarOutward90_apply_one]; ring
  nlinarith [norm_nonneg (planarOutward90 v), norm_nonneg v]

@[simp] lemma inner_planarOutward90_self (v : E2) : ⟪v, planarOutward90 v⟫ = 0 := by
  rw [inner_fin2, planarOutward90_apply_zero, planarOutward90_apply_one]; ring

@[simp] lemma inner_self_planarOutward90 (v : E2) : ⟪planarOutward90 v, v⟫ = 0 := by
  rw [real_inner_comm, inner_planarOutward90_self]

lemma inner_planarOutward90 (u v : E2) : ⟪planarOutward90 u, planarOutward90 v⟫ = ⟪u, v⟫ := by
  rw [inner_fin2, inner_fin2, planarOutward90_apply_zero, planarOutward90_apply_one,
    planarOutward90_apply_zero, planarOutward90_apply_one]; ring

lemma inner_planarOutward90_left (u v : E2) :
    ⟪planarOutward90 u, v⟫ = -⟪u, planarOutward90 v⟫ := by
  rw [inner_fin2, inner_fin2, planarOutward90_apply_zero, planarOutward90_apply_one,
    planarOutward90_apply_zero, planarOutward90_apply_one]; ring

/-- Orthonormal expansion in the frame $\{u, \mathrm{planarOutward90}(u)\}$ for $\|u\| = 1$. -/
theorem planarOutward90_decomp {u : E2} (hu : ‖u‖ = 1) (v : E2) :
    ⟪u, v⟫ • u + ⟪planarOutward90 u, v⟫ • planarOutward90 u = v := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  refine ext_fin2 ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin2,
      planarOutward90_apply_zero, planarOutward90_apply_one]
  · linear_combination v 0 * hsq
  · linear_combination v 1 * hsq

private noncomputable def planarOutward90CLM : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := planarOutward90, map_add' := planarOutward90_add, map_smul' := planarOutward90_smul }

lemma contDiff_planarOutward90 {n : WithTop ℕ∞} : ContDiff ℝ n planarOutward90 :=
  planarOutward90CLM.contDiff

lemma hasDerivAt_planarOutward90 {f : ℝ → E2} {v : E2} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ planarOutward90 (f s)) (planarOutward90 v) t :=
  planarOutward90CLM.hasFDerivAt.comp_hasDerivAt t hf

end PlanarOutward90

section PlanarFrenet

/-- Speed $\|\gamma'(\theta)\|$ of a planar curve $\gamma \colon \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def planarCurveSpeed (γ : ℝ → E2) (θ : ℝ) : ℝ := ‖deriv γ θ‖

lemma planarCurveSpeed_def (γ : ℝ → E2) (θ : ℝ) : planarCurveSpeed γ θ = ‖deriv γ θ‖ := rfl

@[simp] lemma planarCurveSpeed_nonneg (γ : ℝ → E2) (θ : ℝ) : 0 ≤ planarCurveSpeed γ θ :=
  norm_nonneg _

lemma planarCurveSpeed_pos_iff (γ : ℝ → E2) (θ : ℝ) :
    0 < planarCurveSpeed γ θ ↔ deriv γ θ ≠ 0 := norm_pos_iff

lemma planarCurveSpeed_ne_zero_iff (γ : ℝ → E2) (θ : ℝ) :
    planarCurveSpeed γ θ ≠ 0 ↔ deriv γ θ ≠ 0 := norm_ne_zero_iff

/-- Unit tangent vector $T(\theta) = \|\gamma'(\theta)\|^{-1} \gamma'(\theta)$ of $\gamma$. -/
noncomputable def planarCurveTangent (γ : ℝ → E2) (θ : ℝ) : E2 :=
  (planarCurveSpeed γ θ)⁻¹ • deriv γ θ

lemma planarCurveTangent_def (γ : ℝ → E2) (θ : ℝ) :
    planarCurveTangent γ θ = (planarCurveSpeed γ θ)⁻¹ • deriv γ θ := rfl

lemma smul_planarCurveTangent {γ : ℝ → E2} {θ : ℝ} (hreg : deriv γ θ ≠ 0) :
    planarCurveSpeed γ θ • planarCurveTangent γ θ = deriv γ θ := by
  rw [planarCurveTangent_def, smul_smul,
    mul_inv_cancel₀ ((planarCurveSpeed_ne_zero_iff γ θ).mpr hreg), one_smul]

lemma norm_planarCurveTangent {γ : ℝ → E2} {θ : ℝ} (hreg : deriv γ θ ≠ 0) :
    ‖planarCurveTangent γ θ‖ = 1 := by
  rw [planarCurveTangent_def, planarCurveSpeed_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)]

/-- Outward unit normal vector $N(\theta) = \mathrm{planarOutward90}(T(\theta))$ of $\gamma$. -/
noncomputable def planarCurveNormal (γ : ℝ → E2) (θ : ℝ) : E2 :=
  planarOutward90 (planarCurveTangent γ θ)

lemma planarCurveNormal_def (γ : ℝ → E2) (θ : ℝ) :
    planarCurveNormal γ θ = planarOutward90 (planarCurveTangent γ θ) := rfl

lemma norm_planarCurveNormal {γ : ℝ → E2} {θ : ℝ} (hreg : deriv γ θ ≠ 0) :
    ‖planarCurveNormal γ θ‖ = 1 := by
  rw [planarCurveNormal_def, norm_planarOutward90, norm_planarCurveTangent hreg]

@[simp] lemma inner_planarCurveTangent_planarCurveNormal (γ : ℝ → E2) (θ : ℝ) :
    ⟪planarCurveTangent γ θ, planarCurveNormal γ θ⟫ = 0 := inner_planarOutward90_self _

@[simp] lemma inner_planarCurveNormal_planarCurveTangent (γ : ℝ → E2) (θ : ℝ) :
    ⟪planarCurveNormal γ θ, planarCurveTangent γ θ⟫ = 0 := inner_self_planarOutward90 _

lemma planarOutward90_planarCurveNormal (γ : ℝ → E2) (θ : ℝ) :
    planarOutward90 (planarCurveNormal γ θ) = -planarCurveTangent γ θ :=
  planarOutward90_planarOutward90 _

lemma planarCurveFrame_decomp {γ : ℝ → E2} {θ : ℝ} (hreg : deriv γ θ ≠ 0) (v : E2) :
    ⟪planarCurveTangent γ θ, v⟫ • planarCurveTangent γ θ +
      ⟪planarCurveNormal γ θ, v⟫ • planarCurveNormal γ θ = v :=
  planarOutward90_decomp (norm_planarCurveTangent hreg) v

/-- Signed curvature $\kappa(\theta) = \|\gamma'(\theta)\|^{-1}
\langle N'(\theta), T(\theta) \rangle$, equal to $+1$ on the counterclockwise unit circle. -/
noncomputable def planarCurveCurv (γ : ℝ → E2) (θ : ℝ) : ℝ :=
  (planarCurveSpeed γ θ)⁻¹ * ⟪deriv (planarCurveNormal γ) θ, planarCurveTangent γ θ⟫

lemma planarCurveCurv_def (γ : ℝ → E2) (θ : ℝ) :
    planarCurveCurv γ θ =
      (planarCurveSpeed γ θ)⁻¹ * ⟪deriv (planarCurveNormal γ) θ, planarCurveTangent γ θ⟫ := rfl

section PeriodicAndSmooth
variable {γ : ℝ → E2} {P : ℝ}

lemma periodic_planarCurveSpeed (hper : Function.Periodic γ P) :
    Function.Periodic (planarCurveSpeed γ) P := fun θ ↦ by
  simp only [planarCurveSpeed_def, deriv_periodic hper θ]

lemma periodic_planarCurveTangent (hper : Function.Periodic γ P) :
    Function.Periodic (planarCurveTangent γ) P := fun θ ↦ by
  simp only [planarCurveTangent_def, periodic_planarCurveSpeed hper θ, deriv_periodic hper θ]

lemma periodic_planarCurveNormal (hper : Function.Periodic γ P) :
    Function.Periodic (planarCurveNormal γ) P := fun θ ↦ by
  simp only [planarCurveNormal_def, periodic_planarCurveTangent hper θ]

lemma periodic_planarCurveCurv (hper : Function.Periodic γ P) :
    Function.Periodic (planarCurveCurv γ) P := fun θ ↦ by
  simp only [planarCurveCurv_def, periodic_planarCurveSpeed hper θ,
    deriv_periodic (periodic_planarCurveNormal hper) θ, periodic_planarCurveTangent hper θ]

lemma contDiff_planarCurveSpeed {n : WithTop ℕ∞} (hγ : ContDiff ℝ (n + 1) γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) : ContDiff ℝ n (planarCurveSpeed γ) :=
  contDiff_iff_contDiffAt.mpr fun θ ↦ (contDiffAt_norm ℝ (hreg θ)).comp θ hγ.deriv'.contDiffAt

lemma contDiff_planarCurveTangent {n : WithTop ℕ∞} (hγ : ContDiff ℝ (n + 1) γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) : ContDiff ℝ n (planarCurveTangent γ) :=
  ((contDiff_planarCurveSpeed hγ hreg).inv fun θ ↦
    (planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ)).smul hγ.deriv'

lemma contDiff_planarCurveNormal {n : WithTop ℕ∞} (hγ : ContDiff ℝ (n + 1) γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) : ContDiff ℝ n (planarCurveNormal γ) :=
  contDiff_planarOutward90.comp (contDiff_planarCurveTangent hγ hreg)

lemma contDiff_planarCurveCurv {n : WithTop ℕ∞} (hγ : ContDiff ℝ (n + 2) γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) : ContDiff ℝ n (planarCurveCurv γ) := by
  have hγ1 : ContDiff ℝ (n + 1) γ := hγ.of_le (add_le_add le_rfl (by norm_num))
  have hγn1 : ContDiff ℝ ((n + 1) + 1) γ := by simpa [add_assoc, one_add_one_eq_two] using hγ
  exact ((contDiff_planarCurveSpeed hγ1 hreg).inv fun θ ↦
    (planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ)).mul
    ((contDiff_planarCurveNormal hγn1 hreg).deriv'.inner ℝ (contDiff_planarCurveTangent hγ1 hreg))

/-- First planar Frenet–Serret equation: $N'(\theta) = (\|\gamma'(\theta)\|\,\kappa(\theta))\,
T(\theta)$ for a $C^2$ regular planar curve $\gamma$. -/
theorem deriv_planarCurveNormal_eq (hγ : ContDiff ℝ 2 γ) (hreg : ∀ θ, deriv γ θ ≠ 0) (θ : ℝ) :
    deriv (planarCurveNormal γ) θ =
      (planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveTangent γ θ := by
  have hNdiff : DifferentiableAt ℝ (planarCurveNormal γ) θ :=
    (contDiff_planarCurveNormal (n := 1) hγ hreg).differentiable one_ne_zero θ
  have hnorm : (fun t ↦ ⟪planarCurveNormal γ t, planarCurveNormal γ t⟫) = fun _ ↦ (1 : ℝ) := by
    ext t; rw [real_inner_self_eq_norm_sq, norm_planarCurveNormal (hreg t), one_pow]
  have horth : ⟪planarCurveNormal γ θ, deriv (planarCurveNormal γ) θ⟫ = 0 := by
    have heq := (hNdiff.hasDerivAt.inner ℝ hNdiff.hasDerivAt).deriv
    rw [hnorm, deriv_const, real_inner_comm (deriv (planarCurveNormal γ) θ)] at heq
    rw [real_inner_comm] at heq; linarith
  have hdecomp := planarCurveFrame_decomp (hreg θ) (deriv (planarCurveNormal γ) θ)
  rw [horth, zero_smul, add_zero] at hdecomp
  rw [← hdecomp, real_inner_comm, planarCurveCurv_def, ← mul_assoc,
    mul_inv_cancel₀ ((planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ)), one_mul]

/-- Differentiability form of the first planar Frenet–Serret equation. -/
theorem hasDerivAt_planarCurveNormal (hγ : ContDiff ℝ 2 γ) (hreg : ∀ θ, deriv γ θ ≠ 0) (θ : ℝ) :
    HasDerivAt (planarCurveNormal γ)
      ((planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveTangent γ θ) θ := by
  rw [← deriv_planarCurveNormal_eq hγ hreg θ]
  exact ((contDiff_planarCurveNormal (n := 1) hγ hreg).differentiable one_ne_zero θ).hasDerivAt

/-- Second planar Frenet–Serret equation: $T'(\theta) = -(\|\gamma'(\theta)\|\,\kappa(\theta))\,
N(\theta)$ for a $C^2$ regular planar curve $\gamma$. -/
theorem deriv_planarCurveTangent_eq (hγ : ContDiff ℝ 2 γ) (hreg : ∀ θ, deriv γ θ ≠ 0) (θ : ℝ) :
    deriv (planarCurveTangent γ) θ =
      -(planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveNormal γ θ := by
  have hT : planarCurveTangent γ = -fun t ↦ planarOutward90 (planarCurveNormal γ t) := by
    ext t; simp [planarOutward90_planarCurveNormal]
  have hd := (hasDerivAt_planarOutward90 (hasDerivAt_planarCurveNormal hγ hreg θ)).neg
  rw [hT, hd.deriv, planarOutward90_smul, ← planarCurveNormal_def, neg_smul]

/-- Differentiability form of the second planar Frenet–Serret equation. -/
theorem hasDerivAt_planarCurveTangent (hγ : ContDiff ℝ 2 γ) (hreg : ∀ θ, deriv γ θ ≠ 0) (θ : ℝ) :
    HasDerivAt (planarCurveTangent γ)
      (-(planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveNormal γ θ) θ := by
  rw [← deriv_planarCurveTangent_eq hγ hreg θ]
  exact ((contDiff_planarCurveTangent (n := 1) hγ hreg).differentiable one_ne_zero θ).hasDerivAt

end PeriodicAndSmooth
end PlanarFrenet

/-! ### 2. Periodic Cumulative Arclength and Inverse Arclength -/

section ArcLength

/-- Cumulative signed arclength $s(\theta) = \int_0^\theta \|\gamma'(t)\|\,dt$ along $\gamma$. -/
noncomputable def curveCumArcLength (γ : ℝ → E2) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ, planarCurveSpeed γ t

lemma curveCumArcLength_def (γ : ℝ → E2) (θ : ℝ) :
    curveCumArcLength γ θ = ∫ t in (0 : ℝ)..θ, planarCurveSpeed γ t := rfl

@[simp, grind =] lemma curveCumArcLength_zero (γ : ℝ → E2) : curveCumArcLength γ 0 = 0 := by
  simp [curveCumArcLength_def]

/-- Total perimeter $L = \int_0^P \|\gamma'(t)\|\,dt$ over one period $[0, P]$. -/
noncomputable def curvePerimeter (γ : ℝ → E2) (P : ℝ) : ℝ := curveCumArcLength γ P

lemma curvePerimeter_def (γ : ℝ → E2) (P : ℝ) :
    curvePerimeter γ P = curveCumArcLength γ P := rfl

/-- Inverse arclength parametrization $\theta(s) = s^{-1}$ of $\gamma$. -/
noncomputable def curveInvArcLength (γ : ℝ → E2) (s : ℝ) : ℝ :=
  Function.invFun (curveCumArcLength γ) s

lemma curveInvArcLength_def (γ : ℝ → E2) (s : ℝ) :
    curveInvArcLength γ s = Function.invFun (curveCumArcLength γ) s := rfl

section ArcLengthProperties
variable {γ : ℝ → E2} {P : ℝ}

/-- Strict derivative of cumulative arclength:
$\frac{d}{d\theta} s(\theta) = \|\gamma'(\theta)\|$. -/
theorem hasStrictDerivAt_curveCumArcLength (hcont : Continuous (deriv γ)) (θ : ℝ) :
    HasStrictDerivAt (curveCumArcLength γ) (planarCurveSpeed γ θ) θ :=
  intervalIntegral.integral_hasStrictDerivAt_right
    (hcont.norm.intervalIntegrable 0 θ) (hcont.norm.stronglyMeasurableAtFilter _ _)
    hcont.norm.continuousAt

/-- Fundamental theorem of calculus for cumulative arclength. -/
theorem hasDerivAt_curveCumArcLength (hcont : Continuous (deriv γ)) (θ : ℝ) :
    HasDerivAt (curveCumArcLength γ) (planarCurveSpeed γ θ) θ :=
  (hasStrictDerivAt_curveCumArcLength hcont θ).hasDerivAt

lemma deriv_curveCumArcLength (hcont : Continuous (deriv γ)) (θ : ℝ) :
    deriv (curveCumArcLength γ) θ = planarCurveSpeed γ θ :=
  (hasDerivAt_curveCumArcLength hcont θ).deriv

lemma continuous_curveCumArcLength (hcont : Continuous (deriv γ)) :
    Continuous (curveCumArcLength γ) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_curveCumArcLength hcont θ).continuousAt

/-- Shifting the parameter of a $P$-periodic $C^1$ curve by $P$ adds `curvePerimeter γ P`. -/
theorem curveCumArcLength_add_period (hcont : Continuous (deriv γ))
    (hper : Function.Periodic γ P) (θ : ℝ) :
    curveCumArcLength γ (θ + P) = curveCumArcLength γ θ + curvePerimeter γ P := by
  rw [curveCumArcLength_def, curveCumArcLength_def, curvePerimeter_def, curveCumArcLength_def]
  simpa using (periodic_planarCurveSpeed hper).intervalIntegral_add_eq_add 0 θ
    (fun a b ↦ hcont.norm.intervalIntegrable a b)

/-- Integer period shift law: $s(\theta + k P) = s(\theta) + k L$ for $k \in \mathbb{Z}$. -/
theorem curveCumArcLength_add_zsmul (hcont : Continuous (deriv γ))
    (hper : Function.Periodic γ P) (θ : ℝ) (k : ℤ) :
    curveCumArcLength γ (θ + k * P) = curveCumArcLength γ θ + k * curvePerimeter γ P := by
  have hper_s := periodic_planarCurveSpeed hper
  have hint : ∀ a b, IntervalIntegrable (planarCurveSpeed γ) MeasureTheory.volume a b :=
    fun a b ↦ hcont.norm.intervalIntegrable a b
  rw [curveCumArcLength_def, curveCumArcLength_def, curvePerimeter_def, curveCumArcLength_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 θ) (hint θ (θ + k * P))]
  congr 1
  rw [← zsmul_eq_mul, hper_s.intervalIntegral_add_zsmul_eq k θ hint,
    hper_s.intervalIntegral_add_eq θ 0, zero_add, zsmul_eq_mul]

/-- Positivity of the perimeter of a $C^1$ regular curve over $P > 0$. -/
theorem curvePerimeter_pos (hP : 0 < P) (hcont : Continuous (deriv γ))
    (hreg : ∀ θ, deriv γ θ ≠ 0) : 0 < curvePerimeter γ P := by
  rw [curvePerimeter_def, curveCumArcLength_def]
  exact intervalIntegral.integral_pos hP hcont.norm.continuousOn
    (fun t _ ↦ planarCurveSpeed_nonneg γ t)
    ⟨0, Set.left_mem_Icc.mpr hP.le, (planarCurveSpeed_pos_iff γ 0).mpr (hreg 0)⟩

/-- For a regular curve with continuous derivative, cumulative arclength is strictly increasing. -/
theorem strictMono_curveCumArcLength (hcont : Continuous (deriv γ))
    (hreg : ∀ θ, deriv γ θ ≠ 0) : StrictMono (curveCumArcLength γ) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [deriv_curveCumArcLength hcont θ]; exact (planarCurveSpeed_pos_iff γ θ).mpr (hreg θ)

/-- Left-inverse identity $\theta(s(t)) = t$ for inverse arclength. -/
theorem curveInvArcLength_cum (hcont : Continuous (deriv γ)) (hreg : ∀ θ, deriv γ θ ≠ 0)
    (θ : ℝ) : curveInvArcLength γ (curveCumArcLength γ θ) = θ :=
  Function.leftInverse_invFun (strictMono_curveCumArcLength hcont hreg).injective θ

section PeriodicRegularArcLength
variable (hP : 0 < P) (hper : Function.Periodic γ P) (hcont : Continuous (deriv γ))
  (hreg : ∀ θ, deriv γ θ ≠ 0)
include hP hper hcont hreg

/-- For a $P$-periodic regular $C^1$ curve ($P > 0$), `curveCumArcLength γ` is bijective. -/
theorem bijective_curveCumArcLength : Function.Bijective (curveCumArcLength γ) := by
  refine ⟨(strictMono_curveCumArcLength hcont hreg).injective, ?_⟩
  have hper_s := periodic_planarCurveSpeed hper
  have hpos : ∀ θ, 0 < planarCurveSpeed γ θ := fun θ ↦ (planarCurveSpeed_pos_iff γ θ).mpr (hreg θ)
  exact (continuous_curveCumArcLength hcont).surjective
    (hper_s.tendsto_atTop_intervalIntegral_of_pos' (hcont.norm.intervalIntegrable 0 P) hpos hP)
    (hper_s.tendsto_atBot_intervalIntegral_of_pos' (hcont.norm.intervalIntegrable 0 P) hpos hP)

/-- Right-inverse identity $s(\theta(u)) = u$ for inverse arclength. -/
theorem curveCumArcLength_inv (s : ℝ) : curveCumArcLength γ (curveInvArcLength γ s) = s :=
  Function.invFun_eq ((bijective_curveCumArcLength hP hper hcont hreg).2 s)

/-- Period shift law for inverse arclength: $\theta(s + L) = \theta(s) + P$. -/
theorem curveInvArcLength_add_perimeter (s : ℝ) :
    curveInvArcLength γ (s + curvePerimeter γ P) = curveInvArcLength γ s + P := by
  apply (strictMono_curveCumArcLength hcont hreg).injective
  rw [curveCumArcLength_inv hP hper hcont hreg, curveCumArcLength_add_period hcont hper,
    curveCumArcLength_inv hP hper hcont hreg]

/-- Derivative of inverse arclength: $\frac{d}{ds} \theta(s) = \|\gamma'(\theta(s))\|^{-1}$. -/
theorem hasDerivAt_curveInvArcLength (s : ℝ) :
    HasDerivAt (curveInvArcLength γ) (planarCurveSpeed γ (curveInvArcLength γ s))⁻¹ s := by
  set θ := curveInvArcLength γ s
  have hinv := (hasStrictDerivAt_curveCumArcLength hcont θ).to_local_left_inverse
    ((planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ))
    (Eventually.of_forall (curveInvArcLength_cum hcont hreg))
  rw [curveCumArcLength_inv hP hper hcont hreg s] at hinv; exact hinv.hasDerivAt

end PeriodicRegularArcLength
end ArcLengthProperties
end ArcLength

/-! ### 3. Tubular Neighborhood, Signed Distance, Eikonal Calculus, and Arclength Waves -/

section TubularGeometry

/-- Tubular parametrization $\Phi(\theta, h) = \gamma(\theta) + h\,N(\theta)$ of a planar curve. -/
noncomputable def planarTubeMap (γ : ℝ → E2) (θ h : ℝ) : E2 :=
  γ θ + h • planarCurveNormal γ θ

lemma planarTubeMap_def (γ : ℝ → E2) (θ h : ℝ) :
    planarTubeMap γ θ h = γ θ + h • planarCurveNormal γ θ := rfl

@[simp, grind =] lemma planarTubeMap_zero (γ : ℝ → E2) (θ : ℝ) : planarTubeMap γ θ 0 = γ θ := by
  simp [planarTubeMap_def]

lemma planarTubeMap_add_period {γ : ℝ → E2} {P : ℝ} (hper : Function.Periodic γ P) (θ h : ℝ) :
    planarTubeMap γ (θ + P) h = planarTubeMap γ θ h := by
  rw [planarTubeMap_def, planarTubeMap_def, hper θ, periodic_planarCurveNormal hper θ]

lemma planarTubeMap_add_zsmul {γ : ℝ → E2} {P : ℝ} (hper : Function.Periodic γ P) (θ h : ℝ)
    (k : ℤ) : planarTubeMap γ (θ + k * P) h = planarTubeMap γ θ h := by
  rw [planarTubeMap_def, planarTubeMap_def, periodic_add_int_mul hper θ k,
    periodic_add_int_mul (periodic_planarCurveNormal hper) θ k]

lemma contDiff_planarTubeMap {γ : ℝ → E2} {n : WithTop ℕ∞} (hγ : ContDiff ℝ (n + 1) γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) : ContDiff ℝ n (fun p : ℝ × ℝ ↦ planarTubeMap γ p.1 p.2) :=
  ((hγ.of_le le_self_add).comp contDiff_fst).add
    (contDiff_snd.smul ((contDiff_planarCurveNormal hγ hreg).comp contDiff_fst))

/-- Open $R$-tubular neighborhood $\{x \in \mathbb{R}^2 \mid \exists \theta, h,\; |h| < R \land
x = \gamma(\theta) + h\,N(\theta)\}$. -/
def planarOpenTube (γ : ℝ → E2) (R : ℝ) : Set E2 :=
  {x | ∃ θ h, |h| < R ∧ x = planarTubeMap γ θ h}

lemma planarOpenTube_def (γ : ℝ → E2) (R : ℝ) :
    planarOpenTube γ R = {x | ∃ θ h, |h| < R ∧ x = planarTubeMap γ θ h} := rfl

@[simp, grind =] lemma mem_planarOpenTube_iff {γ : ℝ → E2} {R : ℝ} {x : E2} :
    x ∈ planarOpenTube γ R ↔ ∃ θ h, |h| < R ∧ x = planarTubeMap γ θ h := Iff.rfl

lemma planarTubeMap_mem_planarOpenTube {γ : ℝ → E2} {θ h R : ℝ} (hh : |h| < R) :
    planarTubeMap γ θ h ∈ planarOpenTube γ R := ⟨θ, h, hh, rfl⟩

lemma curve_mem_planarOpenTube {γ : ℝ → E2} {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    γ θ ∈ planarOpenTube γ R := ⟨θ, 0, by simpa using hR, (planarTubeMap_zero γ θ).symm⟩

/-- Signed distance $\varphi_{\gamma, R}$ on `planarOpenTube γ R`, returning the normal offset $h$
of a tubular representation $x = \gamma(\theta) + h\,N(\theta)$ with $|h| < R$. -/
noncomputable def planarCurveSignedDist (γ : ℝ → E2) (R : ℝ) (x : E2) : ℝ :=
  (Classical.epsilon fun p : ℝ × ℝ ↦ |p.2| < R ∧ x = planarTubeMap γ p.1 p.2).2

lemma planarCurveSignedDist_def (γ : ℝ → E2) (R : ℝ) (x : E2) :
    planarCurveSignedDist γ R x =
      (Classical.epsilon fun p : ℝ × ℝ ↦ |p.2| < R ∧ x = planarTubeMap γ p.1 p.2).2 := rfl

/-- Angle projection $\theta_{\gamma, R}$ on `planarOpenTube γ R`, returning a parameter $\theta$
of a tubular representation $x = \gamma(\theta) + h\,N(\theta)$ with $|h| < R$. -/
noncomputable def planarCurveAngleProj (γ : ℝ → E2) (R : ℝ) (x : E2) : ℝ :=
  (Classical.epsilon fun p : ℝ × ℝ ↦ |p.2| < R ∧ x = planarTubeMap γ p.1 p.2).1

lemma planarCurveAngleProj_def (γ : ℝ → E2) (R : ℝ) (x : E2) :
    planarCurveAngleProj γ R x =
      (Classical.epsilon fun p : ℝ × ℝ ↦ |p.2| < R ∧ x = planarTubeMap γ p.1 p.2).1 := rfl

lemma planarCurveTubeCoords_spec {γ : ℝ → E2} {R : ℝ} {x : E2} (hx : x ∈ planarOpenTube γ R) :
    |planarCurveSignedDist γ R x| < R ∧
      x = planarTubeMap γ (planarCurveAngleProj γ R x) (planarCurveSignedDist γ R x) := by
  obtain ⟨θ, h, hh, rfl⟩ := mem_planarOpenTube_iff.mp hx
  exact Classical.epsilon_spec
    (p := fun p : ℝ × ℝ ↦ |p.2| < R ∧ planarTubeMap γ θ h = planarTubeMap γ p.1 p.2)
    ⟨(θ, h), hh, rfl⟩

/-- Arclength transport wave $u(x, t) = g(s(\theta_{\gamma, R}(x)) - t)$ extended constantly
along normal rays of $\gamma$. -/
noncomputable def planarCurveArcWave (γ : ℝ → E2) (R : ℝ) (g : ℝ → ℝ) (x : E2) (t : ℝ) : ℝ :=
  g (curveCumArcLength γ (planarCurveAngleProj γ R x) - t)

lemma planarCurveArcWave_def (γ : ℝ → E2) (R : ℝ) (g : ℝ → ℝ) (x : E2) (t : ℝ) :
    planarCurveArcWave γ R g x t = g (curveCumArcLength γ (planarCurveAngleProj γ R x) - t) := rfl

/-- Partial derivative $\partial_\theta \Phi(\theta, h) = \|\gamma'(\theta)\|(1 + h\kappa(\theta))
\,T(\theta)$. -/
theorem hasDerivAt_planarTubeMap_angle {γ : ℝ → E2} (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) (θ h : ℝ) :
    HasDerivAt (fun t ↦ planarTubeMap γ t h)
      ((planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ)) • planarCurveTangent γ θ) θ := by
  have hγd : HasDerivAt γ (planarCurveSpeed γ θ • planarCurveTangent γ θ) θ := by
    rw [smul_planarCurveTangent (hreg θ)]; exact (hγ.differentiable (by norm_num) θ).hasDerivAt
  convert hγd.add ((hasDerivAt_planarCurveNormal hγ hreg θ).const_smul h) using 1
  · ext t; rfl
  · rw [smul_smul, ← add_smul]; congr 1; ring

/-- Partial derivative $\partial_h \Phi(\theta, h) = N(\theta)$. -/
theorem hasDerivAt_planarTubeMap_height (γ : ℝ → E2) (θ h : ℝ) :
    HasDerivAt (fun s ↦ planarTubeMap γ θ s) (planarCurveNormal γ θ) h := by
  have h1 := (hasDerivAt_id h).smul_const (planarCurveNormal γ θ)
  rw [one_smul] at h1; simpa [planarTubeMap_def] using h1.const_add (γ θ)

lemma one_add_mul_planarCurveCurv_pos {γ : ℝ → E2} {h R θ : ℝ} (hh : |h| < R)
    (hκ : R * |planarCurveCurv γ θ| < 1) : 0 < 1 + h * planarCurveCurv γ θ := by
  have h1 : |h * planarCurveCurv γ θ| < 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)).trans_lt hκ
  linarith [(abs_lt.mp h1).1]

lemma planarTubeJac_pos {γ : ℝ → E2} {h R θ : ℝ} (hreg : deriv γ θ ≠ 0) (hh : |h| < R)
    (hκ : R * |planarCurveCurv γ θ| < 1) :
    0 < planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ) :=
  mul_pos ((planarCurveSpeed_pos_iff γ θ).mpr hreg) (one_add_mul_planarCurveCurv_pos hh hκ)

private noncomputable def planarTubeDerivEquiv {γ : ℝ → E2} {θ h : ℝ} (hreg : deriv γ θ ≠ 0)
    (hJ : 0 < planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ)) : (ℝ × ℝ) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦
        (p.1 * (planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ))) • planarCurveTangent γ θ +
          p.2 • planarCurveNormal γ θ
      invFun := fun v ↦
        ((planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ))⁻¹ *
          ⟪planarCurveTangent γ θ, v⟫, ⟪planarCurveNormal γ θ, v⟫)
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, add_smul]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul, mul_assoc]
      left_inv := fun p ↦ by
        ext
        · simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            norm_planarCurveTangent hreg, one_pow, inner_planarCurveTangent_planarCurveNormal,
            mul_one, mul_zero, add_zero]
          rw [mul_comm p.1, inv_mul_cancel_left₀ hJ.ne']
        · simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            norm_planarCurveNormal hreg, one_pow, inner_planarCurveNormal_planarCurveTangent,
            mul_one, mul_zero, zero_add]
      right_inv := fun v ↦ by
        dsimp only
        rw [mul_assoc, mul_comm ⟪planarCurveTangent γ θ, v⟫, inv_mul_cancel_left₀ hJ.ne']
        exact planarCurveFrame_decomp hreg v }

private lemma hasFDerivAt_planarTubeMap {γ : ℝ → E2} (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) {θ h : ℝ}
    (hJ : 0 < planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ planarTubeMap γ p.1 p.2)
      ((planarTubeDerivEquiv (hreg θ) hJ) : (ℝ × ℝ) →L[ℝ] E2) (θ, h) := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, h) :=
    hasFDerivAt_fst
  have hγd : HasDerivAt γ (planarCurveSpeed γ θ • planarCurveTangent γ θ) (θ, h).1 := by
    rw [smul_planarCurveTangent (hreg θ)]; exact (hγ.differentiable (by norm_num) θ).hasDerivAt
  have h1 := hγd.hasFDerivAt.comp (θ, h) hfst
  have hN := (hasDerivAt_planarCurveNormal hγ hreg (θ, h).1).hasFDerivAt.comp (θ, h) hfst
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, h))).smul hN
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  change p.1 • (planarCurveSpeed γ θ • planarCurveTangent γ θ) +
      (h • (p.1 • ((planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveTangent γ θ)) +
        p.2 • planarCurveNormal γ θ) =
    (p.1 * (planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ))) • planarCurveTangent γ θ +
      p.2 • planarCurveNormal γ θ
  rw [← add_assoc, smul_smul, smul_smul, smul_smul, ← add_smul]; congr 2; ring

private lemma exists_localTubeInverse {γ : ℝ → E2} {n : WithTop ℕ∞} {R θ h : ℝ}
    (hn : n ≠ 0) (hγ : ContDiff ℝ (n + 1) γ) (hreg : ∀ θ, deriv γ θ ≠ 0)
    (hκ : ∀ θ, R * |planarCurveCurv γ θ| < 1) (hh : |h| < R) :
    ∃ (Ψ : E2 → ℝ × ℝ) (hJ : 0 < planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ)),
      Ψ (planarTubeMap γ θ h) = (θ, h) ∧ ContDiffAt ℝ n Ψ (planarTubeMap γ θ h) ∧
      HasFDerivAt Ψ ((planarTubeDerivEquiv (hreg θ) hJ).symm : E2 →L[ℝ] ℝ × ℝ)
        (planarTubeMap γ θ h) ∧
      (∀ᶠ x in 𝓝 (planarTubeMap γ θ h), |(Ψ x).2| < R ∧ x = planarTubeMap γ (Ψ x).1 (Ψ x).2) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by
    cases n with
    | top => exact le_top
    | coe m => cases m with
      | top => exact WithTop.coe_le_coe.mpr le_top
      | coe k => exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hn)
  have hγ2 : ContDiff ℝ 2 γ :=
    hγ.of_le (by simpa [one_add_one_eq_two] using add_le_add hn1 (le_refl (1 : WithTop ℕ∞)))
  have hJ := planarTubeJac_pos (hreg θ) hh (hκ θ)
  have hΦc : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ planarTubeMap γ p.1 p.2) (θ, h) :=
    (contDiff_planarTubeMap hγ hreg).contDiffAt
  have hΦd := hasFDerivAt_planarTubeMap hγ2 hreg hJ
  have hstrict := hΦc.hasStrictFDerivAt hΦd hn
  set Ψ := hΦc.localInverse hΦd hn
  have hΨ_at : Ψ (planarTubeMap γ θ h) = (θ, h) := hΦc.localInverse_apply_image hΦd hn
  have hΨ_cd : ContDiffAt ℝ n Ψ (planarTubeMap γ θ h) := hΦc.to_localInverse hΦd hn
  have h_abs : ∀ᶠ x in 𝓝 (planarTubeMap γ θ h), |(Ψ x).2| < R :=
    ((continuous_abs.comp continuous_snd).continuousAt.comp hΨ_cd.continuousAt).eventually
      (Iio_mem_nhds (by simpa [hΨ_at] using hh))
  refine ⟨Ψ, hJ, hΨ_at, hΨ_cd, hstrict.to_localInverse.hasFDerivAt, ?_⟩
  filter_upwards [h_abs, hstrict.eventually_right_inverse] with x hx1 hx2; exact ⟨hx1, hx2.symm⟩

/-- For a $C^2$ regular planar curve with $R |\kappa(\theta)| < 1$ everywhere, `planarOpenTube γ R`
is open in $\mathbb{R}^2$. -/
theorem isOpen_planarOpenTube {γ : ℝ → E2} {R : ℝ} (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ θ, deriv γ θ ≠ 0) (hκ : ∀ θ, R * |planarCurveCurv γ θ| < 1) :
    IsOpen (planarOpenTube γ R) := by
  rw [isOpen_iff_mem_nhds]; rintro x ⟨θ, h, hh, rfl⟩
  obtain ⟨Ψ, _, _, _, _, h_tube⟩ := exists_localTubeInverse (n := 1) one_ne_zero hγ hreg hκ hh
  filter_upwards [h_tube] with y ⟨hy1, hy2⟩; exact ⟨(Ψ y).1, (Ψ y).2, hy1, hy2⟩

section TubeInjective

variable {γ : ℝ → E2} {P R : ℝ} (hper : Function.Periodic γ P) (hreg : ∀ θ, deriv γ θ ≠ 0)
  (hinj : ∀ a₁ b₁ a₂ b₂, |b₁| < R → |b₂| < R →
    planarTubeMap γ a₁ b₁ = planarTubeMap γ a₂ b₂ → ∃ k : ℤ, a₁ = a₂ + k * P)

include hinj in
lemma planarCurveAngleProj_planarTubeMap_exists_zsmul {θ h : ℝ} (hh : |h| < R) :
    ∃ k : ℤ, planarCurveAngleProj γ R (planarTubeMap γ θ h) = θ + k * P := by
  have hspec := planarCurveTubeCoords_spec (planarTubeMap_mem_planarOpenTube (γ := γ) (θ := θ) hh)
  exact hinj _ _ θ h hspec.1 hh hspec.2.symm

include hper hinj in
/-- Evaluation of an $L$-periodic arclength transport wave at `planarTubeMap γ θ h`. -/
theorem planarCurveArcWave_planarTubeMap {g : ℝ → ℝ} (hcont : Continuous (deriv γ))
    (hgper : Function.Periodic g (curvePerimeter γ P)) {θ h : ℝ} (hh : |h| < R) (t : ℝ) :
    planarCurveArcWave γ R g (planarTubeMap γ θ h) t = g (curveCumArcLength γ θ - t) := by
  obtain ⟨k, hk⟩ := planarCurveAngleProj_planarTubeMap_exists_zsmul hinj hh
  rw [planarCurveArcWave_def, hk, curveCumArcLength_add_zsmul hcont hper θ k,
    show curveCumArcLength γ θ + k * curvePerimeter γ P - t =
      (curveCumArcLength γ θ - t) + k * curvePerimeter γ P by ring]
  exact periodic_add_int_mul hgper (curveCumArcLength γ θ - t) k

include hper hinj in
/-- Time derivative of the arclength transport wave at `planarTubeMap γ θ h`. -/
theorem hasDerivAt_planarCurveArcWave_time {g : ℝ → ℝ} (hcont : Continuous (deriv γ))
    (hgper : Function.Periodic g (curvePerimeter γ P)) {θ h : ℝ} (hh : |h| < R) {t : ℝ}
    (hgdiff : DifferentiableAt ℝ g (curveCumArcLength γ θ - t)) :
    HasDerivAt (planarCurveArcWave γ R g (planarTubeMap γ θ h))
      (-deriv g (curveCumArcLength γ θ - t)) t := by
  rw [show planarCurveArcWave γ R g (planarTubeMap γ θ h) =
      fun τ ↦ g (curveCumArcLength γ θ - τ) from
    funext (planarCurveArcWave_planarTubeMap hper hinj hcont hgper hh)]
  have hd : HasDerivAt (fun τ ↦ curveCumArcLength γ θ - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (curveCumArcLength γ θ)
  have hcomp := hgdiff.hasDerivAt.comp t hd; rw [mul_neg_one] at hcomp; exact hcomp

include hper hreg hinj

lemma planarTubeMap_eq_height_eq {θ₁ h₁ θ₂ h₂ : ℝ} (hh₁ : |h₁| < R) (hh₂ : |h₂| < R)
    (heq : planarTubeMap γ θ₁ h₁ = planarTubeMap γ θ₂ h₂) : h₁ = h₂ := by
  obtain ⟨k, rfl⟩ := hinj θ₁ h₁ θ₂ h₂ hh₁ hh₂ heq
  rw [planarTubeMap_add_zsmul hper, planarTubeMap_def, planarTubeMap_def] at heq
  have hinner := congrArg (fun v ↦ ⟪planarCurveNormal γ θ₂, v⟫) (add_left_cancel heq)
  simpa [real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_planarCurveNormal (hreg θ₂)] using hinner

/-- On `planarOpenTube γ R`, `planarCurveSignedDist γ R` recovers the normal offset $h$ exactly. -/
theorem planarCurveSignedDist_planarTubeMap {θ h : ℝ} (hh : |h| < R) :
    planarCurveSignedDist γ R (planarTubeMap γ θ h) = h := by
  have hspec := planarCurveTubeCoords_spec (planarTubeMap_mem_planarOpenTube (γ := γ) (θ := θ) hh)
  exact planarTubeMap_eq_height_eq hper hreg hinj hspec.1 hh hspec.2.symm

lemma planarCurveSignedDist_curve (hR : 0 < R) (θ : ℝ) : planarCurveSignedDist γ R (γ θ) = 0 := by
  rw [← planarTubeMap_zero γ θ]
  exact planarCurveSignedDist_planarTubeMap hper hreg hinj (by simpa using hR)

end TubeInjective

section TubeCalculus

variable {γ : ℝ → E2} {P R : ℝ} (hper : Function.Periodic γ P) (hreg : ∀ θ, deriv γ θ ≠ 0)
  (hκ : ∀ θ, R * |planarCurveCurv γ θ| < 1)
  (hinj : ∀ a₁ b₁ a₂ b₂, |b₁| < R → |b₂| < R →
    planarTubeMap γ a₁ b₁ = planarTubeMap γ a₂ b₂ → ∃ k : ℤ, a₁ = a₂ + k * P)
include hper hreg hκ hinj

private lemma exists_localInverse_planarTubeMap {n : WithTop ℕ∞} {θ h : ℝ}
    (hn : n ≠ 0) (hγ : ContDiff ℝ (n + 1) γ) (hh : |h| < R) :
    ∃ (Ψ : E2 → ℝ × ℝ) (hJ : 0 < planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ)),
      Ψ (planarTubeMap γ θ h) = (θ, h) ∧ ContDiffAt ℝ n Ψ (planarTubeMap γ θ h) ∧
      HasFDerivAt Ψ ((planarTubeDerivEquiv (hreg θ) hJ).symm : E2 →L[ℝ] ℝ × ℝ)
        (planarTubeMap γ θ h) ∧
      (∀ᶠ x in 𝓝 (planarTubeMap γ θ h), |(Ψ x).2| < R ∧ x = planarTubeMap γ (Ψ x).1 (Ψ x).2) ∧
      (planarCurveSignedDist γ R =ᶠ[𝓝 (planarTubeMap γ θ h)] fun x ↦ (Ψ x).2) := by
  obtain ⟨Ψ, hJ, hΨ_at, hΨ_cd, hΨ_fd, h_tube⟩ := exists_localTubeInverse hn hγ hreg hκ hh
  refine ⟨Ψ, hJ, hΨ_at, hΨ_cd, hΨ_fd, h_tube, ?_⟩
  filter_upwards [h_tube] with x ⟨hx1, hx2⟩
  conv_lhs => rw [hx2]; exact planarCurveSignedDist_planarTubeMap hper hreg hinj hx1

/-- Higher regularity of `planarCurveSignedDist`: for any $n \ne 0$ (in particular $n = 2$ for
$C^3$ curves and $n = \top$ for $C^\infty$ curves), `planarCurveSignedDist γ R` is $C^n$ on
`planarOpenTube γ R`. -/
theorem contDiffOn_planarCurveSignedDist {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hγ : ContDiff ℝ (n + 1) γ) :
    ContDiffOn ℝ n (planarCurveSignedDist γ R) (planarOpenTube γ R) := by
  rintro x ⟨θ, h, hh, rfl⟩
  obtain ⟨Ψ, _, _, hΨ_cd, _, _, h_sd⟩ :=
    exists_localInverse_planarTubeMap hper hreg hκ hinj hn hγ hh
  exact ((contDiffAt_snd.comp _ hΨ_cd).congr_of_eventuallyEq h_sd).contDiffWithinAt

/-- Gradient of `planarCurveSignedDist γ R` at `planarTubeMap γ θ h` equals
`planarCurveNormal γ θ`. -/
theorem hasGradientAt_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) {θ h : ℝ} (hh : |h| < R) :
    HasGradientAt (planarCurveSignedDist γ R) (planarCurveNormal γ θ) (planarTubeMap γ θ h) := by
  obtain ⟨Ψ, _, _, _, hΨ_fd, _, h_sd⟩ :=
    exists_localInverse_planarTubeMap hper hreg hκ hinj (n := 1) one_ne_zero hγ hh
  have hfd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp _ hΨ_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hfd.congr_of_eventuallyEq h_sd).congr_fderiv (by ext v; rfl)

lemma gradient_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) {θ h : ℝ} (hh : |h| < R) :
    gradient (planarCurveSignedDist γ R) (planarTubeMap γ θ h) = planarCurveNormal γ θ :=
  (hasGradientAt_planarCurveSignedDist hper hreg hκ hinj hγ hh).gradient

/-- Sharp $C^2$ regularity (Foote's theorem in 2D): already for a $C^2$ regular curve,
`planarCurveSignedDist γ R` is $C^2$ on `planarOpenTube γ R`. -/
theorem contDiffOn_two_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) :
    ContDiffOn ℝ 2 (planarCurveSignedDist γ R) (planarOpenTube γ R) := by
  rintro x ⟨θ, h, hh, rfl⟩
  obtain ⟨Ψ, _, _, hΨ_cd, _, h_tube, _⟩ :=
    exists_localInverse_planarTubeMap hper hreg hκ hinj (n := 1) one_ne_zero hγ hh
  let toDualCLM : E2 →L[ℝ] StrongDual ℝ E2 :=
    (InnerProductSpace.toDual ℝ E2).toLinearIsometry.toContinuousLinearMap
  have hfd_loc : ∀ᶠ y in 𝓝 (planarTubeMap γ θ h),
      HasFDerivAt (planarCurveSignedDist γ R) (toDualCLM (planarCurveNormal γ (Ψ y).1)) y := by
    filter_upwards [h_tube] with y ⟨hy1, hy2⟩
    have hg := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_planarCurveSignedDist hper hreg hκ hinj hγ hy1 (θ := (Ψ y).1))
    rwa [← hy2] at hg
  have hcd_f' := toDualCLM.contDiff.contDiffAt.comp (planarTubeMap γ θ h)
    ((contDiff_planarCurveNormal (n := 1) hγ hreg).contDiffAt.comp _ (contDiffAt_fst.comp _ hΨ_cd))
  exact ((contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fun y ↦ toDualCLM (planarCurveNormal γ (Ψ y).1),
      ⟨_, hfd_loc, fun _ hy ↦ hy⟩, hcd_f'⟩).contDiffWithinAt

/-- Eikonal property: `planarCurveSignedDist γ R` satisfies `IsEikonalOn` on
`planarOpenTube γ R`. -/
theorem isEikonalOn_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) :
    IsEikonalOn (planarCurveSignedDist γ R) (planarOpenTube γ R) := by
  refine isEikonalOn_iff.mpr ⟨?_, ?_⟩
  · rintro x ⟨θ, h, hh, rfl⟩
    exact (hasGradientAt_planarCurveSignedDist hper hreg hκ hinj hγ hh).differentiableAt
      |>.differentiableWithinAt
  · rintro x ⟨θ, h, hh, rfl⟩
    rw [gradient_planarCurveSignedDist hper hreg hκ hinj hγ hh, norm_planarCurveNormal (hreg θ)]

/-- Closest-point retraction sends `planarTubeMap γ θ h` to `γ θ`. -/
theorem closestPointMap_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) {θ h : ℝ} (hh : |h| < R) :
    closestPointMap (planarCurveSignedDist γ R) (planarTubeMap γ θ h) = γ θ := by
  rw [closestPointMap_def, planarCurveSignedDist_planarTubeMap hper hreg hinj hh,
    gradient_planarCurveSignedDist hper hreg hκ hinj hγ hh, planarTubeMap_def, add_sub_cancel_right]

/-- Fréchet derivative of $\nabla \varphi_{\gamma, R}$ at $\Phi(\theta, h)$:
$D(\nabla \varphi)(\Phi(\theta, h))\,v = \frac{\kappa(\theta)}{1 + h\kappa(\theta)}
\langle T(\theta), v \rangle\,T(\theta)$. -/
theorem fderiv_gradient_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) {θ h : ℝ} (hh : |h| < R)
    (v : E2) :
    fderiv ℝ (gradient (planarCurveSignedDist γ R)) (planarTubeMap γ θ h) v =
      ((planarCurveCurv γ θ / (1 + h * planarCurveCurv γ θ)) *
        ⟪planarCurveTangent γ θ, v⟫) • planarCurveTangent γ θ := by
  obtain ⟨Ψ, _, hΨ_at, _, hΨ_fd, h_tube, _⟩ :=
    exists_localInverse_planarTubeMap hper hreg hκ hinj (n := 1) one_ne_zero hγ hh
  have hgrad_ev : gradient (planarCurveSignedDist γ R) =ᶠ[𝓝 (planarTubeMap γ θ h)]
      fun x ↦ planarCurveNormal γ (Ψ x).1 := by
    filter_upwards [h_tube] with x ⟨hx1, hx2⟩
    conv_lhs => rw [hx2]; exact gradient_planarCurveSignedDist hper hreg hκ hinj hγ hx1
  have hNd : HasDerivAt (planarCurveNormal γ)
      ((planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveTangent γ θ)
      (Ψ (planarTubeMap γ θ h)).1 := by rw [hΨ_at]; exact hasDerivAt_planarCurveNormal hγ hreg θ
  have hN_fd := hNd.hasFDerivAt.comp (planarTubeMap γ θ h)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp _ hΨ_fd)
  change HasFDerivAt (fun x ↦ planarCurveNormal γ (Ψ x).1) _ _ at hN_fd
  rw [hgrad_ev.fderiv_eq, hN_fd.fderiv]
  change ((planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ))⁻¹ *
      ⟪planarCurveTangent γ θ, v⟫) •
      ((planarCurveSpeed γ θ * planarCurveCurv γ θ) • planarCurveTangent γ θ) = _
  rw [smul_smul]; congr 1
  field_simp [(planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ),
    (one_add_mul_planarCurveCurv_pos hh (hκ θ)).ne']

/-- Action of the Euclidean Hessian of `planarCurveSignedDist γ R` at `planarTubeMap γ θ h`. -/
theorem matVecMul_euclideanHessian_planarCurveSignedDist (hγ : ContDiff ℝ 2 γ) {θ h : ℝ}
    (hh : |h| < R) (v : E2) :
    matVecMul (euclideanHessian (planarCurveSignedDist γ R) (planarTubeMap γ θ h)) v =
      ((planarCurveCurv γ θ / (1 + h * planarCurveCurv γ θ)) *
        ⟪planarCurveTangent γ θ, v⟫) • planarCurveTangent γ θ := by
  have hφ2 : ContDiffAt ℝ 2 (planarCurveSignedDist γ R) (planarTubeMap γ θ h) :=
    (contDiffOn_two_planarCurveSignedDist hper hreg hκ hinj hγ _
      (planarTubeMap_mem_planarOpenTube hh)).contDiffAt
      ((isOpen_planarOpenTube hγ hreg hκ).mem_nhds (planarTubeMap_mem_planarOpenTube hh))
  have hg_diff : DifferentiableAt ℝ (gradient (planarCurveSignedDist γ R)) (planarTubeMap γ θ h) :=
    (((InnerProductSpace.toDual ℝ E2).symm.toLinearIsometry.toContinuousLinearMap).contDiff
      |>.contDiffAt.comp _ (hφ2.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  rw [← fderiv_gradient_eq_matVecMul_euclideanHessian hg_diff]
  exact fderiv_gradient_planarCurveSignedDist hper hreg hκ hinj hγ hh v

/-- Tangential eigenvalue of the signed-distance Hessian:
$H_\varphi(\Phi(\theta, h))\,T(\theta) = \frac{\kappa(\theta)}{1 + h\kappa(\theta)}\,T(\theta)$. -/
theorem matVecMul_euclideanHessian_planarCurveSignedDist_tangent (hγ : ContDiff ℝ 2 γ) {θ h : ℝ}
    (hh : |h| < R) :
    matVecMul (euclideanHessian (planarCurveSignedDist γ R) (planarTubeMap γ θ h))
        (planarCurveTangent γ θ) =
      (planarCurveCurv γ θ / (1 + h * planarCurveCurv γ θ)) • planarCurveTangent γ θ := by
  rw [matVecMul_euclideanHessian_planarCurveSignedDist hper hreg hκ hinj hγ hh,
    real_inner_self_eq_norm_sq, norm_planarCurveTangent (hreg θ), one_pow, mul_one]

/-- Normal eigenvector of the signed-distance Hessian:
$H_\varphi(\Phi(\theta, h))\,N(\theta) = 0$. -/
theorem matVecMul_euclideanHessian_planarCurveSignedDist_normal (hγ : ContDiff ℝ 2 γ) {θ h : ℝ}
    (hh : |h| < R) :
    matVecMul (euclideanHessian (planarCurveSignedDist γ R) (planarTubeMap γ θ h))
        (planarCurveNormal γ θ) = 0 := by
  rw [matVecMul_euclideanHessian_planarCurveSignedDist hper hreg hκ hinj hγ hh,
    inner_planarCurveTangent_planarCurveNormal, mul_zero, zero_smul]

/-- Normal constancy of the arclength transport wave: $u(P_\varphi(x), t) = u(x, t)$ on
`planarOpenTube γ R`. -/
theorem planarCurveArcWave_closestPointMap {g : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hgper : Function.Periodic g (curvePerimeter γ P)) {x : E2} (hx : x ∈ planarOpenTube γ R)
    (t : ℝ) :
    planarCurveArcWave γ R g (closestPointMap (planarCurveSignedDist γ R) x) t =
      planarCurveArcWave γ R g x t := by
  obtain ⟨θ, h, hh, rfl⟩ := mem_planarOpenTube_iff.mp hx
  have hcont : Continuous (deriv γ) := (hγ.deriv' (n := 1)).continuous
  rw [closestPointMap_planarCurveSignedDist hper hreg hκ hinj hγ hh, ← planarTubeMap_zero γ θ,
    planarCurveArcWave_planarTubeMap hper hinj hcont hgper
      (by simpa using lt_of_le_of_lt (abs_nonneg h) hh) t,
    planarCurveArcWave_planarTubeMap hper hinj hcont hgper hh t]

/-- Spatial gradient of the arclength transport wave at `planarTubeMap γ θ h`:
$\nabla_x u(\Phi(\theta, h), t) = \frac{g'(s(\theta) - t)}{1 + h\kappa(\theta)}\,T(\theta)$. -/
theorem hasGradientAt_planarCurveArcWave {g : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hgper : Function.Periodic g (curvePerimeter γ P)) {θ h : ℝ} (hh : |h| < R) {t : ℝ}
    (hgdiff : DifferentiableAt ℝ g (curveCumArcLength γ θ - t)) :
    HasGradientAt (fun x ↦ planarCurveArcWave γ R g x t)
      ((deriv g (curveCumArcLength γ θ - t) / (1 + h * planarCurveCurv γ θ)) •
        planarCurveTangent γ θ)
      (planarTubeMap γ θ h) := by
  have hcont : Continuous (deriv γ) := (hγ.deriv' (n := 1)).continuous
  obtain ⟨Ψ, _, hΨ_at, _, hΨ_fd, h_tube, _⟩ :=
    exists_localInverse_planarTubeMap hper hreg hκ hinj (n := 1) one_ne_zero hγ hh
  have hu_ev : (fun x ↦ planarCurveArcWave γ R g x t) =ᶠ[𝓝 (planarTubeMap γ θ h)]
      fun x ↦ g (curveCumArcLength γ (Ψ x).1 - t) := by
    filter_upwards [h_tube] with x ⟨hx1, hx2⟩
    conv_lhs => rw [hx2]; exact planarCurveArcWave_planarTubeMap hper hinj hcont hgper hx1 t
  have hs_d : HasDerivAt (fun τ ↦ g (curveCumArcLength γ τ - t))
      (deriv g (curveCumArcLength γ θ - t) * planarCurveSpeed γ θ) (Ψ (planarTubeMap γ θ h)).1 := by
    rw [hΨ_at]; exact hgdiff.hasDerivAt.comp θ ((hasDerivAt_curveCumArcLength hcont θ).sub_const t)
  have hcomp_fd := hs_d.comp_hasFDerivAt (planarTubeMap γ θ h)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp _ hΨ_fd)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp_fd.congr_of_eventuallyEq hu_ev).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (deriv g (curveCumArcLength γ θ - t) * planarCurveSpeed γ θ) *
      ((planarCurveSpeed γ θ * (1 + h * planarCurveCurv γ θ))⁻¹ *
        ⟪planarCurveTangent γ θ, v⟫) =
    ⟪(deriv g (curveCumArcLength γ θ - t) / (1 + h * planarCurveCurv γ θ)) •
      planarCurveTangent γ θ, v⟫
  rw [real_inner_smul_left]
  field_simp [(planarCurveSpeed_ne_zero_iff γ θ).mpr (hreg θ),
    (one_add_mul_planarCurveCurv_pos hh (hκ θ)).ne']

/-- Embedded advection PDE on `planarOpenTube γ R`:
$\partial_t u + \langle (1 + h\kappa(\theta))\,T(\theta), \nabla_x u \rangle = 0$. -/
theorem planarCurveArcWave_embedded_pde {g : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hgper : Function.Periodic g (curvePerimeter γ P)) {θ h : ℝ} (hh : |h| < R) {t : ℝ}
    (hgdiff : DifferentiableAt ℝ g (curveCumArcLength γ θ - t)) :
    deriv (planarCurveArcWave γ R g (planarTubeMap γ θ h)) t +
      ⟪(1 + h * planarCurveCurv γ θ) • planarCurveTangent γ θ,
        gradient (fun x ↦ planarCurveArcWave γ R g x t) (planarTubeMap γ θ h)⟫ = 0 := by
  have hcont : Continuous (deriv γ) := (hγ.deriv' (n := 1)).continuous
  rw [(hasDerivAt_planarCurveArcWave_time hper hinj hcont hgper hh hgdiff).deriv,
    (hasGradientAt_planarCurveArcWave hper hreg hκ hinj hγ hgper hh hgdiff).gradient,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_planarCurveTangent (hreg θ), one_pow, mul_one,
    mul_div_cancel₀ _ (one_add_mul_planarCurveCurv_pos hh (hκ θ)).ne', neg_add_cancel]

/-- Surface advection PDE along $\gamma$:
$\partial_t u(\gamma(\theta), t) + \langle T(\theta), \nabla_x u(\gamma(\theta), t) \rangle = 0$. -/
theorem planarCurveArcWave_surface_pde {g : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (hR : 0 < R)
    (hgper : Function.Periodic g (curvePerimeter γ P)) {θ t : ℝ}
    (hgdiff : DifferentiableAt ℝ g (curveCumArcLength γ θ - t)) :
    deriv (planarCurveArcWave γ R g (γ θ)) t +
      ⟪planarCurveTangent γ θ, gradient (fun x ↦ planarCurveArcWave γ R g x t) (γ θ)⟫ = 0 := by
  simpa using planarCurveArcWave_embedded_pde hper hreg hκ hinj hγ hgper (h := 0)
    (by simpa using hR) hgdiff

end TubeCalculus
end TubularGeometry

/-! ### 4. Unit Circle Witness -/

section UnitCircleWitness

lemma contDiff_unitCircle {n : WithTop ℕ∞} : ContDiff ℝ n (planarPolarPoint 1) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · simpa [planarPolarPoint_zero_apply] using Real.contDiff_cos (n := n)
  · simpa [planarPolarPoint_one_apply] using Real.contDiff_sin (n := n)

lemma periodic_unitCircle : Function.Periodic (planarPolarPoint 1) (2 * Real.pi) := fun θ ↦
  ext_fin2 (by simp [planarPolarPoint_zero_apply, Real.cos_add_two_pi])
    (by simp [planarPolarPoint_one_apply, Real.sin_add_two_pi])

lemma hasDerivAt_unitCircle (θ : ℝ) :
    HasDerivAt (planarPolarPoint 1) (WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]) θ :=
  hasDerivAt_fin2 (by simpa [planarPolarPoint_zero_apply] using Real.hasDerivAt_cos θ)
    (by simpa [planarPolarPoint_one_apply] using Real.hasDerivAt_sin θ)

lemma deriv_unitCircle (θ : ℝ) :
    deriv (planarPolarPoint 1) θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] :=
  (hasDerivAt_unitCircle θ).deriv

lemma planarCurveSpeed_unitCircle (θ : ℝ) : planarCurveSpeed (planarPolarPoint 1) θ = 1 := by
  have hsq : ‖deriv (planarPolarPoint 1) θ‖ ^ 2 = 1 := by
    rw [norm_sq_fin2, deriv_unitCircle]
    change (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1; nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [planarCurveSpeed_def]; nlinarith [norm_nonneg (deriv (planarPolarPoint 1) θ)]

lemma deriv_unitCircle_ne_zero (θ : ℝ) : deriv (planarPolarPoint 1) θ ≠ 0 :=
  (planarCurveSpeed_ne_zero_iff (planarPolarPoint 1) θ).mp
    (by rw [planarCurveSpeed_unitCircle]; exact one_ne_zero)

lemma planarCurveTangent_unitCircle (θ : ℝ) :
    planarCurveTangent (planarPolarPoint 1) θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := by
  rw [planarCurveTangent_def, planarCurveSpeed_unitCircle, inv_one, one_smul, deriv_unitCircle]

lemma planarCurveNormal_unitCircle (θ : ℝ) :
    planarCurveNormal (planarPolarPoint 1) θ = planarPolarPoint 1 θ := by
  refine ext_fin2 ?_ ?_
  · rw [planarCurveNormal_def, planarOutward90_apply_zero, planarCurveTangent_unitCircle,
      planarPolarPoint_zero_apply, one_mul]; rfl
  · rw [planarCurveNormal_def, planarOutward90_apply_one, planarCurveTangent_unitCircle,
      planarPolarPoint_one_apply, one_mul]; change -(-Real.sin θ) = Real.sin θ; ring

/-- The counterclockwise unit circle has constant signed curvature $\kappa(\theta) = 1$. -/
theorem planarCurveCurv_unitCircle (θ : ℝ) : planarCurveCurv (planarPolarPoint 1) θ = 1 := by
  have hN : planarCurveNormal (planarPolarPoint 1) = planarPolarPoint 1 :=
    funext planarCurveNormal_unitCircle
  rw [planarCurveCurv_def, planarCurveSpeed_unitCircle, inv_one, one_mul, hN, deriv_unitCircle,
    planarCurveTangent_unitCircle, inner_fin2]
  change (-Real.sin θ) * (-Real.sin θ) + Real.cos θ * Real.cos θ = 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Cumulative arclength of the unit circle equals the angle parameter: $s(\theta) = \theta$. -/
theorem curveCumArcLength_unitCircle (θ : ℝ) : curveCumArcLength (planarPolarPoint 1) θ = θ := by
  simp [curveCumArcLength_def, planarCurveSpeed_unitCircle]

/-- The perimeter of the unit circle is $2\pi$. -/
theorem curvePerimeter_unitCircle :
    curvePerimeter (planarPolarPoint 1) (2 * Real.pi) = 2 * Real.pi :=
  curveCumArcLength_unitCircle (2 * Real.pi)

lemma planarTubeMap_unitCircle (θ h : ℝ) :
    planarTubeMap (planarPolarPoint 1) θ h = planarPolarPoint (1 + h) θ := by
  rw [planarTubeMap_def, planarCurveNormal_unitCircle]
  refine ext_fin2 ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPolarPoint_zero_apply,
      planarPolarPoint_one_apply] <;> ring

lemma planarTubeMap_unitCircle_inj {R : ℝ} (hR : R ≤ 1) {θ₁ h₁ θ₂ h₂ : ℝ}
    (hh₁ : |h₁| < R) (hh₂ : |h₂| < R)
    (heq : planarTubeMap (planarPolarPoint 1) θ₁ h₁ = planarTubeMap (planarPolarPoint 1) θ₂ h₂) :
    ∃ k : ℤ, θ₁ = θ₂ + k * (2 * Real.pi) := by
  rw [planarTubeMap_unitCircle, planarTubeMap_unitCircle] at heq
  have hp₁ : 0 < 1 + h₁ := by linarith [(abs_lt.mp hh₁).1]
  have hp₂ : 0 < 1 + h₂ := by linarith [(abs_lt.mp hh₂).1]
  have hn : 1 + h₁ = 1 + h₂ := by
    have := congrArg norm heq
    rwa [norm_planarPolarPoint hp₁.le, norm_planarPolarPoint hp₂.le] at this
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hp₂.ne' (by
    simpa [planarPolarPoint_zero_apply, hn] using congrArg (fun v : E2 ↦ v 0) heq)
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hp₂.ne' (by
    simpa [planarPolarPoint_one_apply, hn] using congrArg (fun v : E2 ↦ v 1) heq)
  have hcos1 : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hcos, hsin]; nlinarith [Real.cos_sq_add_sin_sq θ₂]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ₁ - θ₂)).mp hcos1
  exact ⟨k, by linarith⟩

/-- On any open tube of radius $R \le 1$ around the unit circle, `planarCurveSignedDist` coincides
with `sphereSignedDist 1`. -/
theorem planarCurveSignedDist_unitCircle_eq_sphereSignedDist {R : ℝ} (hR : R ≤ 1) {θ h : ℝ}
    (hh : |h| < R) :
    planarCurveSignedDist (planarPolarPoint 1) R (planarTubeMap (planarPolarPoint 1) θ h) =
      sphereSignedDist 1 (planarTubeMap (planarPolarPoint 1) θ h) := by
  have hp : 0 < 1 + h := by linarith [(abs_lt.mp hh).1]
  rw [planarCurveSignedDist_planarTubeMap periodic_unitCircle deriv_unitCircle_ne_zero
      (fun _ _ _ _ hb₁ hb₂ heq ↦ planarTubeMap_unitCircle_inj hR hb₁ hb₂ heq) hh,
    sphereSignedDist_apply, planarTubeMap_unitCircle, norm_planarPolarPoint hp.le,
    add_sub_cancel_left]

/-- Pointwise equality of `planarCurveSignedDist (planarPolarPoint 1) R` and `sphereSignedDist 1`
on `planarOpenTube (planarPolarPoint 1) R` for $R \le 1$. -/
theorem planarCurveSignedDist_unitCircle_eq_sphereSignedDist_of_mem {R : ℝ} (hR : R ≤ 1) {x : E2}
    (hx : x ∈ planarOpenTube (planarPolarPoint 1) R) :
    planarCurveSignedDist (planarPolarPoint 1) R x = sphereSignedDist 1 x := by
  obtain ⟨θ, h, hh, rfl⟩ := mem_planarOpenTube_iff.mp hx
  exact planarCurveSignedDist_unitCircle_eq_sphereSignedDist hR hh

end UnitCircleWitness

end EuclideanGeometry
