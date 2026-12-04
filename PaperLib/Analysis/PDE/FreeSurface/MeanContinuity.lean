module

public import PaperLib.Analysis.PDE.FreeSurface.Kinematics
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.PlanarBiotSavart
import PaperLib.MeasureTheory.Integral.LeibnizVariableLimits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Depth Integrals, Vertical Averages, and the Mean Continuity Relation

This module develops vertical depth-integration operators for a free-surface fluid layer
`-B(r, t) ≤ z ≤ ζ(r, t)` and derives the two-dimensional vertically integrated mean continuity
equation from three-dimensional incompressibility and the kinematic boundary conditions at the
free surface and moving bed.

## Main Definitions

- `FreeSurfaceFluid.depthIntegral`: vertical integral `∫ z in (-B r t)..(ζ r t), f r z t` of a
  Banach-valued bulk field across the fluid column.
- `FreeSurfaceFluid.verticalAvg`: depth-averaged field
  `(ζ r t + B r t)⁻¹ • depthIntegral B ζ f r t`.

## Main Results

- `FreeSurfaceFluid.totalDepth_smul_verticalAvg` and `FreeSurfaceFluid.totalDepth_mul_verticalAvg`:
  recovery of the depth integral from the total depth and vertical average when `ζ + B ≠ 0`.
- `FreeSurfaceFluid.depthIntegral_const` and `FreeSurfaceFluid.verticalAvg_const`: evaluation on
  constant bulk fields.
- `FreeSurfaceFluid.hasDerivAt_depthIntegral_dir` and
  `FreeSurfaceFluid.deriv_depthIntegral_coord_2D`: Leibniz differentiation formulas for directional
  and coordinate derivatives of depth integrals.
- `FreeSurfaceFluid.mean_continuity_relation_2D_general`: vertically integrated continuity equation
  `∂_t (ζ + B) + ∂_x (∫ u dz) + ∂_y (∫ v dz) = 0` for a moving bed `z = -B(r, t)`.
- `FreeSurfaceFluid.mean_continuity_relation_2D_rigid_bottom`: specialization to a stationary bed
  (`∂_t B = 0`).
- `FreeSurfaceFluid.mean_continuity_relation_2D_div`: coordinate-free divergence form
  `∂_t (ζ + B) + ∇_r · (∫ v dz) = 0` using `TauCeti.PDE.pointwiseDiv`.
- `FreeSurfaceFluid.mean_continuity_verticalAvg_2D`: vertically averaged flux form
  `∂_t (ζ + B) + ∂_x ((ζ + B) ū) + ∂_y ((ζ + B) v̄) = 0`.
- `FreeSurfaceFluid.stretchingFlow_mean_continuity_2D`: concrete non-vacuous time-varying
  three-dimensional incompressible flow witness verifying all hypotheses and identities.

## Source correspondence

- `\label{fs-cont:def-depth-avg}`: `FreeSurfaceFluid.depthIntegral`,
  `FreeSurfaceFluid.verticalAvg`, `FreeSurfaceFluid.totalDepth_smul_verticalAvg`,
  `FreeSurfaceFluid.totalDepth_mul_verticalAvg`, `FreeSurfaceFluid.depthIntegral_const`,
  `FreeSurfaceFluid.verticalAvg_const`, `FreeSurfaceFluid.continuousLinearMap_depthIntegral`.
- `\label{fs-cont:thm-leibniz-dir}`: `FreeSurfaceFluid.hasDerivAt_depthIntegral_dir`,
  `FreeSurfaceFluid.deriv_depthIntegral_coord_2D`.
- `\label{fs-cont:thm-mean-cont-general}`: `FreeSurfaceFluid.mean_continuity_relation_2D_general`,
  `FreeSurfaceFluid.mean_continuity_relation_2D_rigid_bottom`.
- `\label{fs-cont:thm-mean-cont-div}`: `FreeSurfaceFluid.mean_continuity_relation_2D_div`,
  `FreeSurfaceFluid.mean_continuity_verticalAvg_2D`.
- `\label{fs-cont:prop-witness}`: `FreeSurfaceFluid.stretchingFlow_mean_continuity_2D`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace FreeSurfaceFluid

section DepthIntegralDefs

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vertical depth integral `∫ z in (-B r t)..(ζ r t), f r z t` of a bulk field `f` across the
fluid column from the bed `z = -B(r, t)` to the free surface `z = ζ(r, t)`. -/
noncomputable def depthIntegral (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) : F :=
  ∫ z in (-B r t)..(ζ r t), f r z t

/-- Unfolding lemma for `depthIntegral`. -/
theorem depthIntegral_def (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    depthIntegral B ζ f = fun r t ↦ ∫ z in (-B r t)..(ζ r t), f r z t := by
  rfl

/-- Pointwise evaluation formula for `depthIntegral`. -/
@[simp]
theorem depthIntegral_apply (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) :
    depthIntegral B ζ f r t = ∫ z in (-B r t)..(ζ r t), f r z t := by
  rfl

/-- Vertical average `(ζ r t + B r t)⁻¹ • ∫ z in (-B r t)..(ζ r t), f r z t` of a bulk field `f`
over the total fluid depth `ζ(r, t) + B(r, t)`. -/
noncomputable def verticalAvg (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) : F :=
  (ζ r t + B r t)⁻¹ • depthIntegral B ζ f r t

/-- Unfolding lemma for `verticalAvg`. -/
theorem verticalAvg_def (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    verticalAvg B ζ f = fun r t ↦ (ζ r t + B r t)⁻¹ • depthIntegral B ζ f r t := by
  rfl

/-- Pointwise evaluation formula for `verticalAvg`. -/
@[simp]
theorem verticalAvg_apply (B ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) :
    verticalAvg B ζ f r t = (ζ r t + B r t)⁻¹ • depthIntegral B ζ f r t := by
  rfl

/-- Multiplying the vertical average by the total depth `ζ + B` recovers the depth integral
whenever `ζ r t + B r t ≠ 0`. -/
theorem totalDepth_smul_verticalAvg {B ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hH : ζ r t + B r t ≠ 0) :
    (ζ r t + B r t) • verticalAvg B ζ f r t = depthIntegral B ζ f r t := by
  rw [verticalAvg_apply, smul_smul, mul_inv_cancel₀ hH, one_smul]

/-- Scalar version of `totalDepth_smul_verticalAvg`: multiplying the scalar vertical average by the
total depth `ζ + B` recovers the scalar depth integral whenever `ζ r t + B r t ≠ 0`. -/
theorem totalDepth_mul_verticalAvg {B ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → ℝ} {r : E} {t : ℝ}
    (hH : ζ r t + B r t ≠ 0) :
    (ζ r t + B r t) * verticalAvg B ζ f r t = depthIntegral B ζ f r t := by
  simpa only [smul_eq_mul] using totalDepth_smul_verticalAvg (f := f) hH

/-- The depth integral of a constant Banach-valued bulk field equals the total depth times the
constant. -/
theorem depthIntegral_const [CompleteSpace F] (B ζ : E → ℝ → ℝ) (c : F) (r : E) (t : ℝ) :
    depthIntegral B ζ (fun _ _ _ ↦ c) r t = (ζ r t + B r t) • c := by
  rw [depthIntegral_apply, intervalIntegral.integral_const, sub_neg_eq_add]

/-- The vertical average of a constant Banach-valued bulk field equals that constant whenever
`ζ + B ≠ 0`. -/
theorem verticalAvg_const [CompleteSpace F] {B ζ : E → ℝ → ℝ} (c : F) {r : E} {t : ℝ}
    (hH : ζ r t + B r t ≠ 0) :
    verticalAvg B ζ (fun _ _ _ ↦ c) r t = c := by
  rw [verticalAvg_apply, depthIntegral_const, smul_smul, inv_mul_cancel₀ hH, one_smul]

/-- A continuous linear map between Banach spaces commutes with `depthIntegral` for an
interval-integrable vertical slice. -/
theorem continuousLinearMap_depthIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] [CompleteSpace G] (L : F →L[ℝ] G)
    {B ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : IntervalIntegrable (fun z ↦ f r z t) volume (-B r t) (ζ r t)) :
    L (depthIntegral B ζ f r t) = depthIntegral B ζ (fun r' z t' ↦ L (f r' z t')) r t := by
  rw [depthIntegral_apply, depthIntegral_apply]
  exact (L.intervalIntegral_comp_comm hf).symm

end DepthIntegralDefs

section DirectionalDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Auxiliary lemma: the affine line `s ↦ r + s • e` has derivative `e` at every `s : ℝ`. -/
private lemma hasDerivAt_line (r e : E) (s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ r + s' • e) e s := by
  have h1 : HasDerivAt (fun s' : ℝ ↦ s' • e) e s := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const e
  simpa only [zero_add] using (hasDerivAt_const s r).fun_add h1

/-- Auxiliary lemma: variable-limits Leibniz rule at `s = 0` on a compact box
`Icc (-δ) δ ×ˢ Icc m M`, via `intervalIntegral.hasDerivAt_integral_variable_limits_of_continuousOn`.
-/
private lemma hasDerivAt_integral_variable_limits_box
    {G G' : ℝ → ℝ → F} {a b : ℝ → ℝ} {a' b' δ m M : ℝ}
    (hδ : 0 < δ)
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (ham : m < a 0) (haM : a 0 < M) (hbm : m < b 0) (hbM : b 0 < M)
    (hG : ContinuousOn (Function.uncurry G) (Icc (-δ) δ ×ˢ Icc m M))
    (hG' : ContinuousOn (Function.uncurry G') (Icc (-δ) δ ×ˢ Icc m M))
    (hdiff : ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M, HasDerivAt (G · z) (G' s z) s) :
    HasDerivAt (fun s : ℝ ↦ ∫ z in a s..b s, G s z)
      (b' • G 0 (b 0) - a' • G 0 (a 0) + ∫ z in a 0..b 0, G' 0 z) 0 :=
  intervalIntegral.hasDerivAt_integral_variable_limits_of_continuousOn hδ ha hb ham haM hbm hbM
    (by simpa only [zero_sub, zero_add] using hG)
    (by simpa only [zero_sub, zero_add] using hG')
    (by simpa only [zero_sub, zero_add] using hdiff)

/-- Directional Leibniz rule for the depth integral `s ↦ depthIntegral B ζ f (r + s • e) t` at
`s = 0` in a real normed space `E` and Banach target `F`. -/
theorem hasDerivAt_depthIntegral_dir
    {B ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r e : E} {t δ m M : ℝ}
    (hδ : 0 < δ)
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f (r + p.1 • e) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hf'_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ f r' p.2 t) (r + p.1 • e) e)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hf_diff : ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ f r' z t) (r + s • e)) :
    HasDerivAt (fun s : ℝ ↦ depthIntegral B ζ f (r + s • e) t)
      (fderiv ℝ (fun r' ↦ ζ r' t) r e • surfaceEval ζ f r t +
        fderiv ℝ (fun r' ↦ B r' t) r e • bottomEval B f r t +
        ∫ z in (-B r t)..(ζ r t), fderiv ℝ (fun r' ↦ f r' z t) r e) 0 := by
  have hγ0 : HasDerivAt (fun s' : ℝ ↦ r + s' • e) e 0 := hasDerivAt_line r e 0
  have hB0 : HasDerivAt (fun s : ℝ ↦ B (r + s • e) t) (fderiv ℝ (fun r' ↦ B r' t) r e) 0 := by
    have hBf : HasFDerivAt (fun r' ↦ B r' t) (fderiv ℝ (fun r' ↦ B r' t) r)
        (r + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hB.hasFDerivAt
    exact hBf.comp_hasDerivAt 0 hγ0
  have ha : HasDerivAt (fun s : ℝ ↦ -B (r + s • e) t) (-(fderiv ℝ (fun r' ↦ B r' t) r e)) 0 :=
    hB0.fun_neg
  have hb : HasDerivAt (fun s : ℝ ↦ ζ (r + s • e) t) (fderiv ℝ (fun r' ↦ ζ r' t) r e) 0 := by
    have hζf : HasFDerivAt (fun r' ↦ ζ r' t) (fderiv ℝ (fun r' ↦ ζ r' t) r)
        (r + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hζ.hasFDerivAt
    exact hζf.comp_hasDerivAt 0 hγ0
  have hF : ContinuousOn (Function.uncurry (fun s z ↦ f (r + s • e) z t))
      (Icc (-δ) δ ×ˢ Icc m M) := by
    have heq : Function.uncurry (fun s z ↦ f (r + s • e) z t) =
        fun p : ℝ × ℝ ↦ f (r + p.1 • e) p.2 t := by
      ext ⟨s, z⟩
      rfl
    rwa [heq]
  have hF' : ContinuousOn
      (Function.uncurry (fun s z ↦ fderiv ℝ (fun r' ↦ f r' z t) (r + s • e) e))
      (Icc (-δ) δ ×ˢ Icc m M) := by
    have heq : Function.uncurry (fun s z ↦ fderiv ℝ (fun r' ↦ f r' z t) (r + s • e) e) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ f r' p.2 t) (r + p.1 • e) e := by
      ext ⟨s, z⟩
      rfl
    rwa [heq]
  have hdiff : ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      HasDerivAt (fun s' : ℝ ↦ f (r + s' • e) z t)
        (fderiv ℝ (fun r' ↦ f r' z t) (r + s • e) e) s :=
    fun s hs z hz ↦ by
      simpa only [Function.comp_def] using
        (hf_diff s hs z hz).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line r e s)
  have hleib := hasDerivAt_integral_variable_limits_box
    (G := fun s z ↦ f (r + s • e) z t)
    (G' := fun s z ↦ fderiv ℝ (fun r' ↦ f r' z t) (r + s • e) e)
    (a := fun s : ℝ ↦ -B (r + s • e) t)
    (b := fun s : ℝ ↦ ζ (r + s • e) t)
    hδ ha hb
    (by simpa only [zero_smul, add_zero] using hBm)
    (by simpa only [zero_smul, add_zero] using hBM)
    (by simpa only [zero_smul, add_zero] using hζm)
    (by simpa only [zero_smul, add_zero] using hζM)
    hF hF' hdiff
  simpa only [depthIntegral_apply, surfaceEval_apply, bottomEval_apply,
    zero_smul, add_zero, neg_smul, sub_neg_eq_add] using hleib

/-- Scalar coordinate partial derivative of a depth integral on `EuclideanSpace ℝ (Fin 2)`. -/
theorem deriv_depthIntegral_coord_2D
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ} (i : Fin 2)
    (hδ : 0 < δ)
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hf_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ f (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hf'_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ f r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hf_diff : ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ f r' z t) (r + s • EuclideanSpace.single i 1)) :
    deriv (fun s : ℝ ↦ depthIntegral B ζ f (r + s • EuclideanSpace.single i 1) t) 0 =
      fderiv ℝ (fun r' ↦ ζ r' t) r (EuclideanSpace.single i 1) * surfaceEval ζ f r t +
        fderiv ℝ (fun r' ↦ B r' t) r (EuclideanSpace.single i 1) * bottomEval B f r t +
        ∫ z in (-B r t)..(ζ r t),
          fderiv ℝ (fun r' ↦ f r' z t) r (EuclideanSpace.single i 1) := by
  simpa only [smul_eq_mul] using
    (hasDerivAt_depthIntegral_dir (e := EuclideanSpace.single i 1)
      hδ hB hζ hBm hBM hζm hζM hf_cont hf'_cont hf_diff).deriv

end DirectionalDerivative

section MeanContinuity2D

/-- Auxiliary lemma: basis expansion of a linear functional on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma clm_apply_euclideanFinTwo (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    L u = L (EuclideanSpace.single 0 1) * u 0 + L (EuclideanSpace.single 1 1) * u 1 := by
  have hu : u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (u 0), mul_comm (u 1)]

/-- Auxiliary lemma: slice continuity on `Icc m M` for a map continuous on
`Icc (-δ) δ ×ˢ Icc m M`. -/
private lemma continuousOn_box_slice {G : Type*} [TopologicalSpace G]
    {g : ℝ → ℝ → G} {δ m M s : ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (-δ) δ ×ˢ Icc m M))
    (hs : s ∈ Icc (-δ) δ) :
    ContinuousOn (fun z ↦ g s z) (Icc m M) :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hz ↦ ⟨hs, hz⟩

/-- Auxiliary lemma: near `s = 0`, the `i`-th coordinate of the vector depth integral of `v` along
`r + s • eᵢ` agrees with the scalar depth integral of `v · · · i`. -/
private lemma eventuallyEq_depthIntegral_proj_2D
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ} (i : Fin 2)
    (hδ : 0 < δ)
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M)) :
    (fun s : ℝ ↦ depthIntegral B ζ v (r + s • EuclideanSpace.single i 1) t i) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' i)
        (r + s • EuclideanSpace.single i 1) t) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ r + s • EuclideanSpace.single i 1
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hB_ev : ∀ᶠ s in 𝓝 (0 : ℝ), -B (γ s) t ∈ Icc m M := by
    have h0 : ContinuousAt (fun r' ↦ -B r' t) (γ 0) := by
      simpa only [γ, zero_smul, add_zero] using hB.continuousAt.fun_neg
    have hcont : ContinuousAt (fun s : ℝ ↦ -B (γ s) t) 0 :=
      h0.comp (hγ_cont.continuousAt (x := (0 : ℝ)))
    have hmem : Icc m M ∈ 𝓝 (-B (γ 0) t) := by
      simpa only [γ, zero_smul, add_zero] using Icc_mem_nhds hBm hBM
    exact hcont.eventually hmem
  have hζ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ζ (γ s) t ∈ Icc m M := by
    have h0 : ContinuousAt (fun r' ↦ ζ r' t) (γ 0) := by
      simpa only [γ, zero_smul, add_zero] using hζ.continuousAt
    have hcont : ContinuousAt (fun s : ℝ ↦ ζ (γ s) t) 0 :=
      h0.comp (hγ_cont.continuousAt (x := (0 : ℝ)))
    have hmem : Icc m M ∈ 𝓝 (ζ (γ 0) t) := by
      simpa only [γ, zero_smul, add_zero] using Icc_mem_nhds hζm hζM
    exact hcont.eventually hmem
  have hs_ev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (-δ) δ :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hs_ev, hB_ev, hζ_ev] with s hs hBs hζs
  have hslice : ContinuousOn (fun z ↦ v (γ s) z t) (Icc m M) :=
    continuousOn_box_slice (g := fun s' z ↦ v (γ s') z t) hv_cont hs
  have hint : IntervalIntegrable (fun z ↦ v (γ s) z t) volume (-B (γ s) t) (ζ (γ s) t) :=
    (hslice.mono (uIcc_subset_Icc hBs hζs)).intervalIntegrable
  exact continuousLinearMap_depthIntegral (EuclideanSpace.proj (𝕜 := ℝ) i) hint

/-- Auxiliary lemma: directional derivative of the `i`-th component depth integral of a vector
velocity field `v` along `eᵢ`. -/
private lemma deriv_depthIntegral_vec_coord_2D
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ} (i : Fin 2)
    (hδ : 0 < δ)
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv'_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv_diff : ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1)) :
    deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' i)
        (r + s • EuclideanSpace.single i 1) t) 0 =
      fderiv ℝ (fun r' ↦ ζ r' t) r (EuclideanSpace.single i 1) * surfaceEval ζ v r t i +
        fderiv ℝ (fun r' ↦ B r' t) r (EuclideanSpace.single i 1) * bottomEval B v r t i +
        ∫ z in (-B r t)..(ζ r t),
          fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1) i := by
  have hvec := hasDerivAt_depthIntegral_dir (e := EuclideanSpace.single i 1)
    hδ hB hζ hBm hBM hζm hζM hv_cont hv'_cont hv_diff
  let pi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hproj := pi.hasFDerivAt.comp_hasDerivAt 0 hvec
  have heq := eventuallyEq_depthIntegral_proj_2D i hδ hB hζ hBm hBM hζm hζM hv_cont
  have hderiv :
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' i)
          (r + s • EuclideanSpace.single i 1) t) 0 =
        pi (fderiv ℝ (fun r' ↦ ζ r' t) r (EuclideanSpace.single i 1) • surfaceEval ζ v r t +
          fderiv ℝ (fun r' ↦ B r' t) r (EuclideanSpace.single i 1) • bottomEval B v r t +
          ∫ z in (-B r t)..(ζ r t),
            fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1)) := by
    rw [← heq.deriv_eq]
    exact hproj.deriv
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hslice' : ContinuousOn
      (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1)) (Icc m M) := by
    simpa only [zero_smul, add_zero] using
      continuousOn_box_slice
        (g := fun s z ↦ fderiv ℝ (fun r' ↦ v r' z t)
          (r + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        hv'_cont h0_mem
  have hint' : IntervalIntegrable
      (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1))
      volume (-B r t) (ζ r t) :=
    (hslice'.mono (uIcc_subset_Icc ⟨hBm.le, hBM.le⟩ ⟨hζm.le, hζM.le⟩)).intervalIntegrable
  rw [hderiv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← pi.intervalIntegral_comp_comm hint']
  rfl

/-- Vertically integrated two-dimensional mean continuity relation for a free-surface
incompressible fluid over a moving bed `z = -B(r, t)`. -/
theorem mean_continuity_relation_2D_general
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ}
    (hδ : 0 < δ)
    (hB_space : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ_space : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv'_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv_diff : ∀ i : Fin 2, ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1))
    (hw_diff : ∀ z ∈ uIcc (-B r t) (ζ r t), DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hdiv : ∀ z ∈ uIcc (-B r t) (ζ r t),
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0)
    (hbc_top : KinematicSurfaceBC ζ v w r t)
    (hbc_bot : KinematicBottomBC B v w r t) :
    timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t +
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 0)
        (r + s • EuclideanSpace.single 0 1) t) 0 +
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 1)
        (r + s • EuclideanSpace.single 1 1) t) 0 = 0 := by
  have hd0 := deriv_depthIntegral_vec_coord_2D (0 : Fin 2) hδ hB_space hζ_space
    hBm hBM hζm hζM (hv_cont 0) (hv'_cont 0) (hv_diff 0)
  have hd1 := deriv_depthIntegral_vec_coord_2D (1 : Fin 2) hδ hB_space hζ_space
    hBm hBM hζm hζM (hv_cont 1) (hv'_cont 1) (hv_diff 1)
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have huIcc_sub : uIcc (-B r t) (ζ r t) ⊆ Icc m M :=
    uIcc_subset_Icc ⟨hBm.le, hBM.le⟩ ⟨hζm.le, hζM.le⟩
  have hcont_i : ∀ i : Fin 2, ContinuousOn
      (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1) i)
      (uIcc (-B r t) (ζ r t)) := fun i ↦ by
    have hslice : ContinuousOn
        (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single i 1)) (Icc m M) := by
      simpa only [zero_smul, add_zero] using
        continuousOn_box_slice
          (g := fun s z ↦ fderiv ℝ (fun r' ↦ v r' z t)
            (r + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
          (hv'_cont i) h0_mem
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hslice).mono huIcc_sub
  have hint0 : IntervalIntegrable
      (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 0 1) 0)
      volume (-B r t) (ζ r t) := (hcont_i 0).intervalIntegrable
  have hint1 : IntervalIntegrable
      (fun z ↦ fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 1 1) 1)
      volume (-B r t) (ζ r t) := (hcont_i 1).intervalIntegrable
  have hdiv_cont : ContinuousOn
      (fun z ↦ TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r) (uIcc (-B r t) (ζ r t)) := by
    have hsum := (hcont_i 0).add (hcont_i 1)
    exact hsum.congr fun z _ ↦ TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq (fun r' ↦ v r' z t) r
  have hw_cont : ContinuousOn (fun z ↦ vertDeriv3D w r z t) (uIcc (-B r t) (ζ r t)) := by
    refine hdiv_cont.fun_neg.congr fun z hz ↦ ?_
    linarith [hdiv z hz]
  have hftc : ∫ z in (-B r t)..(ζ r t), vertDeriv3D w r z t =
      surfaceEval ζ w r t - bottomEval B w r t := by
    simpa only [surfaceEval_apply, bottomEval_apply] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z ↦ w r z t) (f' := fun z ↦ vertDeriv3D w r z t)
        (fun z hz ↦ by rw [vertDeriv3D_apply]; exact (hw_diff z hz).hasDerivAt)
        hw_cont.intervalIntegrable
  have hint_sum :
      (∫ z in (-B r t)..(ζ r t),
          fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 0 1) 0) +
        (∫ z in (-B r t)..(ζ r t),
          fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 1 1) 1) =
        bottomEval B w r t - surfaceEval ζ w r t := by
    rw [← intervalIntegral.integral_add hint0 hint1]
    have hcongr :
        (∫ z in (-B r t)..(ζ r t),
          (fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 0 1) 0 +
            fderiv ℝ (fun r' ↦ v r' z t) r (EuclideanSpace.single 1 1) 1)) =
          ∫ z in (-B r t)..(ζ r t), (-vertDeriv3D w r z t) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      have hpw := TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq (fun r' ↦ v r' z t) r
      linarith [hdiv z hz, hpw]
    rw [hcongr, intervalIntegral.integral_neg, hftc]
    ring
  have htop_eq : surfaceEval ζ w r t =
      timeDeriv2D ζ r t + horizFDeriv2D ζ r t (surfaceEval ζ v r t) := by
    simpa only [kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply] using hbc_top
  have hbot_eq : bottomEval B w r t =
      -(timeDeriv2D B r t + horizFDeriv2D B r t (bottomEval B v r t)) := by
    simpa only [kinematicBottomBC_iff, surfaceMaterialDeriv_apply] using hbc_bot
  have hζ_lin : horizFDeriv2D ζ r t (surfaceEval ζ v r t) =
      fderiv ℝ (fun r' ↦ ζ r' t) r (EuclideanSpace.single 0 1) * surfaceEval ζ v r t 0 +
        fderiv ℝ (fun r' ↦ ζ r' t) r (EuclideanSpace.single 1 1) * surfaceEval ζ v r t 1 := by
    simpa only [horizFDeriv2D_apply] using
      clm_apply_euclideanFinTwo (fderiv ℝ (fun r' ↦ ζ r' t) r) (surfaceEval ζ v r t)
  have hB_lin : horizFDeriv2D B r t (bottomEval B v r t) =
      fderiv ℝ (fun r' ↦ B r' t) r (EuclideanSpace.single 0 1) * bottomEval B v r t 0 +
        fderiv ℝ (fun r' ↦ B r' t) r (EuclideanSpace.single 1 1) * bottomEval B v r t 1 := by
    simpa only [horizFDeriv2D_apply] using
      clm_apply_euclideanFinTwo (fderiv ℝ (fun r' ↦ B r' t) r) (bottomEval B v r t)
  have htime : timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t =
      timeDeriv2D ζ r t + timeDeriv2D B r t := by
    simpa only [timeDeriv2D_apply] using (hζ_time.hasDerivAt.fun_add hB_time.hasDerivAt).deriv
  linarith [hd0, hd1, hint_sum, htop_eq, hbot_eq, hζ_lin, hB_lin, htime]

/-- Vertically integrated two-dimensional mean continuity relation over a stationary (rigid)
bottom where `∂_t B(r, t) = 0`. -/
theorem mean_continuity_relation_2D_rigid_bottom
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ}
    (hδ : 0 < δ)
    (hB_space : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ_space : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hB_rigid : timeDeriv2D B r t = 0)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv'_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv_diff : ∀ i : Fin 2, ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1))
    (hw_diff : ∀ z ∈ uIcc (-B r t) (ζ r t), DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hdiv : ∀ z ∈ uIcc (-B r t) (ζ r t),
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0)
    (hbc_top : KinematicSurfaceBC ζ v w r t)
    (hbc_bot : KinematicBottomBC B v w r t) :
    timeDeriv2D ζ r t +
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 0)
        (r + s • EuclideanSpace.single 0 1) t) 0 +
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 1)
        (r + s • EuclideanSpace.single 1 1) t) 0 = 0 := by
  have hgen := mean_continuity_relation_2D_general hδ hB_space hζ_space hB_time hζ_time
    hBm hBM hζm hζM hv_cont hv'_cont hv_diff hw_diff hdiv hbc_top hbc_bot
  have htime : timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t = timeDeriv2D ζ r t := by
    have hsum : timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t =
        timeDeriv2D ζ r t + timeDeriv2D B r t := by
      simpa only [timeDeriv2D_apply] using (hζ_time.hasDerivAt.fun_add hB_time.hasDerivAt).deriv
    rw [hsum, hB_rigid, add_zero]
  rwa [htime] at hgen

/-- Coordinate-free divergence form of the two-dimensional mean continuity relation using
`TauCeti.PDE.pointwiseDiv`, assuming the depth-integrated transport vector field is Fréchet
differentiable at `r`. -/
theorem mean_continuity_relation_2D_div
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ}
    (hδ : 0 < δ)
    (hB_space : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ_space : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv'_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv_diff : ∀ i : Fin 2, ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1))
    (hw_diff : ∀ z ∈ uIcc (-B r t) (ζ r t), DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hdiv : ∀ z ∈ uIcc (-B r t) (ζ r t),
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0)
    (hbc_top : KinematicSurfaceBC ζ v w r t)
    (hbc_bot : KinematicBottomBC B v w r t)
    (hQ_diff : DifferentiableAt ℝ (fun r' ↦ depthIntegral B ζ v r' t) r) :
    timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t +
      TauCeti.PDE.pointwiseDiv (fun r' ↦ depthIntegral B ζ v r' t) r = 0 := by
  have hgen := mean_continuity_relation_2D_general hδ hB_space hζ_space hB_time hζ_time
    hBm hBM hζm hζM hv_cont hv'_cont hv_diff hw_diff hdiv hbc_top hbc_bot
  have hcoord : ∀ i : Fin 2,
      deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' i)
          (r + s • EuclideanSpace.single i 1) t) 0 =
        fderiv ℝ (fun r' ↦ depthIntegral B ζ v r' t) r (EuclideanSpace.single i 1) i := by
    intro i
    have heq := eventuallyEq_depthIntegral_proj_2D i hδ hB_space hζ_space
      hBm hBM hζm hζM (hv_cont i)
    have hline : HasDerivAt
        (fun s' : ℝ ↦ r + s' • EuclideanSpace.single (i : Fin 2) (1 : ℝ))
        (EuclideanSpace.single i 1) 0 :=
      hasDerivAt_line r (EuclideanSpace.single i 1) 0
    have hQf : HasFDerivAt (fun r' ↦ depthIntegral B ζ v r' t)
        (fderiv ℝ (fun r' ↦ depthIntegral B ζ v r' t) r)
        (r + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa only [zero_smul, add_zero] using hQ_diff.hasFDerivAt
    have hQ_dir : HasDerivAt
        (fun s : ℝ ↦ depthIntegral B ζ v (r + s • EuclideanSpace.single i 1) t)
        (fderiv ℝ (fun r' ↦ depthIntegral B ζ v r' t) r (EuclideanSpace.single i 1)) 0 := by
      simpa only [Function.comp_def] using hQf.comp_hasDerivAt 0 hline
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hQ_dir
    rw [← heq.deriv_eq]
    exact hproj.deriv
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← hcoord 0, ← hcoord 1]
  linarith

/-- Vertically averaged flux form of the two-dimensional mean continuity relation when the total
depth `ζ(r, t) + B(r, t)` is nonzero. -/
theorem mean_continuity_verticalAvg_2D
    {B ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} {t δ m M : ℝ}
    (hδ : 0 < δ)
    (hB_space : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hζ_space : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hH : ζ r t + B r t ≠ 0)
    (hBm : m < -B r t) (hBM : -B r t < M)
    (hζm : m < ζ r t) (hζM : ζ r t < M)
    (hv_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv'_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-δ) δ ×ˢ Icc m M))
    (hv_diff : ∀ i : Fin 2, ∀ s ∈ Ioo (-δ) δ, ∀ z ∈ Icc m M,
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1))
    (hw_diff : ∀ z ∈ uIcc (-B r t) (ζ r t), DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hdiv : ∀ z ∈ uIcc (-B r t) (ζ r t),
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0)
    (hbc_top : KinematicSurfaceBC ζ v w r t)
    (hbc_bot : KinematicBottomBC B v w r t) :
    timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t +
      deriv (fun s : ℝ ↦
        (ζ (r + s • EuclideanSpace.single 0 1) t + B (r + s • EuclideanSpace.single 0 1) t) *
          verticalAvg B ζ (fun r' z t' ↦ v r' z t' 0)
            (r + s • EuclideanSpace.single 0 1) t) 0 +
      deriv (fun s : ℝ ↦
        (ζ (r + s • EuclideanSpace.single 1 1) t + B (r + s • EuclideanSpace.single 1 1) t) *
          verticalAvg B ζ (fun r' z t' ↦ v r' z t' 1)
            (r + s • EuclideanSpace.single 1 1) t) 0 = 0 := by
  have hgen := mean_continuity_relation_2D_general hδ hB_space hζ_space hB_time hζ_time
    hBm hBM hζm hζM hv_cont hv'_cont hv_diff hw_diff hdiv hbc_top hbc_bot
  have hcoord : ∀ i : Fin 2,
      deriv (fun s : ℝ ↦
          (ζ (r + s • EuclideanSpace.single i 1) t + B (r + s • EuclideanSpace.single i 1) t) *
            verticalAvg B ζ (fun r' z t' ↦ v r' z t' i)
              (r + s • EuclideanSpace.single i 1) t) 0 =
        deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' i)
          (r + s • EuclideanSpace.single i 1) t) 0 := by
    intro i
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ r + s • EuclideanSpace.single i 1
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : ContinuousAt (fun r' ↦ ζ r' t + B r' t) (γ 0) := by
      simpa only [γ, zero_smul, add_zero] using hζ_space.continuousAt.fun_add hB_space.continuousAt
    have hH_cont : ContinuousAt (fun s : ℝ ↦ ζ (γ s) t + B (γ s) t) 0 :=
      h0.comp (hγ_cont.continuousAt (x := (0 : ℝ)))
    have hH_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ζ (γ s) t + B (γ s) t ≠ 0 :=
      hH_cont.eventually_ne (by simpa only [γ, zero_smul, add_zero] using hH)
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hH_ev] with s hs
    exact totalDepth_mul_verticalAvg hs
  rw [hcoord 0, hcoord 1]
  exact hgen

end MeanContinuity2D

section NonVacuityWitness

/-- Concrete non-vacuous three-dimensional incompressible free-surface flow witness: the horizontal
linear stretching velocity `v(r, z, t) = (r₀, 0)` and vertical compression `w(r, z, t) = -(z + 1)`
over the flat rigid bed `B(r, t) = 1` with exponentially thinning free surface
`ζ(r, t) = 2 exp(-t) - 1` satisfies positive total depth, nonzero free-surface evolution,
three-dimensional incompressibility, both kinematic boundary conditions, and the rigid-bottom,
divergence, and vertically averaged mean continuity relations at every `(r, t)`. -/
theorem stretchingFlow_mean_continuity_2D (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let B : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
    let ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ t' ↦ 2 * Real.exp (-t') - 1
    let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun r' _ _ ↦ r' 0 • EuclideanSpace.single 0 1
    let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ z _ ↦ -(z + 1)
    0 < ζ r t + B r t ∧
      timeDeriv2D ζ r t ≠ 0 ∧
      (∀ z, TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0) ∧
      KinematicSurfaceBC ζ v w r t ∧
      KinematicBottomBC B v w r t ∧
      timeDeriv2D ζ r t +
        deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 0)
          (r + s • EuclideanSpace.single 0 1) t) 0 +
        deriv (fun s : ℝ ↦ depthIntegral B ζ (fun r' z t' ↦ v r' z t' 1)
          (r + s • EuclideanSpace.single 1 1) t) 0 = 0 ∧
      timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t +
        TauCeti.PDE.pointwiseDiv (fun r' ↦ depthIntegral B ζ v r' t) r = 0 ∧
      timeDeriv2D (fun r' t' ↦ ζ r' t' + B r' t') r t +
        deriv (fun s : ℝ ↦
          (ζ (r + s • EuclideanSpace.single 0 1) t + B (r + s • EuclideanSpace.single 0 1) t) *
            verticalAvg B ζ (fun r' z t' ↦ v r' z t' 0)
              (r + s • EuclideanSpace.single 0 1) t) 0 +
        deriv (fun s : ℝ ↦
          (ζ (r + s • EuclideanSpace.single 1 1) t + B (r + s • EuclideanSpace.single 1 1) t) *
            verticalAvg B ζ (fun r' z t' ↦ v r' z t' 1)
              (r + s • EuclideanSpace.single 1 1) t) 0 = 0 := by
  dsimp only
  let B : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 1
  let ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ t' ↦ 2 * Real.exp (-t') - 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1)
  let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r' _ _ ↦ r' 0 • EuclideanSpace.single 0 1
  let w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ z _ ↦ -(z + 1)
  have hv_eq : ∀ z t', (fun r' ↦ v r' z t') = fun r' ↦ L r' := fun _ _ ↦ rfl
  have hH_pos : 0 < ζ r t + B r t := by
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    dsimp only [B, ζ]
    linarith
  have hζ_hasDeriv : HasDerivAt (fun t' ↦ ζ r t') (-2 * Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ Real.exp (-t')) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun t' : ℝ ↦ 2 * Real.exp (-t') - 1) (2 * (-Real.exp (-t))) t :=
      (h1.const_mul 2).sub_const 1
    have hval : (2 : ℝ) * -Real.exp (-t) = -2 * Real.exp (-t) := by ring
    rwa [hval] at h2
  have hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t := hζ_hasDeriv.differentiableAt
  have hζ_tderiv : timeDeriv2D ζ r t = -2 * Real.exp (-t) := by
    simpa only [timeDeriv2D_apply] using hζ_hasDeriv.deriv
  have hζ_tderiv_ne : timeDeriv2D ζ r t ≠ 0 := by
    rw [hζ_tderiv]
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    linarith
  have hB_space : DifferentiableAt ℝ (fun r' ↦ B r' t) r := differentiableAt_const 1
  have hζ_space : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r := differentiableAt_const _
  have hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t := differentiableAt_const 1
  have hB_rigid : timeDeriv2D B r t = 0 := by
    simp [B, timeDeriv2D_apply]
  have hv_fderiv : ∀ r₀ z, fderiv ℝ (fun r' ↦ v r' z t) r₀ = L := fun r₀ z ↦ by
    rw [hv_eq z t]
    exact L.fderiv
  have hw_hasDeriv : ∀ z, HasDerivAt (fun z' ↦ w r z' t) (-1) z := fun z ↦ by
    simpa only [w] using ((hasDerivAt_id' z).add_const (1 : ℝ)).fun_neg
  have hw_diff : ∀ z ∈ uIcc (-B r t) (ζ r t), DifferentiableAt ℝ (fun z' ↦ w r z' t) z :=
    fun z _ ↦ (hw_hasDeriv z).differentiableAt
  have hdiv_all : ∀ z,
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t = 0 := by
    intro z
    rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, hv_fderiv r z, vertDeriv3D_apply,
      (hw_hasDeriv z).deriv]
    have hL0 : L (EuclideanSpace.single 0 1) 0 = 1 := by simp [L]
    have hL1 : L (EuclideanSpace.single 1 1) 1 = 0 := by simp [L]
    rw [hL0, hL1]
    ring
  have hbc_top : KinematicSurfaceBC ζ v w r t := by
    rw [kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply, surfaceEval_apply, horizFDeriv2D_apply,
      hζ_tderiv]
    have hfζ : fderiv ℝ (fun r' ↦ ζ r' t) r = 0 := fderiv_const_apply (ζ r t)
    rw [hfζ, zero_apply, add_zero]
    dsimp only [ζ, w]
    ring
  have hbc_bot : KinematicBottomBC B v w r t := by
    rw [kinematicBottomBC_iff, surfaceMaterialDeriv_apply, bottomEval_apply, horizFDeriv2D_apply,
      hB_rigid]
    have hfB : fderiv ℝ (fun r' ↦ B r' t) r = 0 := fderiv_const_apply (1 : ℝ)
    rw [hfB, zero_apply]
    dsimp only [B, w]
    ring
  have hBm : (-2 : ℝ) < -B r t := by
    dsimp only [B]
    norm_num
  have hBM : -B r t < 2 * Real.exp (-t) := by
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    dsimp only [B]
    linarith
  have hζm : (-2 : ℝ) < ζ r t := by
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    dsimp only [ζ]
    linarith
  have hζM : ζ r t < 2 * Real.exp (-t) := by
    dsimp only [ζ]
    linarith
  have hv_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ v (r + p.1 • EuclideanSpace.single i 1) p.2 t)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-2) (2 * Real.exp (-t))) := fun i ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ L (r + p.1 • EuclideanSpace.single i 1)) :=
      L.continuous.comp (continuous_const.add (continuous_fst.smul continuous_const))
    exact hcont.continuousOn
  have hv'_cont : ∀ i : Fin 2, ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-2) (2 * Real.exp (-t))) := fun i ↦ by
    have hconst : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r' ↦ v r' p.2 t)
        (r + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        fun _ ↦ L (EuclideanSpace.single i 1) := by
      ext p j
      rw [hv_fderiv (r + p.1 • EuclideanSpace.single i 1) p.2]
    rw [hconst]
    exact continuous_const.continuousOn
  have hv_diff : ∀ i : Fin 2, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Icc (-2 : ℝ) (2 * Real.exp (-t)),
      DifferentiableAt ℝ (fun r' ↦ v r' z t) (r + s • EuclideanSpace.single i 1) :=
    fun _ _ _ _ _ ↦ L.differentiableAt
  have hQ_diff : DifferentiableAt ℝ (fun r' ↦ depthIntegral B ζ v r' t) r := by
    have hQ_eq : (fun r' ↦ depthIntegral B ζ v r' t) =
        fun r' ↦ (2 * Real.exp (-t)) • L r' := by
      ext r'
      rw [depthIntegral_apply, intervalIntegral.integral_const]
      have hsub : ζ r' t - -B r' t = 2 * Real.exp (-t) := by
        dsimp only [B, ζ]
        ring
      rw [hsub]
      rfl
    rw [hQ_eq]
    exact ((2 * Real.exp (-t)) • L).differentiableAt
  refine ⟨hH_pos, hζ_tderiv_ne, hdiv_all, hbc_top, hbc_bot, ?_, ?_, ?_⟩
  · exact mean_continuity_relation_2D_rigid_bottom (δ := 1) (m := -2) (M := 2 * Real.exp (-t))
      zero_lt_one hB_space hζ_space hB_time hζ_time hB_rigid hBm hBM hζm hζM
      hv_cont hv'_cont hv_diff hw_diff (fun z _ ↦ hdiv_all z) hbc_top hbc_bot
  · exact mean_continuity_relation_2D_div (δ := 1) (m := -2) (M := 2 * Real.exp (-t))
      zero_lt_one hB_space hζ_space hB_time hζ_time hBm hBM hζm hζM
      hv_cont hv'_cont hv_diff hw_diff (fun z _ ↦ hdiv_all z) hbc_top hbc_bot hQ_diff
  · exact mean_continuity_verticalAvg_2D (δ := 1) (m := -2) (M := 2 * Real.exp (-t))
      zero_lt_one hB_space hζ_space hB_time hζ_time hH_pos.ne' hBm hBM hζm hζM
      hv_cont hv'_cont hv_diff hw_diff (fun z _ ↦ hdiv_all z) hbc_top hbc_bot

end NonVacuityWitness

end FreeSurfaceFluid

end
