module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution

/-!
# Backward Heat Test Functions and Cutoff Integration-by-Parts Identities

Constructs the spatial and temporal `ContDiffBump` cutoffs, the matrix-vector product
`velGradMul`, the localized velocity `cutoffVel`, slice integration-by-parts identities for the
viscous and pressure terms, and the jointly $C^\infty$ backward heat kernel test function
$\Phi_\varepsilon(x, s) = \rho_\varepsilon(s) (K_{t-s} \star \varphi)(x)$ satisfying
$\partial_s \Phi_\varepsilon + \Delta_x \Phi_\varepsilon = -b_\varepsilon(s)(K_{t-s}\star\varphi)$.

## Main declarations
* `IncompressibleNavierStokes.spatialCutoffBump`
* `IncompressibleNavierStokes.timeCutoffBump`
* `IncompressibleNavierStokes.velGradMul`
* `IncompressibleNavierStokes.cutoffVel`
* `IncompressibleNavierStokes.integral_velGradPairing_cutoff_eq`
* `IncompressibleNavierStokes.integral_pressure_mul_spatialDiv_eq`
* `IncompressibleNavierStokes.timeBump`
* `IncompressibleNavierStokes.timeBumpNormed`
* `IncompressibleNavierStokes.timeCutoff`
* `IncompressibleNavierStokes.backHeatTest`
* `IncompressibleNavierStokes.contDiff_backHeatTest`
* `IncompressibleNavierStokes.timeDeriv_add_laplacian_backHeatTest`
* `IncompressibleNavierStokes.cutoffBackHeatTest`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient Laplacian RealInnerProductSpace Topology

/-! ### Spatial and temporal cutoff bumps -/

/-- Spatial smooth bump equal to `1` on `closedBall 0 a` and supported in `ball 0 (5 * a / 4)`. -/
def spatialCutoffBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : Vec3) where
  rIn := a
  rOut := 5 * a / 4
  rIn_pos := ha
  rIn_lt_rOut := by linarith

lemma spatialCutoffBump_eq_one {a : ℝ} (ha : 0 < a) {x : Vec3}
    (hx : x ∈ closedBall (0 : Vec3) a) : spatialCutoffBump a ha x = 1 :=
  (spatialCutoffBump a ha).one_of_mem_closedBall hx

lemma tsupport_spatialCutoffBump_subset {a : ℝ} (ha : 0 < a) :
    tsupport (spatialCutoffBump a ha : Vec3 → ℝ) ⊆ unitBall (3 * a / 2) := by
  rw [(spatialCutoffBump a ha).tsupport_eq, unitBall_def, euclidBall_def]
  exact closedBall_subset_ball (by dsimp [spatialCutoffBump]; linarith)

lemma spatialCutoffBump_eq_zero_of_notMem {a : ℝ} (ha : 0 < a) {x : Vec3}
    (hx : x ∉ unitBall (3 * a / 2)) : spatialCutoffBump a ha x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_spatialCutoffBump_subset ha h)

lemma spatialCutoffBump_mem_Icc {a : ℝ} (ha : 0 < a) (x : Vec3) :
    0 ≤ spatialCutoffBump a ha x ∧ spatialCutoffBump a ha x ≤ 1 :=
  ⟨(spatialCutoffBump a ha).nonneg, (spatialCutoffBump a ha).le_one⟩

/-- Temporal smooth bump equal to `1` on `[-5a²/4, 5a²/4]` and supported in
`(-7a²/4, 7a²/4)`. -/
def timeCutoffBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℝ) where
  rIn := 5 * a ^ 2 / 4
  rOut := 7 * a ^ 2 / 4
  rIn_pos := by positivity
  rIn_lt_rOut := by nlinarith [sq_pos_of_pos ha]

lemma timeCutoffBump_eq_one {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : s ∈ Icc (-(5 * a ^ 2 / 4)) (5 * a ^ 2 / 4)) : timeCutoffBump a ha s = 1 := by
  apply (timeCutoffBump a ha).one_of_mem_closedBall
  simpa [timeCutoffBump, Real.closedBall_eq_Icc] using hs

lemma tsupport_timeCutoffBump_subset {a : ℝ} (ha : 0 < a) :
    tsupport (timeCutoffBump a ha : ℝ → ℝ) ⊆ Icc (-(7 * a ^ 2 / 4)) (7 * a ^ 2 / 4) := by
  rw [(timeCutoffBump a ha).tsupport_eq]
  simp [timeCutoffBump, Real.closedBall_eq_Icc]

lemma timeCutoffBump_eq_zero_of_le {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : s ≤ -(7 * a ^ 2 / 4)) : timeCutoffBump a ha s = 0 := by
  apply (timeCutoffBump a ha).zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith [sq_pos_of_pos ha])]
  dsimp [timeCutoffBump]; linarith

lemma timeCutoffBump_mem_Icc {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 ≤ timeCutoffBump a ha s ∧ timeCutoffBump a ha s ≤ 1 :=
  ⟨(timeCutoffBump a ha).nonneg, (timeCutoffBump a ha).le_one⟩

/-! ### Matrix-vector product `velGradMul` and localized velocity `cutoffVel` -/

/-- Matrix-vector product $(G v)_i = \sum_{j=0}^2 G_{i,j} v_j$ of a velocity gradient and vector. -/
def velGradMul (G : VelGrad3) (v : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, G i j * v j

@[simp, grind =] lemma velGradMul_apply (G : VelGrad3) (v : Vec3) (i : Fin 3) :
    velGradMul G v i = ∑ j : Fin 3, G i j * v j := rfl

/-- Pointwise Cauchy–Schwarz bound $\|G v\| \le \|v\| \, \|G\|_{\mathrm{HS}}$. -/
theorem norm_velGradMul_le (G : VelGrad3) (v : Vec3) :
    ‖velGradMul G v‖ ≤ ‖v‖ * Real.sqrt (velGradNormSq G) := by
  have hsq : ‖velGradMul G v‖ ^ 2 ≤ (‖v‖ * Real.sqrt (velGradNormSq G)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (velGradNormSq_nonneg _),
      EuclideanSpace.norm_sq_eq, velGradNormSq_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [velGradMul_apply, Real.norm_eq_abs, sq_abs]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ v j) (fun j ↦ G i j)
    simpa only [mul_comm] using h
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Localized velocity $w(x, s) = \eta(s) \chi(x) u(x, s)$ supported in
$B_{3a/2} \times (-2a^2, \infty)$. -/
def cutoffVel (a : ℝ) (ha : 0 < a) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • u z

lemma cutoffVel_def (a : ℝ) (ha : 0 < a) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    cutoffVel a ha u z =
      (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • u z := rfl

lemma cutoffVel_eq_of_mem {a : ℝ} (ha : 0 < a) (u : Spacetime3 → Vec3) {x : Vec3} {t : ℝ}
    (hx : x ∈ unitBall a) (ht : t ∈ Icc (-(a ^ 2)) 0) :
    cutoffVel a ha u (x, t) = u (x, t) := by
  have hχ : spatialCutoffBump a ha x = 1 :=
    spatialCutoffBump_eq_one ha
      (ball_subset_closedBall (by simpa [unitBall_def, euclidBall_def] using hx))
  have hη : timeCutoffBump a ha t = 1 :=
    timeCutoffBump_eq_one ha ⟨by linarith [ht.1, sq_pos_of_pos ha],
      by linarith [ht.2, sq_pos_of_pos ha]⟩
  simp [cutoffVel, hχ, hη]

lemma cutoffVel_eq_zero_of_notMem_ball {a : ℝ} (ha : 0 < a) (u : Spacetime3 → Vec3) {x : Vec3}
    {t : ℝ} (hx : x ∉ unitBall (3 * a / 2)) :
    cutoffVel a ha u (x, t) = 0 := by
  simp [cutoffVel, spatialCutoffBump_eq_zero_of_notMem ha hx]

lemma cutoffVel_eq_zero_of_le_time {a : ℝ} (ha : 0 < a) (u : Spacetime3 → Vec3) {x : Vec3}
    {t : ℝ} (ht : t ≤ -(7 * a ^ 2 / 4)) :
    cutoffVel a ha u (x, t) = 0 := by
  simp [cutoffVel, timeCutoffBump_eq_zero_of_le ha ht]

/-! ### Elementary calculus helpers for coordinates, gradients, and Laplacians -/

lemma gradient_apply_eq_fderiv (f : Vec3 → ℝ) (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

lemma gradient_mul_apply {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    ∇ (fun y ↦ f y * g y) x j = ∇ f x j * g x + f x * ∇ g x j := by
  simp only [gradient_apply_eq_fderiv]
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) x) (single j 1) = _
  rw [h]
  simp [mul_comm, add_comm]

lemma essLap_v3_apply {f : Vec3 → Vec3} (hf : ContDiff ℝ 2 f) (x : Vec3) (i : Fin 3) :
    (Δ f x) i = Δ (fun y ↦ f y i) x := by
  exact ((hf.contDiffAt (x := x)).laplacian_CLM_comp_left (l := (proj i : Vec3 →L[ℝ] ℝ))).symm

lemma laplacian_eq_sum_grad_grad {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    Δ f x = ∑ j : Fin 3, ∇ (fun y ↦ ∇ f y j) x j := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)).differentiableOn one_ne_zero
      x (mem_univ x)).differentiableAt (IsOpen.mem_nhds isOpen_univ (mem_univ x))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hD]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv]

lemma laplacian_const_smul (c : ℝ) {f : Vec3 → Vec3} (hf : ContDiff ℝ 2 f) (x : Vec3) :
    Δ (fun y ↦ c • f y) x = c • Δ f x :=
  InnerProductSpace.laplacian_smul c (hf.contDiffAt (x := x))

lemma tsupport_gradient_subset (f : Vec3 → ℝ) : tsupport (∇ f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
    (isClosed_tsupport f)

lemma tsupport_gradient_coord_subset (f : Vec3 → ℝ) (j : Fin 3) :
    tsupport (fun x ↦ ∇ f x j) ⊆ tsupport f :=
  (tsupport_comp_subset (f := ∇ f) (g := fun v : Vec3 ↦ v j) rfl).trans
    (tsupport_gradient_subset f)

lemma hasCompactSupport_gradient_coord {f : Vec3 → ℝ} (hf : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (fun x ↦ ∇ f x j) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_coord_subset f j)

lemma contDiff_gradient_coord {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ ∇ f x j) := by
  have heq : (fun x ↦ ∇ f x j) = fun x ↦ fderiv ℝ f x (single j 1) :=
    funext fun x ↦ gradient_apply_eq_fderiv f x j
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (single j 1)).contDiff).comp
    (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp))

lemma tsupport_laplacian_subset (f : Vec3 → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra h
  have heq : f =ᶠ[𝓝 x] 0 := by
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    exact Filter.mem_of_superset (hopen.mem_nhds h) fun y hy ↦
      image_eq_zero_of_notMem_tsupport hy
  have hΔ0 : Δ f x = 0 := by
    have hcongr := (laplacian_congr_nhds heq).self_of_nhds
    simpa [Pi.zero_def] using hcongr
  exact hx hΔ0

/-! ### Slice integration-by-parts identities for viscous and pressure terms -/

private lemma integrableOn_mul_of_locallyIntegrableOn {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {f θ : Vec3 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ) (hθ_sub : tsupport θ ⊆ Ω) :
    IntegrableOn (fun x ↦ θ x * f x) Ω volume := by
  let θ_tf : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨θ, hθ, hθ_cs, hθ_sub⟩
  exact (θ_tf.integrable_smul hf).mono_measure Measure.restrict_le_self

/-- Coordinatewise weak-gradient integration by parts from `HasWeakVelGradOn`. -/
lemma hasWeakVelGradOn_coord_ibp {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn Ω w G)
    (i j : Fin 3) {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ Ω) :
    IntegrableOn (fun x ↦ w x i * ∇ θ x j) Ω volume ∧
    IntegrableOn (fun x ↦ θ x * G x i j) Ω volume ∧
    ∫ x in Ω, w x i * ∇ θ x j = -∫ x in Ω, θ x * G x i j := by
  have hwi : LocallyIntegrableOn (fun x ↦ w x i) Ω volume := fun x hx ↦
    let ⟨t, ht, hi⟩ := hw.1 x hx
    ⟨t, ht, (integrable_piLp_iff.mp hi) i⟩
  have hint_l (k : Fin 3) : IntegrableOn (fun x ↦ w x i * ∇ θ x k) Ω volume := by
    have h := integrableOn_mul_of_locallyIntegrableOn hΩ hwi (contDiff_gradient_coord hθ k)
      (hasCompactSupport_gradient_coord hθ_cs k)
      ((tsupport_gradient_coord_subset θ k).trans hθ_sub)
    simpa only [mul_comm] using h
  have hint_r (k : Fin 3) : IntegrableOn (fun x ↦ θ x * G x i k) Ω volume :=
    integrableOn_mul_of_locallyIntegrableOn hΩ (hw.2.1 i k) hθ hθ_cs hθ_sub
  refine ⟨hint_l j, hint_r j, ?_⟩
  have hvec_l : Integrable (fun x ↦ w x i • ∇ θ x) (volume.restrict Ω) :=
    integrable_piLp_iff.mpr fun k ↦ by
      simpa only [PiLp.smul_apply, smul_eq_mul] using (hint_l k).integrable
  have hvec_r : Integrable (fun x ↦ θ x • WithLp.toLp 2 (G x i)) (volume.restrict Ω) :=
    integrable_piLp_iff.mpr fun k ↦ by
      simpa only [PiLp.smul_apply, smul_eq_mul] using (hint_r k).integrable
  have h := congr_arg (fun v : Vec3 ↦ (proj j : Vec3 →L[ℝ] ℝ) v)
    (hw.2.2 i θ hθ hθ_cs hθ_sub)
  rw [← ContinuousLinearMap.integral_comp_comm _ hvec_l, map_neg,
    ← ContinuousLinearMap.integral_comp_comm _ hvec_r] at h
  simpa only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using h

/-- Viscous cutoff integration by parts on an open set $\Omega$:
$\int_\Omega G : \nabla(\chi v) = 2\int_\Omega \langle G \nabla\chi, v\rangle
+ \int_\Omega \langle (\Delta\chi) w, v\rangle - \int_\Omega \langle \chi w, \Delta v\rangle$. -/
theorem integral_velGradPairing_cutoff_eq {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn Ω w G)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω) {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) :
    ∫ x in Ω, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ χ y * v y i) x j) =
      2 * (∫ x in Ω, ⟪velGradMul (G x) (∇ χ x), v x⟫) +
      (∫ x in Ω, ⟪(Δ χ x) • w x, v x⟫) -
      (∫ x in Ω, ⟪χ x • w x, Δ v x⟫) := by
  have hwi (i : Fin 3) : LocallyIntegrableOn (fun x ↦ w x i) Ω volume := fun x hx ↦
    let ⟨t, ht, hi⟩ := hw.1 x hx
    ⟨t, ht, (integrable_piLp_iff.mp hi) i⟩
  have hv_i (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ v y i) :=
    (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hv
  have hterm (i j : Fin 3) :
      IntegrableOn (fun x ↦ G x i j * ∇ (fun y ↦ χ y * v y i) x j) Ω volume ∧
      IntegrableOn (fun x ↦ G x i j * ∇ χ x j * v x i) Ω volume ∧
      IntegrableOn (fun x ↦ w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i)) Ω volume ∧
      IntegrableOn
        (fun x ↦ χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j) Ω volume ∧
      ∫ x in Ω, G x i j * ∇ (fun y ↦ χ y * v y i) x j =
        2 * (∫ x in Ω, G x i j * ∇ χ x j * v x i) +
        (∫ x in Ω, w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i)) -
        (∫ x in Ω, χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j) := by
    let θ₁ : Vec3 → ℝ := fun y ↦ χ y * ∇ (fun z ↦ v z i) y j
    let θ₂ : Vec3 → ℝ := fun y ↦ ∇ χ y j * v y i
    have hθ₁_cd : ContDiff ℝ ∞ θ₁ := hχ.mul (contDiff_gradient_coord (hv_i i) j)
    have hθ₁_cs : HasCompactSupport θ₁ := hχ_cs.mul_right
    have hθ₁_sub : tsupport θ₁ ⊆ Ω := Subset.trans tsupport_mul_subset_left hχ_sub
    have hθ₂_cd : ContDiff ℝ ∞ θ₂ := (contDiff_gradient_coord hχ j).mul (hv_i i)
    have hθ₂_cs : HasCompactSupport θ₂ :=
      (hasCompactSupport_gradient_coord hχ_cs j).mul_right
    have hθ₂_sub : tsupport θ₂ ⊆ Ω :=
      Subset.trans (Subset.trans tsupport_mul_subset_left
        (tsupport_gradient_coord_subset χ j)) hχ_sub
    have hibp1 := hasWeakVelGradOn_coord_ibp hΩ hw i j hθ₁_cd hθ₁_cs hθ₁_sub
    have hibp2 := hasWeakVelGradOn_coord_ibp hΩ hw i j hθ₂_cd hθ₂_cs hθ₂_sub
    have hA_int : IntegrableOn (fun x ↦ G x i j * ∇ χ x j * v x i) Ω volume := by
      simpa only [θ₂, mul_comm, mul_left_comm, mul_assoc] using hibp2.2.1
    have hB_int : IntegrableOn (fun x ↦ θ₁ x * G x i j) Ω volume := hibp1.2.1
    have hL_eq : (fun x ↦ G x i j * ∇ (fun y ↦ χ y * v y i) x j) =
        fun x ↦ G x i j * ∇ χ x j * v x i + θ₁ x * G x i j := funext fun x ↦ by
      rw [gradient_mul_apply ((hχ.differentiable (by simp)) x)
        (((hv_i i).differentiable (by simp)) x) j]
      dsimp only [θ₁]; ring
    have hL_int : IntegrableOn
        (fun x ↦ G x i j * ∇ (fun y ↦ χ y * v y i) x j) Ω volume := by
      rw [hL_eq]; exact hA_int.add hB_int
    have hC_int : IntegrableOn
        (fun x ↦ w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i)) Ω volume := by
      have hcd : ContDiff ℝ ∞ (fun y ↦ ∇ (fun z ↦ ∇ χ z j) y j * v y i) :=
        (contDiff_gradient_coord (contDiff_gradient_coord hχ j) j).mul (hv_i i)
      have hcs : HasCompactSupport (fun y ↦ ∇ (fun z ↦ ∇ χ z j) y j * v y i) :=
        (hasCompactSupport_gradient_coord (hasCompactSupport_gradient_coord hχ_cs j) j).mul_right
      have hsub : tsupport (fun y ↦ ∇ (fun z ↦ ∇ χ z j) y j * v y i) ⊆ Ω :=
        Subset.trans (Subset.trans tsupport_mul_subset_left
          (Subset.trans (tsupport_gradient_coord_subset _ j)
            (tsupport_gradient_coord_subset χ j))) hχ_sub
      simpa only [mul_comm] using integrableOn_mul_of_locallyIntegrableOn hΩ (hwi i) hcd hcs hsub
    have hD_int : IntegrableOn
        (fun x ↦ χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j) Ω volume := by
      have hcd : ContDiff ℝ ∞
          (fun y ↦ χ y * ∇ (fun z ↦ ∇ (fun u ↦ v u i) z j) y j) :=
        hχ.mul (contDiff_gradient_coord (contDiff_gradient_coord (hv_i i) j) j)
      have hcs : HasCompactSupport
          (fun y ↦ χ y * ∇ (fun z ↦ ∇ (fun u ↦ v u i) z j) y j) :=
        hχ_cs.mul_right
      have hsub : tsupport
          (fun y ↦ χ y * ∇ (fun z ↦ ∇ (fun u ↦ v u i) z j) y j) ⊆ Ω :=
        Subset.trans tsupport_mul_subset_left hχ_sub
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        integrableOn_mul_of_locallyIntegrableOn hΩ (hwi i) hcd hcs hsub
    have hM_int : IntegrableOn
        (fun x ↦ w x i * (∇ χ x j * ∇ (fun z ↦ v z i) x j)) Ω volume := by
      have hcd : ContDiff ℝ ∞ (fun y ↦ ∇ χ y j * ∇ (fun z ↦ v z i) y j) :=
        (contDiff_gradient_coord hχ j).mul (contDiff_gradient_coord (hv_i i) j)
      have hcs : HasCompactSupport (fun y ↦ ∇ χ y j * ∇ (fun z ↦ v z i) y j) :=
        (hasCompactSupport_gradient_coord hχ_cs j).mul_right
      have hsub : tsupport (fun y ↦ ∇ χ y j * ∇ (fun z ↦ v z i) y j) ⊆ Ω :=
        Subset.trans (Subset.trans tsupport_mul_subset_left
          (tsupport_gradient_coord_subset χ j)) hχ_sub
      simpa only [mul_comm] using integrableOn_mul_of_locallyIntegrableOn hΩ (hwi i) hcd hcs hsub
    refine ⟨hL_int, hA_int, hC_int, hD_int, ?_⟩
    have hθ1_grad : (fun x ↦ w x i * ∇ θ₁ x j) =
        fun x ↦ w x i * (∇ χ x j * ∇ (fun z ↦ v z i) x j) +
          χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j := funext fun x ↦ by
      dsimp only [θ₁]
      rw [gradient_mul_apply ((hχ.differentiable (by simp)) x)
        (((contDiff_gradient_coord (hv_i i) j).differentiable (by simp)) x) j]
      ring
    have hθ2_grad : (fun x ↦ w x i * ∇ θ₂ x j) =
        fun x ↦ w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i) +
          w x i * (∇ χ x j * ∇ (fun z ↦ v z i) x j) := funext fun x ↦ by
      dsimp only [θ₂]
      rw [gradient_mul_apply (((contDiff_gradient_coord hχ j).differentiable (by simp)) x)
        (((hv_i i).differentiable (by simp)) x) j]
      ring
    have heq1 : ∫ x in Ω, θ₁ x * G x i j =
        -(∫ x in Ω, w x i * (∇ χ x j * ∇ (fun z ↦ v z i) x j)) -
        (∫ x in Ω, χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j) := by
      have h := hibp1.2.2
      rw [hθ1_grad, integral_add hM_int hD_int] at h
      linarith
    have heq2 : ∫ x in Ω, w x i * (∇ χ x j * ∇ (fun z ↦ v z i) x j) =
        -(∫ x in Ω, G x i j * ∇ χ x j * v x i) -
        (∫ x in Ω, w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i)) := by
      have h := hibp2.2.2
      rw [hθ2_grad, integral_add hC_int hM_int] at h
      have hθ2_eq : ∫ x in Ω, θ₂ x * G x i j = ∫ x in Ω, G x i j * ∇ χ x j * v x i :=
        setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by dsimp only [θ₂]; ring
      linarith
    rw [hL_eq, integral_add hA_int hB_int, heq1, heq2]
    ring
  have hLHS : ∫ x in Ω, velGradPairing (G x) (fun i j ↦ ∇ (fun y ↦ χ y * v y i) x j) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, G x i j * ∇ (fun y ↦ χ y * v y i) x j := by
    simp_rw [velGradPairing_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm i j).1]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hterm i j).1
  have hR1 : ∫ x in Ω, ⟪velGradMul (G x) (∇ χ x), v x⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, G x i j * ∇ χ x j * v x i := by
    have hpt : (fun x ↦ ⟪velGradMul (G x) (∇ χ x), v x⟫) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, G x i j * ∇ χ x j * v x i := funext fun x ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [velGradMul_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm i j).2.1]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hterm i j).2.1
  have hR2 : ∫ x in Ω, ⟪(Δ χ x) • w x, v x⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in Ω, w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i) := by
    have hpt : (fun x ↦ ⟪(Δ χ x) • w x, v x⟫) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, w x i * (∇ (fun y ↦ ∇ χ y j) x j * v x i) :=
      funext fun x ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          laplacian_eq_sum_grad_grad (hχ.of_le (by simp))]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm i j).2.2.1]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hterm i j).2.2.1
  have hR3 : ∫ x in Ω, ⟪χ x • w x, Δ v x⟫ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in Ω, χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j := by
    have hpt : (fun x ↦ ⟪χ x • w x, Δ v x⟫) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          χ x * w x i * ∇ (fun y ↦ ∇ (fun z ↦ v z i) y j) x j := funext fun x ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        essLap_v3_apply (hv.of_le (by simp)) x i,
        laplacian_eq_sum_grad_grad ((hv_i i).of_le (by simp)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hterm i j).2.2.2.1]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hterm i j).2.2.2.1
  rw [hLHS, hR1, hR2, hR3]
  simp_rw [(hterm _ _).2.2.2.2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Pressure cutoff integration by parts on an open set $\Omega$:
$\int_\Omega \pi \, \mathrm{div}(\chi v) = -\int_\Omega \langle \chi P, v\rangle$. -/
theorem integral_pressure_mul_spatialDiv_eq {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {π : Vec3 → ℝ} {P : Vec3 → Vec3}
    (hπ : LocallyIntegrableOn π Ω volume) (hP_loc : LocallyIntegrableOn P Ω volume)
    (hP : ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ω → ∫ x in Ω, π x • ∇ θ x = -∫ x in Ω, θ x • P x)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω) {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) :
    ∫ x in Ω, π x * spatialDiv (fun y ↦ χ y • v y) x =
      -∫ x in Ω, ⟪χ x • P x, v x⟫ := by
  have hv_i (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ v y i) :=
    (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hv
  have hPi (i : Fin 3) : LocallyIntegrableOn (fun x ↦ P x i) Ω volume := fun x hx ↦
    let ⟨t, ht, hi⟩ := hP_loc x hx
    ⟨t, ht, (integrable_piLp_iff.mp hi) i⟩
  have hterm (i : Fin 3) :
      IntegrableOn (fun x ↦ π x * ∇ (fun y ↦ χ y * v y i) x i) Ω volume ∧
      IntegrableOn (fun x ↦ χ x * v x i * P x i) Ω volume ∧
      ∫ x in Ω, π x * ∇ (fun y ↦ χ y * v y i) x i =
        -∫ x in Ω, χ x * v x i * P x i := by
    let θ : Vec3 → ℝ := fun y ↦ χ y * v y i
    have hθ_cd : ContDiff ℝ ∞ θ := hχ.mul (hv_i i)
    have hθ_cs : HasCompactSupport θ := hχ_cs.mul_right
    have hθ_sub : tsupport θ ⊆ Ω := Subset.trans tsupport_mul_subset_left hχ_sub
    have hint_l (k : Fin 3) : IntegrableOn (fun x ↦ π x * ∇ θ x k) Ω volume := by
      simpa only [mul_comm] using integrableOn_mul_of_locallyIntegrableOn hΩ hπ
        (contDiff_gradient_coord hθ_cd k) (hasCompactSupport_gradient_coord hθ_cs k)
        ((tsupport_gradient_coord_subset θ k).trans hθ_sub)
    have hint_r (k : Fin 3) : IntegrableOn (fun x ↦ θ x * P x k) Ω volume :=
      integrableOn_mul_of_locallyIntegrableOn hΩ (hPi k) hθ_cd hθ_cs hθ_sub
    have hvec_l : Integrable (fun x ↦ π x • ∇ θ x) (volume.restrict Ω) :=
      integrable_piLp_iff.mpr fun k ↦ by
        simpa only [PiLp.smul_apply, smul_eq_mul] using (hint_l k).integrable
    have hvec_r : Integrable (fun x ↦ θ x • P x) (volume.restrict Ω) :=
      integrable_piLp_iff.mpr fun k ↦ by
        simpa only [PiLp.smul_apply, smul_eq_mul] using (hint_r k).integrable
    refine ⟨hint_l i, hint_r i, ?_⟩
    have h := congr_arg (fun w : Vec3 ↦ (proj i : Vec3 →L[ℝ] ℝ) w)
      (hP θ hθ_cd hθ_cs hθ_sub)
    rw [← ContinuousLinearMap.integral_comp_comm _ hvec_l, map_neg,
      ← ContinuousLinearMap.integral_comp_comm _ hvec_r] at h
    simpa only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, θ] using h
  have hLHS : (fun x ↦ π x * spatialDiv (fun y ↦ χ y • v y) x) =
      fun x ↦ ∑ i : Fin 3, π x * ∇ (fun y ↦ χ y * v y i) x i := funext fun x ↦ by
    rw [spatialDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient_apply_eq_fderiv]; rfl
  have hRHS : (fun x ↦ ⟪χ x • P x, v x⟫) =
      fun x ↦ ∑ i : Fin 3, χ x * v x i * P x i := funext fun x ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [hLHS, hRHS, integral_finsetSum _ fun i _ ↦ (hterm i).1,
    integral_finsetSum _ fun i _ ↦ (hterm i).2.1]
  simp_rw [(hterm _).2.2, Finset.sum_neg_distrib]

/-! ### Smooth backward temporal cutoff $b_\varepsilon$ and $\rho_\varepsilon$ -/

/-- Smooth 1D bump centered at $t - 3\varepsilon/2$ with outer radius $\varepsilon/2$, so
$\mathrm{supp}\, b_\varepsilon = [t - 2\varepsilon, t - \varepsilon]$. -/
def timeBump (t ε : ℝ) (hε : 0 < ε) : ContDiffBump (t - 3 * ε / 2) where
  rIn := ε / 4
  rOut := ε / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Unit-mass smooth temporal mollifier $b_\varepsilon$ supported in $[t - 2\varepsilon,
t - \varepsilon]$. -/
def timeBumpNormed (t ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  (timeBump t ε hε).normed volume

lemma tsupport_timeBumpNormed (t ε : ℝ) (hε : 0 < ε) :
    tsupport (timeBumpNormed t ε hε) = Icc (t - 2 * ε) (t - ε) := by
  dsimp [timeBumpNormed]
  rw [(timeBump t ε hε).tsupport_normed_eq, Real.closedBall_eq_Icc]
  dsimp [timeBump]; congr 1 <;> ring

lemma timeBumpNormed_nonneg (t ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    0 ≤ timeBumpNormed t ε hε s :=
  (timeBump t ε hε).nonneg_normed s

lemma integral_timeBumpNormed (t ε : ℝ) (hε : 0 < ε) :
    ∫ s, timeBumpNormed t ε hε s = 1 :=
  (timeBump t ε hε).integral_normed

lemma contDiff_timeBumpNormed (t ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (timeBumpNormed t ε hε) :=
  (timeBump t ε hε).contDiff_normed

lemma timeBumpNormed_eq_zero_of_notMem {t ε : ℝ} (hε : 0 < ε) {s : ℝ}
    (hs : s ∉ Icc (t - 2 * ε) (t - ε)) : timeBumpNormed t ε hε s = 0 :=
  image_eq_zero_of_notMem_tsupport (by rwa [tsupport_timeBumpNormed])

/-- Smooth backward cutoff $\rho_\varepsilon(s) = \int_s^0 b_\varepsilon(r)\,dr$, equal to $1$
for $s \le t - 2\varepsilon$ and $0$ for $s \ge t - \varepsilon$ (when $t \le 0$). -/
def timeCutoff (t ε : ℝ) (hε : 0 < ε) (s : ℝ) : ℝ :=
  ∫ r in s..0, timeBumpNormed t ε hε r

lemma hasDerivAt_timeCutoff (t ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (timeCutoff t ε hε) (-timeBumpNormed t ε hε s) s := by
  have hcont : Continuous (timeBumpNormed t ε hε) := (contDiff_timeBumpNormed t ε hε).continuous
  have hfun : timeCutoff t ε hε = fun r ↦ -(∫ u in (0 : ℝ)..r, timeBumpNormed t ε hε u) :=
    funext fun r ↦ by dsimp [timeCutoff]; rw [intervalIntegral.integral_symm]
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).neg

lemma deriv_timeCutoff (t ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    deriv (timeCutoff t ε hε) s = -timeBumpNormed t ε hε s :=
  (hasDerivAt_timeCutoff t ε hε s).deriv

lemma contDiff_timeCutoff (t ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (timeCutoff t ε hε) := by
  rw [show (∞ : WithTop ℕ∞) = ∞ + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_timeCutoff t ε hε s).differentiableAt,
    by simp, ?_⟩
  rw [show deriv (timeCutoff t ε hε) = fun s ↦ -timeBumpNormed t ε hε s from
    funext (deriv_timeCutoff t ε hε)]
  exact (contDiff_timeBumpNormed t ε hε).neg

lemma timeCutoff_eq_zero_of_ge {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0) {s : ℝ}
    (hs : t - ε ≤ s) : timeCutoff t ε hε s = 0 := by
  dsimp [timeCutoff]
  refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (Eventually.of_forall fun r hr ↦ ?_)).trans intervalIntegral.integral_zero
  apply timeBumpNormed_eq_zero_of_notMem hε
  intro hmem
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [uIoc_of_le hs0] at hr; linarith [hr.1, hmem.2]
  · rw [uIoc_of_ge hs0.le] at hr; linarith [hr.1, hmem.2]

lemma timeCutoff_eq_one_of_le {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0) {s : ℝ}
    (hs : s ≤ t - 2 * ε) : timeCutoff t ε hε s = 1 := by
  have hs0 : s ≤ 0 := by linarith
  have heq : timeCutoff t ε hε s = ∫ r in Icc s 0, timeBumpNormed t ε hε r := by
    dsimp [timeCutoff]
    rw [intervalIntegral.integral_of_le hs0, ← integral_Icc_eq_integral_Ioc]
  rw [heq, setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_]
  · exact integral_timeBumpNormed t ε hε
  · refine timeBumpNormed_eq_zero_of_notMem hε fun hmem ↦
      hr ⟨hs.trans hmem.1, by linarith [hmem.2]⟩

lemma timeCutoff_mem_Icc {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0) (s : ℝ) :
    0 ≤ timeCutoff t ε hε s ∧ timeCutoff t ε hε s ≤ 1 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · have heq : timeCutoff t ε hε s = ∫ r in Ioc s 0, timeBumpNormed t ε hε r :=
      intervalIntegral.integral_of_le hs0
    have hint : Integrable (timeBumpNormed t ε hε) volume :=
      (contDiff_timeBumpNormed t ε hε).continuous.integrable_of_hasCompactSupport
        (timeBump t ε hε).hasCompactSupport_normed
    rw [heq]
    refine ⟨setIntegral_nonneg measurableSet_Ioc fun r _ ↦
      timeBumpNormed_nonneg t ε hε r, ?_⟩
    calc ∫ r in Ioc s 0, timeBumpNormed t ε hε r
        ≤ ∫ r, timeBumpNormed t ε hε r :=
          setIntegral_le_integral hint (Eventually.of_forall (timeBumpNormed_nonneg t ε hε))
      _ = 1 := integral_timeBumpNormed t ε hε
  · rw [timeCutoff_eq_zero_of_ge hε ht (by linarith)]
    exact ⟨le_rfl, zero_le_one⟩

/-! ### Backward heat kernel test function $\Phi_\varepsilon$ -/

/-- Backward heat kernel test function $\Phi_\varepsilon(x, s) = \rho_\varepsilon(s)
(K_{t-s} \star \varphi)(x)$ for $s < t$ and $0$ for $s \ge t$. -/
def backHeatTest (t ε : ℝ) (hε : 0 < ε) (φ : Vec3 → Vec3) (z : Spacetime3) : Vec3 :=
  if z.2 < t then
    timeCutoff t ε hε z.2 • (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1
  else 0

lemma backHeatTest_def (t ε : ℝ) (hε : 0 < ε) (φ : Vec3 → Vec3) (z : Spacetime3) :
    backHeatTest t ε hε φ z =
      if z.2 < t then
        timeCutoff t ε hε z.2 • (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1
      else 0 := rfl

lemma backHeatTest_eq_zero_of_ge {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0) (φ : Vec3 → Vec3)
    {z : Spacetime3} (hz : t - ε ≤ z.2) : backHeatTest t ε hε φ z = 0 := by
  dsimp [backHeatTest]
  split_ifs with h
  · rw [timeCutoff_eq_zero_of_ge hε ht hz, zero_smul]
  · rfl

private lemma contDiffOn_heatKernel_sub (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Spacetime3 × Vec3 ↦
        TauCeti.heatKernel (E := Vec3) (t - p.1.2) (p.1.1 - p.2))
      {p : Spacetime3 × Vec3 | p.1.2 < t} := by
  have heq : (fun p : Spacetime3 × Vec3 ↦
      TauCeti.heatKernel (E := Vec3) (t - p.1.2) (p.1.1 - p.2)) =
      fun p : Spacetime3 × Vec3 ↦
        (4 * Real.pi * (t - p.1.2)) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2) *
          Real.exp (-‖p.1.1 - p.2‖ ^ 2 / (4 * (t - p.1.2))) :=
    funext fun p ↦ TauCeti.heatKernel_apply (t - p.1.2) (p.1.1 - p.2)
  rw [heq]
  have hts : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime3 × Vec3 ↦ t - p.1.2) :=
    contDiff_const.sub (contDiff_snd.comp contDiff_fst)
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Spacetime3 × Vec3 ↦
        (4 * Real.pi * (t - p.1.2)) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2))
      {p : Spacetime3 × Vec3 | p.1.2 < t} := by
    refine ContDiffOn.rpow_const_of_ne (contDiff_const.mul hts).contDiffOn fun p hp ↦ ?_
    have hpos : 0 < t - p.1.2 := sub_pos.mpr hp
    positivity
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime3 × Vec3 ↦ ‖p.1.1 - p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp ((contDiff_fst.comp contDiff_fst).sub contDiff_snd)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Spacetime3 × Vec3 ↦ Real.exp (-‖p.1.1 - p.2‖ ^ 2 / (4 * (t - p.1.2))))
      {p : Spacetime3 × Vec3 | p.1.2 < t} := by
    refine ContDiffOn.exp (ContDiffOn.div hnorm.neg.contDiffOn
      (contDiff_const.mul hts).contDiffOn fun p hp ↦ ?_)
    have hpos : 0 < t - p.1.2 := sub_pos.mpr hp
    positivity
  exact h1.mul h2

private lemma heatKernel_convolution_coord_eq {τ : ℝ} (hτ : 0 < τ)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (x : Vec3) (i : Fin 3) :
    (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) x i =
      ∫ y in tsupport φ, φ y i * TauCeti.heatKernel τ (x - y) := by
  have hint : Integrable (fun y ↦ TauCeti.heatKernel τ y • φ (x - y)) volume := by
    obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
    exact (TauCeti.integrable_heatKernel hτ).smul_bdd C
      (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hC (x - y))
  rw [convolution_def]
  have hcomm := (proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hint
  change (proj i : Vec3 →L[ℝ] ℝ) (∫ y, TauCeti.heatKernel τ y • φ (x - y)) = _
  rw [← hcomm]
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel τ y * φ (x - y) i) volume x]
  simp only [sub_sub_cancel]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun y hy ↦ by
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [h0]]
  refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun y _ ↦ mul_comm _ _

/-- Joint $C^\infty$ smoothness of `backHeatTest` on all of $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem contDiff_backHeatTest {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (backHeatTest t ε hε φ) := by
  let K : Set Vec3 := tsupport φ
  have hK_cpt : IsCompact K := hφ_cs
  have hK_closed : IsClosed K := isClosed_tsupport φ
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let μK : Measure K := (volume : Measure Vec3).comap (Subtype.val : K → Vec3)
  have hμK_fin : IsFiniteMeasure μK := ⟨by
    dsimp [μK]
    rw [comap_subtype_coe_apply hK_closed.measurableSet volume univ]
    simpa using hK_cpt.measure_lt_top⟩
  let W : Set (Spacetime3 × Vec3) := {p : Spacetime3 × Vec3 | p.1.2 < t}
  have hW_open : IsOpen W := isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Spacetime3 × Vec3 ↦
        TauCeti.heatKernel (E := Vec3) (t - p.1.2) (p.1.1 - p.2)) W :=
    contDiffOn_heatKernel_sub t
  have hcoord_cd (i : Fin 3) :
      ContDiffOn ℝ ∞
        (fun z : Spacetime3 ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 i)
        {z : Spacetime3 | z.2 < t} := by
    have hg_cont : Continuous (fun y : K ↦ φ y.1 i) :=
      ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp hφ_cont).comp continuous_subtype_val
    have hg_int : Integrable (fun y : K ↦ φ y.1 i) μK := hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) hg_int
      continuous_subtype_val hW_open hF_cd (U := {z : Spacetime3 | z.2 < t}) (fun z hz _ ↦ hz)
    refine hcd.congr fun z hz ↦ ?_
    rw [heatKernel_convolution_coord_eq (sub_pos.mpr hz) hφ_cont hφ_cs z.1 i]
    exact (integral_subtype_comap hK_closed.measurableSet
      (fun y ↦ φ y i * TauCeti.heatKernel (t - z.2) (z.1 - y))).symm
  have hconv_cd : ContDiffOn ℝ ∞
      (fun z : Spacetime3 ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1)
      {z : Spacetime3 | z.2 < t} := by
    have heq :
        (fun z : Spacetime3 ↦
          (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1) =
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
          (fun z i ↦ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 i) := by
      ext z i; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord_cd)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 < t
  · have hU : IsOpen {w : Spacetime3 | w.2 < t} := isOpen_lt continuous_snd continuous_const
    have hcd_on : ContDiffOn ℝ ∞ (backHeatTest t ε hε φ) {w : Spacetime3 | w.2 < t} :=
      ((contDiff_timeCutoff t ε hε).comp contDiff_snd).contDiffOn.smul hconv_cd |>.congr
        fun w hw ↦ by simp [backHeatTest, show w.2 < t from hw]
    exact hcd_on.contDiffAt (hU.mem_nhds hz)
  · have hlt : t - ε < z.2 := by linarith [not_lt.mp hz]
    have hU : IsOpen {w : Spacetime3 | t - ε < w.2} := isOpen_lt continuous_const continuous_snd
    have heq_zero : backHeatTest t ε hε φ =ᶠ[𝓝 z] 0 :=
      Filter.mem_of_superset (hU.mem_nhds hlt) fun w (hw : t - ε < w.2) ↦
        backHeatTest_eq_zero_of_ge hε ht φ hw.le
    exact contDiffAt_const.congr_of_eventuallyEq heq_zero

/-- Exact backward heat identity: for every $z = (x, s)$ with $s < t$,
$\partial_s \Phi_\varepsilon(x, s) + \Delta_x \Phi_\varepsilon(x, s) =
-b_\varepsilon(s) (K_{t-s} \star \varphi)(x)$. -/
theorem timeDeriv_add_laplacian_backHeatTest {t ε : ℝ} (hε : 0 < ε)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    {z : Spacetime3} (hz : z.2 < t) :
    timeDerivSpacetime (backHeatTest t ε hε φ) z +
      Δ (fun x ↦ backHeatTest t ε hε φ (x, z.2)) z.1 =
      -(timeBumpNormed t ε hε z.2) •
        (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 := by
  obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
  have hτ : 0 < t - z.2 := sub_pos.mpr hz
  have hheat : HasDerivAt
      (fun r ↦ (TauCeti.heatKernel (t - r) ⋆[lsmul ℝ ℝ, volume] φ) z.1)
      (-Δ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1) z.2 := by
    have h1 := TauCeti.hasDerivAt_heatKernel_convolution hτ (Eventually.of_forall hC) z.1
    have h2 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) z.2 := (hasDerivAt_id z.2).const_sub t
    have h12 := h1.scomp z.2 h2
    rw [neg_one_smul] at h12
    exact h12
  have hprod : HasDerivAt
      (fun r ↦ timeCutoff t ε hε r •
        (TauCeti.heatKernel (t - r) ⋆[lsmul ℝ ℝ, volume] φ) z.1)
      (timeCutoff t ε hε z.2 •
          (-Δ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1) +
        (-timeBumpNormed t ε hε z.2) •
          (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1) z.2 :=
    (hasDerivAt_timeCutoff t ε hε z.2).smul hheat
  have hev : (fun r ↦ backHeatTest t ε hε φ (z.1, r)) =ᶠ[𝓝 z.2]
      fun r ↦ timeCutoff t ε hε r •
        (TauCeti.heatKernel (t - r) ⋆[lsmul ℝ ℝ, volume] φ) z.1 :=
    Filter.mem_of_superset (Iio_mem_nhds hz) fun r hr ↦ by
      simp [backHeatTest, show r < t from hr]
  have hdt : timeDerivSpacetime (backHeatTest t ε hε φ) z =
      timeCutoff t ε hε z.2 •
          (-Δ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1) +
        (-timeBumpNormed t ε hε z.2) •
          (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 := by
    rw [timeDerivSpacetime_apply, hev.deriv_eq, hprod.deriv]
  have hcd2 : ContDiff ℝ 2 (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) :=
    (TauCeti.contDiff_heatKernel_convolution hτ (Eventually.of_forall hC)).of_le (by simp)
  have hlap : Δ (fun x ↦ backHeatTest t ε hε φ (x, z.2)) z.1 =
      timeCutoff t ε hε z.2 •
        Δ (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) z.1 := by
    have hslice : (fun x ↦ backHeatTest t ε hε φ (x, z.2)) =
        fun x ↦ timeCutoff t ε hε z.2 •
          (TauCeti.heatKernel (t - z.2) ⋆[lsmul ℝ ℝ, volume] φ) x :=
      funext fun x ↦ by simp [backHeatTest, hz]
    rw [hslice, laplacian_const_smul _ hcd2]
  rw [hdt, hlap, smul_neg]
  abel

/-! ### Localized compactly supported backward heat test function $\psi_\varepsilon$ -/

/-- The compactly supported spacetime test function
$\psi_\varepsilon(x, s) = \eta(s) \chi(x) \Phi_\varepsilon(x, s)$. -/
def cutoffBackHeatTest (a : ℝ) (ha : 0 < a) (t ε : ℝ) (hε : 0 < ε) (φ : Vec3 → Vec3)
    (z : Spacetime3) : Vec3 :=
  (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • backHeatTest t ε hε φ z

lemma cutoffBackHeatTest_def (a : ℝ) (ha : 0 < a) (t ε : ℝ) (hε : 0 < ε) (φ : Vec3 → Vec3)
    (z : Spacetime3) :
    cutoffBackHeatTest a ha t ε hε φ z =
      (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) •
        backHeatTest t ε hε φ z := rfl

lemma contDiff_cutoffBackHeatTest {a : ℝ} (ha : 0 < a) {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ 0)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (cutoffBackHeatTest a ha t ε hε φ) :=
  (((timeCutoffBump a ha).contDiff.comp contDiff_snd).mul
    ((spatialCutoffBump a ha).contDiff.comp contDiff_fst)).smul
    (contDiff_backHeatTest hε ht hφ_cont hφ_cs)

lemma tsupport_cutoffBackHeatTest_subset {a : ℝ} (ha : 0 < a) {t ε : ℝ} (hε : 0 < ε)
    (ht : t ≤ 0) (φ : Vec3 → Vec3) :
    tsupport (cutoffBackHeatTest a ha t ε hε φ) ⊆
      closedBall (0 : Vec3) (5 * a / 4) ×ˢ Icc (-(7 * a ^ 2 / 4)) (t - ε) := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_closedBall.prod isClosed_Icc)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx
    apply hz
    have h0 : spatialCutoffBump a ha z.1 = 0 := by
      refine image_eq_zero_of_notMem_tsupport ?_
      rw [(spatialCutoffBump a ha).tsupport_eq]
      exact hx
    simp [cutoffBackHeatTest, h0]
  · by_contra hs
    push Not at hs
    apply hz
    simp [cutoffBackHeatTest, timeCutoffBump_eq_zero_of_le ha hs.le]
  · by_contra hs
    push Not at hs
    apply hz
    simp [cutoffBackHeatTest, backHeatTest_eq_zero_of_ge hε ht φ hs.le]

lemma hasCompactSupport_cutoffBackHeatTest {a : ℝ} (ha : 0 < a) {t ε : ℝ} (hε : 0 < ε)
    (ht : t ≤ 0) (φ : Vec3 → Vec3) :
    HasCompactSupport (cutoffBackHeatTest a ha t ε hε φ) :=
  IsCompact.of_isClosed_subset
    ((isCompact_closedBall (0 : Vec3) (5 * a / 4)).prod isCompact_Icc)
    (isClosed_tsupport _) (tsupport_cutoffBackHeatTest_subset ha hε ht φ)

lemma tsupport_cutoffBackHeatTest_subset_cyl {a : ℝ} (ha : 0 < a) {t ε : ℝ} (hε : 0 < ε)
    (ht : t ≤ 0) (φ : Vec3 → Vec3) :
    tsupport (cutoffBackHeatTest a ha t ε hε φ) ⊆
      unitBall (3 * a / 2) ×ˢ Ioo (-(2 * a ^ 2)) 0 := by
  refine (tsupport_cutoffBackHeatTest_subset ha hε ht φ).trans fun z hz ↦ ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [unitBall_def, euclidBall_def]
    exact closedBall_subset_ball (by linarith) hz.1
  · linarith [hz.2.1, sq_pos_of_pos ha]
  · linarith [hz.2.2]

end IncompressibleNavierStokes

end
