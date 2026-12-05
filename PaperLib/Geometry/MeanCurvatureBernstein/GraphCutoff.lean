module

public import PaperLib.Geometry.MeanCurvatureBernstein.MeanCurvatureType
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Complex-Plane Graphical Calculus, Mollification, and Smooth Radial Cutoffs

Complex-plane graphical invariants (`cDerivX`, `cAreaElem`, `cMeanCurv`, `cGaussCurv`, `cEnergy`,
`cInvMetricForm`), origin connected components `Ω₀(u, r)` of `{z ∈ ℂ | ‖z‖² + u(z)² < r²}`,
smooth bump mollification `mollifyC`, and globally `C²` compactly supported radial cutoffs
`cRadialCutoff` supported inside `Ω₀(u, r₂)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex
open scoped Topology ContDiff Convolution Gradient RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: Complex-plane graphical calculus and origin components -/

section ComplexGraphQuantities

/-- First partial derivative along `1 : ℂ` (`∂_x u`). -/
def cDerivX (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1

/-- First partial derivative along `I : ℂ` (`∂_y u`). -/
def cDerivY (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z I

/-- Second partial derivative `∂_x ∂_x u`. -/
def cDerivXX (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ (cDerivX u) z 1

/-- Second partial derivative `∂_x ∂_y u = ∂_y (∂_x u)`. -/
def cDerivXY (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ (cDerivX u) z I

/-- Second partial derivative `∂_y ∂_y u`. -/
def cDerivYY (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ (cDerivY u) z I

/-- Area element `W_u(z) = √(1 + u_x² + u_y²)` on `ℂ`. -/
def cAreaElem (u : ℂ → ℝ) (z : ℂ) : ℝ := √(1 + cDerivX u z ^ 2 + cDerivY u z ^ 2)

/-- Scalar mean curvature
`H_u = ((1 + u_y²) u_{xx} - 2 u_x u_y u_{xy} + (1 + u_x²) u_{yy}) / W³`. -/
def cMeanCurv (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  ((1 + cDerivY u z ^ 2) * cDerivXX u z - 2 * cDerivX u z * cDerivY u z * cDerivXY u z +
    (1 + cDerivX u z ^ 2) * cDerivYY u z) / cAreaElem u z ^ 3

/-- Gaussian curvature `K_u = (u_{xx} u_{yy} - u_{xy}²) / W⁴`. -/
def cGaussCurv (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  (cDerivXX u z * cDerivYY u z - cDerivXY u z ^ 2) / cAreaElem u z ^ 4

/-- Intrinsic Gauss-map Dirichlet energy `E_u = |S_ν|_g² = H_u² - 2 K_u`. -/
def cEnergy (u : ℂ → ℝ) (z : ℂ) : ℝ := cMeanCurv u z ^ 2 - 2 * cGaussCurv u z

/-- Squared extrinsic distance `F_u(z) = ‖z‖² + u(z)²`. -/
def cSqDist (u : ℂ → ℝ) (z : ℂ) : ℝ := ‖z‖ ^ 2 + u z ^ 2

/-- Extrinsic distance `ρ_u(z) = √(‖z‖² + u(z)²)`. -/
def cDist (u : ℂ → ℝ) (z : ℂ) : ℝ := √(cSqDist u z)

/-- Origin connected component `Ω₀(u, r)` of `{z : ℂ | ‖z‖² + u(z)² < r²}`. -/
def cOriginComp (u : ℂ → ℝ) (r : ℝ) : Set ℂ :=
  connectedComponentIn {z : ℂ | cSqDist u z < r ^ 2} 0

/-- Graph area `A₀(u, r) = ∫_{Ω₀(u, r)} W_u`. -/
def cOriginArea (u : ℂ → ℝ) (r : ℝ) : ℝ := ∫ z in cOriginComp u r, cAreaElem u z

/-- Normalized area density `D₀(u, r) = A₀(u, r) / r²`. -/
def cAreaDensity (u : ℂ → ℝ) (r : ℝ) : ℝ := cOriginArea u r / r ^ 2

/-- Inverse graph metric quadratic form on `ℂ`:
`g⁻¹(ξ) = ((1 + u_y²) ξ_x² - 2 u_x u_y ξ_x ξ_y + (1 + u_x²) ξ_y²) / W²`. -/
def cInvMetricForm (u : ℂ → ℝ) (z : ℂ) (a b : ℝ) : ℝ :=
  ((1 + cDerivY u z ^ 2) * a ^ 2 - 2 * cDerivX u z * cDerivY u z * a * b +
    (1 + cDerivX u z ^ 2) * b ^ 2) / cAreaElem u z ^ 2

theorem cDerivX_apply (u : ℂ → ℝ) (z : ℂ) : cDerivX u z = fderiv ℝ u z 1 := by rfl

theorem cDerivY_apply (u : ℂ → ℝ) (z : ℂ) : cDerivY u z = fderiv ℝ u z I := by rfl

theorem cDerivXX_apply (u : ℂ → ℝ) (z : ℂ) : cDerivXX u z = fderiv ℝ (cDerivX u) z 1 := by rfl

theorem cDerivXY_apply (u : ℂ → ℝ) (z : ℂ) : cDerivXY u z = fderiv ℝ (cDerivX u) z I := by rfl

theorem cDerivYY_apply (u : ℂ → ℝ) (z : ℂ) : cDerivYY u z = fderiv ℝ (cDerivY u) z I := by rfl

theorem cAreaElem_apply (u : ℂ → ℝ) (z : ℂ) :
    cAreaElem u z = √(1 + cDerivX u z ^ 2 + cDerivY u z ^ 2) := by rfl

theorem cMeanCurv_apply (u : ℂ → ℝ) (z : ℂ) :
    cMeanCurv u z =
      ((1 + cDerivY u z ^ 2) * cDerivXX u z - 2 * cDerivX u z * cDerivY u z * cDerivXY u z +
        (1 + cDerivX u z ^ 2) * cDerivYY u z) / cAreaElem u z ^ 3 := by rfl

theorem cGaussCurv_apply (u : ℂ → ℝ) (z : ℂ) :
    cGaussCurv u z =
      (cDerivXX u z * cDerivYY u z - cDerivXY u z ^ 2) / cAreaElem u z ^ 4 := by rfl

theorem cEnergy_apply (u : ℂ → ℝ) (z : ℂ) :
    cEnergy u z = cMeanCurv u z ^ 2 - 2 * cGaussCurv u z := by rfl

theorem cSqDist_apply (u : ℂ → ℝ) (z : ℂ) : cSqDist u z = ‖z‖ ^ 2 + u z ^ 2 := by rfl

theorem cDist_apply (u : ℂ → ℝ) (z : ℂ) : cDist u z = √(cSqDist u z) := by rfl

theorem cOriginComp_def (u : ℂ → ℝ) (r : ℝ) :
    cOriginComp u r = connectedComponentIn {z : ℂ | cSqDist u z < r ^ 2} 0 := by rfl

theorem cOriginArea_def (u : ℂ → ℝ) (r : ℝ) :
    cOriginArea u r = ∫ z in cOriginComp u r, cAreaElem u z := by rfl

theorem cAreaDensity_def (u : ℂ → ℝ) (r : ℝ) :
    cAreaDensity u r = cOriginArea u r / r ^ 2 := by rfl

theorem cInvMetricForm_apply (u : ℂ → ℝ) (z : ℂ) (a b : ℝ) :
    cInvMetricForm u z a b =
      ((1 + cDerivY u z ^ 2) * a ^ 2 - 2 * cDerivX u z * cDerivY u z * a * b +
        (1 + cDerivX u z ^ 2) * b ^ 2) / cAreaElem u z ^ 2 := by rfl

theorem one_le_cAreaElem (u : ℂ → ℝ) (z : ℂ) : 1 ≤ cAreaElem u z := by
  rw [cAreaElem]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (cDerivX u z), sq_nonneg (cDerivY u z)])

theorem cAreaElem_pos (u : ℂ → ℝ) (z : ℂ) : 0 < cAreaElem u z :=
  zero_lt_one.trans_le (one_le_cAreaElem u z)

theorem sq_cAreaElem (u : ℂ → ℝ) (z : ℂ) :
    cAreaElem u z ^ 2 = 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem cInvMetricForm_nonneg (u : ℂ → ℝ) (z : ℂ) (a b : ℝ) : 0 ≤ cInvMetricForm u z a b := by
  rw [cInvMetricForm]
  have hnum : 0 ≤ (1 + cDerivY u z ^ 2) * a ^ 2 - 2 * cDerivX u z * cDerivY u z * a * b +
      (1 + cDerivX u z ^ 2) * b ^ 2 := by
    have h : (1 + cDerivY u z ^ 2) * a ^ 2 - 2 * cDerivX u z * cDerivY u z * a * b +
        (1 + cDerivX u z ^ 2) * b ^ 2 =
        a ^ 2 + b ^ 2 + (cDerivY u z * a - cDerivX u z * b) ^ 2 := by ring
    rw [h]; positivity
  exact div_nonneg hnum (sq_nonneg _)

theorem cDerivY_cDerivX_eq_cDerivX_cDerivY {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    fderiv ℝ (cDerivY u) z 1 = cDerivXY u z := by
  have h1 : fderiv ℝ (cDerivX u) z I = fderiv ℝ (fderiv ℝ u) z I 1 := by
    have hf : cDerivX u = fun w ↦ fderiv ℝ u w 1 := rfl
    rw [hf]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L I)
      (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z
        ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  have h2 : fderiv ℝ (cDerivY u) z 1 = fderiv ℝ (fderiv ℝ u) z 1 I := by
    have hf : cDerivY u = fun w ↦ fderiv ℝ u w I := rfl
    rw [hf]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1)
      (((ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).hasFDerivAt.comp z
        ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  rw [cDerivXY, h1, h2, (hu.isSymmSndFDerivAt (by simp)).eq]

theorem contDiff_cDerivX {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (cDerivX u) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hu.fderiv_right le_rfl)

theorem contDiff_cDerivY {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (cDerivY u) :=
  (ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).contDiff.comp (hu.fderiv_right le_rfl)

theorem contDiff_cAreaElem {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (cAreaElem u) := by
  unfold cAreaElem
  exact ((contDiff_const.add ((contDiff_cDerivX hu).pow 2)).add
    ((contDiff_cDerivY hu).pow 2)).sqrt fun z ↦ by positivity

theorem contDiff_cSqDist {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (cSqDist u) := by
  have hnorm : cSqDist u = fun z ↦ z.re ^ 2 + z.im ^ 2 + u z ^ 2 := by
    ext z; rw [cSqDist, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm]
  exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).add (hu.pow 2)

theorem fderiv_cSqDist_apply {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (cSqDist u) z v = 2 * (z.re * v.re + z.im * v.im + u z * fderiv ℝ u z v) := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    simpa [smul_eq_mul] using (Complex.reCLM.hasFDerivAt (x := z)).pow 2
  have h2 : HasFDerivAt (fun w : ℂ ↦ w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    simpa [smul_eq_mul] using (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  have h3 : HasFDerivAt (fun w : ℂ ↦ u w ^ 2) ((2 * u z) • fderiv ℝ u z) z := by
    simpa [smul_eq_mul] using hu.hasFDerivAt.pow 2
  have hnorm : cSqDist u = fun w ↦ w.re ^ 2 + w.im ^ 2 + u w ^ 2 := by
    ext w; rw [cSqDist, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsum : HasFDerivAt (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 + u w ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM +
        (2 * u z) • fderiv ℝ u z) z :=
    (h1.add h2).add h3
  rw [hnorm, hsum.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem cOriginComp_subset_ball {u : ℂ → ℝ} {r : ℝ} (hr : 0 < r) :
    cOriginComp u r ⊆ ball 0 r := by
  intro z hz
  have hmem : cSqDist u z < r ^ 2 := connectedComponentIn_subset _ _ hz
  rw [mem_ball_zero_iff]
  unfold cSqDist at hmem
  have hle : ‖z‖ ^ 2 < r ^ 2 := by linarith [sq_nonneg (u z)]
  exact (sq_lt_sq₀ (norm_nonneg z) hr.le).mp hle

theorem isOpen_cOriginComp {u : ℂ → ℝ} (hu : Continuous u) (r : ℝ) :
    IsOpen (cOriginComp u r) := by
  have hopen : IsOpen {z : ℂ | cSqDist u z < r ^ 2} :=
    isOpen_lt ((continuous_norm.pow 2).add (hu.pow 2)) continuous_const
  exact hopen.connectedComponentIn

theorem zero_mem_cOriginComp {u : ℂ → ℝ} (hu0 : u 0 = 0) {r : ℝ} (hr : 0 < r) :
    (0 : ℂ) ∈ cOriginComp u r := by
  apply mem_connectedComponentIn
  change ‖(0 : ℂ)‖ ^ 2 + u 0 ^ 2 < r ^ 2
  rw [norm_zero, hu0]; simpa using sq_pos_of_pos hr

theorem cOriginComp_mono {u : ℂ → ℝ} {r₁ r₂ : ℝ} (h1 : 0 < r₁) (hle : r₁ ≤ r₂) :
    cOriginComp u r₁ ⊆ cOriginComp u r₂ :=
  connectedComponentIn_mono 0 fun z (hz : cSqDist u z < r₁ ^ 2) ↦
    hz.trans_le (sq_le_sq₀ h1.le (h1.le.trans hle) |>.mpr hle)

theorem cSqDist_eq_of_mem_frontier_cOriginComp {u : ℂ → ℝ} (hu : Continuous u)
    {r : ℝ} (_hr : 0 < r) {z : ℂ} (hz : z ∈ frontier (cOriginComp u r)) :
    cSqDist u z = r ^ 2 := by
  have hcont : Continuous (cSqDist u) := (continuous_norm.pow 2).add (hu.pow 2)
  have hle : cSqDist u z ≤ r ^ 2 := by
    have hcl : cOriginComp u r ⊆ {w | cSqDist u w ≤ r ^ 2} :=
      fun w hw ↦ show cSqDist u w ≤ r ^ 2 from le_of_lt (connectedComponentIn_subset _ _ hw)
    exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hcl hz.1
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ hz.2 ?_)
  rw [(isOpen_cOriginComp hu r).interior_eq]
  have hopen : IsOpen {w : ℂ | cSqDist u w < r ^ 2} := isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z hlt
  obtain ⟨w, hw_comp, hw_ball⟩ := Metric.mem_closure_iff.mp hz.1 δ hδ
  have hconn : IsConnected (ball z δ) := (convex_ball z δ).isConnected (nonempty_ball.mpr hδ)
  have hsub : ball z δ ⊆ cOriginComp u r := by
    have hcc : ball z δ ⊆ connectedComponentIn {w | cSqDist u w < r ^ 2} w :=
      hconn.isPreconnected.subset_connectedComponentIn (by simpa [dist_comm] using hw_ball) hball
    have heq : connectedComponentIn {w | cSqDist u w < r ^ 2} w = cOriginComp u r :=
      (connectedComponentIn_eq hw_comp).symm
    rwa [heq] at hcc
  exact hsub (mem_ball_self hδ)

theorem exists_mem_cOriginComp {u : ℂ → ℝ} (hu : Continuous u) (z : ℂ) :
    ∃ R > 0, z ∈ cOriginComp u R := by
  have hcont : Continuous (fun t : ℝ ↦ cSqDist u (t • z)) :=
    ((continuous_norm.pow 2).add (hu.pow 2)).comp (continuous_id.smul continuous_const)
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont.continuousOn
  set M := max (cSqDist u (t₀ • z)) 0
  set R := √(M + 1)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = M + 1 := Real.sq_sqrt (by positivity)
  refine ⟨R, hR, ?_⟩
  have hseg : (fun t : ℝ ↦ t • z) '' Icc (0 : ℝ) 1 ⊆ {w | cSqDist u w < R ^ 2} := by
    rintro _ ⟨t, ht, rfl⟩
    change cSqDist u (t • z) < R ^ 2
    rw [hR2]
    calc cSqDist u (t • z) ≤ cSqDist u (t₀ • z) := hmax ht
      _ ≤ M := le_max_left _ _
      _ < M + 1 := lt_add_one M
  have hconn : IsPreconnected ((fun t : ℝ ↦ t • z) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
  have h0mem : (0 : ℂ) ∈ (fun t : ℝ ↦ t • z) '' Icc (0 : ℝ) 1 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hzmem : z ∈ (fun t : ℝ ↦ t • z) '' Icc (0 : ℝ) 1 :=
    ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  exact hconn.subset_connectedComponentIn h0mem hseg hzmem

theorem cOriginArea_mono {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {r₁ r₂ : ℝ} (h1 : 0 < r₁)
    (hle : r₁ ≤ r₂) : cOriginArea u r₁ ≤ cOriginArea u r₂ := by
  have hint : IntegrableOn (cAreaElem u) (cOriginComp u r₂) :=
    ((contDiff_cAreaElem (n := 0) hu).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r₂)).mono_set
      ((cOriginComp_subset_ball (h1.trans_le hle)).trans ball_subset_closedBall)
  exact setIntegral_mono_set hint (Eventually.of_forall fun z ↦ (cAreaElem_pos u z).le)
    (Eventually.of_forall (cOriginComp_mono h1 hle))

theorem cAreaDensity_le_of_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {r₁ r₂ : ℝ} (h1 : 0 < r₁)
    (hle : r₁ ≤ r₂) : cAreaDensity u r₁ ≤ (r₂ / r₁) ^ 2 * cAreaDensity u r₂ := by
  have h2 : 0 < r₂ := h1.trans_le hle
  unfold cAreaDensity
  calc cOriginArea u r₁ / r₁ ^ 2
      ≤ cOriginArea u r₂ / r₁ ^ 2 :=
        div_le_div_of_nonneg_right (cOriginArea_mono hu h1 hle) (sq_nonneg _)
    _ = (r₂ / r₁) ^ 2 * (cOriginArea u r₂ / r₂ ^ 2) := by
        field_simp [h1.ne', h2.ne']

/-- Bridge equivalence `e2c : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`. -/
def e2c : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem e2c_single_zero : e2c (EuclideanSpace.single 0 1) = (1 : ℂ) := by
  change Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 0 1) = 1
  rw [OrthonormalBasis.repr_symm_single]
  simp [Complex.orthonormalBasisOneI]

@[simp] theorem e2c_single_one : e2c (EuclideanSpace.single 1 1) = Complex.I := by
  change Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 1 1) = Complex.I
  rw [OrthonormalBasis.repr_symm_single]
  simp [Complex.orthonormalBasisOneI]

end ComplexGraphQuantities

/-! ### Part 2: Smooth bump mollification on `ℂ` -/

section Mollification

/-- Normalized smooth bump kernel on `ℂ` supported in `ball 0 ε`. -/
def cBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℂ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- Smooth mollification `mollifyC ε hε g = (cBump ε hε).normed volume ⋆ g` on `ℂ`. -/
def mollifyC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (g : ℂ → E) : ℂ → E :=
  ((cBump ε hε).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

theorem contDiff_mollifyC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) {g : ℂ → E} (hg : Continuous g) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyC ε hε g) :=
  ((cBump ε hε).hasCompactSupport_normed).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (cBump ε hε).contDiff_normed hg.locallyIntegrable

theorem hasFDerivAt_mollifyC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) {g : ℂ → E} (hg : ContDiff ℝ 1 g) (z₀ : ℂ) :
    HasFDerivAt (mollifyC ε hε g) (mollifyC ε hε (fderiv ℝ g) z₀) z₀ := by
  set φ := (cBump ε hε).normed volume
  have hφ_cs : HasCompactSupport φ := (cBump ε hε).hasCompactSupport_normed
  have hφ_cont : Continuous φ := ((cBump ε hε).contDiff_normed (n := 1)).continuous
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  set K : Set ℂ := (fun p : ℂ × ℂ ↦ p.1 - p.2) '' (closedBall z₀ 1 ×ˢ tsupport φ)
  have hK : IsCompact K :=
    ((isCompact_closedBall z₀ 1).prod hφ_cs.isCompact).image (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdg_cont.continuousOn
  have h_eq : mollifyC ε hε g = fun z ↦ ∫ t : ℂ, φ t • g (z - t) := by
    ext z; simp only [mollifyC, convolution_def, ContinuousLinearMap.lsmul_apply]; rfl
  have h_eq' : mollifyC ε hε (fderiv ℝ g) z₀ = ∫ t : ℂ, φ t • fderiv ℝ g (z₀ - t) := by
    simp only [mollifyC, convolution_def, ContinuousLinearMap.lsmul_apply]; rfl
  rw [h_eq, h_eq']
  have h1 : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℂ ↦ φ t • g (z - t)) volume :=
    Eventually.of_forall fun z ↦
      (hφ_cont.smul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h2 : Integrable (fun t : ℂ ↦ φ t • g (z₀ - t)) volume := by
    have hcont : Continuous (fun t : ℂ ↦ φ t • g (z₀ - t)) :=
      hφ_cont.smul (hg_cont.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport hφ_cs.smul_right
  have h3 : AEStronglyMeasurable (fun t : ℂ ↦ φ t • fderiv ℝ g (z₀ - t)) volume :=
    (hφ_cont.smul (hdg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound_int : Integrable (fun t : ℂ ↦ ‖φ t‖ * M) volume :=
    (hφ_cont.norm.mul continuous_const).integrable_of_hasCompactSupport (hφ_cs.norm.mul_right)
  have h4 : ∀ᵐ t ∂volume, ∀ z ∈ ball z₀ 1, ‖φ t • fderiv ℝ g (z - t)‖ ≤ ‖φ t‖ * M := by
    refine Eventually.of_forall fun t z hz ↦ ?_
    by_cases ht : t ∈ tsupport φ
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (hM (z - t) ⟨(z, t), ⟨ball_subset_closedBall hz, ht⟩, rfl⟩) (norm_nonneg _)
    · have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
      simp [h0]
  have h5 : ∀ᵐ t ∂volume, ∀ z ∈ ball z₀ 1,
      HasFDerivAt (fun w : ℂ ↦ φ t • g (w - t)) (φ t • fderiv ℝ g (z - t)) z :=
    Eventually.of_forall fun t z _ ↦ by
      have hd1 : HasFDerivAt (fun w : ℂ ↦ g (w - t))
          ((fderiv ℝ g (z - t)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
        ((hg.differentiable one_ne_zero (z - t)).hasFDerivAt).comp z
          ((hasFDerivAt_id z).sub_const t)
      rw [ContinuousLinearMap.comp_id] at hd1
      exact hd1.const_smul (φ t)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ zero_lt_one)
    h1 h2 h3 h4 hbound_int h5

theorem fderiv_mollifyC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) {g : ℂ → E} (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (mollifyC ε hε g) = mollifyC ε hε (fderiv ℝ g) :=
  funext fun z ↦ (hasFDerivAt_mollifyC ε hε hg z).fderiv

theorem dist_mollifyC_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) {g : ℂ → E} (hg : Continuous g) {z₀ : ℂ} {δ : ℝ}
    (h : ∀ z ∈ ball z₀ ε, dist (g z) (g z₀) ≤ δ) :
    dist (mollifyC ε hε g z₀) (g z₀) ≤ δ :=
  (cBump ε hε).dist_normed_convolution_le hg.aestronglyMeasurable (by simpa [cBump] using h)

theorem exists_mollifyC_uniform_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℂ → E} (hg : Continuous g) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
      ∀ z ∈ closedBall (0 : ℂ) R, dist (mollifyC ε hε g z) (g z) ≤ δ := by
  have huc := (isCompact_closedBall (0 : ℂ) (max R 0 + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_dist⟩ := huc δ hδ
  refine ⟨min η 1, lt_min hη zero_lt_one, fun ε hε hεlt z hz ↦ ?_⟩
  refine dist_mollifyC_le ε hε hg fun w hw ↦ (hη_dist w ?_ z ?_ ?_).le
  · rw [mem_closedBall_zero_iff]
    calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_insert' w z
      _ ≤ R + ε := add_le_add (mem_closedBall_zero_iff.mp hz)
          (by simpa [dist_eq_norm] using (mem_ball.mp hw).le)
      _ ≤ max R 0 + 1 := by linarith [le_max_left R 0, min_le_right η 1]
  · exact closedBall_subset_closedBall (by linarith [le_max_left R 0]) hz
  · exact (mem_ball.mp hw).trans (hεlt.trans_le (min_le_left η 1))

end Mollification

/-! ### Part 3: Smooth radial cutoff supported in `Ω₀(u, r₂)` -/

section SmoothCutoff

/-- Auxiliary smooth step function `1 - smoothTransition((t - a) / (b - a))`. -/
def cStepFun (a b t : ℝ) : ℝ := 1 - Real.smoothTransition ((t - a) / (b - a))

/-- Universal derivative bound for `Real.smoothTransition` on `ℝ`. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ M > 0, ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hcont : Continuous (fun s ↦ |deriv Real.smoothTransition s|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont.continuousOn
  refine ⟨max |deriv Real.smoothTransition s₀| 1, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact (hs₀ hs).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition s = 0 := by
      rcases not_and_or.mp hs with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦
            Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦
            Real.smoothTransition.one_of_one_le (le_of_lt hx)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]; positivity

/-- Smooth radial cutoff `ζ(z) = 1_{Ω₀(u, r₂)}(z) * cStepFun (r₁²) ((r₂')²) (F_u(z))`
with `r₁ < r₂' < r₂`. Globally `C²`, compactly supported inside `Ω₀(u, r₂)`. -/
def cRadialCutoff (u : ℂ → ℝ) (r₁ r₂' r₂ : ℝ) (z : ℂ) : ℝ :=
  (cOriginComp u r₂).indicator (fun w ↦ cStepFun (r₁ ^ 2) (r₂' ^ 2) (cSqDist u w)) z

theorem contDiff_cStepFun {a b : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (cStepFun a b) := by
  unfold cStepFun
  exact contDiff_const.sub ((Real.smoothTransition.contDiff).comp
    ((contDiff_id.sub contDiff_const).div_const (b - a)))

theorem cStepFun_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : cStepFun a b t = 1 := by
  have hle : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [cStepFun, Real.smoothTransition.zero_of_nonpos hle]

theorem cStepFun_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : cStepFun a b t = 0 := by
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  simp [cStepFun, Real.smoothTransition.one_of_one_le hge]

theorem cStepFun_mem_Icc (a b t : ℝ) : cStepFun a b t ∈ Icc (0 : ℝ) 1 := by
  unfold cStepFun
  exact ⟨by linarith [Real.smoothTransition.le_one ((t - a) / (b - a))],
    by linarith [Real.smoothTransition.nonneg ((t - a) / (b - a))]⟩

theorem deriv_cStepFun_eq {a b t : ℝ} :
    deriv (cStepFun a b) t = -deriv Real.smoothTransition ((t - a) / (b - a)) / (b - a) := by
  have hd1 : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hd2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - a) / (b - a))) ((t - a) / (b - a)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt (Real.smoothTransition ∘ fun s ↦ (s - a) / (b - a))
      (deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t :=
    hd2.comp t hd1
  have hd : HasDerivAt (cStepFun a b)
      (-(deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a)))) t :=
    hcomp.const_sub (1 : ℝ)
  rw [hd.deriv]; ring

private theorem cRadialCutoff_eventuallyEq_zero_of_notMem {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {r₁ r₂' r₂ : ℝ} (hr₁ : 0 < r₁) (h12' : r₁ < r₂') (h2'2 : r₂' < r₂)
    {z : ℂ} (hz : z ∉ cOriginComp u r₂) :
    cRadialCutoff u r₁ r₂' r₂ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
  have hr₂ : 0 < r₂ := hr₁.trans (h12'.trans h2'2)
  have hsq1 : r₁ ^ 2 < r₂' ^ 2 := (sq_lt_sq₀ hr₁.le (hr₁.le.trans h12'.le)).mpr h12'
  have hsq2 : r₂' ^ 2 < r₂ ^ 2 := (sq_lt_sq₀ (hr₁.le.trans h12'.le) hr₂.le).mpr h2'2
  by_cases hcl : z ∈ closure (cOriginComp u r₂)
  · have hfr : z ∈ frontier (cOriginComp u r₂) :=
      ⟨hcl, by rwa [(isOpen_cOriginComp hu.continuous r₂).interior_eq]⟩
    have hFz : cSqDist u z = r₂ ^ 2 :=
      cSqDist_eq_of_mem_frontier_cOriginComp hu.continuous hr₂ hfr
    have hopen : IsOpen {w : ℂ | r₂' ^ 2 < cSqDist u w} :=
      isOpen_lt continuous_const (contDiff_cSqDist hu).continuous
    refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa [hFz] using hsq2)) fun w hw ↦ ?_
    by_cases hw' : w ∈ cOriginComp u r₂
    · rw [cRadialCutoff, indicator_of_mem hw', cStepFun_eq_zero hsq1 hw.le]
    · rw [cRadialCutoff, indicator_of_notMem hw']
  · exact Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) fun w hw ↦
      indicator_of_notMem (fun hm ↦ hw (subset_closure hm)) _

theorem contDiff_cRadialCutoff {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {r₁ r₂' r₂ : ℝ} (hr₁ : 0 < r₁) (h12' : r₁ < r₂') (h2'2 : r₂' < r₂) :
    ContDiff ℝ 2 (cRadialCutoff u r₁ r₂' r₂) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ cOriginComp u r₂
  · have hev : cRadialCutoff u r₁ r₂' r₂ =ᶠ[𝓝 z]
        fun w ↦ cStepFun (r₁ ^ 2) (r₂' ^ 2) (cSqDist u w) :=
      Filter.eventually_of_mem ((isOpen_cOriginComp hu.continuous r₂).mem_nhds hz)
        fun w hw ↦ indicator_of_mem hw _
    exact ((contDiff_cStepFun.of_le (by simp)).comp
      (contDiff_cSqDist hu)).contDiffAt.congr_of_eventuallyEq hev
  · exact contDiffAt_const.congr_of_eventuallyEq
      (cRadialCutoff_eventuallyEq_zero_of_notMem hu hr₁ h12' h2'2 hz)

theorem hasCompactSupport_cRadialCutoff {u : ℂ → ℝ} {r₁ r₂' r₂ : ℝ} (hr₂ : 0 < r₂) :
    HasCompactSupport (cRadialCutoff u r₁ r₂' r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r₂) ?_
  intro z hz
  have hm : z ∈ cOriginComp u r₂ := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  exact ball_subset_closedBall (cOriginComp_subset_ball hr₂ hm)

theorem cRadialCutoff_eq_one {u : ℂ → ℝ} {r₁ r₂' r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12' : r₁ < r₂') (h2'2 : r₂' < r₂) {z : ℂ} (hz : z ∈ cOriginComp u r₁) :
    cRadialCutoff u r₁ r₂' r₂ z = 1 := by
  rw [cRadialCutoff, indicator_of_mem (cOriginComp_mono hr₁ (h12'.trans h2'2).le hz)]
  have hsq1 : r₁ ^ 2 < r₂' ^ 2 := (sq_lt_sq₀ hr₁.le (hr₁.le.trans h12'.le)).mpr h12'
  exact cStepFun_eq_one hsq1 (connectedComponentIn_subset _ _ hz).le

theorem cInvMetricForm_cSqDist_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (z : ℂ) :
    cInvMetricForm u z (cDerivX (cSqDist u) z) (cDerivY (cSqDist u) z) ≤ 4 * cSqDist u z := by
  have hd : DifferentiableAt ℝ u z := hu.differentiable one_ne_zero z
  have hFx : cDerivX (cSqDist u) z = 2 * (z.re + u z * cDerivX u z) := by
    rw [cDerivX, fderiv_cSqDist_apply hd 1]; simp [cDerivX]
  have hFy : cDerivY (cSqDist u) z = 2 * (z.im + u z * cDerivY u z) := by
    rw [cDerivY, fderiv_cSqDist_apply hd I]; simp [cDerivY]
  rw [cInvMetricForm, hFx, hFy, sq_cAreaElem, cSqDist, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have hden : 0 < 1 + cDerivX u z ^ 2 + cDerivY u z ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hid :
      4 * (z.re * z.re + z.im * z.im + u z ^ 2) * (1 + cDerivX u z ^ 2 + cDerivY u z ^ 2) -
        ((1 + cDerivY u z ^ 2) * (2 * (z.re + u z * cDerivX u z)) ^ 2 -
          2 * cDerivX u z * cDerivY u z * (2 * (z.re + u z * cDerivX u z)) *
            (2 * (z.im + u z * cDerivY u z)) +
          (1 + cDerivX u z ^ 2) * (2 * (z.im + u z * cDerivY u z)) ^ 2) =
      4 * (u z - z.re * cDerivX u z - z.im * cDerivY u z) ^ 2 := by ring
  linarith [sq_nonneg (u z - z.re * cDerivX u z - z.im * cDerivY u z)]

theorem cInvMetricForm_cRadialCutoff_le {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {r₁ r₂' r₂ M : ℝ} (hr₁ : 0 < r₁) (h12' : r₁ < r₂') (h2'2 : r₂' < r₂)
    (hM : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M) (z : ℂ) :
    cInvMetricForm u z (cDerivX (cRadialCutoff u r₁ r₂' r₂) z)
      (cDerivY (cRadialCutoff u r₁ r₂' r₂) z) ≤
      (2 * M * r₂' / (r₂' ^ 2 - r₁ ^ 2)) ^ 2 := by
  have hr₂ : 0 < r₂ := hr₁.trans (h12'.trans h2'2)
  have hsq1 : r₁ ^ 2 < r₂' ^ 2 := (sq_lt_sq₀ hr₁.le (hr₁.le.trans h12'.le)).mpr h12'
  have hsq2 : r₂' ^ 2 < r₂ ^ 2 := (sq_lt_sq₀ (hr₁.le.trans h12'.le) hr₂.le).mpr h2'2
  have hzero_case : cDerivX (cRadialCutoff u r₁ r₂' r₂) z = 0 →
      cDerivY (cRadialCutoff u r₁ r₂' r₂) z = 0 →
      cInvMetricForm u z (cDerivX (cRadialCutoff u r₁ r₂' r₂) z)
        (cDerivY (cRadialCutoff u r₁ r₂' r₂) z) ≤ (2 * M * r₂' / (r₂' ^ 2 - r₁ ^ 2)) ^ 2 := by
    intro hx hy; rw [hx, hy, cInvMetricForm]; simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_self, add_zero, zero_div]; positivity
  by_cases hz : z ∈ cOriginComp u r₂
  · have hev : cRadialCutoff u r₁ r₂' r₂ =ᶠ[𝓝 z]
        fun w ↦ cStepFun (r₁ ^ 2) (r₂' ^ 2) (cSqDist u w) :=
      Filter.eventually_of_mem ((isOpen_cOriginComp hu.continuous r₂).mem_nhds hz)
        fun w hw ↦ indicator_of_mem hw _
    by_cases hgt : r₂' ^ 2 < cSqDist u z
    · have hopen : IsOpen {w : ℂ | r₂' ^ 2 < cSqDist u w} :=
        isOpen_lt continuous_const (contDiff_cSqDist hu).continuous
      have hev0 : cRadialCutoff u r₁ r₂' r₂ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev, hopen.mem_nhds hgt] with w hw1 hw2
        rw [hw1, cStepFun_eq_zero hsq1 hw2.le]
      exact hzero_case (by rw [cDerivX, hev0.fderiv_eq]; simp)
        (by rw [cDerivY, hev0.fderiv_eq]; simp)
    · push Not at hgt
      have hdF : DifferentiableAt ℝ (cSqDist u) z :=
        ((contDiff_cSqDist hu).differentiable (by simp)) z
      have hds : HasDerivAt (cStepFun (r₁ ^ 2) (r₂' ^ 2))
          (deriv (cStepFun (r₁ ^ 2) (r₂' ^ 2)) (cSqDist u z)) (cSqDist u z) :=
        ((contDiff_cStepFun.differentiable (by simp)) _).hasDerivAt
      have hchain : fderiv ℝ (cRadialCutoff u r₁ r₂' r₂) z =
          deriv (cStepFun (r₁ ^ 2) (r₂' ^ 2)) (cSqDist u z) • fderiv ℝ (cSqDist u) z := by
        rw [hev.fderiv_eq]
        exact (hds.comp_hasFDerivAt z hdF.hasFDerivAt).fderiv
      set c := deriv (cStepFun (r₁ ^ 2) (r₂' ^ 2)) (cSqDist u z)
      have hx : cDerivX (cRadialCutoff u r₁ r₂' r₂) z = c * cDerivX (cSqDist u) z := by
        simp [cDerivX, hchain, c]
      have hy : cDerivY (cRadialCutoff u r₁ r₂' r₂) z = c * cDerivY (cSqDist u) z := by
        simp [cDerivY, hchain, c]
      have hscale : cInvMetricForm u z (c * cDerivX (cSqDist u) z) (c * cDerivY (cSqDist u) z) =
          c ^ 2 * cInvMetricForm u z (cDerivX (cSqDist u) z) (cDerivY (cSqDist u) z) := by
        rw [cInvMetricForm, cInvMetricForm]; ring
      rw [hx, hy, hscale]
      have hc_bound : |c| ≤ M / (r₂' ^ 2 - r₁ ^ 2) := by
        rw [show c = -deriv Real.smoothTransition ((cSqDist u z - r₁ ^ 2) / (r₂' ^ 2 - r₁ ^ 2)) /
            (r₂' ^ 2 - r₁ ^ 2) from deriv_cStepFun_eq, abs_div, abs_neg,
          abs_of_pos (sub_pos.mpr hsq1)]
        exact div_le_div_of_nonneg_right (hM _) (sub_pos.mpr hsq1).le
      have hc2 : c ^ 2 ≤ (M / (r₂' ^ 2 - r₁ ^ 2)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq₀ (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (hM 0))
          (sub_pos.mpr hsq1).le) |>.mpr hc_bound
      have hF4 := (cInvMetricForm_cSqDist_le (hu.of_le (by norm_num)) z).trans
        (mul_le_mul_of_nonneg_left hgt (by norm_num))
      calc c ^ 2 * cInvMetricForm u z (cDerivX (cSqDist u) z) (cDerivY (cSqDist u) z)
          ≤ (M / (r₂' ^ 2 - r₁ ^ 2)) ^ 2 * (4 * r₂' ^ 2) :=
            mul_le_mul hc2 hF4 (cInvMetricForm_nonneg _ _ _ _) (sq_nonneg _)
        _ = (2 * M * r₂' / (r₂' ^ 2 - r₁ ^ 2)) ^ 2 := by ring
  · have hev0 := cRadialCutoff_eventuallyEq_zero_of_notMem hu hr₁ h12' h2'2 hz
    exact hzero_case (by rw [cDerivX, hev0.fderiv_eq]; simp)
      (by rw [cDerivY, hev0.fderiv_eq]; simp)

theorem cRadialCutoff_mem_Icc (u : ℂ → ℝ) (r₁ r₂' r₂ : ℝ) (z : ℂ) :
    cRadialCutoff u r₁ r₂' r₂ z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ cOriginComp u r₂
  · rw [cRadialCutoff, indicator_of_mem hz]; exact cStepFun_mem_Icc _ _ _
  · rw [cRadialCutoff, indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩

theorem cRadialCutoff_eq_zero_of_notMem {u : ℂ → ℝ} {r₁ r₂' r₂ : ℝ} {z : ℂ}
    (hz : z ∉ cOriginComp u r₂) : cRadialCutoff u r₁ r₂' r₂ z = 0 :=
  indicator_of_notMem hz _

theorem cRadialCutoff_deriv_eq_zero_of_mem_cOriginComp {u : ℂ → ℝ} (hu : Continuous u)
    {r₁ r₂' r₂ : ℝ} (hr₁ : 0 < r₁) (h12' : r₁ < r₂') (h2'2 : r₂' < r₂)
    {z : ℂ} (hz : z ∈ cOriginComp u r₁) :
    cDerivX (cRadialCutoff u r₁ r₂' r₂) z = 0 ∧ cDerivY (cRadialCutoff u r₁ r₂' r₂) z = 0 := by
  have hev : cRadialCutoff u r₁ r₂' r₂ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_cOriginComp hu r₁).mem_nhds hz) fun w hw ↦
      cRadialCutoff_eq_one hr₁ h12' h2'2 hw
  exact ⟨by rw [cDerivX, hev.fderiv_eq]; simp, by rw [cDerivY, hev.fderiv_eq]; simp⟩

theorem cRadialCutoff_deriv_eq_zero_of_notMem {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    {r₁ r₂' r₂ : ℝ} (hr₁ : 0 < r₁) (h12' : r₁ < r₂') (h2'2 : r₂' < r₂)
    {z : ℂ} (hz : z ∉ cOriginComp u r₂) :
    cDerivX (cRadialCutoff u r₁ r₂' r₂) z = 0 ∧ cDerivY (cRadialCutoff u r₁ r₂' r₂) z = 0 := by
  have hev0 := cRadialCutoff_eventuallyEq_zero_of_notMem hu hr₁ h12' h2'2 hz
  exact ⟨by rw [cDerivX, hev0.fderiv_eq]; simp, by rw [cDerivY, hev0.fderiv_eq]; simp⟩

end SmoothCutoff

end TauCeti
