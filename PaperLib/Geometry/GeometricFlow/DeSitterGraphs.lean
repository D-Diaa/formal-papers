module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# De Sitter Spacelike Graphs: Homogeneous Extensions, Charts, and Weingarten Intertwining

Constructs smooth degree-$0$ homogeneous ambient extensions on $\mathbb{R}^{n+1} \setminus \{0\}$
of the position map $Y$, spherical gradient, tilt factor $v$, future-directed timelike unit normal
$\nu$, and normal parallel family $Z_s = Y + s\nu$ for a smooth spacelike radial graph
$\rho \colon \mathbb{S}^n \to (0, \infty)$ in de Sitter space $\mathbb{S}_+^{n,1}$, proves the
existence of local Lorentz-orthonormal graph charts at every $\theta \in \mathbb{S}^n$, and
establishes the Weingarten intertwining relation $D\tilde{\nu} = D\tilde{Y} \circ W$ (all under
standard Lean axioms).

## Main declarations

* **Degree-$0$ homogeneous ambient extensions**: `PaperLib.SpaceForm.dsExtY`,
  `PaperLib.SpaceForm.dsExtGrad`, `PaperLib.SpaceForm.dsExtTilt`, `PaperLib.SpaceForm.dsExtNu`,
  `PaperLib.SpaceForm.dsExtZ`.
* **Sphere agreement and tilt positivity**: `PaperLib.SpaceForm.dsExtY_sphere`,
  `PaperLib.SpaceForm.dsExtTilt_sphere`, `PaperLib.SpaceForm.dsExtNu_sphere`,
  `PaperLib.SpaceForm.dsExtTilt_pos`.
* **Smoothness (single graph and smooth 1-parameter family)**:
  `PaperLib.SpaceForm.contDiffOn_dsExtY`, `PaperLib.SpaceForm.contDiffOn_dsExtNu`,
  `PaperLib.SpaceForm.contDiffOn_dsExtZ`, `PaperLib.SpaceForm.contDiffOn_dsExtY_family`,
  `PaperLib.SpaceForm.contDiffOn_dsExtNu_family`, `PaperLib.SpaceForm.contDiffOn_dsExtZ_family`.
* **Lorentzian orthogonality and tangential derivative**:
  `PaperLib.SpaceForm.lorentzForm_dsExtY_self`, `PaperLib.SpaceForm.lorentzForm_dsExtNu_self`,
  `PaperLib.SpaceForm.lorentzForm_dsExtY_dsExtNu`,
  `PaperLib.SpaceForm.lorentzForm_dsExtNu_fderiv_dsExtY`,
  `PaperLib.SpaceForm.lorentzForm_dsExtY_fderiv_dsExtY`,
  `PaperLib.SpaceForm.lorentzForm_dsExtNu_fderiv_dsExtNu`,
  `PaperLib.SpaceForm.lorentzForm_dsExtY_fderiv_dsExtNu`,
  `PaperLib.SpaceForm.fderiv_dsExtY_sphere_orth`.
* **Local Lorentz-orthonormal charts and Weingarten intertwining**:
  `PaperLib.SpaceForm.exists_isDeSitterGraphChart`,
  `PaperLib.SpaceForm.dsExt_weingarten_intertwine`.

## References

* C. Gerhardt, *Curvature Problems*, Series in Geometry and Topology, Vol. 39,
  International Press, 2006.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*,
  Pure and Applied Mathematics, Vol. 103, Academic Press, 1983.
-/

public section
noncomputable section

open Filter Function Metric Module Set TauCeti
open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Degree-0 Homogeneous Ambient Extensions -/

/-- Degree-$0$ homogeneous ambient extension of the de Sitter graph position map
$\tilde{Y}(x) = (\sinh \tilde{\rho}(x), (\cosh \tilde{\rho}(x)) \|x\|^{-1} x)$. -/
@[expose] def dsExtY {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) : SpaceForm.DeSitterAmbient n :=
  (Real.sinh (SpaceForm.sphereRadialExt ρ x),
    Real.cosh (SpaceForm.sphereRadialExt ρ x) • (‖x‖⁻¹ • x))

/-- Degree-$0$ homogeneous ambient extension of the spherical gradient
$\tilde{g}(x) = \|x\|\, \nabla \tilde{\rho}(x)$. -/
@[expose] def dsExtGrad {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) : SpaceForm.EuclideanAmbient n :=
  ‖x‖ • (InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm
    (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x)

/-- Degree-$0$ homogeneous ambient extension of the de Sitter spacelike tilt factor
$\tilde{v}(x) = \sqrt{1 - \langle \tilde{g}(x), \tilde{g}(x) \rangle / \cosh^2 \tilde{\rho}(x)}$.
-/
@[expose] def dsExtTilt {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) : ℝ :=
  Real.sqrt (1 - ⟪dsExtGrad ρ x, dsExtGrad ρ x⟫ /
    Real.cosh (SpaceForm.sphereRadialExt ρ x) ^ 2)

/-- Degree-$0$ homogeneous ambient extension of the future-directed timelike unit normal
$\tilde{\nu}(x) = \tilde{v}(x)^{-1} (\cosh \tilde{\rho}(x),
\sinh \tilde{\rho}(x) \|x\|^{-1} x + \cosh^{-1} \tilde{\rho}(x)\, \tilde{g}(x))$. -/
@[expose] def dsExtNu {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) : SpaceForm.DeSitterAmbient n :=
  (dsExtTilt ρ x)⁻¹ •
    (Real.cosh (SpaceForm.sphereRadialExt ρ x),
      Real.sinh (SpaceForm.sphereRadialExt ρ x) • (‖x‖⁻¹ • x) +
        (Real.cosh (SpaceForm.sphereRadialExt ρ x))⁻¹ • dsExtGrad ρ x)

/-- Degree-$0$ homogeneous ambient extension of the normal parallel map
$\tilde{Z}_s(x) = \tilde{Y}(x) + s\, \tilde{\nu}(x)$. -/
@[expose] def dsExtZ {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (s : ℝ) (x : SpaceForm.EuclideanAmbient n) : SpaceForm.DeSitterAmbient n :=
  dsExtY ρ x + s • dsExtNu ρ x

/-- Definitional formula for `dsExtY`. -/
theorem dsExtY_def {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) :
    dsExtY ρ x = (Real.sinh (SpaceForm.sphereRadialExt ρ x),
      Real.cosh (SpaceForm.sphereRadialExt ρ x) • (‖x‖⁻¹ • x)) := rfl

/-- Definitional formula for `dsExtGrad`. -/
theorem dsExtGrad_def {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) :
    dsExtGrad ρ x = ‖x‖ • (InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) := rfl

/-- Definitional formula for `dsExtTilt`. -/
theorem dsExtTilt_def {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) :
    dsExtTilt ρ x = Real.sqrt (1 - ⟪dsExtGrad ρ x, dsExtGrad ρ x⟫ /
      Real.cosh (SpaceForm.sphereRadialExt ρ x) ^ 2) := rfl

/-- Definitional formula for `dsExtNu`. -/
theorem dsExtNu_def {n : ℕ} (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (x : SpaceForm.EuclideanAmbient n) :
    dsExtNu ρ x = (dsExtTilt ρ x)⁻¹ •
      (Real.cosh (SpaceForm.sphereRadialExt ρ x),
        Real.sinh (SpaceForm.sphereRadialExt ρ x) • (‖x‖⁻¹ • x) +
          (Real.cosh (SpaceForm.sphereRadialExt ρ x))⁻¹ • dsExtGrad ρ x) := rfl

/-! ### 2. Sphere Agreement, Homogeneity, and Tilt Positivity -/

/-- On the unit sphere $\mathbb{S}^n$, `dsExtY ρ` agrees with `SpaceForm.deSitterCoordPt`. -/
@[simp] theorem dsExtY_sphere {n : ℕ}
    (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    dsExtY ρ (θ : SpaceForm.EuclideanAmbient n) = SpaceForm.deSitterCoordPt (ρ θ) θ := by
  simp [dsExtY, SpaceForm.deSitterCoordPt_def, norm_eq_of_mem_sphere θ]

/-- On the unit sphere $\mathbb{S}^n$, `dsExtTilt ρ` agrees with `SpaceForm.deSitterTilt`. -/
@[simp] theorem dsExtTilt_sphere {n : ℕ}
    (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    dsExtTilt ρ (θ : SpaceForm.EuclideanAmbient n) = SpaceForm.deSitterTilt ρ θ := by
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  rw [dsExtTilt, SpaceForm.deSitterTilt_def, SpaceForm.sphereRadialExt_of_mem_sphere,
    SpaceForm.sphereGradNorm_def, div_pow, real_inner_self_eq_norm_sq]
  simp [dsExtGrad, hθn]

/-- On the unit sphere $\mathbb{S}^n$, `dsExtNu ρ` agrees with
`SpaceForm.deSitterGraphUnitNormal`. -/
@[simp] theorem dsExtNu_sphere {n : ℕ}
    (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n) = SpaceForm.deSitterGraphUnitNormal ρ θ := by
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  rw [dsExtNu, dsExtTilt_sphere, SpaceForm.deSitterGraphUnitNormal_def,
    SpaceForm.sphereRadialExt_of_mem_sphere]
  simp [dsExtGrad, hθn]

private lemma unitDir_mem_sphere {n : ℕ} {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma sphereRadialExt_smul {n : ℕ}
    (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ)
    {r : ℝ} (hr : 0 < r) {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    SpaceForm.sphereRadialExt ρ (r • x) = SpaceForm.sphereRadialExt ρ x := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  rw [SpaceForm.sphereRadialExt_def, SpaceForm.sphereRadialExt_def]
  simp only [hrx, hx, ↓reduceDIte]
  congr 1
  ext1
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
  have h1 : r⁻¹ * ‖x‖⁻¹ * r = ‖x‖⁻¹ := by field_simp [hr.ne']
  rw [h1]

private lemma fderiv_sphereRadialExt_smul {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {r : ℝ} (hr : 0 < r) {y : SpaceForm.EuclideanAmbient n} (hy : y ≠ 0) :
    fderiv ℝ (SpaceForm.sphereRadialExt ρ) (r • y) =
      r⁻¹ • fderiv ℝ (SpaceForm.sphereRadialExt ρ) y := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have hcd : DifferentiableAt ℝ (SpaceForm.sphereRadialExt ρ) (r • y) :=
    (hρ.1.contDiffAt (isOpen_ne.mem_nhds hry)).differentiableAt (by simp)
  have heq : (fun z ↦ SpaceForm.sphereRadialExt ρ (r • z)) =ᶠ[𝓝 y]
      SpaceForm.sphereRadialExt ρ := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact sphereRadialExt_smul ρ hr hz
  have hcomp : HasFDerivAt (fun z ↦ SpaceForm.sphereRadialExt ρ (r • z))
      ((fderiv ℝ (SpaceForm.sphereRadialExt ρ) (r • y)).comp
        (r • ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n))) y := by
    have h1 := hcd.hasFDerivAt
    have h2 : HasFDerivAt (fun z : SpaceForm.EuclideanAmbient n ↦ r • z)
        (r • ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n)) y :=
      (hasFDerivAt_id y).const_smul r
    exact h1.comp y h2
  have hderiv : fderiv ℝ (SpaceForm.sphereRadialExt ρ) y =
      r • fderiv ℝ (SpaceForm.sphereRadialExt ρ) (r • y) := by
    rw [← heq.fderiv_eq, hcomp.fderiv]
    ext v
    simp
  rw [hderiv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private lemma dsExtGrad_eq_unitDir {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    dsExtGrad ρ x = dsExtGrad ρ (‖x‖⁻¹ • x) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu_ne : ‖x‖⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hnx.ne') hx
  have hnu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hx_eq : ‖x‖ • (‖x‖⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hf := fderiv_sphereRadialExt_smul hρ hnx hu_ne
  rw [hx_eq] at hf
  rw [dsExtGrad, dsExtGrad, hnu, one_smul, hf, map_smul, smul_smul,
    mul_inv_cancel₀ hnx.ne', one_smul]

private lemma dsExtTilt_radicand_pos {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    0 < 1 - ⟪dsExtGrad ρ x, dsExtGrad ρ x⟫ /
      Real.cosh (SpaceForm.sphereRadialExt ρ x) ^ 2 := by
  set θx : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 :=
    ⟨‖x‖⁻¹ • x, unitDir_mem_sphere hx⟩
  have hrad : SpaceForm.sphereRadialExt ρ x = ρ θx := by
    rw [SpaceForm.sphereRadialExt_def]
    simp only [hx, ↓reduceDIte]
    rfl
  have hgn : ‖dsExtGrad ρ x‖ = SpaceForm.sphereGradNorm ρ θx := by
    rw [dsExtGrad_eq_unitDir hρ hx, dsExtGrad, norm_eq_of_mem_sphere θx, one_smul,
      LinearIsometryEquiv.norm_map, SpaceForm.sphereGradNorm_def]
  have hlt : SpaceForm.sphereGradNorm ρ θx < Real.cosh (ρ θx) := (hρ.2 θx).2
  have hgn_nn : 0 ≤ SpaceForm.sphereGradNorm ρ θx := norm_nonneg _
  have hc_pos : 0 < Real.cosh (ρ θx) := Real.cosh_pos _
  have hsq : ⟪dsExtGrad ρ x, dsExtGrad ρ x⟫ < Real.cosh (ρ θx) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hgn]
    nlinarith
  rw [hrad, sub_pos, div_lt_one (sq_pos_of_pos hc_pos)]
  exact hsq

/-- For a smooth spacelike de Sitter graph, the extended tilt factor `dsExtTilt ρ x` is strictly
positive on $\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem dsExtTilt_pos {n : ℕ} {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    0 < dsExtTilt ρ x :=
  Real.sqrt_pos.mpr (dsExtTilt_radicand_pos hρ hx)

private lemma fderiv_sphereRadialExt_self {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    fderiv ℝ (SpaceForm.sphereRadialExt ρ) x x = 0 := by
  have hdiff : DifferentiableAt ℝ (SpaceForm.sphereRadialExt ρ) x :=
    (hρ.1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ ↦ SpaceForm.sphereRadialExt ρ (t • x))
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x x) 1 := by
    have h1 : HasFDerivAt (SpaceForm.sphereRadialExt ρ)
        (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact hdiff.hasFDerivAt
    exact h1.comp_hasDerivAt 1 hline
  have hconst : (fun t : ℝ ↦ SpaceForm.sphereRadialExt ρ (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ SpaceForm.sphereRadialExt ρ x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact sphereRadialExt_smul ρ ht hx
  have h0 : deriv (fun t : ℝ ↦ SpaceForm.sphereRadialExt ρ (t • x)) 1 = 0 := by
    rw [hconst.deriv_eq, deriv_const]
  rw [← hcomp.deriv, h0]

private lemma inner_dsExtGrad_self {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    ⟪dsExtGrad ρ x, x⟫ = 0 := by
  rw [dsExtGrad, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    fderiv_sphereRadialExt_self hρ hx, mul_zero]

private lemma inner_dsExtGrad_unitDir {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    ⟪dsExtGrad ρ x, ‖x‖⁻¹ • x⟫ = 0 := by
  rw [real_inner_smul_right, inner_dsExtGrad_self hρ hx, mul_zero]

/-! ### 3. Smoothness for Single Graphs and Smooth 1-Parameter Families -/

private lemma contDiffOn_unitDir {n : ℕ} :
    ContDiffOn ℝ ⊤ (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖⁻¹ • x) {x | x ≠ 0} := fun x hx ↦ by
  have hx' : x ≠ 0 := hx
  exact (((contDiffAt_id.norm ℝ hx').inv (norm_ne_zero_iff.mpr hx')).smul
    contDiffAt_id).contDiffWithinAt

/-- Smoothness of the homogeneous position extension `dsExtY ρ` on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contDiffOn_dsExtY {n : ℕ} {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) :
    ContDiffOn ℝ ⊤ (dsExtY ρ) {x | x ≠ 0} := by
  refine (Real.contDiff_sinh.comp_contDiffOn hρ.1).prodMk ?_
  exact (Real.contDiff_cosh.comp_contDiffOn hρ.1).smul contDiffOn_unitDir

private lemma contDiffOn_dsExtGrad {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) :
    ContDiffOn ℝ ⊤ (dsExtGrad ρ) {x | x ≠ 0} := by
  have hfd : ContDiffOn ℝ ⊤ (fderivWithin ℝ (SpaceForm.sphereRadialExt ρ) {x | x ≠ 0})
      {x | x ≠ 0} :=
    hρ.1.fderivWithin isOpen_ne.uniqueDiffOn (by simp)
  have hfd' : ContDiffOn ℝ ⊤ (fderiv ℝ (SpaceForm.sphereRadialExt ρ)) {x | x ≠ 0} := by
    refine hfd.congr fun x hx ↦ ?_
    exact (fderivWithin_of_isOpen isOpen_ne hx).symm
  have hdual : ContDiff ℝ ⊤
      ((InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm.toContinuousLinearEquiv :
        (SpaceForm.EuclideanAmbient n →L[ℝ] ℝ) → SpaceForm.EuclideanAmbient n) :=
    (InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm.toContinuousLinearEquiv
      |>.contDiff
  have hnorm : ContDiffOn ℝ ⊤ (fun x : SpaceForm.EuclideanAmbient n ↦ ‖x‖) {x | x ≠ 0} :=
    fun x hx ↦ (contDiffAt_id.norm ℝ hx).contDiffWithinAt
  exact hnorm.smul (hdual.comp_contDiffOn hfd')

private lemma contDiffOn_dsExtTilt {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) :
    ContDiffOn ℝ ⊤ (dsExtTilt ρ) {x | x ≠ 0} := by
  have hg := contDiffOn_dsExtGrad hρ
  have hrad : ContDiffOn ℝ ⊤
      (fun x ↦ 1 - ⟪dsExtGrad ρ x, dsExtGrad ρ x⟫ /
        Real.cosh (SpaceForm.sphereRadialExt ρ x) ^ 2) {x | x ≠ 0} := by
    refine contDiffOn_const.sub ((hg.inner ℝ hg).div ?_ ?_)
    · exact (Real.contDiff_cosh.comp_contDiffOn hρ.1).pow 2
    · intro x _; exact pow_ne_zero 2 (Real.cosh_pos _).ne'
  intro x hx
  have hpos := dsExtTilt_radicand_pos hρ hx
  exact ((hrad.contDiffAt (isOpen_ne.mem_nhds hx)).sqrt hpos.ne').contDiffWithinAt

/-- Smoothness of the homogeneous unit normal extension `dsExtNu ρ` on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contDiffOn_dsExtNu {n : ℕ} {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) :
    ContDiffOn ℝ ⊤ (dsExtNu ρ) {x | x ≠ 0} := by
  have hinv_t : ContDiffOn ℝ ⊤ (fun x ↦ (dsExtTilt ρ x)⁻¹) {x | x ≠ 0} :=
    (contDiffOn_dsExtTilt hρ).inv fun x hx ↦ (dsExtTilt_pos hρ hx).ne'
  have hcosh : ContDiffOn ℝ ⊤ (fun x ↦ Real.cosh (SpaceForm.sphereRadialExt ρ x)) {x | x ≠ 0} :=
    Real.contDiff_cosh.comp_contDiffOn hρ.1
  have hsinh : ContDiffOn ℝ ⊤ (fun x ↦ Real.sinh (SpaceForm.sphereRadialExt ρ x)) {x | x ≠ 0} :=
    Real.contDiff_sinh.comp_contDiffOn hρ.1
  have hinv_c : ContDiffOn ℝ ⊤ (fun x ↦ (Real.cosh (SpaceForm.sphereRadialExt ρ x))⁻¹)
      {x | x ≠ 0} :=
    hcosh.inv fun x _ ↦ (Real.cosh_pos _).ne'
  exact hinv_t.smul (hcosh.prodMk ((hsinh.smul contDiffOn_unitDir).add
    (hinv_c.smul (contDiffOn_dsExtGrad hρ))))

/-- Smoothness of the homogeneous normal parallel extension `dsExtZ ρ s` on
$\mathbb{R}^{n+1} \setminus \{0\}$. -/
theorem contDiffOn_dsExtZ {n : ℕ} {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ) (s : ℝ) :
    ContDiffOn ℝ ⊤ (dsExtZ ρ s) {x | x ≠ 0} :=
  (contDiffOn_dsExtY hρ).add ((contDiffOn_dsExtNu hρ).const_smul s)

/-- Joint smoothness of `(t, x) ↦ dsExtY (ρ t) x` along a smooth 1-parameter family of de Sitter
graphs. -/
theorem contDiffOn_dsExtY_family {n : ℕ} {I : Set ℝ}
    {ρ : ℝ → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hfam : SpaceForm.IsSmoothDeSitterFamily I ρ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ dsExtY (ρ q.1) q.2)
      (I ×ˢ {x | x ≠ 0}) := by
  have hu : ContDiffOn ℝ ⊤
      (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ ‖q.2‖⁻¹ • q.2) (I ×ˢ {x | x ≠ 0}) :=
    contDiffOn_unitDir.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  exact (Real.contDiff_sinh.comp_contDiffOn hfam.1).prodMk
    ((Real.contDiff_cosh.comp_contDiffOn hfam.1).smul hu)

/-- Joint smoothness of `(t, x) ↦ dsExtNu (ρ t) x` along a smooth 1-parameter family of de Sitter
graphs over a set `I` with `UniqueDiffOn ℝ I`. -/
theorem contDiffOn_dsExtNu_family {n : ℕ} {I : Set ℝ} (huniqI : UniqueDiffOn ℝ I)
    {ρ : ℝ → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hfam : SpaceForm.IsSmoothDeSitterFamily I ρ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ dsExtNu (ρ q.1) q.2)
      (I ×ˢ {x | x ≠ 0}) := by
  let E := SpaceForm.EuclideanAmbient n
  let D : Set (ℝ × E) := I ×ˢ {x | x ≠ 0}
  let F : ℝ × E → ℝ := fun q ↦ SpaceForm.sphereRadialExt (ρ q.1) q.2
  have huniqD : UniqueDiffOn ℝ D := huniqI.prod isOpen_ne.uniqueDiffOn
  have hF_fd : ContDiffOn ℝ ⊤ (fderivWithin ℝ F D) D :=
    hfam.1.fderivWithin huniqD (by simp)
  let inr : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let compInr : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inr
  have hfd_eq : ∀ q ∈ D,
      fderiv ℝ (SpaceForm.sphereRadialExt (ρ q.1)) q.2 = compInr (fderivWithin ℝ F D q) := by
    intro q hq
    have hDF : HasFDerivWithinAt F (fderivWithin ℝ F D q) D q :=
      ((hfam.1 q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt
    let ι : E → ℝ × E := fun y ↦ (q.1, y)
    have hDι : HasFDerivWithinAt ι inr {y | y ≠ 0} q.2 :=
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt
    have hmaps : MapsTo ι {y | y ≠ 0} D := fun y hy ↦ ⟨hq.1, hy⟩
    have hcomp : HasFDerivWithinAt (F ∘ ι) ((fderivWithin ℝ F D q).comp inr) {y | y ≠ 0} q.2 :=
      hDF.comp q.2 hDι hmaps
    have hfull : HasFDerivAt (SpaceForm.sphereRadialExt (ρ q.1))
        ((fderivWithin ℝ F D q).comp inr) q.2 :=
      hcomp.hasFDerivAt (isOpen_ne.mem_nhds hq.2)
    exact hfull.fderiv
  have hfd_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × E ↦ fderiv ℝ (SpaceForm.sphereRadialExt (ρ q.1)) q.2) D :=
    (compInr.contDiff.comp_contDiffOn hF_fd).congr hfd_eq
  have hnorm : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ ‖q.2‖) D := fun q hq ↦
    ((contDiffAt_snd (F := E)).norm ℝ hq.2).contDiffWithinAt
  have hdual : ContDiff ℝ ⊤
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv : (E →L[ℝ] ℝ) → E) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff
  have hgrad : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ dsExtGrad (ρ q.1) q.2) D :=
    hnorm.smul (hdual.comp_contDiffOn hfd_cd)
  have hcosh : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ Real.cosh (F q)) D :=
    Real.contDiff_cosh.comp_contDiffOn hfam.1
  have hsinh : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ Real.sinh (F q)) D :=
    Real.contDiff_sinh.comp_contDiffOn hfam.1
  have hrad : ContDiffOn ℝ ⊤
      (fun q : ℝ × E ↦ 1 - ⟪dsExtGrad (ρ q.1) q.2, dsExtGrad (ρ q.1) q.2⟫ /
        Real.cosh (F q) ^ 2) D :=
    contDiffOn_const.sub ((hgrad.inner ℝ hgrad).div (hcosh.pow 2)
      fun q _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
  have htilt : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ dsExtTilt (ρ q.1) q.2) D := by
    intro q hq
    have hpos := dsExtTilt_radicand_pos (hfam.2 q.1 hq.1) hq.2
    exact (hrad q hq).sqrt hpos.ne'
  have hinv_t : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ (dsExtTilt (ρ q.1) q.2)⁻¹) D :=
    htilt.inv fun q hq ↦ (dsExtTilt_pos (hfam.2 q.1 hq.1) hq.2).ne'
  have hinv_c : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ (Real.cosh (F q))⁻¹) D :=
    hcosh.inv fun q _ ↦ (Real.cosh_pos _).ne'
  have hu : ContDiffOn ℝ ⊤ (fun q : ℝ × E ↦ ‖q.2‖⁻¹ • q.2) D :=
    contDiffOn_unitDir.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  exact hinv_t.smul (hcosh.prodMk ((hsinh.smul hu).add (hinv_c.smul hgrad)))

/-- Joint smoothness of `(t, x) ↦ dsExtZ (ρ t) s x` along a smooth 1-parameter family of de Sitter
graphs over a set `I` with `UniqueDiffOn ℝ I`. -/
theorem contDiffOn_dsExtZ_family {n : ℕ} {I : Set ℝ} (huniqI : UniqueDiffOn ℝ I)
    {ρ : ℝ → Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hfam : SpaceForm.IsSmoothDeSitterFamily I ρ) (s : ℝ) :
    ContDiffOn ℝ ⊤
      (fun q : ℝ × SpaceForm.EuclideanAmbient n ↦ dsExtZ (ρ q.1) s q.2)
      (I ×ˢ {x | x ≠ 0}) :=
  (contDiffOn_dsExtY_family hfam).add ((contDiffOn_dsExtNu_family huniqI hfam).const_smul s)

/-! ### 4. Lorentzian Orthogonality and Tangential Derivative -/

/-- For `x ≠ 0`, `dsExtY ρ x` is unit spacelike:
$\langle \tilde{Y}(x), \tilde{Y}(x) \rangle_L = 1$. -/
theorem lorentzForm_dsExtY_self {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    TauCeti.lorentzForm (dsExtY ρ x) (dsExtY ρ x) = 1 := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [dsExtY, TauCeti.lorentzForm_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  linarith [Real.cosh_sq_sub_sinh_sq (SpaceForm.sphereRadialExt ρ x)]

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtNu ρ x` is unit timelike:
$\langle \tilde{\nu}(x), \tilde{\nu}(x) \rangle_L = -1$. -/
theorem lorentzForm_dsExtNu_self {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    TauCeti.lorentzForm (dsExtNu ρ x) (dsExtNu ρ x) = -1 := by
  set r := SpaceForm.sphereRadialExt ρ x
  set u := ‖x‖⁻¹ • x
  set g := dsExtGrad ρ x
  set t := dsExtTilt ρ x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hgu : ⟪g, u⟫ = 0 := inner_dsExtGrad_unitDir hρ hx
  have hug : ⟪u, g⟫ = 0 := by rw [real_inner_comm, hgu]
  have htpos : 0 < t := dsExtTilt_pos hρ hx
  have htsq : t ^ 2 = 1 - ⟪g, g⟫ / Real.cosh r ^ 2 :=
    Real.sq_sqrt (dsExtTilt_radicand_pos hρ hx).le
  have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  rw [dsExtNu, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.lorentzForm_apply, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    real_inner_smul_left, real_inner_smul_right, hug, mul_zero, mul_zero,
    real_inner_smul_left, real_inner_smul_right, hgu, mul_zero, mul_zero,
    real_inner_smul_left, real_inner_smul_right]
  have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hnum : Real.sinh r * Real.sinh r + 0 + (0 + (Real.cosh r)⁻¹ * ((Real.cosh r)⁻¹ * ⟪g, g⟫)) -
      Real.cosh r * Real.cosh r = -(t ^ 2) := by
    rw [htsq]; field_simp [hcne]; nlinarith [hcs]
  rw [hnum]
  change t⁻¹ * (t⁻¹ * -(t ^ 2)) = -1
  field_simp [htpos.ne']

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtY ρ x` and `dsExtNu ρ x` are
Lorentz-orthogonal. -/
theorem lorentzForm_dsExtY_dsExtNu {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    TauCeti.lorentzForm (dsExtY ρ x) (dsExtNu ρ x) = 0 := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hug : ⟪‖x‖⁻¹ • x, dsExtGrad ρ x⟫ = 0 := by
    rw [real_inner_comm]; exact inner_dsExtGrad_unitDir hρ hx
  rw [dsExtY, dsExtNu, map_smul, smul_eq_mul, TauCeti.lorentzForm_apply,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one, real_inner_smul_left, real_inner_smul_right, hug, mul_zero, mul_zero,
    add_zero]
  ring

private lemma hasFDerivAt_unitDir {n : ℕ} {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0) :
    HasFDerivAt (fun y : SpaceForm.EuclideanAmbient n ↦ ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (SpaceForm.EuclideanAmbient n) -
        (‖x‖ ^ 3)⁻¹ • ((innerSL ℝ x).smulRight x)) x := by
  have hnorm : HasFDerivAt (fun y : SpaceForm.EuclideanAmbient n ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := TauCeti.hasFDerivAt_norm_of_ne hx
  have hinv : HasFDerivAt (fun y : SpaceForm.EuclideanAmbient n ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    have h1 := HasDerivAt.comp_hasFDerivAt (x := x)
      (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)) hnorm
    exact h1.congr_fderiv (by simp)
  refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hc : -(‖x‖ ^ 2)⁻¹ * ‖x‖⁻¹ * ⟪x, w⟫ = -((‖x‖ ^ 3)⁻¹ * ⟪x, w⟫) := by field_simp [hnx]
  rw [hc, neg_smul, ← sub_eq_add_neg]

private lemma fderiv_dsExtY_apply {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (v : SpaceForm.EuclideanAmbient n) :
    fderiv ℝ (dsExtY ρ) x v =
      (Real.cosh (SpaceForm.sphereRadialExt ρ x) * fderiv ℝ (SpaceForm.sphereRadialExt ρ) x v,
        (Real.sinh (SpaceForm.sphereRadialExt ρ x) * fderiv ℝ (SpaceForm.sphereRadialExt ρ) x v) •
          (‖x‖⁻¹ • x) +
          Real.cosh (SpaceForm.sphereRadialExt ρ x) •
            (‖x‖⁻¹ • v - ((‖x‖ ^ 3)⁻¹ * ⟪x, v⟫) • x)) := by
  have hdr : HasFDerivAt (SpaceForm.sphereRadialExt ρ)
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) x :=
    ((hρ.1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hsinh : HasFDerivAt (fun y ↦ Real.sinh (SpaceForm.sphereRadialExt ρ y))
      (Real.cosh (SpaceForm.sphereRadialExt ρ x) • fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) x :=
    (Real.hasDerivAt_sinh _).comp_hasFDerivAt x hdr
  have hcosh : HasFDerivAt (fun y ↦ Real.cosh (SpaceForm.sphereRadialExt ρ y))
      (Real.sinh (SpaceForm.sphereRadialExt ρ x) • fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) x :=
    (Real.hasDerivAt_cosh _).comp_hasFDerivAt x hdr
  have hprod := hsinh.prodMk (hcosh.smul (hasFDerivAt_unitDir hx))
  have hv := congrArg (fun F : SpaceForm.EuclideanAmbient n →L[ℝ] SpaceForm.DeSitterAmbient n ↦
    F v) hprod.fderiv
  change fderiv ℝ (dsExtY ρ) x v = _ at hv
  rw [hv]
  apply Prod.ext
  · simp [smul_eq_mul]
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul, smul_smul, add_comm]

/-- For $\theta \in \mathbb{S}^n$ and $v \perp \theta$, explicit formula for the tangential
differential $D\tilde{Y}(\theta)(v)$. -/
theorem fderiv_dsExtY_sphere_orth {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    {v : SpaceForm.EuclideanAmbient n} (hv : ⟪v, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0) :
    fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) v =
      (Real.cosh (ρ θ) *
          fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) v,
        (Real.sinh (ρ θ) *
            fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) v) •
          (θ : SpaceForm.EuclideanAmbient n) +
          Real.cosh (ρ θ) • v) := by
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by
    intro h0; simp [h0] at hθn
  have hv' : ⟪(θ : SpaceForm.EuclideanAmbient n), v⟫ = 0 := by rw [real_inner_comm, hv]
  rw [fderiv_dsExtY_apply hρ hθne v, SpaceForm.sphereRadialExt_of_mem_sphere, hθn, hv']
  simp

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtNu ρ x` is Lorentz-orthogonal to
every directional derivative `fderiv ℝ (dsExtY ρ) x v`. -/
theorem lorentzForm_dsExtNu_fderiv_dsExtY {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (dsExtNu ρ x) (fderiv ℝ (dsExtY ρ) x v) = 0 := by
  set r := SpaceForm.sphereRadialExt ρ x
  set u := ‖x‖⁻¹ • x
  set g := dsExtGrad ρ x
  set dr := fderiv ℝ (SpaceForm.sphereRadialExt ρ) x v
  set du := ‖x‖⁻¹ • v - ((‖x‖ ^ 3)⁻¹ * ⟪x, v⟫) • x
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx]
  have hgu : ⟪g, u⟫ = 0 := inner_dsExtGrad_unitDir hρ hx
  have hgx : ⟪g, x⟫ = 0 := inner_dsExtGrad_self hρ hx
  have hudu : ⟪u, du⟫ = 0 := by
    simp only [u, du, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hnx]
    ring
  have hgdu : ⟪g, du⟫ = dr := by
    simp only [du, inner_sub_right, real_inner_smul_right, hgx, mul_zero, sub_zero]
    rw [show g = ‖x‖ • (InnerProductSpace.toDual ℝ (SpaceForm.EuclideanAmbient n)).symm
      (fderiv ℝ (SpaceForm.sphereRadialExt ρ) x) from rfl,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    field_simp [hnx]
    rfl
  have hcne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  rw [fderiv_dsExtY_apply hρ hx v, dsExtNu, map_smul, smul_apply,
    smul_eq_mul, TauCeti.lorentzForm_apply, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    real_inner_smul_left, real_inner_smul_right, hudu, mul_zero, mul_zero,
    real_inner_smul_left, real_inner_smul_right, hgu, mul_zero, mul_zero,
    real_inner_smul_left, real_inner_smul_right, hgdu]
  have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  have hzero : Real.sinh r * (Real.sinh r * dr) + 0 + (0 + (Real.cosh r)⁻¹ * (Real.cosh r * dr)) -
      Real.cosh r * (Real.cosh r * dr) = 0 := by
    field_simp [hcne]
    linear_combination -dr * hcs
  rw [hzero, mul_zero]

private lemma lorentzForm_fderiv_of_const {n : ℕ}
    {f g : SpaceForm.EuclideanAmbient n → SpaceForm.DeSitterAmbient n} {c : ℝ}
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (hf : ContDiffOn ℝ ⊤ f {y | y ≠ 0}) (hg : ContDiffOn ℝ ⊤ g {y | y ≠ 0})
    (hconst : ∀ y : SpaceForm.EuclideanAmbient n, y ≠ 0 → TauCeti.lorentzForm (f y) (g y) = c)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (f x) (fderiv ℝ g x v) +
      TauCeti.lorentzForm (fderiv ℝ f x v) (g x) = 0 := by
  have hdf := ((hf.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdg := ((hg.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hprod := TauCeti.lorentzForm.hasFDerivAt_of_bilinear hdf hdg
  have heq : (fun y ↦ TauCeti.lorentzForm (f y) (g y)) =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) hconst
  have h0 : fderiv ℝ (fun y ↦ TauCeti.lorentzForm (f y) (g y)) x = 0 := by
    rw [heq.fderiv_eq]; simp
  have hv := congrArg (fun F : SpaceForm.EuclideanAmbient n →L[ℝ] ℝ ↦ F v)
    (hprod.fderiv.symm.trans h0)
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv
  exact hv

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtY ρ x` is Lorentz-orthogonal to
every directional derivative `fderiv ℝ (dsExtY ρ) x v`. -/
theorem lorentzForm_dsExtY_fderiv_dsExtY {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (dsExtY ρ x) (fderiv ℝ (dsExtY ρ) x v) = 0 := by
  have h := lorentzForm_fderiv_of_const hx (contDiffOn_dsExtY hρ) (contDiffOn_dsExtY hρ)
    (fun _ hy ↦ lorentzForm_dsExtY_self hy) v
  rw [TauCeti.lorentzForm_comm (fderiv ℝ (dsExtY ρ) x v) (dsExtY ρ x)] at h
  linarith

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtNu ρ x` is Lorentz-orthogonal to
every directional derivative `fderiv ℝ (dsExtNu ρ) x v`. -/
theorem lorentzForm_dsExtNu_fderiv_dsExtNu {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (dsExtNu ρ x) (fderiv ℝ (dsExtNu ρ) x v) = 0 := by
  have h := lorentzForm_fderiv_of_const hx (contDiffOn_dsExtNu hρ) (contDiffOn_dsExtNu hρ)
    (fun _ hy ↦ lorentzForm_dsExtNu_self hρ hy) v
  rw [TauCeti.lorentzForm_comm (fderiv ℝ (dsExtNu ρ) x v) (dsExtNu ρ x)] at h
  linarith

/-- For a smooth spacelike de Sitter graph and `x ≠ 0`, `dsExtY ρ x` is Lorentz-orthogonal to
every directional derivative `fderiv ℝ (dsExtNu ρ) x v`. -/
theorem lorentzForm_dsExtY_fderiv_dsExtNu {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    {x : SpaceForm.EuclideanAmbient n} (hx : x ≠ 0)
    (v : SpaceForm.EuclideanAmbient n) :
    TauCeti.lorentzForm (dsExtY ρ x) (fderiv ℝ (dsExtNu ρ) x v) = 0 := by
  have h := lorentzForm_fderiv_of_const hx (contDiffOn_dsExtY hρ) (contDiffOn_dsExtNu hρ)
    (fun _ hy ↦ lorentzForm_dsExtY_dsExtNu hρ hy) v
  rw [TauCeti.lorentzForm_comm (fderiv ℝ (dsExtY ρ) x v) (dsExtNu ρ x),
    lorentzForm_dsExtNu_fderiv_dsExtY hρ hx v, add_zero] at h
  exact h

/-! ### 5. Local Lorentz-Orthonormal Charts and Weingarten Intertwining -/

/-- Every point $\theta \in \mathbb{S}^n$ on a smooth spacelike de Sitter graph admits a smooth
local Lorentz-orthonormal chart `SpaceForm.IsDeSitterGraphChart ρ θ φ`. -/
theorem exists_isDeSitterGraphChart {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    ∃ φ, SpaceForm.IsDeSitterGraphChart ρ θ φ := by
  let E := SpaceForm.EuclideanAmbient n
  let V := EuclideanSpace ℝ (Fin n)
  let M := SpaceForm.DeSitterAmbient n
  have hθn : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : E) ≠ 0 := by intro h0; simp [h0] at hθn
  have hc_pos : 0 < Real.cosh (ρ θ) := Real.cosh_pos (ρ θ)
  set c : ℝ := Real.cosh (ρ θ)
  set v : ℝ := SpaceForm.deSitterTilt ρ θ
  have hv_pos : 0 < v := by
    rw [show v = SpaceForm.deSitterTilt ρ θ from rfl, ← dsExtTilt_sphere]
    exact dsExtTilt_pos hρ hθne
  have h1v_pos : 0 < 1 + v := by linarith
  have hdim : Module.finrank ℝ (ℝ ∙ (θ : E))ᗮ = n := by
    have h := (ℝ ∙ (θ : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hθne, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨F, P, hFW, hPF, hFP, hAdj⟩ := _root_.SpaceForm.exists_orth_frame (ℝ ∙ (θ : E))ᗮ hdim
  have hFθ : ∀ w, ⟪F w, (θ : E)⟫ = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hFW w)
  have hPθ : P (θ : E) = 0 := ext_inner_left ℝ fun w ↦ by rw [← hAdj, hFθ w, inner_zero_right]
  set g : E := dsExtGrad ρ (θ : E)
  have hg_orth : g ∈ (ℝ ∙ (θ : E))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (inner_dsExtGrad_self hρ hθne)
  have hFPg : F (P g) = g := hFP g hg_orth
  set a : V := c⁻¹ • P g
  have ha_sq : ‖a‖ ^ 2 = 1 - v ^ 2 := by
    have hPg : ‖P g‖ = ‖g‖ := by rw [← F.norm_map, hFPg]
    have hvsq : v ^ 2 = 1 - ⟪g, g⟫ / c ^ 2 := by
      rw [show v = dsExtTilt ρ (θ : E) from (dsExtTilt_sphere ρ θ).symm, dsExtTilt,
        Real.sq_sqrt (dsExtTilt_radicand_pos hρ hθne).le, SpaceForm.sphereRadialExt_of_mem_sphere]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow, inv_pow, hPg,
      ← real_inner_self_eq_norm_sq, hvsq]
    field_simp [hc_pos.ne']
    ring
  have hia : ⟪a, a⟫ = 1 - v ^ 2 := by rw [real_inner_self_eq_norm_sq, ha_sq]
  let A : V →L[ℝ] V :=
    c⁻¹ • (ContinuousLinearMap.id ℝ V + (v * (1 + v))⁻¹ • ((innerSL ℝ a).smulRight a))
  let Ainv : V →L[ℝ] V :=
    c • (ContinuousLinearMap.id ℝ V - (1 + v)⁻¹ • ((innerSL ℝ a).smulRight a))
  have hAa : ∀ u : V, ⟪A u, a⟫ = c⁻¹ * v⁻¹ * ⟪u, a⟫ := fun u ↦ by
    simp only [A, smul_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      inner_add_left, hia]
    rw [real_inner_comm a u]
    field_simp [hc_pos.ne', hv_pos.ne', h1v_pos.ne']
    ring
  have hAinv_A : ∀ u : V, Ainv (A u) = u := fun u ↦ by
    have h1 : Ainv (A u) = c • (A u - ((1 + v)⁻¹ * ⟪A u, a⟫) • a) := by
      simp only [Ainv, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
        real_inner_comm (A u) a]
    rw [h1, hAa u]
    simp only [A, smul_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm u a, smul_sub,
      smul_add, smul_smul]
    have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
    have hcoef : c * (c⁻¹ * (v * (1 + v))⁻¹ * ⟪u, a⟫) -
        c * ((1 + v)⁻¹ * (c⁻¹ * v⁻¹ * ⟪u, a⟫)) = 0 := by
      field_simp [hc_pos.ne', hv_pos.ne', h1v_pos.ne']
      ring
    rw [hc1, one_smul, add_sub_assoc, ← sub_smul, hcoef, zero_smul, add_zero]
  have hA_Ainv : ∀ y : V, A (Ainv y) = y := fun y ↦ by
    have hAinva : ⟪Ainv y, a⟫ = c * v * ⟪y, a⟫ := by
      simp only [Ainv, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
        inner_sub_left, hia, real_inner_comm y a]
      field_simp [h1v_pos.ne']
      ring
    have h1 : A (Ainv y) = c⁻¹ • (Ainv y + ((v * (1 + v))⁻¹ * ⟪Ainv y, a⟫) • a) := by
      simp only [A, smul_apply, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
        real_inner_comm (Ainv y) a]
    rw [h1, hAinva]
    simp only [Ainv, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm y a, smul_add,
      smul_sub, smul_smul]
    have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_pos.ne'
    have hcoef : -(c⁻¹ * (c * (1 + v)⁻¹ * ⟪y, a⟫)) +
        c⁻¹ * ((v * (1 + v))⁻¹ * (c * v * ⟪y, a⟫)) = 0 := by
      field_simp [hc_pos.ne', hv_pos.ne', h1v_pos.ne']
      ring
    rw [hc1, one_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, hcoef, zero_smul,
      add_zero]
  set r : ℝ := (2 * (‖A‖ + 1))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith [norm_nonneg A])
  have hA_ball : ∀ u ∈ Metric.ball (0 : V) r, A u ∈ Metric.ball (0 : V) (1 / 2) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    have h1 : ‖A u‖ ≤ ‖A‖ * ‖u‖ := A.le_opNorm u
    have h2 : ‖A‖ * ‖u‖ ≤ ‖A‖ * r := mul_le_mul_of_nonneg_left hu.le (norm_nonneg A)
    have h3 : ‖A‖ * r < 1 / 2 := by
      rw [show r = (2 * (‖A‖ + 1))⁻¹ from rfl]
      have hden : 0 < 2 * (‖A‖ + 1) := by linarith [norm_nonneg A]
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hden two_pos]
      linarith
    linarith
  let φ : V → M := fun u ↦ dsExtY ρ (_root_.SpaceForm.hemiGraph F (θ : E) 1 (A u))
  let U : Set M := {q | 0 < ⟪q.2, (θ : E)⟫ ∧ ‖Ainv (P (‖q.2‖⁻¹ • q.2))‖ < r}
  have hnorm_hemi : ∀ u ∈ Metric.ball (0 : V) r,
      ‖_root_.SpaceForm.hemiGraph F (θ : E) 1 (A u)‖ = 1 := fun u hu ↦ by
    have hAu : ‖A u‖ < 1 / 2 := mem_ball_zero_iff.mp (hA_ball u hu)
    exact _root_.SpaceForm.norm_hemiGraph hθn hFθ zero_le_one (by linarith)
  have hdir_φ : ∀ u ∈ Metric.ball (0 : V) r,
      ‖(φ u).2‖⁻¹ • (φ u).2 = _root_.SpaceForm.hemiGraph F (θ : E) 1 (A u) := fun u hu ↦ by
    set h := _root_.SpaceForm.hemiGraph F (θ : E) 1 (A u)
    have hnh : ‖h‖ = 1 := hnorm_hemi u hu
    have hc' : 0 < Real.cosh (SpaceForm.sphereRadialExt ρ h) := Real.cosh_pos _
    change ‖Real.cosh (SpaceForm.sphereRadialExt ρ h) • (‖h‖⁻¹ • h)‖⁻¹ •
      (Real.cosh (SpaceForm.sphereRadialExt ρ h) • (‖h‖⁻¹ • h)) = h
    rw [hnh, inv_one, one_smul, norm_smul, Real.norm_of_nonneg hc'.le, hnh, mul_one,
      smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
  refine ⟨φ, r, hr_pos, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro q ⟨hq1, hq2⟩
    have hqne : q.2 ≠ 0 := by intro h0; simp [h0] at hq1
    have hopen1 : {p : M | 0 < ⟪p.2, (θ : E)⟫} ∈ 𝓝 q :=
      (isOpen_lt continuous_const (continuous_snd.inner continuous_const)).mem_nhds hq1
    have hcont : ContinuousAt (fun p : M ↦ ‖Ainv (P (‖p.2‖⁻¹ • p.2))‖) q := by
      have h1 : ContinuousAt (fun p : M ↦ ‖p.2‖⁻¹ • p.2) q :=
        ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hqne)).smul continuousAt_snd)
      exact ((Ainv.continuous.comp P.continuous).norm.continuousAt).comp h1
    have hopen2 : {p : M | ‖Ainv (P (‖p.2‖⁻¹ • p.2))‖ < r} ∈ 𝓝 q :=
      hcont.preimage_mem_nhds (Iio_mem_nhds hq2)
    exact Filter.inter_mem hopen1 hopen2
  · rw [SpaceForm.deSitterCoordPt_def]
    refine ⟨?_, ?_⟩
    · simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hθn, one_pow, mul_one]
      exact hc_pos
    · change ‖Ainv (P (‖c • (θ : E)‖⁻¹ • (c • (θ : E))))‖ < r
      have h1 : ‖c • (θ : E)‖⁻¹ • (c • (θ : E)) = (θ : E) := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hθn, mul_one, smul_smul,
          inv_mul_cancel₀ hc_pos.ne', one_smul]
      rw [h1, hPθ, map_zero, norm_zero]
      exact hr_pos
  · simp only [φ, map_zero, _root_.SpaceForm.hemiGraph_zero F (θ : E) zero_le_one, one_smul,
      dsExtY_sphere]
  · have hh : ContDiffOn ℝ ⊤ (fun u ↦ _root_.SpaceForm.hemiGraph F (θ : E) 1 (A u))
        (Metric.ball (0 : V) r) :=
      (_root_.SpaceForm.contDiffOn_hemiGraph F (θ : E) one_pos).comp A.contDiff.contDiffOn hA_ball
    refine (contDiffOn_dsExtY hρ).comp hh fun u hu ↦ ?_
    have hnh := hnorm_hemi u hu
    intro h0; simp [h0] at hnh
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := congrArg (fun q : M ↦ Ainv (P (‖q.2‖⁻¹ • q.2))) heq
    simp only [hdir_φ u₁ hu₁, hdir_φ u₂ hu₂, _root_.SpaceForm.hemiGraph_def, map_add, map_smul,
      hPF, hPθ, smul_zero, add_zero, hAinv_A] at h1
    exact h1
  · ext q; constructor
    · rintro ⟨u, hu, rfl⟩
      have hAu : ‖A u‖ < 1 / 2 := mem_ball_zero_iff.mp (hA_ball u hu)
      have hnh := hnorm_hemi u hu
      set h := _root_.SpaceForm.hemiGraph F (θ : E) 1 (A u)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 < ⟪Real.cosh (SpaceForm.sphereRadialExt ρ h) • (‖h‖⁻¹ • h), (θ : E)⟫
        rw [hnh, inv_one, one_smul, real_inner_smul_left]
        dsimp only [h]
        rw [_root_.SpaceForm.hemiGraph_def, inner_add_left, hFθ, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hθn, one_pow, mul_one]
        exact mul_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (A u)]))
      · rw [hdir_φ u hu, _root_.SpaceForm.hemiGraph_def, map_add, map_smul, hPF, hPθ, smul_zero,
          add_zero, hAinv_A]
        exact mem_ball_zero_iff.mp hu
      · rw [SpaceForm.deSitterUpperGraph_def]
        refine ⟨⟨h, mem_sphere_zero_iff_norm.mpr hnh⟩, ?_⟩
        exact dsExtY_sphere ρ ⟨h, mem_sphere_zero_iff_norm.mpr hnh⟩
    · rintro ⟨⟨hq1, hq2⟩, hgr⟩
      rw [SpaceForm.deSitterUpperGraph_def] at hgr
      rcases hgr with ⟨θ', rfl⟩
      rw [SpaceForm.deSitterCoordPt_def] at hq1 hq2 ⊢
      have hc' : 0 < Real.cosh (ρ θ') := Real.cosh_pos _
      have hθ'n : ‖(θ' : E)‖ = 1 := norm_eq_of_mem_sphere θ'
      have hdir : ‖Real.cosh (ρ θ') • (θ' : E)‖⁻¹ • (Real.cosh (ρ θ') • (θ' : E)) = (θ' : E) := by
        rw [norm_smul, Real.norm_of_nonneg hc'.le, hθ'n, mul_one, smul_smul,
          inv_mul_cancel₀ hc'.ne', one_smul]
      rw [hdir] at hq2
      have hpos_in : 0 < ⟪(θ' : E), (θ : E)⟫ := by
        rw [real_inner_smul_left] at hq1
        exact (mul_pos_iff_of_pos_left hc').mp hq1
      set u : V := Ainv (P (θ' : E))
      have hu_ball : u ∈ Metric.ball (0 : V) r := mem_ball_zero_iff.mpr hq2
      have hAu : A u = P (θ' : E) := hA_Ainv (P (θ' : E))
      have hdec : (θ' : E) = F (P (θ' : E)) + ⟪(θ' : E), (θ : E)⟫ • (θ : E) := by
        have hmem : (θ' : E) - ⟪(θ' : E), (θ : E)⟫ • (θ : E) ∈ (ℝ ∙ (θ : E))ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hθn, one_pow, mul_one, sub_self]
        have hLP' := hFP _ hmem
        have hPy : P ((θ' : E) - ⟪(θ' : E), (θ : E)⟫ • (θ : E)) = P (θ' : E) := by
          rw [map_sub, map_smul, hPθ, smul_zero, sub_zero]
        rw [hPy] at hLP'
        exact eq_add_of_sub_eq hLP'.symm
      have hsq_in : ⟪(θ' : E), (θ : E)⟫ ^ 2 = 1 ^ 2 - ‖P (θ' : E)‖ ^ 2 := by
        have h := congrArg (fun w : E ↦ ‖w‖ ^ 2) hdec
        rw [hθ'n, @norm_add_sq_real, real_inner_smul_right, hFθ, mul_zero, mul_zero, add_zero,
          F.norm_map, norm_smul, hθn, mul_one, Real.norm_eq_abs, sq_abs] at h
        linarith
      have hhemi_eq : _root_.SpaceForm.hemiGraph F (θ : E) 1 (A u) = (θ' : E) := by
        rw [_root_.SpaceForm.hemiGraph_def, hAu, ← hsq_in, Real.sqrt_sq hpos_in.le, ← hdec]
      refine ⟨u, hu_ball, ?_⟩
      change dsExtY ρ (_root_.SpaceForm.hemiGraph F (θ : E) 1 (A u)) =
        (Real.sinh (ρ θ'), Real.cosh (ρ θ') • (θ' : E))
      rw [hhemi_eq, dsExtY_sphere, SpaceForm.deSitterCoordPt_def]
  · intro u w
    have hd_hemi : HasFDerivAt (fun y ↦ _root_.SpaceForm.hemiGraph F (θ : E) 1 (A y))
        (F.toContinuousLinearMap.comp A) 0 := by
      have h1 := _root_.SpaceForm.hasFDerivAt_hemiGraph_zero F (θ : E) one_pos
      have h2 := A.hasFDerivAt (x := (0 : V))
      rw [← map_zero A] at h1
      exact h1.comp 0 h2
    have hd_φ : HasFDerivAt φ ((fderiv ℝ (dsExtY ρ) (θ : E)).comp
        (F.toContinuousLinearMap.comp A)) 0 := by
      have h0 : _root_.SpaceForm.hemiGraph F (θ : E) 1 (A 0) = (θ : E) := by
        simp [_root_.SpaceForm.hemiGraph_zero F (θ : E) zero_le_one]
      have hd_Y : HasFDerivAt (dsExtY ρ) (fderiv ℝ (dsExtY ρ) (θ : E))
          (_root_.SpaceForm.hemiGraph F (θ : E) 1 (A 0)) := by
        rw [h0]
        exact (((contDiffOn_dsExtY hρ).contDiffAt (isOpen_ne.mem_nhds hθne)).differentiableAt
          (by simp)).hasFDerivAt
      exact hd_Y.comp 0 hd_hemi
    have hf : ∀ y : V, fderiv ℝ φ 0 y = fderiv ℝ (dsExtY ρ) (θ : E) (F (A y)) := fun y ↦ by
      have hy := congrArg (fun T : V →L[ℝ] M ↦ T y) hd_φ.fderiv
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using hy
    have hdr_F : ∀ y : V, fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : E) (F y) =
        c * ⟪y, a⟫ := fun y ↦ by
      have h1 : ⟪g, F y⟫ = fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : E) (F y) := by
        rw [show g = ‖(θ : E)‖ • (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : E)) from rfl,
          hθn, one_smul, InnerProductSpace.toDual_symm_apply]
      rw [← h1, real_inner_comm, hAdj]
      simp only [a, real_inner_smul_right]
      field_simp [hc_pos.ne']
    have hlor_F : ∀ y z : V,
        TauCeti.lorentzForm (fderiv ℝ (dsExtY ρ) (θ : E) (F y))
          (fderiv ℝ (dsExtY ρ) (θ : E) (F z)) =
          c ^ 2 * (⟪y, z⟫ - ⟪y, a⟫ * ⟪z, a⟫) := fun y z ↦ by
      rw [fderiv_dsExtY_sphere_orth hρ θ (hFθ y), fderiv_dsExtY_sphere_orth hρ θ (hFθ z),
        TauCeti.lorentzForm_apply]
      dsimp only
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hθn, one_pow,
        mul_one, real_inner_smul_left, real_inner_smul_right, real_inner_comm (F z) (θ : E),
        hFθ z, mul_zero, mul_zero, real_inner_smul_left, real_inner_smul_right, hFθ y,
        mul_zero, mul_zero, real_inner_smul_left, real_inner_smul_right, F.inner_map_map,
        hdr_F y, hdr_F z]
      have hcs : c ^ 2 - Real.sinh (ρ θ) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (ρ θ)
      rw [show Real.cosh (ρ θ) = c from rfl]
      linear_combination -(c ^ 2 * ⟪y, a⟫ * ⟪z, a⟫) * hcs
    rw [hf u, hf w, hlor_F (A u) (A w), hAa u, hAa w]
    have hAA : ⟪A u, A w⟫ = c⁻¹ ^ 2 * (⟪u, w⟫ +
        (2 * (v * (1 + v))⁻¹ + (v * (1 + v))⁻¹ ^ 2 * (1 - v ^ 2)) * (⟪u, a⟫ * ⟪w, a⟫)) := by
      simp only [A, smul_apply, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, hia,
        real_inner_comm u a, real_inner_comm w a]
      ring
    rw [hAA]
    field_simp [hc_pos.ne', hv_pos.ne', h1v_pos.ne']
    ring

/-- Weingarten intertwining for any local Lorentz-orthonormal chart `φ` of a smooth spacelike de
Sitter graph: there exists an injective linear map $L \colon \mathbb{R}^n \to \theta^\perp$ such
that $D\varphi(0) = D\tilde{Y}(\theta) \circ L$ and
$D\tilde{\nu}(\theta) \circ L = D\tilde{Y}(\theta) \circ L \circ W$. -/
theorem dsExt_weingarten_intertwine {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    {φ : EuclideanSpace ℝ (Fin n) → SpaceForm.DeSitterAmbient n}
    (hφ : SpaceForm.IsDeSitterGraphChart ρ θ φ) :
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.EuclideanAmbient n,
      (∀ v, ⟪L v, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0) ∧
      Function.Injective L ∧
      (∀ v, fderiv ℝ φ 0 v = fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (L v)) ∧
      (∀ v, fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) (L v) =
        fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n)
          (L (SpaceForm.lorentzWeingarten φ (SpaceForm.deSitterGraphUnitNormal ρ θ) v))) := by
  let E := SpaceForm.EuclideanAmbient n
  let V := EuclideanSpace ℝ (Fin n)
  let M := SpaceForm.DeSitterAmbient n
  rcases hφ with ⟨r, hr, U, _, _, hφ0, hφ_cd, _, hφ_img, hφ_iso⟩
  have hθn : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : E) ≠ 0 := by intro h0; simp [h0] at hθn
  let γ : V → E := fun u ↦ ‖(φ u).2‖⁻¹ • (φ u).2
  have hγ_props : ∀ u ∈ Metric.ball (0 : V) r,
      (φ u).2 ≠ 0 ∧ ‖γ u‖ = 1 ∧ dsExtY ρ (γ u) = φ u := by
    intro u hu
    have hmem : φ u ∈ SpaceForm.deSitterUpperGraph ρ := by
      have : φ u ∈ φ '' Metric.ball 0 r := mem_image_of_mem φ hu
      rw [hφ_img] at this
      exact this.2
    rw [SpaceForm.deSitterUpperGraph_def] at hmem
    rcases hmem with ⟨θ', hθ'⟩
    have hc' : 0 < Real.cosh (ρ θ') := Real.cosh_pos _
    have hθ'n : ‖(θ' : E)‖ = 1 := norm_eq_of_mem_sphere θ'
    have hθ'ne : (θ' : E) ≠ 0 := by intro h0; simp [h0] at hθ'n
    have hsnd : (φ u).2 = Real.cosh (ρ θ') • (θ' : E) := by
      rw [hθ', SpaceForm.deSitterCoordPt_def]
    have hsnd_ne : (φ u).2 ≠ 0 := by rw [hsnd]; exact smul_ne_zero hc'.ne' hθ'ne
    have hγu : γ u = (θ' : E) := by
      change ‖(φ u).2‖⁻¹ • (φ u).2 = (θ' : E)
      rw [hsnd, norm_smul, Real.norm_of_nonneg hc'.le, hθ'n, mul_one, smul_smul,
        inv_mul_cancel₀ hc'.ne', one_smul]
    exact ⟨hsnd_ne, by rw [hγu, hθ'n], by rw [hγu, dsExtY_sphere, ← hθ']⟩
  have hγ0 : γ 0 = (θ : E) := by
    have hc : 0 < Real.cosh (ρ θ) := Real.cosh_pos _
    change ‖(φ 0).2‖⁻¹ • (φ 0).2 = (θ : E)
    rw [hφ0, SpaceForm.deSitterCoordPt_def, norm_smul, Real.norm_of_nonneg hc.le, hθn, mul_one,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hγ_cd : ContDiffOn ℝ ⊤ γ (Metric.ball (0 : V) r) := by
    have hsnd : ContDiffOn ℝ ⊤ (fun u ↦ (φ u).2) (Metric.ball (0 : V) r) :=
      contDiff_snd.comp_contDiffOn hφ_cd
    exact contDiffOn_unitDir.comp hsnd fun u hu ↦ (hγ_props u hu).1
  let L : V →ₗ[ℝ] E := (fderiv ℝ γ 0).toLinearMap
  have hL_orth : ∀ v, ⟪L v, (θ : E)⟫ = 0 := fun v ↦ by
    have hdγ := ((hγ_cd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt
      (by simp)).hasFDerivAt
    have hprod := hdγ.inner ℝ hdγ
    have heq : (fun u ↦ ⟪γ u, γ u⟫) =ᶠ[𝓝 (0 : V)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds 0 hr] with u hu
      rw [real_inner_self_eq_norm_sq, (hγ_props u hu).2.1, one_pow]
    have h0 : fderiv ℝ (fun u ↦ ⟪γ u, γ u⟫) 0 = 0 := by rw [heq.fderiv_eq]; simp
    have hv := congrArg (fun T : V →L[ℝ] ℝ ↦ T v) (hprod.fderiv.symm.trans h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply, hγ0] at hv
    rw [real_inner_comm (fderiv ℝ γ 0 v) (θ : E)] at hv
    change ⟪fderiv ℝ γ 0 v, (θ : E)⟫ = 0
    linarith
  have hfderiv_eq : ∀ u ∈ Metric.ball (0 : V) r,
      fderiv ℝ φ u = (fderiv ℝ (dsExtY ρ) (γ u)).comp (fderiv ℝ γ u) := fun u hu ↦ by
    have hγne : γ u ≠ 0 := by
      intro h0; have := (hγ_props u hu).2.1; simp [h0] at this
    have heq : φ =ᶠ[𝓝 u] dsExtY ρ ∘ γ := by
      filter_upwards [isOpen_ball.mem_nhds hu] with y hy
      exact (hγ_props y hy).2.2.symm
    have hdY : DifferentiableAt ℝ (dsExtY ρ) (γ u) :=
      ((contDiffOn_dsExtY hρ).contDiffAt (isOpen_ne.mem_nhds hγne)).differentiableAt (by simp)
    have hdγ : DifferentiableAt ℝ γ u :=
      (hγ_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    rw [heq.fderiv_eq, fderiv_comp u hdY hdγ]
  have hφ_L : ∀ v, fderiv ℝ φ 0 v = fderiv ℝ (dsExtY ρ) (θ : E) (L v) := fun v ↦ by
    have h := congrArg (fun T : V →L[ℝ] M ↦ T v) (hfderiv_eq 0 (Metric.mem_ball_self hr))
    simp only [ContinuousLinearMap.comp_apply, hγ0] at h
    exact h
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv
    have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have h0 : fderiv ℝ φ 0 (v₁ - v₂) = 0 := by rw [hφ_L, hsub, map_zero]
    have hsq : ⟪v₁ - v₂, v₁ - v₂⟫ = 0 := by rw [← hφ_iso, h0, map_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)
  refine ⟨L, hL_orth, hL_inj, hφ_L, ?_⟩
  intro v
  set W := SpaceForm.lorentzWeingarten φ (SpaceForm.deSitterGraphUnitNormal ρ θ)
  set d : M := fderiv ℝ (dsExtNu ρ) (θ : E) (L v) - fderiv ℝ φ 0 (W v)
  have hd_zero : d = 0 := by
    refine _root_.SpaceForm.eq_zero_of_lorentzForm_orth_frame
      (a := dsExtNu ρ (θ : E)) (b := dsExtY ρ (θ : E)) (F := fderiv ℝ φ 0)
      (lorentzForm_dsExtNu_self hρ hθne) (lorentzForm_dsExtY_self hθne)
      (by rw [TauCeti.lorentzForm_comm]; exact lorentzForm_dsExtY_dsExtNu hρ hθne)
      (fun w ↦ by rw [hφ_L]; exact lorentzForm_dsExtNu_fderiv_dsExtY hρ hθne (L w))
      (fun w ↦ by rw [hφ_L]; exact lorentzForm_dsExtY_fderiv_dsExtY hρ hθne (L w))
      hφ_iso ?_ ?_ ?_
    · rw [map_sub, sub_apply,
        TauCeti.lorentzForm_comm (fderiv ℝ (dsExtNu ρ) (θ : E) (L v)) (dsExtNu ρ (θ : E)),
        lorentzForm_dsExtNu_fderiv_dsExtNu hρ hθne (L v),
        TauCeti.lorentzForm_comm (fderiv ℝ φ 0 (W v)) (dsExtNu ρ (θ : E)),
        hφ_L (W v), lorentzForm_dsExtNu_fderiv_dsExtY hρ hθne (L (W v)), sub_self]
    · rw [map_sub, sub_apply,
        TauCeti.lorentzForm_comm (fderiv ℝ (dsExtNu ρ) (θ : E) (L v)) (dsExtY ρ (θ : E)),
        lorentzForm_dsExtY_fderiv_dsExtNu hρ hθne (L v),
        TauCeti.lorentzForm_comm (fderiv ℝ φ 0 (W v)) (dsExtY ρ (θ : E)),
        hφ_L (W v), lorentzForm_dsExtY_fderiv_dsExtY hρ hθne (L (W v)), sub_self]
    · intro w
      have horth_ev : (fun u ↦ TauCeti.lorentzForm (dsExtNu ρ (γ u)) (fderiv ℝ φ u w)) =ᶠ[𝓝 0]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds 0 hr] with u hu
        have hγne : γ u ≠ 0 := by
          intro h0; have := (hγ_props u hu).2.1; simp [h0] at this
        have hfw : fderiv ℝ φ u w = fderiv ℝ (dsExtY ρ) (γ u) (fderiv ℝ γ u w) := by
          simpa only [ContinuousLinearMap.comp_apply] using
            congrArg (fun T : V →L[ℝ] M ↦ T w) (hfderiv_eq u hu)
        rw [hfw]
        exact lorentzForm_dsExtNu_fderiv_dsExtY hρ hγne (fderiv ℝ γ u w)
      have hd_nu : HasFDerivAt (fun u ↦ dsExtNu ρ (γ u))
          ((fderiv ℝ (dsExtNu ρ) (θ : E)).comp (fderiv ℝ γ 0)) 0 := by
        have h1 : HasFDerivAt (dsExtNu ρ) (fderiv ℝ (dsExtNu ρ) (θ : E)) (γ 0) := by
          rw [hγ0]
          exact (((contDiffOn_dsExtNu hρ).contDiffAt (isOpen_ne.mem_nhds hθne)).differentiableAt
            (by simp)).hasFDerivAt
        have h2 : HasFDerivAt γ (fderiv ℝ γ 0) 0 :=
          ((hγ_cd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
        exact h1.comp 0 h2
      have hd_dφw : HasFDerivAt (fun u ↦ fderiv ℝ φ u w)
          ((ContinuousLinearMap.apply ℝ M w).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 := by
        have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) 0 :=
          ((((hφ_cd.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
            (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).differentiableAt (by simp))).hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ M w).hasFDerivAt.comp 0 h1
      have hprod := TauCeti.lorentzForm.hasFDerivAt_of_bilinear hd_nu hd_dφw
      have h0 : fderiv ℝ
          (fun u ↦ TauCeti.lorentzForm (dsExtNu ρ (γ u)) (fderiv ℝ φ u w)) 0 = 0 := by
        rw [horth_ev.fderiv_eq]; simp
      have heq := congrArg (fun T : V →L[ℝ] ℝ ↦ T v) (hprod.fderiv.symm.trans h0)
      simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, zero_apply, hγ0] at heq
      have hW_eq : TauCeti.lorentzForm (fderiv ℝ φ 0 (W v)) (fderiv ℝ φ 0 w) =
          -TauCeti.lorentzForm (dsExtNu ρ (θ : E)) (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
        rw [hφ_iso (W v) w, SpaceForm.inner_lorentzWeingarten_apply, ← dsExtNu_sphere ρ θ,
          map_neg, neg_apply]
      rw [map_sub, sub_apply, hW_eq]
      change TauCeti.lorentzForm (fderiv ℝ (dsExtNu ρ) (θ : E) (L v)) (fderiv ℝ φ 0 w) -
        (-TauCeti.lorentzForm (dsExtNu ρ (θ : E)) (fderiv ℝ (fderiv ℝ φ) 0 v w)) = 0
      change TauCeti.lorentzForm (dsExtNu ρ (θ : E)) (fderiv ℝ (fderiv ℝ φ) 0 v w) +
        TauCeti.lorentzForm (fderiv ℝ (dsExtNu ρ) (θ : E) (L v)) (fderiv ℝ φ 0 w) = 0 at heq
      linarith
  have heq : fderiv ℝ (dsExtNu ρ) (θ : E) (L v) = fderiv ℝ φ 0 (W v) := sub_eq_zero.mp hd_zero
  rw [heq, hφ_L (W v)]

example :
    ∃ (ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient 1) 1 → ℝ)
      (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient 1) 1)
      (φ : EuclideanSpace ℝ (Fin 1) → SpaceForm.DeSitterAmbient 1),
      SpaceForm.IsSmoothDeSitterGraph ρ ∧ SpaceForm.IsDeSitterGraphChart ρ θ φ := by
  let ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient 1) 1 → ℝ := fun _ ↦ 1
  have hrad : ∀ x : SpaceForm.EuclideanAmbient 1, x ≠ 0 → SpaceForm.sphereRadialExt ρ x = 1 := by
    intro x hx
    rw [SpaceForm.sphereRadialExt_def]
    simp only [hx, ↓reduceDIte, ρ]
  have hρ : SpaceForm.IsSmoothDeSitterGraph ρ := by
    refine ⟨contDiffOn_const.congr fun x hx ↦ hrad x hx, fun θ ↦ ⟨one_pos, ?_⟩⟩
    have hθn : ‖(θ : SpaceForm.EuclideanAmbient 1)‖ = 1 := norm_eq_of_mem_sphere θ
    have hθne : (θ : SpaceForm.EuclideanAmbient 1) ≠ 0 := by intro h0; simp [h0] at hθn
    have heq : SpaceForm.sphereRadialExt ρ =ᶠ[𝓝 (θ : SpaceForm.EuclideanAmbient 1)] fun _ ↦ 1 :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hθne) hrad
    rw [SpaceForm.sphereGradNorm_def, heq.fderiv_eq, fderiv_const_apply, norm_zero]
    exact Real.cosh_pos 1
  let θ₀ : Metric.sphere (0 : SpaceForm.EuclideanAmbient 1) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨φ, hφ⟩ := exists_isDeSitterGraphChart hρ θ₀
  exact ⟨ρ, θ₀, φ, hρ, hφ⟩

end PaperLib.SpaceForm
