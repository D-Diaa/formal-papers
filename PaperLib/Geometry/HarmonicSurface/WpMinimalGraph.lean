module

public import PaperLib.Geometry.HarmonicSurface.HarmonicMapBochner
public import PaperLib.Geometry.MinimalSurface.Stability

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Minimal Graphs in $(\Omega, \wp) \times \mathbb{R}$, Normal, Pullback, and Curvature

This module implements minimal-graph geometry in the warped product
$(\Omega, \wp) \times \mathbb{R}$, complementing
`PaperLib.Geometry.HarmonicSurface.ConformalMetricHarmonic` and
`PaperLib.Geometry.HarmonicSurface.HarmonicMapBochner`:

1. **Minimal graph flux and quasilinear PDE in $(\Omega, \wp) \times \mathbb{R}$**:
   - `Complex.wpMinimalGraphFlux`, `Complex.wpMinimalGraphFluxCoord`, `Complex.wpMinimalGraphOp`,
     `Complex.IsWpMinimalGraphOn`.
   - Exact coincidence with `MinimalSurface.graphFlux`, `MinimalSurface.minimalGraphOp`, and
     `MinimalSurface.IsMinimalGraphOn` when `℘ ≡ 1` (`wpMinimalGraphFlux_one`,
     `wpMinimalGraphOp_one`, `isWpMinimalGraphOn_one_iff`).
   - Exact conformal pullback identity `Complex.div_wpMinimalGraphFlux_comp_eq_laplacian`:
     `(div X_℘(u))(repr (f z)) * |J_f(z)| = Δ(u ∘ repr ∘ f)(z)`.
2. **Conformal minimal immersion factor, unit normal `\eqref{nn}`, and Gaussian curvature
   `\eqref{curva}`–`\eqref{kal}`**:
   - `Complex.wpConformalImmersionFactor` (`λ = ℘(f)^2 * (‖∂_z f‖ + ‖∂_{\bar z} f‖)^2`),
     `Complex.wpMinimalUnitNormalHoriz`, `Complex.wpMinimalUnitNormalVert` (`\eqref{nn}`),
     unit norm and tangent-plane orthogonality (`wpMinimalUnitNormal_norm_sq`,
     `wpMinimalUnitNormal_orthogonal`), and exact curvature formulas (`wpMinimalCurvature_eq_curva`,
     `wpMinimalCurvature_eq_kal`).

## Main declarations

- `Complex.wpMinimalGraphFlux`, `Complex.wpMinimalGraphFluxCoord`, `Complex.wpMinimalGraphOp`,
  `Complex.IsWpMinimalGraphOn`, `Complex.isWpMinimalGraphOn_one_iff`,
  `Complex.div_wpMinimalGraphFlux_eq_of_contDiffAt`,
  `Complex.div_wpMinimalGraphFlux_comp_eq_laplacian`.
- `Complex.wpConformalImmersionFactor`, `Complex.wpMinimalUnitNormalHoriz`,
  `Complex.wpMinimalUnitNormalVert`, `Complex.wpMinimalUnitNormal_norm_sq`,
  `Complex.wpMinimalUnitNormal_orthogonal`, `Complex.wpMinimalCurvature_eq_curva`,
  `Complex.wpMinimalCurvature_eq_kal`.
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace Laplacian Metric MinimalSurface Set
open scoped ComplexConjugate ContDiff Gradient Real Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section WpMinimalGraphs

/-- Horizontal minimal graph flux `X_℘(u)(x) = (℘(x) / √(℘(x)² + ‖∇u(x)‖²)) • ∇u(x)` in
`(Ω, ℘) × ℝ`, where `x ∈ ℝ²` is identified with `Complex.orthonormalBasisOneI.repr.symm x ∈ ℂ`. -/
noncomputable def wpMinimalGraphFlux (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ² :=
  (℘ (Complex.orthonormalBasisOneI.repr.symm x) /
    √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2)) • ∇ u x

theorem wpMinimalGraphFlux_def (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    wpMinimalGraphFlux ℘ u x =
      (℘ (Complex.orthonormalBasisOneI.repr.symm x) /
        √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2)) • ∇ u x := rfl

/-- Coordinate projection of `wpMinimalGraphFlux`. -/
noncomputable def wpMinimalGraphFluxCoord (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (i : Fin 2) (x : ℝ²) : ℝ :=
  wpMinimalGraphFlux ℘ u x i

theorem wpMinimalGraphFluxCoord_def (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (i : Fin 2) (x : ℝ²) :
    wpMinimalGraphFluxCoord ℘ u i x = wpMinimalGraphFlux ℘ u x i := rfl

@[simp, grind =]
theorem wpMinimalGraphFlux_apply (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) (i : Fin 2) :
    wpMinimalGraphFlux ℘ u x i =
      (℘ (Complex.orthonormalBasisOneI.repr.symm x) /
        √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2)) * (∇ u x) i := rfl

/-- When `℘ ≡ 1`, `wpMinimalGraphFlux` coincides identically with `MinimalSurface.graphFlux`. -/
@[simp, grind =]
theorem wpMinimalGraphFlux_one (u : ℝ² → ℝ) (x : ℝ²) :
    wpMinimalGraphFlux (fun _ ↦ 1) u x = MinimalSurface.graphFlux u x := by
  ext i
  rw [wpMinimalGraphFlux_apply, MinimalSurface.graphFlux_apply, TauCeti.graphFluxCoord_apply,
    TauCeti.graphAreaElement_apply]
  simp [div_eq_mul_inv, mul_comm]

/-- When `℘ ≡ 1`, `wpMinimalGraphFluxCoord` coincides identically with `TauCeti.graphFluxCoord`. -/
@[simp, grind =]
theorem wpMinimalGraphFluxCoord_one (u : ℝ² → ℝ) (i : Fin 2) (x : ℝ²) :
    wpMinimalGraphFluxCoord (fun _ ↦ 1) u i x = TauCeti.graphFluxCoord u i x := by
  rw [wpMinimalGraphFluxCoord_def, ← MinimalSurface.graphFlux_apply, ← wpMinimalGraphFlux_one]

/-- Strict metric-radius norm bound `‖wpMinimalGraphFlux ℘ u x‖ < |℘(x)|` whenever `℘(x) ≠ 0`. -/
theorem norm_wpMinimalGraphFlux_lt_abs {℘ : ℂ → ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hp : ℘ (Complex.orthonormalBasisOneI.repr.symm x) ≠ 0) :
    ‖wpMinimalGraphFlux ℘ u x‖ < |℘ (Complex.orthonormalBasisOneI.repr.symm x)| := by
  rw [wpMinimalGraphFlux_def, norm_smul, Real.norm_eq_abs]
  set p := ℘ (Complex.orthonormalBasisOneI.repr.symm x)
  have hden : 0 < √(p ^ 2 + ‖∇ u x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hden, div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hlt : ‖∇ u x‖ < √(p ^ 2 + ‖∇ u x‖ ^ 2) := by
    have hsq : ‖∇ u x‖ ^ 2 < p ^ 2 + ‖∇ u x‖ ^ 2 := by linarith [sq_pos_of_ne_zero hp]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + ‖∇ u x‖ ^ 2),
      norm_nonneg (∇ u x), sq_nonneg (‖∇ u x‖ - √(p ^ 2 + ‖∇ u x‖ ^ 2))]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hp)

/-- Quasilinear minimal graph PDE operator in `(Ω, ℘) × ℝ`:
`℘((℘² + u_y²)u_xx - 2 u_x u_y u_xy + (℘² + u_x²)u_yy) + (℘_x u_x + ℘_y u_y)(u_x² + u_y²)`. -/
noncomputable def wpMinimalGraphOp (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  let p := ℘ (Complex.orthonormalBasisOneI.repr.symm x)
  let px := partialX (fun y ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y)) x
  let py := partialY (fun y ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y)) x
  p * ((p ^ 2 + partialY u x ^ 2) * partialXX u x -
      2 * partialX u x * partialY u x * partialXY u x +
      (p ^ 2 + partialX u x ^ 2) * partialYY u x) +
    (px * partialX u x + py * partialY u x) * (partialX u x ^ 2 + partialY u x ^ 2)

theorem wpMinimalGraphOp_def (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (x : ℝ²) :
    wpMinimalGraphOp ℘ u x =
      let p := ℘ (Complex.orthonormalBasisOneI.repr.symm x)
      let px := partialX (fun y ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y)) x
      let py := partialY (fun y ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y)) x
      p * ((p ^ 2 + partialY u x ^ 2) * partialXX u x -
          2 * partialX u x * partialY u x * partialXY u x +
          (p ^ 2 + partialX u x ^ 2) * partialYY u x) +
        (px * partialX u x + py * partialY u x) * (partialX u x ^ 2 + partialY u x ^ 2) := rfl

@[simp, grind =]
theorem wpMinimalGraphOp_one (u : ℝ² → ℝ) (x : ℝ²) :
    wpMinimalGraphOp (fun _ ↦ 1) u x = MinimalSurface.minimalGraphOp u x := by
  rw [wpMinimalGraphOp_def, MinimalSurface.minimalGraphOp_def,
    show partialX (fun _ : ℝ² ↦ (1 : ℝ)) x = 0 from by simp [partialX_def],
    show partialY (fun _ : ℝ² ↦ (1 : ℝ)) x = 0 from by simp [partialY_def]]
  ring

/-- A function `u : ℝ² → ℝ` is a **`℘`-minimal graph on open `U ⊆ ℝ²`** if `U` is open,
`u ∈ C²(U)`, `℘` is `C¹` and positive on `repr.symm '' U`, and the divergence
`∂_x(X_{℘,0}(u)) + ∂_y(X_{℘,1}(u))` vanishes everywhere on `U`. -/
def IsWpMinimalGraphOn (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 u U ∧
    (∀ x ∈ U, ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x) ∧
      0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
    ∀ x ∈ U, partialX (wpMinimalGraphFluxCoord ℘ u 0) x +
      partialY (wpMinimalGraphFluxCoord ℘ u 1) x = 0

theorem isWpMinimalGraphOn_def (℘ : ℂ → ℝ) (u : ℝ² → ℝ) (U : Set ℝ²) :
    IsWpMinimalGraphOn ℘ u U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 u U ∧
        (∀ x ∈ U, ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x) ∧
          0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
        ∀ x ∈ U, partialX (wpMinimalGraphFluxCoord ℘ u 0) x +
          partialY (wpMinimalGraphFluxCoord ℘ u 1) x = 0 := Iff.rfl

@[simp, grind =]
theorem isWpMinimalGraphOn_iff {℘ : ℂ → ℝ} {u : ℝ² → ℝ} {U : Set ℝ²} :
    IsWpMinimalGraphOn ℘ u U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 u U ∧
        (∀ x ∈ U, ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x) ∧
          0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
        ∀ x ∈ U, partialX (wpMinimalGraphFluxCoord ℘ u 0) x +
          partialY (wpMinimalGraphFluxCoord ℘ u 1) x = 0 := Iff.rfl

/-- **Euclidean minimal graph coincidence**: when `℘ ≡ 1`, `IsWpMinimalGraphOn (fun _ ↦ 1) u U`
coincides with `MinimalSurface.IsMinimalGraphOn u U`. -/
@[grind =]
theorem isWpMinimalGraphOn_one_iff {u : ℝ² → ℝ} {U : Set ℝ²} :
    IsWpMinimalGraphOn (fun _ ↦ 1) u U ↔ MinimalSurface.IsMinimalGraphOn u U := by
  rw [isWpMinimalGraphOn_iff, MinimalSurface.isMinimalGraphOn_iff_div_graphFlux_eq_zero]
  simp only [contDiffAt_const, zero_lt_one, and_self, implies_true, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have h0 : wpMinimalGraphFluxCoord (fun _ ↦ 1) u 0 = TauCeti.graphFluxCoord u 0 :=
    funext fun y ↦ wpMinimalGraphFluxCoord_one u 0 y
  have h1 : wpMinimalGraphFluxCoord (fun _ ↦ 1) u 1 = TauCeti.graphFluxCoord u 1 :=
    funext fun y ↦ wpMinimalGraphFluxCoord_one u 1 y
  rw [h0, h1]

private lemma norm_sq_gradient_r2 (u : ℝ² → ℝ) (y : ℝ²) :
    ‖∇ u y‖ ^ 2 = partialX u y ^ 2 + partialY u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner (∇ u y) (∇ u y),
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, inner_gradient_left, inner_gradient_right,
    conj_trivial, partialX_def, partialY_def]
  ring

private lemma differentiableAt_wpMinimalGraphFluxCoord {℘ : ℂ → ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x)
    (h℘ : ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x))
    (hp : 0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) :
    DifferentiableAt ℝ (wpMinimalGraphFluxCoord ℘ u 0) x ∧
      DifferentiableAt ℝ (wpMinimalGraphFluxCoord ℘ u 1) x ∧
      partialX (wpMinimalGraphFluxCoord ℘ u 0) x + partialY (wpMinimalGraphFluxCoord ℘ u 1) x =
        wpMinimalGraphOp ℘ u x /
          √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2) ^ 3 := by
  set p : ℝ² → ℝ := fun y ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y)
  have hp_cd : ContDiffAt ℝ 1 p x :=
    h℘.comp x (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt :
      ContDiffAt ℝ 1 Complex.orthonormalBasisOneI.repr.symm x)
  have hp_diff : DifferentiableAt ℝ p x := hp_cd.differentiableAt one_ne_zero
  have hfd_u : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hux_d : HasFDerivAt (partialX u)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
        (fderiv ℝ (fderiv ℝ u) x)) x := by
    have heq : partialX u =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)) ∘ fderiv ℝ u :=
      funext fun y ↦ partialX_def u y
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).hasFDerivAt.comp x
      hfd_u.hasFDerivAt
  have huy_d : HasFDerivAt (partialY u)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).comp
        (fderiv ℝ (fderiv ℝ u) x)) x := by
    have heq : partialY u =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘ fderiv ℝ u :=
      funext fun y ↦ partialY_def u y
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).hasFDerivAt.comp x
      hfd_u.hasFDerivAt
  have hgrad_sq : (fun y ↦ ‖∇ u y‖ ^ 2) = fun y ↦ partialX u y ^ 2 + partialY u y ^ 2 :=
    funext (norm_sq_gradient_r2 u)
  have hW_arg : HasFDerivAt (fun y ↦ p y ^ 2 + ‖∇ u y‖ ^ 2)
      ((2 * p x) • fderiv ℝ p x + (2 * partialX u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
            (fderiv ℝ (fderiv ℝ u) x)) +
        (2 * partialY u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).comp
            (fderiv ℝ (fderiv ℝ u) x))) x := by
    have h1 : HasFDerivAt (fun y ↦ p y ^ 2) ((2 * p x) • fderiv ℝ p x) x := by
      simpa [two_mul, add_smul] using hp_diff.hasFDerivAt.pow 2
    have h2 : HasFDerivAt (fun y ↦ partialX u y ^ 2)
        ((2 * partialX u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
            (fderiv ℝ (fderiv ℝ u) x))) x := by
      simpa [two_mul, add_smul] using hux_d.pow 2
    have h3 : HasFDerivAt (fun y ↦ partialY u y ^ 2)
        ((2 * partialY u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).comp
            (fderiv ℝ (fderiv ℝ u) x))) x := by
      simpa [two_mul, add_smul] using huy_d.pow 2
    rw [show (fun y ↦ p y ^ 2 + ‖∇ u y‖ ^ 2) =
        fun y ↦ p y ^ 2 + (partialX u y ^ 2 + partialY u y ^ 2) by
      funext y; rw [congrFun hgrad_sq y]]
    exact (h1.fun_add (h2.fun_add h3)).congr_fderiv (by ext v; simp; ring)
  set W : ℝ² → ℝ := fun y ↦ √(p y ^ 2 + ‖∇ u y‖ ^ 2)
  have hW_pos : 0 < W x := Real.sqrt_pos.mpr (by positivity)
  have hW_arg_ne : p x ^ 2 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  have hW_d : HasFDerivAt W
      ((2 * W x)⁻¹ • ((2 * p x) • fderiv ℝ p x +
        (2 * partialX u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
            (fderiv ℝ (fderiv ℝ u) x)) +
        (2 * partialY u x) •
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).comp
            (fderiv ℝ (fderiv ℝ u) x)))) x :=
    ((Real.hasDerivAt_sqrt hW_arg_ne).comp_hasFDerivAt x hW_arg).congr_fderiv
      (by ext v; simp [W, one_div])
  have hcoord0 : wpMinimalGraphFluxCoord ℘ u 0 = fun y ↦ (p y / W y) * partialX u y := by
    funext y
    rw [wpMinimalGraphFluxCoord_def, wpMinimalGraphFlux_apply, partialX_eq_gradient]
  have hcoord1 : wpMinimalGraphFluxCoord ℘ u 1 = fun y ↦ (p y / W y) * partialY u y := by
    funext y
    rw [wpMinimalGraphFluxCoord_def, wpMinimalGraphFlux_apply, partialY_eq_gradient]
  have hq : HasFDerivAt (fun y ↦ p y / W y)
      ((W x ^ 2)⁻¹ • (W x • fderiv ℝ p x - p x • fderiv ℝ W x)) x := by
    have hinv : HasFDerivAt (fun y ↦ (W y)⁻¹) (-(W x ^ 2)⁻¹ • fderiv ℝ W x) x :=
      (hasDerivAt_inv hW_pos.ne').comp_hasFDerivAt x hW_d.differentiableAt.hasFDerivAt
    have hd := hp_diff.hasFDerivAt.mul hinv
    refine hd.congr_fderiv ?_
    ext v
    rw [hW_d.fderiv]
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
    field_simp [hW_pos.ne']
    ring
  have hc0_d := hq.fun_mul hux_d
  have hc1_d := hq.fun_mul huy_d
  refine ⟨by rw [hcoord0]; exact hc0_d.differentiableAt,
    by rw [hcoord1]; exact hc1_d.differentiableAt, ?_⟩
  rw [partialX_def, partialY_def, hcoord0, hcoord1, hc0_d.fderiv, hc1_d.fderiv, hW_d.fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, ← partialX_def, ← partialY_def]
  have hxx : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      partialXX u x := by
    rw [partialXX_def, partialX_def, hux_d.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hyy : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      partialYY u x := by
    rw [partialYY_def, partialY_def, huy_d.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hsymm2 : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      partialXY u x := by
    rw [partialXY_def, partialY_def, hux_d.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hsymm1 : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      partialXY u x :=
    (hu.isSymmSndFDerivAt (by simp) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1)).trans hsymm2
  rw [hxx, hyy, hsymm1, hsymm2, wpMinimalGraphOp_def]
  have hW_sq : W x ^ 2 = p x ^ 2 + partialX u x ^ 2 + partialY u x ^ 2 := by
    dsimp only [W]
    rw [Real.sq_sqrt (by positivity), congrFun hgrad_sq x]
    ring
  dsimp only [p] at hW_sq ⊢
  field_simp [hW_pos.ne']
  rw [show W x ^ 3 = W x * W x ^ 2 by ring, hW_sq]
  ring

/-- Pointwise divergence identity for `wpMinimalGraphFlux`:
`∂_x(X_{℘,0}(u)) + ∂_y(X_{℘,1}(u)) = wpMinimalGraphOp ℘ u / (√(℘² + ‖∇u‖²))³`. -/
theorem div_wpMinimalGraphFlux_eq_of_contDiffAt {℘ : ℂ → ℝ} {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x)
    (h℘ : ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x))
    (hp : 0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) :
    partialX (wpMinimalGraphFluxCoord ℘ u 0) x + partialY (wpMinimalGraphFluxCoord ℘ u 1) x =
      wpMinimalGraphOp ℘ u x /
        √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2) ^ 3 :=
  (differentiableAt_wpMinimalGraphFluxCoord hu h℘ hp).2.2

/-- Characterization of `IsWpMinimalGraphOn` via vanishing of `wpMinimalGraphOp`. -/
theorem isWpMinimalGraphOn_iff_wpMinimalGraphOp_eq_zero {℘ : ℂ → ℝ} {u : ℝ² → ℝ} {U : Set ℝ²} :
    IsWpMinimalGraphOn ℘ u U ↔
      IsOpen U ∧ ContDiffOn ℝ 2 u U ∧
        (∀ x ∈ U, ContDiffAt ℝ 1 ℘ (Complex.orthonormalBasisOneI.repr.symm x) ∧
          0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
        ∀ x ∈ U, wpMinimalGraphOp ℘ u x = 0 := by
  rw [isWpMinimalGraphOn_iff]
  refine and_congr_right fun hU ↦ and_congr_right fun hu ↦ and_congr_right fun h℘ ↦ ?_
  refine forall₂_congr fun x hx ↦ ?_
  rw [div_wpMinimalGraphFlux_eq_of_contDiffAt (hu.contDiffAt (hU.mem_nhds hx))
    (h℘ x hx).1 (h℘ x hx).2, div_eq_zero_iff]
  have hp_x : 0 < ℘ (Complex.orthonormalBasisOneI.repr.symm x) := (h℘ x hx).2
  have hne : √(℘ (Complex.orthonormalBasisOneI.repr.symm x) ^ 2 + ‖∇ u x‖ ^ 2) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [hne, or_false]

/-- **Conformal minimal immersion factor** `λ = ℘(f)^2 * (‖∂_z f‖ + ‖∂_{\bar z} f‖)^2`. -/
noncomputable def wpConformalImmersionFactor (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ℘ (f z) ^ 2 * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ^ 2

theorem wpConformalImmersionFactor_def (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    wpConformalImmersionFactor ℘ f z =
      ℘ (f z) ^ 2 * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ^ 2 := rfl

theorem wpConformalImmersionFactor_nonneg (℘ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ wpConformalImmersionFactor ℘ f z := by
  rw [wpConformalImmersionFactor_def]; positivity

/-- Horizontal component of the unit normal `\eqref{nn}` to a conformal minimal graph in
`(Ω, ℘) × ℝ`: `N₁ = (2 i m / (1 + m)) * (∂_z f / ψ)`. -/
noncomputable def wpMinimalUnitNormalHoriz (f ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((2 : ℂ) * Complex.I * (wpBeltramiModulus f z : ℂ) /
    (1 + (wpBeltramiModulus f z : ℂ))) * (planarWirtingerDeriv f z / ψ z)

/-- Vertical component of the unit normal `\eqref{nn}` to a conformal minimal graph in
`(Ω, ℘) × ℝ`: `N₂ = (1 - m) / (1 + m)`. -/
noncomputable def wpMinimalUnitNormalVert (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - wpBeltramiModulus f z) / (1 + wpBeltramiModulus f z)

theorem wpMinimalUnitNormalHoriz_def (f ψ : ℂ → ℂ) (z : ℂ) :
    wpMinimalUnitNormalHoriz f ψ z =
      ((2 : ℂ) * Complex.I * (wpBeltramiModulus f z : ℂ) /
        (1 + (wpBeltramiModulus f z : ℂ))) * (planarWirtingerDeriv f z / ψ z) := rfl

theorem wpMinimalUnitNormalVert_def (f : ℂ → ℂ) (z : ℂ) :
    wpMinimalUnitNormalVert f z =
      (1 - wpBeltramiModulus f z) / (1 + wpBeltramiModulus f z) := rfl

/-- Unit-norm identity `\eqref{nn}` in `(Ω, ℘) × ℝ`:
`℘(f z)^2 * ‖N₁‖^2 + N₂^2 = 1` whenever `wpHopfDiff ℘ f z = ψ z ^ 2` with `ψ z ≠ 0` and
`0 < ℘ (f z)`. -/
theorem wpMinimalUnitNormal_norm_sq {℘ : ℂ → ℝ} {f ψ : ℂ → ℂ} {z : ℂ}
    (h℘ : 0 < ℘ (f z)) (hψ : ψ z ≠ 0) (hhopf : wpHopfDiff ℘ f z = ψ z ^ 2) :
    ℘ (f z) ^ 2 * ‖wpMinimalUnitNormalHoriz f ψ z‖ ^ 2 + wpMinimalUnitNormalVert f z ^ 2 = 1 := by
  set m := wpBeltramiModulus f z
  have hm0 : 0 ≤ m := wpBeltramiModulus_nonneg f z
  have hm1 : 1 + m ≠ 0 := by linarith
  have hfz0 : planarWirtingerDeriv f z ≠ 0 := by
    intro h0
    apply hψ
    have hsq : ψ z ^ 2 = 0 := by rw [← hhopf, wpHopfDiff_apply, h0, mul_zero, zero_mul]
    exact sq_eq_zero_iff.mp hsq
  have hψ2 : ‖ψ z‖ ^ 2 = ℘ (f z) ^ 2 * m * ‖planarWirtingerDeriv f z‖ ^ 2 := by
    have h := congrArg norm hhopf
    rw [norm_pow, wpHopfDiff_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h℘, norm_star] at h
    have hmb : ‖planarWirtingerDerivBar f z‖ = m * ‖planarWirtingerDeriv f z‖ := by
      rw [show m = ‖planarWirtingerDerivBar f z / planarWirtingerDeriv f z‖ from rfl, norm_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfz0)]
    rw [hmb] at h
    rw [← h]
    ring
  rw [wpMinimalUnitNormalHoriz_def, wpMinimalUnitNormalVert_def, norm_mul, norm_div, norm_div,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hm0, show (1 + (m : ℂ)) = ((1 + m : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + m)]
  rw [mul_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow, one_pow, mul_one]
  have hden : 0 < ‖ψ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have hdiv : ℘ (f z) ^ 2 * (2 ^ 2 * m ^ 2 / (1 + m) ^ 2 *
      (‖planarWirtingerDeriv f z‖ ^ 2 / ‖ψ z‖ ^ 2)) = 4 * m / (1 + m) ^ 2 := by
    rw [← mul_div_assoc', ← mul_div_assoc', hψ2]
    have hfz_n0 : ‖planarWirtingerDeriv f z‖ ≠ 0 := norm_ne_zero_iff.mpr hfz0
    by_cases hm_eq : m = 0
    · simp [hm_eq]
    · field_simp [hm1, h℘.ne', hm_eq, hfz_n0]
      ring
  rw [hdiv, show wpBeltramiModulus f z = m from rfl]
  field_simp [hm1]
  ring

/-- Orthogonality of the unit normal `\eqref{nn}` to coordinate tangent vectors
`(∂_x f, ∂_x t)` and `(∂_y f, ∂_y t)` in `(Ω, ℘) × ℝ` when `wpHopfDiff ℘ f z = ψ z ^ 2` and
`∂_z t(z) = I * ψ(z)`. -/
theorem wpMinimalUnitNormal_orthogonal {℘ : ℂ → ℝ} {f ψ : ℂ → ℂ} {t : ℂ → ℝ} {z : ℂ}
    (h℘ : 0 < ℘ (f z)) (hψ : ψ z ≠ 0) (hhopf : wpHopfDiff ℘ f z = ψ z ^ 2)
    (htz : planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z = Complex.I * ψ z)
    (ht : DifferentiableAt ℝ t z) :
    (℘ (f z) ^ 2 * inner ℝ (wpMinimalUnitNormalHoriz f ψ z) (fderiv ℝ f z 1) +
        wpMinimalUnitNormalVert f z * fderiv ℝ t z 1 = 0) ∧
      (℘ (f z) ^ 2 * inner ℝ (wpMinimalUnitNormalHoriz f ψ z) (fderiv ℝ f z Complex.I) +
        wpMinimalUnitNormalVert f z * fderiv ℝ t z Complex.I = 0) := by
  have hfz0 : planarWirtingerDeriv f z ≠ 0 := by
    intro h0
    apply hψ
    exact sq_eq_zero_iff.mp (by rw [← hhopf, wpHopfDiff_apply, h0, mul_zero, zero_mul])
  have hfzb_eq : star (planarWirtingerDerivBar f z) =
      ψ z ^ 2 / (((℘ (f z) : ℂ) ^ 2) * planarWirtingerDeriv f z) := by
    have hp0 : (℘ (f z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h℘.ne'
    rw [← hhopf, wpHopfDiff_apply]
    field_simp [hp0, hfz0]
  have hm_eq : (wpBeltramiModulus f z : ℂ) * ‖planarWirtingerDeriv f z‖ ^ 2 =
      ‖ψ z‖ ^ 2 / ℘ (f z) ^ 2 := by
    have h := congrArg norm hhopf
    rw [norm_pow, wpHopfDiff_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h℘, norm_star] at h
    have hmb : ‖planarWirtingerDerivBar f z‖ =
        wpBeltramiModulus f z * ‖planarWirtingerDeriv f z‖ := by
      rw [wpBeltramiModulus_apply, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfz0)]
    rw [hmb] at h
    have hval : (wpBeltramiModulus f z * ‖planarWirtingerDeriv f z‖ ^ 2 : ℝ) =
        ‖ψ z‖ ^ 2 / ℘ (f z) ^ 2 := by
      field_simp [h℘.ne']
      linarith [h]
    exact_mod_cast hval
  have hm1 : (1 + (wpBeltramiModulus f z : ℂ)) ≠ 0 := by
    have : 0 < 1 + wpBeltramiModulus f z := by linarith [wpBeltramiModulus_nonneg f z]
    exact_mod_cast this.ne'
  have hpair : ((℘ (f z) : ℂ) ^ 2) *
      (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
        star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z) +
      2 * (wpMinimalUnitNormalVert f z : ℂ) *
        star (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z) = 0 := by
    have hns1 : planarWirtingerDeriv f z * star (planarWirtingerDeriv f z) =
        ((‖planarWirtingerDeriv f z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
    have hnsψ : ψ z * star (ψ z) = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
    have hfzb_c : planarWirtingerDerivBar f z =
        star (ψ z) ^ 2 / (((℘ (f z) : ℂ) ^ 2) * star (planarWirtingerDeriv f z)) := by
      simpa only [RCLike.star_def, starRingEnd_self_apply, map_div₀, map_pow, map_mul,
        conj_ofReal] using congrArg star hfzb_eq
    have hp_ne : (℘ (f z) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h℘.ne'
    have hfz_s : star (planarWirtingerDeriv f z) ≠ 0 := star_ne_zero.mpr hfz0
    have hψ_s : star (ψ z) ≠ 0 := star_ne_zero.mpr hψ
    have hm_c : ((℘ (f z) : ℂ) ^ 2) * (wpBeltramiModulus f z : ℂ) *
        ((‖planarWirtingerDeriv f z‖ ^ 2 : ℝ) : ℂ) = ψ z * star (ψ z) := by
      rw [hnsψ]
      have hm_eq' := congrArg (fun x : ℂ ↦ ((℘ (f z) : ℂ) ^ 2) * x) hm_eq
      push_cast at hm_eq' ⊢
      field_simp [hp_ne] at hm_eq' ⊢
      linear_combination hm_eq'
    rw [wpMinimalUnitNormalHoriz_def, wpMinimalUnitNormalVert_def, htz, hfzb_c]
    simp only [RCLike.star_def, map_mul, map_div₀, map_add, map_one, map_ofNat,
      conj_I, conj_ofReal]
    rw [show (starRingEnd ℂ) (planarWirtingerDeriv f z) = star (planarWirtingerDeriv f z) from rfl,
      show (starRingEnd ℂ) (ψ z) = star (ψ z) from rfl] at *
    have hmul_div : ((℘ (f z) : ℂ) ^ 2) *
        ((2 * Complex.I * (wpBeltramiModulus f z : ℂ) / (1 + (wpBeltramiModulus f z : ℂ))) *
          (planarWirtingerDeriv f z / ψ z) * star (planarWirtingerDeriv f z)) =
        (2 * Complex.I / (1 + (wpBeltramiModulus f z : ℂ))) * star (ψ z) := by
      calc ((℘ (f z) : ℂ) ^ 2) *
            ((2 * Complex.I * (wpBeltramiModulus f z : ℂ) / (1 + (wpBeltramiModulus f z : ℂ))) *
              (planarWirtingerDeriv f z / ψ z) * star (planarWirtingerDeriv f z))
          = (2 * Complex.I / ((1 + (wpBeltramiModulus f z : ℂ)) * ψ z)) *
              (((℘ (f z) : ℂ) ^ 2) * (wpBeltramiModulus f z : ℂ) *
                (planarWirtingerDeriv f z * star (planarWirtingerDeriv f z))) := by
              field_simp [hm1, hψ]
        _ = (2 * Complex.I / ((1 + (wpBeltramiModulus f z : ℂ)) * ψ z)) * (ψ z * star (ψ z)) := by
            rw [hns1, hm_c]
        _ = (2 * Complex.I / (1 + (wpBeltramiModulus f z : ℂ))) * star (ψ z) := by
            field_simp [hm1, hψ]
    have hdiv2 : ((℘ (f z) : ℂ) ^ 2) *
        ((2 * (-Complex.I) * (wpBeltramiModulus f z : ℂ) / (1 + (wpBeltramiModulus f z : ℂ))) *
          (star (planarWirtingerDeriv f z) / star (ψ z)) *
          (star (ψ z) ^ 2 / (((℘ (f z) : ℂ) ^ 2) * star (planarWirtingerDeriv f z)))) =
        (-2 * Complex.I * (wpBeltramiModulus f z : ℂ) / (1 + (wpBeltramiModulus f z : ℂ))) *
          star (ψ z) := by
      field_simp [hm1, hp_ne, hfz_s, hψ_s]
    rw [mul_add, hmul_div, hdiv2]
    push_cast
    field_simp [hm1]
    ring
  have hfz1 : fderiv ℝ f z 1 =
      planarWirtingerDeriv f z + planarWirtingerDerivBar f z := by
    simpa using fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1
  have hfzI : fderiv ℝ f z Complex.I =
      Complex.I * (planarWirtingerDeriv f z - planarWirtingerDerivBar f z) := by
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z Complex.I]
    simp only [conj_I]
    ring
  have hdt (v : ℂ) : (fderiv ℝ t z v : ℂ) = fderiv ℝ (fun w ↦ (t w : ℂ)) z v := by
    have hfun : (fun w ↦ (t w : ℂ)) = ofRealCLM ∘ t := rfl
    rw [hfun, (ofRealCLM.hasFDerivAt.comp z ht.hasFDerivAt).fderiv]
    simp
  have hdt1 : fderiv ℝ t z 1 = 2 * (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).re := by
    have h1 := congrArg Complex.re (hdt 1)
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      planarWirtingerDerivBar_ofReal_eq_star] at h1
    simp only [ofReal_re, mul_one, map_one, RCLike.star_def, add_re, conj_re] at h1
    linarith [h1]
  have hdtI : fderiv ℝ t z Complex.I =
      -2 * (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).im := by
    have h1 := congrArg Complex.re (hdt Complex.I)
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
      planarWirtingerDerivBar_ofReal_eq_star] at h1
    simp only [ofReal_re, RCLike.star_def, add_re, mul_re, I_re, I_im, conj_re, conj_im] at h1
    linarith [h1]
  have hinner (N v : ℂ) : (inner ℝ N v : ℝ) = (N * star v).re := by
    simp [Complex.inner, mul_re, RCLike.star_def, conj_re, conj_im]
    ring
  have hre_id : inner ℝ (wpMinimalUnitNormalHoriz f ψ z) (fderiv ℝ f z 1) =
      (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
        star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).re := by
    rw [hinner, hfz1, star_add, mul_add]
    simp only [RCLike.star_def, add_re, mul_re, conj_re, conj_im]
    ring
  have him_id : inner ℝ (wpMinimalUnitNormalHoriz f ψ z) (fderiv ℝ f z Complex.I) =
      (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
        star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).im := by
    rw [hinner, hfzI, star_mul, star_sub]
    simp only [RCLike.star_def, add_im, sub_im, mul_im, mul_re, sub_re, conj_I, neg_re, neg_im,
      I_re, I_im, conj_re, conj_im]
    ring
  have hc_split (a : ℝ) (w : ℂ) :
      ((a : ℂ) * w).re = a * w.re ∧ ((a : ℂ) * w).im = a * w.im := by simp
  have hc2 (w : ℂ) : ((2 : ℂ) * w).re = 2 * w.re ∧ ((2 : ℂ) * w).im = 2 * w.im := by simp
  have hpair_re := congrArg Complex.re hpair
  have hpair_im := congrArg Complex.im hpair
  rw [← ofReal_pow, add_re, mul_assoc ((2 : ℂ))] at hpair_re
  rw [← ofReal_pow, add_im, mul_assoc ((2 : ℂ))] at hpair_im
  constructor
  · have hr : ℘ (f z) ^ 2 * (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
          star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).re +
        wpMinimalUnitNormalVert f z *
          (2 * (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).re) = 0 := by
      have h0 : ℘ (f z) ^ 2 * (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
            star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).re +
          2 * (wpMinimalUnitNormalVert f z *
            (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).re) = 0 := by
        simpa only [hc_split, hc2, RCLike.star_def, conj_re, zero_re] using hpair_re
      linarith [h0]
    rw [← hre_id, ← hdt1] at hr
    exact hr
  · have hi : ℘ (f z) ^ 2 * (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
          star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).im +
        wpMinimalUnitNormalVert f z *
          (-2 * (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).im) = 0 := by
      have h0 : ℘ (f z) ^ 2 * (wpMinimalUnitNormalHoriz f ψ z * star (planarWirtingerDeriv f z) +
            star (wpMinimalUnitNormalHoriz f ψ z) * planarWirtingerDerivBar f z).im -
          2 * (wpMinimalUnitNormalVert f z *
            (planarWirtingerDeriv (fun w ↦ (t w : ℂ)) z).im) = 0 := by
        simpa only [hc_split, hc2, RCLike.star_def, conj_im, zero_im, mul_neg,
          sub_eq_add_neg] using hpair_im
      linarith [h0]
    rw [← him_id, ← hdtI] at hi
    exact hi

private lemma hasDerivAt_fderiv_line {f : ℂ → ℝ} {z v : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • v) v) (iteratedFDeriv ℝ 2 f z ![v, v]) 0 := by
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)) (z + (0 : ℝ) • v) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_smul, add_zero] using
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd2.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  rw [iteratedFDeriv_two_apply]
  exact happ.comp_hasDerivAt (0 : ℝ) hline

private lemma laplacian_comp_real {φ : ℝ → ℝ} {g : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : ContDiffAt ℝ 2 g z) :
    Δ (fun w ↦ φ (g w)) z =
      deriv φ (g z) * Δ g z + deriv (deriv φ) (g z) * ‖∇ g z‖ ^ 2 := by
  have hcomp_cd : ContDiffAt ℝ 2 (fun w ↦ φ (g w)) z := hφ.comp z hg
  have hdir (v : ℂ) :
      iteratedFDeriv ℝ 2 (fun w ↦ φ (g w)) z ![v, v] =
        deriv φ (g z) * iteratedFDeriv ℝ 2 g z ![v, v] +
          deriv (deriv φ) (g z) * (fderiv ℝ g z v) ^ 2 := by
    have hfd_comp : ∀ᶠ w in 𝓝 z,
        fderiv ℝ (fun y ↦ φ (g y)) w v = deriv φ (g w) * fderiv ℝ g w v := by
      have hg_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w :=
        ((hg.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)).mono fun _ hw ↦
          hw.differentiableAt one_ne_zero
      have hφ_ev : ∀ᶠ w in 𝓝 (g z), DifferentiableAt ℝ φ w :=
        ((hφ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)).mono fun _ hw ↦
          hw.differentiableAt one_ne_zero
      filter_upwards [hg_ev, hg.continuousAt.eventually hφ_ev] with w hgw hφw
      have hcomp := hφw.hasDerivAt.comp_hasFDerivAt w hgw.hasFDerivAt
      rw [show (fun y ↦ φ (g y)) = φ ∘ g from rfl, hcomp.fderiv]
      simp [smul_eq_mul]
    have hfd_lhs := hasDerivAt_fderiv_line (v := v) hcomp_cd
    have hfd_rhs : HasDerivAt (fun t : ℝ ↦ deriv φ (g (z + t • v)) * fderiv ℝ g (z + t • v) v)
        (deriv (deriv φ) (g z) * fderiv ℝ g z v * fderiv ℝ g z v +
          deriv φ (g z) * iteratedFDeriv ℝ 2 g z ![v, v]) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hg_line : HasDerivAt (fun t : ℝ ↦ g (z + t • v)) (fderiv ℝ g z v) 0 := by
        have hg0 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using (hg.differentiableAt (by norm_num)).hasFDerivAt
        exact hg0.comp_hasDerivAt (0 : ℝ) hline
      have hφ'_cd : ContDiffAt ℝ 1 (deriv φ) (g z) := by
        have hc := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (g z)
          (hφ.fderiv_right (m := 1) (by norm_num))
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      have hφ' : HasDerivAt (deriv φ) (deriv (deriv φ) (g z)) (g (z + (0 : ℝ) • v)) := by
        simpa only [zero_smul, add_zero] using
          (hφ'_cd.differentiableAt one_ne_zero).hasDerivAt
      have hd1 : HasDerivAt (fun t : ℝ ↦ deriv φ (g (z + t • v)))
          (deriv (deriv φ) (g z) * fderiv ℝ g z v) 0 := by
        simpa only [Function.comp_def, zero_smul, add_zero] using hφ'.comp 0 hg_line
      simpa only [zero_smul, add_zero] using hd1.fun_mul (hasDerivAt_fderiv_line (v := v) hg)
    have hev_line : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ φ (g y)) (z + t • v) v) =ᶠ[𝓝 0]
        fun t ↦ deriv φ (g (z + t • v)) * fderiv ℝ g (z + t • v) v := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have htend : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 0) (𝓝 z) := by
        simpa only [zero_smul, add_zero] using hcont.tendsto
      exact htend.eventually hfd_comp
    have huniq := (hfd_lhs.congr_of_eventuallyEq hev_line.symm).unique hfd_rhs
    linarith [huniq]
  have hgrad : ‖∇ g z‖ ^ 2 = fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z Complex.I ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← Complex.orthonormalBasisOneI.sum_inner_mul_inner (∇ g z) (∇ g z)]
    simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_gradient_left, inner_gradient_right, conj_trivial]
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [hdir 1, hdir Complex.I, hgrad]
  ring

private lemma norm_sq_gradient_log {m : ℂ → ℝ} {z : ℂ} (hm : DifferentiableAt ℝ m z)
    (hm0 : m z ≠ 0) :
    ‖∇ (fun w ↦ Real.log (m w)) z‖ ^ 2 = ‖∇ m z‖ ^ 2 / m z ^ 2 := by
  have hfd : fderiv ℝ (fun w ↦ Real.log (m w)) z = (m z)⁻¹ • fderiv ℝ m z :=
    ((Real.hasDerivAt_log hm0).comp_hasFDerivAt z hm.hasFDerivAt).fderiv
  have hgrad : ∇ (fun w ↦ Real.log (m w)) z = (m z)⁻¹ • ∇ m z := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hfd, smul_apply,
      smul_eq_mul]
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, abs_inv, inv_pow, sq_abs, inv_mul_eq_div]

/-- **Exact Gaussian curvature formula (`\eqref{curva}`)**: for a `C³` `wp`-harmonic map `f` on
open `D` with `℘` `C³` and positive near `f z`, whenever `wpHopfDiff ℘ f z ≠ 0`, setting
`m = wpBeltramiModulus f`, `μ = wpBeltramiSqrtModulus f`, and `λ = wpConformalImmersionFactor ℘ f`,
the Gaussian curvature `K_Σ(z) = -Δ(log λ)(z) / (2 λ(z))` satisfies
`K_Σ(z) = -‖∇m(z)‖² / (λ(z) μ(z)² (1 + μ(z)²)²) +`
`K_℘(f z) J_℘(f)(z) (1 - μ(z)⁴) / (λ(z) (1 + μ(z)²)²)`. -/
theorem wpMinimalCurvature_eq_curva {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hhopf0 : wpHopfDiff ℘ f z ≠ 0) :
    let m := wpBeltramiModulus f
    let μ := wpBeltramiSqrtModulus f
    let lam := wpConformalImmersionFactor ℘ f;
    -(Δ (fun w ↦ Real.log (lam w)) z) / (2 * lam z) =
      -(‖∇ m z‖ ^ 2) / (lam z * μ z ^ 2 * (1 + μ z ^ 2) ^ 2) +
        conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z * (1 - μ z ^ 4) /
          (lam z * (1 + μ z ^ 2) ^ 2) := by
  intro m μ lam
  have hfz0 : planarWirtingerDeriv f z ≠ 0 := by
    intro h0; apply hhopf0; simp [wpHopfDiff_apply, h0]
  have hfzb0 : planarWirtingerDerivBar f z ≠ 0 := by
    intro h0; apply hhopf0; simp [wpHopfDiff_apply, h0]
  have hf3z : ContDiffAt ℝ 3 f z := hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz)
  have hcd_fz : ContDiffAt ℝ 2 (planarWirtingerDeriv f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).1
  have hcd_fzb : ContDiffAt ℝ 2 (planarWirtingerDerivBar f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).2
  obtain ⟨hcd_m, hm_pos⟩ := contDiffAt_wpBeltramiModulus hf3z hfz0 hfzb0
  have hcd_logm : ContDiffAt ℝ 2 (fun w ↦ Real.log (m w)) z :=
    ContDiffAt.log hcd_m hm_pos.ne'
  have hcd_one_add : ContDiffAt ℝ 2 (fun w ↦ Real.log (1 + m w)) z :=
    ContDiffAt.log (contDiffAt_const.add hcd_m) (by linarith)
  have hhopf_ana : AnalyticAt ℂ (wpHopfDiff ℘ f) z := by
    have h℘2_ev : ∀ᶠ w in 𝓝 (f z), ContDiffAt ℝ 2 ℘ w :=
      (h℘3.of_le (by norm_num)).eventually (by norm_num)
    have hcd2_℘ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 ℘ (f w) :=
      hf3z.continuousAt.eventually h℘2_ev
    obtain ⟨U, hU_mem, hU_prop⟩ := eventually_iff_exists_mem.mp hcd2_℘
    obtain ⟨V, hVU, hV_open, hVz⟩ := _root_.mem_nhds_iff.mp hU_mem
    have hVD : IsOpen (V ∩ D) := hV_open.inter hf_harm.isOpen
    have hharm_V : IsWpHarmonicOn ℘ f (V ∩ D) := hf_harm.mono hVD inter_subset_right
    have hdiff_V := differentiableOn_wpHopfDiff_of_isWpHarmonicOn hharm_V fun w hw ↦
      hU_prop w (hVU hw.1)
    exact hdiff_V.analyticAt (hVD.mem_nhds ⟨hVz, hz⟩)
  have hΔ_hopf : Δ (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖) z = 0 :=
    (hhopf_ana.harmonicAt_log_norm hhopf0).2.self_of_nhds
  have hev_lam : (fun w ↦ Real.log (lam w)) =ᶠ[𝓝 z]
      fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖ + 2 * Real.log (1 + m w) - Real.log (m w) := by
    have hev_fz := hcd_fz.continuousAt.eventually_ne hfz0
    have hev_fzb := hcd_fzb.continuousAt.eventually_ne hfzb0
    have hev_℘ := hf3z.continuousAt.eventually
      (h℘3.continuousAt.eventually_const_lt (hf_harm.pos hz))
    filter_upwards [hev_fz, hev_fzb, hev_℘] with w hfw hfbw h℘w
    have hm_w : 0 < m w := by
      rw [show m w = ‖planarWirtingerDerivBar f w / planarWirtingerDeriv f w‖ from rfl, norm_div]
      exact div_pos (norm_pos_iff.mpr hfbw) (norm_pos_iff.mpr hfw)
    have hhopf_w : ‖wpHopfDiff ℘ f w‖ =
        ℘ (f w) ^ 2 * ‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ := by
      rw [wpHopfDiff_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg h℘w.le, norm_star]
    have hmb : ‖planarWirtingerDerivBar f w‖ = m w * ‖planarWirtingerDeriv f w‖ := by
      rw [show m w = ‖planarWirtingerDerivBar f w / planarWirtingerDeriv f w‖ from rfl, norm_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfw)]
    have hlam_eq : lam w = ‖wpHopfDiff ℘ f w‖ * (1 + m w) ^ 2 / m w := by
      rw [show lam w = wpConformalImmersionFactor ℘ f w from rfl,
        wpConformalImmersionFactor_def, hhopf_w, hmb]
      field_simp [hm_w.ne']
    have hhopf_pos : 0 < ‖wpHopfDiff ℘ f w‖ := by
      rw [hhopf_w]
      exact mul_pos (mul_pos (sq_pos_of_pos h℘w) (norm_pos_iff.mpr hfw)) (norm_pos_iff.mpr hfbw)
    rw [hlam_eq, Real.log_div (mul_pos hhopf_pos (sq_pos_of_pos (by linarith))).ne' hm_w.ne',
      Real.log_mul hhopf_pos.ne' (sq_pos_of_pos (by linarith)).ne', Real.log_pow]
    push_cast; ring
  have hφ_cd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.log (1 + Real.exp x)) :=
    (ContDiff.log (contDiff_const.add Real.contDiff_exp) fun x ↦ by positivity)
  have hφ_d1 (x : ℝ) : deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) x =
      Real.exp x / (1 + Real.exp x) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
        (Real.exp x / (1 + Real.exp x)) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_exp x)).log (by positivity)
    exact hd.deriv
  have hφ_d2 : deriv (deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t))) (Real.log (m z)) =
      m z / (1 + m z) ^ 2 := by
    have heq : deriv (fun t : ℝ ↦ Real.log (1 + Real.exp t)) =
        fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) := funext hφ_d1
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
        (Real.exp (Real.log (m z)) / (1 + Real.exp (Real.log (m z))) ^ 2) (Real.log (m z)) := by
      have hexp := Real.hasDerivAt_exp (Real.log (m z))
      have hden := (hasDerivAt_const (Real.log (m z)) (1 : ℝ)).fun_add hexp
      convert hexp.fun_div hden (by positivity) using 1
      ring
    rw [heq, hd.deriv, Real.exp_log hm_pos]
  have hΔ_one_add : Δ (fun w ↦ Real.log (1 + m w)) z =
      (m z / (1 + m z)) * Δ (fun w ↦ Real.log (m w)) z +
        (m z / (1 + m z) ^ 2) * (‖∇ m z‖ ^ 2 / m z ^ 2) := by
    have hev_φ : (fun w ↦ Real.log (1 + m w)) =ᶠ[𝓝 z]
        fun w ↦ Real.log (1 + Real.exp (Real.log (m w))) := by
      filter_upwards [hcd_m.continuousAt.eventually_const_lt hm_pos] with w hw
      rw [Real.exp_log hw]
    rw [(InnerProductSpace.laplacian_congr_nhds hev_φ).eq_of_nhds,
      laplacian_comp_real hφ_cd.contDiffAt hcd_logm,
      hφ_d1, Real.exp_log hm_pos, hφ_d2,
      norm_sq_gradient_log (hcd_m.differentiableAt (by norm_num)) hm_pos.ne']
  have hcd_hopf : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖) z :=
    (hhopf_ana.harmonicAt_log_norm hhopf0).1
  have hΔ_lam : Δ (fun w ↦ Real.log (lam w)) z =
      2 * Δ (fun w ↦ Real.log (1 + m w)) z - Δ (fun w ↦ Real.log (m w)) z := by
    have hcd_add : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖ +
        (2 : ℝ) • Real.log (1 + m w)) z :=
      hcd_hopf.add (hcd_one_add.const_smul (2 : ℝ))
    have hadd_eq : Δ (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖ + (2 : ℝ) • Real.log (1 + m w)) z =
        Δ (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖) z +
          Δ ((2 : ℝ) • fun w ↦ Real.log (1 + m w)) z :=
      hcd_hopf.laplacian_add (hcd_one_add.const_smul (2 : ℝ))
    have hsub_eq := hcd_add.laplacian_sub hcd_logm
    have hsm : Δ ((2 : ℝ) • fun w ↦ Real.log (1 + m w)) z =
        2 * Δ (fun w ↦ Real.log (1 + m w)) z := by
      simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul (2 : ℝ) hcd_one_add
    have hlam_f : (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖ + 2 * Real.log (1 + m w) - Real.log (m w)) =
        (fun w ↦ Real.log ‖wpHopfDiff ℘ f w‖ + (2 : ℝ) • Real.log (1 + m w)) -
          fun w ↦ Real.log (m w) := rfl
    rw [(InnerProductSpace.laplacian_congr_nhds hev_lam).eq_of_nhds, hlam_f]
    erw [hsub_eq, hadd_eq, hsm, hΔ_hopf, zero_add]
  have hlam_pos : 0 < lam z := by
    rw [show lam z = wpConformalImmersionFactor ℘ f z from rfl, wpConformalImmersionFactor_def]
    exact mul_pos (sq_pos_of_pos (hf_harm.pos hz))
      (sq_pos_of_pos (add_pos (norm_pos_iff.mpr hfz0) (norm_pos_iff.mpr hfzb0)))
  have hμ_sq : μ z ^ 2 = m z := wpBeltramiSqrtModulus_sq f z
  have hμ_pow4 : μ z ^ 4 = m z ^ 2 := by rw [show μ z ^ 4 = (μ z ^ 2) ^ 2 by ring, hμ_sq]
  have hm1_ne : 1 + m z ≠ 0 := by linarith
  have hm_ne : m z ≠ 0 := hm_pos.ne'
  have hm_id : (m z / (1 + m z) ^ 2) * (‖∇ m z‖ ^ 2 / m z ^ 2) =
      ‖∇ m z‖ ^ 2 / (m z * (1 + m z) ^ 2) := by
    field_simp [hm_ne, hm1_ne]
  rw [hΔ_lam, hΔ_one_add, hm_id, laplacian_log_wpBeltramiModulus hf_harm hf3 hz h℘3 hfz0 hfzb0,
    hμ_sq, hμ_pow4]
  field_simp [hlam_pos.ne', hm_ne, hm1_ne]
  ring

/-- **Exact Gaussian curvature formula (`\eqref{kal}`) in terms of `μ = √m`**:
`K_Σ(z) = -4 ‖∇μ(z)‖² / (λ(z) (1 + μ(z)²)²) +`
`K_℘(f z) J_℘(f)(z) (1 - μ(z)⁴) / (λ(z) (1 + μ(z)²)²)`. -/
theorem wpMinimalCurvature_eq_kal {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hhopf0 : wpHopfDiff ℘ f z ≠ 0) :
    let μ := wpBeltramiSqrtModulus f
    let lam := wpConformalImmersionFactor ℘ f;
    (-(Δ (fun w ↦ Real.log (lam w)) z)) / (2 * lam z) =
      -(4 * ‖∇ μ z‖ ^ 2) / (lam z * (1 + μ z ^ 2) ^ 2) +
        conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z * (1 - μ z ^ 4) /
          (lam z * (1 + μ z ^ 2) ^ 2) := by
  intro μ lam
  have hfz0 : planarWirtingerDeriv f z ≠ 0 := by
    intro h0; apply hhopf0; simp [wpHopfDiff_apply, h0]
  have hfzb0 : planarWirtingerDerivBar f z ≠ 0 := by
    intro h0; apply hhopf0; simp [wpHopfDiff_apply, h0]
  have hf3z : ContDiffAt ℝ 3 f z := hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz)
  obtain ⟨hcd_m, hm_pos⟩ := contDiffAt_wpBeltramiModulus hf3z hfz0 hfzb0
  have hcd_μ : ContDiffAt ℝ 1 μ z := (ContDiffAt.sqrt hcd_m hm_pos.ne').of_le (by norm_num)
  have hμ_diff : DifferentiableAt ℝ μ z := hcd_μ.differentiableAt one_ne_zero
  have hm_sq : wpBeltramiModulus f = fun w ↦ μ w ^ 2 := by
    funext w; exact (wpBeltramiSqrtModulus_sq f w).symm
  have hgrad_m : ∇ (wpBeltramiModulus f) z = (2 * μ z) • ∇ μ z := by
    have hfd : fderiv ℝ (wpBeltramiModulus f) z = (2 * μ z) • fderiv ℝ μ z := by
      rw [hm_sq]
      exact HasFDerivAt.fderiv (by simpa [two_mul, add_smul] using hμ_diff.hasFDerivAt.pow 2)
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hfd, smul_apply,
      smul_eq_mul]
  have hnorm_m : ‖∇ (wpBeltramiModulus f) z‖ ^ 2 = 4 * μ z ^ 2 * ‖∇ μ z‖ ^ 2 := by
    rw [hgrad_m, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    ring
  have hμ_pos : 0 < μ z := Real.sqrt_pos.mpr hm_pos
  have hlam_pos : 0 < lam z := by
    rw [show lam z = wpConformalImmersionFactor ℘ f z from rfl, wpConformalImmersionFactor_def]
    exact mul_pos (sq_pos_of_pos (hf_harm.pos hz))
      (sq_pos_of_pos (add_pos (norm_pos_iff.mpr hfz0) (norm_pos_iff.mpr hfzb0)))
  have hcurva := wpMinimalCurvature_eq_curva hf_harm hf3 hz h℘3 hhopf0
  dsimp only [μ, lam] at hcurva hμ_pos hnorm_m ⊢
  rw [hcurva, hnorm_m]
  have h1 : (1 + wpBeltramiSqrtModulus f z ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hlam_pos.ne', hμ_pos.ne', h1]

private lemma star_p_mul_complexJacobian {f : ℂ → ℂ} {u : ℝ² → ℝ} {w : ℂ}
    (hu : DifferentiableAt ℝ u (Complex.orthonormalBasisOneI.repr (f w)))
    (hf : DifferentiableAt ℝ f w) :
    star (planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) (f w)) *
        (complexJacobian f w : ℂ) =
      star (planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr (f y)) : ℂ)) w) *
          planarWirtingerDeriv f w -
        planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr (f y)) : ℂ)) w *
          planarWirtingerDerivBar f w := by
  have huw1 : DifferentiableAt ℝ (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) (f w) :=
    (ofRealCLM.differentiableAt.comp _ hu).comp (f w)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.differentiableAt
  have hc := planarWirtingerDeriv_comp huw1 hf
  rw [show (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) ∘ f =
      fun y ↦ (u (Complex.orthonormalBasisOneI.repr (f y)) : ℂ) from rfl,
    planarWirtingerDerivBar_ofReal_eq_star] at hc
  have hconj := congrArg star hc
  simp only [RCLike.star_def, map_add, map_mul, starRingEnd_self_apply] at hconj
  have hJ_c : (complexJacobian f w : ℂ) =
      planarWirtingerDeriv f w * star (planarWirtingerDeriv f w) -
        planarWirtingerDerivBar f w * star (planarWirtingerDerivBar f w) := by
    rw [complexJacobian_apply, ofReal_sub, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.mul_conj, RCLike.star_def]
  simp only [RCLike.star_def] at hJ_c ⊢
  rw [hJ_c, hconj, hc]
  simp only [RCLike.star_def]
  ring

private lemma div_wpMinimalGraphFlux_comp_eq_laplacian_of_ne_zero {℘ : ℂ → ℝ} {f : ℂ → ℂ}
    {u : ℝ² → ℝ} {D : Set ℂ} {U : Set ℝ²} (hD : IsOpen D) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f D) (hu : ContDiffOn ℝ 2 u U)
    (hmap : MapsTo (fun w ↦ Complex.orthonormalBasisOneI.repr (f w)) D U)
    (h℘ : ∀ w ∈ D, ContDiffAt ℝ 1 ℘ (f w) ∧ 0 < ℘ (f w))
    (ht_conf : ∀ w ∈ D,
      planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr (f y)) : ℂ)) w ^ 2 =
        -wpHopfDiff ℘ f w)
    {z : ℂ} (hz : z ∈ D) (hjac : complexJacobian f z ≠ 0) :
    (partialX (wpMinimalGraphFluxCoord ℘ u 0) (Complex.orthonormalBasisOneI.repr (f z)) +
        partialY (wpMinimalGraphFluxCoord ℘ u 1) (Complex.orthonormalBasisOneI.repr (f z))) *
        |complexJacobian f z| =
      Δ (fun w ↦ u (Complex.orthonormalBasisOneI.repr (f w))) z := by
  let V : ℂ → ℂ := fun w ↦
    wpMinimalGraphFluxCoord ℘ u 0 (Complex.orthonormalBasisOneI.repr w) +
      Complex.I * wpMinimalGraphFluxCoord ℘ u 1 (Complex.orthonormalBasisOneI.repr w)
  let t : ℂ → ℝ := fun w ↦ u (Complex.orthonormalBasisOneI.repr (f w))
  let p : ℂ → ℂ := fun w ↦
    planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) w
  let s : ℝ := if 0 < complexJacobian f z then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_abs : s * complexJacobian f z = |complexJacobian f z| := by
    dsimp [s]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hjac)]
  have hf2z : ContDiffAt ℝ 2 f z := hf.contDiffAt (hD.mem_nhds hz)
  have hu2z : ContDiffAt ℝ 2 u (Complex.orthonormalBasisOneI.repr (f z)) :=
    hu.contDiffAt (hU.mem_nhds (hmap hz))
  obtain ⟨hF0_diff, hF1_diff, _⟩ := differentiableAt_wpMinimalGraphFluxCoord hu2z
    (by simpa only [LinearIsometryEquiv.symm_apply_apply] using (h℘ z hz).1)
    (by simpa only [LinearIsometryEquiv.symm_apply_apply] using (h℘ z hz).2)
  have hrepr1 :
      Complex.orthonormalBasisOneI.repr 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]
  have hreprI :
      Complex.orthonormalBasisOneI.repr Complex.I = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]
  have hV_diff : DifferentiableAt ℝ V (f z) := by
    have h0 := ofRealCLM.differentiableAt.comp (f z) (hF0_diff.comp (f z)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.differentiableAt)
    have h1 := ofRealCLM.differentiableAt.comp (f z) (hF1_diff.comp (f z)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.differentiableAt)
    exact h0.add ((differentiableAt_const Complex.I).mul h1)
  have hV_div : 2 * (planarWirtingerDeriv V (f z)).re =
      partialX (wpMinimalGraphFluxCoord ℘ u 0) (Complex.orthonormalBasisOneI.repr (f z)) +
        partialY (wpMinimalGraphFluxCoord ℘ u 1) (Complex.orthonormalBasisOneI.repr (f z)) := by
    have hL0 := (ofRealCLM.hasFDerivAt.comp (f z) (hF0_diff.hasFDerivAt.comp (f z)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt))
    have hL1 := (ofRealCLM.hasFDerivAt.comp (f z) (hF1_diff.hasFDerivAt.comp (f z)
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt))
    have hV_d := hL0.fun_add (hL1.const_mul Complex.I)
    have hV_fderiv : fderiv ℝ V (f z) = _ := hV_d.fderiv
    rw [planarWirtingerDeriv_eq_fderiv, hV_fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul]
    rw [show (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] ℝ²) 1 =
        Complex.orthonormalBasisOneI.repr 1 from rfl,
      show (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] ℝ²) Complex.I =
        Complex.orthonormalBasisOneI.repr Complex.I from rfl, hrepr1, hreprI]
    simp only [← partialX_def, ← partialY_def, mul_re, add_re, sub_re, I_re, I_im,
      ofReal_re, ofReal_im, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
    norm_num
    ring
  have hV_eq (w : ℂ) (hw_u : Complex.orthonormalBasisOneI.repr w ∈ U) (hw_p : 0 < ℘ w) :
      V w = ((2 * ℘ w : ℝ) : ℂ) * star (p w) /
        ((√(℘ w ^ 2 + 4 * ‖p w‖ ^ 2) : ℝ) : ℂ) := by
    have hu1 : DifferentiableAt ℝ u (Complex.orthonormalBasisOneI.repr w) :=
      (hu.contDiffAt (hU.mem_nhds hw_u)).differentiableAt (by norm_num)
    have huc_d := (ofRealCLM.hasFDerivAt.comp w (hu1.hasFDerivAt.comp w
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt)).fderiv
    have hfun : (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) =
        ofRealCLM ∘ u ∘ Complex.orthonormalBasisOneI.repr := rfl
    have hp_eq : p w = (2 : ℂ)⁻¹ *
        ((partialX u (Complex.orthonormalBasisOneI.repr w) : ℂ) -
          Complex.I * (partialY u (Complex.orthonormalBasisOneI.repr w) : ℂ)) := by
      rw [show p w = planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr y) : ℂ)) w
        from rfl, planarWirtingerDeriv_eq_fderiv, hfun, huc_d]
      simp [hrepr1, hreprI, partialX_def, partialY_def]
    have hstar_p : 2 * star (p w) =
        (partialX u (Complex.orthonormalBasisOneI.repr w) : ℂ) +
          Complex.I * (partialY u (Complex.orthonormalBasisOneI.repr w) : ℂ) := by
      rw [hp_eq]
      simp [RCLike.star_def, conj_I]
    have h4p : 4 * ‖p w‖ ^ 2 = ‖∇ u (Complex.orthonormalBasisOneI.repr w)‖ ^ 2 := by
      rw [norm_sq_gradient_r2, hp_eq, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      norm_num
      ring
    have hV_c : V w =
        ((℘ w / √(℘ w ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr w)‖ ^ 2) : ℝ) : ℂ) *
          ((partialX u (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            Complex.I * (partialY u (Complex.orthonormalBasisOneI.repr w) : ℂ)) := by
      simp only [V, wpMinimalGraphFluxCoord_def, wpMinimalGraphFlux_apply,
        LinearIsometryEquiv.symm_apply_apply]
      have hgx : (∇ u (Complex.orthonormalBasisOneI.repr w)) 0 =
          partialX u (Complex.orthonormalBasisOneI.repr w) := (partialX_eq_gradient u _).symm
      have hgy : (∇ u (Complex.orthonormalBasisOneI.repr w)) 1 =
          partialY u (Complex.orthonormalBasisOneI.repr w) := (partialY_eq_gradient u _).symm
      change ((℘ w / √(℘ w ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr w)‖ ^ 2) *
            (∇ u (Complex.orthonormalBasisOneI.repr w)) 0 : ℝ) : ℂ) +
          Complex.I *
            ((℘ w / √(℘ w ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr w)‖ ^ 2) *
              (∇ u (Complex.orthonormalBasisOneI.repr w)) 1 : ℝ) : ℂ) = _
      rw [hgx, hgy]
      push_cast
      ring
    rw [hV_c, ← hstar_p, h4p]
    push_cast
    ring
  let g : ℂ → ℂ := fun w ↦ V (f w)
  let A : ℂ → ℂ := fun w ↦ g w * star (planarWirtingerDeriv f w)
  let B : ℂ → ℂ := fun w ↦ g w * star (planarWirtingerDerivBar f w)
  have hev_ident : (fun w ↦ A w - star (B w)) =ᶠ[𝓝 z]
      fun w ↦ ((2 * s : ℝ) : ℂ) * star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) := by
    have hf_cd2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 f w :=
      hf2z.eventually (by norm_num)
    have hjac_cont : ContinuousAt (complexJacobian f) z := by
      have hcd1 := contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hf2z
      rw [complexJacobian_def]
      exact (hcd1.1.continuousAt.norm.pow 2).sub (hcd1.2.continuousAt.norm.pow 2)
    have hs_ev : ∀ᶠ w in 𝓝 z,
        w ∈ D ∧ complexJacobian f w ≠ 0 ∧ s * complexJacobian f w = |complexJacobian f w| := by
      have hsign_ev : ∀ᶠ w in 𝓝 z, s * complexJacobian f w = |complexJacobian f w| := by
        dsimp [s]; split_ifs with h
        · filter_upwards [hjac_cont.eventually_const_lt h] with w hw
          rw [one_mul, abs_of_pos hw]
        · have hneg : complexJacobian f z < 0 := lt_of_le_of_ne (not_lt.mp h) hjac
          filter_upwards [hjac_cont.eventually_lt_const hneg] with w hw
          rw [neg_one_mul, abs_of_neg hw]
      exact (eventually_of_mem (hD.mem_nhds hz) fun _ h ↦ h).and
        ((hjac_cont.eventually_ne hjac).and hsign_ev)
    filter_upwards [hs_ev, hf_cd2_ev] with w ⟨hwD, hwJ, hws⟩ hfw2
    have hfw1 : DifferentiableAt ℝ f w := hfw2.differentiableAt (by norm_num)
    have huw : ContDiffAt ℝ 2 u (Complex.orthonormalBasisOneI.repr (f w)) :=
      hu.contDiffAt (hU.mem_nhds (hmap hwD))
    have hqp : star (p (f w)) * (complexJacobian f w : ℂ) =
        star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * planarWirtingerDeriv f w -
          planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * planarWirtingerDerivBar f w :=
      star_p_mul_complexJacobian (huw.differentiableAt (by norm_num)) hfw1
    have hconf : planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w ^ 2 = -wpHopfDiff ℘ f w :=
      ht_conf w hwD
    have htz_norm : ‖planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w‖ ^ 2 =
        ℘ (f w) ^ 2 * ‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ := by
      have hn := congrArg norm hconf
      rw [norm_pow, norm_neg, wpHopfDiff_apply, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (h℘ w hwD).2.le, norm_star] at hn
      exact hn
    have hAB_norm : ‖star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * planarWirtingerDeriv f w -
          planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * planarWirtingerDerivBar f w‖ ^ 2 =
        ℘ (f w) ^ 2 * ‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ *
          (‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖) ^ 2 := by
      set tz := planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w
      set fz := planarWirtingerDeriv f w
      set fzb := planarWirtingerDerivBar f w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      have hre : Complex.re (star tz * fz * star (tz * fzb)) =
          -(℘ (f w) ^ 2 * ‖fz‖ ^ 2 * ‖fzb‖ ^ 2) := by
        have hcross : star tz * fz * star (tz * fzb) = star (tz ^ 2) * fz * star fzb := by
          rw [star_mul, star_pow]; ring
        rw [hcross, hconf]
        simp only [map_neg, wpHopfDiff_apply, map_mul, map_pow, RCLike.star_def, conj_ofReal,
          starRingEnd_self_apply]
        have h1 : fz * (starRingEnd ℂ) fz = ((‖fz‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (starRingEnd ℂ) fzb * fzb = ((‖fzb‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h12 : fz * (starRingEnd ℂ) fz * ((starRingEnd ℂ) fzb * fzb) =
            ((‖fz‖ ^ 2 * ‖fzb‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2, ← ofReal_mul]
        have hprod_c : -(((℘ (f w) : ℂ) ^ 2) * (starRingEnd ℂ) fz * fzb) *
              fz * (starRingEnd ℂ) fzb =
            ((-(℘ (f w) ^ 2 * ‖fz‖ ^ 2 * ‖fzb‖ ^ 2) : ℝ) : ℂ) := by
          rw [show -(((℘ (f w) : ℂ) ^ 2) * (starRingEnd ℂ) fz * fzb) * fz *
              (starRingEnd ℂ) fzb =
            -(((℘ (f w) : ℂ) ^ 2) * (fz * (starRingEnd ℂ) fz *
              ((starRingEnd ℂ) fzb * fzb))) by ring, h12]
          push_cast; ring
        rw [hprod_c, ofReal_re]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, norm_mul, norm_star,
        mul_pow, mul_pow, htz_norm, ← RCLike.star_def, hre]
      ring
    have h4qJ : (℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) * complexJacobian f w ^ 2 =
        ℘ (f w) ^ 2 * (‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖) ^ 4 := by
      have hn := congrArg (fun c : ℂ ↦ 4 * ‖c‖ ^ 2) hqp
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc,
        hAB_norm, complexJacobian_apply] at hn
      rw [show (℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) * complexJacobian f w ^ 2 =
        ℘ (f w) ^ 2 * complexJacobian f w ^ 2 + 4 * ‖p (f w)‖ ^ 2 * complexJacobian f w ^ 2
        by ring, complexJacobian_apply, hn]
      ring
    have hsqrt_eq : √(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) * |complexJacobian f w| =
        ℘ (f w) * (‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖) ^ 2 := by
      refine (sq_eq_sq₀ (by positivity) (mul_nonneg (h℘ w hwD).2.le (sq_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, h4qJ]; ring
    have hsum_pos : 0 < ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ := by
      by_contra hle
      have h0 : ‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ = 0 :=
        le_antisymm (not_lt.mp hle) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hf0 : ‖planarWirtingerDeriv f w‖ = 0 := by
        linarith [norm_nonneg (planarWirtingerDeriv f w),
          norm_nonneg (planarWirtingerDerivBar f w)]
      exact hwJ (by rw [complexJacobian_apply, hf0, show ‖planarWirtingerDerivBar f w‖ = 0
        by linarith]; norm_num)
    have hsum_ne : ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr hsum_pos.ne'
    have hg_eq : g w = ((2 * s : ℝ) : ℂ) *
        (star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * planarWirtingerDeriv f w -
          planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * planarWirtingerDerivBar f w) /
        ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ^ 2 := by
      dsimp [g]
      rw [hV_eq (f w) (hmap hwD) (h℘ w hwD).2]
      have hqp' : star (p (f w)) * (complexJacobian f w : ℂ) =
          star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * planarWirtingerDeriv f w -
            planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * planarWirtingerDerivBar f w := hqp
      have hp_w : 0 < ℘ (f w) := (h℘ w hwD).2
      have hsqrt_c : ((√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpow_eq : ((√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) : ℝ) : ℂ) *
          ((s : ℂ) * (complexJacobian f w : ℂ)) =
          ((℘ (f w) : ℂ) *
            ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ^ 2) := by
        have h1 : (√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) * (s * complexJacobian f w)) =
            ℘ (f w) * (‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖) ^ 2 := by
          rw [hws]; exact hsqrt_eq
        exact_mod_cast h1
      have hmul_lhs : ((2 * ℘ (f w) : ℝ) : ℂ) * star (p (f w)) *
            ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ^ 2 =
          ((2 * s : ℝ) : ℂ) * (star (p (f w)) * (complexJacobian f w : ℂ)) *
            ((√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) : ℝ) : ℂ) := by
        calc ((2 * ℘ (f w) : ℝ) : ℂ) * star (p (f w)) *
              ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ^ 2
            = (2 : ℂ) * star (p (f w)) * ((℘ (f w) : ℂ) *
                ((‖planarWirtingerDeriv f w‖ + ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) ^ 2) := by
              push_cast; ring
          _ = (2 : ℂ) * star (p (f w)) * (((√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) : ℝ) : ℂ) *
                ((s : ℂ) * (complexJacobian f w : ℂ))) := by rw [← hpow_eq]
          _ = ((2 * s : ℝ) : ℂ) * (star (p (f w)) * (complexJacobian f w : ℂ)) *
                ((√(℘ (f w) ^ 2 + 4 * ‖p (f w)‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [div_eq_div_iff hsqrt_c (pow_ne_zero 2 hsum_ne), hmul_lhs, hqp']
      simp only [RCLike.star_def]
    have hcross_tz : -(planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
          planarWirtingerDerivBar f w * star (planarWirtingerDeriv f w)) =
        ((‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) *
          star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) := by
      have hp_ne : (℘ (f w) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr (h℘ w hwD).2.ne')
      have hconj := congrArg star hconf
      simp only [RCLike.star_def, map_pow, map_neg, wpHopfDiff_apply, map_mul, conj_ofReal,
        starRingEnd_self_apply] at hconj
      have htz_sq : planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
          star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) =
          ((℘ (f w) ^ 2 * ‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, htz_norm]
      refine mul_left_cancel₀ hp_ne ?_
      have h1 := congrArg (fun x : ℂ ↦ planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * x) hconj.symm
      have h2 : ((℘ (f w) : ℂ) ^ 2) * -(planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
            planarWirtingerDerivBar f w * star (planarWirtingerDeriv f w)) =
          planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
            -((℘ (f w) : ℂ) ^ 2 * (starRingEnd ℂ) (planarWirtingerDeriv f w) *
              planarWirtingerDerivBar f w) := by
        simp only [RCLike.star_def]; ring
      rw [h2, h1]
      have h3 : planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
            (starRingEnd ℂ) (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) ^ 2 =
          (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w *
            star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w)) *
            star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) := by
        simp only [RCLike.star_def]; ring
      rw [h3, htz_sq]
      push_cast; ring
    dsimp [A, B]
    rw [hg_eq]
    simp only [map_div₀, map_mul, map_sub, map_pow, RCLike.star_def, conj_ofReal,
      starRingEnd_self_apply]
    have h1 : planarWirtingerDeriv f w * (starRingEnd ℂ) (planarWirtingerDeriv f w) =
        ((‖planarWirtingerDeriv f w‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have h2 : (starRingEnd ℂ) (planarWirtingerDerivBar f w) * planarWirtingerDerivBar f w =
        ((‖planarWirtingerDerivBar f w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hcross' : -((planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) *
          planarWirtingerDerivBar f w * (starRingEnd ℂ) (planarWirtingerDeriv f w)) =
        ((‖planarWirtingerDeriv f w‖ * ‖planarWirtingerDerivBar f w‖ : ℝ) : ℂ) *
          (starRingEnd ℂ) (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) := hcross_tz
    field_simp [hsum_ne]
    push_cast at h1 h2 hcross' ⊢
    linear_combination (2 * (s : ℂ)) *
      ((starRingEnd ℂ) (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * h1 +
        (starRingEnd ℂ) (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) * h2 + 2 * hcross')
  have hf1 : DifferentiableAt ℝ f z := hf2z.differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ g z := hV_diff.comp z hf1
  have hfz_cd1 := contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hf2z
  have hfz_diff : DifferentiableAt ℝ (planarWirtingerDeriv f) z :=
    hfz_cd1.1.differentiableAt one_ne_zero
  have hfzb_diff : DifferentiableAt ℝ (planarWirtingerDerivBar f) z :=
    hfz_cd1.2.differentiableAt one_ne_zero
  have hA_diff : DifferentiableAt ℝ A z :=
    hg_diff.mul (conjCLE.differentiableAt.comp z hfz_diff)
  have hB_diff : DifferentiableAt ℝ B z :=
    hg_diff.mul (conjCLE.differentiableAt.comp z hfzb_diff)
  have hAB_diff :
      planarWirtingerDeriv A z - planarWirtingerDerivBar B z =
        planarWirtingerDeriv V (f z) * (complexJacobian f z : ℂ) := by
    have hA_d : planarWirtingerDeriv A z =
        planarWirtingerDeriv g z * star (planarWirtingerDeriv f z) +
          g z * star (planarWirtingerDerivBar (planarWirtingerDeriv f) z) := by
      have hs := planarWirtingerDeriv_mul hg_diff (conjCLE.differentiableAt.comp z hfz_diff)
      rw [show A = fun w ↦ g w * ((conjCLE : ℂ → ℂ) ∘ planarWirtingerDeriv f) w from rfl,
        hs, show (conjCLE : ℂ → ℂ) ∘ planarWirtingerDeriv f =
          fun w ↦ star (planarWirtingerDeriv f w) from rfl,
        planarWirtingerDeriv_star_comp hfz_diff]
    have hB_d : planarWirtingerDerivBar B z =
        planarWirtingerDerivBar g z * star (planarWirtingerDerivBar f z) +
          g z * star (planarWirtingerDeriv (planarWirtingerDerivBar f) z) := by
      have hs := planarWirtingerDerivBar_mul hg_diff (conjCLE.differentiableAt.comp z hfzb_diff)
      rw [show B = fun w ↦ g w * ((conjCLE : ℂ → ℂ) ∘ planarWirtingerDerivBar f) w from rfl,
        hs, show (conjCLE : ℂ → ℂ) ∘ planarWirtingerDerivBar f =
          fun w ↦ star (planarWirtingerDerivBar f w) from rfl,
        planarWirtingerDerivBar_star_comp hfzb_diff]
    have hcomp_z := planarWirtingerDeriv_comp (g := V) (F := f) hV_diff hf1
    have hcomp_zb := planarWirtingerDerivBar_comp (g := V) (F := f) hV_diff hf1
    have hJ_c : (complexJacobian f z : ℂ) =
        planarWirtingerDeriv f z * star (planarWirtingerDeriv f z) -
          planarWirtingerDerivBar f z * star (planarWirtingerDerivBar f z) := by
      rw [complexJacobian_apply, ofReal_sub, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.mul_conj, RCLike.star_def]
    rw [hA_d, hB_d, planarWirtingerDeriv_planarWirtingerDerivBar_commAt hf2z]
    rw [show g = V ∘ f from rfl, hcomp_z, hcomp_zb, hJ_c]
    simp only [RCLike.star_def]
    ring
  have hAB_re : (planarWirtingerDeriv (fun w ↦ A w - star (B w)) z).re =
      (planarWirtingerDeriv V (f z) * (complexJacobian f z : ℂ)).re := by
    have hsub : planarWirtingerDeriv (fun w ↦ A w - star (B w)) z =
        planarWirtingerDeriv A z - star (planarWirtingerDerivBar B z) := by
      have heq : (fun w ↦ A w - star (B w)) =
          fun w ↦ A w + (-1 : ℂ) * ((conjCLE : ℂ → ℂ) ∘ B) w := by
        ext w; simp [sub_eq_add_neg]
      have hstarB := conjCLE.differentiableAt.comp z hB_diff
      rw [heq, planarWirtingerDeriv_add hA_diff (hstarB.const_mul (-1 : ℂ)),
        planarWirtingerDeriv_mul (differentiableAt_const (-1 : ℂ)) hstarB,
        planarWirtingerDeriv_const, zero_mul, zero_add,
        show ((conjCLE : ℂ → ℂ) ∘ B) = fun w ↦ star (B w) from rfl,
        planarWirtingerDeriv_star_comp hB_diff]
      ring
    rw [hsub, sub_re, show (star (planarWirtingerDerivBar B z)).re =
      (planarWirtingerDerivBar B z).re from conj_re _, ← sub_re, hAB_diff]
  have ht2z : ContDiffAt ℝ 2 t z :=
    hu2z.comp z
      ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt).comp z hf2z)
  have htz_cd1 : ContDiffAt ℝ 1 (planarWirtingerDeriv (fun y ↦ (t y : ℂ))) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
      (ofRealCLM.contDiff.contDiffAt.comp z ht2z)).1
  have hRHS_eq : planarWirtingerDeriv
        (fun w ↦ ((2 * s : ℝ) : ℂ) * star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w)) z =
      ((2 * s : ℝ) : ℂ) * star (planarWirtingerDerivBar
        (planarWirtingerDeriv (fun y ↦ (t y : ℂ))) z) := by
    have hstar_tz := conjCLE.differentiableAt.comp z (htz_cd1.differentiableAt one_ne_zero)
    rw [show (fun w ↦ ((2 * s : ℝ) : ℂ) * star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w)) =
        fun w ↦ ((2 * s : ℝ) : ℂ) * ((conjCLE : ℂ → ℂ) ∘ planarWirtingerDeriv (fun y ↦ (t y : ℂ))) w
        from rfl,
      planarWirtingerDeriv_mul (differentiableAt_const ((2 * s : ℝ) : ℂ)) hstar_tz,
      planarWirtingerDeriv_const, zero_mul, zero_add,
      show ((conjCLE : ℂ → ℂ) ∘ planarWirtingerDeriv (fun y ↦ (t y : ℂ))) =
        fun w ↦ star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) from rfl,
      planarWirtingerDeriv_star_comp (htz_cd1.differentiableAt one_ne_zero)]
  have hLHS_re : (planarWirtingerDeriv V (f z) * (complexJacobian f z : ℂ)).re =
      (planarWirtingerDeriv V (f z)).re * complexJacobian f z := by
    simp [mul_re]
  have hRHS_re : (planarWirtingerDeriv (fun w ↦ A w - star (B w)) z).re =
      s / 2 * Δ t z := by
    rw [hev_ident.planarWirtingerDeriv, hRHS_eq]
    have ht2z_c : ContDiffAt ℝ 2 (fun y ↦ (t y : ℂ)) z :=
      ofRealCLM.contDiff.contDiffAt.comp z ht2z
    have h4 := four_mul_planarWirtingerDeriv_ofReal_laplacian ht2z
    rw [show (fun w ↦ (t w : ℂ)) = ofRealCLM ∘ t from rfl,
      show planarWirtingerDeriv (planarWirtingerDerivBar (ofRealCLM ∘ t)) z =
        planarWirtingerDerivBar (planarWirtingerDeriv (fun y ↦ (t y : ℂ))) z from
        planarWirtingerDeriv_planarWirtingerDerivBar_commAt ht2z_c] at h4
    have h4_re := congrArg Complex.re h4
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re] at h4_re
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, RCLike.star_def, conj_re]
    rw [← h4_re]
    ring
  rw [← hV_div]
  calc (2 * (planarWirtingerDeriv V (f z)).re) * |complexJacobian f z|
      = 2 * ((planarWirtingerDeriv V (f z)).re * complexJacobian f z) * s := by
        rw [← hs_abs]; ring
    _ = 2 * (s / 2 * Δ t z) * s := by rw [← hLHS_re, ← hAB_re, hRHS_re]
    _ = s ^ 2 * Δ t z := by ring
    _ = Δ t z := by rw [hs_sq, one_mul]

private lemma continuousAt_partialX {g : ℝ² → ℝ} {y : ℝ²} (hg : ContDiffAt ℝ 1 g y) :
    ContinuousAt (partialX g) y := by
  rw [show partialX g = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)) ∘ fderiv ℝ g
    from funext fun t ↦ partialX_def g t]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.continuousAt.comp
    (hg.continuousAt_fderiv one_ne_zero)

private lemma continuousAt_partialY {g : ℝ² → ℝ} {y : ℝ²} (hg : ContDiffAt ℝ 1 g y) :
    ContinuousAt (partialY g) y := by
  rw [show partialY g = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘ fderiv ℝ g
    from funext fun t ↦ partialY_def g t]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.continuousAt.comp
    (hg.continuousAt_fderiv one_ne_zero)

/-- **Pullback identity for minimal graph flux divergence**: if `f : ℂ → ℂ` and `u : ℝ² → ℝ` are
`C²`, `℘` is `C¹` and positive at `f w`, and `t(w) := u (repr (f w))` satisfies the conformality
identity `∂_z t(w) ^ 2 = - wpHopfDiff ℘ f w` on open `D`, then
`(div X_℘(u))(repr (f z)) * |complexJacobian f z| = Δ t z` for every `z ∈ D`. -/
theorem div_wpMinimalGraphFlux_comp_eq_laplacian {℘ : ℂ → ℝ} {f : ℂ → ℂ} {u : ℝ² → ℝ}
    {D : Set ℂ} {U : Set ℝ²} (hD : IsOpen D) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f D) (hu : ContDiffOn ℝ 2 u U)
    (hmap : MapsTo (fun w ↦ Complex.orthonormalBasisOneI.repr (f w)) D U)
    (h℘ : ∀ w ∈ D, ContDiffAt ℝ 1 ℘ (f w) ∧ 0 < ℘ (f w))
    (ht_conf : ∀ w ∈ D,
      planarWirtingerDeriv (fun y ↦ (u (Complex.orthonormalBasisOneI.repr (f y)) : ℂ)) w ^ 2 =
        -wpHopfDiff ℘ f w)
    {z : ℂ} (hz : z ∈ D) :
    (partialX (wpMinimalGraphFluxCoord ℘ u 0) (Complex.orthonormalBasisOneI.repr (f z)) +
        partialY (wpMinimalGraphFluxCoord ℘ u 1) (Complex.orthonormalBasisOneI.repr (f z))) *
        |complexJacobian f z| =
      Δ (fun w ↦ u (Complex.orthonormalBasisOneI.repr (f w))) z := by
  by_cases hjac : complexJacobian f z ≠ 0
  · exact div_wpMinimalGraphFlux_comp_eq_laplacian_of_ne_zero hD hU hf hu hmap h℘ ht_conf hz hjac
  push Not at hjac
  let t : ℂ → ℝ := fun w ↦ u (Complex.orthonormalBasisOneI.repr (f w))
  let S : Set ℂ := {w ∈ D | complexJacobian f w ≠ 0}
  have hf2z : ContDiffAt ℝ 2 f z := hf.contDiffAt (hD.mem_nhds hz)
  have hu2z : ContDiffAt ℝ 2 u (Complex.orthonormalBasisOneI.repr (f z)) :=
    hu.contDiffAt (hU.mem_nhds (hmap hz))
  have ht2z : ContDiffAt ℝ 2 t z :=
    hu2z.comp z
      ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contDiffAt).comp z hf2z)
  by_cases hz_cl : z ∈ closure S
  · have hLHS_cont : ContinuousAt
        (fun w ↦ (partialX (wpMinimalGraphFluxCoord ℘ u 0)
              (Complex.orthonormalBasisOneI.repr (f w)) +
            partialY (wpMinimalGraphFluxCoord ℘ u 1)
              (Complex.orthonormalBasisOneI.repr (f w))) *
          |complexJacobian f w|) z := by
      have hdiv_ev :
          (fun w ↦ partialX (wpMinimalGraphFluxCoord ℘ u 0)
                (Complex.orthonormalBasisOneI.repr (f w)) +
              partialY (wpMinimalGraphFluxCoord ℘ u 1)
                (Complex.orthonormalBasisOneI.repr (f w))) =ᶠ[𝓝 z]
          fun w ↦ wpMinimalGraphOp ℘ u (Complex.orthonormalBasisOneI.repr (f w)) /
            √(℘ (f w) ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr (f w))‖ ^ 2) ^ 3 := by
        filter_upwards [hD.mem_nhds hz] with w hw
        have hres := div_wpMinimalGraphFlux_eq_of_contDiffAt
          (hu.contDiffAt (hU.mem_nhds (hmap hw))) (by simpa using (h℘ w hw).1)
          (by simpa using (h℘ w hw).2)
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hres
      have h_repr_cont : ContinuousAt (fun w ↦ Complex.orthonormalBasisOneI.repr (f w)) z :=
        Complex.orthonormalBasisOneI.repr.continuous.continuousAt.comp hf2z.continuousAt
      have hp_cd : ContDiffAt ℝ 1 (fun y : ℝ² ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y))
          (Complex.orthonormalBasisOneI.repr (f z)) := by
        have h1 : ContDiffAt ℝ 1 ℘
            (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr (f z))) := by
          simpa only [LinearIsometryEquiv.symm_apply_apply] using (h℘ z hz).1
        exact h1.comp (Complex.orthonormalBasisOneI.repr (f z))
          Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt
      have hp_cont : ContinuousAt (fun y : ℝ² ↦ ℘ (Complex.orthonormalBasisOneI.repr.symm y))
          (Complex.orthonormalBasisOneI.repr (f z)) := hp_cd.continuousAt
      have hpx_cont := continuousAt_partialX hp_cd
      have hpy_cont := continuousAt_partialY hp_cd
      have hux_cd1 : ContDiffAt ℝ 1 (partialX u) (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show partialX u = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)) ∘
            fderiv ℝ u from funext fun y ↦ partialX_def u y]
        exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.contDiffAt.comp _
          (hu2z.fderiv_right (m := 1) le_rfl)
      have huy_cd1 : ContDiffAt ℝ 1 (partialY u) (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show partialY u = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘
            fderiv ℝ u from funext fun y ↦ partialY_def u y]
        exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.contDiffAt.comp _
          (hu2z.fderiv_right (m := 1) le_rfl)
      have hux_c := hux_cd1.continuousAt
      have huy_c := huy_cd1.continuousAt
      have huxx_c : ContinuousAt (partialXX u) (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show partialXX u = partialX (partialX u) from funext (partialXX_def u)]
        exact continuousAt_partialX hux_cd1
      have huxy_c : ContinuousAt (partialXY u) (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show partialXY u = partialY (partialX u) from funext (partialXY_def u)]
        exact continuousAt_partialY hux_cd1
      have huyy_c : ContinuousAt (partialYY u) (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show partialYY u = partialY (partialY u) from funext (partialYY_def u)]
        exact continuousAt_partialY huy_cd1
      have hop_cont : ContinuousAt (wpMinimalGraphOp ℘ u)
          (Complex.orthonormalBasisOneI.repr (f z)) := by
        unfold wpMinimalGraphOp
        have ht1 := ((hp_cont.pow 2).add (huy_c.pow 2)).mul huxx_c
        have ht2 := (((continuousAt_const (y := (2 : ℝ))).mul hux_c).mul huy_c).mul huxy_c
        have ht3 := ((hp_cont.pow 2).add (hux_c.pow 2)).mul huyy_c
        have ht4 := ((hpx_cont.mul hux_c).add (hpy_cont.mul huy_c)).mul
          ((hux_c.pow 2).add (huy_c.pow 2))
        exact (hp_cont.mul ((ht1.sub ht2).add ht3)).add ht4
      have hgrad_c : ContinuousAt (fun y : ℝ² ↦ ‖∇ u y‖ ^ 2)
          (Complex.orthonormalBasisOneI.repr (f z)) := by
        rw [show (fun y : ℝ² ↦ ‖∇ u y‖ ^ 2) = fun y ↦ partialX u y ^ 2 + partialY u y ^ 2 from
          funext (norm_sq_gradient_r2 u)]
        exact (hux_c.pow 2).add (huy_c.pow 2)
      have hden_cont : ContinuousAt
          (fun w ↦ √(℘ (f w) ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr (f w))‖ ^ 2) ^ 3) z := by
        have hp_c : ContinuousAt (fun w ↦ ℘ (f w)) z :=
          (h℘ z hz).1.continuousAt.comp hf2z.continuousAt
        have hgc : ContinuousAt (fun w ↦ ‖∇ u (Complex.orthonormalBasisOneI.repr (f w))‖ ^ 2) z :=
          ContinuousAt.comp (f := fun w ↦ Complex.orthonormalBasisOneI.repr (f w))
            hgrad_c h_repr_cont
        exact (((hp_c.pow 2).add hgc).sqrt).pow 3
      have hden_ne :
          √(℘ (f z) ^ 2 + ‖∇ u (Complex.orthonormalBasisOneI.repr (f z))‖ ^ 2) ^ 3 ≠ 0 := by
        have hp_pos := (h℘ z hz).2
        exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
      have hdiv_cont : ContinuousAt
          (fun w ↦ partialX (wpMinimalGraphFluxCoord ℘ u 0)
              (Complex.orthonormalBasisOneI.repr (f w)) +
            partialY (wpMinimalGraphFluxCoord ℘ u 1)
              (Complex.orthonormalBasisOneI.repr (f w))) z :=
        ((ContinuousAt.comp (f := fun w ↦ Complex.orthonormalBasisOneI.repr (f w))
          hop_cont h_repr_cont).div hden_cont hden_ne).congr hdiv_ev.symm
      have hjac_cont : ContinuousAt (fun w ↦ |complexJacobian f w|) z := by
        have hcd1 := contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hf2z
        have hjc : ContinuousAt (complexJacobian f) z := by
          rw [complexJacobian_def]
          exact (hcd1.1.continuousAt.norm.pow 2).sub (hcd1.2.continuousAt.norm.pow 2)
        exact hjc.abs
      exact hdiv_cont.mul hjac_cont
    have hRHS_cont : ContinuousAt (fun w ↦ Δ t w) z := by
      have hifd : ContinuousAt (iteratedFDeriv ℝ 2 t) z :=
        ht2z.continuousAt_iteratedFDeriv (by norm_num)
      have heq : (fun w ↦ Δ t w) = fun w ↦
          iteratedFDeriv ℝ 2 t w ![1, 1] + iteratedFDeriv ℝ 2 t w ![Complex.I, Complex.I] := by
        funext w
        rw [laplacian_eq_iteratedFDeriv_complexPlane]
      rw [heq]
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ
        ![1, 1]).continuous.continuousAt.comp hifd).add
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ
          ![Complex.I, Complex.I]).continuous.continuousAt.comp hifd)
    have hne_bot : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    refine tendsto_nhds_unique (l := 𝓝[S] z) (hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun w hw ↦ ?_))
    exact (div_wpMinimalGraphFlux_comp_eq_laplacian_of_ne_zero hD hU hf hu hmap h℘ ht_conf
      hw.1 hw.2).symm
  · have h_ev0 : ∀ᶠ w in 𝓝 z, w ∈ D ∧ complexJacobian f w = 0 := by
      rw [mem_closure_iff_nhds] at hz_cl
      push Not at hz_cl
      obtain ⟨V', hV'z, hV'S⟩ := hz_cl
      filter_upwards [hD.mem_nhds hz, hV'z] with w hwD hwV'
      refine ⟨hwD, ?_⟩
      by_contra hne
      have hmem : w ∈ V' ∩ S := ⟨hwV', hwD, hne⟩
      rw [hV'S] at hmem
      exact hmem
    have htz_ev0 : ∀ᶠ w in 𝓝 z, planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w = 0 := by
      filter_upwards [h_ev0] with w ⟨hwD, hwJ⟩
      have hfw2 := hf.contDiffAt (hD.mem_nhds hwD)
      have hfw1 := hfw2.differentiableAt (by norm_num)
      have huw2 := hu.contDiffAt (hU.mem_nhds (hmap hwD))
      have hqp := star_p_mul_complexJacobian (huw2.differentiableAt (by norm_num)) hfw1
      rw [hwJ, ofReal_zero, mul_zero] at hqp
      have hstar_tz : star (planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w) *
            planarWirtingerDeriv f w =
          planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w * planarWirtingerDerivBar f w :=
        sub_eq_zero.mp hqp.symm
      set tz := planarWirtingerDeriv (fun y ↦ (t y : ℂ)) w
      set fz := planarWirtingerDeriv f w
      set fzb := planarWirtingerDerivBar f w
      have hprod : ((℘ (f w) : ℂ) ^ 2) * (star tz ^ 2 * (fz * star fzb)) =
          ((℘ (f w) : ℂ) ^ 2) * ((tz * star tz) * (fzb * star fzb)) := by
        linear_combination ((℘ (f w) : ℂ) ^ 2 * (star tz * star fzb)) * hstar_tz
      have hconf : tz ^ 2 = -wpHopfDiff ℘ f w := ht_conf w hwD
      have hfz_fzb : ((℘ (f w) : ℂ) ^ 2) * (fz * star fzb) = -(tz ^ 2) := by
        rw [hconf, wpHopfDiff_apply]
        ring
      have htz_sq : tz * star tz = ((‖tz‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfzb_sq : fzb * star fzb = ((‖fzb‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hLHS : ((℘ (f w) : ℂ) ^ 2) * (star tz ^ 2 * (fz * star fzb)) =
          -((‖tz‖ ^ 4 : ℝ) : ℂ) := by
        rw [show ((℘ (f w) : ℂ) ^ 2) * (star tz ^ 2 * (fz * star fzb)) =
            star tz ^ 2 * (((℘ (f w) : ℂ) ^ 2) * (fz * star fzb)) by ring, hfz_fzb,
          show star tz ^ 2 * -(tz ^ 2) = -((tz * star tz) ^ 2) by ring, htz_sq]
        push_cast; ring
      have hRHS : ((℘ (f w) : ℂ) ^ 2) * ((tz * star tz) * (fzb * star fzb)) =
          ((℘ (f w) ^ 2 * ‖tz‖ ^ 2 * ‖fzb‖ ^ 2 : ℝ) : ℂ) := by
        rw [htz_sq, hfzb_sq]; push_cast; ring
      rw [hLHS, hRHS] at hprod
      have hre := congrArg Complex.re hprod
      simp only [neg_re, ofReal_re] at hre
      have hpow4 : ‖tz‖ ^ 4 = 0 := by
        nlinarith [sq_nonneg (‖tz‖ ^ 2), mul_nonneg (sq_nonneg (℘ (f w)))
          (mul_nonneg (sq_nonneg ‖tz‖) (sq_nonneg ‖fzb‖))]
      rw [show ‖tz‖ ^ 4 = (‖tz‖ ^ 2) ^ 2 by ring, sq_eq_zero_iff, sq_eq_zero_iff] at hpow4
      exact norm_eq_zero.mp hpow4
    have h4 : (4 : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar (fun y ↦ (t y : ℂ))) z =
        (Δ t z : ℂ) := four_mul_planarWirtingerDeriv_ofReal_laplacian ht2z
    have hbar_ev0 : planarWirtingerDerivBar (fun y ↦ (t y : ℂ)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [htz_ev0] with w hw
      rw [planarWirtingerDerivBar_ofReal_eq_star, hw, star_zero]; rfl
    rw [hbar_ev0.planarWirtingerDeriv, planarWirtingerDeriv_zero, mul_zero] at h4
    rw [hjac, abs_zero, mul_zero, ofReal_inj.mp h4.symm]

end WpMinimalGraphs

end Complex
