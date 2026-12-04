module

public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Projective and Angular Compactifications for Numerical Continuation

This module formalizes projective spherical compactification, coordinate-wise toroidal
compactification into `(Sphere1) ^ d`, and angular tangent regularization for parameter-dependent
continuation problems:

1. **Single-scale projective sphere compactification (`projSphereDenom`, `projSphereFwd`,
   `projSphereInv`)**: embeds `Fin d → ℝ` smoothly into the unit sphere
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` via the homogeneous denominator
   $\rho(x) = (1 + \sum_{i} x_i^2)^{-1/2}$, provides the explicit chart inverse on
   $\{u : u_0 \ne 0\}$ (global left inverse and right inverse on the positive hemisphere
   $u_0 > 0$), and proves single-scale collapse of bounded coordinates when
   $\sum_i x_i(t)^2 \to \infty$.
2. **Coordinate-wise projective compactification (`coordProjDenom`, `coordProjPair`, `coordProjFwd`,
   `coordProjInv`)**: embeds `Fin d → ℝ` smoothly into `Fin d → TauCeti.Sphere1`, establishes
   smooth inversion on $\{u : \forall i,\, u_{i,0} > 0\}$, proves separation of coordinate
   infinities (`tendsto_coordProjFwd_zero_of_tendsto_abs`,
   `tendsto_abs_coordProjFwd_one_of_tendsto_abs`, `coordProjFwd_zero_ge_of_abs_le`), and gives a
   concrete witness `exists_coordProj_separation_vs_projSphere_collapse` on `t ↦ ![t, 1]`.
3. **Angular tangent compactification**: clears denominators in
   $\tan\theta \cdot a + (1 - \tan\theta) \cdot b = 0$ via
   $\sin\theta \cdot a + (\cos\theta - \sin\theta) \cdot b = 0$, characterizes crossings at
   $\theta = \pi / 2 + k \pi$, and records the derivative $1 + \tan^2 \theta$ and smoothness of
   `Real.tan` away from `Real.cos θ = 0`.

## Main declarations

- `PaperLib.Optimization.projSphereDenom`, `PaperLib.Optimization.projSphereFwd`,
  `PaperLib.Optimization.projSphereInv`, `PaperLib.Optimization.projSphereInv_projSphereFwd`,
  `PaperLib.Optimization.projSphereFwd_projSphereInv`,
  `PaperLib.Optimization.contDiff_coe_projSphereFwd`,
  `PaperLib.Optimization.continuous_projSphereFwd`,
  `PaperLib.Optimization.continuousOn_projSphereInv`,
  `PaperLib.Optimization.tendsto_projSphereDenom_zero_of_tendsto_sum_sq`,
  `PaperLib.Optimization.tendsto_projSphereFwd_succ_zero_of_bdd`.
- `PaperLib.Optimization.coordProjDenom`, `PaperLib.Optimization.coordProjPair`,
  `PaperLib.Optimization.coordProjFwd`, `PaperLib.Optimization.coordProjInv`,
  `PaperLib.Optimization.coordProjInv_coordProjFwd`,
  `PaperLib.Optimization.coordProjFwd_coordProjInv`,
  `PaperLib.Optimization.contDiff_coe_coordProjPair`,
  `PaperLib.Optimization.continuous_coordProjFwd`,
  `PaperLib.Optimization.tendsto_coordProjFwd_zero_of_tendsto_abs`,
  `PaperLib.Optimization.tendsto_abs_coordProjFwd_one_of_tendsto_abs`,
  `PaperLib.Optimization.coordProjFwd_zero_ge_of_abs_le`,
  `PaperLib.Optimization.exists_coordProj_separation_vs_projSphere_collapse`.
- `PaperLib.Optimization.tan_smul_add_one_sub_tan_smul_eq_zero_iff`,
  `PaperLib.Optimization.cos_pi_div_two_add_int_mul_pi`,
  `PaperLib.Optimization.sin_pi_div_two_add_int_mul_pi`,
  `PaperLib.Optimization.sin_pi_div_two_add_int_mul_pi_abs`,
  `PaperLib.Optimization.sin_pi_div_two_add_int_mul_pi_ne_zero`,
  `PaperLib.Optimization.angular_smul_add_eq_zero_iff_of_cos_eq_zero`,
  `PaperLib.Optimization.angular_at_pi_div_two_add_int_mul_pi_iff`,
  `PaperLib.Optimization.hasDerivAt_tan_eq_one_add_sq`,
  `PaperLib.Optimization.contDiffAt_tan_of_cos_ne_zero`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Single-Scale Projective Sphere Compactification -/

section SingleScaleProjective

/-- Single-scale projective denominator $(1 + \sum_{i} x_i^2)^{-1/2}$ on `Fin d → ℝ`. -/
@[expose]
noncomputable def projSphereDenom {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (Real.sqrt (1 + ∑ i : Fin d, x i ^ 2))⁻¹

/-- Definitional equality for `PaperLib.Optimization.projSphereDenom`. -/
theorem projSphereDenom_def {d : ℕ} (x : Fin d → ℝ) :
    projSphereDenom x = (Real.sqrt (1 + ∑ i : Fin d, x i ^ 2))⁻¹ := rfl

/-- The radicand $1 + \sum_{i} x_i^2$ of `projSphereDenom` is strictly positive. -/
theorem one_add_sum_sq_pos {d : ℕ} (x : Fin d → ℝ) : 0 < 1 + ∑ i : Fin d, x i ^ 2 := by
  positivity

/-- Positivity of `PaperLib.Optimization.projSphereDenom`. -/
theorem projSphereDenom_pos {d : ℕ} (x : Fin d → ℝ) : 0 < projSphereDenom x := by
  rw [projSphereDenom_def]
  positivity

/-- `PaperLib.Optimization.projSphereDenom` never vanishes. -/
theorem projSphereDenom_ne_zero {d : ℕ} (x : Fin d → ℝ) : projSphereDenom x ≠ 0 :=
  (projSphereDenom_pos x).ne'

/-- Upper bound `projSphereDenom x ≤ 1`. -/
theorem projSphereDenom_le_one {d : ℕ} (x : Fin d → ℝ) : projSphereDenom x ≤ 1 := by
  rw [projSphereDenom_def]
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
  have hsum : 0 ≤ ∑ i : Fin d, x i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Square of `PaperLib.Optimization.projSphereDenom`. -/
theorem projSphereDenom_sq {d : ℕ} (x : Fin d → ℝ) :
    projSphereDenom x ^ 2 = (1 + ∑ i : Fin d, x i ^ 2)⁻¹ := by
  rw [projSphereDenom_def, inv_pow, Real.sq_sqrt (one_add_sum_sq_pos x).le]

/-- Normalization identity `projSphereDenom x ^ 2 * (1 + ∑ i, x i ^ 2) = 1`. -/
theorem projSphereDenom_sq_mul {d : ℕ} (x : Fin d → ℝ) :
    projSphereDenom x ^ 2 * (1 + ∑ i : Fin d, x i ^ 2) = 1 := by
  rw [projSphereDenom_sq, inv_mul_cancel₀ (one_add_sum_sq_pos x).ne']

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Optimization.projSphereDenom`. -/
theorem contDiff_projSphereDenom {d : ℕ} :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ projSphereDenom x) := by
  have h :
      ContDiff ℝ ⊤
        (fun x : Fin d → ℝ ↦ (Real.sqrt (1 + ∑ i : Fin d, x i ^ 2))⁻¹) :=
    ((contDiff_const.add (ContDiff.sum fun i _ ↦
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow 2)).sqrt
      (fun x ↦ (one_add_sum_sq_pos x).ne')).inv
      (fun x ↦ (Real.sqrt_pos.mpr (one_add_sum_sq_pos x)).ne')
  exact h

/-- Continuity of `PaperLib.Optimization.projSphereDenom`. -/
theorem continuous_projSphereDenom {d : ℕ} :
    Continuous (fun x : Fin d → ℝ ↦ projSphereDenom x) :=
  contDiff_projSphereDenom.continuous

/-- Single-scale projective compactification `Fin d → ℝ` into the unit sphere in
`EuclideanSpace ℝ (Fin (d + 1))`, with `0`-th coordinate `projSphereDenom x` and `(i.succ)`-th
coordinate `projSphereDenom x * x i`. -/
@[expose]
noncomputable def projSphereFwd (d : ℕ) (x : Fin d → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨WithLp.toLp 2
      (Fin.cons (projSphereDenom x) (fun i ↦ projSphereDenom x * x i) : Fin (d + 1) → ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum :
        ∑ k : Fin (d + 1),
            ‖WithLp.toLp 2
              (Fin.cons (projSphereDenom x) (fun i ↦ projSphereDenom x * x i) :
                Fin (d + 1) → ℝ) k‖ ^ 2 = 1 := by
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hfac :
          projSphereDenom x ^ 2 + ∑ i : Fin d, (projSphereDenom x * x i) ^ 2 =
            projSphereDenom x ^ 2 * (1 + ∑ i : Fin d, x i ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum, mul_add, mul_one]
      rw [hfac, projSphereDenom_sq_mul]
    rw [hsum, Real.sqrt_one]⟩

/-- Definitional equality for the underlying vector of `PaperLib.Optimization.projSphereFwd`. -/
theorem projSphereFwd_def (d : ℕ) (x : Fin d → ℝ) :
    (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1))) =
      WithLp.toLp 2
        (Fin.cons (projSphereDenom x) (fun i ↦ projSphereDenom x * x i) : Fin (d + 1) → ℝ) :=
  rfl

/-- Evaluation of `PaperLib.Optimization.projSphereFwd` at coordinate `0`. -/
@[simp, grind =]
theorem projSphereFwd_zero (d : ℕ) (x : Fin d → ℝ) :
    (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1))) 0 = projSphereDenom x := by
  rw [projSphereFwd_def, PiLp.toLp_apply, Fin.cons_zero]

/-- Evaluation of `PaperLib.Optimization.projSphereFwd` at coordinate `i.succ`. -/
@[simp, grind =]
theorem projSphereFwd_succ (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1))) i.succ = projSphereDenom x * x i := by
  rw [projSphereFwd_def, PiLp.toLp_apply, Fin.cons_succ]

/-- The `0`-th coordinate of `PaperLib.Optimization.projSphereFwd d x` is strictly positive. -/
theorem projSphereFwd_zero_pos (d : ℕ) (x : Fin d → ℝ) :
    0 < (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
  rw [projSphereFwd_zero]
  exact projSphereDenom_pos x

/-- The `0`-th coordinate of `PaperLib.Optimization.projSphereFwd d x` never vanishes. -/
theorem projSphereFwd_zero_ne_zero (d : ℕ) (x : Fin d → ℝ) :
    (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1))) 0 ≠ 0 :=
  (projSphereFwd_zero_pos d x).ne'

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Optimization.projSphereFwd` into
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem contDiff_coe_projSphereFwd (d : ℕ) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ (projSphereFwd d x : EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine contDiff_piLp' 2 fun k ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simpa only [projSphereFwd_zero] using contDiff_projSphereDenom
  · simpa only [projSphereFwd_succ] using
      contDiff_projSphereDenom.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- Continuity of `PaperLib.Optimization.projSphereFwd`. -/
theorem continuous_projSphereFwd (d : ℕ) : Continuous (projSphereFwd d) :=
  (contDiff_coe_projSphereFwd d).continuous.subtype_mk _

/-- Inverse chart `u ↦ fun i ↦ u i.succ / u 0` for the single-scale projective sphere
compactification. -/
@[expose]
noncomputable def projSphereInv {d : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : Fin d → ℝ :=
  fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i.succ / (u : EuclideanSpace ℝ (Fin (d + 1))) 0

/-- Coordinate evaluation of `PaperLib.Optimization.projSphereInv`. -/
theorem projSphereInv_apply {d : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (i : Fin d) :
    projSphereInv u i =
      (u : EuclideanSpace ℝ (Fin (d + 1))) i.succ / (u : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
  rfl

/-- Global left inverse identity `projSphereInv (projSphereFwd d x) = x`. -/
theorem projSphereInv_projSphereFwd {d : ℕ} (x : Fin d → ℝ) :
    projSphereInv (projSphereFwd d x) = x := by
  ext i
  simp [projSphereInv_apply, projSphereDenom_ne_zero x]

/-- On the positive open hemisphere `u 0 > 0`, `projSphereDenom (projSphereInv u) = u 0`. -/
theorem projSphereDenom_projSphereInv {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hu : 0 < (u : EuclideanSpace ℝ (Fin (d + 1))) 0) :
    projSphereDenom (projSphereInv u) = (u : EuclideanSpace ℝ (Fin (d + 1))) 0 := by
  have hu_sq :
      (u : EuclideanSpace ℝ (Fin (d + 1))) 0 ^ 2 +
          ∑ i : Fin d, (u : EuclideanSpace ℝ (Fin (d + 1))) i.succ ^ 2 = 1 := by
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp u.property, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] at hnorm
    exact hnorm
  have hrad :
      1 + ∑ i : Fin d, projSphereInv u i ^ 2 =
        ((u : EuclideanSpace ℝ (Fin (d + 1))) 0)⁻¹ ^ 2 := by
    have hsum :
        ∑ i : Fin d, projSphereInv u i ^ 2 =
          (∑ i : Fin d, (u : EuclideanSpace ℝ (Fin (d + 1))) i.succ ^ 2) /
            (u : EuclideanSpace ℝ (Fin (d + 1))) 0 ^ 2 := by
      simp only [projSphereInv_apply, div_pow, ← Finset.sum_div]
    rw [hsum, one_add_div (pow_ne_zero 2 hu.ne'), hu_sq, inv_pow, one_div]
  rw [projSphereDenom_def, hrad, Real.sqrt_sq (inv_nonneg.mpr hu.le), inv_inv]

/-- Right inverse identity `projSphereFwd d (projSphereInv u) = u` on the open hemisphere
`0 < (u : EuclideanSpace ℝ (Fin (d + 1))) 0`. -/
theorem projSphereFwd_projSphereInv {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hu : 0 < (u : EuclideanSpace ℝ (Fin (d + 1))) 0) :
    projSphereFwd d (projSphereInv u) = u := by
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · rw [projSphereFwd_zero, projSphereDenom_projSphereInv hu]
  · rw [projSphereFwd_succ, projSphereDenom_projSphereInv hu, projSphereInv_apply,
      mul_div_cancel₀ _ hu.ne']

/-- Pointwise continuity of `PaperLib.Optimization.projSphereInv` at any point of the sphere with
nonzero `0`-th coordinate. -/
theorem continuousAt_projSphereInv {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hu : (u : EuclideanSpace ℝ (Fin (d + 1))) 0 ≠ 0) :
    ContinuousAt (projSphereInv (d := d)) u := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  have hcoord :
      ∀ k : Fin (d + 1),
        Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          (v : EuclideanSpace ℝ (Fin (d + 1))) k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  exact (hcoord i.succ).continuousAt.div (hcoord 0).continuousAt hu

/-- Continuity of `PaperLib.Optimization.projSphereInv` on the nonvanishing locus
`{u : Metric.sphere 0 1 | (u : EuclideanSpace ℝ (Fin (d + 1))) 0 ≠ 0}`. -/
theorem continuousOn_projSphereInv (d : ℕ) :
    ContinuousOn (projSphereInv (d := d))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        (u : EuclideanSpace ℝ (Fin (d + 1))) 0 ≠ 0} :=
  fun _ hu ↦ (continuousAt_projSphereInv hu).continuousWithinAt

/-- Single-scale collapse of the projective denominator when `∑ i, x t i ^ 2 → atTop`. -/
theorem tendsto_projSphereDenom_zero_of_tendsto_sum_sq {α : Type*} {d : ℕ}
    {F : Filter α} {x : α → Fin d → ℝ}
    (hx : Filter.Tendsto (fun t ↦ ∑ i : Fin d, x t i ^ 2) F Filter.atTop) :
    Filter.Tendsto (fun t ↦ projSphereDenom (x t)) F (𝓝 0) := by
  simp only [projSphereDenom_def]
  exact tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_left F 1 hx))

/-- Under `∑ i, x t i ^ 2 → atTop`, the `0`-th coordinate of `projSphereFwd d (x t)` tends
to `0`. -/
theorem tendsto_projSphereFwd_zero_of_tendsto_sum_sq {α : Type*} {d : ℕ}
    {F : Filter α} {x : α → Fin d → ℝ}
    (hx : Filter.Tendsto (fun t ↦ ∑ i : Fin d, x t i ^ 2) F Filter.atTop) :
    Filter.Tendsto (fun t ↦ (projSphereFwd d (x t) : EuclideanSpace ℝ (Fin (d + 1))) 0) F
      (𝓝 0) := by
  simpa only [projSphereFwd_zero] using tendsto_projSphereDenom_zero_of_tendsto_sum_sq hx

/-- Single-scale collapse at infinity: if `∑ i, x t i ^ 2 → atTop` along `F` and coordinate `k`
remains eventually bounded by `M`, then `(projSphereFwd d (x t) : ...) k.succ → 0`. -/
theorem tendsto_projSphereFwd_succ_zero_of_bdd {α : Type*} {d : ℕ}
    {F : Filter α} {x : α → Fin d → ℝ} {k : Fin d} {M : ℝ}
    (hx : Filter.Tendsto (fun t ↦ ∑ i : Fin d, x t i ^ 2) F Filter.atTop)
    (hbdd : ∀ᶠ t in F, |x t k| ≤ M) :
    Filter.Tendsto (fun t ↦ (projSphereFwd d (x t) : EuclideanSpace ℝ (Fin (d + 1))) k.succ) F
      (𝓝 0) := by
  have hlim : Filter.Tendsto (fun t ↦ projSphereDenom (x t) * M) F (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_projSphereDenom_zero_of_tendsto_sum_sq hx).mul_const M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbdd] with t ht
  rw [projSphereFwd_succ, Real.norm_eq_abs, abs_mul, abs_of_pos (projSphereDenom_pos (x t))]
  exact mul_le_mul_of_nonneg_left ht (projSphereDenom_pos (x t)).le

end SingleScaleProjective

/-! ### 2. Coordinate-Wise Projective Compactification -/

section CoordinateWiseProjective

/-- Scalar coordinate-wise projective denominator `(Real.sqrt (1 + t ^ 2))⁻¹`. -/
@[expose]
noncomputable def coordProjDenom (t : ℝ) : ℝ :=
  (Real.sqrt (1 + t ^ 2))⁻¹

/-- Definitional equality for `PaperLib.Optimization.coordProjDenom`. -/
theorem coordProjDenom_def (t : ℝ) : coordProjDenom t = (Real.sqrt (1 + t ^ 2))⁻¹ := rfl

/-- Positivity of `PaperLib.Optimization.coordProjDenom`. -/
theorem coordProjDenom_pos (t : ℝ) : 0 < coordProjDenom t := by
  rw [coordProjDenom_def]
  positivity

/-- `PaperLib.Optimization.coordProjDenom` never vanishes. -/
theorem coordProjDenom_ne_zero (t : ℝ) : coordProjDenom t ≠ 0 :=
  (coordProjDenom_pos t).ne'

/-- Upper bound `coordProjDenom t ≤ 1`. -/
theorem coordProjDenom_le_one (t : ℝ) : coordProjDenom t ≤ 1 := by
  rw [coordProjDenom_def]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [sq_nonneg t]))

/-- Monotonicity lower bound on `PaperLib.Optimization.coordProjDenom` when `|t| ≤ M`. -/
theorem coordProjDenom_ge_of_abs_le {t M : ℝ} (ht : |t| ≤ M) :
    (Real.sqrt (1 + M ^ 2))⁻¹ ≤ coordProjDenom t := by
  rw [coordProjDenom_def]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
  have hsq : t ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  linarith

/-- Square of `PaperLib.Optimization.coordProjDenom`. -/
theorem coordProjDenom_sq (t : ℝ) : coordProjDenom t ^ 2 = (1 + t ^ 2)⁻¹ := by
  rw [coordProjDenom_def, inv_pow, Real.sq_sqrt (by positivity)]

/-- Unit circle normalization identity for `PaperLib.Optimization.coordProjDenom`. -/
theorem coordProjDenom_sq_add (t : ℝ) :
    coordProjDenom t ^ 2 + (coordProjDenom t * t) ^ 2 = 1 := by
  calc
    coordProjDenom t ^ 2 + (coordProjDenom t * t) ^ 2
        = coordProjDenom t ^ 2 * (1 + t ^ 2) := by ring
    _ = 1 := by rw [coordProjDenom_sq, inv_mul_cancel₀ (by positivity)]

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Optimization.coordProjDenom`. -/
theorem contDiff_coordProjDenom : ContDiff ℝ ⊤ coordProjDenom := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun t ↦ by positivity)).inv
      (fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  exact h

/-- Continuity of `PaperLib.Optimization.coordProjDenom`. -/
theorem continuous_coordProjDenom : Continuous coordProjDenom :=
  contDiff_coordProjDenom.continuous

/-- One-dimensional projective embedding `t ↦ (coordProjDenom t, coordProjDenom t * t)` into
`TauCeti.Sphere1`. -/
@[expose]
noncomputable def coordProjPair (t : ℝ) : TauCeti.Sphere1 :=
  ⟨!₂[coordProjDenom t, coordProjDenom t * t], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      coordProjDenom_sq_add, Real.sqrt_one]⟩

/-- Definitional equality for the underlying vector of `PaperLib.Optimization.coordProjPair`. -/
theorem coordProjPair_def (t : ℝ) :
    (coordProjPair t : EuclideanSpace ℝ (Fin 2)) = !₂[coordProjDenom t, coordProjDenom t * t] :=
  rfl

/-- Evaluation of `PaperLib.Optimization.coordProjPair` at coordinate `0`. -/
@[simp, grind =]
theorem coordProjPair_zero (t : ℝ) :
    (coordProjPair t : EuclideanSpace ℝ (Fin 2)) 0 = coordProjDenom t := by
  simp [coordProjPair_def]

/-- Evaluation of `PaperLib.Optimization.coordProjPair` at coordinate `1`. -/
@[simp, grind =]
theorem coordProjPair_one (t : ℝ) :
    (coordProjPair t : EuclideanSpace ℝ (Fin 2)) 1 = coordProjDenom t * t := by
  simp [coordProjPair_def]

/-- The `0`-th coordinate of `PaperLib.Optimization.coordProjPair t` is strictly positive. -/
theorem coordProjPair_zero_pos (t : ℝ) :
    0 < (coordProjPair t : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [coordProjPair_zero]
  exact coordProjDenom_pos t

/-- The `0`-th coordinate of `PaperLib.Optimization.coordProjPair t` never vanishes. -/
theorem coordProjPair_zero_ne_zero (t : ℝ) :
    (coordProjPair t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 :=
  (coordProjPair_zero_pos t).ne'

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Optimization.coordProjPair` into
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_coe_coordProjPair :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (coordProjPair t : EuclideanSpace ℝ (Fin 2))) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · have h0 :
        (fun t : ℝ ↦ (coordProjPair t : EuclideanSpace ℝ (Fin 2)) ⟨0, by decide⟩) =
          coordProjDenom := by
      ext t
      exact coordProjPair_zero t
    rw [h0]
    exact contDiff_coordProjDenom
  · have h1 :
        (fun t : ℝ ↦ (coordProjPair t : EuclideanSpace ℝ (Fin 2)) ⟨1, by decide⟩) =
          fun t ↦ coordProjDenom t * t := by
      ext t
      exact coordProjPair_one t
    rw [h1]
    exact contDiff_coordProjDenom.mul contDiff_id

/-- Continuity of `PaperLib.Optimization.coordProjPair`. -/
theorem continuous_coordProjPair : Continuous coordProjPair :=
  contDiff_coe_coordProjPair.continuous.subtype_mk _

/-- Coordinate-wise projective compactification from `Fin d → ℝ` into `Fin d → TauCeti.Sphere1`. -/
@[expose]
noncomputable def coordProjFwd (d : ℕ) (x : Fin d → ℝ) : Fin d → TauCeti.Sphere1 :=
  fun i ↦ coordProjPair (x i)

/-- Coordinate evaluation of `PaperLib.Optimization.coordProjFwd`. -/
theorem coordProjFwd_apply (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    coordProjFwd d x i = coordProjPair (x i) :=
  rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `PaperLib.Optimization.coordProjFwd` viewed in
`Fin d → EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_coe_coordProjFwd (d : ℕ) :
    ContDiff ℝ ⊤
      (fun x : Fin d → ℝ ↦ fun i : Fin d ↦ (coordProjFwd d x i : EuclideanSpace ℝ (Fin 2))) :=
  contDiff_pi' fun i ↦ contDiff_coe_coordProjPair.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- Continuity of `PaperLib.Optimization.coordProjFwd`. -/
theorem continuous_coordProjFwd (d : ℕ) : Continuous (coordProjFwd d) :=
  continuous_pi fun i ↦ continuous_coordProjPair.comp (continuous_apply i)

/-- Inverse chart `u ↦ fun i ↦ (u i) 1 / (u i) 0` for the coordinate-wise projective
compactification. -/
@[expose]
noncomputable def coordProjInv {d : ℕ} (u : Fin d → TauCeti.Sphere1) : Fin d → ℝ :=
  fun i ↦ (u i : EuclideanSpace ℝ (Fin 2)) 1 / (u i : EuclideanSpace ℝ (Fin 2)) 0

/-- Coordinate evaluation of `PaperLib.Optimization.coordProjInv`. -/
theorem coordProjInv_apply {d : ℕ} (u : Fin d → TauCeti.Sphere1) (i : Fin d) :
    coordProjInv u i =
      (u i : EuclideanSpace ℝ (Fin 2)) 1 / (u i : EuclideanSpace ℝ (Fin 2)) 0 :=
  rfl

/-- Global left inverse identity `coordProjInv (coordProjFwd d x) = x`. -/
theorem coordProjInv_coordProjFwd {d : ℕ} (x : Fin d → ℝ) :
    coordProjInv (coordProjFwd d x) = x := by
  ext i
  simp [coordProjInv_apply, coordProjFwd_apply, coordProjDenom_ne_zero (x i)]

/-- Right inverse identity `coordProjFwd d (coordProjInv u) = u` whenever every coordinate of `u`
lies in the positive open semicircle `0 < (u i : EuclideanSpace ℝ (Fin 2)) 0`. -/
theorem coordProjFwd_coordProjInv {d : ℕ} {u : Fin d → TauCeti.Sphere1}
    (hu : ∀ i, 0 < (u i : EuclideanSpace ℝ (Fin 2)) 0) :
    coordProjFwd d (coordProjInv u) = u := by
  funext i
  have hui_sq :
      (u i : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (u i : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have hnorm : ‖(u i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (u i).property, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
    exact hnorm
  have hden :
      coordProjDenom (coordProjInv u i) = (u i : EuclideanSpace ℝ (Fin 2)) 0 := by
    have hrad :
        1 + coordProjInv u i ^ 2 = ((u i : EuclideanSpace ℝ (Fin 2)) 0)⁻¹ ^ 2 := by
      rw [coordProjInv_apply, div_pow, one_add_div (pow_ne_zero 2 (hu i).ne'), hui_sq,
        inv_pow, one_div]
    rw [coordProjDenom_def, hrad, Real.sqrt_sq (inv_nonneg.mpr (hu i).le), inv_inv]
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · rw [coordProjFwd_apply, coordProjPair_zero, hden]
  · rw [coordProjFwd_apply, coordProjPair_one, hden, coordProjInv_apply,
      mul_div_cancel₀ _ (hu i).ne']

/-- Continuity of `PaperLib.Optimization.coordProjInv` on the locus where all `0`-th coordinates are
nonzero. -/
theorem continuousOn_coordProjInv (d : ℕ) :
    ContinuousOn (coordProjInv (d := d))
      {u : Fin d → TauCeti.Sphere1 | ∀ i, (u i : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0} := by
  refine continuousOn_pi.mpr fun i u hu ↦ ?_
  have hcoord :
      ∀ k : Fin 2,
        Continuous fun v : Fin d → TauCeti.Sphere1 ↦
          (v i : EuclideanSpace ℝ (Fin 2)) k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.comp (continuous_apply i))
  exact ((hcoord 1).continuousAt.div (hcoord 0).continuousAt (hu i)).continuousWithinAt

/-- When `|x t j| → atTop`, the `0`-th coordinate of `coordProjFwd d (x t) j` tends to `0`. -/
theorem tendsto_coordProjFwd_zero_of_tendsto_abs {α : Type*} {d : ℕ}
    {F : Filter α} {x : α → Fin d → ℝ} {j : Fin d}
    (hx : Filter.Tendsto (fun t ↦ |x t j|) F Filter.atTop) :
    Filter.Tendsto (fun t ↦ (coordProjFwd d (x t) j : EuclideanSpace ℝ (Fin 2)) 0) F (𝓝 0) := by
  simp only [coordProjFwd_apply, coordProjPair_zero, coordProjDenom_def]
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
  have hsq : Filter.Tendsto (fun t ↦ x t j ^ 2) F Filter.atTop := by
    have hpow : Filter.Tendsto (fun t ↦ |x t j| ^ 2) F Filter.atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hx
    simpa only [sq_abs] using hpow
  exact Filter.tendsto_atTop_add_const_left F 1 hsq

/-- When `|x t j| → atTop`, the absolute value of the `1`-st coordinate of
`coordProjFwd d (x t) j` tends to `1`. -/
theorem tendsto_abs_coordProjFwd_one_of_tendsto_abs {α : Type*} {d : ℕ}
    {F : Filter α} {x : α → Fin d → ℝ} {j : Fin d}
    (hx : Filter.Tendsto (fun t ↦ |x t j|) F Filter.atTop) :
    Filter.Tendsto (fun t ↦ |(coordProjFwd d (x t) j : EuclideanSpace ℝ (Fin 2)) 1|) F
      (𝓝 1) := by
  have h0 :
      Filter.Tendsto (fun t ↦ coordProjDenom (x t j)) F (𝓝 0) := by
    simpa only [coordProjFwd_apply, coordProjPair_zero] using
      tendsto_coordProjFwd_zero_of_tendsto_abs (d := d) hx
  have hsq :
      Filter.Tendsto (fun t ↦ Real.sqrt (1 - coordProjDenom (x t j) ^ 2)) F (𝓝 1) := by
    have hinner :
        Filter.Tendsto (fun t ↦ 1 - coordProjDenom (x t j) ^ 2) F (𝓝 1) := by
      simpa only [sq, mul_zero, sub_zero] using Filter.Tendsto.const_sub 1 (h0.pow 2)
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  refine hsq.congr fun t ↦ ?_
  have hnorm :
      |(coordProjFwd d (x t) j : EuclideanSpace ℝ (Fin 2)) 1| ^ 2 =
        1 - coordProjDenom (x t j) ^ 2 := by
    rw [coordProjFwd_apply, coordProjPair_one, sq_abs]
    linarith [coordProjDenom_sq_add (x t j)]
  rw [← Real.sqrt_sq (abs_nonneg _), hnorm]

/-- Uniform positivity lower bound on the `0`-th coordinate of `coordProjFwd d x k` whenever
`|x k| ≤ M`. -/
theorem coordProjFwd_zero_ge_of_abs_le {d : ℕ} (x : Fin d → ℝ) {k : Fin d} {M : ℝ}
    (hx : |x k| ≤ M) :
    (Real.sqrt (1 + M ^ 2))⁻¹ ≤ (coordProjFwd d x k : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [coordProjFwd_apply, coordProjPair_zero]
  exact coordProjDenom_ge_of_abs_le hx

/-- Concrete witness on `x t = ![t, 1]` as `t → atTop` contrasting single-scale projective
collapse (both `0` and `(1 : Fin 2).succ` converge to `0`) against coordinate-wise separation
(coordinate `0` tends to the infinity stratum `(0, ±1)` while coordinate `1` remains bounded away
from `0`). -/
theorem exists_coordProj_separation_vs_projSphere_collapse :
    ∃ x : ℝ → Fin 2 → ℝ,
      Filter.Tendsto (fun t ↦ (projSphereFwd 2 (x t) : EuclideanSpace ℝ (Fin 3)) 0)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ (projSphereFwd 2 (x t) : EuclideanSpace ℝ (Fin 3)) (Fin.succ 1))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ (coordProjFwd 2 (x t) 0 : EuclideanSpace ℝ (Fin 2)) 0)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ |(coordProjFwd 2 (x t) 0 : EuclideanSpace ℝ (Fin 2)) 1|)
        Filter.atTop (𝓝 1) ∧
      ∀ t : ℝ, (Real.sqrt 2)⁻¹ ≤ (coordProjFwd 2 (x t) 1 : EuclideanSpace ℝ (Fin 2)) 0 := by
  have hsum : Filter.Tendsto (fun t : ℝ ↦ ∑ i : Fin 2, (![t, 1] : Fin 2 → ℝ) i ^ 2)
      Filter.atTop Filter.atTop := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 (tendsto_pow_atTop two_ne_zero)
  have h0 : Filter.Tendsto (fun t : ℝ ↦ |(![t, 1] : Fin 2 → ℝ) 0|) Filter.atTop Filter.atTop := by
    simpa only [Matrix.cons_val_zero] using
      Filter.tendsto_atTop_mono (fun t ↦ le_abs_self t) Filter.tendsto_id
  refine ⟨fun t ↦ ![t, 1], tendsto_projSphereFwd_zero_of_tendsto_sum_sq hsum,
    tendsto_projSphereFwd_succ_zero_of_bdd (M := 1) hsum
      (Filter.Eventually.of_forall fun _ ↦ by simp),
    tendsto_coordProjFwd_zero_of_tendsto_abs (d := 2) (j := 0) h0,
    tendsto_abs_coordProjFwd_one_of_tendsto_abs (d := 2) (j := 0) h0, fun t ↦ ?_⟩
  have hle : (Real.sqrt (1 + (1 : ℝ) ^ 2))⁻¹ ≤
      (coordProjFwd 2 ![t, 1] 1 : EuclideanSpace ℝ (Fin 2)) 0 :=
    coordProjFwd_zero_ge_of_abs_le ![t, 1] (k := 1) (M := 1) (by simp)
  norm_num at hle ⊢
  exact hle

end CoordinateWiseProjective

/-! ### 3. Angular Tangent Compactification -/

section AngularRegularization

/-- Clearing denominators in the weighted-sum equation `Real.tan θ • a + (1 - Real.tan θ) • b = 0`
away from `Real.cos θ = 0`. -/
theorem tan_smul_add_one_sub_tan_smul_eq_zero_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E] {θ : ℝ} (hcos : Real.cos θ ≠ 0) (a b : E) :
    Real.tan θ • a + (1 - Real.tan θ) • b = 0 ↔
      Real.sin θ • a + (Real.cos θ - Real.sin θ) • b = 0 := by
  have hmul :
      Real.cos θ • (Real.tan θ • a + (1 - Real.tan θ) • b) =
        Real.sin θ • a + (Real.cos θ - Real.sin θ) • b := by
    rw [smul_add, smul_smul, smul_smul, Real.tan_eq_sin_div_cos,
      mul_div_cancel₀ _ hcos, mul_sub, mul_one, mul_div_cancel₀ _ hcos]
  rw [← hmul]
  exact (smul_eq_zero_iff_right hcos).symm

/-- `Real.cos (π / 2 + k * π) = 0` for every integer `k`. -/
theorem cos_pi_div_two_add_int_mul_pi (k : ℤ) :
    Real.cos (Real.pi / 2 + k * Real.pi) = 0 := by
  rw [Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

/-- `Real.sin (π / 2 + k * π) = (-1) ^ k` for every integer `k`. -/
theorem sin_pi_div_two_add_int_mul_pi (k : ℤ) :
    Real.sin (Real.pi / 2 + k * Real.pi) = (-1 : ℝ) ^ k := by
  rw [Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]

/-- `|Real.sin (π / 2 + k * π)| = 1` for every integer `k`. -/
theorem sin_pi_div_two_add_int_mul_pi_abs (k : ℤ) :
    |Real.sin (Real.pi / 2 + k * Real.pi)| = 1 := by
  rw [sin_pi_div_two_add_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]

/-- `Real.sin (π / 2 + k * π) ≠ 0` for every integer `k`. -/
theorem sin_pi_div_two_add_int_mul_pi_ne_zero (k : ℤ) :
    Real.sin (Real.pi / 2 + k * Real.pi) ≠ 0 := by
  rw [sin_pi_div_two_add_int_mul_pi]
  exact zpow_ne_zero k (by norm_num)

/-- At any angle where `Real.cos θ = 0`, the angularly regularized equation
`Real.sin θ • a + (Real.cos θ - Real.sin θ) • b = 0` is equivalent to `a = b`. -/
theorem angular_smul_add_eq_zero_iff_of_cos_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] {θ : ℝ} (hcos : Real.cos θ = 0) (a b : E) :
    Real.sin θ • a + (Real.cos θ - Real.sin θ) • b = 0 ↔ a = b := by
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro hsin
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hsin, hcos] at h1
    norm_num at h1
  rw [hcos, zero_sub, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    smul_eq_zero_iff_right hsin_ne, sub_eq_zero]

/-- At `θ = π / 2 + k * π` (`k : ℤ`), the angularly regularized equation
`Real.sin θ • a + (Real.cos θ - Real.sin θ) • b = 0` holds if and only if `a = b`. -/
theorem angular_at_pi_div_two_add_int_mul_pi_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℤ) (a b : E) :
    Real.sin (Real.pi / 2 + k * Real.pi) • a +
        (Real.cos (Real.pi / 2 + k * Real.pi) - Real.sin (Real.pi / 2 + k * Real.pi)) • b = 0 ↔
      a = b :=
  angular_smul_add_eq_zero_iff_of_cos_eq_zero (cos_pi_div_two_add_int_mul_pi k) a b

/-- Derivative of `Real.tan` expressed as `1 + Real.tan θ ^ 2` when `Real.cos θ ≠ 0`. -/
theorem hasDerivAt_tan_eq_one_add_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan θ ^ 2) θ := by
  refine (Real.hasDerivAt_tan hcos).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
    add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq]

/-- Smoothness (`ContDiffAt`) of `Real.tan` whenever `Real.cos θ ≠ 0`. -/
theorem contDiffAt_tan_of_cos_ne_zero {n : WithTop ℕ∞} {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    ContDiffAt ℝ n Real.tan θ :=
  Real.contDiffAt_tan.mpr hcos

end AngularRegularization

end PaperLib.Optimization
