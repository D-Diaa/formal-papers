/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Convex.SmoothInterpolation.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Moreau–Yosida Envelope for Smooth Strongly Convex Interpolation

Explicit Moreau–Yosida envelope construction for smooth strongly convex interpolation
(`PaperLib.Optimization.IsSmoothStronglyConvexInterpolable` from
`PaperLib.Optimization.Convex.SmoothInterpolation.Basic`) over arbitrary—possibly infinite or
empty—index types `I` on any real Hilbert space `H`, together with convex conjugate duality
and non-vacuity/sharpness witnesses (Drori and Teboulle; Taylor, Hendrickx, and Glineur):

- **Quadratic tilt reduction**: `PaperLib.Optimization.tiltedSmoothBregman_bound`,
  `PaperLib.Optimization.convexOn_and_hasLipschitzGrad_sub_quad`,
  `PaperLib.Optimization.strongConvexOn_and_hasLipschitzGrad_add_quad`, and
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_iff_tilted` reducing $(\mu, L)$-strongly
  convex $L$-smooth functions and data families to $(0, L - \mu)$-convex $(L - \mu)$-smooth ones on
  any real inner product space.
- **Necessity & co-coercive inequality**:
  `PaperLib.Optimization.smooth_strongly_convex_bregman_bound`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_of_smooth_strongConvex`, and
  `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable.inner_grad_sub_ge` on arbitrary real
  inner product spaces (without completeness or finite dimensionality).
- **Explicit Moreau–Yosida interpolating envelope & sufficiency**:
  `PaperLib.Optimization.smoothConvexBasePotential`,
  `PaperLib.Optimization.smoothConvexInterpEnvelope`,
  `PaperLib.Optimization.smoothConvexInterpGrad`,
  `PaperLib.Optimization.exists_smooth_convex_interpolant_of_zero`,
  and the full two-way equivalence
  `PaperLib.Optimization.exists_smooth_strongly_convex_interpolant_iff` on
  any real Hilbert space $H$ and arbitrary (possibly infinite or empty) index type $I$.
- **Convex conjugate duality**:
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_dual_iff`
  exchanging $(\mu, L)$-interpolability of $\{(x_i, g_i, f_i)\}_{i \in I}$ with
  $(L^{-1}, \mu^{-1})$-interpolability of $\{(g_i, x_i, \langle g_i, x_i \rangle - f_i)\}_{i \in I}$
  for $0 < \mu < L$.
- **Non-vacuity & sharpness witnesses**:
  `PaperLib.Optimization.exists_nontrivial_smoothStronglyConvexInterpolable` and
  `PaperLib.Optimization.exists_naive_bounds_not_smoothStronglyConvexInterpolable` refuting naive
  supporting-hyperplane plus quadratic-upper-bound conditions on any nontrivial Hilbert space.

## Main definitions

- `PaperLib.Optimization.smoothConvexBasePotential`: piecewise-affine extended-real base potential.
- `PaperLib.Optimization.smoothConvexInterpEnvelope`: minimal `M`-smooth convex interpolating
  Moreau–Yosida envelope.
- `PaperLib.Optimization.smoothConvexInterpGrad`: Riesz gradient of the interpolating envelope.

## Main results

- `PaperLib.Optimization.tiltedSmoothBregman_bound`,
  `PaperLib.Optimization.convexOn_and_hasLipschitzGrad_sub_quad`,
  `PaperLib.Optimization.strongConvexOn_and_hasLipschitzGrad_add_quad`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_iff_tilted`
- `PaperLib.Optimization.smooth_strongly_convex_bregman_bound`,
  `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_of_smooth_strongConvex`,
  `PaperLib.Optimization.IsSmoothStronglyConvexInterpolable.inner_grad_sub_ge`
- `PaperLib.Optimization.exists_smooth_convex_interpolant_of_zero`,
  `PaperLib.Optimization.exists_smooth_strongly_convex_interpolant_of_interpolable`,
  `PaperLib.Optimization.exists_smooth_strongly_convex_interpolant_iff`
- `PaperLib.Optimization.isSmoothStronglyConvexInterpolable_dual_iff`
- `PaperLib.Optimization.exists_nontrivial_smoothStronglyConvexInterpolable`,
  `PaperLib.Optimization.exists_naive_bounds_not_smoothStronglyConvexInterpolable`

## References

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact
  worst-case performance of first-order methods", *Mathematical Programming* 161 (2017), 307–345.
  `doi:10.1007/s10107-016-1009-3`
- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization:
  a novel approach", *Mathematical Programming* 145 (2014), 451–482.
  `doi:10.1007/s10107-013-0653-0`
- C. Lemaréchal and C. Sagastizábal, "Practical aspects of the Moreau–Yosida regularization:
  theoretical preliminaries", *SIAM Journal on Optimization* 7 (1997), 367–385.
  `doi:10.1137/s1052623494267127`
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017. `doi:10.1007/978-3-319-48311-5`
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998.
  `doi:10.1007/978-3-642-02431-3`
-/

public section

noncomputable section

open Set Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Shifted Convexity, Smoothness, and Pairwise Reduction on Inner Product Spaces -/

section InnerProductReduction

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_half_mul_norm_sq (μ : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ μ / 2 * ‖z‖ ^ 2) (innerSL ℝ (μ • x)) x := by
  have hd : HasFDerivAt (fun z : H ↦ (μ / 2) • ‖z‖ ^ 2) ((μ / 2) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (μ / 2)
  have hd' : HasFDerivAt (fun z : H ↦ μ / 2 * ‖z‖ ^ 2) ((μ / 2) • (2 • innerSL ℝ x)) x := by
    convert hd using 1
  refine hd'.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma convexOn_norm_sq : ConvexOn ℝ univ (fun z : H ↦ ‖z‖ ^ 2) := by
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq (E := H)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb, h1.nonneg]

/-- Shifted Bregman co-coercive bound: if `F : H → ℝ` is `μ`-strongly convex and `L`-smooth with
gradient `G` (`μ < L`), then the quadratically tilted pair `F̃(z) = F(z) - (μ / 2) * ‖z‖ ^ 2`,
`G̃(z) = G(z) - μ • z` satisfies
`1 / (2 * (L - μ)) * ‖G̃ x - G̃ y‖ ^ 2 ≤ F̃ x - F̃ y - ⟪G̃ y, x - y⟫` for all `x, y : H`. -/
theorem tiltedSmoothBregman_bound {μ L : ℝ} (hμL : μ < L) {F : H → ℝ} {G : H → H}
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F G) (x y : H) :
    1 / (2 * (L - μ)) * ‖(G x - μ • x) - (G y - μ • y)‖ ^ 2 ≤
      (F x - μ / 2 * ‖x‖ ^ 2) - (F y - μ / 2 * ‖y‖ ^ 2) - ⟪G y - μ • y, x - y⟫ := by
  have hM : 0 < L - μ := sub_pos.mpr hμL
  let Ftil : H → ℝ := fun z ↦ F z - μ / 2 * ‖z‖ ^ 2
  let Gtil : H → H := fun z ↦ G z - μ • z
  have hFtil_conv : ConvexOn ℝ univ Ftil := strongConvexOn_iff_convex.mp hconv
  have hFtil_deriv : ∀ z : H, HasFDerivAt Ftil (innerSL ℝ (Gtil z)) z := fun z ↦ by
    have hsub := (hsmooth.hasFDerivAt z).sub (hasFDerivAt_half_mul_norm_sq μ z)
    refine hsub.congr_fderiv ?_
    ext w
    simp [Gtil]
  let v : H := -((L - μ)⁻¹ • (Gtil x - Gtil y))
  have hsupp := hFtil_conv.add_inner_le_of_hasFDerivAt (hFtil_deriv y) (x + v)
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + v)
  rw [add_sub_cancel_left] at hdesc
  have hnorm_xv : ‖x + v‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real x v
  have hstep : Ftil (x + v) - ⟪Gtil y, (x + v) - y⟫ ≤
      Ftil x - ⟪Gtil y, x - y⟫ + ⟪Gtil x - Gtil y, v⟫ + (L - μ) / 2 * ‖v‖ ^ 2 := by
    have h1 : ⟪Gtil y, (x + v) - y⟫ = ⟪Gtil y, x - y⟫ + ⟪Gtil y, v⟫ := by
      rw [show (x + v) - y = (x - y) + v by abel, inner_add_right]
    have h2 : ⟪G x, v⟫ - μ * ⟪x, v⟫ - ⟪Gtil y, v⟫ = ⟪Gtil x - Gtil y, v⟫ := by
      simp only [Gtil, inner_sub_left, real_inner_smul_left]
    dsimp only [Ftil] at hdesc ⊢
    rw [hnorm_xv, h1]
    linarith
  have hv_inner : ⟪Gtil x - Gtil y, v⟫ = -((L - μ)⁻¹ * ‖Gtil x - Gtil y‖ ^ 2) := by
    simp only [v, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hv_norm : (L - μ) / 2 * ‖v‖ ^ 2 = 1 / (2 * (L - μ)) * ‖Gtil x - Gtil y‖ ^ 2 := by
    simp only [v, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
    field_simp [hM.ne']
  have hcomb : -((L - μ)⁻¹ * ‖Gtil x - Gtil y‖ ^ 2) +
      1 / (2 * (L - μ)) * ‖Gtil x - Gtil y‖ ^ 2 =
      -(1 / (2 * (L - μ)) * ‖Gtil x - Gtil y‖ ^ 2) := by
    field_simp [hM.ne']; ring
  rw [hv_inner, hv_norm] at hstep
  dsimp only [Ftil, Gtil] at hsupp hstep hcomb
  linarith

/-- Subtracting `(μ / 2) * ‖·‖ ^ 2` maps a `μ`-strongly convex, `L`-smooth function (`μ < L`) to a
convex, `(L - μ)`-smooth function. -/
theorem convexOn_and_hasLipschitzGrad_sub_quad {μ L : ℝ} (hμL : μ < L) {F : H → ℝ} {G : H → H}
    (hconv : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F G) :
    ConvexOn ℝ univ (fun z ↦ F z - μ / 2 * ‖z‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad (L - μ) (fun z ↦ F z - μ / 2 * ‖z‖ ^ 2) (fun z ↦ G z - μ • z) := by
  have hM : 0 < L - μ := sub_pos.mpr hμL
  refine ⟨strongConvexOn_iff_convex.mp hconv, hM.le, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsub := (hsmooth.hasFDerivAt z).sub (hasFDerivAt_half_mul_norm_sq μ z)
    refine hsub.congr_fderiv ?_
    ext w
    simp
  · set Δ : H := (G x - μ • x) - (G y - μ • y)
    have h₁ := tiltedSmoothBregman_bound hμL hconv hsmooth x y
    have h₂ := tiltedSmoothBregman_bound hμL hconv hsmooth y x
    rw [show (G y - μ • y) - (G x - μ • x) = -Δ by dsimp only [Δ]; abel, norm_neg] at h₂
    have hsum : ((F x - μ / 2 * ‖x‖ ^ 2) - (F y - μ / 2 * ‖y‖ ^ 2) - ⟪G y - μ • y, x - y⟫) +
        ((F y - μ / 2 * ‖y‖ ^ 2) - (F x - μ / 2 * ‖x‖ ^ 2) - ⟪G x - μ • x, y - x⟫) =
        ⟪Δ, x - y⟫ := by
      have hid : ⟪Δ, x - y⟫ = ⟪G x - μ • x, x - y⟫ - ⟪G y - μ • y, x - y⟫ := by
        dsimp only [Δ]; exact inner_sub_left _ _ _
      rw [show y - x = -(x - y) by abel, inner_neg_right, hid]
      ring
    have hcoer : 1 / (L - μ) * ‖Δ‖ ^ 2 ≤ ⟪Δ, x - y⟫ := by
      have hadd : 1 / (2 * (L - μ)) * ‖Δ‖ ^ 2 + 1 / (2 * (L - μ)) * ‖Δ‖ ^ 2 ≤ ⟪Δ, x - y⟫ :=
        (add_le_add h₁ h₂).trans_eq hsum
      have hhalves : 1 / (2 * (L - μ)) * ‖Δ‖ ^ 2 + 1 / (2 * (L - μ)) * ‖Δ‖ ^ 2 =
          1 / (L - μ) * ‖Δ‖ ^ 2 := by field_simp [hM.ne']; ring
      exact hhalves.symm.trans_le hadd
    have hmul : ‖Δ‖ ^ 2 ≤ (L - μ) * (‖Δ‖ * ‖x - y‖) := by
      have hcs := hcoer.trans (real_inner_le_norm Δ (x - y))
      have hm := mul_le_mul_of_nonneg_left hcs hM.le
      rwa [← mul_assoc, mul_one_div_cancel hM.ne', one_mul] at hm
    by_cases h0 : ‖Δ‖ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_left (by simpa only [sq, mul_assoc, mul_comm ‖Δ‖] using hmul)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Adding `(μ / 2) * ‖·‖ ^ 2` (`0 ≤ μ < L`) maps a convex, `(L - μ)`-smooth function to a
`μ`-strongly convex, `L`-smooth function. -/
theorem strongConvexOn_and_hasLipschitzGrad_add_quad {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {Ftil : H → ℝ} {Gtil : H → H} (hconv : ConvexOn ℝ univ Ftil)
    (hsmooth : TauCeti.HasLipschitzGrad (L - μ) Ftil Gtil) :
    StrongConvexOn univ μ (fun z ↦ Ftil z + μ / 2 * ‖z‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad L (fun z ↦ Ftil z + μ / 2 * ‖z‖ ^ 2) (fun z ↦ Gtil z + μ • z) := by
  refine ⟨strongConvexOn_iff_convex.mpr ?_, by linarith, fun z ↦ ?_, fun x y ↦ ?_⟩
  · convert hconv using 1; ext z; ring
  · have hadd := (hsmooth.hasFDerivAt z).add (hasFDerivAt_half_mul_norm_sq μ z)
    refine hadd.congr_fderiv ?_
    ext w
    simp
  · calc ‖(Gtil x + μ • x) - (Gtil y + μ • y)‖
        = ‖(Gtil x - Gtil y) + μ • (x - y)‖ := by congr 1; module
      _ ≤ ‖Gtil x - Gtil y‖ + ‖μ • (x - y)‖ := norm_add_le _ _
      _ ≤ (L - μ) * ‖x - y‖ + μ * ‖x - y‖ := by
          gcongr
          · exact hsmooth.lipschitz x y
          · rw [norm_smul, Real.norm_of_nonneg hμ]
      _ = L * ‖x - y‖ := by ring

private lemma isSmoothStronglyConvexInterpolable_iff_cocoercive {μ L : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ < L) {x g : I → H} {f : I → ℝ} :
    IsSmoothStronglyConvexInterpolable μ L x g f ↔
      ∀ i j : I,
        1 / (2 * (1 - μ / L)) *
          (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
            2 * μ / L * ⟪g j - g i, x j - x i⟫) ≤
          f i - f j - ⟪g j, x i - x j⟫ := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hM : 0 < L - μ := sub_pos.mpr hμL
  rw [isSmoothStronglyConvexInterpolable_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hgnorm : ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 =
      ‖g i - g j‖ ^ 2 - 2 * μ * ⟪g j - g i, x j - x i⟫ + μ ^ 2 * ‖x i - x j‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ, mul_pow,
      show g j - g i = -(g i - g j) by abel, show x j - x i = -(x i - x j) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
    ring
  have hcoef : 1 / (2 * (L - μ)) * ‖(g i - g j) - μ • (x i - x j)‖ ^ 2 +
      μ / 2 * ‖x i - x j‖ ^ 2 =
      1 / (2 * (1 - μ / L)) *
        (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
          2 * μ / L * ⟪g j - g i, x j - x i⟫) := by
    rw [hgnorm]
    have h1 : 1 - μ / L = (L - μ) / L := by field_simp [hL.ne']
    rw [h1]
    field_simp [hL.ne', hM.ne']
    ring
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence reducing `(μ, L)`-smooth strongly convex interpolability to
`(0, L - μ)`-smooth convex interpolability of the quadratically tilted data
`(x i, g i - μ • x i, f i - (μ / 2) * ‖x i‖ ^ 2)`. -/
theorem isSmoothStronglyConvexInterpolable_iff_tilted {μ L : ℝ}
    {x g : I → H} {f : I → ℝ} :
    IsSmoothStronglyConvexInterpolable μ L x g f ↔
      IsSmoothStronglyConvexInterpolable 0 (L - μ) x
        (fun i ↦ g i - μ • x i) (fun i ↦ f i - μ / 2 * ‖x i‖ ^ 2) := by
  rw [isSmoothStronglyConvexInterpolable_iff_shift, isSmoothStronglyConvexInterpolable_zero_iff]

/-- **Necessity of the Taylor–Hendrickx–Glineur inequality on real inner product spaces**: every
`μ`-strongly convex, `L`-smooth function `F : H → ℝ` with gradient `G` (`0 ≤ μ < L`) satisfies the
pairwise co-coercive bound across all `x, y : H`. -/
theorem smooth_strongly_convex_bregman_bound {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {F : H → ℝ} {G : H → H} (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F G) (x y : H) :
    1 / (2 * (1 - μ / L)) *
      (1 / L * ‖G x - G y‖ ^ 2 + μ * ‖x - y‖ ^ 2 -
        2 * μ / L * ⟪G y - G x, y - x⟫) ≤
      F x - F y - ⟪G y, x - y⟫ := by
  have hinterp := isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad
    hμL hconv hsmooth (fun b : Bool ↦ if b then x else y)
  simpa using (isSmoothStronglyConvexInterpolable_iff_cocoercive hμ hμL).mp hinterp true false

/-- Restricting any `μ`-strongly convex, `L`-smooth function (`μ < L`) on a real inner product
space to an indexed family of points `x : I → H` yields a `(μ, L)`-smooth strongly convex
interpolable family. -/
theorem isSmoothStronglyConvexInterpolable_of_smooth_strongConvex {μ L : ℝ}
    (hμL : μ < L) {F : H → ℝ} {G : H → H} (hconv : StrongConvexOn univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F G) (x : I → H) :
    IsSmoothStronglyConvexInterpolable μ L x (fun i ↦ G (x i)) (fun i ↦ F (x i)) :=
  isSmoothStronglyConvexInterpolable_of_strongConvexOn_hasLipschitzGrad hμL hconv hsmooth x

/-- Symmetrized co-coercive gradient inequality for any `(μ, L)`-interpolable family (`0 ≤ μ < L`):
`1 / (L + μ) * ‖g i - g j‖ ^ 2 + μ * L / (L + μ) * ‖x i - x j‖ ^ 2 ≤ ⟪g i - g j, x i - x j⟫`. -/
theorem IsSmoothStronglyConvexInterpolable.inner_grad_sub_ge {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {x g : I → H} {f : I → ℝ} (h : IsSmoothStronglyConvexInterpolable μ L x g f) (i j : I) :
    1 / (L + μ) * ‖g i - g j‖ ^ 2 + μ * L / (L + μ) * ‖x i - x j‖ ^ 2 ≤
      ⟪g i - g j, x i - x j⟫ := by
  have hL : 0 < L := lt_of_le_of_lt hμ hμL
  have hM : 0 < L - μ := sub_pos.mpr hμL
  have hLp : 0 < L + μ := by linarith
  have hc := (isSmoothStronglyConvexInterpolable_iff_cocoercive hμ hμL).mp h
  have hij := hc i j
  have hji := hc j i
  rw [norm_sub_rev (g j) (g i), norm_sub_rev (x j) (x i),
    show ⟪g i - g j, x i - x j⟫ = ⟪g j - g i, x j - x i⟫ by
      rw [show g j - g i = -(g i - g j) by abel, show x j - x i = -(x i - x j) by abel,
        inner_neg_left, inner_neg_right, neg_neg]] at hji
  have hsum : (f i - f j - ⟪g j, x i - x j⟫) + (f j - f i - ⟪g i, x j - x i⟫) =
      ⟪g j - g i, x j - x i⟫ := by
    rw [show x i - x j = -(x j - x i) by abel, inner_neg_right, inner_sub_left]; ring
  have hadd := (add_le_add hij hji).trans_eq hsum
  have h1 : 1 - μ / L = (L - μ) / L := by field_simp [hL.ne']
  rw [h1] at hadd
  have hmul := mul_le_mul_of_nonneg_left hadd hM.le
  have hlhs : (L - μ) * (1 / (2 * ((L - μ) / L)) *
      (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
        2 * μ / L * ⟪g j - g i, x j - x i⟫) +
      1 / (2 * ((L - μ) / L)) *
      (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
        2 * μ / L * ⟪g j - g i, x j - x i⟫)) =
      ‖g i - g j‖ ^ 2 + μ * L * ‖x i - x j‖ ^ 2 - 2 * μ * ⟪g j - g i, x j - x i⟫ := by
    field_simp [hL.ne', hM.ne']; ring
  rw [hlhs] at hmul
  have hlin : ‖g i - g j‖ ^ 2 + μ * L * ‖x i - x j‖ ^ 2 ≤
      (L + μ) * ⟪g i - g j, x i - x j⟫ := by
    rw [show ⟪g i - g j, x i - x j⟫ = ⟪g j - g i, x j - x i⟫ by
      rw [show g j - g i = -(g i - g j) by abel, show x j - x i = -(x i - x j) by abel,
        inner_neg_left, inner_neg_right, neg_neg]]
    linarith
  have hlhs_div : 1 / (L + μ) * ‖g i - g j‖ ^ 2 + μ * L / (L + μ) * ‖x i - x j‖ ^ 2 =
      (‖g i - g j‖ ^ 2 + μ * L * ‖x i - x j‖ ^ 2) / (L + μ) := by
    field_simp [hLp.ne']
  rw [hlhs_div, div_le_iff₀ hLp]
  linarith

end InnerProductReduction

/-! ### Minimal Smooth Convex Interpolating Envelope and Hilbert Sufficiency -/

section HilbertInterpolation

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Piecewise-affine extended-real base potential
`Φ(z) = ⨆ i : I, ((h i - 1 / (2 * M) * ‖u i‖ ^ 2 + ⟪u i, z - (x i - M⁻¹ • u i)⟫ : ℝ) : EReal)`
underlying the minimal `M`-smooth convex interpolating envelope. -/
def smoothConvexBasePotential (M : ℝ) (x u : I → H) (h : I → ℝ) (z : H) : EReal :=
  ⨆ i : I, (((h i - 1 / (2 * M) * ‖u i‖ ^ 2) + ⟪u i, z - (x i - M⁻¹ • u i)⟫ : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.Optimization.smoothConvexBasePotential`. -/
theorem smoothConvexBasePotential_def (M : ℝ) (x u : I → H) (h : I → ℝ) :
    smoothConvexBasePotential M x u h = fun z ↦
      ⨆ i : I, (((h i - 1 / (2 * M) * ‖u i‖ ^ 2) +
        ⟪u i, z - (x i - M⁻¹ • u i)⟫ : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.smoothConvexBasePotential`. -/
@[grind =]
theorem smoothConvexBasePotential_apply (M : ℝ) (x u : I → H) (h : I → ℝ) (z : H) :
    smoothConvexBasePotential M x u h z =
      ⨆ i : I, (((h i - 1 / (2 * M) * ‖u i‖ ^ 2) +
        ⟪u i, z - (x i - M⁻¹ • u i)⟫ : ℝ) : EReal) := by
  rfl

/-- Minimal `M`-smooth convex interpolating envelope `e_{M⁻¹} Φ` constructed via Moreau–Yosida
regularization of `smoothConvexBasePotential M x u h` at parameter `Real.toNNReal M⁻¹`. -/
def smoothConvexInterpEnvelope (M : ℝ) (x u : I → H) (h : I → ℝ) (y : H) : ℝ :=
  TauCeti.moreauEnvelope (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) y

/-- Definitional unfolding of `PaperLib.Optimization.smoothConvexInterpEnvelope`. -/
theorem smoothConvexInterpEnvelope_def (M : ℝ) (x u : I → H) (h : I → ℝ) :
    smoothConvexInterpEnvelope M x u h =
      TauCeti.moreauEnvelope (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.smoothConvexInterpEnvelope`. -/
@[grind =]
theorem smoothConvexInterpEnvelope_apply (M : ℝ) (x u : I → H) (h : I → ℝ) (y : H) :
    smoothConvexInterpEnvelope M x u h y =
      TauCeti.moreauEnvelope (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) y := by
  rfl

/-- Riesz gradient `y ↦ M • (y - prox_{M⁻¹ Φ}(y))` of `smoothConvexInterpEnvelope M x u h`. -/
def smoothConvexInterpGrad (M : ℝ) (x u : I → H) (h : I → ℝ) (y : H) : H :=
  M • (y - TauCeti.proximalMap (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) y)

/-- Definitional unfolding of `PaperLib.Optimization.smoothConvexInterpGrad`. -/
theorem smoothConvexInterpGrad_def (M : ℝ) (x u : I → H) (h : I → ℝ) :
    smoothConvexInterpGrad M x u h = fun y ↦
      M • (y - TauCeti.proximalMap (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) y) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.smoothConvexInterpGrad`. -/
@[grind =]
theorem smoothConvexInterpGrad_apply (M : ℝ) (x u : I → H) (h : I → ℝ) (y : H) :
    smoothConvexInterpGrad M x u h y =
      M • (y - TauCeti.proximalMap (smoothConvexBasePotential M x u h) (Real.toNNReal M⁻¹) y) := by
  rfl

section Complete

variable [CompleteSpace H]

/-- Explicit Moreau–Yosida construction of a convex, `M`-smooth interpolating function (`0 < M`,
`Nonempty I`) for any `(0, M)`-smooth convex interpolable family on a real Hilbert space `H`. -/
theorem exists_smooth_convex_interpolant_of_zero [Nonempty I] {M : ℝ} (hM : 0 < M)
    {x u : I → H} {h : I → ℝ} (hinterp : IsSmoothStronglyConvexInterpolable 0 M x u h) :
    ConvexOn ℝ univ (smoothConvexInterpEnvelope M x u h) ∧
      TauCeti.HasLipschitzGrad M (smoothConvexInterpEnvelope M x u h)
        (smoothConvexInterpGrad M x u h) ∧
      (∀ i : I, smoothConvexInterpEnvelope M x u h (x i) = h i) ∧
      (∀ i : I, smoothConvexInterpGrad M x u h (x i) = u i) := by
  have hzero := isSmoothConvexInterpolable_iff.mp
    ((isSmoothStronglyConvexInterpolable_zero_iff M x u h).mp hinterp)
  let Φ : H → EReal := smoothConvexBasePotential M x u h
  let zAnc : I → H := fun i ↦ x i - M⁻¹ • u i
  let cAnc : I → ℝ := fun i ↦ h i - 1 / (2 * M) * ‖u i‖ ^ 2
  have hΦ_eq : ∀ z : H, Φ z = ⨆ i : I, ((cAnc i + ⟪u i, z - zAnc i⟫ : ℝ) : EReal) :=
    fun _ ↦ rfl
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hΦ_ne_bot : ∀ z : H, Φ z ≠ ⊥ := fun z ↦ by
    refine ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (cAnc i₀ + ⟪u i₀, z - zAnc i₀⟫)) ?_)
    rw [hΦ_eq z]
    exact le_iSup (fun i : I ↦ ((cAnc i + ⟪u i, z - zAnc i⟫ : ℝ) : EReal)) i₀
  have hΦ_anc : ∀ j : I, Φ (zAnc j) = (cAnc j : EReal) := fun j ↦ by
    rw [hΦ_eq]
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [EReal.coe_le_coe_iff]
      have hij := hzero j i
      have hdiff : zAnc j - zAnc i = (x j - x i) - M⁻¹ • (u j - u i) := by
        dsimp only [zAnc]; module
      have hid : cAnc j - (cAnc i + ⟪u i, zAnc j - zAnc i⟫) =
          (h j - h i - ⟪u i, x j - x i⟫) - 1 / (2 * M) * ‖u j - u i‖ ^ 2 := by
        have hui : ⟪u i, u j - u i⟫ = ⟪u j, u i⟫ - ‖u i‖ ^ 2 := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (u i) (u j)]
        dsimp only [cAnc]
        rw [hdiff, inner_sub_right, real_inner_smul_right, hui, norm_sub_sq_real (u j) (u i)]
        field_simp [hM.ne']; ring
      linarith
    · simpa [zAnc] using le_iSup (fun i : I ↦ ((cAnc i + ⟪u i, zAnc j - zAnc i⟫ : ℝ) : EReal)) j
  have hΦ_prop : TauCeti.IsProper Φ := TauCeti.isProper_iff.mpr
    ⟨hΦ_ne_bot, zAnc i₀, by rw [hΦ_anc i₀]; exact EReal.coe_ne_top _⟩
  have hΦ_lsc : LowerSemicontinuous Φ := by
    refine lowerSemicontinuous_iSup fun i ↦ Continuous.lowerSemicontinuous ?_
    exact continuous_coe_real_ereal.comp
      (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
  have hΦ_conv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)} := by
    have hset : {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)} =
        ⋂ i : I, {p : H × ℝ | cAnc i + ⟪u i, p.1 - zAnc i⟫ ≤ p.2} := by
      ext ⟨z, r⟩
      simp only [mem_ofPred_eq, hΦ_eq, iSup_le_iff, mem_iInter, EReal.coe_le_coe_iff]
    rw [hset]
    refine convex_iInter fun i ↦ ?_
    intro ⟨z₁, r₁⟩ h₁ ⟨z₂, r₂⟩ h₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hcomb : a • z₁ + b • z₂ - zAnc i = a • (z₁ - zAnc i) + b • (z₂ - zAnc i) := by
      calc a • z₁ + b • z₂ - zAnc i = a • z₁ + b • z₂ - (a + b) • zAnc i := by rw [hab, one_smul]
        _ = a • (z₁ - zAnc i) + b • (z₂ - zAnc i) := by module
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have ha₁ := mul_le_mul_of_nonneg_left h₁ ha
    have hb₂ := mul_le_mul_of_nonneg_left h₂ hb
    have hcab : a * cAnc i + b * cAnc i = cAnc i := by rw [← add_mul, hab, one_mul]
    linarith
  let τ : ℝ≥0 := Real.toNNReal M⁻¹
  have hτ_coe : (τ : ℝ) = M⁻¹ := Real.coe_toNNReal M⁻¹ (inv_nonneg.mpr hM.le)
  have hτ_pos : 0 < τ := NNReal.coe_pos.mp (hτ_coe ▸ inv_pos.mpr hM)
  have hτ_inv : (τ : ℝ)⁻¹ = M := by rw [hτ_coe, inv_inv]
  have hgrad_eq : ∀ y : H, smoothConvexInterpGrad M x u h y =
      (τ : ℝ)⁻¹ • (y - TauCeti.proximalMap Φ τ y) := fun y ↦ by
    simp only [smoothConvexInterpGrad_apply, Φ, τ, hτ_inv]
  have hF_conv : ConvexOn ℝ univ (smoothConvexInterpEnvelope M x u h) :=
    TauCeti.convexOn_moreauEnvelope hΦ_prop hΦ_conv hΦ_lsc hτ_pos
  have hF_smooth : TauCeti.HasLipschitzGrad M (smoothConvexInterpEnvelope M x u h)
      (smoothConvexInterpGrad M x u h) := by
    refine ⟨hM.le, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · rw [smoothConvexInterpEnvelope_def, hgrad_eq y]
      exact (TauCeti.hasGradientAt_moreauEnvelope hΦ_prop hΦ_conv hΦ_lsc hτ_pos y).hasFDerivAt
    · rw [hgrad_eq y₁, hgrad_eq y₂]
      have hlip :=
        (TauCeti.lipschitzWith_smul_sub_proximalMap hΦ_prop hΦ_conv hΦ_lsc hτ_pos).dist_le_mul y₁ y₂
      simpa only [dist_eq_norm, NNReal.coe_inv, hτ_inv] using hlip
  have hprox_at : ∀ j : I, TauCeti.proximalMap Φ τ (x j) = zAnc j := fun j ↦ by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ_prop hΦ_conv hΦ_lsc hτ_pos,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦ_prop hΦ_conv hτ_pos]
    have hstep_eq : (τ : ℝ)⁻¹ • (x j - zAnc j) = u j := by
      rw [hτ_inv]; dsimp only [zAnc]
      rw [sub_sub_cancel, smul_inv_smul₀ hM.ne']
    rw [hstep_eq, TauCeti.mem_subdifferential_iff]
    refine ⟨hΦ_ne_bot (zAnc j), by rw [hΦ_anc j]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [hΦ_anc j, innerₗ_apply_apply, real_inner_comm (u j) (z - zAnc j), ← EReal.coe_add, hΦ_eq z]
    exact le_iSup (fun i : I ↦ ((cAnc i + ⟪u i, z - zAnc i⟫ : ℝ) : EReal)) j
  refine ⟨hF_conv, hF_smooth, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [smoothConvexInterpEnvelope_apply,
      TauCeti.moreauEnvelope_eq_toReal_add_div hΦ_prop hΦ_conv hΦ_lsc hτ_pos (x j),
      hprox_at j, hΦ_anc j, EReal.toReal_coe, hτ_coe]
    have hsub_z : x j - zAnc j = M⁻¹ • u j := by dsimp only [zAnc]; abel
    rw [hsub_z, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), mul_pow]
    dsimp only [cAnc]; field_simp [hM.ne']; ring
  · rw [smoothConvexInterpGrad_apply]
    change M • (x j - TauCeti.proximalMap Φ τ (x j)) = u j
    rw [hprox_at j]; dsimp only [zAnc]
    rw [sub_sub_cancel, smul_inv_smul₀ hM.ne']

/-- Sufficiency half of the Taylor–Hendrickx–Glineur theorem: every `(μ, L)`-smooth strongly convex
interpolable family (`0 ≤ μ < L`) on a real Hilbert space `H` (over any, possibly empty or infinite,
index type `I`) admits an interpolating `μ`-strongly convex, `L`-smooth function. -/
theorem exists_smooth_strongly_convex_interpolant_of_interpolable {μ L : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ < L) {x g : I → H} {f : I → ℝ}
    (hinterp : IsSmoothStronglyConvexInterpolable μ L x g f) :
    ∃ (F : H → ℝ) (G : H → H),
      StrongConvexOn univ μ F ∧ TauCeti.HasLipschitzGrad L F G ∧
      (∀ i : I, F (x i) = f i) ∧ (∀ i : I, G (x i) = g i) := by
  by_cases hI : Nonempty I
  · have hM : 0 < L - μ := sub_pos.mpr hμL
    have htil := isSmoothStronglyConvexInterpolable_iff_tilted.mp hinterp
    obtain ⟨hF_conv, hF_smooth, hF_val, hG_val⟩ :=
      @exists_smooth_convex_interpolant_of_zero I H _ _ _ hI (L - μ) hM _ _ _ htil
    obtain ⟨hSC, hLG⟩ := strongConvexOn_and_hasLipschitzGrad_add_quad hμ hμL hF_conv hF_smooth
    refine ⟨fun y ↦ smoothConvexInterpEnvelope (L - μ) x (fun i ↦ g i - μ • x i)
        (fun i ↦ f i - μ / 2 * ‖x i‖ ^ 2) y + μ / 2 * ‖y‖ ^ 2,
      fun y ↦ smoothConvexInterpGrad (L - μ) x (fun i ↦ g i - μ • x i)
        (fun i ↦ f i - μ / 2 * ‖x i‖ ^ 2) y + μ • y,
      hSC, hLG, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only; rw [hF_val i]; ring
    · dsimp only; rw [hG_val i]; abel
  · refine ⟨fun y ↦ μ / 2 * ‖y‖ ^ 2, fun y ↦ μ • y, ?_, ?_,
      fun i ↦ False.elim (hI ⟨i⟩), fun i ↦ False.elim (hI ⟨i⟩)⟩
    · rw [strongConvexOn_iff_convex]
      convert convexOn_const (0 : ℝ) convex_univ using 1
      ext y; ring
    · refine ⟨by linarith, fun y ↦ hasFDerivAt_half_mul_norm_sq μ y, fun y₁ y₂ ↦ ?_⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ]
      exact mul_le_mul_of_nonneg_right hμL.le (norm_nonneg _)

/-- **Taylor–Hendrickx–Glineur Smooth Strongly Convex Interpolation Theorem**: on a real Hilbert
space `H`, for `0 ≤ μ < L` and any index type `I`, a family `{(x i, g i, f i)}_{i ∈ I}` is
interpolated by a `μ`-strongly convex, `L`-smooth function on `H` if and only if it satisfies
`IsSmoothStronglyConvexInterpolable μ L x g f`. -/
theorem exists_smooth_strongly_convex_interpolant_iff {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L)
    {x g : I → H} {f : I → ℝ} :
    (∃ (F : H → ℝ) (G : H → H),
      StrongConvexOn univ μ F ∧ TauCeti.HasLipschitzGrad L F G ∧
      (∀ i : I, F (x i) = f i) ∧ (∀ i : I, G (x i) = g i)) ↔
      IsSmoothStronglyConvexInterpolable μ L x g f := by
  refine ⟨?_, exists_smooth_strongly_convex_interpolant_of_interpolable hμ hμL⟩
  rintro ⟨F, G, hconv, hsmooth, hF, hG⟩
  have hnec := isSmoothStronglyConvexInterpolable_of_smooth_strongConvex hμL hconv hsmooth x
  simpa only [hF, hG] using hnec

end Complete

end HilbertInterpolation

/-! ### Convex Conjugate Smoothness Interpolation Duality -/

section ConjugateDuality

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Convex conjugate interpolation duality** (`0 < μ < L`): `{(x i, g i, f i)}_{i ∈ I}` is
`(μ, L)`-smooth strongly convex interpolable if and only if the dual family
`{(g i, x i, ⟪g i, x i⟫ - f i)}_{i ∈ I}` is `(L⁻¹, μ⁻¹)`-smooth strongly convex interpolable. -/
theorem isSmoothStronglyConvexInterpolable_dual_iff {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    {x g : I → H} {f : I → ℝ} :
    IsSmoothStronglyConvexInterpolable μ L x g f ↔
      IsSmoothStronglyConvexInterpolable L⁻¹ μ⁻¹ g x (fun i ↦ ⟪g i, x i⟫ - f i) := by
  have hL : 0 < L := lt_trans hμ hμL
  have hM : 0 < L - μ := sub_pos.mpr hμL
  have hinv_lt : L⁻¹ < μ⁻¹ := inv_strictAnti₀ hμ hμL
  rw [isSmoothStronglyConvexInterpolable_iff_cocoercive hμ.le hμL,
    isSmoothStronglyConvexInterpolable_iff_cocoercive (inv_nonneg.mpr hL.le) hinv_lt]
  refine ⟨fun h j i ↦ ?_, fun h i j ↦ ?_⟩
  · have hij := h i j
    have hrhs : (⟪g j, x j⟫ - f j) - (⟪g i, x i⟫ - f i) - ⟪x i, g j - g i⟫ =
        f i - f j - ⟪g j, x i - x j⟫ := by
      rw [inner_sub_right, inner_sub_right, real_inner_comm (x i) (g j),
        real_inner_comm (x i) (g i)]; ring
    have hlhs : 1 / (2 * (1 - L⁻¹ / μ⁻¹)) *
        (1 / μ⁻¹ * ‖x j - x i‖ ^ 2 + L⁻¹ * ‖g j - g i‖ ^ 2 -
          2 * L⁻¹ / μ⁻¹ * ⟪x i - x j, g i - g j⟫) =
        1 / (2 * (1 - μ / L)) *
          (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
            2 * μ / L * ⟪g j - g i, x j - x i⟫) := by
      rw [norm_sub_rev (x j) (x i), norm_sub_rev (g j) (g i),
        show ⟪x i - x j, g i - g j⟫ = ⟪g j - g i, x j - x i⟫ by
          rw [real_inner_comm, show g j - g i = -(g i - g j) by abel,
            show x j - x i = -(x i - x j) by abel, inner_neg_left, inner_neg_right, neg_neg]]
      have h1 : 1 - L⁻¹ / μ⁻¹ = (L - μ) / L := by field_simp [hμ.ne', hL.ne']
      have h2 : 1 - μ / L = (L - μ) / L := by field_simp [hL.ne']
      rw [h1, h2]
      field_simp [hμ.ne', hL.ne', hM.ne']; ring
    rw [hrhs, hlhs]; exact hij
  · have hji := h j i
    have hrhs : (⟪g j, x j⟫ - f j) - (⟪g i, x i⟫ - f i) - ⟪x i, g j - g i⟫ =
        f i - f j - ⟪g j, x i - x j⟫ := by
      rw [inner_sub_right, inner_sub_right, real_inner_comm (x i) (g j),
        real_inner_comm (x i) (g i)]; ring
    have hlhs : 1 / (2 * (1 - L⁻¹ / μ⁻¹)) *
        (1 / μ⁻¹ * ‖x j - x i‖ ^ 2 + L⁻¹ * ‖g j - g i‖ ^ 2 -
          2 * L⁻¹ / μ⁻¹ * ⟪x i - x j, g i - g j⟫) =
        1 / (2 * (1 - μ / L)) *
          (1 / L * ‖g i - g j‖ ^ 2 + μ * ‖x i - x j‖ ^ 2 -
            2 * μ / L * ⟪g j - g i, x j - x i⟫) := by
      rw [norm_sub_rev (x j) (x i), norm_sub_rev (g j) (g i),
        show ⟪x i - x j, g i - g j⟫ = ⟪g j - g i, x j - x i⟫ by
          rw [real_inner_comm, show g j - g i = -(g i - g j) by abel,
            show x j - x i = -(x i - x j) by abel, inner_neg_left, inner_neg_right, neg_neg]]
      have h1 : 1 - L⁻¹ / μ⁻¹ = (L - μ) / L := by field_simp [hμ.ne', hL.ne']
      have h2 : 1 - μ / L = (L - μ) / L := by field_simp [hL.ne']
      rw [h1, h2]
      field_simp [hμ.ne', hL.ne', hM.ne']; ring
    rwa [hrhs, hlhs] at hji

end ConjugateDuality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- Nontrivial positive witness on any nontrivial real inner product space: for `0 ≤ μ < L`, there
exists a two-point family on `Fin 2` with distinct points and distinct gradients satisfying
`IsSmoothStronglyConvexInterpolable μ L x g f`. -/
theorem exists_nontrivial_smoothStronglyConvexInterpolable {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ (x g : Fin 2 → H) (f : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧ g 0 ≠ g 1 ∧ IsSmoothStronglyConvexInterpolable μ L x g f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let c : ℝ := (μ + L) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let F : H → ℝ := fun z ↦ c / 2 * ‖z‖ ^ 2
  let G : H → H := fun z ↦ c • z
  have hF_sc : StrongConvexOn univ μ F := by
    rw [strongConvexOn_iff_convex]
    have hdiff_nn : 0 ≤ (c - μ) / 2 := by dsimp only [c]; linarith
    have heq : (fun z : H ↦ F z - μ / 2 * ‖z‖ ^ 2) = fun z : H ↦ ((c - μ) / 2) • ‖z‖ ^ 2 := by
      ext z; dsimp only [F, smul_eq_mul]; ring
    rw [heq]
    exact convexOn_norm_sq.smul hdiff_nn
  have hF_lip : TauCeti.HasLipschitzGrad L F G := by
    refine ⟨by linarith, fun z ↦ hasFDerivAt_half_mul_norm_sq c z, fun y₁ y₂ ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (norm_nonneg _)
  let x : Fin 2 → H := fun i ↦ if i = 0 then 0 else v
  refine ⟨x, fun i ↦ G (x i), fun i ↦ F (x i), ?_, ?_,
    isSmoothStronglyConvexInterpolable_of_smooth_strongConvex hμL hF_sc hF_lip x⟩
  · simp [x, hv.symm]
  · simp only [x, G, ↓reduceIte, smul_zero, Fin.one_eq_zero_iff, ne_eq]
    exact fun h0 ↦ hv ((smul_eq_zero.mp h0.symm).resolve_left hc_pos.ne')

/-- Negative sharpness witness refuting naive supporting-hyperplane plus quadratic-upper-bound
conditions: on any nontrivial real inner product space, there exists a two-point family on `Fin 2`
obeying `f j + ⟪g j, x i - x j⟫ ≤ f i ≤ f j + ⟪g j, x i - x j⟫ + (1 / 2) * ‖x i - x j‖ ^ 2` for
every `(i, j)`, yet failing `IsSmoothStronglyConvexInterpolable 0 1 x g f` (and admitting no convex
`1`-smooth interpolant). -/
theorem exists_naive_bounds_not_smoothStronglyConvexInterpolable :
    ∃ (x g : Fin 2 → H) (f : Fin 2 → ℝ),
      (∀ i j : Fin 2, f j + ⟪g j, x i - x j⟫ ≤ f i ∧
        f i ≤ f j + ⟪g j, x i - x j⟫ + 1 / 2 * ‖x i - x j‖ ^ 2) ∧
      ¬ IsSmoothStronglyConvexInterpolable 0 1 x g f ∧
      ¬ ∃ (F : H → ℝ) (G : H → H), ConvexOn ℝ univ F ∧ TauCeti.HasLipschitzGrad 1 F G ∧
          (∀ i : Fin 2, F (x i) = f i) ∧ (∀ i : Fin 2, G (x i) = g i) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let x : Fin 2 → H := fun i ↦ if i = 0 then 0 else v
  let g : Fin 2 → H := fun i ↦ if i = 0 then 0 else (3 / 4 : ℝ) • v
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 4 * ‖v‖ ^ 2
  have hnot : ¬ IsSmoothStronglyConvexInterpolable 0 1 x g f := by
    rw [isSmoothStronglyConvexInterpolable_zero_iff, isSmoothConvexInterpolable_iff]
    intro hall
    have h10 := hall 1 0
    have hx1 : x 1 = v := rfl
    have hx0 : x 0 = 0 := rfl
    have hg1 : g 1 = (3 / 4 : ℝ) • v := rfl
    have hg0 : g 0 = 0 := rfl
    have hf1 : f 1 = 1 / 4 * ‖v‖ ^ 2 := rfl
    have hf0 : f 0 = 0 := rfl
    rw [hx1, hx0, hg1, hg0, hf1, hf0, sub_zero, sub_zero, inner_zero_left, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h10
    norm_num at h10
    linarith
  refine ⟨x, g, f, fun i j ↦ ?_, hnot, ?_⟩
  · fin_cases i <;> fin_cases j
    · simp [x, g, f]
    · change f 1 + ⟪g 1, x 0 - x 1⟫ ≤ f 0 ∧
          f 0 ≤ f 1 + ⟪g 1, x 0 - x 1⟫ + 1 / 2 * ‖x 0 - x 1‖ ^ 2
      have hval : f 1 + ⟪g 1, x 0 - x 1⟫ = -(1 / 2 * ‖v‖ ^ 2) := by
        change 1 / 4 * ‖v‖ ^ 2 + ⟪(3 / 4 : ℝ) • v, 0 - v⟫ = -(1 / 2 * ‖v‖ ^ 2)
        rw [zero_sub, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      have hn : ‖x 0 - x 1‖ ^ 2 = ‖v‖ ^ 2 := by change ‖0 - v‖ ^ 2 = ‖v‖ ^ 2; simp
      have hf0 : f 0 = 0 := rfl
      rw [hval, hn, hf0]
      exact ⟨by linarith, by linarith⟩
    · change f 0 + ⟪g 0, x 1 - x 0⟫ ≤ f 1 ∧
          f 1 ≤ f 0 + ⟪g 0, x 1 - x 0⟫ + 1 / 2 * ‖x 1 - x 0‖ ^ 2
      have hval : f 0 + ⟪g 0, x 1 - x 0⟫ = 0 := by
        change 0 + ⟪(0 : H), v - 0⟫ = 0; simp
      have hn : ‖x 1 - x 0‖ ^ 2 = ‖v‖ ^ 2 := by change ‖v - 0‖ ^ 2 = ‖v‖ ^ 2; simp
      have hf1 : f 1 = 1 / 4 * ‖v‖ ^ 2 := rfl
      rw [hval, hn, hf1]
      exact ⟨by linarith, by linarith⟩
    · simp [x, g, f]
  · rintro ⟨F, G, hF_conv, hF_smooth, hF_val, hG_val⟩
    have hsc : StrongConvexOn univ 0 F := strongConvexOn_zero.mpr hF_conv
    have hinterp := isSmoothStronglyConvexInterpolable_of_smooth_strongConvex zero_lt_one
      hsc hF_smooth x
    exact hnot (by simpa only [hF_val, hG_val] using hinterp)

end Witnesses

end PaperLib.Optimization

end
