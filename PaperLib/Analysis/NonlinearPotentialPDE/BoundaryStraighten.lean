module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannChart

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity

/-!
# Boundary Straightening, Even Reflection, and Half-Space Regularity Bridge

This module provides the boundary chart infrastructure for proving Tolksdorf--Lieberman
`C^{1,α}` and non-critical `C^2` regularity up to the smooth boundary `∂M` of a compact Riemannian
`(n + 1)`-manifold with boundary modeled on `𝓡∂ (n + 1)`:

1. **Half-space reflection & 2-term Hestenes `C^{1,1}` extension** (`reflectHalfSpaceCLM`,
   `foldHalfSpace`, `exists_contDiffOn_one_lip_fderiv_ext_halfSpace`): reflection across
   `{z 0 = 0}` and `C^{1,1}` extension of `C^2` half-space fields to full balls.
2. **Boundary straightening diffeomorphism** (`exists_boundary_straightening`): at every boundary
   point `p₀ ∈ ∂M`, constructs a local `C^3` diffeomorphism `H` preserving `{z 0 = 0}` and
   `{0 ≤ z 0}` that makes the coordinate normal orthogonal to `∂M`, together with the straightened
   and reflected metric/density definitions (`straightenedDensity`, `straightenedMetricOp`,
   `reflectedDensity`, `reflectedMetricOp`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Half-Space Reflection and 2-Term `C^{1,1}` Hestenes Extension -/

section HalfSpaceExtension

variable {n : ℕ}

/-- Linear reflection across the hyperplane `{z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 = 0}`,
reversing the `0`-th coordinate and fixing all tangential coordinates. -/
def reflectHalfSpaceCLM :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
    (2 : ℝ) • ((EuclideanSpace.proj (0 : Fin (n + 1))).smulRight
      (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))

@[simp]
theorem reflectHalfSpaceCLM_apply_zero (z : EuclideanSpace ℝ (Fin (n + 1))) :
    reflectHalfSpaceCLM z 0 = -z 0 := by
  simp [reflectHalfSpaceCLM]; ring

@[simp]
theorem reflectHalfSpaceCLM_apply_of_ne (z : EuclideanSpace ℝ (Fin (n + 1)))
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    reflectHalfSpaceCLM z i = z i := by
  simp [reflectHalfSpaceCLM, hi]

@[simp]
theorem reflectHalfSpaceCLM_involutive (z : EuclideanSpace ℝ (Fin (n + 1))) :
    reflectHalfSpaceCLM (reflectHalfSpaceCLM z) = z := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

@[simp]
theorem reflectHalfSpaceCLM_comp_self :
    (reflectHalfSpaceCLM (n := n)).comp reflectHalfSpaceCLM =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  ext z; simp

theorem reflectHalfSpaceCLM_of_zero {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z 0 = 0) :
    reflectHalfSpaceCLM z = z := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [hz]
  · simp [hi]

theorem inner_reflectHalfSpaceCLM (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪reflectHalfSpaceCLM u, reflectHalfSpaceCLM v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

@[simp]
theorem norm_reflectHalfSpaceCLM (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖reflectHalfSpaceCLM z‖ = ‖z‖ := by
  have hsq : ‖reflectHalfSpaceCLM z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_reflectHalfSpaceCLM]
  nlinarith [norm_nonneg (reflectHalfSpaceCLM z), norm_nonneg z]

@[simp]
theorem isSymmetric_reflectHalfSpaceCLM :
    (reflectHalfSpaceCLM (n := n)).toLinearMap.IsSymmetric := fun u v ↦ by
  calc ⟪reflectHalfSpaceCLM u, v⟫_ℝ
      = ⟪reflectHalfSpaceCLM u, reflectHalfSpaceCLM (reflectHalfSpaceCLM v)⟫_ℝ := by simp
    _ = ⟪u, reflectHalfSpaceCLM v⟫_ℝ := inner_reflectHalfSpaceCLM u (reflectHalfSpaceCLM v)

theorem adjoint_reflectHalfSpaceCLM :
    (reflectHalfSpaceCLM (n := n)).adjoint = reflectHalfSpaceCLM := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (isSymmetric_reflectHalfSpaceCLM u v).symm

@[simp]
theorem norm_reflectHalfSpaceCLM_op :
    ‖(reflectHalfSpaceCLM (n := n))‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp) ?_
  have h := (reflectHalfSpaceCLM (n := n)).le_opNorm (EuclideanSpace.single (0 : Fin (n + 1)) 1)
  simpa using h

@[simp]
theorem abs_det_reflectHalfSpaceCLM :
    |LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap| = 1 := by
  have hsq : LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap *
      LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (reflectHalfSpaceCLM (n := n)).toLinearMap.comp
        (reflectHalfSpaceCLM (n := n)).toLinearMap = LinearMap.id := by
      ext z; simp
    rw [hcomp, LinearMap.det_id]
  have habs : |LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap| ^ 2 = 1 := by
    rw [sq_abs, sq, hsq]
  nlinarith [abs_nonneg (LinearMap.det (reflectHalfSpaceCLM (n := n)).toLinearMap)]

theorem reflectHalfSpaceCLM_mem_ball_iff {r : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    reflectHalfSpaceCLM z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ↔
      z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
  simp

theorem reflectHalfSpaceCLM_mem_closedBall_iff {r : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    reflectHalfSpaceCLM z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r ↔
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
  simp

/-- Even folding map sending `z` into the closed upper half-space `{w | 0 ≤ w 0}`. -/
def foldHalfSpace (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  if 0 ≤ z 0 then z else reflectHalfSpaceCLM z

@[simp]
theorem foldHalfSpace_of_nonneg {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : 0 ≤ z 0) :
    foldHalfSpace z = z :=
  ite_eq_left hz

@[simp]
theorem foldHalfSpace_of_neg {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z 0 < 0) :
    foldHalfSpace z = reflectHalfSpaceCLM z :=
  ite_eq_right hz.not_ge

@[simp]
theorem foldHalfSpace_apply_zero (z : EuclideanSpace ℝ (Fin (n + 1))) :
    foldHalfSpace z 0 = |z 0| := by
  by_cases hz : 0 ≤ z 0
  · rw [foldHalfSpace_of_nonneg hz, abs_of_nonneg hz]
  · push Not at hz; rw [foldHalfSpace_of_neg hz, reflectHalfSpaceCLM_apply_zero, abs_of_neg hz]

@[simp]
theorem foldHalfSpace_apply_of_ne (z : EuclideanSpace ℝ (Fin (n + 1)))
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    foldHalfSpace z i = z i := by
  by_cases hz : 0 ≤ z 0
  · rw [foldHalfSpace_of_nonneg hz]
  · push Not at hz; rw [foldHalfSpace_of_neg hz, reflectHalfSpaceCLM_apply_of_ne z hi]

@[simp]
theorem foldHalfSpace_reflectHalfSpaceCLM (z : EuclideanSpace ℝ (Fin (n + 1))) :
    foldHalfSpace (reflectHalfSpaceCLM z) = foldHalfSpace z := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

@[simp]
theorem norm_foldHalfSpace (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖foldHalfSpace z‖ = ‖z‖ := by
  by_cases hz : 0 ≤ z 0
  · rw [foldHalfSpace_of_nonneg hz]
  · push Not at hz; rw [foldHalfSpace_of_neg hz, norm_reflectHalfSpaceCLM]

theorem foldHalfSpace_add_tangential (z : EuclideanSpace ℝ (Fin (n + 1)))
    {k : Fin (n + 1)} (hk : k ≠ 0) (t : ℝ) :
    foldHalfSpace (z + t • EuclideanSpace.single k 1) =
      foldHalfSpace z + t • EuclideanSpace.single k 1 := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [hk.symm]
  · simp [hi]

theorem lipschitzWith_foldHalfSpace :
    LipschitzWith 1 (foldHalfSpace (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖foldHalfSpace x - foldHalfSpace y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    by_cases hi : i = 0
    · subst hi
      simp only [foldHalfSpace_apply_zero]
      nlinarith [abs_abs_sub_abs_le_abs_sub (x 0) (y 0), abs_nonneg (|x 0| - |y 0|),
        abs_nonneg (x 0 - y 0), sq_abs (|x 0| - |y 0|), sq_abs (x 0 - y 0)]
    · simp [hi]
  nlinarith [norm_nonneg (foldHalfSpace x - foldHalfSpace y), norm_nonneg (x - y)]

/-- The boundary hyperplane `{z | z 0 = 0}` has Lebesgue measure zero. -/
theorem volume_hyperplane_zero :
    volume {z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap
  have hS : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) = {z | z 0 = 0} := by
    ext z; simp [S]
  rw [← hS]
  refine MeasureTheory.Measure.addHaar_submodule volume S fun htop ↦ ?_
  have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
  have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 := hmem
  simp at h0

/-- Segment-crossing Lipschitz gluing across `{z 0 = 0}` on `ball 0 r`. -/
theorem norm_sub_le_of_piecewise_halfSpace {F : Type*} [NormedAddCommGroup F]
    {r K : ℝ} {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hpos : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, 0 ≤ x 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, 0 ≤ y 0 →
        ‖f x - f y‖ ≤ K * ‖x - y‖)
    (hneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, x 0 ≤ 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, y 0 ≤ 0 →
        ‖f x - f y‖ ≤ K * ‖x - y‖) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  have hcross : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, 0 ≤ x 0 →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r, y 0 ≤ 0 →
        ‖f x - f y‖ ≤ K * ‖x - y‖ := fun x hx hx0 y hy hy0 ↦ by
    by_cases hxy : x 0 = y 0
    · exact hpos x hx hx0 y hy (by linarith)
    · have hden : 0 < x 0 - y 0 := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hxy))
      let t : ℝ := x 0 / (x 0 - y 0)
      have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      let z : EuclideanSpace ℝ (Fin (n + 1)) := (1 - t) • x + t • y
      have hzB : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r :=
        (convex_ball 0 r) hx hy (sub_nonneg.mpr ht1) ht0 (by ring)
      have hz0 : z 0 = 0 := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hden.ne']; ring
      have hxz : x - z = t • (x - y) := by
        dsimp only [z]; module
      have hzy : z - y = (1 - t) • (x - y) := by
        dsimp only [z]; module
      have hsum : ‖x - z‖ + ‖z - y‖ = ‖x - y‖ := by
        rw [hxz, hzy, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
        ring
      calc ‖f x - f y‖
          = ‖(f x - f z) + (f z - f y)‖ := by abel_nf
        _ ≤ ‖f x - f z‖ + ‖f z - f y‖ := norm_add_le _ _
        _ ≤ K * ‖x - z‖ + K * ‖z - y‖ :=
            add_le_add (hpos x hx hx0 z hzB hz0.ge) (hneg z hzB hz0.le y hy hy0)
        _ = K * (‖x - z‖ + ‖z - y‖) := by ring
        _ = K * ‖x - y‖ := by rw [hsum]
  intro x hx y hy
  rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (y 0) with hy0 | hy0
  · exact hpos x hx hx0 y hy hy0
  · exact hcross x hx hx0 y hy hy0
  · rw [norm_sub_rev (f x) (f y), norm_sub_rev x y]; exact hcross y hy hy0 x hx hx0
  · exact hneg x hx hx0 y hy hy0

private lemma uniqueDiffOn_halfSpace_inter_ball (R₀ : ℝ) :
    UniqueDiffOn ℝ ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩ ball 0 R₀) := by
  have hH : UniqueDiffOn ℝ ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0}) := by
    rw [← range_euclideanHalfSpace (n + 1)]
    exact (𝓡∂ (n + 1)).uniqueDiffOn
  exact hH.inter isOpen_ball

/-- **2-term `C^{1,1}` Hestenes half-space extension**: any `C^2` map on the upper half-ball
`{0 ≤ z 0} ∩ ball 0 R₀` extends to a `C^1` map on `ball 0 r` (`2 * r < R₀`) with bounded
Lipschitz Fréchet derivative. -/
theorem exists_contDiffOn_one_lip_fderiv_ext_halfSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R₀ r : ℝ} (hr : 0 < r) (h2r : 2 * r < R₀)
    {h : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hh : ContDiffOn ℝ 2 h ({z | 0 ≤ z 0} ∩ ball 0 R₀)) :
    ∃ (hExt : EuclideanSpace ℝ (Fin (n + 1)) → F) (L : ℝ) (K : ℝ≥0),
      0 ≤ L ∧
      ContDiffOn ℝ 1 hExt (ball 0 r) ∧
      (∀ z ∈ ball 0 r, ‖fderiv ℝ hExt z‖ ≤ L) ∧
      LipschitzOnWith K (fderiv ℝ hExt) (ball 0 r) ∧
      EqOn hExt h (ball 0 r ∩ {z | 0 ≤ z 0}) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let H : Set E := {z | 0 ≤ z 0}
  let Hn : Set E := {z | z 0 ≤ 0}
  let U : Set E := H ∩ ball 0 R₀
  have hU_ud : UniqueDiffOn ℝ U := uniqueDiffOn_halfSpace_inter_ball R₀
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  let S₁ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    reflectHalfSpaceCLM
  let S₂ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      (3 : ℝ) • ((EuclideanSpace.proj (0 : Fin (n + 1))).smulRight e₀)
  have hS₂_zero : ∀ z : E, S₂ z 0 = -2 * z 0 := fun z ↦ by
    dsimp only [E] at z ⊢
    simp [S₂, e₀]
    ring
  have hS₂_ne : ∀ (z : E) {i : Fin (n + 1)}, i ≠ 0 → S₂ z i = z i := fun z {i} hi ↦ by
    dsimp only [E] at z ⊢
    simp [S₂, e₀, hi]
  have hS₂_norm : ∀ z : E, ‖S₂ z‖ ≤ 2 * ‖z‖ := fun z ↦ by
    have hsq : ‖S₂ z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      by_cases hi : i = 0
      · subst hi; rw [hS₂_zero]; ring_nf; exact le_rfl
      · rw [hS₂_ne z hi]; nlinarith [sq_nonneg (z i)]
    nlinarith [norm_nonneg (S₂ z), norm_nonneg z]
  have hS₂_op : ‖S₂‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) hS₂_norm
  have hS₁_mem : ∀ {z : E}, z ∈ ball (0 : E) (R₀ / 2) → z 0 ≤ 0 → S₁ z ∈ U := fun {z} hz hz0 ↦
    ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
     by rw [mem_ball_zero_iff, norm_reflectHalfSpaceCLM]; linarith [mem_ball_zero_iff.mp hz]⟩
  have hS₂_mem : ∀ {z : E}, z ∈ ball (0 : E) (R₀ / 2) → z 0 ≤ 0 → S₂ z ∈ U := fun {z} hz hz0 ↦
    ⟨by change 0 ≤ S₂ z 0; rw [hS₂_zero]; linarith,
     by rw [mem_ball_zero_iff]; linarith [hS₂_norm z, mem_ball_zero_iff.mp hz]⟩
  have hS_lin : (3 : ℝ) • S₁ - (2 : ℝ) • S₂ = ContinuousLinearMap.id ℝ E := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    dsimp only [E] at z ⊢
    ext i
    change 3 * (S₁ z i) - 2 * (S₂ z i) = z i
    by_cases hi : i = 0
    · subst hi; rw [show S₁ z 0 = -z 0 from reflectHalfSpaceCLM_apply_zero z, hS₂_zero]; ring
    · rw [show S₁ z i = z i from reflectHalfSpaceCLM_apply_of_ne z hi, hS₂_ne z hi]; ring
  have hS₁_fix : ∀ {z : E}, z 0 = 0 → S₁ z = z := fun hz ↦ reflectHalfSpaceCLM_of_zero hz
  have hS₂_fix : ∀ {z : E}, z 0 = 0 → S₂ z = z := fun {z} hz ↦ by
    ext i; by_cases hi : i = 0
    · subst hi; rw [hS₂_zero, hz]; ring
    · exact hS₂_ne z hi
  let hExt : E → F := fun z ↦ if 0 ≤ z 0 then h z else (3 : ℝ) • h (S₁ z) - (2 : ℝ) • h (S₂ z)
  let Df : E → (E →L[ℝ] F) := fun z ↦ fderivWithin ℝ h U z
  let D : E → (E →L[ℝ] F) := fun z ↦
    if 0 ≤ z 0 then Df z else (3 : ℝ) • ((Df (S₁ z)).comp S₁) - (2 : ℝ) • ((Df (S₂ z)).comp S₂)
  have hh_deriv : ∀ z ∈ U, HasFDerivWithinAt h (Df z) U z := fun z hz ↦
    ((hh.differentiableOn (by norm_num) z hz)).hasFDerivWithinAt
  have hD_match : ∀ {z : E}, z 0 = 0 →
      (3 : ℝ) • ((Df (S₁ z)).comp S₁) - (2 : ℝ) • ((Df (S₂ z)).comp S₂) = Df z := fun {z} hz ↦ by
    rw [hS₁_fix hz, hS₂_fix hz]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hlin := congrArg (fun L : E →L[ℝ] E ↦ L v) hS_lin
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] at hlin
    have hact := congrArg (Df z) hlin
    simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul] using hact
  have hExt_neg_eq : ∀ {z : E}, z 0 ≤ 0 →
      hExt z = (3 : ℝ) • h (S₁ z) - (2 : ℝ) • h (S₂ z) := fun {z} hz0 ↦ by
    rcases lt_or_eq_of_le hz0 with hlt | heq
    · exact ite_eq_right hlt.not_ge
    · rw [show hExt z = h z from ite_eq_left heq.symm.le, hS₁_fix heq, hS₂_fix heq]
      module
  have hfd : ∀ z ∈ ball (0 : E) (R₀ / 2), HasFDerivAt hExt (D z) z := fun z hz ↦ by
    have hball_nhds : ball (0 : E) (R₀ / 2) ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    rcases lt_trichotomy (z 0) 0 with hlt | heq | hgt
    · have hneg_nhds : {w : E | w 0 < 0} ∩ ball (0 : E) (R₀ / 2) ∈ 𝓝 z :=
        inter_mem ((isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
          continuous_const).mem_nhds hlt) hball_nhds
      have hopen : IsOpen ({w : E | 0 < w 0} ∩ ball (0 : E) R₀) :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).inter
          isOpen_ball
      have hS₁_nhds : S₁ ⁻¹' U ∈ 𝓝 z := by
        refine Filter.mem_of_superset (S₁.continuous.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds ⟨by change 0 < reflectHalfSpaceCLM z 0
                              rw [reflectHalfSpaceCLM_apply_zero]; linarith,
            by rw [mem_ball_zero_iff, norm_reflectHalfSpaceCLM]
               linarith [mem_ball_zero_iff.mp hz]⟩))
          fun w ⟨hw1, hw2⟩ ↦ ⟨(show (0 : ℝ) < S₁ w 0 from hw1).le, hw2⟩
      have hS₂_nhds : S₂ ⁻¹' U ∈ 𝓝 z := by
        refine Filter.mem_of_superset (S₂.continuous.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds ⟨by change 0 < S₂ z 0; rw [hS₂_zero]; linarith,
            by rw [mem_ball_zero_iff]; linarith [hS₂_norm z, mem_ball_zero_iff.mp hz]⟩))
          fun w ⟨hw1, hw2⟩ ↦ ⟨(show (0 : ℝ) < S₂ w 0 from hw1).le, hw2⟩
      have hd1 : HasFDerivAt (fun w ↦ h (S₁ w)) ((Df (S₁ z)).comp S₁) z :=
        ((hh_deriv (S₁ z) (hS₁_mem hz hlt.le)).comp z S₁.hasFDerivAt.hasFDerivWithinAt
          (mapsTo_preimage S₁ U)).hasFDerivAt hS₁_nhds
      have hd2 : HasFDerivAt (fun w ↦ h (S₂ w)) ((Df (S₂ z)).comp S₂) z :=
        ((hh_deriv (S₂ z) (hS₂_mem hz hlt.le)).comp z S₂.hasFDerivAt.hasFDerivWithinAt
          (mapsTo_preimage S₂ U)).hasFDerivAt hS₂_nhds
      have hsub := (hd1.const_smul (3 : ℝ)).sub (hd2.const_smul (2 : ℝ))
      rw [show D z = (3 : ℝ) • ((Df (S₁ z)).comp S₁) - (2 : ℝ) • ((Df (S₂ z)).comp S₂) from
        ite_eq_right hlt.not_ge]
      refine hsub.congr_of_eventuallyEq (Filter.mem_of_superset hneg_nhds fun w ⟨hwlt, _⟩ ↦ ?_)
      exact ite_eq_right hwlt.not_ge
    · have hzU : z ∈ U := ⟨heq.symm.le, ball_subset_ball (by linarith) hz⟩
      have hpos_d : HasFDerivWithinAt hExt (Df z) (H ∩ ball (0 : E) (R₀ / 2)) z :=
        ((hh_deriv z hzU).mono (inter_subset_inter_right H (ball_subset_ball (by linarith)))).congr
          (fun w hw ↦ ite_eq_left hw.1) (ite_eq_left heq.symm.le)
      have hd1 : HasFDerivWithinAt (fun w ↦ h (S₁ w)) ((Df (S₁ z)).comp S₁)
          (Hn ∩ ball (0 : E) (R₀ / 2)) z :=
        (hh_deriv (S₁ z) (hS₁_mem hz heq.le)).comp z S₁.hasFDerivAt.hasFDerivWithinAt
          fun w hw ↦ hS₁_mem hw.2 hw.1
      have hd2 : HasFDerivWithinAt (fun w ↦ h (S₂ w)) ((Df (S₂ z)).comp S₂)
          (Hn ∩ ball (0 : E) (R₀ / 2)) z :=
        (hh_deriv (S₂ z) (hS₂_mem hz heq.le)).comp z S₂.hasFDerivAt.hasFDerivWithinAt
          fun w hw ↦ hS₂_mem hw.2 hw.1
      have hneg_d : HasFDerivWithinAt hExt (Df z) (Hn ∩ ball (0 : E) (R₀ / 2)) z := by
        rw [← hD_match heq]
        exact ((hd1.const_smul (3 : ℝ)).sub (hd2.const_smul (2 : ℝ))).congr
          (fun w hw ↦ hExt_neg_eq hw.1) (hExt_neg_eq heq.le)
      have hunion : (H ∩ ball (0 : E) (R₀ / 2)) ∪ (Hn ∩ ball (0 : E) (R₀ / 2)) =
          ball (0 : E) (R₀ / 2) := by
        ext w; simp only [mem_union, mem_inter_iff, H, Hn, mem_ofPred_eq]
        exact ⟨fun hw ↦ hw.elim (·.2) (·.2), fun hw ↦ (le_total 0 (w 0)).imp (⟨·, hw⟩) (⟨·, hw⟩)⟩
      rw [show D z = Df z from ite_eq_left heq.symm.le]
      have hu := hpos_d.union hneg_d
      rw [hunion] at hu
      exact hu.hasFDerivAt hball_nhds
    · have hpos_nhds : {w : E | 0 < w 0} ∩ ball (0 : E) (R₀ / 2) ∈ 𝓝 z :=
        inter_mem ((isOpen_lt continuous_const
          (EuclideanSpace.proj (0 : Fin (n + 1))).continuous).mem_nhds hgt) hball_nhds
      have hU_nhds : U ∈ 𝓝 z := Filter.mem_of_superset hpos_nhds fun w ⟨hw1, hw2⟩ ↦
        ⟨(show (0 : ℝ) < w 0 from hw1).le, ball_subset_ball (by linarith) hw2⟩
      rw [show D z = Df z from ite_eq_left hgt.le]
      exact ((hh_deriv z (mem_of_mem_nhds hU_nhds)).hasFDerivAt hU_nhds).congr_of_eventuallyEq
        (Filter.mem_of_superset hpos_nhds fun w ⟨hw1, _⟩ ↦ ite_eq_left hw1.le)
  have hDf_cd1 : ContDiffOn ℝ 1 Df U := by
    have hh' := hh
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU_ud] at hh'
    exact hh'.2.2
  let Kset : Set E := H ∩ closedBall 0 (2 * r)
  have hK_sub : Kset ⊆ U :=
    inter_subset_inter_right H (closedBall_subset_ball h2r)
  have hK_comp : IsCompact Kset :=
    (isCompact_closedBall (0 : E) (2 * r)).inter_left
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  have hK_conv : Convex ℝ Kset := by
    refine Convex.inter ?_ (convex_closedBall 0 (2 * r))
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith [show 0 ≤ x 0 from hx, show 0 ≤ y 0 from hy]
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hDf_cd1.continuousOn.mono hK_sub)
  have hDf_bd : ∀ z ∈ Kset, ‖Df z‖ ≤ max M₁ 0 := fun z hz ↦ (hM₁ z hz).trans (le_max_left _ _)
  have hD2_cont : ContinuousOn (fderivWithin ℝ Df U) U := by
    have h1 := hDf_cd1
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU_ud] at h1
    exact h1.2.2.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hD2_cont.mono hK_sub)
  have hM₂0 : 0 ≤ max M₂ 0 := le_max_right _ _
  have hDf_lip : ∀ x ∈ Kset, ∀ y ∈ Kset, ‖Df x - Df y‖ ≤ max M₂ 0 * ‖x - y‖ := fun x hx y hy ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Df) (f' := fderivWithin ℝ Df U) (C := max M₂ 0)
      (fun z hz ↦ ((hDf_cd1.differentiableOn one_ne_zero z (hK_sub hz)).hasFDerivWithinAt).mono
        hK_sub)
      (fun z hz ↦ (hM₂ z hz).trans (le_max_left _ _)) hK_conv hy hx
  have hK_S₁ : ∀ z ∈ ball (0 : E) r, z 0 ≤ 0 → S₁ z ∈ Kset := fun z hz hz0 ↦
    ⟨by change 0 ≤ reflectHalfSpaceCLM z 0; rw [reflectHalfSpaceCLM_apply_zero]; linarith,
     by rw [mem_closedBall_zero_iff, norm_reflectHalfSpaceCLM]; linarith [mem_ball_zero_iff.mp hz]⟩
  have hK_S₂ : ∀ z ∈ ball (0 : E) r, z 0 ≤ 0 → S₂ z ∈ Kset := fun z hz hz0 ↦
    ⟨by change 0 ≤ S₂ z 0; rw [hS₂_zero]; linarith,
     by rw [mem_closedBall_zero_iff]; linarith [hS₂_norm z, mem_ball_zero_iff.mp hz]⟩
  have hD_neg_eq : ∀ z : E, z 0 ≤ 0 →
      D z = (3 : ℝ) • ((Df (S₁ z)).comp S₁) - (2 : ℝ) • ((Df (S₂ z)).comp S₂) := fun z hz0 ↦ by
    rcases lt_or_eq_of_le hz0 with hlt | heq
    · exact ite_eq_right hlt.not_ge
    · rw [show D z = Df z from ite_eq_left heq.symm.le, hD_match heq]
  let L_D : ℝ := 11 * max M₂ 0
  have hLD0 : 0 ≤ L_D := by dsimp only [L_D]; positivity
  have hD_lip : ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r, ‖D x - D y‖ ≤ L_D * ‖x - y‖ := by
    refine norm_sub_le_of_piecewise_halfSpace (fun x hx hx0 y hy hy0 ↦ ?_)
      (fun x hx hx0 y hy hy0 ↦ ?_)
    · rw [show D x = Df x from ite_eq_left hx0, show D y = Df y from ite_eq_left hy0]
      have hxK : x ∈ Kset := ⟨hx0, by
        rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hx]⟩
      have hyK : y ∈ Kset := ⟨hy0, by
        rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hy]⟩
      exact (hDf_lip x hxK y hyK).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [L_D]; linarith) (norm_nonneg _))
    · rw [hD_neg_eq x hx0, hD_neg_eq y hy0]
      have h1 : ‖(Df (S₁ x)).comp S₁ - (Df (S₁ y)).comp S₁‖ ≤ max M₂ 0 * ‖x - y‖ := by
        rw [← ContinuousLinearMap.sub_comp]
        calc ‖(Df (S₁ x) - Df (S₁ y)).comp S₁‖
            ≤ ‖Df (S₁ x) - Df (S₁ y)‖ * ‖S₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖Df (S₁ x) - Df (S₁ y)‖ := by rw [norm_reflectHalfSpaceCLM_op, mul_one]
          _ ≤ max M₂ 0 * ‖S₁ x - S₁ y‖ := hDf_lip _ (hK_S₁ x hx hx0) _ (hK_S₁ y hy hy0)
          _ = max M₂ 0 * ‖x - y‖ := by rw [← map_sub, norm_reflectHalfSpaceCLM]
      have h2 : ‖(Df (S₂ x)).comp S₂ - (Df (S₂ y)).comp S₂‖ ≤ 4 * max M₂ 0 * ‖x - y‖ := by
        rw [← ContinuousLinearMap.sub_comp]
        calc ‖(Df (S₂ x) - Df (S₂ y)).comp S₂‖
            ≤ ‖Df (S₂ x) - Df (S₂ y)‖ * ‖S₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (max M₂ 0 * ‖S₂ x - S₂ y‖) * 2 :=
              mul_le_mul (hDf_lip _ (hK_S₂ x hx hx0) _ (hK_S₂ y hy hy0)) hS₂_op
                (norm_nonneg _) (by positivity)
          _ ≤ (max M₂ 0 * (2 * ‖x - y‖)) * 2 := by
              rw [← map_sub]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hS₂_norm (x - y)) hM₂0) (by norm_num)
          _ = 4 * max M₂ 0 * ‖x - y‖ := by ring
      have hrew : ((3 : ℝ) • (Df (S₁ x)).comp S₁ - (2 : ℝ) • (Df (S₂ x)).comp S₂) -
            ((3 : ℝ) • (Df (S₁ y)).comp S₁ - (2 : ℝ) • (Df (S₂ y)).comp S₂) =
          (3 : ℝ) • ((Df (S₁ x)).comp S₁ - (Df (S₁ y)).comp S₁) -
            (2 : ℝ) • ((Df (S₂ x)).comp S₂ - (Df (S₂ y)).comp S₂) := by module
      rw [hrew]
      calc ‖(3 : ℝ) • ((Df (S₁ x)).comp S₁ - (Df (S₁ y)).comp S₁) -
              (2 : ℝ) • ((Df (S₂ x)).comp S₂ - (Df (S₂ y)).comp S₂)‖
          ≤ ‖(3 : ℝ) • ((Df (S₁ x)).comp S₁ - (Df (S₁ y)).comp S₁)‖ +
              ‖(2 : ℝ) • ((Df (S₂ x)).comp S₂ - (Df (S₂ y)).comp S₂)‖ := norm_sub_le _ _
        _ = 3 * ‖(Df (S₁ x)).comp S₁ - (Df (S₁ y)).comp S₁‖ +
              2 * ‖(Df (S₂ x)).comp S₂ - (Df (S₂ y)).comp S₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
              Real.norm_of_nonneg (by norm_num)]
        _ ≤ 3 * (max M₂ 0 * ‖x - y‖) + 2 * (4 * max M₂ 0 * ‖x - y‖) := by linarith
        _ = L_D * ‖x - y‖ := by dsimp only [L_D]; ring
  have hfd_eq : ∀ z ∈ ball (0 : E) r, fderiv ℝ hExt z = D z := fun z hz ↦
    (hfd z (ball_subset_ball (by linarith) hz)).fderiv
  have hlip_fd : LipschitzOnWith L_D.toNNReal (fderiv ℝ hExt) (ball (0 : E) r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hfd_eq x hx, hfd_eq y hy, Real.coe_toNNReal _ hLD0]
    exact hD_lip x hx y hy
  have hcd1 : ContDiffOn ℝ 1 hExt (ball (0 : E) r) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz ↦ (hfd z (ball_subset_ball (by linarith) hz)).differentiableAt
      |>.differentiableWithinAt, by simp, contDiffOn_zero.mpr hlip_fd.continuousOn⟩
  let L : ℝ := 7 * max M₁ 0
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hbd : ∀ z ∈ ball (0 : E) r, ‖fderiv ℝ hExt z‖ ≤ L := fun z hz ↦ by
    rw [hfd_eq z hz]
    by_cases hz0 : 0 ≤ z 0
    · rw [show D z = Df z from ite_eq_left hz0]
      have hzK : z ∈ Kset := ⟨hz0, by
        rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hz]⟩
      exact (hDf_bd z hzK).trans (by dsimp only [L]; linarith)
    · push Not at hz0
      rw [hD_neg_eq z hz0.le]
      calc ‖(3 : ℝ) • (Df (S₁ z)).comp S₁ - (2 : ℝ) • (Df (S₂ z)).comp S₂‖
          ≤ ‖(3 : ℝ) • (Df (S₁ z)).comp S₁‖ + ‖(2 : ℝ) • (Df (S₂ z)).comp S₂‖ := norm_sub_le _ _
        _ = 3 * ‖(Df (S₁ z)).comp S₁‖ + 2 * ‖(Df (S₂ z)).comp S₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
              Real.norm_of_nonneg (by norm_num)]
        _ ≤ 3 * (‖Df (S₁ z)‖ * ‖S₁‖) + 2 * (‖Df (S₂ z)‖ * ‖S₂‖) := by
            gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 3 * (max M₁ 0 * 1) + 2 * (max M₁ 0 * 2) := by
            rw [norm_reflectHalfSpaceCLM_op]
            gcongr
            · exact hDf_bd _ (hK_S₁ z hz hz0.le)
            · exact hDf_bd _ (hK_S₂ z hz hz0.le)
        _ = L := by dsimp only [L]; ring
  exact ⟨hExt, L, L_D.toNNReal, hL0, hcd1, hbd, hlip_fd, fun z hz ↦ ite_eq_left hz.2⟩

end HalfSpaceExtension

/-! ### 2. Boundary Straightening Diffeomorphism and Reflected Metric Data -/

section StraighteningDiffeo

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

local instance instContRiem_BoundaryStraighten :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡∂ (n + 1)) (n := ∞) (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)

omit [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
/-- A point `x` in the source of a half-space chart lies on `∂M` iff its `0`-th chart coordinate
vanishes. -/
theorem extChartAt_apply_zero_iff_mem_boundary (α : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) α).source) :
    (extChartAt (𝓡∂ (n + 1)) α x) 0 = 0 ↔ x ∈ (𝓡∂ (n + 1)).boundary M := by
  let _ : IsManifold (𝓡∂ (n + 1)) ∞ M := inferInstance
  have hc : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    simpa only [extChartAt_source] using hx
  have h := ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hc
  simpa only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    modelWithCornersEuclideanHalfSpace_toFun] using h.symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x] in
/-- Every point `p₀ : M` has a half-ball `{0 ≤ y 0} ∩ ball (φ p₀) r₀ ⊆ φ.target`. -/
theorem exists_halfBall_subset_extChartAt_target (p₀ : M) :
    ∃ r₀ > 0, {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} ∩
        ball (extChartAt (𝓡∂ (n + 1)) p₀ p₀) r₀ ⊆ (extChartAt (𝓡∂ (n + 1)) p₀).target := by
  have hmem := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) p₀
  have hrange : range (𝓡∂ (n + 1)) = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_euclideanHalfSpace (n + 1)
  rw [hrange, mem_nhdsWithin] at hmem
  obtain ⟨u, hu_open, hpu, husub⟩ := hmem
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hu_open _ hpu
  exact ⟨r₀, hr₀, fun y ⟨hy0, hyB⟩ ↦ husub ⟨hball hyB, hy0⟩⟩

private theorem exists_boundary_straightening_map {p₀ : M}
    (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M) :
    let φ := extChartAt (𝓡∂ (n + 1)) p₀
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
    ∃ (Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (L₀ : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (r₀ : ℝ),
      0 < r₀ ∧
      ({y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} ∩ ball (φ p₀) r₀ ⊆ φ.target) ∧
      Φ 0 = φ p₀ ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, (Φ z) 0 = z 0) ∧
      ContDiffOn ℝ ∞ Φ (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) ∧
      HasFDerivAt Φ (L₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) 0 ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, z 0 = 0 →
        0 < ⟪chartMetricOp (n := n) (M := M) p₀ (Φ z) e₀, e₀⟫_ℝ ∧
        fderiv ℝ Φ z e₀ =
          (⟪chartMetricOp (n := n) (M := M) p₀ (Φ z) e₀, e₀⟫_ℝ)⁻¹ •
            chartMetricOp (n := n) (M := M) p₀ (Φ z) e₀) := by
  intro φ e₀
  let y₀ : EuclideanSpace ℝ (Fin (n + 1)) := φ p₀
  have hy₀0 : y₀ 0 = 0 :=
    (extChartAt_apply_zero_iff_mem_boundary p₀ (mem_extChartAt_source p₀)).mpr hp₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := exists_halfBall_subset_extChartAt_target (n := n) p₀
  let G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    chartMetricOp (n := n) (M := M) p₀
  let Ptan : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight e₀
  have hPtan0 : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), Ptan z 0 = 0 := fun z ↦ by
    simp [Ptan, e₀]
  have hPtan_ne : ∀ (z : EuclideanSpace ℝ (Fin (n + 1))) {i : Fin (n + 1)},
      i ≠ 0 → Ptan z i = z i := fun z {i} hi ↦ by
    simp [Ptan, e₀, hi]
  have hPtan_norm : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖Ptan z‖ ≤ ‖z‖ := fun z ↦ by
    have hsq : ‖Ptan z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      by_cases hi : i = 0
      · subst hi; rw [hPtan0 z]; simp [sq_nonneg]
      · rw [hPtan_ne z hi]
    nlinarith [norm_nonneg (Ptan z), norm_nonneg z]
  have hPtan_maps : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, y₀ + Ptan z ∈ φ.target :=
    fun z hz ↦ hr₀_sub ⟨by simp [hy₀0, hPtan0 z],
      by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
         exact (hPtan_norm z).trans_lt (mem_ball_zero_iff.mp hz)⟩
  have hG_pos : ∀ y ∈ φ.target, 0 < ⟪G y e₀, e₀⟫_ℝ := fun y hy ↦ by
    obtain ⟨_, _, mG, _, _, _, hmG, _, _, hGb⟩ :=
      exists_uniformBounds_chartMetric (n := n) (M := M) p₀ isCompact_singleton
        (singleton_subset_iff.mpr hy)
    have h1 := (hGb y rfl e₀).1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀, one_pow, mul_one] at h1
    exact hmG.trans_le h1
  let c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ ⟪G (y₀ + Ptan z) e₀, e₀⟫_ℝ
  let b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ (c z)⁻¹ • G (y₀ + Ptan z) e₀ - e₀
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ y₀ + z + (z 0) • b z
  have hb0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, b z 0 = 0 := fun z hz ↦ by
    have hc_pos : 0 < c z := hG_pos _ (hPtan_maps z hz)
    have hc_eq : c z = G (y₀ + Ptan z) e₀ 0 := by
      simp [c, e₀, EuclideanSpace.inner_single_right]
    change (c z)⁻¹ * G (y₀ + Ptan z) e₀ 0 - e₀ 0 = 0
    rw [← hc_eq, inv_mul_cancel₀ hc_pos.ne', show e₀ 0 = 1 by simp [e₀], sub_self]
  have hΦ0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, (Φ z) 0 = z 0 := fun z hz ↦ by
    simp [Φ, hy₀0, hb0 z hz]
  have hΦ_zero : Φ 0 = y₀ := by simp [Φ]
  have hGPtan_cd : ContDiffOn ℝ ∞ (fun z ↦ G (y₀ + Ptan z))
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :=
    (contDiffOn_chartMetricOp (n := n) (M := M) p₀).comp
      (contDiff_const.add Ptan.contDiff).contDiffOn hPtan_maps
  have hGe₀_cd : ContDiffOn ℝ ∞ (fun z ↦ G (y₀ + Ptan z) e₀)
      (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :=
    hGPtan_cd.clm_apply contDiffOn_const
  have hc_cd : ContDiffOn ℝ ∞ c (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :=
    hGe₀_cd.inner ℝ contDiffOn_const
  have hb_cd : ContDiffOn ℝ ∞ b (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :=
    ((hc_cd.inv fun z hz ↦ (hG_pos _ (hPtan_maps z hz)).ne').smul hGe₀_cd).sub contDiffOn_const
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :=
    (contDiffOn_const.add contDiffOn_id).add
      ((EuclideanSpace.proj (0 : Fin (n + 1))).contDiff.contDiffOn.smul hb_cd)
  have hΦ_fderiv_of_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀, z 0 = 0 →
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
        (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (b z)) z := fun z hz hz0 ↦ by
    have hb_diff : DifferentiableAt ℝ b z :=
      (hb_cd.differentiableOn (by simp) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have hsmul := (EuclideanSpace.proj (0 : Fin (n + 1))).hasFDerivAt.smul hb_diff.hasFDerivAt
    have h1 := ((hasFDerivAt_const y₀ z).add (hasFDerivAt_id z)).add hsmul
    have hL : (0 + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) +
        ((z 0) • fderiv ℝ b z + (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (b z)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
          (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (b z) := by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp [hz0]
    rw [← hL]
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  let L₀ : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun w ↦ w + (w 0) • b 0
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun t u ↦ by simp [smul_add, mul_smul]
      invFun := fun w ↦ w - (w 0) • b 0
      left_inv := fun w ↦ by
        have h0 : b 0 0 = 0 := hb0 0 (mem_ball_self hr₀)
        ext i; simp [h0]
      right_inv := fun w ↦ by
        have h0 : b 0 0 = 0 := hb0 0 (mem_ball_self hr₀)
        ext i; simp [h0]
      continuous_toFun := continuous_id.add
        ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.smul continuous_const)
      continuous_invFun := continuous_id.sub
        ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.smul continuous_const) }
  have hΦ_fd0 : HasFDerivAt Φ (L₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    convert hΦ_fderiv_of_zero 0 (mem_ball_self hr₀) (by simp) using 1
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [L₀]
  refine ⟨Φ, L₀, r₀, hr₀, hr₀_sub, hΦ_zero, hΦ0, hΦ_cd, hΦ_fd0, fun z hz hz0 ↦ ?_⟩
  have hPtanz : Ptan z = z := by
    ext i
    by_cases hi : i = 0
    · subst hi; rw [hPtan0 z, hz0]
    · exact hPtan_ne z hi
  have hΦz : Φ z = y₀ + Ptan z := by simp [Φ, hz0, hPtanz]
  refine ⟨by rw [hΦz]; exact hG_pos _ (hPtan_maps z hz), ?_⟩
  rw [(hΦ_fderiv_of_zero z hz hz0).fderiv]
  simp [e₀, b, c, hΦz, G]

/-- **Boundary straightening diffeomorphism**: at every boundary point `p₀ ∈ ∂M`, there exists a
local `C^3` diffeomorphism `H` centered at `0 ↦ φ p₀` that preserves `{z 0 = 0}` and `{0 ≤ z 0}`
and makes the coordinate normal `e₀` an eigenvector of the pulled-back metric operator along
`{z 0 = 0}`. -/
theorem exists_boundary_straightening {p₀ : M} (hp₀ : p₀ ∈ (𝓡∂ (n + 1)).boundary M) :
    let φ := extChartAt (𝓡∂ (n + 1)) p₀
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
    ∃ (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)))) (R : ℝ),
      0 < R ∧
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆ H.source ∧
      H 0 = φ p₀ ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), (H z) 0 = z 0) ∧
      H '' ({z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z 0} ∩
        closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ⊆ φ.target ∧
      ContDiffOn ℝ 3 H (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ∧
      ContDiffOn ℝ 3 H.symm (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
        LinearMap.det (fderiv ℝ H z).toLinearMap ≠ 0) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
        (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
        (fderiv ℝ H z).comp (fderiv ℝ H.symm (H z)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
        (fderiv ℝ H.symm (H z)).adjoint e₀ = e₀) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), z 0 = 0 →
        fderiv ℝ H.symm (H z) (chartMetricOp (n := n) (M := M) p₀ (H z) e₀) =
          ⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ • e₀) := by
  intro φ e₀
  obtain ⟨Φ, L₀, r₀, hr₀, hr₀_sub, hΦ_zero, hΦ0, hΦ_cd, hΦ_fd0, hΦ_eig⟩ :=
    exists_boundary_straightening_map hp₀
  let y₀ : EuclideanSpace ℝ (Fin (n + 1)) := φ p₀
  have hΦ_cd3 : ContDiffAt ℝ 3 Φ 0 :=
    (hΦ_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
  obtain ⟨H, hH_coe, h0_src, hy₀_tgt, hΨ_cd3_at⟩ :
      ∃ H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1))),
        (H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) = Φ ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ H.source ∧
        y₀ ∈ H.target ∧
        ContDiffAt ℝ 3 H.symm y₀ := by
    refine ⟨hΦ_cd3.toOpenPartialHomeomorph Φ hΦ_fd0 (by norm_num),
      hΦ_cd3.toOpenPartialHomeomorph_coe hΦ_fd0 (by norm_num),
      hΦ_cd3.mem_toOpenPartialHomeomorph_source hΦ_fd0 (by norm_num), ?_, ?_⟩
    · dsimp only [y₀, φ]
      rw [← hΦ_zero]
      exact hΦ_cd3.image_mem_toOpenPartialHomeomorph_target hΦ_fd0 (by norm_num)
    · have hloc := hΦ_cd3.to_localInverse hΦ_fd0 (by norm_num)
      dsimp only [y₀, φ]
      rwa [← hΦ_zero]
  obtain ⟨uΨ, huΨ_nhds, huΨ_cd⟩ := hΨ_cd3_at.contDiffOn (m := 3) le_rfl (by simp)
  have hdet0 : LinearMap.det (fderiv ℝ Φ 0).toLinearMap ≠ 0 := by
    rw [hΦ_fd0.fderiv]
    have hcomp_id : (L₀.symm.toLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).comp (L₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).toLinearMap = LinearMap.id := by
      ext w i; simp
    have hmul := LinearMap.det_comp
      (L₀.symm.toLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)))
      (L₀ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearMap
    rw [hcomp_id, LinearMap.det_id] at hmul
    exact right_ne_zero_of_mul_eq_one hmul.symm
  have hdet_cont : ContinuousAt (fun z ↦ LinearMap.det (fderiv ℝ Φ z).toLinearMap) 0 := by
    have hfd_cont : ContinuousAt (fderiv ℝ Φ) 0 :=
      (hΦ_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr₀))
    exact ContinuousLinearMap.continuous_det.continuousAt.comp hfd_cont
  have hgood_nhds :
      H.source ∩ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ ∩
        Φ ⁻¹' (H.target ∩ uΨ ∩ ball y₀ r₀) ∩
        {z : EuclideanSpace ℝ (Fin (n + 1)) |
          LinearMap.det (fderiv ℝ Φ z).toLinearMap ≠ 0} ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
    refine inter_mem (inter_mem (inter_mem (H.open_source.mem_nhds h0_src)
      (isOpen_ball.mem_nhds (mem_ball_self hr₀))) ?_)
      (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0))
    have hΦ_cont0 : ContinuousAt Φ 0 := hΦ_cd3.continuousAt
    exact hΦ_cont0.preimage_mem_nhds (by
      rw [hΦ_zero]
      exact inter_mem (inter_mem (H.open_target.mem_nhds hy₀_tgt) huΨ_nhds)
        (isOpen_ball.mem_nhds (mem_ball_self hr₀)))
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let R : ℝ := ρ / 4
  have hR : 0 < R := by dsimp only [R]; positivity
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) ⊆
      ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ :=
    closedBall_subset_ball (by dsimp only [R]; linarith)
  have hcb_good : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      z ∈ H.source ∧ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ ∧
      Φ z ∈ H.target ∧ Φ z ∈ uΨ ∧ Φ z ∈ ball y₀ r₀ ∧
      LinearMap.det (fderiv ℝ Φ z).toLinearMap ≠ 0 := fun z hz ↦ by
    have h := hρ_sub (hcb_sub hz)
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.1.1, h.1.2.1.2, h.1.2.2, h.2⟩
  have hH_apply : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), H z = Φ z := fun z ↦ congrFun hH_coe z
  have hΨ_cd3 : ContDiffOn ℝ 3 H.symm
      (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) := by
    refine huΨ_cd.mono ?_
    rintro y ⟨z, hz, rfl⟩
    rw [hH_apply z]
    exact (hcb_good z (ball_subset_closedBall hz)).2.2.2.1
  have hH_open_img : IsOpen (H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)) :=
    H.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans fun z hz ↦ (hcb_good z hz).1)
  have hHd_at : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      HasFDerivAt H (fderiv ℝ H z) z := fun z hz ↦ by
    have hz_r0 : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ :=
      (hcb_good z (ball_subset_closedBall hz)).2.1
    have hd : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
      ((hΦ_cd.differentiableOn (by simp) z hz_r0).differentiableAt
        (isOpen_ball.mem_nhds hz_r0)).hasFDerivAt
    rwa [← hH_coe] at hd
  have hΨd_at : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      HasFDerivAt H.symm (fderiv ℝ H.symm (H z)) (H z) := fun z hz ↦
    ((hΨ_cd3.differentiableOn (by norm_num) (H z) ⟨z, hz, rfl⟩).differentiableAt
      (hH_open_img.mem_nhds ⟨z, hz, rfl⟩)).hasFDerivAt
  have hcomp_left : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := fun z hz ↦ by
    have hcomp := (hΨd_at z hz).comp z (hHd_at z hz)
    have hev : id =ᶠ[𝓝 z] H.symm ∘ H :=
      Filter.mem_of_superset (H.open_source.mem_nhds (hcb_good z (ball_subset_closedBall hz)).1)
        fun w hw ↦ (H.left_inv hw).symm
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id z)
  have hcomp_right : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H z).comp (fderiv ℝ H.symm (H z)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := fun z hz ↦ by
    have hinv_z : H.symm (H z) = z := H.left_inv (hcb_good z (ball_subset_closedBall hz)).1
    have hHd' : HasFDerivAt H (fderiv ℝ H z) (H.symm (H z)) := by rw [hinv_z]; exact hHd_at z hz
    have hcomp := hHd'.comp (H z) (hΨd_at z hz)
    have hev : id =ᶠ[𝓝 (H z)] H ∘ H.symm :=
      Filter.mem_of_superset (H.open_target.mem_nhds (by
        rw [hH_apply z]; exact (hcb_good z (ball_subset_closedBall hz)).2.2.1))
        fun y hy ↦ (H.right_inv hy).symm
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id (H z))
  have hadj_e₀ : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
      (fderiv ℝ H.symm (H z)).adjoint e₀ = e₀ := fun z hz ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hΨ0 : ∀ y ∈ H '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R),
        (H.symm y) 0 = y 0 := by
      rintro y ⟨u, hu, rfl⟩
      have huS : u ∈ H.source := (hcb_good u (ball_subset_closedBall hu)).1
      rw [H.left_inv huS, hH_apply u, hΦ0 u (hcb_good u (ball_subset_closedBall hu)).2.1]
    let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
    have hproj := p0.hasFDerivAt.comp (H z) (hΨd_at z hz)
    have hΨ0_ev : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (H.symm y) 0) =ᶠ[𝓝 (H z)] p0 :=
      Filter.mem_of_superset (hH_open_img.mem_nhds ⟨z, hz, rfl⟩) fun y hy ↦ hΨ0 y hy
    have hproj_eq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (H.symm y) 0) p0 (H z) :=
      (p0.hasFDerivAt (x := H z)).congr_of_eventuallyEq hΨ0_ev
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L w)
      (hproj.unique hproj_eq)
    simp only [ContinuousLinearMap.comp_apply] at heq
    simp only [e₀, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    exact heq
  have heigen : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R), z 0 = 0 →
      fderiv ℝ H.symm (H z) (chartMetricOp (n := n) (M := M) p₀ (H z) e₀) =
        ⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ • e₀ := fun z hz hz0 ↦ by
    have hz_r0 : z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ :=
      (hcb_good z (ball_subset_closedBall hz)).2.1
    obtain ⟨hc_pos, hDΦe₀⟩ := hΦ_eig z hz_r0 hz0
    have hDHe₀ : fderiv ℝ H z e₀ =
        (⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ)⁻¹ •
          chartMetricOp (n := n) (M := M) p₀ (H z) e₀ := by
      have hfd : fderiv ℝ H z = fderiv ℝ Φ z := congrArg (fun f ↦ fderiv ℝ f z) hH_coe
      rw [hfd, hH_apply z]
      exact hDΦe₀
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) ↦ L e₀) (hcomp_left z hz)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hDHe₀, map_smul] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ • v) h1
    have hc_pos' : 0 < ⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ := by
      rwa [hH_apply z]
    rw [smul_smul, mul_inv_cancel₀ hc_pos'.ne', one_smul] at h2
    exact h2
  refine ⟨H, R, hR, fun z hz ↦ (hcb_good z hz).1, by rw [hH_apply, hΦ_zero],
    fun z hz ↦ by rw [hH_apply z]; exact hΦ0 z (hcb_good z hz).2.1, ?_,
    by rw [hH_coe]; exact (hΦ_cd.of_le (by simp)).mono (ball_subset_closedBall.trans
      fun z hz ↦ (hcb_good z hz).2.1),
    hΨ_cd3, fun z hz ↦ by
      have h1 : fderiv ℝ H z = fderiv ℝ Φ z := congrArg (fun f ↦ fderiv ℝ f z) hH_coe
      rw [h1]; exact (hcb_good z hz).2.2.2.2.2,
    hcomp_left, hcomp_right, hadj_e₀, heigen⟩
  rintro y ⟨z, ⟨hz0, hzB⟩, rfl⟩
  rw [hH_apply z]
  exact hr₀_sub ⟨by rw [mem_ofPred_eq, hΦ0 z (hcb_good z hzB).2.1]; exact hz0,
    (hcb_good z hzB).2.2.2.2.1⟩

end StraighteningDiffeo

section StraightenedDefs

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Straightened volume density `ρ₁(z) = ρ(H z) * |det D H(z)|` on the half-space. -/
def straightenedDensity (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z)) *
    |LinearMap.det (fderiv ℝ H z).toLinearMap|

@[simp]
theorem straightenedDensity_apply (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    straightenedDensity (n := n) (M := M) p₀ H z =
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) p₀ ((extChartAt (𝓡∂ (n + 1)) p₀).symm (H z)) *
        |LinearMap.det (fderiv ℝ H z).toLinearMap| := by
  rw [straightenedDensity]

/-- Straightened inverse metric operator `G₁(z) = D H⁻¹(H z) ∘ G(H z) ∘ (D H⁻¹(H z))†`. -/
def straightenedMetricOp (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (fderiv ℝ H.symm (H z)).comp
    ((chartMetricOp (n := n) (M := M) p₀ (H z)).comp (fderiv ℝ H.symm (H z)).adjoint)

@[simp]
theorem straightenedMetricOp_apply (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    straightenedMetricOp (n := n) (M := M) p₀ H z ξ =
      fderiv ℝ H.symm (H z)
        (chartMetricOp (n := n) (M := M) p₀ (H z) ((fderiv ℝ H.symm (H z)).adjoint ξ)) := by
  rw [straightenedMetricOp]
  rfl

/-- Even reflection of `straightenedDensity` across `{z 0 = 0}`. -/
def reflectedDensity (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  straightenedDensity (n := n) (M := M) p₀ H (foldHalfSpace z)

@[simp]
theorem reflectedDensity_apply (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    reflectedDensity (n := n) (M := M) p₀ H z =
      straightenedDensity (n := n) (M := M) p₀ H (foldHalfSpace z) := by
  rw [reflectedDensity]

theorem reflectedDensity_of_nonneg (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : 0 ≤ z 0) :
    reflectedDensity (n := n) (M := M) p₀ H z =
      straightenedDensity (n := n) (M := M) p₀ H z := by
  simp [reflectedDensity, hz]

theorem reflectedDensity_of_neg (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z 0 < 0) :
    reflectedDensity (n := n) (M := M) p₀ H z =
      straightenedDensity (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z) := by
  simp [reflectedDensity, foldHalfSpace_of_neg hz]

theorem reflectedDensity_reflect (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    reflectedDensity (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z) =
      reflectedDensity (n := n) (M := M) p₀ H z := by
  simp [reflectedDensity]

/-- Even-conjugate reflection of `straightenedMetricOp` across `{z 0 = 0}`:
`GRef z = G₁ z` for `0 ≤ z 0`, and `R_ref ∘ G₁ (R_ref z) ∘ R_ref` for `z 0 < 0`. -/
def reflectedMetricOp (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  if 0 ≤ z 0 then straightenedMetricOp (n := n) (M := M) p₀ H z
  else reflectHalfSpaceCLM.comp
    ((straightenedMetricOp (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z)).comp
      reflectHalfSpaceCLM)

@[simp]
theorem reflectedMetricOp_of_nonneg (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : 0 ≤ z 0) :
    reflectedMetricOp (n := n) (M := M) p₀ H z =
      straightenedMetricOp (n := n) (M := M) p₀ H z := by
  rw [reflectedMetricOp]
  exact ite_eq_left hz

@[simp]
theorem reflectedMetricOp_of_neg (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z 0 < 0) :
    reflectedMetricOp (n := n) (M := M) p₀ H z =
      reflectHalfSpaceCLM.comp
        ((straightenedMetricOp (n := n) (M := M) p₀ H (reflectHalfSpaceCLM z)).comp
          reflectHalfSpaceCLM) := by
  rw [reflectedMetricOp]
  exact ite_eq_right hz.not_ge

theorem straightenedMetricOp_isSymmetric (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (straightenedMetricOp (n := n) (M := M) p₀ H z).toLinearMap.IsSymmetric := fun ξ η ↦ by
  simp only [ContinuousLinearMap.coe_coe, straightenedMetricOp_apply]
  have hsym := chartMetricOp_isSymmetric (n := n) (M := M) p₀ (H z)
    ((fderiv ℝ H.symm (H z)).adjoint ξ) ((fderiv ℝ H.symm (H z)).adjoint η)
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [← ContinuousLinearMap.adjoint_inner_right, hsym, ContinuousLinearMap.adjoint_inner_left]

theorem reflectedMetricOp_isSymmetric (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (reflectedMetricOp (n := n) (M := M) p₀ H z).toLinearMap.IsSymmetric := fun ξ η ↦ by
  by_cases hz : 0 ≤ z 0
  · rw [reflectedMetricOp_of_nonneg p₀ H hz]
    exact straightenedMetricOp_isSymmetric p₀ H z ξ η
  · push Not at hz
    rw [reflectedMetricOp_of_neg p₀ H hz]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    calc ⟪reflectHalfSpaceCLM (straightenedMetricOp p₀ H (reflectHalfSpaceCLM z)
              (reflectHalfSpaceCLM ξ)), η⟫_ℝ
        = ⟪straightenedMetricOp p₀ H (reflectHalfSpaceCLM z) (reflectHalfSpaceCLM ξ),
            reflectHalfSpaceCLM η⟫_ℝ := isSymmetric_reflectHalfSpaceCLM _ _
      _ = ⟪reflectHalfSpaceCLM ξ,
            straightenedMetricOp p₀ H (reflectHalfSpaceCLM z) (reflectHalfSpaceCLM η)⟫_ℝ :=
          straightenedMetricOp_isSymmetric p₀ H (reflectHalfSpaceCLM z) _ _
      _ = ⟪ξ, reflectHalfSpaceCLM (straightenedMetricOp p₀ H (reflectHalfSpaceCLM z)
              (reflectHalfSpaceCLM η))⟫_ℝ := isSymmetric_reflectHalfSpaceCLM _ _

/-- On `{z 0 = 0}`, the boundary straightening orthogonality condition implies
`R_ref ∘ G₁(z) ∘ R_ref = G₁(z)`. -/
theorem reflect_comp_straightenedMetricOp_eq (p₀ : M)
    (H : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hadj : (fderiv ℝ H.symm (H z)).adjoint (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1)
    (heig : fderiv ℝ H.symm (H z) (chartMetricOp (n := n) (M := M) p₀ (H z)
        (EuclideanSpace.single 0 1)) =
      ⟪chartMetricOp (n := n) (M := M) p₀ (H z) (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 1⟫_ℝ • EuclideanSpace.single 0 1) :
    reflectHalfSpaceCLM.comp
        ((straightenedMetricOp (n := n) (M := M) p₀ H z).comp reflectHalfSpaceCLM) =
      straightenedMetricOp (n := n) (M := M) p₀ H z := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  let G₁ := straightenedMetricOp (n := n) (M := M) p₀ H z
  let c : ℝ := ⟪chartMetricOp (n := n) (M := M) p₀ (H z) e₀, e₀⟫_ℝ
  have hG₁e₀ : G₁ e₀ = c • e₀ := by
    change fderiv ℝ H.symm (H z)
        (chartMetricOp (n := n) (M := M) p₀ (H z) ((fderiv ℝ H.symm (H z)).adjoint e₀)) = c • e₀
    rw [hadj]
    exact heig
  have hG₁_zero : ∀ u, G₁ u 0 = c * u 0 := fun u ↦ by
    have hsym := straightenedMetricOp_isSymmetric p₀ H z u e₀
    change ⟪G₁ u, e₀⟫_ℝ = ⟪u, G₁ e₀⟫_ℝ at hsym
    rw [hG₁e₀, real_inner_smul_right] at hsym
    simpa only [e₀, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
      mul_one, one_mul] using hsym
  ext u i
  have hRe₀ : reflectHalfSpaceCLM e₀ = -e₀ := by
    ext j; by_cases hj : j = 0 <;> simp [e₀, hj]
  have hRu : reflectHalfSpaceCLM u = u - (2 * u 0) • e₀ := by
    simp [reflectHalfSpaceCLM, e₀, mul_smul]
  have h1 : G₁ (reflectHalfSpaceCLM u) = G₁ u - (2 * u 0 * c) • e₀ := by
    rw [hRu, map_sub, map_smul, hG₁e₀, smul_smul]
  have h2 : reflectHalfSpaceCLM (G₁ (reflectHalfSpaceCLM u)) = G₁ u := by
    rw [h1, map_sub, map_smul, hRe₀, smul_neg, sub_neg_eq_add]
    have hRG : reflectHalfSpaceCLM (G₁ u) = G₁ u - (2 * (c * u 0)) • e₀ := by
      rw [← hG₁_zero u]; simp [reflectHalfSpaceCLM, e₀, mul_smul]
    rw [hRG]
    have hscal : (2 * (c * u 0)) = (2 * u 0 * c) := by ring
    rw [hscal, sub_add_cancel]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i) h2

end StraightenedDefs

end TauCeti.Manifold
