module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Non-Convex Polygonal Corner Obstruction to Global $H^2$ Regularity

This module formalizes the planar L-shaped polygon
$\Omega_L = (-1, 1)^2 \setminus [0, 1)^2 \subset \mathbb{R}^2$ as an open subset
`CornerObstruction.lShapedPolygonOpens` of `EuclideanSpace ℝ (Fin 2)`, bridges its metric,
convexity, and Lipschitz-domain geometry to `TauCeti.lShapedPolygon`, and proves the non-convex
polygonal corner obstruction to global $W^{2,2}$ regularity for the homogeneous Dirichlet Poisson
problem: despite $\Omega_L$ being a bounded Lipschitz polygon with flat boundary segments, its
re-entrant corner of interior angle $3\pi/2 > \pi$ at the origin admits a smooth forcing
$f \in C^\infty(\mathbb{R}^2)$ (hence $C^\infty$ on $\overline{\Omega_L}$ and square-integrable on
$\Omega_L$) whose unique weak Dirichlet solution $u \in H^1_0(\Omega_L)$ of $-\Delta u = f$ is not
the first-order part of any element of $W^{2,2}(\Omega_L)$.

## Main declarations

* `CornerObstruction.lShapedPolygonOpens`, `CornerObstruction.lShapedPolygonOpens_def`,
  `CornerObstruction.mem_lShapedPolygonOpens_iff`, `CornerObstruction.coe_lShapedPolygonOpens`: the
  planar L-shaped polygon $(-1, 1)^2 \setminus [0, 1)^2$ bundled in
  `Opens (EuclideanSpace ℝ (Fin 2))`.
* `CornerObstruction.preimage_finTwoEquivProd_lShapedPolygon`,
  `CornerObstruction.image_symm_finTwoEquivProd_lShapedPolygon`,
  `CornerObstruction.image_finTwoEquivProd_lShapedPolygonOpens`,
  `CornerObstruction.lShapedPolygonOpens_subset_ball`,
  `CornerObstruction.isBounded_lShapedPolygonOpens`,
  `CornerObstruction.not_convex_lShapedPolygonOpens`,
  `CornerObstruction.isLipschitzDomain_lShapedPolygonOpens`: isometric bridge to
  `TauCeti.lShapedPolygon` under `EuclideanSpace.finTwoEquivProd ℝ`, boundedness, non-convexity,
  and Lipschitz-domain regularity.
* `CornerObstruction.exists_smooth_rhs_isWeakSolutionDirichlet_not_wkp_two_lShapedPolygonOpens`:
  existence of a globally smooth right-hand side $F \in C^\infty(\mathbb{R}^2; \mathbb{R})$ (hence
  smooth on $\overline{\Omega_L}$ and in $L^2(\Omega_L)$) and the unique weak Dirichlet Poisson
  solution $u \in W^{1,2}_0(\Omega_L)$ of $-\Delta u = F$ such that no $W \in W^{2,2}(\Omega_L)$
  has first-order part equal to $u$.
-/

public section

noncomputable section

open Bornology Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace TauCeti
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace CornerObstruction

/-! ### Planar L-shaped polygon in `EuclideanSpace ℝ (Fin 2)` -/

section LShapedDomain

/-- The planar L-shaped polygon `(-1, 1)^2 \ [0, 1)^2` as an open subset of
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def lShapedPolygonOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | -1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 0 < 0 ∨ x 1 < 0)}, by
    have heq : {x : EuclideanSpace ℝ (Fin 2) |
        -1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 0 < 0 ∨ x 1 < 0)} =
      EuclideanSpace.finTwoEquivProd ℝ ⁻¹' lShapedPolygon := by
      ext x
      simp [mem_lShapedPolygon_iff]
    rw [heq]
    exact isOpen_lShapedPolygon.preimage (EuclideanSpace.finTwoEquivProd ℝ).continuous⟩

/-- Explicit definition of `CornerObstruction.lShapedPolygonOpens`. -/
theorem lShapedPolygonOpens_def :
    lShapedPolygonOpens =
      ⟨{x | -1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 0 < 0 ∨ x 1 < 0)},
        lShapedPolygonOpens.isOpen⟩ :=
  rfl

/-- Pointwise membership in `CornerObstruction.lShapedPolygonOpens`. -/
@[simp, grind =]
theorem mem_lShapedPolygonOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lShapedPolygonOpens ↔
      -1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 0 < 0 ∨ x 1 < 0) :=
  Iff.rfl

/-- Coercion of `CornerObstruction.lShapedPolygonOpens` to `Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem coe_lShapedPolygonOpens :
    (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | -1 < x 0 ∧ x 0 < 1 ∧ -1 < x 1 ∧ x 1 < 1 ∧ (x 0 < 0 ∨ x 1 < 0)} :=
  rfl

/-- `lShapedPolygonOpens` is the preimage of `lShapedPolygon` under the canonical linear isometry
`EuclideanSpace.finTwoEquivProd ℝ`. -/
theorem preimage_finTwoEquivProd_lShapedPolygon :
    EuclideanSpace.finTwoEquivProd ℝ ⁻¹' lShapedPolygon =
      (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  simp [coe_lShapedPolygonOpens]

/-- `lShapedPolygonOpens` is the image of `lShapedPolygon` under
`(EuclideanSpace.finTwoEquivProd ℝ).symm`. -/
theorem image_symm_finTwoEquivProd_lShapedPolygon :
    (EuclideanSpace.finTwoEquivProd ℝ).symm '' lShapedPolygon =
      (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  ((EuclideanSpace.finTwoEquivProd ℝ).toEquiv.image_symm_eq_preimage lShapedPolygon).trans
    preimage_finTwoEquivProd_lShapedPolygon

/-- `lShapedPolygon` is the image of `lShapedPolygonOpens` under
`EuclideanSpace.finTwoEquivProd ℝ`. -/
theorem image_finTwoEquivProd_lShapedPolygonOpens :
    EuclideanSpace.finTwoEquivProd ℝ '' (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      lShapedPolygon := by
  rw [← preimage_finTwoEquivProd_lShapedPolygon]
  exact (EuclideanSpace.finTwoEquivProd ℝ).toEquiv.image_preimage lShapedPolygon

/-- `lShapedPolygonOpens` is contained in the open ball of radius `2` centered at the origin. -/
theorem lShapedPolygonOpens_subset_ball :
    (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 2 := by
  intro x hx
  rw [SetLike.mem_coe, mem_lShapedPolygonOpens_iff] at hx
  rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1]
  nlinarith [norm_nonneg x]

/-- `lShapedPolygonOpens` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_lShapedPolygonOpens :
    IsBounded (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← image_symm_finTwoEquivProd_lShapedPolygon]
  exact (EuclideanSpace.finTwoEquivProd ℝ).symm.lipschitzWith.isBounded_image
    isBounded_lShapedPolygon

/-- `lShapedPolygonOpens` is not convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convex_lShapedPolygonOpens :
    ¬Convex ℝ (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hconv
  apply not_convex_lShapedPolygon
  have himg := hconv.linear_image (EuclideanSpace.finTwoEquivProd ℝ).toLinearMap
  have hcoe : ((EuclideanSpace.finTwoEquivProd ℝ).toLinearMap :
      EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × ℝ)) = EuclideanSpace.finTwoEquivProd ℝ :=
    rfl
  rwa [hcoe, image_finTwoEquivProd_lShapedPolygonOpens] at himg

/-- Despite its re-entrant corner at the origin, `lShapedPolygonOpens` is a Lipschitz domain in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isLipschitzDomain_lShapedPolygonOpens :
    (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain ℝ := by
  rw [← image_symm_finTwoEquivProd_lShapedPolygon]
  exact isLipschitzDomain_lShapedPolygon.image
    (EuclideanSpace.finTwoEquivProd ℝ).symm.toAffineIsometryEquiv

private lemma closure_lShapedPolygonOpens_subset :
    closure (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ (x 0 ≤ 0 ∨ x 1 ≤ 0)} := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | -1 ≤ x 0} ∩ ({x | x 0 ≤ 1} ∩ ({x | -1 ≤ x 1} ∩
      ({x | x 1 ≤ 1} ∩ ({x | x 0 ≤ 0} ∪ {x | x 1 ≤ 0}))))
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const h0).inter <| (isClosed_le h0 continuous_const).inter <|
      (isClosed_le continuous_const h1).inter <| (isClosed_le h1 continuous_const).inter <|
        (isClosed_le h0 continuous_const).union (isClosed_le h1 continuous_const)
  refine closure_minimal ?_ hclosed
  intro x hx
  rw [SetLike.mem_coe, mem_lShapedPolygonOpens_iff] at hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.1.le, hx.2.2.2.2.imp le_of_lt le_of_lt⟩

end LShapedDomain

/-! ### Singular corner harmonic profile and dyadic $H^2$ blow-up -/

section CornerObstruction

/-- Planar orthogonal change of coordinates mapping the bisector `(-1, -1) / √2` of the re-entrant
sector to the positive real axis in `ℂ` and the excluded ray `(1, 1)` to the negative real axis. -/
private def cornerChart : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ((-x 0 - x 1) / √2 : ℝ) + ((x 0 - x 1) / √2 : ℝ) * I
  invFun z := WithLp.toLp 2 ![(-z.re + z.im) / √2, (-z.re - z.im) / √2]
  map_add' x y := by apply Complex.ext <;> simp <;> ring
  map_smul' c x := by apply Complex.ext <;> simp <;> ring
  left_inv x := by
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
    ext i
    fin_cases i <;> simp <;> field_simp <;> rw [Real.sq_sqrt zero_le_two] <;> ring
  right_inv z := by
    have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
    apply Complex.ext <;> simp <;> field_simp <;> rw [Real.sq_sqrt zero_le_two] <;> ring
  norm_map' x := by
    change ‖(((-x 0 - x 1) / √2 : ℝ) : ℂ) + ((x 0 - x 1) / √2 : ℝ) * I‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, Real.norm_eq_abs, sq_abs]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring

private lemma cornerChart_mem_slitPlane_of_away {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 < 1 / 8 ∨ x 1 < 1 / 8) (hnorm : 1 / 4 ≤ ‖x‖) :
    cornerChart x ∈ slitPlane := by
  by_contra hnot
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  obtain ⟨hre, him⟩ := hnot
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have him' : (x 0 - x 1) / √2 = 0 := by simpa [cornerChart] using him
  have hre' : (-x 0 - x 1) / √2 ≤ 0 := by simpa [cornerChart] using hre
  have heq : x 0 = x 1 := by
    rcases div_eq_zero_iff.1 him' with h | h
    · linarith
    · exfalso; exact hsqrt.ne' h
  have hsum : 0 ≤ x 0 + x 1 := by
    by_contra hlt
    have : 0 < (-x 0 - x 1) / √2 := div_pos (by linarith) hsqrt
    linarith
  have hx0_lt : x 0 < 1 / 8 := by
    rcases hx with h | h <;> linarith
  have hsq : ‖x‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs, ← heq]
    nlinarith
  have hlt : ‖x‖ < 1 / 4 := by nlinarith [norm_nonneg x]
  linarith

private lemma cornerChart_mem_slitPlane_of_le_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≤ 0 ∨ x 1 ≤ 0) (hne : x ≠ 0) :
    cornerChart x ∈ slitPlane := by
  by_contra hnot
  rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  obtain ⟨hre, him⟩ := hnot
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have him' : (x 0 - x 1) / √2 = 0 := by simpa [cornerChart] using him
  have hre' : (-x 0 - x 1) / √2 ≤ 0 := by simpa [cornerChart] using hre
  have heq : x 0 = x 1 := by
    rcases div_eq_zero_iff.1 him' with h | h
    · linarith
    · exfalso; exact hsqrt.ne' h
  have hsum : 0 ≤ x 0 + x 1 := by
    by_contra hlt
    have : 0 < (-x 0 - x 1) / √2 := div_pos (by linarith) hsqrt
    linarith
  have hx0 : x 0 = 0 := by
    rcases hx with h | h <;> linarith
  apply hne
  ext i
  fin_cases i <;> simp [hx0, ← heq]

/-- The Grisvard--Kondrat'ev re-entrant corner singular harmonic profile
`h(x) = Re((ζ x)^{2/3})`, equal to `r^{2/3} cos(2 φ / 3)` for `φ ∈ (-3π/4, 3π/4)`. -/
private def cornerSingularHarmonic (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (cornerChart x ^ (2 / 3 : ℂ)).re

private lemma cornerSingularHarmonic_zero : cornerSingularHarmonic 0 = 0 := by
  simp [cornerSingularHarmonic]

private lemma abs_cornerSingularHarmonic_le (x : EuclideanSpace ℝ (Fin 2)) :
    |cornerSingularHarmonic x| ≤ ‖x‖ ^ (2 / 3 : ℝ) := by
  have hexp : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
  calc |cornerSingularHarmonic x|
      ≤ ‖cornerChart x ^ (2 / 3 : ℂ)‖ := abs_re_le_norm _
    _ = ‖cornerChart x ^ ((2 / 3 : ℝ) : ℂ)‖ := by rw [hexp]
    _ = ‖cornerChart x‖ ^ (2 / 3 : ℝ) := norm_cpow_real _ _
    _ = ‖x‖ ^ (2 / 3 : ℝ) := by rw [cornerChart.norm_map]

private lemma continuousAt_cornerSingularHarmonic_zero :
    ContinuousAt cornerSingularHarmonic 0 := by
  rw [ContinuousAt, cornerSingularHarmonic_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 / 3 : ℝ) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
  refine squeeze_zero (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 / 3 : ℝ))
    (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa using hcont.tendsto 0)
  rw [Real.norm_eq_abs]
  exact abs_cornerSingularHarmonic_le x

private lemma contDiffAt_and_laplacian_cornerSingularHarmonic {x : EuclideanSpace ℝ (Fin 2)}
    (hx : cornerChart x ∈ slitPlane) :
    ContDiffAt ℝ ∞ cornerSingularHarmonic x ∧ Δ cornerSingularHarmonic x = 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (2 / 3 : ℂ)) (cornerChart x) :=
    analyticAt_id.cpow analyticAt_const hx
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z ^ (2 / 3 : ℂ)).re) (cornerChart x) :=
    reCLM.contDiff.contDiffAt.comp (cornerChart x) (ha.contDiffAt.restrict_scalars ℝ)
  have hcd : ContDiffAt ℝ ∞ cornerSingularHarmonic x :=
    hre.comp x cornerChart.toContinuousLinearEquiv.contDiff.contDiffAt
  have hharm : HarmonicAt (fun z : ℂ ↦ (z ^ (2 / 3 : ℂ)).re) (cornerChart x) :=
    ha.harmonicAt_re
  have hcomp : cornerSingularHarmonic = (fun z : ℂ ↦ (z ^ (2 / 3 : ℂ)).re) ∘ cornerChart := rfl
  refine ⟨hcd, ?_⟩
  rw [hcomp, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
  exact hharm.2.eq_of_nhds

private lemma arg_neg_one_add_I : arg (-1 + I) = 3 * Real.pi / 4 := by
  have hnorm : ‖(-1 + I : ℂ)‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm,
      Real.sq_sqrt zero_le_two, Complex.normSq_apply]
    norm_num
  have harcsin : Real.arcsin (√2 / 2) = Real.pi / 4 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_four
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [arg_of_re_neg_of_im_nonneg (by norm_num) (by norm_num), hnorm]
  have him : (-(-1 + I : ℂ)).im = -1 := by norm_num
  have hdiv : (-1 : ℝ) / √2 = -(√2 / 2) := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  rw [him, hdiv, Real.arcsin_neg, harcsin]
  ring

private lemma arg_neg_one_sub_I : arg (-1 - I) = -(3 * Real.pi / 4) := by
  have hconj : (-1 - I : ℂ) = starRingEnd ℂ (-1 + I) := by
    apply Complex.ext <;> simp
  rw [hconj, arg_conj, arg_neg_one_add_I]
  split_ifs with h
  · exfalso; linarith [Real.pi_pos]
  · rfl

private lemma re_cpow_two_thirds_neg_one_add_I {r : ℝ} (hr : 0 < r) :
    (((r : ℂ) * (-1 + I)) ^ (2 / 3 : ℂ)).re = 0 := by
  have hne : ((r : ℂ) * (-1 + I)) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (by intro h; have := congrArg im h; norm_num at this)
  rw [cpow_def_of_ne_zero hne, Complex.log, arg_real_mul (-1 + I) hr, arg_neg_one_add_I]
  set L : ℝ := 2 / 3 * Real.log ‖(r : ℂ) * (-1 + I)‖
  have hmul : (Real.log ‖(r : ℂ) * (-1 + I)‖ + ↑(3 * Real.pi / 4) * I) * (2 / 3 : ℂ) =
      (L : ℂ) + ↑(Real.pi / 2) * I := by
    apply Complex.ext <;> simp [L] <;> ring
  rw [hmul, exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  simp [Real.cos_pi_div_two]

private lemma re_cpow_two_thirds_neg_one_sub_I {r : ℝ} (hr : 0 < r) :
    (((r : ℂ) * (-1 - I)) ^ (2 / 3 : ℂ)).re = 0 := by
  have hne : ((r : ℂ) * (-1 - I)) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (by intro h; have := congrArg im h; norm_num at this)
  rw [cpow_def_of_ne_zero hne, Complex.log, arg_real_mul (-1 - I) hr, arg_neg_one_sub_I]
  set L : ℝ := 2 / 3 * Real.log ‖(r : ℂ) * (-1 - I)‖
  have hmul : (Real.log ‖(r : ℂ) * (-1 - I)‖ + ↑(-(3 * Real.pi / 4)) * I) * (2 / 3 : ℂ) =
      (L : ℂ) + ↑(-(Real.pi / 2)) * I := by
    apply Complex.ext <;> simp [L] <;> ring
  rw [hmul, exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  simp [Real.cos_pi_div_two]

private lemma cornerSingularHarmonic_eq_zero_on_rays {x : EuclideanSpace ℝ (Fin 2)}
    (hray : (x 0 = 0 ∧ 0 < x 1) ∨ (0 < x 0 ∧ x 1 = 0)) :
    cornerSingularHarmonic x = 0 := by
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rcases hray with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · have hchart : cornerChart x = ((x 1 / √2 : ℝ) : ℂ) * (-1 - I) := by
      apply Complex.ext <;> simp [cornerChart, hx0] <;> ring
    rw [cornerSingularHarmonic, hchart]
    exact re_cpow_two_thirds_neg_one_sub_I (div_pos hx1 hsqrt)
  · have hchart : cornerChart x = ((x 0 / √2 : ℝ) : ℂ) * (-1 + I) := by
      apply Complex.ext <;> simp [cornerChart, hx1]; ring
    rw [cornerSingularHarmonic, hchart]
    exact re_cpow_two_thirds_neg_one_add_I (div_pos hx0 hsqrt)

private lemma norm_iteratedFDeriv_re_cpow_two_thirds_ge {z : ℂ} (hz : z ∈ slitPlane) :
    (1 / 9 : ℝ) * ‖z‖ ^ (-4 / 3 : ℝ) ≤
      ‖iteratedFDeriv ℝ 2 (fun w : ℂ ↦ (w ^ (2 / 3 : ℂ)).re) z‖ := by
  let g : ℂ → ℂ := fun w ↦ w ^ (2 / 3 : ℂ)
  have hga : AnalyticAt ℂ g z := analyticAt_id.cpow analyticAt_const hz
  have hd1 : ∀ᶠ w in 𝓝 z, deriv g w = (2 / 3 : ℂ) * w ^ (-1 / 3 : ℂ) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hd := (hasStrictDerivAt_cpow_const (c := (2 / 3 : ℂ)) hw).hasDerivAt.deriv
    simpa [g, show (2 / 3 : ℂ) - 1 = -1 / 3 by ring] using hd
  have hd2_at : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ (-1 / 3 : ℂ))
      ((-2 / 9 : ℂ) * z ^ (-4 / 3 : ℂ)) z := by
    have h := (hasStrictDerivAt_cpow_const (c := (-1 / 3 : ℂ)) hz).hasDerivAt.const_mul (2 / 3 : ℂ)
    convert h using 1
    rw [show (-1 / 3 : ℂ) - 1 = -4 / 3 by ring]
    ring
  have hd2 : iteratedDeriv 2 g z = (-2 / 9 : ℂ) * z ^ (-4 / 3 : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2_at.congr_of_eventuallyEq hd1).deriv
  have hg_cd : ContDiffAt ℂ 2 g z := hga.contDiffAt
  have hre : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ (w ^ (2 / 3 : ℂ)).re) z =
      reCLM.compContinuousMultilinearMap ((iteratedFDeriv ℂ 2 g z).restrictScalars ℝ) := by
    change iteratedFDeriv ℝ 2 (reCLM ∘ g) z = _
    rw [reCLM.iteratedFDeriv_comp_left (hg_cd.restrict_scalars ℝ) le_rfl]
    exact congrArg reCLM.compContinuousMultilinearMap
      (hg_cd.restrictScalars_iteratedFDeriv_eventuallyEq (𝕜 := ℝ)).eq_of_nhds.symm
  set α : ℂ := (-2 / 9 : ℂ) * z ^ (-4 / 3 : ℂ)
  set D := iteratedFDeriv ℝ 2 (fun w : ℂ ↦ (w ^ (2 / 3 : ℂ)).re) z
  have h11 : D ![1, 1] = α.re := by
    rw [show D = _ from hre, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hd2]
    simp [Fin.prod_univ_two, α]
  have h1I : D ![1, I] = -α.im := by
    rw [show D = _ from hre, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hd2]
    simp [Fin.prod_univ_two, α]
  have hb1 : |α.re| ≤ ‖D‖ := by
    have h := D.le_opNorm ![1, 1]
    simpa [h11, Fin.prod_univ_two] using h
  have hb2 : |α.im| ≤ ‖D‖ := by
    have h := D.le_opNorm ![1, I]
    simpa [h1I, Fin.prod_univ_two] using h
  have hnorm_α : ‖α‖ = (2 / 9 : ℝ) * ‖z‖ ^ (-4 / 3 : ℝ) := by
    have hexp : (-4 / 3 : ℂ) = ((-4 / 3 : ℝ) : ℂ) := by push_cast; ring
    have hα : α = (-2 / 9 : ℂ) * z ^ ((-4 / 3 : ℝ) : ℂ) := by rw [← hexp]
    rw [hα, norm_mul, norm_cpow_real]
    norm_num
  have hle : ‖α‖ ≤ |α.re| + |α.im| := norm_le_abs_re_add_abs_im α
  linarith

private lemma norm_iteratedFDeriv_cornerSingularHarmonic_ge {x : EuclideanSpace ℝ (Fin 2)}
    (hx : cornerChart x ∈ slitPlane) :
    (1 / 9 : ℝ) * ‖x‖ ^ (-4 / 3 : ℝ) ≤ ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ := by
  have hcomp : cornerSingularHarmonic = (fun w : ℂ ↦ (w ^ (2 / 3 : ℂ)).re) ∘ cornerChart := rfl
  rw [hcomp, cornerChart.norm_iteratedFDeriv_comp_right]
  simpa [cornerChart.norm_map] using norm_iteratedFDeriv_re_cpow_two_thirds_ge hx

private def dyadicSquare (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : Fin 2 ↦
    Ioo (-(1 / 2 : ℝ) ^ (k + 2)) (-(1 / 2 : ℝ) ^ (k + 3))

private lemma measurableSet_dyadicSquare (k : ℕ) : MeasurableSet (dyadicSquare k) :=
  (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private lemma volume_dyadicSquare (k : ℕ) :
    volume (dyadicSquare k) = ENNReal.ofReal (((1 / 2 : ℝ) ^ (k + 3)) ^ 2) := by
  rw [dyadicSquare, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Ioo]
  have hsub : -(1 / 2 : ℝ) ^ (k + 3) - -(1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 3) := by
    ring
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (k + 3) := by positivity
  rw [hsub, ← ENNReal.ofReal_mul hpos, sq]

private lemma pairwise_disjoint_dyadicSquare :
    Pairwise (Function.onFun Disjoint dyadicSquare) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have h0i : -(1 / 2 : ℝ) ^ (i + 2) < x 0 ∧ x 0 < -(1 / 2 : ℝ) ^ (i + 3) :=
    hxi 0 (mem_univ 0)
  have h0j : -(1 / 2 : ℝ) ^ (j + 2) < x 0 ∧ x 0 < -(1 / 2 : ℝ) ^ (j + 3) :=
    hxj 0 (mem_univ 0)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (i + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · have hpow : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2 : ℝ) ^ (j + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

private lemma norm_le_of_mem_dyadicSquare {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ dyadicSquare k) :
    0 < ‖x‖ ∧ ‖x‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have h0 : -(1 / 2 : ℝ) ^ (k + 2) < x 0 ∧ x 0 < -(1 / 2 : ℝ) ^ (k + 3) := hx 0 (mem_univ 0)
  have h1 : -(1 / 2 : ℝ) ^ (k + 2) < x 1 ∧ x 1 < -(1 / 2 : ℝ) ^ (k + 3) := hx 1 (mem_univ 1)
  have hpos_pow : 0 < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  have hxne : x ≠ 0 := by
    intro h
    have : x 0 = 0 := by simp [h]
    linarith
  refine ⟨norm_pos_iff.2 hxne, ?_⟩
  have hsq : ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
    have ha0 : x 0 ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by nlinarith
    have ha1 : x 1 ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by nlinarith
    have hsum : ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 + ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 ≤
        ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
      have : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      rw [this]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]
    linarith
  nlinarith [norm_nonneg x, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]

private lemma dyadicSquare_subset_cornerNeighborhood (k : ℕ) :
    dyadicSquare k ⊆
      (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 (1 / 2) := by
  intro x hx
  have h0 : -(1 / 2 : ℝ) ^ (k + 2) < x 0 ∧ x 0 < -(1 / 2 : ℝ) ^ (k + 3) := hx 0 (mem_univ 0)
  have h1 : -(1 / 2 : ℝ) ^ (k + 2) < x 1 ∧ x 1 < -(1 / 2 : ℝ) ^ (k + 3) := hx 1 (mem_univ 1)
  have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  obtain ⟨_, hnorm_le⟩ := norm_le_of_mem_dyadicSquare hx
  have hnorm_lt : ‖x‖ < 1 / 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · have h0' : -(1 / 4 : ℝ) < x 0 ∧ x 0 < -(1 / 8 : ℝ) := by norm_num at h0; exact h0
      have h1' : -(1 / 4 : ℝ) < x 1 ∧ x 1 < -(1 / 8 : ℝ) := by norm_num at h1; exact h1
      have hsq : ‖x‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg x]
    · have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
  refine ⟨?_, mem_ball_zero_iff.2 hnorm_lt⟩
  rw [SetLike.mem_coe, mem_lShapedPolygonOpens_iff]
  exact ⟨by norm_num at hpow_le; linarith, by linarith,
    by norm_num at hpow_le; linarith, by linarith, Or.inl (by linarith)⟩

private lemma rpow_neg_four_thirds_ge_of_norm_le {k : ℕ} {r : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    (2 : ℝ) ^ (k + 1) ≤ r ^ (-4 / 3 : ℝ) := by
  have hinv_ge : (2 : ℝ) ^ (k + 1) ≤ r⁻¹ := by
    have hinv_eq : ((1 / 2 : ℝ) ^ (k + 1))⁻¹ = (2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    rw [← hinv_eq]
    exact inv_anti₀ hr_pos hr_le
  have hr_inv_ge_one : 1 ≤ r⁻¹ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith
  calc (2 : ℝ) ^ (k + 1)
      ≤ r⁻¹ := hinv_ge
    _ = (r⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (r⁻¹) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr_inv_ge_one (by norm_num)
    _ = r ^ (-4 / 3 : ℝ) := by
      rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
      norm_num

private lemma not_memLp_iteratedFDeriv_cornerSingularHarmonic :
    ¬MemLp (iteratedFDeriv ℝ 2 cornerSingularHarmonic) 2
      (volume.restrict ((lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) ∩
        ball 0 (1 / 2))) := by
  set U0 : Set (EuclideanSpace ℝ (Fin 2)) :=
    (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 (1 / 2)
  intro hmem
  have hlt : ∫⁻ x in U0, ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp)
      hmem.aestronglyMeasurable).1 hmem.eLpNorm_lt_top
    simpa using this
  have hge_each : ∀ k : ℕ,
      ENNReal.ofReal (1 / 1296) ≤
        ∫⁻ x in dyadicSquare k, ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) := by
    intro k
    have hpt : ∀ x ∈ dyadicSquare k,
        ENNReal.ofReal (((1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1)) ^ 2) ≤
          ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) := by
      intro x hx
      obtain ⟨hpos, hle⟩ := norm_le_of_mem_dyadicSquare hx
      have hr := rpow_neg_four_thirds_ge_of_norm_le hpos hle
      have hxU_mem := (dyadicSquare_subset_cornerNeighborhood k hx).1
      rw [SetLike.mem_coe, mem_lShapedPolygonOpens_iff] at hxU_mem
      have hslit := cornerChart_mem_slitPlane_of_le_zero
        (hxU_mem.2.2.2.2.imp le_of_lt le_of_lt) (norm_pos_iff.1 hpos)
      have hd := norm_iteratedFDeriv_cornerSingularHarmonic_ge hslit
      have h1 : (1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1) ≤
          ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ :=
        le_trans (mul_le_mul_of_nonneg_left hr (by norm_num)) hd
      have hnn : 0 ≤ (1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1) := by positivity
      calc ENNReal.ofReal (((1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1)) ^ 2)
          = (ENNReal.ofReal ((1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1))) ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hnn zero_le_two, Real.rpow_two]
        _ ≤ ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) := by
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal h1
    have hconst := setLIntegral_mono' (μ := volume) (measurableSet_dyadicSquare k) hpt
    rw [setLIntegral_const, volume_dyadicSquare k,
      ← ENNReal.ofReal_mul (by positivity)] at hconst
    have hprod : ((1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1)) ^ 2 * ((1 / 2 : ℝ) ^ (k + 3)) ^ 2 =
        1 / 1296 := by
      have hpow : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 3) = 1 / 4 := by
        have hk3 : k + 3 = (k + 1) + 2 := by omega
        rw [hk3, pow_add (1 / 2 : ℝ) (k + 1) 2, ← mul_assoc, ← mul_pow]
        norm_num
      calc ((1 / 9 : ℝ) * (2 : ℝ) ^ (k + 1)) ^ 2 * ((1 / 2 : ℝ) ^ (k + 3)) ^ 2
          = ((1 / 9 : ℝ) * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 3))) ^ 2 := by ring
        _ = ((1 / 9 : ℝ) * (1 / 4)) ^ 2 := by rw [hpow]
        _ = 1 / 1296 := by norm_num
    rwa [hprod] at hconst
  have hunion_sub : (⋃ k : ℕ, dyadicSquare k) ⊆ U0 :=
    iUnion_subset dyadicSquare_subset_cornerNeighborhood
  have htop : ⊤ ≤ ∫⁻ x in U0, ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) := by
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal (1 / 1296) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
      _ ≤ ∑' k : ℕ,
          ∫⁻ x in dyadicSquare k, ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) :=
          tsum_le_tsum hge_each
      _ = ∫⁻ x in ⋃ k : ℕ, dyadicSquare k,
          ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) :=
          (lintegral_iUnion measurableSet_dyadicSquare pairwise_disjoint_dyadicSquare _).symm
      _ ≤ ∫⁻ x in U0, ‖iteratedFDeriv ℝ 2 cornerSingularHarmonic x‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set hunion_sub
  exact hlt.not_ge htop

private lemma exists_smooth_rhs_extending_neg_laplacian
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), ∀ᶠ y in 𝓝 x, χ y = 1) :
    ∃ F_rhs : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ F_rhs ∧
      ∀ x ∈ lShapedPolygonOpens,
        F_rhs x = -Δ (fun y ↦ χ y * cornerSingularHarmonic y) x := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ χ y * cornerSingularHarmonic y
  have hw_eq_h_nhds : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      w =ᶠ[𝓝 x] cornerSingularHarmonic := by
    intro x hx
    filter_upwards [hχ_one x hx] with y hy
    simp [w, hy]
  let U_away : Set (EuclideanSpace ℝ (Fin 2)) :=
    ({y | y 0 < 1 / 8} ∪ {y | y 1 < 1 / 8}) ∩ (closedBall 0 (1 / 4))ᶜ
  have hU_away_open : IsOpen U_away := by
    have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact ((isOpen_lt h0 continuous_const).union (isOpen_lt h1 continuous_const)).inter
      isClosed_closedBall.isOpen_compl
  let K_away : Set (EuclideanSpace ℝ (Fin 2)) :=
    closure (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) \ ball 0 (3 / 8)
  have hK_away_compact : IsCompact K_away :=
    isBounded_lShapedPolygonOpens.isCompact_closure.diff isOpen_ball
  have hK_sub_U : K_away ⊆ U_away := by
    intro y ⟨hy_cl, hy_nb⟩
    have hcl := closure_lShapedPolygonOpens_subset hy_cl
    refine ⟨?_, fun hcb ↦ hy_nb (closedBall_subset_ball (by norm_num) hcb)⟩
    rcases hcl.2.2.2.2 with h0 | h1
    · exact Or.inl (lt_of_le_of_lt h0 (by norm_num : (0 : ℝ) < 1 / 8))
    · exact Or.inr (lt_of_le_of_lt h1 (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨ψ, hψ_smooth, -, hψ_one, -, hψ_supp⟩ :=
    hK_away_compact.exists_contDiff_cutoff_eventuallyEq_one hU_away_open hK_sub_U
  have hΔw_away : ContDiffOn ℝ ∞ (fun y ↦ -Δ w y) U_away := by
    intro y hy
    have hy_norm : 1 / 4 ≤ ‖y‖ := by
      have : ¬‖y‖ ≤ 1 / 4 := by simpa [mem_closedBall_zero_iff] using hy.2
      linarith
    have hh_at := contDiffAt_and_laplacian_cornerSingularHarmonic
      (cornerChart_mem_slitPlane_of_away hy.1 hy_norm)
    have hw_at : ContDiffAt ℝ ∞ w y := hχ_smooth.contDiffAt.mul hh_at.1
    have hD1 : ContDiffAt ℝ ∞ (fderiv ℝ w) y := hw_at.fderiv_right (m := ∞) (by simp)
    have hD2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ w)) y := hD1.fderiv_right (m := ∞) (by simp)
    have hΔeq : (fun z ↦ -Δ w z) = fun z ↦ -traceL (fderiv ℝ (fderiv ℝ w) z) := by
      ext z; rw [laplacian_eq_traceL]
    rw [hΔeq]
    exact (traceL.contDiff.contDiffAt.comp y hD2).neg.contDiffWithinAt
  refine ⟨fun x ↦ ψ x • (-Δ w x),
    hΔw_away.contDiff_smul_of_tsupport_subset hU_away_open hψ_smooth.contDiffOn hψ_supp,
    fun x hx ↦ ?_⟩
  rw [mem_lShapedPolygonOpens_iff] at hx
  change ψ x * (-Δ w x) = -Δ w x
  by_cases hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  · have hweq := hw_eq_h_nhds x (ball_subset_closedBall hxb)
    have hlap_eq : Δ w x = Δ cornerSingularHarmonic x := (laplacian_congr_nhds hweq).eq_of_nhds
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rcases hx.2.2.2.2 with h0 | h1
      · simp at h0
      · simp at h1
    have hx_le : x 0 ≤ 0 ∨ x 1 ≤ 0 := hx.2.2.2.2.imp le_of_lt le_of_lt
    have hh_lap := (contDiffAt_and_laplacian_cornerSingularHarmonic
      (cornerChart_mem_slitPlane_of_le_zero hx_le hx_ne)).2
    rw [hlap_eq, hh_lap, neg_zero, mul_zero]
  · have hx_mem : x ∈ (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
      mem_lShapedPolygonOpens_iff.2 hx
    have hxK : x ∈ K_away :=
      ⟨subset_closure hx_mem, fun hb38 ↦ hxb (ball_subset_ball (by norm_num) hb38)⟩
    have hψx : ψ x = 1 := (hψ_one x hxK).self_of_nhds
    rw [hψx, one_mul]

private lemma memLp_two_of_contDiff {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [IsFiniteMeasureOnCompacts mu] {s : Set E} (hs_open : IsOpen s)
    (hs_bdd : IsBounded s) {F : E → ℝ} (hF : ContDiff ℝ ∞ F) :
    MemLp F 2 (mu.restrict s) := by
  have : IsFiniteMeasure (mu.restrict s) := isFiniteMeasure_restrict.2 hs_bdd.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn
    hF.continuous.continuousOn
  exact MemLp.of_bound hF.continuous.aestronglyMeasurable M
    ((ae_restrict_iff' hs_open.measurableSet).2
      (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma weakSolution_unique_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {u u' : W1p0 volume Omega 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u' ↔ u' = u :=
  ⟨fun h' ↦ (PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
      hball f).unique h' hu,
   fun h' ↦ h' ▸ hu⟩

private lemma weakSolution_exist_and_value_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hw : ContDiffOn ℝ 2 w Omega)
    (hwc : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hw0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), w x = 0)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hf : (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] -Δ w) :
    ∃ u : W1p0 volume Omega 2,
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] w ∧
      PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u := by
  have hΔ : MemLp (Δ w) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    simpa using ((Lp.memLp f).ae_eq hf).neg
  obtain ⟨u, hu_val, hu_sol⟩ := PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    (isBounded_ball.subset hball) hw hwc hw0 hΔ
  have hfv : hΔ.neg.toLp _ = f := by
    refine Lp.ext ?_
    filter_upwards [hΔ.neg.coeFn_toLp, hf] with x h1 h2
    rw [h1, h2]
  rw [hfv] at hu_sol
  exact ⟨u, hu_val, hu_sol⟩

private lemma not_exists_wkp_two_of_not_memLp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {w h : E → ℝ} {u : W1p mu Omega 2}
    (hu_val : (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] w)
    (hw_eq_h : ∀ x ∈ ball (0 : E) (1 / 2), w x = h x)
    (hh_smooth : ContDiffOn ℝ 2 h (Omega ⊓ ⟨ball 0 (1 / 2), isOpen_ball⟩ : Opens E))
    (hh_not_memLp : ¬MemLp (iteratedFDeriv ℝ 2 h) 2
      (mu.restrict (Omega ⊓ ⟨ball 0 (1 / 2), isOpen_ball⟩ : Opens E))) :
    ¬∃ W : Wkp mu Omega 2 2, Wkp.lowerOrder 1 W = u := by
  rintro ⟨W, hW⟩
  let U0 : Opens E := Omega ⊓ ⟨ball 0 (1 / 2), isOpen_ball⟩
  have hU0_le : U0 ≤ Omega := inf_le_left
  let W0 : Wkp mu U0 2 2 := Wkp.restrictL hU0_le 2 W
  have hu_wkp : Wkp.value 1 (Wkp.lowerOrder 1 W) = W1p.value u := by
    rw [hW]
    exact Wkp.value_one (mu := mu) (Omega := Omega) (p := 2) u
  have hW_val : (Wkp.value 2 W : E → ℝ) =ᵐ[mu.restrict Omega] w := by
    have hv : Wkp.value 2 W = W1p.value u := (Wkp.value_succ 1 W).trans hu_wkp
    rw [hv]
    exact hu_val
  have hW0_val : (Wkp.value 2 W0 : E → ℝ) =ᵐ[mu.restrict U0] h := by
    have h1 := Wkp.value_restrictL_ae hU0_le 2 W
    have h2 : (Wkp.value 2 W : E → ℝ) =ᵐ[mu.restrict U0] w :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU0_le) hW_val
    refine (h1.trans h2).trans ?_
    filter_upwards [ae_restrict_mem U0.isOpen.measurableSet] with x hx
    exact hw_eq_h x hx.2
  exact hh_not_memLp (Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 W0 hh_smooth hW0_val 2 le_rfl)

/-- **Non-convex polygonal corner obstruction to global $H^2$ regularity.** On the bounded
non-convex planar L-shaped Lipschitz polygon `Ω_L = lShapedPolygonOpens` (`(-1, 1)^2 \ [0, 1)^2`),
there exist a globally smooth right-hand side `F_rhs : EuclideanSpace ℝ (Fin 2) → ℝ` (hence smooth
on `closure Ω_L` and square-integrable on `Ω_L`) and a weak Dirichlet Poisson solution
`u : W1p0 volume lShapedPolygonOpens 2` of `-Δ u = F_rhs` in `Ω_L` such that `u` is the unique
weak Dirichlet solution for `F_rhs`, yet `u` is not the first-order part `Wkp.lowerOrder 1 W` of
any second-order Sobolev function `W : Wkp volume lShapedPolygonOpens 2 2`. -/
theorem exists_smooth_rhs_isWeakSolutionDirichlet_not_wkp_two_lShapedPolygonOpens :
    ∃ (F_rhs : EuclideanSpace ℝ (Fin 2) → ℝ)
      (hF : MemLp F_rhs 2 (volume.restrict lShapedPolygonOpens))
      (u : W1p0 volume lShapedPolygonOpens 2),
      ContDiff ℝ ∞ F_rhs ∧
      ContDiffOn ℝ ∞ F_rhs
        (closure (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hF.toLp F_rhs) u ∧
      (∀ u' : W1p0 volume lShapedPolygonOpens 2,
        PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hF.toLp F_rhs) u' ↔ u' = u) ∧
      ¬∃ W : Wkp volume lShapedPolygonOpens 2 2,
        Wkp.lowerOrder 1 W = (u : W1p volume lShapedPolygonOpens 2) := by
  have hsub_ball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ ball 0 (3 / 4) :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨χ, hχ_smooth, -, hχ_one, -, hχ_supp⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      |>.exists_contDiff_cutoff_eventuallyEq_one isOpen_ball hsub_ball
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * cornerSingularHarmonic x
  have hw_smooth_on : ContDiffOn ℝ 2 w lShapedPolygonOpens := by
    intro x hx
    rw [SetLike.mem_coe, mem_lShapedPolygonOpens_iff] at hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rcases hx.2.2.2.2 with h0 | h1
      · simp at h0
      · simp at h1
    have hx_le : x 0 ≤ 0 ∨ x 1 ≤ 0 := hx.2.2.2.2.imp le_of_lt le_of_lt
    have hh_cd := (contDiffAt_and_laplacian_cornerSingularHarmonic
      (cornerChart_mem_slitPlane_of_le_zero hx_le hx_ne)).1
    exact ((hχ_smooth.contDiffAt.mul hh_cd).of_le (by simp)).contDiffWithinAt
  have hw_cont_cl :
      ContinuousOn w (closure (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact (hχ_smooth.continuous.continuousAt.mul
        continuousAt_cornerSingularHarmonic_zero).continuousWithinAt
    · have hcl := closure_lShapedPolygonOpens_subset hx
      have hh_cd := (contDiffAt_and_laplacian_cornerSingularHarmonic
        (cornerChart_mem_slitPlane_of_le_zero hcl.2.2.2.2 hx0)).1
      exact (hχ_smooth.continuous.continuousAt.mul hh_cd.continuousAt).continuousWithinAt
  have hw_frontier : ∀ x ∈ frontier (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2))),
      w x = 0 := by
    intro x ⟨hx_cl, hx_not_int⟩
    rw [lShapedPolygonOpens.isOpen.interior_eq] at hx_not_int
    have hcl := closure_lShapedPolygonOpens_subset hx_cl
    by_cases hout : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1
    · have hnorm_ge : 1 ≤ ‖x‖ := by
        have hsq : 1 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
          rcases hout with h0 | h0 | h1 | h1
          · rw [h0]; nlinarith [sq_nonneg (x 1)]
          · rw [h0]; nlinarith [sq_nonneg (x 1)]
          · rw [h1]; nlinarith [sq_nonneg (x 0)]
          · rw [h1]; nlinarith [sq_nonneg (x 0)]
        nlinarith [norm_nonneg x]
      have hx_not_supp : x ∉ tsupport χ := by
        intro hmem
        have hb := mem_ball_zero_iff.1 (hχ_supp hmem)
        linarith
      simp [w, image_eq_zero_of_notMem_tsupport hx_not_supp]
    · push Not at hout
      have hlt0 : -1 < x 0 ∧ x 0 < 1 :=
        ⟨lt_of_le_of_ne hcl.1 (Ne.symm hout.1), lt_of_le_of_ne hcl.2.1 hout.2.1⟩
      have hlt1 : -1 < x 1 ∧ x 1 < 1 :=
        ⟨lt_of_le_of_ne hcl.2.2.1 (Ne.symm hout.2.2.1), lt_of_le_of_ne hcl.2.2.2.1 hout.2.2.2⟩
      have hge0 : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
        by_contra hnot
        push Not at hnot
        apply hx_not_int
        rw [coe_lShapedPolygonOpens, mem_ofPred_eq]
        refine ⟨hlt0.1, hlt0.2, hlt1.1, hlt1.2, ?_⟩
        by_cases hx0_lt : x 0 < 0
        · exact Or.inl hx0_lt
        · exact Or.inr (hnot (not_lt.1 hx0_lt))
      by_cases hx0 : x = 0
      · simp [w, hx0, cornerSingularHarmonic_zero]
      · have hray : (x 0 = 0 ∧ 0 < x 1) ∨ (0 < x 0 ∧ x 1 = 0) := by
          rcases hcl.2.2.2.2 with h0_le | h1_le
          · have hx0_eq : x 0 = 0 := le_antisymm h0_le hge0.1
            refine Or.inl ⟨hx0_eq, lt_of_le_of_ne hge0.2 fun h1_eq ↦ hx0 ?_⟩
            ext i; fin_cases i <;> simp [hx0_eq, h1_eq.symm]
          · have hx1_eq : x 1 = 0 := le_antisymm h1_le hge0.2
            refine Or.inr ⟨lt_of_le_of_ne hge0.1 fun h0_eq ↦ hx0 ?_, hx1_eq⟩
            ext i; fin_cases i <;> simp [h0_eq.symm, hx1_eq]
        simp [w, cornerSingularHarmonic_eq_zero_on_rays hray]
  obtain ⟨F_rhs, hF_smooth, hF_eq⟩ :=
    exists_smooth_rhs_extending_neg_laplacian hχ_smooth hχ_one
  have hF_lp : MemLp F_rhs 2 (volume.restrict lShapedPolygonOpens) :=
    memLp_two_of_contDiff lShapedPolygonOpens.isOpen isBounded_lShapedPolygonOpens hF_smooth
  have hf_ae : (hF_lp.toLp F_rhs : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (lShapedPolygonOpens : Set (EuclideanSpace ℝ (Fin 2)))] -Δ w := by
    filter_upwards [hF_lp.coeFn_toLp,
      ae_restrict_mem lShapedPolygonOpens.isOpen.measurableSet] with x hx hxO
    rw [hx, Pi.neg_apply, hF_eq x hxO]
  obtain ⟨u, hu_val, hu_sol⟩ := weakSolution_exist_and_value_of_subset_ball (n := 1)
    lShapedPolygonOpens_subset_ball hw_smooth_on hw_cont_cl hw_frontier (hF_lp.toLp F_rhs) hf_ae
  have hh_smooth_U0 : ContDiffOn ℝ 2 cornerSingularHarmonic
      (lShapedPolygonOpens ⊓ ⟨ball 0 (1 / 2), isOpen_ball⟩ : Opens _) := by
    intro x hx
    have hxL : x ∈ lShapedPolygonOpens := hx.1
    rw [mem_lShapedPolygonOpens_iff] at hxL
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rcases hxL.2.2.2.2 with h0 | h1
      · simp at h0
      · simp at h1
    have hx_le : x 0 ≤ 0 ∨ x 1 ≤ 0 := hxL.2.2.2.2.imp le_of_lt le_of_lt
    exact ((contDiffAt_and_laplacian_cornerSingularHarmonic
      (cornerChart_mem_slitPlane_of_le_zero hx_le hx_ne)).1.of_le (by simp)).contDiffWithinAt
  have hw_eq_h_ball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      w x = cornerSingularHarmonic x := by
    intro x hx
    have hχx : χ x = 1 := (hχ_one x (ball_subset_closedBall hx)).self_of_nhds
    simp [w, hχx]
  refine ⟨F_rhs, hF_lp, u, hF_smooth, hF_smooth.contDiffOn, hu_sol,
    fun u' ↦ weakSolution_unique_of_subset_ball (n := 1) lShapedPolygonOpens_subset_ball
      (hF_lp.toLp F_rhs) hu_sol,
    not_exists_wkp_two_of_not_memLp hu_val hw_eq_h_ball hh_smooth_U0
      not_memLp_iteratedFDeriv_cornerSingularHarmonic⟩

end CornerObstruction

end CornerObstruction

end
