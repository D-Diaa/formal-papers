module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.Quermassintegral
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Convex.MinkowskiNorm
import PaperLib.Geometry.Convex.PolarSection
import PaperLib.Geometry.Symmetrization.DenseRounding
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Blaschke–Santaló Inequality and Its Ellipsoid Equality Case

This module proves the Blaschke–Santaló inequality and its complete ellipsoid equality
characterization for origin-symmetric convex bodies under standard Lean axioms, building on
closed convex Steiner symmetrization, single-body dense Steiner rounding, one-sided polarity, the
Kneser–Süss equality theorem for multiplicative Brunn–Minkowski, and the Meyer–Pajor
$\ell_2$-suspension method:

- **Meyer–Pajor polar hyperplane slice inclusion and Steiner monotonicity**: for any convex body
  $K$ containing $0$ in its interior and any unit vector $u$, the hyperplane slices
  $H_t = \{y \in u^\perp \mid y + t u \in K^\circ\}$ and $\widetilde{H}_t$ of $(S_u K)^\circ$
  satisfy $\frac{1}{2} H_t + \frac{1}{2} H_{-t} \subseteq \widetilde{H}_t$. When $K$ is
  origin-symmetric, $H_{-t} = -H_t$ and multiplicative Brunn–Minkowski integrated over $t \in
  \mathbb{R}$ yield $\mathrm{vol}(K^\circ) \le \mathrm{vol}((S_u K)^\circ)$, whereas a concrete
  one-dimensional interval witness shows that origin symmetry cannot be dropped.
- **Linear invariance and the Blaschke–Santaló inequality**: for any continuous linear equivalence
  $T$, $(T K)^\circ = (T^\dagger)^{-1}(K^\circ)$ preserves the Mahler volume product
  $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ)$; rescaling to unit-ball volume and applying dense
  Steiner rounding proves $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) \le \mathrm{vol}(B_1)^2$ for
  every origin-symmetric convex body $K$ with $0 \in \mathrm{int}(K)$.
- **$\ell_2$-suspension and the ellipsoid equality characterization**: the $\ell_2$-suspension
  $\widetilde{K} = \{p \in \mathbb{R}^{n+1} \mid \|p_{\mathrm{init}}\|_K^2 + p_n^2 \le 1\}$
  commutes with polarity ($\widetilde{K}^\circ = \widetilde{K^\circ}$) and scales Lebesgue volume
  by $C_n = \int_{-1}^1 (1 - z^2)^{n/2}\,dz > 0$. Combining diagonal Steiner symmetrization on
  $\widetilde{K}$ with Kneser–Süss equality and inductive descent proves that for $n \ge 1$ and
  origin-symmetric $K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$,
  $\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) = \mathrm{vol}(B_1)^2$ holds if and only if $K$ is an
  ellipsoid.
- **Concrete witnesses**: equality on Euclidean unit balls and strict inequality
  $\mathrm{vol}(Q)\,\mathrm{vol}(Q^\circ) = 8 < \mathrm{vol}(B_1)^2$ on the planar square
  $Q = [-1, 1]^2$.

## Main declarations

- `ConvexBody.IsOriginSymmetric.steinerSymmetral`,
  `ConvexBody.IsOriginSymmetric.iteratedSteinerSymmetral`,
  `ConvexBody.IsOriginSymmetric.polarBody`,
  `ConvexBody.zero_mem_interior_steinerSymmetral`,
  `ConvexBody.zero_mem_interior_iteratedSteinerSymmetral`: preservation of origin symmetry and
  origin-interior membership under Steiner symmetrization and polarity.
- `ConvexBody.polarHyperplaneSlice`, `ConvexBody.meyer_pajor_polarHyperplaneSlice_subset`:
  polar hyperplane slices orthogonal to $u$ and the Meyer–Pajor Minkowski-average inclusion.
- `ConvexBody.volume_polarBody_le_steinerSymmetral`,
  `ConvexBody.volume_polarBody_le_iteratedSteinerSymmetral`,
  `ConvexBody.exists_volume_polarBody_steinerSymmetral_lt`: Steiner monotonicity of polar volume
  for origin-symmetric convex bodies and sharpness of the origin-symmetry hypothesis.
- `ConvexBody.zero_mem_interior_mapCLM_equiv`, `ConvexBody.polarBody_mapCLM_equiv`,
  `ConvexBody.volume_mul_volume_polarBody_mapCLM_equiv`,
  `ConvexBody.volume_mul_volume_polarBody_le`: linear invariance of the Mahler volume product and
  the Blaschke–Santaló inequality.
- `ConvexBody.l2Suspension`, `ConvexBody.zero_mem_interior_l2Suspension`,
  `ConvexBody.IsOriginSymmetric.l2Suspension`, `ConvexBody.l2Suspension_closedBall_one`,
  `ConvexBody.polarBody_l2Suspension`, `ConvexBody.volume_l2Suspension`: the $\ell_2$-suspension,
  its polar body, and its exact volume scaling law.
- `ConvexBody.volume_mul_volume_polarBody_eq_iff_isEllipsoid`: complete characterization of
  equality in the Blaschke–Santaló inequality by ellipsoids in $\mathbb{R}^n$ ($n \ge 1$).
- `ConvexBody.volume_mul_volume_polarBody_closedBall_one`,
  `ConvexBody.zero_mem_interior_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_mul_volume_polarBody_unitSquareEuclideanFinTwo`,
  `ConvexBody.volume_mul_volume_polarBody_unitSquareEuclideanFinTwo_lt`: concrete equality and
  strict-inequality witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### 1. Origin Symmetry, Steiner Symmetrization, and Meyer–Pajor Polar Hyperplane Slices -/

section PolarSteinerSlices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Steiner symmetrization preserves origin symmetry of convex bodies. -/
theorem IsOriginSymmetric.steinerSymmetral {K : ConvexBody E} (hK : K.IsOriginSymmetric) (u : E) :
    (K.steinerSymmetral u).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]
  by_cases hu : u = 0
  · simp only [hu, steinerSymmetral_zero]; exact fun _ hx ↦ hK.neg_mem hx
  · intro x hx
    change -x ∈ (K.steinerSymmetral u : Set E)
    change x ∈ (K.steinerSymmetral u : Set E) at hx
    rw [coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu K.isCompact K.convex] at hx ⊢
    obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hx
    refine ⟨-x₁, hK.neg_mem hx₁, -x₂, hK.neg_mem hx₂, by rw [map_neg, map_neg, hproj], ?_⟩
    rw [map_neg, ← neg_add, smul_neg]

/-- Iterated Steiner symmetrization preserves origin symmetry at every step. -/
theorem IsOriginSymmetric.iteratedSteinerSymmetral {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (u : ℕ → E) (n : ℕ) : (K.iteratedSteinerSymmetral u n).IsOriginSymmetric := by
  induction n with
  | zero => exact hK
  | succ k ih => exact ih.steinerSymmetral (u k)

/-- The polar body of an origin-symmetric convex body with $0 \in \mathrm{int}(K)$ is also
origin-symmetric. -/
theorem IsOriginSymmetric.polarBody {K : ConvexBody E} (hK : K.IsOriginSymmetric)
    (hK0 : (0 : E) ∈ interior (K : Set E)) : (K.polarBody hK0).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro y hy; rw [mem_polarBody] at hy ⊢; intro x hx
  simpa [inner_neg_left, inner_neg_right] using hy (-x) (hK.neg_mem hx)

private theorem isOriginSymmetric_smul {K : ConvexBody E} (hK : K.IsOriginSymmetric) (c : ℝ) :
    (c • K).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro y hy
  change -y ∈ ((c • K : ConvexBody E) : Set E); change y ∈ ((c • K : ConvexBody E) : Set E) at hy
  rw [coe_smul] at hy ⊢; rcases hy with ⟨x, hx, rfl⟩; exact ⟨-x, hK.neg_mem hx, smul_neg c x⟩

/-- In a finite-dimensional real inner product space, Steiner symmetrization preserves
$0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_steinerSymmetral [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) :
    (0 : E) ∈ interior (K.steinerSymmetral u : Set E) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK0)
  have hr : 0 < ε / 2 := half_pos hε
  have hcb_le : closedBall (0 : E) _ hr.le ≤ K := fun x hx ↦
    hball (Metric.closedBall_subset_ball (half_lt_self hε) (coe_closedBall (0 : E) _ hr.le ▸ hx))
  have hsub : (closedBall (0 : E) _ hr.le : Set E) ⊆ (K.steinerSymmetral u : Set E) := by
    have hmono := steinerSymmetral_mono u hcb_le
    rwa [steinerSymmetral_closedBall u hr.le] at hmono
  exact interior_mono hsub (zero_mem_interior_closedBall hr)

/-- Iterated Steiner symmetrization preserves $0 \in \mathrm{int}(K)$ at every step. -/
theorem zero_mem_interior_iteratedSteinerSymmetral [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) (u : ℕ → E) (n : ℕ) :
    (0 : E) ∈ interior (K.iteratedSteinerSymmetral u n : Set E) := by
  induction n with
  | zero => exact hK0
  | succ k ih => exact zero_mem_interior_steinerSymmetral ih (u k)

/-- The hyperplane slice $H_t(K^\circ, u) = \{y \in u^\perp \mid y + t u \in K^\circ\}$ of the
polar body $K^\circ$ orthogonal to $u$ at height $t \in \mathbb{R}$. -/
def polarHyperplaneSlice (K : ConvexBody E) (hK0 : (0 : E) ∈ interior (K : Set E))
    (u : E) (t : ℝ) : Set (ℝ ∙ u)ᗮ :=
  {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K.polarBody hK0}

/-- Definitional unfolding of `ConvexBody.polarHyperplaneSlice`. -/
theorem polarHyperplaneSlice_def (K : ConvexBody E) (hK0 : (0 : E) ∈ interior (K : Set E))
    (u : E) (t : ℝ) :
    K.polarHyperplaneSlice hK0 u t = {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ K.polarBody hK0} := rfl

@[simp, grind =]
theorem mem_polarHyperplaneSlice {K : ConvexBody E} {hK0 : (0 : E) ∈ interior (K : Set E)}
    {u : E} {t : ℝ} {y : (ℝ ∙ u)ᗮ} :
    y ∈ K.polarHyperplaneSlice hK0 u t ↔ (y : E) + t • u ∈ K.polarBody hK0 := Iff.rfl

/-- **Meyer–Pajor Polar Hyperplane Slice Inclusion**: for any convex body $K$ with
$0 \in \mathrm{int}(K)$, any unit vector $u$ ($\|u\| = 1$), and any $t \in \mathbb{R}$,
$\frac{1}{2} H_t(K^\circ, u) + \frac{1}{2} H_{-t}(K^\circ, u) \subseteq
H_t((S_u K)^\circ, u)$. -/
theorem meyer_pajor_polarHyperplaneSlice_subset [FiniteDimensional ℝ E]
    (K : ConvexBody E) (hK0 : (0 : E) ∈ interior (K : Set E))
    {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    (1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u t +
      (1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u (-t) ⊆
      (K.steinerSymmetral u).polarHyperplaneSlice
        (zero_mem_interior_steinerSymmetral hK0 u) u t := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
  rw [mem_polarHyperplaneSlice, mem_polarBody]
  rw [mem_polarHyperplaneSlice, mem_polarBody] at hy₁ hy₂
  intro z hz; change z ∈ (K.steinerSymmetral u : Set E) at hz
  rw [coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint hu_ne K.isCompact K.convex] at hz
  obtain ⟨x₁, hx₁, x₂, hx₂, hproj, rfl⟩ := hz
  have hy₁_orth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₁.2
  have hy₂_orth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₂.2
  have hdiff_orth : ∀ y : (ℝ ∙ u)ᗮ, ⟪x₁ - x₂, (y : E)⟫_ℝ = 0 := fun y ↦ by
    have hzero : EuclideanGeometry.orthComplProj u (x₁ - x₂) = 0 := by
      rw [map_sub, hproj, sub_self]
    rw [EuclideanGeometry.orthComplProj_apply] at hzero
    rw [sub_eq_zero.mp hzero, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, mul_zero]
  have hx₁₂_y₁ : ⟪x₂, (y₁ : E)⟫_ℝ = ⟪x₁, (y₁ : E)⟫_ℝ := by
    have h := hdiff_orth y₁; rw [inner_sub_left] at h; linarith
  have hx₁₂_y₂ : ⟪x₁, (y₂ : E)⟫_ℝ = ⟪x₂, (y₂ : E)⟫_ℝ := by
    have h := hdiff_orth y₂; rw [inner_sub_left] at h; linarith
  have hrefl_y₁ : ⟪EuclideanGeometry.orthReflection u x₂, (y₁ : E)⟫_ℝ = ⟪x₁, (y₁ : E)⟫_ℝ := by
    rw [EuclideanGeometry.inner_orthReflection_left,
      EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hy₁_orth, hx₁₂_y₁]
  have hrefl_y₂ : ⟪EuclideanGeometry.orthReflection u x₂, (y₂ : E)⟫_ℝ = ⟪x₂, (y₂ : E)⟫_ℝ := by
    rw [EuclideanGeometry.inner_orthReflection_left,
      EuclideanGeometry.orthReflection_eq_self_of_inner_eq_zero hy₂_orth]
  have hrefl_u := EuclideanGeometry.inner_orthReflection_self_left u x₂
  have hexp : ⟪(1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection u x₂),
      (((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ : (ℝ ∙ u)ᗮ) : E) + t • u⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x₁, (y₁ : E) + t • u⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x₂, (y₂ : E) + (-t) • u⟫_ℝ := by
    push_cast
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      neg_smul, inner_neg_right, hrefl_y₁, hrefl_y₂, hx₁₂_y₂, hrefl_u]
    ring
  rw [hexp]; linarith [hy₁ x₁ hx₁, hy₂ x₂ hx₂]

private lemma polarHyperplaneSlice_neg_eq {K : ConvexBody E}
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    K.polarHyperplaneSlice hK0 u (-t) = -(K.polarHyperplaneSlice hK0 u t) := by
  have hP_symm := hK_symm.polarBody hK0
  ext y; rw [Set.mem_neg, mem_polarHyperplaneSlice, mem_polarHyperplaneSlice]
  have hneg : -((y : E) + (-t) • u) = ((-y : (ℝ ∙ u)ᗮ) : E) + t • u := by push_cast; module
  exact ⟨fun h ↦ hneg ▸ hP_symm.neg_mem h, fun h ↦ by
    have h' := hP_symm.neg_mem h; rwa [← hneg, neg_neg] at h'⟩

private lemma isClosed_polarHyperplaneSlice (K : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    IsClosed (K.polarHyperplaneSlice hK0 u t) :=
  (K.polarBody hK0).isClosed.preimage (continuous_subtype_val.add continuous_const)

end PolarSteinerSlices

/-! ### 2. Steiner Monotonicity of Polar Volume and Sharpness Witness -/

section PolarSteinerMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_polarHyperplaneSlice_le_mid (K : ConvexBody E)
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) (t : ℝ) :
    volume (K.polarHyperplaneSlice hK0 u t) ≤
      volume ((1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u t +
        (1 / 2 : ℝ) • K.polarHyperplaneSlice hK0 u (-t)) := by
  set H := K.polarHyperplaneSlice hK0 u t
  set Hneg := K.polarHyperplaneSlice hK0 u (-t)
  have hvol_eq : volume Hneg = volume H := by
    change volume (K.polarHyperplaneSlice hK0 u (-t)) = volume H
    rw [polarHyperplaneSlice_neg_eq hK_symm hK0 u t, Measure.measure_neg]
  have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := K.polarHyperplaneSlice hK0 u t)
    (isClosed_polarHyperplaneSlice K hK0 u (-t)).measurableSet.nullMeasurableSet
    (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hvol_eq,
    ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)] at hBM
  norm_num at hBM; simpa only [one_div] using hBM

/-- **Steiner Monotonicity of Polar Body Volume**: for any origin-symmetric convex body $K$ with
$0 \in \mathrm{int}(K)$ and any direction $u \in E$,
$\mathrm{vol}(K^\circ) \le \mathrm{vol}((S_u K)^\circ)$. -/
theorem volume_polarBody_le_steinerSymmetral {K : ConvexBody E}
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E)) (u : E) :
    volume.real (K.polarBody hK0 : Set E) ≤
      volume.real ((K.steinerSymmetral u).polarBody
        (zero_mem_interior_steinerSymmetral hK0 u) : Set E) := by
  by_cases hu : u = 0
  · subst hu
    have hEq : (K.steinerSymmetral 0).polarBody (zero_mem_interior_steinerSymmetral hK0 0) =
        K.polarBody hK0 := by ext x; simp
    rw [hEq]
  · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : E := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hSe_eq : (K.steinerSymmetral u).polarBody (zero_mem_interior_steinerSymmetral hK0 u) =
        (K.steinerSymmetral e).polarBody (zero_mem_interior_steinerSymmetral hK0 e) := by
      have hS := (K.steinerSymmetral_smul_left (inv_ne_zero hnorm.ne') u).symm
      apply ConvexBody.ext; ext x
      rw [coe_polarBody, coe_polarBody, hS]
    rw [hSe_eq]
    refine ENNReal.toReal_mono ((K.steinerSymmetral e).polarBody _).isCompact.measure_lt_top.ne ?_
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
        (K.polarBody hK0).isClosed.measurableSet.nullMeasurableSet,
      TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he
        ((K.steinerSymmetral e).polarBody _).isClosed.measurableSet.nullMeasurableSet]
    exact lintegral_mono fun t ↦ (volume_polarHyperplaneSlice_le_mid K hK_symm hK0 e t).trans
      (measure_mono (meyer_pajor_polarHyperplaneSlice_subset K hK0 he t))

/-- **Iterated Steiner Monotonicity of Polar Body Volume**: for any origin-symmetric convex body
$K$ with $0 \in \mathrm{int}(K)$, any direction sequence $u \colon \mathbb{N} \to E$, and any
$n \in \mathbb{N}$, $\mathrm{vol}(K^\circ) \le \mathrm{vol}((S_{u, n} K)^\circ)$. -/
theorem volume_polarBody_le_iteratedSteinerSymmetral {K : ConvexBody E}
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E))
    (u : ℕ → E) (n : ℕ) :
    volume.real (K.polarBody hK0 : Set E) ≤
      volume.real ((K.iteratedSteinerSymmetral u n).polarBody
        (zero_mem_interior_iteratedSteinerSymmetral hK0 u n) : Set E) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ih.trans (volume_polarBody_le_steinerSymmetral (hK_symm.iteratedSteinerSymmetral u k)
      (zero_mem_interior_iteratedSteinerSymmetral hK0 u k) (u k))

/-- **Sharpness of Origin Symmetry**: in `EuclideanSpace ℝ (Fin 1)`, there exist a non-symmetric
convex body $K$ (`[-1, 3]`) with $0 \in \mathrm{int}(K)$ and a unit vector $u$ such that
$\mathrm{vol}((S_u K)^\circ) < \mathrm{vol}(K^\circ)$ strictly. -/
theorem exists_volume_polarBody_steinerSymmetral_lt :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 1)))
      (hK0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 1))))
      (u : EuclideanSpace ℝ (Fin 1)),
      ‖u‖ = 1 ∧
        volume.real ((K.steinerSymmetral u).polarBody
          (zero_mem_interior_steinerSymmetral hK0 u) : Set (EuclideanSpace ℝ (Fin 1))) <
        volume.real (K.polarBody hK0 : Set (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1d_norm : ∀ (x : EuclideanSpace ℝ (Fin 1)) (c : ℝ), ‖x - c • e₀‖ = |x 0 - c| := fun x c ↦ by
    have hsq : ‖x - c • e₀‖ ^ 2 = (x 0 - c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Real.norm_eq_abs, sq_abs]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 3}
  have hS_eq : S = Metric.closedBall ((1 : ℝ) • e₀) 2 := by
    ext x; simp only [S, mem_ofPred_eq, mem_Icc, Metric.mem_closedBall, dist_eq_norm,
      h1d_norm x 1, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  let K : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
    ⟨S, hS_eq ▸ convex_closedBall _ _, hS_eq ▸ isCompact_closedBall _ _, ⟨0, by simp [S]⟩⟩
  have hK0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (K : Set _) := by
    change (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior S
    rw [hS_eq, interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0), Metric.mem_ball, dist_zero_left,
      one_smul, he₀]; norm_num
  have hdim1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hKP_eq : (K.polarBody hK0 : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.closedBall ((-1 / 3 : ℝ) • e₀) (2 / 3) := by
    ext y
    have hy_eq : y = (y 0) • e₀ := by ext i; fin_cases i; simp [e₀]
    rw [SetLike.mem_coe, mem_polarBody, Metric.mem_closedBall, dist_eq_norm,
      h1d_norm y (-1 / 3), neg_div, sub_neg_eq_add, abs_le]
    constructor
    · intro hy
      have h1 := hy ((-1 : ℝ) • e₀) (by change (-1 : ℝ) • e₀ ∈ S; simp [S, e₀]; norm_num)
      have h2 := hy ((3 : ℝ) • e₀) (by change (3 : ℝ) • e₀ ∈ S; simp [S, e₀]; norm_num)
      simp only [e₀, EuclideanSpace.inner_single_left, real_inner_smul_left,
        conj_trivial, one_mul] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩ x hx
      change x 0 ∈ Icc (-1 : ℝ) 3 at hx
      have hinner : ⟪x, y⟫_ℝ = x 0 * y 0 := by
        conv_lhs => rw [hy_eq]
        simp [e₀, real_inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
      rw [hinner]; rcases le_or_gt (y 0) 0 with hy0 | hy0 <;> nlinarith [hx.1, hx.2]
  have hSK_eq : K.steinerSymmetral e₀ = closedBall 0 _ (by norm_num : (0 : ℝ) ≤ 2) := by
    apply ConvexBody.ext; ext x
    have hx_eq : x = (x 0) • e₀ := by ext i; fin_cases i; simp [e₀]
    have hnorm_x : ‖x‖ = |x 0| := by
      conv_lhs => rw [hx_eq]; rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
    have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀
    rw [coe_steinerSymmetral, Set.mem_steinerSymmetral_iff_midpoint he₀_ne K.isCompact K.convex,
      coe_closedBall, Metric.mem_closedBall, dist_zero_right, hnorm_x, abs_le]
    constructor
    · rintro ⟨x₁, hx₁, x₂, hx₂, _, rfl⟩
      change x₁ 0 ∈ Icc (-1 : ℝ) 3 at hx₁; change x₂ 0 ∈ Icc (-1 : ℝ) 3 at hx₂
      have hrefl : EuclideanGeometry.orthReflection e₀ x₂ = -x₂ := by
        have hx₂_eq : x₂ = (x₂ 0) • e₀ := by ext i; fin_cases i; simp [e₀]
        conv_lhs => rw [hx₂_eq]
        rw [map_smul, EuclideanGeometry.orthReflection_self, smul_neg, ← hx₂_eq]
      rw [hrefl]; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
      exact ⟨by linarith [hx₁.1, hx₂.2], by linarith [hx₁.2, hx₂.1]⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨(1 + x 0) • e₀, ?_, (1 - x 0) • e₀, ?_, by simp, ?_⟩
      · change ((1 + x 0) • e₀) 0 ∈ Icc (-1 : ℝ) 3
        simp only [e₀, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
          mem_Icc]; exact ⟨by linarith, by linarith⟩
      · change ((1 - x 0) • e₀) 0 ∈ Icc (-1 : ℝ) 3
        simp only [e₀, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
          mem_Icc]; exact ⟨by linarith, by linarith⟩
      · rw [map_smul, EuclideanGeometry.orthReflection_self, smul_neg]
        ext i; fin_cases i; simp [e₀]; ring
  refine ⟨K, hK0, e₀, he₀, ?_⟩
  have hSKP_eq : ((K.steinerSymmetral e₀).polarBody
      (zero_mem_interior_steinerSymmetral hK0 e₀) : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.closedBall 0 (1 / 2) := by
    have hcongr : (K.steinerSymmetral e₀).polarBody
        (zero_mem_interior_steinerSymmetral hK0 e₀) =
        (closedBall (0 : EuclideanSpace ℝ (Fin 1)) _ (by norm_num : (0 : ℝ) ≤ 2)).polarBody
          (zero_mem_interior_closedBall (by norm_num : (0 : ℝ) < 2)) := by
      apply ConvexBody.ext; ext y; simp [hSK_eq]
    rw [hcongr, polarBody_closedBall (by norm_num : (0 : ℝ) < 2), coe_closedBall, one_div]
  rw [hSKP_eq, hKP_eq,
    TauCeti.volume_real_closedBall_of_finrank_eq_one hdim1 0 (by norm_num),
    TauCeti.volume_real_closedBall_of_finrank_eq_one hdim1 _ (by norm_num)]; norm_num

end PolarSteinerMonotonicity

/-! ### 3. Linear Invariance of Mahler Volume and the Blaschke–Santaló Inequality -/

section BlaschkeSantaloInequality

open PaperLib.ConvexBody (mapCLM coe_mapCLM)

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuous linear equivalence preserves $0 \in \mathrm{int}(K)$ under
`PaperLib.ConvexBody.mapCLM`. -/
theorem zero_mem_interior_mapCLM_equiv (T : E ≃L[ℝ] E) {K : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (mapCLM T.toContinuousLinearMap K : Set E) := by
  rw [coe_mapCLM]; change (0 : E) ∈ interior (T.toHomeomorph '' (K : Set E))
  rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK0, map_zero T⟩

private lemma zero_mem_interior_smul_pos {K : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c) :
    (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E) := by
  rw [coe_smul]
  exact mem_interior.mpr ⟨c • interior (K : Set E), Set.smul_set_mono interior_subset,
    isOpen_interior.smul₀ hc.ne', ⟨0, hK0, smul_zero c⟩⟩

private lemma polarBody_smul_pos {K : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c) :
    (c • K).polarBody (zero_mem_interior_smul_pos hK0 hc) = c⁻¹ • K.polarBody hK0 :=
  ConvexBody.ext <| by
    rw [coe_polarBody, coe_smul, coe_smul, coe_polarBody, InnerProductSpace.oneSidedPolar_smul hc]

end GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polarity under a continuous linear equivalence:
$(T(K))^\circ = (T^\dagger)^{-1}(K^\circ)$. -/
theorem polarBody_mapCLM_equiv (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) :
    (mapCLM T.toContinuousLinearMap K).polarBody (zero_mem_interior_mapCLM_equiv T hK0) =
      mapCLM T.adjointEquiv.symm.toContinuousLinearMap (K.polarBody hK0) := by
  apply ConvexBody.ext; ext y
  rw [coe_polarBody, coe_mapCLM, InnerProductSpace.mem_oneSidedPolar]
  constructor
  · intro hy; refine ⟨T.adjointEquiv y, ?_, T.adjointEquiv.symm_apply_apply y⟩
    rw [SetLike.mem_coe, mem_polarBody]; intro x hx
    simpa [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_right] using
      hy (T x) ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩ _ ⟨x₀, hx₀, rfl⟩
    calc ⟪T x₀, T.adjointEquiv.symm z⟫_ℝ
        = ⟪x₀, T.toContinuousLinearMap.adjoint (T.adjointEquiv.symm z)⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap x₀ _).symm
      _ = ⟪x₀, z⟫_ℝ := by
          rw [← ContinuousLinearEquiv.adjointEquiv_apply, T.adjointEquiv.apply_symm_apply]
      _ ≤ 1 := mem_polarBody.mp hz x₀ hx₀

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- **Linear Invariance of the Mahler Volume Product**: for every continuous linear equivalence
$T \colon E \simeq_L E$ and every convex body $K$ with $0 \in \mathrm{int}(K)$,
$\mathrm{vol}(T(K))\,\mathrm{vol}((T(K))^\circ) = \mathrm{vol}(K)\,\mathrm{vol}(K^\circ)$. -/
theorem volume_mul_volume_polarBody_mapCLM_equiv (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (hK0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (mapCLM T.toContinuousLinearMap K : Set E) *
      volume.real ((mapCLM T.toContinuousLinearMap K).polarBody
        (zero_mem_interior_mapCLM_equiv T hK0) : Set E) =
      volume.real (K : Set E) * volume.real (K.polarBody hK0 : Set E) := by
  have hvol_map : ∀ (L : E ≃L[ℝ] E) (A : ConvexBody E),
      volume.real (mapCLM L.toContinuousLinearMap A : Set E) =
        |LinearMap.det L.toLinearMap| * volume.real (A : Set E) := fun L A ↦ by
    rw [coe_mapCLM, measureReal_def, measureReal_def,
      Measure.addHaar_image_continuousLinearMap volume L.toContinuousLinearMap (A : Set E),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]; rfl
  rw [polarBody_mapCLM_equiv T K hK0, hvol_map T K, hvol_map T.adjointEquiv.symm (K.polarBody hK0)]
  have hadj : T.adjointEquiv.symm.toLinearMap = LinearMap.adjoint T.symm.toLinearMap := by
    ext x; refine ext_inner_left ℝ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_right]; change ⟪y, T.adjointEquiv.symm x⟫_ℝ = ⟪T.symm y, x⟫_ℝ
    conv_lhs => rw [(T.apply_symm_apply y).symm]
    change ⟪T.toContinuousLinearMap (T.symm y), T.adjointEquiv.symm x⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap,
      ← ContinuousLinearEquiv.adjointEquiv_apply, T.adjointEquiv.apply_symm_apply]
  have hdet_mul : |LinearMap.det T.toLinearMap| *
      |LinearMap.det T.adjointEquiv.symm.toLinearMap| = 1 := by
    rw [hadj, LinearMap.det_adjoint, RCLike.star_def, conj_trivial, ← abs_mul, ← LinearMap.det_comp]
    have hcomp : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x; exact T.apply_symm_apply x
    rw [hcomp, LinearMap.det_id, abs_one]
  calc (|LinearMap.det T.toLinearMap| * volume.real (K : Set E)) *
        (|LinearMap.det T.adjointEquiv.symm.toLinearMap| *
          volume.real (K.polarBody hK0 : Set E))
      = (|LinearMap.det T.toLinearMap| *
          |LinearMap.det T.adjointEquiv.symm.toLinearMap|) *
        (volume.real (K : Set E) * volume.real (K.polarBody hK0 : Set E)) := by ring
    _ = volume.real (K : Set E) * volume.real (K.polarBody hK0 : Set E) := by
        rw [hdet_mul, one_mul]

private lemma volume_real_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    volume.real ((c • K : ConvexBody E) : Set E) =
      c ^ finrank ℝ E * volume.real (K : Set E) := by
  rw [coe_smul, measureReal_def, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _), ← measureReal_def]

/-- **The Blaschke–Santaló Inequality**: for every origin-symmetric convex body $K$ in a
finite-dimensional real inner product space $E$ with $0 \in \mathrm{int}(K)$,
$\mathrm{vol}(K)\,\mathrm{vol}(K^\circ) \le \mathrm{vol}(B_1)^2$. -/
theorem volume_mul_volume_polarBody_le {K : ConvexBody E}
    (hK_symm : K.IsOriginSymmetric) (hK0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K : Set E) * volume.real (K.polarBody hK0 : Set E) ≤
      volume.real (Metric.closedBall (0 : E) 1) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · rw [measureReal_def, measureReal_def, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton K.nonempty,
      TauCeti.volume_eq_one_of_subsingleton (K.polarBody hK0).nonempty,
      TauCeti.volume_eq_one_of_subsingleton (Metric.nonempty_closedBall.mpr zero_le_one)]
    norm_num
  · set d := finrank ℝ E
    have hd_ne : d ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
    have hB_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
      ENNReal.toReal_pos
        ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne'
        Metric.isBounded_closedBall.measure_lt_top.ne
    have hK_pos : 0 < volume.real (K : Set E) :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume ⟨0, hK0⟩).trans_le (measure_mono interior_subset)).ne'
        K.isCompact.measure_lt_top.ne
    set c : ℝ := (volume.real (Metric.closedBall (0 : E) 1) / volume.real (K : Set E)) ^
      ((d : ℝ)⁻¹)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hB_pos hK_pos) _
    have hc_pow : c ^ d = volume.real (Metric.closedBall (0 : E) 1) / volume.real (K : Set E) :=
      Real.rpow_inv_natCast_pow (div_nonneg hB_pos.le hK_pos.le) hd_ne
    set K₁ : ConvexBody E := c • K
    have hK₁_symm : K₁.IsOriginSymmetric := isOriginSymmetric_smul hK_symm c
    have hK₁0 : (0 : E) ∈ interior (K₁ : Set E) := zero_mem_interior_smul_pos hK0 hc_pos
    have hK₁_vol : volume.real (K₁ : Set E) = volume.real (Metric.closedBall (0 : E) 1) := by
      rw [volume_real_smul_nonneg hc_pos.le K, hc_pow, div_mul_cancel₀ _ hK_pos.ne']
    have hprod_eq : volume.real (K : Set E) * volume.real (K.polarBody hK0 : Set E) =
        volume.real (K₁ : Set E) * volume.real (K₁.polarBody hK₁0 : Set E) := by
      rw [polarBody_smul_pos hK0 hc_pos, volume_real_smul_nonneg hc_pos.le K,
        volume_real_smul_nonneg (inv_nonneg.mpr hc_pos.le) (K.polarBody hK0), inv_pow]
      field_simp [pow_ne_zero d hc_pos.ne']
    suffices hle : volume.real (K₁.polarBody hK₁0 : Set E) ≤
        volume.real (Metric.closedBall (0 : E) 1) by
      rw [hprod_eq, hK₁_vol, sq]; exact mul_le_mul_of_nonneg_left hle hB_pos.le
    have hbound : ∀ ε ∈ Ioo (0 : ℝ) 1,
        volume.real (K₁.polarBody hK₁0 : Set E) ≤
          (1 - ε)⁻¹ ^ d * volume.real (Metric.closedBall (0 : E) 1) := by
      rintro ε ⟨hε0, hε1⟩
      obtain ⟨m, u, -, hlo, -⟩ :=
        exists_iteratedSteinerSymmetral_sandwich_of_dense (T := Set.univ) dense_univ hK₁_vol
          hε0 hε1
      set L := K₁.iteratedSteinerSymmetral u m
      have hL0 : (0 : E) ∈ interior (L : Set E) :=
        zero_mem_interior_iteratedSteinerSymmetral hK₁0 u m
      have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε1
      have hpolar_le : L.polarBody hL0 ≤ closedBall (0 : E) _ (inv_nonneg.mpr h1mε_pos.le) := by
        rwa [← polarBody_closedBall h1mε_pos,
          polarBody_le_polarBody_iff hL0 (zero_mem_interior_closedBall h1mε_pos)]
      have hcb_smul : (closedBall (0 : E) _ (inv_nonneg.mpr h1mε_pos.le) : Set E) =
          (1 - ε)⁻¹ • Metric.closedBall (0 : E) 1 := by
        ext x
        rw [coe_closedBall, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h1mε_pos.ne'), inv_inv,
          mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg h1mε_pos.le, ← le_inv_mul_iff₀ h1mε_pos, mul_one]
      calc volume.real (K₁.polarBody hK₁0 : Set E)
          ≤ volume.real (L.polarBody hL0 : Set E) :=
            volume_polarBody_le_iteratedSteinerSymmetral hK₁_symm hK₁0 u m
        _ ≤ volume.real (closedBall (0 : E) _ (inv_nonneg.mpr h1mε_pos.le) : Set E) :=
            measureReal_mono hpolar_le
              (closedBall (0 : E) _ (inv_nonneg.mpr h1mε_pos.le)).isCompact.measure_lt_top.ne
        _ = (1 - ε)⁻¹ ^ d * volume.real (Metric.closedBall (0 : E) 1) := by
            rw [hcb_smul, measureReal_def,
              Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr h1mε_pos.le),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg
                (inv_nonneg.mpr h1mε_pos.le) _), ← measureReal_def]
    have hc0 : ContinuousAt
        (fun ε : ℝ ↦ (1 - ε)⁻¹ ^ d * volume.real (Metric.closedBall (0 : E) 1)) 0 :=
      (((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).pow d).mul continuousAt_const
    have htend : Tendsto
        (fun ε : ℝ ↦ (1 - ε)⁻¹ ^ d * volume.real (Metric.closedBall (0 : E) 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (volume.real (Metric.closedBall (0 : E) 1))) := by
      have h0 := hc0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa using h0
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using hbound ε hε

end Measure

end BlaschkeSantaloInequality

/-! ### 4. $\ell_2$-Suspension, Polarity Duality, and Volume Scaling -/

section L2Suspension

private def initCoord {n : ℕ} : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)
    map_add' := fun _ _ ↦ by ext i; rfl
    map_smul' := fun _ _ ↦ by ext i; rfl
    cont := by
      change Continuous (WithLp.toLp 2 ∘ (fun p : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ p i.castSucc) ∘
        WithLp.ofLp)
      exact (PiLp.continuous_toLp 2 _).comp
        ((continuous_pi fun i ↦ continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _)) }

private def snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℝ) (fun i ↦ x i) z)

private lemma initCoord_snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    initCoord (snocCoord x z) = x := by ext i; simp [initCoord, snocCoord]

private lemma lastCoord_snocCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    (snocCoord x z) (Fin.last n) = z := by simp [snocCoord]

private lemma snocCoord_initCoord_last {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    snocCoord (initCoord p) (p (Fin.last n)) = p := by
  ext i; exact congrFun (Fin.snoc_init_self (WithLp.ofLp p)) i

private lemma snocCoord_add {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : ℝ) :
    snocCoord (x₁ + x₂) (z₁ + z₂) = snocCoord x₁ z₁ + snocCoord x₂ z₂ := by
  ext i; refine Fin.lastCases (by simp [lastCoord_snocCoord]) (fun j ↦ ?_) i
  change (initCoord (snocCoord (x₁ + x₂) (z₁ + z₂))) j =
    (initCoord (snocCoord x₁ z₁ + snocCoord x₂ z₂)) j
  rw [initCoord_snocCoord, map_add, initCoord_snocCoord, initCoord_snocCoord]

private lemma snocCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    snocCoord (c • x) (c * z) = c • snocCoord x z := by
  ext i; refine Fin.lastCases (by simp [lastCoord_snocCoord]) (fun j ↦ ?_) i
  change (initCoord (snocCoord (c • x) (c * z))) j = (initCoord (c • snocCoord x z)) j
  rw [initCoord_snocCoord, map_smul, initCoord_snocCoord]

private lemma snocCoord_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    snocCoord (-x) (-z) = -snocCoord x z := by simpa using snocCoord_smul (-1) x z

private lemma snocCoord_zero {n : ℕ} : snocCoord (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  simpa using snocCoord_smul 0 0 0

private lemma inner_eq_initCoord_add_last {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, q⟫_ℝ = ⟪initCoord p, initCoord q⟫_ℝ + p (Fin.last n) * q (Fin.last n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial]; congr 1; ring

private lemma norm_sq_eq_initCoord_add_last {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖p‖ ^ 2 = ‖initCoord p‖ ^ 2 + (p (Fin.last n)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_initCoord_add_last, sq]

private def snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun q := WithLp.toLp 2 (initCoord q, q (Fin.last n))
  map_add' _ _ := snocCoord_add _ _ _ _
  map_smul' c _ := snocCoord_smul c _ _
  left_inv p := by
    apply (WithLp.ofLp_injective 2); ext : 1
    · exact initCoord_snocCoord _ _
    · exact lastCoord_snocCoord _ _
  right_inv := snocCoord_initCoord_last
  norm_map' p := by
    change ‖snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ = ‖p‖
    have hsq : ‖snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_eq_initCoord_add_last, initCoord_snocCoord, lastCoord_snocCoord,
        WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (snocCoord (WithLp.ofLp p).1 (WithLp.ofLp p).2), norm_nonneg p]

private lemma measurePreserving_snocProd (n : ℕ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ snocCoord p.1 p.2)
      (volume.prod volume) volume :=
  (snocLinearIsometryEquiv n).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) ℝ)

private lemma continuous_gauge_of_zero_mem_interior {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [show gauge (K : Set (EuclideanSpace ℝ (Fin n))) = (K.polarBody hK0).innerSupportFun from
    funext (K.gauge_eq_innerSupportFun_polarBody hK0)]
  exact (K.polarBody hK0).continuous_innerSupportFun

private lemma l2Suspension_props {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1} ∧
      IsCompact {p : EuclideanSpace ℝ (Fin (n + 1)) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1} ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior {p : EuclideanSpace ℝ (Fin (n + 1)) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1} := by
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1}
  have hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) ↦
      gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 + (p (Fin.last n)) ^ 2) :=
    (((continuous_gauge_of_zero_mem_interior K hK0).comp initCoord.continuous).pow 2).add
      ((PiLp.continuous_apply 2 _ (Fin.last n)).pow 2)
  have habs : Absorbent ℝ (K : Set (EuclideanSpace ℝ (Fin n))) :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK0)
  have hconv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord (a • p + b • q)) ^ 2 +
      ((a • p + b • q) (Fin.last n)) ^ 2 ≤ 1
    change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 +
      (p (Fin.last n)) ^ 2 ≤ 1 at hp
    change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord q) ^ 2 +
      (q (Fin.last n)) ^ 2 ≤ 1 at hq
    set gp := gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p)
    set gq := gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord q)
    set zp := p (Fin.last n); set zq := q (Fin.last n)
    have hgsub : gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord (a • p + b • q)) ≤
        a * gp + b * gq := by
      rw [map_add, map_smul, map_smul]
      calc gauge (K : Set (EuclideanSpace ℝ (Fin n))) (a • initCoord p + b • initCoord q)
          ≤ gauge (K : Set (EuclideanSpace ℝ (Fin n))) (a • initCoord p) +
              gauge (K : Set (EuclideanSpace ℝ (Fin n))) (b • initCoord q) :=
            gauge_add_le K.convex habs _ _
        _ = a * gp + b * gq := by
            rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
    have hsq_le := pow_le_pow_left₀ (gauge_nonneg _) hgsub 2
    have hprod_le : gp * gq + zp * zq ≤ 1 := by
      nlinarith [hp, hq, sq_nonneg (gp - gq), sq_nonneg (zp - zq)]
    rw [show (a • p + b • q) (Fin.last n) = a * zp + b * zq by simp [zp, zq]]
    calc gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord (a • p + b • q)) ^ 2 +
            (a * zp + b * zq) ^ 2
        ≤ (a * gp + b * gq) ^ 2 + (a * zp + b * zq) ^ 2 := by linarith
      _ = a ^ 2 * (gp ^ 2 + zp ^ 2) + b ^ 2 * (gq ^ 2 + zq ^ 2) +
            2 * a * b * (gp * gq + zp * zq) := by ring
      _ ≤ a ^ 2 * 1 + b ^ 2 * 1 + 2 * a * b * 1 := by
            nlinarith [mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]
      _ = (a + b) ^ 2 := by ring
      _ = 1 := by rw [hab, one_pow]
  have h0int : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior S := by
    refine mem_interior.mpr ⟨{p | gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 +
        (p (Fin.last n)) ^ 2 < 1}, fun p (hp : _ < 1) ↦ le_of_lt hp,
      isOpen_lt hf_cont continuous_const, by simp⟩
  have hbdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall 0
    set R' : ℝ := max R 1
    have hK_sub : (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (R' ^ 2 + 1), fun p hp ↦ ?_⟩
    change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 +
      (p (Fin.last n)) ^ 2 ≤ 1 at hp
    have hg_le : gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ≤ 1 := by
      nlinarith [gauge_nonneg (s := (K : Set (EuclideanSpace ℝ (Fin n)))) (initCoord p),
        sq_nonneg (p (Fin.last n))]
    have hx_mem : initCoord p ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := by
      have hcl := (gauge_le_one_iff_mem_closure K.convex
        (mem_interior_iff_mem_nhds.mp hK0)).mp hg_le
      rwa [K.isClosed.closure_eq] at hcl
    have hx_norm : ‖initCoord p‖ ≤ R' := mem_closedBall_zero_iff.mp (hK_sub hx_mem)
    exact Real.le_sqrt_of_sq_le (by
      rw [norm_sq_eq_initCoord_add_last]
      nlinarith [norm_nonneg (initCoord p),
        gauge_nonneg (s := (K : Set (EuclideanSpace ℝ (Fin n)))) (initCoord p)])
  exact ⟨hconv, Metric.isCompact_of_isClosed_isBounded (isClosed_le hf_cont continuous_const) hbdd,
    h0int⟩

/-- The **$\ell_2$-suspension** $\widetilde{K} \subseteq \mathbb{R}^{n+1}$ of a convex body
$K \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(K)$, defined by
$\{p \in \mathbb{R}^{n+1} \mid \|p_{\mathrm{init}}\|_K^2 + p_n^2 \le 1\}$. -/
def l2Suspension {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {p : EuclideanSpace ℝ (Fin (n + 1)) |
    gauge (K : Set (EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1}
  convex' := by exact (l2Suspension_props K hK0).1
  isCompact' := by exact (l2Suspension_props K hK0).2.1
  nonempty' := by exact ⟨0, interior_subset (l2Suspension_props K hK0).2.2⟩

/-- Definitional unfolding of `ConvexBody.l2Suspension`. -/
theorem l2Suspension_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (K.l2Suspension hK0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {p : EuclideanSpace ℝ (Fin (n + 1)) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 +
            (p (Fin.last n)) ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem coe_l2Suspension {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (K.l2Suspension hK0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {p : EuclideanSpace ℝ (Fin (n + 1)) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 +
            (p (Fin.last n)) ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_l2Suspension {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))}
    {p : EuclideanSpace ℝ (Fin (n + 1))} :
    p ∈ K.l2Suspension hK0 ↔
      gauge (K : Set (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) ^ 2 +
        (p (Fin.last n)) ^ 2 ≤ 1 := Iff.rfl

/-- The origin belongs to the interior of `K.l2Suspension hK0`. -/
theorem zero_mem_interior_l2Suspension {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      interior (K.l2Suspension hK0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (l2Suspension_props K hK0).2.2

/-- If $K$ is origin-symmetric, then its $\ell_2$-suspension `K.l2Suspension hK0` is also
origin-symmetric. -/
theorem IsOriginSymmetric.l2Suspension {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_symm : K.IsOriginSymmetric)
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (K.l2Suspension hK0).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro p hp; rw [mem_l2Suspension] at hp ⊢
  have hinit_neg : WithLp.toLp 2 (fun i : Fin n ↦ (-p) i.castSucc) =
      -(WithLp.toLp 2 (fun i : Fin n ↦ p i.castSucc)) := by ext i; rfl
  rwa [hinit_neg, gauge_neg (fun _ hx ↦ hK_symm.neg_mem hx), PiLp.neg_apply, neg_sq]

/-- The $\ell_2$-suspension of the $n$-dimensional unit closed ball is the $(n+1)$-dimensional
unit closed ball. -/
@[simp, grind =]
theorem l2Suspension_closedBall_one (n : ℕ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).l2Suspension
        (zero_mem_interior_closedBall zero_lt_one) =
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 zero_le_one := by
  apply ConvexBody.ext; ext p
  rw [coe_l2Suspension, coe_closedBall, coe_closedBall, mem_ofPred_eq,
    gauge_closedBall zero_le_one, div_one]
  change ‖initCoord p‖ ^ 2 + (p (Fin.last n)) ^ 2 ≤ 1 ↔ p ∈ Metric.closedBall 0 1
  rw [← norm_sq_eq_initCoord_add_last, mem_closedBall_zero_iff]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg p], fun h ↦ by nlinarith [norm_nonneg p]⟩

private lemma inner_le_gauge_mul_innerSupportFun {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ ≤ gauge (K : Set (EuclideanSpace ℝ (Fin n))) x * K.innerSupportFun y := by
  by_cases hx : x = 0
  · simp [hx]
  · have hgx : 0 < gauge (K : Set (EuclideanSpace ℝ (Fin n))) x := (K.gauge_pos_iff hK0).mpr hx
    have hx_mem : (gauge (K : Set (EuclideanSpace ℝ (Fin n))) x)⁻¹ • x ∈ K := by
      have hsmul := (K.gauge_le_iff_mem_smul hK0 hgx).mp le_rfl
      rwa [Set.mem_smul_set_iff_inv_smul_mem₀ hgx.ne'] at hsmul
    have hle := K.inner_le_innerSupportFun y hx_mem
    rw [real_inner_smul_left, inv_mul_le_iff₀ hgx] at hle; linarith

/-- **Polarity Duality for $\ell_2$-Suspension**: for every convex body $K \subseteq \mathbb{R}^n$
with $0 \in \mathrm{int}(K)$, $(\widetilde{K})^\circ = \widetilde{K^\circ}$. -/
@[simp, grind =]
theorem polarBody_l2Suspension {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (K.l2Suspension hK0).polarBody (zero_mem_interior_l2Suspension K hK0) =
      (K.polarBody hK0).l2Suspension (K.zero_mem_interior_polarBody hK0) := by
  apply ConvexBody.ext; ext q
  change q ∈ (K.l2Suspension hK0).polarBody (zero_mem_interior_l2Suspension K hK0) ↔
    q ∈ (K.polarBody hK0).l2Suspension (K.zero_mem_interior_polarBody hK0)
  rw [mem_polarBody, mem_l2Suspension, K.gauge_polarBody_eq_innerSupportFun hK0]
  change (∀ p ∈ K.l2Suspension hK0, ⟪p, q⟫_ℝ ≤ 1) ↔
    K.innerSupportFun (initCoord q) ^ 2 + (q (Fin.last n)) ^ 2 ≤ 1
  set y := initCoord q; set w := q (Fin.last n)
  constructor
  · intro hq
    set a := K.innerSupportFun y
    have ha0 : 0 ≤ a := by simpa [a] using K.inner_le_innerSupportFun y (interior_subset hK0)
    set s := Real.sqrt (a ^ 2 + w ^ 2)
    have hs_sq : s ^ 2 = a ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    rcases (Real.sqrt_nonneg (a ^ 2 + w ^ 2)).eq_or_lt with hs0 | hs_pos
    · have hs_eq0 : s = 0 := hs0.symm; nlinarith [hs_sq, hs_eq0]
    · obtain ⟨x₀, hx₀, hx₀y⟩ := K.exists_mem_inner_eq_innerSupportFun y
      have hgx₀ : gauge (K : Set (EuclideanSpace ℝ (Fin n))) x₀ ≤ 1 :=
        (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp hK0)).mpr
          (subset_closure hx₀)
      let p : EuclideanSpace ℝ (Fin (n + 1)) := snocCoord ((a / s) • x₀) (w / s)
      have hp_mem : p ∈ K.l2Suspension hK0 := by
        rw [mem_l2Suspension]
        change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 +
          (p (Fin.last n)) ^ 2 ≤ 1
        rw [show initCoord p = (a / s) • x₀ from initCoord_snocCoord _ _,
          show p (Fin.last n) = w / s from lastCoord_snocCoord _ _,
          gauge_smul_of_nonneg (div_nonneg ha0 hs_pos.le), smul_eq_mul]
        have hgx₀_sq : gauge (K : Set (EuclideanSpace ℝ (Fin n))) x₀ ^ 2 ≤ 1 := by
          nlinarith [gauge_nonneg (s := (K : Set (EuclideanSpace ℝ (Fin n)))) x₀]
        calc ((a / s) * gauge (K : Set (EuclideanSpace ℝ (Fin n))) x₀) ^ 2 + (w / s) ^ 2
            = (a ^ 2 * gauge (K : Set (EuclideanSpace ℝ (Fin n))) x₀ ^ 2 + w ^ 2) / s ^ 2 := by ring
          _ ≤ (a ^ 2 * 1 + w ^ 2) / s ^ 2 := by gcongr
          _ = 1 := by rw [mul_one, ← hs_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
      have hpq := hq p hp_mem
      rw [inner_eq_initCoord_add_last, show initCoord p = (a / s) • x₀ from initCoord_snocCoord _ _,
        show p (Fin.last n) = w / s from lastCoord_snocCoord _ _,
        real_inner_smul_left, hx₀y] at hpq
      have hval : (a / s) * a + (w / s) * w = s := by
        calc (a / s) * a + (w / s) * w = (a ^ 2 + w ^ 2) / s := by ring
          _ = s ^ 2 / s := by rw [hs_sq]
          _ = s := by field_simp [hs_pos.ne']
      nlinarith [hs_sq, hs_pos, hpq, hval]
  · intro hqw p hp; rw [mem_l2Suspension] at hp
    change gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) ^ 2 +
      (p (Fin.last n)) ^ 2 ≤ 1 at hp
    rw [inner_eq_initCoord_add_last]
    have h1 := inner_le_gauge_mul_innerSupportFun K hK0 (initCoord p) y
    nlinarith [sq_nonneg (gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord p) -
      K.innerSupportFun y), sq_nonneg (p (Fin.last n) - w)]

/-- **Volume Scaling of the $\ell_2$-Suspension**: for every convex body $K \subseteq \mathbb{R}^n$
with $0 \in \mathrm{int}(K)$,
$\mathrm{vol}_{n+1}(\widetilde{K}) = \bigl(\int_{[-1, 1]} (1 - z^2)^{n/2}\,dz\bigr)\,
\mathrm{vol}_n(K)$. -/
theorem volume_l2Suspension {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    volume.real (K.l2Suspension hK0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (∫ z in Icc (-1 : ℝ) 1, (1 - z ^ 2) ^ ((n : ℝ) / 2)) *
        volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ snocCoord p.1 p.2
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := measurePreserving_snocProd n
  have hmeas_pre : MeasurableSet (Φ ⁻¹' (K.l2Suspension hK0 : Set _)) :=
    (K.l2Suspension hK0).isClosed.measurableSet.preimage hmp.measurable
  have hvol : volume (K.l2Suspension hK0 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      ∫⁻ z : ℝ, volume {x : EuclideanSpace ℝ (Fin n) |
        gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 + z ^ 2 ≤ 1} := by
    rw [← hmp.measure_preimage (K.l2Suspension hK0).isClosed.measurableSet.nullMeasurableSet,
      Measure.prod_apply_symm hmeas_pre]
    congr 1 with z; congr 1; ext x
    simp only [mem_preimage, SetLike.mem_coe, mem_l2Suspension, mem_ofPred_eq, Φ]
    change (gauge (K : Set (EuclideanSpace ℝ (Fin n))) (initCoord (snocCoord x z)) ^ 2 +
      (snocCoord x z (Fin.last n)) ^ 2 ≤ 1) ↔ _
    rw [initCoord_snocCoord, lastCoord_snocCoord]
  have hslice : ∀ z : ℝ,
      volume {x : EuclideanSpace ℝ (Fin n) |
          gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 + z ^ 2 ≤ 1} =
        (Icc (-1 : ℝ) 1).indicator
          (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ ((n : ℝ) / 2))) z *
            volume (K : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z; by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · have hz_sq : 0 ≤ 1 - z ^ 2 := by rw [mem_Icc] at hz; nlinarith [hz.1, hz.2]
      let r := Real.sqrt (1 - z ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hset : {x : EuclideanSpace ℝ (Fin n) |
            gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 + z ^ 2 ≤ 1} =
          r • (K : Set (EuclideanSpace ℝ (Fin n))) := by
        have h1 : {x : EuclideanSpace ℝ (Fin n) |
              gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 + z ^ 2 ≤ 1} =
            {x : EuclideanSpace ℝ (Fin n) |
              gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ≤ r} := by
          ext x; simp only [mem_ofPred_eq]
          exact ⟨fun h ↦ Real.le_sqrt_of_sq_le (by linarith),
            fun h ↦ by
              have hsq := Real.sq_sqrt hz_sq
              nlinarith [gauge_nonneg (s := (K : Set (EuclideanSpace ℝ (Fin n)))) x]⟩
        rw [h1, TauCeti.setOfPred_gauge_le_eq_closure_smul K.convex
          ((NormedSpace.isVonNBounded_iff ℝ).mpr K.isBounded)
          (mem_interior_iff_mem_nhds.mp hK0) hr0, (K.isCompact.smul r).isClosed.closure_eq]
      have hr_pow : r ^ n = (1 - z ^ 2) ^ ((n : ℝ) / 2) := by
        dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz_sq]; congr 1; ring
      rw [hset, indicator_of_mem hz, Measure.addHaar_smul_of_nonneg volume hr0,
        finrank_euclideanSpace_fin, hr_pow]
    · have hz_gt : 1 < z ^ 2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hz; rcases hz with h | h <;> nlinarith
      have hempty : {x : EuclideanSpace ℝ (Fin n) |
          gauge (K : Set (EuclideanSpace ℝ (Fin n))) x ^ 2 + z ^ 2 ≤ 1} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro h
        nlinarith [sq_nonneg (gauge (K : Set (EuclideanSpace ℝ (Fin n))) x)]
      rw [hempty, measure_empty, indicator_of_notMem hz, zero_mul]
  have hint_f : IntegrableOn (fun z : ℝ ↦ (1 - z ^ 2) ^ ((n : ℝ) / 2)) (Icc (-1 : ℝ) 1) :=
    (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id.pow 2))
      fun _ _ ↦ Or.inr (by positivity)).integrableOn_compact isCompact_Icc
  have hnn_f : ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 - z ^ 2) ^ ((n : ℝ) / 2) := fun z hz ↦ by
    rw [mem_Icc] at hz; exact Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _
  have hmeas_ind : Measurable
      ((Icc (-1 : ℝ) 1).indicator fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ ((n : ℝ) / 2))) :=
    (Measurable.ennreal_ofReal
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator measurableSet_Icc
  rw [measureReal_def, hvol, lintegral_congr hslice, lintegral_mul_const _ hmeas_ind,
    lintegral_indicator measurableSet_Icc, ENNReal.toReal_mul, ← measureReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hint_f ((ae_restrict_mem measurableSet_Icc).mono hnn_f),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hnn_f)]

end L2Suspension

end ConvexBody

end
