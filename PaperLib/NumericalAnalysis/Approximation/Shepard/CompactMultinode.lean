module

public import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compact Multinode Shepard Operator and Weighted Renormalization

Local support geometry, covering theory, unnormalized and positive-scalar-weighted compact
multinode Shepard (CMS) partitions of unity, nodal continuity, off-node $C^{\lceil\mu\rceil - 1}$
regularity, convex-hull bounds, polynomial reproduction, and boundary sharpness witnesses on
`EuclideanSpace ℝ (Fin s)`.

## Main declarations

* **Stencil supports and active sets**: `Shepard.stencilRadius`, `Shepard.stencilSupport`,
  `Shepard.interior_stencilSupport`, `Shepard.barycentric_ball_of_mem_stencilSupport`,
  `Shepard.activeStencils`, `Shepard.IsCovered`.
* **Coverage theory**: `Shepard.mem_interior_stencilSupport_of_nearest`,
  `Shepard.coverage_of_fillDistance_lt`, `Shepard.isCovered_of_fillDistance_lt`.
* **Unnormalized CMS weights and nodal limits**: `Shepard.cmsUnnormWeight`,
  `Shepard.cmsUnnormWeight_pos_iff`, `Shepard.cmsUnnormWeight_le_prod_norm_rpow`,
  `Shepard.cmsUnnormWeight_ge_of_margin`, `Shepard.cmsUnnormWeight_ge_of_margin_div`,
  `Shepard.cmsNodeLimitWeight`, `Shepard.tendsto_norm_rpow_mul_cmsUnnormWeight_mem`,
  `Shepard.tendsto_norm_rpow_mul_cmsUnnormWeight_not_mem`, `Shepard.contDiffAt_cmsUnnormWeight`,
  `Shepard.contDiffOn_cmsUnnormWeight`.
* **Weighted and linear CMS operators**: `Shepard.weightedCmsWeight`, `Shepard.cmsWeight`,
  `Shepard.weightedCmsOp`, `Shepard.cmsOp`, `Shepard.sum_weightedCmsWeight_active_eq_one`,
  `Shepard.sum_weightedCmsWeight_eq_one`, `Shepard.tendsto_weightedCmsWeight_node`,
  `Shepard.tendsto_weightedCmsOp_node`, `Shepard.contDiffOn_weightedCmsWeight`,
  `Shepard.contDiffOn_weightedCmsOp`, `Shepard.min_le_weightedCmsOp_and_le_max`,
  `Shepard.weightedCmsOp_polyInterp_reproduce`, `Shepard.cmsOp_polyInterp_reproduce`.
* **Witnesses**: `Shepard.coverage_of_fillDistance_lt_witness`,
  `Shepard.not_covered_of_eq_fillDistance_witness`,
  `Shepard.weightedCmsWeight_even_not_contDiffAt_boundary_witness`,
  `Shepard.cmsWeight_even_not_contDiffAt_boundary_witness`.
-/

@[expose] public section

open Filter Set Function
open scoped Topology

namespace Shepard

/-! ### 1. Stencil Support Radii, Closed Supports, Interiors, and Active Sets -/

section StencilSupport

variable {s : ℕ}

/-- Support radius $R_\tau = \mathrm{diam}(\tau) + h$ for a stencil $\tau$ and bound $h$. -/
noncomputable def stencilRadius (h : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) : ℝ :=
  Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) + h

/-- Definitional formula for `Shepard.stencilRadius`. -/
theorem stencilRadius_def (h : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    stencilRadius h τ = Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) + h := rfl

/-- Positivity of `stencilRadius` when $h > 0$. -/
theorem stencilRadius_pos {h : ℝ} (hh : 0 < h) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    0 < stencilRadius h τ := by
  rw [stencilRadius_def]; linarith [Metric.diam_nonneg (s := (τ : Set (EuclideanSpace ℝ (Fin s))))]

/-- Strict diameter bound $\mathrm{diam}(\tau) < R_\tau$ when $h > 0$. -/
theorem diam_lt_stencilRadius {h : ℝ} (hh : 0 < h) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) < stencilRadius h τ := by
  rw [stencilRadius_def]; linarith

/-- Upper bound $R_\tau \le (c_1 + 1) h$ when $\mathrm{diam}(\tau) \le c_1 h$. -/
theorem stencilRadius_le {c₁ h : ℝ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hdiam : Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) ≤ c₁ * h) :
    stencilRadius h τ ≤ (c₁ + 1) * h := by
  rw [stencilRadius_def]; linarith

/-- Closed support $C_\tau = \bigcap_{y \in \tau} \overline{B(y, R)}$ of a stencil $\tau$. -/
noncomputable def stencilSupport (R : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    Set (EuclideanSpace ℝ (Fin s)) :=
  ⋂ y ∈ τ, Metric.closedBall y R

/-- Definitional formula for `Shepard.stencilSupport`. -/
theorem stencilSupport_def (R : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    stencilSupport R τ = ⋂ y ∈ τ, Metric.closedBall y R := rfl

/-- Membership characterization for `Shepard.stencilSupport`. -/
@[simp, grind =]
theorem mem_stencilSupport_iff {R : ℝ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    {x : EuclideanSpace ℝ (Fin s)} :
    x ∈ stencilSupport R τ ↔ ∀ y ∈ τ, ‖x - y‖ ≤ R := by
  simp [stencilSupport_def, Metric.mem_closedBall, dist_eq_norm]

/-- Every stencil support `stencilSupport R τ` is closed. -/
theorem isClosed_stencilSupport (R : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    IsClosed (stencilSupport R τ) := by
  rw [stencilSupport_def]
  exact isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall

private lemma interior_closedBall_euclidean (y : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    interior (Metric.closedBall y R) = Metric.ball y R := by
  cases s with
  | zero =>
    have hcb : Metric.closedBall y R = Set.univ := by
      ext z; simp [Metric.mem_closedBall, Subsingleton.elim z y, hR.le]
    have hb : Metric.ball y R = Set.univ := by
      ext z; simp [Metric.mem_ball, Subsingleton.elim z y, hR]
    rw [hcb, hb, interior_univ]
  | succ _ => exact interior_closedBall y hR.ne'

private lemma interior_finset_biInter {α β : Type*} [TopologicalSpace β]
    (u : Finset α) (f : α → Set β) :
    interior (⋂ a ∈ u, f a) = ⋂ a ∈ u, interior (f a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u _ ih => simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left,
      interior_inter, ih]

/-- For $R > 0$, the interior of `stencilSupport R τ` is $\bigcap_{y \in \tau} B(y, R)$. -/
theorem interior_stencilSupport {R : ℝ} (hR : 0 < R) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    interior (stencilSupport R τ) = ⋂ y ∈ τ, Metric.ball y R := by
  rw [stencilSupport_def, interior_finset_biInter]
  exact Set.iInter₂_congr fun y _ ↦ interior_closedBall_euclidean y hR

/-- Membership characterization for the interior of `stencilSupport R τ` when $R > 0$. -/
theorem mem_interior_stencilSupport_iff {R : ℝ} (hR : 0 < R)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} {x : EuclideanSpace ℝ (Fin s)} :
    x ∈ interior (stencilSupport R τ) ↔ ∀ y ∈ τ, ‖x - y‖ < R := by
  simp [interior_stencilSupport hR, Metric.mem_ball, dist_eq_norm]

/-- Barycentric ball inclusion: every $y \in C_\tau$ for nonempty $\tau$ satisfies
$\|y - a_\tau\| \le R$. -/
theorem barycentric_ball_of_mem_stencilSupport {R : ℝ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (hτ : τ.Nonempty) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ stencilSupport R τ) :
    ‖y - stencilBarycenter τ‖ ≤ R :=
  norm_sub_stencilBarycenter_le hτ (mem_stencilSupport_iff.mp hy)

/-- Set inclusion `stencilSupport R τ ⊆ Metric.closedBall (stencilBarycenter τ) R` for
nonempty $\tau$. -/
theorem stencilSupport_subset_closedBall_barycenter {R : ℝ}
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hτ : τ.Nonempty) :
    stencilSupport R τ ⊆ Metric.closedBall (stencilBarycenter τ) R := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact barycentric_ball_of_mem_stencilSupport hτ hy

section ActiveStencils

variable {κ : Type*} [Fintype κ]

/-- Active stencil index set $J_x = \{j \in \kappa : x \in \mathrm{int}(C_j)\}$ at $x$. -/
noncomputable def activeStencils (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦ x ∈ interior (stencilSupport (R j) (τ j))

/-- Definitional formula for `Shepard.activeStencils`. -/
theorem activeStencils_def (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    activeStencils τ R x = (by classical
      exact Finset.univ.filter fun j ↦ x ∈ interior (stencilSupport (R j) (τ j))) := rfl

/-- Membership characterization for `Shepard.activeStencils`. -/
@[simp, grind =]
theorem mem_activeStencils_iff {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {j : κ} :
    j ∈ activeStencils τ R x ↔ x ∈ interior (stencilSupport (R j) (τ j)) := by
  classical simp [activeStencils_def]

/-- Distance characterization of active stencil membership when $R_j > 0$. -/
theorem mem_activeStencils_iff_forall_lt {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {j : κ} (hRj : 0 < R j) :
    j ∈ activeStencils τ R x ↔ ∀ y ∈ τ j, ‖x - y‖ < R j := by
  rw [mem_activeStencils_iff, mem_interior_stencilSupport_iff hRj]

/-- Every active stencil at $x$ contains $x$ in its closed support. -/
theorem mem_stencilSupport_of_mem_activeStencils {τ : κ → Finset (EuclideanSpace ℝ (Fin s))}
    {R : κ → ℝ} {x : EuclideanSpace ℝ (Fin s)} {j : κ} (hj : j ∈ activeStencils τ R x) :
    x ∈ stencilSupport (R j) (τ j) :=
  interior_subset (mem_activeStencils_iff.mp hj)

/-- Covering predicate at $x$: at least one stencil is active at $x$, i.e. $J_x \ne \emptyset$. -/
def IsCovered (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : Prop :=
  (activeStencils τ R x).Nonempty

/-- Definitional formula for `Shepard.IsCovered`. -/
theorem isCovered_def (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    IsCovered τ R x = (activeStencils τ R x).Nonempty := rfl

/-- Existential characterization of `Shepard.IsCovered`. -/
@[simp, grind =]
theorem isCovered_iff {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ}
    {x : EuclideanSpace ℝ (Fin s)} :
    IsCovered τ R x ↔ ∃ j : κ, x ∈ interior (stencilSupport (R j) (τ j)) := by
  simp [isCovered_def, Finset.Nonempty]

end ActiveStencils

end StencilSupport

/-! ### 2. Coverage Lemma -/

section Coverage

variable {s : ℕ}

/-- Pointwise coverage from a nearest data site: if $x \in \Omega$ with bounded $\Omega$,
$h_{X,\Omega} < h$, $x_i \in X$ minimizes $\|x - y\|$ over $X$, and $x_i \in \tau$, then
$x \in \mathrm{int}(C_\tau)$ for radius `stencilRadius h τ`. -/
theorem mem_interior_stencilSupport_of_nearest {X : Finset (EuclideanSpace ℝ (Fin s))}
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Bornology.IsBounded Ω)
    {x xi : EuclideanSpace ℝ (Fin s)} (hx : x ∈ Ω) (hxi : xi ∈ X)
    (hnear : ∀ y ∈ X, ‖x - xi‖ ≤ ‖x - y‖)
    {h : ℝ} (hh : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin s))) Ω < h)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hτ : xi ∈ τ) :
    x ∈ interior (stencilSupport (stencilRadius h τ) τ) := by
  have hh_pos : 0 < h :=
    lt_of_le_of_lt (Metric.fillDistance_nonneg (X : Set (EuclideanSpace ℝ (Fin s))) Ω) hh
  rw [mem_interior_stencilSupport_iff (stencilRadius_pos hh_pos τ)]
  intro y hy
  have hinf : dist x xi ≤ Metric.infDist x (X : Set (EuclideanSpace ℝ (Fin s))) :=
    (Metric.le_infDist (Finset.coe_nonempty.mpr ⟨xi, hxi⟩)).mpr fun z hz ↦ by
      simpa only [dist_eq_norm] using hnear z hz
  have hdist_lt : ‖x - xi‖ < h := by
    rw [← dist_eq_norm]
    exact hinf.trans_lt ((Metric.le_fillDistance_of_mem hΩ hx).trans_lt hh)
  have hdiam_le : ‖xi - y‖ ≤ Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem τ.finite_toSet.isBounded hτ hy
  have htri : ‖x - y‖ ≤ ‖x - xi‖ + ‖xi - y‖ := by
    simpa only [dist_eq_norm] using dist_triangle x xi y
  rw [stencilRadius_def]; linarith

/-- **Coverage lemma**: if $X$ is nonempty, $\Omega$ is bounded, the stencil family $\tau$ covers
$X$, and $h_{X,\Omega} < h$, then the interiors of the supports with radii `stencilRadius h (τ j)`
cover $\Omega$. -/
theorem coverage_of_fillDistance_lt {κ : Type*}
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Bornology.IsBounded Ω)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ τ j)
    {h : ℝ} (hh : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin s))) Ω < h) :
    Ω ⊆ ⋃ j : κ, interior (stencilSupport (stencilRadius h (τ j)) (τ j)) := by
  intro x hx
  obtain ⟨xi, hxi, hnear⟩ := X.exists_min_image (fun y ↦ ‖x - y‖) hX
  obtain ⟨j, hj⟩ := hcov xi hxi
  exact Set.mem_iUnion.mpr ⟨j, mem_interior_stencilSupport_of_nearest hΩ hx hxi hnear hh hj⟩

/-- Active-set corollary of `coverage_of_fillDistance_lt`: every $x \in \Omega$ is covered. -/
theorem isCovered_of_fillDistance_lt {κ : Type*} [Fintype κ]
    {X : Finset (EuclideanSpace ℝ (Fin s))} (hX : X.Nonempty)
    {Ω : Set (EuclideanSpace ℝ (Fin s))} (hΩ : Bornology.IsBounded Ω)
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ τ j)
    {h : ℝ} (hh : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin s))) Ω < h)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ Ω) :
    IsCovered τ (fun j ↦ stencilRadius h (τ j)) x :=
  isCovered_iff.mpr (Set.mem_iUnion.mp (coverage_of_fillDistance_lt hX hΩ hcov hh hx))

end Coverage

/-! ### 3. Unnormalized CMS Weights, Nodal Limits, and Weighted Renormalization -/

section UnnormCmsWeight

variable {s : ℕ}

/-- Unnormalized compact multinode Shepard weight
$\widetilde{W}^u_{\mu,\tau}(x) = \prod_{y \in \tau} \max(\|x - y\|^{-1} - R^{-1}, 0)^\mu$. -/
noncomputable def cmsUnnormWeight (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∏ y ∈ τ, frankeNielsonUnnorm y R μ x

/-- Definitional formula for `Shepard.cmsUnnormWeight`. -/
theorem cmsUnnormWeight_def (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    cmsUnnormWeight τ R μ x = ∏ y ∈ τ, frankeNielsonUnnorm y R μ x := rfl

private lemma frankeNielsonUnnorm_nonneg (y : EuclideanSpace ℝ (Fin s)) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ frankeNielsonUnnorm y R μ x := by
  rw [frankeNielsonUnnorm_def]; exact Real.rpow_nonneg (le_max_right _ 0) μ

private lemma frankeNielsonUnnorm_pos_iff {y x : EuclideanSpace ℝ (Fin s)} (hxy : x ≠ y)
    {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) :
    0 < frankeNielsonUnnorm y R μ x ↔ ‖x - y‖ < R := by
  rw [frankeNielsonUnnorm_def]
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ⟨fun hpos ↦ ?_, fun hlt ↦
    Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr (inv_strictAnti₀ hnorm hlt))) μ⟩
  by_contra hge
  have hle : ‖x - y‖⁻¹ - R⁻¹ ≤ 0 := sub_nonpos.mpr (inv_anti₀ hR (not_lt.mp hge))
  rw [max_eq_right hle, Real.zero_rpow hμ.ne'] at hpos
  exact lt_irrefl 0 hpos

private lemma frankeNielsonUnnorm_eq_div {y x : EuclideanSpace ℝ (Fin s)} (hxy : x ≠ y)
    {R : ℝ} (hR : 0 < R) (μ : ℝ) :
    frankeNielsonUnnorm y R μ x = (max (R - ‖x - y‖) 0) ^ μ / (‖x - y‖ * R) ^ μ := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hprod : 0 < ‖x - y‖ * R := mul_pos hnorm hR
  rw [frankeNielsonUnnorm_def, ← Real.div_rpow (le_max_right _ 0) hprod.le]
  congr 1
  rw [show ‖x - y‖⁻¹ - R⁻¹ = (R - ‖x - y‖) / (‖x - y‖ * R) from by field_simp [hnorm.ne', hR.ne']]
  rcases le_or_gt (R - ‖x - y‖) 0 with hle | hgt
  · rw [max_eq_right hle, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hprod.le)]
  · rw [max_eq_left hgt.le, max_eq_left (div_nonneg hgt.le hprod.le)]

private lemma continuousAt_frankeNielsonUnnorm_of_ne {y x : EuclideanSpace ℝ (Fin s)}
    (hxy : x ≠ y) (R : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ContinuousAt (frankeNielsonUnnorm y R μ) x := by
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [show frankeNielsonUnnorm y R μ = fun z ↦ (max (‖z - y‖⁻¹ - R⁻¹) 0) ^ μ from
    funext fun z ↦ frankeNielsonUnnorm_def y R μ z]
  exact ((((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.inv₀
    hnorm_ne).sub continuousAt_const).max continuousAt_const).rpow_const (Or.inr hμ.le)

private lemma continuousAt_finsetProd_real {α β : Type*} [TopologicalSpace β] (u : Finset α)
    (f : α → β → ℝ) {x : β} (hf : ∀ a ∈ u, ContinuousAt (f a) x) :
    ContinuousAt (fun z ↦ ∏ a ∈ u, f a z) x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiffAt_finsetProd_real {α : Type*} {n : WithTop ℕ∞} (u : Finset α)
    (f : α → EuclideanSpace ℝ (Fin s) → ℝ) {x : EuclideanSpace ℝ (Fin s)}
    (hf : ∀ a ∈ u, ContDiffAt ℝ n (f a) x) :
    ContDiffAt ℝ n (fun z ↦ ∏ a ∈ u, f a z) x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a u ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Nonnegativity of `Shepard.cmsUnnormWeight`. -/
theorem cmsUnnormWeight_nonneg (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ cmsUnnormWeight τ R μ x := by
  rw [cmsUnnormWeight_def]; exact Finset.prod_nonneg fun y _ ↦ frankeNielsonUnnorm_nonneg y R μ x

/-- Strict positivity characterization of `cmsUnnormWeight` away from stencil nodes. -/
theorem cmsUnnormWeight_pos_iff {τ : Finset (EuclideanSpace ℝ (Fin s))} {R μ : ℝ}
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ τ) (hR : 0 < R) (hμ : 0 < μ) :
    0 < cmsUnnormWeight τ R μ x ↔ ∀ y ∈ τ, ‖x - y‖ < R := by
  rw [cmsUnnormWeight_def]
  constructor
  · intro hpos y hy
    have hxy : x ≠ y := fun h ↦ by subst h; exact hx hy
    have hfac_ne : frankeNielsonUnnorm y R μ x ≠ 0 := fun h0 ↦ hpos.ne' (Finset.prod_eq_zero hy h0)
    have hfac_pos : 0 < frankeNielsonUnnorm y R μ x :=
      lt_of_le_of_ne (frankeNielsonUnnorm_nonneg y R μ x) hfac_ne.symm
    exact (frankeNielsonUnnorm_pos_iff hxy hR hμ).mp hfac_pos
  · intro hlt
    exact Finset.prod_pos fun y hy ↦
      (frankeNielsonUnnorm_pos_iff (fun h ↦ by subst h; exact hx hy) hR hμ).mpr (hlt y hy)

/-- Outside the interior of `stencilSupport R τ` (and away from $\tau$), `cmsUnnormWeight`
vanishes. -/
theorem cmsUnnormWeight_eq_zero_of_not_mem_interior {τ : Finset (EuclideanSpace ℝ (Fin s))}
    {R μ : ℝ} {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ τ) (hR : 0 < R) (hμ : 0 < μ)
    (hnot : x ∉ interior (stencilSupport R τ)) : cmsUnnormWeight τ R μ x = 0 := by
  rcases (cmsUnnormWeight_nonneg τ R μ x).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exact (hnot ((mem_interior_stencilSupport_iff hR).mpr
      ((cmsUnnormWeight_pos_iff hx hR hμ).mp hpos))).elim

/-- For any inactive stencil $j \notin J_x$ not containing $x$, `cmsUnnormWeight` vanishes. -/
theorem cmsUnnormWeight_eq_zero_of_not_mem_active {κ : Type*} [Fintype κ]
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {j : κ} (hx : x ∉ τ j) (hRj : 0 < R j) (hμ : 0 < μ)
    (hj : j ∉ activeStencils τ R x) : cmsUnnormWeight (τ j) (R j) μ x = 0 :=
  cmsUnnormWeight_eq_zero_of_not_mem_interior hx hRj hμ (fun h ↦ hj (mem_activeStencils_iff.mpr h))

/-- Upper bound $\widetilde{W}^u_{\mu,\tau}(x) \le \prod_{y \in \tau} \|x - y\|^{-\mu}$ for
$R > 0$ and $\mu > 0$. -/
theorem cmsUnnormWeight_le_prod_norm_rpow (τ : Finset (EuclideanSpace ℝ (Fin s))) {R μ : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin s)) :
    cmsUnnormWeight τ R μ x ≤ ∏ y ∈ τ, ‖x - y‖ ^ (-μ) := by
  simp_rw [cmsUnnormWeight_def, frankeNielsonUnnorm_def]
  gcongr with y _
  have hmax_le : max (‖x - y‖⁻¹ - R⁻¹) 0 ≤ ‖x - y‖⁻¹ :=
    max_le (sub_le_self _ (inv_nonneg.mpr hR.le)) (inv_nonneg.mpr (norm_nonneg _))
  calc (max (‖x - y‖⁻¹ - R⁻¹) 0) ^ μ
      ≤ (‖x - y‖⁻¹) ^ μ := Real.rpow_le_rpow (le_max_right _ 0) hmax_le hμ.le
    _ = ‖x - y‖ ^ (-μ) := by rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- Quantitative lower bound under a uniform interior margin: if $0 \le \theta$, $R > 0$, $\mu > 0$,
and $0 < \|x - y\| \le (1 - \theta) R$ for all $y \in \tau$, then
$(\theta / R)^{\mu |\tau|} \le \widetilde{W}^u_{\mu,\tau}(x)$. -/
theorem cmsUnnormWeight_ge_of_margin {τ : Finset (EuclideanSpace ℝ (Fin s))} {θ R μ : ℝ}
    (hθ : 0 ≤ θ) (hR : 0 < R) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)}
    (hm : ∀ y ∈ τ, 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ (1 - θ) * R) :
    (θ / R) ^ (μ * (τ.card : ℝ)) ≤ cmsUnnormWeight τ R μ x := by
  have hθR : 0 ≤ θ / R := div_nonneg hθ hR.le
  have hprod_eq : (θ / R) ^ (μ * (τ.card : ℝ)) = ∏ _y ∈ τ, (θ / R) ^ μ := by
    rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hθR]
  rw [hprod_eq, cmsUnnormWeight_def]
  gcongr with y hy
  obtain ⟨hpos, hle⟩ := hm y hy
  have hy_le_R : ‖x - y‖ ≤ R := hle.trans (by nlinarith)
  have hdiff : θ / R ≤ ‖x - y‖⁻¹ - R⁻¹ := by
    have hfrac : θ * R / (R * R) ≤ (R - ‖x - y‖) / (‖x - y‖ * R) :=
      (div_le_div_of_nonneg_left (mul_nonneg hθ hR.le) (mul_pos hpos hR)
        (mul_le_mul_of_nonneg_right hy_le_R hR.le)).trans
        (div_le_div_of_nonneg_right (by linarith) (mul_pos hpos hR).le)
    have h1 : θ * R / (R * R) = θ / R := by field_simp [hR.ne']
    have h2 : (R - ‖x - y‖) / (‖x - y‖ * R) = ‖x - y‖⁻¹ - R⁻¹ := by
      field_simp [hpos.ne', hR.ne']
    linarith
  rw [frankeNielsonUnnorm_def]
  exact Real.rpow_le_rpow hθR (hdiff.trans (le_max_left _ 0)) hμ.le

/-- Sharper quantitative lower bound under a uniform interior margin: if $0 \le \theta < 1$,
$R > 0$, $\mu > 0$, and $0 < \|x - y\| \le (1 - \theta) R$ for all $y \in \tau$, then
$(\theta / R)^{\mu |\tau|} \le (\theta / ((1 - \theta) R))^{\mu |\tau|} \le
\widetilde{W}^u_{\mu,\tau}(x)$. -/
theorem cmsUnnormWeight_ge_of_margin_div {τ : Finset (EuclideanSpace ℝ (Fin s))} {θ R μ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hR : 0 < R) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)}
    (hm : ∀ y ∈ τ, 0 < ‖x - y‖ ∧ ‖x - y‖ ≤ (1 - θ) * R) :
    (θ / R) ^ (μ * (τ.card : ℝ)) ≤ (θ / ((1 - θ) * R)) ^ (μ * (τ.card : ℝ)) ∧
      (θ / ((1 - θ) * R)) ^ (μ * (τ.card : ℝ)) ≤ cmsUnnormWeight τ R μ x := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hden_pos : 0 < (1 - θ) * R := mul_pos h1θ hR
  have hbase : 0 ≤ θ / ((1 - θ) * R) := div_nonneg hθ₀ hden_pos.le
  have hmono : θ / R ≤ θ / ((1 - θ) * R) := by
    rw [div_le_div_iff₀ hR hden_pos]
    nlinarith [mul_nonneg hθ₀ hR.le]
  have hpow : (θ / R) ^ (μ * (τ.card : ℝ)) ≤ (θ / ((1 - θ) * R)) ^ (μ * (τ.card : ℝ)) :=
    Real.rpow_le_rpow (div_nonneg hθ₀ hR.le) hmono (by positivity)
  have hprod_eq : (θ / ((1 - θ) * R)) ^ (μ * (τ.card : ℝ)) =
      ∏ _y ∈ τ, (θ / ((1 - θ) * R)) ^ μ := by
    rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  refine ⟨hpow, ?_⟩
  rw [hprod_eq, cmsUnnormWeight_def]
  gcongr with y hy
  obtain ⟨hpos, hle⟩ := hm y hy
  have hdiff : θ / ((1 - θ) * R) ≤ ‖x - y‖⁻¹ - R⁻¹ := by
    have hnum : θ * R ≤ R - ‖x - y‖ := by linarith
    have hfrac : θ * R / ((1 - θ) * R * R) ≤ (R - ‖x - y‖) / (‖x - y‖ * R) :=
      (div_le_div_of_nonneg_left (mul_nonneg hθ₀ hR.le) (mul_pos hpos hR)
        (mul_le_mul_of_nonneg_right hle hR.le)).trans
        (div_le_div_of_nonneg_right hnum (mul_pos hpos hR).le)
    have h1 : θ * R / ((1 - θ) * R * R) = θ / ((1 - θ) * R) := by
      field_simp [h1θ.ne', hR.ne']
    have h2 : (R - ‖x - y‖) / (‖x - y‖ * R) = ‖x - y‖⁻¹ - R⁻¹ := by
      field_simp [hpos.ne', hR.ne']
    linarith
  rw [frankeNielsonUnnorm_def]
  exact Real.rpow_le_rpow hbase (hdiff.trans (le_max_left _ 0)) hμ.le

/-- Limiting unnormalized compact multinode weight at a node $x_0$:
$w_\tau(x_0) = \prod_{y \in \tau \setminus \{x_0\}} \max(\|x_0 - y\|^{-1} - R^{-1}, 0)^\mu$
if $x_0 \in \tau$, and $0$ otherwise. -/
noncomputable def cmsNodeLimitWeight (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin s)) : ℝ := by
  classical
  exact if x₀ ∈ τ then ∏ y ∈ τ.erase x₀, frankeNielsonUnnorm y R μ x₀ else 0

/-- Definitional formula for `Shepard.cmsNodeLimitWeight`. -/
theorem cmsNodeLimitWeight_def (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin s)) :
    cmsNodeLimitWeight τ R μ x₀ = (by classical
      exact if x₀ ∈ τ then ∏ y ∈ τ.erase x₀, frankeNielsonUnnorm y R μ x₀ else 0) := rfl

/-- Vanishing of `cmsNodeLimitWeight` when $x_0 \notin \tau$. -/
@[simp]
theorem cmsNodeLimitWeight_of_not_mem {τ : Finset (EuclideanSpace ℝ (Fin s))} {R μ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∉ τ) :
    cmsNodeLimitWeight τ R μ x₀ = 0 := by
  classical simp [cmsNodeLimitWeight_def, hx₀]

/-- Nonnegativity of `Shepard.cmsNodeLimitWeight`. -/
theorem cmsNodeLimitWeight_nonneg (τ : Finset (EuclideanSpace ℝ (Fin s))) (R μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin s)) : 0 ≤ cmsNodeLimitWeight τ R μ x₀ := by
  classical rw [cmsNodeLimitWeight_def]; split_ifs
  · exact Finset.prod_nonneg fun y _ ↦ frankeNielsonUnnorm_nonneg y R μ x₀
  · exact le_rfl

/-- Strict positivity of `cmsNodeLimitWeight` when $x_0 \in \tau$, $\mathrm{diam}(\tau) < R$,
and $\mu > 0$. -/
theorem cmsNodeLimitWeight_pos {τ : Finset (EuclideanSpace ℝ (Fin s))} {R μ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ τ)
    (hR : Metric.diam (τ : Set (EuclideanSpace ℝ (Fin s))) < R) (hμ : 0 < μ) :
    0 < cmsNodeLimitWeight τ R μ x₀ := by
  classical
  have hRpos : 0 < R :=
    lt_of_le_of_lt (Metric.diam_nonneg (s := (τ : Set (EuclideanSpace ℝ (Fin s))))) hR
  simp only [cmsNodeLimitWeight_def, hx₀, ↓reduceIte]
  refine Finset.prod_pos fun y hy ↦ ?_
  have hlt : ‖x₀ - y‖ < R := by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem τ.finite_toSet.isBounded hx₀
      (Finset.mem_erase.mp hy).2).trans_lt hR
  exact (frankeNielsonUnnorm_pos_iff (Finset.mem_erase.mp hy).1.symm hRpos hμ).mpr hlt

/-- Exact punctured-neighborhood asymptotic at a stencil node $x_0 \in \tau$:
$\|x - x_0\|^\mu \widetilde{W}^u_{\mu,\tau}(x) \to w_\tau(x_0)$ as $x \to x_0$ ($x \ne x_0$). -/
theorem tendsto_norm_rpow_mul_cmsUnnormWeight_mem {τ : Finset (EuclideanSpace ℝ (Fin s))}
    {R μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ τ) (hR : 0 < R) (hμ : 0 < μ) :
    Tendsto (fun x ↦ ‖x - x₀‖ ^ μ * cmsUnnormWeight τ R μ x) (𝓝[≠] x₀)
      (𝓝 (cmsNodeLimitWeight τ R μ x₀)) := by
  classical
  let g : EuclideanSpace ℝ (Fin s) → ℝ := fun x ↦
    (1 - ‖x - x₀‖ / R) ^ μ * ∏ y ∈ τ.erase x₀, frankeNielsonUnnorm y R μ x
  have hg_lim : Tendsto g (𝓝[≠] x₀) (𝓝 (cmsNodeLimitWeight τ R μ x₀)) := by
    have h1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin s) ↦ (1 - ‖x - x₀‖ / R) ^ μ) x₀ :=
      ((continuous_const.sub ((continuous_norm.comp
        (continuous_id.sub continuous_const)).div_const R)).rpow_const
          fun _ ↦ Or.inr hμ.le).continuousAt
    have h2 : ContinuousAt (fun x ↦ ∏ y ∈ τ.erase x₀, frankeNielsonUnnorm y R μ x) x₀ :=
      continuousAt_finsetProd_real _ _ fun y hy ↦
        continuousAt_frankeNielsonUnnorm_of_ne (Finset.mem_erase.mp hy).1.symm R hμ
    have hval : g x₀ = cmsNodeLimitWeight τ R μ x₀ := by
      simp [g, cmsNodeLimitWeight_def, hx₀, Real.one_rpow]
    rw [← hval]
    exact (h1.tendsto.mul h2.tendsto).mono_left nhdsWithin_le_nhds
  refine hg_lim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hR),
    self_mem_nhdsWithin] with x hbx hne
  have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnorm_lt : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hbx
  have hfac : (1 - ‖x - x₀‖ / R) ^ μ = ‖x - x₀‖ ^ μ * frankeNielsonUnnorm x₀ R μ x := by
    have hpos_diff : 0 < ‖x - x₀‖⁻¹ - R⁻¹ := sub_pos.mpr (inv_strictAnti₀ hnorm_pos hnorm_lt)
    rw [frankeNielsonUnnorm_def, max_eq_left hpos_diff.le,
      ← Real.mul_rpow hnorm_pos.le hpos_diff.le]
    congr 1; field_simp [hnorm_pos.ne', hR.ne']
  simp only [g, hfac, cmsUnnormWeight_def, mul_assoc,
    Finset.mul_prod_erase τ (fun y ↦ frankeNielsonUnnorm y R μ x) hx₀]

/-- Vanishing asymptotic at a point $x_0 \notin \tau$:
$\|x - x_0\|^\mu \widetilde{W}^u_{\mu,\tau}(x) \to 0$ as $x \to x_0$. -/
theorem tendsto_norm_rpow_mul_cmsUnnormWeight_not_mem {τ : Finset (EuclideanSpace ℝ (Fin s))}
    {R μ : ℝ} {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∉ τ) (hμ : 0 < μ) :
    Tendsto (fun x ↦ ‖x - x₀‖ ^ μ * cmsUnnormWeight τ R μ x) (𝓝 x₀) (𝓝 0) := by
  have h1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin s) ↦ ‖x - x₀‖ ^ μ) x₀ :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr hμ.le).continuousAt
  have h2 : ContinuousAt (cmsUnnormWeight τ R μ) x₀ := by
    rw [show cmsUnnormWeight τ R μ = fun x ↦ ∏ y ∈ τ, frankeNielsonUnnorm y R μ x from
      funext fun x ↦ cmsUnnormWeight_def τ R μ x]
    exact continuousAt_finsetProd_real _ _ fun y hy ↦
      continuousAt_frankeNielsonUnnorm_of_ne (fun h ↦ by subst h; exact hx₀ hy) R hμ
  simpa [Real.zero_rpow hμ.ne'] using h1.tendsto.mul h2.tendsto

/-- Local $C^{\lceil\mu\rceil - 1}$ regularity of `cmsUnnormWeight` at any point $x \notin \tau$
for $R > 0$ and $\mu > 0$. -/
theorem contDiffAt_cmsUnnormWeight {τ : Finset (EuclideanSpace ℝ (Fin s))} {R μ : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ τ) :
    ContDiffAt ℝ (regularityOrder μ : ℕ) (cmsUnnormWeight τ R μ) x := by
  rw [show cmsUnnormWeight τ R μ = fun z ↦ ∏ y ∈ τ, frankeNielsonUnnorm y R μ z from
    funext fun z ↦ cmsUnnormWeight_def τ R μ z]
  refine contDiffAt_finsetProd_real τ (fun y z ↦ frankeNielsonUnnorm y R μ z) fun y hy ↦ ?_
  have hxy : x ≠ y := fun h ↦ by subst h; exact hx hy
  have hsub_cd : ContDiffAt ℝ (regularityOrder μ : ℕ)
      (fun z : EuclideanSpace ℝ (Fin s) ↦ z - y) x :=
    contDiffAt_id.sub contDiffAt_const
  have hnorm_cd : ContDiffAt ℝ (regularityOrder μ : ℕ)
      (fun z : EuclideanSpace ℝ (Fin s) ↦ ‖z - y‖) x :=
    hsub_cd.norm ℝ (sub_ne_zero.mpr hxy)
  have hnum_cd : ContDiffAt ℝ (regularityOrder μ : ℕ)
      (fun z : EuclideanSpace ℝ (Fin s) ↦ (max (R - ‖z - y‖) 0) ^ μ) x :=
    (contDiff_posPart_rpow hμ).contDiffAt.comp x (contDiffAt_const.sub hnorm_cd)
  have hden_ne : ‖x - y‖ * R ≠ 0 := (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hR).ne'
  have hden_cd : ContDiffAt ℝ (regularityOrder μ : ℕ)
      (fun z : EuclideanSpace ℝ (Fin s) ↦ (‖z - y‖ * R) ^ μ) x :=
    (hnorm_cd.mul contDiffAt_const).rpow_const_of_ne hden_ne
  have hquot_cd : ContDiffAt ℝ (regularityOrder μ : ℕ)
      (fun z : EuclideanSpace ℝ (Fin s) ↦ (max (R - ‖z - y‖) 0) ^ μ / (‖z - y‖ * R) ^ μ) x :=
    hnum_cd.div hden_cd
      (Real.rpow_pos_of_pos (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hR) μ).ne'
  exact hquot_cd.congr_of_eventuallyEq (Eventually.mono (isOpen_ne.mem_nhds hxy)
    fun z (hz : z ≠ y) ↦ frankeNielsonUnnorm_eq_div hz hR μ)

/-- $C^{\lceil\mu\rceil - 1}$ regularity of `cmsUnnormWeight` on any set disjoint from $\tau$ for
$R > 0$ and $\mu > 0$. -/
theorem contDiffOn_cmsUnnormWeight {τ : Finset (EuclideanSpace ℝ (Fin s))} {R μ : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) {U : Set (EuclideanSpace ℝ (Fin s))}
    (hdisj : Disjoint U (τ : Set (EuclideanSpace ℝ (Fin s)))) :
    ContDiffOn ℝ (regularityOrder μ : ℕ) (cmsUnnormWeight τ R μ) U :=
  fun _ hx ↦ (contDiffAt_cmsUnnormWeight hR hμ (Set.disjoint_left.mp hdisj hx)).contDiffWithinAt

end UnnormCmsWeight

section WeightedCms

variable {s : ℕ} {κ : Type*} [Fintype κ]

/-- Positive-scalar-weighted compact multinode Shepard weight
$\widetilde{B}_{\mu,j}(x) = \omega_j \widetilde{W}^u_{\mu,j}(x) /
\sum_k \omega_k \widetilde{W}^u_{\mu,k}(x)$ away from $X$, extended continuously to nodes $x \in X$
by the exact nodal limits. -/
noncomputable def weightedCmsWeight (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  if x ∈ X then
    (ω j * cmsNodeLimitWeight (τ j) (R j) μ x) /
      ∑ k : κ, ω k * cmsNodeLimitWeight (τ k) (R k) μ x
  else
    (ω j * cmsUnnormWeight (τ j) (R j) μ x) /
      ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x

/-- Definitional formula for `Shepard.weightedCmsWeight`. -/
theorem weightedCmsWeight_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) :
    weightedCmsWeight X τ R ω μ j x =
      if x ∈ X then
        (ω j * cmsNodeLimitWeight (τ j) (R j) μ x) /
          ∑ k : κ, ω k * cmsNodeLimitWeight (τ k) (R k) μ x
      else
        (ω j * cmsUnnormWeight (τ j) (R j) μ x) /
          ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x := rfl

/-- Evaluation of `weightedCmsWeight` at a node $x \in X$. -/
theorem weightedCmsWeight_of_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ) (μ : ℝ) (j : κ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ X) :
    weightedCmsWeight X τ R ω μ j x =
      (ω j * cmsNodeLimitWeight (τ j) (R j) μ x) /
        ∑ k : κ, ω k * cmsNodeLimitWeight (τ k) (R k) μ x := by
  simp [weightedCmsWeight_def, hx]

/-- Evaluation of `weightedCmsWeight` away from $X$. -/
theorem weightedCmsWeight_of_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ) (μ : ℝ) (j : κ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) :
    weightedCmsWeight X τ R ω μ j x =
      (ω j * cmsUnnormWeight (τ j) (R j) μ x) /
        ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x := by
  simp [weightedCmsWeight_def, hx]

/-- Nonnegativity of `weightedCmsWeight` for nonnegative multipliers $\omega_k \ge 0$. -/
theorem weightedCmsWeight_nonneg (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ) {ω : κ → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (μ : ℝ) (j : κ) (x : EuclideanSpace ℝ (Fin s)) :
    0 ≤ weightedCmsWeight X τ R ω μ j x := by
  rw [weightedCmsWeight_def]; split_ifs
  · exact div_nonneg (mul_nonneg (hω j) (cmsNodeLimitWeight_nonneg _ _ _ _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hω k) (cmsNodeLimitWeight_nonneg _ _ _ _))
  · exact div_nonneg (mul_nonneg (hω j) (cmsUnnormWeight_nonneg _ _ _ _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hω k) (cmsUnnormWeight_nonneg _ _ _ _))

/-- Vanishing of `weightedCmsWeight` at a node $x_0 \in X \setminus \tau_j$. -/
theorem weightedCmsWeight_node_of_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (R ω : κ → ℝ) (μ : ℝ) {j : κ}
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) (hxj : x₀ ∉ τ j) :
    weightedCmsWeight X τ R ω μ j x₀ = 0 := by
  rw [weightedCmsWeight_of_mem τ R ω μ j hx₀, cmsNodeLimitWeight_of_not_mem hxj, mul_zero, zero_div]

/-- Vanishing of `weightedCmsWeight` away from $X$ for inactive stencils $j \notin J_x$. -/
theorem weightedCmsWeight_eq_zero_of_not_mem_active {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ} (ω : κ → ℝ) {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {j : κ} (hx : x ∉ X) (hxj : x ∉ τ j) (hRj : 0 < R j)
    (hμ : 0 < μ) (hj : j ∉ activeStencils τ R x) :
    weightedCmsWeight X τ R ω μ j x = 0 := by
  rw [weightedCmsWeight_of_not_mem τ R ω μ j hx,
    cmsUnnormWeight_eq_zero_of_not_mem_active hxj hRj hμ hj, mul_zero, zero_div]

/-- Positivity of the weighted unnormalized CMS denominator at any covered point $x \notin X$. -/
theorem weightedCmsWeight_denom_pos_of_isCovered {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    0 < ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x := by
  obtain ⟨k₀, hk₀⟩ := hcov
  have hpos : 0 < ω k₀ * cmsUnnormWeight (τ k₀) (R k₀) μ x :=
    mul_pos (hω k₀) ((cmsUnnormWeight_pos_iff (fun h ↦ hx (hsub k₀ h)) (hR k₀) hμ).mpr
      ((mem_activeStencils_iff_forall_lt (hR k₀)).mp hk₀))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun k ↦ ω k * cmsUnnormWeight (τ k) (R k) μ x)
    (fun k _ ↦ mul_nonneg (hω k).le (cmsUnnormWeight_nonneg _ _ _ _)) (Finset.mem_univ k₀))

/-- Positivity of the nodal-limit denominator at any node $x_0 \in X$. -/
theorem weightedCmsWeight_node_denom_pos {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    0 < ∑ k : κ, ω k * cmsNodeLimitWeight (τ k) (R k) μ x₀ := by
  obtain ⟨k₀, hk₀⟩ := hcovX x₀ hx₀
  exact lt_of_lt_of_le (mul_pos (hω k₀) (cmsNodeLimitWeight_pos hk₀ (hR k₀) hμ))
    (Finset.single_le_sum (f := fun k ↦ ω k * cmsNodeLimitWeight (τ k) (R k) μ x₀)
      (fun k _ ↦ mul_nonneg (hω k).le (cmsNodeLimitWeight_nonneg _ _ _ _)) (Finset.mem_univ k₀))

/-- Partition of unity for `weightedCmsWeight` at any covered off-node point $x \notin X$. -/
theorem sum_weightedCmsWeight_eq_one_of_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    ∑ j : κ, weightedCmsWeight X τ R ω μ j x = 1 := by
  simp_rw [weightedCmsWeight_of_not_mem τ R ω μ _ hx, ← Finset.sum_div]
  exact div_self (weightedCmsWeight_denom_pos_of_isCovered hsub hR hω hμ hx hcov).ne'

/-- Active-set partition of unity $\sum_{j \in J_x} \widetilde{B}_{\mu,j}(x) = 1$ at any covered
point $x \notin X$. -/
theorem sum_weightedCmsWeight_active_eq_one {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x = 1 := by
  rw [← sum_weightedCmsWeight_eq_one_of_not_mem hsub hR hω hμ hx hcov]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
    weightedCmsWeight_eq_zero_of_not_mem_active ω hx (fun h ↦ hx (hsub j h)) (hR j) hμ hj

/-- Partition of unity for `weightedCmsWeight` at any node $x_0 \in X$. -/
theorem sum_weightedCmsWeight_eq_one_of_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    ∑ j : κ, weightedCmsWeight X τ R ω μ j x₀ = 1 := by
  simp_rw [weightedCmsWeight_of_mem τ R ω μ _ hx₀, ← Finset.sum_div]
  exact div_self (weightedCmsWeight_node_denom_pos hcovX hR hω hμ hx₀).ne'

/-- At any node $x_0 \in X$, the weights of stencils containing $x_0$ sum to $1$. -/
theorem sum_weightedCmsWeight_node_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    ∑ k ∈ (by classical exact Finset.univ.filter fun k ↦ x₀ ∈ τ k),
      weightedCmsWeight X τ R ω μ k x₀ = 1 := by
  classical
  rw [← sum_weightedCmsWeight_eq_one_of_mem hcovX hR hω hμ hx₀]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦
    weightedCmsWeight_node_of_not_mem R ω μ hx₀ (by simpa using hk)

/-- Unified partition of unity for `weightedCmsWeight` at every node $x \in X$ and every covered
point $x \notin X$. -/
theorem sum_weightedCmsWeight_eq_one {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)}
    (hcov : x ∉ X → IsCovered τ R x) :
    ∑ j : κ, weightedCmsWeight X τ R ω μ j x = 1 := by
  by_cases hx : x ∈ X
  · exact sum_weightedCmsWeight_eq_one_of_mem hcovX hR hω hμ hx
  · have hRpos : ∀ k, 0 < R k := fun k ↦
      lt_of_le_of_lt (Metric.diam_nonneg (s := (τ k : Set (EuclideanSpace ℝ (Fin s))))) (hR k)
    exact sum_weightedCmsWeight_eq_one_of_not_mem hsub hRpos hω hμ hx (hcov hx)

/-- Exact nodal continuity limit of `weightedCmsWeight` at every node $x_0 \in X$. -/
theorem tendsto_weightedCmsWeight_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    Tendsto (weightedCmsWeight X τ R ω μ j) (𝓝 x₀) (𝓝 (weightedCmsWeight X τ R ω μ j x₀)) := by
  classical
  have hRpos : ∀ k, 0 < R k := fun k ↦
    lt_of_le_of_lt (Metric.diam_nonneg (s := (τ k : Set (EuclideanSpace ℝ (Fin s))))) (hR k)
  have hterm : ∀ k : κ,
      Tendsto (fun x ↦ ω k * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ k) (R k) μ x)) (𝓝[≠] x₀)
        (𝓝 (ω k * cmsNodeLimitWeight (τ k) (R k) μ x₀)) := fun k ↦ by
    refine tendsto_const_nhds.mul ?_
    by_cases hmem : x₀ ∈ τ k
    · exact tendsto_norm_rpow_mul_cmsUnnormWeight_mem hmem (hRpos k) hμ
    · rw [cmsNodeLimitWeight_of_not_mem hmem]
      exact (tendsto_norm_rpow_mul_cmsUnnormWeight_not_mem hmem hμ).mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto
      (fun x ↦ ∑ k : κ, ω k * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ k) (R k) μ x)) (𝓝[≠] x₀)
      (𝓝 (∑ k : κ, ω k * cmsNodeLimitWeight (τ k) (R k) μ x₀)) :=
    tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
  have hquot : Tendsto
      (fun x ↦ (ω j * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ j) (R j) μ x)) /
        ∑ k : κ, ω k * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ k) (R k) μ x))
      (𝓝[≠] x₀) (𝓝 (weightedCmsWeight X τ R ω μ j x₀)) := by
    rw [weightedCmsWeight_of_mem τ R ω μ j hx₀]
    exact (hterm j).div hden_lim (weightedCmsWeight_node_denom_pos hcovX hR hω hμ hx₀).ne'
  refine continuousAt_iff_punctured_nhds.mpr (hquot.congr' ?_)
  have hnot_other : ∀ᶠ x in 𝓝 x₀, x ∉ X.erase x₀ :=
    (X.erase x₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase x₀ X)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnot_other, self_mem_nhdsWithin] with x hx_er hne
  rw [weightedCmsWeight_of_not_mem τ R ω μ j fun hx ↦ hx_er (Finset.mem_erase.mpr ⟨hne, hx⟩)]
  have hpow_pos : 0 < ‖x - x₀‖ ^ μ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) μ
  have hnum : ω j * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ j) (R j) μ x) =
      ‖x - x₀‖ ^ μ * (ω j * cmsUnnormWeight (τ j) (R j) μ x) := by ring
  have hden : ∑ k : κ, ω k * (‖x - x₀‖ ^ μ * cmsUnnormWeight (τ k) (R k) μ x) =
      ‖x - x₀‖ ^ μ * ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum, hden, mul_div_mul_left _ _ hpow_pos.ne']

/-- Vanishing nodal limit of `weightedCmsWeight` at $x_0 \in X \setminus \tau_j$. -/
theorem tendsto_weightedCmsWeight_node_of_not_mem {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) (hxj : x₀ ∉ τ j) :
    Tendsto (weightedCmsWeight X τ R ω μ j) (𝓝 x₀) (𝓝 0) := by
  simpa only [weightedCmsWeight_node_of_not_mem R ω μ hx₀ hxj] using
    tendsto_weightedCmsWeight_node hcovX hR hω hμ j hx₀

/-- $C^{\lceil\mu\rceil - 1}$ regularity of `weightedCmsWeight` on any covered set $U$ disjoint
from $X$. -/
theorem contDiffOn_weightedCmsWeight {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x) :
    ContDiffOn ℝ (regularityOrder μ : ℕ) (weightedCmsWeight X τ R ω μ j) U := by
  have hterm : ∀ k : κ, ContDiffOn ℝ (regularityOrder μ : ℕ)
      (fun x ↦ ω k * cmsUnnormWeight (τ k) (R k) μ x) U := fun k ↦
    contDiffOn_const.mul (contDiffOn_cmsUnnormWeight (hR k) hμ
      (hdisj.mono_right (Finset.coe_subset.mpr (hsub k))))
  have hquot : ContDiffOn ℝ (regularityOrder μ : ℕ)
      (fun x ↦ (ω j * cmsUnnormWeight (τ j) (R j) μ x) /
        ∑ k : κ, ω k * cmsUnnormWeight (τ k) (R k) μ x) U :=
    (hterm j).div (ContDiffOn.sum fun k _ ↦ hterm k) fun x hx ↦
      (weightedCmsWeight_denom_pos_of_isCovered hsub hR hω hμ
        (Set.disjoint_left.mp hdisj hx) (hcov x hx)).ne'
  exact hquot.congr fun x hx ↦ weightedCmsWeight_of_not_mem τ R ω μ j
    (Set.disjoint_left.mp hdisj hx)

/-- Linear compact multinode Shepard weight $\widetilde{W}_{\mu,j}(x)$ ($\omega \equiv 1$). -/
noncomputable def cmsWeight (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  weightedCmsWeight X τ R (fun _ ↦ 1) μ j x

/-- Definitional formula for `Shepard.cmsWeight`. -/
theorem cmsWeight_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) :
    cmsWeight X τ R μ j x = weightedCmsWeight X τ R (fun _ ↦ 1) μ j x := rfl

/-- Nonnegativity of linear CMS weights $\widetilde{W}_{\mu,j}(x) \ge 0$. -/
theorem cmsWeight_nonneg (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ) (μ : ℝ) (j : κ)
    (x : EuclideanSpace ℝ (Fin s)) : 0 ≤ cmsWeight X τ R μ j x :=
  weightedCmsWeight_nonneg X τ R (fun _ ↦ zero_le_one) μ j x

/-- Vanishing of linear CMS weights outside active stencils for $x \notin X$. -/
theorem cmsWeight_eq_zero_of_not_mem_active {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} {R : κ → ℝ} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin s)} {j : κ} (hx : x ∉ X) (hxj : x ∉ τ j) (hRj : 0 < R j)
    (hμ : 0 < μ) (hj : j ∉ activeStencils τ R x) : cmsWeight X τ R μ j x = 0 :=
  weightedCmsWeight_eq_zero_of_not_mem_active (fun _ ↦ 1) hx hxj hRj hμ hj

/-- Active-set partition of unity for linear CMS weights at any covered point $x \notin X$. -/
theorem sum_cmsWeight_active_eq_one {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    ∑ j ∈ activeStencils τ R x, cmsWeight X τ R μ j x = 1 :=
  sum_weightedCmsWeight_active_eq_one hsub hR (fun _ ↦ zero_lt_one) hμ hx hcov

/-- Unified partition of unity for linear CMS weights. -/
theorem sum_cmsWeight_eq_one {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)} (hcov : x ∉ X → IsCovered τ R x) :
    ∑ j : κ, cmsWeight X τ R μ j x = 1 :=
  sum_weightedCmsWeight_eq_one hsub hcovX hR (fun _ ↦ zero_lt_one) hμ hcov

/-- Continuity of linear CMS weights at every node $x_0 \in X$. -/
theorem tendsto_cmsWeight_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    {μ : ℝ} (hμ : 0 < μ) (j : κ) {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) :
    Tendsto (cmsWeight X τ R μ j) (𝓝 x₀) (𝓝 (cmsWeight X τ R μ j x₀)) :=
  tendsto_weightedCmsWeight_node hcovX hR (fun _ ↦ zero_lt_one) hμ j hx₀

/-- $C^{\lceil\mu\rceil - 1}$ regularity of linear CMS weights on any covered off-node set. -/
theorem contDiffOn_cmsWeight {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) {μ : ℝ} (hμ : 0 < μ) (j : κ)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x) :
    ContDiffOn ℝ (regularityOrder μ : ℕ) (cmsWeight X τ R μ j) U :=
  contDiffOn_weightedCmsWeight hsub hR (fun _ ↦ zero_lt_one) hμ j hdisj hcov

/-- Positive-scalar-weighted compact multinode Shepard operator
$\sum_{j \in \kappa} \widetilde{B}_{\mu,j}(x) P_j(x)$. -/
noncomputable def weightedCmsOp (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ j : κ, weightedCmsWeight X τ R ω μ j x * P j x

/-- Definitional formula for `Shepard.weightedCmsOp`. -/
theorem weightedCmsOp_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R ω : κ → ℝ)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    weightedCmsOp X τ R ω P μ x = ∑ j : κ, weightedCmsWeight X τ R ω μ j x * P j x := rfl

/-- Active-set representation of `weightedCmsOp` away from $X$. -/
theorem weightedCmsOp_eq_sum_active {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) (ω : κ → ℝ) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) :
    weightedCmsOp X τ R ω P μ x =
      ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x * P j x := by
  rw [weightedCmsOp_def]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [weightedCmsWeight_eq_zero_of_not_mem_active ω hx (fun h ↦ hx (hsub j h)) (hR j) hμ hj,
      zero_mul]).symm

/-- Exact value reproduction at any covered point $x \notin X$ when all active local approximants
agree on $v$. -/
theorem weightedCmsOp_eq_of_forall_eq {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) {v : ℝ}
    (hP : ∀ j ∈ activeStencils τ R x, P j x = v) :
    weightedCmsOp X τ R ω P μ x = v := by
  rw [weightedCmsOp_eq_sum_active hsub hR ω P hμ hx,
    Finset.sum_congr rfl fun j hj ↦ by rw [hP j hj], ← Finset.sum_mul,
    sum_weightedCmsWeight_active_eq_one hsub hR hω hμ hx hcov, one_mul]

/-- Nodal value of `weightedCmsOp`: if $P_j(x_0) = v$ for all stencils $\tau_j \ni x_0$, then
`weightedCmsOp X τ R ω P μ x₀ = v`. -/
theorem weightedCmsOp_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) {v : ℝ}
    (hP : ∀ j, x₀ ∈ τ j → P j x₀ = v) :
    weightedCmsOp X τ R ω P μ x₀ = v := by
  classical
  rw [weightedCmsOp_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x₀ ∈ τ j)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ x₀ ∈ τ j),
      weightedCmsWeight X τ R ω μ j x₀ * P j x₀ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [weightedCmsWeight_node_of_not_mem R ω μ hx₀ (Finset.mem_filter.mp hj).2, zero_mul]
  have hmem : ∑ j ∈ Finset.univ.filter (fun j ↦ x₀ ∈ τ j),
      weightedCmsWeight X τ R ω μ j x₀ * P j x₀ =
      (∑ j ∈ Finset.univ.filter (fun j ↦ x₀ ∈ τ j), weightedCmsWeight X τ R ω μ j x₀) * v := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hP j (Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero, hmem, sum_weightedCmsWeight_node_mem hcovX hR hω hμ hx₀, one_mul]

/-- Exact reproduction of polynomials in `RadialBasis.euclideanPolySubspace s d` by
`weightedCmsOp` with local polynomial interpolants on unisolvent stencils. -/
theorem weightedCmsOp_polyInterp_reproduce {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {μ : ℝ} (hμ : 0 < μ) (huni : ∀ k, IsStencilUnisolvent s d (τ k))
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace s d)
    {x : EuclideanSpace ℝ (Fin s)} (hcov : x ∉ X → IsCovered τ R x) :
    weightedCmsOp X τ R ω (fun k ↦ polyInterp s d (τ k) p) μ x = p x := by
  have hpoly : ∀ k : κ, polyInterp s d (τ k) p x = p x := fun k ↦
    congrFun (polyInterp_eq_self_of_mem (huni k) hp) x
  by_cases hx : x ∈ X
  · exact weightedCmsOp_node hcovX hR hω _ hμ hx fun k _ ↦ hpoly k
  · have hRpos : ∀ k, 0 < R k := fun k ↦
      lt_of_le_of_lt (Metric.diam_nonneg (s := (τ k : Set (EuclideanSpace ℝ (Fin s))))) (hR k)
    exact weightedCmsOp_eq_of_forall_eq hsub hRpos hω _ hμ hx (hcov hx) fun k _ ↦ hpoly k

/-- Continuity and nodal interpolation limit of `weightedCmsOp` at every node $x_0 \in X$. -/
theorem tendsto_weightedCmsOp_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R ω : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (hω : ∀ k, 0 < ω k) {P : κ → EuclideanSpace ℝ (Fin s) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) (hPcont : ∀ j, ContinuousAt (P j) x₀)
    {v : ℝ} (hP : ∀ j, x₀ ∈ τ j → P j x₀ = v) :
    Tendsto (weightedCmsOp X τ R ω P μ) (𝓝 x₀) (𝓝 v) := by
  have hlim : Tendsto (weightedCmsOp X τ R ω P μ) (𝓝 x₀) (𝓝 (weightedCmsOp X τ R ω P μ x₀)) := by
    rw [show weightedCmsOp X τ R ω P μ = fun x ↦ ∑ j : κ, weightedCmsWeight X τ R ω μ j x * P j x
      from funext fun x ↦ weightedCmsOp_def X τ R ω P μ x]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_weightedCmsWeight_node hcovX hR hω hμ j hx₀).mul (hPcont j)
  rwa [weightedCmsOp_node hcovX hR hω P hμ hx₀ hP] at hlim

/-- $C^{\lceil\mu\rceil - 1}$ regularity of `weightedCmsOp` on any covered set $U$ disjoint
from $X$. -/
theorem contDiffOn_weightedCmsOp {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k)
    {P : κ → EuclideanSpace ℝ (Fin s) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x)
    (hP : ∀ j, ContDiffOn ℝ (regularityOrder μ : ℕ) (P j) U) :
    ContDiffOn ℝ (regularityOrder μ : ℕ) (weightedCmsOp X τ R ω P μ) U := by
  rw [show weightedCmsOp X τ R ω P μ = fun x ↦ ∑ j : κ, weightedCmsWeight X τ R ω μ j x * P j x
    from funext fun x ↦ weightedCmsOp_def X τ R ω P μ x]
  exact ContDiffOn.sum fun j _ ↦
    (contDiffOn_weightedCmsWeight hsub hR hω hμ j hdisj hcov).mul (hP j)

/-- $C^{\lfloor\mu\rfloor}$ regularity of `weightedCmsOp` on a covered off-node set for
non-integer $\mu > 0$. -/
theorem contDiffOn_weightedCmsOp_of_not_nat {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k)
    {P : κ → EuclideanSpace ℝ (Fin s) → ℝ} {μ : ℝ} (hμ : 0 < μ) (hnot : ∀ n : ℕ, μ ≠ n)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x) (hP : ∀ j, ContDiffOn ℝ (Nat.floor μ : ℕ) (P j) U) :
    ContDiffOn ℝ (Nat.floor μ : ℕ) (weightedCmsOp X τ R ω P μ) U := by
  rw [← regularityOrder_of_not_nat hμ hnot] at hP ⊢
  exact contDiffOn_weightedCmsOp hsub hR hω hμ hdisj hcov hP

/-- $C^{n - 1}$ regularity of `weightedCmsOp` on a covered off-node set for integer
$\mu = n \ge 1$. -/
theorem contDiffOn_weightedCmsOp_natCast {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k)
    {P : κ → EuclideanSpace ℝ (Fin s) → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x) (hP : ∀ j, ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞) (P j) U) :
    ContDiffOn ℝ ((n - 1 : ℕ) : ℕ∞) (weightedCmsOp X τ R ω P (n : ℝ)) U := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  rw [← regularityOrder_natCast n] at hP ⊢
  exact contDiffOn_weightedCmsOp hsub hR hω hn0 hdisj hcov hP

/-- Convex-hull min--max enclosure for `weightedCmsOp` at every covered point $x \notin X$:
$\min_{j \in J_x} P_j(x) \le \widetilde{K}(x) \le \max_{j \in J_x} P_j(x)$. -/
theorem min_le_weightedCmsOp_and_le_max {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R ω : κ → ℝ} (hR : ∀ k, 0 < R k) (hω : ∀ k, 0 < ω k)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    (activeStencils τ R x).inf' hcov (fun j ↦ P j x) ≤ weightedCmsOp X τ R ω P μ x ∧
      weightedCmsOp X τ R ω P μ x ≤ (activeStencils τ R x).sup' hcov (fun j ↦ P j x) := by
  have hsum1 := sum_weightedCmsWeight_active_eq_one hsub hR hω hμ hx hcov
  have hact := weightedCmsOp_eq_sum_active hsub hR ω P hμ hx
  have hw0 : ∀ j, 0 ≤ weightedCmsWeight X τ R ω μ j x := fun j ↦
    weightedCmsWeight_nonneg X τ R (fun k ↦ (hω k).le) μ j x
  constructor
  · rw [hact]
    calc (activeStencils τ R x).inf' hcov (fun j ↦ P j x)
        = (∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x) *
            (activeStencils τ R x).inf' hcov (fun j ↦ P j x) := by rw [hsum1, one_mul]
      _ = ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x *
            (activeStencils τ R x).inf' hcov (fun j ↦ P j x) := Finset.sum_mul ..
      _ ≤ ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x * P j x :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun k ↦ P k x) hj) (hw0 j)
  · rw [hact]
    calc ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x * P j x
        ≤ ∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x *
            (activeStencils τ R x).sup' hcov (fun j ↦ P j x) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ P k x) hj) (hw0 j)
      _ = (∑ j ∈ activeStencils τ R x, weightedCmsWeight X τ R ω μ j x) *
            (activeStencils τ R x).sup' hcov (fun j ↦ P j x) := (Finset.sum_mul ..).symm
      _ = (activeStencils τ R x).sup' hcov (fun j ↦ P j x) := by rw [hsum1, one_mul]

/-- Linear compact multinode Shepard operator $\widetilde{M}_\mu(x) =
\sum_{j \in \kappa} \widetilde{W}_{\mu,j}(x) P_j(x)$. -/
noncomputable def cmsOp (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) : ℝ :=
  weightedCmsOp X τ R (fun _ ↦ 1) P μ x

/-- Definitional formula for `Shepard.cmsOp`. -/
theorem cmsOp_def (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    cmsOp X τ R P μ x = weightedCmsOp X τ R (fun _ ↦ 1) P μ x := rfl

/-- Sum formula for `Shepard.cmsOp` in terms of `Shepard.cmsWeight`. -/
theorem cmsOp_eq_sum (X : Finset (EuclideanSpace ℝ (Fin s)))
    (τ : κ → Finset (EuclideanSpace ℝ (Fin s))) (R : κ → ℝ)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin s)) :
    cmsOp X τ R P μ x = ∑ j : κ, cmsWeight X τ R μ j x * P j x := rfl

/-- Active-set representation of `cmsOp` away from $X$. -/
theorem cmsOp_eq_sum_active {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) :
    cmsOp X τ R P μ x = ∑ j ∈ activeStencils τ R x, cmsWeight X τ R μ j x * P j x :=
  weightedCmsOp_eq_sum_active hsub hR (fun _ ↦ 1) P hμ hx

/-- Nodal value of `cmsOp`. -/
theorem cmsOp_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    (P : κ → EuclideanSpace ℝ (Fin s) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) {v : ℝ}
    (hP : ∀ j, x₀ ∈ τ j → P j x₀ = v) : cmsOp X τ R P μ x₀ = v :=
  weightedCmsOp_node hcovX hR (fun _ ↦ zero_lt_one) P hμ hx₀ hP

/-- Exact reproduction of `RadialBasis.euclideanPolySubspace s d` by the linear CMS operator
`cmsOp`. -/
theorem cmsOp_polyInterp_reproduce {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    {μ : ℝ} (hμ : 0 < μ) (huni : ∀ k, IsStencilUnisolvent s d (τ k))
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace s d)
    {x : EuclideanSpace ℝ (Fin s)} (hcov : x ∉ X → IsCovered τ R x) :
    cmsOp X τ R (fun k ↦ polyInterp s d (τ k) p) μ x = p x :=
  weightedCmsOp_polyInterp_reproduce hsub hcovX hR (fun _ ↦ zero_lt_one) hμ huni hp hcov

/-- Continuity and nodal interpolation limit of `cmsOp` at every node $x_0 \in X$. -/
theorem tendsto_cmsOp_node {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hcovX : ∀ y ∈ X, ∃ k, y ∈ τ k)
    {R : κ → ℝ} (hR : ∀ k, Metric.diam (τ k : Set (EuclideanSpace ℝ (Fin s))) < R k)
    {P : κ → EuclideanSpace ℝ (Fin s) → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin s)} (hx₀ : x₀ ∈ X) (hPcont : ∀ j, ContinuousAt (P j) x₀)
    {v : ℝ} (hP : ∀ j, x₀ ∈ τ j → P j x₀ = v) :
    Tendsto (cmsOp X τ R P μ) (𝓝 x₀) (𝓝 v) :=
  tendsto_weightedCmsOp_node hcovX hR (fun _ ↦ zero_lt_one) hμ hx₀ hPcont hP

/-- $C^{\lceil\mu\rceil - 1}$ regularity of `cmsOp` on any covered set disjoint from $X$. -/
theorem contDiffOn_cmsOp {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) {P : κ → EuclideanSpace ℝ (Fin s) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) {U : Set (EuclideanSpace ℝ (Fin s))}
    (hdisj : Disjoint U (X : Set (EuclideanSpace ℝ (Fin s))))
    (hcov : ∀ x ∈ U, IsCovered τ R x)
    (hP : ∀ j, ContDiffOn ℝ (regularityOrder μ : ℕ) (P j) U) :
    ContDiffOn ℝ (regularityOrder μ : ℕ) (cmsOp X τ R P μ) U :=
  contDiffOn_weightedCmsOp hsub hR (fun _ ↦ zero_lt_one) hμ hdisj hcov hP

/-- Convex-hull min--max enclosure for `cmsOp` at any covered point $x \notin X$. -/
theorem min_le_cmsOp_and_le_max {X : Finset (EuclideanSpace ℝ (Fin s))}
    {τ : κ → Finset (EuclideanSpace ℝ (Fin s))} (hsub : ∀ k, τ k ⊆ X)
    {R : κ → ℝ} (hR : ∀ k, 0 < R k) (P : κ → EuclideanSpace ℝ (Fin s) → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∉ X) (hcov : IsCovered τ R x) :
    (activeStencils τ R x).inf' hcov (fun j ↦ P j x) ≤ cmsOp X τ R P μ x ∧
      cmsOp X τ R P μ x ≤ (activeStencils τ R x).sup' hcov (fun j ↦ P j x) :=
  min_le_weightedCmsOp_and_le_max hsub hR (fun _ ↦ zero_lt_one) P hμ hx hcov

end WeightedCms

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma single_norm_sub_one (a b : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b‖ = |a - b| := by
  have hsub : EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b =
      EuclideanSpace.single (0 : Fin 1) (a - b) := by ext i; fin_cases i; simp
  rw [hsub, PiLp.norm_single, Real.norm_eq_abs]

private lemma single_eq_iff_one (a b : ℝ) :
    EuclideanSpace.single (0 : Fin 1) a = EuclideanSpace.single (0 : Fin 1) b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h, fun h ↦ h ▸ rfl⟩

private lemma fillDistance_symmetric_two_nodes :
    Metric.fillDistance
      ({EuclideanSpace.single (0 : Fin 1) (-1 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 1)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) = 1 := by
  let pNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  let pPos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {pNeg, pPos}
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2
  have h0eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by
    ext i; fin_cases i; simp
  have hle : Metric.fillDistance X Ω ≤ 1 := by
    rw [Metric.fillDistance_le_iff ⟨0, Metric.mem_ball_self (by norm_num)⟩ Metric.isBounded_ball]
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzeq : z = EuclideanSpace.single 0 (z 0) := by ext i; fin_cases i; simp
    have habs : |z 0| < 2 := by
      have hn : ‖z‖ = |z 0| := by
        conv_lhs => rw [hzeq]
        rw [PiLp.norm_single, Real.norm_eq_abs]
      rwa [← hn]
    rcases le_or_gt 0 (z 0) with hz0 | hz0
    · refine (Metric.infDist_le_dist_of_mem (by simp [X] : pPos ∈ X)).trans ?_
      rw [dist_eq_norm, hzeq, single_norm_sub_one, abs_le]
      rw [abs_lt] at habs; constructor <;> linarith
    · refine (Metric.infDist_le_dist_of_mem (by simp [X] : pNeg ∈ X)).trans ?_
      rw [dist_eq_norm, hzeq, single_norm_sub_one, abs_le]
      rw [abs_lt] at habs; constructor <;> linarith
  have hge : 1 ≤ Metric.fillDistance X Ω := by
    refine le_trans ?_
      (Metric.le_fillDistance_of_mem Metric.isBounded_ball (Metric.mem_ball_self (by norm_num)))
    refine (Metric.le_infDist ⟨pPos, by simp [X]⟩).mpr fun y hy ↦ ?_
    rcases hy with rfl | rfl <;> (rw [dist_eq_norm, h0eq, single_norm_sub_one]; norm_num)
  exact le_antisymm hle hge

/-- Non-vacuity witness for `coverage_of_fillDistance_lt` and `IsCovered` on
`EuclideanSpace ℝ (Fin 1)`: for $X = \{-e_0, e_0\} \subset \Omega = B(0, 2)$ with singleton
stencils and $h = 2 > 1 = h_{X,\Omega}$, $\Omega$ is covered and `IsCovered` holds at $0$. -/
theorem coverage_of_fillDistance_lt_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)}
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2
    let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦
      if i = 0 then {EuclideanSpace.single 0 (-1 : ℝ)} else {EuclideanSpace.single 0 (1 : ℝ)}
    Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω < 2 ∧
      Ω ⊆ ⋃ j : Fin 2, interior (stencilSupport (stencilRadius 2 (τ j)) (τ j)) ∧
      IsCovered τ (fun j ↦ stencilRadius 2 (τ j)) 0 := by
  dsimp only
  let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦
    if i = 0 then {EuclideanSpace.single 0 (-1 : ℝ)} else {EuclideanSpace.single 0 (1 : ℝ)}
  have hfd : Metric.fillDistance
      (({EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) = 1 := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using fillDistance_symmetric_two_nodes
  have hlt : Metric.fillDistance
      (({EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) < 2 := by rw [hfd]; norm_num
  have hcovX : ∀ y ∈ ({EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))), ∃ j : Fin 2, y ∈ τ j := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, by simp [τ]⟩
    · exact ⟨1, by simp [τ]⟩
  exact ⟨hlt, coverage_of_fillDistance_lt (Finset.insert_nonempty _ _) Metric.isBounded_ball
      hcovX hlt,
    isCovered_of_fillDistance_lt (Finset.insert_nonempty _ _) Metric.isBounded_ball hcovX hlt
      (Metric.mem_ball_self (by norm_num))⟩

/-- Sharpness witness for `coverage_of_fillDistance_lt` and negative witness for `IsCovered`:
when $h = h_{X,\Omega} = 1$ on $X = \{-e_0, e_0\} \subset \Omega = B(0, 2)$ in
`EuclideanSpace ℝ (Fin 1)`, $0 \in \Omega$ lies on both support boundaries and is not covered. -/
theorem not_covered_of_eq_fillDistance_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)}
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2
    let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦
      if i = 0 then {EuclideanSpace.single 0 (-1 : ℝ)} else {EuclideanSpace.single 0 (1 : ℝ)}
    let h := Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω
    h = 1 ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω ∧
      ¬ IsCovered τ (fun j ↦ stencilRadius h (τ j)) 0 := by
  dsimp only
  have hfd : Metric.fillDistance
      (({EuclideanSpace.single 0 (-1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) = 1 := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using fillDistance_symmetric_two_nodes
  refine ⟨hfd, Metric.mem_ball_self (by norm_num), ?_⟩
  rw [hfd, isCovered_iff]; rintro ⟨j, hj⟩
  have h0eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by
    ext i; fin_cases i; simp
  have hrad : ∀ a : EuclideanSpace ℝ (Fin 1), stencilRadius 1 ({a} : Finset _) = 1 := fun a ↦ by
    rw [stencilRadius_def, Finset.coe_singleton, Metric.diam_singleton, zero_add]
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, hrad] at hj
    have hlt := (mem_interior_stencilSupport_iff zero_lt_one).mp hj _ (Finset.mem_singleton_self _)
    rw [h0eq, single_norm_sub_one] at hlt; norm_num at hlt
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, hrad] at hj
    have hlt := (mem_interior_stencilSupport_iff zero_lt_one).mp hj _ (Finset.mem_singleton_self _)
    rw [h0eq, single_norm_sub_one] at hlt; norm_num at hlt

/-- Boundary regularity sharpness witness for even integer $\mu = 2$ and arbitrary positive
weights $\omega_0, \omega_1 > 0$: on `EuclideanSpace ℝ (Fin 1)` with $\Omega = (-1, 4)$
(`Metric.ball (EuclideanSpace.single 0 (3 / 2 : ℝ)) (5 / 2)`), nodes $X = \{0, 3 e_0\}$, singleton
stencils ($d = 0$), and $h = 2 > h_{X,\Omega} = 3/2$ (so $R_k = 2$), the weighted CMS weight
$\widetilde{B}_{2,0}^\omega$ satisfies $h_{X,\Omega} = 3/2 < 2$, belongs to
$C^1(\Omega \setminus X)$ (`regularityOrder 2 = 1`), yet fails to be $C^2$ at the support boundary
point $x_* = 2 e_0 \in \Omega \setminus X$ (as does $\widetilde{M}_2^\omega$ for $P_0 \equiv 1$,
$P_1 \equiv 0$). -/
theorem weightedCmsWeight_even_not_contDiffAt_boundary_witness (ω : Fin 2 → ℝ) (hω : ∀ k, 0 < ω k) :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {EuclideanSpace.single 0 (0 : ℝ), EuclideanSpace.single 0 (3 : ℝ)}
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      Metric.ball (EuclideanSpace.single 0 (3 / 2 : ℝ)) (5 / 2)
    let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦
      if i = 0 then {EuclideanSpace.single 0 (0 : ℝ)} else {EuclideanSpace.single 0 (3 : ℝ)}
    let R : Fin 2 → ℝ := fun _ ↦ 2
    let P : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 1 else 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
    Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω = 3 / 2 ∧
      Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω < (2 : ℝ) ∧
      x₀ ∈ Ω \ (X : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ContDiffOn ℝ 1 (weightedCmsWeight X τ R ω 2 0)
        (Ω \ (X : Set (EuclideanSpace ℝ (Fin 1)))) ∧
      ¬ ContDiffAt ℝ 2 (weightedCmsWeight X τ R ω 2 0) x₀ ∧
      ¬ ContDiffAt ℝ 2 (weightedCmsOp X τ R ω P 2) x₀ := by
  dsimp only
  let p₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (0 : ℝ)
  let p₃ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 : ℝ)
  let cΩ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  let X : Finset (EuclideanSpace ℝ (Fin 1)) := {p₀, p₃}
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball cΩ (5 / 2)
  let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦ if i = 0 then {p₀} else {p₃}
  let R : Fin 2 → ℝ := fun _ ↦ 2
  let P : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hτ0 : τ 0 = {p₀} := by simp [τ]
  have hτ1 : τ 1 = {p₃} := by simp [τ, h10]
  have hsub : ∀ k : Fin 2, τ k ⊆ X := fun k ↦ by fin_cases k <;> simp [τ, X]
  have hcovX : ∀ y ∈ X, ∃ j : Fin 2, y ∈ τ j := fun y hy ↦ by
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, by simp [τ]⟩
    · exact ⟨1, by simp [τ]⟩
  have hR_eq : R = fun j ↦ stencilRadius 2 (τ j) := by
    ext j; fin_cases j <;> simp [R, τ, stencilRadius_def]
  have hRpos : ∀ k : Fin 2, 0 < R k := fun _ ↦ by norm_num [R]
  have hμ : (0 : ℝ) < 2 := by norm_num
  have hfill_le : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω ≤ 3 / 2 := by
    rw [Metric.fillDistance_le_iff ⟨cΩ, Metric.mem_ball_self (by norm_num)⟩ Metric.isBounded_ball]
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzeq : z = EuclideanSpace.single 0 (z 0) := by ext i; fin_cases i; simp
    have hz_norm : ‖z - cΩ‖ = |z 0 - 3 / 2| := by
      conv_lhs => rw [hzeq]
      rw [single_norm_sub_one]
    rw [hz_norm, abs_lt] at hz
    rcases le_or_gt (z 0) (3 / 2) with hz_le | hz_gt
    · refine (Metric.infDist_le_dist_of_mem (by simp [X] : p₀ ∈ (X : Set _))).trans ?_
      rw [dist_eq_norm, hzeq, single_norm_sub_one, sub_zero, abs_le]
      constructor <;> linarith
    · refine (Metric.infDist_le_dist_of_mem (by simp [X] : p₃ ∈ (X : Set _))).trans ?_
      rw [dist_eq_norm, hzeq, single_norm_sub_one, abs_le]
      constructor <;> linarith
  have hfill_ge : 3 / 2 ≤ Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω := by
    refine le_trans ?_
      (Metric.le_fillDistance_of_mem Metric.isBounded_ball (Metric.mem_ball_self (by norm_num)))
    refine (Metric.le_infDist ⟨p₀, by simp [X]⟩).mpr fun y hy ↦ ?_
    simp only [Finset.mem_coe, X, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> (rw [dist_eq_norm, single_norm_sub_one]; norm_num)
  have hfill : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω = 3 / 2 :=
    le_antisymm hfill_le hfill_ge
  have hfill_lt : Metric.fillDistance (X : Set (EuclideanSpace ℝ (Fin 1))) Ω < 2 := by
    rw [hfill]; norm_num
  have hx₀_mem_Ω : x₀ ∈ Ω := by
    rw [Metric.mem_ball, dist_eq_norm, single_norm_sub_one]; norm_num
  have hx₀_notX : x₀ ∉ (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, X, x₀, p₀, p₃,
      single_eq_iff_one]
    norm_num
  have hcovΩ : ∀ z ∈ Ω \ (X : Set (EuclideanSpace ℝ (Fin 1))), IsCovered τ R z := fun z hz ↦ by
    rw [hR_eq]
    exact isCovered_of_fillDistance_lt (Finset.insert_nonempty _ _) Metric.isBounded_ball hcovX
      hfill_lt hz.1
  have hcd1 : ContDiffOn ℝ 1 (weightedCmsWeight X τ R ω 2 0)
      (Ω \ (X : Set (EuclideanSpace ℝ (Fin 1)))) := by
    have hord : regularityOrder (2 : ℝ) = 1 := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, regularityOrder_natCast]
    have hon := contDiffOn_weightedCmsWeight hsub hRpos hω hμ 0
      disjoint_sdiff_self_left hcovΩ
    rwa [hord] at hon
  have hnot2 : ¬ ContDiffAt ℝ 2 (weightedCmsWeight X τ R ω 2 0) x₀ := by
    intro hcd2
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    have hγ_cd : ContDiff ℝ 2 γ := by
      rw [show γ = fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
        funext fun t ↦ by ext i; fin_cases i; simp [γ]]
      exact contDiff_id.smul contDiff_const
    let w : ℝ → ℝ := fun t ↦ weightedCmsWeight X τ R ω 2 0 (γ t)
    have hw_cd : ContDiffAt ℝ 2 w 2 :=
      show ContDiffAt ℝ 2 (weightedCmsWeight X τ R ω 2 0 ∘ γ) 2 from hcd2.comp 2 hγ_cd.contDiffAt
    let u : ℝ → ℝ := fun t ↦ cmsUnnormWeight (τ 0) 2 2 (γ t)
    let v : ℝ → ℝ := fun t ↦ cmsUnnormWeight (τ 1) 2 2 (γ t)
    have hv_eq : ∀ᶠ t in 𝓝 (2 : ℝ), v t = ((3 - t)⁻¹ - (2 : ℝ)⁻¹) ^ (2 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 5 / 2)] with t ht
      have hnorm : ‖γ t - p₃‖ = 3 - t := by
        rw [single_norm_sub_one, abs_of_neg (by linarith [ht.2])]; ring
      have hpos : 0 < (3 - t)⁻¹ - (2 : ℝ)⁻¹ :=
        sub_pos.mpr (inv_strictAnti₀ (by linarith [ht.2]) (by linarith [ht.1]))
      simp only [v, hτ1, cmsUnnormWeight_def, Finset.prod_singleton, frankeNielsonUnnorm_def,
        hnorm, max_eq_left hpos.le]
    have hv_cd : ContDiffAt ℝ 2 v 2 := by
      have hlin : ContDiffAt ℝ 2 (fun t : ℝ ↦ (3 - t)⁻¹ - (2 : ℝ)⁻¹) 2 :=
        ((contDiffAt_const.sub contDiffAt_id).inv (by norm_num)).sub contDiffAt_const
      exact (hlin.rpow_const_of_ne (by norm_num)).congr_of_eventuallyEq hv_eq
    have hw_val : w 2 = 0 := by
      have hx0_notX' : x₀ ∉ X := hx₀_notX
      have hx0_not0 : x₀ ∉ τ 0 := by
        simp only [hτ0, Finset.mem_singleton, x₀, p₀, single_eq_iff_one]; norm_num
      have hnot_act : (0 : Fin 2) ∉ activeStencils τ R x₀ := by
        rw [mem_activeStencils_iff_forall_lt (hRpos 0), hτ0]
        push Not; refine ⟨p₀, Finset.mem_singleton_self _, ?_⟩
        rw [single_norm_sub_one]; norm_num [R]
      exact weightedCmsWeight_eq_zero_of_not_mem_active ω hx0_notX' hx0_not0 (hRpos 0) hμ hnot_act
    have hu_eq_vw : ∀ᶠ t in 𝓝 (2 : ℝ), u t = (ω 1 / ω 0) * (v t * w t / (1 - w t)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 5 / 2)] with t ht
      have hnotX : γ t ∉ X := by
        simp only [Finset.mem_insert, Finset.mem_singleton, X, γ, p₀, p₃, single_eq_iff_one]
        rintro (rfl | rfl) <;> linarith [ht.1, ht.2]
      have hw_form : w t = (ω 0 * u t) / (ω 0 * u t + ω 1 * v t) := by
        simp only [w, weightedCmsWeight_of_not_mem τ R ω 2 0 hnotX, Fin.sum_univ_two, u, v, R]
      have hv_pos : 0 < v t := by
        have hnot1 : γ t ∉ τ 1 := by
          simp only [hτ1, Finset.mem_singleton, γ, p₃, single_eq_iff_one]; linarith [ht.2]
        exact (cmsUnnormWeight_pos_iff hnot1 (by norm_num) hμ).mpr fun y hy ↦ by
          rw [hτ1, Finset.mem_singleton] at hy; subst hy
          rw [single_norm_sub_one, abs_of_neg (by linarith [ht.2])]; linarith [ht.1]
      have hden_pos : 0 < ω 0 * u t + ω 1 * v t := by
        have hu_nn : 0 ≤ u t := cmsUnnormWeight_nonneg (τ 0) 2 2 (γ t)
        have h0_nn : 0 ≤ ω 0 * u t := mul_nonneg (hω 0).le hu_nn
        have h1_pos : 0 < ω 1 * v t := mul_pos (hω 1) hv_pos
        linarith
      have h1w : 1 - w t = (ω 1 * v t) / (ω 0 * u t + ω 1 * v t) := by
        rw [hw_form]; field_simp [hden_pos.ne']; ring
      rw [h1w, hw_form]
      have hden_ne' : u t * ω 0 + ω 1 * v t ≠ 0 := by linarith
      field_simp [hden_pos.ne', hden_ne', hv_pos.ne', (hω 0).ne', (hω 1).ne']
    have hu_cd : ContDiffAt ℝ 2 u 2 := by
      have hden_ne : 1 - w 2 ≠ 0 := by rw [hw_val]; norm_num
      exact (contDiffAt_const.mul ((hv_cd.mul hw_cd).div (contDiffAt_const.sub hw_cd)
        hden_ne)).congr_of_eventuallyEq hu_eq_vw
    have hposPart_eq : ∀ᶠ t in 𝓝 (2 : ℝ),
        (max (2 - t) 0) ^ (2 : ℝ) = (t * (2 : ℝ)) ^ (2 : ℝ) * u t := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 5 / 2)] with t ht
      have ht0 : γ t ≠ p₀ := fun h ↦ by
        rw [single_eq_iff_one] at h; linarith [ht.1]
      have hnorm : ‖γ t - p₀‖ = t := by
        rw [single_norm_sub_one, sub_zero, abs_of_pos (by linarith [ht.1])]
      have hu_div : u t = (max (2 - t) 0) ^ (2 : ℝ) / (t * (2 : ℝ)) ^ (2 : ℝ) := by
        simp only [u, hτ0, cmsUnnormWeight_def, Finset.prod_singleton]
        rw [frankeNielsonUnnorm_eq_div ht0 (by norm_num) 2, hnorm]
      rw [hu_div, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by linarith [ht.1]) 2).ne']
    have hposPart_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ (max (2 - t) 0) ^ (2 : ℝ)) 2 :=
      (((contDiffAt_id.mul contDiffAt_const).rpow_const_of_ne (by norm_num)).mul
        hu_cd).congr_of_eventuallyEq hposPart_eq
    have hshift : ContDiffAt ℝ 2 (fun s : ℝ ↦ (max s 0) ^ ((2 : ℕ) : ℝ)) 0 := by
      have hposPart_cd' : ContDiffAt ℝ 2 (fun t : ℝ ↦ (max (2 - t) 0) ^ (2 : ℝ))
          ((fun s : ℝ ↦ 2 - s) 0) := by simpa using hposPart_cd
      have hcomp := hposPart_cd'.comp (0 : ℝ)
        (contDiffAt_const (c := (2 : ℝ)).sub contDiffAt_id)
      simpa [Function.comp_def] using hcomp
    exact not_contDiffAt_posPart_pow (n := 2) (by omega) hshift
  have hop_eq : weightedCmsOp X τ R ω P 2 = weightedCmsWeight X τ R ω 2 0 := by
    ext x; simp [weightedCmsOp_def, P]
  exact ⟨hfill, hfill_lt, ⟨hx₀_mem_Ω, hx₀_notX⟩, hcd1, hnot2, hop_eq ▸ hnot2⟩

/-- Unweighted specialization ($\omega \equiv 1$) of
`weightedCmsWeight_even_not_contDiffAt_boundary_witness` for `cmsWeight` and `cmsOp`. -/
theorem cmsWeight_even_not_contDiffAt_boundary_witness :
    let X : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {EuclideanSpace.single 0 (0 : ℝ), EuclideanSpace.single 0 (3 : ℝ)}
    let τ : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := fun i ↦
      if i = 0 then {EuclideanSpace.single 0 (0 : ℝ)} else {EuclideanSpace.single 0 (3 : ℝ)}
    let R : Fin 2 → ℝ := fun _ ↦ 2
    let P : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 1 else 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
    ContDiffAt ℝ 1 (cmsWeight X τ R 2 0) x₀ ∧
      ¬ ContDiffAt ℝ 2 (cmsWeight X τ R 2 0) x₀ ∧
      ¬ ContDiffAt ℝ 2 (cmsOp X τ R P 2) x₀ := by
  dsimp only
  have hw :=
    weightedCmsWeight_even_not_contDiffAt_boundary_witness (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let X : Finset (EuclideanSpace ℝ (Fin 1)) :=
    {EuclideanSpace.single 0 (0 : ℝ), EuclideanSpace.single 0 (3 : ℝ)}
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
    Metric.ball (EuclideanSpace.single 0 (3 / 2 : ℝ)) (5 / 2)
  have hopen : IsOpen (Ω \ (X : Set (EuclideanSpace ℝ (Fin 1)))) :=
    Metric.isOpen_ball.sdiff X.finite_toSet.isClosed
  have hcdAt : ContDiffAt ℝ 1
      (weightedCmsWeight X (fun i : Fin 2 ↦ if i = 0 then {EuclideanSpace.single 0 (0 : ℝ)}
        else {EuclideanSpace.single 0 (3 : ℝ)}) (fun _ ↦ 2) (fun _ ↦ 1) 2 0)
      (EuclideanSpace.single 0 (2 : ℝ)) :=
    hw.2.2.2.1.contDiffAt (hopen.mem_nhds hw.2.2.1)
  simpa only [cmsWeight_def, cmsOp_def] using ⟨hcdAt, hw.2.2.2.2.1, hw.2.2.2.2.2⟩

end Witnesses

end Shepard
