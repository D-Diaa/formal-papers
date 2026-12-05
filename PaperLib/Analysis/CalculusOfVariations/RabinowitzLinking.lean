module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rabinowitz's Classical Linking Theorem in Hilbert Spaces

Formalizes Rabinowitz's classical linking theorem on real Hilbert spaces under standard Lean
axioms, combining Brouwer topological degree (`Dynamics.brouwerDegree`) on finite-dimensional
subspaces with Ekeland's minimax principle on continuous path spaces.

## Main declarations

- `PaperLib.CriticalPoint.linkingCylinder`, `PaperLib.CriticalPoint.linkingCylinderBoundary`,
  `PaperLib.CriticalPoint.linkingOrthogonalSphere`: the cylinder $Q$, boundary $\partial Q$, and
  orthogonal sphere $S_\rho$.
- `PaperLib.CriticalPoint.linkingCylinderParamSet`,
  `PaperLib.CriticalPoint.linkingCylinderParamBoundary`,
  `PaperLib.CriticalPoint.linkingCylinderEmbedding`,
  `PaperLib.CriticalPoint.rabinowitzLinkingPaths`,
  `PaperLib.CriticalPoint.rabinowitzLinkingLevel`: parameter domain, embedding, admissible
  deformations, and minimax critical level.
- `PaperLib.CriticalPoint.exists_mem_linkingOrthogonalSphere_of_mem_rabinowitzLinkingPaths`:
  cylinder-sphere topological intersection via Brouwer degree.
- `PaperLib.CriticalPoint.exists_isPalaisSmaleSeqAt_rabinowitzLinkingLevel`,
  `PaperLib.CriticalPoint.rabinowitz_linking`,
  `PaperLib.CriticalPoint.rabinowitz_linking_of_isPalaisSmale`: Palais--Smale sequence existence
  and critical-point attainment.
- `PaperLib.CriticalPoint.not_rabinowitz_linking_without_sphere_bound`: sharpness counterexample on
  `EuclideanSpace ℝ (Fin 2)`.

Following P. H. Rabinowitz, in *Nonlinear Analysis*,
Academic Press, 1978, pp. 161--177, and M. Struwe, *Variational Methods*, 2nd ed., Springer, 1996:
- `\label{def:cov-linking-cylinder}`, `\label{def:cov-rabinowitz-linking-paths}`,
  `\label{thm:cov-rabinowitz-intersection}`, `\label{thm:cov-rabinowitz-linking}`,
  `\label{prop:cov-rabinowitz-witnesses}`.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace PaperLib.CriticalPoint

section Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Rabinowitz linking cylinder $Q = \{y + s e \mid y \in Y,\ \|y\| \le R,\ s \in [0, R]\}$
built over a subspace $Y \le H$ in direction $e \in H$. -/
def linkingCylinder (Y : Submodule ℝ H) (e : H) (R : ℝ) : Set H :=
  {u : H | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, u = y + s • e}

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingCylinder`. -/
theorem linkingCylinder_def (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    linkingCylinder Y e R = {u : H | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, u = y + s • e} := by
  rfl

/-- Membership characterization for `PaperLib.CriticalPoint.linkingCylinder`. -/
@[grind =] theorem mem_linkingCylinder_iff {Y : Submodule ℝ H} {e u : H} {R : ℝ} :
    u ∈ linkingCylinder Y e R ↔ ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, u = y + s • e := by rfl

/-- The relative boundary $\partial Q$ of the Rabinowitz linking cylinder, consisting of points
$y + s e \in Q$ where $\|y\| = R$, $s = 0$, or $s = R$. -/
def linkingCylinderBoundary (Y : Submodule ℝ H) (e : H) (R : ℝ) : Set H :=
  {u : H | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, (‖y‖ = R ∨ s = 0 ∨ s = R) ∧ u = y + s • e}

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingCylinderBoundary`. -/
theorem linkingCylinderBoundary_def (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    linkingCylinderBoundary Y e R =
      {u : H | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R,
        (‖y‖ = R ∨ s = 0 ∨ s = R) ∧ u = y + s • e} := by rfl

/-- Membership characterization for `PaperLib.CriticalPoint.linkingCylinderBoundary`. -/
@[grind =] theorem mem_linkingCylinderBoundary_iff {Y : Submodule ℝ H} {e u : H} {R : ℝ} :
    u ∈ linkingCylinderBoundary Y e R ↔
      ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, (‖y‖ = R ∨ s = 0 ∨ s = R) ∧ u = y + s • e := by rfl

/-- The orthogonal sphere $S_\rho = \{z \in Y^\perp \mid \|z\| = \rho\}$ complementary to $Y$. -/
def linkingOrthogonalSphere (Y : Submodule ℝ H) (ρ : ℝ) : Set H :=
  {z : H | z ∈ Yᗮ ∧ ‖z‖ = ρ}

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingOrthogonalSphere`. -/
theorem linkingOrthogonalSphere_def (Y : Submodule ℝ H) (ρ : ℝ) :
    linkingOrthogonalSphere Y ρ = {z : H | z ∈ Yᗮ ∧ ‖z‖ = ρ} := by rfl

/-- Membership characterization for `PaperLib.CriticalPoint.linkingOrthogonalSphere`. -/
@[simp, grind =] theorem mem_linkingOrthogonalSphere_iff {Y : Submodule ℝ H} {z : H} {ρ : ℝ} :
    z ∈ linkingOrthogonalSphere Y ρ ↔ z ∈ Yᗮ ∧ ‖z‖ = ρ := by rfl

/-- Every point of `linkingCylinderBoundary Y e R` belongs to `linkingCylinder Y e R`. -/
theorem linkingCylinderBoundary_subset_linkingCylinder (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    linkingCylinderBoundary Y e R ⊆ linkingCylinder Y e R := by
  rintro u ⟨y, hy, hyR, s, hs, -, rfl⟩; exact ⟨y, hy, hyR, s, hs, rfl⟩

/-- When $R \ge 0$, the origin belongs to `linkingCylinderBoundary Y e R`. -/
theorem zero_mem_linkingCylinderBoundary (Y : Submodule ℝ H) (e : H) {R : ℝ} (hR : 0 ≤ R) :
    (0 : H) ∈ linkingCylinderBoundary Y e R :=
  ⟨0, Y.zero_mem, by simp [hR], 0, ⟨le_rfl, hR⟩, Or.inr (Or.inl rfl), by simp⟩

/-- When $R \ge 0$, the origin belongs to `linkingCylinder Y e R`. -/
theorem zero_mem_linkingCylinder (Y : Submodule ℝ H) (e : H) {R : ℝ} (hR : 0 ≤ R) :
    (0 : H) ∈ linkingCylinder Y e R :=
  linkingCylinderBoundary_subset_linkingCylinder Y e R (zero_mem_linkingCylinderBoundary Y e hR)

/-- If $e \in Y^\perp$ is a unit vector and $\rho \ge 0$, then $\rho e \in S_\rho$. -/
theorem smul_mem_linkingOrthogonalSphere {Y : Submodule ℝ H} {e : H} (he : e ∈ Yᗮ)
    (he_norm : ‖e‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ • e ∈ linkingOrthogonalSphere Y ρ :=
  ⟨Yᗮ.smul_mem ρ he, by rw [norm_smul, Real.norm_of_nonneg hρ, he_norm, mul_one]⟩

/-- For $e \in Y^\perp$ with $\|e\| = 1$ and $0 < \rho < R$, the cylinder boundary $\partial Q$
and the orthogonal sphere $S_\rho$ are disjoint. -/
theorem disjoint_linkingCylinderBoundary_linkingOrthogonalSphere {Y : Submodule ℝ H} {e : H}
    (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    Disjoint (linkingCylinderBoundary Y e R) (linkingOrthogonalSphere Y ρ) := by
  rw [disjoint_left]
  rintro u ⟨y, hy, -, s, hs, hbdy, rfl⟩ ⟨hu_orth, hu_norm⟩
  have hy_orth : y ∈ Yᗮ := by simpa using Yᗮ.sub_mem hu_orth (Yᗮ.smul_mem s he)
  have hy0 : y = 0 :=
    (Submodule.mem_bot ℝ).mp ((Submodule.inf_orthogonal_eq_bot Y).le ⟨hy, hy_orth⟩)
  subst hy0
  rw [zero_add, norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one] at hu_norm
  rcases hbdy with hR | rfl | rfl
  · rw [norm_zero] at hR; linarith
  · linarith
  · linarith

end Geometry

section ParameterSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The parameter cylinder $B_Y(0, R) \times [0, R] \subseteq Y \times \mathbb{R}$. -/
def linkingCylinderParamSet (Y : Submodule ℝ H) (R : ℝ) : Set (Y × ℝ) :=
  Metric.closedBall (0 : Y) R ×ˢ Icc (0 : ℝ) R

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingCylinderParamSet`. -/
theorem linkingCylinderParamSet_def (Y : Submodule ℝ H) (R : ℝ) :
    linkingCylinderParamSet Y R = Metric.closedBall (0 : Y) R ×ˢ Icc (0 : ℝ) R := by rfl

/-- Membership characterization for `PaperLib.CriticalPoint.linkingCylinderParamSet`. -/
@[simp, grind =] theorem mem_linkingCylinderParamSet_iff {Y : Submodule ℝ H} {R : ℝ} {q : Y × ℝ} :
    q ∈ linkingCylinderParamSet Y R ↔ ‖q.1‖ ≤ R ∧ q.2 ∈ Icc (0 : ℝ) R := by
  simp [linkingCylinderParamSet_def, Metric.mem_closedBall, dist_zero_right]

/-- The parameter boundary $\{ (y, s) \in B_Y(0, R) \times [0, R] \mid \|y\| = R \lor s = 0 \lor
s = R \}$. -/
def linkingCylinderParamBoundary (Y : Submodule ℝ H) (R : ℝ) :
    Set ↥(linkingCylinderParamSet Y R) :=
  {p | ‖p.1.1‖ = R ∨ p.1.2 = 0 ∨ p.1.2 = R}

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingCylinderParamBoundary`. -/
theorem linkingCylinderParamBoundary_def (Y : Submodule ℝ H) (R : ℝ) :
    linkingCylinderParamBoundary Y R = {p | ‖p.1.1‖ = R ∨ p.1.2 = 0 ∨ p.1.2 = R} := by rfl

/-- Membership characterization for `PaperLib.CriticalPoint.linkingCylinderParamBoundary`. -/
@[simp, grind =] theorem mem_linkingCylinderParamBoundary_iff {Y : Submodule ℝ H} {R : ℝ}
    {p : ↥(linkingCylinderParamSet Y R)} :
    p ∈ linkingCylinderParamBoundary Y R ↔ ‖p.1.1‖ = R ∨ p.1.2 = 0 ∨ p.1.2 = R := by rfl

/-- The parameter boundary `linkingCylinderParamBoundary Y R` is closed in the parameter
cylinder. -/
theorem isClosed_linkingCylinderParamBoundary (Y : Submodule ℝ H) (R : ℝ) :
    IsClosed (linkingCylinderParamBoundary Y R) := by
  have h1 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | ‖p.1.1‖ = R} :=
    isClosed_eq (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      continuous_const
  have h2 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | p.1.2 = 0} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have h3 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | p.1.2 = R} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  exact h1.union (h2.union h3)

/-- The canonical continuous embedding $(y, s) \mapsto y + s e$ of the parameter cylinder into
$H$. -/
def linkingCylinderEmbedding (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    C(↥(linkingCylinderParamSet Y R), H) where
  toFun p := (p.1.1 : H) + p.1.2 • e
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
      ((continuous_snd.comp continuous_subtype_val).smul continuous_const)

/-- Definitional unfolding of `PaperLib.CriticalPoint.linkingCylinderEmbedding`. -/
theorem linkingCylinderEmbedding_def (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    (linkingCylinderEmbedding Y e R : ↥(linkingCylinderParamSet Y R) → H) =
      fun p ↦ (p.1.1 : H) + p.1.2 • e := by rfl

/-- Pointwise evaluation of `PaperLib.CriticalPoint.linkingCylinderEmbedding`. -/
@[simp, grind =] theorem linkingCylinderEmbedding_apply (Y : Submodule ℝ H) (e : H) (R : ℝ)
    (p : ↥(linkingCylinderParamSet Y R)) :
    linkingCylinderEmbedding Y e R p = (p.1.1 : H) + p.1.2 • e := by rfl

/-- The range of `linkingCylinderEmbedding Y e R` equals `linkingCylinder Y e R`. -/
theorem range_linkingCylinderEmbedding (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    range (linkingCylinderEmbedding Y e R) = linkingCylinder Y e R := by
  ext u; constructor
  · rintro ⟨⟨⟨y, s⟩, hq⟩, rfl⟩
    rw [mem_linkingCylinderParamSet_iff] at hq; exact ⟨y, y.2, hq.1, s, hq.2, rfl⟩
  · rintro ⟨y, hy, hyR, s, hs, rfl⟩
    exact ⟨⟨(⟨y, hy⟩, s), mem_linkingCylinderParamSet_iff.mpr ⟨hyR, hs⟩⟩, rfl⟩

/-- The image of `linkingCylinderParamBoundary Y R` under `linkingCylinderEmbedding Y e R` equals
`linkingCylinderBoundary Y e R`. -/
theorem image_linkingCylinderParamBoundary (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    linkingCylinderEmbedding Y e R '' linkingCylinderParamBoundary Y R =
      linkingCylinderBoundary Y e R := by
  ext u; constructor
  · rintro ⟨⟨⟨y, s⟩, hq⟩, hbdy, rfl⟩
    rw [mem_linkingCylinderParamSet_iff] at hq
    exact ⟨y, y.2, hq.1, s, hq.2, mem_linkingCylinderParamBoundary_iff.mp hbdy, rfl⟩
  · rintro ⟨y, hy, hyR, s, hs, hbdy, rfl⟩
    exact ⟨⟨(⟨y, hy⟩, s), mem_linkingCylinderParamSet_iff.mpr ⟨hyR, hs⟩⟩, hbdy, rfl⟩

/-- The admissible Rabinowitz linking path space, consisting of all continuous maps on the
parameter cylinder agreeing with `linkingCylinderEmbedding Y e R` on the parameter boundary. -/
def rabinowitzLinkingPaths (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    Set C(↥(linkingCylinderParamSet Y R), H) :=
  TauCeti.minimaxPathSpace (linkingCylinderParamBoundary Y R) (linkingCylinderEmbedding Y e R)

/-- Definitional unfolding of `PaperLib.CriticalPoint.rabinowitzLinkingPaths`. -/
theorem rabinowitzLinkingPaths_def (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    rabinowitzLinkingPaths Y e R =
      TauCeti.minimaxPathSpace (linkingCylinderParamBoundary Y R)
        (linkingCylinderEmbedding Y e R) := by rfl

/-- Membership characterization for `PaperLib.CriticalPoint.rabinowitzLinkingPaths`. -/
@[grind =] theorem mem_rabinowitzLinkingPaths_iff {Y : Submodule ℝ H} {e : H} {R : ℝ}
    {γ : C(↥(linkingCylinderParamSet Y R), H)} :
    γ ∈ rabinowitzLinkingPaths Y e R ↔
      ∀ p ∈ linkingCylinderParamBoundary Y R, γ p = linkingCylinderEmbedding Y e R p := by rfl

/-- The canonical embedding `linkingCylinderEmbedding Y e R` belongs to
`rabinowitzLinkingPaths Y e R`. -/
theorem linkingCylinderEmbedding_mem_rabinowitzLinkingPaths (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    linkingCylinderEmbedding Y e R ∈ rabinowitzLinkingPaths Y e R :=
  TauCeti.self_mem_minimaxPathSpace _ _

/-- The minimax critical value of $I$ across `rabinowitzLinkingPaths Y e R`. -/
def rabinowitzLinkingLevel (I : H → ℝ) (Y : Submodule ℝ H) (e : H) (R : ℝ) : ℝ :=
  TauCeti.minimaxValue I (linkingCylinderParamBoundary Y R) (linkingCylinderEmbedding Y e R)

/-- Definitional unfolding of `PaperLib.CriticalPoint.rabinowitzLinkingLevel`. -/
theorem rabinowitzLinkingLevel_def (I : H → ℝ) (Y : Submodule ℝ H) (e : H) (R : ℝ) :
    rabinowitzLinkingLevel I Y e R =
      TauCeti.minimaxValue I (linkingCylinderParamBoundary Y R)
        (linkingCylinderEmbedding Y e R) := by rfl

end ParameterSpace

section LinkingIntersection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def clampToParamSet {Y : Submodule ℝ H} {R : ℝ} (hR : 0 < R) (q : Y × ℝ) :
    ↥(linkingCylinderParamSet Y R) :=
  ⟨((R / max R ‖q.1‖) • q.1, (projIcc 0 R hR.le q.2 : ℝ)), by
    rw [mem_linkingCylinderParamSet_iff]
    refine ⟨?_, (projIcc 0 R hR.le q.2).2⟩
    have hmax_pos : 0 < max R ‖q.1‖ := lt_of_lt_of_le hR (le_max_left R ‖q.1‖)
    have hnonneg : 0 ≤ R / max R ‖q.1‖ := div_nonneg hR.le hmax_pos.le
    rw [norm_smul, Real.norm_of_nonneg hnonneg, div_mul_eq_mul_div, div_le_iff₀ hmax_pos]
    exact mul_le_mul_of_nonneg_left (le_max_right R ‖q.1‖) hR.le⟩

private lemma continuous_clampToParamSet {Y : Submodule ℝ H} {R : ℝ} (hR : 0 < R) :
    Continuous (clampToParamSet (Y := Y) hR) := by
  refine Continuous.subtype_mk ?_ _
  have hden : ∀ q : Y × ℝ, max R ‖q.1‖ ≠ 0 := fun q ↦
    (lt_of_lt_of_le hR (le_max_left R ‖q.1‖)).ne'
  have h1 : Continuous (fun q : Y × ℝ ↦ (R / max R ‖q.1‖) • q.1) :=
    (continuous_const.div (continuous_const.max (continuous_norm.comp continuous_fst)) hden).smul
      continuous_fst
  have h2 : Continuous (fun q : Y × ℝ ↦ (projIcc 0 R hR.le q.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  exact h1.prodMk h2

private lemma clampToParamSet_eq_of_mem {Y : Submodule ℝ H} {R : ℝ} (hR : 0 < R)
    {q : Y × ℝ} (hq : q ∈ linkingCylinderParamSet Y R) :
    clampToParamSet hR q = ⟨q, hq⟩ := by
  obtain ⟨hq1, hq2⟩ := mem_linkingCylinderParamSet_iff.mp hq
  ext1; simp only [clampToParamSet]
  exact Prod.ext (by rw [max_eq_left hq1, div_self hR.ne', one_smul])
    (by rw [projIcc_of_mem hR.le hq2])

/-- **Topological cylinder-sphere linking intersection.** Let $Y \le H$ be finite-dimensional,
$e \in Y^\perp$ have unit norm, and $0 < \rho < R$. Every map $\gamma$ in
`rabinowitzLinkingPaths Y e R` maps some interior parameter point into
`linkingOrthogonalSphere Y ρ`. -/
theorem exists_mem_linkingOrthogonalSphere_of_mem_rabinowitzLinkingPaths
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {γ : C(↥(linkingCylinderParamSet Y R), H)} (hγ : γ ∈ rabinowitzLinkingPaths Y e R) :
    ∃ p : ↥(linkingCylinderParamSet Y R),
      p ∉ linkingCylinderParamBoundary Y R ∧ γ p ∈ linkingOrthogonalSphere Y ρ := by
  have hR : 0 < R := hρ.trans hρR
  let Ω : Set (Y × ℝ) := Metric.ball (0 : Y) R ×ˢ Ioo (0 : ℝ) R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball.prod isOpen_Ioo
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball.prod (Metric.isBounded_Ioo 0 R)
  have hΩ_clos : closure Ω = linkingCylinderParamSet Y R := by
    rw [closure_prod_eq, closure_ball (0 : Y) hR.ne', closure_Ioo hR.ne,
      linkingCylinderParamSet_def]
  have hΩ_fr : ∀ q (hq : q ∈ frontier Ω),
      ⟨q, hΩ_clos ▸ frontier_subset_closure hq⟩ ∈ linkingCylinderParamBoundary Y R := by
    intro q hq
    have hqC : q ∈ linkingCylinderParamSet Y R := hΩ_clos ▸ hq.1
    obtain ⟨hyR, hs0, hsR⟩ := mem_linkingCylinderParamSet_iff.mp hqC
    have hnot_in : q ∉ Ω := fun hqΩ ↦ hq.2 (hΩ_open.interior_eq.symm ▸ hqΩ)
    rw [mem_linkingCylinderParamBoundary_iff]
    by_contra! hne; apply hnot_in
    refine ⟨?_, lt_of_le_of_ne hs0 hne.2.1.symm, lt_of_le_of_ne hsR hne.2.2⟩
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_ne hyR hne.1
  let Ψ : Y × ℝ → Y × ℝ := fun q ↦
    let w := γ (clampToParamSet hR q)
    (⟨Y.starProjection w, Submodule.starProjection_apply_mem Y w⟩, ‖w - Y.starProjection w‖)
  have hΨ_cont : Continuous Ψ := by
    have hw : Continuous (fun q : Y × ℝ ↦ γ (clampToParamSet hR q)) :=
      γ.continuous.comp (continuous_clampToParamSet hR)
    have hproj : Continuous (fun q : Y × ℝ ↦ Y.starProjection (γ (clampToParamSet hR q))) :=
      Y.starProjection.continuous.comp hw
    exact (hproj.subtype_mk _).prodMk (hw.sub hproj).norm
  have hΨ_fr : ∀ q ∈ frontier Ω, Ψ q = q := by
    intro q hq
    have hqC : q ∈ linkingCylinderParamSet Y R := hΩ_clos ▸ hq.1
    have hclamp : clampToParamSet hR q = ⟨q, hqC⟩ := clampToParamSet_eq_of_mem hR hqC
    have hγ_eq : γ (clampToParamSet hR q) = (q.1 : H) + q.2 • e := by
      rw [hclamp, mem_rabinowitzLinkingPaths_iff.mp hγ ⟨q, hqC⟩ (hΩ_fr q hq),
        linkingCylinderEmbedding_apply]
    have hproj_sum : Y.starProjection ((q.1 : H) + q.2 • e) = (q.1 : H) := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr q.1.2,
        (Y.starProjection_apply_eq_zero_iff).mpr (Yᗮ.smul_mem q.2 he), add_zero]
    ext1
    · ext1; simp [Ψ, hγ_eq, hproj_sum]
    · simp only [Ψ, hγ_eq, hproj_sum, add_sub_cancel_left]
      rw [norm_smul, Real.norm_of_nonneg (mem_linkingCylinderParamSet_iff.mp hqC).2.1,
        he_norm, mul_one]
  let d : ℕ := Module.finrank ℝ (Y × ℝ)
  let E := EuclideanSpace ℝ (Fin d)
  let eYE : (Y × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let U : Set E := eYE.toHomeomorph '' Ω
  have hU_open : IsOpen U := eYE.toHomeomorph.isOpen_image.mpr hΩ_open
  have hU_bdd : Bornology.IsBounded U :=
    (eYE : (Y × ℝ) →L[ℝ] E).lipschitzWith.isBounded_image hΩ_bdd
  let p₀ : E := eYE ((0 : Y), ρ)
  have hp₀_U : p₀ ∈ U := ⟨((0 : Y), ρ), ⟨Metric.mem_ball_self hR, hρ, hρR⟩, rfl⟩
  have hp₀_not_fr : p₀ ∉ (id : E → E) '' frontier U := by
    rw [image_id]; exact fun hfr ↦ hfr.2 (hU_open.interior_eq.symm ▸ hp₀_U)
  let F : E → E := fun x ↦ eYE (Ψ (eYE.symm x))
  have hF_cont : Continuous F := eYE.continuous.comp (hΨ_cont.comp eYE.symm.continuous)
  have hEqOn : EqOn (id : E → E) F (frontier U) := by
    rw [← eYE.toHomeomorph.image_frontier]
    rintro _ ⟨q, hq, rfl⟩
    change eYE q = eYE (Ψ (eYE.symm (eYE q)))
    rw [eYE.symm_apply_apply, hΨ_fr q hq]
  have hdeg : Dynamics.brouwerDegree F U p₀ = 1 := by
    rw [← Dynamics.brouwerDegree_eq_of_eq_on_frontier hU_open hU_bdd continuousOn_id
      hF_cont.continuousOn hp₀_not_fr hEqOn, Dynamics.brouwerDegree_id hU_open hU_bdd hp₀_U]
  have hp₀_not_F_fr : p₀ ∉ F '' frontier U := by
    rintro ⟨x, hx, hFx⟩; exact hp₀_not_fr ⟨x, hx, (hEqOn hx).trans hFx⟩
  obtain ⟨x, ⟨q, hqΩ, rfl⟩, hFx⟩ := Dynamics.exists_mem_and_eq_of_brouwerDegree_ne_zero
    hU_open hU_bdd hF_cont.continuousOn hp₀_not_F_fr (by omega)
  have hΨq : Ψ q = ((0 : Y), ρ) := by simpa [F] using eYE.injective hFx
  have hqC : q ∈ linkingCylinderParamSet Y R := hΩ_clos ▸ subset_closure hqΩ
  refine ⟨⟨q, hqC⟩, ?_, ?_⟩
  · rw [mem_linkingCylinderParamBoundary_iff]
    rintro (hyR | hs0 | hsR)
    · exact (Metric.mem_ball.mp hqΩ.1).ne (by simpa [dist_zero_right] using hyR)
    · exact hqΩ.2.1.ne' hs0
    · exact hqΩ.2.2.ne hsR
  · have hclamp : clampToParamSet hR q = ⟨q, hqC⟩ := clampToParamSet_eq_of_mem hR hqC
    have hproj0 : Y.starProjection (γ ⟨q, hqC⟩) = 0 := by
      simpa [Ψ, hclamp] using congrArg (fun z : Y × ℝ ↦ (z.1 : H)) hΨq
    have hnorm : ‖γ ⟨q, hqC⟩‖ = ρ := by simpa [Ψ, hclamp, hproj0] using congrArg Prod.snd hΨq
    exact ⟨(Y.starProjection_apply_eq_zero_iff).mp hproj0, hnorm⟩

private lemma compactSpace_linkingCylinderParamSet (Y : Submodule ℝ H) [FiniteDimensional ℝ Y]
    (R : ℝ) : CompactSpace ↥(linkingCylinderParamSet Y R) :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : Y) R).prod isCompact_Icc)

/-- Under the sphere lower bound `∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z`, the minimax level
`rabinowitzLinkingLevel I Y e R` is bounded below by `α₀`. -/
theorem le_rabinowitzLinkingLevel_of_linkingOrthogonalSphere {I : H → ℝ} (hI : Continuous I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z) :
    α₀ ≤ rabinowitzLinkingLevel I Y e R := by
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  refine TauCeti.le_minimaxValue fun γ hγ ↦ ?_
  obtain ⟨p, -, hp⟩ :=
    exists_mem_linkingOrthogonalSphere_of_mem_rabinowitzLinkingPaths he he_norm hρ hρR hγ
  exact (hsph (γ p) hp).trans (TauCeti.le_pathSupremum hI γ p)

private lemma bddBelow_rabinowitzLinkingPaths {I : H → ℝ} (hI : Continuous I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z) :
    BddBelow (TauCeti.pathSupremum I '' rabinowitzLinkingPaths Y e R) := by
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  refine ⟨α₀, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨p, -, hp⟩ :=
    exists_mem_linkingOrthogonalSphere_of_mem_rabinowitzLinkingPaths he he_norm hρ hρR hγ
  exact (hsph (γ p) hp).trans (TauCeti.le_pathSupremum hI γ p)

/-- Under the sphere lower bound, there exists a point $u \in Q$ in `linkingCylinder Y e R` with
`rabinowitzLinkingLevel I Y e R ≤ I u`. -/
theorem exists_mem_linkingCylinder_rabinowitzLinkingLevel_le {I : H → ℝ} (hI : Continuous I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z) :
    ∃ u ∈ linkingCylinder Y e R, rabinowitzLinkingLevel I Y e R ≤ I u := by
  have hR : 0 ≤ R := (hρ.trans hρR).le
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  let _ : Nonempty ↥(linkingCylinderParamSet Y R) := ⟨⟨(0, 0), by simp [hR]⟩⟩
  have hle : rabinowitzLinkingLevel I Y e R ≤
      TauCeti.pathSupremum I (linkingCylinderEmbedding Y e R) :=
    TauCeti.minimaxValue_le_pathSupremum (bddBelow_rabinowitzLinkingPaths hI he he_norm hρ hρR hsph)
      (linkingCylinderEmbedding_mem_rabinowitzLinkingPaths Y e R)
  obtain ⟨p, hp⟩ := TauCeti.exists_eq_pathSupremum hI (linkingCylinderEmbedding Y e R)
  exact ⟨linkingCylinderEmbedding Y e R p, range_linkingCylinderEmbedding Y e R ▸ mem_range_self p,
    hp ▸ hle⟩

end LinkingIntersection

section CriticalPointTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Palais--Smale sequence existence at the Rabinowitz linking level.** For a $C^1$ functional
$I \colon H \to \mathbb{R}$ satisfying $I < \alpha_0$ on $\partial Q$ and $I \ge \alpha_0$ on
$S_\rho$, there exists a Palais--Smale sequence at `rabinowitzLinkingLevel I Y e R`. -/
theorem exists_isPalaisSmaleSeqAt_rabinowitzLinkingLevel {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, I u < α₀)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z) :
    ∃ u : ℕ → H, TauCeti.IsPalaisSmaleSeqAt I (rabinowitzLinkingLevel I Y e R) u := by
  have hR : 0 ≤ R := (hρ.trans hρR).le
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  let _ : Nonempty ↥(linkingCylinderParamSet Y R) := ⟨⟨(0, 0), by simp [hR]⟩⟩
  have hc_ge : α₀ ≤ rabinowitzLinkingLevel I Y e R :=
    le_rabinowitzLinkingLevel_of_linkingOrthogonalSphere hI.continuous he he_norm hρ hρR hsph
  refine TauCeti.exists_isPalaisSmaleSeqAt_minimaxValue
    (isClosed_linkingCylinderParamBoundary Y R) hI
    (bddBelow_rabinowitzLinkingPaths hI.continuous he he_norm hρ hρR hsph) fun p hp ↦ ?_
  have hp_mem : linkingCylinderEmbedding Y e R p ∈ linkingCylinderBoundary Y e R :=
    image_linkingCylinderParamBoundary Y e R ▸ mem_image_of_mem _ hp
  exact (hbdy _ hp_mem).trans_le hc_ge

/-- **Rabinowitz's Classical Linking Theorem.** Let $I \colon H \to \mathbb{R}$ be $C^1$ on a real
Hilbert space $H$, let $Y \le H$ be finite-dimensional, let $e \in Y^\perp$ satisfy $\|e\| = 1$,
and let $0 < \rho < R$. If $I < \alpha_0$ on `linkingCylinderBoundary Y e R`, $I \ge \alpha_0$ on
`linkingOrthogonalSphere Y ρ`, and $I$ satisfies the Palais--Smale condition at
`rabinowitzLinkingLevel I Y e R`, then $I$ possesses a critical point $w \in H$ attaining
`rabinowitzLinkingLevel I Y e R` with $\alpha_0 \le I(w)$ and bounded above by $\sup_Q I$. -/
theorem rabinowitz_linking {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, I u < α₀)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z)
    (hps : TauCeti.IsPalaisSmaleAt I (rabinowitzLinkingLevel I Y e R)) :
    ∃ w : H, fderiv ℝ I w = 0 ∧ I w = rabinowitzLinkingLevel I Y e R ∧ α₀ ≤ I w ∧
      w ∉ linkingCylinderBoundary Y e R ∧ ∃ u ∈ linkingCylinder Y e R, I w ≤ I u := by
  obtain ⟨u_seq, hu_ps⟩ :=
    exists_isPalaisSmaleSeqAt_rabinowitzLinkingLevel hI he he_norm hρ hρR hbdy hsph
  obtain ⟨w, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp hps u_seq hu_ps
  have hsub := hu_ps.comp_strictMono hσ
  have hIw : I w = rabinowitzLinkingLevel I Y e R :=
    tendsto_nhds_unique ((hI.continuous.tendsto w).comp hlim) hsub.tendsto_apply
  have hdf_zero : ‖fderiv ℝ I w‖ = 0 := tendsto_nhds_unique
    (((hI.continuous_fderiv one_ne_zero).norm.tendsto w).comp hlim) hsub.tendsto_norm_fderiv
  have hc_ge : α₀ ≤ rabinowitzLinkingLevel I Y e R :=
    le_rabinowitzLinkingLevel_of_linkingOrthogonalSphere hI.continuous he he_norm hρ hρR hsph
  obtain ⟨u_top, hu_top_mem, hu_top_le⟩ :=
    exists_mem_linkingCylinder_rabinowitzLinkingLevel_le hI.continuous he he_norm hρ hρR hsph
  refine ⟨w, norm_eq_zero.mp hdf_zero, hIw, hIw.symm ▸ hc_ge, fun hw ↦ by linarith [hbdy w hw],
    u_top, hu_top_mem, hIw.symm ▸ hu_top_le⟩

/-- Global Palais--Smale specialization of `PaperLib.CriticalPoint.rabinowitz_linking`. -/
theorem rabinowitz_linking_of_isPalaisSmale {I : H → ℝ} (hI : ContDiff ℝ 1 I)
    {Y : Submodule ℝ H} [FiniteDimensional ℝ Y] {e : H} (he : e ∈ Yᗮ) (he_norm : ‖e‖ = 1)
    {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, I u < α₀)
    (hsph : ∀ z ∈ linkingOrthogonalSphere Y ρ, α₀ ≤ I z)
    (hps : TauCeti.IsPalaisSmale I) :
    ∃ w : H, fderiv ℝ I w = 0 ∧ I w = rabinowitzLinkingLevel I Y e R ∧ α₀ ≤ I w ∧
      w ∉ linkingCylinderBoundary Y e R ∧ ∃ u ∈ linkingCylinder Y e R, I w ≤ I u :=
  rabinowitz_linking hI he he_norm hρ hρR hbdy hsph
    (hps.isPalaisSmaleAt (rabinowitzLinkingLevel I Y e R))

end CriticalPointTheorem

section Witnesses

private def saddleLinkingFunctional (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0) ^ 2 + (x 1) ^ 2 - (1 / 4 : ℝ) * ‖x‖ ^ 4

private lemma contDiff_saddleLinkingFunctional : ContDiff ℝ 1 saddleLinkingFunctional := by
  let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have heq : saddleLinkingFunctional =
      fun x ↦ -(l₀ x) ^ 2 + (l₁ x) ^ 2 - (1 / 4 : ℝ) * (‖x‖ ^ 2) ^ 2 := by
    ext x
    have hx0 : l₀ x = x 0 := by simp [l₀, PiLp.inner_apply]
    have hx1 : l₁ x = x 1 := by simp [l₁, PiLp.inner_apply]
    rw [hx0, hx1]; simp only [saddleLinkingFunctional]; ring
  rw [heq]
  exact ((l₀.contDiff.pow 2).neg.add (l₁.contDiff.pow 2)).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))

private lemma isPalaisSmale_saddleLinkingFunctional :
    TauCeti.IsPalaisSmale saddleLinkingFunctional := by
  rw [← TauCeti.isPalaisSmale_neg]
  refine TauCeti.isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 5 c, fun x hx ↦ ?_⟩
  rcases le_or_gt ‖x‖ 5 with hle | hgt
  · exact hle.trans (le_max_left 5 c)
  · have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hx_val : -(saddleLinkingFunctional x) =
        (x 0) ^ 2 - (x 1) ^ 2 + (1 / 4 : ℝ) * (‖x‖ ^ 2) ^ 2 := by
      simp only [saddleLinkingFunctional]; ring
    have h1 : 5 * ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
    have h2 : 25 * ‖x‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by nlinarith
    have h3 : ‖x‖ ≤ c := by nlinarith [sq_nonneg (x 0)]
    exact h3.trans (le_max_right 5 c)

private lemma single_one_mem_span_single_zero_orthogonal :
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
      (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))})ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
  simp [PiLp.inner_apply]

/-- Concrete saddle witness on $\mathbb{R}^2$: the functional
$I(x) = -x_0^2 + x_1^2 - \frac{1}{4}\|x\|^4$ satisfies all hypotheses of
`PaperLib.CriticalPoint.rabinowitz_linking` on $Y = \mathbb{R} e_0$, $e = e_1$, $\rho = 1$,
$R = 3$, and $\alpha_0 = \frac{1}{2}$, yielding a nontrivial critical point attaining the minimax
linking level. -/
private theorem rabinowitz_linking_saddle_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let I : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 2 + (x 1) ^ 2 - (1 / 4) * ‖x‖ ^ 4
    ∃ w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ I w = 0 ∧ I w = rabinowitzLinkingLevel I Y e₁ 3 ∧
        (1 / 2 : ℝ) ≤ I w ∧ w ≠ 0 := by
  intro e₀ e₁ Y I
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hbdy : ∀ u ∈ linkingCylinderBoundary Y e₁ 3, saddleLinkingFunctional u < 1 / 2 := by
    rintro u ⟨y, hy, -, s, ⟨hs0, hs3⟩, hb, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
    have hunorm : ‖t • e₀ + s • e₁‖ ^ 2 = t ^ 2 + s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀, e₁, Real.norm_eq_abs, sq_abs]
    have hval : saddleLinkingFunctional (t • e₀ + s • e₁) =
        -t ^ 2 + s ^ 2 - (1 / 4 : ℝ) * (t ^ 2 + s ^ 2) ^ 2 := by
      have hpow4 : ‖t • e₀ + s • e₁‖ ^ 4 = (‖t • e₀ + s • e₁‖ ^ 2) ^ 2 := by ring
      rw [saddleLinkingFunctional, hpow4, hunorm]; simp [e₀, e₁]
    rw [hval]
    rcases hb with hR_eq | rfl | rfl
    · have ht_abs : |t| = 3 := by simpa [e₀, norm_smul] using hR_eq
      have ht2 : t ^ 2 = 9 := by nlinarith [sq_abs t]
      nlinarith [sq_nonneg (t ^ 2 + s ^ 2)]
    · nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    · nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hsph : ∀ z ∈ linkingOrthogonalSphere Y 1, (1 / 2 : ℝ) ≤ saddleLinkingFunctional z := by
    rintro z ⟨hz_orth, hz_norm⟩
    have hz0 : z 0 = 0 := by
      simpa [e₀, PiLp.inner_apply] using
        (Y.mem_orthogonal z).mp hz_orth e₀ (Submodule.subset_span (mem_singleton e₀))
    have hz1_sq : (z 1) ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hz_norm, hz0] at hsq; linarith
    simp only [saddleLinkingFunctional, hz0, hz1_sq, hz_norm]; norm_num
  obtain ⟨w, hcrit, hIw, hw_ge, hw_not_bdy, -⟩ :=
    rabinowitz_linking_of_isPalaisSmale contDiff_saddleLinkingFunctional
      single_one_mem_span_single_zero_orthogonal he₁_norm (ρ := 1) (R := 3) (α₀ := 1 / 2)
      (by norm_num) (by norm_num) hbdy hsph isPalaisSmale_saddleLinkingFunctional
  exact ⟨w, hcrit, hIw, hw_ge, fun hw0 ↦
    hw_not_bdy (hw0 ▸ zero_mem_linkingCylinderBoundary Y e₁ (by norm_num))⟩

/-- Hypothesis-sharpness counterexample on $\mathbb{R}^2$: when the sphere lower bound is omitted,
$I(x) = -\|x\|^2$ satisfies $C^1$ regularity, the global Palais--Smale condition, and
$I < \frac{1}{2}$ on `linkingCylinderBoundary Y e₁ 3`, yet admits no point with
$I(w) \ge \frac{1}{2}$. -/
theorem not_rabinowitz_linking_without_sphere_bound :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let I : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -‖x‖ ^ 2
    e₁ ∈ Yᗮ ∧ ‖e₁‖ = 1 ∧ ContDiff ℝ 1 I ∧ TauCeti.IsPalaisSmale I ∧
      (∀ u ∈ linkingCylinderBoundary Y e₁ 3, I u < 1 / 2) ∧
      ¬ ∃ w : EuclideanSpace ℝ (Fin 2), fderiv ℝ I w = 0 ∧ (1 / 2 : ℝ) ≤ I w := by
  intro e₀ e₁ Y I
  refine ⟨single_one_mem_span_single_zero_orthogonal, by simp [e₁], (contDiff_norm_sq ℝ).neg,
    TauCeti.isPalaisSmale_neg.mpr TauCeti.isPalaisSmale_norm_sq_euclidean_fin_two, ?_, ?_⟩
  · intro u _; change -‖u‖ ^ 2 < 1 / 2; linarith [sq_nonneg ‖u‖]
  · rintro ⟨w, -, hw⟩; change (1 / 2 : ℝ) ≤ -‖w‖ ^ 2 at hw; linarith [sq_nonneg ‖w‖]

end Witnesses

end PaperLib.CriticalPoint

end
