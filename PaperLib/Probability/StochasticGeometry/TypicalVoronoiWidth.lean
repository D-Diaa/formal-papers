module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.ContactDistribution.PoissonVoronoi

/-!
# Directional Width, Minimum Width, and the High-Dimensional Poisson–Voronoi Width Conjecture

This module defines the directional width and minimum width (thickness) functionals on subsets of
real inner product spaces, establishes their monotonicity, nonnegativity, diameter bounds, positive
dilation equivariance, exact evaluations on open and closed metric balls, and a concrete
one-dimensional three-site Voronoi cell width evaluation, and states the open high-dimensional
concentration conjecture (`ProbabilityTheory.PoissonVoronoiWidthConjecture`) for the normalized
minimum width of the typical Euclidean Poisson–Voronoi cell under standard Lean axioms.

## Main declarations

- `Metric.directionalWidth`, `Metric.minimumWidth`: directional width
  $w(u, A) = \sup_{a \in A} \langle u, a \rangle - \inf_{a \in A} \langle u, a \rangle$ and minimum
  width $\mathrm{width}(A) = \inf_{u \in S(0, 1)} w(u, A)$ on any real inner product space.
- `Metric.directionalWidth_nonneg`, `Metric.minimumWidth_nonneg`,
  `Metric.directionalWidth_mono`, `Metric.minimumWidth_mono`,
  `Metric.directionalWidth_le_diam`, `Metric.minimumWidth_le_diam`,
  `Metric.directionalWidth_smul_of_pos`, `Metric.minimumWidth_smul_of_pos`,
  `Metric.minimumWidth_ball`, `Metric.minimumWidth_closedBall`,
  `Metric.minimumWidth_voronoiCell_fin_one_three_sites`: basic properties, ball evaluations, and
  explicit one-dimensional three-site Voronoi cell width $(x + y) / 2$.
- `ProbabilityTheory.PoissonVoronoiWidthConjecture`,
  `ProbabilityTheory.poissonVoronoiWidth_limit_unique_and_nonneg`,
  `ProbabilityTheory.existsUnique_nonneg_of_poissonVoronoiWidthConjecture`: high-dimensional
  convergence-in-probability conjecture of Irlbeck, Kabluchko, and Müller (2025) for the minimum
  width of the typical Poisson–Voronoi cell, together with unconditional uniqueness and
  nonnegativity of any limiting constant.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Directional width and minimum width on real inner product spaces -/

namespace Metric

section InnerProductWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional width $w(u, A) = \sup_{a \in A} \langle u, a \rangle -
\inf_{a \in A} \langle u, a \rangle$ of a subset $A \subseteq E$ along $u \in E$. -/
def directionalWidth (u : E) (A : Set E) : ℝ :=
  sSup ((fun a ↦ inner ℝ u a) '' A) - sInf ((fun a ↦ inner ℝ u a) '' A)

/-- Unapplied definitional equality for `Metric.directionalWidth`. -/
theorem directionalWidth_def :
    directionalWidth (E := E) =
      fun u A ↦ sSup ((fun a ↦ inner ℝ u a) '' A) - sInf ((fun a ↦ inner ℝ u a) '' A) := by
  ext u A; rw [directionalWidth]

@[simp, grind =]
theorem directionalWidth_apply (u : E) (A : Set E) :
    directionalWidth u A =
      sSup ((fun a ↦ inner ℝ u a) '' A) - sInf ((fun a ↦ inner ℝ u a) '' A) := by
  rw [directionalWidth]

/-- Minimum width (thickness) $\mathrm{width}(A) = \inf_{u \in S(0, 1)} w(u, A)$ of a subset
$A \subseteq E$ over all unit vectors on the unit sphere $S(0, 1) \subseteq E$. -/
def minimumWidth (A : Set E) : ℝ :=
  sInf ((fun u : Metric.sphere (0 : E) 1 ↦ directionalWidth (u : E) A) '' Set.univ)

/-- Definitional equality for `Metric.minimumWidth`. -/
theorem minimumWidth_def (A : Set E) :
    minimumWidth A =
      sInf ((fun u : Metric.sphere (0 : E) 1 ↦ directionalWidth (u : E) A) '' Set.univ) := by
  rw [minimumWidth]

private lemma bddAbove_image_inner (u : E) {A : Set E} (hA : Bornology.IsBounded A) :
    BddAbove ((fun a ↦ inner ℝ u a) '' A) := by
  obtain ⟨R, hR⟩ := hA.subset_ball 0
  refine ⟨‖u‖ * max R 0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hna : ‖a‖ < R := by simpa using hR ha
  exact (real_inner_le_norm u a).trans
    (mul_le_mul_of_nonneg_left (hna.le.trans (le_max_left R 0)) (norm_nonneg u))

private lemma bddBelow_image_inner (u : E) {A : Set E} (hA : Bornology.IsBounded A) :
    BddBelow ((fun a ↦ inner ℝ u a) '' A) := by
  obtain ⟨R, hR⟩ := hA.subset_ball 0
  refine ⟨-(‖u‖ * max R 0), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hna : ‖a‖ < R := by simpa using hR ha
  have hneg := real_inner_le_norm (-u) a
  rw [inner_neg_left, norm_neg] at hneg
  have hle : -inner ℝ u a ≤ ‖u‖ * max R 0 :=
    hneg.trans (mul_le_mul_of_nonneg_left (hna.le.trans (le_max_left R 0)) (norm_nonneg u))
  linarith

theorem directionalWidth_empty (u : E) : directionalWidth u (∅ : Set E) = 0 := by
  simp

@[simp]
theorem minimumWidth_empty : minimumWidth (∅ : Set E) = 0 := by
  rw [minimumWidth_def]
  rcases isEmpty_or_nonempty (Metric.sphere (0 : E) 1) with hE | hne
  · have hemp : ((fun u : Metric.sphere (0 : E) 1 ↦
        directionalWidth (u : E) (∅ : Set E)) '' Set.univ) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨u, _⟩ ↦ hE.false u
    rw [hemp, Real.sInf_empty]
  · obtain ⟨u₀⟩ := hne
    have himg : ((fun u : Metric.sphere (0 : E) 1 ↦
        directionalWidth (u : E) (∅ : Set E)) '' Set.univ) = {0} := by
      ext t; simp only [mem_image, mem_univ, true_and, directionalWidth_empty, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨u₀, h.symm⟩⟩
    rw [himg, csInf_singleton]

/-- Nonnegativity of `Metric.directionalWidth` on bounded sets. -/
theorem directionalWidth_nonneg (u : E) {A : Set E} (hA : Bornology.IsBounded A) :
    0 ≤ directionalWidth u A := by
  rw [directionalWidth_apply]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · exact sub_nonneg.mpr <| (csInf_le (bddBelow_image_inner u hA) ⟨a₀, ha₀, rfl⟩).trans
      (le_csSup (bddAbove_image_inner u hA) ⟨a₀, ha₀, rfl⟩)

/-- Nonnegativity of `Metric.minimumWidth` on bounded sets. -/
theorem minimumWidth_nonneg {A : Set E} (hA : Bornology.IsBounded A) :
    0 ≤ minimumWidth A := by
  rw [minimumWidth_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, _, rfl⟩
  exact directionalWidth_nonneg (u : E) hA

/-- Along any unit vector $u \in S(0, 1)$, `minimumWidth A ≤ directionalWidth u A` for bounded
$A$. -/
theorem minimumWidth_le_directionalWidth {u : E} (hu : u ∈ Metric.sphere (0 : E) 1)
    {A : Set E} (hA : Bornology.IsBounded A) :
    minimumWidth A ≤ directionalWidth u A := by
  rw [minimumWidth_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨u, hu⟩, mem_univ _, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact directionalWidth_nonneg (v : E) hA

/-- Monotonicity of `Metric.directionalWidth` on nonempty bounded sets. -/
theorem directionalWidth_mono (u : E) {A B : Set E} (hA : A.Nonempty) (hAB : A ⊆ B)
    (hB : Bornology.IsBounded B) :
    directionalWidth u A ≤ directionalWidth u B := by
  rw [directionalWidth_apply, directionalWidth_apply]
  exact sub_le_sub (csSup_le_csSup (bddAbove_image_inner u hB) (hA.image _) (image_mono hAB))
    (csInf_le_csInf (bddBelow_image_inner u hB) (hA.image _) (image_mono hAB))

/-- Monotonicity of `Metric.minimumWidth` on nonempty bounded sets. -/
theorem minimumWidth_mono {A B : Set E} (hA : A.Nonempty) (hAB : A ⊆ B)
    (hB : Bornology.IsBounded B) :
    minimumWidth A ≤ minimumWidth B := by
  rw [minimumWidth_def, minimumWidth_def]
  rcases isEmpty_or_nonempty (Metric.sphere (0 : E) 1) with hE | hne
  · have he (S : Set E) : ((fun u : Metric.sphere (0 : E) 1 ↦
        directionalWidth (u : E) S) '' Set.univ) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨u, _⟩ ↦ hE.false u
    rw [he A, he B]
  · obtain ⟨u₀⟩ := hne
    refine le_csInf ⟨directionalWidth (u₀ : E) B, u₀, mem_univ _, rfl⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    exact (minimumWidth_le_directionalWidth u.2 (hB.subset hAB)).trans
      (directionalWidth_mono (u : E) hA hAB hB)

/-- Along any unit vector $\|u\| = 1$, directional width is at most `Metric.diam A` for bounded
$A$. -/
theorem directionalWidth_le_diam {u : E} (hu : ‖u‖ = 1) {A : Set E} (hA : Bornology.IsBounded A) :
    directionalWidth u A ≤ Metric.diam A := by
  rw [directionalWidth_apply]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [sub_le_iff_le_add']
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    have hsub : inner ℝ u a - inner ℝ u b ≤ ‖a - b‖ := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm u (a - b)).trans_eq (by rw [hu, one_mul])
    have hdist : ‖a - b‖ ≤ Metric.diam A := dist_eq_norm a b ▸ Metric.dist_le_diam_of_mem hA ha hb
    linarith

/-- On a nontrivial real inner product space, `minimumWidth A ≤ Metric.diam A` for bounded $A$. -/
theorem minimumWidth_le_diam [Nontrivial E] {A : Set E} (hA : Bornology.IsBounded A) :
    minimumWidth A ≤ Metric.diam A := by
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  exact (minimumWidth_le_directionalWidth hu₀ hA).trans
    (directionalWidth_le_diam (by simpa using hu₀) hA)

/-- Positive dilation equivariance of `Metric.directionalWidth`. -/
theorem directionalWidth_smul_of_pos {c : ℝ} (hc : 0 < c) (u : E) (A : Set E) :
    directionalWidth u (c • A) = c * directionalWidth u A := by
  have himg : ((fun a ↦ inner ℝ u a) '' (c • A)) = c • ((fun a ↦ inner ℝ u a) '' A) := by
    ext t; simp only [mem_image, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨inner ℝ u a, ⟨a, ha, rfl⟩, (inner_smul_right u a c).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c • a, ⟨a, ha, rfl⟩, inner_smul_right u a c⟩
  rw [directionalWidth_apply, directionalWidth_apply, himg,
    Real.sSup_smul_of_nonneg hc.le, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul, smul_eq_mul,
    mul_sub]

/-- Positive dilation equivariance of `Metric.minimumWidth`. -/
theorem minimumWidth_smul_of_pos {c : ℝ} (hc : 0 < c) (A : Set E) :
    minimumWidth (c • A) = c * minimumWidth A := by
  rw [minimumWidth_def, minimumWidth_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1; ext t; simp only [mem_image, mem_univ, true_and, mem_smul_set, smul_eq_mul]
  exact ⟨fun ⟨u, h⟩ ↦ ⟨directionalWidth (u : E) A, ⟨u, rfl⟩,
      h ▸ (directionalWidth_smul_of_pos hc (u : E) A).symm⟩,
    fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u, h ▸ directionalWidth_smul_of_pos hc (u : E) A⟩⟩

/-- Directional width of an open ball $B(x, r)$ ($r > 0$) along any unit vector $\|u\| = 1$ equals
$2 r$. -/
theorem directionalWidth_ball {u : E} (hu : ‖u‖ = 1) (x : E) {r : ℝ} (hr : 0 < r) :
    directionalWidth u (Metric.ball x r) = 2 * r := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [directionalWidth_apply, sub_le_iff_le_add']
    refine csSup_le ((Metric.nonempty_ball.mpr hr).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf ((Metric.nonempty_ball.mpr hr).image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    have hsub : inner ℝ u a - inner ℝ u b ≤ ‖a - b‖ := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm u (a - b)).trans_eq (by rw [hu, one_mul])
    have hab : ‖a - b‖ < 2 * r := by
      rw [← dist_eq_norm]
      have h1 : dist a x < r := ha
      have h2 : dist x b < r := by rw [dist_comm]; exact hb
      linarith [dist_triangle a x b]
    linarith
  · set δ := min (r / 2) (ε / 2)
    have hδ_nn : 0 ≤ r - δ := sub_nonneg.mpr ((min_le_left _ _).trans (half_le_self hr.le))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hε)
    have hx_add : x + (r - δ) • u ∈ Metric.ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hδ_nn]; linarith
    have hx_sub : x - (r - δ) • u ∈ Metric.ball x r := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hδ_nn]; linarith
    have hsup : inner ℝ u x + (r - δ) ≤ sSup ((fun a ↦ inner ℝ u a) '' Metric.ball x r) := by
      have hval : inner ℝ u (x + (r - δ) • u) = inner ℝ u x + (r - δ) := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      exact hval ▸ le_csSup (bddAbove_image_inner u Metric.isBounded_ball) ⟨_, hx_add, rfl⟩
    have hinf : sInf ((fun a ↦ inner ℝ u a) '' Metric.ball x r) ≤ inner ℝ u x - (r - δ) := by
      have hval : inner ℝ u (x - (r - δ) • u) = inner ℝ u x - (r - δ) := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      exact hval ▸ csInf_le (bddBelow_image_inner u Metric.isBounded_ball) ⟨_, hx_sub, rfl⟩
    rw [directionalWidth_apply]
    have := min_le_right (r / 2) (ε / 2)
    linarith

/-- Directional width of a closed ball $\overline{B}(x, r)$ ($r \ge 0$) along any unit vector
$\|u\| = 1$ equals $2 r$. -/
theorem directionalWidth_closedBall {u : E} (hu : ‖u‖ = 1) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    directionalWidth u (Metric.closedBall x r) = 2 * r := by
  refine le_antisymm ?_ ?_
  · rw [directionalWidth_apply, sub_le_iff_le_add']
    refine csSup_le ((Metric.nonempty_closedBall.mpr hr).image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf ((Metric.nonempty_closedBall.mpr hr).image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    have hsub : inner ℝ u a - inner ℝ u b ≤ ‖a - b‖ := by
      rw [← inner_sub_right]
      exact (real_inner_le_norm u (a - b)).trans_eq (by rw [hu, one_mul])
    have hab : ‖a - b‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      have h1 : dist a x ≤ r := ha
      have h2 : dist x b ≤ r := by rw [dist_comm]; exact hb
      linarith [dist_triangle a x b]
    linarith
  · have hx_add : x + r • u ∈ Metric.closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hx_sub : x - r • u ∈ Metric.closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hsup : inner ℝ u x + r ≤ sSup ((fun a ↦ inner ℝ u a) '' Metric.closedBall x r) := by
      have hval : inner ℝ u (x + r • u) = inner ℝ u x + r := by
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      exact hval ▸ le_csSup (bddAbove_image_inner u Metric.isBounded_closedBall) ⟨_, hx_add, rfl⟩
    have hinf : sInf ((fun a ↦ inner ℝ u a) '' Metric.closedBall x r) ≤ inner ℝ u x - r := by
      have hval : inner ℝ u (x - r • u) = inner ℝ u x - r := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      exact hval ▸ csInf_le (bddBelow_image_inner u Metric.isBounded_closedBall) ⟨_, hx_sub, rfl⟩
    rw [directionalWidth_apply]; linarith

/-- Minimum width of an open ball $B(x, r)$ ($r > 0$) in a nontrivial real inner product space
equals $2 r$. -/
theorem minimumWidth_ball [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    minimumWidth (Metric.ball x r) = 2 * r := by
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have himg : ((fun u : Metric.sphere (0 : E) 1 ↦
      directionalWidth (u : E) (Metric.ball x r)) '' Set.univ) = {2 * r} := by
    ext t; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨u, h⟩ ↦ h ▸ directionalWidth_ball (norm_eq_of_mem_sphere u) x hr,
      fun h ↦ ⟨⟨u₀, hu₀⟩, h ▸ directionalWidth_ball (by simpa using hu₀) x hr⟩⟩
  rw [minimumWidth_def, himg, csInf_singleton]

/-- Minimum width of a closed ball $\overline{B}(x, r)$ ($r \ge 0$) in a nontrivial real inner
product space equals $2 r$. -/
theorem minimumWidth_closedBall [Nontrivial E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    minimumWidth (Metric.closedBall x r) = 2 * r := by
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have himg : ((fun u : Metric.sphere (0 : E) 1 ↦
      directionalWidth (u : E) (Metric.closedBall x r)) '' Set.univ) = {2 * r} := by
    ext t; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨u, h⟩ ↦ h ▸ directionalWidth_closedBall (norm_eq_of_mem_sphere u) x hr,
      fun h ↦ ⟨⟨u₀, hu₀⟩, h ▸ directionalWidth_closedBall (by simpa using hu₀) x hr⟩⟩
  rw [minimumWidth_def, himg, csInf_singleton]

end InnerProductWidth

section DimOneWitness

private lemma fin_one_dist_eq (a b : EuclideanSpace ℝ (Fin 1)) :
    dist a b = |a.ofLp 0 - b.ofLp 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- In one-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`, for $x > 0$ and $y > 0$, the
Voronoi cell of the origin relative to the three-point configuration $\{-y e_0, 0, x e_0\}$ equals
the closed ball (interval) centered at $((x - y) / 4) e_0$ of radius $(x + y) / 4$. -/
theorem voronoiCell_fin_one_three_sites {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    voronoiCell ({-(y • e₀), 0, x • e₀} : Set (EuclideanSpace ℝ (Fin 1))) 0 =
      closedBall (((x - y) / 4) • e₀) ((x + y) / 4) := by
  intro e₀
  have he₀ : e₀.ofLp 0 = 1 := by simp [e₀]
  ext z
  rw [mem_voronoiCell_iff, mem_closedBall, fin_one_dist_eq]
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    fin_one_dist_eq, WithLp.ofLp_zero, Pi.zero_apply, sub_zero, WithLp.ofLp_neg, Pi.neg_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, he₀, mul_one]
  set t : ℝ := z.ofLp 0
  constructor
  · rintro ⟨h_neg, _, h_pos⟩
    have h1 : -y / 2 ≤ t := by
      have hsq := sq_le_sq.mpr h_neg
      rw [sub_neg_eq_add] at hsq
      nlinarith
    have h2 : t ≤ x / 2 := by
      have hsq := sq_le_sq.mpr h_pos
      nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro habs
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    have h1 : -y / 2 ≤ t := by linarith
    have h2 : t ≤ x / 2 := by linarith
    refine ⟨?_, le_rfl, ?_⟩
    · rw [sub_neg_eq_add, ← sq_le_sq]
      nlinarith
    · rw [← sq_le_sq]
      nlinarith

/-- Concrete one-dimensional Voronoi width evaluation: for $x > 0$ and $y > 0$, the Voronoi cell of
the origin relative to $\{-y e_0, 0, x e_0\}$ in `EuclideanSpace ℝ (Fin 1)` has minimum width
$(x + y) / 2$. -/
theorem minimumWidth_voronoiCell_fin_one_three_sites {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    minimumWidth (voronoiCell ({-(y • e₀), 0, x • e₀} : Set (EuclideanSpace ℝ (Fin 1))) 0) =
      (x + y) / 2 := by
  dsimp only
  rw [voronoiCell_fin_one_three_sites hx hy, minimumWidth_closedBall _ (by positivity)]
  ring

end DimOneWitness

end Metric

/-! ### High-dimensional Poisson–Voronoi minimum width conjecture -/

namespace ProbabilityTheory

universe u

/-- **High-dimensional Poisson–Voronoi width conjecture** (Irlbeck, Kabluchko, and Müller, 2025,
*On the shape of the typical Poisson–Voronoi cell in high dimensions*): there exists a deterministic
constant $c \in \mathbb{R}$ such that for every sequence of homogeneous Euclidean Poisson random
measures $N_d$ on $\mathbb{R}^d$ with intensities $\lambda_d > 0$, the normalized minimum width
$\mathrm{width}(\mathcal{V}_{\mathrm{typ}}(N_d)) / (\lambda_d \kappa_d)^{-1/d}$ of the typical
Poisson–Voronoi cell converges in probability to $c$ as $d \to \infty$. -/
def PoissonVoronoiWidthConjecture : Prop :=
  ∃ c : ℝ, ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
    (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
    (∀ d, 0 < rate d) →
    (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
      ((Real.toNNReal (rate d) : ℝ≥0∞) •
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
        ε ≤ |Metric.minimumWidth
            (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
          (rate d * MeasureTheory.volume.real
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c|})
        Filter.atTop (nhds 0)

/-- Definitional equality for `ProbabilityTheory.PoissonVoronoiWidthConjecture`. -/
theorem poissonVoronoiWidthConjecture_def :
    PoissonVoronoiWidthConjecture.{u} =
      (∃ c : ℝ, ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
        (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
        (∀ d, 0 < rate d) →
        (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
          ((Real.toNNReal (rate d) : ℝ≥0∞) •
            (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
            ε ≤ |Metric.minimumWidth
                (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
              (rate d * MeasureTheory.volume.real
                (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c|})
            Filter.atTop (nhds 0)) := by
  rw [PoissonVoronoiWidthConjecture]

@[simp, grind =]
theorem poissonVoronoiWidthConjecture_iff :
    PoissonVoronoiWidthConjecture.{u} ↔
      ∃ c : ℝ, ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
        (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
        (∀ d, 0 < rate d) →
        (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
          ((Real.toNNReal (rate d) : ℝ≥0∞) •
            (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
            ε ≤ |Metric.minimumWidth
                (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
              (rate d * MeasureTheory.volume.real
                (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c|})
            Filter.atTop (nhds 0) := by
  rw [PoissonVoronoiWidthConjecture]

private lemma exists_ulift_unit_poisson (d : ℕ) :
    ∃ (Ω : Type u) (inst : MeasurableSpace Ω) (P : @Measure Ω inst)
      (N : Ω → Measure (EuclideanSpace ℝ (Fin d))),
      @TauCeti.Probability.IsPoissonRandomMeasure Ω _ inst _ P N
        ((Real.toNNReal (1 : ℝ) : ℝ≥0∞) •
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let X := Measure (EuclideanSpace ℝ (Fin d))
  let Ω : Type u := ULift.{u} X
  let inst : MeasurableSpace Ω := MeasurableSpace.comap ULift.down inferInstance
  have hm_down : Measurable (ULift.down : Ω → X) := fun _ hs ↦ ⟨_, hs, rfl⟩
  have hm_up : Measurable (ULift.up : X → Ω) := fun _ ⟨t, ht, hpre⟩ ↦ by
    have : ULift.up ⁻¹' (ULift.down ⁻¹' t) = t := rfl
    rwa [← hpre, this]
  let P₀ : Measure X := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).poissonLaw
  let P : Measure Ω := P₀.map ULift.up
  have hprm₀ : TauCeti.Probability.IsPoissonRandomMeasure P₀ id
      ((Real.toNNReal (1 : ℝ) : ℝ≥0∞) •
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [Real.toNNReal_one, ENNReal.coe_one, one_smul]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have hlaw : IdentDistrib (id : X → X) (ULift.down : Ω → X) P₀ P :=
    { aemeasurable_fst := aemeasurable_id
      aemeasurable_snd := hm_down.aemeasurable
      map_eq := by
        rw [Measure.map_id, Measure.map_map hm_down hm_up]
        exact Measure.map_id.symm }
  exact ⟨Ω, inst, P, ULift.down, hprm₀.of_identDistrib hm_down hlaw⟩

private lemma ae_isBounded_voronoiCell_unit_poisson {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hP : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((Real.toNNReal (1 : ℝ) : ℝ≥0∞) •
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ ω ∂P, Bornology.IsBounded
      (Metric.voronoiCell (N ω + Measure.dirac 0).support 0) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let := hP.isProbabilityMeasure
  let S1 : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  obtain ⟨T, hT_cov⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).elim_finite_subcover
    (fun u : S1 ↦ Metric.ball (u : EuclideanSpace ℝ (Fin d)) (1 / 4))
    (fun _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (by norm_num)⟩)
  let B (n : ℕ) (u : S1) : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (((n : ℝ) + 1) • (u : EuclideanSpace ℝ (Fin d))) (((n : ℝ) + 1) / 4)
  let E (n : ℕ) : Set Ω := ⋃ u ∈ T, {ω | N ω (B n u) = 0}
  have hsub_all : ∀ n : ℕ,
      {ω : Ω | ¬ Bornology.IsBounded
        (Metric.voronoiCell (N ω + Measure.dirac 0).support 0)} ⊆ E n := fun n ω hω ↦ by
    by_contra hnotE
    apply hω
    set R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2 * R)).subset
      fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hy_gt; push Not at hy_gt
    have hy_pos : 0 < ‖y‖ := (mul_pos two_pos hR_pos).trans hy_gt
    let yhat : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
    have hyhat_S1 : yhat ∈ S1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
    obtain ⟨u, huT, hyhat_ball⟩ := mem_iUnion₂.mp (hT_cov hyhat_S1)
    have hnu_ne : N ω (B n u) ≠ 0 := fun h0 ↦ hnotE (mem_iUnion₂.mpr ⟨u, huT, h0⟩)
    have hball_zero : N ω (Metric.ball y ‖y‖) = 0 := by
      simpa [dist_zero_right] using
        (Metric.mem_voronoiCell_support_add_dirac_self_iff (N ω) 0 y).mp hy
    refine hnu_ne (measure_mono_null (fun z hz ↦ ?_) hball_zero)
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere u
    have hyhat_norm : ‖yhat‖ = 1 := by simpa [S1] using hyhat_S1
    have hyu : ‖yhat - (u : EuclideanSpace ℝ (Fin d))‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyhat_ball
    have hzu : ‖z - R • (u : EuclideanSpace ℝ (Fin d))‖ < R / 4 := by
      simpa [B, R, Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ < 5 * R / 4 := by
      have htri := norm_add_le (R • (u : EuclideanSpace ℝ (Fin d)))
        (z - R • (u : EuclideanSpace ℝ (Fin d)))
      rw [add_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hu_norm, mul_one] at htri
      linarith
    have hinner1 : 3 / 4 < inner ℝ yhat (u : EuclideanSpace ℝ (Fin d)) := by
      have h1 : inner ℝ (u : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have h2 : |inner ℝ (yhat - (u : EuclideanSpace ℝ (Fin d)))
          (u : EuclideanSpace ℝ (Fin d))| < 1 / 4 :=
        (abs_real_inner_le_norm _ _).trans_lt (by rw [hu_norm, mul_one]; exact hyu)
      have hsplit : inner ℝ yhat (u : EuclideanSpace ℝ (Fin d)) =
          1 + inner ℝ (yhat - (u : EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) := by
        rw [inner_sub_left, h1]; ring
      linarith [(abs_lt.mp h2).1]
    have hinner_yz : R / 2 < inner ℝ yhat z := by
      have h2 : |inner ℝ yhat (z - R • (u : EuclideanSpace ℝ (Fin d)))| ≤ R / 4 :=
        (abs_real_inner_le_norm _ _).trans (by rw [hyhat_norm, one_mul]; exact hzu.le)
      have hsplit : inner ℝ yhat z = R * inner ℝ yhat (u : EuclideanSpace ℝ (Fin d)) +
          inner ℝ yhat (z - R • (u : EuclideanSpace ℝ (Fin d))) := by
        rw [inner_sub_right, inner_smul_right]; ring
      nlinarith [(abs_le.mp h2).1]
    have hy_dot : 2 * R ^ 2 < 2 * inner ℝ y z := by
      have hy_eq : y = ‖y‖ • yhat := by dsimp [yhat]; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne',
        one_smul]
      rw [hy_eq, inner_smul_left, RCLike.conj_to_real]
      nlinarith
    have hdist_sq : ‖z - y‖ ^ 2 < ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm y z]
      have hz_sq : ‖z‖ ^ 2 < 2 * R ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    rw [Metric.mem_ball, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdist_sq
  let ωd : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hωd_pos : 0 < ωd := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hPE_le : ∀ n : ℕ, P.real (E n) ≤
      (T.card : ℝ) * Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd)) := fun n ↦ by
    have hr_pos : 0 < ((n : ℝ) + 1) / 4 := by positivity
    have hterm : ∀ u ∈ T, P.real {ω | N ω (B n u) = 0} =
        Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd)) := fun u _ ↦ by
      have hvoid := hP.voidProb_eq (A := B n u) measurableSet_ball
      rw [Measure.voidProb_def] at hvoid
      have hvol : ((Real.toNNReal (1 : ℝ) : ℝ≥0∞) •
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) (B n u) =
          (Real.toNNReal ((((n : ℝ) + 1) / 4) ^ d * ωd) : ℝ≥0∞) := by
        rw [Real.toNNReal_one, ENNReal.coe_one, one_smul,
          Measure.addHaar_ball volume _ hr_pos.le, finrank_euclideanSpace, Fintype.card_fin,
          ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure
            (EuclideanSpace ℝ (Fin d)))) (x := 0) (r := 1)).ne,
          ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le d)]
        rfl
      rw [measureReal_def, hvoid, hvol, ENNReal.coe_toReal, ENNReal.expNeg_coe,
        Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.coe_toNNReal _ (mul_nonneg (pow_nonneg hr_pos.le d) hωd_pos.le)]
    calc P.real (E n) ≤ ∑ u ∈ T, P.real {ω | N ω (B n u) = 0} := measureReal_biUnion_finset_le T _
      _ = ∑ _ ∈ T, Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd)) := Finset.sum_congr rfl hterm
      _ = (T.card : ℝ) * Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have htend : Tendsto (fun n : ℕ ↦
      (T.card : ℝ) * Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd))) atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 4) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    have hpow : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / 4) ^ d * ωd) atTop atTop :=
      (tendsto_pow_atTop (by omega : d ≠ 0)).comp hlin |>.atTop_mul_const hωd_pos
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul
      (T.card : ℝ)
  set bad := {ω : Ω | ¬ Bornology.IsBounded
    (Metric.voronoiCell (N ω + Measure.dirac 0).support 0)}
  have hbad_le : ∀ n : ℕ, P.real bad ≤
      (T.card : ℝ) * Real.exp (-((((n : ℝ) + 1) / 4) ^ d * ωd)) :=
    fun n ↦ (measureReal_mono (hsub_all n) (measure_ne_top P _)).trans (hPE_le n)
  have hreal0 : P.real bad = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbad_le)) measureReal_nonneg
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff (P bad)).mp hreal0 |>.resolve_right
    (measure_ne_top P bad))

/-- **Uniqueness and nonnegativity of the limiting constant in `PoissonVoronoiWidthConjecture`.**
If $c_1, c_2 \in \mathbb{R}$ both satisfy the convergence-in-probability clause of
`PoissonVoronoiWidthConjecture.{u}`, then $c_1 = c_2$ and $0 \le c_1$. -/
theorem poissonVoronoiWidth_limit_unique_and_nonneg {c₁ c₂ : ℝ}
    (hc₁ : ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
      (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
      (∀ d, 0 < rate d) →
      (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
        ((Real.toNNReal (rate d) : ℝ≥0∞) •
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
          ε ≤ |Metric.minimumWidth
              (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
            (rate d * MeasureTheory.volume.real
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c₁|})
          Filter.atTop (nhds 0))
    (hc₂ : ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
      (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
      (∀ d, 0 < rate d) →
      (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
        ((Real.toNNReal (rate d) : ℝ≥0∞) •
          (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
          ε ≤ |Metric.minimumWidth
              (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
            (rate d * MeasureTheory.volume.real
              (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c₂|})
          Filter.atTop (nhds 0)) :
    c₁ = c₂ ∧ 0 ≤ c₁ := by
  choose Ω inst P N hprm using fun d : ℕ ↦ exists_ulift_unit_poisson.{u} d
  let _ := inst
  have hprob : ∀ d, IsProbabilityMeasure (P d) := fun d ↦ (hprm d).isProbabilityMeasure
  let W (d : ℕ) (ω : Ω d) : ℝ :=
    Metric.minimumWidth (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
      ((1 : ℝ) * MeasureTheory.volume.real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹)
  have hlim₁ := hc₁ Ω P N (fun _ ↦ 1) (fun _ ↦ one_pos) hprm
  have hlim₂ := hc₂ Ω P N (fun _ ↦ 1) (fun _ ↦ one_pos) hprm
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hdiff_pos : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := |c₁ - c₂| / 3
    have hε : 0 < ε := div_pos hdiff_pos (by norm_num)
    have hsum := (hlim₁ ε hε).add (hlim₂ ε hε)
    rw [add_zero] at hsum
    have hone_le : ∀ d : ℕ, (1 : ℝ) ≤
        (P d).real {ω | ε ≤ |W d ω - c₁|} + (P d).real {ω | ε ≤ |W d ω - c₂|} := fun d ↦ by
      have huniv : (Set.univ : Set (Ω d)) ⊆
          {ω | ε ≤ |W d ω - c₁|} ∪ {ω | ε ≤ |W d ω - c₂|} := fun ω _ ↦ by
        rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
        by_contra hnot; push Not at hnot
        have htri : |c₁ - c₂| ≤ |W d ω - c₁| + |W d ω - c₂| := by
          rw [abs_sub_comm (W d ω) c₁]
          exact (show c₁ - c₂ = (c₁ - W d ω) + (W d ω - c₂) by ring) ▸
            abs_add_le (c₁ - W d ω) (W d ω - c₂)
        dsimp [ε] at hnot; linarith
      have h1 : (1 : ℝ) = (P d).real Set.univ := by simp
      exact (h1.le.trans (measureReal_mono huniv (measure_ne_top (P d) _))).trans
        (measureReal_union_le _ _)
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall hone_le)]
  · by_contra hneg; push Not at hneg
    set ε : ℝ := -c₁ / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have ht0 := hlim₁ ε hε
    have hev_one : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ (P d).real {ω | ε ≤ |W d ω - c₁|} := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      have : NeZero d := ⟨by omega⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
      have hωd_pos : 0 < MeasureTheory.volume.real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume
          (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne' measure_ball_lt_top.ne
      have hs_pos : 0 < ((1 : ℝ) * MeasureTheory.volume.real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (by linarith) _
      let bad : Set (Ω d) := {ω | ¬ Bornology.IsBounded
        (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0)}
      have hbad0 : (P d).real bad = 0 := by
        rw [measureReal_def, ae_iff.mp (ae_isBounded_voronoiCell_unit_poisson hd (hprm d)),
          ENNReal.toReal_zero]
      have huniv : (Set.univ : Set (Ω d)) ⊆ bad ∪ {ω | ε ≤ |W d ω - c₁|} := fun ω _ ↦ by
        by_cases hb : Bornology.IsBounded
            (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0)
        · right; rw [mem_ofPred_eq]
          have hw_nn : 0 ≤ W d ω := div_nonneg (Metric.minimumWidth_nonneg hb) hs_pos.le
          exact (by dsimp [ε]; linarith : ε ≤ W d ω - c₁).trans (le_abs_self _)
        · exact Or.inl hb
      have h1 : (1 : ℝ) = (P d).real Set.univ := by simp
      have hle := (h1.le.trans (measureReal_mono huniv (measure_ne_top (P d) _))).trans
        (measureReal_union_le _ _)
      linarith
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds ht0 hev_one]

/-- Under `PoissonVoronoiWidthConjecture.{u}`, there exists a unique constant $c \in \mathbb{R}$
satisfying $0 \le c$ and the universal high-dimensional convergence-in-probability property. -/
theorem existsUnique_nonneg_of_poissonVoronoiWidthConjecture
    (h : PoissonVoronoiWidthConjecture.{u}) :
    ∃! c : ℝ, 0 ≤ c ∧
      ∀ (Ω : ℕ → Type u) [∀ d, MeasurableSpace (Ω d)] (P : ∀ d, Measure (Ω d))
        (N : ∀ d, Ω d → Measure (EuclideanSpace ℝ (Fin d))) (rate : ℕ → ℝ),
        (∀ d, 0 < rate d) →
        (∀ d, TauCeti.Probability.IsPoissonRandomMeasure (P d) (N d)
          ((Real.toNNReal (rate d) : ℝ≥0∞) •
            (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))))) →
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto (fun d : ℕ ↦ (P d).real {ω |
            ε ≤ |Metric.minimumWidth
                (Metric.voronoiCell (N d ω + Measure.dirac 0).support 0) /
              (rate d * MeasureTheory.volume.real
                (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(d : ℝ)⁻¹) - c|})
            Filter.atTop (nhds 0) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ⟨(poissonVoronoiWidth_limit_unique_and_nonneg hc hc).2, hc⟩, ?_⟩
  rintro c' ⟨_, hc'⟩
  exact (poissonVoronoiWidth_limit_unique_and_nonneg hc' hc).1

end ProbabilityTheory

end
