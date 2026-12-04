module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Probability.Percolation.PlanarDuality

/-!
# Slack-Isometric Graph Embeddings and the Euclidean Grid Embedding Conjecture

This module defines the canonical Euclidean embedding `Combinatorics.Grid.gridToEuclidean` of the
planar integer lattice $\mathbb{Z} \times \mathbb{Z}$ into `EuclideanSpace ℝ (Fin 2)`, computes the
exact $\ell_1$ graph distance on `Combinatorics.Grid.gridGraphZ2`, introduces the
universe-polymorphic predicate `Combinatorics.Grid.IsSlackIsometric` of slack-isometric
(bounded-additive-distortion) graph embeddings into a pseudometric space, formalizes the open
Euclidean grid slack-isometry conjecture of Benjamini (2013), and proves unconditional base and
sharpness results under standard Lean axioms.

## Main declarations

- `Combinatorics.Grid.gridToEuclidean`, `Combinatorics.Grid.gridToEuclidean_def`,
  `Combinatorics.Grid.gridToEuclidean_apply`, `Combinatorics.Grid.gridToEuclidean_injective`,
  `Combinatorics.Grid.gridToEuclidean_inj`, `Combinatorics.Grid.gridToEuclidean_zero`,
  `Combinatorics.Grid.gridToEuclidean_add`, `Combinatorics.Grid.gridToEuclidean_neg`,
  `Combinatorics.Grid.gridToEuclidean_sub`, `Combinatorics.Grid.dist_gridToEuclidean`,
  `Combinatorics.Grid.gridGraphZ2_dist_eq`: standard Euclidean embedding of
  $\mathbb{Z} \times \mathbb{Z}$, additive linearity and Euclidean distance formulas, and exact
  $\ell_1$ graph distance on `Combinatorics.Grid.gridGraphZ2`.
- `Combinatorics.Grid.IsSlackIsometric`, `Combinatorics.Grid.isSlackIsometric_def`,
  `Combinatorics.Grid.isSlackIsometric_iff`, `Combinatorics.Grid.IsSlackIsometric.connected`,
  `Combinatorics.Grid.IsSlackIsometric.nonneg_bound`,
  `Combinatorics.Grid.IsSlackIsometric.dist_le_add_of_adj`,
  `Combinatorics.Grid.IsSlackIsometric.exists_dist_le_add_of_adj`,
  `Combinatorics.Grid.isSlackIsometric_of_iso`, `Combinatorics.Grid.isSlackIsometric_iso_iff`,
  `Combinatorics.Grid.IsSlackIsometric.comp_isometry`: universe-polymorphic slack-isometric
  embedding predicate and structural properties.
- `Combinatorics.Grid.IsSlackIsometricEuclidean`,
  `Combinatorics.Grid.isSlackIsometricEuclidean_def`,
  `Combinatorics.Grid.isSlackIsometricEuclidean_iff`,
  `Combinatorics.Grid.SlackIsometricGridConjecture`,
  `Combinatorics.Grid.slackIsometricGridConjecture_def`,
  `Combinatorics.Grid.slackIsometricGridConjecture_iff`: Euclidean grid specialization and
  Benjamini's open conjecture.
- `Combinatorics.Grid.isSlackIsometric_of_isometry`,
  `Combinatorics.Grid.isSlackIsometric_of_finite`,
  `Combinatorics.Grid.isSlackIsometric_top_fin_two`,
  `Combinatorics.Grid.isSlackIsometric_intLatticeGraph_one`,
  `Combinatorics.Grid.not_isSlackIsometric_of_not_connected`,
  `Combinatorics.Grid.not_isSlackIsometricEuclidean_gridGraphZ2`,
  `Combinatorics.Grid.not_isSlackIsometric_top_gridToEuclidean`: positive isometric and finite
  witnesses, together with unconditional disproofs for disconnected graphs,
  `Combinatorics.Grid.gridGraphZ2`, and the complete graph on $\mathbb{Z} \times \mathbb{Z}$.

## LaTeX cross-references

- `\label{sec:grid_slack_isometric}`: Euclidean grid embedding and slack-isometric graphs.
- `\label{def:grid_to_euclidean}`: `Combinatorics.Grid.gridToEuclidean`,
  `Combinatorics.Grid.gridToEuclidean_def`, `Combinatorics.Grid.gridToEuclidean_apply`,
  `Combinatorics.Grid.gridToEuclidean_injective`, `Combinatorics.Grid.gridToEuclidean_inj`,
  `Combinatorics.Grid.gridToEuclidean_zero`, `Combinatorics.Grid.gridToEuclidean_add`,
  `Combinatorics.Grid.gridToEuclidean_neg`, `Combinatorics.Grid.gridToEuclidean_sub`,
  `Combinatorics.Grid.dist_gridToEuclidean`, `Combinatorics.Grid.gridGraphZ2_dist_eq`.
- `\label{def:grid_slack_isometric}`: `Combinatorics.Grid.IsSlackIsometric`,
  `Combinatorics.Grid.isSlackIsometric_def`, `Combinatorics.Grid.isSlackIsometric_iff`,
  `Combinatorics.Grid.IsSlackIsometric.connected`,
  `Combinatorics.Grid.IsSlackIsometric.nonneg_bound`,
  `Combinatorics.Grid.IsSlackIsometric.dist_le_add_of_adj`,
  `Combinatorics.Grid.IsSlackIsometric.exists_dist_le_add_of_adj`,
  `Combinatorics.Grid.isSlackIsometric_of_iso`, `Combinatorics.Grid.isSlackIsometric_iso_iff`,
  `Combinatorics.Grid.IsSlackIsometric.comp_isometry`,
  `Combinatorics.Grid.IsSlackIsometricEuclidean`,
  `Combinatorics.Grid.isSlackIsometricEuclidean_def`,
  `Combinatorics.Grid.isSlackIsometricEuclidean_iff`.
- `\label{conj:grid_slack_isometric}`: `Combinatorics.Grid.SlackIsometricGridConjecture`,
  `Combinatorics.Grid.slackIsometricGridConjecture_def`,
  `Combinatorics.Grid.slackIsometricGridConjecture_iff` (Benjamini 2013, *Euclidean vs. graph
  metric*, in *Erdős Centennial*, Springer, pp. 35–57).
- `\label{thm:grid_z2_not_slack_isometric}`:
  `Combinatorics.Grid.isSlackIsometric_of_isometry`,
  `Combinatorics.Grid.isSlackIsometric_of_finite`,
  `Combinatorics.Grid.isSlackIsometric_top_fin_two`,
  `Combinatorics.Grid.isSlackIsometric_intLatticeGraph_one`,
  `Combinatorics.Grid.not_isSlackIsometric_of_not_connected`,
  `Combinatorics.Grid.not_isSlackIsometricEuclidean_gridGraphZ2`,
  `Combinatorics.Grid.not_isSlackIsometric_top_gridToEuclidean`.
-/

public section

namespace Combinatorics.Grid

section GridEuclideanEmbedding

/-- The standard Euclidean embedding of the integer lattice $\mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), sending $(x, y)$ to the $L^2$-vector $(x, y)$. -/
@[expose] def gridToEuclidean (u : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(u.1 : ℝ), (u.2 : ℝ)]

/-- Definitional unfolding of `Combinatorics.Grid.gridToEuclidean`. -/
lemma gridToEuclidean_def :
    gridToEuclidean = fun u : ℤ × ℤ ↦ WithLp.toLp 2 ![(u.1 : ℝ), (u.2 : ℝ)] := rfl

/-- Evaluation of `Combinatorics.Grid.gridToEuclidean` at a lattice point $u \in \mathbb{Z}^2$. -/
@[grind =]
lemma gridToEuclidean_apply (u : ℤ × ℤ) :
    gridToEuclidean u = WithLp.toLp 2 ![(u.1 : ℝ), (u.2 : ℝ)] := rfl

/-- The standard Euclidean embedding `Combinatorics.Grid.gridToEuclidean` is injective. -/
theorem gridToEuclidean_injective : Function.Injective gridToEuclidean := by
  intro u v huv
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) huv
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) huv
  simp only [gridToEuclidean_apply] at h0 h1
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

/-- Two lattice points have equal images under `Combinatorics.Grid.gridToEuclidean` if and only
if they are equal. -/
@[simp, grind =]
lemma gridToEuclidean_inj {u v : ℤ × ℤ} :
    gridToEuclidean u = gridToEuclidean v ↔ u = v :=
  gridToEuclidean_injective.eq_iff

/-- `Combinatorics.Grid.gridToEuclidean` sends $(0, 0)$ to $0 \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem gridToEuclidean_zero : gridToEuclidean (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp [gridToEuclidean_apply]

/-- `Combinatorics.Grid.gridToEuclidean` preserves addition on $\mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem gridToEuclidean_add (u v : ℤ × ℤ) :
    gridToEuclidean (u + v) = gridToEuclidean u + gridToEuclidean v := by
  ext i
  fin_cases i <;> simp [gridToEuclidean_apply]

/-- `Combinatorics.Grid.gridToEuclidean` preserves negation on $\mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem gridToEuclidean_neg (u : ℤ × ℤ) :
    gridToEuclidean (-u) = -gridToEuclidean u := by
  ext i
  fin_cases i <;> simp [gridToEuclidean_apply]

/-- `Combinatorics.Grid.gridToEuclidean` preserves subtraction on $\mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
theorem gridToEuclidean_sub (u v : ℤ × ℤ) :
    gridToEuclidean (u - v) = gridToEuclidean u - gridToEuclidean v := by
  ext i
  fin_cases i <;> simp [gridToEuclidean_apply]

/-- Euclidean distance between `Combinatorics.Grid.gridToEuclidean` $u$ and
`Combinatorics.Grid.gridToEuclidean` $v$ equals $\sqrt{(u_1 - v_1)^2 + (u_2 - v_2)^2}$. -/
theorem dist_gridToEuclidean (u v : ℤ × ℤ) :
    dist (gridToEuclidean u) (gridToEuclidean v) =
      Real.sqrt ((u.1 - v.1 : ℝ) ^ 2 + (u.2 - v.2 : ℝ) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [gridToEuclidean_apply, Real.dist_eq, sq_abs]

/-- Graph distance in `Combinatorics.Grid.gridGraphZ2` equals the $\ell_1$ lattice distance
$|u_1 - v_1| + |u_2 - v_2|$. -/
theorem gridGraphZ2_dist_eq (u v : ℤ × ℤ) :
    gridGraphZ2.dist u v = (u.1 - v.1).natAbs + (u.2 - v.2).natAbs := by
  rw [← gridGraphZ2IsoIntLatticeTwo.dist_eq u v, SimpleGraph.intLatticeGraph_dist_eq_intL1Dist,
    intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  simp

end GridEuclideanEmbedding

section SlackIsometricPredicate

/-- A simple graph $G$ on a vertex type $V$ is *slack-isometric* with respect to an embedding
$\iota : V \to X$ into a pseudometric space $X$ if $G$ is connected and there exists an additive
constant $C \in \mathbb{R}$ such that $|d_G(u, v) - d_X(\iota(u), \iota(v))| \le C$ for all
$u, v \in V$. -/
@[expose] def IsSlackIsometric {V X : Type*} [PseudoMetricSpace X]
    (G : SimpleGraph V) (ι : V → X) : Prop :=
  G.Connected ∧ ∃ C : ℝ, ∀ u v : V, |(G.dist u v : ℝ) - Dist.dist (ι u) (ι v)| ≤ C

/-- Definitional unfolding of `Combinatorics.Grid.IsSlackIsometric`. -/
lemma isSlackIsometric_def {V X : Type*} [PseudoMetricSpace X] (G : SimpleGraph V) (ι : V → X) :
    IsSlackIsometric G ι =
      (G.Connected ∧ ∃ C : ℝ, ∀ u v : V, |(G.dist u v : ℝ) - Dist.dist (ι u) (ι v)| ≤ C) :=
  rfl

/-- Logical characterization of `Combinatorics.Grid.IsSlackIsometric`. -/
lemma isSlackIsometric_iff {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V} {ι : V → X} :
    IsSlackIsometric G ι ↔
      G.Connected ∧ ∃ C : ℝ, ∀ u v : V, |(G.dist u v : ℝ) - Dist.dist (ι u) (ι v)| ≤ C :=
  Iff.rfl

/-- A slack-isometric graph is connected. -/
lemma IsSlackIsometric.connected {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    {ι : V → X} (h : IsSlackIsometric G ι) : G.Connected :=
  h.1

/-- Any slack constant $C$ on a connected graph is nonnegative. -/
lemma IsSlackIsometric.nonneg_bound {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V}
    {ι : V → X} (hconn : G.Connected) {C : ℝ}
    (hC : ∀ u v : V, |(G.dist u v : ℝ) - Dist.dist (ι u) (ι v)| ≤ C) : 0 ≤ C := by
  obtain ⟨u⟩ := hconn.nonempty
  have h0 := hC u u
  rw [SimpleGraph.dist_self, Nat.cast_zero, dist_self, sub_zero, abs_zero] at h0
  exact h0

/-- Along any edge $u \sim v$ of a graph with additive distance slack at most $C$, the image
distance satisfies $d_X(\iota(u), \iota(v)) \le C + 1$. -/
theorem IsSlackIsometric.dist_le_add_of_adj {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {ι : V → X} {C : ℝ}
    (hC : ∀ x y : V, |(G.dist x y : ℝ) - Dist.dist (ι x) (ι y)| ≤ C)
    {u v : V} (hadj : G.Adj u v) : Dist.dist (ι u) (ι v) ≤ C + 1 := by
  have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have hbound := hC u v
  rw [h1, Nat.cast_one, abs_sub_le_iff] at hbound
  linarith

/-- If $G$ is slack-isometric under $\iota$, there exists a nonnegative constant $C$ bounding the
image distance of every edge by $C + 1$. -/
theorem IsSlackIsometric.exists_dist_le_add_of_adj {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {ι : V → X} (h : IsSlackIsometric G ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃u v : V⦄, G.Adj u v → Dist.dist (ι u) (ι v) ≤ C + 1 := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨C, IsSlackIsometric.nonneg_bound h.connected hC,
    fun _ _ hadj ↦ IsSlackIsometric.dist_le_add_of_adj hC hadj⟩

/-- Slack-isometry pulls back along a graph isomorphism. -/
theorem isSlackIsometric_of_iso {V W X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ι : W → X}
    (h : IsSlackIsometric H ι) : IsSlackIsometric G (ι ∘ e) := by
  refine ⟨e.connected_iff.mpr h.connected, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨C, fun u v ↦ ?_⟩
  simpa [e.dist_eq u v] using hC (e u) (e v)

/-- A graph $H$ is slack-isometric under $\iota$ if and only if an isomorphic graph $G$ is
slack-isometric under $\iota \circ e$. -/
theorem isSlackIsometric_iso_iff {V W X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ι : W → X} :
    IsSlackIsometric G (ι ∘ e) ↔ IsSlackIsometric H ι := by
  refine ⟨fun h ↦ ?_, isSlackIsometric_of_iso e⟩
  have h' := isSlackIsometric_of_iso e.symm h
  have hfun : (ι ∘ e) ∘ e.symm = ι := by
    ext w
    simp
  rwa [hfun] at h'

/-- Postcomposing a slack-isometric embedding with an isometry preserves slack-isometry. -/
theorem IsSlackIsometric.comp_isometry {V X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : SimpleGraph V} {ι : V → X} (h : IsSlackIsometric G ι) {f : X → Y} (hf : Isometry f) :
    IsSlackIsometric G (f ∘ ι) := by
  refine ⟨h.connected, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  refine ⟨C, fun u v ↦ ?_⟩
  simpa [hf.dist_eq] using hC u v

end SlackIsometricPredicate

section EuclideanGridConjecture

/-- Specialization of `Combinatorics.Grid.IsSlackIsometric` to graphs on
$\mathbb{Z} \times \mathbb{Z}$ under the canonical Euclidean embedding
`Combinatorics.Grid.gridToEuclidean`. -/
@[expose] def IsSlackIsometricEuclidean (H : SimpleGraph (ℤ × ℤ)) : Prop :=
  IsSlackIsometric H gridToEuclidean

/-- Definitional unfolding of `Combinatorics.Grid.IsSlackIsometricEuclidean`. -/
lemma isSlackIsometricEuclidean_def (H : SimpleGraph (ℤ × ℤ)) :
    IsSlackIsometricEuclidean H = IsSlackIsometric H gridToEuclidean := rfl

/-- Logical characterization of `Combinatorics.Grid.IsSlackIsometricEuclidean`. -/
lemma isSlackIsometricEuclidean_iff {H : SimpleGraph (ℤ × ℤ)} :
    IsSlackIsometricEuclidean H ↔ IsSlackIsometric H gridToEuclidean := Iff.rfl

/-- **Euclidean Grid Slack-Isometry Conjecture** (Benjamini 2013, *Euclidean vs. graph metric*,
in *Erdős Centennial*, Springer, pp. 35–57): there exists a connected simple graph $H$ on
$\mathbb{Z} \times \mathbb{Z}$ whose graph distance lies within a uniform additive constant of
the Euclidean distance on $\mathbb{R}^2$. -/
@[expose] def SlackIsometricGridConjecture : Prop :=
  ∃ H : SimpleGraph (ℤ × ℤ), IsSlackIsometricEuclidean H

/-- Definitional unfolding of `Combinatorics.Grid.SlackIsometricGridConjecture`. -/
lemma slackIsometricGridConjecture_def :
    SlackIsometricGridConjecture = (∃ H : SimpleGraph (ℤ × ℤ), IsSlackIsometricEuclidean H) :=
  rfl

/-- Logical characterization of `Combinatorics.Grid.SlackIsometricGridConjecture`. -/
lemma slackIsometricGridConjecture_iff :
    SlackIsometricGridConjecture ↔ ∃ H : SimpleGraph (ℤ × ℤ), IsSlackIsometricEuclidean H :=
  Iff.rfl

end EuclideanGridConjecture

section BaseAndSharpnessResults

/-- Every connected graph admitting an exact isometric embedding into a pseudometric space is
slack-isometric (with slack $C = 0$). -/
theorem isSlackIsometric_of_isometry {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} (hG : G.Connected) {ι : V → X}
    (hiso : ∀ u v : V, Dist.dist (ι u) (ι v) = (G.dist u v : ℝ)) :
    IsSlackIsometric G ι := by
  refine ⟨hG, 0, fun u v ↦ ?_⟩
  rw [hiso u v, sub_self, abs_zero]

/-- Every finite connected graph is slack-isometric under any map into a pseudometric space. -/
theorem isSlackIsometric_of_finite {V X : Type*} [Finite V] [PseudoMetricSpace X]
    {G : SimpleGraph V} (hG : G.Connected) (ι : V → X) :
    IsSlackIsometric G ι := by
  have := Fintype.ofFinite V
  refine ⟨hG, ?_⟩
  obtain ⟨v₀⟩ := hG.nonempty
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(v₀, v₀), Finset.mem_univ _⟩
  let C : ℝ :=
    Finset.univ.sup' hne fun p : V × V ↦ |(G.dist p.1 p.2 : ℝ) - Dist.dist (ι p.1) (ι p.2)|
  refine ⟨C, fun u v ↦ ?_⟩
  exact Finset.le_sup'
    (f := fun p : V × V ↦ |(G.dist p.1 p.2 : ℝ) - Dist.dist (ι p.1) (ι p.2)|)
    (Finset.mem_univ (u, v))

/-- The complete graph on `Fin 2` embedded via `Fin.val` into $\mathbb{R}$ is a nontrivial finite
slack-isometric graph. -/
theorem isSlackIsometric_top_fin_two :
    IsSlackIsometric (⊤ : SimpleGraph (Fin 2)) (fun i : Fin 2 ↦ (i : ℝ)) :=
  isSlackIsometric_of_finite (SimpleGraph.connected_top) _

/-- The $1$-dimensional nearest-neighbor integer lattice graph `SimpleGraph.intLatticeGraph 1`
embedded canonically into $\mathbb{R}$ is an infinite exact slack-isometric graph. -/
theorem isSlackIsometric_intLatticeGraph_one :
    IsSlackIsometric (SimpleGraph.intLatticeGraph 1) (fun x : Fin 1 → ℤ ↦ (x 0 : ℝ)) := by
  refine isSlackIsometric_of_isometry (SimpleGraph.connected_intLatticeGraph 1) fun u v ↦ ?_
  rw [SimpleGraph.intLatticeGraph_dist_eq_intL1Dist, intL1Dist_def, intL1Norm_def,
    Fin.sum_univ_one, Real.dist_eq, Pi.sub_apply, ← Int.cast_sub,
    ← Int.cast_natCast ((u 0 - v 0).natAbs), Int.natCast_natAbs, Int.cast_abs]

/-- Any disconnected graph fails `Combinatorics.Grid.IsSlackIsometric`. -/
theorem not_isSlackIsometric_of_not_connected {V X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} (hnot : ¬ G.Connected) (ι : V → X) :
    ¬ IsSlackIsometric G ι :=
  fun h ↦ hnot h.connected

/-- The standard square lattice graph `Combinatorics.Grid.gridGraphZ2` is not slack-isometric
with respect to `Combinatorics.Grid.gridToEuclidean`. -/
theorem not_isSlackIsometricEuclidean_gridGraphZ2 :
    ¬ IsSlackIsometricEuclidean gridGraphZ2 := by
  intro h
  obtain ⟨C, hC⟩ := h.2
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    by_contra! hge
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  have hbound := hC (0, 0) ((n : ℤ), (n : ℤ))
  have hgd : gridGraphZ2.dist (0, 0) ((n : ℤ), (n : ℤ)) = 2 * n := by
    rw [gridGraphZ2_dist_eq]
    simp only [zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    ring
  have hed :
      dist (gridToEuclidean (0, 0)) (gridToEuclidean ((n : ℤ), (n : ℤ))) =
        (n : ℝ) * Real.sqrt 2 := by
    rw [dist_gridToEuclidean]
    simp only [Int.cast_zero, Int.cast_natCast, zero_sub, neg_sq]
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg n), mul_comm]
  rw [hgd, hed, Nat.cast_mul, Nat.cast_ofNat, abs_le] at hbound
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : (1 / 2 : ℝ) * (n : ℝ) ≤ (2 - Real.sqrt 2) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hn0
  linarith

/-- The complete graph on $\mathbb{Z} \times \mathbb{Z}$ is not slack-isometric with respect to
`Combinatorics.Grid.gridToEuclidean`. -/
theorem not_isSlackIsometric_top_gridToEuclidean :
    ¬ IsSlackIsometric (⊤ : SimpleGraph (ℤ × ℤ)) gridToEuclidean := by
  intro h
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C + 1) 1)
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hne : ((0 : ℤ), (0 : ℤ)) ≠ ((n : ℤ), (0 : ℤ)) := by
    intro heq
    have h0 : (0 : ℤ) = (n : ℤ) := congrArg Prod.fst heq
    have h0r : (0 : ℝ) = n := by exact_mod_cast h0
    linarith
  have hbound := hC (0, 0) ((n : ℤ), 0)
  have hgd : (⊤ : SimpleGraph (ℤ × ℤ)).dist (0, 0) ((n : ℤ), 0) = 1 :=
    SimpleGraph.dist_top_of_ne hne
  have hed : dist (gridToEuclidean (0, 0)) (gridToEuclidean ((n : ℤ), 0)) = (n : ℝ) := by
    rw [dist_gridToEuclidean]
    simp [Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [hgd, hed, Nat.cast_one, abs_le] at hbound
  have hCn : C + 1 < n := (le_max_left _ _).trans_lt hn
  linarith

end BaseAndSharpnessResults

end Combinatorics.Grid
