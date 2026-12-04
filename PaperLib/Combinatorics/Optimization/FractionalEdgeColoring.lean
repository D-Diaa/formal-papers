module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fractional Edge-Coloring Polytopes and Simple-Graph Bridges

This module develops the linear programming foundations for fractional matchings and fractional
edge colorings on general finite-incidence systems and finite simple graphs
(`SimpleGraph.incidenceFinset` and `SimpleGraph.lineGraph`):

1. **Fractional matchings and fractional $k$-edge-coloring polytopes**: fractional matchings
   (`FractionalEdgeColoring.IsFractionalMatchingLP`), $\varepsilon$-spread fractional matchings
   (`FractionalEdgeColoring.IsSpreadFractionalMatchingLP`), $k$-color fractional matching palettes
   (`FractionalEdgeColoring.IsFractionalMatchingPalette`), the fractional $k$-edge-coloring LP
   (`FractionalEdgeColoring.IsFractionalEdgeColoringLP`), the fractional $k$-edge-cover relaxation
   (`FractionalEdgeColoring.IsFractionalEdgeCoverLP`), and $\varepsilon$-spread fractional
   $k$-edge-colorings (`FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP`).
2. **Proper integral edge colorings, `SimpleGraph.lineGraph` bridges, and triangle gap**:
   proper integral edge colorings (`FractionalEdgeColoring.IsProperIntegralEdgeColoring`),
   $\{0, 1\}$-indicator weights (`FractionalEdgeColoring.indicatorColorWeight`), uniform
   $1 / \Delta$ fractional $\Delta$-edge-colorings on finite simple graphs, canonical equivalences
   with proper vertex colorings of the line graph (`SimpleGraph.lineGraph.Coloring`), and the
   fractional-versus-integral chromatic index separation on the triangle incidence system $K_3$
   (`FractionalEdgeColoring.triangle_fractional_integral_chromatic_gap`).

## Main declarations

- `FractionalEdgeColoring.IsFractionalMatchingLP`,
  `FractionalEdgeColoring.IsSpreadFractionalMatchingLP`,
  `FractionalEdgeColoring.IsFractionalMatchingPalette`: fractional matchings,
  $\varepsilon$-spread fractional matchings, and $k$-color fractional matching palettes.
- `FractionalEdgeColoring.IsFractionalEdgeColoringLP`,
  `FractionalEdgeColoring.IsFractionalEdgeCoverLP`,
  `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP`: the fractional $k$-edge-coloring LP,
  fractional $k$-edge-cover LP, and $\varepsilon$-spread fractional $k$-edge-coloring LP.
- `FractionalEdgeColoring.IsProperIntegralEdgeColoring`,
  `FractionalEdgeColoring.indicatorColorWeight`,
  `SimpleGraph.isProperIntegralEdgeColoring_incidenceFinset_iff`,
  `SimpleGraph.isProperIntegralEdgeColoring_subtype_incidenceFinset_iff`,
  `SimpleGraph.lineGraphColoringOfProper`,
  `FractionalEdgeColoring.triangle_fractional_integral_chromatic_gap`: proper integral edge
  colorings, $\{0, 1\}$-indicator embeddings, bridges to `SimpleGraph.lineGraph.Coloring`, and
  the $K_3$ fractional-versus-integral chromatic index gap.
-/

@[expose] public section

section FractionalEdgeColoringPolytopes

open Finset

namespace FractionalEdgeColoring

variable {V E α : Type*}

/-- Let $V$ and $E$ be vertex and edge types and $\delta : V \to \mathrm{Finset}\,E$ be a finite
incident-edge map. A weight function $x : E \to \mathbb{R}$ is a fractional matching with respect
to $\delta$ if $0 \le x_e \le 1$ for all $e \in E$ and $\sum_{e \in \delta(v)} x_e \le 1$ for all
$v \in V$. -/
def IsFractionalMatchingLP (inc : V → Finset E) (x : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ x e) ∧ (∀ e : E, x e ≤ 1) ∧ ∀ v : V, ∑ e ∈ inc v, x e ≤ 1

/-- Unfolding equivalence for `FractionalEdgeColoring.IsFractionalMatchingLP`. -/
@[simp, grind =]
lemma isFractionalMatchingLP_iff (inc : V → Finset E) (x : E → ℝ) :
    IsFractionalMatchingLP inc x ↔
      (∀ e : E, 0 ≤ x e) ∧ (∀ e : E, x e ≤ 1) ∧ ∀ v : V, ∑ e ∈ inc v, x e ≤ 1 := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsFractionalMatchingLP`. -/
lemma isFractionalMatchingLP_def (inc : V → Finset E) (x : E → ℝ) :
    IsFractionalMatchingLP inc x =
      ((∀ e : E, 0 ≤ x e) ∧ (∀ e : E, x e ≤ 1) ∧ ∀ v : V, ∑ e ∈ inc v, x e ≤ 1) := rfl

/-- Every edge weight in a fractional matching is nonnegative. -/
lemma IsFractionalMatchingLP.nonneg {inc : V → Finset E} {x : E → ℝ}
    (hx : IsFractionalMatchingLP inc x) (e : E) : 0 ≤ x e :=
  hx.1 e

/-- Every edge weight in a fractional matching is at most $1$. -/
lemma IsFractionalMatchingLP.le_one {inc : V → Finset E} {x : E → ℝ}
    (hx : IsFractionalMatchingLP inc x) (e : E) : x e ≤ 1 :=
  hx.2.1 e

/-- At every vertex $v \in V$, the sum of fractional matching weights over $\delta(v)$ is at most
$1$. -/
lemma IsFractionalMatchingLP.sum_inc_le_one {inc : V → Finset E} {x : E → ℝ}
    (hx : IsFractionalMatchingLP inc x) (v : V) : ∑ e ∈ inc v, x e ≤ 1 :=
  hx.2.2 v

/-- Let $\delta : V \to \mathrm{Finset}\,E$ be a finite incident-edge map. A weight function
$x : E \to \mathbb{R}$ is an $\varepsilon$-spread fractional matching if it is a fractional
matching with respect to $\delta$ and satisfies $x_e \le \varepsilon$ for all $e \in E$. -/
def IsSpreadFractionalMatchingLP (inc : V → Finset E) (x : E → ℝ) (eps : ℝ) : Prop :=
  IsFractionalMatchingLP inc x ∧ ∀ e : E, x e ≤ eps

/-- Unfolding equivalence for `FractionalEdgeColoring.IsSpreadFractionalMatchingLP`. -/
@[simp, grind =]
lemma isSpreadFractionalMatchingLP_iff (inc : V → Finset E) (x : E → ℝ) (eps : ℝ) :
    IsSpreadFractionalMatchingLP inc x eps ↔
      IsFractionalMatchingLP inc x ∧ ∀ e : E, x e ≤ eps := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsSpreadFractionalMatchingLP`. -/
lemma isSpreadFractionalMatchingLP_def (inc : V → Finset E) (x : E → ℝ) (eps : ℝ) :
    IsSpreadFractionalMatchingLP inc x eps =
      (IsFractionalMatchingLP inc x ∧ ∀ e : E, x e ≤ eps) := rfl

/-- Every $\varepsilon$-spread fractional matching is a fractional matching. -/
lemma IsSpreadFractionalMatchingLP.isFractionalMatchingLP {inc : V → Finset E} {x : E → ℝ}
    {eps : ℝ} (hx : IsSpreadFractionalMatchingLP inc x eps) :
    IsFractionalMatchingLP inc x :=
  hx.1

/-- Every edge weight in an $\varepsilon$-spread fractional matching is at most $\varepsilon$. -/
lemma IsSpreadFractionalMatchingLP.le_eps {inc : V → Finset E} {x : E → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalMatchingLP inc x eps) (e : E) :
    x e ≤ eps :=
  hx.2 e

/-- Monotonicity of `FractionalEdgeColoring.IsSpreadFractionalMatchingLP` in the spread bound
$\varepsilon$. -/
theorem IsSpreadFractionalMatchingLP.mono {inc : V → Finset E} {x : E → ℝ} {eps₁ eps₂ : ℝ}
    (hx : IsSpreadFractionalMatchingLP inc x eps₁) (hle : eps₁ ≤ eps₂) :
    IsSpreadFractionalMatchingLP inc x eps₂ :=
  ⟨hx.isFractionalMatchingLP, fun e ↦ (hx.2 e).trans hle⟩

/-- For $k \in \mathbb{N}$ and an incident-edge map $\delta : V \to \mathrm{Finset}\,E$, a
$k$-color assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ is a fractional matching palette if
for every color $c \in \mathrm{Fin}\,k$, the slice $e \mapsto x_{e, c}$ is a fractional matching
with respect to $\delta$. -/
def IsFractionalMatchingPalette (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) : Prop :=
  ∀ c : Fin k, IsFractionalMatchingLP inc (fun e ↦ x e c)

/-- Unfolding equivalence for `FractionalEdgeColoring.IsFractionalMatchingPalette`. -/
@[simp, grind =]
lemma isFractionalMatchingPalette_iff (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalMatchingPalette inc k x ↔
      ∀ c : Fin k, IsFractionalMatchingLP inc (fun e ↦ x e c) := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsFractionalMatchingPalette`. -/
lemma isFractionalMatchingPalette_def (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalMatchingPalette inc k x =
      (∀ c : Fin k, IsFractionalMatchingLP inc (fun e ↦ x e c)) := rfl

/-- Let $\delta : V \to \mathrm{Finset}\,E$ be a finite incident-edge map and $k \in \mathbb{N}$.
An assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ is a fractional $k$-edge-coloring if
$0 \le x_{e, c}$ for all $e, c$, $\sum_{c \in \mathrm{Fin}\,k} x_{e, c} = 1$ for all $e \in E$,
and $\sum_{e \in \delta(v)} x_{e, c} \le 1$ for all $c \in \mathrm{Fin}\,k$ and $v \in V$. -/
def IsFractionalEdgeColoringLP (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) : Prop :=
  (∀ e : E, ∀ c : Fin k, 0 ≤ x e c) ∧
  (∀ e : E, ∑ c : Fin k, x e c = 1) ∧
  ∀ c : Fin k, ∀ v : V, ∑ e ∈ inc v, x e c ≤ 1

/-- Unfolding equivalence for `FractionalEdgeColoring.IsFractionalEdgeColoringLP`. -/
@[simp, grind =]
lemma isFractionalEdgeColoringLP_iff (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalEdgeColoringLP inc k x ↔
      (∀ e : E, ∀ c : Fin k, 0 ≤ x e c) ∧
      (∀ e : E, ∑ c : Fin k, x e c = 1) ∧
      ∀ c : Fin k, ∀ v : V, ∑ e ∈ inc v, x e c ≤ 1 := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsFractionalEdgeColoringLP`. -/
lemma isFractionalEdgeColoringLP_def (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalEdgeColoringLP inc k x =
      ((∀ e : E, ∀ c : Fin k, 0 ≤ x e c) ∧
      (∀ e : E, ∑ c : Fin k, x e c = 1) ∧
      ∀ c : Fin k, ∀ v : V, ∑ e ∈ inc v, x e c ≤ 1) := rfl

/-- Every edge-color weight in a fractional $k$-edge-coloring is nonnegative. -/
lemma IsFractionalEdgeColoringLP.nonneg {inc : V → Finset E} {k : ℕ} {x : E → Fin k → ℝ}
    (hx : IsFractionalEdgeColoringLP inc k x) (e : E) (c : Fin k) : 0 ≤ x e c :=
  hx.1 e c

/-- At every edge $e \in E$, the weights in a fractional $k$-edge-coloring sum to $1$ across
$\mathrm{Fin}\,k$. -/
lemma IsFractionalEdgeColoringLP.sum_colors_eq_one {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) (e : E) :
    ∑ c : Fin k, x e c = 1 :=
  hx.2.1 e

/-- For every color $c \in \mathrm{Fin}\,k$ and vertex $v \in V$, the weights in a fractional
$k$-edge-coloring over $\delta(v)$ sum to at most $1$. -/
lemma IsFractionalEdgeColoringLP.sum_inc_le_one {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) (c : Fin k) (v : V) :
    ∑ e ∈ inc v, x e c ≤ 1 :=
  hx.2.2 c v

/-- Every weight $x_{e, c}$ in a fractional $k$-edge-coloring is at most $1$. -/
theorem IsFractionalEdgeColoringLP.le_one {inc : V → Finset E} {k : ℕ} {x : E → Fin k → ℝ}
    (hx : IsFractionalEdgeColoringLP inc k x) (e : E) (c : Fin k) :
    x e c ≤ 1 := by
  rw [← hx.sum_colors_eq_one e]
  exact Finset.single_le_sum (fun c' _ ↦ hx.nonneg e c') (Finset.mem_univ c)

/-- Every color slice $e \mapsto x_{e, c}$ of a fractional $k$-edge-coloring is a fractional
matching with respect to $\delta$. -/
theorem IsFractionalEdgeColoringLP.isFractionalMatchingLP_color {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) (c : Fin k) :
    IsFractionalMatchingLP inc (fun e ↦ x e c) :=
  ⟨fun e ↦ hx.nonneg e c, fun e ↦ hx.le_one e c, fun v ↦ hx.sum_inc_le_one c v⟩

/-- Every fractional $k$-edge-coloring forms a valid $k$-color fractional matching palette. -/
theorem IsFractionalEdgeColoringLP.isFractionalMatchingPalette {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) :
    IsFractionalMatchingPalette inc k x :=
  fun c ↦ hx.isFractionalMatchingLP_color c

/-- Let $\delta : V \to \mathrm{Finset}\,E$ be a finite incident-edge map and $k \in \mathbb{N}$.
An assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ is a fractional $k$-edge-cover if each
color slice is a fractional matching with respect to $\delta$ and
$\sum_{c \in \mathrm{Fin}\,k} x_{e, c} \ge 1$ for every edge $e \in E$. -/
def IsFractionalEdgeCoverLP (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) : Prop :=
  IsFractionalMatchingPalette inc k x ∧ ∀ e : E, 1 ≤ ∑ c : Fin k, x e c

/-- Unfolding equivalence for `FractionalEdgeColoring.IsFractionalEdgeCoverLP`. -/
@[simp, grind =]
lemma isFractionalEdgeCoverLP_iff (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalEdgeCoverLP inc k x ↔
      IsFractionalMatchingPalette inc k x ∧ ∀ e : E, 1 ≤ ∑ c : Fin k, x e c := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsFractionalEdgeCoverLP`. -/
lemma isFractionalEdgeCoverLP_def (inc : V → Finset E) (k : ℕ) (x : E → Fin k → ℝ) :
    IsFractionalEdgeCoverLP inc k x =
      (IsFractionalMatchingPalette inc k x ∧ ∀ e : E, 1 ≤ ∑ c : Fin k, x e c) := rfl

/-- Every fractional $k$-edge-cover forms a $k$-color fractional matching palette. -/
lemma IsFractionalEdgeCoverLP.isFractionalMatchingPalette {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeCoverLP inc k x) :
    IsFractionalMatchingPalette inc k x :=
  hx.1

/-- Every color slice $e \mapsto x_{e, c}$ of a fractional $k$-edge-cover is a fractional matching
with respect to $\delta$. -/
lemma IsFractionalEdgeCoverLP.isFractionalMatchingLP_color {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeCoverLP inc k x) (c : Fin k) :
    IsFractionalMatchingLP inc (fun e ↦ x e c) :=
  hx.1 c

/-- Every edge $e \in E$ receives total weight at least $1$ across $\mathrm{Fin}\,k$ in a
fractional $k$-edge-cover. -/
lemma IsFractionalEdgeCoverLP.one_le_sum_colors {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeCoverLP inc k x) (e : E) :
    1 ≤ ∑ c : Fin k, x e c :=
  hx.2 e

/-- Every fractional $k$-edge-coloring satisfies the fractional $k$-edge-cover relaxation. -/
theorem IsFractionalEdgeColoringLP.isFractionalEdgeCoverLP {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} (hx : IsFractionalEdgeColoringLP inc k x) :
    IsFractionalEdgeCoverLP inc k x :=
  ⟨hx.isFractionalMatchingPalette, fun e ↦ le_of_eq (hx.sum_colors_eq_one e).symm⟩

/-- Let $\delta : V \to \mathrm{Finset}\,E$ be a finite incident-edge map, $k \in \mathbb{N}$, and
$\varepsilon \in \mathbb{R}$. An assignment $x : E \to \mathrm{Fin}\,k \to \mathbb{R}$ is an
$\varepsilon$-spread fractional $k$-edge-coloring if it is a fractional $k$-edge-coloring and
satisfies $x_{e, c} \le \varepsilon$ for all $e \in E$ and $c \in \mathrm{Fin}\,k$. -/
def IsSpreadFractionalEdgeColoringLP (inc : V → Finset E) (k : ℕ)
    (x : E → Fin k → ℝ) (eps : ℝ) : Prop :=
  IsFractionalEdgeColoringLP inc k x ∧ ∀ e : E, ∀ c : Fin k, x e c ≤ eps

/-- Unfolding equivalence for `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP`. -/
@[simp, grind =]
lemma isSpreadFractionalEdgeColoringLP_iff (inc : V → Finset E) (k : ℕ)
    (x : E → Fin k → ℝ) (eps : ℝ) :
    IsSpreadFractionalEdgeColoringLP inc k x eps ↔
      IsFractionalEdgeColoringLP inc k x ∧ ∀ e : E, ∀ c : Fin k, x e c ≤ eps := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP`. -/
lemma isSpreadFractionalEdgeColoringLP_def (inc : V → Finset E) (k : ℕ)
    (x : E → Fin k → ℝ) (eps : ℝ) :
    IsSpreadFractionalEdgeColoringLP inc k x eps =
      (IsFractionalEdgeColoringLP inc k x ∧ ∀ e : E, ∀ c : Fin k, x e c ≤ eps) := rfl

/-- Every $\varepsilon$-spread fractional $k$-edge-coloring is a fractional $k$-edge-coloring. -/
lemma IsSpreadFractionalEdgeColoringLP.isFractionalEdgeColoringLP {inc : V → Finset E}
    {k : ℕ} {x : E → Fin k → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps) :
    IsFractionalEdgeColoringLP inc k x :=
  hx.1

/-- Every edge-color weight in an $\varepsilon$-spread fractional $k$-edge-coloring is at most
$\varepsilon$. -/
lemma IsSpreadFractionalEdgeColoringLP.le_eps {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps) (e : E) (c : Fin k) :
    x e c ≤ eps :=
  hx.2 e c

/-- Every color slice $e \mapsto x_{e, c}$ of an $\varepsilon$-spread fractional $k$-edge-coloring
is an $\varepsilon$-spread fractional matching with respect to $\delta$. -/
theorem IsSpreadFractionalEdgeColoringLP.isSpreadMatching_color
    {inc : V → Finset E} {k : ℕ} {x : E → Fin k → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps) (c : Fin k) :
    IsSpreadFractionalMatchingLP inc (fun e ↦ x e c) eps :=
  ⟨hx.1.isFractionalMatchingLP_color c, fun e ↦ hx.2 e c⟩

/-- Every $\varepsilon$-spread fractional $k$-edge-coloring forms a valid fractional matching
palette. -/
theorem IsSpreadFractionalEdgeColoringLP.isFractionalMatchingPalette
    {inc : V → Finset E} {k : ℕ} {x : E → Fin k → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps) :
    IsFractionalMatchingPalette inc k x :=
  hx.1.isFractionalMatchingPalette

/-- Every $\varepsilon$-spread fractional $k$-edge-coloring satisfies the fractional
$k$-edge-cover relaxation. -/
theorem IsSpreadFractionalEdgeColoringLP.isFractionalEdgeCoverLP
    {inc : V → Finset E} {k : ℕ} {x : E → Fin k → ℝ} {eps : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps) :
    IsFractionalEdgeCoverLP inc k x :=
  hx.1.isFractionalEdgeCoverLP

/-- Monotonicity of `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP` in the spread bound
$\varepsilon$. -/
theorem IsSpreadFractionalEdgeColoringLP.mono {inc : V → Finset E} {k : ℕ}
    {x : E → Fin k → ℝ} {eps₁ eps₂ : ℝ}
    (hx : IsSpreadFractionalEdgeColoringLP inc k x eps₁) (hle : eps₁ ≤ eps₂) :
    IsSpreadFractionalEdgeColoringLP inc k x eps₂ :=
  ⟨hx.1, fun e c ↦ (hx.2 e c).trans hle⟩

/-- If $\Delta \ge 1$ and every vertex $v \in V$ has at most $\Delta$ incident edges in
$\delta(v)$, then the uniform constant assignment $x_{e, c} = 1 / \Delta$ across $k = \Delta$
colors is a $(1 / \Delta)$-spread fractional $\Delta$-edge-coloring. -/
theorem isSpreadFractionalEdgeColoringLP_const_inv_of_card_le (inc : V → Finset E)
    {Delta : ℕ} (hDelta : 1 ≤ Delta) (hdeg : ∀ v : V, #(inc v) ≤ Delta) :
    IsSpreadFractionalEdgeColoringLP inc Delta
      (fun _ _ ↦ 1 / (Delta : ℝ)) (1 / (Delta : ℝ)) := by
  have hDelta_pos : (0 : ℝ) < (Delta : ℝ) := Nat.cast_pos.mpr hDelta
  refine ⟨⟨fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg Delta),
    fun _ ↦ ?_, fun _ v ↦ ?_⟩, fun _ _ ↦ le_rfl⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (ne_of_gt hDelta_pos)]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ hDelta_pos, one_mul]
    exact_mod_cast hdeg v

/-- If $\Delta \ge 1$ and every vertex $v \in V$ has at most $\Delta$ incident edges in
$\delta(v)$, then the uniform constant assignment $x_{e, c} = 1 / \Delta$ across $k = \Delta$
colors is a fractional $\Delta$-edge-coloring. -/
theorem isFractionalEdgeColoringLP_const_inv_of_card_le (inc : V → Finset E)
    {Delta : ℕ} (hDelta : 1 ≤ Delta) (hdeg : ∀ v : V, #(inc v) ≤ Delta) :
    IsFractionalEdgeColoringLP inc Delta (fun _ _ ↦ 1 / (Delta : ℝ)) :=
  (isSpreadFractionalEdgeColoringLP_const_inv_of_card_le inc hDelta hdeg).1

/-- A discrete edge coloring $\mathrm{col} : E \to \alpha$ is proper with respect to an
incident-edge map $\delta : V \to \mathrm{Finset}\,E$ if at every vertex $v \in V$, no two
distinct incident edges in $\delta(v)$ receive the same color. -/
def IsProperIntegralEdgeColoring (inc : V → Finset E) (col : E → α) : Prop :=
  ∀ v : V, ∀ e₁ ∈ inc v, ∀ e₂ ∈ inc v, col e₁ = col e₂ → e₁ = e₂

/-- Unfolding equivalence for `FractionalEdgeColoring.IsProperIntegralEdgeColoring`. -/
@[simp, grind =]
lemma isProperIntegralEdgeColoring_iff (inc : V → Finset E) (col : E → α) :
    IsProperIntegralEdgeColoring inc col ↔
      ∀ v : V, ∀ e₁ ∈ inc v, ∀ e₂ ∈ inc v, col e₁ = col e₂ → e₁ = e₂ := Iff.rfl

/-- Definitional equality for `FractionalEdgeColoring.IsProperIntegralEdgeColoring`. -/
lemma isProperIntegralEdgeColoring_def (inc : V → Finset E) (col : E → α) :
    IsProperIntegralEdgeColoring inc col =
      (∀ v : V, ∀ e₁ ∈ inc v, ∀ e₂ ∈ inc v, col e₁ = col e₂ → e₁ = e₂) := rfl

/-- The $\{0, 1\}$-indicator fractional weight associated to a discrete edge coloring
$\mathrm{col} : E \to \mathrm{Fin}\,k$, taking value $1$ when $\mathrm{col}(e) = c$ and $0$
otherwise. -/
def indicatorColorWeight {k : ℕ} (col : E → Fin k) (e : E) (c : Fin k) : ℝ :=
  if col e = c then 1 else 0

/-- Pointwise evaluation of `FractionalEdgeColoring.indicatorColorWeight`. -/
@[simp, grind =]
lemma indicatorColorWeight_apply {k : ℕ} (col : E → Fin k) (e : E) (c : Fin k) :
    indicatorColorWeight col e c = if col e = c then 1 else 0 := rfl

/-- Definitional equality for `FractionalEdgeColoring.indicatorColorWeight`. -/
lemma indicatorColorWeight_def {k : ℕ} (col : E → Fin k) :
    indicatorColorWeight col = fun e c ↦ if col e = c then 1 else 0 := rfl

/-- The $\{0, 1\}$-indicator weight associated to a discrete edge coloring is nonnegative. -/
theorem indicatorColorWeight_nonneg {k : ℕ} (col : E → Fin k) (e : E) (c : Fin k) :
    0 ≤ indicatorColorWeight col e c := by
  simp only [indicatorColorWeight]
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- The $\{0, 1\}$-indicator weight associated to a discrete edge coloring is at most $1$. -/
theorem indicatorColorWeight_le_one {k : ℕ} (col : E → Fin k) (e : E) (c : Fin k) :
    indicatorColorWeight col e c ≤ 1 := by
  simp only [indicatorColorWeight]
  split_ifs
  exacts [le_rfl, zero_le_one]

/-- Summing the $\{0, 1\}$-indicator weights of a discrete $k$-edge-coloring over all colors
$c \in \mathrm{Fin}\,k$ yields $1$. -/
theorem sum_indicatorColorWeight_eq_one {k : ℕ} (col : E → Fin k) (e : E) :
    ∑ c : Fin k, indicatorColorWeight col e c = 1 := by
  simp [indicatorColorWeight]

/-- Every proper integral $k$-edge-coloring induces a valid fractional $k$-edge-coloring via
`FractionalEdgeColoring.indicatorColorWeight`. -/
theorem isFractionalEdgeColoringLP_indicatorColorWeight_of_isProper {inc : V → Finset E} {k : ℕ}
    {col : E → Fin k} (hcol : IsProperIntegralEdgeColoring inc col) :
    IsFractionalEdgeColoringLP inc k (indicatorColorWeight col) := by
  refine ⟨indicatorColorWeight_nonneg col, sum_indicatorColorWeight_eq_one col, fun c v ↦ ?_⟩
  simp only [indicatorColorWeight, Finset.sum_boole]
  have hle : #(Finset.filter (fun e : E ↦ col e = c) (inc v)) ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro e₁ e₂ he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    exact hcol v e₁ he₁.1 e₂ he₂.1 (he₁.2.trans he₂.2.symm)
  exact_mod_cast hle

/-- Every proper integral $k$-edge-coloring induces a $1$-spread fractional $k$-edge-coloring
via `FractionalEdgeColoring.indicatorColorWeight`. -/
theorem isSpreadFractionalEdgeColoringLP_indicator_of_isProper
    {inc : V → Finset E} {k : ℕ} {col : E → Fin k}
    (hcol : IsProperIntegralEdgeColoring inc col) :
    IsSpreadFractionalEdgeColoringLP inc k (indicatorColorWeight col) 1 :=
  ⟨isFractionalEdgeColoringLP_indicatorColorWeight_of_isProper hcol,
    indicatorColorWeight_le_one col⟩

/-- The concrete $3$-vertex, $3$-edge triangle incidence map on $\mathrm{Fin}\,3$, where vertex
$v \in \mathrm{Fin}\,3$ is incident to the two edges $\{v, v + 1\}$. -/
def triangleIncidence (v : Fin 3) : Finset (Fin 3) :=
  match v with
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 0}

/-- Definitional equality for `FractionalEdgeColoring.triangleIncidence`. -/
lemma triangleIncidence_def (v : Fin 3) :
    triangleIncidence v =
      match v with
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {2, 0} := rfl

/-- Incidence set of vertex $0$ in `FractionalEdgeColoring.triangleIncidence`. -/
@[simp]
lemma triangleIncidence_zero : triangleIncidence 0 = {0, 1} := rfl

/-- Incidence set of vertex $1$ in `FractionalEdgeColoring.triangleIncidence`. -/
@[simp]
lemma triangleIncidence_one : triangleIncidence 1 = {1, 2} := rfl

/-- Incidence set of vertex $2$ in `FractionalEdgeColoring.triangleIncidence`. -/
@[simp]
lemma triangleIncidence_two : triangleIncidence 2 = {2, 0} := rfl

/-- Every vertex $v \in \mathrm{Fin}\,3$ has at most $2$ incident edges in
`FractionalEdgeColoring.triangleIncidence`. -/
theorem card_triangleIncidence_le_two (v : Fin 3) : #(triangleIncidence v) ≤ 2 := by
  fin_cases v <;> decide

/-- Non-vacuity of `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP` on the triangle
incidence system with $k = 2$ colors and uniform weight $1 / 2$. -/
theorem exists_isSpreadFractionalEdgeColoringLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ,
      IsSpreadFractionalEdgeColoringLP triangleIncidence 2 x (1 / 2) :=
  ⟨fun _ _ ↦ 1 / (2 : ℝ),
    isSpreadFractionalEdgeColoringLP_const_inv_of_card_le triangleIncidence
      (by decide) card_triangleIncidence_le_two⟩

/-- Non-vacuity of `FractionalEdgeColoring.IsFractionalEdgeColoringLP` on the triangle
incidence system with $k = 2$ colors. -/
theorem exists_isFractionalEdgeColoringLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, IsFractionalEdgeColoringLP triangleIncidence 2 x := by
  obtain ⟨x, hx⟩ := exists_isSpreadFractionalEdgeColoringLP_triangle
  exact ⟨x, hx.1⟩

/-- Non-vacuity of `FractionalEdgeColoring.IsFractionalMatchingLP` on the triangle incidence
system. -/
theorem exists_isFractionalMatchingLP_triangle :
    ∃ x : Fin 3 → ℝ, IsFractionalMatchingLP triangleIncidence x := by
  obtain ⟨x, hx⟩ := exists_isSpreadFractionalEdgeColoringLP_triangle
  exact ⟨fun e ↦ x e 0, hx.1.isFractionalMatchingLP_color 0⟩

/-- Non-tautology of `FractionalEdgeColoring.IsFractionalMatchingLP` on the triangle incidence
system. -/
theorem exists_not_isFractionalMatchingLP_triangle :
    ∃ x : Fin 3 → ℝ, ¬ IsFractionalMatchingLP triangleIncidence x := by
  refine ⟨fun _ ↦ -1, fun h ↦ not_lt_of_ge (h.nonneg 0) (neg_lt_zero.mpr zero_lt_one)⟩

/-- Non-vacuity of `FractionalEdgeColoring.IsSpreadFractionalMatchingLP` on the triangle
incidence system. -/
theorem exists_isSpreadFractionalMatchingLP_triangle :
    ∃ x : Fin 3 → ℝ, IsSpreadFractionalMatchingLP triangleIncidence x (1 / 2) := by
  obtain ⟨x, hx⟩ := exists_isSpreadFractionalEdgeColoringLP_triangle
  exact ⟨fun e ↦ x e 0, hx.isSpreadMatching_color 0⟩

/-- Non-tautology of `FractionalEdgeColoring.IsSpreadFractionalMatchingLP` on the triangle
incidence system. -/
theorem exists_not_isSpreadFractionalMatchingLP_triangle :
    ∃ x : Fin 3 → ℝ, ¬ IsSpreadFractionalMatchingLP triangleIncidence x (1 / 2) := by
  obtain ⟨x, hx⟩ := exists_not_isFractionalMatchingLP_triangle
  exact ⟨x, fun h ↦ hx h.isFractionalMatchingLP⟩

/-- Non-vacuity of `FractionalEdgeColoring.IsFractionalMatchingPalette` on the triangle
incidence system. -/
theorem exists_isFractionalMatchingPalette_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, IsFractionalMatchingPalette triangleIncidence 2 x := by
  obtain ⟨x, hx⟩ := exists_isSpreadFractionalEdgeColoringLP_triangle
  exact ⟨x, hx.1.isFractionalMatchingPalette⟩

/-- Non-tautology of `FractionalEdgeColoring.IsFractionalMatchingPalette` on the triangle
incidence system. -/
theorem exists_not_isFractionalMatchingPalette_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, ¬ IsFractionalMatchingPalette triangleIncidence 2 x := by
  refine ⟨fun _ _ ↦ -1, fun h ↦ not_lt_of_ge ((h 0).nonneg 0) (neg_lt_zero.mpr zero_lt_one)⟩

/-- Non-tautology of `FractionalEdgeColoring.IsFractionalEdgeColoringLP` on the triangle
incidence system. -/
theorem exists_not_isFractionalEdgeColoringLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, ¬ IsFractionalEdgeColoringLP triangleIncidence 2 x := by
  refine ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hsum := h.sum_colors_eq_one 0
  simp at hsum

/-- Non-vacuity of `FractionalEdgeColoring.IsFractionalEdgeCoverLP` on the triangle incidence
system. -/
theorem exists_isFractionalEdgeCoverLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, IsFractionalEdgeCoverLP triangleIncidence 2 x := by
  obtain ⟨x, hx⟩ := exists_isSpreadFractionalEdgeColoringLP_triangle
  exact ⟨x, hx.1.isFractionalEdgeCoverLP⟩

/-- Non-tautology of `FractionalEdgeColoring.IsFractionalEdgeCoverLP` on the triangle incidence
system. -/
theorem exists_not_isFractionalEdgeCoverLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ, ¬ IsFractionalEdgeCoverLP triangleIncidence 2 x := by
  refine ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hsum := h.one_le_sum_colors 0
  simp only [Finset.sum_const_zero] at hsum
  exact not_lt_of_ge hsum zero_lt_one

/-- Non-tautology of `FractionalEdgeColoring.IsSpreadFractionalEdgeColoringLP` on the triangle
incidence system. -/
theorem exists_not_isSpreadFractionalEdgeColoringLP_triangle :
    ∃ x : Fin 3 → Fin 2 → ℝ,
      ¬ IsSpreadFractionalEdgeColoringLP triangleIncidence 2 x (1 / 2) := by
  obtain ⟨x, hx⟩ := exists_not_isFractionalEdgeColoringLP_triangle
  exact ⟨x, fun h ↦ hx h.1⟩

/-- Non-vacuity of `FractionalEdgeColoring.IsProperIntegralEdgeColoring` on the triangle
incidence system with $k = 3$ colors. -/
theorem exists_isProperIntegralEdgeColoring_triangle :
    ∃ col : Fin 3 → Fin 3, IsProperIntegralEdgeColoring triangleIncidence col :=
  ⟨id, fun _ _ _ _ _ h ↦ h⟩

/-- Non-tautology of `FractionalEdgeColoring.IsProperIntegralEdgeColoring` on the triangle
incidence system with $k = 3$ colors. -/
theorem exists_not_isProperIntegralEdgeColoring_triangle :
    ∃ col : Fin 3 → Fin 3, ¬ IsProperIntegralEdgeColoring triangleIncidence col := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h01 : (0 : Fin 3) = 1 := h 0 0 (by decide) 1 (by decide) rfl
  revert h01
  decide

/-- The triangle incidence system admits no proper integral $2$-edge-coloring
($\chi'(K_3) = 3 > 2$). -/
theorem not_exists_isProperIntegralEdgeColoring_triangle_two :
    ¬ ∃ col : Fin 3 → Fin 2, IsProperIntegralEdgeColoring triangleIncidence col := by
  rintro ⟨col, hcol⟩
  have h01 : col 0 = col 1 → (0 : Fin 3) = 1 := hcol 0 0 (by decide) 1 (by decide)
  have h12 : col 1 = col 2 → (1 : Fin 3) = 2 := hcol 1 1 (by decide) 2 (by decide)
  have h20 : col 2 = col 0 → (2 : Fin 3) = 0 := hcol 2 2 (by decide) 0 (by decide)
  generalize col 0 = c0 at h01 h20
  generalize col 1 = c1 at h01 h12
  generalize col 2 = c2 at h12 h20
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

/-- Strict separation between fractional and integral $2$-edge-colorability on the triangle
incidence system ($\chi'_f(K_3) = 2 < 3 = \chi'(K_3)$): there exists a valid fractional
$2$-edge-coloring on `FractionalEdgeColoring.triangleIncidence`, whereas no proper integral
$2$-edge-coloring exists. -/
theorem triangle_fractional_integral_chromatic_gap :
    (∃ x : Fin 3 → Fin 2 → ℝ, IsFractionalEdgeColoringLP triangleIncidence 2 x) ∧
      ¬ ∃ col : Fin 3 → Fin 2, IsProperIntegralEdgeColoring triangleIncidence col :=
  ⟨exists_isFractionalEdgeColoringLP_triangle,
    not_exists_isProperIntegralEdgeColoring_triangle_two⟩

end FractionalEdgeColoring

end FractionalEdgeColoringPolytopes

section SimpleGraphFractionalEdgeColoring

open Finset FractionalEdgeColoring

namespace SimpleGraph

variable {V α : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- For a finite simple graph $G$ on $V$ and $\Delta \ge 1$ with $\deg_G(v) \le \Delta$ for every
$v \in V$, the uniform constant assignment $x_{e, c} = 1 / \Delta$ on $\mathrm{Sym2}\,V$ across
$k = \Delta$ colors is a $(1 / \Delta)$-spread fractional $\Delta$-edge-coloring with respect to
`SimpleGraph.incidenceFinset`. -/
theorem isSpreadFractionalEdgeColoringLP_incidenceFinset_const_inv
    {Delta : ℕ} (hDelta : 1 ≤ Delta) (hdeg : ∀ v : V, G.degree v ≤ Delta) :
    IsSpreadFractionalEdgeColoringLP (fun v ↦ G.incidenceFinset v) Delta
      (fun _ _ ↦ 1 / (Delta : ℝ)) (1 / (Delta : ℝ)) :=
  isSpreadFractionalEdgeColoringLP_const_inv_of_card_le (fun v ↦ G.incidenceFinset v) hDelta
    fun v ↦ (G.card_incidenceFinset_eq_degree v).le.trans (hdeg v)

variable (G) in
/-- For a finite simple graph $G$ on $V$ and $\Delta \ge 1$ with $\deg_G(v) \le \Delta$ for every
$v \in V$, the uniform constant assignment $x_{e, c} = 1 / \Delta$ on $\mathrm{Sym2}\,V$ across
$k = \Delta$ colors is a fractional $\Delta$-edge-coloring with respect to
`SimpleGraph.incidenceFinset`. -/
theorem isFractionalEdgeColoringLP_incidenceFinset_const_inv
    {Delta : ℕ} (hDelta : 1 ≤ Delta) (hdeg : ∀ v : V, G.degree v ≤ Delta) :
    IsFractionalEdgeColoringLP (fun v ↦ G.incidenceFinset v) Delta
      (fun _ _ ↦ 1 / (Delta : ℝ)) :=
  (G.isSpreadFractionalEdgeColoringLP_incidenceFinset_const_inv hDelta hdeg).1

variable (G) in
/-- For a finite simple graph $G$ on $V$ with $1 \le \Delta(G)$, the uniform constant assignment
$x_{e, c} = 1 / \Delta(G)$ on $\mathrm{Sym2}\,V$ across $k = \Delta(G)$ colors is a
$(1 / \Delta(G))$-spread fractional $\Delta(G)$-edge-coloring with respect to
`SimpleGraph.incidenceFinset`. -/
theorem isSpreadFractionalEdgeColoringLP_incidenceFinset_maxDegree (hmax : 1 ≤ G.maxDegree) :
    IsSpreadFractionalEdgeColoringLP (fun v ↦ G.incidenceFinset v) G.maxDegree
      (fun _ _ ↦ 1 / (G.maxDegree : ℝ)) (1 / (G.maxDegree : ℝ)) :=
  G.isSpreadFractionalEdgeColoringLP_incidenceFinset_const_inv hmax G.degree_le_maxDegree

variable (G) in
/-- For a finite simple graph $G$ on $V$ with $1 \le \Delta(G)$, the uniform constant assignment
$x_{e, c} = 1 / \Delta(G)$ on $\mathrm{Sym2}\,V$ across $k = \Delta(G)$ colors is a fractional
$\Delta(G)$-edge-coloring with respect to `SimpleGraph.incidenceFinset`. -/
theorem isFractionalEdgeColoringLP_incidenceFinset_maxDegree (hmax : 1 ≤ G.maxDegree) :
    IsFractionalEdgeColoringLP (fun v ↦ G.incidenceFinset v) G.maxDegree
      (fun _ _ ↦ 1 / (G.maxDegree : ℝ)) :=
  (G.isSpreadFractionalEdgeColoringLP_incidenceFinset_maxDegree hmax).1

variable (G) in
/-- An edge labeling $\mathrm{col} : \mathrm{Sym2}\,V \to \alpha$ is a proper integral edge
coloring with respect to `SimpleGraph.incidenceFinset` on a finite simple graph $G$ if and only if
its restriction to $G.\mathrm{edgeSet}$ assigns distinct colors to adjacent vertices in the line
graph $G.\mathrm{lineGraph}$. -/
theorem isProperIntegralEdgeColoring_incidenceFinset_iff (col : Sym2 V → α) :
    IsProperIntegralEdgeColoring (fun v ↦ G.incidenceFinset v) col ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → col e₁ ≠ col e₂ := by
  refine ⟨fun h e₁ e₂ hadj heq ↦ ?_, fun h v e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rw [G.lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
    exact hne (Subtype.ext (h v e₁ (G.mem_incidenceFinset.mpr ⟨e₁.2, hv₁⟩)
      e₂ (G.mem_incidenceFinset.mpr ⟨e₂.2, hv₂⟩) heq))
  · by_contra hne
    rw [G.mem_incidenceFinset] at he₁ he₂
    have hadj : G.lineGraph.Adj ⟨e₁, he₁.1⟩ ⟨e₂, he₂.1⟩ := by
      rw [G.lineGraph_adj_iff_exists]
      exact ⟨Subtype.coe_ne_coe.mp hne, v, he₁.2, he₂.2⟩
    exact h hadj heq

variable (G) in
/-- An edge labeling $\mathrm{col} : G.\mathrm{edgeSet} \to \alpha$ is a proper integral edge
coloring on $G.\mathrm{edgeSet}$ with respect to the subtype incidence finsets of $G$ if and only
if it assigns distinct colors to adjacent vertices in $G.\mathrm{lineGraph}$. -/
theorem isProperIntegralEdgeColoring_subtype_incidenceFinset_iff (col : G.edgeSet → α) :
    IsProperIntegralEdgeColoring
      (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) col ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → col e₁ ≠ col e₂ := by
  refine ⟨fun h e₁ e₂ hadj heq ↦ ?_, fun h v e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rw [G.lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := hadj
    exact hne (h v e₁ (mem_subtype.mpr (G.mem_incidenceFinset.mpr ⟨e₁.2, hv₁⟩))
      e₂ (mem_subtype.mpr (G.mem_incidenceFinset.mpr ⟨e₂.2, hv₂⟩)) heq)
  · by_contra hne
    rw [mem_subtype, G.mem_incidenceFinset] at he₁ he₂
    have hadj : G.lineGraph.Adj e₁ e₂ := by
      rw [G.lineGraph_adj_iff_exists]
      exact ⟨hne, v, he₁.2, he₂.2⟩
    exact h hadj heq

/-- Every proper vertex coloring $C : G.\mathrm{lineGraph}.\mathrm{Coloring}\,\alpha$ of the line
graph of $G$ is a proper integral edge coloring on $G.\mathrm{edgeSet}$. -/
theorem Coloring.isProperIntegralEdgeColoring_lineGraph (C : G.lineGraph.Coloring α) :
    IsProperIntegralEdgeColoring (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) C :=
  (G.isProperIntegralEdgeColoring_subtype_incidenceFinset_iff C).mpr fun _ _ hadj ↦ C.valid hadj

variable (G) in
/-- Any proper integral edge coloring $\mathrm{col} : G.\mathrm{edgeSet} \to \alpha$ on the
subtype incidence finsets of $G$ induces a canonical proper vertex coloring of the line graph
$G.\mathrm{lineGraph}$. -/
def lineGraphColoringOfProper (col : G.edgeSet → α)
    (hcol : IsProperIntegralEdgeColoring
      (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) col) :
    G.lineGraph.Coloring α :=
  Coloring.mk col fun hadj ↦
    (G.isProperIntegralEdgeColoring_subtype_incidenceFinset_iff col).mp hcol hadj

variable (G) in
/-- Pointwise evaluation of `SimpleGraph.lineGraphColoringOfProper`. -/
@[simp, grind =]
lemma lineGraphColoringOfProper_apply (col : G.edgeSet → α)
    (hcol : IsProperIntegralEdgeColoring
      (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) col) (e : G.edgeSet) :
    G.lineGraphColoringOfProper col hcol e = col e := rfl

variable (G) in
/-- Definitional equality for `SimpleGraph.lineGraphColoringOfProper`. -/
lemma lineGraphColoringOfProper_def (col : G.edgeSet → α)
    (hcol : IsProperIntegralEdgeColoring
      (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) col) :
    G.lineGraphColoringOfProper col hcol =
      Coloring.mk col fun hadj ↦
        (G.isProperIntegralEdgeColoring_subtype_incidenceFinset_iff col).mp hcol hadj := rfl

/-- Every proper $k$-coloring $C : G.\mathrm{lineGraph}.\mathrm{Coloring}\,(\mathrm{Fin}\,k)$ of
the line graph of $G$ induces a fractional $k$-edge-coloring on $G.\mathrm{edgeSet}$ via
`FractionalEdgeColoring.indicatorColorWeight`. -/
theorem Coloring.isFractionalEdgeColoringLP_indicatorColorWeight
    {k : ℕ} (C : G.lineGraph.Coloring (Fin k)) :
    IsFractionalEdgeColoringLP (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) k
      (indicatorColorWeight C) :=
  isFractionalEdgeColoringLP_indicatorColorWeight_of_isProper
    C.isProperIntegralEdgeColoring_lineGraph

/-- Every proper $k$-coloring $C : G.\mathrm{lineGraph}.\mathrm{Coloring}\,(\mathrm{Fin}\,k)$ of
the line graph of $G$ induces a $1$-spread fractional $k$-edge-coloring on $G.\mathrm{edgeSet}$
via `FractionalEdgeColoring.indicatorColorWeight`. -/
theorem Coloring.isSpreadFractionalEdgeColoringLP_indicatorColorWeight
    {k : ℕ} (C : G.lineGraph.Coloring (Fin k)) :
    IsSpreadFractionalEdgeColoringLP (fun v ↦ (G.incidenceFinset v).subtype (· ∈ G.edgeSet)) k
      (indicatorColorWeight C) 1 :=
  isSpreadFractionalEdgeColoringLP_indicator_of_isProper
    C.isProperIntegralEdgeColoring_lineGraph

end SimpleGraph

end SimpleGraphFractionalEdgeColoring
