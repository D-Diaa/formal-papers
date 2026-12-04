/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Gated Subsets, Geodetic Tuples, and Metric Convexity

This module develops the metric-geometric theory of gated subsets, gate projections, geodetic
tuples, and metric convexity in (pseudo)metric spaces (Dress--Scharlau 1987; van de Vel 1993).
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Gates and gated subsets**: `Metric.IsGate`, `Metric.IsGated`, and the canonical gate map
   `Metric.gate`, with uniqueness, idempotency, closedness, $1$-Lipschitz continuity, isometry
   invariance, subspace characterization, and transitivity.
2. **Geodetic tuples and metric convexity**: `Metric.IsGeodeticTriple`, `Metric.polygonalLength`,
   `Metric.IsGeodeticTuple`, `Metric.IsMetricConvex`, metric convexity of gated subsets, and gate
   stability under nonempty binary intersections of gated subsets.
3. **Concrete witnesses on $\mathbb{R}$**: every nonempty closed interval $[a, b] \subseteq
   \mathbb{R}$ is gated (`Metric.isGated_Icc_real`), whereas $\{0, 2\} \subseteq \mathbb{R}$ is not
   gated (`Metric.not_isGated_pair_real`).

## Main definitions

* `Metric.IsGate`: gate predicate `g ∈ A ∧ ∀ a ∈ A, dist b a = dist b g + dist g a`.
* `Metric.IsGated`: gated subset predicate (`A.Nonempty ∧ ∀ b, ∃ g, IsGate A b g`).
* `Metric.gate`: canonical gate projection onto a gated subset.
* `Metric.IsGeodeticTriple`, `Metric.polygonalLength`, `Metric.IsGeodeticTuple`: geodetic triples,
  polygonal chain lengths, and geodetic tuples.
* `Metric.IsMetricConvex`: metric convexity predicate via geodetic triples.

## Main results

* `Metric.IsGate.dist_le`, `Metric.IsGate.unique`, `Metric.gate_of_mem`, `Metric.gate_idempotent`,
  `Metric.dist_gate_lt_of_ne`: distance minimization, uniqueness, and idempotency of gates.
* `Metric.dist_gate_gate_le`, `Metric.lipschitzWith_gate`: $1$-Lipschitz continuity of the gate
  projection.
* `Metric.IsGated.isClosed`, `Metric.IsGated.image_isometryEquiv`,
  `Metric.gate_image_isometryEquiv`, `Metric.IsGated.of_subset`, `Metric.IsGated.trans`: topological
  closedness, isometry invariance, subspace restriction, and transitivity of gatedness.
* `Metric.dist_head_getLastD_le_polygonalLength`, `Metric.IsGeodeticTuple.tail`,
  `Metric.IsGated.isMetricConvex`, `Metric.IsGated.gate_mem_inter`: polygonal length bounds,
  metric convexity of gated subsets, and intersection gate stability.
* `Metric.isGated_Icc_real`, `Metric.not_isGated_pair_real`: positive and negative gatedness
  witnesses on `ℝ`.

## References

* A. W. M. Dress and R. Scharlau, *Gated sets in metric spaces*, Aequationes Mathematicae **34**
  (1987), 112--120, doi:10.1007/bf01840131.
* M. L. J. van de Vel, *Theory of Convex Structures*, North-Holland Mathematical Library, vol. 50,
  Elsevier, Amsterdam, 1993, doi:10.1016/s0924-6509(09)x7015-7.

## Tags

gated set, gate projection, geodetic triple, geodetic tuple, metric convexity
-/

public section

open Set

namespace Metric

/-! ### Gates and Gated Subsets -/

section PseudoMetricGated

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A point $g \in X$ is a *gate* for $b \in X$ in $A \subseteq X$ if $g \in A$ and
$d(b, a) = d(b, g) + d(g, a)$ for all $a \in A$. -/
@[expose] def IsGate (A : Set X) (b g : X) : Prop :=
  g ∈ A ∧ ∀ a ∈ A, dist b a = dist b g + dist g a

/-- Definitional equality unfolding `Metric.IsGate`. -/
lemma isGate_def (A : Set X) (b g : X) :
    IsGate A b g = (g ∈ A ∧ ∀ a ∈ A, dist b a = dist b g + dist g a) := rfl

/-- Characterization of `Metric.IsGate A b g`. -/
@[simp, grind =] lemma isGate_iff {A : Set X} {b g : X} :
    IsGate A b g ↔ g ∈ A ∧ ∀ a ∈ A, dist b a = dist b g + dist g a := Iff.rfl

/-- A gate for `b` in `A` belongs to `A`. -/
lemma IsGate.mem {A : Set X} {b g : X} (hg : IsGate A b g) : g ∈ A := hg.1

/-- Gate distance additivity: `dist b a = dist b g + dist g a` for all `a ∈ A`. -/
lemma IsGate.dist_eq {A : Set X} {b g a : X} (hg : IsGate A b g) (ha : a ∈ A) :
    dist b a = dist b g + dist g a := hg.2 a ha

/-- A gate minimizes distance to $A$: $d(b, g) \le d(b, a)$ for all $a \in A$. -/
lemma IsGate.dist_le {A : Set X} {b g a : X} (hg : IsGate A b g) (ha : a ∈ A) :
    dist b g ≤ dist b a := by
  linarith [hg.dist_eq ha, dist_nonneg (x := g) (y := a)]

/-- Any two gates for the same point $b$ in $A$ have distance $0$. -/
lemma IsGate.dist_eq_zero_of_isGate {A : Set X} {b g₁ g₂ : X}
    (hg₁ : IsGate A b g₁) (hg₂ : IsGate A b g₂) : dist g₁ g₂ = 0 := by
  have h1 := hg₁.dist_eq hg₂.mem
  have h2 := hg₂.dist_eq hg₁.mem
  rw [dist_comm g₂ g₁] at h2
  linarith [dist_nonneg (x := g₁) (y := g₂)]

/-- A point of $A$ at distance $0$ from a gate for $b$ in $A$ is also a gate for $b$ in $A$. -/
lemma IsGate.of_dist_eq_zero {A : Set X} {b g₁ g₂ : X}
    (hg₁ : IsGate A b g₁) (hg₂ : g₂ ∈ A) (hd : dist g₁ g₂ = 0) : IsGate A b g₂ := by
  refine ⟨hg₂, fun a ha ↦ ?_⟩
  have hb : dist b g₂ = dist b g₁ := by
    have h1 := dist_triangle b g₁ g₂
    have h2 := dist_triangle b g₂ g₁
    rw [dist_comm g₂ g₁, hd, add_zero] at h2
    linarith
  have ha' : dist g₂ a = dist g₁ a := by
    have h1 := dist_triangle g₂ g₁ a
    have h2 := dist_triangle g₁ g₂ a
    rw [dist_comm g₂ g₁, hd, zero_add] at h1
    rw [hd, zero_add] at h2
    linarith
  rw [hb, ha']
  exact hg₁.dist_eq ha

/-- Every point $b \in A$ is a gate for itself in $A$. -/
lemma isGate_self_of_mem {A : Set X} {b : X} (hb : b ∈ A) : IsGate A b b :=
  ⟨hb, fun _ _ ↦ by simp only [dist_self, zero_add]⟩

/-- A gate $g$ for $b \in A$ in $A$ satisfies $d(b, g) = 0$. -/
lemma IsGate.dist_eq_zero_of_mem {A : Set X} {b g : X}
    (hg : IsGate A b g) (hb : b ∈ A) : dist b g = 0 := by
  have h := hg.dist_eq hb
  rw [dist_self, dist_comm g b] at h
  linarith [dist_nonneg (x := b) (y := g)]

/-- Gates are preserved under isometric equivalences. -/
lemma IsGate.map_isometryEquiv {A : Set X} {b g : X} (hg : IsGate A b g) (e : X ≃ᵢ Y) :
    IsGate (e '' A) (e b) (e g) := by
  refine ⟨⟨g, hg.mem, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  simpa only [e.dist_eq] using hg.dist_eq ha

/-- Isometric equivalences preserve and reflect the gate property. -/
lemma isGate_image_isometryEquiv_iff {A : Set X} {b g : X} (e : X ≃ᵢ Y) :
    IsGate (e '' A) (e b) (e g) ↔ IsGate A b g := by
  refine ⟨fun h ↦ ⟨e.injective.mem_set_image.mp h.mem, fun a ha ↦ ?_⟩,
    fun h ↦ h.map_isometryEquiv e⟩
  simpa only [e.dist_eq] using h.dist_eq ⟨a, ha, rfl⟩

/-- Subspace characterization of `Metric.IsGate` for $A \subseteq B$. -/
lemma isGate_subtype_iff {A B : Set X} (hAB : A ⊆ B) {b g : B} :
    IsGate ((Subtype.val : B → X) ⁻¹' A) b g ↔ IsGate A b.1 g.1 :=
  ⟨fun h ↦ ⟨h.mem, fun a ha ↦ h.dist_eq (a := ⟨a, hAB ha⟩) ha⟩,
    fun h ↦ ⟨h.mem, fun _ ha ↦ h.dist_eq ha⟩⟩

/-- A subset $A \subseteq X$ is *gated* if it is nonempty and every $b \in X$ admits a gate
in $A$. -/
@[expose] def IsGated (A : Set X) : Prop :=
  A.Nonempty ∧ ∀ b : X, ∃ g : X, IsGate A b g

/-- Definitional equality unfolding `Metric.IsGated`. -/
lemma isGated_def (A : Set X) :
    IsGated A = (A.Nonempty ∧ ∀ b : X, ∃ g : X, IsGate A b g) := rfl

/-- Characterization of `Metric.IsGated A`. -/
@[simp, grind =] lemma isGated_iff {A : Set X} :
    IsGated A ↔ A.Nonempty ∧ ∀ b : X, ∃ g : X, IsGate A b g := Iff.rfl

/-- A subset $A \subseteq X$ is gated if and only if it is nonempty and every point outside $A$
admits a gate in $A$. -/
lemma isGated_iff_nonempty_and_compl {A : Set X} :
    IsGated A ↔ A.Nonempty ∧ ∀ b ∉ A, ∃ g : X, IsGate A b g := by
  refine ⟨fun h ↦ ⟨h.1, fun b _ ↦ h.2 b⟩, fun ⟨hne, hcompl⟩ ↦ ⟨hne, fun b ↦ ?_⟩⟩
  by_cases hb : b ∈ A
  · exact ⟨b, isGate_self_of_mem hb⟩
  · exact hcompl b hb

/-- Every gated subset is nonempty. -/
lemma IsGated.nonempty {A : Set X} (hA : IsGated A) : A.Nonempty := hA.1

/-- The empty set is not gated. -/
lemma not_isGated_empty : ¬ IsGated (∅ : Set X) := fun h ↦ h.nonempty.ne_empty rfl

/-- Every singleton subset is gated. -/
lemma isGated_singleton (a : X) : IsGated ({a} : Set X) :=
  ⟨singleton_nonempty a, fun _ ↦ ⟨a, mem_singleton a, fun _ hx ↦ by
    simp only [mem_singleton_iff.mp hx, dist_self, add_zero]⟩⟩

/-- In any nonempty pseudometric space, `Set.univ` is gated. -/
lemma isGated_univ [Nonempty X] : IsGated (Set.univ : Set X) :=
  ⟨univ_nonempty, fun b ↦ ⟨b, isGate_self_of_mem (mem_univ b)⟩⟩

/-- Canonical choice of gate for $b \in X$ in a gated subset $A \subseteq X$. In a `MetricSpace`,
this point is uniquely determined by `Metric.IsGate.unique`. -/
noncomputable def gate (A : Set X) (hA : IsGated A) (b : X) : X :=
  Classical.choose ((isGated_iff.mp hA).2 b)

/-- Explicit definition of `Metric.gate`. -/
lemma gate_def (A : Set X) (hA : IsGated A) (b : X) :
    gate A hA b = Classical.choose ((isGated_iff.mp hA).2 b) := by rfl

/-- `Metric.gate A hA b` is a gate for $b$ in $A$. -/
lemma isGate_gate (A : Set X) (hA : IsGated A) (b : X) : IsGate A b (gate A hA b) :=
  Classical.choose_spec ((isGated_iff.mp hA).2 b)

/-- `Metric.gate A hA b` belongs to $A$. -/
lemma gate_mem (A : Set X) (hA : IsGated A) (b : X) : gate A hA b ∈ A :=
  (isGate_gate A hA b).mem

/-- Distance decomposition through `Metric.gate`: for every $a \in A$,
$d(b, a) = d(b, g_A(b)) + d(g_A(b), a)$. -/
lemma dist_eq_dist_gate_add (A : Set X) (hA : IsGated A) (b : X) {a : X} (ha : a ∈ A) :
    dist b a = dist b (gate A hA b) + dist (gate A hA b) a :=
  (isGate_gate A hA b).dist_eq ha

/-- Distance minimization by `Metric.gate`: $d(b, g_A(b)) \le d(b, a)$ for all $a \in A$. -/
lemma dist_gate_le (A : Set X) (hA : IsGated A) (b : X) {a : X} (ha : a ∈ A) :
    dist b (gate A hA b) ≤ dist b a :=
  (isGate_gate A hA b).dist_le ha

/-- The gate map onto any gated subset is $1$-Lipschitz:
$d(g_A(b_1), g_A(b_2)) \le d(b_1, b_2)$ (Dress--Scharlau). -/
theorem dist_gate_gate_le (A : Set X) (hA : IsGated A) (b₁ b₂ : X) :
    dist (gate A hA b₁) (gate A hA b₂) ≤ dist b₁ b₂ := by
  have h1 := dist_eq_dist_gate_add A hA b₁ (gate_mem A hA b₂)
  have h2 := dist_eq_dist_gate_add A hA b₂ (gate_mem A hA b₁)
  have ht1 := dist_triangle b₁ b₂ (gate A hA b₂)
  have ht2 := dist_triangle b₂ b₁ (gate A hA b₁)
  rw [dist_comm b₂ b₁] at ht2
  rw [dist_comm (gate A hA b₂) (gate A hA b₁)] at h2
  linarith

/-- The gate map `Metric.gate A hA` is $1$-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_gate (A : Set X) (hA : IsGated A) : LipschitzWith 1 (gate A hA) :=
  fun b₁ b₂ ↦ by
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (dist_gate_gate_le A hA b₁ b₂)

/-- Images of gated subsets under isometric equivalences are gated. -/
lemma IsGated.image_isometryEquiv {A : Set X} (hA : IsGated A) (e : X ≃ᵢ Y) :
    IsGated (e '' A) := by
  refine ⟨hA.nonempty.image e, fun y ↦ ?_⟩
  obtain ⟨g, hg⟩ := hA.2 (e.symm y)
  exact ⟨e g, by simpa only [e.apply_symm_apply] using hg.map_isometryEquiv e⟩

/-- Preimages of gated subsets under isometric equivalences are gated. -/
lemma IsGated.preimage_isometryEquiv {B : Set Y} (hB : IsGated B) (e : X ≃ᵢ Y) :
    IsGated (e ⁻¹' B) := by
  rw [← e.image_symm]
  exact hB.image_isometryEquiv e.symm

/-- Isometric equivalences preserve and reflect gatedness. -/
lemma isGated_image_isometryEquiv_iff {A : Set X} (e : X ≃ᵢ Y) :
    IsGated (e '' A) ↔ IsGated A :=
  ⟨fun h ↦ by
      have := h.image_isometryEquiv e.symm
      rwa [← image_comp, show (e.symm ∘ e) = id from funext e.symm_apply_apply, image_id] at this,
    fun h ↦ h.image_isometryEquiv e⟩

/-- Subspace characterization of gatedness for $A \subseteq B$. -/
lemma isGated_subtype_iff {A B : Set X} (hAB : A ⊆ B) :
    IsGated ((Subtype.val : B → X) ⁻¹' A) ↔ A.Nonempty ∧ ∀ b ∈ B, ∃ g : X, IsGate A b g := by
  refine ⟨fun ⟨⟨⟨a, _⟩, haA⟩, hg⟩ ↦ ⟨⟨a, haA⟩, fun b hb ↦ ?_⟩,
    fun ⟨⟨a, haA⟩, hg⟩ ↦ ⟨⟨⟨a, hAB haA⟩, haA⟩, fun ⟨b, hb⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hgb⟩ := hg ⟨b, hb⟩
    exact ⟨g.1, (isGate_subtype_iff hAB).mp hgb⟩
  · obtain ⟨g, hgb⟩ := hg b hb
    exact ⟨⟨g, hAB hgb.mem⟩, (isGate_subtype_iff hAB).mpr hgb⟩

/-- If $A \subseteq B$ and $A$ is gated in $X$, then $A$ is gated in the subspace $B$. -/
lemma IsGated.of_subset {A B : Set X} (hAB : A ⊆ B) (hA : IsGated A) :
    IsGated ((Subtype.val : B → X) ⁻¹' A) :=
  (isGated_subtype_iff hAB).mpr ⟨hA.nonempty, fun b _ ↦ hA.2 b⟩

/-- Transitivity of gatedness: if $A \subseteq B$, $A$ is gated in $B$, and $B$ is gated in $X$,
then $A$ is gated in $X$. -/
theorem IsGated.trans {A B : Set X} (hAB : A ⊆ B)
    (hA : IsGated ((Subtype.val : B → X) ⁻¹' A)) (hB : IsGated B) : IsGated A := by
  obtain ⟨hne, hAb⟩ := (isGated_subtype_iff hAB).mp hA
  refine ⟨hne, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := hAb (gate B hB x) (gate_mem B hB x)
  refine ⟨a, ha.mem, fun c hc ↦ ?_⟩
  linarith [dist_eq_dist_gate_add B hB x (hAB hc), dist_eq_dist_gate_add B hB x (hAB ha.mem),
    ha.dist_eq hc]

end PseudoMetricGated

section MetricGated

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Uniqueness of gates in a metric space. -/
lemma IsGate.unique {A : Set X} {b g₁ g₂ : X}
    (hg₁ : IsGate A b g₁) (hg₂ : IsGate A b g₂) : g₁ = g₂ :=
  eq_of_dist_eq_zero (hg₁.dist_eq_zero_of_isGate hg₂)

/-- For $b \in A$, a point $g$ is a gate for $b$ in $A$ if and only if $g = b$. -/
lemma isGate_self_iff {A : Set X} {b g : X} (hb : b ∈ A) : IsGate A b g ↔ g = b :=
  ⟨fun hg ↦ hg.unique (isGate_self_of_mem hb), by rintro rfl; exact isGate_self_of_mem hb⟩

/-- Strict distance minimization by a gate: if $a \in A$ and $a \ne g$, then
$d(b, g) < d(b, a)$. -/
lemma IsGate.dist_lt_of_ne {A : Set X} {b g a : X}
    (hg : IsGate A b g) (ha : a ∈ A) (hne : a ≠ g) : dist b g < dist b a := by
  linarith [hg.dist_eq ha, dist_pos.mpr hne.symm]

/-- Any gate for $b$ in a gated subset $A$ equals `Metric.gate A hA b`. -/
lemma gate_eq_of_isGate {A : Set X} (hA : IsGated A) {b g : X} (hg : IsGate A b g) :
    gate A hA b = g := (isGate_gate A hA b).unique hg

/-- For $b \in A$, `Metric.gate A hA b = b`. -/
lemma gate_of_mem {A : Set X} (hA : IsGated A) {b : X} (hb : b ∈ A) : gate A hA b = b :=
  gate_eq_of_isGate hA (isGate_self_of_mem hb)

/-- The gate projection onto a gated subset is idempotent. -/
@[simp] lemma gate_idempotent (A : Set X) (hA : IsGated A) (b : X) :
    gate A hA (gate A hA b) = gate A hA b :=
  gate_of_mem hA (gate_mem A hA b)

/-- Strict distance minimization by `Metric.gate`: if $a \in A$ and $a \ne g_A(b)$, then
$d(b, g_A(b)) < d(b, a)$. -/
lemma dist_gate_lt_of_ne {A : Set X} (hA : IsGated A) {b a : X}
    (ha : a ∈ A) (hne : a ≠ gate A hA b) : dist b (gate A hA b) < dist b a :=
  (isGate_gate A hA b).dist_lt_of_ne ha hne

/-- Every gated subset of a metric space is closed. -/
theorem IsGated.isClosed {A : Set X} (hA : IsGated A) : IsClosed A := by
  rw [← closure_subset_iff_isClosed]
  intro b hb
  have hd : dist b (gate A hA b) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    obtain ⟨a, ha, hba⟩ := Metric.mem_closure_iff.mp hb ε hε
    linarith [dist_gate_le A hA b ha]
  exact eq_of_dist_eq_zero hd ▸ gate_mem A hA b

/-- Gate projection commutes with isometric equivalences. -/
lemma gate_image_isometryEquiv {A : Set X} (hA : IsGated A) (e : X ≃ᵢ Y) (b : X) :
    gate (e '' A) (hA.image_isometryEquiv e) (e b) = e (gate A hA b) :=
  gate_eq_of_isGate (hA.image_isometryEquiv e) ((isGate_gate A hA b).map_isometryEquiv e)

end MetricGated

/-! ### Geodetic Tuples and Metric Convexity -/

section GeodeticAndConvex

variable {X : Type*} [PseudoMetricSpace X]

/-- A triple $(x, y, z)$ in a pseudometric space is *geodetic* if
$d(x, z) = d(x, y) + d(y, z)$. -/
def IsGeodeticTriple (x y z : X) : Prop := dist x z = dist x y + dist y z

/-- Definitional equality unfolding `Metric.IsGeodeticTriple`. -/
lemma isGeodeticTriple_def (x y z : X) :
    IsGeodeticTriple x y z = (dist x z = dist x y + dist y z) := by rfl

/-- Characterization of `Metric.IsGeodeticTriple x y z`. -/
@[simp, grind =] lemma isGeodeticTriple_iff {x y z : X} :
    IsGeodeticTriple x y z ↔ dist x z = dist x y + dist y z := by rfl

/-- Symmetry of geodetic triples. -/
lemma IsGeodeticTriple.symm {x y z : X} (h : IsGeodeticTriple x y z) :
    IsGeodeticTriple z y x := by
  rw [isGeodeticTriple_iff, dist_comm z x, dist_comm z y, dist_comm y x, add_comm]
  exact h

/-- Any triple `(x, x, y)` is geodetic. -/
lemma isGeodeticTriple_self_left (x y : X) : IsGeodeticTriple x x y := by
  simp only [isGeodeticTriple_iff, dist_self, zero_add]

/-- Any triple `(x, y, y)` is geodetic. -/
lemma isGeodeticTriple_self_right (x y : X) : IsGeodeticTriple x y y := by
  simp only [isGeodeticTriple_iff, dist_self, add_zero]

/-- If `g` is a gate for `b` in `A` and `a ∈ A`, then `(b, g, a)` is geodetic. -/
lemma IsGate.isGeodeticTriple {A : Set X} {b g a : X}
    (hg : IsGate A b g) (ha : a ∈ A) : IsGeodeticTriple b g a := hg.dist_eq ha

/-- Polygonal chain length $\sum_{i=0}^{n-1} d(x_i, x_{i+1})$ of a finite list of points. -/
def polygonalLength : List X → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => dist x y + polygonalLength (y :: xs)

/-- The polygonal chain length of the empty list is `0`. -/
@[simp] lemma polygonalLength_nil : polygonalLength ([] : List X) = 0 := by rfl

/-- The polygonal chain length of a singleton list is `0`. -/
@[simp] lemma polygonalLength_singleton (x : X) : polygonalLength [x] = 0 := by rfl

/-- Recursive equation for `Metric.polygonalLength` on lists of length at least `2`. -/
@[simp] lemma polygonalLength_cons_cons (x y : X) (xs : List X) :
    polygonalLength (x :: y :: xs) = dist x y + polygonalLength (y :: xs) := by rfl

/-- The polygonal chain length of any list is nonnegative. -/
lemma polygonalLength_nonneg : ∀ l : List X, 0 ≤ polygonalLength l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: xs => add_nonneg dist_nonneg (polygonalLength_nonneg (y :: xs))

/-- The endpoint distance of a nonempty list is bounded above by its polygonal chain length. -/
lemma dist_head_getLastD_le_polygonalLength (x : X) :
    ∀ xs : List X, dist x (xs.getLastD x) ≤ polygonalLength (x :: xs)
  | [] => by simp only [List.getLastD_nil, dist_self, polygonalLength_singleton, le_refl]
  | y :: xs => by
    rw [List.getLastD_cons, polygonalLength_cons_cons]
    linarith [dist_triangle x y (xs.getLastD y), dist_head_getLastD_le_polygonalLength y xs]

/-- A finite list $[x_0, \dots, x_n]$ is a *geodetic tuple* if its endpoint distance equals its
polygonal chain length $\sum_{i=0}^{n-1} d(x_i, x_{i+1})$ (vacuously true for `[]`). -/
def IsGeodeticTuple : List X → Prop
  | [] => True
  | x :: xs => dist x (xs.getLastD x) = polygonalLength (x :: xs)

/-- Definitional equality unfolding `Metric.IsGeodeticTuple` on nonempty lists. -/
lemma isGeodeticTuple_cons_def (x : X) (xs : List X) :
    IsGeodeticTuple (x :: xs) = (dist x (xs.getLastD x) = polygonalLength (x :: xs)) := by rfl

/-- The empty list is a geodetic tuple. -/
@[simp] lemma isGeodeticTuple_nil : IsGeodeticTuple ([] : List X) := by trivial

/-- Every singleton list is a geodetic tuple. -/
@[simp] lemma isGeodeticTuple_singleton (x : X) : IsGeodeticTuple [x] := by
  simp [IsGeodeticTuple]

/-- Every two-element list is a geodetic tuple. -/
@[simp] lemma isGeodeticTuple_pair (x y : X) : IsGeodeticTuple [x, y] := by
  simp [IsGeodeticTuple]

/-- A three-element list `[x, y, z]` is geodetic iff `(x, y, z)` is a geodetic triple. -/
@[simp] lemma isGeodeticTuple_triple_iff (x y z : X) :
    IsGeodeticTuple [x, y, z] ↔ IsGeodeticTriple x y z := by
  simp [IsGeodeticTuple, isGeodeticTriple_iff]

/-- Four-point characterization of `Metric.IsGeodeticTuple`. -/
lemma isGeodeticTuple_quad_iff (x y z w : X) :
    IsGeodeticTuple [x, y, z, w] ↔ dist x w = dist x y + dist y z + dist z w := by
  simp [IsGeodeticTuple, add_assoc]

/-- The tail of a geodetic tuple is again a geodetic tuple. -/
lemma IsGeodeticTuple.tail {x : X} {xs : List X} (h : IsGeodeticTuple (x :: xs)) :
    IsGeodeticTuple xs := by
  cases xs with
  | nil => exact isGeodeticTuple_nil
  | cons y ys =>
    rw [isGeodeticTuple_cons_def, List.getLastD_cons, polygonalLength_cons_cons] at h
    rw [isGeodeticTuple_cons_def]
    linarith [dist_triangle x y (ys.getLastD y), dist_head_getLastD_le_polygonalLength y ys]

/-- A subset $A \subseteq X$ is *metrically convex* if whenever $a_1, a_2 \in A$ and
$(a_1, b, a_2)$ is a geodetic triple, we have $b \in A$. -/
def IsMetricConvex (A : Set X) : Prop :=
  ∀ ⦃a₁ a₂ b : X⦄, a₁ ∈ A → a₂ ∈ A → IsGeodeticTriple a₁ b a₂ → b ∈ A

/-- Definitional equality unfolding `Metric.IsMetricConvex`. -/
lemma isMetricConvex_def (A : Set X) :
    IsMetricConvex A =
      (∀ ⦃a₁ a₂ b : X⦄, a₁ ∈ A → a₂ ∈ A → IsGeodeticTriple a₁ b a₂ → b ∈ A) := by rfl

/-- Characterization of `Metric.IsMetricConvex A`. -/
@[simp, grind =] lemma isMetricConvex_iff {A : Set X} :
    IsMetricConvex A ↔
      ∀ ⦃a₁ a₂ b : X⦄, a₁ ∈ A → a₂ ∈ A → IsGeodeticTriple a₁ b a₂ → b ∈ A := by rfl

end GeodeticAndConvex

section MetricConvexGated

variable {X : Type*} [MetricSpace X]

/-- In a metric space, a degenerate geodetic triple $(x, y, x)$ forces $y = x$. -/
lemma IsGeodeticTriple.eq_of_eq {x y : X} (h : IsGeodeticTriple x y x) : y = x := by
  rw [isGeodeticTriple_iff, dist_self, dist_comm y x] at h
  exact (eq_of_dist_eq_zero (by linarith [dist_nonneg (x := x) (y := y)])).symm

/-- Every gated subset of a metric space is metrically convex. -/
theorem IsGated.isMetricConvex {A : Set X} (hA : IsGated A) : IsMetricConvex A := by
  intro a₁ a₂ b ha₁ ha₂ hgeo
  have h1 := dist_eq_dist_gate_add A hA b ha₁
  have h2 := dist_eq_dist_gate_add A hA b ha₂
  have ht := dist_triangle a₁ (gate A hA b) a₂
  rw [isGeodeticTriple_iff, dist_comm a₁ b] at hgeo
  rw [dist_comm (gate A hA b) a₁] at h1
  have hbg : dist b (gate A hA b) = 0 := by
    linarith [dist_nonneg (x := b) (y := gate A hA b)]
  exact eq_of_dist_eq_zero hbg ▸ gate_mem A hA b

/-- If $A$ and $B$ are gated subsets of a metric space with nonempty intersection, then the
$A$-gate of any $b \in B$ lies in $A \cap B$. -/
theorem IsGated.gate_mem_inter {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    (hAB : (A ∩ B).Nonempty) {b : X} (hb : b ∈ B) : gate A hA b ∈ A ∩ B := by
  obtain ⟨c, hcA, hcB⟩ := hAB
  exact ⟨gate_mem A hA b, hB.isMetricConvex hb hcB ((isGate_gate A hA b).isGeodeticTriple hcA)⟩

end MetricConvexGated

/-! ### Concrete Positive and Negative Witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- Every nonempty closed interval $[a, b] \subseteq \mathbb{R}$ ($a \le b$) is gated in
$\mathbb{R}$. -/
theorem isGated_Icc_real {a b : ℝ} (hab : a ≤ b) : IsGated (Set.Icc a b) := by
  refine ⟨⟨a, le_rfl, hab⟩, fun x ↦ ?_⟩
  by_cases h1 : x < a
  · exact ⟨a, ⟨le_rfl, hab⟩, fun y hy ↦ by
      simp only [Real.dist_eq, abs_of_neg (sub_neg.mpr (h1.trans_le hy.1)),
        abs_of_neg (sub_neg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hy.1)]
      ring⟩
  · by_cases h2 : b < x
    · exact ⟨b, ⟨hab, le_rfl⟩, fun y hy ↦ by
        simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr (hy.2.trans_lt h2)),
          abs_of_pos (sub_pos.mpr h2), abs_of_nonneg (sub_nonneg.mpr hy.2)]
        ring⟩
    · exact ⟨x, isGate_self_of_mem ⟨not_lt.mp h1, not_lt.mp h2⟩⟩

/-- Negative witness on $\mathbb{R}$: the two-point set $\{0, 2\} \subseteq \mathbb{R}$ is not
gated (at $b = 1$). -/
theorem not_isGated_pair_real : ¬ IsGated ({0, 2} : Set ℝ) := by
  intro h
  obtain ⟨g, hg⟩ := h.2 (1 : ℝ)
  rcases hg.mem with rfl | h2
  · have hEq := hg.dist_eq (a := (2 : ℝ)) (Or.inr rfl)
    norm_num [Real.dist_eq] at hEq
  · rw [mem_singleton_iff] at h2
    subst h2
    have hEq := hg.dist_eq (a := (0 : ℝ)) (Or.inl rfl)
    norm_num [Real.dist_eq] at hEq

end RealWitnesses

end Metric
