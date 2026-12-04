/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.AlignedWindow
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Planar Graphs, Degree Excess, and Extremal Degree Spread

Foundational degree-sum, curvature, extremal degree-spread, and maximal degeneracy API (under
standard Lean axioms) for maximal planar graphs and maximal $d$-degenerate graphs:

1. **Euler degree-sum, curvature, and minimum degree**: for every finite maximal planar graph
   $G = (V, E)$, $|E| + 6 = 3|V|$, $\sum_v \deg(v) + 12 = 6|V|$, $\sum_v (6 - \deg(v)) = 12$,
   $\delta(G) \le 5$, and for $|V| \ge 4$, $\delta(G) \in \{3, 4, 5\}$; when $\delta(G) = 5$,
   $n_5(G) \ge 12$ and $|V| \ge 12$; when $|V|\delta + 12 = 6|V|$, $G$ is $\delta$-regular and
   achieves $S_k(G) = |V|$.
2. **Degree excess above six**: `SimpleGraph.degreeExcessSix` ($\sum_v (\deg(v) - 6)$), filter
   and integer-maximum characterizations, isomorphism invariance, and the Euler excess balance
   identity $E_6(G) + 12 = 3 n_3(G) + 2 n_4(G) + n_5(G)$ for $|V| \ge 4$.
3. **Minimum degree spread over maximal planar graphs**: `SimpleGraph.maxPlanarSpreadSet` and
   `SimpleGraph.minMaxPlanarSpread` ($\mathrm{MP}(n, \delta, k)$), with graph-transport
   membership, `sInf` bounds, attainment, monotonicity, order bound, and regular-triple exactness.
4. **Asymptotic degree-spread coefficients**: `SimpleGraph.maxPlanarSpreadCoeff` ($c_{\delta, k}$)
   for $\delta \in \{3, 4, 5\}$, with explicit branch evaluations, bounds in $(0, 1)$, strict
   monotonicity in $k$, strict ordering $c_{3, k} < c_{4, k} < c_{5, k}$, and limit $1$.
5. **Maximal $d$-degenerate graphs and extremal spread**: `SimpleGraph.IsMaximalDegenerateGraph`,
   `SimpleGraph.maxDegenerateSpreadSet`, and `SimpleGraph.minMaxDegenerateSpread`
   ($\mathrm{MD}(n, d, k)$), with isomorphism invariance, `sInf` bounds, monotonicity, and order
   bound.
6. **Concrete non-vacuity witnesses**: $K_4$ ($\mathrm{MP}(4, 3, k) = 4$), the triangular
   dipyramid on $5$ vertices, and complete graphs on $|V| \le d + 1$ vertices.
-/

public section

namespace SimpleGraph

/-! ### 1. Euler Degree-Sum, Curvature, and Minimum Degree of Maximal Planar Graphs -/

section EulerDegreeSum

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite maximal planar graph satisfies $|E| + 6 = 3|V|$. -/
theorem IsMaximalPlanarGraph.card_edgeFinset_add_six (hmax : G.IsMaximalPlanarGraph) :
    G.edgeFinset.card + 6 = 3 * Fintype.card V := by
  have h := (isMaximalPlanarGraph_iff.mp hmax).2.2
  rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset] at h
  exact h

/-- Subtraction form of Euler's edge count for a finite maximal planar graph:
$|E| = 3|V| - 6$. -/
theorem IsMaximalPlanarGraph.card_edgeFinset (hmax : G.IsMaximalPlanarGraph) :
    G.edgeFinset.card = 3 * Fintype.card V - 6 := by
  have h := hmax.card_edgeFinset_add_six
  omega

/-- Handshaking degree-sum identity for a finite maximal planar graph:
$\sum_v \deg(v) + 12 = 6|V|$. -/
theorem IsMaximalPlanarGraph.sum_degrees_add_twelve (hmax : G.IsMaximalPlanarGraph) :
    ∑ v : V, G.degree v + 12 = 6 * Fintype.card V := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hedge := hmax.card_edgeFinset_add_six
  omega

/-- Subtraction form of the degree-sum identity for a finite maximal planar graph:
$\sum_v \deg(v) = 6|V| - 12$. -/
theorem IsMaximalPlanarGraph.sum_degrees (hmax : G.IsMaximalPlanarGraph) :
    ∑ v : V, G.degree v = 6 * Fintype.card V - 12 := by
  have h := hmax.sum_degrees_add_twelve
  omega

/-- Integer curvature identity for a finite maximal planar graph:
$\sum_v (6 - \deg(v)) = 12$. -/
theorem IsMaximalPlanarGraph.sum_six_sub_degree (hmax : G.IsMaximalPlanarGraph) :
    ∑ v : V, ((6 : ℤ) - (G.degree v : ℤ)) = 12 := by
  have hz : (∑ v : V, (G.degree v : ℤ)) + 12 = 6 * (Fintype.card V : ℤ) := by
    exact_mod_cast hmax.sum_degrees_add_twelve
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Every finite maximal planar graph has minimum degree at most $5$. -/
theorem IsMaximalPlanarGraph.minDegree_le_five (hmax : G.IsMaximalPlanarGraph) :
    G.minDegree ≤ 5 := by
  by_contra h
  push Not at h
  have hle : ∑ _v : V, (6 : ℕ) ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ by
      have hv := G.minDegree_le_degree v
      omega
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hsum := hmax.sum_degrees_add_twelve
  omega

/-- Every finite maximal planar graph on at least $4$ vertices has minimum degree at least $3$. -/
theorem IsMaximalPlanarGraph.three_le_minDegree (hV : 4 ≤ Fintype.card V)
    (hmax : G.IsMaximalPlanarGraph) : 3 ≤ G.minDegree := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact hmax.three_le_degree hV v

/-- Every finite maximal planar graph on at least $4$ vertices has minimum degree in
$\{3, 4, 5\}$. -/
theorem IsMaximalPlanarGraph.minDegree_mem_three_four_five (hV : 4 ≤ Fintype.card V)
    (hmax : G.IsMaximalPlanarGraph) :
    G.minDegree = 3 ∨ G.minDegree = 4 ∨ G.minDegree = 5 := by
  have h1 := hmax.three_le_minDegree hV
  have h2 := hmax.minDegree_le_five
  omega

/-- Every finite maximal planar graph with minimum degree $5$ has at least $12$ vertices of
degree $5$. -/
theorem IsMaximalPlanarGraph.twelve_le_degreeCount_five (hmax : G.IsMaximalPlanarGraph)
    (hδ : G.minDegree = 5) : 12 ≤ G.degreeCount 5 := by
  have hcurv := hmax.sum_six_sub_degree
  have hle : ∑ v : V, ((6 : ℤ) - (G.degree v : ℤ)) ≤
      ∑ v : V, if G.degree v = 5 then (1 : ℤ) else 0 := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hv : 5 ≤ G.degree v := hδ ▸ G.minDegree_le_degree v
    split_ifs <;> omega
  have hcount : (∑ v : V, if G.degree v = 5 then (1 : ℤ) else 0) = (G.degreeCount 5 : ℤ) := by
    rw [degreeCount_def, Finset.sum_boole]
  omega

/-- Every finite maximal planar graph with minimum degree $5$ has at least $12$ vertices. -/
theorem IsMaximalPlanarGraph.twelve_le_card_of_minDegree_eq_five (hmax : G.IsMaximalPlanarGraph)
    (hδ : G.minDegree = 5) : 12 ≤ Fintype.card V := by
  have h5 := hmax.twelve_le_degreeCount_five hδ
  have hle : G.degreeCount 5 ≤ Fintype.card V := by
    rw [degreeCount_def]
    exact Finset.card_filter_le _ _
  omega

/-- If a finite maximal planar graph with minimum degree $\delta$ satisfies
$|V|\delta + 12 = 6|V|$, then it is $\delta$-regular. -/
theorem IsMaximalPlanarGraph.isRegularOfDegree_of_mul_add_twelve (hmax : G.IsMaximalPlanarGraph)
    {δ : ℕ} (hδ : G.minDegree = δ) (hreg : Fintype.card V * δ + 12 = 6 * Fintype.card V) :
    G.IsRegularOfDegree δ := by
  have hsum : ∑ _v : V, δ = ∑ v : V, G.degree v := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h := hmax.sum_degrees_add_twelve
    omega
  have hle : ∀ v ∈ (Finset.univ : Finset V), δ ≤ G.degree v :=
    fun v _ ↦ hδ ▸ G.minDegree_le_degree v
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)).symm

/-- If a finite maximal planar graph with minimum degree $\delta$ satisfies
$|V|\delta + 12 = 6|V|$, then its $k$-spread number equals $|V|$ for every $k$. -/
theorem IsMaximalPlanarGraph.degreeSpreadNum_eq_card_of_mul_add_twelve
    (hmax : G.IsMaximalPlanarGraph) {δ : ℕ} (hδ : G.minDegree = δ)
    (hreg : Fintype.card V * δ + 12 = 6 * Fintype.card V) (k : ℕ) :
    G.degreeSpreadNum k = Fintype.card V := by
  have hdeg := hmax.isRegularOfDegree_of_mul_add_twelve hδ hreg
  have hmaxd : G.maxDegree ≤ δ :=
    (G.maxDegree_le_iff_forall_degree_le δ).mpr fun v ↦ le_of_eq (hdeg v)
  exact G.degreeSpreadNum_eq_card_of_maxDegree_sub_minDegree_le (by omega)

end EulerDegreeSum

/-! ### 2. Degree Excess Above Six -/

section DegreeExcessSix

variable {V : Type*} [Fintype V]

/-- Total degree excess above $6$ across all vertices of a finite simple graph:
$\sum_v \max(\deg(v) - 6, 0)$. -/
def degreeExcessSix (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, (G.degree v - 6)

/-- Definitional unfolding of `SimpleGraph.degreeExcessSix`. -/
theorem degreeExcessSix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeExcessSix = ∑ v : V, (G.degree v - 6) := by rfl

/-- Only vertices of degree at least $7$ contribute to `SimpleGraph.degreeExcessSix`. -/
theorem degreeExcessSix_eq_sum_filter (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeExcessSix =
      ∑ v ∈ Finset.univ.filter (fun v ↦ 7 ≤ G.degree v), (G.degree v - 6) := by
  rw [degreeExcessSix_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv <;> [rfl; omega]

/-- Integer-maximum representation of `SimpleGraph.degreeExcessSix`. -/
theorem degreeExcessSix_eq_int_sum_max (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.degreeExcessSix : ℤ) = ∑ v : V, max ((G.degree v : ℤ) - 6) 0 := by
  rw [degreeExcessSix_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by omega

/-- `SimpleGraph.degreeExcessSix` is invariant under graph isomorphism. -/
theorem Iso.degreeExcessSix_eq {W : Type*} [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    G₁.degreeExcessSix = G₂.degreeExcessSix := by
  rw [degreeExcessSix_def, degreeExcessSix_def]
  exact Fintype.sum_equiv e.toEquiv _ _ fun v ↦ congrArg (· - 6) (e.degree_eq v).symm

/-- Euler excess-balance identity for finite maximal planar graphs on at least $4$ vertices:
$\sum_{v} (\deg(v) - 6)_+ + 12 = 3 n_3(G) + 2 n_4(G) + n_5(G)$. -/
theorem IsMaximalPlanarGraph.degreeExcessSix_add_twelve {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : 4 ≤ Fintype.card V) (hmax : G.IsMaximalPlanarGraph) :
    G.degreeExcessSix + 12 =
      3 * G.degreeCount 3 + 2 * G.degreeCount 4 + G.degreeCount 5 := by
  have hpoint : ∀ v : V,
      ((G.degree v - 6 : ℕ) : ℤ) + ((6 : ℤ) - (G.degree v : ℤ)) =
        (if G.degree v = 3 then (3 : ℤ) else 0) +
        (if G.degree v = 4 then (2 : ℤ) else 0) +
        (if G.degree v = 5 then (1 : ℤ) else 0) := by
    intro v
    have hv := hmax.three_le_degree hV v
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ ↦ hpoint v
  simp only [Finset.sum_add_distrib] at hsum
  have hex : ∑ v : V, ((G.degree v - 6 : ℕ) : ℤ) = (G.degreeExcessSix : ℤ) := by
    rw [degreeExcessSix_def, Nat.cast_sum]
  have hcurv := hmax.sum_six_sub_degree
  have h3 : (∑ v : V, if G.degree v = 3 then (3 : ℤ) else 0) = 3 * (G.degreeCount 3 : ℤ) := by
    rw [degreeCount_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h4 : (∑ v : V, if G.degree v = 4 then (2 : ℤ) else 0) = 2 * (G.degreeCount 4 : ℤ) := by
    rw [degreeCount_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h5 : (∑ v : V, if G.degree v = 5 then (1 : ℤ) else 0) = (G.degreeCount 5 : ℤ) := by
    rw [degreeCount_def, Finset.sum_boole]
  rw [hex, hcurv, h3, h4, h5] at hsum
  omega

end DegreeExcessSix

/-! ### 3. Minimum Degree Spread over Maximal Planar Graphs -/

section MinMaxPlanarSpread

private theorem iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.minDegree = G₂.minDegree := by
  by_cases hV : Nonempty V
  · have hW : Nonempty W := ⟨e hV.some⟩
    obtain ⟨v, hv⟩ := G₁.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := G₂.exists_minimal_degree_vertex
    have h1 : G₁.minDegree ≤ G₂.minDegree := by
      rw [hw, ← e.apply_symm_apply w, e.degree_eq (e.symm w)]
      exact G₁.minDegree_le_degree (e.symm w)
    have h2 : G₂.minDegree ≤ G₁.minDegree := by
      rw [hv, ← e.degree_eq v]
      exact G₂.minDegree_le_degree (e v)
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty W := Function.isEmpty e.symm
    simp [SimpleGraph.minDegree]

/-- Set of $k$-spread numbers realized by maximal planar graphs on `Fin n` with minimum degree
$\delta$. -/
def maxPlanarSpreadSet (n δ k : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsMaximalPlanarGraph ∧ G.minDegree = δ ∧ G.degreeSpreadNum k = s}

/-- Definitional unfolding of `SimpleGraph.maxPlanarSpreadSet`. -/
theorem maxPlanarSpreadSet_def (n δ k : ℕ) :
    maxPlanarSpreadSet n δ k =
      {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalPlanarGraph ∧ G.minDegree = δ ∧ G.degreeSpreadNum k = s} := by rfl

/-- Membership characterization for `SimpleGraph.maxPlanarSpreadSet`. -/
theorem mem_maxPlanarSpreadSet_iff {n δ k s : ℕ} :
    s ∈ maxPlanarSpreadSet n δ k ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalPlanarGraph ∧ G.minDegree = δ ∧ G.degreeSpreadNum k = s := Iff.rfl

/-- Any maximal planar graph on a finite vertex type of cardinality $n$ with minimum degree
$\delta$ witnesses membership of its $k$-spread number in `SimpleGraph.maxPlanarSpreadSet`. -/
theorem mem_maxPlanarSpreadSet_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n δ k : ℕ} (hcard : Fintype.card V = n)
    (hmax : G.IsMaximalPlanarGraph) (hδ : G.minDegree = δ) :
    G.degreeSpreadNum k ∈ maxPlanarSpreadSet n δ k := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
        simp }
  exact ⟨H, inferInstance, iso.isMaximalPlanarGraph_iff.mp hmax,
    by rw [← iso_minDegree_eq iso, hδ], (iso.degreeSpreadNum_eq k).symm⟩

/-- Minimum $k$-spread number $\mathrm{MP}(n, \delta, k)$ over all maximal planar graphs on $n$
vertices with minimum degree $\delta$ (defaulting to $0$ when no such graph exists). -/
noncomputable def minMaxPlanarSpread (n δ k : ℕ) : ℕ :=
  sInf (maxPlanarSpreadSet n δ k)

/-- Definitional unfolding of `SimpleGraph.minMaxPlanarSpread`. -/
theorem minMaxPlanarSpread_def (n δ k : ℕ) :
    minMaxPlanarSpread n δ k = sInf (maxPlanarSpreadSet n δ k) := by rfl

/-- Upper bound: `SimpleGraph.minMaxPlanarSpread` is at most the $k$-spread number of any maximal
planar graph of the given order and minimum degree. -/
theorem minMaxPlanarSpread_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n δ k : ℕ} (hcard : Fintype.card V = n) (hmax : G.IsMaximalPlanarGraph)
    (hδ : G.minDegree = δ) :
    minMaxPlanarSpread n δ k ≤ G.degreeSpreadNum k :=
  Nat.sInf_le (mem_maxPlanarSpreadSet_of_card_eq hcard hmax hδ)

/-- Lower bound: if every maximal planar graph on `Fin n` with minimum degree $\delta$ has
$k$-spread number at least $c$, then $c \le \mathrm{MP}(n, \delta, k)$. -/
theorem le_minMaxPlanarSpread {n δ k c : ℕ} (hne : (maxPlanarSpreadSet n δ k).Nonempty)
    (hc : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsMaximalPlanarGraph → G.minDegree = δ → c ≤ G.degreeSpreadNum k) :
    c ≤ minMaxPlanarSpread n δ k := by
  rw [minMaxPlanarSpread_def]
  refine le_csInf hne ?_
  rintro s ⟨G, _, hmax, hδ, rfl⟩
  exact hc G hmax hδ

/-- Attainment of `SimpleGraph.minMaxPlanarSpread` by a maximal planar graph on `Fin n`. -/
theorem exists_isMaximalPlanarGraph_eq_minMaxPlanarSpread {n δ k : ℕ}
    (hne : (maxPlanarSpreadSet n δ k).Nonempty) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsMaximalPlanarGraph ∧ G.minDegree = δ ∧
        G.degreeSpreadNum k = minMaxPlanarSpread n δ k :=
  Nat.sInf_mem hne

/-- Nonemptiness of `SimpleGraph.maxPlanarSpreadSet` depends only on the existence of a maximal
planar graph of order $n$ and minimum degree $\delta$. -/
theorem maxPlanarSpreadSet_nonempty_iff_exists {n δ k : ℕ} :
    (maxPlanarSpreadSet n δ k).Nonempty ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalPlanarGraph ∧ G.minDegree = δ :=
  ⟨fun ⟨_, G, hdec, hmax, hδ, _⟩ ↦ ⟨G, hdec, hmax, hδ⟩,
   fun ⟨G, hdec, hmax, hδ⟩ ↦ ⟨G.degreeSpreadNum k, G, hdec, hmax, hδ, rfl⟩⟩

/-- Monotonicity of `SimpleGraph.minMaxPlanarSpread` in the spread width $k$. -/
theorem minMaxPlanarSpread_mono {n δ k₁ k₂ : ℕ}
    (hne : (maxPlanarSpreadSet n δ k₂).Nonempty) (hk : k₁ ≤ k₂) :
    minMaxPlanarSpread n δ k₁ ≤ minMaxPlanarSpread n δ k₂ := by
  obtain ⟨G, _, hmax, hδ, hsp⟩ := exists_isMaximalPlanarGraph_eq_minMaxPlanarSpread hne
  calc minMaxPlanarSpread n δ k₁
      ≤ G.degreeSpreadNum k₁ := minMaxPlanarSpread_le (Fintype.card_fin n) hmax hδ
    _ ≤ G.degreeSpreadNum k₂ := G.degreeSpreadNum_mono hk
    _ = minMaxPlanarSpread n δ k₂ := hsp

/-- Order upper bound: $\mathrm{MP}(n, \delta, k) \le n$. -/
theorem minMaxPlanarSpread_le_order (n δ k : ℕ) : minMaxPlanarSpread n δ k ≤ n := by
  by_cases hne : (maxPlanarSpreadSet n δ k).Nonempty
  · obtain ⟨G, _, _, _, hsp⟩ := exists_isMaximalPlanarGraph_eq_minMaxPlanarSpread hne
    rw [← hsp]
    simpa using G.degreeSpreadNum_le_card k
  · rw [minMaxPlanarSpread_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact Nat.zero_le n

/-- Exact evaluation on regular parameter triples: if $n\delta + 12 = 6n$ and a maximal planar
graph of order $n$ and minimum degree $\delta$ exists, then $\mathrm{MP}(n, \delta, k) = n$. -/
theorem minMaxPlanarSpread_eq_of_mul_add_twelve {n δ k : ℕ}
    (hne : (maxPlanarSpreadSet n δ k).Nonempty) (hreg : n * δ + 12 = 6 * n) :
    minMaxPlanarSpread n δ k = n := by
  refine le_antisymm (minMaxPlanarSpread_le_order n δ k) ?_
  refine le_minMaxPlanarSpread hne fun G _ hmax hδ ↦ ?_
  have h := hmax.degreeSpreadNum_eq_card_of_mul_add_twelve hδ
    (by simpa [Fintype.card_fin] using hreg) k
  simpa [Fintype.card_fin] using h.ge

end MinMaxPlanarSpread

/-! ### 4. Asymptotic Degree-Spread Coefficients -/

section AsymptoticCoefficients

/-- Asymptotic degree-spread coefficient $c_{\delta, k}$ for maximal planar graphs of minimum
degree $\delta \in \{3, 4, 5\}$ and window width $k$ (zero outside $\delta \in \{3, 4, 5\}$). -/
noncomputable def maxPlanarSpreadCoeff (δ k : ℕ) : ℝ :=
  match δ with
  | 5 => if k = 0 then (1 : ℝ) / 3 else (k : ℝ) / ((k : ℝ) + 1)
  | 4 =>
      match k with
      | 0 => (1 : ℝ) / 5
      | 1 => (1 : ℝ) / 3
      | 2 => (4 : ℝ) / 9
      | k => ((k : ℝ) - 1) / ((k : ℝ) + 1)
  | 3 =>
      match k with
      | 0 => (1 : ℝ) / 7
      | 1 => (1 : ℝ) / 4
      | 2 => (1 : ℝ) / 3
      | 3 => (5 : ℝ) / 12
      | 4 => (7 : ℝ) / 15
      | k => if k ≤ 8 then ((k : ℝ) - 2) / ((k : ℝ) + 1) else ((k : ℝ) - 4) / ((k : ℝ) - 2)
  | _ => 0

/-- Definitional unfolding of `SimpleGraph.maxPlanarSpreadCoeff`. -/
theorem maxPlanarSpreadCoeff_def (δ k : ℕ) :
    maxPlanarSpreadCoeff δ k =
      match δ with
      | 5 => if k = 0 then (1 : ℝ) / 3 else (k : ℝ) / ((k : ℝ) + 1)
      | 4 =>
          match k with
          | 0 => (1 : ℝ) / 5
          | 1 => (1 : ℝ) / 3
          | 2 => (4 : ℝ) / 9
          | k => ((k : ℝ) - 1) / ((k : ℝ) + 1)
      | 3 =>
          match k with
          | 0 => (1 : ℝ) / 7
          | 1 => (1 : ℝ) / 4
          | 2 => (1 : ℝ) / 3
          | 3 => (5 : ℝ) / 12
          | 4 => (7 : ℝ) / 15
          | k => if k ≤ 8 then ((k : ℝ) - 2) / ((k : ℝ) + 1) else ((k : ℝ) - 4) / ((k : ℝ) - 2)
      | _ => 0 := by rfl

/-- Evaluation $c_{5, 0} = 1/3$. -/
@[simp]
theorem maxPlanarSpreadCoeff_five_zero : maxPlanarSpreadCoeff 5 0 = 1 / 3 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{5, k} = k / (k + 1)$ for $k \ge 1$. -/
@[simp]
theorem maxPlanarSpreadCoeff_five_of_pos {k : ℕ} (hk : 1 ≤ k) :
    maxPlanarSpreadCoeff 5 k = (k : ℝ) / ((k : ℝ) + 1) := by
  rw [maxPlanarSpreadCoeff_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Evaluation $c_{4, 0} = 1/5$. -/
@[simp]
theorem maxPlanarSpreadCoeff_four_zero : maxPlanarSpreadCoeff 4 0 = 1 / 5 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{4, 1} = 1/3$. -/
@[simp]
theorem maxPlanarSpreadCoeff_four_one : maxPlanarSpreadCoeff 4 1 = 1 / 3 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{4, 2} = 4/9$. -/
@[simp]
theorem maxPlanarSpreadCoeff_four_two : maxPlanarSpreadCoeff 4 2 = 4 / 9 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{4, k} = (k - 1) / (k + 1)$ for $k \ge 3$. -/
@[simp]
theorem maxPlanarSpreadCoeff_four_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    maxPlanarSpreadCoeff 4 k = ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, 0} = 1/7$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_zero : maxPlanarSpreadCoeff 3 0 = 1 / 7 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, 1} = 1/4$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_one : maxPlanarSpreadCoeff 3 1 = 1 / 4 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, 2} = 1/3$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_two : maxPlanarSpreadCoeff 3 2 = 1 / 3 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, 3} = 5/12$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_three : maxPlanarSpreadCoeff 3 3 = 5 / 12 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, 4} = 7/15$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_four : maxPlanarSpreadCoeff 3 4 = 7 / 15 := by
  simp [maxPlanarSpreadCoeff_def]

/-- Evaluation $c_{3, k} = (k - 2) / (k + 1)$ for $5 \le k \le 8$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_of_five_le_of_le_eight {k : ℕ} (hk1 : 5 ≤ k) (hk2 : k ≤ 8) :
    maxPlanarSpreadCoeff 3 k = ((k : ℝ) - 2) / ((k : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp [maxPlanarSpreadCoeff_def, hk2]

/-- Evaluation $c_{3, k} = (k - 4) / (k - 2)$ for $k \ge 9$. -/
@[simp]
theorem maxPlanarSpreadCoeff_three_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    maxPlanarSpreadCoeff 3 k = ((k : ℝ) - 4) / ((k : ℝ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ k by omega)
  rw [maxPlanarSpreadCoeff_def]
  exact ite_eq_right_iff.mpr fun hm ↦ absurd hm (by omega)

/-- Strict monotonicity of $k \mapsto c_{\delta, k}$ for $\delta \in \{3, 4, 5\}$. -/
theorem maxPlanarSpreadCoeff_strictMono_k {δ : ℕ} (hδ : δ = 3 ∨ δ = 4 ∨ δ = 5) :
    StrictMono (maxPlanarSpreadCoeff δ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases hδ with rfl | rfl | rfl
  · match k with
    | 0 | 1 | 2 | 3 => norm_num
    | 4 =>
      rw [maxPlanarSpreadCoeff_three_four,
        maxPlanarSpreadCoeff_three_of_five_le_of_le_eight (by decide) (by decide)]
      norm_num
    | k + 5 =>
      by_cases h1 : k + 5 ≤ 7
      · rw [maxPlanarSpreadCoeff_three_of_five_le_of_le_eight (by omega) (by omega),
          maxPlanarSpreadCoeff_three_of_five_le_of_le_eight (by omega) (by omega),
          div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      · by_cases h2 : k + 5 = 8
        · rw [h2, maxPlanarSpreadCoeff_three_of_five_le_of_le_eight (by decide) (by decide),
            maxPlanarSpreadCoeff_three_of_nine_le (by decide)]
          norm_num
        · rw [maxPlanarSpreadCoeff_three_of_nine_le (by omega),
            maxPlanarSpreadCoeff_three_of_nine_le (by omega)]
          have h9 : (9 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ k + 5 by omega)
          rw [div_lt_div_iff₀ (by linarith) (by push_cast; linarith)]
          push_cast; nlinarith
  · match k with
    | 0 | 1 => norm_num
    | 2 =>
      rw [maxPlanarSpreadCoeff_four_two, maxPlanarSpreadCoeff_four_of_three_le (by decide)]
      norm_num
    | k + 3 =>
      rw [maxPlanarSpreadCoeff_four_of_three_le (by omega),
        maxPlanarSpreadCoeff_four_of_three_le (by omega),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
  · match k with
    | 0 =>
      rw [maxPlanarSpreadCoeff_five_zero, maxPlanarSpreadCoeff_five_of_pos (by decide)]
      norm_num
    | k + 1 =>
      rw [maxPlanarSpreadCoeff_five_of_pos (by omega),
        maxPlanarSpreadCoeff_five_of_pos (by omega),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith

/-- Strict ordering $c_{3, k} < c_{4, k}$ for every $k \in \mathbb{N}$. -/
theorem maxPlanarSpreadCoeff_three_lt_four (k : ℕ) :
    maxPlanarSpreadCoeff 3 k < maxPlanarSpreadCoeff 4 k := by
  match k with
  | 0 | 1 | 2 => norm_num
  | 3 =>
    rw [maxPlanarSpreadCoeff_three_three, maxPlanarSpreadCoeff_four_of_three_le (by decide)]
    norm_num
  | 4 =>
    rw [maxPlanarSpreadCoeff_three_four, maxPlanarSpreadCoeff_four_of_three_le (by decide)]
    norm_num
  | k + 5 =>
    rw [maxPlanarSpreadCoeff_four_of_three_le (by omega)]
    by_cases hk : k + 5 ≤ 8
    · rw [maxPlanarSpreadCoeff_three_of_five_le_of_le_eight (by omega) hk,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [maxPlanarSpreadCoeff_three_of_nine_le (by omega)]
      have h9 : (9 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ k + 5 by omega)
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith

/-- Strict ordering $c_{4, k} < c_{5, k}$ for every $k \in \mathbb{N}$. -/
theorem maxPlanarSpreadCoeff_four_lt_five (k : ℕ) :
    maxPlanarSpreadCoeff 4 k < maxPlanarSpreadCoeff 5 k := by
  match k with
  | 0 => norm_num
  | 1 =>
    rw [maxPlanarSpreadCoeff_four_one, maxPlanarSpreadCoeff_five_of_pos (by decide)]
    norm_num
  | 2 =>
    rw [maxPlanarSpreadCoeff_four_two, maxPlanarSpreadCoeff_five_of_pos (by decide)]
    norm_num
  | k + 3 =>
    rw [maxPlanarSpreadCoeff_four_of_three_le (by omega),
      maxPlanarSpreadCoeff_five_of_pos (by omega),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Positivity of $c_{\delta, k}$ for $\delta \in \{3, 4, 5\}$. -/
theorem maxPlanarSpreadCoeff_pos {δ : ℕ} (hδ : δ = 3 ∨ δ = 4 ∨ δ = 5) (k : ℕ) :
    0 < maxPlanarSpreadCoeff δ k := by
  have h0 : 0 < maxPlanarSpreadCoeff δ 0 := by rcases hδ with rfl | rfl | rfl <;> norm_num
  exact lt_of_lt_of_le h0 ((maxPlanarSpreadCoeff_strictMono_k hδ).monotone (Nat.zero_le k))

/-- Strict upper bound $c_{\delta, k} < 1$ for $\delta \in \{3, 4, 5\}$. -/
theorem maxPlanarSpreadCoeff_lt_one {δ : ℕ} (hδ : δ = 3 ∨ δ = 4 ∨ δ = 5) (k : ℕ) :
    maxPlanarSpreadCoeff δ k < 1 := by
  have h5 : maxPlanarSpreadCoeff 5 k < 1 := by
    match k with
    | 0 => norm_num
    | k + 1 =>
      rw [maxPlanarSpreadCoeff_five_of_pos (by omega), div_lt_one (by positivity)]
      linarith
  rcases hδ with rfl | rfl | rfl
  · exact lt_trans (maxPlanarSpreadCoeff_three_lt_four k)
      (lt_trans (maxPlanarSpreadCoeff_four_lt_five k) h5)
  · exact lt_trans (maxPlanarSpreadCoeff_four_lt_five k) h5
  · exact h5

/-- Asymptotic limit $\lim_{k \to \infty} c_{\delta, k} = 1$ for $\delta \in \{3, 4, 5\}$. -/
theorem tendsto_maxPlanarSpreadCoeff_atTop {δ : ℕ} (hδ : δ = 3 ∨ δ = 4 ∨ δ = 5) :
    Filter.Tendsto (maxPlanarSpreadCoeff δ) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases hδ with rfl | rfl | rfl
  · have hshift : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 * (1 / (((k - 3 : ℕ) : ℝ) + 1)))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul (h0.comp (Filter.tendsto_sub_atTop_nat 3)))
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 9] with k hk
    rw [maxPlanarSpreadCoeff_three_of_nine_le hk, Nat.cast_sub (by omega : 3 ≤ k)]
    have h9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hne : (k : ℝ) - 2 ≠ 0 := by linarith
    have hsub : (k : ℝ) - (3 : ℕ) + 1 = (k : ℝ) - 2 := by push_cast; ring
    rw [hsub]
    field_simp [hne]
    ring
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 2 * (1 / ((k : ℝ) + 1)))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul h0)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    rw [maxPlanarSpreadCoeff_four_of_three_le hk]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [maxPlanarSpreadCoeff_five_of_pos hk]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring

end AsymptoticCoefficients

/-! ### 5. Maximal $d$-Degenerate Graphs and Extremal Spread -/

section MaximalDegenerate

/-- A simple graph $G$ is *maximal $d$-degenerate* if it is $d$-degenerate and no strictly larger
graph on the same vertex type is $d$-degenerate. -/
def IsMaximalDegenerateGraph {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  G.IsDegenerate d ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsDegenerate d

/-- Definitional unfolding of `SimpleGraph.IsMaximalDegenerateGraph`. -/
theorem isMaximalDegenerateGraph_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    G.IsMaximalDegenerateGraph d =
      (G.IsDegenerate d ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsDegenerate d) := by rfl

/-- Characterization of `SimpleGraph.IsMaximalDegenerateGraph`. -/
@[simp]
theorem isMaximalDegenerateGraph_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    G.IsMaximalDegenerateGraph d ↔
      G.IsDegenerate d ∧ ∀ H : SimpleGraph V, G < H → ¬ H.IsDegenerate d := Iff.rfl

private theorem isMaximalDegenerateGraph_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} (hG : G.IsMaximalDegenerateGraph d) :
    H.IsMaximalDegenerateGraph d := by
  refine ⟨e.isDegenerate_iff.mp hG.1, fun H' hlt hH' ↦ ?_⟩
  let G' : SimpleGraph V := SimpleGraph.comap e.toEquiv H'
  let iso' : G' ≃g H' := { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hle : G ≤ G' := fun u v huv ↦ hlt.le (e.map_rel_iff.mpr huv)
  have hne : G ≠ G' := by
    intro heq
    apply hlt.ne
    ext x y
    have h1 : G.Adj (e.symm x) (e.symm y) ↔ G'.Adj (e.symm x) (e.symm y) :=
      iff_of_eq (congrArg (fun K : SimpleGraph V ↦ K.Adj (e.symm x) (e.symm y)) heq)
    have h2 : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
      have hm := e.map_rel_iff (a := e.symm x) (b := e.symm y)
      simp only [RelIso.apply_symm_apply] at hm
      exact hm
    have h3 : G'.Adj (e.symm x) (e.symm y) ↔ H'.Adj x y := by simp [G']
    exact h2.trans (h1.trans h3)
  exact hG.2 G' (lt_of_le_of_ne hle hne) (iso'.isDegenerate_iff.mpr hH')

/-- `SimpleGraph.IsMaximalDegenerateGraph` is invariant under graph isomorphism. -/
theorem Iso.isMaximalDegenerateGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d : ℕ} :
    G.IsMaximalDegenerateGraph d ↔ H.IsMaximalDegenerateGraph d :=
  ⟨isMaximalDegenerateGraph_of_iso e, isMaximalDegenerateGraph_of_iso e.symm⟩

/-- Set of $k$-spread numbers realized by maximal $d$-degenerate graphs on `Fin n`. -/
def maxDegenerateSpreadSet (n d k : ℕ) : Set ℕ :=
  {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsMaximalDegenerateGraph d ∧ G.degreeSpreadNum k = s}

/-- Definitional unfolding of `SimpleGraph.maxDegenerateSpreadSet`. -/
theorem maxDegenerateSpreadSet_def (n d k : ℕ) :
    maxDegenerateSpreadSet n d k =
      {s : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalDegenerateGraph d ∧ G.degreeSpreadNum k = s} := by rfl

/-- Membership characterization for `SimpleGraph.maxDegenerateSpreadSet`. -/
theorem mem_maxDegenerateSpreadSet_iff {n d k s : ℕ} :
    s ∈ maxDegenerateSpreadSet n d k ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsMaximalDegenerateGraph d ∧ G.degreeSpreadNum k = s := Iff.rfl

/-- Any maximal $d$-degenerate graph on a finite vertex type of cardinality $n$ witnesses
membership of its $k$-spread number in `SimpleGraph.maxDegenerateSpreadSet`. -/
theorem mem_maxDegenerateSpreadSet_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d k : ℕ} (hcard : Fintype.card V = n)
    (hmax : G.IsMaximalDegenerateGraph d) :
    G.degreeSpreadNum k ∈ maxDegenerateSpreadSet n d k := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v
        simp }
  exact ⟨H, inferInstance, iso.isMaximalDegenerateGraph_iff.mp hmax,
    (iso.degreeSpreadNum_eq k).symm⟩

/-- Minimum $k$-spread number $\mathrm{MD}(n, d, k)$ over all maximal $d$-degenerate graphs on
$n$ vertices (defaulting to $0$ when no such graph exists). -/
noncomputable def minMaxDegenerateSpread (n d k : ℕ) : ℕ :=
  sInf (maxDegenerateSpreadSet n d k)

/-- Definitional unfolding of `SimpleGraph.minMaxDegenerateSpread`. -/
theorem minMaxDegenerateSpread_def (n d k : ℕ) :
    minMaxDegenerateSpread n d k = sInf (maxDegenerateSpreadSet n d k) := by rfl

/-- Upper bound: `SimpleGraph.minMaxDegenerateSpread` is at most the $k$-spread number of any
maximal $d$-degenerate graph of the given order. -/
theorem minMaxDegenerateSpread_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n d k : ℕ} (hcard : Fintype.card V = n) (hmax : G.IsMaximalDegenerateGraph d) :
    minMaxDegenerateSpread n d k ≤ G.degreeSpreadNum k :=
  Nat.sInf_le (mem_maxDegenerateSpreadSet_of_card_eq hcard hmax)

/-- Lower bound: if every maximal $d$-degenerate graph on `Fin n` has $k$-spread number at least
$c$, then $c \le \mathrm{MD}(n, d, k)$. -/
theorem le_minMaxDegenerateSpread {n d k c : ℕ} (hne : (maxDegenerateSpreadSet n d k).Nonempty)
    (hc : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsMaximalDegenerateGraph d → c ≤ G.degreeSpreadNum k) :
    c ≤ minMaxDegenerateSpread n d k := by
  rw [minMaxDegenerateSpread_def]
  refine le_csInf hne ?_
  rintro s ⟨G, _, hmax, rfl⟩
  exact hc G hmax

/-- Attainment of `SimpleGraph.minMaxDegenerateSpread` by a maximal $d$-degenerate graph on
`Fin n`. -/
theorem exists_isMaximalDegenerateGraph_eq_minMaxDegenerateSpread {n d k : ℕ}
    (hne : (maxDegenerateSpreadSet n d k).Nonempty) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsMaximalDegenerateGraph d ∧ G.degreeSpreadNum k = minMaxDegenerateSpread n d k :=
  Nat.sInf_mem hne

/-- Monotonicity of `SimpleGraph.minMaxDegenerateSpread` in the spread width $k$. -/
theorem minMaxDegenerateSpread_mono {n d k₁ k₂ : ℕ}
    (hne : (maxDegenerateSpreadSet n d k₂).Nonempty) (hk : k₁ ≤ k₂) :
    minMaxDegenerateSpread n d k₁ ≤ minMaxDegenerateSpread n d k₂ := by
  obtain ⟨G, _, hmax, hsp⟩ := exists_isMaximalDegenerateGraph_eq_minMaxDegenerateSpread hne
  calc minMaxDegenerateSpread n d k₁
      ≤ G.degreeSpreadNum k₁ := minMaxDegenerateSpread_le (Fintype.card_fin n) hmax
    _ ≤ G.degreeSpreadNum k₂ := G.degreeSpreadNum_mono hk
    _ = minMaxDegenerateSpread n d k₂ := hsp

/-- Order upper bound: $\mathrm{MD}(n, d, k) \le n$. -/
theorem minMaxDegenerateSpread_le_order (n d k : ℕ) : minMaxDegenerateSpread n d k ≤ n := by
  by_cases hne : (maxDegenerateSpreadSet n d k).Nonempty
  · obtain ⟨G, _, _, hsp⟩ := exists_isMaximalDegenerateGraph_eq_minMaxDegenerateSpread hne
    rw [← hsp]
    simpa using G.degreeSpreadNum_le_card k
  · rw [minMaxDegenerateSpread_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact Nat.zero_le n

end MaximalDegenerate

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- The tetrahedron $K_4$ witnesses nonemptiness of `SimpleGraph.maxPlanarSpreadSet 4 3 k`. -/
theorem maxPlanarSpreadSet_four_three_nonempty (k : ℕ) :
    (maxPlanarSpreadSet 4 3 k).Nonempty := by
  refine ⟨(completeGraph (Fin 4)).degreeSpreadNum k,
    completeGraph (Fin 4), inferInstance, isMaximalPlanarGraph_completeGraph_fin_four, ?_, rfl⟩
  decide

/-- Exact evaluation $\mathrm{MP}(4, 3, k) = 4$ for every $k \in \mathbb{N}$. -/
theorem minMaxPlanarSpread_four_three (k : ℕ) : minMaxPlanarSpread 4 3 k = 4 :=
  minMaxPlanarSpread_eq_of_mul_add_twelve (maxPlanarSpreadSet_four_three_nonempty k) (by decide)

/-- The triangular dipyramid on `Fin 5` witnesses nonemptiness of
`SimpleGraph.maxPlanarSpreadSet 5 3 k`. -/
theorem maxPlanarSpreadSet_five_three_nonempty (k : ℕ) :
    (maxPlanarSpreadSet 5 3 k).Nonempty := by
  classical
  refine ⟨triangularDipyramidGraph.degreeSpreadNum k,
    triangularDipyramidGraph, inferInstance,
    isMaximalPlanarGraph_triangularDipyramidGraph, ?_, rfl⟩
  have hdeg3 : triangularDipyramidGraph.degree (3 : Fin 5) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : triangularDipyramidGraph.neighborFinset (3 : Fin 5) = {0, 1, 2} := by
      ext v
      simp only [mem_neighborFinset, triangularDipyramidGraph_adj, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases v <;> decide
    rw [hset]
    decide
  have hle : triangularDipyramidGraph.minDegree ≤ 3 :=
    hdeg3 ▸ triangularDipyramidGraph.minDegree_le_degree 3
  have hge : 3 ≤ triangularDipyramidGraph.minDegree :=
    isMaximalPlanarGraph_triangularDipyramidGraph.three_le_minDegree (by decide)
  omega

/-- Every complete graph on $|V| \le d + 1$ vertices is maximal $d$-degenerate. -/
theorem isMaximalDegenerateGraph_top_of_card_le {V : Type*} [Fintype V] {d : ℕ}
    (hcard : Fintype.card V ≤ d + 1) :
    (⊤ : SimpleGraph V).IsMaximalDegenerateGraph d := by
  refine ⟨?_, fun H hlt _ ↦ not_top_lt hlt⟩
  have hsub : (⊤ : SimpleGraph V).IsSubgraphDegenerate (Nat.card V - 1) :=
    isSubgraphDegenerate_card_sub_one_of_finite (⊤ : SimpleGraph V)
  have hle : Nat.card V - 1 ≤ d := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact (hsub.mono hle).isDegenerate

/-- Complete graphs on $n \le d + 1$ vertices witness nonemptiness of
`SimpleGraph.maxDegenerateSpreadSet n d k`. -/
theorem maxDegenerateSpreadSet_nonempty_of_le {n d k : ℕ} (hn : n ≤ d + 1) :
    (maxDegenerateSpreadSet n d k).Nonempty :=
  ⟨(⊤ : SimpleGraph (Fin n)).degreeSpreadNum k,
    mem_maxDegenerateSpreadSet_of_card_eq (Fintype.card_fin n)
      (isMaximalDegenerateGraph_top_of_card_le (by simpa using hn))⟩

end ConcreteWitnesses

end SimpleGraph
