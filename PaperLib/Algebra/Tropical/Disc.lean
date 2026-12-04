module

public import PaperLib.Algebra.Tropical.Amoeba
public import PaperLib.Geometry.Toric.PlanarCone
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Parametrized Tropical Discs, Area Recurrences, and $\mathbb{Z}_2$-Symmetric Amoebas

This module develops combinatorial and geometric foundations for planar parametrized tropical discs,
tropical area lower-bound recurrences, $\mathbb{Z}_2$-symmetric complex torus amoebas under the
doubling anti-holomorphic involution, and tree-halving parity for reflection-symmetric graphs:

1. **Primitive Planar Lattice Vectors and Mikhalkin Multiplicity**:
   `TropicalDisc.IsPrimitivePlanarVec v` (`Int.gcd (v 0) (v 1) = 1`) and
   `TropicalDisc.mikhalkinPairMult u₁ u₂ = (TauCeti.Toric.finTwoDet u₁ u₂).natAbs`, with cyclic
   determinant equality and edge-pair independence at any balanced trivalent vertex.
2. **Parametrized Tropical Discs in $\mathbb{R}^2$**:
   `TropicalDisc V L` bundles a finite rooted tree (`SimpleGraph.IsTree`) with vertex immersion
   `pos : V → (Fin 2 → ℝ)`, bounded edges and unbounded legs carrying primitive integral directions
   and positive integer weights, positive affine compatibility along bounded edges, and trivalence
   and balancing at non-root interior vertices. We define `tropMaslovIndex`, integer-valued
   `genTropMaslovIndex`, choice-independent `mikhalkinVertexMult`, and `discMult`, and prove global
   root-vs-leg balancing.
3. **Tropical Area Lower-Bound Recurrence**:
   `TropicalDisc.tropAreaBound a₀ hbar : ℕ → ℝ` satisfies $\lambda_0 = 0$, $\lambda_1 = a_0$, and
   $\lambda_{n+2} = \max(\lambda_{n+1}, \min(\lambda_{\lfloor (n+1)/2 \rfloor} + a_0,
   \lambda_n + \hbar))$, reducing to $\min(\lambda_{\lfloor (n+1)/2 \rfloor} + a_0,
   \lambda_n + \hbar)$ when $a_0 \le \hbar$. We prove positivity, monotonicity, universal
   recurrence domination, exponential growth, divergence to $+\infty$, and explicit energy bounds.
4. **Complex Torus Doubling Involution and Amoeba Reflection Symmetry**:
   Extending `PaperLib.Algebra.Tropical.Amoeba`, we define `Complex.torusInvolution` and
   `Complex.shiftedTorusInvolution`, prove involutivity, fixed-locus characterizations
   (`torusLog z = u`), logarithmic reflection, and amoeba point-reflection symmetry.
5. **Tree-Halving Parity and Involution Symmetry on Balanced Graphs**:
   For an involutive automorphism $\sigma : G \simeq_g G$ of a tree, we prove the fixed-vertex /
   fixed-edge dichotomy, mutual exclusivity, fixed-edge uniqueness, geometric midpoint containment
   in `segment ℝ (h c₁) (h c₂)`, vertex-cardinality parity, and automatic fixed-vertex balancing.
6. **Nontrivial Witnesses**:
   Concrete balanced tropical discs (`standardMaslovSixDisc` and `weightedSixDisc`) and explicit
   fixed and non-fixed `Complex.torusInvolution` witnesses in $(\mathbb{C}^\times)^2$.

## Main declarations

* `TropicalDisc.IsPrimitivePlanarVec`, `TropicalDisc.mikhalkinPairMult`,
  `TropicalDisc.finTwoDet_eq_of_add_add_eq_zero`, `TropicalDisc.mikhalkinPairMult_eq_of_balanced`
* `TropicalDisc`, `TropicalDisc.IncidentEdge`, `TropicalDisc.tropMaslovIndex`,
  `TropicalDisc.genTropMaslovIndex`, `TropicalDisc.mikhalkinVertexMult`,
  `TropicalDisc.mikhalkinVertexMult_eq_of_ne`, `TropicalDisc.discMult`,
  `TropicalDisc.sum_root_edgeWeightedDir_eq_sum_nonroot_legWeightedDir`
* `TropicalDisc.tropAreaBound`, `TropicalDisc.tropAreaBound_mono`,
  `TropicalDisc.tropAreaBound_pos`, `TropicalDisc.tropAreaBound_add_two_of_le`,
  `TropicalDisc.tropAreaBound_pow_two_sub_one_ge`, `TropicalDisc.tendsto_tropAreaBound_atTop`,
  `TropicalDisc.exists_lt_tropAreaBound`
* `Complex.torusInvolution`, `Complex.torusInvolution_involutive`,
  `Complex.torusLog_torusInvolution`, `Complex.torusInvolution_eq_self_iff_torusLog_eq_zero`,
  `Complex.shiftedTorusInvolution`, `Complex.shiftedTorusInvolution_involutive`,
  `Complex.torusLog_shiftedTorusInvolution`, `Complex.neg_mem_amoeba_iff_of_torusInvolution`,
  `Complex.pointReflection_mem_amoeba_iff_of_shiftedTorusInvolution`
* `SimpleGraph.IsTree.exists_fixed_vert_or_edge_of_involution`,
  `SimpleGraph.IsTree.not_fixed_vert_and_fixed_edge_of_involution`,
  `SimpleGraph.IsTree.fixed_edge_unique_of_involution`,
  `SimpleGraph.IsTree.reflection_center_dichotomy`,
  `SimpleGraph.odd_card_iff_exists_fixed_of_reflection`,
  `SimpleGraph.balanced_at_fixed_vert_of_involution`
* `TropicalDisc.standardMaslovSixDisc`, `TropicalDisc.weightedSixDisc`,
  `Complex.exists_torusInvolution_witness_fin_two`
-/

@[expose] public section

open TauCeti.Toric

/-! ### 1. Primitive planar lattice vectors and Mikhalkin multiplicity -/

namespace TropicalDisc

section PrimitiveAndMikhalkin

/-- A planar integer lattice vector $v \in \mathbb{Z}^2$ is *primitive* if its coordinates are
coprime, i.e. $\gcd(v_0, v_1) = 1$. -/
def IsPrimitivePlanarVec (v : Fin 2 → ℤ) : Prop :=
  Int.gcd (v 0) (v 1) = 1

/-- Decidability of `TropicalDisc.IsPrimitivePlanarVec`. -/
instance (v : Fin 2 → ℤ) : Decidable (IsPrimitivePlanarVec v) :=
  inferInstanceAs (Decidable (Int.gcd (v 0) (v 1) = 1))

/-- Definitional unfolding of `TropicalDisc.IsPrimitivePlanarVec`. -/
theorem isPrimitivePlanarVec_def (v : Fin 2 → ℤ) :
    IsPrimitivePlanarVec v = (Int.gcd (v 0) (v 1) = 1) := rfl

theorem isPrimitivePlanarVec_iff {v : Fin 2 → ℤ} :
    IsPrimitivePlanarVec v ↔ Int.gcd (v 0) (v 1) = 1 := Iff.rfl

/-- Every primitive planar lattice vector is nonzero. -/
theorem IsPrimitivePlanarVec.ne_zero {v : Fin 2 → ℤ} (hv : IsPrimitivePlanarVec v) : v ≠ 0 := by
  intro h0; rw [isPrimitivePlanarVec_iff, h0] at hv; simp at hv

theorem isPrimitivePlanarVec_neg_iff {v : Fin 2 → ℤ} :
    IsPrimitivePlanarVec (-v) ↔ IsPrimitivePlanarVec v := by
  simp [isPrimitivePlanarVec_iff]

/-- A scalar multiple $k \cdot v$ is primitive iff $|k| = 1$ and $v$ is primitive. -/
theorem isPrimitivePlanarVec_smul_iff {k : ℤ} {v : Fin 2 → ℤ} :
    IsPrimitivePlanarVec (k • v) ↔ k.natAbs = 1 ∧ IsPrimitivePlanarVec v := by
  simp only [isPrimitivePlanarVec_iff, Pi.smul_apply, smul_eq_mul, Int.gcd, Int.natAbs_mul,
    Nat.gcd_mul_left, mul_eq_one]

/-- The *Mikhalkin pair multiplicity* $|\det(u_1, u_2)| \in \mathbb{N}$ of two planar vectors
$u_1, u_2 \in \mathbb{Z}^2$. -/
def mikhalkinPairMult (u₁ u₂ : Fin 2 → ℤ) : ℕ :=
  (finTwoDet u₁ u₂).natAbs

/-- Definitional unfolding of `TropicalDisc.mikhalkinPairMult`. -/
theorem mikhalkinPairMult_def (u₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult u₁ u₂ = (finTwoDet u₁ u₂).natAbs := rfl

theorem mikhalkinPairMult_apply (u₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult u₁ u₂ = (finTwoDet u₁ u₂).natAbs := rfl

/-- `TropicalDisc.mikhalkinPairMult` is symmetric in its two arguments. -/
theorem mikhalkinPairMult_comm (u₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult u₁ u₂ = mikhalkinPairMult u₂ u₁ := by
  rw [mikhalkinPairMult_apply, mikhalkinPairMult_apply, finTwoDet_swap, Int.natAbs_neg]

theorem mikhalkinPairMult_self (u : Fin 2 → ℤ) : mikhalkinPairMult u u = 0 := by
  simp [mikhalkinPairMult_apply]

theorem mikhalkinPairMult_zero_left (u : Fin 2 → ℤ) : mikhalkinPairMult 0 u = 0 := by
  simp [mikhalkinPairMult_apply]

theorem mikhalkinPairMult_zero_right (u : Fin 2 → ℤ) : mikhalkinPairMult u 0 = 0 := by
  simp [mikhalkinPairMult_apply]

theorem mikhalkinPairMult_neg_left (u₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult (-u₁) u₂ = mikhalkinPairMult u₁ u₂ := by
  simp [mikhalkinPairMult_apply]

theorem mikhalkinPairMult_neg_right (u₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult u₁ (-u₂) = mikhalkinPairMult u₁ u₂ := by
  simp [mikhalkinPairMult_apply]

theorem mikhalkinPairMult_smul_left (w : ℕ) (v₁ u₂ : Fin 2 → ℤ) :
    mikhalkinPairMult ((w : ℤ) • v₁) u₂ = w * mikhalkinPairMult v₁ u₂ := by
  rw [mikhalkinPairMult_apply, mikhalkinPairMult_apply, finTwoDet_smul_left, Int.natAbs_mul,
    Int.natAbs_natCast]

theorem mikhalkinPairMult_smul_right (u₁ : Fin 2 → ℤ) (w : ℕ) (v₂ : Fin 2 → ℤ) :
    mikhalkinPairMult u₁ ((w : ℤ) • v₂) = w * mikhalkinPairMult u₁ v₂ := by
  rw [mikhalkinPairMult_apply, mikhalkinPairMult_apply, finTwoDet_smul_right, Int.natAbs_mul,
    Int.natAbs_natCast]

/-- **Cyclic Determinant Equality for Balanced Triples**: whenever $u_1 + u_2 + u_3 = 0$ in
$R^2$ (over any commutative ring $R$), $\det(u_1, u_2) = \det(u_2, u_3) = \det(u_3, u_1)$. -/
theorem finTwoDet_eq_of_add_add_eq_zero {R : Type*} [CommRing R] {u₁ u₂ u₃ : Fin 2 → R}
    (hbal : u₁ + u₂ + u₃ = 0) :
    finTwoDet u₁ u₂ = finTwoDet u₂ u₃ ∧ finTwoDet u₂ u₃ = finTwoDet u₃ u₁ := by
  have hu₃ : u₃ = -(u₁ + u₂) := eq_neg_of_add_eq_zero_right hbal
  subst hu₃
  have h12 : finTwoDet u₁ u₂ = finTwoDet u₂ (-(u₁ + u₂)) := by
    rw [finTwoDet_neg_right, finTwoDet_add_right, finTwoDet_self, add_zero, finTwoDet_swap]
  have h23 : finTwoDet u₂ (-(u₁ + u₂)) = finTwoDet (-(u₁ + u₂)) u₁ := by
    rw [← h12, finTwoDet_neg_left, finTwoDet_add_left, finTwoDet_self, zero_add, finTwoDet_swap]
  exact ⟨h12, h23⟩

/-- **Edge-Pair Independence of Mikhalkin Multiplicity**: for any balanced trivalent vertex with
$w_1 v_1 + w_2 v_2 + w_3 v_3 = 0$, $|\det(w_i v_i, w_j v_j)|$ is independent of the chosen pair.
-/
theorem mikhalkinPairMult_eq_of_balanced {w₁ w₂ w₃ : ℕ} {v₁ v₂ v₃ : Fin 2 → ℤ}
    (hbal : (w₁ : ℤ) • v₁ + (w₂ : ℤ) • v₂ + (w₃ : ℤ) • v₃ = 0) :
    mikhalkinPairMult ((w₁ : ℤ) • v₁) ((w₂ : ℤ) • v₂) =
        mikhalkinPairMult ((w₂ : ℤ) • v₂) ((w₃ : ℤ) • v₃) ∧
      mikhalkinPairMult ((w₂ : ℤ) • v₂) ((w₃ : ℤ) • v₃) =
        mikhalkinPairMult ((w₃ : ℤ) • v₃) ((w₁ : ℤ) • v₁) := by
  obtain ⟨h12, h23⟩ := finTwoDet_eq_of_add_add_eq_zero hbal
  exact ⟨congrArg Int.natAbs h12, congrArg Int.natAbs h23⟩

end PrimitiveAndMikhalkin

end TropicalDisc

/-! ### 2. Parametrized tropical discs in $\mathbb{R}^2$ -/

/-- A *parametrized planar tropical disc* $(h, T, w)$ with finite vertex set $V$ and unbounded
leg set $L$: a rooted tree `graph` on $V$ with stop `root`, unbounded legs attached by
`legAnchor : L → V`, vertex immersion `pos : V → (Fin 2 → ℝ)`, primitive integral directions and
positive weights on bounded edges and unbounded legs, positive affine compatibility along bounded
edges, and trivalence and balancing at every non-root interior vertex. -/
structure TropicalDisc (V L : Type*) [Fintype V] [Fintype L] where
  /-- Underlying bounded-edge graph on the finite vertex set `V`. -/
  graph : SimpleGraph V
  /-- The bounded-edge graph is a tree (connected and acyclic). -/
  isTree : graph.IsTree
  /-- Distinguished root (stop) vertex $x \in V$. -/
  root : V
  /-- Attachment map assigning each unbounded leg to its incident vertex. -/
  legAnchor : L → V
  /-- Immersion $h : V \to \mathbb{R}^2$ of the vertices into the plane. -/
  pos : V → (Fin 2 → ℝ)
  /-- Primitive integral direction pointing from `u` to `w` along a bounded edge `{u, w}`. -/
  edgeDir : V → V → (Fin 2 → ℤ)
  /-- Positive integer weight assigned to each bounded edge `{u, w}`. -/
  edgeWeight : V → V → ℕ
  /-- Every bounded edge direction is a primitive vector in $\mathbb{Z}^2$. -/
  edgeDir_primitive :
    ∀ ⦃u w : V⦄, graph.Adj u w → TropicalDisc.IsPrimitivePlanarVec (edgeDir u w)
  /-- Reversing a bounded edge negates its direction vector. -/
  edgeDir_symm : ∀ ⦃u w : V⦄, graph.Adj u w → edgeDir w u = -edgeDir u w
  /-- Every bounded edge carries a strictly positive integer weight. -/
  edgeWeight_pos : ∀ ⦃u w : V⦄, graph.Adj u w → 0 < edgeWeight u w
  /-- Bounded edge weights are symmetric in the two endpoints. -/
  edgeWeight_symm : ∀ ⦃u w : V⦄, graph.Adj u w → edgeWeight w u = edgeWeight u w
  /-- Immersion compatibility: every bounded edge embeds as a positive-length affine segment. -/
  edge_immersion : ∀ ⦃u w : V⦄, graph.Adj u w →
    ∃ t : ℝ, 0 < t ∧ pos w - pos u = t • intCastVec (edgeDir u w)
  /-- Primitive integral outward direction vector of each unbounded leg. -/
  legDir : L → (Fin 2 → ℤ)
  /-- Positive integer weight of each unbounded leg. -/
  legWeight : L → ℕ
  /-- Every unbounded leg direction is a primitive vector in $\mathbb{Z}^2$. -/
  legDir_primitive : ∀ l : L, TropicalDisc.IsPrimitivePlanarVec (legDir l)
  /-- Every unbounded leg carries a strictly positive integer weight. -/
  legWeight_pos : ∀ l : L, 0 < legWeight l
  /-- Every non-root interior vertex has total valence $3$. -/
  trivalent : ∀ v : V, v ≠ root →
    Nat.card {w : V // graph.Adj v w} + Nat.card {l : L // legAnchor l = v} = 3
  /-- Balancing condition at every non-root interior vertex. -/
  balanced : ∀ v : V, v ≠ root →
    (∑ᶠ w : {w : V // graph.Adj v w}, (edgeWeight v w.1 : ℤ) • edgeDir v w.1) +
      (∑ᶠ l : {l : L // legAnchor l = v}, (legWeight l.1 : ℤ) • legDir l.1) = 0

namespace TropicalDisc

section BasicAPI

variable {V L : Type*} [Fintype V] [Fintype L]

/-- The stop point $h(x) \in \mathbb{R}^2$ at the root of the tropical disc `T`. -/
def stop (T : TropicalDisc V L) : Fin 2 → ℝ := T.pos T.root

/-- Definitional unfolding of `TropicalDisc.stop`. -/
theorem stop_def (T : TropicalDisc V L) : T.stop = T.pos T.root := rfl

@[simp, grind =] theorem stop_apply (T : TropicalDisc V L) (i : Fin 2) :
    T.stop i = T.pos T.root i := rfl

/-- Adjacent vertices of a parametrized tropical disc map to distinct points of $\mathbb{R}^2$. -/
theorem pos_ne_of_adj (T : TropicalDisc V L) {u w : V} (hadj : T.graph.Adj u w) :
    T.pos u ≠ T.pos w := by
  intro heq
  obtain ⟨t, ht, hseg⟩ := T.edge_immersion hadj
  rw [heq, sub_self] at hseg
  have hvec : intCastVec (T.edgeDir u w) = 0 :=
    (smul_eq_zero.mp hseg.symm).resolve_left ht.ne'
  exact (T.edgeDir_primitive hadj).ne_zero (intCastVec_eq_zero_iff.mp hvec)

/-- Half-edges incident to a vertex `v`: bounded neighbor edges (`Sum.inl`) and legs (`Sum.inr`).
-/
abbrev IncidentEdge (T : TropicalDisc V L) (v : V) : Type _ :=
  {w : V // T.graph.Adj v w} ⊕ {l : L // T.legAnchor l = v}

/-- Outward primitive integral direction vector of an incident half-edge at `v`. -/
def incidentDir (T : TropicalDisc V L) (v : V) : T.IncidentEdge v → (Fin 2 → ℤ)
  | Sum.inl w => T.edgeDir v w.1
  | Sum.inr l => T.legDir l.1

@[simp, grind =] theorem incidentDir_inl (T : TropicalDisc V L) (v : V)
    (w : {w : V // T.graph.Adj v w}) : T.incidentDir v (Sum.inl w) = T.edgeDir v w.1 := rfl

@[simp, grind =] theorem incidentDir_inr (T : TropicalDisc V L) (v : V)
    (l : {l : L // T.legAnchor l = v}) : T.incidentDir v (Sum.inr l) = T.legDir l.1 := rfl

/-- Positive integer weight of an incident half-edge at `v`. -/
def incidentWeight (T : TropicalDisc V L) (v : V) : T.IncidentEdge v → ℕ
  | Sum.inl w => T.edgeWeight v w.1
  | Sum.inr l => T.legWeight l.1

@[simp, grind =] theorem incidentWeight_inl (T : TropicalDisc V L) (v : V)
    (w : {w : V // T.graph.Adj v w}) : T.incidentWeight v (Sum.inl w) = T.edgeWeight v w.1 := rfl

@[simp, grind =] theorem incidentWeight_inr (T : TropicalDisc V L) (v : V)
    (l : {l : L // T.legAnchor l = v}) : T.incidentWeight v (Sum.inr l) = T.legWeight l.1 := rfl

/-- Weighted outward integral direction vector $w(e) v(e) \in \mathbb{Z}^2$ of `e` at `v`. -/
def incidentWeightedDir (T : TropicalDisc V L) (v : V) (e : T.IncidentEdge v) : Fin 2 → ℤ :=
  (T.incidentWeight v e : ℤ) • T.incidentDir v e

/-- Definitional unfolding of `TropicalDisc.incidentWeightedDir`. -/
theorem incidentWeightedDir_def (T : TropicalDisc V L) (v : V) (e : T.IncidentEdge v) :
    T.incidentWeightedDir v e = (T.incidentWeight v e : ℤ) • T.incidentDir v e := rfl

@[simp, grind =] theorem incidentWeightedDir_inl (T : TropicalDisc V L) (v : V)
    (w : {w : V // T.graph.Adj v w}) :
    T.incidentWeightedDir v (Sum.inl w) = (T.edgeWeight v w.1 : ℤ) • T.edgeDir v w.1 := rfl

@[simp, grind =] theorem incidentWeightedDir_inr (T : TropicalDisc V L) (v : V)
    (l : {l : L // T.legAnchor l = v}) :
    T.incidentWeightedDir v (Sum.inr l) = (T.legWeight l.1 : ℤ) • T.legDir l.1 := rfl

/-- Every incident half-edge has primitive integral direction. -/
theorem incidentDir_primitive (T : TropicalDisc V L) (v : V) (e : T.IncidentEdge v) :
    IsPrimitivePlanarVec (T.incidentDir v e) := by
  cases e with
  | inl w => exact T.edgeDir_primitive w.2
  | inr l => exact T.legDir_primitive l.1

/-- Every incident half-edge carries a strictly positive integer weight. -/
theorem incidentWeight_pos (T : TropicalDisc V L) (v : V) (e : T.IncidentEdge v) :
    0 < T.incidentWeight v e := by
  cases e with
  | inl w => exact T.edgeWeight_pos w.2
  | inr l => exact T.legWeight_pos l.1

/-- Every non-root interior vertex has exactly $3$ incident half-edges. -/
theorem card_incidentEdge_eq_three (T : TropicalDisc V L) {v : V} (hv : v ≠ T.root) :
    Nat.card (T.IncidentEdge v) = 3 := by
  rw [Nat.card_sum]; exact T.trivalent v hv

/-- Unified half-edge balancing identity at every non-root interior vertex. -/
theorem sum_incidentWeightedDir_eq_zero (T : TropicalDisc V L) {v : V} (hv : v ≠ T.root) :
    ∑ᶠ e : T.IncidentEdge v, T.incidentWeightedDir v e = 0 := by
  classical
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  have hbal := T.balanced v hv
  rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hbal

private theorem sum_subtype_eq_filter {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (g : α → M) :
    (∑ a : {a : α // p a}, g a.1) = ∑ a ∈ Finset.univ.filter p, g a :=
  (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) g).symm

/-- **Global Root-vs-Leg Balancing**: summing the local balancing relations over all non-root
vertices cancels every interior bounded edge pairwise, equating the weighted sum of bounded edges
leaving the root to the weighted sum of all unbounded legs anchored at non-root vertices. -/
theorem sum_root_edgeWeightedDir_eq_sum_nonroot_legWeightedDir (T : TropicalDisc V L) :
    (∑ᶠ w : {w : V // T.graph.Adj T.root w},
        (T.edgeWeight T.root w.1 : ℤ) • T.edgeDir T.root w.1) =
      ∑ᶠ l : {l : L // T.legAnchor l ≠ T.root},
        (T.legWeight l.1 : ℤ) • T.legDir l.1 := by
  classical
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let f : V → V → (Fin 2 → ℤ) := fun u w ↦
    if T.graph.Adj u w then (T.edgeWeight u w : ℤ) • T.edgeDir u w else 0
  have hf_skew : ∀ u w, f w u = -f u w := fun u w ↦ by
    by_cases h : T.graph.Adj u w
    · have h' : T.graph.Adj w u := h.symm
      simp only [f, h, h', ↓reduceIte, T.edgeWeight_symm h, T.edgeDir_symm h, smul_neg]
    · simp [f, h, show ¬ T.graph.Adj w u from fun hwu ↦ h hwu.symm]
  have hsum_bal :
      (∑ v ∈ Finset.univ.erase T.root,
          ((∑ w : {w : V // T.graph.Adj v w}, (T.edgeWeight v w.1 : ℤ) • T.edgeDir v w.1) +
            (∑ l : {l : L // T.legAnchor l = v}, (T.legWeight l.1 : ℤ) • T.legDir l.1))) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hbal := T.balanced v (Finset.ne_of_mem_erase hv)
    rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hbal
  rw [Finset.sum_add_distrib] at hsum_bal
  have hedge_rewrite :
      (∑ v ∈ Finset.univ.erase T.root,
          ∑ w : {w : V // T.graph.Adj v w}, (T.edgeWeight v w.1 : ℤ) • T.edgeDir v w.1) =
        (∑ v ∈ Finset.univ.erase T.root, ∑ w ∈ Finset.univ.erase T.root, f v w) +
          ∑ v ∈ Finset.univ.erase T.root, f v T.root := by
    have hinner : ∀ v ∈ Finset.univ.erase T.root,
        (∑ w : {w : V // T.graph.Adj v w}, (T.edgeWeight v w.1 : ℤ) • T.edgeDir v w.1) =
          (∑ w ∈ Finset.univ.erase T.root, f v w) + f v T.root := fun v _ ↦ by
      rw [sum_subtype_eq_filter (fun w ↦ T.graph.Adj v w)
          (fun w ↦ (T.edgeWeight v w : ℤ) • T.edgeDir v w), Finset.sum_filter]
      exact (Finset.sum_erase_add Finset.univ (fun w ↦ f v w) (Finset.mem_univ T.root)).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hint_zero :
      (∑ v ∈ Finset.univ.erase T.root, ∑ w ∈ Finset.univ.erase T.root, f v w) = 0 := by
    have hswap :
        (∑ v ∈ Finset.univ.erase T.root, ∑ w ∈ Finset.univ.erase T.root, f v w) =
          -(∑ v ∈ Finset.univ.erase T.root, ∑ w ∈ Finset.univ.erase T.root, f v w) := by
      calc
        ∑ v ∈ Finset.univ.erase T.root, ∑ w ∈ Finset.univ.erase T.root, f v w
            = ∑ w ∈ Finset.univ.erase T.root, ∑ v ∈ Finset.univ.erase T.root, f v w :=
              Finset.sum_comm
        _ = ∑ w ∈ Finset.univ.erase T.root, ∑ v ∈ Finset.univ.erase T.root, -f w v := by
              refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              rw [hf_skew v w]; simp
        _ = -(∑ w ∈ Finset.univ.erase T.root, ∑ v ∈ Finset.univ.erase T.root, f w v) := by
              simp [Finset.sum_neg_distrib]
    ext i; have hi := congrFun hswap i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega
  have hroot_sum :
      (∑ v ∈ Finset.univ.erase T.root, f v T.root) =
        -(∑ w : {w : V // T.graph.Adj T.root w},
            (T.edgeWeight T.root w.1 : ℤ) • T.edgeDir T.root w.1) := by
    have hself : f T.root T.root = 0 := by simp [f]
    rw [← add_zero (∑ v ∈ Finset.univ.erase T.root, f v T.root), ← hself,
      Finset.sum_erase_add Finset.univ (fun v ↦ f v T.root) (Finset.mem_univ T.root)]
    have hneg : (∑ v : V, f v T.root) = -(∑ v : V, f T.root v) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ ↦ hf_skew T.root v
    rw [hneg, sum_subtype_eq_filter (fun w ↦ T.graph.Adj T.root w)
      (fun w ↦ (T.edgeWeight T.root w : ℤ) • T.edgeDir T.root w), Finset.sum_filter]
  have hleg_sum :
      (∑ v ∈ Finset.univ.erase T.root,
          ∑ l : {l : L // T.legAnchor l = v}, (T.legWeight l.1 : ℤ) • T.legDir l.1) =
        ∑ l : {l : L // T.legAnchor l ≠ T.root}, (T.legWeight l.1 : ℤ) • T.legDir l.1 := by
    let lg : L → (Fin 2 → ℤ) := fun l ↦ (T.legWeight l : ℤ) • T.legDir l
    change (∑ v ∈ Finset.univ.erase T.root, ∑ l : {l : L // T.legAnchor l = v}, lg l.1) =
      ∑ l : {l : L // T.legAnchor l ≠ T.root}, lg l.1
    rw [sum_subtype_eq_filter (fun l ↦ T.legAnchor l ≠ T.root) lg]
    simp_rw [sum_subtype_eq_filter _ lg]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase T.root)
      (g := T.legAnchor) (s := Finset.univ.filter (fun l : L ↦ T.legAnchor l ≠ T.root))
      (fun l hl ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hl).2, Finset.mem_univ _⟩)]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlv ↦ ⟨hlv ▸ Finset.ne_of_mem_erase hv, hlv⟩, fun ⟨_, hlv⟩ ↦ hlv⟩
  rw [hedge_rewrite, hint_zero, zero_add, hroot_sum, hleg_sum] at hsum_bal
  exact eq_of_neg_add_eq_zero hsum_bal

/-! #### Tropical Maslov index and generalized Maslov index -/

/-- The *tropical Maslov index* $\mathrm{MI}(T) = 2 \sum_{e \text{ unbdd}} w(e) \in \mathbb{N}$ of
a parametrized tropical disc. -/
def tropMaslovIndex (T : TropicalDisc V L) : ℕ :=
  2 * ∑ l : L, T.legWeight l

/-- Definitional unfolding of `TropicalDisc.tropMaslovIndex`. -/
theorem tropMaslovIndex_def (T : TropicalDisc V L) :
    T.tropMaslovIndex = 2 * ∑ l : L, T.legWeight l := rfl

/-- The tropical Maslov index is always an even natural number. -/
theorem even_tropMaslovIndex (T : TropicalDisc V L) : Even T.tropMaslovIndex :=
  ⟨∑ l : L, T.legWeight l, by rw [tropMaslovIndex_def, two_mul]⟩

/-- Since each leg has positive weight, `2 * |L| ≤ T.tropMaslovIndex`. -/
theorem two_mul_card_le_tropMaslovIndex (T : TropicalDisc V L) :
    2 * Fintype.card L ≤ T.tropMaslovIndex := by
  rw [tropMaslovIndex_def]
  have hsum : Fintype.card L ≤ ∑ l : L, T.legWeight l :=
    (Finset.card_univ (α := L) ▸ by simp : Fintype.card L = ∑ _l : L, 1).trans_le
      (Finset.sum_le_sum fun l _ ↦ T.legWeight_pos l)
  omega

/-- The integer-valued *generalized Maslov index*
$\mathrm{MI}'(T, \ell) = 2 \sum_{e \text{ unbdd}} w(e) - 2 \ell \in \mathbb{Z}$ with $\ell$ point
constraints, using $\mathbb{Z}$ to avoid natural-number truncated subtraction. -/
def genTropMaslovIndex (T : TropicalDisc V L) (l : ℕ) : ℤ :=
  (T.tropMaslovIndex : ℤ) - 2 * (l : ℤ)

/-- Definitional unfolding of `TropicalDisc.genTropMaslovIndex`. -/
theorem genTropMaslovIndex_def (T : TropicalDisc V L) (l : ℕ) :
    T.genTropMaslovIndex l = (T.tropMaslovIndex : ℤ) - 2 * (l : ℤ) := rfl

@[simp, grind =] theorem genTropMaslovIndex_zero (T : TropicalDisc V L) :
    T.genTropMaslovIndex 0 = (T.tropMaslovIndex : ℤ) := by
  simp [genTropMaslovIndex_def]

/-- Incrementing the number of point constraints decreases `genTropMaslovIndex` by `2`. -/
theorem genTropMaslovIndex_succ (T : TropicalDisc V L) (l : ℕ) :
    T.genTropMaslovIndex (l + 1) = T.genTropMaslovIndex l - 2 := by
  simp only [genTropMaslovIndex_def, Nat.cast_add, Nat.cast_one]; ring

/-- Adding `l₂` further point constraints decreases `genTropMaslovIndex` by `2 * l₂`. -/
theorem genTropMaslovIndex_add (T : TropicalDisc V L) (l₁ l₂ : ℕ) :
    T.genTropMaslovIndex (l₁ + l₂) = T.genTropMaslovIndex l₁ - 2 * (l₂ : ℤ) := by
  simp only [genTropMaslovIndex_def, Nat.cast_add]; ring

/-- `genTropMaslovIndex` is antitone in the number of point constraints. -/
theorem genTropMaslovIndex_anti (T : TropicalDisc V L) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    T.genTropMaslovIndex l₂ ≤ T.genTropMaslovIndex l₁ := by
  simp only [genTropMaslovIndex_def]; omega

/-- The generalized Maslov index is always an even integer. -/
theorem even_genTropMaslovIndex (T : TropicalDisc V L) (l : ℕ) :
    Even (T.genTropMaslovIndex l) := by
  refine ⟨((∑ e : L, T.legWeight e : ℕ) : ℤ) - (l : ℤ), ?_⟩
  simp only [genTropMaslovIndex_def, tropMaslovIndex_def, Nat.cast_mul, Nat.cast_ofNat]; ring

/-! #### Mikhalkin vertex multiplicity and disc multiplicity -/

/-- The *Mikhalkin vertex multiplicity* $\mathrm{Mult}_v(T) \in \mathbb{N}$ at a vertex $v$ of `T`.
At every non-root interior vertex $v \ne x$, `mikhalkinVertexMult_eq_of_ne` proves this equals
`mikhalkinPairMult (T.incidentWeightedDir v e₁) (T.incidentWeightedDir v e₂)` for any distinct
incident half-edges $e_1 \ne e_2$. -/
noncomputable def mikhalkinVertexMult (T : TropicalDisc V L) (v : V) : ℕ := by
  classical
  exact if h : Nonempty (Fin 3 ≃ T.IncidentEdge v) then
    let σ := Classical.choice h
    mikhalkinPairMult (T.incidentWeightedDir v (σ 0)) (T.incidentWeightedDir v (σ 1))
  else 0

private theorem mikhalkinPairMult_eq_of_finThree_sum_zero {u : Fin 3 → (Fin 2 → ℤ)}
    (hsum : u 0 + u 1 + u 2 = 0) {i j : Fin 3} (hij : i ≠ j) :
    mikhalkinPairMult (u i) (u j) = mikhalkinPairMult (u 0) (u 1) := by
  obtain ⟨h12, h23⟩ := finTwoDet_eq_of_add_add_eq_zero hsum
  have hm12 : mikhalkinPairMult (u 0) (u 1) = mikhalkinPairMult (u 1) (u 2) :=
    congrArg Int.natAbs h12
  have hm23 : mikhalkinPairMult (u 1) (u 2) = mikhalkinPairMult (u 2) (u 0) :=
    congrArg Int.natAbs h23
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · exact (mikhalkinPairMult_comm _ _).trans (hm12.trans hm23).symm
  · exact mikhalkinPairMult_comm _ _
  · exact (hij rfl).elim
  · exact hm12.symm
  · exact (hm12.trans hm23).symm
  · exact (mikhalkinPairMult_comm _ _).trans hm12.symm
  · exact (hij rfl).elim

/-- **Choice-Independent Mikhalkin Vertex Multiplicity**: at every non-root vertex $v \ne x$ and
for every pair of distinct incident half-edges $e_1 \ne e_2$ at $v$, `T.mikhalkinVertexMult v`
equals `mikhalkinPairMult (T.incidentWeightedDir v e₁) (T.incidentWeightedDir v e₂)`. -/
theorem mikhalkinVertexMult_eq_of_ne (T : TropicalDisc V L) {v : V} (hv : v ≠ T.root)
    {e₁ e₂ : T.IncidentEdge v} (hne : e₁ ≠ e₂) :
    T.mikhalkinVertexMult v =
      mikhalkinPairMult (T.incidentWeightedDir v e₁) (T.incidentWeightedDir v e₂) := by
  classical
  have hcard : Fintype.card (T.IncidentEdge v) = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact T.card_incidentEdge_eq_three hv
  have hne_equiv : Nonempty (Fin 3 ≃ T.IncidentEdge v) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hdef : T.mikhalkinVertexMult v =
      mikhalkinPairMult (T.incidentWeightedDir v (Classical.choice hne_equiv 0))
        (T.incidentWeightedDir v (Classical.choice hne_equiv 1)) := by
    simp only [mikhalkinVertexMult, hne_equiv, ↓reduceDIte]
  rw [hdef]
  set σ : Fin 3 ≃ T.IncidentEdge v := Classical.choice hne_equiv
  have hsum : T.incidentWeightedDir v (σ 0) + T.incidentWeightedDir v (σ 1) +
      T.incidentWeightedDir v (σ 2) = 0 := by
    have hbal := T.sum_incidentWeightedDir_eq_zero hv
    rwa [finsum_eq_sum_of_fintype, ← Equiv.sum_comp σ, Fin.sum_univ_three] at hbal
  have hmain :=
    mikhalkinPairMult_eq_of_finThree_sum_zero (u := fun i ↦ T.incidentWeightedDir v (σ i)) hsum
      (fun h ↦ hne (σ.symm.injective h))
  simpa using hmain.symm

/-- The *Mikhalkin multiplicity* $\mathrm{Mult}(T) = \prod_{v \in V \setminus \{x\}}
\mathrm{Mult}_v(T) \in \mathbb{N}$ of a parametrized tropical disc. -/
noncomputable def discMult (T : TropicalDisc V L) : ℕ :=
  ∏ᶠ v : {v : V // v ≠ T.root}, T.mikhalkinVertexMult v.1

/-- Definitional unfolding of `TropicalDisc.discMult`. -/
theorem discMult_def (T : TropicalDisc V L) :
    T.discMult = ∏ᶠ v : {v : V // v ≠ T.root}, T.mikhalkinVertexMult v.1 := rfl

/-- Finite-product evaluation of `TropicalDisc.discMult` over `Finset.univ.erase T.root`. -/
theorem discMult_eq_prod [DecidableEq V] (T : TropicalDisc V L) :
    T.discMult = ∏ v ∈ Finset.univ.erase T.root, T.mikhalkinVertexMult v := by
  rw [discMult_def, finprod_eq_prod_of_fintype]
  exact (Finset.prod_subtype (Finset.univ.erase T.root)
    (fun _ ↦ by simp) (fun v ↦ T.mikhalkinVertexMult v)).symm

end BasicAPI

/-! ### 3. Tropical area lower-bound recurrence -/

section AreaRecurrence

/-- Monotone tropical area lower-bound recurrence $\lambda(a_0, \hbar) : \mathbb{N} \to \mathbb{R}$
governing tropical Gromov compactness: $\lambda_0 = 0$, $\lambda_1 = a_0$, and
$\lambda_{n+2} = \max(\lambda_{n+1}, \min(\lambda_{\lfloor (n+1)/2 \rfloor} + a_0,
\lambda_n + \hbar))$. When $0 \le a_0 \le \hbar$, `tropAreaBound_add_two_of_le` shows the outer
`max` is redundant. -/
def tropAreaBound (a₀ hbar : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a₀
  | n + 2 =>
    max (tropAreaBound a₀ hbar (n + 1))
      (min (tropAreaBound a₀ hbar ((n + 1) / 2) + a₀) (tropAreaBound a₀ hbar n + hbar))
termination_by n => n

@[simp] theorem tropAreaBound_zero (a₀ hbar : ℝ) : tropAreaBound a₀ hbar 0 = 0 := by
  rw [tropAreaBound]

@[simp] theorem tropAreaBound_one (a₀ hbar : ℝ) : tropAreaBound a₀ hbar 1 = a₀ := by
  rw [tropAreaBound]

/-- Recurrence equation for `tropAreaBound` at `n + 2`. -/
theorem tropAreaBound_add_two (a₀ hbar : ℝ) (n : ℕ) :
    tropAreaBound a₀ hbar (n + 2) =
      max (tropAreaBound a₀ hbar (n + 1))
        (min (tropAreaBound a₀ hbar ((n + 1) / 2) + a₀) (tropAreaBound a₀ hbar n + hbar)) := by
  rw [tropAreaBound]

/-- Lower-bound inequality at `n + 2` for `tropAreaBound`. -/
theorem min_le_tropAreaBound_add_two (a₀ hbar : ℝ) (n : ℕ) :
    min (tropAreaBound a₀ hbar ((n + 1) / 2) + a₀) (tropAreaBound a₀ hbar n + hbar) ≤
      tropAreaBound a₀ hbar (n + 2) := by
  rw [tropAreaBound_add_two]; exact le_max_right _ _

/-- Single-step monotonicity `λ_n ≤ λ_{n+1}` whenever `0 ≤ a₀`. -/
theorem tropAreaBound_mono_succ {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbar : ℝ) (n : ℕ) :
    tropAreaBound a₀ hbar n ≤ tropAreaBound a₀ hbar (n + 1) := by
  cases n with
  | zero => simpa using ha₀
  | succ m => rw [tropAreaBound_add_two]; exact le_max_left _ _

/-- Global monotonicity of `tropAreaBound a₀ hbar` whenever $0 \le a_0$. -/
theorem tropAreaBound_mono {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbar : ℝ) :
    Monotone (tropAreaBound a₀ hbar) :=
  monotone_nat_of_le_succ (tropAreaBound_mono_succ ha₀ hbar)

/-- Nonnegativity of `tropAreaBound a₀ hbar` whenever `0 ≤ a₀`. -/
theorem tropAreaBound_nonneg {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbar : ℝ) (n : ℕ) :
    0 ≤ tropAreaBound a₀ hbar n := by
  simpa using tropAreaBound_mono ha₀ hbar (Nat.zero_le n)

/-- Strict positivity $0 < \lambda_n$ for every $n \ge 1$ whenever $0 < a_0$. -/
theorem tropAreaBound_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (hbar : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < tropAreaBound a₀ hbar n :=
  ha₀.trans_le (by simpa using tropAreaBound_mono ha₀.le hbar hn)

/-- Whenever $0 \le a_0 \le \hbar$, the raw recurrence
$\min(\lambda_{\lfloor (n+1)/2 \rfloor} + a_0, \lambda_n + \hbar)$ is already monotone, so
`tropAreaBound` satisfies $\lambda_{n+2} = \min(\lambda_{\lfloor (n+1)/2 \rfloor} + a_0,
\lambda_n + \hbar)$. -/
theorem tropAreaBound_add_two_of_le {a₀ hbar : ℝ} (ha₀ : 0 ≤ a₀) (hle : a₀ ≤ hbar) (n : ℕ) :
    tropAreaBound a₀ hbar (n + 2) =
      min (tropAreaBound a₀ hbar ((n + 1) / 2) + a₀) (tropAreaBound a₀ hbar n + hbar) := by
  have hstep : ∀ k, tropAreaBound a₀ hbar (k + 1) ≤
      min (tropAreaBound a₀ hbar ((k + 1) / 2) + a₀) (tropAreaBound a₀ hbar k + hbar) := by
    intro k
    induction k with
    | zero =>
      simp only [tropAreaBound_one, Nat.reduceDiv, tropAreaBound_zero, zero_add]
      exact le_min le_rfl hle
    | succ m ih =>
      rw [tropAreaBound_add_two, max_eq_right ih]
      have hmono := tropAreaBound_mono ha₀ hbar
      have h1 := hmono (Nat.div_le_div_right (c := 2) (by omega : m + 1 ≤ m + 1 + 1))
      have h2 := hmono (Nat.le_succ m)
      exact le_min
        (le_trans (min_le_left _ _) (add_le_add_left h1 a₀))
        (le_trans (min_le_right _ _) (add_le_add_left h2 hbar))
  rw [tropAreaBound_add_two, max_eq_right (hstep n)]

/-- Universal lower-bound property: any sequence $A : \mathbb{N} \to \mathbb{R}$ satisfying the
tropical disc area inequalities is bounded below by `tropAreaBound a₀ hbar`. -/
theorem tropAreaBound_le_of_recurrence {a₀ hbar : ℝ} {A : ℕ → ℝ}
    (h0 : 0 ≤ A 0) (h1 : a₀ ≤ A 1)
    (hmono : ∀ n, A (n + 1) ≤ A (n + 2))
    (hrec : ∀ n, min (A ((n + 1) / 2) + a₀) (A n + hbar) ≤ A (n + 2)) (n : ℕ) :
    tropAreaBound a₀ hbar n ≤ A n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | m + 2 =>
      rw [tropAreaBound_add_two]
      refine max_le ((ih (m + 1) (by omega)).trans (hmono m)) ?_
      have hih1 := ih ((m + 1) / 2) (by omega)
      have hih2 := ih m (by omega)
      exact (le_min
        (le_trans (min_le_left _ _) (add_le_add_left hih1 a₀))
        (le_trans (min_le_right _ _) (add_le_add_left hih2 hbar))).trans (hrec m)

/-- Doubling increment: for every $k \ge 1$ and $0 \le a_0$,
$\lambda_k + \min(a_0, \hbar) \le \lambda_{2k + 1}$. -/
theorem tropAreaBound_two_mul_add_one_ge {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbar : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    tropAreaBound a₀ hbar k + min a₀ hbar ≤ tropAreaBound a₀ hbar (2 * k + 1) := by
  have heq : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  have hdiv : ((2 * k - 1) + 1) / 2 = k := by omega
  rw [heq]
  have hmin := min_le_tropAreaBound_add_two a₀ hbar (2 * k - 1)
  rw [hdiv] at hmin
  have hmono := tropAreaBound_mono ha₀ hbar (by omega : k ≤ 2 * k - 1)
  exact (le_min
    (add_le_add_right (min_le_left a₀ hbar) (tropAreaBound a₀ hbar k))
    (add_le_add hmono (min_le_right a₀ hbar))).trans hmin

/-- Explicit logarithmic growth bound: $a_0 + m \min(a_0, \hbar) \le \lambda_{2^{m+1} - 1}$. -/
theorem tropAreaBound_pow_two_sub_one_ge {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbar : ℝ) (m : ℕ) :
    a₀ + (m : ℝ) * min a₀ hbar ≤ tropAreaBound a₀ hbar (2 ^ (m + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_ge : 1 ≤ 2 ^ (m + 1) - 1 := by
      have : 2 ≤ 2 ^ (m + 1) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hidx : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ']; omega
    rw [hidx]
    calc
      a₀ + ((m + 1 : ℕ) : ℝ) * min a₀ hbar
          = (a₀ + (m : ℝ) * min a₀ hbar) + min a₀ hbar := by push_cast; ring
      _ ≤ tropAreaBound a₀ hbar (2 ^ (m + 1) - 1) + min a₀ hbar := add_le_add ih le_rfl
      _ ≤ tropAreaBound a₀ hbar (2 * (2 ^ (m + 1) - 1) + 1) :=
            tropAreaBound_two_mul_add_one_ge ha₀ hbar hpow_ge

/-- **Divergence of the Tropical Area Recurrence**: whenever $a_0 > 0$ and $\hbar > 0$,
`tropAreaBound a₀ hbar n → +∞` as $n \to \infty$. -/
theorem tendsto_tropAreaBound_atTop {a₀ hbar : ℝ} (ha₀ : 0 < a₀) (hhbar : 0 < hbar) :
    Filter.Tendsto (tropAreaBound a₀ hbar) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro E
  set δ : ℝ := min a₀ hbar
  have hδ : 0 < δ := lt_min ha₀ hhbar
  obtain ⟨m, hm⟩ := exists_nat_gt ((E - a₀) / δ)
  refine ⟨2 ^ (m + 1) - 1, fun n hn ↦ ?_⟩
  have hEm : E < a₀ + (m : ℝ) * δ := by have h1 := (div_lt_iff₀ hδ).mp hm; linarith
  exact hEm.le.trans
    ((tropAreaBound_pow_two_sub_one_ge ha₀.le hbar m).trans (tropAreaBound_mono ha₀.le hbar hn))

/-- **Explicit Energy-to-Vertex Bound**: for any $a_0 > 0$, $\hbar > 0$, and $E \in \mathbb{R}$,
there exists $N \in \mathbb{N}$ such that $E < \lambda_n(a_0, \hbar)$ for all $n \ge N$. -/
theorem exists_lt_tropAreaBound {a₀ hbar : ℝ} (ha₀ : 0 < a₀) (hhbar : 0 < hbar) (E : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → E < tropAreaBound a₀ hbar n := by
  obtain ⟨N, hN⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_tropAreaBound_atTop ha₀ hhbar)) (E + 1)
  exact ⟨N, fun n hn ↦ by linarith [hN n hn]⟩

end AreaRecurrence

end TropicalDisc

/-! ### 4. Complex torus doubling involution and amoeba reflection symmetry -/

namespace Complex

section TorusInvolution

variable {ι : Type*}

/-- The *complex torus doubling anti-holomorphic involution*
$\sigma(z)_i = (\overline{z_i})^{-1}$ on $\mathbb{C}^\iota$. -/
noncomputable def torusInvolution (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ (star (z i))⁻¹

/-- Definitional unfolding of `Complex.torusInvolution`. -/
theorem torusInvolution_def (z : ι → ℂ) :
    torusInvolution z = fun i ↦ (star (z i))⁻¹ := rfl

@[simp, grind =] theorem torusInvolution_apply (z : ι → ℂ) (i : ι) :
    torusInvolution z i = (star (z i))⁻¹ := rfl

@[simp] theorem torusInvolution_one : torusInvolution (1 : ι → ℂ) = 1 := by
  ext i; simp

/-- `Complex.torusInvolution` preserves `Complex.algebraicTorus ι`. -/
theorem torusInvolution_mem_algebraicTorus {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    torusInvolution z ∈ algebraicTorus ι :=
  fun i ↦ inv_ne_zero (star_ne_zero.mpr (hz i))

@[grind =] theorem torusInvolution_mem_algebraicTorus_iff {z : ι → ℂ} :
    torusInvolution z ∈ algebraicTorus ι ↔ z ∈ algebraicTorus ι := by
  simp [mem_algebraicTorus_iff]

/-- Coordinatewise product of `star z` and `torusInvolution z` is `1` on `algebraicTorus ι`. -/
theorem star_mul_torusInvolution {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    star z * torusInvolution z = 1 := by
  ext i; exact mul_inv_cancel₀ (star_ne_zero.mpr (hz i))

@[simp] theorem torusInvolution_involutive (z : ι → ℂ) :
    torusInvolution (torusInvolution z) = z := by
  ext i; simp [torusInvolution_apply]

/-- On `algebraicTorus ι`, `torusInvolution` negates `torusLog`. -/
theorem torusLog_torusInvolution {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    torusLog (torusInvolution z) = -torusLog z := by
  have hstar : star z ∈ algebraicTorus ι := fun i ↦ star_ne_zero.mpr (hz i)
  have hsum := congrArg torusLog (star_mul_torusInvolution hz)
  rw [torusLog_mul hstar (torusInvolution_mem_algebraicTorus hz), torusLog_one] at hsum
  have hlog_star : torusLog (star z) = torusLog z := by ext i; simp
  rw [hlog_star] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- On `algebraicTorus ι`, a point is fixed by `torusInvolution` iff every coordinate has unit
modulus. -/
theorem torusInvolution_eq_self_iff_norm_eq_one {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    torusInvolution z = z ↔ ∀ i, ‖z i‖ = 1 := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hstar_ne : star (z i) ≠ 0 := star_ne_zero.mpr (hz i)
  constructor
  · intro h
    have hmul : z i * star (z i) = 1 := by
      calc z i * star (z i) = torusInvolution z i * star (z i) := by rw [h]
        _ = 1 := inv_mul_cancel₀ hstar_ne
    have hnorm : ‖z i‖ * ‖z i‖ = 1 := by simpa [norm_mul] using congrArg (‖·‖) hmul
    nlinarith [norm_nonneg (z i)]
  · intro hnorm
    have hsq : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (z i)
    have hmul : star (z i) * z i = 1 := by rw [mul_comm, hsq, hnorm]; simp
    exact inv_eq_of_mul_eq_one_right hmul

/-- On `algebraicTorus ι`, the fixed locus of `torusInvolution` is `torusLog z = 0`. -/
theorem torusInvolution_eq_self_iff_torusLog_eq_zero {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    torusInvolution z = z ↔ torusLog z = 0 := by
  rw [torusInvolution_eq_self_iff_norm_eq_one hz, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i)
  simp only [torusLog_apply, Pi.zero_apply]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by
    have := congrArg Real.exp h; rwa [Real.exp_log hpos, Real.exp_zero] at this⟩

/-- **Fiber-Shifted Torus Doubling Involution** fixing the moment torus fiber
$L_u = \mathrm{Log}^{-1}(u)$: $\sigma_u(z)_i = e^{2 u_i} (\overline{z_i})^{-1}$. -/
noncomputable def shiftedTorusInvolution (u : ι → ℝ) (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ ((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹

/-- Definitional unfolding of `Complex.shiftedTorusInvolution`. -/
theorem shiftedTorusInvolution_def (u : ι → ℝ) (z : ι → ℂ) :
    shiftedTorusInvolution u z = fun i ↦ ((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹ := rfl

@[simp, grind =] theorem shiftedTorusInvolution_apply (u : ι → ℝ) (z : ι → ℂ) (i : ι) :
    shiftedTorusInvolution u z i = ((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹ := rfl

@[simp] theorem shiftedTorusInvolution_zero (z : ι → ℂ) :
    shiftedTorusInvolution (0 : ι → ℝ) z = torusInvolution z := by
  ext i; simp

/-- `Complex.shiftedTorusInvolution u` preserves `Complex.algebraicTorus ι`. -/
theorem shiftedTorusInvolution_mem_algebraicTorus (u : ι → ℝ) {z : ι → ℂ}
    (hz : z ∈ algebraicTorus ι) :
    shiftedTorusInvolution u z ∈ algebraicTorus ι := fun i ↦
  mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (inv_ne_zero (star_ne_zero.mpr (hz i)))

@[simp] theorem shiftedTorusInvolution_involutive (u : ι → ℝ) (z : ι → ℂ) :
    shiftedTorusInvolution u (shiftedTorusInvolution u z) = z := by
  ext i
  have hexp : ((Real.exp (2 * u i) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  simp only [shiftedTorusInvolution_apply, star_mul', star_inv₀, Complex.star_def,
    conj_ofReal, mul_inv, inv_inv, RingHomCompTriple.comp_apply]
  calc
    ((Real.exp (2 * u i) : ℝ) : ℂ) * (((Real.exp (2 * u i) : ℝ) : ℂ)⁻¹ * z i)
        = (((Real.exp (2 * u i) : ℝ) : ℂ) * ((Real.exp (2 * u i) : ℝ) : ℂ)⁻¹) * z i := by ring
    _ = z i := by rw [mul_inv_cancel₀ hexp, one_mul]

/-- On `algebraicTorus ι`, `shiftedTorusInvolution u` reflects `torusLog` across `u`:
`torusLog (shiftedTorusInvolution u z) = 2 • u - torusLog z`. -/
theorem torusLog_shiftedTorusInvolution (u : ι → ℝ) {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    torusLog (shiftedTorusInvolution u z) = (2 : ℝ) • u - torusLog z := by
  let a : ι → ℂ := fun i ↦ ((Real.exp (2 * u i) : ℝ) : ℂ)
  have ha : a ∈ algebraicTorus ι := fun i ↦ ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have heq : shiftedTorusInvolution u z = a * torusInvolution z := by ext i; rfl
  rw [heq, torusLog_mul ha (torusInvolution_mem_algebraicTorus hz), torusLog_torusInvolution hz]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    torusLog_apply, a, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  ring

/-- On `algebraicTorus ι`, the fixed locus of `shiftedTorusInvolution u` is `torusLog z = u`. -/
theorem shiftedTorusInvolution_eq_self_iff_torusLog_eq (u : ι → ℝ) {z : ι → ℂ}
    (hz : z ∈ algebraicTorus ι) :
    shiftedTorusInvolution u z = z ↔ torusLog z = u := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hstar_ne : star (z i) ≠ 0 := star_ne_zero.mpr (hz i)
  have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i)
  simp only [shiftedTorusInvolution_apply, torusLog_apply]
  constructor
  · intro h
    have hmul : z i * star (z i) = ((Real.exp (2 * u i) : ℝ) : ℂ) := by
      have hi : ((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹ = z i := h
      calc z i * star (z i)
          = (((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹) * star (z i) := by rw [hi]
        _ = ((Real.exp (2 * u i) : ℝ) : ℂ) := by
            rw [mul_assoc, inv_mul_cancel₀ hstar_ne, mul_one]
    have hsq : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (z i)
    have hreal : ‖z i‖ ^ 2 = Real.exp (2 * u i) := ofReal_injective (hsq.symm.trans hmul)
    have hlog := congrArg Real.log hreal
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith
  · intro hlog
    have hnorm : ‖z i‖ = Real.exp (u i) := by
      have := congrArg Real.exp hlog; rwa [Real.exp_log hpos] at this
    have hsq : z i * star (z i) = ((Real.exp (2 * u i) : ℝ) : ℂ) := by
      have h1 : z i * star (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (z i)
      rw [h1, hnorm, ← Real.exp_nat_mul]; norm_cast
    calc ((Real.exp (2 * u i) : ℝ) : ℂ) * (star (z i))⁻¹
        = (z i * star (z i)) * (star (z i))⁻¹ := by rw [hsq]
      _ = z i := by rw [mul_assoc, mul_inv_cancel₀ hstar_ne, mul_one]

/-- **Amoeba Point-Reflection Symmetry (Shifted)**: if $V \subseteq \mathbb{C}^\iota$ is invariant
under `shiftedTorusInvolution u`, then $\mathscr{A}(V)$ is invariant under $x \mapsto 2 u - x$. -/
theorem pointReflection_mem_amoeba_iff_of_shiftedTorusInvolution (u : ι → ℝ) {V : Set (ι → ℂ)}
    (hV : ∀ z ∈ V, shiftedTorusInvolution u z ∈ V) (x : ι → ℝ) :
    x ∈ amoeba V ↔ (2 : ℝ) • u - x ∈ amoeba V := by
  have hdir : ∀ y : ι → ℝ, y ∈ amoeba V → (2 : ℝ) • u - y ∈ amoeba V := by
    intro y hy
    rcases mem_amoeba_iff.mp hy with ⟨z, hzV, hzT, rfl⟩
    exact mem_amoeba_iff.mpr ⟨shiftedTorusInvolution u z, hV z hzV,
      shiftedTorusInvolution_mem_algebraicTorus u hzT, torusLog_shiftedTorusInvolution u hzT⟩
  refine ⟨hdir x, fun hx ↦ ?_⟩
  simpa [sub_sub_cancel] using hdir ((2 : ℝ) • u - x) hx

/-- **Amoeba Central Symmetry**: if $V \subseteq \mathbb{C}^\iota$ is invariant under
`torusInvolution`, then $x \in \mathscr{A}(V) \iff -x \in \mathscr{A}(V)$. -/
theorem neg_mem_amoeba_iff_of_torusInvolution {V : Set (ι → ℂ)}
    (hV : ∀ z ∈ V, torusInvolution z ∈ V) (x : ι → ℝ) :
    x ∈ amoeba V ↔ -x ∈ amoeba V := by
  have hV' : ∀ z ∈ V, shiftedTorusInvolution (0 : ι → ℝ) z ∈ V := by simpa using hV
  simpa using pointReflection_mem_amoeba_iff_of_shiftedTorusInvolution (0 : ι → ℝ) hV' x

end TorusInvolution

end Complex

/-! ### 5. Tree-halving parity and point-reflection symmetry on balanced graphs -/

namespace SimpleGraph

section TreeInvolution

variable {V : Type*} {G : SimpleGraph V}

/-- **Tree Involution Fixed-Element Dichotomy**: every involutive automorphism $\sigma$ of a tree
$G$ either fixes a vertex ($\sigma(c) = c$) or swaps an edge ($G.\mathrm{Adj}\; c_1\; c_2$ with
$\sigma(c_1) = c_2$). -/
theorem IsTree.exists_fixed_vert_or_edge_of_involution (hG : G.IsTree) (σ : G ≃g G)
    (hσ : Function.Involutive σ) :
    (∃ c : V, σ c = c) ∨ (∃ c₁ c₂ : V, G.Adj c₁ c₂ ∧ σ c₁ = c₂) := by
  obtain ⟨v⟩ := hG.connected.nonempty
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path v (σ v)
  have hmap : p.map σ.toHom = p.reverse.copy rfl (hσ v).symm := by
    have h1 : (p.map σ.toHom).IsPath := hp.map σ.injective
    have h2 : (p.reverse.copy rfl (hσ v).symm).IsPath := by simpa using hp.reverse
    exact Subtype.mk.inj <|
      (hG.isAcyclic.subsingleton_path (σ v) (σ (σ v))).elim ⟨_, h1⟩ ⟨_, h2⟩
  have hget : ∀ k : ℕ, σ (p.getVert k) = p.getVert (p.length - k) := fun k ↦ by
    calc σ (p.getVert k) = (p.map σ.toHom).getVert k := (Walk.getVert_map σ.toHom p k).symm
      _ = (p.reverse.copy rfl (hσ v).symm).getVert k := by rw [hmap]
      _ = p.reverse.getVert k := by simp
      _ = p.getVert (p.length - k) := Walk.getVert_reverse p k
  rcases Nat.even_or_odd p.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; exact ⟨p.getVert m, by rw [hget m, hm]; congr 1; omega⟩
  · right
    refine ⟨p.getVert m, p.getVert (m + 1), p.adj_getVert_succ (by omega), ?_⟩
    rw [hget m, hm]; congr 1; omega

/-- **Mutual Exclusivity**: an automorphism of a tree cannot both fix a vertex and map an edge's
endpoint to its adjacent neighbor. -/
theorem IsTree.not_fixed_vert_and_fixed_edge_of_involution (hG : G.IsTree) (σ : G ≃g G) :
    ¬ ((∃ c : V, σ c = c) ∧ (∃ c₁ c₂ : V, G.Adj c₁ c₂ ∧ σ c₁ = c₂)) := by
  rintro ⟨⟨c, hc⟩, ⟨a, b, hadj, hab⟩⟩
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path c a
  let q : G.Walk c b := (p.map σ.toHom).copy hc hab
  have hq : q.IsPath := by simpa [q] using hp.map σ.injective
  have hqlen : q.length = p.length := by simp [q]
  by_cases ha : a ∈ q.support
  · have hlen := congrArg Walk.length (hG.isAcyclic.path_concat hp hq hadj ha)
    rw [hqlen, Walk.length_concat] at hlen; omega
  · have heq : p = q.concat hadj.symm :=
      Subtype.mk.inj <|
        (hG.isAcyclic.subsingleton_path c a).elim ⟨p, hp⟩ ⟨_, hq.concat ha hadj.symm⟩
    have hlen := congrArg Walk.length heq
    rw [Walk.length_concat, hqlen] at hlen; omega

private theorem IsTree.false_of_disjoint_fixed_edges_avoiding (hG : G.IsTree) (σ : G ≃g G)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (hσ₁ : σ u₁ = v₁) (hσ₂ : σ u₂ = v₂) (hv₁₂ : v₂ ≠ v₁)
    {p : G.Walk u₁ u₂} (hp : p.IsPath) (hv₁ : v₁ ∉ p.support) (hv₂ : v₂ ∉ p.support) : False := by
  let p₁ : G.Walk v₁ u₂ := Walk.cons h₁.symm p
  have hp₁ : p₁.IsPath := hp.cons hv₁
  have hv₂' : v₂ ∉ p₁.support := by simp [p₁, hv₁₂, hv₂]
  let p₂ : G.Walk v₁ v₂ := p₁.concat h₂
  let q : G.Walk v₁ v₂ := (p.map σ.toHom).copy hσ₁ hσ₂
  have hq : q.IsPath := by simpa [q] using hp.map σ.injective
  have heq : p₂ = q := Subtype.mk.inj <|
    (hG.isAcyclic.subsingleton_path v₁ v₂).elim ⟨p₂, hp₁.concat hv₂' h₂⟩ ⟨q, hq⟩
  have hlen := congrArg Walk.length heq
  simp only [p₂, p₁, q, Walk.length_concat, Walk.length_cons, Walk.length_copy,
    Walk.length_map] at hlen
  omega

/-- **Uniqueness of the Fixed Edge**: an involutive automorphism of a tree swaps at most one
undirected edge. -/
theorem IsTree.fixed_edge_unique_of_involution (hG : G.IsTree) (σ : G ≃g G)
    (hσ : Function.Involutive σ) {a₁ b₁ a₂ b₂ : V}
    (h₁ : G.Adj a₁ b₁) (hσ₁ : σ a₁ = b₁) (h₂ : G.Adj a₂ b₂) (hσ₂ : σ a₂ = b₂) :
    s(a₁, b₁) = s(a₂, b₂) := by
  classical
  by_contra hne
  have ha₁₂ : a₁ ≠ a₂ := by rintro rfl; exact hne (by rw [← hσ₁, hσ₂])
  have ha₁b₂ : a₁ ≠ b₂ := by
    rintro rfl; exact hne (by rw [show b₁ = a₂ by rw [← hσ₁, ← hσ₂, hσ a₂], Sym2.eq_swap])
  have hb₁a₂ : b₁ ≠ a₂ := by rintro rfl; exact ha₁b₂ (by rw [← hσ a₁, hσ₁, hσ₂])
  have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ ha₁₂ (σ.injective (hσ₁.trans (h.trans hσ₂.symm)))
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path a₁ a₂
  have hstep1 : ∃ u₁ v₁ : V, G.Adj u₁ v₁ ∧ σ u₁ = v₁ ∧ (u₁ = a₁ ∧ v₁ = b₁ ∨ u₁ = b₁ ∧ v₁ = a₁) ∧
      ∃ p₁ : G.Walk u₁ a₂, p₁.IsPath ∧ v₁ ∉ p₁.support := by
    by_cases hb₁ : b₁ ∈ p.support
    · refine ⟨b₁, a₁, h₁.symm, hσ₁ ▸ hσ a₁, Or.inr ⟨rfl, rfl⟩,
        p.dropUntil b₁ hb₁, hp.dropUntil hb₁, fun ha₁_mem ↦ ?_⟩
      have hnd : p.support.Nodup := hp.support_nodup
      have hhead : p.support = (p.takeUntil b₁ hb₁).support.dropLast ++
          (p.dropUntil b₁ hb₁).support := by
        rw [← Walk.support_append_eq_support_dropLast_append, Walk.take_spec p hb₁]
      rw [hhead, List.nodup_append] at hnd
      have ha₁_take : a₁ ∈ (p.takeUntil b₁ hb₁).support.dropLast := by
        have hstart := (p.takeUntil b₁ hb₁).start_mem_support
        rw [← Walk.dropLast_support_concat (p.takeUntil b₁ hb₁), List.mem_append,
          List.mem_singleton] at hstart
        exact hstart.resolve_right h₁.ne
      exact hnd.2.2 a₁ ha₁_take a₁ ha₁_mem rfl
    · exact ⟨a₁, b₁, h₁, hσ₁, Or.inl ⟨rfl, rfl⟩, p, hp, hb₁⟩
  rcases hstep1 with ⟨u₁, v₁, hu₁v₁, hσu₁, hpair1, p₁, hp₁, hv₁_not⟩
  have hv₁a₂ : v₁ ≠ a₂ := by rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hv₁b₂ : v₁ ≠ b₂ := by rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  by_cases hb₂ : b₂ ∈ p₁.support
  · have ha₂_not : a₂ ∉ (p₁.takeUntil b₂ hb₂).support := by
      intro ha₂_mem
      have hnd : p₁.support.Nodup := hp₁.support_nodup
      have hhead : p₁.support = (p₁.takeUntil b₂ hb₂).support ++
          (p₁.dropUntil b₂ hb₂).support.tail := by
        rw [← Walk.support_append, Walk.take_spec p₁ hb₂]
      rw [hhead, List.nodup_append] at hnd
      have ha₂_drop : a₂ ∈ (p₁.dropUntil b₂ hb₂).support.tail := by
        have hq : ¬ (p₁.dropUntil b₂ hb₂).Nil := fun hnil ↦ h₂.ne.symm (Walk.Nil.eq hnil)
        have hsupp : (p₁.dropUntil b₂ hb₂).support =
            b₂ :: (p₁.dropUntil b₂ hb₂).support.tail := by
          cases hwalk : p₁.dropUntil b₂ hb₂ with
          | nil => exact absurd (hwalk ▸ Walk.Nil.nil) hq
          | cons _ _ => rfl
        have hend := (p₁.dropUntil b₂ hb₂).end_mem_support
        rw [hsupp, List.mem_cons] at hend; exact hend.resolve_left h₂.ne
      exact hnd.2.2 a₂ ha₂_mem a₂ ha₂_drop rfl
    exact hG.false_of_disjoint_fixed_edges_avoiding σ hu₁v₁ h₂.symm hσu₁ (hσ₂ ▸ hσ a₂)
      hv₁a₂.symm (hp₁.takeUntil hb₂)
      (fun h ↦ hv₁_not (Walk.support_takeUntil_subset_support p₁ hb₂ h)) ha₂_not
  · exact hG.false_of_disjoint_fixed_edges_avoiding σ hu₁v₁ h₂ hσu₁ hσ₂ hv₁b₂.symm
      hp₁ hv₁_not hb₂

/-- **Geometric Tree-Halving Center Dichotomy**: if a tree $G$ is immersed in $E$ via $h : V \to E$
intertwining $\sigma$ with point reflection $x \mapsto 2 u - x$, then either $\sigma$ fixes a
vertex mapped to $u$ or $\sigma$ swaps an edge $\{c_1, c_2\}$ with midpoint
$u \in \mathrm{segment}_{\mathbb{R}}(h(c_1), h(c_2))$. -/
theorem IsTree.reflection_center_dichotomy {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hG : G.IsTree) (σ : G ≃g G) (hσ : Function.Involutive σ) (u : E) (h : V → E)
    (heq : ∀ v : V, h (σ v) = (2 : ℝ) • u - h v) :
    (∃ c : V, σ c = c ∧ h c = u) ∨
      (∃ c₁ c₂ : V, G.Adj c₁ c₂ ∧ σ c₁ = c₂ ∧ (2 : ℝ) • u = h c₁ + h c₂ ∧
        u ∈ segment ℝ (h c₁) (h c₂)) := by
  rcases hG.exists_fixed_vert_or_edge_of_involution σ hσ with ⟨c, hc⟩ | ⟨c₁, c₂, hadj, hswap⟩
  · left
    refine ⟨c, hc, ?_⟩
    have h2 : (2 : ℝ) • h c = (2 : ℝ) • u := by
      have h1 := heq c; rw [hc] at h1
      calc (2 : ℝ) • h c = h c + h c := two_smul ℝ (h c)
        _ = (2 : ℝ) • u := (eq_add_of_sub_eq' h1.symm).symm
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2
  · right
    have hsum : (2 : ℝ) • u = h c₁ + h c₂ := by
      have h1 := heq c₁; rw [hswap] at h1
      calc (2 : ℝ) • u = h c₂ + h c₁ := eq_add_of_sub_eq h1.symm
        _ = h c₁ + h c₂ := add_comm _ _
    have hseg : u ∈ segment ℝ (h c₁) (h c₂) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← smul_add, ← hsum, smul_smul]; norm_num
    exact ⟨c₁, c₂, hadj, hswap, hsum, hseg⟩

private theorem even_card_of_involutive_ne {α : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    (T : Finset α) (hT : ∀ a ∈ T, σ a ∈ T ∧ σ a ≠ a) : Even T.card := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · obtain ⟨hσa, hne⟩ := hT a ha
      let T' : Finset α := (T.erase (σ a)).erase a
      have hsub : T' ⊂ T :=
        (Finset.erase_subset a _).trans_ssubset (Finset.erase_ssubset hσa)
      have heven' : Even T'.card := ih T' hsub fun b hb ↦ by
        have hb1 : b ≠ a := (Finset.mem_erase.mp hb).1
        have hb2 : b ≠ σ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hbT : b ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
        obtain ⟨hσbT, hσbne⟩ := hT b hbT
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hσbT⟩⟩, hσbne⟩
        · intro h; exact hb2 (by rw [← hσ b, h])
        · intro h; exact hb1 (hσ.injective h)
      have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, ha⟩)
      have h2 := Finset.card_erase_add_one hσa
      change T'.card + 1 = (T.erase (σ a)).card at h1
      rw [show T.card = T'.card + 2 by omega]
      exact heven'.add (by decide)

/-- **Reflection Vertex Parity**: for a finite graph injectively immersed in $E$ equivariantly
with respect to point reflection $x \mapsto 2 u - x$, $|V|$ is odd iff $\sigma$ fixes a vertex. -/
theorem odd_card_iff_exists_fixed_of_reflection [Fintype V] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (σ : G ≃g G) (hσ : Function.Involutive σ) (u : E) (h : V → E)
    (hinj : Function.Injective h) (heq : ∀ v : V, h (σ v) = (2 : ℝ) • u - h v) :
    Odd (Fintype.card V) ↔ ∃ c : V, σ c = c := by
  classical
  let Sfix : Finset V := Finset.univ.filter (fun v ↦ σ v = v)
  let Sne : Finset V := Finset.univ.filter (fun v ↦ σ v ≠ v)
  have hsplit : Fintype.card V = Sfix.card + Sne.card := by
    simpa [Sfix, Sne, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v ↦ σ v = v)).symm
  have heven : Even Sne.card :=
    even_card_of_involutive_ne hσ Sne fun a ha ↦ by
      have hne : σ a ≠ a := (Finset.mem_filter.mp ha).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hσ a]; exact hne.symm⟩, hne⟩
  have hsub : ∀ c₁ ∈ Sfix, ∀ c₂ ∈ Sfix, c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ ↦ by
    have hpt : ∀ c, σ c = c → h c = u := fun c hc ↦ by
      have h1 := heq c; rw [hc] at h1
      have h2 : (2 : ℝ) • h c = (2 : ℝ) • u := by
        calc (2 : ℝ) • h c = h c + h c := two_smul ℝ (h c)
          _ = (2 : ℝ) • u := (eq_add_of_sub_eq' h1.symm).symm
      exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2
    exact hinj ((hpt c₁ (Finset.mem_filter.mp hc₁).2).trans
      (hpt c₂ (Finset.mem_filter.mp hc₂).2).symm)
  constructor
  · intro hodd
    by_contra hnone
    have hempty : Sfix = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun c hc ↦ hnone ⟨c, (Finset.mem_filter.mp hc).2⟩
    rw [hsplit, hempty, Finset.card_empty, zero_add] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · rintro ⟨c, hc⟩
    have hc_mem : c ∈ Sfix := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    have hsing : Sfix = {c} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hc_mem, fun c' hc' ↦ hsub c' hc' c hc_mem⟩
    rw [hsplit, hsing, Finset.card_singleton]
    obtain ⟨k, hk⟩ := heven; exact ⟨k, by omega⟩

/-- Even-cardinality counterpart of `odd_card_iff_exists_fixed_of_reflection` on a tree. -/
theorem IsTree.even_card_iff_exists_fixed_edge_of_reflection [Fintype V] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (hG : G.IsTree) (σ : G ≃g G) (hσ : Function.Involutive σ)
    (u : E) (h : V → E) (hinj : Function.Injective h)
    (heq : ∀ v : V, h (σ v) = (2 : ℝ) • u - h v) :
    Even (Fintype.card V) ↔ ∃ c₁ c₂ : V, G.Adj c₁ c₂ ∧ σ c₁ = c₂ := by
  rw [← Nat.not_odd_iff_even, odd_card_iff_exists_fixed_of_reflection σ hσ u h hinj heq]
  exact ⟨fun hno ↦ (hG.exists_fixed_vert_or_edge_of_involution σ hσ).resolve_left hno,
    fun hedge hfix ↦ hG.not_fixed_vert_and_fixed_edge_of_involution σ ⟨hfix, hedge⟩⟩

/-- **Involution Orbit Symmetry of Vertex Balancing**: for a direction-reversing, weight-preserving
automorphism $\sigma : G \simeq_g G$, the weighted outgoing sum at $\sigma(v)$ negates that at
$v$. -/
theorem sum_weightedDir_map_eq_neg [Finite V] (σ : G ≃g G)
    (dir : V → V → (Fin 2 → ℤ)) (weight : V → V → ℕ)
    (hdir : ∀ ⦃u w : V⦄, G.Adj u w → dir (σ u) (σ w) = -dir u w)
    (hweight : ∀ ⦃u w : V⦄, G.Adj u w → weight (σ u) (σ w) = weight u w) (v : V) :
    (∑ᶠ w : {w : V // G.Adj (σ v) w}, (weight (σ v) w.1 : ℤ) • dir (σ v) w.1) =
      -(∑ᶠ w : {w : V // G.Adj v w}, (weight v w.1 : ℤ) • dir v w.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let e : {w : V // G.Adj v w} ≃ {w : V // G.Adj (σ v) w} :=
    { toFun := fun w ↦ ⟨σ w.1, σ.map_rel_iff.mpr w.2⟩
      invFun := fun w ↦ ⟨σ.symm w.1, by simpa using σ.symm.map_rel_iff.mpr w.2⟩
      left_inv := fun w ↦ Subtype.ext (σ.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (σ.apply_symm_apply w.1) }
  rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, hweight w.2, hdir w.2, smul_neg]

/-- **Automatic Balancing at a Fixed Vertex**: under a direction-reversing, weight-preserving
automorphism $\sigma : G \simeq_g G$, every fixed vertex $\sigma(c) = c$ is automatically balanced
in $\mathbb{Z}^2$. -/
theorem balanced_at_fixed_vert_of_involution [Finite V] (σ : G ≃g G)
    (dir : V → V → (Fin 2 → ℤ)) (weight : V → V → ℕ)
    (hdir : ∀ ⦃u w : V⦄, G.Adj u w → dir (σ u) (σ w) = -dir u w)
    (hweight : ∀ ⦃u w : V⦄, G.Adj u w → weight (σ u) (σ w) = weight u w)
    {c : V} (hc : σ c = c) :
    (∑ᶠ w : {w : V // G.Adj c w}, (weight c w.1 : ℤ) • dir c w.1) = 0 := by
  have hneg := sum_weightedDir_map_eq_neg σ dir weight hdir hweight c
  rw [hc] at hneg
  ext i; have hi := congrFun hneg i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega

end TreeInvolution

end SimpleGraph

/-! ### 6. Concrete nontrivial witnesses -/

namespace TropicalDisc

section Witnesses

/-- Positive primitivity witness: `(1, 0) : Fin 2 → ℤ` is primitive. -/
theorem isPrimitivePlanarVec_e0 : IsPrimitivePlanarVec (![(1 : ℤ), 0]) := by decide

/-- Negative primitivity witness: `(2, 0) : Fin 2 → ℤ` is NOT primitive. -/
theorem not_isPrimitivePlanarVec_two_zero : ¬ IsPrimitivePlanarVec (![(2 : ℤ), 0]) := by decide

private theorem sum_adj_eq_sum_ite {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (g : Fin n → Fin 2 → ℤ) :
    (∑ w : {w : Fin n // P w}, g w.1) = ∑ w : Fin n, if P w then g w else 0 := by
  rw [sum_subtype_eq_filter P g, Finset.sum_filter]

/-- Concrete 2-interior-vertex parametrized tropical disc on `Fin 3` with 3 unit-weight legs:
vertex `2` is the standard balanced trivalent vertex `(1, 0), (0, 1), (-1, -1)` with weights
`1, 1, 1`, yielding `mikhalkinVertexMult 2 = 1`, `discMult = 1`, `tropMaslovIndex = 6`, and
`genTropMaslovIndex 1 = 4`. -/
def standardMaslovSixDisc : TropicalDisc (Fin 3) (Fin 3) where
  graph :=
    { Adj := fun u w ↦ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  isTree := by
    refine ⟨⟨fun u w ↦ ?_⟩, fun v c hc ↦ ?_⟩
    · have h01 : (SimpleGraph.mk (fun u w : Fin 3 ↦
          (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1))).Adj 0 1 := by simp
      have h12 : (SimpleGraph.mk (fun u w : Fin 3 ↦
          (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1))).Adj 1 2 := by simp
      fin_cases u <;> fin_cases w
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    · have hlen : 3 ≤ c.length := hc.three_le_length
      have hcard : c.support.tail.length ≤ 3 :=
        hc.support_nodup.length_le_card.trans_eq (Fintype.card_fin 3)
      have heq3 : c.length = 3 := by have := c.length_support; rw [List.length_tail] at hcard; omega
      have h01 := c.adj_getVert_succ (by omega : 0 < c.length)
      have h12 := c.adj_getVert_succ (by omega : 1 < c.length)
      have h23 := c.adj_getVert_succ (by omega : 2 < c.length)
      have h30 : c.getVert 3 = c.getVert 0 := by simpa [heq3] using c.getVert_length
      rw [h30] at h23
      have hd : ∀ x y z : Fin 3,
          ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) →
          ((y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = 0) ∨ (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1)) →
          ((z = 0 ∧ x = 1) ∨ (z = 1 ∧ x = 0) ∨ (z = 1 ∧ x = 2) ∨ (z = 2 ∧ x = 1)) → False := by
        decide
      exact hd (c.getVert 0) (c.getVert 1) (c.getVert 2) h01 h12 h23
  root := 0
  legAnchor := ![2, 2, 1]
  pos := ![(![-2, -1] : Fin 2 → ℝ), (![-1, -1] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ)]
  edgeDir := fun u w ↦
    if u = 0 ∧ w = 1 then ![1, 0] else if u = 1 ∧ w = 0 then ![-1, 0]
    else if u = 1 ∧ w = 2 then ![1, 1] else ![-1, -1]
  edgeWeight := fun _ _ ↦ 1
  edgeDir_primitive := by
    intro u w h; fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | decide
  edgeDir_symm := by
    intro u w h; fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | (ext i; fin_cases i <;> decide)
  edgeWeight_pos := fun _ _ _ ↦ Nat.zero_lt_one
  edgeWeight_symm := fun _ _ _ ↦ rfl
  edge_immersion := by
    intro u w h; refine ⟨1, zero_lt_one, ?_⟩
    fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | (ext i; fin_cases i <;> norm_num [intCastVec_apply])
  legDir := ![(![1, 0] : Fin 2 → ℤ), ![0, 1], ![0, -1]]
  legWeight := fun _ ↦ 1
  legDir_primitive := by intro l; fin_cases l <;> decide
  legWeight_pos := fun _ ↦ Nat.zero_lt_one
  trivalent := by
    intro v hv; fin_cases v
    · exact (hv rfl).elim
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  balanced := by
    intro v hv; classical
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    fin_cases v
    · exact (hv rfl).elim
    · ext i; simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]; fin_cases i <;> decide
    · ext i; simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]; fin_cases i <;> decide

/-- At vertex `2` (`(1,0), (0,1), (-1,-1)`), `standardMaslovSixDisc.mikhalkinVertexMult 2 = 1`. -/
theorem standardMaslovSixDisc_vertexMult_two :
    standardMaslovSixDisc.mikhalkinVertexMult 2 = 1 := by
  let e₁ : standardMaslovSixDisc.IncidentEdge 2 := Sum.inr ⟨0, rfl⟩
  let e₂ : standardMaslovSixDisc.IncidentEdge 2 := Sum.inr ⟨1, rfl⟩
  have hne : e₁ ≠ e₂ := fun h ↦ by
    have := congrArg (fun x ↦ match x with | Sum.inr l => l.1 | Sum.inl _ => (2 : Fin 3)) h
    dsimp [e₁, e₂] at this; exact absurd this (by decide)
  rw [standardMaslovSixDisc.mikhalkinVertexMult_eq_of_ne (by decide) hne]
  decide

/-- At vertex `1`, `standardMaslovSixDisc.mikhalkinVertexMult 1 = 1`. -/
theorem standardMaslovSixDisc_vertexMult_one :
    standardMaslovSixDisc.mikhalkinVertexMult 1 = 1 := by
  let e₁ : standardMaslovSixDisc.IncidentEdge 1 := Sum.inl ⟨2, by simp [standardMaslovSixDisc]⟩
  let e₂ : standardMaslovSixDisc.IncidentEdge 1 := Sum.inr ⟨2, rfl⟩
  have hne : e₁ ≠ e₂ := fun h ↦ by
    have := congrArg Sum.isLeft h
    simp [e₁, e₂] at this
  rw [standardMaslovSixDisc.mikhalkinVertexMult_eq_of_ne (by decide) hne]
  decide

/-- The disc multiplicity of `standardMaslovSixDisc` equals `1`. -/
theorem standardMaslovSixDisc_discMult : standardMaslovSixDisc.discMult = 1 := by
  rw [standardMaslovSixDisc.discMult_eq_prod]
  have herase : Finset.univ.erase standardMaslovSixDisc.root = ({1, 2} : Finset (Fin 3)) := by
    decide
  rw [herase, Finset.prod_pair (by decide), standardMaslovSixDisc_vertexMult_one,
    standardMaslovSixDisc_vertexMult_two, mul_one]

/-- The tropical Maslov index of `standardMaslovSixDisc` equals `6`. -/
theorem standardMaslovSixDisc_tropMaslovIndex : standardMaslovSixDisc.tropMaslovIndex = 6 := by
  simp [tropMaslovIndex_def, standardMaslovSixDisc]

/-- With `1` point constraint, `standardMaslovSixDisc.genTropMaslovIndex 1 = 4`. -/
theorem standardMaslovSixDisc_genTropMaslovIndex_one :
    standardMaslovSixDisc.genTropMaslovIndex 1 = 4 := by
  rw [genTropMaslovIndex_def, standardMaslovSixDisc_tropMaslovIndex]; norm_num

/-- Concrete 1-interior-vertex weighted tropical disc on `Fin 2` with outgoing weighted vectors
`2 • (1, 0) = (2, 0)`, `3 • (0, 1) = (0, 3)`, and `1 • (-2, -3) = (-2, -3)` at vertex `1`,
achieving Mikhalkin vertex and disc multiplicity `6`. -/
def weightedSixDisc : TropicalDisc (Fin 2) (Fin 2) where
  graph :=
    { Adj := fun u w ↦ u ≠ w
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  isTree := by
    refine ⟨⟨fun u w ↦ ?_⟩, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
    by_cases h : u = w
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  root := 0
  legAnchor := fun _ ↦ 1
  pos := ![(![-2, -3] : Fin 2 → ℝ), (![0, 0] : Fin 2 → ℝ)]
  edgeDir := fun u _ ↦ if u = 0 then ![2, 3] else ![-2, -3]
  edgeWeight := fun _ _ ↦ 1
  edgeDir_primitive := by
    intro u w h; fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | decide
  edgeDir_symm := by
    intro u w h; fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | (ext i; fin_cases i <;> decide)
  edgeWeight_pos := fun _ _ _ ↦ Nat.zero_lt_one
  edgeWeight_symm := fun _ _ _ ↦ rfl
  edge_immersion := by
    intro u w h; refine ⟨1, zero_lt_one, ?_⟩
    fin_cases u <;> fin_cases w <;>
      first | (exfalso; revert h; decide) | (ext i; fin_cases i <;> norm_num [intCastVec_apply])
  legDir := ![(![1, 0] : Fin 2 → ℤ), ![0, 1]]
  legWeight := ![2, 3]
  legDir_primitive := by intro l; fin_cases l <;> decide
  legWeight_pos := by intro l; fin_cases l <;> decide
  trivalent := by
    intro v hv; fin_cases v
    · exact (hv rfl).elim
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  balanced := by
    intro v hv; classical
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    fin_cases v
    · exact (hv rfl).elim
    · ext i; simp only [Finset.sum_apply, Pi.add_apply, Pi.zero_apply]; fin_cases i <;> decide

/-- At vertex `1` of `weightedSixDisc` (`(2,0), (0,3), (-2,-3)`), `mikhalkinVertexMult 1 = 6`. -/
theorem weightedSixDisc_vertexMult_one : weightedSixDisc.mikhalkinVertexMult 1 = 6 := by
  let e₁ : weightedSixDisc.IncidentEdge 1 := Sum.inr ⟨0, rfl⟩
  let e₂ : weightedSixDisc.IncidentEdge 1 := Sum.inr ⟨1, rfl⟩
  have hne : e₁ ≠ e₂ := fun h ↦ by
    have := congrArg (fun x ↦ match x with | Sum.inr l => l.1 | Sum.inl _ => (0 : Fin 2)) h
    dsimp [e₁, e₂] at this; exact absurd this (by decide)
  rw [weightedSixDisc.mikhalkinVertexMult_eq_of_ne (by decide) hne]
  decide

/-- The disc multiplicity of `weightedSixDisc` equals `6`. -/
theorem weightedSixDisc_discMult : weightedSixDisc.discMult = 6 := by
  rw [weightedSixDisc.discMult_eq_prod]
  have herase : Finset.univ.erase weightedSixDisc.root = ({1} : Finset (Fin 2)) := by decide
  rw [herase, Finset.prod_singleton, weightedSixDisc_vertexMult_one]

/-- The tropical Maslov index of `weightedSixDisc` equals `10`. -/
theorem weightedSixDisc_tropMaslovIndex : weightedSixDisc.tropMaslovIndex = 10 := by
  simp [tropMaslovIndex_def, weightedSixDisc, Fin.sum_univ_two]

end Witnesses

end TropicalDisc

namespace Complex

section Witnesses

/-- Concrete `Complex.torusInvolution` witness in $(\mathbb{C}^\times)^2$:
$z_0 = (2, i)$ has `torusInvolution z₀ = (1/2, i) ≠ z₀` and `torusLog (torusInvolution z₀) =
-torusLog z₀`, while $z_1 = (1, i)$ lies in the unit torus fixed locus `torusInvolution z₁ = z₁`.
-/
theorem exists_torusInvolution_witness_fin_two :
    ∃ (z₀ z₁ : Fin 2 → ℂ),
      z₀ ∈ algebraicTorus (Fin 2) ∧
      torusInvolution z₀ ≠ z₀ ∧
      torusInvolution (torusInvolution z₀) = z₀ ∧
      torusLog (torusInvolution z₀) = -torusLog z₀ ∧
      z₁ ∈ algebraicTorus (Fin 2) ∧
      torusInvolution z₁ = z₁ ∧
      torusLog z₁ = 0 := by
  let z₀ : Fin 2 → ℂ := ![(2 : ℂ), Complex.I]
  let z₁ : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  have hz₀ : z₀ ∈ algebraicTorus (Fin 2) := fun i ↦ by fin_cases i <;> simp [z₀]
  have hz₁ : z₁ ∈ algebraicTorus (Fin 2) := fun i ↦ by fin_cases i <;> simp [z₁]
  have hnotfix : torusInvolution z₀ ≠ z₀ := by
    intro h
    have h0 := congrFun h 0
    simp only [torusInvolution_apply, z₀, Matrix.cons_val_zero, star_ofNat] at h0
    have h4 : (1 : ℂ) = 4 := by have := congrArg (· * (2 : ℂ)) h0; norm_num at this
    norm_num at h4
  have hfix₁ : torusInvolution z₁ = z₁ :=
    (torusInvolution_eq_self_iff_norm_eq_one hz₁).mpr fun i ↦ by fin_cases i <;> simp [z₁]
  exact ⟨z₀, z₁, hz₀, hnotfix, torusInvolution_involutive z₀, torusLog_torusInvolution hz₀,
    hz₁, hfix₁, (torusInvolution_eq_self_iff_torusLog_eq_zero hz₁).mp hfix₁⟩

end Witnesses

end Complex
