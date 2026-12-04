module

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Probability.Percolation.Sharpness
public import PaperLib.Probability.Percolation.SubcriticalDecay

import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy

/-!
# Sphere-Radius Percolation Probabilities, Ball-Edge Locality, and Infinite-Cluster Limits

Building on `PaperLib.Probability.Percolation.GraphPercolation`,
`PaperLib.Probability.Percolation.SubcriticalDecay`, and
`PaperLib.Probability.Percolation.Sharpness`, this module develops the finite-horizon
sphere-connection observables for Bernoulli bond percolation on simple graphs and their convergence
to the infinite-cluster order parameter:

1. **Closed graph-distance balls and internal ball edge sets**:
   `SimpleGraph.graphDistBall` and `SimpleGraph.ballEdgeSet`, their shell decompositions into
   `SimpleGraph.graphDistSphere`, and finiteness of spheres, balls, ball edge sets, and incident
   edge sets on `[G.LocallyFinite]` graphs.
2. **Open-walk sphere crossing, ball-edge locality, and vertex-isolation positivity**:
   discrete intermediate-value sphere crossing along open bond walks, antitonicity in the radius,
   locality of $\{v \leftrightarrow S_n(G, v)\}$ on `SimpleGraph.ballEdgeSet`, shifted-radius
   triangle inclusions, and strict positivity of non-connection probabilities under inhomogeneous
   product measures with $p_e < 1$.
3. **Homogeneous sphere connection and disconnection probabilities and infinite-cluster limits**:
   real-parameter extensions `SimpleGraph.bondSphereTheta` ($\theta_n(G, v, p)$) and
   `SimpleGraph.bondSpherePi` ($\pi_n(G, v, p) = 1 - \theta_n(G, v, p)$), monotonicity on all of
   $\mathbb{R}$, antitonicity in $n$, the intersection identity
   `SimpleGraph.bondInfClusterEvent_eq_iInter_graphDistSphere`, and convergence
   $\theta_n(G, v, p) \to \theta_G^{\mathrm{bond}}(p, v)$ as $n \to \infty$.
4. **Automorphism invariance, vertex-transitive graphs, and $\mathbb{Z}^d$ / $\mathbb{Z}^1$
   identities**:
   invariance under graph isomorphisms and `SimpleGraph.IsVertexTransitive`, translation
   vertex-transitivity and $\ell_1$ sphere/ball identifications on `SimpleGraph.intLatticeGraph`,
   and the exact closed-form formulas $\pi_n(\mathbb{Z}^1, x, p) = (1 - p^n)^2$ and
   $\theta_n(\mathbb{Z}^1, x, p) = 1 - (1 - p^n)^2$.

## Main declarations

- `SimpleGraph.graphDistBall`, `SimpleGraph.ballEdgeSet`, `SimpleGraph.finite_graphDistBall`,
  `SimpleGraph.finite_graphDistSphere`, `SimpleGraph.finite_ballEdgeSet`,
  `SimpleGraph.finite_incidentEdgeSet`: closed graph-distance balls, internal ball edge sets, and
  local-finiteness properties.
- `SimpleGraph.mem_bondReachSetEvent_graphDistSphere_of_reachable`,
  `SimpleGraph.bondReachSetEvent_graphDistSphere_congr`,
  `SimpleGraph.bondReachSetEvent_graphDistSphere_add_subset`,
  `SimpleGraph.bernoulliProdMeasure_real_compl_bondReachSetEvent_pos`: sphere-crossing, locality,
  triangle comparison, and isolation positivity.
- `SimpleGraph.bondSphereTheta`, `SimpleGraph.bondSpherePi`,
  `SimpleGraph.bondSphereTheta_mono`, `SimpleGraph.bondSpherePi_pos`,
  `SimpleGraph.bondInfClusterEvent_eq_iInter_graphDistSphere`,
  `SimpleGraph.tendsto_bondSphereTheta`, `SimpleGraph.tendsto_bondSpherePi`,
  `SimpleGraph.one_sub_bondTheta_pos`: sphere connection/disconnection probabilities and
  infinite-cluster limits.
- `SimpleGraph.Iso.bondSphereTheta_eq`, `SimpleGraph.IsVertexTransitive.bondSphereTheta_eq`,
  `SimpleGraph.isVertexTransitive_intLatticeGraph`, `SimpleGraph.intLatticeGraph_one_bondSpherePi`,
  `SimpleGraph.intLatticeGraph_one_bondSphereTheta`: automorphism invariance and integer-lattice
  specializations.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Closed graph-distance balls, internal ball edge sets, and local finiteness -/

section BallsAndBallEdges

/-- Closed graph-distance ball $B_n(G, v) = \{u \in V \mid G.\mathrm{Reachable}\;v\;u \land
G.\mathrm{dist}\;v\;u \le n\}$ of radius $n \in \mathbb{N}$ around $v \in V$. -/
def graphDistBall {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : Set V :=
  {u : V | G.Reachable v u ∧ G.dist v u ≤ n}

/-- Definitional expansion of `SimpleGraph.graphDistBall`. -/
theorem graphDistBall_def {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    G.graphDistBall v n = {u : V | G.Reachable v u ∧ G.dist v u ≤ n} := rfl

/-- Membership characterization of the closed graph-distance ball `G.graphDistBall v n`. -/
@[simp, grind =]
theorem mem_graphDistBall {V : Type*} {G : SimpleGraph V} {v u : V} {n : ℕ} :
    u ∈ G.graphDistBall v n ↔ G.Reachable v u ∧ G.dist v u ≤ n := Iff.rfl

/-- The closed graph-distance ball of radius $0$ around $v$ is the singleton `{v}`. -/
@[simp]
theorem graphDistBall_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    G.graphDistBall v 0 = {v} := by
  ext u
  simp only [mem_graphDistBall, Nat.le_zero, mem_singleton_iff]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm,
    by rintro rfl; exact ⟨Reachable.refl u, dist_self⟩⟩

/-- Every center vertex $v$ belongs to its closed graph-distance ball of radius $n$. -/
theorem self_mem_graphDistBall {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    v ∈ G.graphDistBall v n :=
  ⟨Reachable.refl v, by simp⟩

/-- Every closed graph-distance ball `G.graphDistBall v n` is nonempty. -/
theorem graphDistBall_nonempty {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    (G.graphDistBall v n).Nonempty :=
  ⟨v, G.self_mem_graphDistBall v n⟩

/-- Closed graph-distance balls grow monotonically with the radius. -/
theorem graphDistBall_mono {V : Type*} (G : SimpleGraph V) (v : V) {m n : ℕ} (h : m ≤ n) :
    G.graphDistBall v m ⊆ G.graphDistBall v n :=
  fun _ ⟨hr, hd⟩ ↦ ⟨hr, hd.trans h⟩

/-- The distance-$n$ sphere `G.graphDistSphere v n` is contained in `G.graphDistBall v n`. -/
theorem graphDistSphere_subset_graphDistBall {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    G.graphDistSphere v n ⊆ G.graphDistBall v n :=
  fun _ ⟨hr, hd⟩ ↦ ⟨hr, hd.le⟩

/-- Shell decomposition of `G.graphDistBall v n` as the union of spheres of radius $k \le n$. -/
theorem graphDistBall_eq_biUnion_graphDistSphere {V : Type*} (G : SimpleGraph V) (v : V)
    (n : ℕ) : G.graphDistBall v n = ⋃ k ≤ n, G.graphDistSphere v k := by
  ext u
  simp only [mem_graphDistBall, mem_iUnion, mem_graphDistSphere, exists_prop]
  exact ⟨fun ⟨hr, hd⟩ ↦ ⟨G.dist v u, hd, hr, rfl⟩,
    fun ⟨_, hk, hr, hd⟩ ↦ ⟨hr, hd.trans_le hk⟩⟩

/-- Any vertex in `G.graphDistBall v n` is excluded from `G.graphDistSphere v k` for $n < k$. -/
theorem notMem_graphDistSphere_of_mem_graphDistBall {V : Type*} {G : SimpleGraph V}
    {v u : V} {n k : ℕ} (hu : u ∈ G.graphDistBall v n) (hnk : n < k) :
    u ∉ G.graphDistSphere v k :=
  fun ⟨_, hd⟩ ↦ (hu.2.trans_lt hnk).ne hd

/-- Set $E(B_n(G, v)) \subseteq E(G)$ of edges of $G$ whose endpoints both belong to the closed
graph-distance ball `G.graphDistBall v n`. -/
def ballEdgeSet {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : Set G.edgeSet :=
  {e : G.edgeSet | ∀ u ∈ (e : Sym2 V), u ∈ G.graphDistBall v n}

/-- Definitional expansion of `SimpleGraph.ballEdgeSet`. -/
theorem ballEdgeSet_def {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) :
    G.ballEdgeSet v n = {e : G.edgeSet | ∀ u ∈ (e : Sym2 V), u ∈ G.graphDistBall v n} := rfl

/-- Membership characterization of `G.ballEdgeSet v n`. -/
@[simp, grind =]
theorem mem_ballEdgeSet {V : Type*} {G : SimpleGraph V} {v : V} {n : ℕ} {e : G.edgeSet} :
    e ∈ G.ballEdgeSet v n ↔ ∀ u ∈ (e : Sym2 V), u ∈ G.graphDistBall v n := Iff.rfl

/-- Explicit endpoint characterization of membership in `G.ballEdgeSet v n` for `s(u, w)`. -/
@[grind =]
theorem mem_ballEdgeSet_mk {V : Type*} {G : SimpleGraph V} {v : V} {n : ℕ} {u w : V}
    (h : s(u, w) ∈ G.edgeSet) :
    (⟨s(u, w), h⟩ : G.edgeSet) ∈ G.ballEdgeSet v n ↔
      u ∈ G.graphDistBall v n ∧ w ∈ G.graphDistBall v n := by
  simp only [mem_ballEdgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- Because every simple graph is loopless, `G.ballEdgeSet v 0` is empty. -/
@[simp]
theorem ballEdgeSet_zero {V : Type*} (G : SimpleGraph V) (v : V) :
    G.ballEdgeSet v 0 = ∅ := by
  ext ⟨e, he⟩
  refine Sym2.ind (fun u w heG ↦ ?_) e he
  simp only [mem_ballEdgeSet_mk, graphDistBall_zero, mem_singleton_iff, mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl rfl
  exact G.loopless.irrefl _ (G.mem_edgeSet.mp heG)

/-- Internal ball edge sets grow monotonically with the radius. -/
theorem ballEdgeSet_mono {V : Type*} (G : SimpleGraph V) (v : V) {m n : ℕ} (h : m ≤ n) :
    G.ballEdgeSet v m ⊆ G.ballEdgeSet v n :=
  fun _ he u hu ↦ G.graphDistBall_mono v h (he u hu)

/-- On a locally finite simple graph, every distance-$n$ sphere is finite. -/
theorem finite_graphDistSphere {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    (n : ℕ) : (G.graphDistSphere v n).Finite := by
  have hfin : Finite (G.RootedSimplePath v n) := G.finite_rootedSimplePath_of_locallyFinite v n
  refine (@finite_range _ _ (Sigma.fst : G.RootedSimplePath v n → V) hfin).subset
    fun u ⟨hr, hd⟩ ↦ ?_
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  exact ⟨⟨u, ⟨p, hp, hlen.trans hd⟩⟩, rfl⟩

/-- On a locally finite simple graph, every closed graph-distance ball is finite. -/
theorem finite_graphDistBall {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v : V) (n : ℕ) :
    (G.graphDistBall v n).Finite := by
  rw [G.graphDistBall_eq_biUnion_graphDistSphere v n]
  exact (finite_le_nat n).biUnion fun k _ ↦ G.finite_graphDistSphere v k

/-- On a locally finite simple graph, every internal ball edge set is finite. -/
theorem finite_ballEdgeSet {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v : V) (n : ℕ) :
    (G.ballEdgeSet v n).Finite := by
  let B : Set V := G.graphDistBall v n
  have hB : B.Finite := G.finite_graphDistBall v n
  have himg : ((fun p : V × V ↦ s(p.1, p.2)) '' (B ×ˢ B)).Finite := (hB.prod hB).image _
  refine (himg.preimage Subtype.val_injective.injOn).subset fun e hmem ↦ ?_
  rcases e with ⟨e_val, _⟩
  change e_val ∈ (fun p : V × V ↦ s(p.1, p.2)) '' (B ×ˢ B)
  have hmem' : ∀ u ∈ e_val, u ∈ B := hmem
  revert hmem'
  refine Sym2.ind (fun u w huw ↦ ?_) e_val
  exact ⟨(u, w), ⟨huw u (Sym2.mem_mk_left u w), huw w (Sym2.mem_mk_right u w)⟩, rfl⟩

/-- On a locally finite simple graph, the set of edges incident to any vertex $v$ is finite. -/
theorem finite_incidentEdgeSet {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    {e : G.edgeSet | v ∈ (e : Sym2 V)}.Finite :=
  ((toFinite (G.incidenceSet v)).preimage Subtype.val_injective.injOn).subset fun _ he ↦
    G.edge_mem_incidenceSet_iff.mpr he

end BallsAndBallEdges

/-! ### Open-walk sphere crossing, ball-edge locality, and isolation positivity -/

section CrossingLocalityAndIsolation

private lemma dist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} (v : V) {x y : V}
    (hadj : G.Adj x y) : G.dist v y ≤ G.dist v x + 1 := by
  calc
    G.dist v y ≤ G.dist v x + G.dist x y := hadj.reachable.dist_triangle_right v
    _ = G.dist v x + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]

private lemma mem_bondReachSetEvent_graphDistSphere_of_walk {V : Type*} {G : SimpleGraph V}
    {ω : G.edgeSet → Bool} {v : V} {n : ℕ} :
    ∀ {x w : V} (_ : (G.bondOpenGraph ω).Walk x w),
      (G.bondOpenGraph ω).Reachable v x → G.dist v x ≤ n → n ≤ G.dist v w →
      ω ∈ G.bondReachSetEvent v (G.graphDistSphere v n)
  | x, _, .nil, hr_vx, hdx, hdw =>
    ⟨x, ⟨hr_vx.mono (G.bondOpenGraph_le ω), le_antisymm hdx hdw⟩, hr_vx⟩
  | x, _, @Walk.cons _ _ _ y _ hadj q, hr_vx, hdx, hdw => by
    by_cases hdx_eq : G.dist v x = n
    · exact ⟨x, ⟨hr_vx.mono (G.bondOpenGraph_le ω), hdx_eq⟩, hr_vx⟩
    · have hlt : G.dist v x < n := lt_of_le_of_ne hdx hdx_eq
      have hdy : G.dist v y ≤ n := (dist_le_add_one_of_adj v hadj.1).trans (Nat.succ_le_of_lt hlt)
      exact mem_bondReachSetEvent_graphDistSphere_of_walk q (hr_vx.trans hadj.reachable) hdy hdw

/-- **Open-walk sphere crossing**: if $v$ reaches $w$ in `G.bondOpenGraph ω` and
$n \le G.\mathrm{dist}\;v\;w$, then $\omega$ connects $v$ to the distance-$n$ sphere
`G.graphDistSphere v n`. -/
theorem mem_bondReachSetEvent_graphDistSphere_of_reachable {V : Type*} (G : SimpleGraph V)
    {ω : G.edgeSet → Bool} {v w : V} {n : ℕ}
    (hr : (G.bondOpenGraph ω).Reachable v w) (hn : n ≤ G.dist v w) :
    ω ∈ G.bondReachSetEvent v (G.graphDistSphere v n) := by
  rcases hr with ⟨p⟩
  exact mem_bondReachSetEvent_graphDistSphere_of_walk p (Reachable.refl v) (by simp) hn

/-- Sphere-reachability events `G.bondReachSetEvent v (G.graphDistSphere v n)` decrease
monotonically with the radius $n \in \mathbb{N}$. -/
theorem antitone_bondReachSetEvent_graphDistSphere {V : Type*} (G : SimpleGraph V) (v : V) :
    Antitone (fun n : ℕ ↦ G.bondReachSetEvent v (G.graphDistSphere v n)) :=
  fun _ _ hmn _ ⟨_, ⟨_, hdw⟩, hrw⟩ ↦
    G.mem_bondReachSetEvent_graphDistSphere_of_reachable hrw (hdw ▸ hmn)

private lemma bondReachSetEvent_graphDistSphere_transfer {V : Type*} {G : SimpleGraph V}
    {v u : V} {n : ℕ} {ω₁ ω₂ : G.edgeSet → Bool}
    (h : ∀ e ∈ G.ballEdgeSet v n, ω₁ e = ω₂ e) (hu : u ∈ G.graphDistSphere v n) :
    ∀ {x : V} (_ : (G.bondOpenGraph ω₁).Walk x u),
      x ∈ G.graphDistBall v n → (G.bondOpenGraph ω₂).Reachable v x →
      ω₂ ∈ G.bondReachSetEvent v (G.graphDistSphere v n)
  | _, .nil, _, hr₂ => ⟨u, hu, hr₂⟩
  | x, @Walk.cons _ _ _ y _ hadj₁ q, hx, hr₂ => by
    by_cases hdx : G.dist v x = n
    · exact ⟨x, ⟨hx.1, hdx⟩, hr₂⟩
    · have hlt : G.dist v x < n := lt_of_le_of_ne hx.2 hdx
      have hy : y ∈ G.graphDistBall v n :=
        ⟨hx.1.trans hadj₁.1.reachable,
          (dist_le_add_one_of_adj v hadj₁.1).trans (Nat.succ_le_of_lt hlt)⟩
      let e₀ : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj₁.1⟩
      have he₀ : e₀ ∈ G.ballEdgeSet v n := (mem_ballEdgeSet_mk _).mpr ⟨hx, hy⟩
      have hadj₂ : (G.bondOpenGraph ω₂).Adj x y := ⟨hadj₁.1, (h e₀ he₀).symm.trans hadj₁.2⟩
      exact bondReachSetEvent_graphDistSphere_transfer h hu q hy (hr₂.trans hadj₂.reachable)

/-- **Ball-edge locality of sphere connection**: membership in
`G.bondReachSetEvent v (G.graphDistSphere v n)` depends only on edge coordinates in
`G.ballEdgeSet v n`. -/
theorem bondReachSetEvent_graphDistSphere_congr {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ)
    {ω₁ ω₂ : G.edgeSet → Bool} (h : ∀ e ∈ G.ballEdgeSet v n, ω₁ e = ω₂ e) :
    ω₁ ∈ G.bondReachSetEvent v (G.graphDistSphere v n) ↔
      ω₂ ∈ G.bondReachSetEvent v (G.graphDistSphere v n) := by
  refine ⟨fun ⟨u, hu, ⟨p⟩⟩ ↦ bondReachSetEvent_graphDistSphere_transfer h hu p
      (G.self_mem_graphDistBall v n) (Reachable.refl v),
    fun ⟨u, hu, ⟨p⟩⟩ ↦ bondReachSetEvent_graphDistSphere_transfer (fun e he ↦ (h e he).symm) hu p
      (G.self_mem_graphDistBall v n) (Reachable.refl v)⟩

/-- **Shifted-radius triangle inclusion**: if $u \in B_n(G, v)$, then any open connection from $u$
to $S_{n + m}(G, v)$ also connects $u$ to $S_m(G, u)$. -/
theorem bondReachSetEvent_graphDistSphere_add_subset {V : Type*} (G : SimpleGraph V) {v u : V}
    {n : ℕ} (hu : u ∈ G.graphDistBall v n) (m : ℕ) :
    G.bondReachSetEvent u (G.graphDistSphere v (n + m)) ⊆
      G.bondReachSetEvent u (G.graphDistSphere u m) := by
  rintro ω ⟨z, ⟨_, hdvz⟩, hruz⟩
  have htri : G.dist v z ≤ G.dist v u + G.dist u z :=
    (hruz.mono (G.bondOpenGraph_le ω)).dist_triangle_right v
  have hm : m ≤ G.dist u z := by
    have hdu : G.dist v u ≤ n := hu.2
    omega
  exact G.mem_bondReachSetEvent_graphDistSphere_of_reachable hruz hm

/-- **Strict positivity of non-connection (`ℝ`-valued)**: on a locally finite graph $G$, if
$u \notin A$ and every edge parameter satisfies $p_e < 1$, then the non-connection event
`(G.bondReachSetEvent u A)ᶜ` has strictly positive probability under `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_real_compl_bondReachSetEvent_pos {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {u : V} {A : Set V} (huA : u ∉ A) {p : G.edgeSet → unitInterval}
    (hp : ∀ e, (p e : ℝ) < 1) :
    0 < (bernoulliProdMeasure p).real (G.bondReachSetEvent u A)ᶜ := by
  let I : Set G.edgeSet := {e : G.edgeSet | u ∈ (e : Sym2 V)}
  have hfinI : I.Finite := G.finite_incidentEdgeSet u
  let _ : Fintype I := hfinI.fintype
  let C : Set (G.edgeSet → Bool) := I.domRestrict ⁻¹' ({fun _ : I ↦ false} : Set (I → Bool))
  have hsub : C ⊆ (G.bondReachSetEvent u A)ᶜ := by
    rintro ω hω ⟨w, hwA, ⟨q⟩⟩
    cases q with
    | nil => exact huA hwA
    | @cons _ y _ hadj _ =>
      let e₀ : G.edgeSet := ⟨s(u, y), G.mem_edgeSet.mpr hadj.1⟩
      have he₀ : e₀ ∈ I := Sym2.mem_mk_left u y
      have hfalse : ω e₀ = false := congrFun (mem_singleton_iff.mp hω) ⟨e₀, he₀⟩
      exact Bool.false_ne_true (hfalse.symm.trans hadj.2)
  have hm_res : Measurable (I.domRestrict : (G.edgeSet → Bool) → (I → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hC_eq : (bernoulliProdMeasure p).real C = ∏ e : I, (1 - (p e.1 : ℝ)) := by
    rw [show C = I.domRestrict ⁻¹' ({fun _ : I ↦ false} : Set (I → Bool)) from rfl,
      ← map_measureReal_apply hm_res (measurableSet_singleton _),
      map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_singleton]
    simp
  have hC_pos : 0 < (bernoulliProdMeasure p).real C := by
    rw [hC_eq]
    exact Finset.prod_pos fun e _ ↦ sub_pos.mpr (hp e.1)
  exact hC_pos.trans_le (measureReal_mono hsub)

/-- **Non-vanishing of non-connection (`ℝ≥0∞`-valued)**: on a locally finite graph $G$, if
$u \notin A$ and every edge parameter satisfies $p_e < 1$, then
`bernoulliProdMeasure p (G.bondReachSetEvent u A)ᶜ ≠ 0`. -/
theorem bernoulliProdMeasure_compl_bondReachSetEvent_ne_zero {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {u : V} {A : Set V} (huA : u ∉ A) {p : G.edgeSet → unitInterval}
    (hp : ∀ e, (p e : ℝ) < 1) :
    bernoulliProdMeasure p (G.bondReachSetEvent u A)ᶜ ≠ 0 := by
  intro h0
  have hpos := G.bernoulliProdMeasure_real_compl_bondReachSetEvent_pos huA hp
  simp [measureReal_def, h0] at hpos

end CrossingLocalityAndIsolation

/-! ### Homogeneous sphere connection probabilities and infinite-cluster limits -/

section SphereProbabilities

/-- Homogeneous radius-$n$ bond sphere connection probability $\theta_n(G, v, p)$: equal to $0$ for
$p < 0$ and to $\mathbb{P}_{G, \mathrm{proj}_{[0, 1]}(p)}^{\mathrm{bond}}(v \leftrightarrow
S_n(G, v))$ for $p \ge 0$. -/
noncomputable def bondSphereTheta {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) (p : ℝ) : ℝ :=
  if p < 0 then 0
  else (G.bondMeasure (projIcc 0 1 zero_le_one p)).real
    (G.bondReachSetEvent v (G.graphDistSphere v n))

/-- Homogeneous radius-$n$ bond sphere disconnection probability
$\pi_n(G, v, p) = 1 - \theta_n(G, v, p)$. -/
noncomputable def bondSpherePi {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) (p : ℝ) : ℝ :=
  1 - G.bondSphereTheta v n p

section ArbitraryGraph

variable {V : Type*} (G : SimpleGraph V) (v : V)

/-- Definitional expansion of `SimpleGraph.bondSphereTheta`. -/
theorem bondSphereTheta_def (n : ℕ) (p : ℝ) :
    G.bondSphereTheta v n p =
      if p < 0 then 0
      else (G.bondMeasure (projIcc 0 1 zero_le_one p)).real
        (G.bondReachSetEvent v (G.graphDistSphere v n)) := rfl

/-- Definitional expansion of `SimpleGraph.bondSpherePi`. -/
theorem bondSpherePi_def (n : ℕ) (p : ℝ) :
    G.bondSpherePi v n p = 1 - G.bondSphereTheta v n p := rfl

/-- For $p < 0$, `G.bondSphereTheta v n p` vanishes. -/
@[simp]
theorem bondSphereTheta_of_lt_zero (n : ℕ) {p : ℝ} (hp : p < 0) :
    G.bondSphereTheta v n p = 0 := by
  simp only [bondSphereTheta_def, hp, ↓reduceIte]

/-- For $p < 0$, `G.bondSpherePi v n p` equals $1$. -/
@[simp]
theorem bondSpherePi_of_lt_zero (n : ℕ) {p : ℝ} (hp : p < 0) :
    G.bondSpherePi v n p = 1 := by
  rw [bondSpherePi_def, G.bondSphereTheta_of_lt_zero v n hp, sub_zero]

/-- On `unitInterval`, `G.bondSphereTheta v n p` coincides with the `bondMeasure` probability of
reaching `G.graphDistSphere v n`. -/
theorem bondSphereTheta_coe (n : ℕ) (p : unitInterval) :
    G.bondSphereTheta v n (p : ℝ) =
      (G.bondMeasure p).real (G.bondReachSetEvent v (G.graphDistSphere v n)) := by
  simp only [bondSphereTheta_def, not_lt.mpr p.2.1, ↓reduceIte, projIcc_val]

/-- For $p \in [0, 1]$, `G.bondSphereTheta v n p` evaluates `(G.bondMeasure ⟨p, hp⟩).real` on
`G.bondReachSetEvent v (G.graphDistSphere v n)`. -/
theorem bondSphereTheta_of_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    G.bondSphereTheta v n p =
      (G.bondMeasure ⟨p, hp⟩).real (G.bondReachSetEvent v (G.graphDistSphere v n)) :=
  G.bondSphereTheta_coe v n ⟨p, hp⟩

/-- At radius $0$, `G.bondSphereTheta v 0 p = 1` for every $p \ge 0$. -/
@[simp]
theorem bondSphereTheta_zero_left {p : ℝ} (hp : 0 ≤ p) :
    G.bondSphereTheta v 0 p = 1 := by
  simp only [bondSphereTheta_def, not_lt.mpr hp, ↓reduceIte, graphDistSphere_zero,
    G.bondReachSetEvent_of_mem (mem_singleton v), probReal_univ]

/-- At radius $0$, `G.bondSpherePi v 0 p = 0` for every $p \ge 0$. -/
@[simp]
theorem bondSpherePi_zero_left {p : ℝ} (hp : 0 ≤ p) :
    G.bondSpherePi v 0 p = 0 := by
  rw [bondSpherePi_def, G.bondSphereTheta_zero_left v hp, sub_self]

/-- At $p = 1$, `G.bondSphereTheta v n 1 = 1` whenever the distance-$n$ sphere around $v$ is
nonempty. -/
theorem bondSphereTheta_one_of_nonempty {n : ℕ} (hS : (G.graphDistSphere v n).Nonempty) :
    G.bondSphereTheta v n 1 = 1 := by
  obtain ⟨u, hu⟩ := hS
  change G.bondSphereTheta v n ((1 : unitInterval) : ℝ) = 1
  rw [G.bondSphereTheta_coe, bondMeasure_def, bernoulliHomMeasure_one]
  exact Measure.dirac_real_apply_of_mem ⟨u, hu, by simpa using hu.1⟩

/-- At $p = 1$, `G.bondSphereTheta v n 1 = 0` when the distance-$n$ sphere around $v$ is empty. -/
theorem bondSphereTheta_one_eq_zero_of_eq_empty {n : ℕ} (hS : G.graphDistSphere v n = ∅) :
    G.bondSphereTheta v n 1 = 0 := by
  change G.bondSphereTheta v n ((1 : unitInterval) : ℝ) = 0
  rw [G.bondSphereTheta_coe, hS, bondReachSetEvent_empty, measureReal_empty]

/-- `G.bondSphereTheta v n p` is nonnegative for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem bondSphereTheta_nonneg (n : ℕ) (p : ℝ) : 0 ≤ G.bondSphereTheta v n p := by
  rw [bondSphereTheta_def]
  split_ifs
  · exact le_rfl
  · exact measureReal_nonneg

/-- `G.bondSphereTheta v n p` is at most $1$ for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem bondSphereTheta_le_one (n : ℕ) (p : ℝ) : G.bondSphereTheta v n p ≤ 1 := by
  rw [bondSphereTheta_def]
  split_ifs
  · exact zero_le_one
  · exact measureReal_le_one

/-- `G.bondSpherePi v n p` is nonnegative for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem bondSpherePi_nonneg (n : ℕ) (p : ℝ) : 0 ≤ G.bondSpherePi v n p :=
  sub_nonneg.mpr (G.bondSphereTheta_le_one v n p)

/-- `G.bondSpherePi v n p` is at most $1$ for all $n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
theorem bondSpherePi_le_one (n : ℕ) (p : ℝ) : G.bondSpherePi v n p ≤ 1 :=
  sub_le_self 1 (G.bondSphereTheta_nonneg v n p)

/-- Complementary partition of unity $\pi_n(G, v, p) + \theta_n(G, v, p) = 1$. -/
@[simp]
theorem bondSpherePi_add_bondSphereTheta (n : ℕ) (p : ℝ) :
    G.bondSpherePi v n p + G.bondSphereTheta v n p = 1 :=
  sub_add_cancel 1 _

/-- Complementary identity $1 - \theta_n(G, v, p) = \pi_n(G, v, p)$. -/
theorem one_sub_bondSphereTheta (n : ℕ) (p : ℝ) :
    1 - G.bondSphereTheta v n p = G.bondSpherePi v n p := rfl

/-- Complementary identity $1 - \pi_n(G, v, p) = \theta_n(G, v, p)$. -/
@[simp]
theorem one_sub_bondSpherePi (n : ℕ) (p : ℝ) :
    1 - G.bondSpherePi v n p = G.bondSphereTheta v n p :=
  sub_sub_cancel 1 _

/-- For fixed $p \in \mathbb{R}$, `n ↦ G.bondSphereTheta v n p` is antitone on $\mathbb{N}$. -/
theorem bondSphereTheta_antitone (p : ℝ) :
    Antitone (fun n : ℕ ↦ G.bondSphereTheta v n p) := by
  intro m n hmn
  simp only [bondSphereTheta_def]
  split_ifs
  · exact le_rfl
  · exact measureReal_mono (G.antitone_bondReachSetEvent_graphDistSphere v hmn)

/-- For fixed $p \in \mathbb{R}$, `n ↦ G.bondSpherePi v n p` is monotone on $\mathbb{N}$. -/
theorem bondSpherePi_mono (p : ℝ) :
    Monotone (fun n : ℕ ↦ G.bondSpherePi v n p) :=
  fun _ _ hmn ↦ sub_le_sub_left (G.bondSphereTheta_antitone v p hmn) 1

end ArbitraryGraph

section CountableGraph

variable {V : Type*} [Countable V] (G : SimpleGraph V) (v : V)

/-- Over countable $V$, `G.bondSpherePi v n p` on `unitInterval` equals the probability of the
complement `(G.bondReachSetEvent v (G.graphDistSphere v n))ᶜ`. -/
theorem bondSpherePi_coe (n : ℕ) (p : unitInterval) :
    G.bondSpherePi v n (p : ℝ) =
      (G.bondMeasure p).real (G.bondReachSetEvent v (G.graphDistSphere v n))ᶜ := by
  rw [bondSpherePi_def, G.bondSphereTheta_coe,
    probReal_compl_eq_one_sub (G.measurableSet_bondReachSetEvent v _)]

/-- Over countable $V$, for $p \in [0, 1]$, `G.bondSpherePi v n p` equals the probability of
`(G.bondReachSetEvent v (G.graphDistSphere v n))ᶜ`. -/
theorem bondSpherePi_of_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    G.bondSpherePi v n p =
      (G.bondMeasure ⟨p, hp⟩).real (G.bondReachSetEvent v (G.graphDistSphere v n))ᶜ :=
  G.bondSpherePi_coe v n ⟨p, hp⟩

/-- Over countable $V$, at $p = 0$ and radius $n \ge 1$, `G.bondSphereTheta v n 0 = 0`. -/
@[simp]
theorem bondSphereTheta_zero_right_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    G.bondSphereTheta v n 0 = 0 := by
  have hnot : (fun _ : G.edgeSet ↦ false) ∉ G.bondReachSetEvent v (G.graphDistSphere v n) := by
    rintro ⟨u, ⟨_, hdu⟩, hru⟩
    rw [bondOpenGraph_false, reachable_bot] at hru
    subst hru
    simp only [dist_self] at hdu
    omega
  change G.bondSphereTheta v n ((0 : unitInterval) : ℝ) = 0
  rw [G.bondSphereTheta_coe, bondMeasure_def, bernoulliHomMeasure_zero, measureReal_def,
    Measure.dirac_apply' _ (G.measurableSet_bondReachSetEvent v _), indicator_of_notMem hnot,
    ENNReal.toReal_zero]

/-- Over countable $V$, at $p = 0$ and radius $n \ge 1$, `G.bondSpherePi v n 0 = 1`. -/
@[simp]
theorem bondSpherePi_zero_right_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    G.bondSpherePi v n 0 = 1 := by
  rw [bondSpherePi_def, G.bondSphereTheta_zero_right_of_one_le v hn, sub_zero]

/-- Over countable $V$, `p ↦ G.bondSphereTheta v n p` is monotone on all of $\mathbb{R}$. -/
theorem bondSphereTheta_mono (n : ℕ) : Monotone (G.bondSphereTheta v n) := by
  intro p q hpq
  by_cases hp : p < 0
  · rw [G.bondSphereTheta_of_lt_zero v n hp]
    exact G.bondSphereTheta_nonneg v n q
  · have hq : ¬q < 0 := not_lt.mpr ((not_lt.mp hp).trans hpq)
    simp only [bondSphereTheta_def, hp, hq, ↓reduceIte, bondMeasure_def]
    exact bernoulliHomMeasure_real_mono_of_isUpperSet (monotone_projIcc zero_le_one hpq)
      (G.isUpperSet_bondReachSetEvent v _) (G.measurableSet_bondReachSetEvent v _)

/-- Over countable $V$, `p ↦ G.bondSpherePi v n p` is antitone on all of $\mathbb{R}$. -/
theorem bondSpherePi_antitone (n : ℕ) : Antitone (G.bondSpherePi v n) :=
  fun _ _ hpq ↦ sub_le_sub_left (G.bondSphereTheta_mono v n hpq) 1

/-- Over countable $V$, for $n \ge 1$ and $p \le 0$, `G.bondSphereTheta v n p = 0`. -/
theorem bondSphereTheta_of_nonpos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≤ 0) :
    G.bondSphereTheta v n p = 0 :=
  le_antisymm
    ((G.bondSphereTheta_mono v n hp).trans_eq (G.bondSphereTheta_zero_right_of_one_le v hn))
    (G.bondSphereTheta_nonneg v n p)

/-- Over countable $V$, for $n \ge 1$ and $p \le 0$, `G.bondSpherePi v n p = 1`. -/
theorem bondSpherePi_of_nonpos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≤ 0) :
    G.bondSpherePi v n p = 1 := by
  rw [bondSpherePi_def, G.bondSphereTheta_of_nonpos v hn hp, sub_zero]

end CountableGraph

/-- Over countable locally finite $G$, for $n \ge 1$ and $p < 1$, `G.bondSpherePi v n p > 0`. -/
theorem bondSpherePi_pos {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p < 1) :
    0 < G.bondSpherePi v n p := by
  by_cases hp0 : p < 0
  · rw [G.bondSpherePi_of_lt_zero v n hp0]; exact zero_lt_one
  · have hmem : p ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hp0, hp.le⟩
    have hv_not : v ∉ G.graphDistSphere v n := fun ⟨_, hdv⟩ ↦ by
      rw [dist_self] at hdv; omega
    rw [G.bondSpherePi_of_mem_Icc v n hmem, bondMeasure_def, bernoulliHomMeasure_def]
    exact G.bernoulliProdMeasure_real_compl_bondReachSetEvent_pos hv_not fun _ ↦ hp

section InfiniteClusterLimit

/-- **Infinite-cluster intersection identity**: on any locally finite simple graph $G$, the open
bond cluster of $v$ is infinite if and only if $v$ reaches the distance-$n$ sphere
`G.graphDistSphere v n` for every $n \in \mathbb{N}$. -/
theorem bondInfClusterEvent_eq_iInter_graphDistSphere {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) :
    G.bondInfClusterEvent v = ⋂ n : ℕ, G.bondReachSetEvent v (G.graphDistSphere v n) := by
  ext ω
  simp only [mem_bondInfClusterEvent, mem_iInter, mem_bondReachSetEvent]
  refine ⟨fun hinf n ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hnot
    refine hinf ((G.finite_graphDistBall v n).subset fun w hw ↦ ?_)
    have hrG : G.Reachable v w := hw.mono (G.bondOpenGraph_le ω)
    refine ⟨hrG, le_of_not_gt fun hgt ↦ hnot ?_⟩
    exact G.mem_bondReachSetEvent_graphDistSphere_of_reachable hw hgt.le
  · choose u hu_sph hu_reach using hall
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨u n, hu_reach n⟩ : G.bondCluster ω v)) := by
      intro m n hmn
      have hu_eq : u m = u n := congrArg Subtype.val hmn
      rw [← (hu_sph m).2, hu_eq, (hu_sph n).2]
    have hinf_coe : Infinite (G.bondCluster ω v) := Infinite.of_injective _ hinj
    exact infinite_coe_iff.mp hinf_coe

/-- On a locally finite simple graph, `G.bondTheta p v ≤ G.bondSphereTheta v n p` for every
$n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem bondTheta_le_bondSphereTheta {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v : V)
    (n : ℕ) (p : unitInterval) :
    G.bondTheta p v ≤ G.bondSphereTheta v n (p : ℝ) := by
  rw [bondTheta_def, G.bondSphereTheta_coe, G.bondInfClusterEvent_eq_iInter_graphDistSphere v]
  exact measureReal_mono (iInter_subset _ n)

/-- **Infinite-cluster limit of $\theta_n$**: on a countable locally finite graph $G$,
`G.bondSphereTheta v n p` converges to `G.bondTheta p v` as $n \to \infty$. -/
theorem tendsto_bondSphereTheta {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) :
    Filter.Tendsto (fun n : ℕ ↦ G.bondSphereTheta v n (p : ℝ))
      Filter.atTop (nhds (G.bondTheta p v)) := by
  simp_rw [G.bondSphereTheta_coe, bondTheta_def, G.bondInfClusterEvent_eq_iInter_graphDistSphere v,
    measureReal_def]
  have htend := tendsto_measure_iInter_atTop (μ := G.bondMeasure p)
    (fun n ↦ (G.measurableSet_bondReachSetEvent v _).nullMeasurableSet)
    (G.antitone_bondReachSetEvent_graphDistSphere v)
    ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend

/-- **Infinite-cluster limit of $\pi_n$**: on a countable locally finite graph $G$,
`G.bondSpherePi v n p` converges to `1 - G.bondTheta p v` as $n \to \infty$. -/
theorem tendsto_bondSpherePi {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) :
    Filter.Tendsto (fun n : ℕ ↦ G.bondSpherePi v n (p : ℝ))
      Filter.atTop (nhds (1 - G.bondTheta p v)) :=
  tendsto_const_nhds.sub (G.tendsto_bondSphereTheta v p)

/-- On a countable locally finite graph $G$, `1 - G.bondTheta p v > 0` for every $p < 1$. -/
theorem one_sub_bondTheta_pos {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) {p : unitInterval} (hp : (p : ℝ) < 1) :
    0 < 1 - G.bondTheta p v :=
  (G.bondSpherePi_pos v le_rfl hp).trans_le
    (sub_le_sub_left (G.bondTheta_le_bondSphereTheta v 1 p) 1)

end InfiniteClusterLimit

end SphereProbabilities

/-! ### Automorphism invariance, vertex-transitivity, and integer-lattice formulas -/

section InvarianceAndIntLattice

open Combinatorics.Grid

/-- Graph isomorphisms map `G.graphDistSphere v n` onto `H.graphDistSphere (φ v) n`. -/
theorem Iso.image_graphDistSphere {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) (n : ℕ) :
    φ '' G.graphDistSphere v n = H.graphDistSphere (φ v) n := by
  ext w
  simp only [mem_image, mem_graphDistSphere]
  refine ⟨fun ⟨u, ⟨hr, hd⟩, heq⟩ ↦ heq ▸ ⟨hr.map φ.toHom, (φ.dist_eq v u).trans hd⟩,
    fun ⟨hr, hd⟩ ↦ ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩⟩
  · have hr' := hr.map φ.symm.toHom
    simpa using hr'
  · rw [← φ.dist_eq v (φ.symm w), φ.apply_symm_apply, hd]

/-- Graph isomorphisms map `G.graphDistBall v n` onto `H.graphDistBall (φ v) n`. -/
theorem Iso.image_graphDistBall {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) (n : ℕ) :
    φ '' G.graphDistBall v n = H.graphDistBall (φ v) n := by
  ext w
  simp only [mem_image, mem_graphDistBall]
  refine ⟨fun ⟨u, ⟨hr, hd⟩, heq⟩ ↦ heq ▸ ⟨hr.map φ.toHom, (φ.dist_eq v u).le.trans hd⟩,
    fun ⟨hr, hd⟩ ↦ ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩⟩
  · have hr' := hr.map φ.symm.toHom
    simpa using hr'
  · rwa [← φ.dist_eq v (φ.symm w), φ.apply_symm_apply]

private lemma Iso.bondSphereTheta_le {V W : Type*} [Countable V] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (v : V) (n : ℕ) (p : ℝ) :
    G.bondSphereTheta v n p ≤ H.bondSphereTheta (φ v) n p := by
  rw [bondSphereTheta_def, bondSphereTheta_def]
  split_ifs
  · exact le_rfl
  · refine precomp_bernoulliHomMeasure_real_le
      (Hom.mapEdgeSet.injective φ.toHom φ.injective) _
      (G.measurableSet_bondReachSetEvent v _) fun η ⟨u, hu, hru⟩ ↦ ?_
    have hu' : φ u ∈ H.graphDistSphere (φ v) n :=
      φ.image_graphDistSphere v n ▸ mem_image_of_mem φ hu
    have hru' : (H.bondOpenGraph η).Reachable (φ v) (φ u) :=
      Reachable.map (⟨φ.toHom, fun ⟨hadj, hω⟩ ↦ ⟨φ.toHom.map_adj hadj, hω⟩⟩ :
        G.bondOpenGraph _ →g H.bondOpenGraph η) hru
    exact ⟨φ u, hu', hru'⟩

/-- Graph isomorphisms preserve `bondSphereTheta` over countable vertex types. -/
theorem Iso.bondSphereTheta_eq {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) (n : ℕ) (p : ℝ) :
    H.bondSphereTheta (φ v) n p = G.bondSphereTheta v n p :=
  le_antisymm (by simpa only [φ.symm_apply_apply] using φ.symm.bondSphereTheta_le (φ v) n p)
    (φ.bondSphereTheta_le v n p)

/-- Graph isomorphisms preserve `bondSpherePi` over countable vertex types. -/
theorem Iso.bondSpherePi_eq {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) (n : ℕ) (p : ℝ) :
    H.bondSpherePi (φ v) n p = G.bondSpherePi v n p := by
  rw [bondSpherePi_def, bondSpherePi_def, φ.bondSphereTheta_eq v n p]

/-- On a countable vertex-transitive graph, `bondSphereTheta` is independent of the vertex. -/
theorem IsVertexTransitive.bondSphereTheta_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (n : ℕ) (p : ℝ) :
    G.bondSphereTheta u n p = G.bondSphereTheta v n p := by
  obtain ⟨φ, rfl⟩ := hvt v u
  exact φ.bondSphereTheta_eq v n p

/-- On a countable vertex-transitive graph, `bondSpherePi` is independent of the vertex. -/
theorem IsVertexTransitive.bondSpherePi_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (n : ℕ) (p : ℝ) :
    G.bondSpherePi u n p = G.bondSpherePi v n p := by
  obtain ⟨φ, rfl⟩ := hvt v u
  exact φ.bondSpherePi_eq v n p

/-- On a countable vertex-transitive graph, `bondTheta` is independent of the vertex. -/
theorem IsVertexTransitive.bondTheta_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (p : unitInterval) (u v : V) :
    G.bondTheta p u = G.bondTheta p v := by
  obtain ⟨φ, rfl⟩ := hvt v u
  exact φ.bondTheta_eq p v

/-- On a countable vertex-transitive graph, `bondCritProb` is independent of the vertex. -/
theorem IsVertexTransitive.bondCritProb_eq {V : Type*} [Countable V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) :
    G.bondCritProb u = G.bondCritProb v := by
  obtain ⟨φ, rfl⟩ := hvt v u
  exact φ.bondCritProb_eq v

/-- The $d$-dimensional integer lattice graph `intLatticeGraph d` is vertex-transitive. -/
theorem isVertexTransitive_intLatticeGraph (d : ℕ) :
    (intLatticeGraph d).IsVertexTransitive :=
  fun u v ↦ ⟨intLatticeTranslateIso (v - u), add_sub_cancel u v⟩

/-- On `intLatticeGraph d`, the graph-distance-$n$ sphere around $v$ equals the $\ell_1$ sphere
`Combinatorics.Grid.intL1Sphere v n`. -/
theorem intLatticeGraph_graphDistSphere_eq (d : ℕ) (v : Fin d → ℤ) (n : ℕ) :
    (intLatticeGraph d).graphDistSphere v n =
      (Combinatorics.Grid.intL1Sphere v n : Set (Fin d → ℤ)) := by
  ext u
  simp [connected_intLatticeGraph d v u]

/-- On `intLatticeGraph d`, the closed graph-distance ball of radius $n$ around $v$ equals the
$\ell_1$ closed ball `Combinatorics.Grid.intL1Ball v n`. -/
theorem intLatticeGraph_graphDistBall_eq (d : ℕ) (v : Fin d → ℤ) (n : ℕ) :
    (intLatticeGraph d).graphDistBall v n =
      (Combinatorics.Grid.intL1Ball v n : Set (Fin d → ℤ)) := by
  ext u
  simp [connected_intLatticeGraph d v u]

private def intOneSign : Bool → ℤ
  | true => 1
  | false => -1

private def intOnePt (z : ℤ) : Fin 1 → ℤ := fun _ ↦ z

private lemma intOnePt_ext {x y : Fin 1 → ℤ} (h : x 0 = y 0) : x = y :=
  funext fun i ↦ Subsingleton.elim i 0 ▸ h

private lemma intLatticeGraph_one_adj_ray (b : Bool) (z : ℤ) :
    (intLatticeGraph 1).Adj (intOnePt (intOneSign b * z))
      (intOnePt (intOneSign b * (z + 1))) := by
  rw [intLatticeGraph_adj, Fin.sum_univ_one]
  cases b <;> dsimp only [intOnePt, intOneSign] <;> ring_nf <;> simp

private def intOneRayEdge (b : Bool) (k : ℕ) : (intLatticeGraph 1).edgeSet :=
  ⟨s(intOnePt (intOneSign b * k), intOnePt (intOneSign b * (k + 1))),
    (intLatticeGraph 1).mem_edgeSet.mpr (intLatticeGraph_one_adj_ray b k)⟩

private lemma intOneRayEdge_injective (b : Bool) : Function.Injective (intOneRayEdge b) := by
  intro i j hij
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h1' := congrFun h1 0
    cases b <;> dsimp only [intOnePt, intOneSign] at h1' <;> omega
  · have h1' := congrFun h1 0
    have h2' := congrFun h2 0
    cases b <;> dsimp only [intOnePt, intOneSign] at h1' h2' <;> omega

private lemma intOneRayEdge_true_ne_false (i j : ℕ) :
    intOneRayEdge true i ≠ intOneRayEdge false j := by
  intro heq
  rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨h1, _⟩
  · have h2' := congrFun h2 0
    dsimp only [intOnePt, intOneSign] at h2'
    omega
  · have h1' := congrFun h1 0
    dsimp only [intOnePt, intOneSign] at h1'
    omega

private lemma open_intOneRayEdge_of_walk (b : Bool) {ω : (intLatticeGraph 1).edgeSet → Bool}
    {k : ℕ} :
    ∀ {x u : Fin 1 → ℤ} (_ : ((intLatticeGraph 1).bondOpenGraph ω).Walk x u),
      intOneSign b * x 0 ≤ (k : ℤ) → (k : ℤ) < intOneSign b * u 0 →
      ω (intOneRayEdge b k) = true
  | _, _, .nil, hx, hu => absurd (hx.trans_lt hu) (lt_irrefl _)
  | x, _, @Walk.cons _ _ _ y _ hadj q, hx, hu => by
    by_cases hy : intOneSign b * y 0 ≤ (k : ℤ)
    · exact open_intOneRayEdge_of_walk b q hy hu
    · have hadj1 : x 0 - y 0 = 1 ∨ x 0 - y 0 = -1 := by
        have h := hadj.1
        rw [intLatticeGraph_adj, Fin.sum_univ_one, ← Int.natCast_natAbs] at h
        omega
      have hx_eq : x = intOnePt (intOneSign b * k) :=
        intOnePt_ext (by cases b <;> dsimp only [intOnePt, intOneSign] at hx hy ⊢ <;> omega)
      have hy_eq : y = intOnePt (intOneSign b * (k + 1)) :=
        intOnePt_ext (by cases b <;> dsimp only [intOnePt, intOneSign] at hx hy ⊢ <;> omega)
      subst hx_eq hy_eq
      exact hadj.2

private lemma reachable_intOneRay (b : Bool) {ω : (intLatticeGraph 1).edgeSet → Bool} :
    ∀ (m : ℕ), (∀ k < m, ω (intOneRayEdge b k) = true) →
      ((intLatticeGraph 1).bondOpenGraph ω).Reachable 0 (intOnePt (intOneSign b * m))
  | 0, _ => by
    have h0 : intOnePt (intOneSign b * ((0 : ℕ) : ℤ)) = 0 := intOnePt_ext (by simp [intOnePt])
    rw [h0]
  | m + 1, hall => by
    have hstep : intOnePt (intOneSign b * ((m + 1 : ℕ) : ℤ)) =
        intOnePt (intOneSign b * ((m : ℤ) + 1)) := intOnePt_ext (by simp [intOnePt])
    rw [hstep]
    exact (reachable_intOneRay b m fun k hk ↦ hall k (Nat.lt_succ_of_lt hk)).trans
      (show ((intLatticeGraph 1).bondOpenGraph ω).Adj (intOnePt (intOneSign b * m))
        (intOnePt (intOneSign b * (m + 1))) from
        ⟨intLatticeGraph_one_adj_ray b m, hall m (Nat.lt_succ_self m)⟩).reachable

private lemma intLatticeGraph_one_bondReachSetEvent_zero_eq (n : ℕ) :
    (intLatticeGraph 1).bondReachSetEvent 0 ((intLatticeGraph 1).graphDistSphere 0 n) =
      {ω | ∀ k : Fin n, ω (intOneRayEdge true k) = true} ∪
        {ω | ∀ k : Fin n, ω (intOneRayEdge false k) = true} := by
  ext ω
  simp only [mem_bondReachSetEvent, intLatticeGraph_graphDistSphere_eq, Finset.mem_coe,
    mem_intL1Sphere, intL1Dist_zero_left, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, ⟨w⟩⟩
    rw [intL1Norm_def, Fin.sum_univ_one] at hu
    rcases (by omega : u 0 = (n : ℤ) ∨ -u 0 = (n : ℤ)) with hpos | hneg
    · exact Or.inl fun k ↦
        open_intOneRayEdge_of_walk true w (by simp [intOneSign]) (by simp [intOneSign]; omega)
    · exact Or.inr fun k ↦
        open_intOneRayEdge_of_walk false w (by simp [intOneSign]) (by simp [intOneSign]; omega)
  · rintro (hpos | hneg)
    · refine ⟨intOnePt (intOneSign true * n), ?_,
        reachable_intOneRay true n fun k hk ↦ hpos ⟨k, hk⟩⟩
      rw [intL1Norm_def, Fin.sum_univ_one]; simp [intOnePt, intOneSign]
    · refine ⟨intOnePt (intOneSign false * n), ?_,
        reachable_intOneRay false n fun k hk ↦ hneg ⟨k, hk⟩⟩
      rw [intL1Norm_def, Fin.sum_univ_one]; simp [intOnePt, intOneSign]

private lemma measurableSet_comap_ray_compl (b : Bool) (n : ℕ) :
    MeasurableSet[MeasurableSpace.comap
      (range fun k : Fin n ↦ intOneRayEdge b k).domRestrict MeasurableSpace.pi]
      {ω : (intLatticeGraph 1).edgeSet → Bool | ∀ k : Fin n, ω (intOneRayEdge b k) = true}ᶜ := by
  let E : Set (intLatticeGraph 1).edgeSet := range fun k : Fin n ↦ intOneRayEdge b k
  refine MeasurableSet.compl
    ⟨⋂ k : Fin n, (fun η : E → Bool ↦ η ⟨intOneRayEdge b k, ⟨k, rfl⟩⟩) ⁻¹' {true},
      MeasurableSet.iInter fun k ↦ (measurableSet_singleton true).preimage
        (measurable_pi_apply _), ?_⟩
  ext ω; simp [E]

private lemma measurableSet_ray (b : Bool) (n : ℕ) :
    MeasurableSet
      {ω : (intLatticeGraph 1).edgeSet → Bool | ∀ k : Fin n, ω (intOneRayEdge b k) = true} := by
  have heq : {ω : (intLatticeGraph 1).edgeSet → Bool | ∀ k : Fin n, ω (intOneRayEdge b k) = true} =
      ⋂ k : Fin n, {ω | ω (intOneRayEdge b k) = true} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply _)

private lemma bondMeasure_real_all_ray_edges (b : Bool) (n : ℕ) (q : unitInterval) :
    ((intLatticeGraph 1).bondMeasure q).real
      {ω | ∀ k : Fin n, ω (intOneRayEdge b k) = true} = (q : ℝ) ^ n := by
  let g : Fin n → (intLatticeGraph 1).edgeSet := fun k ↦ intOneRayEdge b k
  have hg : Function.Injective g := (intOneRayEdge_injective b).comp Fin.val_injective
  let proj : ((intLatticeGraph 1).edgeSet → Bool) → (Fin n → Bool) := fun ω k ↦ ω (g k)
  have hm_proj : Measurable proj := Measurable.of_eval fun k ↦ measurable_pi_apply (g k)
  have hpre : {ω : (intLatticeGraph 1).edgeSet → Bool | ∀ k : Fin n, ω (intOneRayEdge b k) = true} =
      proj ⁻¹' ({fun _ : Fin n ↦ true} : Set (Fin n → Bool)) := by
    ext ω; simp [proj, g, funext_iff]
  rw [hpre, bondMeasure_def, ← map_measureReal_apply hm_proj (measurableSet_singleton _),
    map_precomp_bernoulliHomMeasure hg q, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_singleton]
  simp

/-- **Exact 1D sphere disconnection formula**: on $\mathbb{Z}^1$, for every $x \in \mathbb{Z}^1$,
$n \ge 1$, and $p \in [0, 1]$, $\pi_n(\mathbb{Z}^1, x, p) = (1 - p^n)^2$. -/
theorem intLatticeGraph_one_bondSpherePi (x : Fin 1 → ℤ) {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    (intLatticeGraph 1).bondSpherePi x n p = (1 - p ^ n) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(isVertexTransitive_intLatticeGraph 1).bondSpherePi_eq x 0 (m + 1) p]
  let q : unitInterval := ⟨p, hp⟩
  rw [(intLatticeGraph 1).bondSpherePi_of_mem_Icc 0 (m + 1) hp,
    intLatticeGraph_one_bondReachSetEvent_zero_eq (m + 1), compl_union]
  have hdisj : Disjoint (range fun k : Fin (m + 1) ↦ intOneRayEdge true k)
      (range fun k : Fin (m + 1) ↦ intOneRayEdge false k) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact intOneRayEdge_true_ne_false i j heq.symm
  have hind : IndepSet {ω | ∀ k : Fin (m + 1), ω (intOneRayEdge true k) = true}ᶜ
      {ω | ∀ k : Fin (m + 1), ω (intOneRayEdge false k) = true}ᶜ
      ((intLatticeGraph 1).bondMeasure q) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact (indep_comap_domRestrict_bernoulliProdMeasure _ hdisj).indepSet_of_measurableSet
      (measurableSet_comap_ray_compl true (m + 1)) (measurableSet_comap_ray_compl false (m + 1))
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, probReal_compl_eq_one_sub (measurableSet_ray true (m + 1)),
    probReal_compl_eq_one_sub (measurableSet_ray false (m + 1)),
    bondMeasure_real_all_ray_edges true (m + 1) q,
    bondMeasure_real_all_ray_edges false (m + 1) q]
  simp [q, sq]

/-- **Exact 1D sphere connection formula**: on $\mathbb{Z}^1$, for every $x \in \mathbb{Z}^1$,
$n \ge 1$, and $p \in [0, 1]$, $\theta_n(\mathbb{Z}^1, x, p) = 1 - (1 - p^n)^2$. -/
theorem intLatticeGraph_one_bondSphereTheta (x : Fin 1 → ℤ) {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    (intLatticeGraph 1).bondSphereTheta x n p = 1 - (1 - p ^ n) ^ 2 := by
  rw [← (intLatticeGraph 1).one_sub_bondSpherePi x n p,
    intLatticeGraph_one_bondSpherePi x hn hp]

end InvarianceAndIntLattice

end SimpleGraph
