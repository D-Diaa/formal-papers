module

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.SiteArmDecay

import PaperLib.Combinatorics.Grid.IntLattice
import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Site Percolation Cutset Functional and Subcritical Decay

This module develops the finite-cutset functional `SimpleGraph.siteCutsetPhi` and the
corresponding cutset critical threshold `SimpleGraph.siteCutsetCritProb` for homogeneous
Bernoulli site percolation on simple undirected graphs `SimpleGraph V`:

1. **Vertex interiors, restricted open walks, and cutset reachability**:
   `SimpleGraph.vertexInterior`, `SimpleGraph.siteOpenWalkIn`, and
   `SimpleGraph.siteCutsetReachEvent`, together with monotonicity in configurations and subsets,
   upper-set structure, and countable/finite-support measurability.
2. **Site cutset functional and cutset critical probability**:
   `SimpleGraph.siteCutsetPhi` and `SimpleGraph.siteCutsetCritProb`, including boundary
   evaluations outside the vertex interior and at $p = 0$, nonnegativity, parameter monotonicity,
   and unit-interval containment.
3. **Vertex-independence and global critical probability**:
   `SimpleGraph.countable_of_connected_locallyFinite`, shortest-path two-point lower bounds
   `SimpleGraph.pow_dist_le_siteTwoPoint`, FKG vertex-independence `SimpleGraph.siteTheta_pos_iff`
   and `SimpleGraph.siteCritProb_eq`, and identification with `SimpleGraph.siteGlobalCritProb`.
4. **Subcritical exponential decay below the cutset threshold**:
   `SimpleGraph.siteTheta_eq_zero_of_lt_siteCutsetCritProb` and
   `SimpleGraph.siteCutsetCritProb_le_siteCritProb`, proved by finite exhaustion and
   conditioning on the open cluster inside the vertex interior, together with concrete witnesses on
   `SimpleGraph.intLatticeGraph` and finite graphs.

## Main declarations

- `SimpleGraph.vertexInterior`, `SimpleGraph.siteOpenWalkIn`,
  `SimpleGraph.siteCutsetReachEvent`: vertex interior, restricted open site walks, and cutset
  reachability events.
- `SimpleGraph.siteCutsetPhi`, `SimpleGraph.siteCutsetCritProb`: site percolation cutset
  functional $\varphi_p^{\mathrm{site}}(v, S)$ and cutset critical probability
  $\tilde{p}_c^{\mathrm{site}}(G)$.
- `SimpleGraph.countable_of_connected_locallyFinite`, `SimpleGraph.pow_dist_le_siteTwoPoint`,
  `SimpleGraph.siteTheta_pos_iff`, `SimpleGraph.siteCritProb_eq`,
  `SimpleGraph.siteGlobalCritProb`, `SimpleGraph.siteCritProb_eq_siteGlobalCritProb`:
  countability of connected locally finite graphs, FKG connectivity bounds, and vertex
  invariance of $p_c^{\mathrm{site}}(G, v)$.
- `SimpleGraph.siteTheta_eq_zero_of_lt_siteCutsetCritProb`,
  `SimpleGraph.siteCutsetCritProb_le_siteCritProb`: subcritical vanishing of
  $\theta_G^{\mathrm{site}}(p, v)$ below $\tilde{p}_c^{\mathrm{site}}(G)$ and the inequality
  $\tilde{p}_c^{\mathrm{site}}(G) \le p_c^{\mathrm{site}}(G, v)$.
- `SimpleGraph.siteCutsetPhi_intLatticeGraph_ball_one`,
  `SimpleGraph.one_div_two_mul_le_intLatticeGraph_siteCutsetCritProb`,
  `SimpleGraph.siteCutsetCritProb_eq_one_of_finite`: concrete evaluations and lower bounds on
  $\mathbb{Z}^d$ and finite graphs.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma sSup_image_unitInterval_mem_Icc (S : Set unitInterval) :
    sSup ((Subtype.val : unitInterval → ℝ) '' S) ∈ Set.Icc (0 : ℝ) 1 := by
  set I := (Subtype.val : unitInterval → ℝ) '' S
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, Real.sSup_empty]
    exact ⟨le_rfl, zero_le_one⟩
  · have hI' := hI
    obtain ⟨_, ⟨q, hq, rfl⟩⟩ := hI
    exact ⟨q.2.1.trans (le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨q, hq, rfl⟩),
      csSup_le hI' (by rintro _ ⟨r, _, rfl⟩; exact r.2.2)⟩

private lemma sSup_image_unitInterval_eq_one {P : unitInterval → Prop} (hP : ∀ q, P q) :
    sSup ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | P q}) = 1 := by
  rw [show (Subtype.val : unitInterval → ℝ) '' {q | P q} = Set.Icc (0 : ℝ) 1 from
    Set.ext fun x ↦ ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.2, fun hx ↦ ⟨⟨x, hx⟩, hP _, rfl⟩⟩,
    csSup_Icc zero_le_one]

/-! ### Vertex interiors, restricted open walks, and cutset reachability -/

section VertexInteriorAndWalks

variable {V : Type*} (G : SimpleGraph V)

/-- The vertex interior $\mathrm{int}_G(S)$ of $S \subseteq V$: vertices $u \in S$ all of whose
neighbors in $G$ also belong to $S$. -/
def vertexInterior (S : Set V) : Set V :=
  {u ∈ S | ∀ w : V, G.Adj u w → w ∈ S}

/-- Definitional expansion of `SimpleGraph.vertexInterior`. -/
theorem vertexInterior_def (S : Set V) :
    G.vertexInterior S = {u ∈ S | ∀ w : V, G.Adj u w → w ∈ S} := rfl

/-- Membership characterization of `SimpleGraph.vertexInterior`. -/
@[simp, grind =]
theorem mem_vertexInterior {S : Set V} {u : V} :
    u ∈ G.vertexInterior S ↔ u ∈ S ∧ ∀ w : V, G.Adj u w → w ∈ S := Iff.rfl

/-- Every vertex in `G.vertexInterior S` belongs to `S`. -/
theorem vertexInterior_subset (S : Set V) : G.vertexInterior S ⊆ S :=
  fun _ h ↦ h.1

/-- `SimpleGraph.vertexInterior` is monotone under set inclusion. -/
theorem vertexInterior_mono : Monotone G.vertexInterior :=
  fun _ _ hST _ ⟨huS, huN⟩ ↦ ⟨hST huS, fun w haw ↦ hST (huN w haw)⟩

/-- The vertex interior of `Set.univ` is `Set.univ`. -/
@[simp]
theorem vertexInterior_univ : G.vertexInterior Set.univ = Set.univ := by
  ext; simp

/-- The vertex interior of the empty set is empty. -/
@[simp]
theorem vertexInterior_empty : G.vertexInterior ∅ = ∅ := by
  ext; simp

private lemma siteOpenGraph_le (σ : V → Bool) : G.siteOpenGraph σ ≤ G :=
  fun _ _ h ↦ h.1

private lemma walk_siteOpenGraph_true {σ : V → Bool} :
    ∀ {x y : V} (p : (G.siteOpenGraph σ).Walk x y),
      σ x = true → ∀ w ∈ p.support, σ w = true
  | _, _, .nil, hx, _, hw => (List.mem_singleton.mp hw) ▸ hx
  | _, _, .cons hadj q, _, w, hw =>
      (List.mem_cons.mp hw).elim (fun h ↦ h.symm ▸ hadj.2.1)
        (walk_siteOpenGraph_true q hadj.2.2 w)

private lemma walk_to_siteOpenGraph {σ : V → Bool} :
    ∀ {x y : V} (p : G.Walk x y), (∀ w ∈ p.support, σ w = true) →
      ∃ q : (G.siteOpenGraph σ).Walk x y, q.support = p.support
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | _, _, .cons hadj p, hp => by
      have hp' : ∀ w ∈ p.support, σ w = true :=
        fun w hw ↦ hp w (Walk.support_cons hadj p ▸ List.mem_cons_of_mem _ hw)
      obtain ⟨q, hq⟩ := walk_to_siteOpenGraph p hp'
      have hadj' : (G.siteOpenGraph σ).Adj _ _ :=
        ⟨hadj, hp _ (Walk.start_mem_support _), hp' _ p.start_mem_support⟩
      exact ⟨.cons hadj' q, by rw [Walk.support_cons, Walk.support_cons, hq]⟩

/-- Open-site walk predicate inside a vertex subset $U \subseteq V$: $u$ is open under $\sigma$
and there is a walk in `G.siteOpenGraph σ` from $u$ to $v$ whose entire support lies in $U$. -/
def siteOpenWalkIn (σ : V → Bool) (U : Set V) (u v : V) : Prop :=
  σ u = true ∧ ∃ w : (G.siteOpenGraph σ).Walk u v, ∀ x ∈ w.support, x ∈ U

/-- Definitional expansion of `SimpleGraph.siteOpenWalkIn`. -/
theorem siteOpenWalkIn_def (σ : V → Bool) (U : Set V) (u v : V) :
    G.siteOpenWalkIn σ U u v ↔
      σ u = true ∧ ∃ w : (G.siteOpenGraph σ).Walk u v, ∀ x ∈ w.support, x ∈ U := Iff.rfl

/-- Walk characterization of `SimpleGraph.siteOpenWalkIn`: there exists a walk in $G$ from $u$
to $v$ along which every vertex is open under $\sigma$ and belongs to $U$. -/
theorem siteOpenWalkIn_iff_exists_walk (σ : V → Bool) (U : Set V) (u v : V) :
    G.siteOpenWalkIn σ U u v ↔
      ∃ w : G.Walk u v, ∀ x ∈ w.support, σ x = true ∧ x ∈ U := by
  constructor
  · rintro ⟨hu, ⟨w, hwU⟩⟩
    refine ⟨w.mapLe (G.siteOpenGraph_le σ), fun x hx ↦ ?_⟩
    rw [Walk.mapLe, Walk.support_map] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact ⟨G.walk_siteOpenGraph_true w hu z hz, hwU z hz⟩
  · rintro ⟨w, hw⟩
    obtain ⟨q, hq⟩ := G.walk_to_siteOpenGraph w fun x hx ↦ (hw x hx).1
    exact ⟨(hw u (Walk.start_mem_support w)).1, ⟨q, fun x hx ↦ (hw x (hq ▸ hx)).2⟩⟩

/-- `SimpleGraph.siteOpenWalkIn` is monotone with respect to the vertex configuration $\sigma$. -/
theorem siteOpenWalkIn_mono_config {σ₁ σ₂ : V → Bool} (hσ : σ₁ ≤ σ₂) (U : Set V) (u v : V)
    (h : G.siteOpenWalkIn σ₁ U u v) : G.siteOpenWalkIn σ₂ U u v := by
  rw [siteOpenWalkIn_iff_exists_walk] at h ⊢
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x hx ↦ ⟨Bool.le_iff_imp.mp (hσ x) (hw x hx).1, (hw x hx).2⟩⟩

/-- `SimpleGraph.siteOpenWalkIn` is monotone with respect to the restricting vertex set $U$. -/
theorem siteOpenWalkIn_mono_set (σ : V → Bool) {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂) (u v : V)
    (h : G.siteOpenWalkIn σ U₁ u v) : G.siteOpenWalkIn σ U₂ u v :=
  ⟨h.1, let ⟨w, hw⟩ := h.2; ⟨w, fun x hx ↦ hU (hw x hx)⟩⟩

/-- Over `Set.univ`, `G.siteOpenWalkIn σ Set.univ u v` coincides with membership of $v$ in the
open site cluster `G.siteCluster σ u`. -/
theorem siteOpenWalkIn_univ_iff (σ : V → Bool) (u v : V) :
    G.siteOpenWalkIn σ Set.univ u v ↔ v ∈ G.siteCluster σ u := by
  rw [siteOpenWalkIn_iff_exists_walk, mem_siteCluster_iff_exists_walk]
  simp

private lemma siteOpenWalkIn_self {σ : V → Bool} {U : Set V} {v : V} :
    G.siteOpenWalkIn σ U v v ↔ σ v = true ∧ v ∈ U := by
  rw [siteOpenWalkIn_iff_exists_walk]
  refine ⟨fun ⟨w, hw⟩ ↦ hw v (Walk.start_mem_support w), fun ⟨hσ, hv⟩ ↦ ⟨.nil, fun x hx ↦ ?_⟩⟩
  rw [Walk.support_nil, List.mem_singleton] at hx
  exact hx ▸ ⟨hσ, hv⟩

private lemma siteOpenWalkIn_start_mem {σ : V → Bool} {U : Set V} {u v : V}
    (h : G.siteOpenWalkIn σ U u v) : u ∈ U := by
  rw [siteOpenWalkIn_iff_exists_walk] at h
  obtain ⟨w, hw⟩ := h
  exact (hw u (Walk.start_mem_support w)).2

private lemma siteOpenWalkIn_end_mem {σ : V → Bool} {U : Set V} {u v : V}
    (h : G.siteOpenWalkIn σ U u v) : v ∈ U := by
  rw [siteOpenWalkIn_iff_exists_walk] at h
  obtain ⟨w, hw⟩ := h
  exact (hw v (Walk.end_mem_support w)).2

private lemma siteOpenWalkIn_concat {σ : V → Bool} {U : Set V} {u v w : V}
    (huv : G.siteOpenWalkIn σ U u v) (hvw : G.Adj v w) (hσw : σ w = true) (hwU : w ∈ U) :
    G.siteOpenWalkIn σ U u w := by
  rw [siteOpenWalkIn_iff_exists_walk] at huv ⊢
  obtain ⟨p, hp⟩ := huv
  refine ⟨p.concat hvw, fun x hx ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hp x hx
  · exact ⟨hσw, hwU⟩

private def walkOfFinTuple {G : SimpleGraph V} :
    ∀ (k : ℕ) {u v : V} (w : Fin (k + 1) → V),
      w 0 = u → w (Fin.last k) = v →
      (∀ j : Fin k, G.Adj (w j.castSucc) (w j.succ)) → G.Walk u v
  | 0, _, _, w, h0, hlast, _ =>
      ((h0.symm.trans (by simp : w 0 = w (Fin.last 0))).trans hlast) ▸ Walk.nil
  | k + 1, _, _, w, h0, hlast, hadj =>
      Walk.cons (h0 ▸ (by simpa using hadj 0))
        (walkOfFinTuple k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
          simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma mem_support_walkOfFinTuple {G : SimpleGraph V} (k : ℕ) {u v : V}
    (w : Fin (k + 1) → V) (h0 : w 0 = u) (hlast : w (Fin.last k) = v)
    (hadj : ∀ j : Fin k, G.Adj (w j.castSucc) (w j.succ)) {x : V}
    (hx : x ∈ (walkOfFinTuple k w h0 hlast hadj).support) : ∃ i : Fin (k + 1), x = w i := by
  match k with
  | 0 =>
    obtain rfl : u = v := (h0.symm.trans (by simp : w 0 = w (Fin.last 0))).trans hlast
    simp only [walkOfFinTuple, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, hx.trans h0.symm⟩
  | k + 1 =>
    dsimp only [walkOfFinTuple] at hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨0, h0.symm⟩
    · obtain ⟨i, hi⟩ := mem_support_walkOfFinTuple k (fun j ↦ w j.succ) rfl hlast _ hx'
      exact ⟨i.succ, hi⟩

/-- Over a countable vertex type $V$, the event `{σ | G.siteOpenWalkIn σ U u v}` is measurable. -/
theorem measurableSet_siteOpenWalkIn [Countable V] (U : Set V) (u v : V) :
    MeasurableSet {σ : V → Bool | G.siteOpenWalkIn σ U u v} := by
  have heq : {σ : V → Bool | G.siteOpenWalkIn σ U u v} =
      ⋃ (k : ℕ) (w : Fin (k + 1) → V) (_ : w 0 = u) (_ : w (Fin.last k) = v)
        (_ : ∀ j : Fin k, G.Adj (w j.castSucc) (w j.succ)) (_ : ∀ i : Fin (k + 1), w i ∈ U),
        ⋂ i : Fin (k + 1), {σ : V → Bool | σ (w i) = true} := by
    ext σ
    simp only [Set.mem_ofPred_eq, siteOpenWalkIn_iff_exists_walk, Set.mem_iUnion, Set.mem_iInter,
      exists_prop]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length,
        fun j ↦ by simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt,
        fun i ↦ (hp _ (p.getVert_mem_support i)).2,
        fun i ↦ (hp _ (p.getVert_mem_support i)).1⟩
    · rintro ⟨k, w, h0, hlast, hadj, hU, hopen⟩
      refine ⟨walkOfFinTuple k w h0 hlast hadj, fun x hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := mem_support_walkOfFinTuple k w h0 hlast hadj hx
      exact ⟨hopen i, hU i⟩
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun w ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun i ↦ ?_
  exact (measurableSet_singleton true).preimage (measurable_pi_apply (w i))

/-- Cutset reachability event $\{v \xleftrightarrow{\mathrm{int}(S)} A\}$: site configurations in
which $v$ reaches some vertex $x \in A$ via an open site walk inside `G.vertexInterior S`. -/
def siteCutsetReachEvent (S : Set V) (v : V) (A : Set V) : Set (V → Bool) :=
  {σ | ∃ x ∈ A, G.siteOpenWalkIn σ (G.vertexInterior S) v x}

/-- Definitional expansion of `SimpleGraph.siteCutsetReachEvent`. -/
theorem siteCutsetReachEvent_def (S : Set V) (v : V) (A : Set V) :
    G.siteCutsetReachEvent S v A =
      {σ | ∃ x ∈ A, G.siteOpenWalkIn σ (G.vertexInterior S) v x} := rfl

/-- Membership characterization of `SimpleGraph.siteCutsetReachEvent`. -/
@[simp, grind =]
theorem mem_siteCutsetReachEvent {S : Set V} {v : V} {A : Set V} {σ : V → Bool} :
    σ ∈ G.siteCutsetReachEvent S v A ↔
      ∃ x ∈ A, G.siteOpenWalkIn σ (G.vertexInterior S) v x := Iff.rfl

/-- `SimpleGraph.siteCutsetReachEvent` is an increasing (upper) event on `V → Bool`. -/
theorem isUpperSet_siteCutsetReachEvent (S : Set V) (v : V) (A : Set V) :
    IsUpperSet (G.siteCutsetReachEvent S v A) :=
  fun _ _ hle ⟨x, hxA, hwalk⟩ ↦ ⟨x, hxA, G.siteOpenWalkIn_mono_config hle _ v x hwalk⟩

/-- Over a countable vertex type $V$, `G.siteCutsetReachEvent S v A` is measurable. -/
theorem measurableSet_siteCutsetReachEvent [Countable V] (S : Set V) (v : V) (A : Set V) :
    MeasurableSet (G.siteCutsetReachEvent S v A) := by
  have heq : G.siteCutsetReachEvent S v A =
      ⋃ x : A, {σ : V → Bool | G.siteOpenWalkIn σ (G.vertexInterior S) v x.1} := by
    ext σ
    simp only [mem_siteCutsetReachEvent, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists,
      exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun x ↦ G.measurableSet_siteOpenWalkIn (G.vertexInterior S) v x.1

private lemma measurableSet_of_domRestrict_finite {U : Set V} (hU : U.Finite)
    {E : Set (V → Bool)}
    (hdep : ∀ σ₁ σ₂ : V → Bool, (∀ x ∈ U, σ₁ x = σ₂ x) → (σ₁ ∈ E ↔ σ₂ ∈ E)) :
    MeasurableSet E := by
  have _ : Finite U := hU
  have hpre : E = U.domRestrict ⁻¹' (U.domRestrict '' E) := by
    ext σ
    refine ⟨fun h ↦ ⟨σ, h, rfl⟩, fun ⟨σ', hσ', hEq⟩ ↦ ?_⟩
    exact (hdep σ' σ fun x hx ↦ congr_fun hEq ⟨x, hx⟩).mp hσ'
  rw [hpre]
  exact (Measurable.of_eval fun x : U ↦ measurable_pi_apply x.1)
    (Set.Countable.measurableSet (Set.to_countable _))

/-- When $S \subseteq V$ is finite, `G.siteCutsetReachEvent S v A` depends only on coordinates in
`G.vertexInterior S` and is measurable without a countability assumption on $V$. -/
theorem measurableSet_siteCutsetReachEvent_of_finite {S : Set V} (hS : S.Finite) (v : V)
    (A : Set V) : MeasurableSet (G.siteCutsetReachEvent S v A) := by
  refine measurableSet_of_domRestrict_finite (hS.subset (G.vertexInterior_subset S))
    fun σ₁ σ₂ hEq ↦ ?_
  suffices h : ∀ (η₁ η₂ : V → Bool), (∀ x ∈ G.vertexInterior S, η₁ x = η₂ x) →
      η₁ ∈ G.siteCutsetReachEvent S v A → η₂ ∈ G.siteCutsetReachEvent S v A from
    ⟨h σ₁ σ₂ hEq, h σ₂ σ₁ fun x hx ↦ (hEq x hx).symm⟩
  rintro η₁ η₂ hη ⟨x, hxA, hwalk⟩
  rw [siteOpenWalkIn_iff_exists_walk] at hwalk
  obtain ⟨w, hw⟩ := hwalk
  exact ⟨x, hxA, (G.siteOpenWalkIn_iff_exists_walk η₂ (G.vertexInterior S) v x).mpr
    ⟨w, fun z hz ↦ ⟨(hη z (hw z hz).2) ▸ (hw z hz).1, (hw z hz).2⟩⟩⟩

end VertexInteriorAndWalks

/-! ### Site cutset functional and cutset critical probability -/

section CutsetFunctional

variable {V : Type*} (G : SimpleGraph V)

/-- Site percolation cutset functional $\varphi_p^{\mathrm{site}}(v, S)$: for
$v \in \mathrm{int}_G(S)$, the sum over boundary vertices $y \in S$ adjacent to $S^c$ of
$\mathbb{P}_{G, p}^{\mathrm{site}}(v \xleftrightarrow{\mathrm{int}(S)} N_G(y))$, and $1$ when
$v \notin \mathrm{int}_G(S)$. -/
noncomputable def siteCutsetPhi (p : unitInterval) (v : V) (S : Set V) : ℝ := by
  classical
  exact if v ∈ G.vertexInterior S then
    ∑' y : {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w},
      (G.siteMeasure p).real (G.siteCutsetReachEvent S v (G.neighborSet y))
  else 1

/-- Definitional expansion of `SimpleGraph.siteCutsetPhi`. -/
theorem siteCutsetPhi_def (p : unitInterval) (v : V) (S : Set V) :
    G.siteCutsetPhi p v S =
      @ite ℝ (v ∈ G.vertexInterior S) (Classical.propDecidable _)
        (∑' y : {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w},
          (G.siteMeasure p).real (G.siteCutsetReachEvent S v (G.neighborSet y)))
        1 := rfl

/-- Outside the vertex interior of $S$, `G.siteCutsetPhi p v S` equals $1$. -/
@[simp]
theorem siteCutsetPhi_of_notMem_vertexInterior (p : unitInterval) {v : V} {S : Set V}
    (hv : v ∉ G.vertexInterior S) : G.siteCutsetPhi p v S = 1 := by
  classical simp [siteCutsetPhi, hv]

/-- Inside the vertex interior of $S$, `G.siteCutsetPhi p v S` expands as the boundary series. -/
theorem siteCutsetPhi_of_mem_vertexInterior (p : unitInterval) {v : V} {S : Set V}
    (hv : v ∈ G.vertexInterior S) :
    G.siteCutsetPhi p v S =
      ∑' y : {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w},
        (G.siteMeasure p).real (G.siteCutsetReachEvent S v (G.neighborSet y)) := by
  classical simp [siteCutsetPhi, hv]

/-- `G.siteCutsetPhi p v S` is nonnegative for all $p$, $v$, and $S$. -/
theorem siteCutsetPhi_nonneg (p : unitInterval) (v : V) (S : Set V) :
    0 ≤ G.siteCutsetPhi p v S := by
  by_cases hv : v ∈ G.vertexInterior S
  · rw [G.siteCutsetPhi_of_mem_vertexInterior p hv]
    exact tsum_nonneg fun _ ↦ measureReal_nonneg
  · rw [G.siteCutsetPhi_of_notMem_vertexInterior p hv]
    exact zero_le_one

/-- For finite $S \subseteq V$, `G.siteCutsetPhi p v S` is monotone in $p \in [0, 1]$. -/
theorem siteCutsetPhi_mono (v : V) {S : Set V} (hS : S.Finite) {p q : unitInterval}
    (hpq : p ≤ q) : G.siteCutsetPhi p v S ≤ G.siteCutsetPhi q v S := by
  by_cases hv : v ∈ G.vertexInterior S
  · rw [G.siteCutsetPhi_of_mem_vertexInterior p hv, G.siteCutsetPhi_of_mem_vertexInterior q hv]
    have _ : Finite {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w} := hS.sep _
    let _ : Fintype {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w} := Fintype.ofFinite _
    rw [tsum_fintype, tsum_fintype]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    let U : Set V := G.vertexInterior S
    have _ : Finite U := hS.subset (G.vertexInterior_subset S)
    let E : Set (U → Bool) := U.domRestrict '' G.siteCutsetReachEvent S v (G.neighborSet y)
    have hpre : G.siteCutsetReachEvent S v (G.neighborSet y) = U.domRestrict ⁻¹' E := by
      ext σ
      refine ⟨fun h ↦ ⟨σ, h, rfl⟩, fun ⟨σ', ⟨x, hx, hw⟩, hEq⟩ ↦ ⟨x, hx, ?_⟩⟩
      rw [siteOpenWalkIn_iff_exists_walk] at hw ⊢
      obtain ⟨w, hw'⟩ := hw
      exact ⟨w, fun z hz ↦
        ⟨(congr_fun hEq ⟨z, (hw' z hz).2⟩ : σ' z = σ z).symm.trans (hw' z hz).1, (hw' z hz).2⟩⟩
    have hE_up : IsUpperSet E := by
      classical
      rintro η₁ η₂ hle ⟨σ₁, hσ₁, rfl⟩
      refine ⟨joinSetConfig U (η₂, (Uᶜ : Set V).domRestrict σ₁),
        G.isUpperSet_siteCutsetReachEvent S v (G.neighborSet y) (fun z ↦ ?_) hσ₁, ?_⟩
      · by_cases hz : z ∈ U
        · simpa [joinSetConfig_of_mem U _ hz] using hle ⟨z, hz⟩
        · simp [joinSetConfig_of_notMem U _ hz]
      · ext z; exact joinSetConfig_of_mem U _ z.2
    have hmap : ∀ r : unitInterval,
        (G.siteMeasure r).real (G.siteCutsetReachEvent S v (G.neighborSet y)) =
          (bernoulliHomMeasure U r).real E := fun r ↦ by
      rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def, hpre,
        ← map_domRestrict_bernoulliProdMeasure (fun _ : V ↦ r) U]
      exact (map_measureReal_apply (Measurable.of_eval fun x : U ↦ measurable_pi_apply x.1)
        (Set.Countable.measurableSet (Set.to_countable E))).symm
    rw [hmap p, hmap q]
    exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq hE_up
      (Set.Countable.measurableSet (Set.to_countable E))
  · rw [G.siteCutsetPhi_of_notMem_vertexInterior p hv,
      G.siteCutsetPhi_of_notMem_vertexInterior q hv]

/-- At $p = 0$, `G.siteCutsetPhi 0 v S` vanishes whenever $S$ is finite and
$v \in \mathrm{int}_G(S)$. -/
theorem siteCutsetPhi_zero_of_finite {v : V} {S : Set V} (hS : S.Finite)
    (hv : v ∈ G.vertexInterior S) : G.siteCutsetPhi 0 v S = 0 := by
  have _ : Finite {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w} := hS.sep _
  let _ : Fintype {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w} := Fintype.ofFinite _
  rw [G.siteCutsetPhi_of_mem_vertexInterior 0 hv, tsum_fintype, Finset.sum_eq_zero]
  intro y _
  have hsub : G.siteCutsetReachEvent S v (G.neighborSet y) ⊆ {σ : V → Bool | σ v = true} :=
    fun _ ⟨_, _, hwalk⟩ ↦ hwalk.1
  have hnull : (G.siteMeasure 0).real {σ : V → Bool | σ v = true} = 0 := by
    rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]; simp
  exact measureReal_mono_null hsub hnull

/-- On `Set.univ`, `G.siteCutsetPhi p v Set.univ` vanishes identically. -/
@[simp]
theorem siteCutsetPhi_univ (p : unitInterval) (v : V) :
    G.siteCutsetPhi p v Set.univ = 0 := by
  rw [G.siteCutsetPhi_of_mem_vertexInterior p (by simp)]
  have _ : IsEmpty {y : V // y ∈ (Set.univ : Set V) ∧ ∃ w ∉ (Set.univ : Set V), G.Adj y w} :=
    ⟨fun ⟨_, _, w, hw, _⟩ ↦ hw (Set.mem_univ w)⟩
  exact tsum_empty

/-- Site cutset critical probability
$\tilde{p}_c^{\mathrm{site}}(G) = \sup\{p \in [0, 1] \mid \exists \varepsilon_0 > 0,\,
\forall v \in V,\, \exists S \text{ finite},\, v \in \mathrm{int}_G(S) \wedge
\varphi_p^{\mathrm{site}}(v, S) \le 1 - \varepsilon_0\}$. -/
noncomputable def siteCutsetCritProb : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V, ∃ S : Set V,
      S.Finite ∧ v ∈ G.vertexInterior S ∧ G.siteCutsetPhi p v S ≤ 1 - ε₀})

/-- Definitional expansion of `SimpleGraph.siteCutsetCritProb`. -/
theorem siteCutsetCritProb_def :
    G.siteCutsetCritProb =
      sSup ((Subtype.val : unitInterval → ℝ) ''
        {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V, ∃ S : Set V,
          S.Finite ∧ v ∈ G.vertexInterior S ∧ G.siteCutsetPhi p v S ≤ 1 - ε₀}) := rfl

/-- For every graph $G$, $\tilde{p}_c^{\mathrm{site}}(G) \in [0, 1]$. -/
theorem siteCutsetCritProb_mem_Icc : G.siteCutsetCritProb ∈ Set.Icc (0 : ℝ) 1 :=
  sSup_image_unitInterval_mem_Icc _

end CutsetFunctional

/-! ### Vertex-independence and global critical probability for site percolation -/

section VertexIndependenceAndGlobalCritProb

/-- Every connected, locally finite simple graph has a countable vertex set. -/
theorem countable_of_connected_locallyFinite {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) [G.LocallyFinite] : Countable V := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨v₀⟩ := hconn.nonempty
  let f : (Σ n : ℕ, G.finsetRootedWalkLength n v₀) → V := fun p ↦ p.2.1.1
  have hf : Function.Surjective f := fun v ↦ by
    obtain ⟨w⟩ := hconn v₀ v
    exact ⟨⟨w.length, ⟨⟨v, w⟩, (mem_finsetRootedWalkLength).mpr rfl⟩⟩, rfl⟩
  exact hf.countable

/-- Shortest-walk lower bound $p^{\mathrm{dist}_G(u, v) + 1} \le \tau_{G, p}^{\mathrm{site}}(u, v)$
whenever $u$ reaches $v$ in $G$. -/
theorem pow_dist_le_siteTwoPoint {V : Type*} (G : SimpleGraph V) (p : unitInterval) {u v : V}
    (h : G.Reachable u v) : (p : ℝ) ^ (G.dist u v + 1) ≤ G.siteTwoPoint p u v := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨w, hw_path, hw_len⟩ := h.exists_path_of_dist
  let S : Finset V := w.support.toFinset
  have hcard : S.card = G.dist u v + 1 := by
    rw [List.toFinset_card_of_nodup hw_path.support_nodup, Walk.length_support, hw_len]
  have hle := precomp_bernoulliHomMeasure_real_le Subtype.val_injective p
    (B := G.siteConnEvent u v) (measurableSet_singleton (fun _ : S ↦ true))
    fun σ hσ ↦ (G.mem_siteCluster_iff_exists_walk σ u v).mpr
      ⟨w, fun z hz ↦ congrFun hσ ⟨z, List.mem_toFinset.mpr hz⟩⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton] at hle
  rw [siteTwoPoint_def, siteMeasure_def]
  simpa [hcard] using hle

/-- **FKG supermultiplicativity of two-point site connectivity**:
$\tau_{G, p}^{\mathrm{site}}(u, v)\,\tau_{G, p}^{\mathrm{site}}(v, w) \le
\tau_{G, p}^{\mathrm{site}}(u, w)$. -/
theorem siteTwoPoint_mul_le {V : Type*} [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (u v w : V) :
    G.siteTwoPoint p u v * G.siteTwoPoint p v w ≤ G.siteTwoPoint p u w :=
  (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
    (G.isUpperSet_siteConnEvent u v) (G.isUpperSet_siteConnEvent v w)
    (G.measurableSet_siteConnEvent u v) (G.measurableSet_siteConnEvent v w)).trans
    (measureReal_mono fun _ ⟨⟨hu, huv⟩, ⟨_, hvw⟩⟩ ↦ ⟨hu, huv.trans hvw⟩)

private lemma siteTwoPoint_mul_siteTheta_le {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (u v : V) :
    G.siteTwoPoint p u v * G.siteTheta p v ≤ G.siteTheta p u := by
  refine (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
    (G.isUpperSet_siteConnEvent u v) (G.isUpperSet_siteInfClusterEvent v)
    (G.measurableSet_siteConnEvent u v) (G.measurableSet_siteInfClusterEvent v)).trans
    (measureReal_mono fun σ ⟨⟨hu, huv⟩, hinf⟩ ↦ ?_)
  have hsub : G.siteCluster σ v ⊆ G.siteCluster σ u :=
    fun _ hzv ↦ ⟨hu, huv.trans hzv.2⟩
  exact Set.Infinite.mono hsub hinf

/-- **Graph-distance lower bound for local infinite site-cluster probabilities**:
$p^{\mathrm{dist}_G(u, v) + 1}\,\theta_G^{\mathrm{site}}(p, v) \le
\theta_G^{\mathrm{site}}(p, u)$. -/
theorem pow_dist_mul_siteTheta_le {V : Type*} [Countable V] (G : SimpleGraph V) (p : unitInterval)
    {u v : V} (h : G.Reachable u v) :
    (p : ℝ) ^ (G.dist u v + 1) * G.siteTheta p v ≤ G.siteTheta p u :=
  (mul_le_mul_of_nonneg_right (G.pow_dist_le_siteTwoPoint p h) measureReal_nonneg).trans
    (G.siteTwoPoint_mul_siteTheta_le p u v)

/-- On a connected countable graph, positivity of `siteTheta` is independent of the vertex. -/
theorem siteTheta_pos_iff {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected)
    (p : unitInterval) (u v : V) :
    0 < G.siteTheta p u ↔ 0 < G.siteTheta p v := by
  suffices ∀ a b : V, 0 < G.siteTheta p b → 0 < G.siteTheta p a from ⟨this v u, this u v⟩
  intro a b hb
  by_cases hp0 : p = 0
  · subst hp0; simp at hb
  · exact lt_of_lt_of_le
      (mul_pos (pow_pos (lt_of_le_of_ne p.2.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)) _) hb)
      (G.pow_dist_mul_siteTheta_le p (hconn a b))

/-- On a connected locally finite graph, positivity of `siteTheta` is independent of the
vertex. -/
theorem siteTheta_pos_iff_of_locallyFinite {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    [G.LocallyFinite] (p : unitInterval) (u v : V) :
    0 < G.siteTheta p u ↔ 0 < G.siteTheta p v := by
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  exact G.siteTheta_pos_iff hconn p u v

/-- **Vertex-independence of `siteCritProb`** on any connected countable graph $G$. -/
theorem siteCritProb_eq {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected)
    (u v : V) : G.siteCritProb u = G.siteCritProb v := by
  rw [siteCritProb_def, siteCritProb_def]; congr 2; ext q
  have hpos := G.siteTheta_pos_iff hconn q u v
  exact ⟨fun hu ↦ le_antisymm (not_lt.mp fun hv ↦ (hpos.mpr hv).ne' hu) measureReal_nonneg,
    fun hv ↦ le_antisymm (not_lt.mp fun hu ↦ (hpos.mp hu).ne' hv) measureReal_nonneg⟩

/-- **Vertex-independence of `siteCritProb`** on any connected locally finite graph $G$. -/
theorem siteCritProb_eq_of_locallyFinite {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    [G.LocallyFinite] (u v : V) : G.siteCritProb u = G.siteCritProb v := by
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  exact G.siteCritProb_eq hconn u v

/-- Global site percolation critical probability
$\sup\{p \in [0, 1] \mid \forall v \in V,\, \theta_G^{\mathrm{site}}(p, v) = 0\}$. -/
noncomputable def siteGlobalCritProb {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | ∀ v : V, G.siteTheta p v = 0})

/-- Definitional expansion of `SimpleGraph.siteGlobalCritProb`. -/
theorem siteGlobalCritProb_def {V : Type*} (G : SimpleGraph V) :
    G.siteGlobalCritProb =
      sSup ((Subtype.val : unitInterval → ℝ) ''
        {p : unitInterval | ∀ v : V, G.siteTheta p v = 0}) := rfl

/-- For every graph $G$, `G.siteGlobalCritProb ∈ [0, 1]`. -/
theorem siteGlobalCritProb_mem_Icc {V : Type*} (G : SimpleGraph V) :
    G.siteGlobalCritProb ∈ Set.Icc (0 : ℝ) 1 :=
  sSup_image_unitInterval_mem_Icc _

/-- For every graph $G$ and vertex $v$, `G.siteGlobalCritProb ≤ G.siteCritProb v`. -/
theorem siteGlobalCritProb_le_siteCritProb {V : Type*} (G : SimpleGraph V) (v : V) :
    G.siteGlobalCritProb ≤ G.siteCritProb v :=
  csSup_le_csSup (G.bddAbove_image_siteTheta_eq_zero v)
    ⟨(0 : ℝ), 0, fun w ↦ G.siteTheta_zero w, rfl⟩ (Set.image_mono fun _ hp ↦ hp v)

/-- On a connected countable graph, the vertex-based critical probability `G.siteCritProb v`
coincides with `G.siteGlobalCritProb`. -/
theorem siteCritProb_eq_siteGlobalCritProb {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) (v : V) :
    G.siteCritProb v = G.siteGlobalCritProb := by
  refine le_antisymm (le_of_eq ?_) (G.siteGlobalCritProb_le_siteCritProb v)
  rw [siteCritProb_def, siteGlobalCritProb_def]; congr 2; ext q
  refine ⟨fun hv w ↦ ?_, fun h ↦ h v⟩
  have hpos := G.siteTheta_pos_iff hconn q w v
  exact le_antisymm (not_lt.mp fun hw ↦ (hpos.mp hw).ne' hv) measureReal_nonneg

/-- On a connected locally finite graph, `G.siteCritProb v` coincides with
`G.siteGlobalCritProb`. -/
theorem siteCritProb_eq_siteGlobalCritProb_of_locallyFinite {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) [G.LocallyFinite] (v : V) :
    G.siteCritProb v = G.siteGlobalCritProb := by
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  exact G.siteCritProb_eq_siteGlobalCritProb hconn v

end VertexIndependenceAndGlobalCritProb

/-! ### Subcritical exponential decay below the cutset threshold -/

section SubcriticalCutsetDecay

open Filter
open scoped Topology

private def siteReachSetEvent {V : Type*} (G : SimpleGraph V) (v : V) (A : Set V) :
    Set (V → Bool) :=
  {σ | ∃ u ∈ A, G.siteOpenWalkIn σ Set.univ v u}

private lemma siteReachSetEvent_mono {V : Type*} {G : SimpleGraph V} {v : V} {A B : Set V}
    (hAB : A ⊆ B) : G.siteReachSetEvent v A ⊆ G.siteReachSetEvent v B :=
  fun _ ⟨u, huA, hwalk⟩ ↦ ⟨u, hAB huA, hwalk⟩

private lemma measurableSet_siteReachSetEvent {V : Type*} [Countable V] (G : SimpleGraph V)
    (v : V) (A : Set V) : MeasurableSet (G.siteReachSetEvent v A) := by
  have heq : G.siteReachSetEvent v A =
      ⋃ u : A, {σ : V → Bool | G.siteOpenWalkIn σ Set.univ v u.1} := by
    ext σ
    simp only [siteReachSetEvent, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦ G.measurableSet_siteOpenWalkIn Set.univ v u.1

private lemma siteInfClusterEvent_subset_siteReachSetEvent_compl {V : Type*} (G : SimpleGraph V)
    (v : V) (K : Finset V) :
    G.siteInfClusterEvent v ⊆ G.siteReachSetEvent v (K : Set V)ᶜ := by
  intro σ hinf
  by_contra hnot
  apply hinf
  refine K.finite_toSet.subset fun u hu ↦ ?_
  by_contra huK
  exact hnot ⟨u, huK, (G.siteOpenWalkIn_univ_iff σ v u).mpr hu⟩

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.1 y.1)
        (p₁ : G.Walk u x.1) (p₂ : G.Walk y.1 v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
      by_cases hw : w ∈ S
      · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
        refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
        rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
        · exact hu
        · exact hq₁S z hz'
      · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q,
          fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

private lemma exists_last_exit_walk {V : Type*} {G : SimpleGraph V} {A : Set V}
    {u z : V} (w : G.Walk u z) (hu : u ∈ A) (hz : z ∉ A) :
    ∃ (x y : V), x ∈ A ∧ y ∉ A ∧ G.Adj x y ∧
      ∃ w₂ : G.Walk y z, ∀ q ∈ w₂.support, q ∉ A ∧ q ∈ w.support := by
  obtain ⟨⟨y, hy⟩, ⟨x, hx⟩, hyx, p₁, p₂, hp₁, hw_rev⟩ :=
    exists_first_exit_walk w.reverse (S := Aᶜ) hz (by simpa using hu)
  refine ⟨x, y, by simpa using hx, hy, hyx.symm, p₁.reverse, fun q hq ↦ ?_⟩
  have hq1 : q ∈ p₁.support := by simpa using hq
  refine ⟨hp₁ q hq1, ?_⟩
  have hq2 : q ∈ w.reverse.support := by
    rw [hw_rev, Walk.support_append]
    exact List.mem_append_left _ hq1
  simpa using hq2

private lemma siteOpenWalkIn_of_mem_support {V : Type*} {G : SimpleGraph V}
    {σ : V → Bool} {I : Set V} {v : V} :
    ∀ {a b : V} (w : G.Walk a b), G.siteOpenWalkIn σ I v a →
      (∀ x ∈ w.support, σ x = true ∧ x ∈ I) →
      ∀ z ∈ w.support, G.siteOpenWalkIn σ I v z
  | _, _, .nil, ha, _, z, hz => (List.mem_singleton.mp hz) ▸ ha
  | _, _, .cons hadj q, ha, hq, z, hz => by
      rw [Walk.support_cons] at hz
      have hq' : ∀ x ∈ q.support, σ x = true ∧ x ∈ I :=
        fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)
      have hb : G.siteOpenWalkIn σ I v _ :=
        G.siteOpenWalkIn_concat ha hadj (hq' _ q.start_mem_support).1
          (hq' _ q.start_mem_support).2
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact siteOpenWalkIn_of_mem_support q hb hq' z hz'

private lemma walk_mem_of_closed_boundary {V : Type*} {G : SimpleGraph V}
    {σ : V → Bool} {I : Set V} {A : Set V}
    (hstep : ∀ u ∈ A, ∀ c ∈ I, G.Adj u c → σ c = true → c ∈ A) :
    ∀ {a b : V} (w : G.Walk a b), a ∈ A → (∀ z ∈ w.support, σ z = true ∧ z ∈ I) → b ∈ A
  | _, _, .nil, ha, _ => ha
  | _, _, .cons hadj q, ha, hq => by
      have hq' : ∀ z ∈ q.support, σ z = true ∧ z ∈ I :=
        fun z hz ↦ hq z (Walk.support_cons hadj q ▸ List.mem_cons_of_mem _ hz)
      have hc := hq' _ q.start_mem_support
      exact walk_mem_of_closed_boundary hstep q (hstep _ ha _ hc.2 hadj hc.1) hq'

private lemma siteMeasure_real_siteReachSetEvent_le_cutset {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (v : V) {S : Set V} (hS : S.Finite)
    (hv : v ∈ G.vertexInterior S) {T : Set V} (hT : Disjoint S T) :
    (G.siteMeasure p).real (G.siteReachSetEvent v T) ≤
      ∑' y : {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w},
        (G.siteMeasure p).real (G.siteCutsetReachEvent S v (G.neighborSet y)) *
          (G.siteMeasure p).real (G.siteReachSetEvent y.1 T) := by
  classical
  let I : Set V := G.vertexInterior S
  have hI_fin : I.Finite := hS.subset (G.vertexInterior_subset S)
  let Ifin : Finset V := hI_fin.toFinset
  have hIfin_iff : ∀ x : V, x ∈ Ifin ↔ x ∈ I := fun x ↦ hI_fin.mem_toFinset
  let clusterIn : (V → Bool) → Finset V := fun σ ↦
    Ifin.filter fun u ↦ G.siteOpenWalkIn σ I v u
  have hclusterIn_iff : ∀ (σ : V → Bool) (u : V), u ∈ clusterIn σ ↔ G.siteOpenWalkIn σ I v u :=
    fun σ u ↦ by
      simp only [clusterIn, Finset.mem_filter, hIfin_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.siteOpenWalkIn_end_mem h, h⟩⟩
  have hclusterIn_sub : ∀ σ : V → Bool, clusterIn σ ∈ Ifin.powerset := fun σ ↦
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  let detSet : Finset V → Set V := fun A ↦ (A : Set V) ∪ {q ∈ I | ∃ u ∈ A, G.Adj u q}
  have hdetSet_sub : ∀ A ∈ Ifin.powerset, detSet A ⊆ I := by
    intro A hA x hx
    rcases hx with hxA | ⟨hxI, _⟩
    · exact (hIfin_iff x).mp (Finset.mem_powerset.mp hA hxA)
    · exact hxI
  have hdetSet_fin : ∀ A ∈ Ifin.powerset, (detSet A).Finite :=
    fun A hA ↦ hI_fin.subset (hdetSet_sub A hA)
  have hcluster_dep : ∀ A ∈ Ifin.powerset, v ∈ A →
      ∀ σ₁ σ₂ : V → Bool, (∀ z ∈ detSet A, σ₁ z = σ₂ z) →
        (clusterIn σ₁ = A ↔ clusterIn σ₂ = A) := by
    intro A _ hvA
    suffices hdir : ∀ η₁ η₂ : V → Bool, (∀ z ∈ detSet A, η₁ z = η₂ z) →
        clusterIn η₁ = A → clusterIn η₂ = A from
      fun σ₁ σ₂ hEq ↦ ⟨hdir σ₁ σ₂ hEq, hdir σ₂ σ₁ fun z hz ↦ (hEq z hz).symm⟩
    intro η₁ η₂ hEq hcl₁
    ext u
    rw [hclusterIn_iff]
    constructor
    · intro hu
      rw [siteOpenWalkIn_iff_exists_walk] at hu
      obtain ⟨w, hw⟩ := hu
      refine walk_mem_of_closed_boundary (I := I) (A := (A : Set V)) (σ := η₂)
        (fun a ha c hcI hac hη₂c ↦ ?_) w hvA hw
      by_contra hcA
      have hc_det : c ∈ detSet A := Or.inr ⟨hcI, a, ha, hac⟩
      have hη₁c : η₁ c = true := (hEq c hc_det).trans hη₂c
      have ha_walk : G.siteOpenWalkIn η₁ I v a := (hclusterIn_iff η₁ a).mp (hcl₁ ▸ ha)
      have hc_walk : G.siteOpenWalkIn η₁ I v c := G.siteOpenWalkIn_concat ha_walk hac hη₁c hcI
      exact hcA (hcl₁ ▸ (hclusterIn_iff η₁ c).mpr hc_walk)
    · intro huA
      have hu_walk : G.siteOpenWalkIn η₁ I v u := (hclusterIn_iff η₁ u).mp (hcl₁ ▸ huA)
      rw [siteOpenWalkIn_iff_exists_walk] at hu_walk ⊢
      obtain ⟨w, hw⟩ := hu_walk
      have hv_walk : G.siteOpenWalkIn η₁ I v v := (hclusterIn_iff η₁ v).mp (hcl₁ ▸ hvA)
      refine ⟨w, fun z hz ↦ ⟨?_, (hw z hz).2⟩⟩
      have hz_walk : G.siteOpenWalkIn η₁ I v z := siteOpenWalkIn_of_mem_support w hv_walk hw z hz
      have hzA : z ∈ A := hcl₁ ▸ (hclusterIn_iff η₁ z).mpr hz_walk
      exact (hEq z (Or.inl hzA)).symm.trans (hw z hz).1
  let Bdy := {y : V // y ∈ S ∧ ∃ w ∉ S, G.Adj y w}
  have _ : Finite Bdy := hS.sep _
  let _ : Fintype Bdy := Fintype.ofFinite Bdy
  let C_ev : Finset V → Set (V → Bool) := fun A ↦ {σ | clusterIn σ = A}
  let R_ev : Finset V → V → Set (V → Bool) := fun A y ↦
    {σ | ∃ z ∈ T, G.siteOpenWalkIn σ (detSet A)ᶜ y z}
  have hcover : G.siteReachSetEvent v T ⊆
      ⋃ A ∈ Ifin.powerset.filter (fun A ↦ v ∈ A),
        ⋃ y ∈ Finset.univ.filter (fun y : Bdy ↦ ∃ x ∈ A, G.Adj y.1 x),
          C_ev A ∩ R_ev A y.1 := by
    intro σ ⟨z, hzT, hwalk⟩
    rw [siteOpenWalkIn_iff_exists_walk] at hwalk
    obtain ⟨w, hw⟩ := hwalk
    let A : Finset V := clusterIn σ
    have hv_walk : G.siteOpenWalkIn σ I v v :=
      (siteOpenWalkIn_self (G := G)).mpr ⟨(hw v (Walk.start_mem_support w)).1, hv⟩
    have hvA : v ∈ A := (hclusterIn_iff σ v).mpr hv_walk
    have hzS : z ∉ S := Set.disjoint_right.mp hT hzT
    have hzA : z ∉ (A : Set V) := fun hzA ↦
      hzS (G.vertexInterior_subset S (G.siteOpenWalkIn_end_mem ((hclusterIn_iff σ z).mp hzA)))
    obtain ⟨x, y, hxA, hyA, hxy, w₂, hw₂⟩ := exists_last_exit_walk w hvA hzA
    have hx_walk : G.siteOpenWalkIn σ I v x := (hclusterIn_iff σ x).mp hxA
    have hxI : x ∈ I := G.siteOpenWalkIn_end_mem hx_walk
    have hyS : y ∈ S := hxI.2 y hxy
    have hy_open : σ y = true := (hw y (hw₂ y (Walk.start_mem_support w₂)).2).1
    have hyI : y ∉ I := fun hyI ↦
      hyA ((hclusterIn_iff σ y).mpr (G.siteOpenWalkIn_concat hx_walk hxy hy_open hyI))
    have hy_out : ∃ w_out ∉ S, G.Adj y w_out := by
      by_contra hno
      exact hyI ⟨hyS, fun w hw ↦ by_contra fun hwS ↦ hno ⟨w, hwS, hw⟩⟩
    let yb : Bdy := ⟨y, hyS, hy_out⟩
    have hw₂_out : ∀ q ∈ w₂.support, σ q = true ∧ q ∈ (detSet A)ᶜ := by
      intro q hq
      obtain ⟨hqA, hqw⟩ := hw₂ q hq
      have hq_open : σ q = true := (hw q hqw).1
      refine ⟨hq_open, fun hq_det ↦ ?_⟩
      rcases hq_det with hqA' | ⟨hqI, u, huA, huq⟩
      · exact hqA hqA'
      · have hu_walk : G.siteOpenWalkIn σ I v u := (hclusterIn_iff σ u).mp huA
        exact hqA ((hclusterIn_iff σ q).mpr (G.siteOpenWalkIn_concat hu_walk huq hq_open hqI))
    simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_inter_iff, Finset.mem_univ, true_and,
      exists_prop]
    refine ⟨A, ⟨hclusterIn_sub σ, hvA⟩, yb, ⟨x, hxA, hxy.symm⟩, rfl, z, hzT, ?_⟩
    exact (G.siteOpenWalkIn_iff_exists_walk σ (detSet A)ᶜ y z).mpr ⟨w₂, hw₂_out⟩
  have hindep : ∀ A ∈ Ifin.powerset, v ∈ A → ∀ y : V,
      (G.siteMeasure p).real (C_ev A ∩ R_ev A y) =
        (G.siteMeasure p).real (C_ev A) * (G.siteMeasure p).real (R_ev A y) := by
    intro A hA hvA y
    let U : Set V := detSet A
    have hU_fin : U.Finite := hdetSet_fin A hA
    have _ : Finite U := hU_fin
    let E₁ : Set (U → Bool) := {η | clusterIn (joinSetConfig U (η, fun _ ↦ false)) = A}
    let E₂ : Set ((Uᶜ : Set V) → Bool) :=
      {η | joinSetConfig U (fun _ ↦ false, η) ∈ R_ev A y}
    have hpre₁ : C_ev A = U.domRestrict ⁻¹' E₁ := by
      ext σ
      simp only [C_ev, E₁, Set.mem_preimage, Set.mem_ofPred_eq]
      exact hcluster_dep A hA hvA σ (joinSetConfig U (U.domRestrict σ, fun _ ↦ false))
        fun z hz ↦ (joinSetConfig_of_mem U (U.domRestrict σ, fun _ ↦ false) hz).symm
    have hpre₂ : R_ev A y = (Uᶜ : Set V).domRestrict ⁻¹' E₂ := by
      ext σ
      simp only [R_ev, E₂, Set.mem_preimage, Set.mem_ofPred_eq, siteOpenWalkIn_iff_exists_walk]
      refine exists_congr fun z ↦ and_congr_right fun _ ↦ exists_congr fun w ↦
        forall₂_congr fun q _ ↦ and_congr_left fun hqUc ↦ ?_
      rw [joinSetConfig_of_notMem U _ hqUc]
      rfl
    have hmE₁ : MeasurableSet E₁ := by
      rw [measurableSpace_pi_bool_eq_top]
      trivial
    have hmR : MeasurableSet (R_ev A y) := by
      have heq : R_ev A y = ⋃ z : T, {σ : V → Bool | G.siteOpenWalkIn σ Uᶜ y z.1} := by
        ext σ
        simp only [R_ev, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop, U]
      rw [heq]
      exact MeasurableSet.iUnion fun z ↦ G.measurableSet_siteOpenWalkIn Uᶜ y z.1
    have hjoin_meas : Measurable (fun η : (Uᶜ : Set V) → Bool ↦
        joinSetConfig U (fun _ ↦ false, η)) := by
      refine Measurable.of_eval fun q ↦ ?_
      by_cases hq : q ∈ U
      · have heq : (fun η : (Uᶜ : Set V) → Bool ↦ joinSetConfig U (fun _ ↦ false, η) q) =
            fun _ ↦ false := funext fun η ↦ joinSetConfig_of_mem U _ hq
        rw [heq]; exact measurable_const
      · have heq : (fun η : (Uᶜ : Set V) → Bool ↦ joinSetConfig U (fun _ ↦ false, η) q) =
            fun η ↦ η ⟨q, hq⟩ := funext fun η ↦ joinSetConfig_of_notMem U _ hq
        rw [heq]; exact measurable_pi_apply (⟨q, hq⟩ : (Uᶜ : Set V))
    have hmE₂ : MeasurableSet E₂ := hmR.preimage hjoin_meas
    have mp := measurePreserving_splitSetMeasurableEquiv (fun _ : V ↦ p) U
    have hprod_pre : (splitSetMeasurableEquiv U) ⁻¹' (E₁ ×ˢ E₂) = C_ev A ∩ R_ev A y := by
      rw [hpre₁, hpre₂]
      ext σ
      simp [splitSetMeasurableEquiv_apply]
    rw [siteMeasure_def, bernoulliHomMeasure_def, ← hprod_pre,
      mp.measureReal_preimage (hmE₁.prod hmE₂).nullMeasurableSet, measureReal_prod_prod]
    have h1 : (bernoulliProdMeasure (fun _ : U ↦ p)).real E₁ =
        (bernoulliProdMeasure (fun _ : V ↦ p)).real (U.domRestrict ⁻¹' E₁) := by
      rw [← map_domRestrict_bernoulliProdMeasure (fun _ : V ↦ p) U]
      exact map_measureReal_apply (Measurable.of_eval fun x : U ↦ measurable_pi_apply x.1) hmE₁
    have h2 : (bernoulliProdMeasure (fun _ : (Uᶜ : Set V) ↦ p)).real E₂ =
        (bernoulliProdMeasure (fun _ : V ↦ p)).real ((Uᶜ : Set V).domRestrict ⁻¹' E₂) := by
      rw [← map_domRestrict_bernoulliProdMeasure (fun _ : V ↦ p) (Uᶜ : Set V)]
      exact map_measureReal_apply
        (Measurable.of_eval fun x : (Uᶜ : Set V) ↦ measurable_pi_apply x.1) hmE₂
    rw [h1, h2, ← hpre₁, ← hpre₂]
  have hR_le : ∀ A y, (G.siteMeasure p).real (R_ev A y) ≤
      (G.siteMeasure p).real (G.siteReachSetEvent y T) := fun A y ↦
    measureReal_mono fun σ ⟨z, hzT, hw⟩ ↦
      ⟨z, hzT, G.siteOpenWalkIn_mono_set σ (Set.subset_univ _) y z hw⟩
  have hstep1 : (G.siteMeasure p).real (G.siteReachSetEvent v T) ≤
      ∑ A ∈ Ifin.powerset.filter (fun A ↦ v ∈ A),
        ∑ y ∈ Finset.univ.filter (fun y : Bdy ↦ ∃ x ∈ A, G.Adj y.1 x),
          (G.siteMeasure p).real (C_ev A) * (G.siteMeasure p).real (G.siteReachSetEvent y.1 T) := by
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun A hA ↦ ?_)
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    rcases Finset.mem_filter.mp hA with ⟨hApow, hvA⟩
    rw [hindep A hApow hvA y.1]
    exact mul_le_mul_of_nonneg_left (hR_le A y.1) measureReal_nonneg
  have hswap :
      (∑ A ∈ Ifin.powerset.filter (fun A ↦ v ∈ A),
        ∑ y ∈ Finset.univ.filter (fun y : Bdy ↦ ∃ x ∈ A, G.Adj y.1 x),
          (G.siteMeasure p).real (C_ev A) * (G.siteMeasure p).real (G.siteReachSetEvent y.1 T)) =
      ∑ y : Bdy,
        (∑ A ∈ Ifin.powerset.filter (fun A ↦ v ∈ A ∧ ∃ x ∈ A, G.Adj y.1 x),
          (G.siteMeasure p).real (C_ev A)) *
        (G.siteMeasure p).real (G.siteReachSetEvent y.1 T) := by
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hvA : v ∈ A <;> simp [hvA]
  refine hstep1.trans (hswap.le.trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  let FA := Ifin.powerset.filter (fun A ↦ v ∈ A ∧ ∃ x ∈ A, G.Adj y.1 x)
  have hdisj : (FA : Set (Finset V)).PairwiseDisjoint C_ev := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hmC : ∀ A ∈ FA, MeasurableSet (C_ev A) := by
    intro A hA
    have hApow := (Finset.mem_filter.mp hA).1
    have hvA := (Finset.mem_filter.mp hA).2.1
    exact measurableSet_of_domRestrict_finite (hdetSet_fin A hApow)
      (hcluster_dep A hApow hvA)
  have hsub_cut : (⋃ A ∈ FA, C_ev A) ⊆ G.siteCutsetReachEvent S v (G.neighborSet y.1) := by
    intro σ hσ
    rw [Set.mem_iUnion₂] at hσ
    obtain ⟨A, hA, hσA⟩ := hσ
    obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hA).2.2
    have hcl : clusterIn σ = A := hσA
    exact ⟨x, hxy, (hclusterIn_iff σ x).mp (hcl ▸ hxA)⟩
  rw [← measureReal_biUnion_finset hdisj hmC]
  exact measureReal_mono hsub_cut

private noncomputable def exhaustBall {V : Type*} [DecidableEq V] (Sfin : V → Finset V) :
    ℕ → V → Finset V
  | 0, u => {u}
  | m + 1, u => Sfin u ∪ (Sfin u).biUnion (exhaustBall Sfin m)

private lemma siteTheta_eq_zero_of_cutset_bound {V : Type*} [Countable V] (G : SimpleGraph V)
    (p : unitInterval) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcut : ∀ u : V, ∃ S : Set V,
      S.Finite ∧ u ∈ G.vertexInterior S ∧ G.siteCutsetPhi p u S ≤ 1 - ε₀)
    (v : V) : G.siteTheta p v = 0 := by
  let _ : DecidableEq V := Classical.decEq V
  choose S_of hS_fin hS_int hS_phi using hcut
  have h1ε_nonneg : 0 ≤ 1 - ε₀ := (G.siteCutsetPhi_nonneg p v (S_of v)).trans (hS_phi v)
  have h1ε_lt_one : 1 - ε₀ < 1 := by linarith
  let Sfin : V → Finset V := fun u ↦ (hS_fin u).toFinset
  have hdecay : ∀ (m : ℕ) (u : V),
      (G.siteMeasure p).real (G.siteReachSetEvent u (exhaustBall Sfin m u : Set V)ᶜ) ≤
        (1 - ε₀) ^ m := by
    intro m
    induction m with
    | zero =>
      intro u
      rw [pow_zero]
      exact measureReal_le_one
    | succ m ih =>
      intro u
      have hdisj : Disjoint (S_of u) (exhaustBall Sfin (m + 1) u : Set V)ᶜ := by
        rw [Set.disjoint_compl_right_iff_subset]
        intro x hx
        rw [Finset.mem_coe]
        change x ∈ Sfin u ∪ (Sfin u).biUnion (exhaustBall Sfin m)
        exact Finset.mem_union_left _ ((hS_fin u).mem_toFinset.mpr hx)
      have hcut_u := siteMeasure_real_siteReachSetEvent_le_cutset G p u (hS_fin u) (hS_int u) hdisj
      have _ : Finite {y : V // y ∈ S_of u ∧ ∃ w ∉ S_of u, G.Adj y w} := (hS_fin u).sep _
      let _ : Fintype {y : V // y ∈ S_of u ∧ ∃ w ∉ S_of u, G.Adj y w} := Fintype.ofFinite _
      have hterm : ∀ y : {y : V // y ∈ S_of u ∧ ∃ w ∉ S_of u, G.Adj y w},
          (G.siteMeasure p).real (G.siteCutsetReachEvent (S_of u) u (G.neighborSet y)) *
            (G.siteMeasure p).real (G.siteReachSetEvent y.1 (exhaustBall Sfin (m + 1) u : Set V)ᶜ) ≤
          (G.siteMeasure p).real (G.siteCutsetReachEvent (S_of u) u (G.neighborSet y)) *
            (1 - ε₀) ^ m := by
        intro y
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hsub_ball : exhaustBall Sfin m y.1 ⊆ exhaustBall Sfin (m + 1) u := by
          intro z hz
          change z ∈ Sfin u ∪ (Sfin u).biUnion (exhaustBall Sfin m)
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y.1, (hS_fin u).mem_toFinset.mpr y.2.1, hz⟩)
        have hsub_ev : G.siteReachSetEvent y.1 (exhaustBall Sfin (m + 1) u : Set V)ᶜ ⊆
            G.siteReachSetEvent y.1 (exhaustBall Sfin m y.1 : Set V)ᶜ :=
          siteReachSetEvent_mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hsub_ball))
        exact (measureReal_mono hsub_ev).trans (ih y.1)
      have hsum_le :
          (∑' y : {y : V // y ∈ S_of u ∧ ∃ w ∉ S_of u, G.Adj y w},
            (G.siteMeasure p).real (G.siteCutsetReachEvent (S_of u) u (G.neighborSet y)) *
              (G.siteMeasure p).real
                (G.siteReachSetEvent y.1 (exhaustBall Sfin (m + 1) u : Set V)ᶜ)) ≤
          (∑' y : {y : V // y ∈ S_of u ∧ ∃ w ∉ S_of u, G.Adj y w},
            (G.siteMeasure p).real (G.siteCutsetReachEvent (S_of u) u (G.neighborSet y))) *
            (1 - ε₀) ^ m := by
        rw [tsum_fintype, tsum_fintype, Finset.sum_mul]
        exact Finset.sum_le_sum fun y _ ↦ hterm y
      rw [← G.siteCutsetPhi_of_mem_vertexInterior p (hS_int u)] at hsum_le
      calc
        (G.siteMeasure p).real (G.siteReachSetEvent u (exhaustBall Sfin (m + 1) u : Set V)ᶜ)
          ≤ G.siteCutsetPhi p u (S_of u) * (1 - ε₀) ^ m := hcut_u.trans hsum_le
        _ ≤ (1 - ε₀) * (1 - ε₀) ^ m :=
            mul_le_mul_of_nonneg_right (hS_phi u) (pow_nonneg h1ε_nonneg m)
        _ = (1 - ε₀) ^ (m + 1) := (pow_succ' (1 - ε₀) m).symm
  have htheta_le : ∀ m : ℕ, G.siteTheta p v ≤ (1 - ε₀) ^ m := fun m ↦ by
    rw [siteTheta_def]
    exact (measureReal_mono (G.siteInfClusterEvent_subset_siteReachSetEvent_compl v
      (exhaustBall Sfin m v))).trans (hdecay m v)
  have htend : Tendsto (fun m : ℕ ↦ (1 - ε₀) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nonneg h1ε_lt_one
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall htheta_le)) measureReal_nonneg

/-- **Subcritical vanishing of $\theta_G^{\mathrm{site}}(p, v)$ below
$\tilde{p}_c^{\mathrm{site}}(G)$** (Li 2025, Lemma 2.5): on any infinite, connected, locally
finite simple graph $G$, if $p < \tilde{p}_c^{\mathrm{site}}(G)$ then
$\theta_G^{\mathrm{site}}(p, v) = 0$ for every $v \in V$. -/
theorem siteTheta_eq_zero_of_lt_siteCutsetCritProb {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) [G.LocallyFinite] {p : unitInterval}
    (hp : (p : ℝ) < G.siteCutsetCritProb) : ∀ v : V, G.siteTheta p v = 0 := by
  have hne : ((Subtype.val : unitInterval → ℝ) ''
      {q : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ u : V, ∃ S : Set V,
        S.Finite ∧ u ∈ G.vertexInterior S ∧ G.siteCutsetPhi q u S ≤ 1 - ε₀}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : G.siteCutsetCritProb = 0 := by rw [siteCutsetCritProb_def, hempty, Real.sSup_empty]
    linarith [p.2.1]
  obtain ⟨_, ⟨q, ⟨ε₀, hε₀, hcut⟩, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup hne hp
  have hpq' : p ≤ q := Subtype.mk_le_mk.mpr hpq.le
  have : Countable V := G.countable_of_connected_locallyFinite hconn
  refine siteTheta_eq_zero_of_cutset_bound G p hε₀ (fun u ↦ ?_)
  obtain ⟨S, hSfin, huInt, hphi⟩ := hcut u
  exact ⟨S, hSfin, huInt, (G.siteCutsetPhi_mono u hSfin hpq').trans hphi⟩

/-- For every connected, locally finite simple graph $G$ and every vertex $v \in V$,
$\tilde{p}_c^{\mathrm{site}}(G) \le p_c^{\mathrm{site}}(G, v)$. -/
theorem siteCutsetCritProb_le_siteCritProb {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    [G.LocallyFinite] (v : V) :
    G.siteCutsetCritProb ≤ G.siteCritProb v := by
  by_contra! hlt
  have h0 : 0 ≤ G.siteCritProb v := (G.siteCritProb_mem_Icc v).1
  have h1 : G.siteCutsetCritProb ≤ 1 := G.siteCutsetCritProb_mem_Icc.2
  set m : ℝ := (G.siteCritProb v + G.siteCutsetCritProb) / 2 with hm_def
  let qm : unitInterval := ⟨m, ⟨by linarith [hm_def], by linarith [hm_def]⟩⟩
  have hqm_lt : (qm : ℝ) < G.siteCutsetCritProb := by dsimp [qm]; linarith [hm_def]
  have htheta0 : G.siteTheta qm v = 0 := by
    rcases finite_or_infinite V with hfin | hinf
    · exact G.siteTheta_eq_zero_of_finite qm v
    · exact G.siteTheta_eq_zero_of_lt_siteCutsetCritProb hconn hqm_lt v
  have hle : m ≤ G.siteCritProb v :=
    le_csSup (G.bddAbove_image_siteTheta_eq_zero v) ⟨qm, htheta0, rfl⟩
  linarith [hm_def]

/-- For every connected, locally finite simple graph $G$,
$\tilde{p}_c^{\mathrm{site}}(G) \le p_c^{\mathrm{site}}(G)$. -/
theorem siteCutsetCritProb_le_siteGlobalCritProb {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) [G.LocallyFinite] :
    G.siteCutsetCritProb ≤ G.siteGlobalCritProb := by
  obtain ⟨v⟩ := hconn.nonempty
  rw [← G.siteCritProb_eq_siteGlobalCritProb_of_locallyFinite hconn v]
  exact G.siteCutsetCritProb_le_siteCritProb hconn v

end SubcriticalCutsetDecay

/-! ### Concrete witnesses on the integer lattice and finite graphs -/

section ConcreteWitnesses

open Combinatorics.Grid

private lemma vertexInterior_intL1Ball_one (d : ℕ) (c : Fin d → ℤ) :
    (intLatticeGraph d).vertexInterior (intL1Ball c 1 : Set (Fin d → ℤ)) = {c} := by
  ext x
  simp only [mem_vertexInterior, Finset.mem_coe, mem_intL1Ball, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hN⟩
    by_contra hxc
    have hdist1 : intL1Dist c x = 1 := by
      have hpos : 0 < intL1Dist c x :=
        Nat.pos_of_ne_zero fun h0 ↦ hxc (intL1Dist_eq_zero_iff.mp h0).symm
      omega
    have hadj : (intLatticeGraph d).Adj c x :=
      intLatticeGraph_adj_iff_intL1Dist_eq_one.mpr hdist1
    obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    let step : ℤ := x i - c i
    let w : Fin d → ℤ := x + intAxisPoint d i step
    have hadj_xw : (intLatticeGraph d).Adj x w := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [w, hj], ?_⟩
      simpa [w, step] using abs_sub_comm (c i) (x i) ▸ habs
    have hw_ball := hN w hadj_xw
    have hw_dist : (intL1Dist c w : ℤ) = 2 := by
      rw [natCast_intL1Dist, Finset.sum_eq_single i]
      · simp only [w, Pi.add_apply, intAxisPoint_apply_self, step]
        have habs' : |x i - c i| = 1 := abs_sub_comm (c i) (x i) ▸ habs
        rw [show c i - (x i + (x i - c i)) = -2 * (x i - c i) by ring, abs_mul, habs']
        norm_num
      · intro j _ hj
        simp [w, hj, heq j hj]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    omega
  · rintro rfl
    refine ⟨by simp, fun w hadj ↦ ?_⟩
    exact (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj).le

/-- Exact evaluation of the site cutset functional on the unit $\ell_1$ ball $B^1_1(c)$ in
$\mathbb{Z}^d$: $\varphi_p^{\mathrm{site}}(c, B^1_1(c)) = 2dp$. -/
theorem siteCutsetPhi_intLatticeGraph_ball_one (d : ℕ) (p : unitInterval) (c : Fin d → ℤ) :
    (intLatticeGraph d).siteCutsetPhi p c (intL1Ball c 1 : Set (Fin d → ℤ)) =
      2 * (d : ℝ) * (p : ℝ) := by
  let S : Set (Fin d → ℤ) := (intL1Ball c 1 : Set (Fin d → ℤ))
  have hc_int : c ∈ (intLatticeGraph d).vertexInterior S := by
    rw [vertexInterior_intL1Ball_one]; exact Set.mem_singleton c
  rw [(intLatticeGraph d).siteCutsetPhi_of_mem_vertexInterior p hc_int]
  let Bdy := {y : Fin d → ℤ // y ∈ S ∧ ∃ w ∉ S, (intLatticeGraph d).Adj y w}
  let e : intLatticeNeighbors c ≃ Bdy :=
    { toFun := fun y ↦ ⟨y.1, by
        have hy_adj : (intLatticeGraph d).Adj c y.1 := mem_intLatticeNeighbors.mp y.2
        have hyS : y.1 ∈ S := Finset.mem_coe.mpr
          (mem_intL1Ball.mpr (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hy_adj).le)
        refine ⟨hyS, ?_⟩
        by_contra hno
        have hy_int : y.1 ∈ (intLatticeGraph d).vertexInterior S :=
          ⟨hyS, fun w hw ↦ by_contra fun hwS ↦ hno ⟨w, hwS, hw⟩⟩
        rw [vertexInterior_intL1Ball_one, Set.mem_singleton_iff] at hy_int
        rw [hy_int] at hy_adj
        exact (intLatticeGraph d).loopless.irrefl c hy_adj⟩
      invFun := fun y ↦ ⟨y.1, by
        rcases y with ⟨y, hyS, w, hwS, hyw⟩
        have hy_not_int : y ∉ (intLatticeGraph d).vertexInterior S := fun h ↦ hwS (h.2 w hyw)
        rw [vertexInterior_intL1Ball_one, Set.mem_singleton_iff] at hy_not_int
        have hy_le : intL1Dist c y ≤ 1 := mem_intL1Ball.mp (Finset.mem_coe.mp hyS)
        have hy_pos : 0 < intL1Dist c y :=
          Nat.pos_of_ne_zero fun h0 ↦ hy_not_int (intL1Dist_eq_zero_iff.mp h0).symm
        have hy1 : intL1Dist c y = 1 := by omega
        exact mem_intLatticeNeighbors.mpr (intLatticeGraph_adj_iff_intL1Dist_eq_one.mpr hy1)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hterm : ∀ y : Bdy,
      ((intLatticeGraph d).siteMeasure p).real
        ((intLatticeGraph d).siteCutsetReachEvent S c ((intLatticeGraph d).neighborSet y.1)) =
      (p : ℝ) := by
    intro y
    have hy_adj : (intLatticeGraph d).Adj c y.1 := mem_intLatticeNeighbors.mp (e.symm y).2
    have hev : (intLatticeGraph d).siteCutsetReachEvent S c ((intLatticeGraph d).neighborSet y.1) =
        {σ : (Fin d → ℤ) → Bool | σ c = true} := by
      ext σ
      simp only [mem_siteCutsetReachEvent, mem_neighborSet, Set.mem_ofPred_eq]
      rw [vertexInterior_intL1Ball_one]
      constructor
      · rintro ⟨_, _, hwalk⟩
        exact hwalk.1
      · intro hσc
        exact ⟨c, hy_adj.symm,
          (siteOpenWalkIn_self (G := intLatticeGraph d)).mpr ⟨hσc, Set.mem_singleton c⟩⟩
    rw [hev, siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  simp_rw [hterm]
  rw [← Equiv.tsum_eq e, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- **Lower bound on the lattice site cutset critical probability**: for every dimension
$d \ge 1$, $\frac{1}{2d} \le \tilde{p}_c^{\mathrm{site}}(\mathbb{Z}^d)$. -/
theorem one_div_two_mul_le_intLatticeGraph_siteCutsetCritProb {d : ℕ} (hd : 1 ≤ d) :
    1 / (2 * (d : ℝ)) ≤ (intLatticeGraph d).siteCutsetCritProb := by
  by_contra! hlt
  have h0 : 0 ≤ (intLatticeGraph d).siteCutsetCritProb :=
    (intLatticeGraph d).siteCutsetCritProb_mem_Icc.1
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hd_ge2 : (2 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h_inv_le_half : 1 / (2 * (d : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hd_ge2
  set q : ℝ := ((intLatticeGraph d).siteCutsetCritProb + 1 / (2 * (d : ℝ))) / 2 with hq_def
  have hq0 : 0 ≤ q := by linarith [hq_def, inv_nonneg.mpr hd_pos.le]
  have hq_lt : q < 1 / (2 * (d : ℝ)) := by linarith [hq_def]
  have hq1 : q ≤ 1 := by linarith
  let pq : unitInterval := ⟨q, ⟨hq0, hq1⟩⟩
  let ε₀ : ℝ := 1 - 2 * (d : ℝ) * q
  have h2dq_lt : 2 * (d : ℝ) * q < 1 := (lt_div_iff₀' hd_pos).mp hq_lt
  have hε₀ : 0 < ε₀ := sub_pos.mpr h2dq_lt
  have hmem : pq ∈ {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : Fin d → ℤ,
      ∃ S : Set (Fin d → ℤ), S.Finite ∧ v ∈ (intLatticeGraph d).vertexInterior S ∧
        (intLatticeGraph d).siteCutsetPhi p v S ≤ 1 - ε₀} := by
    refine ⟨ε₀, hε₀, fun v ↦ ⟨(intL1Ball v 1 : Set (Fin d → ℤ)), (intL1Ball v 1).finite_toSet,
      ?_, ?_⟩⟩
    · rw [vertexInterior_intL1Ball_one]; exact Set.mem_singleton v
    · rw [siteCutsetPhi_intLatticeGraph_ball_one]; dsimp [pq, ε₀]; linarith
  have hle : q ≤ (intLatticeGraph d).siteCutsetCritProb :=
    le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨pq, hmem, rfl⟩
  linarith [hq_def]

/-- **Mean-field lower bound on the lattice site critical probability**: for every $d \ge 1$ and
$v \in \mathbb{Z}^d$, $\frac{1}{2d} \le p_c^{\mathrm{site}}(\mathbb{Z}^d, v)$. -/
theorem one_div_two_mul_le_intLatticeGraph_siteCritProb {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℤ) :
    1 / (2 * (d : ℝ)) ≤ (intLatticeGraph d).siteCritProb v :=
  (one_div_two_mul_le_intLatticeGraph_siteCutsetCritProb hd).trans
    ((intLatticeGraph d).siteCutsetCritProb_le_siteCritProb (connected_intLatticeGraph d) v)

/-- On every finite simple graph $G$, the site cutset critical probability equals $1$. -/
@[simp]
theorem siteCutsetCritProb_eq_one_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.siteCutsetCritProb = 1 :=
  sSup_image_unitInterval_eq_one fun p ↦
    ⟨1, zero_lt_one, fun v ↦ ⟨Set.univ, Set.finite_univ, by simp, by simp⟩⟩

/-- Nontrivial sharpness witness on $\mathbb{Z}^1$: $\tilde{p}_c^{\mathrm{site}}(\mathbb{Z}^1) \ge
1/2$, subcritical density $p = 1/3$ has $\theta_{\mathbb{Z}^1}^{\mathrm{site}}(1/3, 0) = 0$, and
unit density $p = 1$ has $\theta_{\mathbb{Z}^1}^{\mathrm{site}}(1, 0) = 1$. -/
theorem exists_nontrivial_siteCutset_witness :
    1 / 2 ≤ (intLatticeGraph 1).siteCutsetCritProb ∧
      (intLatticeGraph 1).siteTheta ⟨1 / 3, by norm_num, by norm_num⟩ 0 = 0 ∧
      (intLatticeGraph 1).siteTheta 1 0 = 1 := by
  have hhalf : 1 / 2 ≤ (intLatticeGraph 1).siteCutsetCritProb := by
    simpa using one_div_two_mul_le_intLatticeGraph_siteCutsetCritProb (d := 1) le_rfl
  have _ : Infinite (Fin 1 → ℤ) :=
    Infinite.of_injective (fun (n : ℤ) (_ : Fin 1) ↦ n) fun _ _ h ↦ congr_fun h 0
  have hsub : (intLatticeGraph 1).siteTheta ⟨1 / 3, by norm_num, by norm_num⟩ 0 = 0 :=
    (intLatticeGraph 1).siteTheta_eq_zero_of_lt_siteCutsetCritProb
      (connected_intLatticeGraph 1) (by dsimp; linarith) 0
  have hone : (intLatticeGraph 1).siteTheta 1 0 = 1 :=
    (intLatticeGraph 1).siteTheta_one_of_infinite
      (Set.infinite_univ.mono fun u _ ↦ connected_intLatticeGraph 1 0 u)
  exact ⟨hhalf, hsub, hone⟩

end ConcreteWitnesses

end SimpleGraph
