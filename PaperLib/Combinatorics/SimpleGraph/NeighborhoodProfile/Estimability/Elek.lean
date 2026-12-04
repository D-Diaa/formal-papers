module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.Estimability.Convergence

import Mathlib.Topology.Sequences

/-!
# Sampling Concentration and Elek's Characterization of Estimable Graph Parameters

Constant-time estimability (`PaperLib.SimpleGraph.FiniteGraph.IsEstimableOn`), bounded-degree
`r`-ball covers (`PaperLib.SimpleGraph.FiniteGraph.ballCoverFinset`), product neighborhood
weights, nested ball restriction (`PaperLib.SimpleGraph.RootedGraph.restrictBall`), second-moment
/ Chebyshev tail bounds for sampled neighborhood profiles, and Elek's characterization theorem
(`PaperLib.SimpleGraph.FiniteGraph.isEstimableOn_iff_forall_isBSConvergent`).

## Main declarations

- `PaperLib.SimpleGraph.FiniteGraph.sampleErrorFrac`,
  `PaperLib.SimpleGraph.FiniteGraph.IsEstimableOn`,
  `PaperLib.SimpleGraph.FiniteGraph.ballCoverFinset`,
  `PaperLib.SimpleGraph.FiniteGraph.mem_ballCoverFinset_of_isBoundedDegree`,
  `PaperLib.SimpleGraph.FiniteGraph.prodNeighborhoodDist`,
  `PaperLib.SimpleGraph.FiniteGraph.IsEstimableOn.tendsto_of_isBSConvergent`.
- `PaperLib.SimpleGraph.RootedGraph.restrictBall`,
  `PaperLib.SimpleGraph.RootedGraphClass.restrictBall`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_restrictBall_of_le`.
- `PaperLib.SimpleGraph.FiniteGraph.sum_sampleNeighborhoodDist_sub_sq_eq`,
  `PaperLib.SimpleGraph.FiniteGraph.sum_sampleNeighborhoodDist_sub_sq_le`,
  `PaperLib.SimpleGraph.FiniteGraph.card_bad_sample_div_le`,
  `PaperLib.SimpleGraph.FiniteGraph.isEstimableOn_of_forall_isBSConvergent`,
  `PaperLib.SimpleGraph.FiniteGraph.isEstimableOn_iff_forall_isBSConvergent`.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Estimability and Elek's Characterization Theorem -/

namespace FiniteGraph

/-- Fraction of `k`-vertex samples `xs : Fin k → G.V` on which `g` deviates from `f G` by more
than `ε` after observing the rooted `r`-ball classes around `xs`. -/
@[expose] noncomputable def sampleErrorFrac (f : FiniteGraph → ℝ) (G : FiniteGraph) (k r : ℕ)
    (g : (Fin k → RootedGraphClass) → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun xs : Fin k → G.V ↦
    ε < |f G - g (fun i ↦ G.rootedBallClass r (xs i))|).card : ℝ) / ((G.card : ℝ) ^ k)

theorem sampleErrorFrac_def (f : FiniteGraph → ℝ) (G : FiniteGraph) (k r : ℕ)
    (g : (Fin k → RootedGraphClass) → ℝ) (ε : ℝ)
    [DecidablePred fun xs : Fin k → G.V ↦
      ε < |f G - g (fun i ↦ G.rootedBallClass r (xs i))|] :
    sampleErrorFrac f G k r g ε =
      ((Finset.univ.filter fun xs : Fin k → G.V ↦
        ε < |f G - g (fun i ↦ G.rootedBallClass r (xs i))|).card : ℝ) / ((G.card : ℝ) ^ k) := by
  dsimp [sampleErrorFrac]; congr 3; ext xs; simp

/-- A function `f : FiniteGraph → ℝ` is *estimable* on `ℱ` if it is a bounded graph parameter
on `ℱ` and for every `ε > 0` there exist `k > 0`, `r > 0`, and an estimator `g` reading `k`
independent uniform `r`-balls that approximates `f G` within `ε` with error probability at most
`ε`. -/
@[expose] def IsEstimableOn (ℱ : Set FiniteGraph) (f : FiniteGraph → ℝ) : Prop :=
  IsGraphParameter f ∧ IsBoundedOn ℱ f ∧
    ∀ ε > 0, ∃ (k r : ℕ) (_ : 0 < k) (_ : 0 < r) (g : (Fin k → RootedGraphClass) → ℝ),
      ∀ G ∈ ℱ, ∀ [Nonempty G.V], sampleErrorFrac f G k r g ε ≤ ε

theorem isEstimableOn_def (ℱ : Set FiniteGraph) (f : FiniteGraph → ℝ) :
    IsEstimableOn ℱ f =
      (IsGraphParameter f ∧ IsBoundedOn ℱ f ∧
        ∀ ε > 0, ∃ (k r : ℕ) (_ : 0 < k) (_ : 0 < r) (g : (Fin k → RootedGraphClass) → ℝ),
          ∀ G ∈ ℱ, ∀ [Nonempty G.V], sampleErrorFrac f G k r g ε ≤ ε) := rfl

@[grind =] theorem isEstimableOn_iff {ℱ : Set FiniteGraph} {f : FiniteGraph → ℝ} :
    IsEstimableOn ℱ f ↔
      IsGraphParameter f ∧ IsBoundedOn ℱ f ∧
        ∀ ε > 0, ∃ (k r : ℕ) (_ : 0 < k) (_ : 0 < r) (g : (Fin k → RootedGraphClass) → ℝ),
          ∀ G ∈ ℱ, ∀ [Nonempty G.V], sampleErrorFrac f G k r g ε ≤ ε := Iff.rfl

/-- Finite cover of all rooted `r`-ball isomorphism classes occurring in `Δ`-bounded-degree
finite graphs. -/
@[expose] noncomputable def ballCoverFinset (Δ r : ℕ) : Finset RootedGraphClass :=
  (finite_boundedDegree_rootedBallClass Δ r).toFinset

theorem ballCoverFinset_def (Δ r : ℕ) :
    ballCoverFinset Δ r = (finite_boundedDegree_rootedBallClass Δ r).toFinset := rfl

theorem mem_ballCoverFinset_of_isBoundedDegree {Δ r : ℕ} {G : FiniteGraph}
    (hG : G.IsBoundedDegree Δ) (x : G.V) :
    G.rootedBallClass r x ∈ ballCoverFinset Δ r := by
  rw [ballCoverFinset, Set.Finite.mem_toFinset]; exact ⟨G, hG, x, rfl⟩

/-- Product empirical weight of a `k`-tuple `t : Fin k → RootedGraphClass` under
`G.neighborhoodDist r`. -/
@[expose] noncomputable def prodNeighborhoodDist (G : FiniteGraph) (r k : ℕ)
    (t : Fin k → RootedGraphClass) : ℝ :=
  ∏ i : Fin k, G.neighborhoodDist r (t i)

theorem prodNeighborhoodDist_def (G : FiniteGraph) (r k : ℕ) (t : Fin k → RootedGraphClass) :
    prodNeighborhoodDist G r k t = ∏ i : Fin k, G.neighborhoodDist r (t i) := rfl

theorem prodNeighborhoodDist_nonneg (G : FiniteGraph) (r k : ℕ)
    (t : Fin k → RootedGraphClass) : 0 ≤ prodNeighborhoodDist G r k t :=
  Finset.prod_nonneg fun i _ ↦ G.neighborhoodDist_nonneg r (t i)

private lemma card_sample_fiber_eq (G : FiniteGraph) (r k : ℕ)
    (S : Finset RootedGraphClass) (hS : ∀ x : G.V, G.rootedBallClass r x ∈ S)
    [DecidableEq RootedGraphClass] (t : Fin k → S) :
    let φ : (Fin k → G.V) → (Fin k → S) := fun xs i ↦ ⟨G.rootedBallClass r (xs i), hS (xs i)⟩
    ((Finset.univ.filter fun xs : Fin k → G.V ↦ φ xs = t).card : ℝ) / ((G.card : ℝ) ^ k) =
      prodNeighborhoodDist G r k (fun i ↦ (t i).1) := by
  intro φ
  have hcard_eq :
      (Finset.univ.filter fun xs : Fin k → G.V ↦ φ xs = t).card =
        ∏ i : Fin k, (Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = (t i).1).card := by
    let e : {xs : Fin k → G.V // φ xs = t} ≃
        Π i : Fin k, {x : G.V // G.rootedBallClass r x = (t i).1} :=
      { toFun := fun ⟨xs, hxs⟩ i ↦ ⟨xs i, congrArg Subtype.val (congrFun hxs i)⟩
        invFun := fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ Subtype.ext (f i).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_subtype _
  rw [hcard_eq, Nat.cast_prod, prodNeighborhoodDist]
  have hpow : (G.card : ℝ) ^ k = ∏ _i : Fin k, (G.card : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (G.neighborhoodDist_def r (t i).1).symm

private lemma sum_prodNeighborhoodDist_filter_eq (G : FiniteGraph) (r k : ℕ)
    (S : Finset RootedGraphClass) (hS : ∀ x : G.V, G.rootedBallClass r x ∈ S)
    (P : (Fin k → RootedGraphClass) → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun xs : Fin k → G.V ↦ P (fun i ↦ G.rootedBallClass r (xs i))).card :
        ℝ) / ((G.card : ℝ) ^ k) =
      ∑ t : Fin k → S,
        if P (fun i ↦ (t i).1) then prodNeighborhoodDist G r k (fun i ↦ (t i).1) else 0 := by
  classical
  let φ : (Fin k → G.V) → (Fin k → S) := fun xs i ↦ ⟨G.rootedBallClass r (xs i), hS (xs i)⟩
  let A := Finset.univ.filter fun xs : Fin k → G.V ↦ P (fun i ↦ G.rootedBallClass r (xs i))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := (Finset.univ : Finset (Fin k → S)))
    (g := φ) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℝ))
  have hnat : (A.card : ℝ) = ∑ _xs ∈ A, (1 : ℝ) := by simp
  rw [hnat, ← hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with hPt
  · have hfilt : (A.filter fun xs ↦ φ xs = t) = Finset.univ.filter fun xs ↦ φ xs = t := by
      ext xs; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rwa [show (fun i ↦ G.rootedBallClass r (xs i)) = fun i ↦ (t i).1 from
        funext fun i ↦ congrArg Subtype.val (congrFun h i)]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, ← card_sample_fiber_eq G r k S hS t]
  · have hfilt : (A.filter fun xs ↦ φ xs = t) = ∅ := by
      ext xs; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hP hφ
      exact hPt ((funext fun i ↦ congrArg Subtype.val (congrFun hφ i)) ▸ hP)
    simp [hfilt]

private lemma sum_prodNeighborhoodDist_eq_one (G : FiniteGraph) [Nonempty G.V] (r k : ℕ)
    (S : Finset RootedGraphClass) (hS : ∀ x : G.V, G.rootedBallClass r x ∈ S) :
    ∑ t : Fin k → S, prodNeighborhoodDist G r k (fun i ↦ (t i).1) = 1 := by
  classical
  have h := sum_prodNeighborhoodDist_filter_eq G r k S hS (fun _ ↦ True)
  simp only [ite_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← card_def, Nat.cast_pow] at h
  have hne : (G.card : ℝ) ^ k ≠ 0 := pow_ne_zero k (by rw [card_def]; positivity)
  rwa [div_self hne, eq_comm] at h

/-- Forward direction of Elek's theorem: an estimable parameter on a bounded-degree family `ℱ`
converges along every Benjamini–Schramm convergent sequence in `ℱ`. -/
theorem IsEstimableOn.tendsto_of_isBSConvergent {Δ : ℕ} {ℱ : Set FiniteGraph}
    (hℱ : ∀ G ∈ ℱ, G.IsBoundedDegree Δ) {f : FiniteGraph → ℝ} (hf : IsEstimableOn ℱ f)
    {G : ℕ → FiniteGraph} (hG : ∀ n : ℕ, G n ∈ ℱ) (hconv : IsBSConvergent G) :
    ∃ L : ℝ, Filter.Tendsto (fun n ↦ f (G n)) Filter.atTop (nhds L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
  let ε : ℝ := min (δ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2ε_lt_δ : 2 * ε < δ := by linarith [min_le_left (δ / 3) (1 / 4)]
  have h1_sub_pos : 0 < 1 - 2 * ε := by linarith [min_le_right (δ / 3) (1 / 4)]
  obtain ⟨k, r, _, _, g, hg⟩ := hf.2.2 ε hε_pos
  let S : Finset RootedGraphClass := ballCoverFinset Δ r
  have hS : ∀ n (x : (G n).V), (G n).rootedBallClass r x ∈ S := fun n x ↦
    mem_ballCoverFinset_of_isBoundedDegree (hℱ (G n) (hG n)) x
  let p : ℕ → (Fin k → S) → ℝ := fun n t ↦ prodNeighborhoodDist (G n) r k (fun i ↦ (t i).1)
  have ht_conv : ∀ t : Fin k → S, ∃ l : ℝ, Filter.Tendsto (fun n ↦ p n t) Filter.atTop (nhds l) :=
    fun t ↦ by
      have hprod : ∀ i : Fin k, ∃ l : ℝ,
          Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r (t i).1) Filter.atTop (nhds l) :=
        fun i ↦ (isBSConvergent_iff.mp hconv).2 r (t i).1
      choose l hl using hprod
      exact ⟨∏ i : Fin k, l i, tendsto_finsetProd Finset.univ fun i _ ↦ hl i⟩
  let M : ℝ := (Fintype.card (Fin k → S) : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hN_spec : ∀ t : Fin k → S,
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |p m t - p n t| < (1 - 2 * ε) / M := fun t ↦
    let ⟨_, hl⟩ := ht_conv t
    Metric.cauchySeq_iff.mp hl.cauchySeq ((1 - 2 * ε) / M) (div_pos h1_sub_pos hM_pos)
  classical
  refine ⟨Finset.univ.sup (fun t ↦ (hN_spec t).choose), fun m hm n hn ↦ ?_⟩
  have hsum_diff : ∑ t : Fin k → S, |p m t - p n t| < 1 - 2 * ε := by
    calc ∑ t : Fin k → S, |p m t - p n t|
        ≤ ∑ _t : Fin k → S, (1 - 2 * ε) / M := Finset.sum_le_sum fun t _ ↦
          ((hN_spec t).choose_spec m ((Finset.le_sup (Finset.mem_univ t)).trans hm)
            n ((Finset.le_sup (Finset.mem_univ t)).trans hn)).le
      _ = ((Fintype.card (Fin k → S) : ℝ) / M) * (1 - 2 * ε) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < 1 * (1 - 2 * ε) := mul_lt_mul_of_pos_right
          ((div_lt_one hM_pos).mpr (by dsimp [M]; linarith)) h1_sub_pos
      _ = 1 - 2 * ε := one_mul _
  have hm_err : ∀ H ∈ ℱ, ∀ [Nonempty H.V],
      ∑ t : Fin k → S, (if ε < |f H - g (fun i ↦ (t i).1)| then
        prodNeighborhoodDist H r k (fun i ↦ (t i).1) else 0) ≤ ε := fun H hH _ ↦ by
    have hhg := hg H hH
    rw [sampleErrorFrac_def] at hhg
    rwa [← sum_prodNeighborhoodDist_filter_eq H r k S
      (fun x ↦ mem_ballCoverFinset_of_isBoundedDegree (hℱ H hH) x)
      (fun u ↦ ε < |f H - g u|)]
  have hex : ∃ t : Fin k → S,
      |f (G m) - g (fun i ↦ (t i).1)| ≤ ε ∧ |f (G n) - g (fun i ↦ (t i).1)| ≤ ε := by
    by_contra hno; push Not at hno
    have hpt : ∀ t : Fin k → S,
        p m t ≤ (if ε < |f (G m) - g (fun i ↦ (t i).1)| then p m t else 0) +
          (if ε < |f (G n) - g (fun i ↦ (t i).1)| then p n t else 0) + |p m t - p n t| := fun t ↦ by
      by_cases htm : ε < |f (G m) - g (fun i ↦ (t i).1)|
      · have : 0 ≤ if ε < |f (G n) - g (fun i ↦ (t i).1)| then p n t else 0 := by
          split_ifs <;> [exact prodNeighborhoodDist_nonneg _ _ _ _; exact le_rfl]
        simp [htm]; linarith [abs_nonneg (p m t - p n t)]
      · simp [htm, hno t (not_lt.mp htm)]; linarith [le_abs_self (p m t - p n t)]
    have _ := (hℱ (G m) (hG m)).nonempty; have _ := (hℱ (G n) (hG n)).nonempty
    have hsum_le : ∑ t : Fin k → S, p m t ≤
        (∑ t : Fin k → S, if ε < |f (G m) - g (fun i ↦ (t i).1)| then p m t else 0) +
        (∑ t : Fin k → S, if ε < |f (G n) - g (fun i ↦ (t i).1)| then p n t else 0) +
        ∑ t : Fin k → S, |p m t - p n t| := by
      simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun t _ ↦ hpt t
    have hsum1 := sum_prodNeighborhoodDist_eq_one (G m) r k S (hS m)
    have := hm_err (G m) (hG m); have := hm_err (G n) (hG n); linarith
  obtain ⟨t, htm, htn⟩ := hex
  rw [Real.dist_eq]
  calc |f (G m) - f (G n)|
      = |(f (G m) - g (fun i ↦ (t i).1)) - (f (G n) - g (fun i ↦ (t i).1))| := by ring_nf
    _ ≤ |f (G m) - g (fun i ↦ (t i).1)| + |f (G n) - g (fun i ↦ (t i).1)| := abs_sub _ _
    _ < δ := by linarith

end FiniteGraph

/-! ### Nested Ball Restriction and Modulus of Continuity -/

namespace RootedGraph

/-- Restrict a rooted finite graph `H` to its closed `r`-ball around `H.root`. -/
@[expose] noncomputable def restrictBall (r : ℕ) (H : RootedGraph) : RootedGraph :=
  H.base.rootedBall r H.root

theorem restrictBall_def (r : ℕ) (H : RootedGraph) :
    H.restrictBall r = H.base.rootedBall r H.root := rfl

/-- Rooted isomorphisms preserve `restrictBall`. -/
theorem IsIso.restrictBall {H₁ H₂ : RootedGraph} (h : H₁.IsIso H₂) (r : ℕ) :
    (H₁.restrictBall r).IsIso (H₂.restrictBall r) := by
  obtain ⟨e⟩ := h
  have h1 : (H₁.base.rootedBall r H₁.root).IsIso (H₂.base.rootedBall r (e H₁.root)) :=
    ⟨FiniteGraph.rootedBallIsoOfIso e.toIso r H₁.root⟩
  have hroot : e H₁.root = H₂.root := e.map_root
  rwa [hroot] at h1

end RootedGraph

namespace RootedGraphClass

/-- Radius-`r` truncation on `RootedGraphClass`. -/
@[expose] noncomputable def restrictBall (r : ℕ) : RootedGraphClass → RootedGraphClass :=
  lift (fun H ↦ mk (H.restrictBall r)) fun _ _ h ↦ mk_eq_iff.mpr (h.restrictBall r)

@[simp, grind =] theorem restrictBall_mk (r : ℕ) (H : RootedGraph) :
    (mk H).restrictBall r = mk (H.restrictBall r) := rfl

end RootedGraphClass

namespace FiniteGraph

private lemma edist_le_length_mem_support {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hx : x ∈ p.support) : G.edist a x ≤ p.length := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; simp [hx]
  | @cons a c b hadj q ih =>
    rcases List.mem_cons.mp hx with rfl | hxq
    · simp
    · calc G.edist a x ≤ G.edist a c + G.edist c x := G.edist_triangle
        _ ≤ 1 + q.length := add_le_add (edist_eq_one_iff_adj.mpr hadj).le (ih hxq)
        _ = (Walk.cons hadj q).length := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private def liftWalkToBall {V : Type*} {G : SimpleGraph V} (x : V) (R : ℕ) [Fintype V]
    [DecidableRel G.Adj] :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ G.closedBallFinset x R),
      (G.induce (G.closedBallFinset x R : Set V)).Walk
        ⟨a, hp a (Walk.start_mem_support p)⟩ ⟨b, hp b (Walk.end_mem_support p)⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    .cons (induce_adj.mpr hadj) (liftWalkToBall x R q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma liftWalkToBall_length {V : Type*} {G : SimpleGraph V} (x : V) (R : ℕ) [Fintype V]
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ G.closedBallFinset x R) :
    (liftWalkToBall x R p hp).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ (ih _)

/-- For `r ≤ R`, truncating `G.rootedBallClass R x` to radius `r` recovers
`G.rootedBallClass r x`. -/
theorem rootedBallClass_restrictBall_of_le (G : FiniteGraph) {r R : ℕ} (hrR : r ≤ R) (x : G.V) :
    (G.rootedBallClass R x).restrictBall r = G.rootedBallClass r x := by
  rw [rootedBallClass_def, RootedGraphClass.restrictBall_mk, RootedGraph.restrictBall_def,
    rootedBallClass_def, RootedGraphClass.mk_eq_iff, RootedGraph.isIso_iff]
  let BR := G.rootedBall R x
  have hmem_iff : ∀ y : G.V, ∀ hyR : y ∈ G.graph.closedBallFinset x R,
      (⟨y, hyR⟩ : BR.base.V) ∈ BR.base.graph.closedBallFinset BR.root r ↔
        y ∈ G.graph.closedBallFinset x r := fun y hyR ↦ by
    refine ⟨fun hyr ↦ ?_, fun hyr ↦ ?_⟩
    · rw [mem_closedBallFinset] at hyr ⊢
      exact ((Embedding.induce (G := G.graph)
        (G.graph.closedBallFinset x R : Set G.V)).toHom.edist_le BR.root ⟨y, hyR⟩).trans hyr
    · rw [mem_closedBallFinset] at hyr ⊢
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hyr)
      have hsupp : ∀ z ∈ p.support, z ∈ G.graph.closedBallFinset x R := fun z hz ↦
        mem_closedBallFinset.mpr ((edist_le_length_mem_support p hz).trans
          (hp.trans_le (hyr.trans (Nat.cast_le.mpr hrR))))
      have hw := (liftWalkToBall x R p hsupp).edist_le
      rw [liftWalkToBall_length x R p hsupp] at hw
      exact hw.trans (hp.trans_le hyr)
  refine ⟨{
    toIso :=
      { toFun := fun u ↦ ⟨u.1.1, (hmem_iff u.1.1 u.1.2).mp u.2⟩
        invFun := fun v ↦
          ⟨⟨v.1, Finset.mem_coe.mpr (mem_closedBallFinset.mpr
            ((mem_closedBallFinset.mp (Finset.mem_coe.mp v.2)).trans (Nat.cast_le.mpr hrR)))⟩,
          (hmem_iff v.1 _).mpr v.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by intro _ _; rfl }
    map_root' := Subtype.ext rfl }⟩

private lemma neighborhoodDist_eq_sum_restrictBall {Δ r R : ℕ} (hrR : r ≤ R) {G : FiniteGraph}
    (hG : G.IsBoundedDegree Δ) (β : RootedGraphClass) [DecidableEq RootedGraphClass] :
    G.neighborhoodDist r β =
      ∑ α ∈ (ballCoverFinset Δ R).filter (fun α ↦ α.restrictBall r = β),
        G.neighborhoodDist R α := by
  classical
  let T := (ballCoverFinset Δ R).filter (fun α ↦ α.restrictBall r = β)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = β)
    (t := T) (g := fun x : G.V ↦ G.rootedBallClass R x)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨mem_ballCoverFinset_of_isBoundedDegree hG x,
       by rw [rootedBallClass_restrictBall_of_le G hrR x, (Finset.mem_filter.mp hx).2]⟩)
    (fun _ ↦ (1 : ℝ))
  rw [neighborhoodDist_def]
  have hcard :
      ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = β).card : ℝ) =
        ∑ α ∈ T, ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass R x = α).card : ℝ) := by
    have hnat : ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = β).card : ℝ) =
        ∑ _x ∈ Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = β, (1 : ℝ) := by simp
    rw [hnat, ← hfib]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hfilt :
        ((Finset.univ.filter fun x : G.V ↦ G.rootedBallClass r x = β).filter fun x ↦
          G.rootedBallClass R x = α) =
        Finset.univ.filter fun x : G.V ↦ G.rootedBallClass R x = α := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rw [← rootedBallClass_restrictBall_of_le G hrR x, h]; exact (Finset.mem_filter.mp hα).2
    simp [hfilt]
  rw [hcard, Finset.sum_div]
  exact Finset.sum_congr rfl fun α _ ↦ (G.neighborhoodDist_def R α).symm

private lemma tendsto_interleave {α : Type*} [TopologicalSpace α] {a b : ℕ → α} {l : α}
    (ha : Filter.Tendsto a Filter.atTop (nhds l))
    (hb : Filter.Tendsto b Filter.atTop (nhds l)) :
    Filter.Tendsto (fun n ↦ if n % 2 = 0 then a (n / 2) else b (n / 2))
      Filter.atTop (nhds l) := by
  rw [Filter.tendsto_atTop'] at ha hb ⊢
  intro s hs; obtain ⟨Na, hNa⟩ := ha s hs; obtain ⟨Nb, hNb⟩ := hb s hs
  refine ⟨2 * max Na Nb, fun n hn ↦ ?_⟩
  have hhalf : max Na Nb ≤ n / 2 := by omega
  split_ifs
  · exact hNa (n / 2) ((le_max_left _ _).trans hhalf)
  · exact hNb (n / 2) ((le_max_right _ _).trans hhalf)

private lemma exists_radius_eta_of_forall_isBSConvergent {Δ : ℕ} {ℱ : Set FiniteGraph}
    (hℱ : ∀ G ∈ ℱ, G.IsBoundedDegree Δ) {f : FiniteGraph → ℝ}
    (hconv : ∀ G : ℕ → FiniteGraph, (∀ n : ℕ, G n ∈ ℱ) → IsBSConvergent G →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ f (G n)) Filter.atTop (nhds L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (η : ℝ), 0 < r ∧ 0 < η ∧
      ∀ G ∈ ℱ, ∀ H ∈ ℱ,
        (∀ α : RootedGraphClass, |G.neighborhoodDist r α - H.neighborhoodDist r α| < η) →
        |f G - f H| ≤ ε / 2 := by
  classical
  by_contra hfail; push Not at hfail
  have hpair : ∀ m : ℕ, ∃ G ∈ ℱ, ∃ H ∈ ℱ,
      (∀ α : RootedGraphClass, |G.neighborhoodDist (m + 1) α - H.neighborhoodDist (m + 1) α| <
        1 / (((m : ℝ) + 1) * (((ballCoverFinset Δ (m + 1)).card : ℝ) + 1))) ∧
      ε / 2 < |f G - f H| := fun m ↦ hfail (m + 1) _ (Nat.succ_pos m) (by positivity)
  choose G hG_mem H hH_mem hclose hfar using hpair
  have hdiff_small : ∀ (m r : ℕ), r ≤ m + 1 → ∀ β : RootedGraphClass,
      |(G m).neighborhoodDist r β - (H m).neighborhoodDist r β| < 1 / ((m : ℝ) + 1) := by
    intro m r hr β
    rw [neighborhoodDist_eq_sum_restrictBall hr (hℱ (G m) (hG_mem m)) β,
      neighborhoodDist_eq_sum_restrictBall hr (hℱ (H m) (hH_mem m)) β,
      ← Finset.sum_sub_distrib]
    let T := (ballCoverFinset Δ (m + 1)).filter (fun α ↦ α.restrictBall r = β)
    have hT_lt : (T.card : ℝ) < ((ballCoverFinset Δ (m + 1)).card : ℝ) + 1 := by
      have hle : T.card ≤ (ballCoverFinset Δ (m + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      linarith [show (T.card : ℝ) ≤ (ballCoverFinset Δ (m + 1)).card from by exact_mod_cast hle]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden_pos : (0 : ℝ) < ((ballCoverFinset Δ (m + 1)).card : ℝ) + 1 := by positivity
    calc |∑ α ∈ T, ((G m).neighborhoodDist (m + 1) α - (H m).neighborhoodDist (m + 1) α)|
        ≤ ∑ α ∈ T, |(G m).neighborhoodDist (m + 1) α - (H m).neighborhoodDist (m + 1) α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (T.card : ℝ) *
            (1 / (((m : ℝ) + 1) * (((ballCoverFinset Δ (m + 1)).card : ℝ) + 1))) := by
          simpa using Finset.sum_le_sum (s := T) fun α _ ↦ (hclose m α).le
      _ < (((ballCoverFinset Δ (m + 1)).card : ℝ) + 1) *
            (1 / (((m : ℝ) + 1) * (((ballCoverFinset Δ (m + 1)).card : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right hT_lt (by positivity)
      _ = 1 / ((m : ℝ) + 1) := by field_simp [hm1_pos.ne', hden_pos.ne']
  let I : Type 1 := Σ r : ℕ, {α : RootedGraphClass // α ∈ ballCoverFinset Δ r}
  have _ : Countable I := inferInstance
  let u : ℕ → (I → Set.Icc (0 : ℝ) 1) := fun m p ↦
    ⟨(G m).neighborhoodDist p.1 p.2.1,
      (G m).neighborhoodDist_nonneg _ _, (G m).neighborhoodDist_le_one _ _⟩
  obtain ⟨p₀, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq u
  have hG_conv : ∀ (r : ℕ) (α : RootedGraphClass),
      ∃ l : ℝ, Filter.Tendsto (fun k ↦ (G (φ k)).neighborhoodDist r α) Filter.atTop (nhds l) := by
    intro r α
    by_cases hα : α ∈ ballCoverFinset Δ r
    · exact ⟨(p₀ ⟨r, α, hα⟩ : ℝ), continuous_subtype_val.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp hφ_lim) ⟨r, α, hα⟩)⟩
    · refine ⟨0, ?_⟩
      have hz : ∀ k : ℕ, (G (φ k)).neighborhoodDist r α = 0 := fun k ↦
        (G (φ k)).neighborhoodDist_eq_zero_of_forall_ne r fun x hx ↦
          hα (hx ▸ mem_ballCoverFinset_of_isBoundedDegree (hℱ (G (φ k)) (hG_mem (φ k))) x)
      simp_rw [hz]; exact tendsto_const_nhds
  have hH_conv_same : ∀ (r : ℕ) (α : RootedGraphClass) (l : ℝ),
      Filter.Tendsto (fun k ↦ (G (φ k)).neighborhoodDist r α) Filter.atTop (nhds l) →
      Filter.Tendsto (fun k ↦ (H (φ k)).neighborhoodDist r α) Filter.atTop (nhds l) := by
    intro r α l hl
    have hdiff_zero : Filter.Tendsto
        (fun k ↦ (H (φ k)).neighborhoodDist r α - (G (φ k)).neighborhoodDist r α)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ; obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
      refine ⟨max r K, fun k hk ↦ ?_⟩
      have hle_r : r ≤ k := (le_max_left r K).trans hk
      have hle_K : K ≤ k := (le_max_right r K).trans hk
      have hφk : k ≤ φ k := hφ_mono.id_le k
      have hbd := hdiff_small (φ k) r (by omega) α
      rw [Real.dist_eq, sub_zero, abs_sub_comm]
      have hk1 : (K : ℝ) < (φ k : ℝ) + 1 := by exact_mod_cast (by omega : K < φ k + 1)
      exact hbd.trans_le (by rw [one_div]; exact (inv_lt_of_inv_lt₀ hδ (hK.trans hk1)).le)
    simpa [add_sub_cancel] using hl.add hdiff_zero
  let W : ℕ → FiniteGraph := fun n ↦ if n % 2 = 0 then G (φ (n / 2)) else H (φ (n / 2))
  have hW_mem : ∀ n : ℕ, W n ∈ ℱ := fun n ↦ by
    dsimp [W]; split_ifs; exacts [hG_mem (φ (n / 2)), hH_mem (φ (n / 2))]
  have hW_conv : IsBSConvergent W := by
    refine isBSConvergent_iff.mpr ⟨⟨Δ, fun n ↦ hℱ (W n) (hW_mem n)⟩, fun r α ↦ ?_⟩
    obtain ⟨l, hlG⟩ := hG_conv r α
    refine ⟨l, ?_⟩
    have heq : (fun n ↦ (W n).neighborhoodDist r α) =
        fun n ↦ if n % 2 = 0 then (G (φ (n / 2))).neighborhoodDist r α
          else (H (φ (n / 2))).neighborhoodDist r α := by ext n; dsimp [W]; split_ifs <;> rfl
    rw [heq]; exact tendsto_interleave hlG (hH_conv_same r α l hlG)
  obtain ⟨L, hWL⟩ := hconv W hW_mem hW_conv
  have hGL : Filter.Tendsto (fun k ↦ f (G (φ k))) Filter.atTop (nhds L) := by
    have heq : (fun k ↦ f (W (2 * k))) = fun k ↦ f (G (φ k)) := funext fun k ↦ by
      have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      simp [W, hm, hd]
    exact heq ▸ hWL.comp (f := fun k ↦ 2 * k)
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hHL : Filter.Tendsto (fun k ↦ f (H (φ k))) Filter.atTop (nhds L) := by
    have heq : (fun k ↦ f (W (2 * k + 1))) = fun k ↦ f (H (φ k)) := funext fun k ↦ by
      have hm : (2 * k + 1) % 2 = 1 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp [W, hm, hd]
    exact heq ▸ hWL.comp (f := fun k ↦ 2 * k + 1)
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hdiff_lim : Filter.Tendsto (fun k ↦ |f (G (φ k)) - f (H (φ k))|) Filter.atTop (nhds 0) := by
    simpa using (hGL.sub hHL).abs
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdiff_lim (ε / 2) (by positivity)
  have hbd := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hbd
  exact absurd (hfar (φ K)) (not_lt.mpr hbd.le)

/-! ### Chebyshev Concentration for Sampled Distributions and Elek's Theorem -/

private lemma sum_centered_indicator_eq_zero (G : FiniteGraph) (r : ℕ)
    (α : RootedGraphClass) [DecidableEq RootedGraphClass] :
    (∑ x : G.V, ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) -
      G.neighborhoodDist r α)) = 0 := by
  have hsum : (∑ x : G.V, (if G.rootedBallClass r x = α then (1 : ℝ) else 0)) =
      (G.card : ℝ) * G.neighborhoodDist r α := by
    rw [Finset.sum_boole, card_mul_neighborhoodDist]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← card_def]
  rw [hsum, sub_self]

private lemma sum_centered_indicator_sq_eq (G : FiniteGraph) (r : ℕ)
    (α : RootedGraphClass) [DecidableEq RootedGraphClass] :
    (∑ x : G.V, ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) -
      G.neighborhoodDist r α) ^ 2) =
      (G.card : ℝ) * G.neighborhoodDist r α * (1 - G.neighborhoodDist r α) := by
  let p := G.neighborhoodDist r α
  have hid : ∀ x : G.V, ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) - p) ^ 2 =
      (1 - 2 * p) * (if G.rootedBallClass r x = α then (1 : ℝ) else 0) + p ^ 2 := fun x ↦ by
    split_ifs <;> ring
  have hsum1 : (∑ x : G.V, (if G.rootedBallClass r x = α then (1 : ℝ) else 0)) =
      (G.card : ℝ) * p := by rw [Finset.sum_boole, card_mul_neighborhoodDist]
  change (∑ x : G.V, ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) - p) ^ 2) =
    (G.card : ℝ) * p * (1 - p)
  simp_rw [hid]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← card_def]
  ring

/-- Exact second-moment identity for the sampled `r`-neighborhood distribution over all uniform
`k`-vertex samples (`k > 0`) of a finite graph `G`. -/
theorem sum_sampleNeighborhoodDist_sub_sq_eq (G : FiniteGraph) (r : ℕ)
    {k : ℕ} (hk : 0 < k) (α : RootedGraphClass) :
    ∑ xs : Fin k → G.V, (G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α) ^ 2 =
      (G.card : ℝ) ^ k * G.neighborhoodDist r α * (1 - G.neighborhoodDist r α) / (k : ℝ) := by
  classical
  let p := G.neighborhoodDist r α
  let Y : Fin k → (Fin k → G.V) → ℝ := fun i xs ↦
    (if G.rootedBallClass r (xs i) = α then (1 : ℝ) else 0) - p
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiff : ∀ xs : Fin k → G.V, (G.sampleNeighborhoodDist r k xs α - p) ^ 2 =
      (∑ i : Fin k, ∑ j : Fin k, Y i xs * Y j xs) / (k : ℝ) ^ 2 := fun xs ↦ by
    have hsumY : (∑ i : Fin k, Y i xs) = (k : ℝ) * (G.sampleNeighborhoodDist r k xs α - p) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [sampleNeighborhoodDist_def, Finset.sum_boole]; field_simp [hk_ne]
    rw [← Finset.sum_mul_sum, hsumY]; field_simp [hk_ne]
  change (∑ xs : Fin k → G.V, (G.sampleNeighborhoodDist r k xs α - p) ^ 2) =
    (G.card : ℝ) ^ k * p * (1 - p) / (k : ℝ)
  simp_rw [hdiff]; rw [← Finset.sum_div]
  have hswap : ∑ xs : Fin k → G.V, ∑ i : Fin k, ∑ j : Fin k, Y i xs * Y j xs =
      ∑ i : Fin k, ∑ j : Fin k, ∑ xs : Fin k → G.V, Y i xs * Y j xs := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hoff : ∀ i j : Fin k, i ≠ j → (∑ xs : Fin k → G.V, Y i xs * Y j xs) = 0 := fun i j hij ↦ by
    have hsplit : (∑ xs : Fin k → G.V, Y i xs * Y j xs) =
        ∑ q : G.V × ({l : Fin k // l ≠ i} → G.V),
          ((if G.rootedBallClass r q.1 = α then (1 : ℝ) else 0) - p) *
            ((if G.rootedBallClass r (q.2 ⟨j, hij.symm⟩) = α then (1 : ℝ) else 0) - p) :=
      Fintype.sum_equiv (Equiv.funSplitAt i G.V) _ _ fun _ ↦ rfl
    rw [hsplit, Fintype.sum_prod_type]
    dsimp only [p]
    have hfac :
        (∑ x : G.V, ∑ y : {l : Fin k // l ≠ i} → G.V,
          ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) - G.neighborhoodDist r α) *
            ((if G.rootedBallClass r (y ⟨j, hij.symm⟩) = α then (1 : ℝ) else 0) -
              G.neighborhoodDist r α)) =
        (∑ x : G.V, ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) -
          G.neighborhoodDist r α)) *
        (∑ y : {l : Fin k // l ≠ i} → G.V,
          ((if G.rootedBallClass r (y ⟨j, hij.symm⟩) = α then (1 : ℝ) else 0) -
            G.neighborhoodDist r α)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfac, sum_centered_indicator_eq_zero G r α, zero_mul]
  have hdiag : ∀ i : Fin k,
      (∑ xs : Fin k → G.V, Y i xs * Y i xs) = (G.card : ℝ) ^ k * p * (1 - p) := fun i ↦ by
    have hsplit : (∑ xs : Fin k → G.V, Y i xs * Y i xs) =
        ∑ q : G.V × ({l : Fin k // l ≠ i} → G.V),
          ((if G.rootedBallClass r q.1 = α then (1 : ℝ) else 0) - p) ^ 2 :=
      Fintype.sum_equiv (Equiv.funSplitAt i G.V) _ _ fun _ ↦ by dsimp [Y]; rw [sq]; rfl
    have hcard_rest : Fintype.card ({l : Fin k // l ≠ i} → G.V) = G.card ^ (k - 1) := by
      have h1 : Fintype.card {l : Fin k // l = i} = 1 := Fintype.card_unique
      rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, h1, card_def]
    rw [hsplit, Fintype.sum_prod_type]
    have hinner :
        (∑ x : G.V, ∑ _rest : {l : Fin k // l ≠ i} → G.V,
          ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) - p) ^ 2) =
        ∑ x : G.V, (G.card : ℝ) ^ (k - 1) *
          ((if G.rootedBallClass r x = α then (1 : ℝ) else 0) - p) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, Nat.cast_pow, mul_comm]
    rw [hinner, ← Finset.mul_sum, sum_centered_indicator_sq_eq G r α, ← mul_assoc, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hk]
  have hsum_diag : (∑ i : Fin k, ∑ j : Fin k, ∑ xs : Fin k → G.V, Y i xs * Y j xs) =
      (k : ℝ) * ((G.card : ℝ) ^ k * p * (1 - p)) := by
    have hrow : ∀ i : Fin k, (∑ j : Fin k, ∑ xs : Fin k → G.V, Y i xs * Y j xs) =
        (G.card : ℝ) ^ k * p * (1 - p) := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      exact hdiag i
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_diag]; field_simp [hk_ne]

/-- Upper bound `(G.card : ℝ) ^ k / (4 * k)` on the summed squared error of
`G.sampleNeighborhoodDist`. -/
theorem sum_sampleNeighborhoodDist_sub_sq_le (G : FiniteGraph) (r : ℕ)
    {k : ℕ} (hk : 0 < k) (α : RootedGraphClass) :
    ∑ xs : Fin k → G.V, (G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α) ^ 2 ≤
      (G.card : ℝ) ^ k / (4 * (k : ℝ)) := by
  rw [sum_sampleNeighborhoodDist_sub_sq_eq G r hk α]
  have hp1 : G.neighborhoodDist r α * (1 - G.neighborhoodDist r α) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (G.neighborhoodDist r α - 1 / 2)]
  have hnum : (G.card : ℝ) ^ k * G.neighborhoodDist r α * (1 - G.neighborhoodDist r α) ≤
      (G.card : ℝ) ^ k * (1 / 4) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp1 (by positivity)
  calc _ ≤ ((G.card : ℝ) ^ k * (1 / 4)) / (k : ℝ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (G.card : ℝ) ^ k / (4 * (k : ℝ)) := by ring

/-- Chebyshev union-bound tail estimate for `k`-vertex neighborhood sampling over all `r`-balls
in `Δ`-bounded-degree finite graphs. -/
theorem card_bad_sample_div_le {Δ r k : ℕ} (hk : 0 < k) {G : FiniteGraph}
    (hG : G.IsBoundedDegree Δ) {η : ℝ} (hη : 0 < η)
    [DecidablePred fun xs : Fin k → G.V ↦
      ∃ α ∈ ballCoverFinset Δ r,
        η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|] :
    ((Finset.univ.filter fun xs : Fin k → G.V ↦
        ∃ α ∈ ballCoverFinset Δ r,
          η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card : ℝ) /
        ((G.card : ℝ) ^ k) ≤
      ((ballCoverFinset Δ r).card : ℝ) / (η ^ 2 * (k : ℝ)) := by
  classical
  have hGk_pos : (0 : ℝ) < (G.card : ℝ) ^ k := by have := hG.card_pos; positivity
  have halpha : ∀ α ∈ ballCoverFinset Δ r,
      ((Finset.univ.filter fun xs : Fin k → G.V ↦
          η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card : ℝ) /
          ((G.card : ℝ) ^ k) ≤ 1 / (η ^ 2 * (k : ℝ)) := fun α _ ↦ by
    let B := Finset.univ.filter fun xs : Fin k → G.V ↦
      η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|
    have hmarkov : (η ^ 2 / 4) * (B.card : ℝ) ≤
        ∑ xs : Fin k → G.V, (G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α) ^ 2 := by
      calc (η ^ 2 / 4) * (B.card : ℝ)
          = ∑ _xs ∈ B, (η / 2) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ xs ∈ B, (G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α) ^ 2 :=
            Finset.sum_le_sum fun xs hxs ↦ by
              calc (η / 2) ^ 2 ≤
                  |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α| ^ 2 :=
                    pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hxs).2 2
                _ = _ := sq_abs _
        _ ≤ ∑ xs : Fin k → G.V,
              (G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦ sq_nonneg _
    have hsum_le := hmarkov.trans (sum_sampleNeighborhoodDist_sub_sq_le G r hk α)
    rw [div_le_iff₀ hGk_pos]
    have hmul : (η ^ 2 / 4) * (B.card : ℝ) ≤ (η ^ 2 / 4) * ((1 / (η ^ 2 * (k : ℝ))) *
        (G.card : ℝ) ^ k) := hsum_le.trans_eq (by field_simp [hη.ne', (Nat.cast_pos.mpr hk).ne'])
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hunion :
      (Finset.univ.filter fun xs : Fin k → G.V ↦ ∃ α ∈ ballCoverFinset Δ r,
        η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card ≤
      ∑ α ∈ ballCoverFinset Δ r, (Finset.univ.filter fun xs : Fin k → G.V ↦
        η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro xs hxs
    obtain ⟨α, hα, hbad⟩ := (Finset.mem_filter.mp hxs).2
    exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ xs, hbad⟩⟩
  have hcast :
      ((Finset.univ.filter fun xs : Fin k → G.V ↦ ∃ α ∈ ballCoverFinset Δ r,
          η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card : ℝ) /
          ((G.card : ℝ) ^ k) ≤
        ∑ α ∈ ballCoverFinset Δ r, ((Finset.univ.filter fun xs : Fin k → G.V ↦
          η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card : ℝ) /
            ((G.card : ℝ) ^ k) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hunion) hGk_pos.le
  calc _ ≤ ∑ _α ∈ ballCoverFinset Δ r, (1 / (η ^ 2 * (k : ℝ))) :=
        hcast.trans (Finset.sum_le_sum fun α hα ↦ halpha α hα)
    _ = ((ballCoverFinset Δ r).card : ℝ) / (η ^ 2 * (k : ℝ)) := by simp [div_eq_mul_inv]

/-- Backward direction of Elek's theorem: if a bounded graph parameter `f` on a bounded-degree
family `ℱ` converges along every Benjamini–Schramm convergent sequence in `ℱ`, then `f` is
estimable on `ℱ`. -/
theorem isEstimableOn_of_forall_isBSConvergent {Δ : ℕ} {ℱ : Set FiniteGraph}
    (hℱ : ∀ G ∈ ℱ, G.IsBoundedDegree Δ) {f : FiniteGraph → ℝ}
    (hf_param : IsGraphParameter f) (hf_bdd : IsBoundedOn ℱ f)
    (hconv : ∀ G : ℕ → FiniteGraph, (∀ n : ℕ, G n ∈ ℱ) → IsBSConvergent G →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ f (G n)) Filter.atTop (nhds L)) :
    IsEstimableOn ℱ f := by
  refine ⟨hf_param, hf_bdd, fun ε hε ↦ ?_⟩
  obtain ⟨r, η, hr_pos, hη_pos, hmod⟩ :=
    exists_radius_eta_of_forall_isBSConvergent hℱ hconv hε
  let S := ballCoverFinset Δ r
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((S.card : ℝ) / (η ^ 2 * ε))
  let k := k₀ + 1
  have hk_pos : 0 < k := Nat.succ_pos k₀
  have hk_bound : (S.card : ℝ) / (η ^ 2 * (k : ℝ)) ≤ ε := by
    have hlt : (S.card : ℝ) / (η ^ 2 * ε) < (k : ℝ) :=
      hk₀.trans (by exact_mod_cast Nat.lt_succ_self k₀)
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_le_iff₀ (by positivity)]; linarith
  classical
  let sampleDist : (Fin k → RootedGraphClass) → RootedGraphClass → ℝ := fun t α ↦
    ((Finset.univ.filter fun i : Fin k ↦ t i = α).card : ℝ) / (k : ℝ)
  let g : (Fin k → RootedGraphClass) → ℝ := fun t ↦
    if h : ∃ H ∈ ℱ, ∀ α ∈ S, |H.neighborhoodDist r α - sampleDist t α| < η / 2
    then f h.choose else 0
  refine ⟨k, r, hk_pos, hr_pos, g, fun G hG _ ↦ ?_⟩
  rw [sampleErrorFrac_def]
  have hsub :
      (Finset.univ.filter fun xs : Fin k → G.V ↦
          ε < |f G - g (fun i ↦ G.rootedBallClass r (xs i))|) ⊆
        Finset.univ.filter fun xs : Fin k → G.V ↦
          ∃ α ∈ S, η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α| := by
    intro xs hxs
    rw [Finset.mem_filter] at hxs ⊢
    refine ⟨Finset.mem_univ xs, ?_⟩
    by_contra hgood; push Not at hgood
    let t : Fin k → RootedGraphClass := fun i ↦ G.rootedBallClass r (xs i)
    have hsample_eq : ∀ α : RootedGraphClass, sampleDist t α = G.sampleNeighborhoodDist r k xs α :=
      fun α ↦ by rw [sampleNeighborhoodDist_def]
    have hwit : ∃ H ∈ ℱ, ∀ α ∈ S, |H.neighborhoodDist r α - sampleDist t α| < η / 2 :=
      ⟨G, hG, fun α hα ↦ by rw [hsample_eq α, abs_sub_comm]; exact hgood α hα⟩
    have hg_eq : g t = f hwit.choose := by dsimp [g]; split_ifs; rfl
    let H := hwit.choose
    have hclose_all : ∀ α : RootedGraphClass,
        |G.neighborhoodDist r α - H.neighborhoodDist r α| < η := fun α ↦ by
      by_cases hα : α ∈ S
      · calc |G.neighborhoodDist r α - H.neighborhoodDist r α|
            ≤ |G.neighborhoodDist r α - sampleDist t α| +
                |sampleDist t α - H.neighborhoodDist r α| := abs_sub_le _ _ _
          _ < η / 2 + η / 2 := add_lt_add
              (by rw [hsample_eq α, abs_sub_comm]; exact hgood α hα)
              (by rw [abs_sub_comm]; exact hwit.choose_spec.2 α hα)
          _ = η := add_halves η
      · have hzG : G.neighborhoodDist r α = 0 :=
          G.neighborhoodDist_eq_zero_of_forall_ne r fun x hx ↦
            hα (hx ▸ mem_ballCoverFinset_of_isBoundedDegree (hℱ G hG) x)
        have hzH : H.neighborhoodDist r α = 0 :=
          H.neighborhoodDist_eq_zero_of_forall_ne r fun x hx ↦
            hα (hx ▸ mem_ballCoverFinset_of_isBoundedDegree (hℱ H hwit.choose_spec.1) x)
        simpa [hzG, hzH] using hη_pos
    have hle := hmod G hG H hwit.choose_spec.1 hclose_all
    have hxs' : ε < |f G - g t| := hxs.2
    rw [hg_eq] at hxs'; linarith
  have hcard_le :
      ((Finset.univ.filter fun xs : Fin k → G.V ↦
          ε < |f G - g (fun i ↦ G.rootedBallClass r (xs i))|).card : ℝ) / ((G.card : ℝ) ^ k) ≤
        ((Finset.univ.filter fun xs : Fin k → G.V ↦
          ∃ α ∈ S, η / 2 ≤ |G.sampleNeighborhoodDist r k xs α - G.neighborhoodDist r α|).card :
            ℝ) / ((G.card : ℝ) ^ k) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  exact hcard_le.trans ((card_bad_sample_div_le hk_pos (hℱ G hG) hη_pos).trans hk_bound)

/-- **Elek's Characterization Theorem**: on any uniformly bounded-degree family `ℱ`, a bounded
graph parameter `f` is estimable if and only if `(f (G n))` converges along every
Benjamini–Schramm convergent sequence `(G n)` in `ℱ`. -/
theorem isEstimableOn_iff_forall_isBSConvergent {Δ : ℕ} {ℱ : Set FiniteGraph}
    (hℱ : ∀ G ∈ ℱ, G.IsBoundedDegree Δ) {f : FiniteGraph → ℝ}
    (hf_param : IsGraphParameter f) (hf_bdd : IsBoundedOn ℱ f) :
    IsEstimableOn ℱ f ↔
      ∀ G : ℕ → FiniteGraph, (∀ n : ℕ, G n ∈ ℱ) → IsBSConvergent G →
        ∃ L : ℝ, Filter.Tendsto (fun n ↦ f (G n)) Filter.atTop (nhds L) :=
  ⟨fun hf _ hG hconv ↦ hf.tendsto_of_isBSConvergent hℱ hG hconv,
    fun hconv ↦ isEstimableOn_of_forall_isBSConvergent hℱ hf_param hf_bdd hconv⟩

end FiniteGraph

end PaperLib.SimpleGraph
